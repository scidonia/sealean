/-
The reusable source-pinned slice reader and mutation control.

A caller supplies a preprocessed admitted C projection together with explicit
inputs: a verbatim prelude, generated typedef entries, single-line macro
definitions, a layout registry, the requested entry name and signature, and a
mandatory single-line mutation fragment. The reader applies the mutation once
to the raw projection, assembles both the original and mutated sources with
their explicit prelude and typedefs, expands the supplied macros token-aware,
parses and translates both through the existing C frontend under the supplied
registry, requires the requested entry and signature in each program, requires
both programs to pass the frontend's checker, and refuses unless the emitted
original and mutant programs differ.

The `pinnedSliceProgram` command runs the same reader at elaboration time and
emits, in the current namespace, reducible named `Program` definitions for the
original and mutant terms together with kernel-checked `checkProgramWith`
verdicts, `ProgramTypingWith` theorems, and a kernel-checked inequality
theorem. The trusted components are the frontend parser and translator,
`emitProgramExpr`, and `checkProgramWith` / `checkProgramWith_sound`; the
reader additionally trusts its own source assembly, macro expansion, mutation
application, and error classification. The kernel checks the emitted terms and
their verdict, typing, and mutation theorems, not correspondence to a compiler.
-/

import Lean
import Sealean.C.Frontend.Parser
import Sealean.C.Frontend.Translate
import Sealean.C.Source.Typing
import Sealean.C.Source.Program

namespace Sealean.C.Source

open Lean Elab Command Meta
open Sealean.C.Frontend.Translate

private def renderSTy : STy → String
  | .void => "void"
  | .u8 => "u8"
  | .u32 => "u32"
  | .u64 => "u64"
  | .int => "int"
  | .long => "long"
  | .ptr t => "ptr(" ++ renderSTy t ++ ")"
  | .array t n => "array(" ++ renderSTy t ++ "," ++ toString n ++ ")"
  | .struct name size align =>
      "struct(" ++ name ++ "," ++ toString size ++ "," ++ toString align ++ ")"

private def renderTypesText : List STy → String
  | [] => ""
  | [t] => renderSTy t
  | t :: rest => renderSTy t ++ ", " ++ renderTypesText rest

private def sliceSigText (sig : List STy × STy) : String :=
  let (params, ret) := sig
  "([" ++ renderTypesText params ++ "], " ++ renderSTy ret ++ ")"

/-! ## Public types -/

/-- One explicitly supplied typedef entry, rendered as
`typedef <underlying> <name>;`. -/
structure SliceType where
  name : String
  underlying : String
deriving Repr, BEq

/-- One single-line macro definition expanded by the slice reader. -/
structure SliceMacro where
  name : String
  params : List String := []
  body : String
deriving Repr, BEq

/-- The mandatory one-line mutation control applied once to the raw
projection before macro expansion. -/
structure SliceMutation where
  original : String
  replacement : String
deriving Repr, BEq

/-- The explicit inputs to a pinned-slice read. -/
structure SliceInputs where
  prelude : String := ""
  types : List SliceType := []
  macros : List SliceMacro := []
  layout : LayoutRegistry

/-- One pinned-slice read request. -/
structure PinnedSliceRequest where
  entry : String
  sig : List STy × STy
  inputs : SliceInputs
  mutation : SliceMutation
  file : String := "<slice>"
  src : String

/-- The original and mutated programs produced by a successful read. -/
structure PinnedSliceResult where
  program : Program
  mutant : Program
deriving Repr, DecidableEq

/-- Why a pinned-slice read refused. -/
inductive SliceErrorKind where
  | missingFunction
  | missingType
  | missingMacro
  | missingLayout
  | wrongSignature
  | macroArity
  | macroRecursive
  | malformedInput
  | mutationNotApplied
  | mutationAmbiguous
  | mutationNoChange
  | parseError
  | translateError
deriving Repr, BEq

/-- A structured pinned-slice refusal. -/
structure SliceError where
  kind : SliceErrorKind
  name : String := ""
  construct : String := ""
  file : String := ""
  line : Nat := 0
  col : Nat := 0
  detail : String
deriving Repr, BEq

/-! ## Character and string helpers -/

private def isIdentStartChar (c : Char) : Bool :=
  ('a' ≤ c ∧ c ≤ 'z') ∨ ('A' ≤ c ∧ c ≤ 'Z') ∨ c = '_'

private def isIdentChar (c : Char) : Bool :=
  isIdentStartChar c ∨ ('0' ≤ c ∧ c ≤ '9')

private def isUpperChar (c : Char) : Bool :=
  'A' ≤ c ∧ c ≤ 'Z'

private def validIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isIdentStartChar c && cs.all isIdentChar

private def hasLineBreak (s : String) : Bool :=
  s.toList.any (fun c => c = '\n' || c = '\r')

private def isMacroUpperName (s : String) : Bool :=
  let cs := s.toList
  cs.any isUpperChar &&
    cs.all (fun c =>
      isUpperChar c || ('0' ≤ c ∧ c ≤ '9') || c = '_')

private def isSpaceChar (c : Char) : Bool :=
  c = ' ' || c = '\t' || c = '\n' || c = '\r' || c.toNat = 12

private def isBlankChar (c : Char) : Bool :=
  c = ' ' || c = '\t' || c = '\r' || c.toNat = 12

private def takeCharWhile (p : Char → Bool) : List Char → List Char × List Char
  | c :: cs =>
      if p c then
        let (pref, rem) := takeCharWhile p cs
        (c :: pref, rem)
      else ([], c :: cs)
  | [] => ([], [])

private def dropCharWhile (p : Char → Bool) (cs : List Char) : List Char :=
  (takeCharWhile p cs).2

private def countNewlines (cs : List Char) : Nat :=
  cs.foldl (fun n c => if c = '\n' then n + 1 else n) 0

private def trimChars (cs : List Char) : String :=
  let a := dropCharWhile isSpaceChar cs
  let b := dropCharWhile isSpaceChar a.reverse
  String.ofList b.reverse

private def leadingIdent (s : String) : String :=
  String.ofList (takeCharWhile isIdentChar s.toList).1

private def stripPrefix? (s pre : String) : Option String :=
  if s.startsWith pre then
    some (String.ofList (s.toList.drop pre.toList.length))
  else
    none

private def listPrefixOf (pre hay : List Char) : Bool :=
  match pre, hay with
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a = b && listPrefixOf as bs

private def suffixText (suf : String) : List Char := suf.toList

private partial def firstOccurrence (needle hay : List Char) (prefixRev : List Char) :
    Option (List Char × List Char) :=
  if listPrefixOf needle hay then
    some (prefixRev.reverse, hay.drop needle.length)
  else
    match hay with
    | [] => none
    | c :: cs => firstOccurrence needle cs (c :: prefixRev)

private def replicateNewlines : Nat → String
  | 0 => ""
  | n + 1 => "\n" ++ replicateNewlines n

/-! ## Refusal helpers -/

private def malformed {α : Type} (msg : String) : Except SliceError α :=
  .error { kind := .malformedInput, detail := "malformed input: " ++ msg }

private def macroFailure {α : Type} (kind : SliceErrorKind) (name detail : String) :
    Except SliceError α :=
  .error { kind := kind, name := name, detail := detail }

private def translateFailure (e : TranslateError) : SliceError :=
  { kind := .translateError, construct := e.construct, file := e.file,
    line := e.line, col := e.col, detail := "translate error: " ++ e.detail }

private def missingTypeError (e : TranslateError) (name : String) : SliceError :=
  { kind := .missingType, name := name, construct := e.construct, file := e.file,
    line := e.line, col := e.col, detail := s!"missing type '{name}'" }

private def missingLayoutError (e : TranslateError) (name : String) : SliceError :=
  { kind := .missingLayout, name := name, construct := e.construct, file := e.file,
    line := e.line, col := e.col,
    detail := s!"missing layout for struct '{name}'" }

private def missingMacroError (e : TranslateError) (name : String) : SliceError :=
  { kind := .missingMacro, name := name, construct := e.construct, file := e.file,
    line := e.line, col := e.col, detail := s!"missing macro '{name}'" }

private def missingFuncError (e : TranslateError) (name : String) : SliceError :=
  { kind := .missingFunction, name := name, construct := e.construct, file := e.file,
    line := e.line, col := e.col, detail := s!"missing function '{name}'" }

/-! ## Input validation -/

private def validateInputs (req : PinnedSliceRequest) : Except SliceError Unit := do
  if !validIdent req.entry then
    malformed s!"entry '{req.entry}' is not a C identifier"
  for t in req.inputs.types do
    if !validIdent t.name then
      malformed s!"type name '{t.name}' is not a C identifier"
    if t.underlying.isEmpty || hasLineBreak t.underlying then
      malformed s!"type '{t.name}' underlying spelling is empty or multiline"
  for m in req.inputs.macros do
    if !validIdent m.name then
      malformed s!"macro name '{m.name}' is not a C identifier"
    for p in m.params do
      if !validIdent p then
        malformed s!"macro '{m.name}' parameter '{p}' is not a C identifier"
    if hasLineBreak m.body then
      malformed s!"macro '{m.name}' body contains a newline"
  if req.mutation.original.isEmpty || req.mutation.replacement.isEmpty then
    malformed "mutation original and replacement must be non-empty"
  if hasLineBreak req.mutation.original || hasLineBreak req.mutation.replacement then
    malformed "mutation original and replacement must be single lines"
  pure ()

/-! ## Token-aware macro expansion -/

private partial def takeBlockComment : List Char → List Char × List Char
  | [] => ([], [])
  | '*' :: '/' :: rest => (['*', '/'], rest)
  | c :: rest =>
      let (body, rem) := takeBlockComment rest
      (c :: body, rem)

private partial def takeQuotedBody (quote : Char) : List Char → List Char × List Char
  | [] => ([], [])
  | '\\' :: c :: rest =>
      let (body, rem) := takeQuotedBody quote rest
      ('\\' :: c :: body, rem)
  | c :: rest =>
      if c = quote then
        ([c], rest)
      else
        let (body, rem) := takeQuotedBody quote rest
        (c :: body, rem)

private partial def parseMacroArgs (parenDepth bracketDepth braceDepth : Nat)
    (curRev : List Char) (argsRev : List String) (newlines : Nat) (cs : List Char) :
    Except SliceError (List String × List Char × Nat) :=
  match cs with
  | [] => malformed "unterminated macro call argument list"
  | c :: rest =>
    if c = ')' && parenDepth = 0 && bracketDepth = 0 && braceDepth = 0 then
      let trimmed := trimChars curRev.reverse
      let args :=
        if argsRev.isEmpty && trimmed.isEmpty then []
        else (trimmed :: argsRev).reverse
      .ok (args, rest, newlines)
    else if c = ',' && parenDepth = 0 && bracketDepth = 0 && braceDepth = 0 then
      let trimmed := trimChars curRev.reverse
      parseMacroArgs parenDepth bracketDepth braceDepth [] (trimmed :: argsRev)
        newlines rest
    else if c = '/' then
      match rest with
      | '/' :: _ =>
          let (body, rest') := takeCharWhile (fun ch => ch ≠ '\n') rest
          let chunk := c :: body
          parseMacroArgs parenDepth bracketDepth braceDepth
            (chunk.reverse ++ curRev) argsRev newlines rest'
      | '*' :: afterStar =>
          let (body, rest') := takeBlockComment afterStar
          let chunk := c :: '*' :: body
          parseMacroArgs parenDepth bracketDepth braceDepth
            (chunk.reverse ++ curRev) argsRev (newlines + countNewlines chunk) rest'
      | _ =>
          parseMacroArgs parenDepth bracketDepth braceDepth (c :: curRev)
            argsRev newlines rest
    else if c = '"' || c = '\'' then
      let (body, rest') := takeQuotedBody c rest
      let chunk := c :: body
      parseMacroArgs parenDepth bracketDepth braceDepth (chunk.reverse ++ curRev)
        argsRev (newlines + countNewlines chunk) rest'
    else if c = '(' then
      parseMacroArgs (parenDepth + 1) bracketDepth braceDepth (c :: curRev)
        argsRev newlines rest
    else if c = ')' then
      if parenDepth > 0 then
        parseMacroArgs (parenDepth - 1) bracketDepth braceDepth (c :: curRev)
          argsRev newlines rest
      else
        parseMacroArgs parenDepth bracketDepth braceDepth (c :: curRev)
          argsRev newlines rest
    else if c = '[' then
      parseMacroArgs parenDepth (bracketDepth + 1) braceDepth (c :: curRev)
        argsRev newlines rest
    else if c = ']' then
      let d := if bracketDepth > 0 then bracketDepth - 1 else bracketDepth
      parseMacroArgs parenDepth d braceDepth (c :: curRev) argsRev newlines rest
    else if c = '{' then
      parseMacroArgs parenDepth bracketDepth (braceDepth + 1) (c :: curRev)
        argsRev newlines rest
    else if c = '}' then
      let d := if braceDepth > 0 then braceDepth - 1 else braceDepth
      parseMacroArgs parenDepth bracketDepth d (c :: curRev) argsRev newlines rest
    else if c = '\n' then
      parseMacroArgs parenDepth bracketDepth braceDepth (c :: curRev)
        argsRev (newlines + 1) rest
    else
      parseMacroArgs parenDepth bracketDepth braceDepth (c :: curRev)
        argsRev newlines rest

private partial def substScan (pairs : List (String × String)) (cs : List Char)
    (acc : List Char) : List Char :=
  match cs with
  | [] => acc.reverse
  | c :: rest =>
    if c = '/' then
      match rest with
      | '/' :: _ =>
          let (body, rest') := takeCharWhile (fun ch => ch ≠ '\n') rest
          let chunk := c :: body
          substScan pairs rest' (chunk.reverse ++ acc)
      | '*' :: afterStar =>
          let (body, rest') := takeBlockComment afterStar
          let chunk := c :: '*' :: body
          substScan pairs rest' (chunk.reverse ++ acc)
      | _ => substScan pairs rest (c :: acc)
    else if c = '"' || c = '\'' then
      let (body, rest') := takeQuotedBody c rest
      let chunk := c :: body
      substScan pairs rest' (chunk.reverse ++ acc)
    else if isIdentStartChar c then
      let (tail, rest1) := takeCharWhile isIdentChar rest
      let name := String.ofList (c :: tail)
      match pairs.find? (fun p => p.1 = name) with
      | some p => substScan pairs rest1 (p.2.toList.reverse ++ acc)
      | none => substScan pairs rest1 ((c :: tail).reverse ++ acc)
    else
      substScan pairs rest (c :: acc)

private def substituteParams (pairs : List (String × String)) (body : String) : String :=
  String.ofList (substScan pairs body.toList [])

private partial def expandScan (macros : List SliceMacro) (active : List String)
    (cs : List Char) (acc : List Char) (lineStart : Bool) :
    Except SliceError (List Char) :=
  match cs with
  | [] => .ok acc.reverse
  | c :: rest =>
    if c = '/' then
      match rest with
      | '/' :: _ =>
          let (body, rest') := takeCharWhile (fun ch => ch ≠ '\n') rest
          let text := c :: body
          expandScan macros active rest' (text.reverse ++ acc) false
      | '*' :: afterStar =>
          let (body, rest') := takeBlockComment afterStar
          let text := c :: '*' :: body
          expandScan macros active rest' (text.reverse ++ acc) false
      | _ => expandScan macros active rest (c :: acc) false
    else if c = '"' || c = '\'' then
      let (body, rest') := takeQuotedBody c rest
      let text := c :: body
      expandScan macros active rest' (text.reverse ++ acc) false
    else if c = '#' && lineStart then
      let (body, rest') := takeCharWhile (fun ch => ch ≠ '\n') rest
      let text := c :: body
      expandScan macros active rest' (text.reverse ++ acc) false
    else if isIdentStartChar c then
      let (identTail, rest1) := takeCharWhile isIdentChar rest
      let name := String.ofList (c :: identTail)
      match macros.find? (fun m => m.name = name) with
      | none =>
          expandScan macros active rest1 ((c :: identTail).reverse ++ acc) false
      | some m =>
          if m.params.isEmpty then
            if active.any (fun a => a = name) then
              macroFailure .macroRecursive name s!"macro '{name}' expands recursively"
            else
              match expandScan macros (name :: active) m.body.toList [] false with
              | .error e => .error e
              | .ok expandedRev =>
                  expandScan macros active rest1 (expandedRev.reverse ++ acc) false
          else
            let (gap, afterGap) :=
              takeCharWhile (fun ch => ch = ' ' || ch = '\t' || ch = '\n' || ch = '\r')
                rest1
            match afterGap with
            | '(' :: afterParen =>
                if active.any (fun a => a = name) then
                  macroFailure .macroRecursive name s!"macro '{name}' expands recursively"
                else
                  match parseMacroArgs 0 0 0 [] [] 0 afterParen with
                  | .error e => .error e
                  | .ok (args, restAfter, argNl) =>
                      if args.length ≠ m.params.length then
                        macroFailure .macroArity name
                          s!"macro '{name}' expects {m.params.length} arguments, got {args.length}"
                      else
                        let pairs := m.params.zip args
                        let substituted := substituteParams pairs m.body
                        match expandScan macros (name :: active) substituted.toList [] false with
                        | .error e => .error e
                        | .ok expandedRev =>
                            let expanded := String.ofList expandedRev
                            let extraNl := countNewlines gap + argNl
                            let repl := expanded ++ replicateNewlines extraNl
                            expandScan macros active restAfter (repl.toList.reverse ++ acc) false
            | _ =>
                let gapHasNewline := gap.any (fun ch => ch = '\n')
                let emitted := (c :: identTail) ++ gap
                expandScan macros active afterGap (emitted.reverse ++ acc) gapHasNewline
    else if c = '\n' then
      expandScan macros active rest ('\n' :: acc) true
    else
      let nextLineStart :=
        if isBlankChar c then lineStart else false
      expandScan macros active rest (c :: acc) nextLineStart

private def expandText (macros : List SliceMacro) (text : String) :
    Except SliceError String := do
  let cs ← expandScan macros [] text.toList [] true
  pure (String.ofList cs)

/-! ## Translation refusal classification -/

private def structTagOutside? (detail : String) : Option String :=
  match stripPrefix? detail "struct tag " with
  | none => none
  | some rest =>
      let (idChars, tail) := takeCharWhile isIdentChar rest.toList
      if idChars.isEmpty then none
      else if listPrefixOf (suffixText " is outside the layout registry") tail then
        some (String.ofList idChars)
      else
        none

private def structOutside? (detail : String) : Option String :=
  match stripPrefix? detail "struct " with
  | none => none
  | some rest =>
      let (idChars, tail) := takeCharWhile isIdentChar rest.toList
      if idChars.isEmpty then none
      else if listPrefixOf (suffixText " is outside the layout registry") tail then
        some (String.ofList idChars)
      else
        none

private def unknownTypedefName? (detail : String) : Option String :=
  match stripPrefix? detail "unknown typedef " with
  | none => none
  | some rest =>
      let name := leadingIdent rest
      if name.isEmpty then none else some name

private def undefinedFunctionName? (detail : String) : Option String :=
  match stripPrefix? detail "call to undefined function " with
  | none => none
  | some rest =>
      let name := leadingIdent (String.ofList (dropCharWhile isSpaceChar rest.toList))
      if name.isEmpty then none else some name

private partial def cabsDirectName (d : direct_declarator) : Option String :=
  match d with
  | .DDecl_identifier _ id =>
      match id with
      | .Identifier _ s => some s
  | .DDecl_declarator (.Declarator _ d') => cabsDirectName d'
  | .DDecl_array d' _ => cabsDirectName d'
  | .DDecl_function d' _ => cabsDirectName d'

private partial def cabsDeclName (d : declarator) : Option String :=
  match d with
  | .Declarator _ d' => cabsDirectName d'

private partial def definedFuncNames (ds : List external_declaration) : List String :=
  match ds with
  | [] => []
  | d :: rest =>
      match d with
      | .EDecl_func (.FunDef _ _ _ decl _) =>
          match cabsDeclName decl with
          | some n => n :: definedFuncNames rest
          | none => definedFuncNames rest
      | _ => definedFuncNames rest

private def parseMarkerLine (s : String) : Option (Nat × Option String) :=
  let cs := s.toList
  let cs1 := dropCharWhile isBlankChar cs
  match cs1 with
  | '#' :: rest =>
      let rest1 := dropCharWhile isBlankChar rest
      let rest2 :=
        if listPrefixOf (suffixText "line") rest1 then rest1.drop 4 else rest1
      let rest3 := dropCharWhile isBlankChar rest2
      let (digits, tail) := takeCharWhile (fun c => '0' ≤ c ∧ c ≤ '9') rest3
      if digits.isEmpty then none
      else
        let num := digits.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0
        let tail1 := dropCharWhile isBlankChar tail
        let file? :=
          match tail1 with
          | '"' :: r =>
              let (fchars, _) := takeCharWhile (fun c => c ≠ '"') r
              some (String.ofList fchars)
          | _ => none
        some (num, file?)
  | _ => none

private partial def resolveLineLoop (lines : List String) (idx : Nat)
    (marker : Option (Nat × String × Nat)) (file : String) (line : Nat) :
    Option String :=
  match lines with
  | [] => none
  | l :: rest =>
      match parseMarkerLine l with
      | some (n, file?) =>
          let marker' :=
            if n = 0 then marker
            else
              let f :=
                match file?, marker with
                | some f', _ => f'
                | none, some (_, pf, _) => pf
                | none, none => ""
              some (idx, f, n)
          resolveLineLoop rest (idx + 1) marker' file line
      | none =>
          let hit :=
            match marker with
            | some (m, f, n) =>
                f = file && (if idx > m then n + (idx - m - 1) else n) = line
            | none => false
          if hit then some l else resolveLineLoop rest (idx + 1) marker file line

private def resolveLineText (assembled : String) (file : String) (line : Nat) :
    Option String :=
  resolveLineLoop (assembled.splitOn "\n") 1 none file line

private def trailingIdentOf (cs : List Char) : String :=
  let rev := cs.reverse
  let trimmed := dropCharWhile isBlankChar rev
  let (identRev, _) := takeCharWhile isIdentChar trimmed
  String.ofList identRev.reverse

private def calleeAt (lineText : String) (col : Nat) : Option String :=
  let cs := lineText.toList
  let idx := if col > 0 then col - 1 else 0
  match cs.drop idx with
  | '(' :: _ =>
      let name := trailingIdentOf (cs.take idx)
      if name.isEmpty then none else some name
  | c :: _ =>
      if isIdentStartChar c then
        let (idcs, _) := takeCharWhile isIdentChar (cs.drop idx)
        if idcs.isEmpty then none else some (String.ofList idcs)
      else
        none
  | [] =>
      let name := trailingIdentOf cs
      if name.isEmpty then none else some name

private def registryKnows (extern? : Option ExternRegistry) (name : String) : Bool :=
  match extern? with
  | some R => (R.lookup name).isSome
  | none => false

private def classifyCallError (extern? : Option ExternRegistry) (tu : translation_unit)
    (assembled : String) (e : TranslateError) : SliceError :=
  match resolveLineText assembled e.file e.line with
  | none => translateFailure e
  | some lineText =>
      match calleeAt lineText e.col with
      | none => translateFailure e
      | some name =>
          let isKnown :=
            (match libSig name with | some _ => true | none => false) ||
              (definedFuncNames (match tu with | .TUnit ds => ds)).any (fun n => n = name) ||
              registryKnows extern? name
          if isKnown then
            translateFailure e
          else if isMacroUpperName name then
            missingMacroError e name
          else
            missingFuncError e name

private def classifyTranslateError (extern? : Option ExternRegistry)
    (tu : translation_unit) (assembled : String) (e : TranslateError) : SliceError :=
  match e.kind with
  | .typeError =>
      if e.construct = "TSpec_name" then
        match unknownTypedefName? e.detail with
        | some name => missingTypeError e name
        | none => translateFailure e
      else if e.construct = "inferProgram" then
        match undefinedFunctionName? e.detail with
        | some name =>
            if registryKnows extern? name then
              translateFailure e
            else if isMacroUpperName name then missingMacroError e name
            else missingFuncError e name
        | none =>
            match structOutside? e.detail with
            | some name => missingLayoutError e name
            | none => translateFailure e
      else
        translateFailure e
  | .unsupportedConstruct =>
      if e.construct = "TSpec_struct" then
        match structTagOutside? e.detail with
        | some name => missingLayoutError e name
        | none => translateFailure e
      else if e.construct = "CabsEcall" then
        classifyCallError extern? tu assembled e
      else
        translateFailure e
  | .malformedUnit => translateFailure e

/-! ## Source assembly and reading -/

private def renderTypes (types : List SliceType) : String :=
  types.foldl (fun acc t => acc ++ "typedef " ++ t.underlying ++ " " ++ t.name ++ ";\n") ""

private def ensureTrailingNewline (s : String) : String :=
  if s.isEmpty then s else if s.endsWith "\n" then s else s ++ "\n"

private def assembleSource (req : PinnedSliceRequest) (raw : String) :
    Except SliceError String := do
  let preludeExpanded ← expandText req.inputs.macros req.inputs.prelude
  let projectionExpanded ← expandText req.inputs.macros raw
  let typesPart := renderTypes req.inputs.types
  pure <|
    "#line 1 \"<prelude>\"\n" ++ ensureTrailingNewline preludeExpanded ++
    "#line 1 \"<types>\"\n" ++ typesPart ++
    "#line 1 \"" ++ req.file ++ "\"\n" ++ projectionExpanded

private def processOnce (extern? : Option ExternRegistry) (req : PinnedSliceRequest)
    (raw : String) : Except SliceError Program := do
  let assembled ← assembleSource req raw
  let tu ←
    match Sealean.C.Frontend.Parser.parseUnit req.file assembled with
    | .ok tu => pure tu
    | .error e =>
        .error
          { kind := .parseError, construct := e.construct, file := e.file,
            line := e.line, col := e.col,
            detail := s!"parse error: {e.construct} at {e.file}:{e.line}:{e.col}" }
  let p ←
    match extern? with
    | none =>
        match Sealean.C.Frontend.Translate.translateUnitWith req.inputs.layout tu with
        | .ok p => pure p
        | .error e => .error (classifyTranslateError none tu assembled e)
    | some R =>
        match Sealean.C.Frontend.Translate.translateUnitWithExtern req.inputs.layout R tu with
        | .ok p => pure p
        | .error e => .error (classifyTranslateError (some R) tu assembled e)
  match p.lookup req.entry with
  | none =>
      .error
        { kind := .missingFunction, name := req.entry,
          detail := s!"missing function '{req.entry}'" }
  | some f =>
      let actual : List STy × STy := (f.params.map (·.2), f.ret)
      if actual = req.sig then
        pure p
      else
        .error
          { kind := .wrongSignature, name := req.entry,
            detail :=
              s!"wrong signature for entry '{req.entry}': got {sliceSigText actual}, expected {sliceSigText req.sig}" }

private def applyMutationOnce (src : String) (old replacement : String) :
    Except SliceError String :=
  let oldCs := old.toList
  match firstOccurrence oldCs src.toList [] with
  | none =>
      .error
        { kind := .mutationNotApplied,
          detail := s!"mutation did not apply: '{old}' not found" }
  | some (before, after) =>
      match firstOccurrence oldCs after [] with
      | some _ =>
          .error
            { kind := .mutationAmbiguous,
              detail := s!"mutation is ambiguous: '{old}' occurs more than once" }
      | none =>
          pure (String.ofList before ++ replacement ++ String.ofList after)

private def readPinnedSliceCore (extern? : Option ExternRegistry)
    (req : PinnedSliceRequest) : Except SliceError PinnedSliceResult := do
  validateInputs req
  let mutatedRaw ←
    applyMutationOnce req.src req.mutation.original req.mutation.replacement
  let program ← processOnce extern? req req.src
  let mutant ← processOnce extern? req mutatedRaw
  if program = mutant then
    .error
      { kind := .mutationNoChange,
        detail := "mutation did not change the emitted program" }
  else
    pure { program := program, mutant := mutant }

/-- Read the original projection and its required one-line mutation through the
existing frontend under the supplied layout registry. Both the original and
mutated sources are assembled with the explicit prelude and typedefs, macro
expanded, parsed, translated, and checked; refusals are classified by kind with
deterministic text. -/
def readPinnedSlice (req : PinnedSliceRequest) : Except SliceError PinnedSliceResult :=
  readPinnedSliceCore none req

/-- Read the original projection and its required one-line mutation through the
frontend under the supplied layout registry and extern contract registry.
Calls to names the registry declares translate as extern calls and are checked
under that registry; refusals keep the same classification. -/
def readPinnedSliceWithExtern (R : ExternRegistry) (req : PinnedSliceRequest) :
    Except SliceError PinnedSliceResult :=
  readPinnedSliceCore (some R) req

/-! ## The `pinnedSliceProgram` command -/

private def pinnedSliceSigTy : Lean.Expr :=
  mkApp2 (mkConst ``Prod [0, 0])
    (mkApp (mkConst ``List [0]) (mkConst ``STy))
    (mkConst ``STy)

private unsafe def pinnedSliceEvalTermUnsafe (α : Type) (ty : Lean.Expr) (stx : Syntax) :
    TermElabM (Lean.Expr × α) := do
  let e ← Term.elabTermEnsuringType stx (some ty)
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if (← Term.logUnassignedUsingErrorInfos (← getMVars e)) then throwAbortTerm
  let v ← Meta.evalExpr α ty e
  pure (e, v)

@[implemented_by pinnedSliceEvalTermUnsafe]
private opaque pinnedSliceEvalTerm (α : Type) (ty : Lean.Expr) (stx : Syntax) :
    TermElabM (Lean.Expr × α) :=
  throwError "pinnedSliceProgram: term evaluation is unavailable"

private def suffixName (n : Name) (suffix : String) : Name :=
  match n with
  | .str p s => .str p (s ++ suffix)
  | _ => Name.mkSimple (n.toString ++ suffix)

private def addProgramDef (name : Name) (p : Program) : CommandElabM Unit := do
  liftCoreM <| Lean.addAndCompile (.defnDecl
    { name := name, levelParams := [], type := mkConst ``Program,
      value := emitProgramExpr p, hints := .abbrev, safety := .safe })

private def addCheckedProgram (raw : Name) (layoutExpr : Lean.Expr) (name : Name)
    (p : Program) : CommandElabM Unit := do
  addProgramDef name p
  let nameConst := mkConst name
  let verdict := mkApp2 (mkConst ``checkProgramWith) layoutExpr nameConst
  let reduces ← liftTermElabM do
    withTransparency .all (isDefEq verdict (mkConst ``true))
  unless reduces do
    throwError "pinnedSliceProgram {raw}: checkProgramWith verdict does not reduce to true"
  let checkType ← liftTermElabM (mkEq verdict (mkConst ``true))
  let checkProof ← liftTermElabM (mkEqRefl (mkConst ``true))
  liftCoreM <| addDecl (.thmDecl
    { name := suffixName name "_check", levelParams := [], type := checkType,
      value := checkProof })
  let typedType := mkApp2 (mkConst ``ProgramTypingWith) layoutExpr nameConst
  let typedProof := mkApp3 (mkConst ``checkProgramWith_sound) layoutExpr nameConst checkProof
  liftCoreM <| addDecl (.thmDecl
    { name := suffixName name "_typed", levelParams := [], type := typedType,
      value := typedProof })

private def addCheckedProgramWithExtern (raw : Name) (layoutExpr externExpr : Lean.Expr)
    (name : Name) (p : Program) : CommandElabM Unit := do
  addProgramDef name p
  let nameConst := mkConst name
  let verdict :=
    mkApp3 (mkConst ``checkProgramWithExtern) layoutExpr externExpr nameConst
  let okUnit :=
    mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``String) (mkConst ``Unit)
      (mkConst ``Unit.unit)
  let reduces ← liftTermElabM do
    withTransparency .all (isDefEq verdict okUnit)
  unless reduces do
    throwError "pinnedSliceProgramWithExtern {raw}: checkProgramWithExtern verdict does not reduce to .ok ()"
  let checkType ← liftTermElabM (mkEq verdict okUnit)
  let checkProof ← liftTermElabM (mkEqRefl okUnit)
  liftCoreM <| addDecl (.thmDecl
    { name := suffixName name "_check", levelParams := [], type := checkType,
      value := checkProof })
  let typedType :=
    mkApp3 (mkConst ``ProgramTypingWithExtern) layoutExpr externExpr nameConst
  let typedProof :=
    mkApp4 (mkConst ``checkProgramWithExtern_sound) layoutExpr externExpr nameConst
      checkProof
  liftCoreM <| addDecl (.thmDecl
    { name := suffixName name "_typed", levelParams := [], type := typedType,
      value := typedProof })

private def addMutationTheorem (progName mutantName mutationName : Name) :
    CommandElabM Unit := do
  let eqExpr ← liftTermElabM (mkEq (mkConst progName) (mkConst mutantName))
  let prop := mkApp (mkConst ``Not) eqExpr
  let proof ← liftTermElabM do
    let inst ← Meta.synthInstance (mkApp (mkConst ``Decidable) prop)
    let h ← mkEqRefl (mkConst ``true)
    let e := mkApp3 (mkConst ``of_decide_eq_true) prop inst h
    pure e
  liftCoreM <| addDecl (.thmDecl
    { name := mutationName, levelParams := [], type := prop, value := proof })

private def runPinnedSliceProgram (nm : Syntax) (entryTerm sigTerm preludeTerm
    typesTerm macrosTerm layoutTerm mutationTerm srcTerm : Syntax) : CommandElabM Unit := do
  let raw := nm.getId
  let ns ← getCurrNamespace
  let progName := Name.appendCore ns raw
  let mutantName := suffixName progName "_mutant"
  let mutationName := suffixName progName "_mutation"
  let eval (α : Type) (ty : Lean.Expr) (stx : Syntax) : CommandElabM (Lean.Expr × α) := do
    try
      liftTermElabM do pinnedSliceEvalTerm α ty stx
    catch ex =>
      throwError "pinnedSliceProgram {raw}: {ex.toMessageData}"
  let (_, entry) ← eval String (mkConst ``String) entryTerm
  let (_, sig) ← eval (List STy × STy) pinnedSliceSigTy sigTerm
  let (_, prelude) ← eval String (mkConst ``String) preludeTerm
  let (_, types) ←
    eval (List SliceType) (mkApp (mkConst ``List [0]) (mkConst ``SliceType)) typesTerm
  let (_, macros) ←
    eval (List SliceMacro) (mkApp (mkConst ``List [0]) (mkConst ``SliceMacro)) macrosTerm
  let (layoutExpr, layout) ← eval LayoutRegistry (mkConst ``LayoutRegistry) layoutTerm
  let (_, mutation) ← eval SliceMutation (mkConst ``SliceMutation) mutationTerm
  let (_, src) ← eval String (mkConst ``String) srcTerm
  let req : PinnedSliceRequest :=
    { entry := entry, sig := sig,
      inputs := SliceInputs.mk prelude types macros layout,
      mutation := mutation, file := "<slice>", src := src }
  let result ←
    match readPinnedSlice req with
    | .ok r => pure r
    | .error e => throwError "pinnedSliceProgram {raw}: {e.detail}"
  addCheckedProgram raw layoutExpr progName result.program
  addCheckedProgram raw layoutExpr mutantName result.mutant
  addMutationTheorem progName mutantName mutationName

private def runPinnedSliceProgramWithExtern (nm : Syntax) (entryTerm sigTerm preludeTerm
    typesTerm macrosTerm layoutTerm externTerm mutationTerm srcTerm : Syntax) :
    CommandElabM Unit := do
  let raw := nm.getId
  let ns ← getCurrNamespace
  let progName := Name.appendCore ns raw
  let mutantName := suffixName progName "_mutant"
  let mutationName := suffixName progName "_mutation"
  let eval (α : Type) (ty : Lean.Expr) (stx : Syntax) : CommandElabM (Lean.Expr × α) := do
    try
      liftTermElabM do pinnedSliceEvalTerm α ty stx
    catch ex =>
      throwError "pinnedSliceProgramWithExtern {raw}: {ex.toMessageData}"
  let (_, entry) ← eval String (mkConst ``String) entryTerm
  let (_, sig) ← eval (List STy × STy) pinnedSliceSigTy sigTerm
  let (_, prelude) ← eval String (mkConst ``String) preludeTerm
  let (_, types) ←
    eval (List SliceType) (mkApp (mkConst ``List [0]) (mkConst ``SliceType)) typesTerm
  let (_, macros) ←
    eval (List SliceMacro) (mkApp (mkConst ``List [0]) (mkConst ``SliceMacro)) macrosTerm
  let (layoutExpr, layout) ← eval LayoutRegistry (mkConst ``LayoutRegistry) layoutTerm
  let (externExpr, extern) ←
    eval ExternRegistry (mkConst ``ExternRegistry) externTerm
  let (_, mutation) ← eval SliceMutation (mkConst ``SliceMutation) mutationTerm
  let (_, src) ← eval String (mkConst ``String) srcTerm
  let req : PinnedSliceRequest :=
    { entry := entry, sig := sig,
      inputs := SliceInputs.mk prelude types macros layout,
      mutation := mutation, file := "<slice>", src := src }
  let result ←
    match readPinnedSliceWithExtern extern req with
    | .ok r => pure r
    | .error e => throwError "pinnedSliceProgramWithExtern {raw}: {e.detail}"
  addCheckedProgramWithExtern raw layoutExpr externExpr progName result.program
  addCheckedProgramWithExtern raw layoutExpr externExpr mutantName result.mutant
  addMutationTheorem progName mutantName mutationName

elab "pinnedSliceProgramWithExtern " nm:ident
    "(" entryKey:ident " := " entryTerm:term ")"
    "(" sigKey:ident " := " sigTerm:term ")"
    "(" preludeKey:ident " := " preludeTerm:term ")"
    "(" typesKey:ident " := " typesTerm:term ")"
    "(" macrosKey:ident " := " macrosTerm:term ")"
    "(" layoutKey:ident " := " layoutTerm:term ")"
    "(" externKey:ident " := " externTerm:term ")"
    "(" mutationKey:ident " := " mutationTerm:term ")"
    "(" srcKey:ident " := " srcTerm:term ")" : command => do
  let checkKey (k : Syntax) (want : String) : CommandElabM Unit := do
    unless k.getId.toString == want do
      throwError "pinnedSliceProgramWithExtern {nm.getId}: expected input '{want}', got '{k.getId}'"
  checkKey entryKey "entry"
  checkKey sigKey "sig"
  checkKey preludeKey "prelude"
  checkKey typesKey "types"
  checkKey macrosKey "macros"
  checkKey layoutKey "layout"
  checkKey externKey "extern"
  checkKey mutationKey "mutation"
  checkKey srcKey "src"
  runPinnedSliceProgramWithExtern nm entryTerm sigTerm preludeTerm typesTerm macrosTerm
    layoutTerm externTerm mutationTerm srcTerm

elab "pinnedSliceProgram " nm:ident
    "(" entryKey:ident " := " entryTerm:term ")"
    "(" sigKey:ident " := " sigTerm:term ")"
    "(" preludeKey:ident " := " preludeTerm:term ")"
    "(" typesKey:ident " := " typesTerm:term ")"
    "(" macrosKey:ident " := " macrosTerm:term ")"
    "(" layoutKey:ident " := " layoutTerm:term ")"
    "(" mutationKey:ident " := " mutationTerm:term ")"
    "(" srcKey:ident " := " srcTerm:term ")" : command => do
  let checkKey (k : Syntax) (want : String) : CommandElabM Unit := do
    unless k.getId.toString == want do
      throwError "pinnedSliceProgram {nm.getId}: expected input '{want}', got '{k.getId}'"
  checkKey entryKey "entry"
  checkKey sigKey "sig"
  checkKey preludeKey "prelude"
  checkKey typesKey "types"
  checkKey macrosKey "macros"
  checkKey layoutKey "layout"
  checkKey mutationKey "mutation"
  checkKey srcKey "src"
  runPinnedSliceProgram nm entryTerm sigTerm preludeTerm typesTerm macrosTerm
    layoutTerm mutationTerm srcTerm

end Sealean.C.Source
