/-
The concrete shipped source program: the reader that derives it from the pinned
bytes, the projections downstream proof work reads, the census that makes a
changed line observable in the kernel, and the typing verdict.

The reader is this module's trusted machinery. `emitProgram` tokenises
`c/json_parser.c` and `c/json_parser.h` (the caller passes their bytes with
`include_str`), expands the header, parses the admitted subset into the untyped
forms of `Sealean.C.Source.Typing`, and annotates it with that module's typing
algorithm. The `sourceProgram` command then adds `shippedProgram` as a
reducible definition whose value is the literal `Program` term, so a changed
byte changes the term and the kernel checks the term, not the reader.

Two things are checked rather than trusted. `checkProgram`'s verdict on the
emitted term is a kernel fact (`shippedProgram_typed_check`), so the type
annotations the reader chose must satisfy the judgment. The census
(`shippedProgram_census`) is a set of `Bool` predicates over the emitted term
that `decide` proves, so a load-bearing line changing shape fails the build.
The reader itself refuses rather than guesses: an unadmitted construct, a
missing include guard or `<stdint.h>`, a missing `json_parser.h` include and a
header/definition disagreement are elaboration errors. Header macros are
recorded by name and never expanded, so a macro name in a body is read as an
ordinary identifier.

What remains trusted for production is tokenising, parsing and term
construction; their binding to the pinned bytes is the digest-and-line pin in
`tools/check_parser_source.sh` plus the elaboration-time `include_str` read.
`tools/check_parser_source.sh --gate` re-elaborates this module together with
`SourceSemantics.lean` and the source-body modules, so a cached `Program.olean`
cannot stand in for the pinned bytes; the C file itself is still not tracked by
`lake build`. `tools/check_parser_source.sh --negative` copies this module over
a mutated store line and requires
`sourceProgram: the reader no longer distinguishes a changed body line`.
-/

import Lean
import Sealean.C.Source.Syntax
import Sealean.C.Source.Typing

open Lean Elab Command

namespace Sealean.C.Source

/-! ## Tokens -/

/-- A token of the admitted subset. -/
private inductive Tok where
  | ident (s : String)
  | num (n : Nat)
  | sym (s : String)
  | eof
deriving DecidableEq, Repr, Inhabited

private def strOf (cs : List Char) : String :=
  cs.foldl (fun s c => s.push c) ""

private def trimChars (cs : List Char) : List Char :=
  let l := cs.dropWhile Char.isWhitespace
  (l.reverse.dropWhile Char.isWhitespace).reverse

/-- Remove comments from one line, tracking whether a block comment is open; a
comment becomes a space so the code on either side cannot merge. -/
private partial def stripComments (inBlock : Bool) : List Char → List Char → Bool × List Char
  | [], acc => (inBlock, acc.reverse)
  | '*' :: '/' :: rest, acc =>
      if inBlock then stripComments false rest (' ' :: acc)
      else stripComments false rest ('/' :: '*' :: acc)
  | '/' :: '*' :: rest, acc =>
      if inBlock then stripComments true rest acc
      else stripComments true rest (' ' :: acc)
  | '/' :: '/' :: rest, acc =>
      if inBlock then stripComments true rest acc
      else (false, acc.reverse)
  | c :: rest, acc =>
      if inBlock then stripComments true rest acc
      else stripComments false rest (c :: acc)

private partial def takeIdent (acc : String) : List Char → String × List Char
  | [] => (acc, [])
  | c :: rest =>
      if c.isAlphanum || c = '_' then takeIdent (acc.push c) rest else (acc, c :: rest)

private partial def takeNumber (n : Nat) : List Char → Nat × List Char
  | [] => (n, [])
  | c :: rest =>
      if c.isDigit then takeNumber (n * 10 + (c.toNat - '0'.toNat)) rest else (n, c :: rest)

private partial def takeUntil (stop : Char) (acc : String) : List Char → String × List Char
  | [] => (acc, [])
  | c :: rest => if c = stop then (acc, rest) else takeUntil stop (acc.push c) rest

private def twoCharOp : Char → Char → Option String
  | '=', '=' => some "=="
  | '!', '=' => some "!="
  | '<', '=' => some "<="
  | '>', '=' => some ">="
  | '&', '&' => some "&&"
  | '|', '|' => some "||"
  | _, _ => none

private def unsupportedPair : Char → Char → Bool
  | '<', '<' | '>', '>' | '+', '+' | '-', '-' | '+', '=' | '-', '='
  | '*', '=' | '/', '=' | '%', '=' | '&', '=' | '|', '=' | '^', '='
  | '-', '>' => true
  | _, _ => false

private def singleSym : Char → Bool
  | '+' | '-' | '*' | '/' | '%' | '!' | '<' | '>' | '=' | ';' | ',' | '(' | ')'
  | '{' | '}' | '[' | ']' | '?' | ':' => true
  | _ => false

/-- Tokenise one line of code. -/
private partial def tokenizeChars : List Char → Except String (List Tok)
  | [] => .ok []
  | c :: rest =>
      if c.isWhitespace then tokenizeChars rest
      else if c.isAlpha || c = '_' then do
        let (s, rest') := takeIdent "" (c :: rest)
        let ts ← tokenizeChars rest'
        pure (.ident s :: ts)
      else if c.isDigit then do
        let (n, rest') := takeNumber 0 (c :: rest)
        let _ ← (match rest' with
          | d :: _ =>
              if d.isAlphanum || d = '_' then
                .error s!"unsupported numeric literal in '{strOf (c :: rest)}'"
              else pure ()
          | [] => pure ())
        let ts ← tokenizeChars rest'
        pure (.num n :: ts)
      else
        match rest with
        | c2 :: rest' =>
            match twoCharOp c c2 with
            | some s => do
                let ts ← tokenizeChars rest'
                pure (.sym s :: ts)
            | none =>
                if unsupportedPair c c2 then .error s!"unsupported operator '{strOf [c, c2]}'"
                else if singleSym c then do
                  let ts ← tokenizeChars (c2 :: rest')
                  pure (.sym (strOf [c]) :: ts)
                else .error s!"unsupported character '{c}'"
        | [] =>
            if singleSym c then pure [.sym (strOf [c])]
            else .error s!"unsupported character '{c}'"

/-! ## The header and the translation unit -/

/-- The admitted C types, with `const` dropped. -/
private inductive CType where
  | cvoid
  | u8
  | u64
  | cint
  | clong
  | ptr (t : CType)
deriving DecidableEq, Repr

private def CType.toSTy : CType → STy
  | .cvoid => .void
  | .u8 => .u8
  | .u64 => .u64
  | .cint => .int
  | .clong => .long
  | .ptr t => .ptr t.toSTy

/-- A top-level prototype. -/
private structure CDecl where
  name : String
  ret : CType
  params : List (String × CType)

/-- The header model: include guard, macros, includes, prototypes. -/
private structure HeaderModel where
  guard : Option String
  macros : List (String × String)
  includes : List String
  decls : List CDecl
  closed : Bool

private def includeSpec : List Char → Except String String
  | '"' :: rest =>
      let (nm, _) := takeUntil '"' "" rest
      if nm.isEmpty then .error "empty #include name" else .ok nm
  | '<' :: rest =>
      let (nm, _) := takeUntil '>' "" rest
      if nm.isEmpty then .error "empty #include name" else .ok nm
  | _ => .error "malformed #include"

private def headerDirective (t : List Char) (hm : HeaderModel) : Except String HeaderModel :=
  let s := strOf t
  if s.startsWith "#ifndef" then
    if hm.guard.isSome then .error "duplicate #ifndef"
    else .ok { hm with guard := some (strOf (trimChars (t.drop 7))) }
  else if s.startsWith "#define" then
    let rest := trimChars (t.drop 7)
    if rest.isEmpty then .error "malformed #define"
    else
      let w := rest.takeWhile (fun c => !c.isWhitespace)
      let name := strOf w
      let body := strOf (trimChars (rest.drop w.length))
      if body.isEmpty then
        match hm.guard with
        | some g =>
            if g = name then .ok hm
            else .error s!"#define {name} disagrees with #ifndef {g}"
        | none => .error "#define without #ifndef"
      else .ok { hm with macros := hm.macros ++ [(name, body)] }
  else if s.startsWith "#include" then do
    let nm ← includeSpec (trimChars (t.drop 8))
    pure { hm with includes := hm.includes ++ [nm] }
  else if s.startsWith "#endif" then
    if hm.closed then .error "duplicate #endif" else .ok { hm with closed := true }
  else .error s!"unsupported preprocessor directive: {s}"

/-- Scan the header: directives plus the prototype code. -/
private partial def scanHeader : List String → Bool → HeaderModel → List Tok →
    Except String (HeaderModel × List Tok)
  | [], _, hm, toks => .ok (hm, toks)
  | line :: rest, inBlock, hm, toks =>
      let (inBlock', chars) := stripComments inBlock line.toList []
      let t := trimChars chars
      if t.isEmpty then scanHeader rest inBlock' hm toks
      else
        match t with
        | '#' :: _ => do
            let hm' ← headerDirective t hm
            scanHeader rest inBlock' hm' toks
        | _ => do
            let ts ← tokenizeChars chars
            scanHeader rest inBlock' hm (toks ++ ts)

/-- Scan the translation unit: quoted includes plus the function code. -/
private partial def scanTU : List String → Bool → List String → List Tok →
    Except String (List String × List Tok)
  | [], _, incs, toks => .ok (incs, toks)
  | line :: rest, inBlock, incs, toks =>
      let (inBlock', chars) := stripComments inBlock line.toList []
      let t := trimChars chars
      if t.isEmpty then scanTU rest inBlock' incs toks
      else
        match t with
        | '#' :: _ =>
            let s := strOf t
            if s.startsWith "#include" then do
              let nm ← includeSpec (trimChars (t.drop 8))
              scanTU rest inBlock' (incs ++ [nm]) toks
            else .error s!"translation unit: unsupported preprocessor directive: {s}"
        | _ => do
            let ts ← tokenizeChars chars
            scanTU rest inBlock' incs (toks ++ ts)

/-! ## The untyped C syntax the parser builds -/

/-- The untyped expressions the parser builds, before annotation. -/
private inductive CExpr where
  | num (n : Nat)
  | var (s : String)
  | arith (op : SArithOp) (a b : CExpr)
  | cmp (op : SCmpOp) (a b : CExpr)
  | land (a b : CExpr)
  | lor (a b : CExpr)
  | un (op : SUnOp) (a : CExpr)
  | index (a i : CExpr)
  | cond (c a b : CExpr)
deriving Repr

private def CExpr.toU : CExpr → UExpr
  | .num n => .num n
  | .var s => .var s
  | .arith op a b => .arith op a.toU b.toU
  | .cmp op a b => .cmp op a.toU b.toU
  | .land a b => .land a.toU b.toU
  | .lor a b => .lor a.toU b.toU
  | .un op a => .un op a.toU
  | .index a i => .index a.toU i.toU
  | .cond c a b => .cond c.toU a.toU b.toU

/-- An untyped function definition. -/
private structure CFunc where
  name : String
  ret : CType
  params : List (String × CType)
  body : List UStmt

/-- A right-nested sequence of the statements a compound statement or a body
holds; the empty one is `skip`. -/
private def seqOf : List UStmt → UStmt
  | [] => .skip
  | [s] => s
  | s :: rest => .seq s (seqOf rest)

/-! ## Parser -/

private structure PState where
  toks : Array Tok
  pos : Nat

private abbrev PM := StateT PState (Except String)

private def peek : PM Tok := do
  let s ← get
  match s.toks[s.pos]? with
  | some t => pure t
  | none => pure .eof

private def peekAt (n : Nat) : PM Tok := do
  let s ← get
  match s.toks[s.pos + n]? with
  | some t => pure t
  | none => pure .eof

private def advance : PM Unit :=
  modify fun s => { s with pos := s.pos + 1 }

private def tokAt (a : Array Tok) (i : Nat) : Tok :=
  match a[i]? with
  | some t => t
  | none => .eof

private def fail (msg : String) : PM α := do
  let s ← get
  let ctx := [tokAt s.toks s.pos, tokAt s.toks (s.pos + 1), tokAt s.toks (s.pos + 2)]
  throw s!"at token {s.pos}: {msg} (next: {repr ctx})"

private def expectSym (x : String) : PM Unit := do
  let t ← peek
  match t with
  | .sym s => if s = x then advance else fail s!"expected '{x}', got '{s}'"
  | _ => fail s!"expected '{x}', got {repr t}"

private def acceptSym (x : String) : PM Bool := do
  let t ← peek
  match t with
  | .sym s =>
      if s = x then do
        advance
        pure true
      else pure false
  | _ => pure false

private def acceptIdent (x : String) : PM Bool := do
  let t ← peek
  match t with
  | .ident s =>
      if s = x then do
        advance
        pure true
      else pure false
  | _ => pure false

private def parseIdent : PM String := do
  let t ← peek
  match t with
  | .ident s => do
      advance
      pure s
  | _ => fail s!"expected an identifier, got {repr t}"

private def isTypeStart : Tok → Bool
  | .ident "const" => true
  | .ident "uint8_t" => true
  | .ident "uint64_t" => true
  | .ident "int" => true
  | .ident "long" => true
  | .ident "void" => true
  | _ => false

private def parseCType : PM CType := do
  let t ← peek
  if t = .ident "const" then advance else pure ()
  let t ← peek
  let base ← match t with
    | .ident "uint8_t" => do
        advance
        pure CType.u8
    | .ident "uint64_t" => do
        advance
        pure CType.u64
    | .ident "int" => do
        advance
        pure CType.cint
    | .ident "long" => do
        advance
        pure CType.clong
    | .ident "void" => do
        advance
        pure CType.cvoid
    | _ => fail s!"unsupported type: {repr t}"
  let star ← acceptSym "*"
  if star then do
    let star2 ← acceptSym "*"
    if star2 then fail "pointer-to-pointer is not admitted" else pure (.ptr base)
  else pure base

mutual

private partial def parseTernary : PM CExpr := do
  let c ← parseOr
  let q ← acceptSym "?"
  if q then do
    let a ← parseTernary
    expectSym ":"
    let b ← parseTernary
    pure (.cond c a b)
  else pure c

private partial def parseOr : PM CExpr := do
  let l ← parseAnd
  parseOrAux l

private partial def parseOrAux (left : CExpr) : PM CExpr := do
  let more ← acceptSym "||"
  if more then do
    let r ← parseAnd
    parseOrAux (.lor left r)
  else pure left

private partial def parseAnd : PM CExpr := do
  let l ← parseEq
  parseAndAux l

private partial def parseAndAux (left : CExpr) : PM CExpr := do
  let more ← acceptSym "&&"
  if more then do
    let r ← parseEq
    parseAndAux (.land left r)
  else pure left

private partial def parseEq : PM CExpr := do
  let l ← parseRel
  parseEqAux l

private partial def parseEqAux (left : CExpr) : PM CExpr := do
  let t ← peek
  match t with
  | .sym "==" => do
      advance
      let r ← parseRel
      parseEqAux (.cmp .eq left r)
  | .sym "!=" => do
      advance
      let r ← parseRel
      parseEqAux (.cmp .ne left r)
  | _ => pure left

private partial def parseRel : PM CExpr := do
  let l ← parseAdd
  parseRelAux l

private partial def parseRelAux (left : CExpr) : PM CExpr := do
  let t ← peek
  match t with
  | .sym "<" => do
      advance
      let r ← parseAdd
      parseRelAux (.cmp .lt left r)
  | .sym "<=" => do
      advance
      let r ← parseAdd
      parseRelAux (.cmp .le left r)
  | .sym ">" => do
      advance
      let r ← parseAdd
      parseRelAux (.cmp .gt left r)
  | .sym ">=" => do
      advance
      let r ← parseAdd
      parseRelAux (.cmp .ge left r)
  | _ => pure left

private partial def parseAdd : PM CExpr := do
  let l ← parseMul
  parseAddAux l

private partial def parseAddAux (left : CExpr) : PM CExpr := do
  let t ← peek
  match t with
  | .sym "+" => do
      advance
      let r ← parseMul
      parseAddAux (.arith .add left r)
  | .sym "-" => do
      advance
      let r ← parseMul
      parseAddAux (.arith .sub left r)
  | _ => pure left

private partial def parseMul : PM CExpr := do
  let l ← parseUnary
  parseMulAux l

private partial def parseMulAux (left : CExpr) : PM CExpr := do
  let t ← peek
  match t with
  | .sym "*" => do
      advance
      let r ← parseUnary
      parseMulAux (.arith .mul left r)
  | .sym "/" => do
      advance
      let r ← parseUnary
      parseMulAux (.arith .div left r)
  | .sym "%" => do
      advance
      let r ← parseUnary
      parseMulAux (.arith .mod left r)
  | _ => pure left

private partial def parseUnary : PM CExpr := do
  let t ← peek
  match t with
  | .sym "!" => do
      advance
      pure (.un .not (← parseUnary))
  | .sym "-" => do
      advance
      pure (.un .neg (← parseUnary))
  | .sym "+" => do
      advance
      parseUnary
  | _ => parsePostfix

private partial def parsePostfix : PM CExpr := do
  let prim ← parsePrimary
  parsePostfixAux prim

private partial def parsePostfixAux (e : CExpr) : PM CExpr := do
  let t ← peek
  match t with
  | .sym "[" => do
      advance
      let i ← parseTernary
      expectSym "]"
      parsePostfixAux (.index e i)
  | _ => pure e

private partial def parseArgs : PM (List CExpr) := do
  let t ← peek
  match t with
  | .sym ")" => pure []
  | _ => do
      let a ← parseTernary
      let rest ← parseArgsAux
      pure (a :: rest)

private partial def parseArgsAux : PM (List CExpr) := do
  let more ← acceptSym ","
  if more then do
    let a ← parseTernary
    let rest ← parseArgsAux
    pure (a :: rest)
  else pure []

private partial def parsePrimary : PM CExpr := do
  let t ← peek
  match t with
  | .num n => do
      advance
      pure (.num n)
  | .ident s => do
      advance
      pure (.var s)
  | .sym "(" => do
      advance
      let e ← parseTernary
      expectSym ")"
      pure e
  | _ => fail s!"expected an expression, got {repr t}"

end

/-- A declaration: a type, a name, an initializer and a semicolon. -/
private def parseDecl : PM UStmt := do
  let ty ← parseCType
  let name ← parseIdent
  expectSym "="
  let init ← parseTernary
  expectSym ";"
  pure (.decl name ty.toSTy init.toU)

mutual

/-- Parse one statement. `top` marks the function body's own statement list,
the only place a declaration is admitted; a nested compound statement or a
branch body passes `false`, so a declaration there is an error rather than a
silently function-scoped binding. -/
private partial def parseStmt (top : Bool) : PM UStmt := do
  let t ← peek
  match t with
  | .sym "{" => do
      advance
      let ss ← parseStmts false
      expectSym "}"
      pure (seqOf ss)
  | .ident "while" => do
      advance
      expectSym "("
      let c ← parseTernary
      expectSym ")"
      let b ← parseStmt false
      pure (.loop c.toU b)
  | .ident "if" => do
      advance
      expectSym "("
      let c ← parseTernary
      expectSym ")"
      let th ← parseStmt false
      let hasElse ← acceptIdent "else"
      let el ← (if hasElse then parseStmt false else pure .skip)
      pure (.ite c.toU th el)
  | .ident "return" => do
      advance
      let e ← (match (← peek) with
        | .sym ";" => pure none
        | _ => some <$> parseTernary)
      expectSym ";"
      pure (.ret (e.map CExpr.toU))
  | t =>
      if isTypeStart t then
        if top then parseDecl
        else fail "a declaration in a nested block is not admitted"
      else parseAssign

private partial def parseAssign : PM UStmt := do
  let lhs ← parseTernary
  expectSym "="
  match (← peek), (← peekAt 1) with
  | .ident f, .sym "(" => do
      advance
      expectSym "("
      let args ← parseArgs
      expectSym ")"
      expectSym ";"
      match lhs with
      | .var x => pure (.call f (args.map CExpr.toU) (some x))
      | _ => fail "a call's destination is not a variable"
  | _, _ => do
      let rhs ← parseTernary
      expectSym ";"
      match lhs with
      | .var x => pure (.assign (.var x) rhs.toU)
      | .index a i => pure (.assign (.index a.toU i.toU) rhs.toU)
      | _ => fail "assignment target is not a variable or an index"

private partial def parseStmts (top : Bool) : PM (List UStmt) := do
  let t ← peek
  match t with
  | .sym "}" => pure []
  | .eof => pure []
  | _ => do
      let s ← parseStmt top
      let rest ← parseStmts top
      pure (s :: rest)

end

private def parseParam : PM (String × CType) := do
  let ty ← parseCType
  let name ← parseIdent
  pure (name, ty)

private partial def parseParamsAux (acc : List (String × CType)) : PM (List (String × CType)) := do
  let more ← acceptSym ","
  if more then do
    let p ← parseParam
    parseParamsAux (acc ++ [p])
  else pure acc

private def parseParams : PM (List (String × CType)) := do
  let t ← peek
  match t with
  | .sym ")" => pure []
  | _ => do
      let p ← parseParam
      parseParamsAux [p]

private def parseFunctionBody : PM (List UStmt) := do
  expectSym "{"
  let ss ← parseStmts true
  expectSym "}"
  pure ss

private def parseTopDecl : PM (Option CFunc × Option CDecl) := do
  let t ← peek
  if t = .ident "static" then advance else pure ()
  let ret ← parseCType
  let name ← parseIdent
  let hasParen ← acceptSym "("
  if hasParen then do
    let params ← parseParams
    expectSym ")"
    let proto ← acceptSym ";"
    if proto then
      pure (none, some { name := name, ret := ret, params := params })
    else do
      let body ← parseFunctionBody
      pure (some { name := name, ret := ret, params := params, body := body }, none)
  else fail s!"expected '(' after function name {name}"

private partial def parseTopAll : PM (List CFunc × List CDecl) := do
  match (← peek) with
  | .eof => pure ([], [])
  | _ => do
      let (f?, d?) ← parseTopDecl
      let (fs, ds) ← parseTopAll
      pure (match f? with | some f => f :: fs | none => fs,
            match d? with | some d => d :: ds | none => ds)

private def runPM (toks : Array Tok) (p : PM α) : Except String α :=
  match p.run { toks := toks, pos := 0 } with
  | .error e => .error e
  | .ok (a, s) =>
      if s.pos = s.toks.size then .ok a else .error "trailing tokens after declaration"

/-- Parse and cross-check the translation unit and its header. -/
private def parseProgram (tuText hdrText : String) : Except String (List UFunc × List String) := do
  let (hm, hdrToks) ← scanHeader (hdrText.splitOn "\n") false
    { guard := none, macros := [], includes := [], decls := [], closed := false } []
  if hm.guard.isNone then .error "header: missing #ifndef include guard"
  if !hm.closed then .error "header: missing #endif"
  if !hm.includes.contains "stdint.h" then .error "header: missing <stdint.h>"
  let (hdrFuncs, hdrDecls) ← runPM hdrToks.toArray parseTopAll
  if !hdrFuncs.isEmpty then .error "header: contains a function definition"
  let hd ← match hdrDecls.find? (fun d => d.name = entrySymbol) with
    | some d => pure d
    | none => .error "header: missing the json_parse prototype"
  let (incs, tuToks) ← scanTU (tuText.splitOn "\n") false [] []
  if !incs.contains "json_parser.h" then
    .error "translation unit: does not include json_parser.h"
  let (funcs, _) ← runPM tuToks.toArray parseTopAll
  let fd ← match funcs.find? (fun f => f.name = entrySymbol) with
    | some f => pure f
    | none => .error "translation unit: missing the json_parse definition"
  if hd.ret ≠ fd.ret then
    .error "header: json_parse return type disagrees with the definition"
  if hd.params.map (fun p => p.2) ≠ fd.params.map (fun p => p.2) then
    .error "header: json_parse parameter types disagree with the definition"
  let us := funcs.map fun f =>
    ({ name := f.name, ret := f.ret.toSTy,
       params := f.params.map (fun p => (p.1, p.2.toSTy)),
       body := seqOf f.body } : UFunc)
  pure (us, hm.macros.map (·.1))

/-- The shipped program's bytes, read at elaboration time and parsed and
annotated by the reader. -/
def emitProgram (src hdr : String) : Except String Program := do
  let (us, _) ← parseProgram src hdr
  inferProgram us

/-- Structural equality of two source expressions. -/
private def SExpr.eqb : SExpr → SExpr → Bool
  | .num n t, .num m u => (n == m) && (t == u)
  | .hexNum n t, .hexNum m u => (n == m) && (t == u)
  | .var x t, .var y u => (x == y) && (t == u)
  | .index a i t, .index a' i' t' => SExpr.eqb a a' && SExpr.eqb i i' && (t == t')
  | .un o a t, .un o' a' t' => (o == o') && SExpr.eqb a a' && (t == t')
  | .arith o a b t, .arith o' a' b' t' =>
      (o == o') && SExpr.eqb a a' && SExpr.eqb b b' && (t == t')
  | .cmp o a b, .cmp o' a' b' => (o == o') && SExpr.eqb a a' && SExpr.eqb b b'
  | .ptrCmp o a b, .ptrCmp o' a' b' => (o == o') && SExpr.eqb a a' && SExpr.eqb b b'
  | .land a b, .land a' b' => SExpr.eqb a a' && SExpr.eqb b b'
  | .lor a b, .lor a' b' => SExpr.eqb a a' && SExpr.eqb b b'
  | .cond c a b t, .cond c' a' b' t' =>
      SExpr.eqb c c' && SExpr.eqb a a' && SExpr.eqb b b' && (t == t')
  | .shift o a b t, .shift o' a' b' t' =>
      (o == o') && SExpr.eqb a a' && SExpr.eqb b b' && (t == t')
  | .cast a t, .cast a' t' => SExpr.eqb a a' && (t == t')
  | .addrOfIndex a i t, .addrOfIndex a' i' t' =>
      SExpr.eqb a a' && SExpr.eqb i i' && (t == t')
  | .fieldLoad base fname off t, .fieldLoad base' fname' off' t' =>
      SExpr.eqb base base' && (fname == fname') && (off == off') && (t == t')
  | .addrOfField base fname off t, .addrOfField base' fname' off' t' =>
      SExpr.eqb base base' && (fname == fname') && (off == off') && (t == t')
  | .decay base fname off t, .decay base' fname' off' t' =>
      SExpr.eqb base base' && (fname == fname') && (off == off') && (t == t')
  | .memcmp a b n, .memcmp a' b' n' =>
      SExpr.eqb a a' && SExpr.eqb b b' && (n == n')
  | .bswap32 a, .bswap32 a' => SExpr.eqb a a'
  | .sizeofType t, .sizeofType t' => (t == t')
  | .sizeofExpr a, .sizeofExpr a' => SExpr.eqb a a'
  | .alignofType t, .alignofType t' => (t == t')
  | .offsetofField b f o, .offsetofField b' f' o' =>
      (b == b') && (f == f') && (o == o')
  | .undef t, .undef t' => (t == t')
  | _, _ => false

/-- Structural equality of two source lvalues. -/
private def SLValue.eqb : SLValue → SLValue → Bool
  | .var x t, .var y u => (x == y) && (t == u)
  | .index a i t, .index a' i' t' => SExpr.eqb a a' && SExpr.eqb i i' && (t == t')
  | _, _ => false

/-- Structural equality of two source statements. -/
private def SStmt.eqb : SStmt → SStmt → Bool
  | .skip, .skip => true
  | .seq a b, .seq a' b' => SStmt.eqb a a' && SStmt.eqb b b'
  | .decl x t e, .decl x' t' e' => (x == x') && (t == t') && SExpr.eqb e e'
  | .declCell x t, .declCell x' t' => (x == x') && (t == t')
  | .declArray x t n init, .declArray x' t' n' init' =>
      (x == x') && (t == t') && (n == n') &&
        (match init, init' with
         | none, none => true
         | some xs, some ys =>
             (xs.length == ys.length) &&
               (xs.zipWith (fun a b => SExpr.eqb a b) ys).all (fun b => b)
         | _, _ => false)
  | .block body, .block body' => SStmt.eqb body body'
  | .assign lv e, .assign lv' e' => SLValue.eqb lv lv' && SExpr.eqb e e'
  | .ite c t e, .ite c' t' e' =>
      SExpr.eqb c c' && SStmt.eqb t t' && SStmt.eqb e e'
  | .loop c body, .loop c' body' => SExpr.eqb c c' && SStmt.eqb body body'
  | .ret e, .ret e' =>
      (match e, e' with
       | none, none => true
       | some a, some b => SExpr.eqb a b
       | _, _ => false)
  | .call f args dest, .call f' args' dest' =>
      (f == f') &&
        (args.length == args'.length) &&
        (args.zipWith (fun a b => SExpr.eqb a b) args').all (fun b => b) &&
        (match dest, dest' with
         | none, none => true
         | some (x, t), some (x', t') => (x == x') && (t == t')
         | _, _ => false)
  | .externCall name args dest, .externCall name' args' dest' =>
      (name == name') &&
        (args.length == args'.length) &&
        (args.zipWith (fun a b => SExpr.eqb a b) args').all (fun b => b) &&
        (match dest, dest' with
         | none, none => true
         | some (x, t), some (x', t') => (x == x') && (t == t')
         | _, _ => false)
  | _, _ => false

/-- Structural equality of two source functions. -/
private def SFunc.eqb (a b : SFunc) : Bool :=
  (a.name == b.name) && (a.ret == b.ret) &&
    (a.params.length == b.params.length) &&
    (a.params.zipWith (fun p q => (p.1 == q.1) && (p.2 == q.2)) b.params).all
      (fun b => b) &&
    SStmt.eqb a.body b.body

/-- Structural equality of two source programs: the reader control's
comparison, written out so the check does not depend on a derived instance. -/
private def programEqb (p q : Program) : Bool :=
  (p.funcs.length == q.funcs.length) &&
    (p.funcs.zipWith (fun a b => SFunc.eqb a b) q.funcs).all (fun b => b)

/-! ## Emission of the parsed term -/

private def emitList (elem : Lean.Expr) : List Lean.Expr → Lean.Expr
  | [] => mkApp (mkConst ``List.nil [0]) elem
  | x :: xs => mkApp3 (mkConst ``List.cons [0]) elem x (emitList elem xs)

private def emitSTy : STy → Lean.Expr
  | .void => mkConst ``STy.void
  | .u8 => mkConst ``STy.u8
  | .u32 => mkConst ``STy.u32
  | .u64 => mkConst ``STy.u64
  | .int => mkConst ``STy.int
  | .long => mkConst ``STy.long
  | .ptr t => mkApp (mkConst ``STy.ptr) (emitSTy t)
  | .array t n => mkApp2 (mkConst ``STy.array) (emitSTy t) (mkNatLit n)
  | .struct name size align =>
      mkApp3 (mkConst ``STy.struct) (mkStrLit name) (mkNatLit size) (mkNatLit align)

private def emitUnOp : SUnOp → Lean.Expr
  | .not => mkConst ``SUnOp.not
  | .neg => mkConst ``SUnOp.neg

private def emitArithOp : SArithOp → Lean.Expr
  | .add => mkConst ``SArithOp.add
  | .sub => mkConst ``SArithOp.sub
  | .mul => mkConst ``SArithOp.mul
  | .div => mkConst ``SArithOp.div
  | .mod => mkConst ``SArithOp.mod
  | .band => mkConst ``SArithOp.band
  | .bor => mkConst ``SArithOp.bor
  | .bxor => mkConst ``SArithOp.bxor

private def emitShiftOp : SShiftOp → Lean.Expr
  | .shl => mkConst ``SShiftOp.shl
  | .shr => mkConst ``SShiftOp.shr

private def emitCmpOp : SCmpOp → Lean.Expr
  | .eq => mkConst ``SCmpOp.eq
  | .ne => mkConst ``SCmpOp.ne
  | .lt => mkConst ``SCmpOp.lt
  | .le => mkConst ``SCmpOp.le
  | .gt => mkConst ``SCmpOp.gt
  | .ge => mkConst ``SCmpOp.ge

private def emitDest : Option (String × STy) → Lean.Expr
  | none =>
      mkApp (mkConst ``Option.none [0])
        (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) (mkConst ``STy))
  | some (x, t) =>
      mkApp2 (mkConst ``Option.some [0])
        (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) (mkConst ``STy))
        (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``String) (mkConst ``STy)
          (mkStrLit x) (emitSTy t))

mutual

private def emitExpr : SExpr → Lean.Expr
  | .num n t => mkApp2 (mkConst ``SExpr.num) (mkNatLit n) (emitSTy t)
  | .hexNum n t => mkApp2 (mkConst ``SExpr.hexNum) (mkNatLit n) (emitSTy t)
  | .var x t => mkApp2 (mkConst ``SExpr.var) (mkStrLit x) (emitSTy t)
  | .index a i t => mkApp3 (mkConst ``SExpr.index) (emitExpr a) (emitExpr i) (emitSTy t)
  | .un op a t => mkApp3 (mkConst ``SExpr.un) (emitUnOp op) (emitExpr a) (emitSTy t)
  | .arith op a b t =>
      mkApp4 (mkConst ``SExpr.arith) (emitArithOp op) (emitExpr a) (emitExpr b)
        (emitSTy t)
  | .cmp op a b => mkApp3 (mkConst ``SExpr.cmp) (emitCmpOp op) (emitExpr a)
      (emitExpr b)
  | .ptrCmp op a b => mkApp3 (mkConst ``SExpr.ptrCmp) (emitCmpOp op) (emitExpr a)
      (emitExpr b)
  | .land a b => mkApp2 (mkConst ``SExpr.land) (emitExpr a) (emitExpr b)
  | .lor a b => mkApp2 (mkConst ``SExpr.lor) (emitExpr a) (emitExpr b)
  | .cond c a b t =>
      mkApp4 (mkConst ``SExpr.cond) (emitExpr c) (emitExpr a) (emitExpr b)
        (emitSTy t)
  | .shift op a b t =>
      mkApp4 (mkConst ``SExpr.shift) (emitShiftOp op) (emitExpr a) (emitExpr b)
        (emitSTy t)
  | .cast a t => mkApp2 (mkConst ``SExpr.cast) (emitExpr a) (emitSTy t)
  | .addrOfIndex a i t =>
      mkApp3 (mkConst ``SExpr.addrOfIndex) (emitExpr a) (emitExpr i) (emitSTy t)
  | .fieldLoad base fname off t =>
      mkApp4 (mkConst ``SExpr.fieldLoad) (emitExpr base) (mkStrLit fname)
        (mkNatLit off) (emitSTy t)
  | .addrOfField base fname off t =>
      mkApp4 (mkConst ``SExpr.addrOfField) (emitExpr base) (mkStrLit fname)
        (mkNatLit off) (emitSTy t)
  | .decay base fname off t =>
      mkApp4 (mkConst ``SExpr.decay) (emitExpr base) (mkStrLit fname)
        (mkNatLit off) (emitSTy t)
  | .memcmp a b n =>
      mkApp3 (mkConst ``SExpr.memcmp) (emitExpr a) (emitExpr b) (mkNatLit n)
  | .bswap32 a => mkApp (mkConst ``SExpr.bswap32) (emitExpr a)
  | .sizeofType t => mkApp (mkConst ``SExpr.sizeofType) (emitSTy t)
  | .sizeofExpr e => mkApp (mkConst ``SExpr.sizeofExpr) (emitExpr e)
  | .alignofType t => mkApp (mkConst ``SExpr.alignofType) (emitSTy t)
  | .offsetofField base fname off =>
      mkApp3 (mkConst ``SExpr.offsetofField) (emitSTy base) (mkStrLit fname)
        (mkNatLit off)
  | .undef t => mkApp (mkConst ``SExpr.undef) (emitSTy t)

private def emitLValue : SLValue → Lean.Expr
  | .var x t => mkApp2 (mkConst ``SLValue.var) (mkStrLit x) (emitSTy t)
  | .index a i t => mkApp3 (mkConst ``SLValue.index) (emitExpr a) (emitExpr i)
      (emitSTy t)

end

private def emitOptExpr : Option SExpr → Lean.Expr
  | none => mkApp (mkConst ``Option.none [0]) (mkConst ``SExpr)
  | some e => mkApp2 (mkConst ``Option.some [0]) (mkConst ``SExpr) (emitExpr e)

private def emitStmt : SStmt → Lean.Expr
  | .skip => mkConst ``SStmt.skip
  | .seq a b => mkApp2 (mkConst ``SStmt.seq) (emitStmt a) (emitStmt b)
  | .decl x t e => mkApp3 (mkConst ``SStmt.decl) (mkStrLit x) (emitSTy t)
      (emitExpr e)
  | .declCell x t => mkApp2 (mkConst ``SStmt.declCell) (mkStrLit x) (emitSTy t)
  | .declArray x t n init =>
      mkApp4 (mkConst ``SStmt.declArray) (mkStrLit x) (emitSTy t) (mkNatLit n)
        (match init with
         | none =>
             mkApp (mkConst ``Option.none [0])
               (mkApp (mkConst ``List [0]) (mkConst ``SExpr))
         | some xs =>
             mkApp2 (mkConst ``Option.some [0])
               (mkApp (mkConst ``List [0]) (mkConst ``SExpr))
               (emitList (mkConst ``SExpr) (xs.map emitExpr)))
  | .block body => mkApp (mkConst ``SStmt.block) (emitStmt body)
  | .assign lv rhs => mkApp2 (mkConst ``SStmt.assign) (emitLValue lv) (emitExpr rhs)
  | .ite c t e => mkApp3 (mkConst ``SStmt.ite) (emitExpr c) (emitStmt t) (emitStmt e)
  | .loop c body => mkApp2 (mkConst ``SStmt.loop) (emitExpr c) (emitStmt body)
  | .ret e => mkApp (mkConst ``SStmt.ret) (emitOptExpr e)
  | .call f args dest =>
      mkApp3 (mkConst ``SStmt.call) (mkStrLit f)
        (emitList (mkConst ``SExpr) (args.map emitExpr)) (emitDest dest)
  | .externCall name args dest =>
      mkApp3 (mkConst ``SStmt.externCall) (mkStrLit name)
        (emitList (mkConst ``SExpr) (args.map emitExpr)) (emitDest dest)

private def emitParams (ps : List (String × STy)) : Lean.Expr :=
  emitList (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) (mkConst ``STy))
    (ps.map fun p =>
      mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``String) (mkConst ``STy)
        (mkStrLit p.1) (emitSTy p.2))

private def emitFunc : SFunc → Lean.Expr
  | f => mkApp4 (mkConst ``SFunc.mk) (mkStrLit f.name) (emitSTy f.ret)
      (emitParams f.params) (emitStmt f.body)

/-- Emit a `Program` term with the same shape `shippedProgram` has. A module
that reads another pinned translation unit uses it to add its own reducible
definition, so the kernel checks the emitted term rather than the reader. -/
def emitProgramExpr (p : Program) : Lean.Expr :=
  mkApp (mkConst ``Program.mk) (emitList (mkConst ``SFunc) (p.funcs.map emitFunc))

/-- Emit `shippedProgram` as a reducible definition read from the given bytes,
and record the header's macro names as `shippedMacros`. -/
elab "sourceProgram " "(" src:term ")" ppSpace "(" hdr:term ")" : command => do
  let getStr (stx : Syntax) : CommandElabM String := liftTermElabM do
    let e ← Term.elabTerm stx none
    let e ← instantiateMVars e
    match e with
    | .lit (.strVal s) => pure s
    | _ => throwError "sourceProgram: argument is not a string literal"
  let srcStr ← getStr src
  let hdrStr ← getStr hdr
  let (prog, macros) ← match (parseProgram srcStr hdrStr) with
    | .error e => throwError "sourceProgram: {e}"
    | .ok r => pure r
  let prog ← match inferProgram prog with
    | .error e => throwError "sourceProgram: {e}"
    | .ok p => pure p
  -- A comment-only edit must leave the emitted program unchanged.
  let noiseSrc := srcStr ++ "\n/* sourceProgram control: comment only */\n"
  let noiseOk := match emitProgram noiseSrc hdrStr with
    | .ok q => programEqb q prog
    | .error _ => false
  unless noiseOk do
    throwError "sourceProgram: a comment-only edit changed the emitted program"
  -- Replacing the entry's conditional header store must change it, or refuse.
  let mutSrc := srcStr.replace
    "  tape[1] = s == 0 ? r / 16 : 0;"
    "  tape[1] = 0;"
  let mutOk := match emitProgram mutSrc hdrStr with
    | .ok q => !(programEqb q prog)
    | .error _ => true
  unless mutOk do
    throwError "sourceProgram: the reader no longer distinguishes a changed body line"
  logInfo "sourceProgram: control OK (comment-only edit agrees; a changed body line is distinguished)"
  let ns ← getCurrNamespace
  liftCoreM <| addDecl (.defnDecl
    { name := ns.str "shippedProgram", levelParams := [], type := mkConst ``Program,
      value := emitProgramExpr prog, hints := .abbrev, safety := .safe })
  let macroExpr := emitList (mkConst ``String) (macros.map mkStrLit)
  liftCoreM <| addDecl (.defnDecl
    { name := ns.str "shippedMacros",
      levelParams := [],
      type := mkApp (mkConst ``List [0]) (mkConst ``String),
      value := macroExpr, hints := .abbrev, safety := .safe })

sourceProgram (include_str "../../../c/json_parser.c") (include_str "../../../c/json_parser.h")

/-! ## Projections -/

/-- The definition of a function by name. -/
def programLookup (p : Program) (x : String) : Option SFunc := p.lookup x

/-- The entry definition, when the program has one. -/
def programEntry (p : Program) : Option SFunc := p.lookup entrySymbol

/-- The entry's parameter types and return type. -/
def programEntrySig (p : Program) : Option (List STy × STy) :=
  match p.lookup entrySymbol with
  | some f => some (f.params.map (·.2), f.ret)
  | none => none

/-- The program's function names in definition order. -/
def programNames (p : Program) : List String := p.funcs.map (·.name)

/-- The functions some function calls, in definition order. -/
def programCallTargets (p : Program) : List String :=
  let called := p.funcs.map (fun f => f.body.callSites)
  (programNames p).filter fun n => called.any fun sites => sites.any fun s => s.1 = n

/-- The body of a named function, or the empty statement. -/
def bodyOf (p : Program) (f : String) : SStmt :=
  match p.lookup f with
  | some g => g.body
  | none => .skip

/-! ## The census -/

/-- `s` contains a call to `f` with `n` arguments. -/
def hasCall (f : String) (n : Nat) : SStmt → Bool
  | .seq a b => hasCall f n a || hasCall f n b
  | .ite _ t e => hasCall f n t || hasCall f n e
  | .loop _ body => hasCall f n body
  | .call g args _ => (g == f) && (args.length == n)
  | _ => false

/-- `s` contains an assignment to `arr[k]`. -/
def hasIndexStore (arr : String) (k : Nat) : SStmt → Bool
  | .seq a b => hasIndexStore arr k a || hasIndexStore arr k b
  | .ite _ t e => hasIndexStore arr k t || hasIndexStore arr k e
  | .loop _ body => hasIndexStore arr k body
  | .assign (.index (.var x (.ptr .u64)) (.num j _) .u64) _ =>
      (x == arr) && (j == (k : Int))
  | _ => false

/-- `s` contains an assignment to `arr[k]` whose right-hand side is a
conditional expression: the entry's `tape[1] = s == 0 ? r / 16 : 0;`. -/
def hasCondIndexStore (arr : String) (k : Nat) : SStmt → Bool
  | .seq a b => hasCondIndexStore arr k a || hasCondIndexStore arr k b
  | .ite _ t e => hasCondIndexStore arr k t || hasCondIndexStore arr k e
  | .loop _ body => hasCondIndexStore arr k body
  | .assign (.index (.var x (.ptr .u64)) (.num j _) .u64) (.cond _ _ _ _) =>
      (x == arr) && (j == (k : Int))
  | _ => false

/-- The expression mentions the literal `n`. -/
def exprHasNum (n : Nat) : SExpr → Bool
  | .num m _ => m == n
  | .hexNum m _ => m == n
  | .var _ _ => false
  | .index a i _ => exprHasNum n a || exprHasNum n i
  | .un _ a _ => exprHasNum n a
  | .arith _ a b _ => exprHasNum n a || exprHasNum n b
  | .cmp _ a b => exprHasNum n a || exprHasNum n b
  | .ptrCmp _ a b => exprHasNum n a || exprHasNum n b
  | .land a b => exprHasNum n a || exprHasNum n b
  | .lor a b => exprHasNum n a || exprHasNum n b
  | .cond c a b _ => exprHasNum n c || exprHasNum n a || exprHasNum n b
  | .shift _ a b _ => exprHasNum n a || exprHasNum n b
  | .cast a _ => exprHasNum n a
  | .addrOfIndex a i _ => exprHasNum n a || exprHasNum n i
  | .fieldLoad base _ _ _ => exprHasNum n base
  | .addrOfField base _ _ _ => exprHasNum n base
  | .decay base _ _ _ => exprHasNum n base
  | .memcmp a b k => exprHasNum n a || exprHasNum n b || (k == n)
  | .bswap32 a => exprHasNum n a
  | .sizeofType _ => false
  | .sizeofExpr a => exprHasNum n a
  | .alignofType _ => false
  | .offsetofField _ _ _ => false
  | .undef _ => false

/-- `s` contains an assignment into `arr` whose right-hand side mentions the
literal `n`: the lexer's packed record word. -/
def hasLitStore (arr : String) (n : Nat) : SStmt → Bool
  | .seq a b => hasLitStore arr n a || hasLitStore arr n b
  | .ite _ t e => hasLitStore arr n t || hasLitStore arr n e
  | .loop _ body => hasLitStore arr n body
  | .assign (.index (.var x (.ptr .u64)) _ .u64) e =>
      (x == arr) && exprHasNum n e
  | _ => false

/-- `c` is `var % 4 == n`. -/
def isMod4Eq (n : Nat) : SExpr → Bool
  | .cmp .eq (.arith .mod (.var x .u64) (.num 4 .int) .u64) (.num m _) =>
      (x == "w") && (m == (n : Int))
  | _ => false

/-- `s` dispatches on `w % 4 == 1` and then on `w % 4 == 2`. -/
def hasMod4Dispatch : SStmt → Bool
  | .seq a b => hasMod4Dispatch a || hasMod4Dispatch b
  | .ite c t e =>
      (isMod4Eq 1 c && (match e with | .ite c2 _ _ => isMod4Eq 2 c2 | _ => false)) ||
        hasMod4Dispatch t || hasMod4Dispatch e
  | .loop _ body => hasMod4Dispatch body
  | _ => false

/-- `c` is `st == n`. -/
def isStEq (n : Nat) : SExpr → Bool
  | .cmp .eq (.var x .u64) (.num m _) => (x == "st") && (m == (n : Int))
  | _ => false

/-- `s` assigns `r = 3`. -/
def containsR3 : SStmt → Bool
  | .seq a b => containsR3 a || containsR3 b
  | .ite _ t e => containsR3 t || containsR3 e
  | .loop _ body => containsR3 body
  | .assign (.var x .u64) (.num m _) => (x == "r") && (m == 3)
  | _ => false

/-- `s` has the table's `st == 2` entry assigning `r = 3`, the `tag == 1`
transition to state 3. -/
def hasGrammarEntry : SStmt → Bool
  | .seq a b => hasGrammarEntry a || hasGrammarEntry b
  | .ite c t e =>
      (isStEq 2 c && containsR3 t) || hasGrammarEntry t || hasGrammarEntry e
  | .loop _ body => hasGrammarEntry body
  | _ => false

/-- The expression mentions a comparison against the literal `n`. -/
def exprHasCmpNum (n : Nat) : SExpr → Bool
  | .cmp _ a b => exprHasNum n a || exprHasNum n b ||
      exprHasCmpNum n a || exprHasCmpNum n b
  | .ptrCmp _ a b => exprHasCmpNum n a || exprHasCmpNum n b
  | .num m _ => m == n
  | .hexNum m _ => m == n
  | .var _ _ => false
  | .index a i _ => exprHasCmpNum n a || exprHasCmpNum n i
  | .un _ a _ => exprHasCmpNum n a
  | .arith _ a b _ => exprHasCmpNum n a || exprHasCmpNum n b
  | .land a b => exprHasCmpNum n a || exprHasCmpNum n b
  | .lor a b => exprHasCmpNum n a || exprHasCmpNum n b
  | .cond c a b _ => exprHasCmpNum n c || exprHasCmpNum n a || exprHasCmpNum n b
  | .shift _ a b _ => exprHasCmpNum n a || exprHasCmpNum n b
  | .cast a _ => exprHasCmpNum n a
  | .addrOfIndex a i _ => exprHasCmpNum n a || exprHasCmpNum n i
  | .fieldLoad base _ _ _ => exprHasCmpNum n base
  | .addrOfField base _ _ _ => exprHasCmpNum n base
  | .decay base _ _ _ => exprHasCmpNum n base
  | .memcmp a b _ => exprHasCmpNum n a || exprHasCmpNum n b
  | .bswap32 a => exprHasCmpNum n a
  | .sizeofType _ => false
  | .sizeofExpr a => exprHasCmpNum n a
  | .alignofType _ => false
  | .offsetofField _ _ _ => false
  | .undef _ => false

/-- `s` contains a conditional whose test mentions `n`. -/
def hasNumTest (n : Nat) : SStmt → Bool
  | .seq a b => hasNumTest n a || hasNumTest n b
  | .ite c t e => exprHasCmpNum n c || hasNumTest n t || hasNumTest n e
  | .loop c body => exprHasCmpNum n c || hasNumTest n body
  | _ => false

/-! ## The typing verdict -/

/-- A one-function program whose body assigns a `uint64_t *` value to a
`uint64_t` local: the conversion is integer/pointer, which C does not define
and the judgment rejects. -/
private def illTypedFunc : SFunc :=
  { name := "illTyped", ret := .u64, params := [("p", .ptr .u64)], body :=
      SStmt.seq (SStmt.decl "x" .u64 (SExpr.num 0 .int))
        (SStmt.assign (SLValue.var "x" .u64) (SExpr.var "p" (.ptr .u64))) }

def illTyped : Program := { funcs := [illTypedFunc] }

/-- The shipped program is well formed: unique names, no shadowing, no nested
declarations, every callee resolved with matching arity, entry present. -/
theorem shippedProgram_wellFormed : wellFormed shippedProgram = true := by decide

/-- The entry's parameter types and return type. -/
theorem shippedProgram_entry :
    programEntrySig shippedProgram =
      some ([.ptr .u8, .u64, .ptr .u64, .u64], .u64) := by decide

/-- The translation unit's functions, in definition order. -/
theorem shippedProgram_functions :
    programNames shippedProgram =
      ["scan_string", "literal", "scan_number", "rfc_number", "scan_token",
       "grammar_step", "json_lex", "json_machine", "json_parse"] := by decide

/-- The called functions, in definition order: the source call graph. -/
theorem shippedProgram_calls :
    programCallTargets shippedProgram =
      ["scan_string", "literal", "scan_number", "rfc_number", "scan_token",
       "grammar_step", "json_lex", "json_machine"] := by decide

/-- The load-bearing forms of the emitted term. -/
theorem shippedProgram_census :
    hasCall "json_lex" 4 (bodyOf shippedProgram "json_parse") = true ∧
      hasCall "json_machine" 2 (bodyOf shippedProgram "json_parse") = true ∧
      hasCondIndexStore "tape" 1 (bodyOf shippedProgram "json_parse") = true ∧
      hasIndexStore "tape" 0 (bodyOf shippedProgram "json_parse") = true ∧
      hasCall "scan_token" 3 (bodyOf shippedProgram "json_lex") = true ∧
      hasLitStore "tape" 17179869184 (bodyOf shippedProgram "json_lex") = true ∧
      hasMod4Dispatch (bodyOf shippedProgram "json_machine") = true ∧
      hasGrammarEntry (bodyOf shippedProgram "grammar_step") = true ∧
      hasNumTest 57 (bodyOf shippedProgram "scan_number") = true ∧
      hasNumTest 245 (bodyOf shippedProgram "scan_string") = true := by decide

/-- A program whose entry calls an absent name is not well formed. -/
example :
    wellFormed { funcs :=
      [{ name := "json_parse", ret := .u64, params := [],
         body := .call "absent" [] none }] } = false := by decide

/-- A program whose call has the wrong argument count is not well formed. -/
example :
    wellFormed { funcs :=
      [{ name := "json_parse", ret := .u64, params := [], body := .skip },
       { name := "f", ret := .u64, params := [("x", .u64)],
         body := .call "json_parse" [.num 0 .int] none }] } = false := by decide

/-- An entry returning `int` has a different signature from the shipped one. -/
example :
    programEntrySig { funcs :=
      [{ name := "json_parse", ret := .int, params := [], body := .skip }] } =
      some ([], .int) := by decide

/-- A program without the entry has no entry signature. -/
example : programEntrySig { funcs := [] } = none := by decide

/-- The function census lists the program's functions in order. -/
example :
    programNames { funcs :=
      [{ name := "a", ret := .u64, params := [], body := .skip },
       { name := "b", ret := .u64, params := [], body := .skip }] } = ["a", "b"] := by decide

/-- A body that calls another function puts that name in the call-target
census. -/
example :
    programCallTargets { funcs :=
      [{ name := "a", ret := .u64, params := [], body := .call "b" [] none },
       { name := "b", ret := .u64, params := [], body := .skip }] } = ["b"] := by decide

/-- A term lacking the machine call does not satisfy the entry's call census. -/
example : hasCall "json_machine" 2 .skip = false := by decide

/-- A term lacking the conditional header store does not satisfy that census. -/
example : hasCondIndexStore "tape" 1 .skip = false := by decide

/-- A store to a different element is not the entry's header store. -/
example :
    hasCondIndexStore "tape" 1
      (.assign (.index (.var "tape" (.ptr .u64)) (.num 2 .int) .u64)
        (.num 0 .int)) = false := by decide

/-- A store without the large literal is not the packed record store. -/
example :
    hasLitStore "tape" 17179869184
      (.assign (.index (.var "tape" (.ptr .u64)) (.num 0 .int) .u64)
        (.num 0 .int)) = false := by decide

/-- A dispatch on a different modulus is not the machine's `w % 4` dispatch. -/
example :
    hasMod4Dispatch
      (.ite (.cmp .eq (.var "w" .u64) (.num 1 .int)) .skip .skip) = false := by decide

/-- A table entry on a different state is not the `st == 2` entry. -/
example :
    hasGrammarEntry
      (.ite (.cmp .eq (.var "st" .u64) (.num 4 .int)) .skip .skip) = false := by decide

/-- A test on a different bound is not the `57` digit bound. -/
example :
    hasNumTest 57
      (.ite (.cmp .le (.var "i" .u64) (.num 58 .int)) .skip .skip) = false := by decide

/-- The program checker accepts the shipped program. -/
theorem shippedProgram_typed_check : checkProgram shippedProgram = true := by decide

/-- The shipped program satisfies the source typing judgment: the kernel
checks `ProgramTyping shippedProgram` through the checker's soundness. -/
theorem shippedProgram_typed : ProgramTyping shippedProgram :=
  checkProgram_sound shippedProgram shippedProgram_typed_check

/-- The same checker rejects an integer/pointer assignment, so the verdict on
the shipped program is a discrimination and not a constant. -/
theorem illTyped_not_check : checkProgram illTyped = false := by decide

/-! ## The reader's mutation control

The two controls run inside the `sourceProgram` command, at elaboration, so a
failure fails the build: a comment-only edit of the translation unit must leave
the emitted program equal to `shippedProgram`, and replacing the entry's
conditional header store must change the emitted program or make the reader
refuse it. `programEqb` is the structural comparison they use. -/

/-! ## The layout registry and the new source forms -/

/-- The pinned `struct Wal` entry of the registry. -/
example : structInfo "Wal" = some (144, 8, walFields) := by decide

/-- The pinned `struct WalIndexHdr` entry of the registry. -/
example : structInfo "WalIndexHdr" = some (48, 4, walIndexHdrFields) := by decide

/-- Both pinned layouts are internally consistent. -/
example : layoutOK 144 8 walFields = true ∧ layoutOK 48 4 walIndexHdrFields = true := by
  decide

/-- The accessed fields of the pin are the registry's. -/
example :
    fieldOf? walFields "hdr" = some (72, .struct "WalIndexHdr" 48 4) ∧
      fieldOf? walFields "szPage" = some (56, .u32) ∧
      fieldOf? walIndexHdrFields "aFrameCksum" = some (24, .array .u32 2) ∧
      fieldOf? walIndexHdrFields "aSalt" = some (32, .array .u32 2) := by
  decide

/-- A field load of `pWal->szPage` checks against the registry. -/
example :
    checkExpr [("pWal", .ptr (.struct "Wal" 144 8))]
      (.fieldLoad (.var "pWal" (.ptr (.struct "Wal" 144 8))) "szPage" 56 .u32) = true := by
  decide

/-- The same load at an offset the registry does not record is rejected. -/
example :
    checkExpr [("pWal", .ptr (.struct "Wal" 144 8))]
      (.fieldLoad (.var "pWal" (.ptr (.struct "Wal" 144 8))) "szPage" 60 .u32) = false := by
  decide

/-- The array-field decay of `pWal->hdr.aFrameCksum` is a pointer to `u32`. -/
example :
    checkExpr [("pWal", .ptr (.struct "Wal" 144 8))]
      (.decay
        (.addrOfField (.var "pWal" (.ptr (.struct "Wal" 144 8))) "hdr" 72
          (.ptr (.struct "WalIndexHdr" 48 4)))
        "aFrameCksum" 24 (.ptr .int)) = false := by
  decide

/-- The same decay at the element type the registry records checks. -/
example :
    checkExpr [("pWal", .ptr (.struct "Wal" 144 8))]
      (.decay
        (.addrOfField (.var "pWal" (.ptr (.struct "Wal" 144 8))) "hdr" 72
          (.ptr (.struct "WalIndexHdr" 48 4)))
        "aFrameCksum" 24 (.ptr .u32)) = true := by
  decide

/-- The salt comparison compares the decayed salt field with a frame offset. -/
example :
    checkExpr
      [("pWal", .ptr (.struct "Wal" 144 8)), ("aFrame", .ptr .u8)]
      (.memcmp
        (.decay
          (.addrOfField (.var "pWal" (.ptr (.struct "Wal" 144 8))) "hdr" 72
            (.ptr (.struct "WalIndexHdr" 48 4)))
          "aSalt" 32 (.ptr .u32))
        (.addrOfIndex (.var "aFrame" (.ptr .u8)) (.num 8 .int) (.ptr .u8)) 8) = true := by
  decide

/-- The byte-reversal builtin is a `u32` on a `u32`. -/
example : checkExpr [("x", .u32)] (.bswap32 (.var "x" .u32)) = true := by decide

/-- An addressable local declares a cell and binds the name to its address. -/
example :
    checkStmt { funcs := [] } .void [] (SStmt.declCell "x" .u32) =
      some [("x", .ptr .u32)] := by
  decide

/-- `memcpy` is typed through the library signature table. -/
example :
    checkStmt { funcs := [] } .void [("p", .ptr .u8), ("x", .ptr .u32)]
      (SStmt.externCall "memcpy"
        [.var "x" (.ptr .u32), .var "p" (.ptr .u8), .num 4 .int] none) =
      some [("p", .ptr .u8), ("x", .ptr .u32)] := by
  decide

/-- A name outside the library table is untyped. -/
example :
    checkStmt { funcs := [] } .void [("p", .ptr .u8)]
      (SStmt.externCall "memmove" [.var "p" (.ptr .u8)] none) = none := by
  decide

/-! ## Axiom census -/

#print axioms shippedProgram_wellFormed
#print axioms shippedProgram_entry
#print axioms shippedProgram_functions
#print axioms shippedProgram_calls
#print axioms shippedProgram_census
#print axioms shippedProgram_typed_check
#print axioms shippedProgram_typed
#print axioms illTyped_not_check

end Sealean.C.Source
