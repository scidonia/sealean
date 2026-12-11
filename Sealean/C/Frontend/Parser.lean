/-
  Recursive-descent parser for the admitted C subset, producing the vendored
  generated `Cabs` AST.

  The reference grammar is the Cerberus C grammar, `parsers/c/c_parser.mly` at
  fork commit 77229f8463f27c86b9ed1fa8d9cfbd8888b7d070 (the revision the
  vendored `Cabs` types came from), with the declarator bookkeeping of
  `parsers/c/lexer_feedback.ml`. The admitted constructor set is the one the
  six read-only differential fixtures exercise plus the named focused
  additions; every other Cabs constructor is a structured refusal naming the
  outermost constructor, never a fallback or a partial AST.

  Input is the preprocessed text the lexer already maps: the first argument is
  the constant `lexingFile` (the unit path), the second is the source. All
  locations are `CerbLocation.Loc.point` at the token that starts the node; the differential
  ignores locations and diffs declaration-level start positions separately, so
  no end positions are computed.

  Typedef-name resolution follows the oracle's lexer feedback: a scope stack of
  name→is-typedef, seeded with the `__cerbty_<name>` builtin type names. A
  `typedef` declaration adds its declarator names; any other declaration
  shadows a typedef name with a variable; a block's declarations live in a
  nested scope; function parameter names are declared in a scope that ends with
  the parameter list.
-/
import Sealean.C.Frontend.Lexer

namespace Sealean.C.Frontend.Parser

open Sealean.C.Frontend.Lexer

/- ## Parser state and monad -/

/-- Remaining token stream (the lexer's list always ends with one `eof`), and
the typedef-name scope stack, innermost first. -/
structure PState where
  rest : List Token
  scopes : List (List (String × Bool))

/-- Parser monad: state plus a structured refusal. -/
abbrev P (α : Type) := StateT PState (Except ParseError) α

private inductive NameMode where
  | noName
  | var
  | typedef

/-- Accumulator for a declaration-specifier sequence: the five specifier
lists in source order and the attributes written after any specifier. -/
private structure SpecAcc where
  storage : List storage_class_specifier := []
  types : List cabs_type_specifier := []
  quals : List cabs_type_qualifier := []
  funcs : List function_specifier := []
  aligns : List alignment_specifier := []
  attrs : List attribute0 := []
  sawType : Bool := false
  sawUnique : Bool := false

private def SpecAcc.toSpecs (acc : SpecAcc) : specifiers :=
  { storage_classes := acc.storage
    type_specifiers := acc.types
    type_qualifiers := acc.quals
    function_specifiers := acc.funcs
    alignment_specifiers := acc.aligns
    specifier_attributes := Attrs acc.attrs }

private def SpecAcc.isEmpty (acc : SpecAcc) : Bool :=
  acc.storage.isEmpty && acc.types.isEmpty && acc.quals.isEmpty &&
    acc.funcs.isEmpty && acc.aligns.isEmpty && acc.attrs.isEmpty

/-- The specifier grammar admits one unique type specifier and no other type
specifier, or one or more non-unique ones; a further type specifier ends the
specifier list (it starts the declarator). -/
private def SpecAcc.canConsumeType (acc : SpecAcc) (unique : Bool) : Bool :=
  if !acc.sawType then true
  else if acc.sawUnique then false
  else !unique

private def SpecAcc.withType (acc : SpecAcc) (t : cabs_type_specifier)
    (unique : Bool) : SpecAcc :=
  { acc with types := acc.types ++ [t], sawType := true, sawUnique := acc.sawUnique || unique }

/- ## Token helpers -/

private def errTok (t : Token) (construct : String) : ParseError :=
  { kind := .unsupportedConstruct, construct := construct,
    file := t.pos.file, line := t.pos.line, col := t.pos.col }

private def current? : P (Option Token) := do
  let s ← get
  pure s.rest.head?

/-- The next token; the end-of-stream position if the stream were exhausted
before its `eof` (the lexer does not produce such a stream). -/
private def current : P Token := do
  match (← current?) with
  | some t => pure t
  | none => pure { kind := .eof, text := "", pos := default }

private def peekAt (n : Nat) : P (Option Token) := do
  let s ← get
  pure (s.rest.drop n).head?

private def advance : P Unit :=
  modify fun s => { s with rest := s.rest.tail }

private def peekText : P String := do
  pure (← current).text

private def throwUnexpected {α : Type} (t : Token) : P α :=
  throw (errTok t ("unexpected token '" ++ t.text ++ "'"))

private def refuse {α : Type} (construct : String) : P α := do
  let t ← current
  throw (errTok t construct)

private def expectText (x : String) : P Token := do
  let t ← current
  if t.text = x then do
    advance
    pure t
  else throwUnexpected t

/- ## Typedef scopes -/

private def lookupIn : List (String × Bool) → String → Option Bool
  | [], _ => none
  | (k, v) :: rest, n => if k = n then some v else lookupIn rest n

private def lookupScopes : List (List (String × Bool)) → String → Option Bool
  | [], _ => none
  | sc :: rest, n =>
      match lookupIn sc n with
      | some v => some v
      | none => lookupScopes rest n

private def isTypedefName (n : String) : P Bool := do
  let s ← get
  pure (lookupScopes s.scopes n == some true)

private def declareName (n : String) (isTd : Bool) : P Unit :=
  modify fun s =>
    match s.scopes with
    | sc :: rest => { s with scopes := ((n, isTd) :: sc) :: rest }
    | [] => { s with scopes := [[(n, isTd)]] }

private def pushScope : P Unit :=
  modify fun s => { s with scopes := [] :: s.scopes }

private def popScope : P Unit :=
  modify fun s =>
    match s.scopes with
    | _ :: rest => { s with scopes := rest }
    | [] => s

/-- The OCaml lexer-feedback builtin typedef names, `__cerbty_<name>` for each
of `cerb_builtin_types` (`parsers/c/lexer_feedback.ml`). -/
private def builtinTypeNames : List String :=
  ["jmp_buf", "sig_atomic_t", "va_list", "ptrdiff_t", "ptraddr_t", "wchar_t",
   "int8_t", "int16_t", "int32_t", "int64_t", "int128_t",
   "uint8_t", "uint16_t", "uint32_t", "uint64_t", "uint128_t",
   "int_least8_t", "int_least16_t", "int_least32_t", "int_least64_t",
   "uint_least8_t", "uint_least16_t", "uint_least32_t", "uint_least64_t",
   "int_fast8_t", "int_fast16_t", "int_fast32_t", "int_fast64_t",
   "uint_fast8_t", "uint_fast16_t", "uint_fast32_t", "uint_fast64_t",
   "intptr_t", "uintptr_t", "intmax_t", "uintmax_t", "size_t", "ssize_t",
   "FILE", "fpos_t", "cnd_t", "thrd_t", "tss_t", "mtx_t", "once_flag",
   "time_t", "timer_t", "clock_t", "clockid_t", "suseconds_t", "blkcnt_t",
   "blksize_t", "dev_t", "fsblkcnt_t", "fsfilcnt_t", "gid_t", "id_t",
   "uid_t", "pid_t", "key_t", "mode_t", "ino_t", "nlink_t", "off_t",
   "pthread_attr_t", "pthread_barrier_t", "pthread_barrierattr_t",
   "pthread_cond_t", "pthread_condattr_t", "pthread_key_t", "pthread_mutex_t",
   "pthread_mutexattr_t", "pthread_once_t", "pthread_rwloc_t",
   "pthread_rwlockattr_t", "pthread_spinlock_t", "pthread_t", "trace_attr_t",
   "trace_event_id_t", "trace_event_set_t", "trace_id_t", "max_align_t"]

private def initialScope : List (String × Bool) :=
  builtinTypeNames.map (fun n => ("__cerbty_" ++ n, true))

/- ## Token classification -/

private def memStr (x : String) (xs : List String) : Bool :=
  xs.any (fun y => y == x)

private def storageClassOf : String → Option storage_class_specifier
  | "typedef" => some SC_typedef
  | "extern" => some SC_extern
  | "static" => some SC_static
  | "_Thread_local" => some SC_Thread_local
  | "auto" => some SC_auto
  | "register" => some SC_register
  | _ => none

private def basicTypeOf : String → Option cabs_type_specifier_
  | "void" => some TSpec_void
  | "char" => some TSpec_char
  | "short" => some TSpec_short
  | "int" => some TSpec_int
  | "long" => some TSpec_long
  | "float" => some TSpec_float
  | "double" => some TSpec_double
  | "signed" => some TSpec_signed
  | "unsigned" => some TSpec_unsigned
  | _ => none

private def qualifierOf : String → Option cabs_type_qualifier
  | "const" => some Q_const
  | "restrict" => some Q_restrict
  | "volatile" => some Q_volatile
  | _ => none

private def funcSpecOf : String → Option function_specifier
  | "inline" => some FS_inline
  | "_Noreturn" => some FS_Noreturn
  | _ => none

private def declSpecKeyword (x : String) : Bool :=
  (storageClassOf x).isSome || (basicTypeOf x).isSome ||
    (qualifierOf x).isSome || (funcSpecOf x).isSome ||
    memStr x ["struct", "union", "enum", "typeof", "_Atomic", "_Bool",
      "_Complex", "_Alignas"]

private def typeNameKeyword (x : String) : Bool :=
  (basicTypeOf x).isSome || (qualifierOf x).isSome ||
    memStr x ["struct", "union", "enum", "typeof", "_Atomic", "_Bool",
      "_Complex", "_Alignas"]

/-- Does a declaration (as opposed to an expression) start here? A
`_Static_assert` declaration and the declaration forms start a declaration at
block and file scope. -/
private def startsDecl (t : Token) : P Bool := do
  let td ← if t.kind == .ident then isTypedefName t.text else pure false
  pure (if t.kind == .keyword then
          declSpecKeyword t.text || t.text = "_Static_assert"
        else if t.kind == .ident then td
        else t.text = "[[")

/-- Does a type name start with this token? Includes the specifiers the
admitted set refuses, so that a refused spelling is reported with its Cabs
constructor rather than misread as an expression. -/
private def typeNameStartTok (t : Token) : P Bool := do
  let td ← if t.kind == .ident then isTypedefName t.text else pure false
  pure (if t.kind == .keyword then typeNameKeyword t.text
        else if t.kind == .ident then td
        else t.text = "[[")

/- ## Pure lookahead predicates for declarators -/

private def hexDigit (c : Char) : Bool :=
  c.isDigit || (c.toNat ≥ 65 && c.toNat ≤ 70) || (c.toNat ≥ 97 && c.toNat ≤ 102)

private def octDigit (c : Char) : Bool := c.toNat ≥ 48 && c.toNat ≤ 55

private def hexRun : List Char → Nat
  | c :: cs => if hexDigit c then 1 + hexRun cs else 0
  | [] => 0

private def binRun : List Char → Nat
  | c :: cs => if c = '0' || c = '1' then 1 + binRun cs else 0
  | [] => 0

private def decRun : List Char → Nat
  | c :: cs => if c.isDigit then 1 + decRun cs else 0
  | [] => 0

private def octRun : List Char → Nat
  | c :: cs => if octDigit c then 1 + octRun cs else 0
  | [] => 0

/-- Length of the numeric part of an integer literal token (prefix included). -/
private def integerBodyLen (cs : List Char) : Nat :=
  match cs with
  | '0' :: 'x' :: rest => 2 + hexRun rest
  | '0' :: 'X' :: rest => 2 + hexRun rest
  | '0' :: 'b' :: rest => 2 + binRun rest
  | '0' :: 'B' :: rest => 2 + binRun rest
  | _ => decRun cs

/-- Length of one string-literal `s_char`: a single source character, or one
escape sequence. -/
private def escLen (cs : List Char) : Nat :=
  match cs with
  | '\\' :: c :: rest =>
      match c with
      | '\'' | '"' | '?' | '\\' | 'a' | 'b' | 'f' | 'n' | 'r' | 't' | 'v' => 2
      | 'x' => let n := hexRun rest; if n = 0 then 2 else 2 + n
      | 'u' => 6
      | 'U' => 10
      | _ => if octDigit c then 1 + Nat.min 3 (1 + octRun rest) else 2
  | _ => 1

/-- Split a string-literal body into the oracle's `s_char_sequence`: one
source string per character or escape sequence. -/
private partial def splitBody : List Char → List String
  | [] => []
  | c :: rest =>
      if c = '\\' then
        let n := Nat.max 1 (escLen (c :: rest))
        String.ofList ((c :: rest).take n) :: splitBody ((c :: rest).drop n)
      else
        String.singleton c :: splitBody rest

private def bodyOf (rest : List Char) : String :=
  String.ofList (rest.take (rest.length - 1))

/-- Split an integer token into its numeric body and Cabs suffix. -/
private def splitIntegerToken (t : Token) :
    Except ParseError (String × Option cabs_integer_suffix) :=
  let cs := t.text.toList
  let n := integerBodyLen cs
  let body := String.ofList (cs.take n)
  let suffix := (String.ofList (cs.drop n)).toLower
  let suf : Option cabs_integer_suffix :=
    match suffix with
    | "" => none
    | "u" => some CabsSuffix_U
    | "ul" | "lu" => some CabsSuffix_UL
    | "ull" | "llu" => some CabsSuffix_ULL
    | "l" => some CabsSuffix_L
    | "ll" => some CabsSuffix_LL
    | _ => none
  if suf.isNone && suffix ≠ "" then
    .error (errTok t "integer literal")
  else .ok (body, suf)

/-- Split a character-constant token into its prefix and undecoded body. -/
private def splitCharToken (text : String) :
    Option cabs_character_prefix × String :=
  match text.toList with
  | '\'' :: rest => (none, bodyOf rest)
  | 'L' :: '\'' :: rest => (some CabsPrefix_L, bodyOf rest)
  | 'u' :: '\'' :: rest => (some CabsPrefix_u, bodyOf rest)
  | 'U' :: '\'' :: rest => (some CabsPrefix_U, bodyOf rest)
  | _ => (none, "")

/-- Split a string-literal token into its encoding prefix and undecoded body. -/
private def splitStringToken (text : String) :
    Option cabs_encoding_prefix × String :=
  match text.toList with
  | '"' :: rest => (none, bodyOf rest)
  | 'u' :: '8' :: '"' :: rest => (some CabsEncPrefix_u8, bodyOf rest)
  | 'u' :: '"' :: rest => (some CabsEncPrefix_u, bodyOf rest)
  | 'U' :: '"' :: rest => (some CabsEncPrefix_U, bodyOf rest)
  | 'L' :: '"' :: rest => (some CabsEncPrefix_L, bodyOf rest)
  | _ => (none, "")

private partial def skipAttrTokens : List Token → List Token
  | t1 :: t2 :: rest =>
      if t1.text = "]" && t2.text = "]" then rest else skipAttrTokens (t2 :: rest)
  | _ => []

private partial def groupHasName : List Token → Nat → Bool
  | [], _ => false
  | t :: ts, d =>
      if t.text = "(" then groupHasName ts (d + 1)
      else if t.text = ")" then (if d = 1 then false else groupHasName ts (d - 1))
      else if d = 1 && t.kind == .ident then true
      else groupHasName ts d

private partial def starStartsNamed : List Token → Bool
  | [] => false
  | t :: ts =>
      if t.text = "*" then starStartsNamed ts
      else if t.text = "[[" then starStartsNamed (skipAttrTokens ts)
      else if memStr t.text ["const", "restrict", "volatile"] then starStartsNamed ts
      else if t.kind == .ident then true
      else if t.text = "(" then groupHasName ts 1
      else false

/-- Does a declarator starting at `toks` eventually bind an identifier? Used
only to choose the named parameter form over the abstract one; both are
otherwise parsed by the same grammar. -/
private partial def declStartsNamed (toks : List Token) : Bool :=
  match toks with
  | [] => false
  | t :: ts =>
      if t.kind == .ident then true
      else if t.text = "*" then starStartsNamed ts
      else if t.text = "(" then groupHasName ts 1
      else false

/-- True when a GNU `case a ... b:` colon follows before the statement's own
colon or terminator. -/
private partial def scanCaseRange : List Token → Bool
  | [] => false
  | t :: ts =>
      if t.text = "..." then true
      else if memStr t.text [":", ";", "{", "}"] then false
      else scanCaseRange ts

private def unaryOpOf : String → cabs_unary_operator
  | "&" => CabsAddress
  | "*" => CabsIndirection
  | "+" => CabsPlus
  | "-" => CabsMinus
  | "~" => CabsBnot
  | _ => CabsNot

private def assignOpOf : String → Option cabs_assignment_operator
  | "=" => some Assign
  | "*=" => some Assign_Mul
  | "/=" => some Assign_Div
  | "%=" => some Assign_Mod
  | "+=" => some Assign_Add
  | "-=" => some Assign_Sub
  | "<<=" => some Assign_Shl
  | ">>=" => some Assign_Shr
  | "&=" => some Assign_Band
  | "^=" => some Assign_Bxor
  | "|=" => some Assign_Bor
  | _ => none

/-- Does a value of this type name hold the name `SC_typedef`? -/
private def hasTypedef (sp : specifiers) : Bool :=
  sp.storage_classes.any (fun sc => sc == SC_typedef)

private def specsEmpty (sp : specifiers) : Bool :=
  sp.storage_classes.isEmpty && sp.type_specifiers.isEmpty &&
    sp.type_qualifiers.isEmpty && sp.function_specifiers.isEmpty &&
    sp.alignment_specifiers.isEmpty &&
    (match sp.specifier_attributes with | Attrs xs => xs.isEmpty)

/- ## Grammar -/

mutual

/- ### Attributes -/

private partial def parseAttrs : P (List attribute0) := do
  if (← peekText) = "[[" then parseAttrSeq else pure []

private partial def parseAttrSeq : P (List attribute0) := do
  if (← peekText) = "[[" then do
    let xs ← parseOneAttrSeq
    let rest ← parseAttrSeq
    pure (xs ++ rest)
  else pure []

private partial def parseOneAttrSeq : P (List attribute0) := do
  let _ ← expectText "[["
  let xs ← parseAttrList
  let _ ← expectText "]"
  let _ ← expectText "]"
  pure xs

private partial def parseAttrList : P (List attribute0) := do
  let a ← parseAttr
  if (← peekText) = "," then do
    advance
    let rest ← parseAttrList
    pure (a :: rest)
  else pure [a]

private partial def parseAttr : P attribute0 := do
  let first ← parseAttrIdent
  if (← peekText) = "::" then do
    advance
    let second ← parseAttrIdent
    if (← peekText) = "(" then refuse "attribute0"
    pure { attr_ns := some first, attr_id := second, attr_args := [] }
  else do
    if (← peekText) = "(" then refuse "attribute0"
    pure { attr_ns := none, attr_id := first, attr_args := [] }

private partial def parseAttrIdent : P identifier := do
  let t ← current
  if t.kind == .ident || t.kind == .keyword then do
    advance
    pure (Identifier (CerbLocation.Loc.point t.pos) t.text)
  else throwUnexpected t

/- ### Declaration specifiers and types -/

private partial def parseSpecifiers (allowStorage : Bool) : P specifiers := do
  let acc ← specLoop allowStorage {}
  pure acc.toSpecs

private partial def specLoop (allowStorage : Bool) (acc : SpecAcc) : P SpecAcc := do
  let t ← current
  if t.kind == .keyword then
    match storageClassOf t.text with
    | some sc =>
        if allowStorage then do
          advance
          let ats ← parseAttrs
          specLoop allowStorage
            { acc with storage := acc.storage ++ [sc], attrs := acc.attrs ++ ats }
        else throwUnexpected t
    | none =>
        match basicTypeOf t.text with
        | some ts =>
            if !acc.canConsumeType false then pure acc
            else do
              advance
              let ats ← parseAttrs
              let acc' := acc.withType (TSpec (CerbLocation.Loc.point t.pos) ts) false
              specLoop allowStorage { acc' with attrs := acc.attrs ++ ats }
        | none =>
            match qualifierOf t.text with
            | some q => do
                advance
                let ats ← parseAttrs
                specLoop allowStorage
                  { acc with quals := acc.quals ++ [q], attrs := acc.attrs ++ ats }
            | none =>
                match funcSpecOf t.text with
                | some fs => do
                    advance
                    let ats ← parseAttrs
                    specLoop allowStorage
                      { acc with funcs := acc.funcs ++ [fs], attrs := acc.attrs ++ ats }
                | none =>
                    if t.text = "struct" || t.text = "union" then
                      if !acc.canConsumeType true then pure acc
                      else do
                        let ts ← parseStructUnion (t.text = "union")
                        let ats ← parseAttrs
                        let acc' := acc.withType ts true
                        specLoop allowStorage { acc' with attrs := acc.attrs ++ ats }
                    else if t.text = "_Alignas" then do
                      let a ← parseAlignment
                      let ats ← parseAttrs
                      specLoop allowStorage
                        { acc with aligns := acc.aligns ++ [a], attrs := acc.attrs ++ ats }
                    else if t.text = "_Atomic" then do
                      let t1 ← peekAt 1
                      match t1 with
                      | some x => if x.text = "(" then refuse "TSpec_Atomic"
                                  else refuse "Q_Atomic"
                      | none => refuse "Q_Atomic"
                    else if t.text = "_Bool" then refuse "TSpec_Bool"
                    else if t.text = "_Complex" then refuse "TSpec_Complex"
                    else if t.text = "enum" then refuse "TSpec_enum"
                    else if t.text = "typeof" then do
                      let t1 ← peekAt 1
                      match t1 with
                      | some x =>
                          if x.text = "(" then do
                            let t2 ← peekAt 2
                            let isTy ← match t2 with
                              | some y => typeNameStartTok y
                              | none => pure false
                            refuse (if isTy then "TSpec_typeof_type"
                                    else "TSpec_typeof_expr")
                          else refuse "TSpec_typeof_expr"
                      | none => refuse "TSpec_typeof_expr"
                    else pure acc
  else if t.kind == .ident then do
    let td ← isTypedefName t.text
    if td then
      if !acc.canConsumeType true then pure acc
      else do
        advance
        let ats ← parseAttrs
        let acc' := acc.withType
          (TSpec (CerbLocation.Loc.point t.pos)
            (TSpec_name (Identifier (CerbLocation.Loc.point t.pos) t.text))) true
        specLoop allowStorage { acc' with attrs := acc.attrs ++ ats }
    else pure acc
  else pure acc

private partial def parseStructUnion (isUnion : Bool) : P cabs_type_specifier := do
  let kw ← current
  advance
  let ats ← parseAttrs
  let t ← current
  let tag? ←
    if t.kind == .ident then do
      advance
      pure (some (Identifier (CerbLocation.Loc.point t.pos) t.text))
    else pure none
  let t2 ← current
  let mk (members : Option (List struct_declaration)) :=
    TSpec (CerbLocation.Loc.point kw.pos)
      ((if isUnion then TSpec_union else TSpec_struct) (Attrs ats) tag? members)
  if t2.text = "{" then do
    let members ← parseStructMembers
    pure (mk (some members))
  else
    match tag? with
    | some _ => pure (mk none)
    | none => throwUnexpected t2

private partial def parseStructMembers : P (List struct_declaration) := do
  let _ ← expectText "{"
  structMemberLoop []

private partial def structMemberLoop (acc : List struct_declaration) :
    P (List struct_declaration) := do
  let t ← current
  if t.text = "}" then do
    advance
    pure acc.reverse
  else if t.text = ";" then do
    advance
    structMemberLoop acc
  else do
    let leading ← parseAttrs
    if (← peekText) = "_Static_assert" then refuse "Struct_assert"
    let sp ← parseSpecifiers false
    let decls ← if (← peekText) = ";" then pure [] else parseStructDeclarators
    let _ ← expectText ";"
    let sd := Struct_declaration (Attrs leading) sp.specifier_attributes
      sp.type_specifiers sp.type_qualifiers sp.alignment_specifiers decls
    structMemberLoop (sd :: acc)

private partial def parseStructDeclarators : P (List struct_declarator) := do
  if (← peekText) = ":" then refuse "SDecl_bitfield"
  let (d, _) ← parseDeclarator .noName
  if (← peekText) = ":" then refuse "SDecl_bitfield"
  let rest ← if (← peekText) = "," then do
                advance
                parseStructDeclarators
              else pure []
  pure (SDecl_simple d :: rest)

private partial def parseAlignment : P alignment_specifier := do
  let _ ← expectText "_Alignas"
  let _ ← expectText "("
  let t ← current
  let isTy ← typeNameStartTok t
  if isTy then do
    let ty ← parseTypeName
    let _ ← expectText ")"
    pure (AS_type ty)
  else do
    let e ← parseCond
    let _ ← expectText ")"
    pure (AS_expr e)

/- ### Declarators and type names -/

private partial def parseDeclarator (mode : NameMode) :
    P (declarator × String) := do
  let t ← current
  let ptr ←
    if t.text = "*" then do
      let p ← parsePointer
      pure (some p)
    else pure none
  let (dd, name) ← parseDirect mode
  match mode with
  | .typedef => declareName name true
  | .var => declareName name false
  | .noName => pure ()
  pure (Declarator ptr dd, name)

private partial def parsePointer : P pointer_declarator := do
  let star ← expectText "*"
  let ats ← parseAttrs
  let quals ← parseQualList
  let tail ←
    if (← peekText) = "*" then do
      let p ← parsePointer
      pure (some p)
    else pure none
  pure (PDecl (CerbLocation.Loc.point star.pos) (Attrs ats) quals tail)

private partial def parseQualList : P (List cabs_type_qualifier) := do
  let t ← current
  match qualifierOf t.text with
  | some q => do
      advance
      let rest ← parseQualList
      pure (q :: rest)
  | none =>
      if t.text = "_Atomic" then refuse "Q_Atomic" else pure []

private partial def parseDirect (mode : NameMode) :
    P (direct_declarator × String) := do
  let t ← current
  if t.text = "(" then do
    advance
    let (inner, name) ← parseDeclarator mode
    let _ ← expectText ")"
    parseSuffixes mode (DDecl_declarator inner) name
  else if t.kind == .ident then do
    advance
    let ats ← parseAttrs
    parseSuffixes mode
      (DDecl_identifier (Attrs ats) (Identifier (CerbLocation.Loc.point t.pos) t.text)) t.text
  else throwUnexpected t

private partial def parseSuffixes (mode : NameMode) (base : direct_declarator)
    (name : String) : P (direct_declarator × String) := do
  let t ← current
  if t.text = "[" then do
    let ad ← parseArrayDecl
    let ats ← parseAttrs
    let ad' := match ad with
      | ADecl loc _ q isStatic size =>
          ADecl loc (Attrs ats) q isStatic size
    parseSuffixes mode (DDecl_array base ad') name
  else if t.text = "(" then do
    let ptl ← parseFunctionDecl
    let ats ← parseAttrs
    let ptl' := match ptl with
      | Params ps variadic _ => Params ps variadic (Attrs ats)
    parseSuffixes mode (DDecl_function base ptl') name
  else pure (base, name)

private partial def parseArrayDecl : P array_declarator := do
  let lb ← expectText "["
  let firstStatic ← if (← peekText) = "static" then do advance; pure true else pure false
  let quals ← parseQualList
  let isStatic ← if firstStatic then pure true
                  else if (← peekText) = "static" then do
                    advance
                    pure true
                  else pure false
  let size ←
    if (← peekText) = "]" then pure none
    else if (← peekText) = "*" then refuse "ADeclSize_asterisk"
    else do
      let e ← parseAssign
      pure (some (ADeclSize_expression e))
  let _ ← expectText "]"
  pure (ADecl (CerbLocation.Loc.point lb.pos) (Attrs []) quals isStatic size)

private partial def parseFunctionDecl : P parameter_type_list := do
  let _ ← expectText "("
  if (← peekText) = ")" then do
    advance
    pure (Params [] false (Attrs []))
  else do
    let (ps, variadic) ← parseParamList
    let _ ← expectText ")"
    pure (Params ps variadic (Attrs []))

private partial def parseParamList :
    P (List parameter_declaration × Bool) := do
  let p ← parseParam
  paramTail [p]

private partial def paramTail (acc : List parameter_declaration) :
    P (List parameter_declaration × Bool) := do
  if (← peekText) = "," then do
    advance
    if (← peekText) = "..." then do
      advance
      pure (acc, true)
    else do
      let p ← parseParam
      paramTail (acc ++ [p])
  else pure (acc, false)

private partial def parseParam : P parameter_declaration := do
  let ats ← parseAttrs
  let sp ← parseSpecifiers true
  if specsEmpty sp then refuse "identifier_list"
  let named ← do
    let s ← get
    pure (declStartsNamed s.rest)
  if named then do
    let (d, _) ← parseDeclarator .var
    pure (PDeclaration_decl (Attrs ats) sp d)
  else do
    let abs ← parseAbstract
    pure (PDeclaration_abs_decl (Attrs ats) sp abs)

private partial def parseAbstract : P (Option abstract_declarator) := do
  let t ← current
  if t.text = "*" then do
    let p ← parsePointer
    let t2 ← current
    if t2.text = "[" then refuse "DAbs_array"
    else if t2.text = "(" then refuse "DAbs_function"
    else pure (some (AbsDecl_pointer p))
  else if t.text = "(" then refuse "AbsDecl_direct"
  else pure none

private partial def parseTypeName : P type_name := do
  let sp ← parseSpecifiers false
  let abs ← parseAbstract
  pure (Type_name sp.specifier_attributes sp.type_specifiers
    sp.type_qualifiers sp.alignment_specifiers abs)

/- ### Initializers -/

private partial def parseInitializer : P initializer_ := do
  let t ← current
  if t.text = "{" then do
    advance
    let elems ← parseInitList
    let _ ← expectText "}"
    pure (Init_list (CerbLocation.Loc.point t.pos) elems)
  else do
    let e ← parseAssign
    pure (Init_expr e)

private partial def parseInitList :
    P (List (Option (List designator) × initializer_)) := do
  if (← peekText) = "}" then pure []
  else do
    let e ← parseInitElement
    initListTail [e]

private partial def initListTail
    (acc : List (Option (List designator) × initializer_)) :
    P (List (Option (List designator) × initializer_)) := do
  if (← peekText) = "," then do
    advance
    if (← peekText) = "}" then pure acc
    else do
      let e ← parseInitElement
      initListTail (acc ++ [e])
  else pure acc

private partial def parseInitElement :
    P (Option (List designator) × initializer_) := do
  let t ← current
  let designators ←
    if t.text = "." || t.text = "[" then do
      let ds ← parseDesignation
      pure (some ds)
    else pure none
  let init ← parseInitializer
  pure (designators, init)

private partial def parseDesignation : P (List designator) := do
  let ds ← parseDesignatorList
  let _ ← expectText "="
  pure ds

private partial def parseDesignatorList : P (List designator) := do
  let d ← parseDesignator
  let t ← current
  if t.text = "." || t.text = "[" then do
    let rest ← parseDesignatorList
    pure (d :: rest)
  else pure [d]

private partial def parseDesignator : P designator := do
  let t ← current
  if t.text = "[" then refuse "Desig_array"
  else if t.text = "." then do
    advance
    let id ← parseAttrIdent
    pure (Desig_member id)
  else throwUnexpected t

/- ### Declarations -/

private partial def parseDeclaration (leadingAttrs : List attribute0) :
    P cabs_declaration := do
  if (← peekText) = "_Static_assert" then parseStaticAssertDecl
  else do
    let sp ← parseSpecifiers true
    let mode := if hasTypedef sp then NameMode.typedef else NameMode.var
    let idecls ← parseInitDecls mode
    let _ ← expectText ";"
    pure (Declaration_base (Attrs leadingAttrs) sp idecls)

private partial def parseStaticAssertDecl : P cabs_declaration := do
  let _ ← expectText "_Static_assert"
  let _ ← expectText "("
  let e ← parseCond
  let _ ← expectText ","
  let lit ← parseStringLit
  let _ ← expectText ")"
  let _ ← expectText ";"
  pure (Declaration_static_assert (Static_assert e lit))

private partial def parseInitDecls (mode : NameMode) : P (List init_declarator) := do
  if (← peekText) = ";" then pure []
  else do
    let first ← parseOneInitDecl mode
    let rest ← parseInitDeclsTail mode
    pure (first :: rest)

private partial def parseInitDeclsTail (mode : NameMode) :
    P (List init_declarator) := do
  if (← peekText) = "," then do
    advance
    let first ← parseOneInitDecl mode
    let rest ← parseInitDeclsTail mode
    pure (first :: rest)
  else pure []

private partial def parseOneInitDecl (mode : NameMode) : P init_declarator := do
  let start ← current
  let (d, _) ← parseDeclarator mode
  let init ← parseInitAfterDecl
  pure (InitDecl (CerbLocation.Loc.point start.pos) d init)

private partial def parseInitAfterDecl : P (Option initializer_) := do
  if (← peekText) = "=" then do
    advance
    let i ← parseInitializer
    pure (some i)
  else pure none

/- ### Strings and constants -/

private partial def parseStringLit :
    P (Option cabs_encoding_prefix ×
        List (CerbLocation.Loc × List String)) := do
  let t ← current
  let (pref, body) := splitStringToken t.text
  advance
  stringLitTail pref [(CerbLocation.Loc.point t.pos, splitBody body.toList)]

private partial def stringLitTail (pref : Option cabs_encoding_prefix)
    (comps : List (CerbLocation.Loc × List String)) :
    P (Option cabs_encoding_prefix ×
        List (CerbLocation.Loc × List String)) := do
  let t ← current
  if t.kind == .stringLit then do
    advance
    let (p2, body) := splitStringToken t.text
    let pref' ← mergePrefix pref p2
    stringLitTail pref' (comps ++ [(CerbLocation.Loc.point t.pos, splitBody body.toList)])
  else pure (pref, comps)

private partial def mergePrefix (a b : Option cabs_encoding_prefix) :
    P (Option cabs_encoding_prefix) :=
  match a, b with
  | some x, some y => if x == y then pure (some x) else refuse "cabs_encoding_prefix"
  | some x, none => pure (some x)
  | none, some y => pure (some y)
  | none, none => pure none

/- ### Statements -/

private partial def parseStatement : P cabs_statement := do
  let t ← current
  let ats ← parseAttrs
  parseStatementWith ats t.pos

private partial def parseStatementWith (ats : List attribute0)
    (pos : CerbLocation.Pos) : P cabs_statement := do
  let core ← parseStatementCore
  pure (CabsStatement (CerbLocation.Loc.point pos) (Attrs ats) core)

private partial def parseStatementCore : P cabs_statement_ := do
  let t ← current
  match t.text with
  | "{" => do
      let items ← parseBlock
      pure (CabsSblock items)
  | "if" => do
      advance
      let _ ← expectText "("
      let c ← parseExpr
      let _ ← expectText ")"
      let s1 ← parseStatement
      if (← peekText) = "else" then do
        advance
        let s2 ← parseStatement
        pure (CabsSif c s1 (some s2))
      else pure (CabsSif c s1 none)
  | "while" => do
      advance
      let _ ← expectText "("
      let c ← parseExpr
      let _ ← expectText ")"
      let body ← parseStatement
      pure (CabsSwhile c body)
  | "do" => do
      advance
      let body ← parseStatement
      let _ ← expectText "while"
      let _ ← expectText "("
      let c ← parseExpr
      let _ ← expectText ")"
      let _ ← expectText ";"
      pure (CabsSdo c body)
  | "for" => do
      advance
      let _ ← expectText "("
      let clause ←
        if (← peekText) = ";" then do
          advance
          pure none
        else do
          let dc ← current
          let isDecl ← startsDecl dc
          if isDecl then do
            let ats ← parseAttrs
            let d ← parseDeclaration ats
            pure (some (FC_decl (CerbLocation.Loc.point dc.pos) d))
          else do
            let e ← parseExpr
            let _ ← expectText ";"
            pure (some (FC_expr e))
      let cond ←
        if (← peekText) = ";" then pure none
        else do
          let e ← parseExpr
          pure (some e)
      let _ ← expectText ";"
      let upd ←
        if (← peekText) = ")" then pure none
        else do
          let e ← parseExpr
          pure (some e)
      let _ ← expectText ")"
      let body ← parseStatement
      pure (CabsSfor clause cond upd body)
  | "return" => do
      advance
      let e ←
        if (← peekText) = ";" then pure none
        else do
          let e ← parseExpr
          pure (some e)
      let _ ← expectText ";"
      pure (CabsSreturn e)
  | "break" => do
      advance
      let _ ← expectText ";"
      pure CabsSbreak
  | "continue" => do
      advance
      let _ ← expectText ";"
      pure CabsScontinue
  | "switch" => refuse "CabsSswitch"
  | "case" => do
      let s ← get
      refuse (if scanCaseRange s.rest.tail then "CabsScaseGNU" else "CabsScase")
  | "default" => refuse "CabsSdefault"
  | "goto" => refuse "CabsSgoto"
  | "asm" => refuse "CabsSasm"
  | "__asm__" => refuse "CabsSasm"
  | "__volatile__" => refuse "__volatile__"
  | "{-{" => refuse "CabsSpar"
  | ";" => do
      advance
      pure CabsSnull
  | _ =>
      if t.kind == .ident then do
        let t1 ← peekAt 1
        match t1 with
        | some x => if x.text = ":" then refuse "CabsSlabel"
                    else parseExprStatement
        | none => parseExprStatement
      else parseExprStatement

private partial def parseExprStatement : P cabs_statement_ := do
  let e ← parseExpr
  let _ ← expectText ";"
  pure (CabsSexpr e)

private partial def parseBlock : P (List cabs_statement) := do
  pushScope
  let _ ← expectText "{"
  let items ← parseBlockItems []
  popScope
  pure items

private partial def parseBlockItems (acc : List cabs_statement) :
    P (List cabs_statement) := do
  let t ← current
  if t.text = "}" then do
    advance
    pure acc.reverse
  else if t.kind == .eof then throwUnexpected t
  else do
    let item ← parseBlockItem
    parseBlockItems (item :: acc)

private partial def parseBlockItem : P cabs_statement := do
  let t ← current
  if t.text = "[[" then do
    let ats ← parseAttrSeq
    if (← peekText) = ";" then do
      advance
      pure (CabsStatement (CerbLocation.Loc.point t.pos) (Attrs ats) CabsSnull)
    else do
      let dc ← current
      let isDecl ← startsDecl dc
      if isDecl then do
        let d ← parseDeclaration ats
        pure (CabsStatement (CerbLocation.Loc.point t.pos) (Attrs []) (CabsSdecl d))
      else parseStatementWith ats t.pos
  else do
    let isDecl ← startsDecl t
    if isDecl then do
      let d ← parseDeclaration []
      pure (CabsStatement (CerbLocation.Loc.point t.pos) (Attrs []) (CabsSdecl d))
    else parseStatement

/- ### Expressions -/

private partial def mkExpr (pos : CerbLocation.Pos) (e : cabs_expression_) :
    cabs_expression :=
  CabsExpression (CerbLocation.Loc.point pos) e

private partial def parseExpr : P cabs_expression := do
  let first ← parseAssign
  exprTail first

private partial def exprTail (acc : cabs_expression) : P cabs_expression := do
  let t ← current
  if t.text = "," then do
    advance
    let rhs ← parseAssign
    exprTail (mkExpr t.pos (CabsEcomma acc rhs))
  else pure acc

private partial def parseAssign : P cabs_expression := do
  let lhs ← parseCond
  let t ← current
  match assignOpOf t.text with
  | some op => do
      advance
      let rhs ← parseAssign
      pure (mkExpr t.pos (CabsEassign op lhs rhs))
  | none => pure lhs

private partial def parseCond : P cabs_expression := do
  let c ← parseLogOr
  let t ← current
  if t.text = "?:" then refuse "CabsEcondGNU"
  else if t.text = "?" then do
    advance
    if (← peekText) = ":" then refuse "CabsEcondGNU"
    else do
      let e2 ← parseExpr
      let _ ← expectText ":"
      let e3 ← parseCond
      pure (mkExpr t.pos (CabsEcond c e2 e3))
  else pure c

private partial def parseLogOr : P cabs_expression :=
  parseBinLevel parseLogAnd [("||", CabsOr)]

private partial def parseLogAnd : P cabs_expression :=
  parseBinLevel parseBor [("&&", CabsAnd)]

private partial def parseBor : P cabs_expression :=
  parseBinLevel parseBxor [("|", CabsBor)]

private partial def parseBxor : P cabs_expression :=
  parseBinLevel parseBand [("^", CabsBxor)]

private partial def parseBand : P cabs_expression :=
  parseBinLevel parseEq [("&", CabsBand)]

private partial def parseEq : P cabs_expression :=
  parseBinLevel parseRel [("==", CabsEq), ("!=", CabsNe)]

private partial def parseRel : P cabs_expression :=
  parseBinLevel parseShift [("<", CabsLt), (">", CabsGt),
    ("<=", CabsLe), (">=", CabsGe)]

private partial def parseShift : P cabs_expression :=
  parseBinLevel parseAdd [("<<", CabsShl), (">>", CabsShr)]

private partial def parseAdd : P cabs_expression :=
  parseBinLevel parseMul [("+", CabsAdd), ("-", CabsSub)]

private partial def parseMul : P cabs_expression :=
  parseBinLevel parseCast [("*", CabsMul), ("/", CabsDiv), ("%", CabsMod)]

private partial def parseBinLevel (next : P cabs_expression)
    (ops : List (String × cabs_binary_operator)) : P cabs_expression := do
  let first ← next
  binLoop next ops first

private partial def binLoop (next : P cabs_expression)
    (ops : List (String × cabs_binary_operator)) (acc : cabs_expression) :
    P cabs_expression := do
  let t ← current
  match ops.find? (fun p => p.1 = t.text) with
  | some (_, op) => do
      advance
      let rhs ← next
      binLoop next ops (mkExpr t.pos (CabsEbinary op acc rhs))
  | none => pure acc

private partial def parseCast : P cabs_expression := do
  let t ← current
  if t.text = "(" then do
    let t2 ← peekAt 1
    let isTy ← match t2 with
      | some x => typeNameStartTok x
      | none => pure false
    if isTy then do
      advance
      let ty ← parseTypeName
      let _ ← expectText ")"
      if (← peekText) = "{" then refuse "CabsEcompound"
      let e ← parseCast
      pure (mkExpr t.pos (CabsEcast ty e))
    else parseUnary
  else parseUnary

private partial def parseUnary : P cabs_expression := do
  let t ← current
  if t.text = "++" then do
    advance
    let e ← parseUnary
    pure (mkExpr t.pos (CabsEpreincr e))
  else if t.text = "--" then do
    advance
    let e ← parseUnary
    pure (mkExpr t.pos (CabsEpredecr e))
  else if t.text = "&" || t.text = "*" || t.text = "+" || t.text = "-" ||
      t.text = "~" || t.text = "!" then do
    advance
    let e ← parseCast
    pure (mkExpr t.pos (CabsEunary (unaryOpOf t.text) e))
  else if t.text = "&&" then refuse "CabsElabel_addressGNU"
  else if t.text = "sizeof" then do
    advance
    if (← peekText) = "(" then do
      let t2 ← peekAt 1
      let isTy ← match t2 with
        | some x => typeNameStartTok x
        | none => pure false
      if isTy then do
        let _ ← expectText "("
        let ty ← parseTypeName
        let _ ← expectText ")"
        pure (mkExpr t.pos (CabsEsizeof_type ty))
      else do
        let e ← parseUnary
        pure (mkExpr t.pos (CabsEsizeof_expr e))
    else do
      let e ← parseUnary
      pure (mkExpr t.pos (CabsEsizeof_expr e))
  else if t.text = "_Alignof" then do
    advance
    let _ ← expectText "("
    let ty ← parseTypeName
    let _ ← expectText ")"
    pure (mkExpr t.pos (CabsEalignof ty))
  else parsePostfix

private partial def parsePostfix : P cabs_expression := do
  let e ← parsePrimary
  postfixTail e

private partial def postfixTail (e : cabs_expression) : P cabs_expression := do
  let t ← current
  if t.text = "[" then do
    advance
    let i ← parseExpr
    let _ ← expectText "]"
    postfixTail (mkExpr t.pos (CabsEsubscript e i))
  else if t.text = "(" then do
    advance
    let args ← parseArgs
    let _ ← expectText ")"
    postfixTail (mkExpr t.pos (CabsEcall e args none))
  else if t.text = "." then do
    advance
    let id ← parseAttrIdent
    postfixTail (mkExpr t.pos (CabsEmemberof e id))
  else if t.text = "->" then do
    advance
    let id ← parseAttrIdent
    postfixTail (mkExpr t.pos (CabsEmemberofptr e id))
  else if t.text = "++" then do
    advance
    postfixTail (mkExpr t.pos (CabsEpostincr e))
  else if t.text = "--" then do
    advance
    postfixTail (mkExpr t.pos (CabsEpostdecr e))
  else pure e

private partial def parseArgs : P (List cabs_expression) := do
  if (← peekText) = ")" then pure []
  else do
    let first ← parseAssign
    argsTail [first]

private partial def argsTail (acc : List cabs_expression) :
    P (List cabs_expression) := do
  if (← peekText) = "," then do
    advance
    let e ← parseAssign
    argsTail (acc ++ [e])
  else pure acc

private partial def parsePrimary : P cabs_expression := do
  let t ← current
  match t.kind with
  | .ident => do
      advance
      pure (mkExpr t.pos (CabsEident (Identifier (CerbLocation.Loc.point t.pos) t.text)))
  | .intLit => do
      advance
      match splitIntegerToken t with
      | .ok (body, suf) => pure (mkExpr t.pos (CabsEconst (CabsInteger_const (body, suf))))
      | .error e => throw e
  | .floatLit => refuse "CabsFloating_const"
  | .charLit => do
      advance
      let (pref, body) := splitCharToken t.text
      pure (mkExpr t.pos (CabsEconst (CabsCharacter_const (pref, body))))
  | .stringLit => do
      let lit ← parseStringLit
      pure (mkExpr t.pos (CabsEstring lit))
  | .punct =>
      if t.text = "(" then do
        let t2 ← peekAt 1
        match t2 with
        | some x => if x.text = "{" then refuse "CabsEgcc_statement"
        | none => pure ()
        advance
        let e ← parseExpr
        let _ ← expectText ")"
        match e with
        | CabsExpression _ inner => pure (CabsExpression (CerbLocation.Loc.point t.pos) inner)
      else throwUnexpected t
  | .keyword =>
      if t.text = "assert" then do
        advance
        let _ ← expectText "("
        let e ← parseAssign
        let _ ← expectText ")"
        pure (mkExpr t.pos (CabsEassert e))
      else if t.text = "offsetof" then do
        advance
        let _ ← expectText "("
        let ty ← parseTypeName
        let _ ← expectText ","
        let id ← parseAttrIdent
        let _ ← expectText ")"
        pure (mkExpr t.pos (CabsEoffsetof ty id))
      else if t.text = "_Generic" then refuse "CabsEgeneric"
      else if t.text = "__cerb_printtype" then refuse "CabsEprint_type"
      else if t.text = "__BMC_ASSUME" then refuse "CabsEbmc_assume"
      else if t.text = "__cerb_va_start" then refuse "CabsEva_start"
      else if t.text = "__cerb_va_copy" then refuse "CabsEva_copy"
      else if t.text = "__cerb_va_arg" then refuse "CabsEva_arg"
      else if t.text = "__cerb_va_end" then refuse "CabsEva_end"
      else if t.text = "__builtin_types_compatible_p" then refuse "CabsEbuiltinGNU"
      else if t.text = "__builtin_choose_expr" then refuse "CabsEbuiltinGNU"
      else throwUnexpected t
  | .eof => throwUnexpected t

/- ### Translation unit -/

private partial def parseTranslationUnit : P translation_unit := do
  let ds ← parseExternalList []
  pure (TUnit ds.reverse)

private partial def parseExternalList (acc : List external_declaration) :
    P (List external_declaration) := do
  let t ← current
  if t.kind == .eof then pure acc
  else do
    let d ← parseExternal
    parseExternalList (d :: acc)

private partial def parseExternal : P external_declaration := do
  let t ← current
  if t.text = "[[" then do
    let ats ← parseAttrSeq
    if (← peekText) = ";" then refuse "Declaration_attribute"
    else parseDeclOrFunc ats t.pos
  else if t.text = "_Static_assert" then do
    let d ← parseStaticAssertDecl
    pure (EDecl_decl d)
  else parseDeclOrFunc [] t.pos

private partial def parseDeclOrFunc (ats : List attribute0)
    (pos : CerbLocation.Pos) : P external_declaration := do
  let sp ← parseSpecifiers true
  if (← peekText) = ";" then do
    advance
    pure (EDecl_decl (Declaration_base (Attrs ats) sp []))
  else do
    let isTd := hasTypedef sp
    let mode := if isTd then NameMode.typedef else NameMode.var
    let start ← current
    let (d, _) ← parseDeclarator mode
    let t ← current
    if t.text = "{" then do
      let body ← parseBlock
      pure (EDecl_func (FunDef (CerbLocation.Loc.point pos) (Attrs ats) sp d
        (CabsStatement (CerbLocation.Loc.point t.pos) (Attrs []) (CabsSblock body))))
    else do
      let init ← parseInitAfterDecl
      let rest ← parseInitDeclsTail mode
      let _ ← expectText ";"
      pure (EDecl_decl (Declaration_base (Attrs ats) sp
        (InitDecl (CerbLocation.Loc.point start.pos) d init :: rest)))

end

/- ## Entry point -/

/-- Parse preprocessed C text. `inputPath` is the position's constant
`lexingFile`; `src` is the preprocessed source. Lexer errors propagate
unchanged; a construct outside the admitted set returns
`kind = .unsupportedConstruct` naming the outermost Cabs constructor at its
first token. -/
def parseUnit (inputPath : String) (src : String) :
    Except ParseError translation_unit :=
  match Lexer.lex inputPath src with
  | .error e => .error e
  | .ok toks =>
      let st : PState := { rest := toks, scopes := [initialScope] }
      match parseTranslationUnit st with
      | .error e => .error e
      | .ok (tu, _) => .ok tu

end Sealean.C.Frontend.Parser
