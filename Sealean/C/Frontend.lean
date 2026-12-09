/-
The checked C source boundary: a trusted front end for the admitted C subset,
and the command that reifies the shipped translation unit.

This module is trusted machinery. It reads `c/json_parser.c` and
`c/json_parser.h` (the caller passes their bytes with `include_str`), expands
the header, parses the admitted subset, types and lowers the required functions
to the core statement form, and emits one definitional equality per function
against the proved model. The kernel checks the equality; this module is the
part that is not checked.

The front end is an independent reconstruction. `docs/planning/sealean-c-source-correctness-handoff-09494ff.md`
names a review commit `09494ff` that is not present in this repository or any
local object database; no bytes are taken from it, and no bridge, placeholder
or axiom stands in for it. What the front end guarantees is exactly what the
command emits: for each of `json_parse`, `json_lex`, `json_machine`,
`grammar_step` and `scan_number`, a term built from the bytes at elaboration
time, and the kernel equality of that term with the proved model. A changed C
branch or store changes the term and the equality fails; `tools/check_parser_source.sh --negative`
exercises that.

The admitted subset for the five elaborated functions is exactly what they
use: `uint64_t`, `uint8_t`, pointers to them, `const`, local declarations with
initializers, assignment, `if`/`else if`/`else`, `while`, `return`, calls to
the summarised helpers, the operators `+ - * / %`, `== != < <= > >=`, `&&`,
`||`, and one conditional expression in an assignment. A caller that reifies a
helper body also admits unary `!` and supplies the kernel binding for each of
that body's static calls through `sourceFuncExprWithKernels`; the gate passes
no extra binding. Anything else in an elaborated function is an error, never a
silent guess.

Two shape rules are calibrated to the proved models rather than to a general
pretty-printer, and the kernel check is what validates them:

* A function body is a right-nested `Stmt.seq` chain whose innermost statement
  is the body's last statement.
* A nested compound statement is the statement itself when it has one
  statement, `Stmt.seq` of the two when it has two, and
  `List.foldr Stmt.seq .skip` from three on. The shipped models spell the
  lexer's six-statement `if` body (`Sealean/Examples/ParserFull.lean:4573`) and
  the machine's four-statement loop body (`Sealean/Examples/ParserFull.lean:6600`)
  with a trailing `.skip`, and every shorter nested block without one.

`&&` is normalised right and `||` is left-nested; the comparison type is the
type of the non-literal operand; arithmetic is performed at the context type.
These are the models' spellings; the kernel equality accepts nothing else.
-/

import Lean
import Sealean.Examples.ParserFull
import Sealean.Examples.Number

open Lean Elab Command Meta

namespace Sealean.C.Frontend

/-! ## The admitted types -/

/-- The C types admitted at the boundary. `uint8_t` and `uint64_t` come from
`<stdint.h>`; `const` is ignored; pointers are 64-bit offsets into a block. -/
inductive CTy where
  | cvoid
  | u8
  | u64
  | ptr (t : CTy)
  deriving DecidableEq, Repr

/-- The C type a value of the admitted subset has at the core level. -/
def mapTy : CTy → Ty
  | .cvoid => .void
  | .u8 => .u8
  | .u64 => .u64
  | .ptr t => .ptr (mapTy t)

/-! ## Lexical layer: comments, tokens -/

/-- A C token of the admitted subset. -/
inductive Tok where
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

/-- Remove comments from one line, tracking whether a block comment is open.
A comment is replaced by a space so that the code on either side cannot merge. -/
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

/-! ## Program model -/

/-- A top-level prototype. -/
private structure CDecl where
  name : String
  ret : CTy
  params : List (String × CTy)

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

/-! ## The untyped C syntax -/

/-- Binary operators, in the precedence the parser gives them. -/
inductive COp where
  | add | sub | mul | div | mod
  | eq | ne | lt | le | gt | ge
  | land | lor
  deriving DecidableEq, Repr

/-- Unary operators. -/
inductive CUnOp where
  | not | neg
  deriving DecidableEq, Repr

/-- The untyped C expressions of the admitted subset. -/
inductive CExpr where
  | num (n : Nat)
  | var (s : String)
  | bin (op : COp) (a b : CExpr)
  | un (op : CUnOp) (a : CExpr)
  | call (f : String) (args : List CExpr)
  | index (a i : CExpr)
  | ternary (c a b : CExpr)
  deriving Repr

/-- Assignment targets. -/
inductive CLV where
  | var (s : String)
  | index (a i : CExpr)
  deriving Repr

/-- Statements of the admitted subset. -/
inductive CStmt where
  | decl (name : String) (ty : CTy) (init : CExpr)
  | assign (lv : CLV) (rhs : CExpr)
  | ite (c : CExpr) (t : CStmt) (e : Option CStmt)
  | while (c : CExpr) (body : CStmt)
  | block (ss : List CStmt)
  | ret (e : Option CExpr)
  deriving Repr

/-- A parsed function definition. -/
private structure CFunc where
  name : String
  ret : CTy
  params : List (String × CTy)
  body : List CStmt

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
  | .ident "void" => true
  | _ => false

private def parseCType : PM CTy := do
  let t ← peek
  if t = .ident "const" then advance else pure ()
  let t ← peek
  let base ← match t with
    | .ident "uint8_t" => do
        advance
        pure CTy.u8
    | .ident "uint64_t" => do
        advance
        pure CTy.u64
    | .ident "void" => do
        advance
        pure CTy.cvoid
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
    pure (.ternary c a b)
  else pure c

private partial def parseOr : PM CExpr := do
  let l ← parseAnd
  parseBinAux parseAnd [("||", .lor)] l

private partial def parseAnd : PM CExpr := do
  let l ← parseEq
  parseBinAux parseEq [("&&", .land)] l

private partial def parseEq : PM CExpr := do
  let l ← parseRel
  parseBinAux parseRel [("==", .eq), ("!=", .ne)] l

private partial def parseRel : PM CExpr := do
  let l ← parseAdd
  parseBinAux parseAdd [("<", .lt), ("<=", .le), (">", .gt), (">=", .ge)] l

private partial def parseAdd : PM CExpr := do
  let l ← parseMul
  parseBinAux parseMul [("+", .add), ("-", .sub)] l

private partial def parseMul : PM CExpr := do
  let l ← parseUnary
  parseBinAux parseUnary [("*", .mul), ("/", .div), ("%", .mod)] l

private partial def parseBinAux (next : PM CExpr) (ops : List (String × COp))
    (left : CExpr) : PM CExpr := do
  let t ← peek
  match t with
  | .sym s =>
      match ops.find? (fun p => p.1 = s) with
      | some (_, op) => do
          advance
          let right ← next
          parseBinAux next ops (.bin op left right)
      | none => pure left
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
  | .sym "(" =>
      match e with
      | .var f => do
          advance
          let args ← parseArgs
          expectSym ")"
          parsePostfixAux (.call f args)
      | _ => fail "call target is not a function name"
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

private def parseDecl : PM CStmt := do
  let ty ← parseCType
  let name ← parseIdent
  expectSym "="
  let init ← parseTernary
  expectSym ";"
  pure (.decl name ty init)

mutual

private partial def parseStmt : PM CStmt := do
  let t ← peek
  match t with
  | .sym "{" => do
      advance
      let ss ← parseStmts
      expectSym "}"
      pure (.block ss)
  | .ident "while" => do
      advance
      expectSym "("
      let c ← parseTernary
      expectSym ")"
      let b ← parseStmt
      pure (.while c b)
  | .ident "if" => do
      advance
      expectSym "("
      let c ← parseTernary
      expectSym ")"
      let th ← parseStmt
      let hasElse ← acceptIdent "else"
      let el ← (if hasElse then (some <$> parseStmt) else pure none)
      pure (.ite c th el)
  | .ident "return" => do
      advance
      let e ← (match (← peek) with
        | .sym ";" => pure none
        | _ => some <$> parseTernary)
      expectSym ";"
      pure (.ret e)
  | t =>
      if isTypeStart t then parseDecl
      else do
        let lhs ← parseTernary
        expectSym "="
        let rhs ← parseTernary
        expectSym ";"
        match lhs with
        | .var x => pure (.assign (.var x) rhs)
        | .index a i => pure (.assign (.index a i) rhs)
        | _ => fail "assignment target is not a variable or an index"

private partial def parseStmts : PM (List CStmt) := do
  let t ← peek
  match t with
  | .sym "}" => pure []
  | .eof => pure []
  | _ => do
      let s ← parseStmt
      let rest ← parseStmts
      pure (s :: rest)

end

private def parseParam : PM (String × CTy) := do
  let ty ← parseCType
  let name ← parseIdent
  pure (name, ty)

private partial def parseParamsAux (acc : List (String × CTy)) : PM (List (String × CTy)) := do
  let more ← acceptSym ","
  if more then do
    let p ← parseParam
    parseParamsAux (acc ++ [p])
  else pure acc

private def parseParams : PM (List (String × CTy)) := do
  let t ← peek
  match t with
  | .sym ")" => pure []
  | _ => do
      let p ← parseParam
      parseParamsAux [p]

private def parseFunctionBody : PM (List CStmt) := do
  expectSym "{"
  let ss ← parseStmts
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

/-! ## The parsed program -/

private structure Program where
  funcs : List CFunc
  macros : List String

/-- Parse and cross-check the translation unit and its header. -/
private def parseProgram (tuText hdrText : String) : Except String Program := do
  let (hm, hdrToks) ← scanHeader (hdrText.splitOn "\n") false
    { guard := none, macros := [], includes := [], decls := [], closed := false } []
  if hm.guard.isNone then .error "header: missing #ifndef include guard"
  if !hm.closed then .error "header: missing #endif"
  if !hm.includes.contains "stdint.h" then .error "header: missing <stdint.h>"
  let (hdrFuncs, hdrDecls) ← runPM hdrToks.toArray parseTopAll
  if !hdrFuncs.isEmpty then .error "header: contains a function definition"
  let hd ← match hdrDecls.find? (fun d => d.name = "json_parse") with
    | some d => pure d
    | none => .error "header: missing the json_parse prototype"
  let (incs, tuToks) ← scanTU (tuText.splitOn "\n") false [] []
  if !incs.contains "json_parser.h" then
    .error "translation unit: does not include json_parser.h"
  let (funcs, _) ← runPM tuToks.toArray parseTopAll
  let fd ← match funcs.find? (fun f => f.name = "json_parse") with
    | some f => pure f
    | none => .error "translation unit: missing the json_parse definition"
  if hd.ret ≠ fd.ret then
    .error "header: json_parse return type disagrees with the definition"
  if hd.params.map (·.2) ≠ fd.params.map (·.2) then
    .error "header: json_parse parameter types disagree with the definition"
  pure { funcs := funcs, macros := hm.macros.map (·.1) }

/-! ## Lowering to the core statement form -/

mutual
inductive CIRE where
  | const (v : Val) (t : Ty)
  | var (x : String) (t : Ty)
  | deref (p : CIRE) (t : Ty)
  | addrOf (lv : CIRL)
  | unop (op : Val.UnOp) (e : CIRE) (t : Ty)
  | arith (op : Val.ArithOp) (a b : CIRE) (t : Ty)
  | cmp (op : Val.CmpOp) (a b : CIRE)
  | andThen (a b : CIRE)
  | orElse (a b : CIRE)
  deriving Repr

inductive CIRL where
  | local (x : String)
  | deref (p : CIRE) (t : Ty)
  | index (a i : CIRE) (t : Ty)
  deriving Repr
end

inductive CIRS where
  | skip
  | seq (a b : CIRS)
  | assign (lv : CIRL) (e : CIRE)
  | ite (c : CIRE) (t e : CIRS)
  | while (c : CIRE) (b : CIRS)
  | block (s : CIRS)
  | ret (e : Option CIRE)
  | extern (kernel : String) (args : List CIRE) (dest : Option String)
  deriving Repr

structure CIRFunc where
  name : String
  params : List (String × Ty)
  ret : Ty
  body : CIRS
  deriving Repr

mutual

private def CIRE.ty : CIRE → Ty
  | .const _ t => t
  | .var _ t => t
  | .deref _ t => t
  | .addrOf lv => .ptr lv.ty
  | .unop _ _ t => t
  | .arith _ _ _ t => t
  | .cmp _ _ _ => .bool
  | .andThen _ _ => .bool
  | .orElse _ _ => .bool

private def CIRL.ty : CIRL → Ty
  | .local _ => .void
  | .deref _ t => t
  | .index _ _ t => t

end

private structure LEnv where
  locals : List (String × CTy)
  funcs : List CFunc
  macros : List String
  retTy : Ty

private def lookupLocal (locals : List (String × CTy)) (x : String) : Option CTy :=
  (locals.find? (fun p => p.1 = x)).map (·.2)

private def cTypeOf (le : LEnv) : CExpr → Option CTy
  | .num _ => none
  | .var x => lookupLocal le.locals x
  | .index a _ =>
      match cTypeOf le a with
      | some (.ptr t) => some t
      | _ => none
  | .call f _ => (le.funcs.find? (fun g => g.name = f)).map (fun g => g.ret)
  | .bin op a b =>
      match op with
      | .add | .sub | .mul | .div | .mod =>
          match cTypeOf le a with
          | some t => some t
          | none => cTypeOf le b
      | _ => none
  | .un _ _ => none
  | .ternary _ _ _ => none

private def cmpTy (le : LEnv) (a b : CExpr) : Option Ty :=
  match cTypeOf le a, cTypeOf le b with
  | some x, some y => if x = y then some (mapTy x) else none
  | some x, none => some (mapTy x)
  | none, some y => some (mapTy y)
  | none, none => some .u64

private def checkAt (t : Ty) (e : CIRE) : Except String CIRE :=
  if e.ty = t then .ok e
  else .error s!"operand has type {repr e.ty}, expected {repr t}"

/-- An arithmetic operand at an integer type: an integer-typed expression, or a
boolean-typed comparison result, which C promotes to 0/1 and `Val.arith`
interprets at the result type. -/
private def arithOperand (t : Ty) (e : CIRE) : Except String CIRE :=
  if e.ty = .bool then .ok e else checkAt t e

private def arithOpOf : COp → Val.ArithOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod
  | _ => .add

private def cmpOpOf : COp → Val.CmpOp
  | .eq => .eq | .ne => .ne | .lt => .lt | .le => .le | .gt => .gt | .ge => .ge
  | _ => .eq

private def kernelNames : List String :=
  ["scan_token", "json_lex", "json_machine", "grammar_step",
   "scan_string", "literal", "rfc_number", "scan_number"]

private def flattenedAnd : CExpr → List CExpr
  | .bin .land a b => flattenedAnd a ++ flattenedAnd b
  | e => [e]

mutual

private partial def lowerExpr (le : LEnv) (expected : Option Ty) : CExpr → Except String CIRE
  | .num n =>
      match expected with
      | some t =>
          if t.isInteger && !t.isSigned && n < 2 ^ t.bitWidth then
            .ok (.const (.int (n : Int)) t)
          else .error s!"literal {n} does not fit {repr t}"
      | none => .error s!"literal {n} outside a typed context"
  | .var x =>
      if le.macros.contains x then .error s!"macro use in an elaborated body: {x}"
      else match lookupLocal le.locals x with
        | some ct => .ok (.var x (mapTy ct))
        | none => .error s!"unbound variable: {x}"
  | .index a i =>
      match cTypeOf le a with
      | some (.ptr ct) => do
          let arr ← lowerExpr le none a
          let idx ← lowerExpr le (some .u64) i
          let t := mapTy ct
          pure (.deref (.addrOf (.index arr idx t)) t)
      | _ => .error "indexing an expression that is not a pointer"
  | .call f _ => .error s!"call to {f} in expression position"
  | .bin op a b =>
      match op with
      | .land => lowerAndList le (flattenedAnd (.bin .land a b))
      | .lor => do
          let x ← lowerExpr le none a
          let y ← lowerExpr le none b
          pure (.orElse x y)
      | .eq | .ne | .lt | .le | .gt | .ge =>
          match cmpTy le a b with
          | none => .error "comparison operands have different types"
          | some t => do
              let x ← lowerExpr le (some t) a
              let y ← lowerExpr le (some t) b
              let x' ← checkAt t x
              let y' ← checkAt t y
              pure (.cmp (cmpOpOf op) x' y')
      | .add | .sub | .mul | .div | .mod =>
          match expected with
          | none => .error "arithmetic outside a typed context"
          | some t => do
              let x ← lowerExpr le (some t) a
              let y ← lowerExpr le (some t) b
              let x' ← arithOperand t x
              let y' ← arithOperand t y
              pure (.arith (arithOpOf op) x' y' t)
  | .un op a =>
      match op with
      | .not => do
          let x ← lowerExpr le none a
          pure (.unop .logicalNot x .bool)
      | .neg => .error "unsupported unary operator in an elaborated body"
  | .ternary _ _ _ => .error "a conditional is admitted only as an assignment's right side"

private partial def lowerAndList (le : LEnv) : List CExpr → Except String CIRE
  | [] => .error "empty conjunction"
  | [e] => lowerExpr le none e
  | e :: rest => do
      let x ← lowerExpr le none e
      let y ← lowerAndList le rest
      pure (.andThen x y)

end

private def lowerCall (le : LEnv) (f : String) (args : List CExpr) :
    Except String (String × List CIRE) := do
  if !kernelNames.contains f then .error s!"unknown callee: {f}"
  let fd ← match le.funcs.find? (fun g => g.name = f) with
    | some g => pure g
    | none => .error s!"callee {f} does not occur in the translation unit"
  if args.length ≠ fd.params.length then
    .error s!"call to {f}: wrong number of arguments"
  let irs ← (args.zip fd.params).mapM (fun p => do
    let t := mapTy p.2.2
    let x ← lowerExpr le (some t) p.1
    checkAt t x)
  pure (f, irs)

private def lowerLValue (le : LEnv) (lv : CLV) : Except String (CIRL × Ty) :=
  match lv with
  | .var x =>
      match lookupLocal le.locals x with
      | some ct => .ok (.local x, mapTy ct)
      | none => .error s!"unbound variable: {x}"
  | .index a i =>
      match cTypeOf le a with
      | some (.ptr ct) => do
          let arr ← lowerExpr le none a
          let idx ← lowerExpr le (some .u64) i
          let t := mapTy ct
          pure (.index arr idx t, t)
      | _ => .error "index target is not a pointer"

private def lowerAssign (le : LEnv) (lv : CLV) (rhs : CExpr) : Except String CIRS := do
  let (lvIR, t) ← lowerLValue le lv
  match rhs with
  | .call f args =>
      match lv with
      | .var x => do
          let (kd, argsIR) ← lowerCall le f args
          pure (.extern kd argsIR (some x))
      | .index _ _ => .error "a call assigned to a heap location is not admitted"
  | .ternary c a b => do
      let cIR ← lowerExpr le none c
      let aIR ← lowerExpr le (some t) a
      let bIR ← lowerExpr le (some t) b
      pure (.ite cIR (.assign lvIR aIR) (.assign lvIR bIR))
  | _ => do
      let r ← lowerExpr le (some t) rhs
      pure (.assign lvIR r)

mutual

private partial def lowerStmt (le : LEnv) : CStmt → Except String CIRS
  | .decl _ _ _ => .error "declaration in a nested block"
  | .assign lv rhs => lowerAssign le lv rhs
  | .ite c t e => do
      let cIR ← lowerExpr le none c
      let tIR ← lowerStmt le t
      match e with
      | none => pure (.ite cIR tIR .skip)
      | some e => do
          let eIR ← lowerStmt le e
          pure (.ite cIR tIR eIR)
  | .while c body => do
      let cIR ← lowerExpr le none c
      let bIR ← lowerStmt le body
      pure (.while cIR bIR)
  | .block ss => lowerNestedBlock le ss
  | .ret none => pure (.ret none)
  | .ret (some e) => do
      let eIR ← lowerExpr le (some le.retTy) e
      pure (.ret (some eIR))

private partial def lowerNestedBlock (le : LEnv) (ss : List CStmt) : Except String CIRS :=
  match ss with
  | [] => .ok .skip
  | [s] => lowerStmt le s
  | [s, t] => do
      let a ← lowerStmt le s
      let b ← lowerStmt le t
      pure (.seq a b)
  | _ => do
      let irs ← ss.mapM (lowerStmt le)
      pure (irs.foldr .seq .skip)

end

private def lowerTopStmt (le : LEnv) : CStmt → Except String (CIRS × LEnv)
  | .decl name ty init =>
      let le' := { le with locals := (name, ty) :: le.locals }
      match lowerExpr le' (some (mapTy ty)) init with
      | .ok e => .ok (.assign (.local name) e, le')
      | .error err => .error err
  | s => do
      let ir ← lowerStmt le s
      pure (ir, le)

private partial def lowerBody (le : LEnv) : List CStmt → Except String CIRS
  | [] => .ok .skip
  | [s] => do
      let (ir, _) ← lowerTopStmt le s
      pure ir
  | s :: rest => do
      let (ir, le') ← lowerTopStmt le s
      let restIR ← lowerBody le' rest
      pure (.seq ir restIR)

private def lowerFunc (prog : Program) (fd : CFunc) : Except String CIRFunc := do
  let le : LEnv :=
    { locals := fd.params, funcs := prog.funcs, macros := prog.macros, retTy := mapTy fd.ret }
  let body ← lowerBody le fd.body
  pure { name := fd.name, params := fd.params.map (fun p => (p.1, mapTy p.2)),
         ret := mapTy fd.ret, body := body }

/-! ## Reification -/

private def emitInt (n : Nat) : Lean.Expr :=
  mkApp (mkConst ``Int.ofNat) (mkNatLit n)

private def emitVal : Val → Lean.Expr
  | .undef => mkConst ``Sealean.Val.undef
  | .int n => mkApp (mkConst ``Sealean.Val.int) (emitInt n.toNat)
  | .ptr b o => mkApp2 (mkConst ``Sealean.Val.ptr) (mkNatLit b) (mkNatLit o)

private def emitTy : Ty → Lean.Expr
  | .void => mkConst ``Sealean.Ty.void
  | .bool => mkConst ``Sealean.Ty.bool
  | .u8 => mkConst ``Sealean.Ty.u8
  | .u16 => mkConst ``Sealean.Ty.u16
  | .u32 => mkConst ``Sealean.Ty.u32
  | .u64 => mkConst ``Sealean.Ty.u64
  | .i8 => mkConst ``Sealean.Ty.i8
  | .i16 => mkConst ``Sealean.Ty.i16
  | .i32 => mkConst ``Sealean.Ty.i32
  | .i64 => mkConst ``Sealean.Ty.i64
  | .ptr t => mkApp (mkConst ``Sealean.Ty.ptr) (emitTy t)
  | .array t n => mkApp2 (mkConst ``Sealean.Ty.array) (emitTy t) (mkNatLit n)
  | .struct s sz al => mkApp3 (mkConst ``Sealean.Ty.struct) (mkStrLit s) (mkNatLit sz) (mkNatLit al)

private def emitUnOp : Val.UnOp → Lean.Expr
  | .neg => mkConst ``Sealean.Val.UnOp.neg
  | .bitNot => mkConst ``Sealean.Val.UnOp.bitNot
  | .logicalNot => mkConst ``Sealean.Val.UnOp.logicalNot

private def emitArithOp : Val.ArithOp → Lean.Expr
  | .add => mkConst ``Sealean.Val.ArithOp.add
  | .sub => mkConst ``Sealean.Val.ArithOp.sub
  | .mul => mkConst ``Sealean.Val.ArithOp.mul
  | .div => mkConst ``Sealean.Val.ArithOp.div
  | .mod => mkConst ``Sealean.Val.ArithOp.mod
  | .shl => mkConst ``Sealean.Val.ArithOp.shl
  | .shr => mkConst ``Sealean.Val.ArithOp.shr
  | .band => mkConst ``Sealean.Val.ArithOp.band
  | .bor => mkConst ``Sealean.Val.ArithOp.bor
  | .bxor => mkConst ``Sealean.Val.ArithOp.bxor

private def emitCmpOp : Val.CmpOp → Lean.Expr
  | .eq => mkConst ``Sealean.Val.CmpOp.eq
  | .ne => mkConst ``Sealean.Val.CmpOp.ne
  | .lt => mkConst ``Sealean.Val.CmpOp.lt
  | .le => mkConst ``Sealean.Val.CmpOp.le
  | .gt => mkConst ``Sealean.Val.CmpOp.gt
  | .ge => mkConst ``Sealean.Val.CmpOp.ge

private def emitList (elem : Lean.Expr) : List Lean.Expr → Lean.Expr
  | [] => mkApp (mkConst ``List.nil [0]) elem
  | x :: xs => mkApp3 (mkConst ``List.cons [0]) elem x (emitList elem xs)

private def emitOptStr : Option String → Lean.Expr
  | none => mkApp (mkConst ``Option.none [0]) (mkConst ``String)
  | some s => mkApp2 (mkConst ``Option.some [0]) (mkConst ``String) (mkStrLit s)

/-- A call's kernel expression: the caller's extra binding wins, then the
fixed summarised helpers, then `.skip`. -/
private def kernelConst (extra : List (String × Lean.Expr)) (nm : String) : Lean.Expr :=
  match extra.find? (fun p => p.1 = nm) with
  | some p => p.2
  | none =>
    match nm with
    | "scan_token" => mkConst ``Sealean.Examples.scanTokenKernel
    | "json_lex" => mkConst ``Sealean.Examples.jsonLexKernel
    | "json_machine" => mkConst ``Sealean.Examples.jsonMachineKernel
    | "grammar_step" => mkConst ``Sealean.Examples.grammarStepVerified
    | _ => mkConst ``Sealean.Stmt.skip

mutual

private def emitExpr : CIRE → Lean.Expr
  | .const v t => mkApp2 (mkConst ``Sealean.Expr.const) (emitVal v) (emitTy t)
  | .var x t => mkApp2 (mkConst ``Sealean.Expr.var) (mkStrLit x) (emitTy t)
  | .deref p t => mkApp2 (mkConst ``Sealean.Expr.deref) (emitExpr p) (emitTy t)
  | .addrOf lv => mkApp (mkConst ``Sealean.Expr.addrOf) (emitLValue lv)
  | .unop op e t => mkApp3 (mkConst ``Sealean.Expr.unop) (emitUnOp op) (emitExpr e) (emitTy t)
  | .arith op a b t =>
      mkApp4 (mkConst ``Sealean.Expr.arith) (emitArithOp op) (emitExpr a) (emitExpr b) (emitTy t)
  | .cmp op a b => mkApp3 (mkConst ``Sealean.Expr.cmp) (emitCmpOp op) (emitExpr a) (emitExpr b)
  | .andThen a b => mkApp2 (mkConst ``Sealean.Expr.andThen) (emitExpr a) (emitExpr b)
  | .orElse a b => mkApp2 (mkConst ``Sealean.Expr.orElse) (emitExpr a) (emitExpr b)

private def emitLValue : CIRL → Lean.Expr
  | .local x => mkApp (mkConst ``Sealean.LValue.local) (mkStrLit x)
  | .deref p t => mkApp2 (mkConst ``Sealean.LValue.deref) (emitExpr p) (emitTy t)
  | .index a i t => mkApp3 (mkConst ``Sealean.LValue.index) (emitExpr a) (emitExpr i) (emitTy t)

end

private def emitOptExpr : Option CIRE → Lean.Expr
  | none => mkApp (mkConst ``Option.none [0]) (mkConst ``Sealean.Expr)
  | some e => mkApp2 (mkConst ``Option.some [0]) (mkConst ``Sealean.Expr) (emitExpr e)

private def emitStmt (extra : List (String × Lean.Expr)) : CIRS → Lean.Expr
  | .skip => mkConst ``Sealean.Stmt.skip
  | .seq a b => mkApp2 (mkConst ``Sealean.Stmt.seq) (emitStmt extra a) (emitStmt extra b)
  | .assign lv e => mkApp2 (mkConst ``Sealean.Stmt.assign) (emitLValue lv) (emitExpr e)
  | .ite c t e =>
      mkApp3 (mkConst ``Sealean.Stmt.ite) (emitExpr c) (emitStmt extra t) (emitStmt extra e)
  | .while c b => mkApp2 (mkConst ``Sealean.Stmt.while) (emitExpr c) (emitStmt extra b)
  | .block s => mkApp (mkConst ``Sealean.Stmt.block) (emitStmt extra s)
  | .ret e => mkApp (mkConst ``Sealean.Stmt.ret) (emitOptExpr e)
  | .extern nm args dest =>
      mkApp3 (mkConst ``Sealean.Stmt.extern) (kernelConst extra nm)
        (emitList (mkConst ``Sealean.Expr) (args.map emitExpr)) (emitOptStr dest)

private def emitFunc (extra : List (String × Lean.Expr)) (f : CIRFunc) : Lean.Expr :=
  mkApp4 (mkConst ``Sealean.Func.mk) (mkStrLit f.name)
    (emitList (mkConst ``Sealean.Param)
      (f.params.map (fun p => mkApp2 (mkConst ``Sealean.Param.mk) (mkStrLit p.1) (emitTy p.2))))
    (emitTy f.ret) (emitStmt extra f.body)

/--
Lower and reify one named function of the given translation unit without a
model: the result is the `Sealean.Func` term for `fname`'s shipped body, or an
error when the translation unit does not define that name. A call to a name in
`extra` emits the bound kernel expression; every other summarised helper keeps
its fixed kernel. The lowering is the same one the gate uses; only the model
comparison is left to the caller.
-/
def sourceFuncExprWithKernels (src hdr fname : String)
    (extra : List (String × Lean.Expr)) : Except String Lean.Expr := do
  let prog ← parseProgram src hdr
  let fd ← match prog.funcs.find? (fun f => f.name = fname) with
    | some f => pure f
    | none => .error s!"function {fname} is not defined in the translation unit"
  let ir ← lowerFunc prog fd
  pure (emitFunc extra ir)

/-- The no-extra-kernel entry point: the gate's five functions and the leaf
helper bodies with no static calls. -/
def sourceFuncExpr (src hdr fname : String) : Except String Lean.Expr :=
  sourceFuncExprWithKernels src hdr fname []

/-! ## The command -/

private structure FuncSpec where
  cName : String
  abbrevName : String
  thmName : String
  modelName : Lean.Name

private def funcSpecs : List FuncSpec :=
  [ { cName := "json_parse", abbrevName := "sourceJsonParse",
      thmName := "source_json_parse_eq", modelName := ``Sealean.Examples.jsonFullFunc },
    { cName := "json_lex", abbrevName := "sourceJsonLex",
      thmName := "source_json_lex_eq", modelName := ``Sealean.Examples.jsonLexFunc },
    { cName := "json_machine", abbrevName := "sourceJsonMachine",
      thmName := "source_json_machine_eq", modelName := ``Sealean.Examples.jsonMachineFunc },
    { cName := "grammar_step", abbrevName := "sourceGrammarStep",
      thmName := "source_grammar_step_eq", modelName := ``Sealean.Examples.grammarStepFunc },
    { cName := "scan_number", abbrevName := "sourceScanNumber",
      thmName := "source_scan_number_eq", modelName := ``Sealean.Examples.numberFunc } ]

/--
Emit, for each required C function, a reducible definition and the
kernel-checked equality of the term elaborated from the given bytes with the
proved model.

The two arguments hold the translation unit and the header, normally
`(include_str "../../c/json_parser.c")` and
`(include_str "../../c/json_parser.h")`.
-/
elab "c_source_gate " "(" src:term ")" ppSpace "(" hdr:term ")" : command => do
  let getStr (stx : Syntax) : CommandElabM String := liftTermElabM do
    let e ← Term.elabTerm stx none
    let e ← instantiateMVars e
    match e with
    | .lit (.strVal s) => pure s
    | _ => throwError "c_source_gate: argument is not a string literal"
  let srcStr ← getStr src
  let hdrStr ← getStr hdr
  let prog ← match parseProgram srcStr hdrStr with
    | .ok p => pure p
    | .error e => throwError "c_source_gate: {e}"
  let ns ← getCurrNamespace
  funcSpecs.forM fun spec => do
    let fd ← match prog.funcs.find? (fun f => f.name = spec.cName) with
      | some f => pure f
      | none =>
          throwError "c_source_gate: function {spec.cName} is not defined in the translation unit"
    let ir ← match lowerFunc prog fd with
      | .ok r => pure r
      | .error e => throwError "c_source_gate: {spec.cName}: {e}"
    let name := ns.str spec.abbrevName
    liftCoreM <| addDecl (.defnDecl
      { name := name, levelParams := [], type := mkConst ``Sealean.Func,
        value := emitFunc [] ir, hints := .abbrev, safety := .safe })
    let lhs := mkConst name
    let rhs := mkConst spec.modelName
    let eqTy := mkApp3 (mkConst ``Eq [1]) (mkConst ``Sealean.Func) lhs rhs
    let ok ← liftTermElabM (isDefEq lhs rhs)
    if !ok then
      throwError "source gate: {spec.cName}: elaborated term is not definitionally equal to {spec.modelName}"
    liftCoreM <| addDecl (.thmDecl
      { name := ns.str spec.thmName, levelParams := [], type := eqTy,
        value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Sealean.Func) lhs })

end Sealean.C.Frontend
