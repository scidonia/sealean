/-
The pinned SQLite WAL frame decoder and its big-endian helper as typed source
programs.

`c/sqlite/wal_pin.c` carries `sqlite3Get4byte` and `walDecodeFrame` in the
recorded x86-64 LP64 little-endian profile. This module reads both at
elaboration time, selects the `sqlite3Get4byte` preprocessor branch of that
profile (`SQLITE_BYTEORDER==1234 && GCC_VERSION>=4003000`: copy four bytes into
a `u32` cell and reverse them with `__builtin_bswap32`), parses the selected
statements and the decoder body into typed `SExpr`/`SStmt` terms, and emits the
result as the reducible definitions `walHelperProg` and `walDecoderPairProg`.
The decoder program is the checksum function `walChecksumBytes` (emitted by
`Sealean/Sqlite/Wal/Program.lean`) followed by the helper and the decoder.

The reader is trusted machinery: the kernel checks the emitted term, not that
parsing preserves C meaning. It refuses a pin without the selected branch, a
branch whose statements are not exactly `u32 x;`, `memcpy(&x,p,4);`,
`return __builtin_bswap32(x);`, an unrecognised construct, an address-taken
local other than a declared local, and an effectful condition with an `else`.
It re-emits the program from a one-line mutated copy of the pinned bytes
(`&aFrame[8]` to `&aFrame[16]` in the salt comparison); a no-op replacement or a
structurally identical program fails the build.

The address-taken local is materialised: `x` in `memcpy(&x,p,4)` becomes the
cell `declCell` allocated at its declaration, its value use is the index-0 load
of the cell, and `&x` is the cell pointer. Expression calls in the decoder's
`||` guard are hoisted to statement calls with nested `if`s, so the second
`sqlite3Get4byte` call runs only when the first comparison failed; `memcmp` is
a pure expression node compared against zero.
-/
import Lean
import Sealean.C.Source.Exec
import Sealean.C.Source.Program
import Sealean.Sqlite.Wal.Program

open Lean Elab Command

namespace Sealean.Sqlite.Wal

open Sealean
open Sealean.C.Source

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-! ## Tokens and the lexical fragment -/

private inductive Tok where
  | ident (s : String)
  | num (n : Nat) (hex : Bool)
  | sym (s : String)
deriving Repr, DecidableEq

/-- Remove `/* ... */` comments, replacing each with a space so tokens on
either side cannot merge. The pinned region contains no line comments. -/
private partial def stripBlockComments : Bool → List Char → List Char
  | _, [] => []
  | true, '*' :: '/' :: rest => ' ' :: stripBlockComments false rest
  | true, _ :: rest => stripBlockComments true rest
  | false, '/' :: '*' :: rest => ' ' :: stripBlockComments true rest
  | false, c :: rest => c :: stripBlockComments false rest

/-- Take the body of a braced block, given the characters after its opening
`{` and a depth of one. The returned list includes the matching `}`. -/
private partial def takeBody : Nat → List Char → List Char → List Char × List Char
  | _, acc, [] => (acc.reverse, [])
  | 1, acc, '}' :: rest => (acc.reverse ++ ['}'], rest)
  | n, acc, '{' :: rest => takeBody (n + 1) ('{' :: acc) rest
  | n, acc, '}' :: rest => takeBody (n - 1) ('}' :: acc) rest
  | n, acc, c :: rest => takeBody n (c :: acc) rest

private def isIdentStart (c : Char) : Bool := c.isAlpha || c = '_'
private def isIdentChar (c : Char) : Bool := c.isAlphanum || c = '_'

private partial def takeWhileChar (p : Char → Bool) (acc : String) :
    List Char → String × List Char
  | [] => (acc, [])
  | c :: rest => if p c then takeWhileChar p (acc.push c) rest else (acc, c :: rest)

private def hexDigit (c : Char) : Option Nat :=
  let d := c.toNat
  if c.isDigit then some (d - '0'.toNat)
  else if 97 ≤ d ∧ d ≤ 102 then some (d - 97 + 10)
  else if 65 ≤ d ∧ d ≤ 70 then some (d - 65 + 10)
  else none

private def digitVal (base : Nat) (c : Char) : Option Nat :=
  if base = 16 then hexDigit c
  else if c.isDigit then some (c.toNat - '0'.toNat)
  else none

private partial def takeNumber (base : Nat) (acc : Nat) :
    List Char → Nat × List Char
  | [] => (acc, [])
  | c :: rest =>
      match digitVal base c with
      | some d => takeNumber base (acc * base + d) rest
      | none => (acc, c :: rest)

private def twoChar : Char → Char → Option String
  | '+', '+' => some "++"
  | '+', '=' => some "+="
  | '=', '=' => some "=="
  | '!', '=' => some "!="
  | '<', '=' => some "<="
  | '>', '=' => some ">="
  | '&', '&' => some "&&"
  | '|', '|' => some "||"
  | '<', '<' => some "<<"
  | '>', '>' => some ">>"
  | '-', '>' => some "->"
  | _, _ => none

private def isSingleSym : Char → Bool
  | '+' | '-' | '*' | '/' | '%' | '&' | '|' | '^' | '!' | '<' | '>'
  | '=' | '(' | ')' | '[' | ']' | '{' | '}' | ';' | ',' | '.' => true
  | _ => false

private partial def tokenize : List Char → Except String (List Tok)
  | [] => .ok []
  | c :: rest =>
      if c.isWhitespace then tokenize rest
      else if isIdentStart c then do
        let (s, rest') := takeWhileChar isIdentChar (c.toString) rest
        let ts ← tokenize rest'
        pure (.ident s :: ts)
      else if c.isDigit then
        if c = '0' then
          match rest with
          | 'x' :: rest' => do
              let (n, rest'') := takeNumber 16 0 rest'
              let ts ← tokenize rest''
              pure (.num n true :: ts)
          | 'X' :: rest' => do
              let (n, rest'') := takeNumber 16 0 rest'
              let ts ← tokenize rest''
              pure (.num n true :: ts)
          | _ => do
              let (n, rest') := takeNumber 10 (c.toNat - '0'.toNat) rest
              let ts ← tokenize rest'
              pure (.num n false :: ts)
        else do
          let (n, rest') := takeNumber 10 (c.toNat - '0'.toNat) rest
          let ts ← tokenize rest'
          pure (.num n false :: ts)
      else
        match rest with
        | c2 :: rest2 =>
            match twoChar c c2 with
            | some s => do
                let ts ← tokenize rest2
                pure (.sym s :: ts)
            | none =>
                if isSingleSym c then do
                  let ts ← tokenize rest
                  pure (.sym c.toString :: ts)
                else .error s!"unrecognised character '{c}'"
        | [] =>
            if isSingleSym c then pure [.sym c.toString]
            else .error s!"unrecognised character '{c}'"

/-! ## The parser -/

private def expect (s : String) : List Tok → Except String (List Tok)
  | .sym t :: rest => if t = s then .ok rest else .error s!"expected '{s}', got '{t}'"
  | _ => .error s!"expected '{s}'"

private def expectIdent : List Tok → Except String (String × List Tok)
  | .ident s :: rest => .ok (s, rest)
  | _ => .error "expected an identifier"

private def startsType : List Tok → Bool
  | .ident s :: _ =>
      ["void", "int", "u8", "u32", "u64", "long", "const"].contains s ||
        (structInfo s).isSome
  | _ => false

private def parseBaseTy : List Tok → Except String (STy × List Tok)
  | .ident "void" :: rest => .ok (.void, rest)
  | .ident "int" :: rest => .ok (.int, rest)
  | .ident "u8" :: rest => .ok (.u8, rest)
  | .ident "u32" :: rest => .ok (.u32, rest)
  | .ident "u64" :: rest => .ok (.u64, rest)
  | .ident "long" :: rest => .ok (.long, rest)
  | .ident "const" :: rest => parseBaseTy rest
  | .ident s :: rest =>
      match structInfo s with
      | some (size, align, _) => .ok (.struct s size align, rest)
      | none => .error s!"expected a C type, got identifier '{s}'"
  | _ => .error "expected a C type"

private partial def parseStars (t : STy) : List Tok → Except String (STy × List Tok)
  | .sym "*" :: rest => parseStars (.ptr t) rest
  | rest => .ok (t, rest)

private partial def parseParamsAux (acc : List (String × STy)) :
    List Tok → Except String (List (String × STy) × List Tok)
  | .sym ")" :: rest => .ok (acc, rest)
  | toks => do
      let (base, rest) ← parseBaseTy toks
      let (t, rest) ← parseStars base rest
      let (x, rest) ← expectIdent rest
      match rest with
      | .sym "," :: rest' => parseParamsAux (acc ++ [(x, t)]) rest'
      | .sym ")" :: rest' => .ok (acc ++ [(x, t)], rest')
      | _ => .error "expected ',' or ')' in the parameter list"

/-- Skip a balanced parenthesised group starting after its opening `(`. -/
private partial def skipToClose (depth : Nat) : List Tok → Except String (List Tok)
  | [] => .error "unterminated parenthesised group"
  | .sym "(" :: rest => skipToClose (depth + 1) rest
  | .sym ")" :: rest => if depth = 0 then .ok rest else skipToClose (depth - 1) rest
  | _ :: rest => skipToClose depth rest

/-- The layout registry entry of a struct field, refusing a struct or a field
the registry does not hold. -/
private def fieldOfName (sname fname : String) : Except String (Nat × STy) := do
  let (_, _, fields) ← match structInfo sname with
    | some r => .ok r
    | none => .error s!"no layout registry entry for struct '{sname}'"
  match fieldOf? fields fname with
  | some r => .ok r
  | none => .error s!"struct '{sname}' has no accessed field '{fname}'"

/-! ## Designators and the reader's expression form -/

/-- A local designator: a variable, an indexed element, or a struct field read
through a base expression. -/
private inductive Des where
  | var (x : String) (t : STy)
  | index (a i : SExpr) (t : STy)
  | field (base : SExpr) (fname : String) (off : Nat) (t : STy)

private def Des.ty : Des → STy
  | .var _ t => t
  | .index _ _ t => t
  | .field _ _ _ t => t

private def isArrayTy : STy → Bool
  | .array _ _ => true
  | _ => false

/-- The value an lvalue designator reads; an array-typed field decays to the
pointer to its element type. -/
private def Des.expr : Des → SExpr
  | .var x t => .var x t
  | .index a i t => .index a i t
  | .field base fname off t =>
      match t with
      | .array τ _ => .decay base fname off (.ptr τ)
      | _ => .fieldLoad base fname off t

/-- The address an lvalue designator names. A register local has no address in
this model. -/
private def Des.addr : Des → Except String SExpr
  | .index a i t => .ok (.addrOfIndex a i (.ptr t))
  | .field base fname off t => .ok (.addrOfField base fname off (.ptr t))
  | .var x _ => .error s!"'{x}' is a register local; its address is not admitted"

/-- The reader's expression form: a typed expression, a program call, or the
logical and comparison structure over them. A call node is lowered to a
statement call before status; it is never a typed `SExpr`. -/
private inductive PExpr where
  | pure (e : SExpr)
  | call (f : String) (args : List SExpr) (t : STy)
  | cmp (op : SCmpOp) (a b : PExpr)
  | land (a b : PExpr)
  | lor (a b : PExpr)
  | not (a : PExpr)

private def PExpr.toPure? : PExpr → Option SExpr
  | .pure e => some e
  | .call _ _ _ => none
  | .cmp op a b =>
      match a.toPure?, b.toPure? with
      | some x, some y => some (.cmp op x y)
      | _, _ => none
  | .land a b =>
      match a.toPure?, b.toPure? with
      | some x, some y => some (.land x y)
      | _, _ => none
  | .lor a b =>
      match a.toPure?, b.toPure? with
      | some x, some y => some (.lor x y)
      | _, _ => none
  | .not a => a.toPure?.map (fun x => .un .not x .int)

private def PExpr.hasCall : PExpr → Bool
  | .pure _ => false
  | .call _ _ _ => true
  | .cmp _ a b => a.hasCall || b.hasCall
  | .land a b => a.hasCall || b.hasCall
  | .lor a b => a.hasCall || b.hasCall
  | .not a => a.hasCall

/-- The reader's visible names and the declared locals whose address is taken,
plus the identifiers the body takes the address of. -/
private structure Ctx where
  locs : List (String × STy)
  promoted : List (String × STy)
  addrNames : List String

private def Ctx.lookupTy (c : Ctx) (x : String) : Option STy :=
  (c.locs.find? (fun p => p.1 = x)).map (·.2)

private def Ctx.promotedTy (c : Ctx) (x : String) : Option STy :=
  (c.promoted.find? (fun p => p.1 = x)).map (·.2)

private def pureOf (pe : PExpr) (what : String) : Except String SExpr :=
  match pe.toPure? with
  | some e => .ok e
  | none => .error s!"{what} does not admit a program call here"

mutual

private partial def parseExpr (c : Ctx) (toks : List Tok) :
    Except String (PExpr × List Tok) := do
  let (lhs, rest) ← parseLand c toks
  parseLorAux c lhs rest

private partial def parseLorAux (c : Ctx) (lhs : PExpr) (rest : List Tok) :
    Except String (PExpr × List Tok) :=
  match rest with
  | .sym "||" :: rest' => do
      let (rhs, rest'') ← parseLand c rest'
      parseLorAux c (.lor lhs rhs) rest''
  | _ => .ok (lhs, rest)

private partial def parseLand (c : Ctx) (toks : List Tok) :
    Except String (PExpr × List Tok) := do
  let (lhs, rest) ← parseEq c toks
  parseLandAux c lhs rest

private partial def parseLandAux (c : Ctx) (lhs : PExpr) (rest : List Tok) :
    Except String (PExpr × List Tok) :=
  match rest with
  | .sym "&&" :: rest' => do
      let (rhs, rest'') ← parseEq c rest'
      parseLandAux c (.land lhs rhs) rest''
  | _ => .ok (lhs, rest)

private partial def parseEq (c : Ctx) (toks : List Tok) :
    Except String (PExpr × List Tok) :=
  parseCmp c [("==", .eq), ("!=", .ne)] toks

private partial def parseRel (c : Ctx) (toks : List Tok) :
    Except String (PExpr × List Tok) :=
  parseCmp c [("<", .lt), ("<=", .le), (">", .gt), (">=", .ge)] toks

private partial def parseCmp (c : Ctx) (ops : List (String × SCmpOp)) (toks : List Tok) :
    Except String (PExpr × List Tok) := do
  let (lhs, rest) ← parseUnary c toks
  parseCmpAux c ops lhs rest

private partial def parseCmpAux (c : Ctx) (ops : List (String × SCmpOp)) (lhs : PExpr)
    (rest : List Tok) : Except String (PExpr × List Tok) :=
  match rest with
  | .sym s :: rest' =>
      match ops.find? (fun p => p.1 = s) with
      | some (_, op) => do
          let (rhs, rest'') ← parseUnary c rest'
          parseCmpAux c ops (.cmp op lhs rhs) rest''
      | none => .ok (lhs, rest)
  | _ => .ok (lhs, rest)

private partial def parseUnary (c : Ctx) : List Tok → Except String (PExpr × List Tok)
  | .sym "!" :: rest => do
      let (e, rest') ← parseUnary c rest
      match e.toPure? with
      | some e' => .ok (.pure (.un .not e' .int), rest')
      | none => .ok (.not e, rest')
  | .sym "-" :: _ => .error "unary minus is not in the pinned bodies"
  | .sym "*" :: rest => do
      let (pe, rest') ← parseUnary c rest
      let e ← pureOf pe "a dereference operand"
      match e.ty with
      | .ptr τ => .ok (.pure (.index e (.num 0 .int) τ), rest')
      | _ => .error "a dereference operand must have pointer type"
  | .sym "&" :: .ident x :: rest =>
      match c.promotedTy x with
      | some t =>
          match rest with
          | .sym "[" :: _ | .sym "." :: _ | .sym "->" :: _ =>
              parseAddrOfDesignator c (.ident x :: rest)
          | _ => .ok (.pure (.var x (.ptr t)), rest)
      | none => parseAddrOfDesignator c (.ident x :: rest)
  | .sym "&" :: _ => .error "address-of needs a designator"
  | toks => do
      let (pe, rest) ← parsePrimary c toks
      .ok (pe, rest)

private partial def parseAddrOfDesignator (c : Ctx) (toks : List Tok) :
    Except String (PExpr × List Tok) := do
  let (d, rest) ← parseDesignator c toks
  let a ← d.addr
  .ok (.pure a, rest)

private partial def parsePrimary (c : Ctx) : List Tok → Except String (PExpr × List Tok)
  | .num n hex :: rest =>
      match (if hex then STy.hexNumTy n else STy.numTy n) with
      | some t => .ok (.pure (if hex then .hexNum n t else .num n t), rest)
      | none => .error s!"literal {n} has no admitted type"
  | .ident "memcmp" :: .sym "(" :: rest => do
      let (a, rest) ← parseExpr c rest
      let rest ← expect "," rest
      let (b, rest) ← parseExpr c rest
      let rest ← expect "," rest
      let (n, rest) ← parseExpr c rest
      let rest ← expect ")" rest
      let a' ← pureOf a "memcmp"
      let b' ← pureOf b "memcmp"
      let n' ← match n.toPure? with
        | some (.num k _) => .ok k
        | _ => .error "memcmp's byte count must be a literal"
      .ok (.pure (.memcmp a' b' n'), rest)
  | .ident "__builtin_bswap32" :: .sym "(" :: rest => do
      let (a, rest) ← parseExpr c rest
      let rest ← expect ")" rest
      let a' ← pureOf a "__builtin_bswap32"
      .ok (.pure (.bswap32 a'), rest)
  | .ident "sqlite3Get4byte" :: .sym "(" :: rest => do
      let (a, rest) ← parseExpr c rest
      let rest ← expect ")" rest
      let a' ← pureOf a "sqlite3Get4byte"
      .ok (.call "sqlite3Get4byte" [a'] .u32, rest)
  | .ident f :: .sym "(" :: _ => .error s!"a call to '{f}' is not in the pinned bodies"
  | .sym "(" :: rest => do
      let (e, rest) ← parseExpr c rest
      let rest ← expect ")" rest
      .ok (e, rest)
  | toks => do
      let (d, rest) ← parseDesignator c toks
      .ok (.pure d.expr, rest)

private partial def parseDesignator (c : Ctx) (toks : List Tok) :
    Except String (Des × List Tok) := do
  match toks with
  | .ident x :: rest =>
      match c.promotedTy x with
      | some t =>
          parsePostfix c (.index (.var x (.ptr t)) (.num 0 .int) t) rest
      | none =>
          match c.lookupTy x with
          | some t => parsePostfix c (.var x t) rest
          | none => .error s!"unknown local '{x}'"
  | _ => .error "expected a designator"

private partial def parsePostfix (c : Ctx) (d : Des) :
    List Tok → Except String (Des × List Tok)
  | .sym "[" :: rest => do
      let (ie, rest') ← parseExpr c rest
      let i ← pureOf ie "an index expression"
      let rest'' ← expect "]" rest'
      match d.ty with
      | .ptr τ => parsePostfix c (.index d.expr i τ) rest''
      | _ => .error "an index needs a pointer operand" 
  | .sym "." :: .ident f :: rest => do
      let sname ← match d.ty with
        | .struct s _ _ => .ok s
        | _ => .error "a '.' field access needs a struct-typed designator"
      let (off, ft) ← fieldOfName sname f
      let base ← d.addr
      parsePostfix c (.field base f off ft) rest
  | .sym "->" :: .ident f :: rest => do
      let sname ← match d.ty with
        | .ptr (.struct s _ _) => .ok s
        | _ => .error "a '->' field access needs a pointer-to-struct designator"
      let (off, ft) ← fieldOfName sname f
      parsePostfix c (.field d.expr f off ft) rest
  | rest => .ok (d, rest)

end

/-! ## Statements and the expression-call lowering -/

/-- A right-nested sequence, with `skip` only for the empty list. -/
def seqOf : List SStmt → SStmt
  | [] => .skip
  | [s] => s
  | s :: rest => .seq s (seqOf rest)

/-- The hoisted call temporaries and the next name to hand out. -/
private structure Ps where
  temps : List (String × STy) := []
  nextTmp : Nat := 1

private def freshTemp (ps : Ps) (t : STy) : String × Ps :=
  let nm := if ps.nextTmp = 1 then "tmp" else "tmp" ++ toString ps.nextTmp
  (nm, { ps with temps := ps.temps ++ [(nm, t)], nextTmp := ps.nextTmp + 1 })

private def desLValue : Des → Except String SLValue
  | .var x t => .ok (.var x t)
  | .index a i t => .ok (.index a i t)
  | .field _ _ _ _ => .error "a field store is not admitted"

/-- Lower a comparison operand, hoisting a program call to a statement call so
that both operands are typed expressions. -/
private def lowerOperand (pe : PExpr) (ps : Ps) :
    Except String (SExpr × List SStmt × Ps) :=
  match pe with
  | .pure e => .ok (e, [], ps)
  | .call f args t =>
      let (nm, ps) := freshTemp ps t
      .ok (.var nm t, [.call f args (some (nm, t))], ps)
  | _ => .error "an effectful operand is admitted only as a program call"

/-- Lower a condition to statements that run its effects in order and then
branch. `lor` keeps its short-circuit: the right operand runs only on the left
operand's false branch. A condition containing a program call is refused with a
non-`skip` else branch, because the nested `if` gives the call a means to
bypass the else. -/
private partial def condExec (pe : PExpr) (kt kf : SStmt) (ps : Ps) :
    Except String (SStmt × Ps) :=
  match pe with
  | .pure e => .ok (.ite e kt kf, ps)
  | .call f args t =>
      let (nm, ps) := freshTemp ps t
      .ok (.seq (.call f args (some (nm, t))) (.ite (.var nm t) kt kf), ps)
  | .cmp op a b => do
      let (a', sa, ps) ← lowerOperand a ps
      let (b', sb, ps) ← lowerOperand b ps
      .ok (seqOf (sa ++ sb ++ [.ite (.cmp op a' b') kt kf]), ps)
  | .not a => condExec a kf kt ps
  | .land a b => do
      let (kb, ps) ← condExec b kt kf ps
      let (ka, ps) ← condExec a kb kf ps
      .ok (ka, ps)
  | .lor a b => do
      let (kb, ps) ← condExec b kt kf ps
      let (ka, ps) ← condExec a kt kb ps
      .ok (ka, ps)

private partial def parseCallArgsAux (c : Ctx) (acc : List SExpr) :
    List Tok → Except String (List SExpr × List Tok)
  | .sym ")" :: rest => .ok (acc.reverse, rest)
  | toks => do
      let (e, rest) ← parseExpr c toks
      let e' ← pureOf e "a call argument"
      match rest with
      | .sym "," :: rest' => parseCallArgsAux c (e' :: acc) rest'
      | .sym ")" :: rest' => .ok ((e' :: acc).reverse, rest')
      | _ => .error "expected ',' or ')' in a call argument list"

private def parseCallArgs (c : Ctx) (toks : List Tok) :
    Except String (List SExpr × List Tok) :=
  parseCallArgsAux c [] toks

/-- The selected `sqlite3Get4byte` branch as the reader must lower it: the
address-taken local `x` is a `u32` cell, `memcpy` copies four bytes into it, and
the returned value reverses the cell's index-0 load. -/
def expectedGet4byteBody : SStmt :=
  .seq (.declCell "x" .u32)
    (.seq (.externCall "memcpy"
            [.var "x" (.ptr .u32), .var "p" (.ptr .u8), .num 4 .int] none)
      (.ret (some (.bswap32 (.index (.var "x" (.ptr .u32)) (.num 0 .int) .u32)))))

mutual

private partial def parseStmts (c : Ctx) (ps : Ps) (top : Bool) (acc : List SStmt) :
    List Tok → Except String (List SStmt × Ctx × Ps × List Tok)
  | [] => .error s!"unexpected end of the function body after {acc.length} statements"
  | .sym "}" :: rest => .ok (acc.reverse, c, ps, rest)
  | toks => do
      let (s, c, ps, rest) ← parseStmt c ps top toks
      let acc := match s with
        | .skip => acc
        | _ => s :: acc
      parseStmts c ps top acc rest

private partial def parseStmt (c : Ctx) (ps : Ps) (top : Bool) :
    List Tok → Except String (SStmt × Ctx × Ps × List Tok)
  | .sym ";" :: rest => .ok (.skip, c, ps, rest)
  | .sym "{" :: rest => do
      let (ss, c', ps, rest) ← parseStmts c ps false [] rest
      .ok (seqOf ss, c', ps, rest)
  | .ident "if" :: rest => do
      let rest ← expect "(" rest
      let (cnd, rest) ← parseExpr c rest
      let rest ← expect ")" rest
      let (kt, _, ps, rest) ← parseStmt c ps false rest
      match rest with
      | .ident "else" :: rest' => do
          let (kf, _, ps, rest'') ← parseStmt c ps false rest'
          if cnd.hasCall && kf != SStmt.skip then
            .error "an effectful condition is admitted only with a skip else branch"
          else do
            let (s, ps) ← condExec cnd kt kf ps
            .ok (s, c, ps, rest'')
      | _ => do
          let (s, ps) ← condExec cnd kt .skip ps
          .ok (s, c, ps, rest)
  | .ident "return" :: rest =>
      match rest with
      | .sym ";" :: rest' => .ok (.ret none, c, ps, rest')
      | _ => do
          let (e, rest) ← parseExpr c rest
          let e' ← pureOf e "a return value"
          let rest ← expect ";" rest
          .ok (.ret (some e'), c, ps, rest)
  | .ident "assert" :: rest => do
      let rest ← expect "(" rest
      let rest ← skipToClose 0 rest
      let rest ← expect ";" rest
      .ok (.skip, c, ps, rest)
  | toks =>
      if startsType toks then
        if top then parseDeclStmt c ps toks
        else .error "a declaration is admitted only at the top level of a function body"
      else match toks with
        | .ident _ :: .sym "(" :: _ => parseCallStmt c ps toks
        | _ => parseAssignStmt c ps toks

/-- A statement-level call: a library call when the name is in `libSig`, a
program call otherwise. -/
private partial def parseCallStmt (c : Ctx) (ps : Ps) :
    List Tok → Except String (SStmt × Ctx × Ps × List Tok)
  | .ident f :: .sym "(" :: rest => do
      let (args, rest) ← parseCallArgs c rest
      let rest ← expect ";" rest
      if (libSig f).isSome then
        .ok (.externCall f args none, c, ps, rest)
      else
        .ok (.call f args none, c, ps, rest)
  | _ => .error "expected a call statement"

private partial def parseDeclStmt (c : Ctx) (ps : Ps) :
    List Tok → Except String (SStmt × Ctx × Ps × List Tok)
  | toks => do
      let (base, rest) ← parseBaseTy toks
      let (t, rest) ← parseStars base rest
      let (x, rest) ← expectIdent rest
      let promoted := c.addrNames.contains x
      match rest with
      | .sym "=" :: rest' =>
          if promoted then
            .error s!"the address-taken local '{x}' must not have an initializer"
          else do
            let (e, rest'') ← parseExpr c rest'
            let e' ← pureOf e "an initializer"
            let rest''' ← expect ";" rest''
            let c' := { c with locs := c.locs ++ [(x, t)] }
            .ok (.decl x t e', c', ps, rest''')
      | .sym ";" :: rest' =>
          if promoted then
            let c' := { c with locs := c.locs ++ [(x, .ptr t)], promoted := c.promoted ++ [(x, t)] }
            .ok (.declCell x t, c', ps, rest')
          else
            let c' := { c with locs := c.locs ++ [(x, t)] }
            .ok (.decl x t (.undef t), c', ps, rest')
      | _ => .error "expected '=' or ';' in a declaration"

private partial def parseAssignStmt (c : Ctx) (ps : Ps) :
    List Tok → Except String (SStmt × Ctx × Ps × List Tok)
  | toks => do
      let (d, rest) ←
        match toks with
        | .sym "*" :: rest => do
            let (pe, rest') ← parseUnary c rest
            let e ← pureOf pe "a dereference operand"
            match e.ty with
            | .ptr τ => .ok (.index e (.num 0 .int) τ, rest')
            | _ => .error "a dereference operand must have pointer type"
        | _ => parseDesignator c toks
      let rest ← expect "=" rest
      let (e, rest) ← parseExpr c rest
      let rest ← expect ";" rest
      let lv ← desLValue d
      match e with
      | .call f args t =>
          match d with
          | .var x tx => .ok (.call f args (some (x, tx)), c, ps, rest)
          | _ =>
              let (nm, ps) := freshTemp ps t
              .ok (.seq (.call f args (some (nm, t))) (.assign lv (.var nm t)),
                   c, ps, rest)
      | _ => do
          let e' ← pureOf e "an assignment"
          .ok (.assign lv e', c, ps, rest)

end

/-! ## Locating the pinned functions -/

private def get4byteBranchLine : String :=
  "#elif SQLITE_BYTEORDER==1234 && GCC_VERSION>=4003000"

private def isDirectiveLine (l : String) : Bool :=
  l.startsWith "#elif" || l.startsWith "#else" || l.startsWith "#endif"

private partial def findLineIdx (p : String → Bool) : Nat → List String → Option Nat
  | _, [] => none
  | i, l :: rest => if p l then some i else findLineIdx p (i + 1) rest

/-- Join lines with newlines. -/
private def joinLines : List String → String
  | [] => ""
  | [s] => s
  | s :: rest => s ++ "\n" ++ joinLines rest

/-- The selected `sqlite3Get4byte` branch's lines: from the pinned profile's
`#elif` directive to the next `#elif`/`#else`/`#endif`. -/
private def selectGet4byteBranch (src : String) : Except String (List String) := do
  let parts := src.splitOn "u32 sqlite3Get4byte(const u8 *p){"
  let rest ← match parts with
    | [_, r] => .ok r
    | _ => .error "expected exactly one sqlite3Get4byte definition"
  let lines := rest.splitOn "\n"
  let idx ← match findLineIdx (fun l => l = get4byteBranchLine) 0 lines with
    | some i => .ok i
    | none => .error s!"the selected sqlite3Get4byte branch ('{get4byteBranchLine}') is absent"
  .ok ((lines.drop (idx + 1)).takeWhile (fun l => !isDirectiveLine l))

/-- Expand the pinned `SQLITE_BIGENDIAN` macro to the value it has in this
profile. -/
private def expandBigEndian : List Tok → List Tok
  | [] => []
  | .ident "SQLITE_BIGENDIAN" :: rest => .num 0 false :: expandBigEndian rest
  | t :: rest => t :: expandBigEndian rest

/-- The identifiers the tokens take the address of. -/
private partial def collectAddrNames : List Tok → List String
  | [] => []
  | .sym "&" :: .ident x :: rest => x :: collectAddrNames rest
  | _ :: rest => collectAddrNames rest

private def parseGet4byte (src : String) : Except String SFunc := do
  let parts := src.splitOn "u32 sqlite3Get4byte("
  let rest ← match parts with
    | [_, r] => .ok r
    | _ => .error "expected exactly one sqlite3Get4byte definition"
  let (paramChars, afterOpen) := rest.toList.span (fun ch => ch ≠ '{')
  match afterOpen with
  | '{' :: _ => pure ()
  | _ => .error "expected the sqlite3Get4byte body"
  let blockLines ← selectGet4byteBranch src
  let paramToks ← tokenize paramChars
  let (params, rest) ← parseParamsAux [] paramToks
  unless rest.isEmpty do .error "unexpected tokens in the sqlite3Get4byte parameter list"
  let bodyToks0 ← tokenize (joinLines blockLines).toList
  let bodyToks := bodyToks0 ++ [.sym "}"]
  let c : Ctx := { locs := params, promoted := [], addrNames := collectAddrNames bodyToks }
  let ps : Ps := {}
  let (ss, _, ps, rest) ← parseStmts c ps true [] bodyToks
  unless rest.isEmpty do .error "unexpected tokens after the selected sqlite3Get4byte branch"
  unless ps.temps.isEmpty do .error "the sqlite3Get4byte branch has an expression call"
  let body := seqOf ss
  unless body = expectedGet4byteBody do
    .error "the selected sqlite3Get4byte branch is not 'u32 x; memcpy(&x,p,4); return __builtin_bswap32(x);'"
  .ok { name := "sqlite3Get4byte", ret := .u32, params := params, body := body }

private def parseWalDecodeFrame (src : String) : Except String SFunc := do
  let parts := src.splitOn "static int walDecodeFrame("
  let rest ← match parts with
    | [_, r] => .ok r
    | _ => .error "expected exactly one walDecodeFrame definition"
  let (paramChars, afterOpen) := rest.toList.span (fun ch => ch ≠ '{')
  let afterOpen ← match afterOpen with
    | '{' :: tail => .ok tail
    | _ => .error "expected the walDecodeFrame body"
  let (bodyChars, _) := takeBody 1 [] afterOpen
  let toks ← tokenize (paramChars ++ ['{'] ++ bodyChars)
  let toks := expandBigEndian toks
  let (params, rest) ← parseParamsAux [] toks
  let rest ← expect "{" rest
  let c : Ctx := { locs := params, promoted := [], addrNames := collectAddrNames rest }
  let ps : Ps := {}
  let (ss, _, ps, _) ← parseStmts c ps true [] rest
  let temps := ps.temps.map (fun p => SStmt.decl p.1 p.2 (.undef p.2))
  .ok { name := "walDecodeFrame", ret := .int, params := params,
        body := seqOf (temps ++ ss) }

/-! ## Structural equality of the emitted terms

The equality has an arm for every constructor of `SExpr`, `SLValue` and
`SStmt`: a reader that produces a new node must be compared field by field,
never through a wildcard that makes two different programs compare equal or
makes a comparison of new nodes vacuously false. -/

def walSExprEqb : SExpr → SExpr → Bool
  | .num n t, .num m u => (n == m) && (t == u)
  | .hexNum n t, .hexNum m u => (n == m) && (t == u)
  | .var x t, .var y u => (x == y) && (t == u)
  | .index a i t, .index a' i' t' =>
      walSExprEqb a a' && walSExprEqb i i' && (t == t')
  | .un o a t, .un o' a' t' => (o == o') && walSExprEqb a a' && (t == t')
  | .arith o a b t, .arith o' a' b' t' =>
      (o == o') && walSExprEqb a a' && walSExprEqb b b' && (t == t')
  | .cmp o a b, .cmp o' a' b' => (o == o') && walSExprEqb a a' && walSExprEqb b b'
  | .ptrCmp o a b, .ptrCmp o' a' b' =>
      (o == o') && walSExprEqb a a' && walSExprEqb b b'
  | .land a b, .land a' b' => walSExprEqb a a' && walSExprEqb b b'
  | .lor a b, .lor a' b' => walSExprEqb a a' && walSExprEqb b b'
  | .cond c a b t, .cond c' a' b' t' =>
      walSExprEqb c c' && walSExprEqb a a' && walSExprEqb b b' && (t == t')
  | .shift o a b t, .shift o' a' b' t' =>
      (o == o') && walSExprEqb a a' && walSExprEqb b b' && (t == t')
  | .cast a t, .cast a' t' => walSExprEqb a a' && (t == t')
  | .addrOfIndex a i t, .addrOfIndex a' i' t' =>
      walSExprEqb a a' && walSExprEqb i i' && (t == t')
  | .fieldLoad base fname off t, .fieldLoad base' fname' off' t' =>
      walSExprEqb base base' && (fname == fname') && (off == off') && (t == t')
  | .addrOfField base fname off t, .addrOfField base' fname' off' t' =>
      walSExprEqb base base' && (fname == fname') && (off == off') && (t == t')
  | .decay base fname off t, .decay base' fname' off' t' =>
      walSExprEqb base base' && (fname == fname') && (off == off') && (t == t')
  | .memcmp a b n, .memcmp a' b' n' =>
      walSExprEqb a a' && walSExprEqb b b' && (n == n')
  | .bswap32 a, .bswap32 a' => walSExprEqb a a'
  | .undef t, .undef t' => (t == t')
  | _, _ => false

def walLValueEqb : SLValue → SLValue → Bool
  | .var x t, .var y u => (x == y) && (t == u)
  | .index a i t, .index a' i' t' =>
      walSExprEqb a a' && walSExprEqb i i' && (t == t')
  | _, _ => false

def walStmtEqb : SStmt → SStmt → Bool
  | .skip, .skip => true
  | .seq a b, .seq a' b' => walStmtEqb a a' && walStmtEqb b b'
  | .decl x t e, .decl x' t' e' => (x == x') && (t == t') && walSExprEqb e e'
  | .declCell x t, .declCell x' t' => (x == x') && (t == t')
  | .assign lv e, .assign lv' e' => walLValueEqb lv lv' && walSExprEqb e e'
  | .ite c t e, .ite c' t' e' =>
      walSExprEqb c c' && walStmtEqb t t' && walStmtEqb e e'
  | .loop c body, .loop c' body' => walSExprEqb c c' && walStmtEqb body body'
  | .ret e, .ret e' =>
      match e, e' with
      | none, none => true
      | some a, some b => walSExprEqb a b
      | _, _ => false
  | .call f args dest, .call f' args' dest' =>
      (f == f') && walArgsEqb args args' && walDestEqb dest dest'
  | .externCall name args dest, .externCall name' args' dest' =>
      (name == name') && walArgsEqb args args' && walDestEqb dest dest'
  | _, _ => false

where
  walArgsEqb : List SExpr → List SExpr → Bool
    | [], [] => true
    | a :: as, b :: bs => walSExprEqb a b && walArgsEqb as bs
    | _, _ => false

  walDestEqb : Option (String × STy) → Option (String × STy) → Bool
    | none, none => true
    | some (x, t), some (x', t') => (x == x') && (t == t')
    | _, _ => false

def walFuncEqb (a b : SFunc) : Bool :=
  (a.name == b.name) && (a.ret == b.ret) &&
    (a.params.length == b.params.length) &&
    (a.params.zipWith (fun p q => (p.1 == q.1) && (p.2 == q.2)) b.params).all
      (fun c => c) &&
    walStmtEqb a.body b.body

def walProgramEqbFull (p q : Program) : Bool :=
  (p.funcs.length == q.funcs.length) &&
    (p.funcs.zipWith walFuncEqb q.funcs).all (fun c => c)

/-! ## Elaboration: the emitted programs and the mutation control -/

private def addProgramDef (nm : String) (p : Program) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  liftCoreM <| addDecl (.defnDecl
    { name := ns.str nm, levelParams := [], type := mkConst ``Sealean.C.Source.Program,
      value := Sealean.C.Source.emitProgramExpr p, hints := .abbrev, safety := .safe })

private def parsePair (src0 : String) : Except String (SFunc × SFunc) := do
  let src := String.ofList (stripBlockComments false src0.toList)
  let helper ← parseGet4byte src
  let dec ← parseWalDecodeFrame src
  .ok (helper, dec)

elab "walDecoderProgram " "(" src:term ")" : command => do
  let srcStr ← liftTermElabM do
    let e ← Term.elabTerm src none
    let e ← instantiateMVars e
    match e with
    | .lit (.strVal s) => pure s
    | _ => throwError "walDecoderProgram: argument is not a string literal"
  let (helper, dec) ← match parsePair srcStr with
    | .ok r => pure r
    | .error e => throwError "walDecoderProgram: {e}"
  unless (srcStr.splitOn "&aFrame[8]").length = 2 do
    throwError "walDecoderProgram: the pinned salt argument '&aFrame[8]' is not unique"
  let mutStr := srcStr.replace "&aFrame[8]" "&aFrame[16]"
  if mutStr = srcStr then
    throwError "walDecoderProgram: the salt-offset mutation did not apply"
  let (helperMut, decMut) ← match parsePair mutStr with
    | .ok r => pure r
    | .error e => throwError "walDecoderProgram (mutant): {e}"
  let helperProg : Program := { funcs := [helper] }
  let pairProg : Program := { funcs := [helper, dec] }
  let pairMut : Program := { funcs := [helperMut, decMut] }
  if walProgramEqbFull pairProg pairMut then
    throwError "walDecoderProgram: the salt-offset mutation did not change the emitted program"
  addProgramDef "walHelperProg" helperProg
  addProgramDef "walDecoderPairProg" pairProg
  addProgramDef "walDecoderMutantPairProg" pairMut
  logInfo "walDecoderProgram: control OK (selected sqlite3Get4byte branch; the salt offset 8→16 changes the emitted decoder)"

walDecoderProgram (include_str "../../../c/sqlite/wal_pin.c")

/-! ## The emitted programs and bodies -/

/-- The decoder program: the pinned checksum function, the pinned big-endian
helper, and the pinned frame decoder, in definition order. The definition is
`noncomputable` because Lean 4.35's compiler mislowers a definition whose value
appends a projected emitted term; the kernel still reduces it, which is what the
typing and census proofs use. -/
noncomputable def walDecoderProg : Program :=
  { funcs := walChecksumProg.funcs ++ walDecoderPairProg.funcs }

/-- The decoder program of the salt-offset mutant. -/
noncomputable def walDecoderMutantProg : Program :=
  { funcs := walChecksumProg.funcs ++ walDecoderMutantPairProg.funcs }

/-- The emitted helper body. The projection is `noncomputable` because Lean
4.35's compiler mislowers a definition whose value projects an emitted term. -/
noncomputable def walHelperBody : SStmt := bodyOf walHelperProg "sqlite3Get4byte"

/-- The emitted decoder body. -/
noncomputable def walDecoderBody : SStmt := bodyOf walDecoderProg "walDecodeFrame"

/-- The emitted decoder body of the salt-offset mutant. -/
noncomputable def walDecoderMutantBody : SStmt :=
  bodyOf walDecoderMutantProg "walDecodeFrame"

/-- The selected helper branch as the reader lowers it is the emitted body. -/
theorem walHelperBody_eq : walHelperBody = expectedGet4byteBody := rfl

/-! ## The census walkers -/

/-- Every expression node of a statement. -/
def exprAny (p : SExpr → Bool) : SExpr → Bool
  | e@(.num _ _) => p e
  | e@(.hexNum _ _) => p e
  | e@(.var _ _) => p e
  | e@(.index a i _) => p e || exprAny p a || exprAny p i
  | e@(.un _ a _) => p e || exprAny p a
  | e@(.arith _ a b _) => p e || exprAny p a || exprAny p b
  | e@(.cmp _ a b) => p e || exprAny p a || exprAny p b
  | e@(.ptrCmp _ a b) => p e || exprAny p a || exprAny p b
  | e@(.land a b) => p e || exprAny p a || exprAny p b
  | e@(.lor a b) => p e || exprAny p a || exprAny p b
  | e@(.cond c a b _) => p e || exprAny p c || exprAny p a || exprAny p b
  | e@(.shift _ a b _) => p e || exprAny p a || exprAny p b
  | e@(.cast a _) => p e || exprAny p a
  | e@(.addrOfIndex a i _) => p e || exprAny p a || exprAny p i
  | e@(.fieldLoad base _ _ _) => p e || exprAny p base
  | e@(.addrOfField base _ _ _) => p e || exprAny p base
  | e@(.decay base _ _ _) => p e || exprAny p base
  | e@(.memcmp a b _) => p e || exprAny p a || exprAny p b
  | e@(.bswap32 a) => p e || exprAny p a
  | e@(.undef _) => p e

/-- Some expression node of a statement satisfies `p`. -/
def anyExprInStmt (p : SExpr → Bool) : SStmt → Bool
  | .skip => false
  | .seq a b => anyExprInStmt p a || anyExprInStmt p b
  | .decl _ _ e => exprAny p e
  | .declCell _ _ => false
  | .assign lv e =>
      (match lv with
       | .var _ _ => false
       | .index a i _ => exprAny p a || exprAny p i) || exprAny p e
  | .ite c t e => exprAny p c || anyExprInStmt p t || anyExprInStmt p e
  | .loop c body => exprAny p c || anyExprInStmt p body
  | .ret none => false
  | .ret (some e) => exprAny p e
  | .call _ args _ => args.any (exprAny p)
  | .externCall _ args _ => args.any (exprAny p)

/-- Some sub-statement satisfies `p`. -/
def anySubStmt (p : SStmt → Bool) : SStmt → Bool
  | s@(.seq a b) => p s || anySubStmt p a || anySubStmt p b
  | s@(.ite _ t e) => p s || anySubStmt p t || anySubStmt p e
  | s@(.loop _ body) => p s || anySubStmt p body
  | s => p s

/-- A field load at the named field and byte offset. -/
def hasFieldReadAt (s : SStmt) (fname : String) (off : Nat) : Bool :=
  anyExprInStmt (fun e => match e with
    | .fieldLoad _ f o _ => (f == fname) && (o == off)
    | _ => false) s

/-- A store through the index-0 lvalue of the named local, the source layer's
lowering of `*p = v`. -/
def hasDerefStore (s : SStmt) (x : String) : Bool :=
  anySubStmt (fun st => match st with
    | .assign (.index (.var y _) (.num k _) _) _ => (y == x) && (k == 0)
    | _ => false) s

/-- An explicit array-field decay at the named field. -/
def hasArrayDecay (s : SStmt) (fname : String) : Bool :=
  anyExprInStmt (fun e => match e with
    | .decay _ f _ _ => f == fname
    | _ => false) s

/-- The address of an array-typed field at the named field and byte offset,
the node `&pWal->hdr.aSalt` lowers to. -/
def hasArrayFieldAddr (s : SStmt) (fname : String) (off : Nat) : Bool :=
  anyExprInStmt (fun e => match e with
    | .addrOfField _ f o (.ptr (.array _ _)) => (f == fname) && (o == off)
    | _ => false) s

/-- A `memcmp` over the given byte count. -/
def hasMemcmpExpr (s : SStmt) (n : Nat) : Bool :=
  anyExprInStmt (fun e => match e with
    | .memcmp _ _ k => k == n
    | _ => false) s

/-- The salt comparison's frame-header argument is `&aFrame[off]`, as the
address of the `aSalt` field of `pWal->hdr` compared over eight bytes. -/
def hasMemcmpSaltAt (s : SStmt) (off : Nat) : Bool :=
  anyExprInStmt (fun e => match e with
    | .memcmp (.addrOfField
        (.addrOfField (.var "pWal" (.ptr (.struct "Wal" 144 8))) "hdr" 72
          (.ptr (.struct "WalIndexHdr" 48 4)))
        "aSalt" 32 (.ptr (.array .u32 2)))
        (.addrOfIndex (.var "aFrame" (.ptr .u8)) (.num k _) (.ptr .u8)) 8 =>
        k == off
    | _ => false) s

/-- The short-circuit guard: a statement call followed by an `if` whose second
call is on the false branch only. -/
def hasShortCircuitCall (s : SStmt) (f : String) : Bool :=
  anySubStmt (fun st => match st with
    | .seq (.call g _ _) (.ite _ t e) =>
        (g == f) && ((hasCallTo t f) == false) && hasCallTo e f
    | _ => false) s
where
  /-- Some program call to `f`. -/
  hasCallTo : SStmt → String → Bool
    | .seq a b, f => hasCallTo a f || hasCallTo b f
    | .ite _ t e, f => hasCallTo t f || hasCallTo e f
    | .loop _ body, f => hasCallTo body f
    | .call g _ _, f => g == f
    | _, _ => false

/-- A `sqlite3Get4byte` call whose argument is `&aFrame[off]`. -/
def hasCallAtFrameOffset (s : SStmt) (f : String) (off : Nat) : Bool :=
  anySubStmt (fun st => match st with
    | .call g [a] _ =>
        (g == f) && (match a with
          | .addrOfIndex (.var y (.ptr .u8)) (.num k _) (.ptr .u8) =>
              (y == "aFrame") && (k == off)
          | _ => false)
    | _ => false) s

/-- The declaration of the cell `x` at type `t`. -/
def hasDeclCell (s : SStmt) (x : String) (t : STy) : Bool :=
  anySubStmt (fun st => match st with
    | .declCell y u => (y == x) && (u == t)
    | _ => false) s

/-- An `externCall` to `name` with the given byte count as its third argument. -/
def hasExternCallBytes (s : SStmt) (name : String) (n : Nat) : Bool :=
  anySubStmt (fun st => match st with
    | .externCall g [_, _, .num k _] _ => (g == name) && (k == n)
    | _ => false) s

/-- `__builtin_bswap32` of the index-0 load of the cell `x`. -/
def hasBswapIndex0 (s : SStmt) (x : String) : Bool :=
  anyExprInStmt (fun e => match e with
    | .bswap32 (.index (.var y (.ptr .u32)) (.num k _) .u32) => (y == x) && (k == 0)
    | _ => false) s

/-- A program call to `f` with `n` arguments. -/
def hasCallArity (s : SStmt) (f : String) (n : Nat) : Bool :=
  anySubStmt (fun st => match st with
    | .call g args _ => (g == f) && (args.length == n)
    | _ => false) s

/-! ## The layout, emission and typing theorems -/

/-- The pinned accessed-field registry entries for the two structs. -/
theorem walStructInfo_ok :
    structInfo "Wal" = some (144, 8, walFields) ∧
      structInfo "WalIndexHdr" = some (48, 4, walIndexHdrFields) :=
  ⟨by decide, by decide⟩

/-- Both registry entries are consistent layouts. -/
theorem walLayout_consistent :
    layoutOK 144 8 walFields = true ∧ layoutOK 48 4 walIndexHdrFields = true :=
  ⟨by decide, by decide⟩

/-- The accessed fields the decoder reads are the pinned offsets and types. -/
theorem walFields_pinned :
    fieldOf? walFields "hdr" = some (72, .struct "WalIndexHdr" 48 4) ∧
      fieldOf? walFields "szPage" = some (56, .u32) ∧
      fieldOf? walIndexHdrFields "bigEndCksum" = some (13, .u8) ∧
      fieldOf? walIndexHdrFields "aFrameCksum" = some (24, .array .u32 2) ∧
      fieldOf? walIndexHdrFields "aSalt" = some (32, .array .u32 2) :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The helper is emitted from the selected branch: the cell declaration, the
four-byte `memcpy` into it, and the byte reversal of its index-0 load. -/
theorem walHelper_emitted :
    hasDeclCell walHelperBody "x" .u32 = true ∧
      hasExternCallBytes walHelperBody "memcpy" 4 = true ∧
      hasBswapIndex0 walHelperBody "x" = true :=
  ⟨by decide, by decide, by decide⟩

/-- The decoder program's callees, in definition order. -/
theorem walDecoder_callees :
    walDecoderProg.funcs.map (·.name) =
      ["walChecksumBytes", "sqlite3Get4byte", "walDecodeFrame"] := by
  decide

/-- The kernel checks the emitted decoder program. -/
theorem walDecoder_typed_check : checkProgram walDecoderProg = true := by
  decide

/-- The emitted decoder body is structurally recognisable: the pinned field
reads, the dereference stores, the array-value decay and the array field's
address, the salt comparison at frame offset 8, the short circuit, the helper
calls at their frame offsets, and the five-argument checksum call. -/
theorem walDecoder_census :
    hasFieldReadAt walDecoderBody "szPage" 56 = true ∧
      hasFieldReadAt walDecoderBody "bigEndCksum" 13 = true ∧
      hasDerefStore walDecoderBody "piPage" = true ∧
      hasDerefStore walDecoderBody "pnTruncate" = true ∧
      hasArrayDecay walDecoderBody "aFrameCksum" = true ∧
      hasArrayFieldAddr walDecoderBody "aSalt" 32 = true ∧
      hasMemcmpExpr walDecoderBody 8 = true ∧
      hasMemcmpSaltAt walDecoderBody 8 = true ∧
      hasShortCircuitCall walDecoderBody "sqlite3Get4byte" = true ∧
      hasCallAtFrameOffset walDecoderBody "sqlite3Get4byte" 0 = true ∧
      hasCallAtFrameOffset walDecoderBody "sqlite3Get4byte" 16 = true ∧
      hasCallAtFrameOffset walDecoderBody "sqlite3Get4byte" 20 = true ∧
      hasCallAtFrameOffset walDecoderBody "sqlite3Get4byte" 4 = true ∧
      hasCallArity walDecoderBody "walChecksumBytes" 5 = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The one-line salt-offset mutation changes the emitted program, and the
census discriminates the pinned offset from the mutant's at both offsets. -/
theorem walDecoder_mutation_sensitive :
    walProgramEqbFull walDecoderProg walDecoderMutantProg = false ∧
      hasMemcmpSaltAt walDecoderBody 8 = true ∧
      hasMemcmpSaltAt walDecoderBody 16 = false ∧
      hasMemcmpSaltAt walDecoderMutantBody 8 = false ∧
      hasMemcmpSaltAt walDecoderMutantBody 16 = true :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The negative control: a term without the shape is rejected by each walker,
and the complete equality is reflexive. -/
theorem walDecoder_census_negative :
    hasDerefStore .skip "piPage" = false ∧
      hasMemcmpExpr .skip 8 = false ∧
      hasFieldReadAt .skip "szPage" 56 = false ∧
      hasMemcmpSaltAt .skip 8 = false ∧
      hasShortCircuitCall .skip "sqlite3Get4byte" = false ∧
      hasArrayFieldAddr .skip "aSalt" 32 = false ∧
      hasDeclCell .skip "x" .u32 = false ∧
      walProgramEqbFull walDecoderProg walDecoderProg = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## A concrete helper run -/

/-- The four bytes of the helper's source block, in order. -/
def walGet4byteBytes : List UInt8 := [0, 1, 2, 3]

/-- A four-byte block 1 holding `[0,1,2,3]`, with the next identity at 2. -/
def walGet4byteSrcMem : Mem :=
  { blocks := fun b =>
      if b = 1 then
        some { size := 4, data := fun j => MemVal.byte (walGet4byteBytes.getD j 0),
               writable := fun _ => true }
      else none,
    next := 2 }

/-- The helper's parameter environment: `p` points at the source block. -/
def walGet4byteEnv : Env := Env.update (fun _ => none) "p" (.ptr 1 0)

/-- The helper's start state on that block. -/
noncomputable def walGet4byteState : SState :=
  { env := walGet4byteEnv, mem := walGet4byteSrcMem, prog := walHelperProg,
    retTy := .u32, stmt := walHelperBody, k := .stop }

/-- The heap after the declaration's allocation: the fresh cell is block 2. -/
def walGet4byteCellMem : Mem := (walGet4byteSrcMem.alloc 4).1

/-- The heap after the `memcpy`: the cell holds the four source bytes and every
other block is the source heap's. The `error` arm makes the definition total;
the run below reduces the copy to its `ok` branch. -/
def walGet4byteOutMem : Mem :=
  match copyBytes walGet4byteCellMem (1, 0) (2, 0) 4 with
  | .ok m => m
  | .error _ => walGet4byteSrcMem

/-- The emitted helper runs on `[0,1,2,3]`: the cell is allocated at block 2,
`memcpy` copies four bytes into it, and `__builtin_bswap32` of the cell's
index-0 load returns the big-endian word `0x00010203`, leaving the caller's
block unchanged. -/
theorem walGet4byte_run :
    SHaltsTo walGet4byteState (.ret (.int 0x00010203) walGet4byteOutMem) ∧
      walGet4byteOutMem.next = 3 ∧
      walGet4byteOutMem.blocks 1 = walGet4byteSrcMem.blocks 1 ∧
      walGet4byteOutMem.load .u8 2 0 = .ok (.int 0) ∧
      walGet4byteOutMem.load .u8 2 1 = .ok (.int 1) ∧
      walGet4byteOutMem.load .u8 2 2 = .ok (.int 2) ∧
      walGet4byteOutMem.load .u8 2 3 = .ok (.int 3) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  show SHaltsTo
    ⟨walGet4byteEnv, walGet4byteSrcMem, walHelperProg, .u32, walHelperBody, .stop⟩
    (.ret (.int 0x00010203) walGet4byteOutMem)
  rw [walHelperBody_eq]
  exact SHaltsTo.ret (SRunN.step
    (SStep.seqStep)
    (SRunN.step
      (SStep.declCell (m' := walGet4byteCellMem) (b := 2) rfl SResume.seq)
      (SRunN.step
        (SStep.seqStep)
        (SRunN.step
          (SStep.externOk (ps := [.objPtr, .objPtr, .size]) (ret := .void)
            rfl rfl rfl SResume.seq)
          (SRunN.ret
            (SStep.retSome (v := .int 0x00010203) (v' := .int 0x00010203)
              rfl rfl (SResumeRet.stop _)))))))

/-! ## Axiom census -/

#print axioms walStructInfo_ok
#print axioms walLayout_consistent
#print axioms walFields_pinned
#print axioms walHelper_emitted
#print axioms walHelperBody_eq
#print axioms walDecoder_callees
#print axioms walDecoder_typed_check
#print axioms walDecoder_census
#print axioms walDecoder_mutation_sensitive
#print axioms walDecoder_census_negative
#print axioms walGet4byte_run

end Sealean.Sqlite.Wal
