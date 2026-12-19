/-
The pinned SQLite WAL checksum body as a typed source program.

`c/sqlite/wal_pin.c` carries `walChecksumBytes` in the recorded
x86-64 LP64 little-endian profile. This module reads that body at
elaboration time, lowers the statement-level forms the shared source
semantics does not put in `SStmt` (`do`/`while`, `+=`, the hoisted
`*aData++` temporary, uninitialised declarations), annotates it with
`inferProgram`, and emits the resulting term as the reducible definition
`walChecksumProg`, exactly as `Sealean/C/Source/Program.lean` emits the
JSON translation unit.

The reader is trusted machinery: the kernel checks the emitted term, not
that parsing preserves C meaning. The elaborator refuses an unrecognised
construct and re-emits the program from a one-line mutated copy of the
pinned bytes; a no-op replacement or an identical term fails the build, so
a stale digest alone cannot pass.
-/
import Lean
import Sealean.C.Source.Exec
import Sealean.C.Source.Program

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
either side cannot merge. The pinned body contains no line comments. -/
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
  | _, _ => none

private def isSingleSym : Char → Bool
  | '+' | '-' | '*' | '/' | '%' | '&' | '|' | '^' | '!' | '<' | '>'
  | '=' | '(' | ')' | '[' | ']' | '{' | '}' | ';' | ',' => true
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

private def expectIdentKw (s : String) : List Tok → Except String (List Tok)
  | .ident t :: rest => if t = s then .ok rest else .error s!"expected '{s}', got '{t}'"
  | _ => .error s!"expected '{s}'"

private def startsType : List Tok → Bool
  | .ident "void" :: _ => true
  | .ident "int" :: _ => true
  | .ident "u8" :: _ => true
  | .ident "u32" :: _ => true
  | .ident "u64" :: _ => true
  | .ident "long" :: _ => true
  | .ident "const" :: _ => true
  | _ => false

private def parseBaseTy : List Tok → Except String (STy × List Tok)
  | .ident "void" :: rest => .ok (.void, rest)
  | .ident "int" :: rest => .ok (.int, rest)
  | .ident "u8" :: rest => .ok (.u8, rest)
  | .ident "u32" :: rest => .ok (.u32, rest)
  | .ident "u64" :: rest => .ok (.u64, rest)
  | .ident "long" :: rest => .ok (.long, rest)
  | .ident "const" :: rest => parseBaseTy rest
  | _ => .error "expected a C type"

private partial def parseStars (t : STy) : List Tok → Except String (STy × List Tok)
  | .sym "*" :: rest => parseStars (.ptr t) rest
  | rest => .ok (t, rest)

private def parseType (toks : List Tok) : Except String (STy × List Tok) := do
  let (base, rest) ← parseBaseTy toks
  parseStars base rest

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

/-- The exact `BYTESWAP32` expansion from the pinned macro, with the hex
literals carrying their C constant types. -/
private def byteswap32 (x : UExpr) : UExpr :=
  .arith .add
    (.arith .add
      (.arith .add
        (.shift .shl (.arith .band x (.hexNum 0x000000FF)) (.num 24))
        (.shift .shl (.arith .band x (.hexNum 0x0000FF00)) (.num 8)))
      (.shift .shr (.arith .band x (.hexNum 0x00FF0000)) (.num 8)))
    (.shift .shr (.arith .band x (.hexNum 0xFF000000)) (.num 24))

private def lvToUExpr : ULValue → UExpr
  | .var x => .var x
  | .index a i => .index a i
  | .field base fname => .fieldLoad base fname

/-- A right-nested sequence with `skip` for the empty and for the one-element
case, so every compound body and every emitted loop body has an explicit end. -/
private def seqOf : List UStmt → UStmt
  | [] => .skip
  | [s] => .seq s .skip
  | s :: rest => .seq s (seqOf rest)

private partial def parseBinAux (operand : List Tok → Except String (UExpr × List Tok))
    (ops : List (String × SArithOp)) (lhs : UExpr) (rest : List Tok) :
    Except String (UExpr × List Tok) :=
  match rest with
  | .sym s :: rest' =>
      match ops.find? (fun p => p.1 = s) with
      | some (_, op) => do
          let (rhs, rest'') ← operand rest'
          parseBinAux operand ops (.arith op lhs rhs) rest''
      | none => .ok (lhs, rest)
  | _ => .ok (lhs, rest)

private def parseBin (operand : List Tok → Except String (UExpr × List Tok))
    (ops : List (String × SArithOp)) (toks : List Tok) :
    Except String (UExpr × List Tok) := do
  let (lhs, rest) ← operand toks
  parseBinAux operand ops lhs rest

private partial def parseCmpAux (operand : List Tok → Except String (UExpr × List Tok))
    (ops : List (String × SCmpOp)) (lhs : UExpr) (rest : List Tok) :
    Except String (UExpr × List Tok) :=
  match rest with
  | .sym s :: rest' =>
      match ops.find? (fun p => p.1 = s) with
      | some (_, op) => do
          let (rhs, rest'') ← operand rest'
          parseCmpAux operand ops (.cmp op lhs rhs) rest''
      | none => .ok (lhs, rest)
  | _ => .ok (lhs, rest)

private def parseCmp (operand : List Tok → Except String (UExpr × List Tok))
    (ops : List (String × SCmpOp)) (toks : List Tok) :
    Except String (UExpr × List Tok) := do
  let (lhs, rest) ← operand toks
  parseCmpAux operand ops lhs rest

private def skipToClose (depth : Nat) : List Tok → Except String (List Tok)
  | [] => .error "unterminated assertion"
  | .sym "(" :: rest => skipToClose (depth + 1) rest
  | .sym ")" :: rest => if depth = 0 then .ok rest else skipToClose (depth - 1) rest
  | _ :: rest => skipToClose depth rest

mutual

private partial def parseExpr (toks : List Tok) : Except String (UExpr × List Tok) := do
  let (lhs, rest) ← parseLand toks
  parseLorAux lhs rest

private partial def parseLorAux (lhs : UExpr) (rest : List Tok) :
    Except String (UExpr × List Tok) :=
  match rest with
  | .sym "||" :: rest' => do
      let (rhs, rest'') ← parseLand rest'
      parseLorAux (.lor lhs rhs) rest''
  | _ => .ok (lhs, rest)

private partial def parseLand (toks : List Tok) : Except String (UExpr × List Tok) := do
  let (lhs, rest) ← parseEq toks
  parseLandAux lhs rest

private partial def parseLandAux (lhs : UExpr) (rest : List Tok) :
    Except String (UExpr × List Tok) :=
  match rest with
  | .sym "&&" :: rest' => do
      let (rhs, rest'') ← parseEq rest'
      parseLandAux (.land lhs rhs) rest''
  | _ => .ok (lhs, rest)

private partial def parseEq (toks : List Tok) : Except String (UExpr × List Tok) :=
  parseCmp parseRel [("==", .eq), ("!=", .ne)] toks

private partial def parseRel (toks : List Tok) : Except String (UExpr × List Tok) :=
  parseCmp parseShift [("<", .lt), ("<=", .le), (">", .gt), (">=", .ge)] toks

private partial def parseShift (toks : List Tok) : Except String (UExpr × List Tok) := do
  let (lhs, rest) ← parseAdd toks
  parseShiftAux lhs rest

private partial def parseShiftAux (lhs : UExpr) (rest : List Tok) :
    Except String (UExpr × List Tok) :=
  match rest with
  | .sym "<<" :: rest' => do
      let (rhs, rest'') ← parseAdd rest'
      parseShiftAux (.shift .shl lhs rhs) rest''
  | .sym ">>" :: rest' => do
      let (rhs, rest'') ← parseAdd rest'
      parseShiftAux (.shift .shr lhs rhs) rest''
  | _ => .ok (lhs, rest)

private partial def parseAdd (toks : List Tok) : Except String (UExpr × List Tok) :=
  parseBin parseMul [("+", .add), ("-", .sub)] toks

private partial def parseMul (toks : List Tok) : Except String (UExpr × List Tok) :=
  parseBin parseUnary [("*", .mul), ("/", .div), ("%", .mod)] toks

private partial def parseUnary : List Tok → Except String (UExpr × List Tok)
  | .sym "!" :: rest => do
      let (e, rest') ← parseUnary rest
      pure (.un .not e, rest')
  | .sym "-" :: rest => do
      let (e, rest') ← parseUnary rest
      pure (.un .neg e, rest')
  | .sym "*" :: .ident x :: .sym "++" :: rest => pure (.postIncDeref x, rest)
  | .sym "*" :: rest => do
      let (e, rest') ← parseUnary rest
      pure (.index e (.num 0), rest')
  | .sym "&" :: rest => do
      let (e, rest') ← parseUnary rest
      match e with
      | .index a i => pure (.addrOfIndex a i, rest')
      | _ => .error "address-of is admitted only for an indexed lvalue"
  | rest => parsePrimary rest

private partial def parsePrimary : List Tok → Except String (UExpr × List Tok)
  | .num n hex :: rest => .ok (if hex then .hexNum n else .num n, rest)
  | .ident "BYTESWAP32" :: .sym "(" :: rest => do
      let (e, rest') ← parseExpr rest
      let rest'' ← expect ")" rest'
      pure (byteswap32 e, rest'')
  | .ident x :: rest => parseIndexes (.var x) rest
  | .sym "(" :: rest =>
      if startsType rest then do
        let (t, rest') ← parseType rest
        let rest'' ← expect ")" rest'
        let (e, rest''') ← parseUnary rest''
        pure (.cast e t, rest''')
      else do
        let (e, rest') ← parseExpr rest
        let rest'' ← expect ")" rest'
        pure (e, rest'')
  | _ => .error "expected an expression"

private partial def parseIndexes (e : UExpr) : List Tok → Except String (UExpr × List Tok)
  | .sym "[" :: rest => do
      let (i, rest') ← parseExpr rest
      let rest'' ← expect "]" rest'
      parseIndexes (.index e i) rest''
  | rest => .ok (e, rest)

private partial def parseLValueIndexes (lv : ULValue) :
    List Tok → Except String (ULValue × List Tok)
  | .sym "[" :: rest => do
      let (i, rest') ← parseExpr rest
      let rest'' ← expect "]" rest'
      parseLValueIndexes (.index (lvToUExpr lv) i) rest''
  | rest => .ok (lv, rest)

end

private def parseLValue (toks : List Tok) : Except String (ULValue × List Tok) := do
  let (x, rest) ← expectIdent toks
  parseLValueIndexes (.var x) rest

private partial def parseAssignExpr (toks : List Tok) :
    Except String (List UStmt × UExpr × List Tok) :=
  match toks with
  | .ident _ :: _ =>
      match parseLValue toks with
      | .ok (lv, rest) =>
          match rest with
          | .sym "=" :: rest' => do
              let (stmts, e, rest'') ← parseAssignExpr rest'
              pure (stmts ++ [.assign lv e], lvToUExpr lv, rest'')
          | _ => do
              let (e, rest') ← parseExpr toks
              pure ([], e, rest')
      | .error _ => do
          let (e, rest') ← parseExpr toks
          pure ([], e, rest')
  | _ => do
      let (e, rest') ← parseExpr toks
      pure ([], e, rest')

private def parseAssignStmt (toks : List Tok) : Except String (UStmt × List Tok) := do
  let (lv, rest) ← parseLValue toks
  match rest with
  | .sym "=" :: rest' => do
      let (stmts, e, rest'') ← parseAssignExpr rest'
      let rest''' ← expect ";" rest''
      pure (seqOf (stmts ++ [.assign lv e]), rest''')
  | .sym "+=" :: rest' => do
      let (e, rest'') ← parseExpr rest'
      let rest''' ← expect ";" rest''
      pure (.assignOp .add lv e, rest''')
  | _ => .error "expected '=' or '+=' in a statement"

private partial def parseDecls (base : STy) (acc : List UStmt) :
    List Tok → Except String (List UStmt × List Tok)
  | toks => do
    let (t, rest) ← parseStars base toks
    let (x, rest) ← expectIdent rest
    match rest with
    | .sym "=" :: rest' => do
        let (e, rest'') ← parseExpr rest'
        match rest'' with
        | .sym "," :: rest''' => parseDecls base (acc ++ [.decl x t e]) rest'''
        | .sym ";" :: rest''' => .ok (acc ++ [.decl x t e], rest''')
        | _ => .error "expected ',' or ';' after an initializer"
    | .sym "," :: rest' => parseDecls base (acc ++ [.declUninit x t]) rest'
    | .sym ";" :: rest' => .ok (acc ++ [.declUninit x t], rest')
    | _ => .error "expected '=', ',' or ';' in a declaration"

private def parseDeclStmt (toks : List Tok) : Except String (UStmt × List Tok) := do
  let (base, rest) ← parseBaseTy toks
  let (ds, rest) ← parseDecls base [] rest
  pure (seqOf ds, rest)

mutual

private partial def parseStmts (acc : List UStmt) :
    List Tok → Except String (List UStmt × List Tok)
  | [] => .error "unexpected end of the function body"
  | .sym "}" :: rest => .ok (acc.reverse, rest)
  | toks => do
      let (s, rest) ← parseStmt toks
      parseStmts (s :: acc) rest

private partial def parseStmt : List Tok → Except String (UStmt × List Tok)
  | .sym "{" :: rest => do
      let (ss, rest') ← parseStmts [] rest
      pure (seqOf ss, rest')
  | .ident "if" :: rest => do
      let rest ← expect "(" rest
      let (c, rest) ← parseExpr rest
      let rest ← expect ")" rest
      let (t, rest) ← parseStmt rest
      match rest with
      | .ident "else" :: rest' => do
          let (e, rest'') ← parseStmt rest'
          pure (.ite c t e, rest'')
      | _ => pure (.ite c t .skip, rest)
  | .ident "do" :: rest => do
      let (body, rest) ← parseStmt rest
      let rest ← expectIdentKw "while" rest
      let rest ← expect "(" rest
      let (c, rest) ← parseExpr rest
      let rest ← expect ")" rest
      let rest ← expect ";" rest
      pure (.doWhile body c, rest)
  | .ident "assert" :: rest => do
      let rest ← expect "(" rest
      let rest ← skipToClose 0 rest
      let rest ← expect ";" rest
      pure (.skip, rest)
  | toks =>
      if startsType toks then parseDeclStmt toks else parseAssignStmt toks

end

private def parseFunc (toks : List Tok) :
    Except String (List (String × STy) × UStmt × List Tok) := do
  let (params, rest) ← parseParamsAux [] toks
  let rest ← expect "{" rest
  let (ss, rest) ← parseStmts [] rest
  pure (params, seqOf ss, rest)

/-! ## The post-increment lowering and the collected local types -/

private def collectDecls : UStmt → List (String × STy)
  | .decl x t _ => [(x, t)]
  | .declUninit x t => [(x, t)]
  | .seq a b => collectDecls a ++ collectDecls b
  | .ite _ t e => collectDecls t ++ collectDecls e
  | .loop _ body => collectDecls body
  | .doWhile body _ => collectDecls body
  | _ => []

private def lookupTy (env : List (String × STy)) (x : String) : Option STy :=
  (env.find? (fun p => p.1 = x)).map (·.2)

private partial def hoistExpr (env : List (String × STy)) :
    UExpr → Except String (List UStmt × UExpr × Bool)
  | .postIncDeref x =>
      match lookupTy env x with
      | some (.ptr .u32) =>
          pure ([.assign (.var "tmp") (.index (.var x) (.num 0)),
                 .assign (.var x) (.addrOfIndex (.var x) (.num 1))], .var "tmp", true)
      | some (.ptr _) => .error "the post-increment lowering admits only a u32 pointer"
      | _ => .error "the post-increment lowering needs a pointer local"
  | .num n => pure ([], .num n, false)
  | .hexNum n => pure ([], .hexNum n, false)
  | .var x => pure ([], .var x, false)
  | .index a i => do
      let (sa, a', ua) ← hoistExpr env a
      let (si, i', ui) ← hoistExpr env i
      pure (sa ++ si, .index a' i', ua || ui)
  | .un op a => do
      let (sa, a', ua) ← hoistExpr env a
      pure (sa, .un op a', ua)
  | .arith op a b => do
      let (sa, a', ua) ← hoistExpr env a
      let (sb, b', ub) ← hoistExpr env b
      pure (sa ++ sb, .arith op a' b', ua || ub)
  | .cmp op a b => do
      let (sa, a', ua) ← hoistExpr env a
      let (sb, b', ub) ← hoistExpr env b
      pure (sa ++ sb, .cmp op a' b', ua || ub)
  | .land a b => do
      let (sa, a', ua) ← hoistExpr env a
      let (sb, b', ub) ← hoistExpr env b
      pure (sa ++ sb, .land a' b', ua || ub)
  | .lor a b => do
      let (sa, a', ua) ← hoistExpr env a
      let (sb, b', ub) ← hoistExpr env b
      pure (sa ++ sb, .lor a' b', ua || ub)
  | .cond c a b => do
      let (sc, c', uc) ← hoistExpr env c
      let (sa, a', ua) ← hoistExpr env a
      let (sb, b', ub) ← hoistExpr env b
      pure (sc ++ sa ++ sb, .cond c' a' b', uc || ua || ub)
  | .shift op a b => do
      let (sa, a', ua) ← hoistExpr env a
      let (sb, b', ub) ← hoistExpr env b
      pure (sa ++ sb, .shift op a' b', ua || ub)
  | .cast a t => do
      let (sa, a', ua) ← hoistExpr env a
      pure (sa, .cast a' t, ua)
  | .addrOfIndex a i => do
      let (sa, a', ua) ← hoistExpr env a
      let (si, i', ui) ← hoistExpr env i
      pure (sa ++ si, .addrOfIndex a' i', ua || ui)
  | .sizeofType t => pure ([], .sizeofType t, false)
  | .sizeofExpr e => do
      let (se, e', ue) ← hoistExpr env e
      pure (se, .sizeofExpr e', ue)
  | .alignofType t => pure ([], .alignofType t, false)
  | .offsetofField base fname off => pure ([], .offsetofField base fname off, false)
  | .fieldLoad base f => do let (s,b',u) ← hoistExpr env base; pure (s, .fieldLoad b' f, u)
  | .addrOfField base fname => do let (s,b',u) ← hoistExpr env base; pure (s, .addrOfField b' fname, u)

private partial def hoistArgs (env : List (String × STy)) (acc : List UStmt)
    (args' : List UExpr) (u : Bool) :
    List UExpr → Except String (List UStmt × List UExpr × Bool)
  | [] => pure (acc, args'.reverse, u)
  | a :: rest => do
      let (ss, a', ua) ← hoistExpr env a
      hoistArgs env (acc ++ ss) (a' :: args') (u || ua) rest

/-- Hoist the initializer expressions of an array declaration left to right;
their post-increment dereferences become statements before the declaration. -/
private partial def hoistInitList (env : List (String × STy)) (acc : List UStmt)
    (es' : List UExpr) (u : Bool) :
    List UExpr → Except String (List UStmt × List UExpr × Bool)
  | [] => pure (acc, es'.reverse, u)
  | e :: rest => do
      let (ss, e', ue) ← hoistExpr env e
      hoistInitList env (acc ++ ss) (e' :: es') (u || ue) rest

private partial def hoistStmt (env : List (String × STy)) :
    UStmt → Except String (List UStmt × Bool)
  | .skip => pure ([], false)
  | .seq a b => do
      let (la, ua) ← hoistStmt env a
      let (lb, ub) ← hoistStmt env b
      pure (la ++ lb, ua || ub)
  | .decl x t init => do
      let (ss, init', u) ← hoistExpr env init
      pure (ss ++ [.decl x t init'], u)
  | .declUninit x t => pure ([.declUninit x t], false)
  | .declArray x t n init =>
      match init with
      | none => pure ([.declArray x t n none], false)
      | some es => do
          let (ss, es', u) ← hoistInitList env [] [] false es
          pure (ss ++ [.declArray x t n (some es')], u)
  | .block body => do
      let (lb, ub) ← hoistStmt env body
      pure ([.block (seqOf lb)], ub)
  | .assign lv rhs => do
      let (ss, rhs', u) ← hoistExpr env rhs
      pure (ss ++ [.assign lv rhs'], u)
  | .assignOp op lv rhs => do
      let (ss, rhs', u) ← hoistExpr env rhs
      pure (ss ++ [.assignOp op lv rhs'], u)
  | .ite c t e => do
      let (cs, c', uc) ← hoistExpr env c
      let (lt, ut) ← hoistStmt env t
      let (le, ue) ← hoistStmt env e
      pure (cs ++ [.ite c' (seqOf lt) (seqOf le)], uc || ut || ue)
  | .loop c body => do
      let (cs, _, _) ← hoistExpr env c
      unless cs.isEmpty do
        .error "a post-increment in a loop condition is not admitted"
      let (lb, ub) ← hoistStmt env body
      pure ([.loop c (seqOf lb)], ub)
  | .doWhile body c => do
      let (lb, ub) ← hoistStmt env body
      let (cs, _, _) ← hoistExpr env c
      unless cs.isEmpty do
        .error "a post-increment in a do/while condition is not admitted"
      pure ([.doWhile (seqOf lb) c], ub)
  | .ret none => pure ([.ret none], false)
  | .ret (some e) => do
      let (ss, e', u) ← hoistExpr env e
      pure (ss ++ [.ret (some e')], u)
  | .call f args dest => do
      let (ss, args', u) ← hoistArgs env [] [] false args
      pure (ss ++ [.call f args' dest], u)
  | .externCall name args dest => do let (ss,args',u) ← hoistArgs env [] [] false args; pure (ss ++ [.externCall name args' dest], u)

/-! ## The reader -/

/-- Read the pinned checksum function and annotate it. -/
private def parseChecksum (src : String) : Except String Program := do
  let parts := src.splitOn "static void walChecksumBytes("
  let rest ← match parts with
    | [_, r] => .ok r
    | _ => .error "expected exactly one walChecksumBytes definition"
  let chars := stripBlockComments false rest.toList
  let (paramChars, afterOpen) := chars.span (fun c => c ≠ '{')
  let afterOpen ← match afterOpen with
    | '{' :: tail => .ok tail
    | _ => .error "expected the checksum function body"
  let (bodyChars, _) := takeBody 1 [] afterOpen
  let toks ← tokenize (paramChars ++ ['{'] ++ bodyChars)
  let (params, parsedBody, _) ← parseFunc toks
  let env := params ++ collectDecls parsedBody
  if env.any (fun p => p.1 = "tmp") then
    .error "the checksum body already declares the hoisted temporary tmp"
  else pure ()
  let (list, used) ← hoistStmt env parsedBody
  -- C's `static void` helper falls off the end of the body; `SResume.stop`
  -- faults, so the reader emits the implicit `return;` as an explicit `ret
  -- none` on the body's right spine.
  let inner := seqOf (if used then .declUninit "tmp" .u32 :: list else list)
  let body := .seq inner (.ret none)
  inferProgram [{ name := "walChecksumBytes", ret := .void, params, body }]

/-! ## Elaboration: the two emitted programs and the mutation control -/

private def addProgramDef (nm : String) (p : Program) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  liftCoreM <| addDecl (.defnDecl
    { name := ns.str nm, levelParams := [], type := mkConst ``Sealean.C.Source.Program,
      value := Sealean.C.Source.emitProgramExpr p, hints := .abbrev, safety := .safe })

elab "walChecksumProgram " "(" src:term ")" : command => do
  let srcStr ← liftTermElabM do
    let e ← Term.elabTerm src none
    let e ← instantiateMVars e
    match e with
    | .lit (.strVal s) => pure s
    | _ => throwError "walChecksumProgram: argument is not a string literal"
  unless (srcStr.splitOn "#define BYTESWAP32(x)").length = 2 do
    throwError "walChecksumProgram: the pinned BYTESWAP32 definition is absent"
  let prog ← match parseChecksum srcStr with
    | .ok p => pure p
    | .error e => throwError "walChecksumProgram: {e}"
  let mutStr := srcStr.replace
    "s1 += BYTESWAP32(aData[0]) + s2;"
    "s1 += BYTESWAP32(aData[0]) + s1;"
  if mutStr = srcStr then
    throwError "walChecksumProgram: the accumulator mutation did not apply"
  let mutProg ← match parseChecksum mutStr with
    | .ok p => pure p
    | .error e => throwError "walChecksumProgram (mutant): {e}"
  unless decide (prog ≠ mutProg) do
    throwError "walChecksumProgram: a changed accumulator line did not change the emitted program"
  addProgramDef "walChecksumProg" prog
  addProgramDef "walChecksumMutantProg" mutProg
  logInfo "walChecksumProgram: control OK (pinned body emitted; the changed accumulator line changes the term)"

walChecksumProgram (include_str "../../../c/sqlite/wal_pin.c")

/-! ## The emitted body and the census -/

/-- The emitted checksum body. This alias is kernel-visible only: Lean 4.35's
compiler mislowers a definition whose value projects the emitted term (an IR
join-point failure), so the project is marked `noncomputable` and is never
compiled. -/
noncomputable def walChecksumBody : SStmt := bodyOf walChecksumProg "walChecksumBytes"

/-- The emitted body of the one-line mutant. -/
noncomputable def walChecksumMutantBody : SStmt :=
  bodyOf walChecksumMutantProg "walChecksumBytes"

/-- Whether a statement's right spine ends in a value-less `return`. A `void`
body whose last statement is not such a return faults `fellOffEnd` at the body
boundary, so the reader's fall-off normalization is observable here. -/
def endsWithRetNone : SStmt → Bool
  | .ret none => true
  | .seq _ b => endsWithRetNone b
  | .block body => endsWithRetNone body
  | _ => false

/-- The emitted checksum body ends in the explicit `ret none` that C's
fall-off-the-end of a `void` function means. -/
theorem walChecksum_retNone : endsWithRetNone walChecksumBody = true := by decide

/-- The control: a body that does not end in a return is rejected. -/
theorem endsWithRetNone_skip : endsWithRetNone .skip = false := by decide

/-- The ordinary native pair, as the reader lowers it: the first load uses the
old cursor, the cursor then advances, the accumulator updates, and the second
load uses the new cursor before the second accumulator update. -/
def walPairS1 : SStmt :=
  .assign (.var "tmp" .u32) (.index (.var "aData" (.ptr .u32)) (.num 0 .int) .u32)

def walPairS2 : SStmt :=
  .assign (.var "aData" (.ptr .u32))
    (.addrOfIndex (.var "aData" (.ptr .u32)) (.num 1 .int) (.ptr .u32))

def walPairS3 : SStmt :=
  .assign (.var "s1" .u32)
    (.arith .add (.var "s1" .u32)
      (.arith .add (.var "tmp" .u32) (.var "s2" .u32) .u32) .u32)

def walPairS4 : SStmt := walPairS1

def walPairS5 : SStmt := walPairS2

def walPairS6 : SStmt :=
  .assign (.var "s2" .u32)
    (.arith .add (.var "s2" .u32)
      (.arith .add (.var "tmp" .u32) (.var "s1" .u32) .u32) .u32)

def walPairBody : SStmt :=
  .seq walPairS1 (.seq walPairS2 (.seq walPairS3
    (.seq walPairS4 (.seq walPairS5 (.seq walPairS6 .skip)))))

def exprHasShift : SExpr → Bool
  | .shift _ _ _ _ => true
  | .num _ _ | .hexNum _ _ | .var _ _ | .undef _ => false
  | .index a i _ => exprHasShift a || exprHasShift i
  | .un _ a _ => exprHasShift a
  | .arith _ a b _ => exprHasShift a || exprHasShift b
  | .cmp _ a b | .ptrCmp _ a b | .land a b | .lor a b => exprHasShift a || exprHasShift b
  | .cond c a b _ => exprHasShift c || exprHasShift a || exprHasShift b
  | .cast a _ => exprHasShift a
  | .addrOfIndex a i _ => exprHasShift a || exprHasShift i
  | .fieldLoad base _ _ _ => exprHasShift base
  | .addrOfField base _ _ _ => exprHasShift base
  | .decay base _ _ _ => exprHasShift base
  | .memcmp a b _ => exprHasShift a || exprHasShift b
  | .bswap32 a => exprHasShift a
  | .sizeofType _ => false
  | .sizeofExpr a => exprHasShift a
  | .alignofType _ => false
  | .offsetofField _ _ _ => false

/-- Whether an expression contains a bitwise-and node, one of the operators in
the pinned `BYTESWAP32` expansion. -/
def exprHasBand : SExpr → Bool
  | .arith .band _ _ _ => true
  | .num _ _ | .hexNum _ _ | .var _ _ | .undef _ => false
  | .index a i _ => exprHasBand a || exprHasBand i
  | .un _ a _ => exprHasBand a
  | .arith _ a b _ => exprHasBand a || exprHasBand b
  | .cmp _ a b | .ptrCmp _ a b | .land a b | .lor a b => exprHasBand a || exprHasBand b
  | .cond c a b _ => exprHasBand c || exprHasBand a || exprHasBand b
  | .shift _ a b _ => exprHasBand a || exprHasBand b
  | .cast a _ => exprHasBand a
  | .addrOfIndex a i _ => exprHasBand a || exprHasBand i
  | .fieldLoad base _ _ _ => exprHasBand base
  | .addrOfField base _ _ _ => exprHasBand base
  | .decay base _ _ _ => exprHasBand base
  | .memcmp a b _ => exprHasBand a || exprHasBand b
  | .bswap32 a => exprHasBand a
  | .sizeofType _ => false
  | .sizeofExpr a => exprHasBand a
  | .alignofType _ => false
  | .offsetofField _ _ _ => false

/-- A `BYTESWAP32` expansion: the pinned macro's masks and shifts. -/
def isByteswap (e : SExpr) : Bool := exprHasBand e && exprHasShift e

def hasSwapS1Update : SStmt → Bool
  | .seq a b => hasSwapS1Update a || hasSwapS1Update b
  | .ite _ t e => hasSwapS1Update t || hasSwapS1Update e
  | .loop _ body => hasSwapS1Update body
  | .block body => hasSwapS1Update body
  | .assign (.var "s1" .u32) (.arith .add (.var "s1" .u32)
      (.arith .add e (.var "s2" .u32) .u32) .u32) => isByteswap e
  | _ => false

def hasSwapS2Update : SStmt → Bool
  | .seq a b => hasSwapS2Update a || hasSwapS2Update b
  | .ite _ t e => hasSwapS2Update t || hasSwapS2Update e
  | .loop _ body => hasSwapS2Update body
  | .block body => hasSwapS2Update body
  | .assign (.var "s2" .u32) (.arith .add (.var "s2" .u32)
      (.arith .add e (.var "s1" .u32) .u32) .u32) => isByteswap e
  | _ => false

def hasPtrInc2 : SStmt → Bool
  | .seq a b => hasPtrInc2 a || hasPtrInc2 b
  | .ite _ t e => hasPtrInc2 t || hasPtrInc2 e
  | .loop _ body => hasPtrInc2 body
  | .block body => hasPtrInc2 body
  | .assign (.var "aData" (.ptr .u32))
      (.addrOfIndex (.var "aData" (.ptr .u32)) (.num 2 .int) (.ptr .u32)) => true
  | _ => false

def isPtrLt : SExpr → Bool
  | .ptrCmp .lt (.var "aData" (.ptr .u32)) (.var "aEnd" (.ptr .u32)) => true
  | _ => false

def scanLoops (p : SStmt → Bool) : SStmt → Bool
  | .seq a b => scanLoops p a || scanLoops p b
  | .ite _ t e => scanLoops p t || scanLoops p e
  | .loop _ body => p body || scanLoops p body
  | .block body => scanLoops p body
  | _ => false

def scanLoopConds (q : SExpr → Bool) : SStmt → Bool
  | .seq a b => scanLoopConds q a || scanLoopConds q b
  | .ite c t e => q c || scanLoopConds q t || scanLoopConds q e
  | .loop c body => q c || scanLoopConds q body
  | .block body => scanLoopConds q body
  | _ => false

def countS1 : SStmt → Nat
  | .seq a b => countS1 a + countS1 b
  | .ite _ t e => countS1 t + countS1 e
  | .loop _ body => countS1 body
  | .block body => countS1 body
  | .assign (.var "s1" .u32) (.arith .add (.var "s1" .u32)
      (.arith .add (.var "tmp" .u32) (.var "s2" .u32) .u32) .u32) => 1
  | _ => 0

def countS2 : SStmt → Nat
  | .seq a b => countS2 a + countS2 b
  | .ite _ t e => countS2 t + countS2 e
  | .loop _ body => countS2 body
  | .block body => countS2 body
  | .assign (.var "s2" .u32) (.arith .add (.var "s2" .u32)
      (.arith .add (.var "tmp" .u32) (.var "s1" .u32) .u32) .u32) => 1
  | _ => 0

def countPtrInc1 : SStmt → Nat
  | .seq a b => countPtrInc1 a + countPtrInc1 b
  | .ite _ t e => countPtrInc1 t + countPtrInc1 e
  | .loop _ body => countPtrInc1 body
  | .block body => countPtrInc1 body
  | .assign (.var "aData" (.ptr .u32))
      (.addrOfIndex (.var "aData" (.ptr .u32)) (.num 1 .int) (.ptr .u32)) => 1
  | _ => 0

def hasSwapLoop (s : SStmt) : Bool :=
  scanLoops (fun body =>
    hasSwapS1Update body && hasSwapS2Update body && hasPtrInc2 body) s

def hasUnrolled64 (s : SStmt) : Bool :=
  scanLoops (fun body =>
    countS1 body == 8 && countS2 body == 8 && countPtrInc1 body == 16) s

def hasNativePair (s : SStmt) : Bool :=
  scanLoops (fun body => decide (body = walPairBody)) s

def hasPointerLtTest (s : SStmt) : Bool := scanLoopConds isPtrLt s

def hasS1FromIn : SStmt → Bool
  | .seq a b => hasS1FromIn a || hasS1FromIn b
  | .assign (.var "s1" .u32)
      (.index (.var "aIn" (.ptr .u32)) (.num 0 .int) .u32) => true
  | _ => false

def hasS2FromIn : SStmt → Bool
  | .seq a b => hasS2FromIn a || hasS2FromIn b
  | .assign (.var "s2" .u32)
      (.index (.var "aIn" (.ptr .u32)) (.num 1 .int) .u32) => true
  | _ => false

def hasZeroS2 : SStmt → Bool
  | .seq a b => hasZeroS2 a || hasZeroS2 b
  | .assign (.var "s2" .u32) (.num 0 .int) => true
  | _ => false

def hasS1FromS2 : SStmt → Bool
  | .seq a b => hasS1FromS2 a || hasS1FromS2 b
  | .assign (.var "s1" .u32) (.var "s2" .u32) => true
  | _ => false

/-- The seed branch: `aIn` present with both words read, and the zero seed in
the branch taken when it is null. -/
def isSeedIte : SStmt → Bool
  | .seq a b => isSeedIte a || isSeedIte b
  | .ite c t e =>
      decide (c = .var "aIn" (.ptr .u32)) &&
        hasS1FromIn t && hasS2FromIn t && hasZeroS2 e && hasS1FromS2 e
  | _ => false

def hasSeedShape (s : SStmt) : Bool := isSeedIte s

def hasOut0 : SStmt → Bool
  | .seq a b => hasOut0 a || hasOut0 b
  | .ite _ t e => hasOut0 t || hasOut0 e
  | .loop _ body => hasOut0 body
  | .block body => hasOut0 body
  | .assign (.index (.var "aOut" (.ptr .u32)) (.num 0 .int) .u32) (.var "s1" .u32) => true
  | _ => false

def hasOut1 : SStmt → Bool
  | .seq a b => hasOut1 a || hasOut1 b
  | .ite _ t e => hasOut1 t || hasOut1 e
  | .loop _ body => hasOut1 body
  | .block body => hasOut1 body
  | .assign (.index (.var "aOut" (.ptr .u32)) (.num 1 .int) .u32) (.var "s2" .u32) => true
  | _ => false

/-- Both output words are stored, each at its own index. -/
def hasOutputShape (s : SStmt) : Bool := hasOut0 s && hasOut1 s

/-- A shift-only accumulator update with no mask term, for the negative
control. -/
def walShiftOnlyUpdate : SStmt :=
  .assign (.var "s1" .u32)
    (.arith .add (.var "s1" .u32)
      (.arith .add (.shift .shl (.var "aData" (.ptr .u32)) (.num 1 .int) .u32)
        (.var "s2" .u32) .u32) .u32)

/-- The first accumulator seed operand of the swapped loop. -/
def swapSeedOperand : SStmt → Option String
  | .seq a b => match swapSeedOperand a with | some x => some x | none => swapSeedOperand b
  | .ite _ t e => match swapSeedOperand t with | some x => some x | none => swapSeedOperand e
  | .loop _ body => swapSeedOperand body
  | .block body => swapSeedOperand body
  | .assign (.var "s1" .u32) (.arith .add (.var "s1" .u32)
      (.arith .add e (.var o .u32) .u32) .u32) => if exprHasShift e then some o else none
  | _ => none

/-! ## Structural equality of emitted programs -/

/-- Structural equality of two source expressions. -/
private def walExprEqb : SExpr → SExpr → Bool
  | .num n t, .num m u => (n == m) && (t == u)
  | .hexNum n t, .hexNum m u => (n == m) && (t == u)
  | .var x t, .var y u => (x == y) && (t == u)
  | .index a i t, .index a' i' t' => walExprEqb a a' && walExprEqb i i' && (t == t')
  | .un o a t, .un o' a' t' => (o == o') && walExprEqb a a' && (t == t')
  | .arith o a b t, .arith o' a' b' t' =>
      (o == o') && walExprEqb a a' && walExprEqb b b' && (t == t')
  | .cmp o a b, .cmp o' a' b' => (o == o') && walExprEqb a a' && walExprEqb b b'
  | .ptrCmp o a b, .ptrCmp o' a' b' => (o == o') && walExprEqb a a' && walExprEqb b b'
  | .land a b, .land a' b' => walExprEqb a a' && walExprEqb b b'
  | .lor a b, .lor a' b' => walExprEqb a a' && walExprEqb b b'
  | .cond c a b t, .cond c' a' b' t' =>
      walExprEqb c c' && walExprEqb a a' && walExprEqb b b' && (t == t')
  | .shift o a b t, .shift o' a' b' t' =>
      (o == o') && walExprEqb a a' && walExprEqb b b' && (t == t')
  | .cast a t, .cast a' t' => walExprEqb a a' && (t == t')
  | .addrOfIndex a i t, .addrOfIndex a' i' t' =>
      walExprEqb a a' && walExprEqb i i' && (t == t')
  | .fieldLoad base fname off t, .fieldLoad base' fname' off' t' =>
      walExprEqb base base' && (fname == fname') && (off == off') && (t == t')
  | .addrOfField base fname off t, .addrOfField base' fname' off' t' =>
      walExprEqb base base' && (fname == fname') && (off == off') && (t == t')
  | .decay base fname off t, .decay base' fname' off' t' =>
      walExprEqb base base' && (fname == fname') && (off == off') && (t == t')
  | .memcmp a b n, .memcmp a' b' n' =>
      walExprEqb a a' && walExprEqb b b' && (n == n')
  | .bswap32 a, .bswap32 a' => walExprEqb a a'
  | .sizeofType t, .sizeofType t' => (t == t')
  | .sizeofExpr a, .sizeofExpr a' => walExprEqb a a'
  | .alignofType t, .alignofType t' => (t == t')
  | .offsetofField b f o, .offsetofField b' f' o' =>
      (b == b') && (f == f') && (o == o')
  | .undef t, .undef t' => (t == t')
  | _, _ => false

/-- Structural equality of two source lvalues. -/
private def walLValueEqb : SLValue → SLValue → Bool
  | .var x t, .var y u => (x == y) && (t == u)
  | .index a i t, .index a' i' t' => walExprEqb a a' && walExprEqb i i' && (t == t')
  | _, _ => false

/-- Structural equality of two source statements. -/
private def walStmtEqb : SStmt → SStmt → Bool
  | .skip, .skip => true
  | .seq a b, .seq a' b' => walStmtEqb a a' && walStmtEqb b b'
  | .decl x t e, .decl x' t' e' => (x == x') && (t == t') && walExprEqb e e'
  | .declCell x t, .declCell x' t' => (x == x') && (t == t')
  | .declArray x t n init, .declArray x' t' n' init' =>
      (x == x') && (t == t') && (n == n') &&
        (match init, init' with
         | none, none => true
         | some xs, some ys =>
             (xs.length == ys.length) &&
               (xs.zipWith (fun a b => walExprEqb a b) ys).all (fun b => b)
         | _, _ => false)
  | .block body, .block body' => walStmtEqb body body'
  | .assign lv e, .assign lv' e' => walLValueEqb lv lv' && walExprEqb e e'
  | .ite c t e, .ite c' t' e' =>
      walExprEqb c c' && walStmtEqb t t' && walStmtEqb e e'
  | .loop c body, .loop c' body' => walExprEqb c c' && walStmtEqb body body'
  | .ret e, .ret e' =>
      (match e, e' with
       | none, none => true
       | some a, some b => walExprEqb a b
       | _, _ => false)
  | .call f args dest, .call f' args' dest' =>
      (f == f') &&
        (args.length == args'.length) &&
        (args.zipWith (fun a b => walExprEqb a b) args').all (fun b => b) &&
        (match dest, dest' with
         | none, none => true
         | some (x, t), some (x', t') => (x == x') && (t == t')
         | _, _ => false)
  | .externCall name args dest, .externCall name' args' dest' =>
      (name == name') &&
        (args.length == args'.length) &&
        (args.zipWith (fun a b => walExprEqb a b) args').all (fun b => b) &&
        (match dest, dest' with
         | none, none => true
         | some (x, t), some (x', t') => (x == x') && (t == t')
         | _, _ => false)
  | _, _ => false

/-- Structural equality of two source functions. -/
private def walFuncEqb (a b : SFunc) : Bool :=
  (a.name == b.name) && (a.ret == b.ret) &&
    (a.params.length == b.params.length) &&
    (a.params.zipWith (fun p q => (p.1 == q.1) && (p.2 == q.2)) b.params).all
      (fun b => b) &&
    walStmtEqb a.body b.body

/-- Structural equality of two emitted programs: the mutation control's
comparison, written out so it does not rest on a derived instance. -/
def walProgramEqb (p q : Program) : Bool :=
  (p.funcs.length == q.funcs.length) &&
    (p.funcs.zipWith (fun a b => walFuncEqb a b) q.funcs).all (fun b => b)

/-! ## Typechecking, census and mutation sensitivity -/

/-- The emitted checksum body satisfies the source typing judgment. -/
theorem walChecksum_typed_check : checkProgram walChecksumProg = true := by decide

/-- The emitted term carries the swapped loop, the 64-byte unrolled loop, the
ordinary native pair, the pointer comparison, both seed shapes and both output
stores. -/
theorem walChecksum_census :
    hasSwapLoop walChecksumBody = true ∧
      hasUnrolled64 walChecksumBody = true ∧
      hasNativePair walChecksumBody = true ∧
      hasPointerLtTest walChecksumBody = true ∧
      hasSeedShape walChecksumBody = true ∧
      hasOutputShape walChecksumBody = true := by
  decide

/-- Changing the swapped accumulator's seed operand changes the emitted term. -/
theorem walChecksum_mutation_sensitive :
    walProgramEqb walChecksumProg walChecksumMutantProg = false ∧
      swapSeedOperand walChecksumBody = some "s2" ∧
      swapSeedOperand walChecksumMutantBody = some "s1" := by
  decide

/-- The census scans discriminate: a term with none of the shapes is rejected,
and a shift-only accumulator update without the mask terms is not a swapped
update. -/
theorem walChecksum_census_negative :
    hasSwapLoop .skip = false ∧ hasUnrolled64 .skip = false ∧
      hasNativePair .skip = false ∧ hasSwapS1Update walShiftOnlyUpdate = false := by
  decide

/-! ## The native pair run -/

def walPairBytes : List UInt8 := [0, 1, 2, 3, 4, 5, 6, 7]

def walPairMem : Mem :=
  { blocks := fun b =>
      if b = 1 then
        some { size := 8, data := fun j => MemVal.byte (walPairBytes.getD j 0),
               writable := fun _ => true }
      else none,
    next := 2 }

def walPairEnv : Env :=
  Env.update (Env.update (Env.update (fun _ => none) "s1" (.int 0)) "s2" (.int 0))
    "aData" (.ptr 1 0)

def walK : SCont := .seq .skip .stop

/-- The pair at the emitted program's start: the reader-lowered body under the
pinned checksum program. -/
noncomputable def walPairInit : SState :=
  { env := walPairEnv, mem := walPairMem, prog := walChecksumProg,
    retTy := .void, stmt := walPairBody, k := .seq .skip .stop }

/-- After the first load and cursor increment. -/
noncomputable def walPairMid : SState :=
  { env := Env.update (Env.update walPairEnv "tmp" (.int 0x03020100)) "aData" (.ptr 1 4),
    mem := walPairMem, prog := walChecksumProg, retTy := .void,
    stmt := .seq walPairS3 (.seq walPairS4 (.seq walPairS5 (.seq walPairS6 .skip))),
    k := .seq .skip .stop }

/-- After the second load and both accumulator updates. -/
noncomputable def walPairEnd : SState :=
  { env := Env.update (Env.update (Env.update (Env.update walPairEnv
        "tmp" (.int 0x07060504)) "s1" (.int 0x03020100)) "aData" (.ptr 1 8))
        "s2" (.int 0x0A080604),
    mem := walPairMem, prog := walChecksumProg, retTy := .void,
    stmt := .skip, k := .seq .skip .stop }

def walPairRest5 : SStmt := .seq walPairS6 .skip
def walPairRest4 : SStmt := .seq walPairS5 walPairRest5
def walPairRest3 : SStmt := .seq walPairS4 walPairRest4
def walPairRest2 : SStmt := .seq walPairS3 walPairRest3
def walPairRest1 : SStmt := .seq walPairS2 walPairRest2

def walPairEnv1 : Env := Env.update walPairEnv "tmp" (.int 0x03020100)
def walPairEnv2 : Env := Env.update walPairEnv1 "aData" (.ptr 1 4)
def walPairEnv3 : Env := Env.update walPairEnv2 "s1" (.int 0x03020100)
def walPairEnv4 : Env := Env.update walPairEnv3 "tmp" (.int 0x07060504)
def walPairEnv5 : Env := Env.update walPairEnv4 "aData" (.ptr 1 8)
def walPairEnv6 : Env := Env.update walPairEnv5 "s2" (.int 0x0A080604)

/-- The state at the end of the pair, spelled as its update chain, is the run's
last state; the environment update orders differ only in re-binding keys. -/
private theorem walPairEnd_eq :
    walPairEnd = ⟨walPairEnv6, walPairMem, walChecksumProg, .void, .skip, walK⟩ := by
  simp only [walPairEnd]
  rw [SState.mk.injEq]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  funext y
  by_cases h1 : y = "tmp" <;> by_cases h2 : y = "s1" <;> by_cases h3 : y = "s2" <;>
    by_cases h4 : y = "aData" <;>
    simp_all [walPairEnv6, walPairEnv5, walPairEnv4, walPairEnv3, walPairEnv2,
      walPairEnv1, walPairEnv, Env.update]

theorem walPair_load0 : walPairMem.load .u32 1 0 = .ok (.int 0x03020100) := by
  rfl

theorem walPair_load1 : walPairMem.load .u32 1 4 = .ok (.int 0x07060504) := by
  rfl

theorem walPair_prefix :
    walPairMem.load .u32 1 0 = .ok (.int 0x03020100) ∧
      SRunN walPairInit 4 (.step walPairMid) ∧
      walPairMid.env "tmp" = some (.int 0x03020100) ∧
      walPairMid.env "aData" = some (.ptr 1 4) ∧
      walPairMid.mem = walPairMem := by
  refine ⟨walPair_load0, ?_, rfl, rfl, rfl⟩
  have h1 : SStep walPairInit
      (.step ⟨walPairEnv, walPairMem, walChecksumProg, .void, walPairS1,
        .seq walPairRest1 walK⟩) := SStep.seqStep
  have h2 : SStep ⟨walPairEnv, walPairMem, walChecksumProg, .void, walPairS1,
        .seq walPairRest1 walK⟩
      (.step ⟨walPairEnv1, walPairMem, walChecksumProg, .void, walPairRest1, walK⟩) :=
    SStep.assignLocal (v := .int 0x03020100) (v' := .int 0x03020100)
      (by rfl) (by rfl) SResume.seq
  have h3 : SStep ⟨walPairEnv1, walPairMem, walChecksumProg, .void, walPairRest1, walK⟩
      (.step ⟨walPairEnv1, walPairMem, walChecksumProg, .void, walPairS2,
        .seq walPairRest2 walK⟩) := SStep.seqStep
  have h4 : SStep ⟨walPairEnv1, walPairMem, walChecksumProg, .void, walPairS2,
        .seq walPairRest2 walK⟩
      (.step ⟨walPairEnv2, walPairMem, walChecksumProg, .void, walPairRest2, walK⟩) :=
    SStep.assignLocal (v := .ptr 1 4) (v' := .ptr 1 4)
      (by rfl) (by rfl) SResume.seq
  exact SRunN.step h1 (SRunN.step h2 (SRunN.step h3 (SRunN.step h4
    (SRunN.zero ⟨walPairEnv2, walPairMem, walChecksumProg, .void, walPairRest2, walK⟩))))

theorem walPair_final :
    walPairMem.load .u32 1 4 = .ok (.int 0x07060504) ∧
      SRunN walPairInit 12 (.step walPairEnd) ∧
      walPairEnd.stmt = .skip ∧
      walPairEnd.k = .seq .skip .stop ∧
      walPairEnd.env "tmp" = some (.int 0x07060504) ∧
      walPairEnd.env "s1" = some (.int 0x03020100) ∧
      walPairEnd.env "s2" = some (.int 0x0A080604) ∧
      walPairEnd.env "aData" = some (.ptr 1 8) ∧
      walPairEnd.mem = walPairMem := by
  refine ⟨walPair_load1, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [walPairEnd_eq]
  have h1 : SStep walPairInit
      (.step ⟨walPairEnv, walPairMem, walChecksumProg, .void, walPairS1,
        .seq walPairRest1 walK⟩) := SStep.seqStep
  have h2 : SStep ⟨walPairEnv, walPairMem, walChecksumProg, .void, walPairS1,
        .seq walPairRest1 walK⟩
      (.step ⟨walPairEnv1, walPairMem, walChecksumProg, .void, walPairRest1, walK⟩) :=
    SStep.assignLocal (v := .int 0x03020100) (v' := .int 0x03020100)
      (by rfl) (by rfl) SResume.seq
  have h3 : SStep ⟨walPairEnv1, walPairMem, walChecksumProg, .void, walPairRest1, walK⟩
      (.step ⟨walPairEnv1, walPairMem, walChecksumProg, .void, walPairS2,
        .seq walPairRest2 walK⟩) := SStep.seqStep
  have h4 : SStep ⟨walPairEnv1, walPairMem, walChecksumProg, .void, walPairS2,
        .seq walPairRest2 walK⟩
      (.step ⟨walPairEnv2, walPairMem, walChecksumProg, .void, walPairRest2, walK⟩) :=
    SStep.assignLocal (v := .ptr 1 4) (v' := .ptr 1 4)
      (by rfl) (by rfl) SResume.seq
  have h5 : SStep ⟨walPairEnv2, walPairMem, walChecksumProg, .void, walPairRest2, walK⟩
      (.step ⟨walPairEnv2, walPairMem, walChecksumProg, .void, walPairS3,
        .seq walPairRest3 walK⟩) := SStep.seqStep
  have h6 : SStep ⟨walPairEnv2, walPairMem, walChecksumProg, .void, walPairS3,
        .seq walPairRest3 walK⟩
      (.step ⟨walPairEnv3, walPairMem, walChecksumProg, .void, walPairRest3, walK⟩) :=
    SStep.assignLocal (v := .int 0x03020100) (v' := .int 0x03020100)
      (by rfl) (by rfl) SResume.seq
  have h7 : SStep ⟨walPairEnv3, walPairMem, walChecksumProg, .void, walPairRest3, walK⟩
      (.step ⟨walPairEnv3, walPairMem, walChecksumProg, .void, walPairS4,
        .seq walPairRest4 walK⟩) := SStep.seqStep
  have h8 : SStep ⟨walPairEnv3, walPairMem, walChecksumProg, .void, walPairS4,
        .seq walPairRest4 walK⟩
      (.step ⟨walPairEnv4, walPairMem, walChecksumProg, .void, walPairRest4, walK⟩) :=
    SStep.assignLocal (v := .int 0x07060504) (v' := .int 0x07060504)
      (by rfl) (by rfl) SResume.seq
  have h9 : SStep ⟨walPairEnv4, walPairMem, walChecksumProg, .void, walPairRest4, walK⟩
      (.step ⟨walPairEnv4, walPairMem, walChecksumProg, .void, walPairS5,
        .seq walPairRest5 walK⟩) := SStep.seqStep
  have h10 : SStep ⟨walPairEnv4, walPairMem, walChecksumProg, .void, walPairS5,
        .seq walPairRest5 walK⟩
      (.step ⟨walPairEnv5, walPairMem, walChecksumProg, .void, walPairRest5, walK⟩) :=
    SStep.assignLocal (v := .ptr 1 8) (v' := .ptr 1 8)
      (by rfl) (by rfl) SResume.seq
  have h11 : SStep ⟨walPairEnv5, walPairMem, walChecksumProg, .void, walPairRest5, walK⟩
      (.step ⟨walPairEnv5, walPairMem, walChecksumProg, .void, walPairS6,
        .seq .skip walK⟩) := SStep.seqStep
  have h12 : SStep ⟨walPairEnv5, walPairMem, walChecksumProg, .void, walPairS6,
        .seq .skip walK⟩
      (.step ⟨walPairEnv6, walPairMem, walChecksumProg, .void, .skip, walK⟩) :=
    SStep.assignLocal (v := .int 0x0A080604) (v' := .int 0x0A080604)
      (by rfl) (by rfl) SResume.seq
  exact SRunN.step h1 (SRunN.step h2 (SRunN.step h3 (SRunN.step h4
    (SRunN.step h5 (SRunN.step h6 (SRunN.step h7 (SRunN.step h8
    (SRunN.step h9 (SRunN.step h10 (SRunN.step h11 (SRunN.step h12
    (SRunN.zero ⟨walPairEnv6, walPairMem, walChecksumProg, .void, .skip, walK⟩))))))))))))

/-! ## Shared facts used by the checksum program -/

theorem walShared_literal_types :
    STy.hexNumTy 0x000000FF = some .int ∧
      STy.hexNumTy 0x0000FF00 = some .int ∧
      STy.hexNumTy 0x00FF0000 = some .int ∧
      STy.hexNumTy 0xFF000000 = some .u32 ∧
      STy.hexNumTy 0xFFFFFFFF = some .u32 ∧
      STy.hexNumTy 0x100000000 = some .long ∧
      STy.numTy 0xFF000000 = some .long ∧
      STy.promote .u32 = .u32 ∧
      STy.usualArith .u32 .int = some .u32 ∧
      STy.usualArith .u32 .long = some .long ∧
      STy.usualArith .u8 .u32 = some .u32 := by
  decide

def walCmpMem : Mem := (Mem.alloc (Mem.alloc Mem.empty 8).1 8).1

def walCmpEnvSame : Env := fun x =>
  if x = "aData" then some (.ptr 1 0) else if x = "aEnd" then some (.ptr 1 8) else none

def walCmpEnvCross : Env := fun x =>
  if x = "aData" then some (.ptr 1 0) else if x = "aEnd" then some (.ptr 2 0) else none

theorem walPointerOrder_facts :
    Sealean.C.Source.evalExpr walCmpEnvSame walCmpMem
      (.ptrCmp .lt (.var "aData" (.ptr .u32)) (.var "aEnd" (.ptr .u32))) = .ok (.int 1) ∧
      Sealean.C.Source.evalExpr walCmpEnvCross walCmpMem
        (.ptrCmp .lt (.var "aData" (.ptr .u32)) (.var "aEnd" (.ptr .u32))) =
          .error .undefinedValue ∧
      Sealean.C.Source.evalExpr walCmpEnvCross walCmpMem
        (.cmp .eq (.var "aData" (.ptr .u32)) (.var "aEnd" (.ptr .u32))) = .ok (.int 0) := by
  exact ⟨rfl, rfl, rfl⟩

theorem walPtrCmp_typing {Γ : EnvT} {op : SCmpOp} {a b : SExpr}
    (h : ExprTyping Γ (.ptrCmp op a b) .int) :
    a.ty = b.ty ∧ a.ty.isPointer = true := by
  cases h with
  | ptrCmp _ _ heq hp _ => exact ⟨heq, hp⟩

theorem walShift_typing {Γ : EnvT} {op : SShiftOp} {a b : SExpr} {t : STy}
    (h : ExprTyping Γ (.shift op a b t) t) :
    Promote a.ty t ∧ a.ty.isIntegral = true ∧ b.ty.isIntegral = true := by
  cases h with
  | shift _ _ hia hib ht => exact ⟨ht, hia, hib⟩

theorem walLowering_facts :
    (inferStmt .void [] [] (.declUninit "x" .u32)
      = .ok (.decl "x" .u32 (.undef .u32), [("x", .u32)])) ∧
      (inferStmt .void [] [] (.doWhile .skip (.num 1))
        = .ok (.seq .skip (.loop (.num 1 .int) .skip), [])) ∧
      (inferExpr [] (.postIncDeref "p")).isOk = false := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## Axiom census -/

#print axioms walChecksum_typed_check
#print axioms walChecksum_retNone
#print axioms endsWithRetNone_skip
#print axioms walChecksum_census
#print axioms walChecksum_mutation_sensitive
#print axioms walChecksum_census_negative
#print axioms walPair_prefix
#print axioms walPair_final
#print axioms walShared_literal_types
#print axioms walPointerOrder_facts
#print axioms walPtrCmp_typing
#print axioms walShift_typing
#print axioms walLowering_facts

end Sealean.Sqlite.Wal
