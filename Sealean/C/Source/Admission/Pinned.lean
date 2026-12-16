/-
The pinned checked typed program of the newuidmap closure.

`closure.typed.txt` under `tests/newuidmap/bridge/pinned/` is the canonical
text encoding of the eighteen checked units in closure order. This module
defines the canonical encoder and decoder (`encodeUnits`/`decodeUnits`), and the `pinnedProgram` command decodes the embedded artifact at elaboration time into
the literal, reducible `pinnedUnits : List TypedUnit` that the kernel checks.
Strings are decoded as UTF-8 and only the exact canonical encoding is accepted;
unknown tags, malformed lengths, invalid UTF-8 and trailing or noncanonical
bytes are rejected.

Trust boundary. The artifact is generated from recorded Clang 21.1.8 AST and
record-layout dumps of the pinned shadow-utils source commit
`038dee1daf6f100f1c5f290d70c0f2aff79c6b37`, preprocessed by gcc 15.3.0. The
pinned profile records the `config.h` fingerprint
`c777337edf57a995bc636b034c7d33ae3204749c4aa2fb8cc43bd8dc9103600c`; the
manifest binds that declared fingerprint and exact `profile.tsv` bytes, the
closure table, the shim header and script, all 36 regular AST/layout dumps,
the two separately named shim `nss` dumps, and the artifact bytes by SHA-256.
Regeneration does not independently re-hash a current `config.h` file. The
source checkout used to verify the commit is separate from the AST-embedded
source/build root filters. The `nss` unit uses the recorded single-threaded
`atomic-shim.h` scope.
`ClangImport` remains trusted for printed AST syntax, system-typedef expansion,
the selected `_Generic` arm, and bitfield widths obtained from record-layout
dumps. The LP64 x86_64 profile remains trusted for object widths and system
record layouts. The emitted literal is checked by Lean; the harness checks
upstream and artifact digests. This establishes no source `Program`,
`ExecutorRefines`/`CReturns` correspondence for these units, compiler or
machine-code behavior, binary/ABI/linker correspondence, kernel installation,
live NSS plugin behavior, or live-store behavior.
-/
import Lean
import Sealean.C.Source.Admission.Check
import Sealean.C.Source.Admission.Init
import Sealean.C.Source.Admission.Link
import Sealean.C.Source.Admission.Tentative

namespace Sealean.C.Source.Admission

open Sealean Sealean.C.Obj

/-! ## Canonical encoding -/

private def encStr (s : String) : List String :=
  let bs := s.toUTF8.toList.map UInt8.toNat
  ["s", toString bs.length] ++ bs.map toString

private def encBool (b : Bool) : String := if b then "1" else "0"

private def encList {α : Type} (tag : String) (f : α → List String)
    (xs : List α) : List String :=
  [tag, toString xs.length] ++ xs.flatMap f

private def encOptNat : Option Nat → List String
  | none => ["ON", "0"]
  | some n => ["ON", "1", toString n]

private partial def encCTy : CTy → List String
  | .void => ["void"]
  | .i8 => ["i8"]
  | .u8 => ["u8"]
  | .i16 => ["i16"]
  | .u16 => ["u16"]
  | .i32 => ["i32"]
  | .u32 => ["u32"]
  | .i64 => ["i64"]
  | .u64 => ["u64"]
  | .ptr t => "ptr" :: encCTy t
  | .array t n => "array" :: encCTy t ++ [toString n]
  | .record n s a => ["record"] ++ encStr n ++ [toString s, toString a]
  | .opaque n => ["opaque"] ++ encStr n
  | .enum n b => ["enum"] ++ encStr n ++ encCTy b
  | .func r ps v => ["func"] ++ encCTy r ++ encList "ps" encCTy ps ++ [encBool v]

private def encIdentKind : IdentKind → String
  | .local => "local"
  | .global => "global"
  | .func => "func"
  | .libFunc => "libFunc"
  | .enumConst => "enumConst"

private def encUnOp : TUnOp → String
  | .address => "address"
  | .indirection => "indirection"
  | .plus => "plus"
  | .minus => "minus"
  | .not => "not"
  | .bnot => "bnot"

private def encBOp : TBOp → String
  | .mul => "mul" | .div => "div" | .mod => "mod"
  | .add => "add" | .sub => "sub" | .shl => "shl" | .shr => "shr"
  | .lt => "lt" | .gt => "gt" | .le => "le" | .ge => "ge"
  | .eq => "eq" | .ne => "ne"
  | .band => "band" | .bxor => "bxor" | .bor => "bor"
  | .and => "and" | .or => "or"

private def encAssignOp : TAssignOp → String
  | .assign => "assign" | .add => "add" | .sub => "sub"
  | .mul => "mul" | .div => "div" | .mod => "mod"
  | .shl => "shl" | .shr => "shr"
  | .band => "band" | .bxor => "bxor" | .bor => "bor"

private def encCallKind : CallKind → String
  | .direct => "direct"
  | .indirect => "indirect"

mutual

private partial def encOptExpr : Option TExpr → List String
  | none => ["EN", "0"]
  | some e => ["EN", "1"] ++ encTExpr e

private partial def encOptStmt : Option TStmt → List String
  | none => ["SN", "0"]
  | some s => ["SN", "1"] ++ encTStmt s

private partial def encOptInit : Option TInit → List String
  | none => ["IN", "0"]
  | some i => ["IN", "1"] ++ encTInit i

private partial def encTExpr : TExpr → List String
  | .ident n k t => ["ident"] ++ encStr n ++ [encIdentKind k] ++ encCTy t
  | .intConst v t => ["intConst", toString v] ++ encCTy t
  | .strLit i t => ["strLit", toString i] ++ encCTy t
  | .generic e t => ["generic"] ++ encTExpr e ++ encCTy t
  | .subscript b i t => ["subscript"] ++ encTExpr b ++ encTExpr i ++ encCTy t
  | .call c as k t =>
      ["call"] ++ encTExpr c ++ encList "args" encTExpr as ++
        [encCallKind k] ++ encCTy t
  | .member b r f o bo bw t =>
      ["member"] ++ encTExpr b ++ encStr r ++ encStr f ++ [toString o] ++
        encOptNat bo ++ encOptNat bw ++ encCTy t
  | .memberPtr b r f o bo bw t =>
      ["memberPtr"] ++ encTExpr b ++ encStr r ++ encStr f ++ [toString o] ++
        encOptNat bo ++ encOptNat bw ++ encCTy t
  | .postIncr e t => ["postIncr"] ++ encTExpr e ++ encCTy t
  | .postDecr e t => ["postDecr"] ++ encTExpr e ++ encCTy t
  | .compound t is => ["compound"] ++ encCTy t ++ encList "is" encTInit is
  | .unary op e t => ["unary", encUnOp op] ++ encTExpr e ++ encCTy t
  | .sizeofType t => ["sizeofType"] ++ encCTy t
  | .sizeofExpr e t => ["sizeofExpr"] ++ encTExpr e ++ encCTy t
  | .cast t e => ["cast"] ++ encCTy t ++ encTExpr e
  | .binary op l r t => ["binary", encBOp op] ++ encTExpr l ++ encTExpr r ++ encCTy t
  | .cond c a b t => ["cond"] ++ encTExpr c ++ encTExpr a ++ encTExpr b ++ encCTy t
  | .condGNU c b t => ["condGNU"] ++ encTExpr c ++ encTExpr b ++ encCTy t
  | .assign op l r t => ["assign", encAssignOp op] ++ encTExpr l ++ encTExpr r ++ encCTy t
  | .comma l r t => ["comma"] ++ encTExpr l ++ encTExpr r ++ encCTy t
  | .stmtExpr ss v t =>
      ["stmtExpr"] ++ encList "ss" encTStmt ss ++ encOptExpr v ++ encCTy t

private partial def encTStmt : TStmt → List String
  | .block ss => ["block"] ++ encList "ss" encTStmt ss
  | .decl ds =>
      ["decl"] ++ encList "ds" (fun d =>
        encStr d.1 ++ encCTy d.2.1 ++ encOptInit d.2.2) ds
  | .expr e => ["exprS"] ++ encTExpr e
  | .null => ["nullS"]
  | .ifThen c t e => ["ifThen"] ++ encTExpr c ++ encTStmt t ++ encOptStmt e
  | .switch c b => ["switch"] ++ encTExpr c ++ encTStmt b
  | .while c b => ["while"] ++ encTExpr c ++ encTStmt b
  | .doWhile b c => ["doWhile"] ++ encTStmt b ++ encTExpr c
  | .forLoop i c p b =>
      ["forLoop"] ++ encOptStmt i ++ encOptExpr c ++ encOptExpr p ++ encTStmt b
  | .label n b => ["label"] ++ encStr n ++ encTStmt b
  | .case v b => ["case", toString v] ++ encTStmt b
  | .default b => ["default"] ++ encTStmt b
  | .goto l => ["goto"] ++ encStr l
  | .continue => ["continueS"]
  | .break => ["breakS"]
  | .return e => ["returnS"] ++ encOptExpr e

private partial def encTInit : TInit → List String
  | .expr e => ["initExpr"] ++ encTExpr e
  | .list is => ["initList"] ++ encList "is" encTInit is

end

private def encFunc (f : TFunc) : List String :=
  ["F"] ++ encStr f.name ++ encCTy f.ret ++
    encList "ps" (fun p => encStr p.1 ++ encCTy p.2) f.params ++
    [encBool f.variadic] ++ encTStmt f.body ++ [encBool f.static]

private def encGlobal (g : TGlobal) : List String :=
  ["G"] ++ encStr g.name ++ encCTy g.ty ++ encOptInit g.init ++ [encBool g.static]

private def encDecl : TDecl → List String
  | .func n t => ["DF"] ++ encStr n ++ encCTy t
  | .global n t => ["DG"] ++ encStr n ++ encCTy t

private def encField (f : TRecordField) : List String :=
  ["RF"] ++ encStr f.name ++ [toString f.offset] ++ encCTy f.ty ++
    encOptNat f.bitOffset ++ encOptNat f.bitWidth

private def encRecord (r : TRecord) : List String :=
  ["R"] ++ encStr r.name ++ [toString r.size, toString r.align] ++
    encList "fs" encField r.fields

private def encEnum (e : TEnum) : List String :=
  ["E"] ++ encStr e.tag ++ encCTy e.base ++
    encList "cs" (fun p => encStr p.1 ++ [toString p.2]) e.constants

private def encUnit (u : TypedUnit) : List String :=
  ["U"] ++ encStr u.unit ++
    encList "funcs" encFunc u.funcs ++
    encList "globals" encGlobal u.globals ++
    encList "decls" encDecl u.decls ++
    encList "typedefs" (fun p => encStr p.1 ++ encCTy p.2) u.typedefs ++
    encList "records" encRecord u.records ++
    encList "enums" encEnum u.enums ++
    encList "strings" (fun xs => ["bs", toString xs.length] ++ xs.map toString) u.strings ++
    encList "exprCounts" (fun p => encStr p.1 ++ [toString p.2]) u.exprCounts ++
    encList "stmtCounts" (fun p => encStr p.1 ++ [toString p.2]) u.stmtCounts

/-- Emit the canonical text encoding of a list of typed units. -/
def encodeUnits (units : List TypedUnit) : String :=
  let header := "typed-units-v1\nunits " ++ toString units.length
  if units.isEmpty then header
  else header ++ "\n" ++
    String.intercalate "\n" (units.map (fun u => String.intercalate " " (encUnit u)))

/-! ## Canonical decoding -/

private def tokenize (s : String) : List String :=
  ((s.splitOn "\n").flatMap (fun line => line.splitOn " ")).filter (fun t => t ≠ "")

private abbrev P := StateT (List String) (Except String)

private def pnext : P String := fun toks =>
  match toks with
  | t :: rest => .ok (t, rest)
  | [] => .error "unexpected end of artifact"

private def pfail {α : Type} (msg : String) : P α := fun _ => .error msg

private def pexpect (tag : String) : P _root_.Unit := do
  let t ← pnext
  if t = tag then pure () else pfail s!"expected tag '{tag}', got '{t}'"

private def pnat : P Nat := do
  let t ← pnext
  match t.toNat? with
  | some n => pure n
  | none => pfail s!"expected natural number, got '{t}'"

private def pint : P Int := do
  let t ← pnext
  match t.toInt? with
  | some n => pure n
  | none => pfail s!"expected integer, got '{t}'"

private def pbool : P Bool := do
  let t ← pnext
  match t with
  | "0" => pure false
  | "1" => pure true
  | _ => pfail s!"expected boolean, got '{t}'"

private def pRepeat {α : Type} (item : P α) : Nat → P (List α)
  | 0 => pure []
  | n + 1 => do
      let x ← item
      let xs ← pRepeat item n
      pure (x :: xs)

private def pList {α : Type} (tag : String) (item : P α) : P (List α) := do
  pexpect tag
  let n ← pnat
  pRepeat item n

private def pStr : P String := do
  pexpect "s"
  let n ← pnat
  let bs ← pRepeat pnat n
  if bs.all (fun b => b < 256) then
    let bytes := ByteArray.mk (bs.toArray.map UInt8.ofNat)
    match String.fromUTF8? bytes with
    | some s => pure s
    | none => pfail "string bytes are not valid UTF-8"
  else pfail "string byte outside 0..255"

private def pOptNat : P (Option Nat) := do
  pexpect "ON"
  let b ← pnat
  match b with
  | 0 => pure none
  | 1 => some <$> pnat
  | _ => pfail s!"malformed option tag {b}"

private def pIdentKind : P IdentKind := do
  let t ← pnext
  match t with
  | "local" => pure .local
  | "global" => pure .global
  | "func" => pure .func
  | "libFunc" => pure .libFunc
  | "enumConst" => pure .enumConst
  | _ => pfail s!"unknown identifier kind '{t}'"

private def pUnOp : P TUnOp := do
  let t ← pnext
  match t with
  | "address" => pure .address
  | "indirection" => pure .indirection
  | "plus" => pure .plus
  | "minus" => pure .minus
  | "not" => pure .not
  | "bnot" => pure .bnot
  | _ => pfail s!"unknown unary operator '{t}'"

private def pBOp : P TBOp := do
  let t ← pnext
  match t with
  | "mul" => pure .mul | "div" => pure .div | "mod" => pure .mod
  | "add" => pure .add | "sub" => pure .sub
  | "shl" => pure .shl | "shr" => pure .shr
  | "lt" => pure .lt | "gt" => pure .gt | "le" => pure .le | "ge" => pure .ge
  | "eq" => pure .eq | "ne" => pure .ne
  | "band" => pure .band | "bxor" => pure .bxor | "bor" => pure .bor
  | "and" => pure .and | "or" => pure .or
  | _ => pfail s!"unknown binary operator '{t}'"

private def pAssignOp : P TAssignOp := do
  let t ← pnext
  match t with
  | "assign" => pure .assign | "add" => pure .add | "sub" => pure .sub
  | "mul" => pure .mul | "div" => pure .div | "mod" => pure .mod
  | "shl" => pure .shl | "shr" => pure .shr
  | "band" => pure .band | "bxor" => pure .bxor | "bor" => pure .bor
  | _ => pfail s!"unknown assignment operator '{t}'"

private def pCallKind : P CallKind := do
  let t ← pnext
  match t with
  | "direct" => pure .direct
  | "indirect" => pure .indirect
  | _ => pfail s!"unknown call kind '{t}'"

mutual

private partial def pCTy : P CTy := do
  let t ← pnext
  match t with
  | "void" => pure .void
  | "i8" => pure .i8 | "u8" => pure .u8
  | "i16" => pure .i16 | "u16" => pure .u16
  | "i32" => pure .i32 | "u32" => pure .u32
  | "i64" => pure .i64 | "u64" => pure .u64
  | "ptr" => do let x ← pCTy; pure (.ptr x)
  | "array" => do
      let x ← pCTy
      let n ← pnat
      pure (.array x n)
  | "record" => do
      let n ← pStr
      let s ← pnat
      let a ← pnat
      pure (.record n s a)
  | "opaque" => do let n ← pStr; pure (.opaque n)
  | "enum" => do let n ← pStr; let b ← pCTy; pure (.enum n b)
  | "func" => do
      let r ← pCTy
      let ps ← pList "ps" pCTy
      let v ← pbool
      pure (.func r ps v)
  | _ => pfail s!"unknown type tag '{t}'"

private partial def pOptExpr : P (Option TExpr) := do
  pexpect "EN"
  let b ← pnat
  match b with
  | 0 => pure none
  | 1 => some <$> pTExpr
  | _ => pfail s!"malformed expression option tag {b}"

private partial def pOptStmt : P (Option TStmt) := do
  pexpect "SN"
  let b ← pnat
  match b with
  | 0 => pure none
  | 1 => some <$> pTStmt
  | _ => pfail s!"malformed statement option tag {b}"

private partial def pOptInit : P (Option TInit) := do
  pexpect "IN"
  let b ← pnat
  match b with
  | 0 => pure none
  | 1 => some <$> pTInit
  | _ => pfail s!"malformed initialiser option tag {b}"

private partial def pTExpr : P TExpr := do
  let tag ← pnext
  match tag with
  | "ident" => do
      let n ← pStr
      let k ← pIdentKind
      let t ← pCTy
      pure (.ident n k t)
  | "intConst" => do
      let v ← pint
      let t ← pCTy
      pure (.intConst v t)
  | "strLit" => do
      let i ← pnat
      let t ← pCTy
      pure (.strLit i t)
  | "generic" => do
      let e ← pTExpr
      let t ← pCTy
      pure (.generic e t)
  | "subscript" => do
      let b ← pTExpr
      let i ← pTExpr
      let t ← pCTy
      pure (.subscript b i t)
  | "call" => do
      let c ← pTExpr
      let args ← pList "args" pTExpr
      let k ← pCallKind
      let t ← pCTy
      pure (.call c args k t)
  | "member" => do
      let b ← pTExpr
      let r ← pStr
      let f ← pStr
      let o ← pnat
      let bo ← pOptNat
      let bw ← pOptNat
      let t ← pCTy
      pure (.member b r f o bo bw t)
  | "memberPtr" => do
      let b ← pTExpr
      let r ← pStr
      let f ← pStr
      let o ← pnat
      let bo ← pOptNat
      let bw ← pOptNat
      let t ← pCTy
      pure (.memberPtr b r f o bo bw t)
  | "postIncr" => do
      let e ← pTExpr
      let t ← pCTy
      pure (.postIncr e t)
  | "postDecr" => do
      let e ← pTExpr
      let t ← pCTy
      pure (.postDecr e t)
  | "compound" => do
      let t ← pCTy
      let is ← pList "is" pTInit
      pure (.compound t is)
  | "unary" => do
      let op ← pUnOp
      let e ← pTExpr
      let t ← pCTy
      pure (.unary op e t)
  | "sizeofType" => do
      let t ← pCTy
      pure (.sizeofType t)
  | "sizeofExpr" => do
      let e ← pTExpr
      let t ← pCTy
      pure (.sizeofExpr e t)
  | "cast" => do
      let t ← pCTy
      let e ← pTExpr
      pure (.cast t e)
  | "binary" => do
      let op ← pBOp
      let l ← pTExpr
      let r ← pTExpr
      let t ← pCTy
      pure (.binary op l r t)
  | "cond" => do
      let c ← pTExpr
      let a ← pTExpr
      let b ← pTExpr
      let t ← pCTy
      pure (.cond c a b t)
  | "condGNU" => do
      let c ← pTExpr
      let b ← pTExpr
      let t ← pCTy
      pure (.condGNU c b t)
  | "assign" => do
      let op ← pAssignOp
      let l ← pTExpr
      let r ← pTExpr
      let t ← pCTy
      pure (.assign op l r t)
  | "comma" => do
      let l ← pTExpr
      let r ← pTExpr
      let t ← pCTy
      pure (.comma l r t)
  | "stmtExpr" => do
      let ss ← pList "ss" pTStmt
      let v ← pOptExpr
      let t ← pCTy
      pure (.stmtExpr ss v t)
  | _ => pfail s!"unknown expression tag '{tag}'"

private partial def pTStmt : P TStmt := do
  let tag ← pnext
  match tag with
  | "block" => do
      let ss ← pList "ss" pTStmt
      pure (.block ss)
  | "decl" => do
      let ds ← pList "ds" (do
        let n ← pStr
        let t ← pCTy
        let i ← pOptInit
        pure (n, t, i))
      pure (.decl ds)
  | "exprS" => do
      let e ← pTExpr
      pure (.expr e)
  | "nullS" => pure .null
  | "ifThen" => do
      let c ← pTExpr
      let t ← pTStmt
      let e ← pOptStmt
      pure (.ifThen c t e)
  | "switch" => do
      let c ← pTExpr
      let b ← pTStmt
      pure (.switch c b)
  | "while" => do
      let c ← pTExpr
      let b ← pTStmt
      pure (.while c b)
  | "doWhile" => do
      let b ← pTStmt
      let c ← pTExpr
      pure (.doWhile b c)
  | "forLoop" => do
      let i ← pOptStmt
      let c ← pOptExpr
      let p ← pOptExpr
      let b ← pTStmt
      pure (.forLoop i c p b)
  | "label" => do
      let n ← pStr
      let b ← pTStmt
      pure (.label n b)
  | "case" => do
      let v ← pint
      let b ← pTStmt
      pure (.case v b)
  | "default" => do
      let b ← pTStmt
      pure (.default b)
  | "goto" => do
      let l ← pStr
      pure (.goto l)
  | "continueS" => pure .continue
  | "breakS" => pure .break
  | "returnS" => do
      let e ← pOptExpr
      pure (.return e)
  | _ => pfail s!"unknown statement tag '{tag}'"

private partial def pTInit : P TInit := do
  let tag ← pnext
  match tag with
  | "initExpr" => do
      let e ← pTExpr
      pure (.expr e)
  | "initList" => do
      let is ← pList "is" pTInit
      pure (.list is)
  | _ => pfail s!"unknown initialiser tag '{tag}'"

end

private def pFunc : P TFunc := do
  pexpect "F"
  let name ← pStr
  let ret ← pCTy
  let params ← pList "ps" (do
    let n ← pStr
    let t ← pCTy
    pure (n, t))
  let variadic ← pbool
  let body ← pTStmt
  let static ← pbool
  pure { name, ret, params, variadic, body, static }

private def pGlobal : P TGlobal := do
  pexpect "G"
  let name ← pStr
  let ty ← pCTy
  let init ← pOptInit
  let static ← pbool
  pure { name, ty, init, static }

private def pDecl : P TDecl := do
  let tag ← pnext
  match tag with
  | "DF" => do let n ← pStr; let t ← pCTy; pure (.func n t)
  | "DG" => do let n ← pStr; let t ← pCTy; pure (.global n t)
  | _ => pfail s!"unknown declaration tag '{tag}'"

private def pField : P TRecordField := do
  pexpect "RF"
  let name ← pStr
  let offset ← pnat
  let ty ← pCTy
  let bitOffset ← pOptNat
  let bitWidth ← pOptNat
  pure { name, offset, ty, bitOffset, bitWidth }

private def pRecord : P TRecord := do
  pexpect "R"
  let name ← pStr
  let size ← pnat
  let align ← pnat
  let fields ← pList "fs" pField
  pure { name, size, align, fields }

private def pEnum : P TEnum := do
  pexpect "E"
  let tag ← pStr
  let base ← pCTy
  let constants ← pList "cs" (do
    let n ← pStr
    let v ← pint
    pure (n, v))
  pure { tag, base, constants }

private def pUnit : P TypedUnit := do
  pexpect "U"
  let unit ← pStr
  let funcs ← pList "funcs" pFunc
  let globals ← pList "globals" pGlobal
  let decls ← pList "decls" pDecl
  let typedefs ← pList "typedefs" (do
    let n ← pStr
    let t ← pCTy
    pure (n, t))
  let records ← pList "records" pRecord
  let enums ← pList "enums" pEnum
  let strings ← pList "strings" (do
    pexpect "bs"
    let n ← pnat
    pRepeat pnat n)
  let exprCounts ← pList "exprCounts" (do
    let n ← pStr
    let v ← pnat
    pure (n, v))
  let stmtCounts ← pList "stmtCounts" (do
    let n ← pStr
    let v ← pnat
    pure (n, v))
  pure { unit, funcs, globals, decls, typedefs, records, enums, strings,
         exprCounts, stmtCounts }

/-- Decode the canonical text encoding, rejecting an unknown tag, a wrong
arity, a count mismatch or trailing bytes. -/
def decodeUnits (text : String) : Except String (List TypedUnit) :=
  let toks := tokenize text
  match toks with
  | [] => .error "empty typed-units artifact"
  | header :: rest =>
      if header ≠ "typed-units-v1" then
        .error s!"bad artifact header '{header}'"
      else
        let p : P (List TypedUnit) := do
          pexpect "units"
          let n ← pnat
          let us ← pRepeat pUnit n
          pure us
        match (p.run rest) with
        | .error e => .error e
        | .ok (us, leftover) =>
            match leftover with
            | _ :: _ => .error s!"trailing bytes after {us.length} units"
            | [] =>
                if encodeUnits us = text then .ok us
                else .error "non-canonical typed-units encoding"

/-! ## Emitting the literal term -/

private def emitList (elem : Lean.Expr) : List Lean.Expr → Lean.Expr
  | [] => Lean.mkApp (Lean.mkConst ``List.nil [0]) elem
  | x :: xs => Lean.mkApp3 (Lean.mkConst ``List.cons [0]) elem x (emitList elem xs)

private def emitBool (b : Bool) : Lean.Expr :=
  if b then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false

private def emitInt (i : Int) : Lean.Expr :=
  if i ≥ 0 then Lean.mkApp (Lean.mkConst ``Int.ofNat) (Lean.mkNatLit i.toNat)
  else Lean.mkApp (Lean.mkConst ``Int.negSucc) (Lean.mkNatLit (i.natAbs - 1))

private def prodTy (a b : Lean.Expr) : Lean.Expr :=
  Lean.mkApp2 (Lean.mkConst ``Prod [0, 0]) a b

private def prodMk (a b : Lean.Expr) (x y : Lean.Expr) : Lean.Expr :=
  Lean.mkApp4 (Lean.mkConst ``Prod.mk [0, 0]) a b x y

private def optTy (a : Lean.Expr) : Lean.Expr :=
  Lean.mkApp (Lean.mkConst ``Option [0]) a

private def optNone (a : Lean.Expr) : Lean.Expr :=
  Lean.mkApp (Lean.mkConst ``Option.none [0]) a

private def optSome (a : Lean.Expr) (x : Lean.Expr) : Lean.Expr :=
  Lean.mkApp2 (Lean.mkConst ``Option.some [0]) a x

private def emitOptNat : Option Nat → Lean.Expr
  | none => optNone (Lean.mkConst ``Nat)
  | some n => optSome (Lean.mkConst ``Nat) (Lean.mkNatLit n)

private def emitIdentKind : IdentKind → Lean.Expr
  | .local => Lean.mkConst ``IdentKind.local
  | .global => Lean.mkConst ``IdentKind.global
  | .func => Lean.mkConst ``IdentKind.func
  | .libFunc => Lean.mkConst ``IdentKind.libFunc
  | .enumConst => Lean.mkConst ``IdentKind.enumConst

private def emitUnOp : TUnOp → Lean.Expr
  | .address => Lean.mkConst ``TUnOp.address
  | .indirection => Lean.mkConst ``TUnOp.indirection
  | .plus => Lean.mkConst ``TUnOp.plus
  | .minus => Lean.mkConst ``TUnOp.minus
  | .not => Lean.mkConst ``TUnOp.not
  | .bnot => Lean.mkConst ``TUnOp.bnot

private def emitBOp : TBOp → Lean.Expr
  | .mul => Lean.mkConst ``TBOp.mul
  | .div => Lean.mkConst ``TBOp.div
  | .mod => Lean.mkConst ``TBOp.mod
  | .add => Lean.mkConst ``TBOp.add
  | .sub => Lean.mkConst ``TBOp.sub
  | .shl => Lean.mkConst ``TBOp.shl
  | .shr => Lean.mkConst ``TBOp.shr
  | .lt => Lean.mkConst ``TBOp.lt
  | .gt => Lean.mkConst ``TBOp.gt
  | .le => Lean.mkConst ``TBOp.le
  | .ge => Lean.mkConst ``TBOp.ge
  | .eq => Lean.mkConst ``TBOp.eq
  | .ne => Lean.mkConst ``TBOp.ne
  | .band => Lean.mkConst ``TBOp.band
  | .bxor => Lean.mkConst ``TBOp.bxor
  | .bor => Lean.mkConst ``TBOp.bor
  | .and => Lean.mkConst ``TBOp.and
  | .or => Lean.mkConst ``TBOp.or

private def emitAssignOp : TAssignOp → Lean.Expr
  | .assign => Lean.mkConst ``TAssignOp.assign
  | .add => Lean.mkConst ``TAssignOp.add
  | .sub => Lean.mkConst ``TAssignOp.sub
  | .mul => Lean.mkConst ``TAssignOp.mul
  | .div => Lean.mkConst ``TAssignOp.div
  | .mod => Lean.mkConst ``TAssignOp.mod
  | .shl => Lean.mkConst ``TAssignOp.shl
  | .shr => Lean.mkConst ``TAssignOp.shr
  | .band => Lean.mkConst ``TAssignOp.band
  | .bxor => Lean.mkConst ``TAssignOp.bxor
  | .bor => Lean.mkConst ``TAssignOp.bor

private def emitCallKind : CallKind → Lean.Expr
  | .direct => Lean.mkConst ``CallKind.direct
  | .indirect => Lean.mkConst ``CallKind.indirect

private def emitCTy : CTy → Lean.Expr
  | .void => Lean.mkConst ``CTy.void
  | .i8 => Lean.mkConst ``CTy.i8
  | .u8 => Lean.mkConst ``CTy.u8
  | .i16 => Lean.mkConst ``CTy.i16
  | .u16 => Lean.mkConst ``CTy.u16
  | .i32 => Lean.mkConst ``CTy.i32
  | .u32 => Lean.mkConst ``CTy.u32
  | .i64 => Lean.mkConst ``CTy.i64
  | .u64 => Lean.mkConst ``CTy.u64
  | .ptr t => Lean.mkApp (Lean.mkConst ``CTy.ptr) (emitCTy t)
  | .array t n => Lean.mkApp2 (Lean.mkConst ``CTy.array) (emitCTy t) (Lean.mkNatLit n)
  | .record n s a =>
      Lean.mkApp3 (Lean.mkConst ``CTy.record) (Lean.mkStrLit n) (Lean.mkNatLit s)
        (Lean.mkNatLit a)
  | .opaque n => Lean.mkApp (Lean.mkConst ``CTy.opaque) (Lean.mkStrLit n)
  | .enum n b => Lean.mkApp2 (Lean.mkConst ``CTy.enum) (Lean.mkStrLit n) (emitCTy b)
  | .func r ps v =>
      Lean.mkApp3 (Lean.mkConst ``CTy.func) (emitCTy r)
        (emitList (Lean.mkConst ``CTy) (ps.map emitCTy)) (emitBool v)

mutual

private partial def emitOptExpr (a : Lean.Expr) : Option TExpr → Lean.Expr
  | none => optNone a
  | some e => optSome a (emitTExpr e)

private partial def emitOptStmt (a : Lean.Expr) : Option TStmt → Lean.Expr
  | none => optNone a
  | some s => optSome a (emitTStmt s)

private partial def emitOptInit (a : Lean.Expr) : Option TInit → Lean.Expr
  | none => optNone a
  | some i => optSome a (emitTInit i)

private partial def emitTExpr : TExpr → Lean.Expr
  | .ident n k t =>
      Lean.mkApp3 (Lean.mkConst ``TExpr.ident) (Lean.mkStrLit n)
        (emitIdentKind k) (emitCTy t)
  | .intConst v t =>
      Lean.mkApp2 (Lean.mkConst ``TExpr.intConst) (emitInt v) (emitCTy t)
  | .strLit i t =>
      Lean.mkApp2 (Lean.mkConst ``TExpr.strLit) (Lean.mkNatLit i) (emitCTy t)
  | .generic e t =>
      Lean.mkApp2 (Lean.mkConst ``TExpr.generic) (emitTExpr e) (emitCTy t)
  | .subscript b i t =>
      Lean.mkApp3 (Lean.mkConst ``TExpr.subscript) (emitTExpr b) (emitTExpr i)
        (emitCTy t)
  | .call c as k t =>
      Lean.mkApp4 (Lean.mkConst ``TExpr.call) (emitTExpr c)
        (emitList (Lean.mkConst ``TExpr) (as.map emitTExpr))
        (emitCallKind k) (emitCTy t)
  | .member b r f o bo bw t =>
      Lean.mkAppN (Lean.mkConst ``TExpr.member)
        #[emitTExpr b, Lean.mkStrLit r, Lean.mkStrLit f, Lean.mkNatLit o,
          emitOptNat bo, emitOptNat bw, emitCTy t]
  | .memberPtr b r f o bo bw t =>
      Lean.mkAppN (Lean.mkConst ``TExpr.memberPtr)
        #[emitTExpr b, Lean.mkStrLit r, Lean.mkStrLit f, Lean.mkNatLit o,
          emitOptNat bo, emitOptNat bw, emitCTy t]
  | .postIncr e t =>
      Lean.mkApp2 (Lean.mkConst ``TExpr.postIncr) (emitTExpr e) (emitCTy t)
  | .postDecr e t =>
      Lean.mkApp2 (Lean.mkConst ``TExpr.postDecr) (emitTExpr e) (emitCTy t)
  | .compound t is =>
      Lean.mkApp2 (Lean.mkConst ``TExpr.compound) (emitCTy t)
        (emitList (Lean.mkConst ``TInit) (is.map emitTInit))
  | .unary op e t =>
      Lean.mkApp3 (Lean.mkConst ``TExpr.unary) (emitUnOp op) (emitTExpr e)
        (emitCTy t)
  | .sizeofType t =>
      Lean.mkApp (Lean.mkConst ``TExpr.sizeofType) (emitCTy t)
  | .sizeofExpr e t =>
      Lean.mkApp2 (Lean.mkConst ``TExpr.sizeofExpr) (emitTExpr e) (emitCTy t)
  | .cast t e =>
      Lean.mkApp2 (Lean.mkConst ``TExpr.cast) (emitCTy t) (emitTExpr e)
  | .binary op l r t =>
      Lean.mkApp4 (Lean.mkConst ``TExpr.binary) (emitBOp op) (emitTExpr l)
        (emitTExpr r) (emitCTy t)
  | .cond c a b t =>
      Lean.mkApp4 (Lean.mkConst ``TExpr.cond) (emitTExpr c) (emitTExpr a)
        (emitTExpr b) (emitCTy t)
  | .condGNU c b t =>
      Lean.mkApp3 (Lean.mkConst ``TExpr.condGNU) (emitTExpr c) (emitTExpr b)
        (emitCTy t)
  | .assign op l r t =>
      Lean.mkApp4 (Lean.mkConst ``TExpr.assign) (emitAssignOp op) (emitTExpr l)
        (emitTExpr r) (emitCTy t)
  | .comma l r t =>
      Lean.mkApp3 (Lean.mkConst ``TExpr.comma) (emitTExpr l) (emitTExpr r)
        (emitCTy t)
  | .stmtExpr ss v t =>
      Lean.mkApp3 (Lean.mkConst ``TExpr.stmtExpr)
        (emitList (Lean.mkConst ``TStmt) (ss.map emitTStmt))
        (emitOptExpr (Lean.mkConst ``TExpr) v) (emitCTy t)

private partial def emitTStmt : TStmt → Lean.Expr
  | .block ss =>
      Lean.mkApp (Lean.mkConst ``TStmt.block)
        (emitList (Lean.mkConst ``TStmt) (ss.map emitTStmt))
  | .decl ds =>
      let optInit := optTy (Lean.mkConst ``TInit)
      let inner := prodTy (Lean.mkConst ``CTy) optInit
      let elem := prodTy (Lean.mkConst ``String) inner
      Lean.mkApp (Lean.mkConst ``TStmt.decl)
        (emitList elem (ds.map fun d =>
          prodMk (Lean.mkConst ``String) inner (Lean.mkStrLit d.1)
            (prodMk (Lean.mkConst ``CTy) optInit (emitCTy d.2.1)
              (emitOptInit (Lean.mkConst ``TInit) d.2.2))))
  | .expr e =>
      Lean.mkApp (Lean.mkConst ``TStmt.expr) (emitTExpr e)
  | .null => Lean.mkConst ``TStmt.null
  | .ifThen c t e =>
      Lean.mkApp3 (Lean.mkConst ``TStmt.ifThen) (emitTExpr c) (emitTStmt t)
        (emitOptStmt (Lean.mkConst ``TStmt) e)
  | .switch c b =>
      Lean.mkApp2 (Lean.mkConst ``TStmt.switch) (emitTExpr c) (emitTStmt b)
  | .while c b =>
      Lean.mkApp2 (Lean.mkConst ``TStmt.while) (emitTExpr c) (emitTStmt b)
  | .doWhile b c =>
      Lean.mkApp2 (Lean.mkConst ``TStmt.doWhile) (emitTStmt b) (emitTExpr c)
  | .forLoop i c p b =>
      Lean.mkApp4 (Lean.mkConst ``TStmt.forLoop)
        (emitOptStmt (Lean.mkConst ``TStmt) i)
        (emitOptExpr (Lean.mkConst ``TExpr) c)
        (emitOptExpr (Lean.mkConst ``TExpr) p)
        (emitTStmt b)
  | .label n b =>
      Lean.mkApp2 (Lean.mkConst ``TStmt.label) (Lean.mkStrLit n) (emitTStmt b)
  | .case v b =>
      Lean.mkApp2 (Lean.mkConst ``TStmt.case) (emitInt v) (emitTStmt b)
  | .default b =>
      Lean.mkApp (Lean.mkConst ``TStmt.default) (emitTStmt b)
  | .goto l =>
      Lean.mkApp (Lean.mkConst ``TStmt.goto) (Lean.mkStrLit l)
  | .continue => Lean.mkConst ``TStmt.continue
  | .break => Lean.mkConst ``TStmt.break
  | .return e =>
      Lean.mkApp (Lean.mkConst ``TStmt.return)
        (emitOptExpr (Lean.mkConst ``TExpr) e)

private partial def emitTInit : TInit → Lean.Expr
  | .expr e =>
      Lean.mkApp (Lean.mkConst ``TInit.expr) (emitTExpr e)
  | .list is =>
      Lean.mkApp (Lean.mkConst ``TInit.list)
        (emitList (Lean.mkConst ``TInit) (is.map emitTInit))

end

private def emitFunc (f : TFunc) : Lean.Expr :=
  let psTy := prodTy (Lean.mkConst ``String) (Lean.mkConst ``CTy)
  Lean.mkAppN (Lean.mkConst ``TFunc.mk)
    #[Lean.mkStrLit f.name, emitCTy f.ret,
      emitList psTy (f.params.map fun p =>
        prodMk (Lean.mkConst ``String) (Lean.mkConst ``CTy)
          (Lean.mkStrLit p.1) (emitCTy p.2)),
      emitBool f.variadic, emitTStmt f.body, emitBool f.static]

private def emitGlobal (g : TGlobal) : Lean.Expr :=
  Lean.mkAppN (Lean.mkConst ``TGlobal.mk)
    #[Lean.mkStrLit g.name, emitCTy g.ty,
      emitOptInit (Lean.mkConst ``TInit) g.init, emitBool g.static]

private def emitDecl : TDecl → Lean.Expr
  | .func n t =>
      Lean.mkApp2 (Lean.mkConst ``TDecl.func) (Lean.mkStrLit n) (emitCTy t)
  | .global n t =>
      Lean.mkApp2 (Lean.mkConst ``TDecl.global) (Lean.mkStrLit n) (emitCTy t)

private def emitField (f : TRecordField) : Lean.Expr :=
  Lean.mkAppN (Lean.mkConst ``TRecordField.mk)
    #[Lean.mkStrLit f.name, Lean.mkNatLit f.offset, emitCTy f.ty,
      emitOptNat f.bitOffset, emitOptNat f.bitWidth]

private def emitRecord (r : TRecord) : Lean.Expr :=
  Lean.mkAppN (Lean.mkConst ``TRecord.mk)
    #[Lean.mkStrLit r.name, Lean.mkNatLit r.size, Lean.mkNatLit r.align,
      emitList (Lean.mkConst ``TRecordField) (r.fields.map emitField)]

private def emitEnum (e : TEnum) : Lean.Expr :=
  let pairTy := prodTy (Lean.mkConst ``String) (Lean.mkConst ``Int)
  Lean.mkAppN (Lean.mkConst ``TEnum.mk)
    #[Lean.mkStrLit e.tag, emitCTy e.base,
      emitList pairTy (e.constants.map fun p =>
        prodMk (Lean.mkConst ``String) (Lean.mkConst ``Int)
          (Lean.mkStrLit p.1) (emitInt p.2))]

private def emitUnit (u : TypedUnit) : Lean.Expr :=
  let strCTy := prodTy (Lean.mkConst ``String) (Lean.mkConst ``CTy)
  let strNat := prodTy (Lean.mkConst ``String) (Lean.mkConst ``Nat)
  let listNat := Lean.mkApp (Lean.mkConst ``List [0]) (Lean.mkConst ``Nat)
  Lean.mkAppN (Lean.mkConst ``TypedUnit.mk)
    #[Lean.mkStrLit u.unit,
      emitList (Lean.mkConst ``TFunc) (u.funcs.map emitFunc),
      emitList (Lean.mkConst ``TGlobal) (u.globals.map emitGlobal),
      emitList (Lean.mkConst ``TDecl) (u.decls.map emitDecl),
      emitList strCTy (u.typedefs.map fun p =>
        prodMk (Lean.mkConst ``String) (Lean.mkConst ``CTy)
          (Lean.mkStrLit p.1) (emitCTy p.2)),
      emitList (Lean.mkConst ``TRecord) (u.records.map emitRecord),
      emitList (Lean.mkConst ``TEnum) (u.enums.map emitEnum),
      emitList listNat (u.strings.map fun xs =>
        emitList (Lean.mkConst ``Nat) (xs.map Lean.mkNatLit)),
      emitList strNat (u.exprCounts.map fun p =>
        prodMk (Lean.mkConst ``String) (Lean.mkConst ``Nat)
          (Lean.mkStrLit p.1) (Lean.mkNatLit p.2)),
      emitList strNat (u.stmtCounts.map fun p =>
        prodMk (Lean.mkConst ``String) (Lean.mkConst ``Nat)
          (Lean.mkStrLit p.1) (Lean.mkNatLit p.2))]

/-- Emit a `List TypedUnit` term. -/
def emitUnitsExpr (units : List TypedUnit) : Lean.Expr :=
  emitList (Lean.mkConst ``TypedUnit) (units.map emitUnit)

/-! ## The elaboration command and the pinned program -/

open Lean Meta Elab Command in
/-- Decode the canonical artifact at elaboration time and add `pinnedUnits` as
a literal, safe, reducible `List TypedUnit` definition. -/
elab "pinnedProgram " "(" src:term ")" : command => do
  let text ← liftTermElabM do
    let e ← Term.elabTerm src none
    let e ← instantiateMVars e
    let e ← withTransparency .all <| whnf e
    match e with
    | .lit (.strVal s) => pure s
    | _ => throwError "pinnedProgram: argument does not reduce to a string literal"
  match decodeUnits text with
  | .error e => throwError "pinnedProgram: {e}"
  | .ok units =>
      let ns ← getCurrNamespace
      let name := ns.str "pinnedUnits"
      liftCoreM do
        addDecl (.defnDecl
          { name, levelParams := [],
            type := Lean.mkApp (Lean.mkConst ``List [0]) (Lean.mkConst ``TypedUnit),
            value := emitUnitsExpr units, hints := .abbrev, safety := .safe })
        setReducibleAttribute name
        enableRealizationsForConst name

/-- The exact artifact bytes embedded for elaboration and checked by the harness. -/
def pinnedArtifactText : String :=
  include_str "../../../../tests/newuidmap/bridge/pinned/closure.typed.txt"

pinnedProgram (pinnedArtifactText)

/-- Executable implementation of `pinnedUnits`: decode the embedded canonical
artifact, so compiled checks do not have to compile the literal term. -/
private def runtimePinnedUnits : List TypedUnit :=
  match decodeUnits pinnedArtifactText with
  | .ok units => units
  | .error _ => []

attribute [implemented_by runtimePinnedUnits] pinnedUnits

/-- The upstream source commit the artifact was generated from. -/
def pinnedSourceCommit : String := "038dee1daf6f100f1c5f290d70c0f2aff79c6b37"

/-- The configured `config.h` digest recorded in the profile table. -/
def pinnedConfigDigest : String := "c777337edf57a995bc636b034c7d33ae3204749c4aa2fb8cc43bd8dc9103600c"

/-- The committed artifact digest recorded in `pin.tsv`. -/
def pinnedArtifactDigest : String := "bece737753fa5233eb2dc0bac13bb11012bf4f34b726f12e2a38061ba8ffa48c"

/-- The committed closure table digest recorded in `pin.tsv`. -/
def pinnedClosureDigest : String := "a6ed29252e6f7781af3a3fa1a66ca2ba5e6b1894a2a0f12483b6846696e3485d"

/-- The pinned unit with the given name. -/
noncomputable def pinnedUnit (name : String) : Option TypedUnit :=
  pinnedUnits.find? (fun u => u.unit = name)

/-- The linked context of the pinned units. -/
noncomputable def pinnedCtx : ExecCtx := ExecCtx.ofUnits pinnedUnits

/-- A record member's byte offset in the pinned tables: the first unit record
with the tag, then a pinned project or system record table. -/
def recordFieldOffset? (ctx : ExecCtx) (tag field : String) : Option Nat :=
  match ctx.records.find? (fun p => p.2.name = tag) with
  | some (_, r) => (r.fields.find? (fun f => f.name = field)).map (fun f => f.offset)
  | none => (recordInfoOf? tag).bind (fun r =>
      (r.fields.find? (fun f => f.name = field)).map (fun f => f.offset))

/-- A record member's `(offset, bitOffset, bitWidth)` in the pinned tables. -/
def recordFieldBitWidth? (ctx : ExecCtx) (tag field : String) :
    Option (Nat × Nat × Nat) :=
  match ctx.records.find? (fun p => p.2.name = tag) with
  | some (_, r) => (r.fields.find? (fun f => f.name = field)).map (fun f =>
      (f.offset, f.bitOffset.getD 0, f.bitWidth.getD 0))
  | none => (recordInfoOf? tag).bind (fun r =>
      (r.fields.find? (fun f => f.name = field)).map (fun f =>
        (f.offset, f.bitOffset.getD 0, f.bitWidth.getD 0)))

/-- Whether a unit names a function in the pinned link table. -/
def funcPresent (ctx : ExecCtx) (unit name : String) : Bool :=
  (ctx.funcTable.find? (fun f => f.unit = unit && f.name = name)).isSome

/-! ## Kernel facts about the pinned program -/

set_option maxRecDepth 10000 in
/-- The pinned artifact is the eighteen-unit closure in closure order with the
known definition and global counts. -/
theorem pinned_units_closure :
    pinnedUnits.map (·.unit) = closureUnits ∧ pinnedUnits.length = 18 ∧
      pinnedUnits.map (fun u => (u.unit, u.funcs.length, u.globals.length)) =
        [("newuidmap", 6, 1), ("get_pid", 11, 0), ("getdef", 21, 4),
         ("idmapping", 15, 0), ("fprintf", 2, 0), ("myname", 1, 0),
         ("pwmem", 7, 0), ("shadowlog", 4, 2), ("seprintf", 4, 0),
         ("stprintf", 2, 0), ("subordinateio", 61, 3), ("write_full", 1, 0),
         ("xgetpwnam", 5, 0), ("xgetpwuid", 5, 0), ("commonio", 49, 2),
         ("open", 2, 0), ("nss", 13, 3), ("aprintf", 5, 0)] ∧
      pinnedCtx.funcTable.length = 214 ∧ pinnedCtx.globalDecls.length = 15 := by
  decide

/-- The pinned `nss` unit carries its three tentative file-scope definitions as
globals with no initialisers, and not as declarations. -/
theorem pinned_nss_tentative_globals :
    ∃ u : TypedUnit, pinnedUnit "nss" = some u ∧
      u.globals.map (fun g => (g.name, g.static, g.ty, g.init.isNone)) =
        [("nss_init_started", true, .u8, true),
         ("nss_init_completed", true, .u8, true),
         ("subid_nss", true, .ptr (.record "subid_nss_ops" 40 8), true)] ∧
      (∀ n ∈ ["nss_init_started", "nss_init_completed", "subid_nss"],
        ∀ d ∈ u.decls, match d with | .global x _ => x ≠ n | _ => True) := by
  let u := pinnedUnits.get ⟨16, by decide⟩
  have hu : pinnedUnit "nss" = some u := by
    rfl
  refine ⟨u, hu, ?_, ?_⟩
  · rfl
  · have hno :
        (u.decls.filterMap fun d =>
          match d with
          | .global name _ => some name
          | _ => none) = [] := by
      rfl
    intro n _hn d hd
    cases d with
    | func _ _ => trivial
    | global x ty =>
      intro _hxn
      have hx : x ∈ (u.decls.filterMap fun d =>
          match d with
          | .global name _ => some name
          | _ => none) := by
        rw [List.mem_filterMap]
        exact ⟨TDecl.global x ty, hd, rfl⟩
      rw [hno] at hx
      simp at hx

/-- Allocating the pinned `nss` unit zero-initialises its two flag bytes and
stores the `subid_nss` pointer as null fragments. -/
theorem pinned_nss_globals_zero
    (u : TypedUnit) (hu : pinnedUnit "nss" = some u) (st st' : WState)
    (pairs : List (GlobalDecl × Global))
    (h : allocateGlobals (ExecCtx.ofUnits [u]) st (ExecCtx.ofUnits [u]).globalDecls =
      .ok (st', pairs)) :
    ∃ (gf gc gp : Global), pairs.map Prod.snd = [gf, gc, gp] ∧
      gf.name = "nss_init_started" ∧ gc.name = "nss_init_completed" ∧
      gp.name = "subid_nss" ∧
      Sealean.Extern.memBytesEq st'.obj.mem gf.block gf.off [0] ∧
      Sealean.Extern.memBytesEq st'.obj.mem gc.block gc.off [0] ∧
      Sealean.Extern.memPtrAt st'.obj.mem gp.block gp.off .null := by
  let u0 := pinnedUnits.get ⟨16, by decide⟩
  have hu0 : pinnedUnit "nss" = some u0 := by rfl
  have huval : u = u0 := by
    exact Option.some.inj (hu.symm.trans hu0)
  have hdecls :
      (ExecCtx.ofUnits [u0]).globalDecls = tentativeNssDecls := by
    rfl
  have halloc := h
  rw [huval] at halloc
  rw [hdecls] at halloc
  obtain ⟨gf, gc, gp, hmap, hgf, hgc, hgp, _hgfTy, _hgcTy, _hgpTy,
    hoffF, hoffC, hoffP, hbytesF, hbytesC, hptr⟩ :=
      allocateGlobals_tentative_nss (ExecCtx.ofUnits [u0]) st st' pairs halloc
  refine ⟨gf, gc, gp, hmap, hgf, hgc, hgp, ?_, ?_, ?_⟩
  · simpa [hoffF] using hbytesF
  · simpa [hoffC] using hbytesC
  · simpa [hoffP] using hptr

set_option maxRecDepth 10000 in
/-- The records and functions the witness state and trace read have the pinned
offsets and are present in the pinned link table. -/
theorem pinned_witness_layout :
    recordFieldOffset? pinnedCtx "map_range" "upper" = some 0 ∧
      recordFieldOffset? pinnedCtx "map_range" "lower" = some 8 ∧
      recordFieldOffset? pinnedCtx "map_range" "count" = some 16 ∧
      recordFieldOffset? pinnedCtx "passwd" "pw_name" = some 0 ∧
      recordFieldOffset? pinnedCtx "passwd" "pw_uid" = some 16 ∧
      recordFieldOffset? pinnedCtx "commonio_db" "head" = some 1056 ∧
      recordFieldOffset? pinnedCtx "commonio_db" "cursor" = some 1072 ∧
      recordFieldOffset? pinnedCtx "commonio_db" "isopen" = some 1080 ∧
      recordFieldBitWidth? pinnedCtx "commonio_db" "isopen" = some (1080, 1, 1) ∧
      recordFieldOffset? pinnedCtx "commonio_entry" "eptr" = some 8 ∧
      recordFieldOffset? pinnedCtx "commonio_entry" "next" = some 24 ∧
      recordFieldOffset? pinnedCtx "subordinate_range" "owner" = some 0 ∧
      recordFieldOffset? pinnedCtx "subordinate_range" "start" = some 8 ∧
      recordFieldOffset? pinnedCtx "subordinate_range" "count" = some 16 ∧
      funcPresent pinnedCtx "newuidmap" "verify_range" ∧
      funcPresent pinnedCtx "newuidmap" "verify_ranges" ∧
      funcPresent pinnedCtx "idmapping" "get_map_ranges" ∧
      funcPresent pinnedCtx "idmapping" "write_mapping" ∧
      funcPresent pinnedCtx "subordinateio" "have_sub_uids" ∧
      funcPresent pinnedCtx "subordinateio" "have_range" ∧
      funcPresent pinnedCtx "subordinateio" "find_range" ∧
      funcPresent pinnedCtx "nss" "nss_init" ∧
      funcPresent pinnedCtx "nss" "get_subid_nss_handle" ∧
      funcPresent pinnedCtx "write_full" "write_full" ∧
      funcPresent pinnedCtx "open" "samedev_openat" := by
  decide

end Sealean.C.Source.Admission
