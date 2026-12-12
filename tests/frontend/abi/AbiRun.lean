/-
  Driver for the object model's concrete layout and memory facts.

  usage: AbiRun.lean [--layouts | --laws | --controls | --docs | --help]

  `--layouts` prints the model's packed rows as
  `record<TAB>field<TAB>offset<TAB>bit<TAB>width`, with `bit = bitOffset` for a
  bitfield and `bit = offset * 8`, empty width, for an ordinary field; the
  runner diffs the rows against the projection of the frozen
  `c/newuidmap/admission/layouts.tsv`.
  `--laws` runs the concrete witnesses: the nine pins, the LP64 scalar stores
  and loads (including the signed `.i8` 255 -> -1 load), the byte view, the
  width-1 bitfield read/write and frame, enum and function-pointer round trips,
  designated initializers, compound literals, the varargs cursor, the `ofSTy`
  size/alignment bridge, the union size rule, and the `typeof` typing rule.
  `--controls` mutates one datum per row and requires the same checker to
  refuse it: a moved offset, a changed width or bit, a shortened size, a
  misaligned store, a byte-crossing bitfield, an unknown designated member, a
  union bitfield, an exhausted cursor, a non-fresh compound literal, an
  effective-type change outside the written range, a zero-alignment field, and
  the two `typeof` refusals.
  `--docs` requires the page's literal assumption and exclusion phrases, with a
  control that deleting one phrase makes the same check report it.

  Rows are `PASS <row>` or `FAIL <row>: <detail>`; a run ends with
  `N passed, M failed`. Exit status: 0 when every selected row passed, 1 on a
  row failure, 2 on a usage or setup error.
-/
import Sealean.C.Source.Abi
import Sealean.C.Source.Typeof

open Sealean
open Sealean.C
open Sealean.C.Obj
open Sealean.C.Source

namespace AbiRun

/-! ## Command line -/

private inductive Mode where
  | layouts
  | laws
  | controls
  | docs

private inductive Request where
  | help
  | run (modes : List Mode)

private def usage : String :=
  "usage: AbiRun.lean [--layouts | --laws | --controls | --docs | --help]"

private def parseArgs : List String → Except String Request
  | [] => .ok (.run [.layouts, .laws, .controls, .docs])
  | ["--layouts"] => .ok (.run [.layouts])
  | ["--laws"] => .ok (.run [.laws])
  | ["--controls"] => .ok (.run [.controls])
  | ["--docs"] => .ok (.run [.docs])
  | ["--help"] => .ok .help
  | _ => .error usage

/-! ## Row bookkeeping -/

private structure Tally where
  passed : Nat := 0
  failed : Nat := 0

private def passRow (t : Tally) (row : String) : IO Tally := do
  IO.println s!"PASS {row}"
  pure { t with passed := t.passed + 1 }

private def failRow (t : Tally) (row detail : String) : IO Tally := do
  IO.eprintln s!"FAIL {row}: {detail}"
  pure { t with failed := t.failed + 1 }

private def pureRow (t : Tally) (row : String) (r : Except String Unit) :
    IO Tally :=
  match r with
  | .ok () => passRow t row
  | .error detail => failRow t row detail

private def expect (_row detail : String) (b : Bool) : Except String Unit :=
  if b then .ok () else .error detail

private def readFileOr (path : String) : IO (Except String String) := do
  try
    pure (.ok (← IO.FS.readFile path))
  catch e =>
    pure (.error s!"cannot read {path}: {e}")

/-! ## Small decidable helpers -/

private def errIs {α : Type} (r : Except Fault α) (f : Fault) : Bool :=
  match r with
  | .error g => decide (g = f)
  | .ok _ => false

private def okValEq (r : Except Fault Val) (v : Val) : Bool :=
  match r with
  | .ok w => w == v
  | .error _ => false

private def okListEq (r : Except Fault (List MemVal)) (xs : List MemVal) : Bool :=
  match r with
  | .ok w => w == xs
  | .error _ => false

private def okNatEq (r : Except Fault Nat) (n : Nat) : Bool :=
  match r with
  | .ok w => w == n
  | .error _ => false

private def sameNat (a b : Except Fault Nat) : Bool :=
  match a, b with
  | .ok x, .ok y => x == y
  | .error f, .error g => decide (f = g)
  | _, _ => false

private def okTyEq (r : Except String STy) (t : STy) : Bool :=
  match r with
  | .ok w => w == t
  | .error _ => false

private def isErrTy {α : Type} (r : Except String α) : Bool :=
  match r with
  | .error _ => true
  | .ok _ => false

/-! ## Fixtures -/

private def noEff : Block → Offset → Option OTy := fun _ _ => none

private def freshMem (size : Nat) : ObjMem × Ref :=
  let p := Mem.empty.alloc size
  ({ mem := p.1, eff := noEff }, { block := p.2, off := 0 })

private def emptyObj : ObjMem := { mem := Mem.empty, eff := noEff }

/-- A heap whose next identity is already live, for the compound-literal
freshness control. -/
private def liveAtNext : ObjMem :=
  { mem :=
      { blocks := fun b => if b = 1 then some (Alloc.fresh 8) else none
        next := 1 }
    eff := noEff }

private def pinOf? (name : String) : Option Pin :=
  layoutPins.find? (fun p => p.record.name == name)

private def packOf (name : String) : Option (Nat × Nat × List FieldLayout) :=
  match recordDefOf? name with
  | some d => packRecord d
  | none => none

private def setFieldOffset (fls : List FieldLayout) (name : String) (off : Nat) :
    List FieldLayout :=
  fls.map fun fl => if fl.name == name then { fl with offset := off } else fl

private def setFieldBitOffset (fls : List FieldLayout) (name : String) (bit : Nat) :
    List FieldLayout :=
  fls.map fun fl =>
    if fl.name == name then { fl with bitOffset := some bit } else fl

private def setFieldWidth (fls : List FieldLayout) (name : String) (w : Nat) :
    List FieldLayout :=
  fls.map fun fl => if fl.name == name then { fl with bitWidth := some w } else fl

/-- The effective-type frame of `storeScalar m r t`: the written range in
`r.block` carries `t`, and every other effective-type entry is unchanged. -/
private def effFrameOk (m m' : ObjMem) (r : Ref) (t : OTy) : Bool :=
  ((List.range 16).all fun o =>
    decide (r.off ≤ o ∧ o < r.off + Obj.sizeOf t) || m'.eff r.block o == m.eff r.block o) &&
  ((List.range 4).all fun b =>
    b == r.block || m'.eff b 0 == m.eff b 0)

/-! ## Layouts -/

private def layoutRows : List String :=
  layoutPins.flatMap fun p =>
    p.fields.map fun fl =>
      let bit := match fl.bitOffset with
        | some b => b
        | none => fl.offset * 8
      let width := match fl.bitWidth with
        | some w => toString w
        | none => ""
      s!"{p.record.name}\t{fl.name}\t{fl.offset}\t{bit}\t{width}"

/-! ## Positive witnesses -/

private def lawPackPins : Bool :=
  layoutPins.all fun p => packRecord p.record == some (p.size, p.align, p.fields)

private def lawPackSizes : Bool :=
  match packOf "commonio_entry", packOf "commonio_db" with
  | some (s1, a1, _), some (s2, a2, _) =>
      s1 == 40 && a1 == 8 && s2 == 1088 && a2 == 8
  | _, _ => false

private def lawPackRefusals : Bool :=
  let wide : Obj.Field := { name := "a", ty := .u32, bitWidth := some 33 }
  let split : List Obj.Field :=
    [ { name := "a", ty := .u32, bitWidth := some 20 }
    , { name := "b", ty := .u32, bitWidth := some 20 } ]
  let zero : Obj.Field := { name := "r", ty := .record "r" 4 0, bitWidth := none }
  (packStruct [wide]).isNone && (packStruct split).isNone &&
    (packStruct [zero]).isNone && (packUnion [zero]).isNone

private def lawU64 : Bool :=
  let (m0, _) := freshMem 16
  match storeScalar m0 ⟨1, 0⟩ .u64 (.int 7) with
  | .ok m1 =>
      okValEq (loadScalar m1 ⟨1, 0⟩ .u64) (.int 7) &&
      (List.range 8).all (fun i => m1.eff 1 i == some .u64) &&
      m1.eff 1 8 == none && m1.eff 2 0 == none &&
      m1.mem.cell? 1 8 == m0.mem.cell? 1 8 &&
      okListEq (byteView m1 ⟨1, 0⟩ 8)
        [.byte 7, .byte 0, .byte 0, .byte 0, .byte 0, .byte 0, .byte 0, .byte 0]
  | .error _ => false

private def lawSigned : Bool :=
  let (m0, _) := freshMem 8
  match storeScalar m0 ⟨1, 0⟩ .i8 (.int 255) with
  | .ok m1 =>
      encoded .i8 (.int 255) == .int (-1) &&
      okValEq (loadScalar m1 ⟨1, 0⟩ .i8) (.int (-1)) &&
      encoded .i8 (.int (-1)) == .int (-1) &&
      (match storeScalar m0 ⟨1, 0⟩ .i8 (.int (-1)) with
       | .ok m2 => okValEq (loadScalar m2 ⟨1, 0⟩ .i8) (.int (-1))
       | .error _ => false)
  | .error _ => false

private def lawPointerEnum : Bool :=
  let (m0, _) := freshMem 16
  let ft : OTy := .ptr (.func .void [.ptr .void] false)
  let p : Val := .ptr 2 0
  match storeScalar m0 ⟨1, 0⟩ ft p with
  | .error _ => false
  | .ok m1 =>
      okValEq (loadScalar m1 ⟨1, 0⟩ ft) p &&
      (match storeScalar m0 ⟨1, 8⟩ (.enum "subid_status" .i32) (.int 2) with
       | .ok m2 => okValEq (loadScalar m2 ⟨1, 8⟩ (.enum "subid_status" .i32)) (.int 2)
       | .error _ => false)

private def lawBitfield : Bool :=
  let (m0, _) := freshMem 1088
  bitFits 7 1 && !bitFits 7 2 &&
  (match storeScalar m0 ⟨1, 1080⟩ .u8 (.int 0) with
   | .error _ => false
   | .ok m1 =>
       (match storeBit m1 1 1080 0 1 1 with
        | .error _ => false
        | .ok m2 =>
            okNatEq (loadBit m2 1 1080 0 1) 1 &&
            sameNat (loadBit m2 1 1080 1 1) (loadBit m1 1 1080 1 1) &&
            (match storeBit m2 1 1080 0 1 0 with
             | .ok m3 => okNatEq (loadBit m3 1 1080 0 1) 0
             | .error _ => false)))

private def lawFuncPtrSlots : Bool :=
  match recordDefOf? "commonio_ops", recordDefOf? "subid_nss_ops" with
  | some ops, some nss =>
      match fieldLayout? ops "cio_free", fieldLayout? nss "has_range" with
      | some fl1, some fl2 =>
          let (m0, _) := freshMem 64
          let p : Val := .ptr 5 0
          fl1.offset == 8 && fl2.offset == 0 &&
          (match storeScalar m0 ⟨1, fl1.offset⟩ fl1.ty p with
           | .ok m1 => okValEq (loadScalar m1 ⟨1, fl1.offset⟩ fl1.ty) p
           | .error _ => false) &&
          (match storeScalar m0 ⟨1, fl2.offset⟩ fl2.ty p with
           | .ok m2 => okValEq (loadScalar m2 ⟨1, fl2.offset⟩ fl2.ty) p
           | .error _ => false)
      | _, _ => false
  | _, _ => false

private def designatedEntries : List InitEntry :=
  [ ⟨[.field "owner"], .ptr 3 0⟩
  , ⟨[.field "start"], .int 5⟩
  , ⟨[.field "count"], .int 7⟩ ]

private def lawDesignated : Bool :=
  match recordDefOf? "subordinate_range" with
  | none => false
  | some d =>
      let (m0, _) := freshMem 24
      (match initRecord m0 ⟨1, 0⟩ d designatedEntries with
       | .error _ => false
       | .ok m1 =>
           okValEq (loadScalar m1 ⟨1, 0⟩ (.ptr .i8)) (.ptr 3 0) &&
           okValEq (loadScalar m1 ⟨1, 8⟩ .u64) (.int 5) &&
           okValEq (loadScalar m1 ⟨1, 16⟩ .u64) (.int 7)) &&
      (match initRecord m0 ⟨1, 0⟩ d [] with
       | .error _ => false
       | .ok m2 => okListEq (byteView m2 ⟨1, 0⟩ 24) (List.replicate 24 (.byte 0))) &&
      errIs (initRecord m0 ⟨1, 0⟩ d [⟨[.field "nope"], .int 1⟩]) .invalidCast

private def lawCompoundLit : Bool :=
  match recordDefOf? "subordinate_range" with
  | none => false
  | some d =>
      match compoundLit emptyObj d [] with
      | .error _ => false
      | .ok (m1, r) =>
          r.block == emptyObj.mem.next && r.off == 0 &&
          m1.mem.next == emptyObj.mem.next + 1 &&
          (emptyObj.mem.block? r.block).isNone &&
          (match m1.mem.block? r.block with
           | some blk => blk.size == 24 && blk.canWrite 0 24
           | none => false)

private def lawVaList : Bool :=
  let vl := vaStart [.int 1, .int 2]
  decide (vl.idx < vl.args.length) && vl.args[vl.idx]? == some (.int 1) &&
  (match vaArg vl .i32 with
   | .error _ => false
   | .ok (v1, vl1) =>
       v1 == .int 1 && vl1.idx == 1 && vl1.args == [.int 1, .int 2] &&
       (match vaArg vl1 .i32 with
        | .error _ => false
        | .ok (v2, vl2) =>
            v2 == .int 2 && vl2.idx == 2 &&
            errIs (vaArg vl2 .i32) .undefinedValue))

private def lawOfSTy : Bool :=
  let ts : List STy :=
    [ .void, .u8, .u32, .u64, .int, .long, .ptr .u8, .array .u32 2,
      .struct "map_range" 24 8 ]
  ts.all fun t =>
    Obj.sizeOf (ofSTy t) == STy.sizeOf t && Obj.alignOf (ofSTy t) == STy.alignOf t

private def lawUnion : Bool :=
  let c5 : Obj.Field := { name := "c", ty := .array .i8 5, bitWidth := none }
  let i : Obj.Field := { name := "i", ty := .i32, bitWidth := none }
  (match packUnion [c5, i] with
   | some (s, a, _) => s == 8 && a == 4
   | none => false) &&
  (layoutPins.all fun p => p.fields.all fun fl =>
    fl.offset % Obj.alignOf fl.ty == 0)

private def typeofEnv : EnvT := [("x", .u32)]

private def lawTypeof : Bool :=
  okTyEq (resolveType typeofEnv (.typeof (.var "x"))) .u32 &&
  okTyEq (checkTypeofLocal typeofEnv
    { name := "y", form := .typeof (.var "x"), init := .var "x" }) .u32 &&
  okTyEq (checkTypeofLocal typeofEnv
    ({ name := "y", operand := .var "x", init := .var "x" } : TypeofImport).toLocal) .u32 &&
  Obj.sizeOf (ofSTy .u32) == STy.sizeOf .u32

/-- The operand of `typeof(x)` carries the annotated expression's typing. -/
private theorem typeofOperandTyping :
    ExprTyping typeofEnv (.var "x" .u32) .u32 :=
  checkExpr_sound typeofEnv _ (by decide)

/-- The initializer of the accepted `typeof` local is typed and assignable to
the resolved type. -/
private theorem typeofInitializerTyping :
    ExprTyping typeofEnv (.var "x" .u32) .u32 ∧ Assignable .u32 .u32 :=
  ⟨checkExpr_sound typeofEnv _ (by decide), assignable_sound (by decide)⟩

private def lawRows : List (String × Bool × String) :=
  [ ("pack-pins",
      lawPackPins,
      "a pinned record does not pack to its recorded size, alignment and fields")
  , ("pack-sizes", lawPackSizes, "commonio_entry is not (40,8) or commonio_db is not (1088,8)")
  , ("pack-refusals", lawPackRefusals,
      "a bitfield run beyond its unit or a zero-alignment field was packed")
  , ("store-u64", lawU64, "the .u64 store/load, effective-type range, byte view or frame is wrong")
  , ("store-i8", lawSigned, "the .i8 255 store does not load -1 or the fixpoint is wrong")
  , ("pointer-enum", lawPointerEnum, "the function-pointer or enum round trip is wrong")
  , ("bitfield", lawBitfield, "the width-1 store/load or the bit frame is wrong")
  , ("funcptr-slots", lawFuncPtrSlots, "a function-pointer member slot does not store and load")
  , ("designated", lawDesignated,
      "a designated member does not read back, the zero fill is not zero, or an unknown member was accepted")
  , ("compound-lit", lawCompoundLit, "the compound literal's block, extent or writability is wrong")
  , ("va-list", lawVaList, "the varargs cursor's values, index or exhaustion is wrong")
  , ("ofsty", lawOfSTy, "ofSTy does not preserve a source type's size and alignment")
  , ("union", lawUnion, "the union size/alignment or a field offset alignment is wrong")
  , ("typeof", lawTypeof, "the typeof resolution or check is wrong") ]

/-! ## Negative controls -/

private def ctrlOverlap : Bool :=
  match pinOf? "commonio_db" with
  | none => false
  | some p =>
      let fs := setFieldOffset p.fields "st_uid" 1040
      !nonoverlapCheck fs && packRecord p.record != some (p.size, p.align, fs)

private def ctrlBitWidth : Bool :=
  match pinOf? "commonio_db" with
  | none => false
  | some p =>
      let fs := setFieldWidth p.fields "changed" 2
      packRecord p.record != some (p.size, p.align, fs)

private def ctrlBitOffset : Bool :=
  match pinOf? "commonio_entry" with
  | none => false
  | some p =>
      let fs := setFieldBitOffset p.fields "changed" 1
      packRecord p.record != some (p.size, p.align, fs)

private def ctrlSize : Bool :=
  match pinOf? "commonio_ops" with
  | none => false
  | some p =>
      !(p.fields.all fun f => decide (f.offset + Obj.sizeOf f.ty ≤ 48)) &&
      packRecord p.record != some (48, p.align, p.fields)

private def ctrlAlignment : Bool :=
  match pinOf? "subordinate_range" with
  | none => false
  | some p =>
      let fs := setFieldOffset p.fields "count" 12
      match fs.find? (fun f => f.name == "count") with
      | none => false
      | some fl =>
          fl.offset % Obj.alignOf fl.ty != 0 &&
          packRecord p.record != some (p.size, p.align, fs)

private def ctrlMisalignedStore : Bool :=
  let (m0, _) := freshMem 16
  errIs (storeScalar m0 ⟨1, 1⟩ .u64 (.int 7)) .misaligned

private def ctrlBitCrossing : Bool :=
  let (m0, _) := freshMem 8
  !bitFits 7 2 && errIs (storeBit m0 1 0 7 2 1) .badChunk

private def ctrlUnknownField : Bool :=
  match recordDefOf? "subordinate_range" with
  | none => false
  | some d =>
      let (m0, _) := freshMem 24
      errIs (initRecord m0 ⟨1, 0⟩ d [⟨[.field "nope"], .int 1⟩]) .invalidCast

private def ctrlUnionBitfield : Bool :=
  (packUnion [{ name := "b", ty := .u8, bitWidth := some 1 }]).isNone

private def ctrlVaExhausted : Bool :=
  let vl := vaStart [.int 1, .int 2]
  match vaArg vl .i32 with
  | .ok (_, vl1) =>
      match vaArg vl1 .i32 with
      | .ok (_, vl2) => errIs (vaArg vl2 .i32) .undefinedValue
      | .error _ => false
  | .error _ => false

private def ctrlUnionSize : Bool :=
  let c5 : Obj.Field := { name := "c", ty := .array .i8 5, bitWidth := none }
  let i : Obj.Field := { name := "i", ty := .i32, bitWidth := none }
  5 % 4 != 0 &&
  (match packUnion [c5, i] with
   | some (s, _, _) => s != 5
   | none => false)

private def ctrlCompoundFresh : Bool :=
  match recordDefOf? "subordinate_range" with
  | none => false
  | some d => errIs (compoundLit liveAtNext d []) .invalidPointer

private def ctrlEffFrame : Bool :=
  let (m0, _) := freshMem 16
  match storeScalar m0 ⟨1, 0⟩ .u64 (.int 7) with
  | .error _ => false
  | .ok m1 =>
      let mBad : ObjMem :=
        { m1 with
          eff := fun b o =>
            if b == 1 && o == 8 then some .u8 else m1.eff b o }
      effFrameOk m0 m1 ⟨1, 0⟩ .u64 && !effFrameOk m0 mBad ⟨1, 0⟩ .u64

private def ctrlZeroAlign : Bool :=
  let zero : Obj.Field := { name := "r", ty := .record "r" 4 0, bitWidth := none }
  (packStruct [zero]).isNone && (packUnion [zero]).isNone

private def typeofPtrEnv : EnvT := [("x", .u32), ("p", .ptr .u8)]

private def ctrlTypeofMismatch : Bool :=
  isErrTy (checkTypeofLocal typeofPtrEnv
    { name := "y", form := .named .u32, init := .var "p" })

private def ctrlTypeofUndeclared : Bool :=
  isErrTy (resolveType typeofEnv (.typeof (.var "nope"))) &&
  isErrTy (checkTypeofLocal typeofEnv
    { name := "y", form := .typeof (.var "nope"), init := .var "x" })

private def controlRows : List (String × Bool × String) :=
  [ ("ctrl-overlap", ctrlOverlap,
      "the overlapping st_uid layout passed nonoverlapCheck or its pin")
  , ("ctrl-bitwidth", ctrlBitWidth, "the width-2 changed pin matched the packed layout")
  , ("ctrl-bitoffset", ctrlBitOffset, "the bit-1 changed pin matched the packed layout")
  , ("ctrl-size", ctrlSize, "the size-48 commonio_ops layout passed the extent or pin check")
  , ("ctrl-alignment", ctrlAlignment, "the offset-12 count field passed the alignment or pin check")
  , ("ctrl-misaligned", ctrlMisalignedStore, "the misaligned .u64 store succeeded")
  , ("ctrl-bit-crossing", ctrlBitCrossing, "a width-2 bitfield at bit 7 was accepted")
  , ("ctrl-unknown-field", ctrlUnknownField, "an unknown designated member was accepted")
  , ("ctrl-union-bitfield", ctrlUnionBitfield, "a union bitfield was packed")
  , ("ctrl-va-exhausted", ctrlVaExhausted, "an exhausted va_arg did not fault")
  , ("ctrl-union-size", ctrlUnionSize, "the char[5]+int union packed to 5")
  , ("ctrl-compound-fresh", ctrlCompoundFresh, "a compound literal on a live next block succeeded")
  , ("ctrl-eff-frame", ctrlEffFrame, "an effective type changed outside the written range passed the frame")
  , ("ctrl-zero-align", ctrlZeroAlign, "a zero-alignment field was packed")
  , ("ctrl-typeof-mismatch", ctrlTypeofMismatch, "a mismatched typeof initializer was accepted")
  , ("ctrl-typeof-undeclared", ctrlTypeofUndeclared, "an undeclared typeof operand was accepted") ]

/-! ## Documentation -/

private def docsPath : String := "docs/planning/newuidmap-refinement-abi.md"

private def requiredDocTokens : List String :=
  [ "LP64"
  , "plain char is signed on x86-64 gcc"
  , "a signed load returns the signed interpretation"
  , "pointer fragments are not bytes"
  , "nine records"
  , "subid_type"
  , "subid_status"
  , "no compiler/ABI correspondence"
  , "function-pointer call is not modelled"
  , "va_list is a cursor"
  , "bitfield law: width 1"
  , "width 2 at bit 7 is refused"
  , "union size is alignUp of the maximum member size"
  , "no union in the pinned profile"
  , "no designated initializer in the pinned profile"
  , "c/newuidmap/admission/layouts.tsv"
  , "c/newuidmap/admission/constructs.tsv" ]

private def missingTokens (page : String) (tokens : List String) : List String :=
  tokens.filter fun t => !page.contains t

private def joinWith (sep : String) : List String → String
  | [] => ""
  | [s] => s
  | s :: rest => s ++ sep ++ joinWith sep rest

/-- `s` with every occurrence of `sub` deleted. -/
private def removeAllSubstring (s sub : String) : String :=
  match s.splitOn sub with
  | [] => s
  | first :: rest => joinWith "" (first :: rest)

private def docsRow (page : String) : Except String Unit := do
  let missing := missingTokens page requiredDocTokens
  if !missing.isEmpty then
    throw s!"page lacks {missing.length} required tokens: {repr missing}"
  let mutated := removeAllSubstring page "LP64"
  if mutated == page then
    throw "control: LP64 does not occur in the page"
  let controlMissing := missingTokens mutated requiredDocTokens
  if controlMissing != ["LP64"] then
    throw s!"control: deleting LP64 made the check report {repr controlMissing}"

/-! ## Running -/

private def runRows (t0 : Tally) (rows : List (String × Bool × String)) :
    IO Tally := do
  let mut t := t0
  for (row, ok, detail) in rows do
    t ← pureRow t row (expect row detail ok)
  pure t

private def onlyLayouts : List Mode → Bool
  | [.layouts] => true
  | _ => false

end AbiRun

def main (args : List String) : IO UInt32 := do
  match AbiRun.parseArgs args with
  | .error msg =>
      IO.eprintln msg
      return 2
  | .ok .help =>
      IO.println AbiRun.usage
      return 0
  | .ok (.run modes) =>
      let mut t : AbiRun.Tally := {}
      for mode in modes do
        match mode with
        | .layouts =>
            for row in AbiRun.layoutRows do
              IO.println row
        | .laws =>
            t ← AbiRun.runRows t AbiRun.lawRows
        | .controls =>
            t ← AbiRun.runRows t AbiRun.controlRows
        | .docs =>
            match (← AbiRun.readFileOr AbiRun.docsPath) with
            | .error e =>
                IO.eprintln s!"setup: {e}"
                return 2
            | .ok page =>
                t ← AbiRun.pureRow t "docs-page" (AbiRun.docsRow page)
      unless AbiRun.onlyLayouts modes do
        IO.println s!"{t.passed} passed, {t.failed} failed"
      return if t.failed = 0 then 0 else 1
