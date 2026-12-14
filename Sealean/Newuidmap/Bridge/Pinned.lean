import Sealean.C.Source.Admission.Pinned
import Sealean.C.Source.Admission.Exec
import Sealean.C.Source.Admission.Init
import Sealean.Semantics.ExternInventory
import Sealean.Newuidmap.Serialize
import Sealean.Newuidmap.Policy

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Sealean.Newuidmap.Bridge

open Sealean Sealean.C.Obj Sealean.C.Source Sealean.C.Source.Admission Sealean.Extern

/-! ## Witness fixture constants -/

def witnessRowUpper : Nat := 1000
def witnessRowLower : Nat := 100000
def witnessRowCount : Nat := 1
def witnessPwUid : Nat := 1000
def witnessPwNameBytes : List UInt8 := [97, 108, 105, 99, 101]
def witnessOwnerBytes : List UInt8 := witnessPwNameBytes
def witnessMapPathBytes : List UInt8 := [117, 105, 100, 95, 109, 97, 112]
def witnessRowBytes : List UInt8 :=
  [49, 48, 48, 48, 32, 49, 48, 48, 48, 48, 48, 32, 49, 10]
def witnessFormatBytes : List UInt8 :=
  [37, 108, 117, 32, 37, 108, 117, 32, 37, 108, 117, 10]
def witnessBufsize : Nat := 67
def witnessArgStrings : List (List UInt8) :=
  [[49, 48, 48, 48], [49, 48, 48, 48, 48, 48], [49]]
def witnessNssConfigBytes : List UInt8 :=
  [47, 101, 116, 99, 47, 110, 115, 115, 119, 105, 116, 99, 104, 46, 99, 111, 110, 102]
def witnessModeRBytes : List UInt8 := [114]
def witnessSubuidFilenameBytes : List UInt8 :=
  [47, 101, 116, 99, 47, 115, 117, 98, 117, 105, 100]
def witnessBridgeRow : Sealean.Newuidmap.CMapRange :=
  ⟨witnessRowUpper, witnessRowLower, witnessRowCount⟩

/-! ## Witness state layout -/

def witnessPwBlock : Block := 1
def witnessOwnerBlock : Block := 2
def witnessArgvBlock : Block := 3
def witnessArgUpperBlock : Block := 4
def witnessArgLowerBlock : Block := 5
def witnessArgCountBlock : Block := 6
def witnessMapPathBlock : Block := 7
def witnessNssConfigBlock : Block := 8
def witnessModeRBlock : Block := 9
def witnessFormatBlock : Block := 10
def witnessSubuidFilenameBlock : Block := 11
def witnessDbBlock : Block := 12
def witnessDbEntryBlock : Block := 13
def witnessGrantRangeBlock : Block := 14
def witnessSelfmapRangeBlock : Block := 15
def witnessRefusalRangeBlock : Block := 16
def witnessNssStartedBlock : Block := 17
def witnessNssCompletedBlock : Block := 18
def witnessSubidNssBlock : Block := 19
def witnessNextBlock : Block := 32

private def witnessCStrCells (bs : List UInt8) : List MemVal :=
  (bs ++ [0]).map (fun b => MemVal.byte b)

private def witnessPtrCells (p : Val) : List MemVal :=
  (List.range 8).map (fun i => MemVal.frag p 8 i)

private def witnessU32Cells (n : Nat) : List MemVal :=
  (Sealean.Extern.encodeU32 n).map (fun b => MemVal.byte b)

private def witnessU64Bytes (n : Nat) : List UInt8 :=
  (List.range 8).map (fun i => UInt8.ofNat ((n / 256 ^ i) % 256))

private def witnessU64Cells (n : Nat) : List MemVal :=
  (witnessU64Bytes n).map (fun b => MemVal.byte b)

private def witnessAlloc (size : Nat) (cells : List MemVal) : Alloc :=
  { size := size
    data := fun i => cells.getD i (MemVal.byte (0 : UInt8))
    writable := fun _ => true }

private def witnessNatBytes (bs : List UInt8) : List Nat :=
  bs.map UInt8.toNat

private def witnessMem : Mem :=
  { next := witnessNextBlock
    blocks := fun b =>
      if b = witnessPwBlock then
        some (witnessAlloc 48 (
          witnessPtrCells (.ptr witnessOwnerBlock 0) ++
          witnessPtrCells (.ptr 0 0) ++
          witnessU32Cells witnessPwUid ++
          witnessU32Cells witnessPwUid ++
          witnessPtrCells (.ptr 0 0) ++
          witnessPtrCells (.ptr 0 0) ++
          witnessPtrCells (.ptr 0 0)))
      else if b = witnessOwnerBlock then
        some (witnessAlloc 6 (witnessCStrCells witnessOwnerBytes))
      else if b = witnessArgvBlock then
        some (witnessAlloc 32 (
          witnessPtrCells (.ptr witnessArgUpperBlock 0) ++
          witnessPtrCells (.ptr witnessArgLowerBlock 0) ++
          witnessPtrCells (.ptr witnessArgCountBlock 0) ++
          witnessPtrCells (.ptr 0 0)))
      else if b = witnessArgUpperBlock then
        some (witnessAlloc 5 (witnessCStrCells [49, 48, 48, 48]))
      else if b = witnessArgLowerBlock then
        some (witnessAlloc 7 (witnessCStrCells [49, 48, 48, 48, 48, 48]))
      else if b = witnessArgCountBlock then
        some (witnessAlloc 2 (witnessCStrCells [49]))
      else if b = witnessMapPathBlock then
        some (witnessAlloc 8 (witnessCStrCells witnessMapPathBytes))
      else if b = witnessNssConfigBlock then
        some (witnessAlloc 19 (witnessCStrCells witnessNssConfigBytes))
      else if b = witnessModeRBlock then
        some (witnessAlloc 2 (witnessCStrCells witnessModeRBytes))
      else if b = witnessFormatBlock then
        some (witnessAlloc 13 (witnessCStrCells witnessFormatBytes))
      else if b = witnessSubuidFilenameBlock then
        some (witnessAlloc 12 (witnessCStrCells witnessSubuidFilenameBytes))
      else if b = witnessDbBlock then
        some (witnessAlloc 1088 (
          witnessCStrCells witnessSubuidFilenameBytes ++
          List.replicate (1024 - (witnessSubuidFilenameBytes.length + 1))
            (MemVal.byte (0 : UInt8)) ++
          witnessPtrCells (.ptr 0 0) ++
          witnessPtrCells (.ptr 0 0) ++
          List.replicate 16 (MemVal.byte (0 : UInt8)) ++
          witnessPtrCells (.ptr witnessDbEntryBlock 0) ++
          witnessPtrCells (.ptr witnessDbEntryBlock 0) ++
          witnessPtrCells (.ptr 0 0) ++
          [MemVal.byte (2 : UInt8)] ++
          List.replicate 7 (MemVal.byte (0 : UInt8))))
      else if b = witnessDbEntryBlock then
        some (witnessAlloc 40 (
          witnessPtrCells (.ptr 0 0) ++
          witnessPtrCells (.ptr witnessGrantRangeBlock 0) ++
          witnessPtrCells (.ptr 0 0) ++
          witnessPtrCells (.ptr 0 0) ++
          [MemVal.byte (0 : UInt8)] ++
          List.replicate 7 (MemVal.byte (0 : UInt8))))
      else if b = witnessGrantRangeBlock then
        some (witnessAlloc 24 (
          witnessPtrCells (.ptr witnessOwnerBlock 0) ++
          witnessU64Cells witnessRowLower ++
          witnessU64Cells witnessRowCount))
      else if b = witnessSelfmapRangeBlock then
        some (witnessAlloc 24 (
          witnessU64Cells 0 ++
          witnessU64Cells witnessPwUid ++
          witnessU64Cells witnessRowCount))
      else if b = witnessRefusalRangeBlock then
        some (witnessAlloc 24 (
          witnessU64Cells 0 ++
          witnessU64Cells witnessPwUid ++
          witnessU64Cells 2))
      else if b = witnessNssStartedBlock then
        some (witnessAlloc 1 [MemVal.byte (0 : UInt8)])
      else if b = witnessNssCompletedBlock then
        some (witnessAlloc 1 [MemVal.byte (0 : UInt8)])
      else if b = witnessSubidNssBlock then
        some (witnessAlloc 8 (witnessPtrCells (.ptr 0 0)))
      else if b = Sealean.Extern.errnoBlock then
        some (witnessAlloc 4 (List.replicate 4 (MemVal.byte (0 : UInt8))))
      else none }

def witnessState : WState where
  obj := { mem := witnessMem, eff := fun _ _ => none }
  world :=
    { Sealean.Extern.World.empty with
      mem := witnessMem
      fds :=
        { next := 1
          entries :=
            [(0, { path := witnessMapPathBytes, off := 0, readable := true,
                   writable := true, append := false, eof := false })] }
      files := fun _ => []
      creds :=
        { uid := witnessPwUid, gid := witnessPwUid, euid := witnessPwUid,
          egid := witnessPwUid, login := [] } }
  globals :=
    [{ name := "nss_init_started", unit := "nss", ty := .u8, static := true,
       block := witnessNssStartedBlock, off := 0 },
     { name := "nss_init_completed", unit := "nss", ty := .u8, static := true,
       block := witnessNssCompletedBlock, off := 0 },
     { name := "subid_nss", unit := "nss",
       ty := .ptr (.record "subid_nss_ops" 40 8), static := true,
       block := witnessSubidNssBlock, off := 0 },
     { name := "subordinate_uid_db", unit := "subordinateio",
       ty := .record "commonio_db" 1088 8, static := true,
       block := witnessDbBlock, off := 0 }]
  frames := []
  strings :=
    [(witnessNatBytes witnessPwNameBytes, witnessOwnerBlock),
     (witnessNatBytes [49, 48, 48, 48], witnessArgUpperBlock),
     (witnessNatBytes [49, 48, 48, 48, 48, 48], witnessArgLowerBlock),
     (witnessNatBytes [49], witnessArgCountBlock),
     (witnessNatBytes witnessMapPathBytes, witnessMapPathBlock),
     (witnessNatBytes witnessNssConfigBytes, witnessNssConfigBlock),
     (witnessNatBytes witnessModeRBytes, witnessModeRBlock),
     (witnessNatBytes witnessFormatBytes, witnessFormatBlock),
     (witnessNatBytes witnessSubuidFilenameBytes, witnessSubuidFilenameBlock)]
  unit := none

def memPtrAtB (m : Mem) (b : Block) (o : Offset) (p : Val) : Bool :=
  (List.range 8).all (fun i =>
    decide (m.cell? b (o + i) = some (MemVal.frag p 8 i)))

private def witnessLoadEq (st : WState) (b : Block) (o : Offset)
    (ty : OTy) (v : Val) : Bool :=
  match loadScalar st.obj { block := b, off := o } ty with
  | .ok v' => v' == v
  | .error _ => false

def WitnessStateReadyB (st : WState) : Bool :=
  st.world.wellFormedB &&
  decide (st.world.creds.uid = witnessPwUid) &&
  decide (st.world.creds.gid = witnessPwUid) &&
  decide (st.world.creds.euid = witnessPwUid) &&
  decide (st.world.creds.egid = witnessPwUid) &&
  decide (st.world.creds.login = []) &&
  (match st.world.fds.lookup 0 with
   | some e =>
       e.path == witnessMapPathBytes && e.off == 0 &&
         e.readable && e.writable && !e.append && !e.eof
   | none => false) &&
  decide (st.world.files witnessMapPathBytes = []) &&
  memBytesEqB st.obj.mem witnessNssStartedBlock 0 [0] &&
  memBytesEqB st.obj.mem witnessNssCompletedBlock 0 [0] &&
  memPtrAtB st.obj.mem witnessSubidNssBlock 0 (.ptr 0 0) &&
  memBytesEqB st.obj.mem witnessDbBlock 1080 [2] &&
  memPtrAtB st.obj.mem witnessDbBlock 1056 (.ptr witnessDbEntryBlock 0) &&
  memPtrAtB st.obj.mem witnessDbBlock 1064 (.ptr witnessDbEntryBlock 0) &&
  memPtrAtB st.obj.mem witnessDbBlock 1072 (.ptr 0 0) &&
  memPtrAtB st.obj.mem witnessDbEntryBlock 0 (.ptr 0 0) &&
  memPtrAtB st.obj.mem witnessDbEntryBlock 8 (.ptr witnessGrantRangeBlock 0) &&
  memPtrAtB st.obj.mem witnessDbEntryBlock 16 (.ptr 0 0) &&
  memPtrAtB st.obj.mem witnessDbEntryBlock 24 (.ptr 0 0) &&
  memBytesEqB st.obj.mem witnessDbEntryBlock 32 [0] &&
  memPtrAtB st.obj.mem witnessGrantRangeBlock 0 (.ptr witnessOwnerBlock 0) &&
  witnessLoadEq st witnessGrantRangeBlock 8 .u64 (.int (witnessRowLower : Int)) &&
  witnessLoadEq st witnessGrantRangeBlock 16 .u64 (.int (witnessRowCount : Int)) &&
  memPtrAtB st.obj.mem witnessPwBlock 0 (.ptr witnessOwnerBlock 0) &&
  memPtrAtB st.obj.mem witnessPwBlock 8 (.ptr 0 0) &&
  memPtrAtB st.obj.mem witnessPwBlock 24 (.ptr 0 0) &&
  memPtrAtB st.obj.mem witnessPwBlock 32 (.ptr 0 0) &&
  memPtrAtB st.obj.mem witnessPwBlock 40 (.ptr 0 0) &&
  witnessLoadEq st witnessPwBlock 16 .u32 (.int (witnessPwUid : Int)) &&
  witnessLoadEq st witnessPwBlock 20 .u32 (.int (witnessPwUid : Int)) &&
  CStringAtB st.obj.mem witnessOwnerBlock 0 witnessPwNameBytes &&
  CStringAtB st.obj.mem witnessArgUpperBlock 0 [49, 48, 48, 48] &&
  CStringAtB st.obj.mem witnessArgLowerBlock 0 [49, 48, 48, 48, 48, 48] &&
  CStringAtB st.obj.mem witnessArgCountBlock 0 [49] &&
  CStringAtB st.obj.mem witnessMapPathBlock 0 witnessMapPathBytes &&
  CStringAtB st.obj.mem witnessNssConfigBlock 0 witnessNssConfigBytes &&
  CStringAtB st.obj.mem witnessModeRBlock 0 witnessModeRBytes &&
  CStringAtB st.obj.mem witnessFormatBlock 0 witnessFormatBytes &&
  CStringAtB st.obj.mem witnessSubuidFilenameBlock 0 witnessSubuidFilenameBytes &&
  CStringAtB st.obj.mem witnessDbBlock 0 witnessSubuidFilenameBytes &&
  memPtrAtB st.obj.mem witnessArgvBlock 0 (.ptr witnessArgUpperBlock 0) &&
  memPtrAtB st.obj.mem witnessArgvBlock 8 (.ptr witnessArgLowerBlock 0) &&
  memPtrAtB st.obj.mem witnessArgvBlock 16 (.ptr witnessArgCountBlock 0) &&
  memPtrAtB st.obj.mem witnessArgvBlock 24 (.ptr 0 0) &&
  witnessLoadEq st witnessSelfmapRangeBlock 0 .u64 (.int 0) &&
  witnessLoadEq st witnessSelfmapRangeBlock 8 .u64 (.int (witnessPwUid : Int)) &&
  witnessLoadEq st witnessSelfmapRangeBlock 16 .u64 (.int 1) &&
  witnessLoadEq st witnessRefusalRangeBlock 0 .u64 (.int 0) &&
  witnessLoadEq st witnessRefusalRangeBlock 8 .u64 (.int (witnessPwUid : Int)) &&
  witnessLoadEq st witnessRefusalRangeBlock 16 .u64 (.int 2)

def WitnessStateReady (st : WState) : Prop := WitnessStateReadyB st = true

/-! ## Witness entry unit and pinned dispatch -/

private def witnessPasswdTy : CTy := .record "passwd" 48 8
private def witnessMapRangeTy : CTy := .record "map_range" 24 8
private def witnessVerifyTy : CTy :=
  .ptr (.func .void [.ptr witnessPasswdTy, .i32, .ptr witnessMapRangeTy] false)

def witnessEntryFunc : TFunc where
  name := "d2Witness"
  ret := .i32
  params :=
    [("pw", .ptr witnessPasswdTy),
     ("fd", .i32),
     ("argc", .i32),
     ("argv", .ptr (.ptr .i8)),
     ("map_file", .ptr .i8),
     ("verify", witnessVerifyTy)]
  variadic := false
  body :=
    .block
      [.decl [("maps", .ptr witnessMapRangeTy,
          some (.expr (.call
            (.ident "get_map_ranges" .func
              (.func (.ptr witnessMapRangeTy) [.i32, .i32, .ptr (.ptr .i8)] false))
            [.intConst 1 .i32,
             .ident "argc" .local .i32,
             .ident "argv" .local (.ptr (.ptr .i8))]
            .direct (.ptr witnessMapRangeTy))))],
       .ifThen
         (.unary .not (.ident "maps" .local (.ptr witnessMapRangeTy)) .i32)
         (.return (some (.intConst 1 .i32))) none,
       .expr (.call
         (.ident "verify" .local witnessVerifyTy)
         [.ident "pw" .local (.ptr witnessPasswdTy),
          .intConst 1 .i32,
          .ident "maps" .local (.ptr witnessMapRangeTy)]
         .indirect .void),
       .expr (.call
         (.ident "write_mapping" .func
           (.func .void [.i32, .i32, .ptr witnessMapRangeTy, .ptr .i8, .u32] false))
         [.ident "fd" .local .i32,
          .intConst 1 .i32,
          .ident "maps" .local (.ptr witnessMapRangeTy),
          .ident "map_file" .local (.ptr .i8),
          .memberPtr (.ident "pw" .local (.ptr witnessPasswdTy))
            "passwd" "pw_uid" 16 none none .u32]
         .direct .void),
       .return (some (.intConst 0 .i32))]
  static := false

def witnessUnit : TypedUnit where
  unit := "d2witness"
  funcs := [witnessEntryFunc]
  globals := []
  decls := []
  typedefs := []
  records := []
  enums := []
  strings := []
  exprCounts := []
  stmtCounts := []

def witnessCtx : ExecCtx := ExecCtx.ofUnits (pinnedUnits ++ [witnessUnit])

/-- A fast-building function table with the same elements and addresses as
`funcRefsOf`, used only by proof reduction; the equality with `witnessCtx` is
definitional. -/
private def witnessFastRefsOf (units : List TypedUnit) : List FuncRef :=
  let rec go (i : Nat) : List (String × TFunc) → List FuncRef
    | [] => []
    | (unit, f) :: rest =>
        { name := f.name, unit := unit, ret := f.ret, params := f.params,
          variadic := f.variadic, body := f.body, static := f.static,
          addr := (.ptr (funcBlockBase + i) 0) } :: go (i + 1) rest
  go 0 (units.flatMap (fun u => u.funcs.map (fun f => (u.unit, f))))

private def witnessFastCtx : ExecCtx :=
  { witnessCtx with funcTable := witnessFastRefsOf (pinnedUnits ++ [witnessUnit]) }

private theorem witnessCtx_eq_fast : witnessCtx = witnessFastCtx := by
  rfl

def witnessVerifyRangesFunc : FuncRef :=
  match witnessCtx.funcTable.find? (fun f => f.unit = "newuidmap" && f.name = "verify_ranges") with
  | some f => f
  | none => { name := "verify_ranges", unit := "newuidmap", ret := .void,
              params := [], variadic := false, body := .null, static := true,
              addr := .ptr 0 0 }

def witnessVerifyRangesAddr : Val := witnessVerifyRangesFunc.addr

def witnessEntryArgs : List Val :=
  [.ptr witnessPwBlock 0, .int 0, .int 3, .ptr witnessArgvBlock 0,
   .ptr witnessMapPathBlock 0, witnessVerifyRangesAddr]

def witnessFuel : Nat := 1024

/-! ## Witness-local named post contracts -/

def witnessBase0Scan (s : List UInt8) : Option (Nat × Nat) :=
  match Sealean.Extern.parseDigits s s.length with
  | some (v, k) => if v ≤ Sealean.Extern.imaxValue then some (v, k) else none
  | none => none

def WitnessBase0Post (w : Sealean.Extern.World) (args : List Val)
    (w' : Sealean.Extern.World) (v : Val) : Prop :=
  ∃ (b eb : Block) (o eo : Offset) (s : List UInt8) (val cnt : Nat) (m' : Mem),
    args = [.ptr b o, .ptr eb eo, .int 0] ∧
    Sealean.Extern.CStringAt w.mem b o s ∧
    witnessBase0Scan s = some (val, cnt) ∧ v = .int (val : Int) ∧
    w.mem.store .ptr eb eo (.ptr b (o + cnt)) = .ok m' ∧
    w' = { w with mem := m' }

def WitnessVsnprintfRowPost (w : Sealean.Extern.World) (args : List Val)
    (w' : Sealean.Extern.World) (v : Val) : Prop :=
  ∃ (b fb ap : Block) (o fo apo n : Nat),
    args = [.ptr b o, .int (n : Int), .ptr fb fo, .ptr ap apo] ∧
    n = witnessBufsize ∧ Sealean.Extern.CStringAt w.mem fb fo witnessFormatBytes ∧
    v = .int (witnessRowBytes.length : Int) ∧
    w' = { w with mem := Sealean.Extern.memWriteBytes w.mem b o (witnessRowBytes ++ [0]) }

def WitnessReallocarrayNullPost (w : Sealean.Extern.World) (args : List Val)
    (w' : Sealean.Extern.World) (v : Val) : Prop :=
  ∃ (n s blk : Nat),
    args = [.ptr 0 0, .int (n : Int), .int (s : Int)] ∧
    blk = w.mem.next ∧ blk ≠ 0 ∧ w.mem.blocks blk = none ∧ v = .ptr blk 0 ∧
    w' = { w with mem := { w.mem with next := blk + 1, blocks := fun x => if x = blk then some (Sealean.Alloc.fresh (n * s)) else w.mem.blocks x } }

def WitnessSyscallOpenat2Post (w : Sealean.Extern.World) (args : List Val)
    (w' : Sealean.Extern.World) (v : Val) : Prop :=
  ∃ (dirfd : Int) (pb hb : Block) (po ho : Offset),
    args = [.int 437, .int dirfd, .ptr pb po, .ptr hb ho, .int 24] ∧
    Sealean.Extern.CStringAt w.mem pb po witnessMapPathBytes ∧
    v = .int 0 ∧ w' = w

def WitnessOracleContract (o : ExternOracle) : Prop :=
  (∀ w args w' v, o w "calloc" args = some (w', v) → Sealean.Extern.callocCore.post w args w' v) ∧
  (∀ w args w' v, o w "fopen" args = some (w', v) → Sealean.Extern.fopenCore.post w args w' v) ∧
  (∀ w args w' v, o w "__errno_location" args = some (w', v) → Sealean.Extern.errnoLocationCore.post w args w' v) ∧
  (∀ w args w' v, o w "strcmp" args = some (w', v) → Sealean.Extern.strcmpCore.post w args w' v) ∧
  (∀ w args w' v, o w "bzero" args = some (w', v) → Sealean.Extern.bzeroCore.post w args w' v) ∧
  (∀ w args w' v, o w "geteuid" args = some (w', v) → Sealean.Extern.geteuidCore.post w args w' v) ∧
  (∀ w args w' v, o w "syscall" args = some (w', v) →
     Sealean.Extern.syscallCore.post w args w' v ∨ WitnessSyscallOpenat2Post w args w' v) ∧
  (∀ w args w' v, o w "write" args = some (w', v) → Sealean.Extern.writeCore.post w args w' v) ∧
  (∀ w args w' v, o w "close" args = some (w', v) → Sealean.Extern.closeCore.post w args w' v) ∧
  (∀ w args w' v, o w "free" args = some (w', v) → Sealean.Extern.freeCore.post w args w' v) ∧
  (∀ w args w' v, o w "__builtin_c23_va_start" args = some (w', v) → Sealean.Extern.vaStartCore.post w args w' v) ∧
  (∀ w args w' v, o w "__builtin_va_end" args = some (w', v) → Sealean.Extern.vaEndCore.post w args w' v) ∧
  (∀ w args w' v, o w "vsnprintf" args = some (w', v) →
     Sealean.Extern.vsnprintfCore.post w args w' v ∧ WitnessVsnprintfRowPost w args w' v) ∧
  (∀ w args w' v, o w "strtoimax" args = some (w', v) → WitnessBase0Post w args w' v) ∧
  (∀ w args w' v, o w "strtoumax" args = some (w', v) → WitnessBase0Post w args w' v) ∧
  (∀ w args w' v, o w "reallocarray" args = some (w', v) → WitnessReallocarrayNullPost w args w' v)

/-! ## Witness oracle -/

def witnessDigitStringAt (m : Mem) (b : Block) (o : Offset) : Option (List UInt8) :=
  witnessArgStrings.find? (fun s => CStringAtB m b o s)

private def witnessZeroAlloc (n : Nat) : Alloc :=
  { size := n
    data := fun _ => MemVal.byte (0 : UInt8)
    writable := fun _ => true }

private def witnessKnownStrs : List (List UInt8) :=
  [witnessPwNameBytes, witnessMapPathBytes, witnessSubuidFilenameBytes]

private def witnessSameKnownString (m : Mem) (b1 : Block) (o1 : Offset)
    (b2 : Block) (o2 : Offset) : Bool :=
  witnessKnownStrs.any (fun s => CStringAtB m b1 o1 s && CStringAtB m b2 o2 s)

private def witnessBase0Answer (w : Sealean.Extern.World) (b : Block) (o : Offset)
    (eb : Block) (eo : Offset) : Option (Sealean.Extern.World × Val) :=
  match witnessDigitStringAt w.mem b o with
  | none => none
  | some s =>
      match witnessBase0Scan s with
      | none => none
      | some (val, cnt) =>
          match w.mem.store .ptr eb eo (.ptr b (o + cnt)) with
          | .error _ => none
          | .ok m' => some ({ w with mem := m' }, .int (val : Int))

def witnessOracle (w : Sealean.Extern.World) (name : String) (args : List Val) :
    Option (Sealean.Extern.World × Val) :=
  match name, args with
  | "calloc", [.int n, .int s] =>
      if decide (0 ≤ n) && decide (0 ≤ s) then
        let blk := w.mem.next
        if decide (blk ≠ 0) then
          match w.mem.blocks blk with
          | none =>
              some ({ w with mem := { w.mem with
                next := blk + 1,
                blocks := fun x =>
                  if x = blk then some (witnessZeroAlloc (n.toNat * s.toNat))
                  else w.mem.blocks x } }, .ptr blk 0)
          | some _ => none
        else none
      else none
  | "fopen", [.ptr _ _, .ptr _ _] =>
      some ({ w with errno := some .enoent }, .ptr 0 0)
  | "__errno_location", [] =>
      some (w, Sealean.Extern.errnoPointer)
  | "strcmp", [.ptr b1 o1, .ptr b2 o2] =>
      if witnessSameKnownString w.mem b1 o1 b2 o2 then
        some (w, .int 0)
      else none
  | "bzero", [.ptr b o, .int n] =>
      if decide (0 ≤ n) then
        some ({ w with mem :=
          memWriteBytes w.mem b o (List.replicate n.toNat (0 : UInt8)) }, .undef)
      else none
  | "geteuid", [] =>
      some (w, .int (w.creds.euid : Int))
  | "syscall", [.int sys, .ptr _ _, .ptr _ _] =>
      if sys == 126 then some (w, .int 0) else none
  | "syscall", [.int sys, .int _dirfd, .ptr pb po, .ptr _ _, .int how] =>
      if sys == 437 && how == 24 &&
          CStringAtB w.mem pb po witnessMapPathBytes then
        some (w, .int 0)
      else none
  | "write", [.int fd, .ptr b o, .int n] =>
      if decide (0 ≤ fd) && decide (n = (witnessRowBytes.length : Int)) then
        match w.fds.lookup fd.toNat with
        | some e =>
            if memBytesEqB w.mem b o witnessRowBytes then
              some ({ w with
                fds := w.fds.update fd.toNat
                  { e with off := e.off + witnessRowBytes.length },
                files := fun p =>
                  if p = e.path then
                    fileSplice (w.files e.path) e.off witnessRowBytes
                  else w.files p },
                .int (witnessRowBytes.length : Int))
            else none
        | none => none
      else none
  | "close", [.int fd] =>
      if decide (0 ≤ fd) then
        some ({ w with fds := w.fds.erase fd.toNat }, .int 0)
      else none
  | "free", [.ptr b 0] =>
      if decide (b ≠ 0) then
        match w.mem.blocks b with
        | some _ => some ({ w with mem := w.mem.free b }, .undef)
        | none => none
      else none
  | "__builtin_c23_va_start", [.ptr ap apo, _] =>
      if decide (ap ≠ 0) then
        some ({ w with mem :=
          memWriteBytes w.mem ap apo (List.replicate 24 (0 : UInt8)) }, .undef)
      else none
  | "__builtin_va_end", [.ptr ap apo] =>
      if decide (ap ≠ 0) then
        some ({ w with mem :=
          memWriteBytes w.mem ap apo (List.replicate 24 (0 : UInt8)) }, .undef)
      else none
  | "vsnprintf", [.ptr b o, .int n, .ptr fb fo, .ptr _ _] =>
      if decide (b ≠ 0) && decide (n = (witnessBufsize : Int)) &&
          CStringAtB w.mem fb fo witnessFormatBytes then
        match w.mem.blocks b with
        | some blk =>
            if decide (o + 15 ≤ blk.size) && blk.canWrite o 15 then
              some ({ w with mem :=
                memWriteBytes w.mem b o (witnessRowBytes ++ [0]) },
                .int (witnessRowBytes.length : Int))
            else none
        | none => none
      else none
  | "strtoimax", [.ptr b o, .ptr eb eo, .int base] =>
      if base == 0 then witnessBase0Answer w b o eb eo else none
  | "strtoumax", [.ptr b o, .ptr eb eo, .int base] =>
      if base == 0 then witnessBase0Answer w b o eb eo else none
  | "reallocarray", [.ptr 0 0, .int n, .int s] =>
      if decide (0 ≤ n) && decide (0 ≤ s) then
        let blk := w.mem.next
        if decide (blk ≠ 0) then
          match w.mem.blocks blk with
          | none =>
              some ({ w with mem := { w.mem with
                next := blk + 1,
                blocks := fun x =>
                  if x = blk then some (Alloc.fresh (n.toNat * s.toNat))
                  else w.mem.blocks x } }, .ptr blk 0)
          | some _ => none
        else none
      else none
  | _, _ => none

/-! ## Witness theorems -/

theorem witness_imported_bodies :
    pinnedCtx.funcTable.length = 214 ∧
    funcPresent pinnedCtx "idmapping" "get_map_ranges" ∧
    funcPresent pinnedCtx "idmapping" "write_mapping" ∧
    funcPresent pinnedCtx "idmapping" "seprintf" ∧
    funcPresent pinnedCtx "idmapping" "vseprintf" ∧
    funcPresent pinnedCtx "idmapping" "vstprintf" ∧
    funcPresent pinnedCtx "idmapping" "mallocarray" ∧
    funcPresent pinnedCtx "idmapping" "exit_if_null_" ∧
    funcPresent pinnedCtx "idmapping" "maps_lower_root" ∧
    funcPresent pinnedCtx "idmapping" "my_capset" ∧
    funcPresent pinnedCtx "idmapping" "strtou_noneg" ∧
    funcPresent pinnedCtx "idmapping" "strtoi_" ∧
    funcPresent pinnedCtx "idmapping" "strtou_" ∧
    funcPresent pinnedCtx "newuidmap" "verify_ranges" ∧
    funcPresent pinnedCtx "newuidmap" "verify_range" ∧
    funcPresent pinnedCtx "subordinateio" "have_sub_uids" ∧
    funcPresent pinnedCtx "subordinateio" "have_range" ∧
    funcPresent pinnedCtx "subordinateio" "find_range" ∧
    funcPresent pinnedCtx "nss" "nss_init" ∧
    funcPresent pinnedCtx "nss" "get_subid_nss_handle" ∧
    funcPresent pinnedCtx "commonio" "commonio_rewind" ∧
    funcPresent pinnedCtx "commonio" "commonio_next" ∧
    funcPresent pinnedCtx "write_full" "write_full" ∧
    funcPresent pinnedCtx "open" "samedev_openat" ∧
    funcPresent pinnedCtx "open" "my_openat2__" := by
  decide

theorem witnessState_ready : WitnessStateReady witnessState := by
  unfold WitnessStateReady
  decide

theorem witness_verify_ranges_dispatch :
    witnessVerifyRangesFunc.unit = "newuidmap" ∧
    witnessVerifyRangesFunc.name = "verify_ranges" ∧
    witnessVerifyRangesFunc.static = true ∧
    witnessCtx.funcAt? witnessVerifyRangesAddr = some witnessVerifyRangesFunc := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rfl

private theorem cmpSign_self'' : ∀ (s : List UInt8), Sealean.Extern.cmpSign s s = 0 := by
  intro s; induction s with
  | nil => rfl
  | cons x xs ih => simp [Sealean.Extern.cmpSign, ih]

theorem witnessOracle_realizes : WitnessOracleContract witnessOracle := by
  unfold WitnessOracleContract
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w args w' v h
    simp only [witnessOracle] at h
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    rename_i _ _ n s _ hle hne _ hblk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hle
    simp only [decide_eq_true_eq] at hne
    have hn : (n.toNat : Int) = n := Int.toNat_of_nonneg hle.1
    have hs : (s.toNat : Int) = s := Int.toNat_of_nonneg hle.2
    cases h
    unfold Sealean.Extern.callocCore Sealean.Extern.callocPost
    refine Or.inl ⟨n.toNat, s.toNat, w.mem.next, witnessZeroAlloc (n.toNat * s.toNat), ?_, rfl, hne, hblk, rfl, rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · simp [hn, hs]
    · simp [witnessZeroAlloc]
    · simp [witnessZeroAlloc]
    · intro o ho
      simp [witnessZeroAlloc, Mem.cell?, ho]
    · intro x hx
      simp [hx]
  · intro w args w' v h
    simp only [witnessOracle] at h
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    cases h
    simp [Sealean.Extern.fopenCore, Sealean.Extern.fopenPost, Sealean.Extern.failedFrom]
  · intro w args w' v h
    simp only [witnessOracle] at h
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    cases h
    simp [Sealean.Extern.errnoLocationCore, Sealean.Extern.errnoLocationPost]
  · intro w args w' v h
    simp only [witnessOracle] at h
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    rename_i _ _ b1 o1 b2 o2 _ hsame
    cases h
    simp only [witnessSameKnownString, List.any_eq_true, Bool.and_eq_true] at hsame
    obtain ⟨s, hs, hs1, hs2⟩ := hsame
    unfold Sealean.Extern.strcmpCore Sealean.Extern.strcmpPost Sealean.Extern.CStringAt
    refine ⟨b1, o1, b2, o2, s, s, rfl, hs1, hs2, ?_, rfl⟩
    simp [cmpSign_self'']
  · intro w args w' v h
    simp only [witnessOracle] at h
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    cases h
    simp [Sealean.Extern.bzeroCore, Sealean.Extern.bzeroPost]
    grind
  · intro w args w' v h
    simp only [witnessOracle] at h
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    cases h
    simp [Sealean.Extern.geteuidCore, Sealean.Extern.geteuidPost]
  · intro w args w' v h
    simp only [witnessOracle] at h
    split at h <;> try contradiction
    · split at h <;> try contradiction
      rename_i _ _ sys b1 o1 b2 o2 _ hcond
      simp only [beq_iff_eq] at hcond
      cases h
      left
      unfold Sealean.Extern.syscallCore Sealean.Extern.syscallPost
      exact Or.inl ⟨b1, o1, b2, o2, by simp [hcond], rfl, rfl⟩
    · split at h <;> try contradiction
      rename_i _ _ sys dirfd pb po b2 o2 how _ hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      obtain ⟨⟨hsys, hhow⟩, hstr⟩ := hcond
      cases h
      right
      unfold WitnessSyscallOpenat2Post Sealean.Extern.CStringAt
      refine ⟨dirfd, pb, b2, po, o2, ?_, hstr, rfl, rfl⟩
      simp [hsys, hhow]
  · intro w args w' v h
    simp only [witnessOracle] at h
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    rename_i _ _ fd b o n _ hguard _ e hlookup hbytes
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    obtain ⟨hfd, hn⟩ := hguard
    have hfdn : (fd.toNat : Int) = fd := Int.toNat_of_nonneg hfd
    have hbytesE : Sealean.Extern.memBytesEq w.mem b o witnessRowBytes :=
      (Sealean.Extern.memBytesEqB_eq).mp hbytes
    cases h
    unfold Sealean.Extern.writeCore Sealean.Extern.writePost
    refine Or.inl ⟨fd.toNat, e, b, o, witnessRowBytes.length, witnessRowBytes, ?_, hlookup, hbytesE, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [hfdn, hn]
  · intro w args w' v h
    simp only [witnessOracle] at h
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    cases h
    simp [Sealean.Extern.closeCore, Sealean.Extern.closePost]
    grind
  · intro w args w' v h
    simp only [witnessOracle] at h
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    rename_i _ _ b _ hguard _ blk hblk
    simp only [decide_eq_true_eq] at hguard
    cases h
    unfold Sealean.Extern.freeCore Sealean.Extern.freePostW freePost
    refine ⟨⟨b, blk, ?_, hblk, rfl, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
    · simp [Sealean.freeTarget, hguard]
    · simp [Sealean.Mem.free]
    · intro x hx
      simp [Sealean.Mem.free, hx]
    · rfl
  · intro w args w' v h
    simp only [witnessOracle] at h
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    cases h
    simp [Sealean.Extern.vaStartCore, Sealean.Extern.vaStartPost]
    grind
  · intro w args w' v h
    simp only [witnessOracle] at h
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    cases h
    simp [Sealean.Extern.vaEndCore, Sealean.Extern.vaEndPost]
    grind
  · intro w args w' v h
    simp only [witnessOracle] at h
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    rename_i _ _ b o n fb fo b2 o2 _ hguard _ blk hblk hwrite
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    obtain ⟨⟨hbne, hn⟩, hfmt⟩ := hguard
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwrite
    have hsize : o + 15 ≤ blk.size := hwrite.1
    have hin : o + (witnessRowBytes ++ [0]).length ≤ blk.size := by
      simpa [witnessRowBytes] using hsize
    cases h
    constructor
    · unfold Sealean.Extern.vsnprintfCore Sealean.Extern.vsnprintfPost
      refine ⟨b, o, witnessBufsize, fb, fo, b2, o2, witnessRowBytes, ?_, hbne, ?_, Or.inr (Or.inr ⟨by decide, ?_, rfl, ?_, ?_⟩), rfl, rfl, rfl⟩
      · simp [hn]
      · rfl
      · decide
      · intro i hi
        have hcell := Sealean.Extern.memWriteBytes_cell_self w.mem b o (witnessRowBytes ++ [0]) hblk hin (i := i) (by simpa using Nat.lt_succ_of_lt hi)
        rw [Sealean.Extern.getD_append_left witnessRowBytes [0] hi] at hcell
        exact hcell
      · have hcell := Sealean.Extern.memWriteBytes_cell_self w.mem b o (witnessRowBytes ++ [0]) hblk hin (i := witnessRowBytes.length) (by simp [witnessRowBytes])
        simpa [witnessRowBytes] using hcell
    · unfold WitnessVsnprintfRowPost Sealean.Extern.CStringAt
      refine ⟨b, fb, b2, o, fo, o2, witnessBufsize, ?_, rfl, hfmt, rfl, rfl⟩
      simp [hn]
  · intro w args w' v h
    simp only [witnessOracle, witnessBase0Answer] at h
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    rename_i _ _ b o eb eo base _ hbasearg _ s hdigit _ val cnt hscan _ m' hstore
    simp only [beq_iff_eq] at hbasearg
    cases h
    have hC : Sealean.Extern.CStringAt w.mem b o s := by
      unfold witnessDigitStringAt at hdigit
      exact List.find?_some hdigit
    unfold WitnessBase0Post
    refine ⟨b, eb, o, eo, s, val, cnt, m', ?_, hC, hscan, rfl, hstore, rfl⟩
    simp [hbasearg]
  · intro w args w' v h
    simp only [witnessOracle, witnessBase0Answer] at h
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    rename_i _ _ b o eb eo base _ hbasearg _ s hdigit _ val cnt hscan _ m' hstore
    simp only [beq_iff_eq] at hbasearg
    cases h
    have hC : Sealean.Extern.CStringAt w.mem b o s := by
      unfold witnessDigitStringAt at hdigit
      exact List.find?_some hdigit
    unfold WitnessBase0Post
    refine ⟨b, eb, o, eo, s, val, cnt, m', ?_, hC, hscan, rfl, hstore, rfl⟩
    simp [hbasearg]
  · intro w args w' v h
    simp only [witnessOracle] at h
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
    rename_i _ _ n s _ hle hne _ hblk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hle
    simp only [decide_eq_true_eq] at hne
    have hn : (n.toNat : Int) = n := Int.toNat_of_nonneg hle.1
    have hs : (s.toNat : Int) = s := Int.toNat_of_nonneg hle.2
    cases h
    unfold WitnessReallocarrayNullPost
    refine ⟨n.toNat, s.toNat, w.mem.next, ?_, rfl, hne, hblk, rfl, ?_⟩
    · simp [hn, hs]
    · simp [hn, hs]

theorem witness_stages :
    ∃ (stMap stVerify stWrite : WState) (mapsPtr : Val) (mapsBlk : Block),
      runUnit witnessCtx witnessOracle "idmapping" "get_map_ranges" witnessFuel witnessState
        [.int 1, .int 3, .ptr witnessArgvBlock 0] = .ok (stMap, mapsPtr) ∧
      mapsPtr = .ptr mapsBlk 0 ∧
      loadScalar stMap.obj { block := mapsBlk, off := 0 } .u64 =
        .ok (.int (witnessRowUpper : Int)) ∧
      loadScalar stMap.obj { block := mapsBlk, off := 8 } .u64 =
        .ok (.int (witnessRowLower : Int)) ∧
      loadScalar stMap.obj { block := mapsBlk, off := 16 } .u64 =
        .ok (.int (witnessRowCount : Int)) ∧
      runUnit witnessCtx witnessOracle "newuidmap" "verify_ranges" witnessFuel stMap
        [.ptr witnessPwBlock 0, .int 1, mapsPtr] = .ok (stVerify, .undef) ∧
      runUnit witnessCtx witnessOracle "idmapping" "write_mapping" witnessFuel stVerify
        [.int 0, .int 1, mapsPtr, .ptr witnessMapPathBlock 0,
         .int (witnessPwUid : Int)] = .ok (stWrite, .undef) ∧
      stWrite.world.files witnessMapPathBytes = witnessRowBytes := by
  rw [witnessCtx_eq_fast]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (try rfl)

theorem witness_continuous :
    ∃ st' : WState,
      runProgram witnessCtx witnessOracle "d2Witness" witnessFuel witnessState witnessEntryArgs =
        .ok (st', .int 0) ∧
      st'.world.files witnessMapPathBytes = witnessRowBytes := by
  rw [witnessCtx_eq_fast]
  refine ⟨?_, ?_, ?_⟩
  all_goals (try rfl)

theorem have_range_grant_reachable :
    ∃ st' : WState,
      runUnit witnessCtx witnessOracle "subordinateio" "have_sub_uids" witnessFuel witnessState
        [.ptr witnessOwnerBlock 0, .int (witnessRowLower : Int),
         .int (witnessRowCount : Int)] = .ok (st', .int 1) ∧
      witnessRowLower = 100000 ∧ witnessRowCount = 1 := by
  rw [witnessCtx_eq_fast]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals (try rfl)

theorem selfmap_branch_reachable :
    ∃ st' : WState,
      runUnit witnessCtx witnessOracle "newuidmap" "verify_range" witnessFuel witnessState
        [.ptr witnessPwBlock 0, .ptr witnessSelfmapRangeBlock 0] = .ok (st', .int 1) ∧
      loadScalar witnessState.obj { block := witnessSelfmapRangeBlock, off := 8 } .u64 =
        .ok (.int (witnessPwUid : Int)) ∧
      loadScalar witnessState.obj { block := witnessSelfmapRangeBlock, off := 16 } .u64 =
        .ok (.int 1) := by
  rw [witnessCtx_eq_fast]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals (try rfl)

theorem verify_range_refusal_reachable :
    ∃ st' : WState,
      runUnit witnessCtx witnessOracle "newuidmap" "verify_range" witnessFuel witnessState
        [.ptr witnessPwBlock 0, .ptr witnessRefusalRangeBlock 0] = .ok (st', .int 0) ∧
      loadScalar witnessState.obj { block := witnessRefusalRangeBlock, off := 16 } .u64 =
        .ok (.int 2) := by
  rw [witnessCtx_eq_fast]
  refine ⟨?_, ?_, ?_⟩
  all_goals (try rfl)

theorem witness_row_encoding :
    witnessRowBytes = Sealean.Newuidmap.encodeRow witnessBridgeRow ∧
    Sealean.Newuidmap.encode [witnessBridgeRow] = witnessRowBytes ∧
    Sealean.Newuidmap.decode witnessRowBytes = some [witnessBridgeRow] ∧
    witnessBridgeRow.upper ≠ witnessBridgeRow.lower := by
  decide

theorem pinned_witness_delivery :
    WitnessOracleContract witnessOracle ∧
    (∃ st' : WState,
      runProgram witnessCtx witnessOracle "d2Witness" witnessFuel witnessState witnessEntryArgs =
        .ok (st', .int 0) ∧
      st'.world.files witnessMapPathBytes =
        Sealean.Newuidmap.encodeRow witnessBridgeRow) ∧
    witnessBridgeRow.upper ≠ witnessBridgeRow.lower := by
  refine ⟨witnessOracle_realizes, ?_, ?_⟩
  · obtain ⟨st', hrun, hfile⟩ := witness_continuous
    exact ⟨st', hrun, by rw [hfile, witness_row_encoding.1]⟩
  · exact witness_row_encoding.2.2.2

end Sealean.Newuidmap.Bridge
