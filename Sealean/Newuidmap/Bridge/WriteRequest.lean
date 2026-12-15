/-
The pinned write-request formalization: one shared parsed mapping-array
relation, the call-time captured `write(2)` call boundary, the output
initialized-prefix invariant, refusal/allocation no-request corollaries,
termination/fault freedom, and concrete nonvacuity witnesses at the pinned
execution.
-/
import Sealean.Newuidmap.Bridge.Write
import Sealean.Newuidmap.Bridge.Pinned
import Sealean.Newuidmap.Bridge.Serialization
import Sealean.Newuidmap.Bridge.Authorization
import Sealean.Newuidmap.Bridge.Environment
import Sealean.Newuidmap.Bridge.Conversion
import Sealean.Newuidmap.Bridge.Pilot
import Sealean.Newuidmap.Pilot
import Sealean.Semantics.ExternFd
import Sealean.C.Source.Admission.Reconcile

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Sealean.Newuidmap.Bridge

open Sealean Sealean.Newuidmap Sealean.C.Obj Sealean.C.Source
open Sealean.C.Source.Admission Sealean.Extern

/-! ## Shared parsed mapping-array relation -/

/-- One live `struct map_range` record at `(b, off)`: its three `u64` fields at
the pinned offsets 0, 8, 16. -/
def MapRangeRecordAt (st : WState) (b : Block) (off : Offset)
    (r : CMapRange) : Prop :=
  loadScalar st.obj { block := b, off := off } .u64 =
      .ok (.int (r.upper : Int)) ∧
  loadScalar st.obj { block := b, off := off + 8 } .u64 =
      .ok (.int (r.lower : Int)) ∧
  loadScalar st.obj { block := b, off := off + 16 } .u64 =
      .ok (.int (r.count : Int))

/-- The single parsed-mapping-array relation consumed by both verifier and
serializer: `mapsPtr` addresses consecutive 24-byte records equal to `rows`. -/
def MappingArrayRows (st : WState) (mapsPtr : Val) (rows : List CMapRange) : Prop :=
  ∃ (b : Block) (off : Offset),
    mapsPtr = .ptr b off ∧
      ∀ i : Nat, i < rows.length →
        MapRangeRecordAt st b (off + 24 * i) (rows.getD i ⟨0, 0, 0⟩)

/-- The live parsed mapping array binds the parser's accepted rows to the same
array the verifier and serializer consume. -/
def ParsedMappingArray (st : WState) (is : List RowInputs) (mapsPtr : Val)
    (parsed : List ParsedRow) : Prop :=
  parseRows is = some parsed ∧ MappingArrayRows st mapsPtr (RowsToC parsed)

/-- A reached `write(2)` call boundary at the pinned executor: `externStep` on
the registered `write` row returns `.ok` with arguments `[fd, ptr, len]`. -/
def WriteCallObserved (o : ExternOracle) (st : WState) (fd : Nat)
    (buf : Block) (off : Offset) (len : Nat) : Prop :=
  ∃ (st' : WState) (v : Val),
    Sealean.C.Source.Admission.externStep o st "write"
      [.int (fd : Int), .ptr buf off, .int (len : Int)] = .ok (st', v)

/-- The output initialized-prefix invariant: every cell in `[off, off+len)` is a
concrete byte. -/
def OutputInitializedPrefix (m : Mem) (b : Block) (off len : Nat) : Prop :=
  ∀ i : Nat, i < len → ∃ u : UInt8, m.cell? b (off + i) = some (.byte u)

/-- Oracle contract for the frozen `write` row. -/
def WriteOracleContract (o : ExternOracle) : Prop :=
  ∀ (w : Sealean.Extern.World) (args : List Val)
    (w' : Sealean.Extern.World) (v : Val),
    o w "write" args = some (w', v) →
      Sealean.Extern.writePost w args w' v

/-- The entry shape ties the argument row list to the ranges/argc arguments of
the pinned conversion stage and a non-null argv block. -/
def EntryShape (is : List RowInputs) (ranges argc : Int)
    (argvBlk : Block) : Prop :=
  0 ≤ ranges ∧ is.length = ranges.toNat ∧ ranges * 3 = argc ∧ argvBlk ≠ 0

/-- One pinned-flow execution reaching a write request: the prefix pinned stage
equations (conversion and verifier), the shared live-array relation at both the
conversion and verifier/serializer input states, the entry shape, and the
call-time captured boundary. `write_mapping` completion is deliberately not
required: the request is observed at the boundary before the write result, so a
later `-1`/exit is outside the request conclusion. -/
structure PinnedWriteRequest where
  ctx : ExecCtx
  o : ExternOracle
  fuel : Nat
  st0 : WState
  args0 : List Val
  ranges : Int
  argc : Int
  argvBlk : Block
  pw : Val
  uid : Nat
  is : List RowInputs
  parsed : List ParsedRow
  stMap : WState
  stVerify : WState
  mapsPtr : Val
  mapFile : Val
  mapFilePath : List UInt8
  inputFd : Nat
  buf : Block
  off : Offset
  len : Nat
  entryShape : EntryShape is ranges argc argvBlk
  args0Shape : args0 = [.int ranges, .int argc, .ptr argvBlk 0]
  mapStage : runUnit ctx o "idmapping" "get_map_ranges" fuel st0 args0 =
      .ok (stMap, mapsPtr)
  shared : ParsedMappingArray stMap is mapsPtr parsed
  verifyStage : runUnit ctx o "newuidmap" "verify_ranges" fuel stMap
      [pw, .int (parsed.length : Int), mapsPtr] = .ok (stVerify, .undef)
  sharedVerify : ParsedMappingArray stVerify is mapsPtr parsed

/-- Marker placed in `World.log` by the capture oracle on the exact target
`write` call. -/
def writeProbeMarker : List UInt8 := [87, 82, 73, 84, 69]

/-! ## Call-time capture record, encoding and oracle -/

/-- Call-time pre-call observations at the reached target `write` call. The
fixed call arguments are oracle parameters pinned from `req`; every field here
is read from the incoming call-time `World` (or its `mem`). -/
structure CapturedPre where
  bufferInitialized : Bool
  bufferBytes : List UInt8
  bufBlockPresent : Bool
  bufExtentFit : Bool
  fdPresent : Bool
  fdPath : List UInt8
  mapFileCString : Bool
  callErrno : Option Sealean.Extern.Errno

/-- The delegated frozen-row answer recorded at the target call. -/
structure CapturedOutcome where
  result : Val
  errnoAfter : Option Sealean.Extern.Errno

/-- A complete call-boundary capture: fixed target arguments, the call-time
pre-call observations, and the delegated frozen-row answer. -/
structure CapturedWriteCall where
  fd : Nat
  buf : Block
  off : Offset
  len : Nat
  mapFile : Val
  mapFilePath : List UInt8
  pre : CapturedPre
  outcome : CapturedOutcome

/-- Computable cellwise initialized-prefix check, the boolean form of
`OutputInitializedPrefix` at the call-time heap. -/
def captureBufferInitializedB (m : Mem) (b : Block) (off len : Nat) : Bool :=
  (List.range len).all (fun i =>
    match m.cell? b (off + i) with
    | some (.byte _) => true
    | _ => false)

theorem captureBufferInitializedB_iff {m : Mem} {b : Block} {off len : Nat} :
    captureBufferInitializedB m b off len = true ↔
      OutputInitializedPrefix m b off len := by
  constructor
  · intro h i hi
    have hf := (List.all_eq_true.mp h) i (List.mem_range.mpr hi)
    by_cases hc : ∃ u : UInt8, m.cell? b (off + i) = some (.byte u)
    · exact hc
    · exfalso
      cases hcell : m.cell? b (off + i) with
      | none => simp [hcell] at hf
      | some v =>
          cases v with
          | byte u => exact hc ⟨u, hcell⟩
          | undef => simp [hcell] at hf
          | frag p q r => simp [hcell] at hf
  · intro h
    simp only [captureBufferInitializedB, List.all_eq_true]
    intro i hi
    have hi' := List.mem_range.mp hi
    obtain ⟨u, hc⟩ := h i hi'
    simp [hc]

/-- Call-time live-block and extent observations, used to bridge the captured
prefix to `Mem.InitializedRange` at any world with the same observations. -/
def captureBufBlockPresentB (m : Mem) (b : Block) : Bool :=
  (m.blocks b).isSome

def captureBufExtentFitB (m : Mem) (b : Block) (off len : Nat) : Bool :=
  match m.blocks b with
  | some blk => decide (off + len ≤ blk.size)
  | none => false

/-- The call-time pre-call observation record computed from the incoming
world at the exact target arguments. -/
def observedPre (w : Sealean.Extern.World) (fd : Nat) (buf : Block)
    (off : Offset) (len : Nat) (mapFile : Val) (mapFilePath : List UInt8) :
    CapturedPre :=
  { bufferInitialized := captureBufferInitializedB w.mem buf off len,
    bufferBytes := Sealean.Newuidmap.Bridge.bytesAt w.mem buf off len,
    bufBlockPresent := captureBufBlockPresentB w.mem buf,
    bufExtentFit := captureBufExtentFitB w.mem buf off len,
    fdPresent := (w.fds.lookup fd).isSome,
    fdPath := match w.fds.lookup fd with | some e => e.path | none => [],
    mapFileCString :=
      match mapFile with
      | .ptr b o => Sealean.Extern.CStringAtB w.mem b o mapFilePath
      | _ => false,
    callErrno := w.errno }

def observedOutcome (wOut : Sealean.Extern.World) (v : Val) : CapturedOutcome :=
  { result := v, errnoAfter := wOut.errno }

def observedCapture (w : Sealean.Extern.World) (fd : Nat) (buf : Block)
    (off : Offset) (len : Nat) (mapFile : Val) (mapFilePath : List UInt8)
    (wOut : Sealean.Extern.World) (v : Val) : CapturedWriteCall :=
  { fd := fd, buf := buf, off := off, len := len,
    mapFile := mapFile, mapFilePath := mapFilePath,
    pre := observedPre w fd buf off len mapFile mapFilePath,
    outcome := observedOutcome wOut v }

/-- The expected call-boundary pre-observations for a pinned request: the
block/extent flags and call errno are recorded distinct from the fixed request
expectations, so reach does not assume block liveness or a particular errno. -/
def expectedPreWith (req : PinnedWriteRequest) (bufBlockPresent bufExtentFit : Bool)
    (callErrno : Option Sealean.Extern.Errno) : CapturedPre :=
  { bufferInitialized := true, bufferBytes := requestBytes req.parsed,
    bufBlockPresent := bufBlockPresent, bufExtentFit := bufExtentFit,
    fdPresent := true, fdPath := req.mapFilePath, mapFileCString := true,
    callErrno := callErrno }

def expectedCaptureWith (req : PinnedWriteRequest) (bufBlockPresent bufExtentFit : Bool)
    (callErrno : Option Sealean.Extern.Errno) (outcome : CapturedOutcome) :
    CapturedWriteCall :=
  { fd := req.inputFd, buf := req.buf, off := req.off, len := req.len,
    mapFile := req.mapFile, mapFilePath := req.mapFilePath,
    pre := expectedPreWith req bufBlockPresent bufExtentFit callErrno,
    outcome := outcome }

def expectedPre (req : PinnedWriteRequest) : CapturedPre :=
  expectedPreWith req true true none

def encodeBoolU8 (b : Bool) : List UInt8 := if b then [1] else [0]
def encodeNatU8 (n : Nat) : List UInt8 := List.replicate n (1 : UInt8) ++ [0]
def encodeIntU8 (z : Int) : List UInt8 :=
  [(if z < 0 then (1 : UInt8) else 0)] ++ encodeNatU8 z.natAbs
def encodeValU8 : Val → List UInt8
  | .undef => [0]
  | .int z => [1] ++ encodeIntU8 z
  | .ptr b o => [2] ++ encodeNatU8 b ++ [3] ++ encodeNatU8 o
def encodeErrnoOptionU8 : Option Sealean.Extern.Errno → List UInt8
  | none => [0]
  | some .eperm => [1]
  | some .enoent => [2]
  | some .eintr => [3]
  | some .eio => [4]
  | some .ebadf => [5]
  | some .eagain => [6]
  | some .enomem => [7]
  | some .eacces => [8]
  | some .efault => [9]
  | some .ebusy => [10]
  | some .eexist => [11]
  | some .enotdir => [12]
  | some .einval => [13]
  | some .enospc => [14]
  | some .erofs => [15]
  | some .epipe => [16]
  | some .erange => [17]
  | some .enametoolong => [18]
  | some .enosys => [19]
  | some .enotempty => [20]
  | some .eloop => [21]
  | some .eoverflow => [22]
  | some .edquot => [23]
  | some .eopnotsupp => [24]

/-- All dynamic pre-call and outcome fields are encoded in nine rows; the
marker makes every captured log nonempty and identifies the target branch. -/
def writeCallCaptureEntries (c : CapturedWriteCall) : List (List UInt8) :=
  [ writeProbeMarker,
    encodeBoolU8 c.pre.bufferInitialized ++ c.pre.bufferBytes,
    encodeBoolU8 c.pre.bufBlockPresent,
    encodeBoolU8 c.pre.bufExtentFit,
    encodeBoolU8 c.pre.fdPresent ++ c.pre.fdPath,
    encodeBoolU8 c.pre.mapFileCString,
    encodeValU8 c.outcome.result,
    encodeErrnoOptionU8 c.outcome.errnoAfter,
    encodeErrnoOptionU8 c.pre.callErrno ]

private theorem encodeBoolU8_inj {b1 b2 : Bool} (h : encodeBoolU8 b1 = encodeBoolU8 b2) :
    b1 = b2 := by
  cases b1 <;> cases b2 <;> simp [encodeBoolU8] at h ⊢

private theorem encodeBoolU8_append_cancel {b1 b2 : Bool} {r1 r2 : List UInt8}
    (h : encodeBoolU8 b1 ++ r1 = encodeBoolU8 b2 ++ r2) :
    b1 = b2 ∧ r1 = r2 := by
  cases b1 <;> cases b2
  · simp [encodeBoolU8] at h
    exact ⟨rfl, h⟩
  · simp [encodeBoolU8] at h
  · simp [encodeBoolU8] at h
  · simp [encodeBoolU8] at h
    exact ⟨rfl, h⟩

private theorem encodeNatU8_append_cancel {a b : Nat} {r1 r2 : List UInt8}
    (h : encodeNatU8 a ++ r1 = encodeNatU8 b ++ r2) :
    a = b ∧ r1 = r2 := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero =>
          simp [encodeNatU8] at h
          exact ⟨rfl, h⟩
      | succ b => simp [encodeNatU8, List.replicate_succ] at h
  | succ a ih =>
      cases b with
      | zero => simp [encodeNatU8, List.replicate_succ] at h
      | succ b =>
          have h' : (1 : UInt8) :: (encodeNatU8 a ++ r1) =
              (1 : UInt8) :: (encodeNatU8 b ++ r2) := by
            simpa [encodeNatU8, List.replicate_succ, List.append_assoc] using h
          injection h' with hhead htail
          clear hhead
          obtain ⟨hab, hr⟩ := ih htail
          exact ⟨congrArg Nat.succ hab, hr⟩

private theorem encodeNatU8_inj {a b : Nat} (h : encodeNatU8 a = encodeNatU8 b) :
    a = b := by
  have h' : encodeNatU8 a ++ ([] : List UInt8) = encodeNatU8 b ++ [] := by
    simpa using h
  exact (encodeNatU8_append_cancel h').1

private theorem encodeIntU8_inj {z1 z2 : Int}
    (h : encodeIntU8 z1 = encodeIntU8 z2) : z1 = z2 := by
  unfold encodeIntU8 at h
  have h' : (if z1 < 0 then (1 : UInt8) else 0) :: encodeNatU8 z1.natAbs =
      (if z2 < 0 then (1 : UInt8) else 0) :: encodeNatU8 z2.natAbs := by
    simpa using h
  simp only [List.cons.injEq, true_and] at h'
  obtain ⟨hsign, hnat⟩ := h'
  have habs := encodeNatU8_inj hnat
  rcases z1 with n1 | n1 <;> rcases z2 with n2 | n2
  · have hn : n1 = n2 := by
      simpa [Int.natAbs] using habs
    subst hn
    rfl
  · simp [Int.natAbs] at hsign
  · simp [Int.natAbs] at hsign
  · have hn : n1 = n2 := by
      have habs' : n1 + 1 = n2 + 1 := by
        simpa [Int.natAbs] using habs
      omega
    subst hn
    rfl

private theorem encodeValU8_inj {a b : Val} (h : encodeValU8 a = encodeValU8 b) :
    a = b := by
  cases a with
  | undef =>
      cases b with
      | undef => rfl
      | int z => simp [encodeValU8] at h
      | ptr bl o => simp [encodeValU8] at h
  | int z1 =>
      cases b with
      | undef => simp [encodeValU8] at h
      | int z2 =>
          have h' : (1 : UInt8) :: encodeIntU8 z1 =
              (1 : UInt8) :: encodeIntU8 z2 := by
            simpa [encodeValU8] using h
          simp only [List.cons.injEq, true_and] at h'
          exact congrArg Val.int (encodeIntU8_inj h')
      | ptr bl o => simp [encodeValU8] at h
  | ptr b1 o1 =>
      cases b with
      | undef => simp [encodeValU8] at h
      | int z => simp [encodeValU8] at h
      | ptr b2 o2 =>
          have h' : (2 : UInt8) :: (encodeNatU8 b1 ++ (3 : UInt8) :: encodeNatU8 o1) =
              (2 : UInt8) :: (encodeNatU8 b2 ++ (3 : UInt8) :: encodeNatU8 o2) := by
            simpa [encodeValU8, List.append_assoc] using h
          simp only [List.cons.injEq, true_and] at h'
          obtain ⟨hb, hrest⟩ := encodeNatU8_append_cancel h'
          subst hb
          have hrest' : (3 : UInt8) :: encodeNatU8 o1 =
              (3 : UInt8) :: encodeNatU8 o2 := hrest
          simp only [List.cons.injEq, true_and] at hrest'
          have ho := encodeNatU8_inj hrest'
          subst ho
          rfl

private theorem encodeErrnoOptionU8_inj {e1 e2 : Option Sealean.Extern.Errno}
    (h : encodeErrnoOptionU8 e1 = encodeErrnoOptionU8 e2) : e1 = e2 := by
  cases e1 with
  | none =>
      cases e2 with
      | none => rfl
      | some y => cases y <;> exact absurd h (by decide)
  | some x =>
      cases e2 with
      | none => cases x <;> exact absurd h (by decide)
      | some y =>
          cases x <;> cases y <;>
            first
            | rfl
            | exact absurd h (by decide)

theorem writeCallCaptureEntries_length (c : CapturedWriteCall) :
    (writeCallCaptureEntries c).length = 9 := rfl

theorem writeCallCaptureEntries_injective {c1 c2 : CapturedWriteCall}
    (h : writeCallCaptureEntries c1 = writeCallCaptureEntries c2) :
    c1.pre = c2.pre ∧ c1.outcome = c2.outcome := by
  rcases c1 with ⟨fd1, buf1, off1, len1, mf1, mfp1, pre1, out1⟩
  rcases c2 with ⟨fd2, buf2, off2, len2, mf2, mfp2, pre2, out2⟩
  rcases pre1 with ⟨bi1, bs1, bp1, ef1, fdp1, fp1, mc1, ce1⟩
  rcases pre2 with ⟨bi2, bs2, bp2, ef2, fdp2, fp2, mc2, ce2⟩
  rcases out1 with ⟨res1, ea1⟩
  rcases out2 with ⟨res2, ea2⟩
  unfold writeCallCaptureEntries at h
  dsimp only at h ⊢
  injection h with hmark h1
  injection h1 with hbuf h2
  injection h2 with hpres h3
  injection h3 with hfit h4
  injection h4 with hfd h5
  injection h5 with hcstr h6
  injection h6 with hres h7
  injection h7 with herr h_rem
  injection h_rem with hcall hnil
  obtain ⟨hbi, hbs⟩ := encodeBoolU8_append_cancel hbuf
  have hbp := encodeBoolU8_inj hpres
  have hef := encodeBoolU8_inj hfit
  obtain ⟨hfdp, hfp⟩ := encodeBoolU8_append_cancel hfd
  have hmc := encodeBoolU8_inj hcstr
  have hres' := encodeValU8_inj hres
  have herr' := encodeErrnoOptionU8_inj herr
  have hcall' := encodeErrnoOptionU8_inj hcall
  rw [hbi, hbs, hbp, hef, hfdp, hfp, hmc, hcall', hres', herr']
  exact ⟨rfl, rfl⟩

/-- Decidable validity check for a delegated `write` answer at the target
length: success equals the requested length, or failure is `-1` with post errno
`EIO`. -/
def writeCallOutcomeValidB : Nat → Val → Option Sealean.Extern.Errno → Bool
  | len, .int z, e =>
      decide (z = (len : Int)) ||
        (decide (z = (-1 : Int)) &&
          match e with
          | some .eio => true
          | _ => false)
  | _, _, _ => false

theorem writeCallOutcomeValidB_iff {len : Nat} {v : Val}
    {e : Option Sealean.Extern.Errno} :
    writeCallOutcomeValidB len v e = true ↔
      v = .int (len : Int) ∨
        (v = .int (-1) ∧ e = some Sealean.Extern.Errno.eio) := by
  cases v with
  | undef => simp [writeCallOutcomeValidB]
  | ptr b o => simp [writeCallOutcomeValidB]
  | int z =>
      cases e with
      | none => simp [writeCallOutcomeValidB]
      | some err => cases err <;> simp [writeCallOutcomeValidB]

/-- Capture probe oracle: at the exact target call it delegates to `o w
"write" args`, rejects (via `none`) an answer outside the two real write
outcomes, otherwise records the actual call-time capture and returns the real
value. It stubs close/free and all failure-tail externs so both real success
and real failure outcomes continue; `exit` is a returning no-op so the failure
arm falls through to stubbed close/free and reaches a terminal `.ok` (this is
a capture-boundary stub, not process-exit modeling). Every other branch
preserves the incoming log and discards any log written by `o`. -/
def writeCallCaptureOracle (o : ExternOracle) (fd : Nat) (buf : Block)
    (off : Offset) (len : Nat) (mapFile : Val) (mapFilePath : List UInt8) :
    ExternOracle :=
  fun w name args =>
    if decide (name = "write" ∧
        args = [.int (fd : Int), .ptr buf off, .int (len : Int)]) then
      match o w "write" [.int (fd : Int), .ptr buf off, .int (len : Int)] with
      | some (wOut, vOut) =>
          if writeCallOutcomeValidB len vOut wOut.errno = true then
            let c := observedCapture w fd buf off len mapFile mapFilePath wOut vOut
            some ({ wOut with log := writeCallCaptureEntries c ++ w.log }, vOut)
          else none
      | none => none
    else if decide (name = "close" ∧ args = [.int (fd : Int)]) then
      some (w, .int 0)
    else if decide (name = "free" ∧ args = [.ptr buf 0]) then
      some (w, .undef)
    else if name = "__errno_location" then
      some (w, Sealean.Extern.errnoPointer)
    else if name = "__builtin_c23_va_start" then
      some (w, .undef)
    else if name = "__builtin_va_end" then
      some (w, .undef)
    else if name = "vfprintf" then
      some (w, .int 0)
    else if name = "fprintf" then
      some (w, .int 0)
    else if name = "strerror" then
      some (w, .ptr 0 0)
    else if name = "exit" then
      some (w, .undef)
    else
      match o w name args with
      | some (w', v) => some ({ w' with log := w.log }, v)
      | none => none

theorem writeCallCaptureOracle_target
    {o : ExternOracle} {fd : Nat} {buf : Block} {off : Offset} {len : Nat}
    {mapFile : Val} {mapFilePath : List UInt8}
    {w w' : Sealean.Extern.World} {v : Val}
    (h : writeCallCaptureOracle o fd buf off len mapFile mapFilePath w "write"
      [.int (fd : Int), .ptr buf off, .int (len : Int)] = some (w', v)) :
    ∃ (wOut : Sealean.Extern.World) (vOut : Val),
      o w "write" [.int (fd : Int), .ptr buf off, .int (len : Int)] =
        some (wOut, vOut) ∧
      writeCallOutcomeValidB len vOut wOut.errno = true ∧
      v = vOut ∧
      w' = { wOut with log := writeCallCaptureEntries (observedCapture w fd buf off len mapFile mapFilePath wOut vOut) ++ w.log } := by
  unfold writeCallCaptureOracle at h
  split at h
  · rename_i hcond
    cases ho : o w "write" [.int (fd : Int), .ptr buf off, .int (len : Int)] with
    | none =>
        rw [ho] at h
        simp at h
    | some p =>
        obtain ⟨wOut, vOut⟩ := p
        rw [ho] at h
        dsimp only at h
        by_cases hv : writeCallOutcomeValidB len vOut wOut.errno = true
        · rw [if_pos hv] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨hw, hveq⟩ := h
          refine ⟨wOut, vOut, rfl, hv, hveq.symm, ?_⟩
          exact hw.symm
        · rw [if_neg hv] at h
          simp at h
  · rename_i hcond
    exfalso
    exact hcond (by simp)

/-- Target-fault sentinel oracle: the exact target `write` returns `.ptr 0 0`. -/
def writeCallFaultOracle (o : ExternOracle) (fd : Nat) (buf : Block)
    (off : Offset) (len : Nat) : ExternOracle :=
  fun w name args =>
    if decide (name = "write" ∧
        args = [.int (fd : Int), .ptr buf off, .int (len : Int)]) then
      some (w, .ptr 0 0)
    else if decide (name = "close" ∧ args = [.int (fd : Int)]) then
      some (w, .int 0)
    else if decide (name = "free" ∧ args = [.ptr buf 0]) then
      some (w, .undef)
    else
      match o w name args with
      | some (w', v) => some ({ w' with log := w.log }, v)
      | none => none

/-- Allocation-failure oracle: `calloc` and `reallocarray` return null. -/
def writeAllocFailOracle (o : ExternOracle) : ExternOracle :=
  fun w name args =>
    if name = "calloc" ∨ name = "reallocarray" then
      some (w, .ptr 0 0)
    else
      match o w name args with
      | some (w', v) => some ({ w' with log := w.log }, v)
      | none => none

/-- Target-fault sentinel absence: every `.error e` of the fault-oracle run has
`e ≠ .invalidCast`. -/
def PinnedRunNoTargetWrite (ctx : ExecCtx) (o : ExternOracle) (fuel : Nat)
    (unit entry : String) (st : WState) (args : List Val)
    (fd : Nat) (buf : Block) (off : Offset) (len : Nat) : Prop :=
  ∀ e : Fault,
    runUnit ctx (writeCallFaultOracle o fd buf off len) unit entry fuel st args =
      .error e → e ≠ .invalidCast

def PinnedWriteMappingNoCall (ctx : ExecCtx) (o : ExternOracle) (fuel : Nat)
    (stVerify : WState) (fd : Nat) (buf : Block) (off : Offset) (len : Nat)
    (args : List Val) : Prop :=
  PinnedRunNoTargetWrite ctx o fuel "idmapping" "write_mapping" stVerify args
    fd buf off len

/-- Pinned `write_mapping` call-time capture reach: the capture-oracle run
succeeds with the expected nine-row capture log, the delegated outcome passes
the target gate, and the target-fault sentinel ends in `.error .invalidCast`. -/
def PinnedWriteMappingReach (req : PinnedWriteRequest) : Prop :=
  ∃ (stEnd : WState) (vEnd : Val)
    (blockPresent extentFit : Bool)
    (callErrno : Option Sealean.Extern.Errno)
    (outcome : CapturedOutcome),
    let capture : CapturedWriteCall :=
      expectedCaptureWith req blockPresent extentFit callErrno outcome
    runUnit req.ctx
      (writeCallCaptureOracle req.o req.inputFd req.buf req.off req.len
        req.mapFile req.mapFilePath)
      "idmapping" "write_mapping" req.fuel req.stVerify
      [.int (req.inputFd : Int), .int (req.parsed.length : Int),
       req.mapsPtr, req.mapFile, .int (req.uid : Int)] = .ok (stEnd, vEnd) ∧
    stEnd.world.log =
      writeCallCaptureEntries capture ++ req.stVerify.world.log ∧
    writeCallOutcomeValidB req.len outcome.result outcome.errnoAfter = true ∧
    runUnit req.ctx
      (writeCallFaultOracle req.o req.inputFd req.buf req.off req.len)
      "idmapping" "write_mapping" req.fuel req.stVerify
      [.int (req.inputFd : Int), .int (req.parsed.length : Int),
       req.mapsPtr, req.mapFile, .int (req.uid : Int)] = .error .invalidCast

/-- The runtime caller's passwd record binds `pw_uid` at offset 16 to `uid`. -/
def CallerPasswdBound (req : PinnedWriteRequest) (uid : Nat) : Prop :=
  ∃ (b : Block) (o : Offset),
    req.pw = .ptr b o ∧
    loadScalar req.stMap.obj { block := b, off := o + 16 } .u32 =
      .ok (.int (uid : Int))

/-- The verifier runtime caller (`req.uid`, `req.pw`) is bound to the verifier
snapshot caller `v.snap.uid`. -/
def CallerBound (req : PinnedWriteRequest) (v : Verifier) : Prop :=
  req.uid = v.snap.uid ∧ CallerPasswdBound req v.snap.uid

/-- The exact trusted pinned realization premise. -/
def PinnedWriteRequestRealizes (req : PinnedWriteRequest)
    (v : Verifier) (ans : BackendAnswers) : Prop :=
  BackendAgrees v ans ∧
    cVerifyRangesWith ans v.snap.uid (RowsToC req.parsed) = true ∧
    CallerBound req v ∧
    PinnedWriteMappingReach req ∧
    (∃ (b : Block) (o : Offset), req.mapFile = .ptr b o) ∧
    req.inputFd < 2 ^ 64 ∧
    req.len < 2 ^ 64 ∧
    req.len = (requestBytes req.parsed).length

/-- Captured descriptor/map-file target relation at the call boundary. -/
def CapturedMapFileTargetBound (c : CapturedWriteCall) (fd : Nat)
    (mapFile : Val) (path : List UInt8) : Prop :=
  c.fd = fd ∧ c.pre.fdPresent = true ∧ c.pre.fdPath = path ∧
    c.mapFile = mapFile ∧ c.mapFilePath = path ∧
    c.pre.mapFileCString = true ∧
    ∃ (b : Block) (o : Offset), mapFile = .ptr b o

def CapturedInitializedPrefix (c : CapturedWriteCall) : Prop :=
  c.pre.bufferInitialized = true

def WriteCallBoundaryObserved (req : PinnedWriteRequest)
    (c : CapturedWriteCall) : Prop :=
  c.fd = req.inputFd ∧ c.buf = req.buf ∧ c.off = req.off ∧
    c.len = req.len ∧ c.len = (requestBytes req.parsed).length ∧
    CapturedInitializedPrefix c ∧
    c.pre.bufferBytes = requestBytes req.parsed ∧
    c.pre.bufferBytes.length = c.len ∧
    CapturedMapFileTargetBound c req.inputFd req.mapFile req.mapFilePath

def WriteCallOutcomeObserved (req : PinnedWriteRequest)
    (c : CapturedWriteCall) : Prop :=
  c.outcome.result = .int (req.len : Int) ∨
    (c.outcome.result = .int (-1) ∧
      c.outcome.errnoAfter = some Sealean.Extern.Errno.eio)

/-- Concrete grant fixture inputs for the pinned witness row. -/
def witnessGrantInputs : RowInputs :=
  ⟨"1000".toList, "100000".toList, "1".toList⟩
def witnessBridgeParsedRow : ParsedRow :=
  ⟨witnessRowUpper, witnessRowLower, witnessRowCount⟩
def refusalInputs : List RowInputs :=
  [⟨['0'], ['1', '0', '0', '0'], ['2']⟩]

/-! ## Call-time capture laws -/

/-- At any world with the same call-time pre-observations, the captured
boolean and bytes are the Mem-level prefix/initialized-range invariants. -/
theorem capturedPre_mem_equiv
    {w : Sealean.Extern.World} {fd : Nat} {buf : Block} {off : Offset}
    {len : Nat} {mapFile : Val} {mapFilePath : List UInt8}
    {pre : CapturedPre}
    (h : observedPre w fd buf off len mapFile mapFilePath = pre) :
    (pre.bufferInitialized = true ↔ OutputInitializedPrefix w.mem buf off len) ∧
    (pre.bufferInitialized = true →
      Sealean.Extern.memBytesEq w.mem buf off pre.bufferBytes ∧
      Sealean.Newuidmap.Bridge.bytesAt w.mem buf off len = pre.bufferBytes) ∧
    ((pre.bufBlockPresent = true ∧ pre.bufExtentFit = true) ↔
      ∃ blk : Alloc, w.mem.blocks buf = some blk ∧ off + len ≤ blk.size) ∧
    (pre.bufferInitialized = true → pre.bufBlockPresent = true →
      pre.bufExtentFit = true → Mem.InitializedRange w.mem buf off len) := by
  subst pre
  refine ⟨captureBufferInitializedB_iff, ?_, ?_, ?_⟩
  · intro hinit
    have hpref := captureBufferInitializedB_iff.mp hinit
    have hcell : ∀ i : Nat, i < len →
        w.mem.cell? buf (off + i) = some (.byte
          ((Sealean.Newuidmap.Bridge.bytesAt w.mem buf off len).getD i 0)) := by
      intro i hi
      obtain ⟨u, hu⟩ := hpref i hi
      have hget : (Sealean.Newuidmap.Bridge.bytesAt w.mem buf off len).getD i 0 = u := by
        have hlen : i < (Sealean.Newuidmap.Bridge.bytesAt w.mem buf off len).length := by
          simpa [Sealean.Newuidmap.Bridge.bytesAt_length] using hi
        have hcell' : (Sealean.Newuidmap.Bridge.bytesAt w.mem buf off len)[i] = u := by
          simp only [Sealean.Newuidmap.Bridge.bytesAt, List.getElem_map, List.getElem_range]
          rw [hu]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
        simpa using hcell'
      rw [hget]
      exact hu
    refine ⟨?_, rfl⟩
    intro i hi
    exact hcell i (by simpa [observedPre, Sealean.Newuidmap.Bridge.bytesAt_length] using hi)
  · cases hb : w.mem.blocks buf with
    | none =>
        simp [observedPre, captureBufBlockPresentB, captureBufExtentFitB, hb]
    | some blk =>
        simp only [observedPre, captureBufBlockPresentB, captureBufExtentFitB, hb]
        constructor
        · intro hcon
          have hfit := hcon.2
          simp only [decide_eq_true_eq] at hfit
          exact ⟨blk, rfl, hfit⟩
        · rintro ⟨blk', hblk', hfit'⟩
          injection hblk' with hEq
          subst hEq
          exact ⟨rfl, by simpa using hfit'⟩
  · intro hinit hbp hef
    have hpref := captureBufferInitializedB_iff.mp hinit
    have hbp' : (w.mem.blocks buf).isSome = true := hbp
    cases hb : w.mem.blocks buf with
    | none => simp [hb] at hbp'
    | some blk =>
        have hef' : captureBufExtentFitB w.mem buf off len = true := hef
        simp only [captureBufExtentFitB, hb, decide_eq_true_eq] at hef'
        exact Mem.initializedRange_of_cells hb hef' hpref

/-- Conditional frozen-row consequence at any answered target call. -/
theorem writeCall_captured_post {o : ExternOracle}
    {capture : CapturedWriteCall}
    (hcontract : WriteOracleContract o)
    {w w' : Sealean.Extern.World} {v' : Val}
    (hans : o w "write"
      [.int (capture.fd : Int), .ptr capture.buf capture.off,
       .int (capture.len : Int)] = some (w', v')) :
    Sealean.Extern.writePost w
        [.int (capture.fd : Int), .ptr capture.buf capture.off,
         .int (capture.len : Int)] w' v' ∧
      ((v' = .int (capture.len : Int)) ∨
        (v' = .int (-1) ∧ w'.errno = some Sealean.Extern.Errno.eio)) := by
  refine ⟨hcontract w _ w' v' hans, ?_⟩
  rcases writePost_outcome (hcontract w _ w' v' hans) with
    ⟨fd, b, o, n, bytes, hargs, hv, hlen⟩ |
      ⟨fd, b, o, n, hargs, hv, herrno⟩
  · left
    have h' := hargs
    simp only [List.cons.injEq, and_true, Val.int.inj, Val.ptr.inj] at h'
    have hnInt : (capture.len : Int) = (n : Int) := Val.int.inj h'.2.2
    have hn : n = capture.len := by exact_mod_cast hnInt.symm
    rw [hv, hlen, hn]
  · right
    exact ⟨hv, herrno⟩

/-! ## Shared relation consumers -/

theorem parsedMappingArray_consumers {st : WState} {is : List RowInputs}
    {mapsPtr : Val} {parsed : List ParsedRow}
    (h : ParsedMappingArray st is mapsPtr parsed) :
    parseRows is = some parsed ∧
      ∃ (b : Block) (off : Offset),
        mapsPtr = .ptr b off ∧
          ∀ i : Nat, i < parsed.length →
            MapRangeRecordAt st b (off + 24 * i)
              ((RowsToC parsed).getD i ⟨0, 0, 0⟩) := by
  rcases h with ⟨hparse, hmap⟩
  rcases hmap with ⟨b, off, hptr, hrows⟩
  refine ⟨hparse, b, off, hptr, ?_⟩
  intro i hi
  have hi' : i < (RowsToC parsed).length := by
    simpa [RowsToC_length] using hi
  exact hrows i hi'

theorem pinned_shared_array_verify (req : PinnedWriteRequest) :
    ParsedMappingArray req.stVerify req.is req.mapsPtr req.parsed :=
  req.sharedVerify

theorem writeCall_boundary_observes {o : ExternOracle} {st : WState}
    {fd : Nat} {buf : Block} {off : Offset} {len : Nat}
    {st' : WState} {v : Val} {ps : List LibParam} {ret : STy}
    {vs' : List Val} {e0 : Option Sealean.Extern.Errno}
    {rrow : Sealean.Extern.SymbolSpec}
    (hrow : Sealean.C.Source.rowOf? "write" = some rrow)
    (hsig : Sealean.C.Source.libSig "write" = some (ps, ret))
    (hadapt : Sealean.C.Source.Admission.adaptLibVals
      [.int (fd : Int), .ptr buf off, .int (len : Int)] ps = .ok vs')
    (he0 : Sealean.C.Source.Admission.readErrno st.obj.mem = .ok e0)
    (hcontract : WriteOracleContract o)
    (h : Sealean.C.Source.Admission.externStep o st "write"
      [.int (fd : Int), .ptr buf off, .int (len : Int)] = .ok (st', v)) :
    ∃ w' : Sealean.Extern.World,
      o { st.world with mem := st.obj.mem, errno := e0 } "write"
          (Sealean.C.Source.adaptArgs "write" vs') = some (w', v) ∧
        Sealean.Extern.writePost
          { st.world with mem := st.obj.mem, errno := e0 }
          (Sealean.C.Source.adaptArgs "write" vs') w' v ∧
        st'.world = { w' with mem := st'.obj.mem } ∧
        Sealean.C.Source.Admission.readErrno st'.obj.mem = .ok w'.errno := by
  unfold Sealean.C.Source.Admission.externStep at h
  rw [hsig] at h
  dsimp only at h
  rw [hadapt] at h
  dsimp only at h
  rw [hrow] at h
  dsimp only at h
  rw [he0] at h
  dsimp only at h
  cases ho : o { st.world with mem := st.obj.mem, errno := e0 } "write"
      (Sealean.C.Source.adaptArgs "write" vs') with
  | none =>
      rw [ho] at h
      simp at h
  | some p =>
      obtain ⟨w', v'⟩ := p
      rw [ho] at h
      dsimp only at h
      cases hw : writeErrno { st.obj with mem := w'.mem } w'.errno with
      | error f =>
          rw [hw] at h
          simp at h
      | ok obj' =>
          rw [hw] at h
          dsimp only at h
          injection h with hpair
          injection hpair with hst hv
          refine ⟨w', ?_, ?_, ?_, ?_⟩
          · rw [← hv]
          · rw [← hv]
            exact hcontract _ _ _ _ ho
          · rw [← hst]
            rfl
          · rw [← hst]
            exact readErrno_writeErrno hw

theorem cVerifyRangesWith_true_iff (ans : BackendAnswers) (uid : Nat)
    (rs : List CMapRange) :
    cVerifyRangesWith ans uid rs = true ↔
      ∀ r ∈ rs, cVerifyRangeWith ans uid r = true := by
  induction rs with
  | nil => simp [cVerifyRangesWith]
  | cons r rs ih =>
      simp only [cVerifyRangesWith, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp,
        ih]

/-! ## Main pinned theorems -/

theorem pinned_write_request_boundary
    {req : PinnedWriteRequest} {v : Verifier} {ans : BackendAnswers}
    (hreal : PinnedWriteRequestRealizes req v ans)
    (hcontract : WriteOracleContract req.o) :
    ∃ (stEnd : WState) (vEnd : Val)
      (blockPresent extentFit : Bool)
      (callErrno : Option Sealean.Extern.Errno)
      (outcome : CapturedOutcome),
      let capture : CapturedWriteCall :=
        expectedCaptureWith req blockPresent extentFit callErrno outcome
      runUnit req.ctx
          (writeCallCaptureOracle req.o req.inputFd req.buf req.off req.len
            req.mapFile req.mapFilePath)
          "idmapping" "write_mapping" req.fuel req.stVerify
          [.int (req.inputFd : Int), .int (req.parsed.length : Int),
           req.mapsPtr, req.mapFile, .int (req.uid : Int)] = .ok (stEnd, vEnd) ∧
      stEnd.world.log =
        writeCallCaptureEntries capture ++ req.stVerify.world.log ∧
      writeCallOutcomeValidB req.len outcome.result outcome.errnoAfter = true ∧
      WriteCallBoundaryObserved req capture ∧
      CapturedInitializedPrefix capture ∧
      capture.pre = expectedPreWith req blockPresent extentFit callErrno ∧
      capture.pre.bufferBytes = requestBytes req.parsed ∧
      capture.pre.bufferBytes.length = req.len ∧
      capture.pre.callErrno = callErrno ∧
      WriteCallOutcomeObserved req capture ∧
      (∀ (w wOut : Sealean.Extern.World) (v' : Val),
        req.o w "write"
            [.int (req.inputFd : Int), .ptr req.buf req.off,
             .int (req.len : Int)] = some (wOut, v') →
          Sealean.Extern.writePost w
              [.int (req.inputFd : Int), .ptr req.buf req.off,
               .int (req.len : Int)] wOut v' ∧
            ((v' = .int (req.len : Int)) ∨
              (v' = .int (-1) ∧
                wOut.errno = some Sealean.Extern.Errno.eio))) ∧
      runUnit req.ctx
          (writeCallFaultOracle req.o req.inputFd req.buf req.off req.len)
          "idmapping" "write_mapping" req.fuel req.stVerify
          [.int (req.inputFd : Int), .int (req.parsed.length : Int),
           req.mapsPtr, req.mapFile, .int (req.uid : Int)] = .error .invalidCast := by
  obtain ⟨hans, hdec, hcaller, hreach, hptr, hfdBound, hlenBound, hlenEq⟩ := hreal
  obtain ⟨stEnd, vEnd, blockPresent, extentFit, callErrno, outcome,
    hrun, hlog, hgate, hfault⟩ := hreach
  let capture : CapturedWriteCall :=
    expectedCaptureWith req blockPresent extentFit callErrno outcome
  refine ⟨stEnd, vEnd, blockPresent, extentFit, callErrno, outcome,
    hrun, hlog, hgate, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfault⟩
  · refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_, ?_⟩
    · exact hlenEq
    · exact hlenEq.symm
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hptr⟩
  · rfl
  · rfl
  · rfl
  · exact hlenEq.symm
  · rfl
  · have ho := writeCallOutcomeValidB_iff.mp hgate
    simpa only [WriteCallOutcomeObserved, capture, expectedCaptureWith, expectedPreWith] using ho
  · intro w wOut v' hcall
    have hpost := writeCall_captured_post (o := req.o)
      (capture := capture) hcontract (by simpa [capture, expectedCaptureWith] using hcall)
    simpa [capture, expectedCaptureWith] using hpost

theorem pinned_write_request_decode_authorized
    {req : PinnedWriteRequest} {v : Verifier} {ans : BackendAnswers}
    (hreal : PinnedWriteRequestRealizes req v ans) :
    parseRows req.is = some req.parsed ∧
      ParsedMappingArray req.stVerify req.is req.mapsPtr req.parsed ∧
      cVerifyRangesWith ans v.snap.uid (RowsToC req.parsed) = true ∧
      decode (requestBytes req.parsed) = some (RowsToC req.parsed) ∧
      ∀ c ∈ RowsToC req.parsed, Authorized v.rows v.snap (MapRange.ofC c) := by
  obtain ⟨hans, hdec, hcaller, hreach, hptr, hfdBound, hlenBound, hlenEq⟩ := hreal
  refine ⟨req.shared.1, req.sharedVerify, hdec, requestBytes_decode req.parsed, ?_⟩
  intro c hc
  have hrc := (cVerifyRangesWith_true_iff ans v.snap.uid
    (RowsToC req.parsed)).mp hdec c hc
  exact cVerifyRangeWith_accept_authorized hans hrc

theorem pinned_write_request_initialized_prefix
    {req : PinnedWriteRequest} {v : Verifier} {ans : BackendAnswers}
    (hreal : PinnedWriteRequestRealizes req v ans) :
    ∃ (capture : CapturedWriteCall) (blockPresent extentFit : Bool)
      (callErrno : Option Sealean.Extern.Errno),
      capture.pre = expectedPreWith req blockPresent extentFit callErrno ∧
      CapturedInitializedPrefix capture ∧
      capture.pre.bufferBytes = requestBytes req.parsed ∧
      capture.pre.bufferBytes.length = req.len ∧
      req.len = (requestBytes req.parsed).length ∧
      capture.pre.bufBlockPresent = blockPresent ∧
      capture.pre.bufExtentFit = extentFit ∧
      capture.pre.callErrno = callErrno ∧
      (∀ (w : Sealean.Extern.World) (wOut : Sealean.Extern.World)
          (v' : Val) (blk : Alloc),
        observedCapture w req.inputFd req.buf req.off req.len req.mapFile
            req.mapFilePath wOut v' = capture →
        w.mem.blocks req.buf = some blk →
        req.off + req.len ≤ blk.size →
        OutputInitializedPrefix w.mem req.buf req.off req.len ∧
        Mem.InitializedRange w.mem req.buf req.off req.len ∧
        Sealean.Extern.memBytesEq w.mem req.buf req.off (requestBytes req.parsed) ∧
        Sealean.Newuidmap.Bridge.bytesAt w.mem req.buf req.off req.len =
          requestBytes req.parsed) ∧
      (∀ (w : Sealean.Extern.World) (wOut : Sealean.Extern.World) (v' : Val),
        observedCapture w req.inputFd req.buf req.off req.len req.mapFile
            req.mapFilePath wOut v' = capture →
        blockPresent = true → extentFit = true →
        Mem.InitializedRange w.mem req.buf req.off req.len) := by
  obtain ⟨hans, hdec, hcaller, hreach, hptr, hfdBound, hlenBound, hlenEq⟩ := hreal
  obtain ⟨stEnd, vEnd, blockPresent, extentFit, callErrno, outcome,
    hrun, hlog, hgate, hfault⟩ := hreach
  let capture : CapturedWriteCall :=
    expectedCaptureWith req blockPresent extentFit callErrno outcome
  refine ⟨capture, blockPresent, extentFit, callErrno, rfl, rfl, rfl, ?_,
    hlenEq, rfl, rfl, rfl, ?_, ?_⟩
  · exact hlenEq.symm
  · intro w wOut v' blk hobs hblk hfit
    have hpreEq : observedPre w req.inputFd req.buf req.off req.len
        req.mapFile req.mapFilePath = expectedPreWith req blockPresent extentFit callErrno := by
      have hpre := congrArg CapturedWriteCall.pre hobs
      simpa [observedCapture, capture, expectedCaptureWith] using hpre
    have hmem := capturedPre_mem_equiv hpreEq
    have hinit : (expectedPreWith req blockPresent extentFit callErrno).bufferInitialized = true := rfl
    have hblkFit := hmem.2.2.1.mpr ⟨blk, hblk, hfit⟩
    have hbp : (expectedPreWith req blockPresent extentFit callErrno).bufBlockPresent = true :=
      hblkFit.1
    have hef : (expectedPreWith req blockPresent extentFit callErrno).bufExtentFit = true :=
      hblkFit.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hmem.1.mp hinit
    · exact hmem.2.2.2 hinit hbp hef
    · exact (hmem.2.1 hinit).1
    · exact (hmem.2.1 hinit).2
  · intro w wOut v' hobs hbp hef
    have hpreEq : observedPre w req.inputFd req.buf req.off req.len
        req.mapFile req.mapFilePath = expectedPreWith req blockPresent extentFit callErrno := by
      have hpre := congrArg CapturedWriteCall.pre hobs
      simpa [observedCapture, capture, expectedCaptureWith] using hpre
    have hmem := capturedPre_mem_equiv hpreEq
    exact hmem.2.2.2 rfl
      (by simpa [expectedPreWith] using hbp)
      (by simpa [expectedPreWith] using hef)

/-! ## Refusal and allocation corollaries -/

theorem pinned_verify_refusal_no_request
    {v : Verifier} {ans : BackendAnswers} {is : List RowInputs}
    {rs : List ParsedRow} {ranges argc : Int} {m : Mem} {steps : List WriteStep}
    (hparse : parseRows is = some rs) (hans : BackendAgrees v ans)
    (hdec : cVerifyRangesWith ans v.snap.uid (RowsToC rs) = false)
    (hlo : 0 ≤ ranges) (hlen : is.length = ranges.toNat)
    (hargc : ranges * 3 = argc) :
    verifyInputs v is = none ∧
      newuidmapWrite v is m = .rejected ∧
      ¬ WriteResult.IsRequest (newuidmapWrite v is m) ∧
      cPilotFlow v ranges argc is true m steps = .noRequest := by
  obtain ⟨hflow, hvi, hrej, hnot⟩ :=
    flow_auth_reject (v := v) (ans := ans) (is := is) (rs := rs)
      hparse hans hdec hlo hlen hargc m steps
  exact ⟨hvi, hrej, hnot, hflow⟩

theorem pinned_refusal_excludes_realization
    {req : PinnedWriteRequest} {v : Verifier} {ans : BackendAnswers}
    (hreal : PinnedWriteRequestRealizes req v ans)
    (hrej : cVerifyRangesWith ans v.snap.uid (RowsToC req.parsed) = false) :
    False := by
  obtain ⟨hans, hdec, hcaller, hreach, hptr, hfdBound, hlenBound, hlenEq⟩ := hreal
  rw [hrej] at hdec
  cases hdec

theorem pinned_refusal_no_realized_request
    {req : PinnedWriteRequest} {v : Verifier} {ans : BackendAnswers}
    (hrej : cVerifyRangesWith ans v.snap.uid (RowsToC req.parsed) = false) :
    ¬ PinnedWriteRequestRealizes req v ans := by
  intro hreal
  exact pinned_refusal_excludes_realization hreal hrej

theorem pinned_no_call_no_reach {req : PinnedWriteRequest}
    (hnc : PinnedWriteMappingNoCall req.ctx req.o req.fuel req.stVerify
      req.inputFd req.buf req.off req.len
      [.int (req.inputFd : Int), .int (req.parsed.length : Int),
       req.mapsPtr, req.mapFile, .int (req.uid : Int)]) :
    ¬ PinnedWriteMappingReach req := by
  intro hreach
  obtain ⟨stEnd, vEnd, blockPresent, extentFit, callErrno, outcome,
    hrun, hlog, hgate, hfault⟩ := hreach
  exact hnc .invalidCast hfault rfl

theorem pinned_parse_refusal_no_request
    {v : Verifier} {is : List RowInputs} {ranges argc : Int}
    {m : Mem} {steps : List WriteStep}
    (hparse : parseRows is = none) (hlo : 0 ≤ ranges)
    (hlen : is.length = ranges.toNat) (hargc : ranges * 3 = argc) :
    verifyInputs v is = none ∧
      newuidmapWrite v is m = .rejected ∧
      ¬ WriteResult.IsRequest (newuidmapWrite v is m) ∧
      cPilotFlow v ranges argc is true m steps = .noRequest := by
  obtain ⟨hflow, hvi, hrej, hnot⟩ :=
    flow_parse_reject (v := v) (is := is) hlo hlen hargc hparse m steps
  exact ⟨hvi, hrej, hnot, hflow⟩

theorem pinned_parse_refusal_no_boundary
    {req : PinnedWriteRequest} {v : Verifier} {ans : BackendAnswers}
    (hreal : PinnedWriteRequestRealizes req v ans)
    (hparse : parseRows req.is = none) : False := by
  have hsome := req.shared.1
  rw [hparse] at hsome
  cases hsome

theorem pinned_parse_refusal_no_realized_request
    {req : PinnedWriteRequest} {v : Verifier} {ans : BackendAnswers}
    (hparse : parseRows req.is = none) :
    ¬ PinnedWriteRequestRealizes req v ans := by
  intro hreal
  exact pinned_parse_refusal_no_boundary hreal hparse

theorem pinned_allocation_failure_no_request
    {v : Verifier} {ans : BackendAnswers} {is : List RowInputs}
    {rs : List ParsedRow} {ranges argc : Int} {m : Mem} {steps : List WriteStep}
    (hparse : parseRows is = some rs) (hans : BackendAgrees v ans)
    (hdec : cVerifyRangesWith ans v.snap.uid (RowsToC rs) = true)
    (hlo : 0 ≤ ranges) (hlen : is.length = ranges.toNat)
    (hargc : ranges * 3 = argc) (hm : Mem.nextFresh m = false) :
    verifyInputs v is = some rs ∧
      newuidmapWrite v is m = .allocFailure ∧
      XmallocExit [.int ((bufSize (RowsToC rs).length : Int))] m ∧
      ¬ WriteResult.IsRequest (newuidmapWrite v is m) ∧
      cPilotFlow v ranges argc is true m steps = .allocFailure := by
  have hrows := (flow_verify_of_decision hans hdec).2
  have hvi : verifyInputs v is = some rs := by
    simp [verifyInputs, hparse, hrows]
  obtain ⟨hflow, hrej, hx, hnot⟩ :=
    flow_buffer_alloc_failure (v := v) (ans := ans) (is := is) (rs := rs)
      hparse hans hdec hlo hlen hargc hm steps
  exact ⟨hvi, hrej, hx, hnot, hflow⟩

theorem pinned_row_allocation_refusal_no_request
    {v : Verifier} {is : List RowInputs} {ranges argc : Int}
    {m : Mem} {steps : List WriteStep} :
    cGetMapRanges ranges argc is false = none ∧
      cPilotFlow v ranges argc is false m steps = .noRequest := by
  exact flow_row_alloc_reject (v := v) (is := is) (ranges := ranges)
    (argc := argc) m steps

/-! ## Termination/fault-freedom -/

theorem pinned_request_fault_free (req : PinnedWriteRequest) :
    (∃ st' v', runUnit req.ctx req.o "idmapping" "get_map_ranges" req.fuel
        req.st0 req.args0 = .ok (st', v')) ∧
    (∃ st' v', runUnit req.ctx req.o "newuidmap" "verify_ranges" req.fuel
        req.stMap [req.pw, .int (req.parsed.length : Int), req.mapsPtr] =
          .ok (st', v')) := by
  exact ⟨⟨req.stMap, req.mapsPtr, req.mapStage⟩,
    ⟨req.stVerify, .undef, req.verifyStage⟩⟩

theorem witness_fuel_bound :
    witnessFuel = 1024 ∧
      ∃ st' : WState,
        runProgram witnessCtx witnessOracle "d2Witness" witnessFuel
          witnessState witnessEntryArgs = .ok (st', .int 0) ∧
        st'.world.files witnessMapPathBytes = witnessRowBytes := by
  exact ⟨rfl, witness_continuous⟩

/-! ## Pinned exit facts -/

theorem pinned_exit_no_target_write
    {ctx : ExecCtx} {o : ExternOracle} {fuel : Nat} {unit entry : String}
    {st : WState} {args : List Val} {fd : Nat} {buf : Block}
    {off : Offset} {len : Nat}
    (hrun : ∃ e : Fault,
      runUnit ctx (writeCallFaultOracle o fd buf off len) unit entry fuel st args =
        .error e ∧ e ≠ .invalidCast) :
    PinnedRunNoTargetWrite ctx o fuel unit entry st args fd buf off len := by
  intro e' he'
  obtain ⟨e, he, hne⟩ := hrun
  rw [he] at he'
  cases he'
  exact hne

theorem pinned_ok_no_target_write
    {ctx : ExecCtx} {o : ExternOracle} {fuel : Nat} {unit entry : String}
    {st : WState} {args : List Val} {fd : Nat} {buf : Block}
    {off : Offset} {len : Nat} {st' : WState} {v' : Val}
    (hrun : runUnit ctx (writeCallFaultOracle o fd buf off len)
      unit entry fuel st args = .ok (st', v')) :
    PinnedRunNoTargetWrite ctx o fuel unit entry st args fd buf off len := by
  intro e' he'
  rw [hrun] at he'
  simp at he'

/-! ## Concrete witness helpers -/

private def witnessReqFastRefsOf (units : List TypedUnit) : List FuncRef :=
  let rec go (i : Nat) : List (String × TFunc) → List FuncRef
    | [] => []
    | (unit, f) :: rest =>
        { name := f.name, unit := unit, ret := f.ret, params := f.params,
          variadic := f.variadic, body := f.body, static := f.static,
          addr := (.ptr (funcBlockBase + i) 0) } :: go (i + 1) rest
  go 0 (units.flatMap (fun u => u.funcs.map (fun f => (u.unit, f))))

private def witnessReqFastCtx : ExecCtx :=
  { witnessCtx with funcTable := witnessReqFastRefsOf (pinnedUnits ++ [witnessUnit]) }

private theorem witnessCtx_eq_reqFast : witnessCtx = witnessReqFastCtx := by
  rfl

private def witnessCallBuf : Block := 58

private def witnessCapturePre : CapturedPre :=
  { bufferInitialized := true, bufferBytes := witnessRowBytes,
    bufBlockPresent := true, bufExtentFit := true,
    fdPresent := true, fdPath := witnessMapPathBytes,
    mapFileCString := true, callErrno := some Sealean.Extern.Errno.enoent }

private def witnessSuccessCapture : CapturedWriteCall :=
  { fd := 0, buf := witnessCallBuf, off := 0,
    len := (requestBytes [witnessBridgeParsedRow]).length,
    mapFile := .ptr witnessMapPathBlock 0, mapFilePath := witnessMapPathBytes,
    pre := witnessCapturePre,
    outcome := { result := .int (witnessRowBytes.length : Int), errnoAfter := some Sealean.Extern.Errno.enoent } }

private theorem witness_requestBytes_eq :
    requestBytes [witnessBridgeParsedRow] = witnessRowBytes := by
  simpa [requestBytes, RowsToC, ParsedRow.toC, witnessBridgeParsedRow, witnessBridgeRow]
    using witness_row_encoding.2.1

private theorem witness_rowBytes_length :
    witnessRowBytes.length = (requestBytes [witnessBridgeParsedRow]).length := by
  rw [witness_requestBytes_eq]

private theorem witness_reach_data :
    ∃ (stMap stVerify stEnd : WState) (mapsPtr : Val) (mapsBlk : Block)
      (vEnd : Val) (eAlloc : Fault),
      runUnit witnessCtx witnessOracle "idmapping" "get_map_ranges" witnessFuel
          witnessState [.int 1, .int 3, .ptr witnessArgvBlock 0] =
            .ok (stMap, mapsPtr) ∧
      mapsPtr = .ptr mapsBlk 0 ∧
      loadScalar stMap.obj { block := mapsBlk, off := 0 } .u64 =
        .ok (.int (witnessRowUpper : Int)) ∧
      loadScalar stMap.obj { block := mapsBlk, off := 8 } .u64 =
        .ok (.int (witnessRowLower : Int)) ∧
      loadScalar stMap.obj { block := mapsBlk, off := 16 } .u64 =
        .ok (.int (witnessRowCount : Int)) ∧
      loadScalar stMap.obj { block := witnessPwBlock, off := 16 } .u32 =
        .ok (.int (witnessPwUid : Int)) ∧
      runUnit witnessCtx witnessOracle "newuidmap" "verify_ranges" witnessFuel
          stMap [.ptr witnessPwBlock 0, .int 1, mapsPtr] =
            .ok (stVerify, .undef) ∧
      loadScalar stVerify.obj { block := mapsBlk, off := 0 } .u64 =
        .ok (.int (witnessRowUpper : Int)) ∧
      loadScalar stVerify.obj { block := mapsBlk, off := 8 } .u64 =
        .ok (.int (witnessRowLower : Int)) ∧
      loadScalar stVerify.obj { block := mapsBlk, off := 16 } .u64 =
        .ok (.int (witnessRowCount : Int)) ∧
      runUnit witnessCtx
          (writeCallCaptureOracle witnessOracle 0 witnessCallBuf 0
            (requestBytes [witnessBridgeParsedRow]).length
            (.ptr witnessMapPathBlock 0) witnessMapPathBytes)
          "idmapping" "write_mapping" witnessFuel stVerify
          [.int 0, .int 1, mapsPtr, .ptr witnessMapPathBlock 0,
           .int (witnessPwUid : Int)] = .ok (stEnd, vEnd) ∧
      stEnd.world.log = writeCallCaptureEntries witnessSuccessCapture ++
        stVerify.world.log ∧
      runUnit witnessCtx
          (writeCallFaultOracle witnessOracle 0 witnessCallBuf 0
            (requestBytes [witnessBridgeParsedRow]).length)
          "idmapping" "write_mapping" witnessFuel stVerify
          [.int 0, .int 1, mapsPtr, .ptr witnessMapPathBlock 0,
           .int (witnessPwUid : Int)] = .error .invalidCast ∧
      runUnit witnessCtx
          (writeCallFaultOracle (writeAllocFailOracle witnessOracle) 0
            witnessCallBuf 0 (requestBytes [witnessBridgeParsedRow]).length)
          "idmapping" "write_mapping" witnessFuel stVerify
          [.int 0, .int 1, mapsPtr, .ptr witnessMapPathBlock 0,
           .int (witnessPwUid : Int)] = .error eAlloc ∧
      eAlloc ≠ .invalidCast := by
  rw [witnessCtx_eq_reqFast]
  simp only [witness_requestBytes_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (try rfl)
  decide

private theorem firstRow_none_aux {u : Nat} {p : Delegation → Prop}
    [DecidablePred p] {hp : ∀ d, p d → InRange d.start d.count u}
    {rows : List Delegation} (h : ∀ e ∈ rows, ¬ p e) :
    firstRow u p hp rows = none := by
  revert h
  induction rows with
  | nil =>
      intro _
      rfl
  | cons d ds ih =>
      intro h
      have hd : ¬ p d := h d (by simp)
      have hds : ∀ e ∈ ds, ¬ p e := fun e he => h e (by simp [he])
      simp only [firstRow]
      rw [dite_eq_right hd, ih hds]

private theorem witness_shared_mapRows (st : WState) (mapsPtr : Val) (mapsBlk : Block)
    (hptr : mapsPtr = .ptr mapsBlk 0)
    (h0 : loadScalar st.obj { block := mapsBlk, off := 0 } .u64 =
      .ok (.int (witnessRowUpper : Int)))
    (h8 : loadScalar st.obj { block := mapsBlk, off := 8 } .u64 =
      .ok (.int (witnessRowLower : Int)))
    (h16 : loadScalar st.obj { block := mapsBlk, off := 16 } .u64 =
      .ok (.int (witnessRowCount : Int))) :
    MappingArrayRows st mapsPtr (RowsToC [witnessBridgeParsedRow]) := by
  refine ⟨mapsBlk, 0, hptr, ?_⟩
  intro i hi
  have hi0 : i = 0 := by
    simp [RowsToC, ParsedRow.toC] at hi
    omega
  subst hi0
  have hget0 : (RowsToC [witnessBridgeParsedRow]).getD 0 ⟨0, 0, 0⟩ = witnessBridgeRow := by
    simp [RowsToC, ParsedRow.toC, witnessBridgeParsedRow, witnessBridgeRow]
  change loadScalar st.obj { block := mapsBlk, off := 0 } .u64 =
      .ok (.int (witnessBridgeRow.upper : Int)) ∧
    loadScalar st.obj { block := mapsBlk, off := 8 } .u64 =
      .ok (.int (witnessBridgeRow.lower : Int)) ∧
    loadScalar st.obj { block := mapsBlk, off := 16 } .u64 =
      .ok (.int (witnessBridgeRow.count : Int))
  refine ⟨?_, ?_, ?_⟩
  · simpa [witnessBridgeRow] using h0
  · simpa [witnessBridgeRow] using h8
  · simpa [witnessBridgeRow] using h16

private def witnessGrantRows : List Delegation := [aliceRow 100000 1]

private def witnessGrantFile : FileBackend where
  hasRange := fun owner start count =>
    decide (owner = "alice" ∧ start = 100000 ∧ count = 1)
  rows := witnessGrantRows

private theorem witnessGrantFile_sound : witnessGrantFile.Sound alice := by
  intro owner start count howner hpos u hu
  simp only [witnessGrantFile] at hpos
  have h := of_decide_eq_true hpos
  obtain ⟨-, rfl, rfl⟩ := h
  have hmem : aliceRow 100000 1 ∈ witnessGrantRows := by
    change aliceRow 100000 1 ∈ ([aliceRow 100000 1] : List Delegation)
    exact List.mem_cons_self ..
  refine ⟨aliceRow 100000 1, hmem, ?_, hu⟩
  decide

private def witnessGrantVerifier : Verifier where
  snap := alice
  nss := none
  file := witnessGrantFile
  owner := "alice"
  rows := witnessGrantRows
  sound := by
    intro start count hpos
    have hpos' : witnessGrantFile.hasRange "alice" start count = true := by
      simpa [haveSubUids] using hpos
    exact witnessGrantFile_sound "alice" start count (by decide) hpos'

private def witnessGrantAnswer : BackendAnswers :=
  fun start count => haveSubUids witnessGrantVerifier.nss witnessGrantVerifier.file
    witnessGrantVerifier.owner start count

private theorem witnessGrant_backendAgrees :
    BackendAgrees witnessGrantVerifier witnessGrantAnswer :=
  fun _ _ => rfl

private theorem witnessGrant_verifyRows :
    cVerifyRangesWith witnessGrantAnswer witnessGrantVerifier.snap.uid
      (RowsToC [witnessBridgeParsedRow]) = true := by
  rw [cVerifyRangesWith_true_iff]
  intro r hr
  simp only [RowsToC, List.map_cons, List.map_nil, List.mem_singleton] at hr
  subst r
  simp only [cVerifyRangeWith, witnessGrantAnswer, witnessGrantVerifier, witnessGrantFile,
    haveSubUids, ParsedRow.toC, witnessBridgeParsedRow, witnessRowUpper,
    witnessRowLower, witnessRowCount, alice]
  decide

theorem pinned_refusal_exit_no_write :
    (∃ e : Fault,
      runUnit witnessCtx
        (writeCallFaultOracle witnessOracle 0 witnessCallBuf 0
          (requestBytes [witnessBridgeParsedRow]).length)
        "newuidmap" "verify_ranges" witnessFuel witnessState
        [.ptr witnessPwBlock 0, .int 1, .ptr witnessRefusalRangeBlock 0] =
          .error e ∧ e ≠ .invalidCast) ∧
    PinnedRunNoTargetWrite witnessCtx witnessOracle witnessFuel
      "newuidmap" "verify_ranges" witnessState
      [.ptr witnessPwBlock 0, .int 1, .ptr witnessRefusalRangeBlock 0]
      0 witnessCallBuf 0 (requestBytes [witnessBridgeParsedRow]).length := by
  have hfault : ∃ e : Fault,
      runUnit witnessCtx
        (writeCallFaultOracle witnessOracle 0 witnessCallBuf 0
          (requestBytes [witnessBridgeParsedRow]).length)
        "newuidmap" "verify_ranges" witnessFuel witnessState
        [.ptr witnessPwBlock 0, .int 1, .ptr witnessRefusalRangeBlock 0] =
          .error e ∧ e ≠ .invalidCast := by
    rw [witnessCtx_eq_reqFast]
    refine ⟨_, rfl, by decide⟩
  exact ⟨hfault, pinned_exit_no_target_write hfault⟩

theorem pinned_allocation_exit_no_write :
    ∃ (stMap stVerify : WState) (mapsPtr : Val) (e : Fault),
      runUnit witnessCtx witnessOracle "idmapping" "get_map_ranges" witnessFuel
          witnessState [.int 1, .int 3, .ptr witnessArgvBlock 0] =
            .ok (stMap, mapsPtr) ∧
      runUnit witnessCtx witnessOracle "newuidmap" "verify_ranges" witnessFuel
          stMap [.ptr witnessPwBlock 0, .int 1, mapsPtr] =
            .ok (stVerify, .undef) ∧
      runUnit witnessCtx
          (writeCallFaultOracle (writeAllocFailOracle witnessOracle) 0
            witnessCallBuf 0 (requestBytes [witnessBridgeParsedRow]).length)
          "idmapping" "write_mapping" witnessFuel stVerify
          [.int 0, .int 1, mapsPtr, .ptr witnessMapPathBlock 0,
           .int (witnessPwUid : Int)] = .error e ∧
      e ≠ .invalidCast ∧
      PinnedWriteMappingNoCall witnessCtx (writeAllocFailOracle witnessOracle)
        witnessFuel stVerify 0 witnessCallBuf 0
        (requestBytes [witnessBridgeParsedRow]).length
        [.int 0, .int 1, mapsPtr, .ptr witnessMapPathBlock 0,
         .int (witnessPwUid : Int)] := by
  obtain ⟨stMap, stVerify, stEnd, mapsPtr, mapsBlk, vEnd,
    eAlloc, hget, hmaps, hm0, hm8, hm16, hpasswd, hverify, hv0, hv8, hv16,
    hsuccrun, hsuccLog, hsentinel, hallocErr, hallocNe⟩ :=
    witness_reach_data
  refine ⟨stMap, stVerify, mapsPtr, eAlloc, hget, hverify, hallocErr, hallocNe, ?_⟩
  simpa [PinnedWriteMappingNoCall] using
    (pinned_exit_no_target_write ⟨eAlloc, hallocErr, hallocNe⟩)

theorem witness_get_map_ranges_alloc_refusal :
    ∃ (e : Fault),
      runUnit witnessCtx
          (writeCallFaultOracle (writeAllocFailOracle witnessOracle) 0
            witnessCallBuf 0 (requestBytes [witnessBridgeParsedRow]).length)
          "idmapping" "get_map_ranges" witnessFuel witnessState
          [.int 1, .int 3, .ptr witnessArgvBlock 0] = .error e ∧
      e ≠ .invalidCast ∧
      PinnedRunNoTargetWrite witnessCtx (writeAllocFailOracle witnessOracle)
        witnessFuel "idmapping" "get_map_ranges" witnessState
        [.int 1, .int 3, .ptr witnessArgvBlock 0]
        0 witnessCallBuf 0 (requestBytes [witnessBridgeParsedRow]).length := by
  have hfault : ∃ e : Fault,
      runUnit witnessCtx
          (writeCallFaultOracle (writeAllocFailOracle witnessOracle) 0
            witnessCallBuf 0 (requestBytes [witnessBridgeParsedRow]).length)
          "idmapping" "get_map_ranges" witnessFuel witnessState
          [.int 1, .int 3, .ptr witnessArgvBlock 0] = .error e ∧
        e ≠ .invalidCast := by
    rw [witnessCtx_eq_reqFast]
    refine ⟨_, rfl, by decide⟩
  obtain ⟨e, he, hne⟩ := hfault
  exact ⟨e, he, hne, pinned_exit_no_target_write ⟨e, he, hne⟩⟩

theorem pinned_write_request_witness :
    ∃ (req : PinnedWriteRequest) (v : Verifier) (ans : BackendAnswers)
      (capture : CapturedWriteCall),
      req.ctx = witnessCtx ∧ req.o = witnessOracle ∧
      req.st0 = witnessState ∧
      req.args0 = [.int 1, .int 3, .ptr witnessArgvBlock 0] ∧
      req.ranges = 1 ∧ req.argc = 3 ∧ req.argvBlk = witnessArgvBlock ∧
      req.is = [witnessGrantInputs] ∧
      req.parsed = [witnessBridgeParsedRow] ∧
      req.inputFd = 0 ∧ req.mapFile = .ptr witnessMapPathBlock 0 ∧
      req.mapFilePath = witnessMapPathBytes ∧
      req.len = (requestBytes [witnessBridgeParsedRow]).length ∧
      PinnedWriteRequestRealizes req v ans ∧
      capture.fd = 0 ∧ capture.buf = witnessCallBuf ∧
      capture.off = 0 ∧ capture.len = req.len ∧
      capture.mapFile = .ptr witnessMapPathBlock 0 ∧
      capture.mapFilePath = witnessMapPathBytes ∧
      capture.pre = expectedPreWith req true true capture.pre.callErrno ∧
      capture.pre.bufBlockPresent = true ∧
      capture.pre.bufExtentFit = true ∧
      capture.pre.bufferInitialized = true ∧
      capture.pre.bufferBytes = witnessRowBytes ∧
      capture.pre.bufferBytes.length = req.len ∧
      capture.pre.fdPresent = true ∧
      capture.pre.fdPath = witnessMapPathBytes ∧
      capture.pre.mapFileCString = true ∧
      capture.outcome.result = .int (req.len : Int) ∧
      capture.outcome.errnoAfter = capture.pre.callErrno ∧
      (writeCallCaptureEntries capture).length = 9 ∧
      writeCallOutcomeValidB req.len capture.outcome.result
          capture.outcome.errnoAfter = true ∧
      WriteCallOutcomeObserved req capture ∧
      WriteCallBoundaryObserved req capture ∧
      CapturedInitializedPrefix capture ∧
      CapturedMapFileTargetBound capture 0 (.ptr witnessMapPathBlock 0)
        witnessMapPathBytes ∧
      WriteOracleContract witnessOracle ∧
      WitnessOracleContract witnessOracle ∧
      FormatterOracleContract witnessBridgeRow witnessOracle ∧
      decode (requestBytes [witnessBridgeParsedRow]) = some [witnessBridgeRow] ∧
      ∀ c ∈ RowsToC [witnessBridgeParsedRow],
        Authorized v.rows v.snap (MapRange.ofC c) := by
  obtain ⟨stMap0, stVerify0, stEnd0, mapsPtr, mapsBlk, vEnd0,
    eAlloc, hget, hmaps, hm0, hm8, hm16, hpasswd, hverify,
    hv0, hv8, hv16, hsuccrun, hsuccLog, hsentinel,
    hallocErr, hallocNe⟩ := witness_reach_data
  have hparseRows : parseRows [witnessGrantInputs] = some [witnessBridgeParsedRow] := by
    decide
  let req : PinnedWriteRequest :=
    { ctx := witnessCtx
      o := witnessOracle
      fuel := witnessFuel
      st0 := witnessState
      args0 := [.int 1, .int 3, .ptr witnessArgvBlock 0]
      ranges := 1
      argc := 3
      argvBlk := witnessArgvBlock
      pw := .ptr witnessPwBlock 0
      uid := witnessPwUid
      is := [witnessGrantInputs]
      parsed := [witnessBridgeParsedRow]
      stMap := stMap0
      stVerify := stVerify0
      mapsPtr := mapsPtr
      mapFile := .ptr witnessMapPathBlock 0
      mapFilePath := witnessMapPathBytes
      inputFd := 0
      buf := witnessCallBuf
      off := 0
      len := (requestBytes [witnessBridgeParsedRow]).length
      entryShape := by
        refine ⟨by decide, by decide, by decide, by decide⟩
      args0Shape := rfl
      mapStage := hget
      shared := ⟨hparseRows,
        witness_shared_mapRows stMap0 mapsPtr mapsBlk hmaps hm0 hm8 hm16⟩
      verifyStage := hverify
      sharedVerify := ⟨hparseRows,
        witness_shared_mapRows stVerify0 mapsPtr mapsBlk hmaps hv0 hv8 hv16⟩ }
  let capture : CapturedWriteCall :=
    expectedCaptureWith req true true (some Sealean.Extern.Errno.enoent)
      witnessSuccessCapture.outcome
  have hcapEq : witnessSuccessCapture = capture := by
    simp [capture, expectedCaptureWith, expectedPreWith, req,
      witnessSuccessCapture, witnessCapturePre, witness_requestBytes_eq]
  have hlogCapture : stEnd0.world.log =
      writeCallCaptureEntries capture ++ stVerify0.world.log := by
    rw [hsuccLog, hcapEq]
  have hreach : PinnedWriteMappingReach req := by
    refine ⟨stEnd0, vEnd0, true, true, some Sealean.Extern.Errno.enoent,
      witnessSuccessCapture.outcome, ?_, ?_, ?_, ?_⟩
    · simpa [req] using hsuccrun
    · exact hlogCapture
    · have hgate : writeCallOutcomeValidB req.len
          witnessSuccessCapture.outcome.result
          witnessSuccessCapture.outcome.errnoAfter = true := by
        simp [req, witnessSuccessCapture, writeCallOutcomeValidB,
          witness_rowBytes_length]
      simpa [capture, expectedCaptureWith, req] using hgate
    · simpa [req] using hsentinel
  have hcaller : CallerBound req witnessGrantVerifier := by
    refine ⟨rfl, witnessPwBlock, 0, rfl, ?_⟩
    simpa [req, witnessGrantVerifier, alice, witnessPwUid] using hpasswd
  have hreal : PinnedWriteRequestRealizes req witnessGrantVerifier witnessGrantAnswer := by
    refine ⟨witnessGrant_backendAgrees, ?_, hcaller, hreach, ?_, ?_, ?_, rfl⟩
    · simpa [req, RowsToC, ParsedRow.toC] using witnessGrant_verifyRows
    · exact ⟨witnessMapPathBlock, 0, rfl⟩
    · simpa [req] using (show (0 : Nat) < 2 ^ 64 by decide)
    · have h14 : (requestBytes [witnessBridgeParsedRow]).length = 14 := by
        rw [witness_requestBytes_eq]
        decide
      simpa [req, h14] using (show (14 : Nat) < 2 ^ 64 by decide)
  have hwritePost : WriteOracleContract witnessOracle := by
    rcases witnessOracle_realizes with
      ⟨_, _, _, _, _, _, _, hwrite, _, _, _, _, _, _, _, _⟩
    intro w args w' v h
    exact hwrite w args w' v h
  have hdecode : decode (requestBytes [witnessBridgeParsedRow]) =
      some [witnessBridgeRow] := by
    rw [witness_requestBytes_eq]
    exact witness_row_encoding.2.2.1
  have hauth : ∀ c ∈ RowsToC [witnessBridgeParsedRow],
      Authorized witnessGrantVerifier.rows witnessGrantVerifier.snap (MapRange.ofC c) := by
    intro c hc
    have hrc := (cVerifyRangesWith_true_iff witnessGrantAnswer
      witnessGrantVerifier.snap.uid (RowsToC [witnessBridgeParsedRow])).mp
      witnessGrant_verifyRows c hc
    exact cVerifyRangeWith_accept_authorized witnessGrant_backendAgrees hrc
  have preBytes : capture.pre.bufferBytes = witnessRowBytes := by
    simpa [capture, expectedCaptureWith, expectedPreWith, req] using witness_requestBytes_eq
  have houtResult : capture.outcome.result = .int (req.len : Int) := by
    simp [capture, expectedCaptureWith, req, witnessSuccessCapture,
      witness_rowBytes_length]
  have hgate : writeCallOutcomeValidB req.len capture.outcome.result
      capture.outcome.errnoAfter = true := by
    simp [capture, expectedCaptureWith, req, witnessSuccessCapture,
      writeCallOutcomeValidB, witness_rowBytes_length]
  have houtObserved : WriteCallOutcomeObserved req capture := by
    left
    exact houtResult
  have hboundary : WriteCallBoundaryObserved req capture := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    exact ⟨witnessMapPathBlock, 0, rfl⟩
  have hcapturedBound : CapturedMapFileTargetBound capture 0
      (.ptr witnessMapPathBlock 0) witnessMapPathBytes := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    exact ⟨witnessMapPathBlock, 0, rfl⟩
  refine ⟨req, witnessGrantVerifier, witnessGrantAnswer, capture,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hreal,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, preBytes, rfl, rfl, rfl,
    rfl, houtResult, rfl, writeCallCaptureEntries_length capture, hgate,
    houtObserved, hboundary, rfl, hcapturedBound, hwritePost,
    witnessOracle_realizes, witnessOracle_formatterContract, hdecode, hauth⟩

theorem pinned_selfmap_witness :
    (∃ st' : WState,
      runUnit witnessCtx witnessOracle "newuidmap" "verify_range" witnessFuel
        witnessState [.ptr witnessPwBlock 0, .ptr witnessSelfmapRangeBlock 0] =
          .ok (st', .int 1)) ∧
    (∃ (buf : Block) (m' : Mem),
      newuidmapWrite pilotTwoRow [selfMapInputs] Mem.empty =
          .request [⟨1000, 1000, 1⟩] buf m' ∧
      BytesAt m' buf 0 (requestBytes [⟨1000, 1000, 1⟩]) ∧
      Mem.InitializedRange m' buf 0 (requestBytes [⟨1000, 1000, 1⟩]).length ∧
      decode (requestBytes [⟨1000, 1000, 1⟩]) = some [⟨1000, 1000, 1⟩] ∧
      Authorized pilotTwoRow.rows pilotTwoRow.snap (MapRange.ofC ⟨1000, 1000, 1⟩)) := by
  obtain ⟨st', hrun, -⟩ := selfmap_branch_reachable
  refine ⟨⟨st', hrun⟩, ?_⟩
  obtain ⟨buf, m', hreq, hbytes, hdec, -, -, -, -, -⟩ := pilot_selfmap_request
  obtain ⟨-, -, -, -, hinit, -, hauth⟩ := writeRequest_authorized hreq
  refine ⟨buf, m', hreq, hbytes, hinit, ?_, ?_⟩
  · simpa [RowsToC, ParsedRow.toC] using hdec
  · exact hauth ⟨1000, 1000, 1⟩ (by simp [RowsToC, ParsedRow.toC])

theorem pinned_refusal_witness :
    (∃ st' : WState,
      runUnit witnessCtx witnessOracle "newuidmap" "verify_range" witnessFuel
        witnessState [.ptr witnessPwBlock 0,
          .ptr witnessRefusalRangeBlock 0] = .ok (st', .int 0)) ∧
    parseRows refusalInputs = some [⟨0, 1000, 2⟩] ∧
    verifyInputs pilotTwoRow refusalInputs = none ∧
    (∀ m : Mem,
      newuidmapWrite pilotTwoRow refusalInputs m = .rejected ∧
        ¬ WriteResult.IsRequest
          (newuidmapWrite pilotTwoRow refusalInputs m)) ∧
    (∀ (m : Mem) (steps : List WriteStep),
      cPilotFlow pilotTwoRow 1 3 refusalInputs true m steps = .noRequest) := by
  obtain ⟨st', hrun, -⟩ := verify_range_refusal_reachable
  have hparse : parseRows refusalInputs = some [⟨0, 1000, 2⟩] := by decide
  have h1 : firstRow 1000 (NameHit "alice" 1000) (fun _ d => d.2) coverRows = none := by
    apply firstRow_none_aux
    intro e he
    simp only [coverRows, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> (intro h; exact absurd h.2 (by decide))
  have h2 : firstRow 1000 (UidHit alice 1000) (fun _ d => d.2) coverRows = none := by
    apply firstRow_none_aux
    intro e he
    simp only [coverRows, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> (intro h; exact absurd h.2 (by decide))
  have hL : findRange alice coverRows "alice" 1000 = none := by
    simp only [findRange]
    rw [h1]
    simp [h2]
  have hscan : (FileBackend.scan alice coverRows).hasRange "alice" 1000 2 = false := by
    show haveRange (findRange alice coverRows) "alice" 1000 2 = false
    rw [haveRange_pos (findRange alice coverRows) "alice" 1000 2 (by decide)]
    exact scan_none (findRange alice coverRows) "alice" 1000 1001 (by decide) hL
  have hrow : verifyRange pilotTwoRow ((⟨0, 1000, 2⟩ : ParsedRow).toMap) = false := by
    refine (verifyRange_eq_false_iff _ _).mpr (Or.inr ⟨?_, ?_⟩)
    · rw [show pilotTwoRow.nss = none from rfl,
          show pilotTwoRow.file = FileBackend.scan alice coverRows from rfl,
          show pilotTwoRow.owner = "alice" from rfl, haveSubUids_file]
      exact hscan
    · intro h
      exact absurd h.1 (by decide)
  have hnone : verifyRows pilotTwoRow [⟨0, 1000, 2⟩] = none :=
    verifyRows_none_iff.mpr ⟨⟨0, 1000, 2⟩, by simp, hrow⟩
  have hcheck : cVerifyRanges pilotTwoRow (RowsToC [⟨0, 1000, 2⟩]) = false := by
    rw [verifyRanges_refines, hnone]
    rfl
  have hvi : verifyInputs pilotTwoRow refusalInputs = none := by
    simp [verifyInputs, hparse, hnone]
  have hrej : ∀ m : Mem,
      newuidmapWrite pilotTwoRow refusalInputs m = .rejected ∧
        ¬ WriteResult.IsRequest (newuidmapWrite pilotTwoRow refusalInputs m) := by
    intro m
    exact ⟨newuidmapWrite_rejected hvi m, writeRequest_rejected hvi m⟩
  have hflow : ∀ (m : Mem) (steps : List WriteStep),
      cPilotFlow pilotTwoRow 1 3 refusalInputs true m steps = .noRequest := by
    intro m steps
    exact (cPilotFlow_verifyReject (v := pilotTwoRow) (is := refusalInputs)
      (rs := [⟨0, 1000, 2⟩]) hparse hcheck (by decide) (by decide) (by decide)
      m steps).1
  exact ⟨⟨st', hrun⟩, hparse, hvi, hrej, hflow⟩

end Sealean.Newuidmap.Bridge
