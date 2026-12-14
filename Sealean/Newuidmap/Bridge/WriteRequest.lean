/-
The pinned write-request formalization: one shared parsed mapping-array
relation, the reached `write(2)` call boundary, the output initialized-prefix
invariant, refusal/allocation no-request corollaries, termination/fault freedom,
and concrete nonvacuity witnesses at the pinned execution.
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

/-- The target-handle relation: the map-file argument is a C string with the
expected path bytes, and the input descriptor resolves to that path in the
pre-call descriptor table. -/
def MapFileTargetBound (st : WState) (fd : Nat) (mapFile : Val)
    (path : List UInt8) : Prop :=
  ∃ (b : Block) (o : Offset),
    mapFile = .ptr b o ∧
      Sealean.Extern.CStringAt st.obj.mem b o path ∧
      ∃ e : Sealean.Extern.FdEntry,
        st.world.fds.lookup fd = some e ∧ e.path = path

/-- The entry shape ties the argument row list to the ranges/argc arguments of
the pinned conversion stage and a non-null argv block. -/
def EntryShape (is : List RowInputs) (ranges argc : Int)
    (argvBlk : Block) : Prop :=
  0 ≤ ranges ∧ is.length = ranges.toNat ∧ ranges * 3 = argc ∧ argvBlk ≠ 0

/-- One pinned-flow execution reaching a write request: the prefix pinned stage
equations (conversion and verifier), the shared live-array relation at both the
conversion and verifier/serializer input states, the entry shape, and the
observed call boundary. `write_mapping` completion is deliberately not required:
the request is observed at the boundary before the write result, so a later
`-1`/exit is outside the request conclusion. -/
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
  callState : WState
  entryShape : EntryShape is ranges argc argvBlk
  args0Shape : args0 = [.int ranges, .int argc, .ptr argvBlk 0]
  mapStage : runUnit ctx o "idmapping" "get_map_ranges" fuel st0 args0 =
      .ok (stMap, mapsPtr)
  shared : ParsedMappingArray stMap is mapsPtr parsed
  verifyStage : runUnit ctx o "newuidmap" "verify_ranges" fuel stMap
      [pw, .int (parsed.length : Int), mapsPtr] = .ok (stVerify, .undef)
  sharedVerify : ParsedMappingArray stVerify is mapsPtr parsed
  call : WriteCallObserved o callState inputFd buf off len

/-- Marker placed in `World.log` by the write-boundary probe on the exact
target `write` call. -/
def writeProbeMarker : List UInt8 := [87, 82, 73, 84, 69]

/-- Probe oracle for the pinned serializer stage: only the exact target `write`
call with arguments `[.int fd, .ptr buf off, .int len]` appends
`writeProbeMarker` and returns `len`; every other call delegates to `o` while
preserving the incoming log, and `o`'s log changes are discarded so only the
target call can introduce a marker. -/
def writeProbeOracle (o : ExternOracle) (fd : Nat) (buf : Block)
    (off : Offset) (len : Nat) : ExternOracle :=
  fun w name args =>
    if decide (name = "write" ∧
        args = [.int (fd : Int), .ptr buf off, .int (len : Int)]) then
      some ({ w with log := writeProbeMarker :: w.log }, .int (len : Int))
    else
      match o w name args with
      | some (w', v) => some ({ w' with log := w.log }, v)
      | none => none

/-- Operational reach of the exact target write call from the pinned serializer
stage: running the pinned `write_mapping` unit from `stVerify` under the probe
oracle succeeds and logs exactly one `writeProbeMarker`, proving the pinned
program reaches the call `[.int req.inputFd, .ptr req.buf req.off, .int
req.len]` (the probe returns success regardless of the real write result). -/
def PinnedWriteMappingReach (req : PinnedWriteRequest) : Prop :=
  ∃ (stEnd : WState) (vEnd : Val),
    runUnit req.ctx
      (writeProbeOracle req.o req.inputFd req.buf req.off req.len)
      "idmapping" "write_mapping" req.fuel req.stVerify
      [.int (req.inputFd : Int), .int (req.parsed.length : Int),
       req.mapsPtr, req.mapFile, .int (req.uid : Int)] = .ok (stEnd, vEnd) ∧
    stEnd.world.log = writeProbeMarker :: req.stVerify.world.log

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

/-- Named pinned trace-absence predicate for the allocation exit: no probe
target write call is logged from the serializer stage. This names the absence
condition explicitly; C17's model/transcription allocation corollary does not
derive it from the model heap's `Mem.nextFresh = false`. -/
def PinnedAllocationExitNoWrite (req : PinnedWriteRequest) : Prop :=
  ¬ PinnedWriteMappingReach req

/-- The one exact trusted premise for D4: the pinned verifier accepted the
shared parsed rows for the bound caller/backend agreement, the reached pinned
`write` call boundary carries the transcription's request bytes from the shared
parsed array with matching length, and the target descriptor resolves to the
map-file path while the map-file pointer holds that path. It also binds the
runtime caller to the snapshot caller (`CallerBound`) and operationally
witnesses the pinned serializer reaching the exact target write call under the
marker probe (`PinnedWriteMappingReach`). It is consumed under the CONV3
per-call grammar/render contracts (`WriteOracleContract`,
`FormatterOracleContract`, pinned conversion/serialization consumers; no global
`Base0OracleContract witnessOracle` is assumed). It does not state decode,
policy authorization or prefix initialization, and it omits `write_mapping`
completion/final-file equality so a write error returned after the boundary is
still covered by `writePost`'s failure branch. -/
def PinnedWriteRequestRealizes (req : PinnedWriteRequest)
    (v : Verifier) (ans : BackendAnswers) : Prop :=
  BackendAgrees v ans ∧
    cVerifyRangesWith ans v.snap.uid (RowsToC req.parsed) = true ∧
    CallerBound req v ∧
    PinnedWriteMappingReach req ∧
    req.inputFd < 2 ^ 64 ∧
    req.len < 2 ^ 64 ∧
    req.len = (requestBytes req.parsed).length ∧
    Sealean.Extern.memBytesEq req.callState.obj.mem req.buf req.off
      (requestBytes req.parsed) ∧
    MapFileTargetBound req.callState req.inputFd req.mapFile req.mapFilePath

/-- Concrete grant fixture inputs for the pinned witness row. -/
def witnessGrantInputs : RowInputs :=
  ⟨"1000".toList, "100000".toList, "1".toList⟩
def witnessBridgeParsedRow : ParsedRow :=
  ⟨witnessRowUpper, witnessRowLower, witnessRowCount⟩
def refusalInputs : List RowInputs :=
  [⟨['0'], ['1', '0', '0', '0'], ['2']⟩]

private theorem bytesAt_of_memBytesEq {m : Mem} {b : Block} {off : Nat}
    {bs : List UInt8} (h : Sealean.Extern.memBytesEq m b off bs) :
    Sealean.Newuidmap.Bridge.bytesAt m b off bs.length = bs :=
  bytesAt_of_BytesAt h

private theorem convert_u64_natCast {n : Nat} (h : n < 2 ^ 64) :
    Sealean.C.Source.Admission.CTy.convert .u64 (.int (n : Int)) =
      .ok (.int (n : Int)) := by
  simp only [Sealean.C.Source.Admission.CTy.convert,
    Sealean.C.Source.Admission.CTy.intWidth?]
  have hmod : (n : Int) % ((2 : Int) ^ 64) = (n : Int) := by
    apply Int.emod_eq_of_lt
    · exact Int.natCast_nonneg n
    · have h' : (n : Int) < ((2 ^ 64 : Nat) : Int) := by exact_mod_cast h
      simpa using h'
  have hnorm : Val.normalize 64 (n : Int) = (n : Int) := by
    unfold Val.normalize
    exact hmod
  simp only [Sealean.C.Source.Admission.CTy.convert,
    Sealean.C.Source.Admission.CTy.intWidth?, hnorm]

private theorem adaptLibVals_write {fd : Nat} {buf : Block} {off : Offset}
    {len : Nat} (hfd : fd < 2 ^ 64) (hlen : len < 2 ^ 64) :
    Sealean.C.Source.Admission.adaptLibVals
      [.int (fd : Int), .ptr buf off, .int (len : Int)]
      [.size, .objPtr, .size] =
      .ok [.int (fd : Int), .ptr buf off, .int (len : Int)] := by
  simp only [Sealean.C.Source.Admission.adaptLibVals, convert_u64_natCast hfd,
    convert_u64_natCast hlen]
  rfl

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
    (hwc : WriteOracleContract req.o) :
    ∃ (st' : WState) (v' : Val) (e0 : Option Sealean.Extern.Errno)
      (w' : Sealean.Extern.World),
      Sealean.C.Source.Admission.readErrno req.callState.obj.mem = .ok e0 ∧
      Sealean.C.Source.Admission.externStep req.o req.callState "write"
        [.int (req.inputFd : Int), .ptr req.buf req.off,
          .int (req.len : Int)] = .ok (st', v') ∧
      req.o { req.callState.world with mem := req.callState.obj.mem, errno := e0 }
        "write" [.int (req.inputFd : Int), .ptr req.buf req.off,
          .int (req.len : Int)] = some (w', v') ∧
      Sealean.Extern.writePost
        { req.callState.world with mem := req.callState.obj.mem, errno := e0 }
        [.int (req.inputFd : Int), .ptr req.buf req.off,
          .int (req.len : Int)] w' v' ∧
      ((∃ bytes : List UInt8, bytes.length = req.len ∧
          Sealean.Extern.memBytesEq req.callState.obj.mem req.buf req.off bytes ∧
          v' = .int (bytes.length : Int)) ∨
        (v' = .int (-1) ∧ w'.errno = some Sealean.Extern.Errno.eio)) ∧
      st'.world = { w' with mem := st'.obj.mem } ∧
      Sealean.C.Source.Admission.readErrno st'.obj.mem = .ok w'.errno ∧
      req.len = (requestBytes req.parsed).length ∧
      MapFileTargetBound req.callState req.inputFd req.mapFile req.mapFilePath ∧
      Sealean.Extern.memBytesEq req.callState.obj.mem req.buf req.off
        (requestBytes req.parsed) ∧
      Sealean.Newuidmap.Bridge.execBytesAt req.callState req.buf req.off req.len =
        requestBytes req.parsed ∧
      OutputInitializedPrefix req.callState.obj.mem req.buf req.off req.len := by
  obtain ⟨hans, hdec, -, -, hfd, hlenBound, hlenEq, hmemEq, hmapBound⟩ := hreal
  obtain ⟨st', v', hstep⟩ := req.call
  have hsig : Sealean.C.Source.libSig "write" =
      some ([.size, .objPtr, .size], .long) := by decide
  have hadapt : Sealean.C.Source.Admission.adaptLibVals
      [.int (req.inputFd : Int), .ptr req.buf req.off, .int (req.len : Int)]
      [.size, .objPtr, .size] =
      .ok [.int (req.inputFd : Int), .ptr req.buf req.off, .int (req.len : Int)] :=
    adaptLibVals_write hfd hlenBound
  have hrowSome : (Sealean.C.Source.rowOf? "write").isSome = true := by decide
  cases hrow : Sealean.C.Source.rowOf? "write" with
  | none => rw [hrow] at hrowSome; cases hrowSome
  | some rrow =>
      -- recover the errno read from the successful step
      have hstepU := hstep
      unfold Sealean.C.Source.Admission.externStep at hstepU
      rw [hsig] at hstepU
      dsimp only at hstepU
      rw [hadapt] at hstepU
      dsimp only at hstepU
      rw [hrow] at hstepU
      dsimp only at hstepU
      cases he : Sealean.C.Source.Admission.readErrno req.callState.obj.mem with
      | error f =>
          rw [he] at hstepU
          simp at hstepU
      | ok e0 =>
          have hbound := writeCall_boundary_observes (o := req.o) (st := req.callState)
            (fd := req.inputFd) (buf := req.buf) (off := req.off) (len := req.len)
            (st' := st') (v := v') (ps := [.size, .objPtr, .size]) (ret := .long)
            (vs' := [.int (req.inputFd : Int), .ptr req.buf req.off,
              .int (req.len : Int)])
            (e0 := e0) (rrow := rrow) hrow hsig hadapt he hwc hstep
          obtain ⟨w', horacle, hpost, hworld, herr⟩ := hbound
          refine ⟨st', v', e0, w', rfl, hstep, horacle, hpost, ?_, hworld, herr,
            hlenEq, hmapBound, hmemEq, ?_, ?_⟩
          · rcases writePost_outcome hpost with
              ⟨fd, b, o, n, bytes, hargs, hv, hbytesLen⟩ |
              ⟨fd, b, o, n, hargs, hv, herrno⟩
            · left
              have hargs' : Sealean.C.Source.adaptArgs "write"
                  [.int (req.inputFd : Int), .ptr req.buf req.off, .int (req.len : Int)] =
                  [.int fd, .ptr b o, .int n] := by
                simpa [Sealean.C.Source.adaptArgs] using hargs
              have hlast : req.len = n := by
                injection hargs' with _ htail
                injection htail with _ htail2
                injection htail2 with h3 _
                injection h3 with h4
                exact_mod_cast h4
              refine ⟨requestBytes req.parsed, hlenEq.symm, hmemEq, ?_⟩
              rw [hv, hbytesLen, ← hlast, hlenEq]
            · right
              exact ⟨hv, herrno⟩
          · show Sealean.Newuidmap.Bridge.bytesAt req.callState.obj.mem req.buf req.off
              req.len = requestBytes req.parsed
            rw [hlenEq]
            exact bytesAt_of_memBytesEq hmemEq
          · intro i hi
            have hi' : i < (requestBytes req.parsed).length := by
              rwa [hlenEq] at hi
            exact ⟨(requestBytes req.parsed).getD i 0, hmemEq i hi'⟩

theorem pinned_write_request_decode_authorized
    {req : PinnedWriteRequest} {v : Verifier} {ans : BackendAnswers}
    (hreal : PinnedWriteRequestRealizes req v ans) :
    parseRows req.is = some req.parsed ∧
      ParsedMappingArray req.stVerify req.is req.mapsPtr req.parsed ∧
      cVerifyRangesWith ans v.snap.uid (RowsToC req.parsed) = true ∧
      decode (requestBytes req.parsed) = some (RowsToC req.parsed) ∧
      ∀ c ∈ RowsToC req.parsed, Authorized v.rows v.snap (MapRange.ofC c) := by
  obtain ⟨hans, hdec, -, -, -, -, -, -, -⟩ := hreal
  refine ⟨req.shared.1, req.sharedVerify, hdec, requestBytes_decode req.parsed, ?_⟩
  intro c hc
  have hrc := (cVerifyRangesWith_true_iff ans v.snap.uid
    (RowsToC req.parsed)).mp hdec c hc
  exact cVerifyRangeWith_accept_authorized hans hrc

theorem pinned_write_request_initialized_prefix
    {req : PinnedWriteRequest} {v : Verifier} {ans : BackendAnswers}
    (hreal : PinnedWriteRequestRealizes req v ans)
    {blk : Alloc}
    (hblk : req.callState.obj.mem.blocks req.buf = some blk)
    (hfit : req.off + req.len ≤ blk.size) :
    OutputInitializedPrefix req.callState.obj.mem req.buf req.off req.len ∧
      Mem.InitializedRange req.callState.obj.mem req.buf req.off req.len ∧
      Sealean.Newuidmap.Bridge.bytesAt req.callState.obj.mem req.buf req.off req.len =
        requestBytes req.parsed := by
  obtain ⟨hans, hdec, -, -, -, -, hlenEq, hmemEq, -⟩ := hreal
  have hprefix : OutputInitializedPrefix req.callState.obj.mem req.buf req.off req.len := by
    intro i hi
    have hi' : i < (requestBytes req.parsed).length := by
      rwa [hlenEq] at hi
    exact ⟨(requestBytes req.parsed).getD i 0, hmemEq i hi'⟩
  have hinit : Mem.InitializedRange req.callState.obj.mem req.buf req.off req.len :=
    Mem.initializedRange_of_cells hblk hfit hprefix
  have hbytes : Sealean.Newuidmap.Bridge.bytesAt req.callState.obj.mem req.buf req.off
      req.len = requestBytes req.parsed := by
    show Sealean.Newuidmap.Bridge.bytesAt req.callState.obj.mem req.buf req.off
        req.len = requestBytes req.parsed
    rw [hlenEq]
    exact bytesAt_of_memBytesEq hmemEq
  exact ⟨hprefix, hinit, hbytes⟩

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
  have htrue := hreal.2.1
  rw [hrej] at htrue
  cases htrue

theorem pinned_refusal_no_realized_request
    {req : PinnedWriteRequest} {v : Verifier} {ans : BackendAnswers}
    (hrej : cVerifyRangesWith ans v.snap.uid (RowsToC req.parsed) = false) :
    ¬ PinnedWriteRequestRealizes req v ans := by
  intro hreal
  exact pinned_refusal_excludes_realization hreal hrej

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

/-! ## Termination/fault-freedom and concrete witnesses -/

theorem pinned_request_fault_free (req : PinnedWriteRequest) :
    (∃ st' v', runUnit req.ctx req.o "idmapping" "get_map_ranges" req.fuel
        req.st0 req.args0 = .ok (st', v')) ∧
    (∃ st' v', runUnit req.ctx req.o "newuidmap" "verify_ranges" req.fuel
        req.stMap [req.pw, .int (req.parsed.length : Int), req.mapsPtr] =
          .ok (st', v')) ∧
    (∃ st' v', Sealean.C.Source.Admission.externStep req.o req.callState "write"
        [.int (req.inputFd : Int), .ptr req.buf req.off, .int (req.len : Int)] =
          .ok (st', v')) := by
  exact ⟨⟨req.stMap, req.mapsPtr, req.mapStage⟩,
    ⟨req.stVerify, .undef, req.verifyStage⟩, req.call⟩

theorem witness_fuel_bound :
    witnessFuel = 1024 ∧
      ∃ st' : WState,
        runProgram witnessCtx witnessOracle "d2Witness" witnessFuel witnessState
          witnessEntryArgs = .ok (st', .int 0) ∧
        st'.world.files witnessMapPathBytes = witnessRowBytes := by
  exact ⟨rfl, witness_continuous⟩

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

private theorem witness_stages_loads :
    ∃ (stMap stVerify stEnd : WState) (vEnd : Val)
      (mapsPtr : Val) (mapsBlk : Block),
      runUnit witnessCtx witnessOracle "idmapping" "get_map_ranges" witnessFuel
          witnessState [.int 1, .int 3, .ptr witnessArgvBlock 0] = .ok (stMap, mapsPtr) ∧
      mapsPtr = .ptr mapsBlk 0 ∧
      loadScalar stMap.obj { block := mapsBlk, off := 0 } .u64 =
        .ok (.int (witnessRowUpper : Int)) ∧
      loadScalar stMap.obj { block := mapsBlk, off := 8 } .u64 =
        .ok (.int (witnessRowLower : Int)) ∧
      loadScalar stMap.obj { block := mapsBlk, off := 16 } .u64 =
        .ok (.int (witnessRowCount : Int)) ∧
      loadScalar stMap.obj { block := witnessPwBlock, off := 16 } .u32 =
        .ok (.int (witnessPwUid : Int)) ∧
      runUnit witnessCtx witnessOracle "newuidmap" "verify_ranges" witnessFuel stMap
        [.ptr witnessPwBlock 0, .int 1, mapsPtr] = .ok (stVerify, .undef) ∧
      loadScalar stVerify.obj { block := mapsBlk, off := 0 } .u64 =
        .ok (.int (witnessRowUpper : Int)) ∧
      loadScalar stVerify.obj { block := mapsBlk, off := 8 } .u64 =
        .ok (.int (witnessRowLower : Int)) ∧
      loadScalar stVerify.obj { block := mapsBlk, off := 16 } .u64 =
        .ok (.int (witnessRowCount : Int)) ∧
      runUnit witnessCtx
          (writeProbeOracle witnessOracle 0 witnessCallBuf 0
            (requestBytes [witnessBridgeParsedRow]).length)
          "idmapping" "write_mapping" witnessFuel stVerify
          [.int 0, .int 1, mapsPtr, .ptr witnessMapPathBlock 0,
           .int (witnessPwUid : Int)] = .ok (stEnd, vEnd) ∧
      stEnd.world.log = writeProbeMarker :: stVerify.world.log := by
  rw [witnessCtx_eq_reqFast]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (try rfl)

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

private theorem witness_requestBytes_eq :
    requestBytes [witnessBridgeParsedRow] = witnessRowBytes := by
  simpa [requestBytes, RowsToC, ParsedRow.toC, witnessBridgeParsedRow, witnessBridgeRow]
    using witness_row_encoding.2.1

private def witnessCallMem : Mem :=
  { witnessState.obj.mem with
    blocks := fun b =>
      if b = witnessCallBuf then
        some { size := 16,
               data := fun i => MemVal.byte (witnessRowBytes.getD i 0),
               writable := fun _ => true }
      else witnessState.obj.mem.blocks b }

private def witnessCallState : WState :=
  { witnessState with
    obj := { witnessState.obj with mem := witnessCallMem },
    world := { witnessState.world with mem := witnessCallMem } }

private def witnessCallEntry : Sealean.Extern.FdEntry :=
  { path := witnessMapPathBytes, off := 0, readable := true, writable := true,
    append := false, eof := false }

private def witnessCallAfter : Sealean.Extern.World :=
  { witnessCallState.world with
    fds := witnessCallState.world.fds.update 0
      { witnessCallEntry with off := witnessCallEntry.off + witnessRowBytes.length },
    files := fun p =>
      if p = witnessCallEntry.path then
        Sealean.Extern.fileSplice (witnessCallState.world.files witnessCallEntry.path)
          witnessCallEntry.off witnessRowBytes
      else witnessCallState.world.files p }

private def witnessCallObj' : Sealean.C.Obj.ObjMem :=
  match writeErrno { witnessCallState.obj with mem := witnessCallAfter.mem }
      witnessCallAfter.errno with
  | .ok obj => obj
  | .error _ => witnessCallState.obj

private def witnessCallSt' : WState :=
  { witnessCallState.setObj witnessCallObj' with
    world := { witnessCallAfter with mem := witnessCallObj'.mem } }

private theorem witness_call_memBytesEq :
    Sealean.Extern.memBytesEq witnessCallState.obj.mem witnessCallBuf 0
      witnessRowBytes := by
  intro i hi
  have hlen : witnessRowBytes.length = 14 := by decide
  have hblocks : witnessCallState.obj.mem.blocks witnessCallBuf =
      some { size := 16,
             data := fun i => MemVal.byte (witnessRowBytes.getD i 0),
             writable := fun _ => true } := by
    rfl
  have hi16 : 0 + i < 16 := by omega
  simp only [Mem.cell?, hblocks]
  rw [if_pos hi16]
  simp only [Nat.zero_add]

private theorem witness_call_mapFileBound :
    MapFileTargetBound witnessCallState 0 (.ptr witnessMapPathBlock 0)
      witnessMapPathBytes := by
  refine ⟨witnessMapPathBlock, 0, rfl, ?_, ?_⟩
  · unfold Sealean.Extern.CStringAt
    decide
  · refine ⟨witnessCallEntry, rfl, rfl⟩

private theorem witness_call_writeErrno :
    writeErrno { witnessCallState.obj with mem := witnessCallAfter.mem }
      witnessCallAfter.errno = .ok witnessCallObj' := by
  unfold witnessCallObj' writeErrno storeScalar chunkOf?
  rfl

private theorem witness_call_oracle :
    witnessOracle witnessCallState.world "write"
      [.int 0, .ptr witnessCallBuf 0, .int (witnessRowBytes.length : Int)] =
      some (witnessCallAfter, .int (witnessRowBytes.length : Int)) := by
  have hmemB : Sealean.Extern.memBytesEqB witnessCallState.world.mem witnessCallBuf 0
      witnessRowBytes = true := by
    rw [Sealean.Extern.memBytesEqB_eq]
    simpa [witnessCallState] using witness_call_memBytesEq
  have hlookup : witnessCallState.world.fds.lookup (0 : Nat) =
      some witnessCallEntry := rfl
  simp only [witnessOracle, hlookup, hmemB, witnessCallAfter, witnessCallEntry]
  rfl

private theorem readErrno_witnessCallState :
    Sealean.C.Source.Admission.readErrno witnessCallState.obj.mem = .ok none := by
  unfold Sealean.C.Source.Admission.readErrno
  rfl

private theorem witness_call_externStep :
    Sealean.C.Source.Admission.externStep witnessOracle witnessCallState "write"
      [.int 0, .ptr witnessCallBuf 0, .int (witnessRowBytes.length : Int)] =
      .ok (witnessCallSt', .int (witnessRowBytes.length : Int)) := by
  unfold Sealean.C.Source.Admission.externStep
  rw [show Sealean.C.Source.libSig "write" = some ([.size, .objPtr, .size], .long) by
    decide]
  dsimp only
  rw [show Sealean.C.Source.Admission.adaptLibVals
      [.int 0, .ptr witnessCallBuf 0, .int (witnessRowBytes.length : Int)]
      [.size, .objPtr, .size] =
      .ok [.int 0, .ptr witnessCallBuf 0, .int (witnessRowBytes.length : Int)] by rfl]
  dsimp only
  cases hr : Sealean.C.Source.rowOf? "write" with
  | none =>
      have hsome : (Sealean.C.Source.rowOf? "write").isSome = true := by decide
      rw [hr] at hsome
      cases hsome
  | some rrow =>
      dsimp only
      rw [readErrno_witnessCallState]
      dsimp only
      rw [show ({ witnessCallState.world with
          mem := witnessCallState.obj.mem, errno := none } : Sealean.Extern.World) =
          witnessCallState.world from rfl]
      rw [show Sealean.C.Source.adaptArgs "write"
          [.int 0, .ptr witnessCallBuf 0, .int (witnessRowBytes.length : Int)] =
          [.int 0, .ptr witnessCallBuf 0, .int (witnessRowBytes.length : Int)] from rfl]
      rw [witness_call_oracle]
      dsimp only
      rw [witness_call_writeErrno]
      rfl

private theorem witness_call_observed :
    WriteCallObserved witnessOracle witnessCallState 0 witnessCallBuf 0
      (requestBytes [witnessBridgeParsedRow]).length := by
  refine ⟨witnessCallSt', .int (witnessRowBytes.length : Int), ?_⟩
  have hlenInt : ((requestBytes [witnessBridgeParsedRow]).length : Int) =
      (witnessRowBytes.length : Int) := by
    rw [witness_requestBytes_eq]
  rw [hlenInt]
  exact witness_call_externStep

theorem pinned_write_request_witness :
    ∃ (req : PinnedWriteRequest) (v : Verifier) (ans : BackendAnswers),
      req.ctx = witnessCtx ∧ req.o = witnessOracle ∧ req.st0 = witnessState ∧
      req.args0 = [.int 1, .int 3, .ptr witnessArgvBlock 0] ∧
      req.ranges = 1 ∧ req.argc = 3 ∧ req.argvBlk = witnessArgvBlock ∧
      req.is = [witnessGrantInputs] ∧
      req.parsed = [witnessBridgeParsedRow] ∧
      req.inputFd = 0 ∧ req.mapFile = .ptr witnessMapPathBlock 0 ∧
      req.mapFilePath = witnessMapPathBytes ∧
      req.len = (requestBytes [witnessBridgeParsedRow]).length ∧
      PinnedWriteRequestRealizes req v ans ∧
      WriteOracleContract witnessOracle ∧
      WitnessOracleContract witnessOracle ∧
      FormatterOracleContract witnessBridgeRow witnessOracle ∧
      MapFileTargetBound req.callState 0 (.ptr witnessMapPathBlock 0)
        witnessMapPathBytes ∧
      decode (requestBytes [witnessBridgeParsedRow]) = some [witnessBridgeRow] ∧
      (∀ c ∈ RowsToC [witnessBridgeParsedRow],
        Authorized v.rows v.snap (MapRange.ofC c)) := by
  obtain ⟨stMap, stVerify, stEnd, vEnd, mapsPtr, mapsBlk, hget, hmapsPtr, hm0, hm8, hm16,
    hpasswd, hverify, hv0, hv8, hv16, hprobe, hlog⟩ := witness_stages_loads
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
      stMap := stMap
      stVerify := stVerify
      mapsPtr := mapsPtr
      mapFile := .ptr witnessMapPathBlock 0
      mapFilePath := witnessMapPathBytes
      inputFd := 0
      buf := witnessCallBuf
      off := 0
      len := (requestBytes [witnessBridgeParsedRow]).length
      callState := witnessCallState
      entryShape := by
        refine ⟨by decide, by decide, by decide, by decide⟩
      args0Shape := rfl
      mapStage := hget
      shared := ⟨hparseRows,
        witness_shared_mapRows stMap mapsPtr mapsBlk hmapsPtr hm0 hm8 hm16⟩
      verifyStage := hverify
      sharedVerify := ⟨hparseRows,
        witness_shared_mapRows stVerify mapsPtr mapsBlk hmapsPtr hv0 hv8 hv16⟩
      call := witness_call_observed }
  have hmemReq : Sealean.Extern.memBytesEq witnessCallState.obj.mem witnessCallBuf 0
      (requestBytes [witnessBridgeParsedRow]) := by
    rw [witness_requestBytes_eq]
    exact witness_call_memBytesEq
  have hcaller : CallerBound req witnessGrantVerifier := by
    refine ⟨rfl, witnessPwBlock, 0, rfl, ?_⟩
    simpa [req, witnessGrantVerifier, alice, witnessPwUid] using hpasswd
  have hreach : PinnedWriteMappingReach req := by
    refine ⟨stEnd, vEnd, ?_, ?_⟩
    · simpa [req] using hprobe
    · simpa [req] using hlog
  have hreal : PinnedWriteRequestRealizes req witnessGrantVerifier witnessGrantAnswer := by
    refine ⟨witnessGrant_backendAgrees, ?_, hcaller, hreach, ?_, ?_, rfl, ?_, ?_⟩
    · simpa [req, RowsToC, ParsedRow.toC] using witnessGrant_verifyRows
    · simpa [req] using (show (0 : Nat) < 2 ^ 64 by decide)
    · have h14 : (requestBytes [witnessBridgeParsedRow]).length = 14 := by
        rw [witness_requestBytes_eq]
        decide
      simpa [req, h14] using (show (14 : Nat) < 2 ^ 64 by decide)
    · simpa [req] using hmemReq
    · simpa [req] using witness_call_mapFileBound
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
  refine ⟨req, witnessGrantVerifier, witnessGrantAnswer, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, hreal, hwritePost, witnessOracle_realizes,
    witnessOracle_formatterContract, ?_, ?_, ?_⟩
  · simpa [req] using witness_call_mapFileBound
  · exact hdecode
  · exact hauth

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
        witnessState [.ptr witnessPwBlock 0, .ptr witnessRefusalRangeBlock 0] =
          .ok (st', .int 0)) ∧
    parseRows refusalInputs = some [⟨0, 1000, 2⟩] ∧
    verifyInputs pilotTwoRow refusalInputs = none ∧
    (∀ m : Mem,
      newuidmapWrite pilotTwoRow refusalInputs m = .rejected ∧
        ¬ WriteResult.IsRequest (newuidmapWrite pilotTwoRow refusalInputs m)) ∧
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
