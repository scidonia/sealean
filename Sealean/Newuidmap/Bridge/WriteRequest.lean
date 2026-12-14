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

/-- The one exact trusted premise for D4: the pinned verifier accepted the
shared parsed rows for the bound caller/backend agreement, the reached pinned
`write` call boundary carries the transcription's request bytes from the shared
parsed array with matching length, and the target descriptor resolves to the
map-file path while the map-file pointer holds that path. It is consumed under
the CONV3 per-call grammar/render contracts (`WriteOracleContract`,
`FormatterOracleContract`, pinned conversion/serialization consumers; no global
`Base0OracleContract witnessOracle` is assumed). It does not state decode,
policy authorization or prefix initialization, and it omits `write_mapping`
completion/final-file equality so a write error returned after the boundary is
still covered by `writePost`'s failure branch. -/
def PinnedWriteRequestRealizes (req : PinnedWriteRequest)
    (v : Verifier) (ans : BackendAnswers) : Prop :=
  BackendAgrees v ans ∧
    cVerifyRangesWith ans v.snap.uid (RowsToC req.parsed) = true ∧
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

/-! ## Shared relation consumers -/

theorem parsedMappingArray_consumers {st : WState} {is : List RowInputs}
    {mapsPtr : Val} {parsed : List ParsedRow}
    (h : ParsedMappingArray st is mapsPtr parsed) :
    parseRows is = some parsed ∧
      ∃ (b : Block) (off : Offset),
        mapsPtr = .ptr b off ∧
          ∀ i : Nat, i < parsed.length →
            MapRangeRecordAt st b (off + 24 * i)
              ((RowsToC parsed).getD i ⟨0, 0, 0⟩) := by sorry

theorem pinned_shared_array_verify (req : PinnedWriteRequest) :
    ParsedMappingArray req.stVerify req.is req.mapsPtr req.parsed := by sorry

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
        Sealean.C.Source.Admission.readErrno st'.obj.mem = .ok w'.errno := by sorry

theorem cVerifyRangesWith_true_iff (ans : BackendAnswers) (uid : Nat)
    (rs : List CMapRange) :
    cVerifyRangesWith ans uid rs = true ↔
      ∀ r ∈ rs, cVerifyRangeWith ans uid r = true := by sorry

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
      OutputInitializedPrefix req.callState.obj.mem req.buf req.off req.len := by sorry

theorem pinned_write_request_decode_authorized
    {req : PinnedWriteRequest} {v : Verifier} {ans : BackendAnswers}
    (hreal : PinnedWriteRequestRealizes req v ans) :
    parseRows req.is = some req.parsed ∧
      ParsedMappingArray req.stVerify req.is req.mapsPtr req.parsed ∧
      cVerifyRangesWith ans v.snap.uid (RowsToC req.parsed) = true ∧
      decode (requestBytes req.parsed) = some (RowsToC req.parsed) ∧
      ∀ c ∈ RowsToC req.parsed, Authorized v.rows v.snap (MapRange.ofC c) := by sorry

theorem pinned_write_request_initialized_prefix
    {req : PinnedWriteRequest} {v : Verifier} {ans : BackendAnswers}
    (hreal : PinnedWriteRequestRealizes req v ans)
    {blk : Alloc}
    (hblk : req.callState.obj.mem.blocks req.buf = some blk)
    (hfit : req.off + req.len ≤ blk.size) :
    OutputInitializedPrefix req.callState.obj.mem req.buf req.off req.len ∧
      Mem.InitializedRange req.callState.obj.mem req.buf req.off req.len ∧
      Sealean.Newuidmap.Bridge.bytesAt req.callState.obj.mem req.buf req.off req.len =
        requestBytes req.parsed := by sorry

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
      cPilotFlow v ranges argc is true m steps = .noRequest := by sorry

theorem pinned_refusal_excludes_realization
    {req : PinnedWriteRequest} {v : Verifier} {ans : BackendAnswers}
    (hreal : PinnedWriteRequestRealizes req v ans)
    (hrej : cVerifyRangesWith ans v.snap.uid (RowsToC req.parsed) = false) :
    False := by sorry

theorem pinned_parse_refusal_no_request
    {v : Verifier} {is : List RowInputs} {ranges argc : Int}
    {m : Mem} {steps : List WriteStep}
    (hparse : parseRows is = none) (hlo : 0 ≤ ranges)
    (hlen : is.length = ranges.toNat) (hargc : ranges * 3 = argc) :
    verifyInputs v is = none ∧
      newuidmapWrite v is m = .rejected ∧
      ¬ WriteResult.IsRequest (newuidmapWrite v is m) ∧
      cPilotFlow v ranges argc is true m steps = .noRequest := by sorry

theorem pinned_parse_refusal_no_boundary
    {req : PinnedWriteRequest} {v : Verifier} {ans : BackendAnswers}
    (hreal : PinnedWriteRequestRealizes req v ans)
    (hparse : parseRows req.is = none) : False := by sorry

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
      cPilotFlow v ranges argc is true m steps = .allocFailure := by sorry

theorem pinned_row_allocation_refusal_no_request
    {v : Verifier} {is : List RowInputs} {ranges argc : Int}
    {m : Mem} {steps : List WriteStep} :
    cGetMapRanges ranges argc is false = none ∧
      cPilotFlow v ranges argc is false m steps = .noRequest := by sorry

/-! ## Termination/fault-freedom and concrete witnesses -/

theorem pinned_request_fault_free (req : PinnedWriteRequest) :
    (∃ st' v', runUnit req.ctx req.o "idmapping" "get_map_ranges" req.fuel
        req.st0 req.args0 = .ok (st', v')) ∧
    (∃ st' v', runUnit req.ctx req.o "newuidmap" "verify_ranges" req.fuel
        req.stMap [req.pw, .int (req.parsed.length : Int), req.mapsPtr] =
          .ok (st', v')) ∧
    (∃ st' v', Sealean.C.Source.Admission.externStep req.o req.callState "write"
        [.int (req.inputFd : Int), .ptr req.buf req.off, .int (req.len : Int)] =
          .ok (st', v')) := by sorry

theorem witness_fuel_bound :
    witnessFuel = 1024 ∧
      ∃ st' : WState,
        runProgram witnessCtx witnessOracle "d2Witness" witnessFuel witnessState
          witnessEntryArgs = .ok (st', .int 0) ∧
        st'.world.files witnessMapPathBytes = witnessRowBytes := by sorry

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
        Authorized v.rows v.snap (MapRange.ofC c)) := by sorry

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
      Authorized pilotTwoRow.rows pilotTwoRow.snap (MapRange.ofC ⟨1000, 1000, 1⟩)) := by sorry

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
      cPilotFlow pilotTwoRow 1 3 refusalInputs true m steps = .noRequest) := by sorry

end Sealean.Newuidmap.Bridge
