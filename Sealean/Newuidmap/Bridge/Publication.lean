import Sealean.Newuidmap.Bridge.WriteRequest
import Sealean.Newuidmap.Bridge.Authorization
import Sealean.Newuidmap.Bridge.Environment
import Sealean.Newuidmap.Conversion
import Sealean.Newuidmap.Policy
import Sealean.Newuidmap.Verify
import Sealean.Newuidmap.Write
import Sealean.Newuidmap.Serialize
import Sealean.Newuidmap.Alloc
import Sealean.Newuidmap.Refinement
import Sealean.Newuidmap.Env
import Sealean.Core.Basic
import Sealean.Core.Mem
import Sealean.Core.Val
import Sealean.C.Source.Admission.State
import Sealean.C.Source.Admission.Exec
import Sealean.Semantics.ExternFd
import Sealean.Semantics.ExternWorld

namespace Sealean.Newuidmap.Bridge

open Sealean Sealean.Newuidmap Sealean.C.Obj Sealean.C.Source
open Sealean.C.Source.Admission Sealean.Extern

/-- The published trust boundary: a coherent stable delegation snapshot over
the local-file profile, an accepted verifier decision under the derived
snapshot answer, a bound caller, the reached pinned write-mapping capture,
a map-file pointer, descriptor/length bounds, and the request-byte length. -/
def PublishedWriteBoundary (s : StableDelegationSnapshot)
    (req : PinnedWriteRequest) : Prop :=
  cVerifyRangesWith (stableSnapshotAnswer s) (stableVerifier s).snap.uid
      (RowsToC req.parsed) = true ∧
    CallerBound req (stableVerifier s) ∧
    PinnedWriteMappingReach req ∧
    (∃ (b : Block) (o : Offset), req.mapFile = .ptr b o) ∧
    req.inputFd < 2 ^ 64 ∧
    req.len < 2 ^ 64 ∧
    req.len = (requestBytes req.parsed).length

/-- The published call-boundary event: boundary observations, the outcome
observation, and the expected call-time pre record. -/
def PublishedWriteCallEvent (req : PinnedWriteRequest)
    (capture : CapturedWriteCall) : Prop :=
  WriteCallBoundaryObserved req capture ∧
    WriteCallOutcomeObserved req capture ∧
    capture.pre = expectedPreWith req capture.pre.bufBlockPresent
      capture.pre.bufExtentFit capture.pre.callErrno

/-- The written-prefix/return-status observation of the `write_full`
transcription at the request-byte count, stated separately from the request
bytes and from any heap relation. -/
def PublishedWrittenPrefixOutcome (rows : List ParsedRow)
    (steps : List WriteStep) : Prop :=
  let r := cWriteFull (requestBytes rows).length steps
  (r.1 = 0 ∧ r.2 = (requestBytes rows).length) ∨
    (r.1 = -1 ∧ r.2 ≤ (requestBytes rows).length)

private def pubDb (u : Nat) : List PwEntry := [⟨"alice", u⟩]

private def pubLine : List Char := "alice:100000:1".toList

private theorem pubDb_unique (u : Nat) : PwNamesUnique (pubDb u) := by
  intro e1 h1 e2 h2 hname
  simp only [pubDb, List.mem_cons, List.mem_nil_iff, or_false] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all

private theorem pubDb_ownerMem (u : Nat) :
    "alice" ∈ (snapOf (pubDb u) u).names := by
  unfold snapOf namesOfUid
  simp [pubDb]

private theorem colonFree_alice : ColonFree "alice".toList := by
  intro c hc hcol
  subst hcol
  simp at hc

private theorem colonFree_100000 : ColonFree "100000".toList := by
  intro c hc hcol
  subst hcol
  simp at hc

private theorem colonFree_1 : ColonFree "1".toList := by
  intro c hc hcol
  subst hcol
  simp at hc

private theorem splitColon_pubLine :
    splitColon pubLine = ["alice".toList, "100000".toList, "1".toList] :=
  splitColon_complete
    (l := "alice:100000:1".toList) (f0 := "alice".toList)
    (f1 := "100000".toList) (f2 := "1".toList) (by rfl)
    colonFree_alice colonFree_100000 colonFree_1

private theorem accepts_digits_100000 :
    Accepts "100000".toList 0 idMax 100000 := by
  refine ⟨⟨[], Sign.none, "100000".toList, by simp [Sign.toChars], rfl, trivial, ?_⟩,
    ?_, ?_⟩
  · exact DenotesBody.dec (c := '1') (cs := "00000".toList)
      (by decide) (by decide) rfl
  · decide
  · unfold idMax convU32Max; decide

private theorem accepts_digits_1 :
    Accepts "1".toList 0 (Nat.min (idMax + 1 - 100000) idMax) 1 := by
  refine ⟨⟨[], Sign.none, "1".toList, by simp [Sign.toChars], rfl, trivial, ?_⟩,
    by decide, ?_⟩
  · exact DenotesBody.dec (c := '1') (cs := []) (by decide) (by decide) rfl
  · unfold idMax convU32Max; decide

private theorem parseLine_pubLine :
    parseLine pubLine = some ⟨"alice", 100000, 1⟩ := by
  refine parseLine_complete (f0 := "alice".toList) (f1 := "100000".toList)
    (f2 := "1".toList) (st := 100000) (ct := 1) splitColon_pubLine
    (by simp) (by simp) (by simp) ?_
    accepts_digits_100000 accepts_digits_1
  simp [pubLine]

private theorem loadRows_pubLine :
    loadRows [pubLine] = [⟨"alice", 100000, 1⟩] := by
  unfold loadRows
  have hf : List.filter (fun l => !nisLine l) [pubLine] = [pubLine] := by
    simp [pubLine, nisLine]
  rw [hf]
  simp [parseLine_pubLine]

private theorem resolveName_pubDb (u : Nat) :
    resolveName (pubDb u) "alice" = some ⟨u, "alice"⟩ := by
  simp [resolveName, numField, pubDb, pwByName, principal, stripSign, isSpace,
    isDig]

private theorem rowsOf_pubDb (u : Nat) :
    rowsOf (pubDb u) [pubLine] = [⟨⟨u, "alice"⟩, 100000, 1⟩] := by
  unfold rowsOf
  rw [loadRows_pubLine]
  simp [resolveName_pubDb u]

private def pubSnapshot (u : Nat) : StableDelegationSnapshot where
  loadDb := pubDb u
  queryDb := pubDb u
  lines := [pubLine]
  uid := u
  owner := "alice"
  stable := rfl
  unique := pubDb_unique u
  ownerMem := pubDb_ownerMem u

private theorem pubSnapshot_rows (u : Nat) :
    (pubSnapshot u).rows = [⟨⟨u, "alice"⟩, 100000, 1⟩] := by
  simpa [pubSnapshot, StableDelegationSnapshot.rows] using rowsOf_pubDb u

private theorem pubSnapshot_covers (u : Nat) :
    Covers (pubSnapshot u).rows (pubSnapshot u).snap ⟨0, 100000, 1⟩ := by
  intro v hv
  refine ⟨⟨⟨u, "alice"⟩, 100000, 1⟩, ?_, ⟨rfl, ?_⟩, hv⟩
  · rw [pubSnapshot_rows u]
    simp
  · simpa [pubSnapshot, StableDelegationSnapshot.snap, snapOf] using pubDb_ownerMem u

private theorem pubSnapshot_answer (u : Nat) :
    stableSnapshotAnswer (pubSnapshot u) 100000 1 = true := by
  simpa [stableSnapshotAnswer] using
    stableSnapshot_haveRange_complete (pubSnapshot u) (by decide)
      (pubSnapshot_covers u)

theorem published_local_file_realizes (s : StableDelegationSnapshot)
    (req : PinnedWriteRequest) (h : PublishedWriteBoundary s req) :
    PinnedWriteRequestRealizes req (stableVerifier s) (stableSnapshotAnswer s) := by
  unfold PublishedWriteBoundary at h
  unfold PinnedWriteRequestRealizes
  obtain ⟨hverify, hcaller, hreach, hptr, hfd, hlenb, hlenEq⟩ := h
  exact ⟨stableVerifier_backendAgrees s, hverify, hcaller, hreach, hptr,
    hfd, hlenb, hlenEq⟩

theorem published_write_request_boundary
    {s : StableDelegationSnapshot} {req : PinnedWriteRequest}
    (hboundary : PublishedWriteBoundary s req)
    (hcontract : WriteOracleContract req.o) :
    ∃ (stEnd : WState) (vEnd : Val) (blockPresent extentFit : Bool)
      (callErrno : Option Sealean.Extern.Errno) (outcome : CapturedOutcome),
      let capture : CapturedWriteCall :=
        expectedCaptureWith req blockPresent extentFit callErrno outcome
      runUnit req.ctx
          (writeCallCaptureOracle req.o req.inputFd req.buf req.off req.len
            req.mapFile req.mapFilePath)
          "idmapping" "write_mapping" req.fuel req.stVerify
          [.int (req.inputFd : Int), .int (req.parsed.length : Int),
           req.mapsPtr, req.mapFile, .int (req.uid : Int)] = .ok (stEnd, vEnd) ∧
      stEnd.world.log = writeCallCaptureEntries capture ++ req.stVerify.world.log ∧
      writeCallOutcomeValidB req.len outcome.result outcome.errnoAfter = true ∧
      PublishedWriteCallEvent req capture ∧
      capture.pre = expectedPreWith req blockPresent extentFit callErrno ∧
      capture.pre.bufferBytes = requestBytes req.parsed ∧
      capture.pre.bufferBytes.length = req.len ∧
      capture.pre.callErrno = callErrno ∧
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
  have hreal : PinnedWriteRequestRealizes req (stableVerifier s)
      (stableSnapshotAnswer s) :=
    published_local_file_realizes s req hboundary
  obtain ⟨stEnd, vEnd, blockPresent, extentFit, callErrno, outcome,
    hrun, hlog, hgate, hbObs, _, hpre, hbytes, hbyteslen, hcallErrno,
    houtObs, hpost, hfault⟩ :=
    pinned_write_request_boundary (v := stableVerifier s)
      (ans := stableSnapshotAnswer s) hreal hcontract
  refine ⟨stEnd, vEnd, blockPresent, extentFit, callErrno, outcome,
    hrun, hlog, hgate, ?_, hpre, hbytes, hbyteslen, hcallErrno, hpost, hfault⟩
  unfold PublishedWriteCallEvent
  refine ⟨hbObs, houtObs, ?_⟩
  exact hpre

theorem published_write_request_decode_authorized
    {s : StableDelegationSnapshot} {req : PinnedWriteRequest}
    (hboundary : PublishedWriteBoundary s req) :
    parseRows req.is = some req.parsed ∧
      ParsedMappingArray req.stVerify req.is req.mapsPtr req.parsed ∧
      cVerifyRangesWith (stableSnapshotAnswer s) (stableVerifier s).snap.uid
          (RowsToC req.parsed) = true ∧
      decode (requestBytes req.parsed) = some (RowsToC req.parsed) ∧
      ∀ c ∈ RowsToC req.parsed,
        Authorized (stableVerifier s).rows (stableVerifier s).snap (MapRange.ofC c) := by
  have hreal := published_local_file_realizes s req hboundary
  exact pinned_write_request_decode_authorized (v := stableVerifier s)
    (ans := stableSnapshotAnswer s) hreal

theorem published_write_request_initialized_prefix
    {s : StableDelegationSnapshot} {req : PinnedWriteRequest}
    (hboundary : PublishedWriteBoundary s req) :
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
  have hreal := published_local_file_realizes s req hboundary
  exact pinned_write_request_initialized_prefix (v := stableVerifier s)
    (ans := stableSnapshotAnswer s) hreal

theorem published_written_prefix_outcome (rows : List ParsedRow)
    (steps : List WriteStep) :
    PublishedWrittenPrefixOutcome rows steps := by
  obtain ⟨hres, hok, hfail⟩ := cWriteFull_bytes_spec (requestBytes rows) steps
  unfold PublishedWrittenPrefixOutcome
  dsimp only
  rcases hres with h0 | hneg
  · exact Or.inl ⟨h0, hok h0⟩
  · exact Or.inr ⟨hneg, hfail hneg⟩

theorem published_stable_boundary_witness :
    ∃ (s : StableDelegationSnapshot) (req : PinnedWriteRequest)
      (v : Verifier) (ans : BackendAnswers) (capture : CapturedWriteCall),
      PublishedWriteBoundary s req ∧
        PinnedWriteRequestRealizes req v ans ∧
        WriteOracleContract req.o ∧
        PublishedWriteCallEvent req capture := by
  obtain ⟨req, v, ans, capture, _hctx, ho, _hst0, _hargs0, _hranges, _hargc,
    _hargv, _his, hparsed, _hfd, _hmapFile, _hmapPath, _hlen, hreal,
    _hcapfd, _hcapbuf, _hcapoff, _hcaplen, _hcapmapFile, _hcapmapPath, hpre,
    hcapbp, hcapef, _hcapinit, _hcapbytes, _hcapbyteslen, _hcapfdPresent,
    _hcapfdPath, _hcapmapCString, _houtres, _houterr, _hcapentrieslen,
    _hgate, houtObs, hboundObs, _hcapInitPrefix, _hcapTarget,
    hwriteContractOracle, _hwitnessContract, _hfmt, _hdecode, _hauth⟩ :=
    pinned_write_request_witness
  obtain ⟨hans, hdec, hcaller, hreach, hptr, hfdBound, hlenBound, hlenEq⟩ :=
    hreal
  have hanswer : stableSnapshotAnswer (pubSnapshot req.uid) 100000 1 = true :=
    pubSnapshot_answer req.uid
  have hverify : cVerifyRangesWith (stableSnapshotAnswer (pubSnapshot req.uid))
      (stableVerifier (pubSnapshot req.uid)).snap.uid (RowsToC req.parsed) = true := by
    rw [hparsed, cVerifyRangesWith_true_iff]
    intro r hr
    simp only [RowsToC, List.map_cons, List.map_nil, List.mem_singleton] at hr
    subst hr
    simp [cVerifyRangeWith, ParsedRow.toC, witnessBridgeParsedRow, witnessRowLower,
      witnessRowCount, hanswer]
  have hsnapuid : (stableVerifier (pubSnapshot req.uid)).snap.uid = req.uid := by
    simp [stableVerifier, Verifier.ofFile, StableDelegationSnapshot.snap, pubSnapshot,
      snapOf]
  have hcallerStable : CallerBound req (stableVerifier (pubSnapshot req.uid)) := by
    unfold CallerBound
    refine ⟨hsnapuid.symm, ?_⟩
    rw [hsnapuid, hcaller.1]
    exact hcaller.2
  have hboundary : PublishedWriteBoundary (pubSnapshot req.uid) req :=
    ⟨hverify, hcallerStable, hreach, hptr, hfdBound, hlenBound, hlenEq⟩
  have hwriteContract : WriteOracleContract req.o := by
    rw [ho]
    exact hwriteContractOracle
  have hcallEvent : PublishedWriteCallEvent req capture := by
    unfold PublishedWriteCallEvent
    refine ⟨hboundObs, houtObs, ?_⟩
    rw [hcapbp, hcapef]
    exact hpre
  exact ⟨pubSnapshot req.uid, req, v, ans, capture, hboundary,
    ⟨hans, hdec, hcaller, hreach, hptr, hfdBound, hlenBound, hlenEq⟩,
    hwriteContract, hcallEvent⟩

theorem published_written_prefix_witness :
    PublishedWrittenPrefixOutcome [] [] := by
  unfold PublishedWrittenPrefixOutcome
  dsimp only
  simp [requestBytes, RowsToC, encode, cWriteFull, cWriteFullGo]
