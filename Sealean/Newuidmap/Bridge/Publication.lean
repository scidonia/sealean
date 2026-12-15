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

theorem published_local_file_realizes (s : StableDelegationSnapshot)
    (req : PinnedWriteRequest) (h : PublishedWriteBoundary s req) :
    PinnedWriteRequestRealizes req (stableVerifier s) (stableSnapshotAnswer s) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

theorem published_written_prefix_outcome (rows : List ParsedRow)
    (steps : List WriteStep) :
    PublishedWrittenPrefixOutcome rows steps := by
  sorry

theorem published_stable_boundary_witness :
    ∃ (s : StableDelegationSnapshot) (req : PinnedWriteRequest)
      (v : Verifier) (ans : BackendAnswers) (capture : CapturedWriteCall),
      PublishedWriteBoundary s req ∧
        PinnedWriteRequestRealizes req v ans ∧
        WriteOracleContract req.o ∧
        PublishedWriteCallEvent req capture := by
  sorry

theorem published_written_prefix_witness :
    PublishedWrittenPrefixOutcome [] [] := by
  sorry
