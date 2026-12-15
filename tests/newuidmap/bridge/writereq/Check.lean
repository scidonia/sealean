/-
The axiom census for the pinned write-request formalization.

`run.sh` builds `Sealean.Newuidmap.Bridge.WriteRequest` and
`Sealean.Newuidmap.Bridge.Write`, scans those modules plus `Eval.lean` and
`Exec.lean` for forbidden tokens,
elaborates this file and `Fixtures.lean`, and requires exactly one
`#print axioms` report per listed declaration, naming only the repository's
allowed axioms with no `sorryAx`. The fixture rows live in `Fixtures.lean`; the
kernel-checked statements live in the modules and their reports are the
evidence.
-/
import Sealean.Newuidmap.Bridge.WriteRequest
import Sealean.Newuidmap.Bridge.Write

open Sealean.Newuidmap.Bridge

#print axioms requestBytes_decode
#print axioms writeRequest_request_full
#print axioms writeRequest_rejected_no_request
#print axioms writeRequest_allocFailure_no_request
#print axioms MapRangeRecordAt
#print axioms MappingArrayRows
#print axioms ParsedMappingArray
#print axioms WriteCallObserved
#print axioms OutputInitializedPrefix
#print axioms WriteOracleContract
#print axioms EntryShape
#print axioms PinnedWriteRequest
#print axioms writeProbeMarker
#print axioms CapturedPre
#print axioms CapturedOutcome
#print axioms CapturedWriteCall
#print axioms captureBufferInitializedB
#print axioms captureBufferInitializedB_iff
#print axioms captureBufBlockPresentB
#print axioms captureBufExtentFitB
#print axioms observedPre
#print axioms observedOutcome
#print axioms observedCapture
#print axioms expectedPreWith
#print axioms expectedCaptureWith
#print axioms expectedPre
#print axioms encodeBoolU8
#print axioms encodeNatU8
#print axioms encodeIntU8
#print axioms encodeValU8
#print axioms encodeErrnoOptionU8
#print axioms writeCallCaptureEntries
#print axioms writeCallCaptureEntries_length
#print axioms writeCallCaptureEntries_injective
#print axioms writeCallOutcomeValidB
#print axioms writeCallOutcomeValidB_iff
#print axioms writeCallCaptureOracle
#print axioms writeCallCaptureOracle_target
#print axioms writeCallFaultOracle
#print axioms writeAllocFailOracle
#print axioms PinnedRunNoTargetWrite
#print axioms PinnedWriteMappingNoCall
#print axioms PinnedWriteMappingReach
#print axioms CallerPasswdBound
#print axioms CallerBound
#print axioms PinnedWriteRequestRealizes
#print axioms CapturedMapFileTargetBound
#print axioms CapturedInitializedPrefix
#print axioms WriteCallBoundaryObserved
#print axioms WriteCallOutcomeObserved
#print axioms witnessGrantInputs
#print axioms witnessBridgeParsedRow
#print axioms refusalInputs
#print axioms capturedPre_mem_equiv
#print axioms writeCall_captured_post
#print axioms parsedMappingArray_consumers
#print axioms pinned_shared_array_verify
#print axioms writeCall_boundary_observes
#print axioms cVerifyRangesWith_true_iff
#print axioms pinned_write_request_boundary
#print axioms pinned_write_request_decode_authorized
#print axioms pinned_write_request_initialized_prefix
#print axioms pinned_verify_refusal_no_request
#print axioms pinned_refusal_excludes_realization
#print axioms pinned_refusal_no_realized_request
#print axioms pinned_no_call_no_reach
#print axioms pinned_parse_refusal_no_request
#print axioms pinned_parse_refusal_no_boundary
#print axioms pinned_parse_refusal_no_realized_request
#print axioms pinned_allocation_failure_no_request
#print axioms pinned_row_allocation_refusal_no_request
#print axioms pinned_request_fault_free
#print axioms witness_fuel_bound
#print axioms pinned_exit_no_target_write
#print axioms pinned_ok_no_target_write
#print axioms pinned_refusal_exit_no_write
#print axioms pinned_allocation_exit_no_write
#print axioms witness_get_map_ranges_alloc_refusal
#print axioms pinned_write_request_witness
#print axioms pinned_selfmap_witness
#print axioms pinned_refusal_witness
#print axioms Sealean.C.Source.Admission.CTy.convertFrom
#print axioms Sealean.C.Source.Admission.CTy.convertFrom_i32_i64_neg_one
#print axioms Sealean.C.Source.Admission.applyBin_eq_i64_i32_neg_one
#print axioms Sealean.C.Source.Admission.exitBoundaryBlock
#print axioms Sealean.C.Source.Admission.exitBoundaryVal
#print axioms Sealean.C.Source.Admission.isExitBoundaryVal
#print axioms Sealean.C.Source.Admission.ExitBoundaryResult
#print axioms Sealean.C.Source.Admission.isExitBoundaryVal_eq_some_iff
#print axioms formatBlockLive
#print axioms ErrorReportPost
#print axioms ErrorReportOracleContract
#print axioms ExitBoundaryPost
#print axioms ExitBoundaryOracleContract
#print axioms failurePathOracle
#print axioms failurePathOracle_contracts
#print axioms witnessFailureBuf
#print axioms writeEioFailureOracle
#print axioms writeFullFailureOracle
#print axioms WriteFailureFirstAnswer
#print axioms refusalOracle
#print axioms allocFailureOracle
#print axioms malformedUpperBytes
#print axioms malformedInputs
#print axioms malformedBaseOracle
#print axioms malformedOracle
#print axioms failureWitnessState
#print axioms malformedWitnessState
#print axioms malformedArgvBlock
#print axioms pinned_write_full_failure_witness
#print axioms pinned_refusal_exit_boundary_witness
#print axioms pinned_row_allocation_failure_witness
#print axioms pinned_malformed_input_refusal_witness
#print axioms pinned_buffer_allocation_exit_boundary_witness
#print axioms pinned_exercised_paths_defined
