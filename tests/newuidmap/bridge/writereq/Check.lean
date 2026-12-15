/-
The axiom census for the pinned write-request formalization.

`run.sh` builds `Sealean.Newuidmap.Bridge.WriteRequest` and
`Sealean.Newuidmap.Bridge.Write`, scans both modules for forbidden tokens,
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
#print axioms MapFileTargetBound
#print axioms EntryShape
#print axioms PinnedWriteRequest
#print axioms PinnedWriteRequestRealizes
#print axioms writeProbeMarker
#print axioms writeProbeOracle
#print axioms PinnedWriteMappingReach
#print axioms PinnedWriteMappingNoCall
#print axioms CallerPasswdBound
#print axioms CallerBound
#print axioms PinnedAllocationExitNoWrite
#print axioms witnessGrantInputs
#print axioms witnessBridgeParsedRow
#print axioms refusalInputs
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
#print axioms pinned_allocation_exit_no_write
#print axioms pinned_refusal_forecloses_write
#print axioms pinned_parse_refusal_no_request
#print axioms pinned_parse_refusal_no_boundary
#print axioms pinned_parse_refusal_no_realized_request
#print axioms pinned_allocation_failure_no_request
#print axioms pinned_row_allocation_refusal_no_request
#print axioms pinned_request_fault_free
#print axioms witness_fuel_bound
#print axioms pinned_write_request_witness
#print axioms pinned_selfmap_witness
#print axioms pinned_refusal_witness
