/-
The axiom census for the all-input totality and fault-freedom formalization.

`run.sh` builds `Sealean.Newuidmap.Bridge.Totality`, scans that module for
forbidden tokens, elaborates this file and `Fixtures.lean`, and requires
exactly one `#print axioms` report per listed declaration, naming only the
repository's allowed axioms with no `sorryAx`. The fixture rows live in
`Fixtures.lean`; the kernel-checked statements live in the module and their
reports are the evidence.

Regenerate this file and the harness census with `census.sh --write` when the
module's public declarations change.
-/
import Sealean.Newuidmap.Bridge.Totality

open Sealean.Newuidmap.Bridge

#print axioms pinnedProfileFuel
#print axioms getMapRangesFuel
#print axioms verifyRangesFuel
#print axioms writeMappingFuel
#print axioms GetMapRangesOutcome
#print axioms VerifyRangesOutcome
#print axioms WriteMappingOutcome
#print axioms pinned_fuel_bounds
#print axioms PinnedMemProfile
#print axioms PinnedPointerGlobal
#print axioms PinnedOptionalPointerGlobals
#print axioms PinnedDbNssProfile
#print axioms PinnedLiteralReady
#print axioms PinnedStringsProfile
#print axioms PinnedFrameInvariant
#print axioms PinnedStateProfile
#print axioms PinnedRuntimeInvariant
#print axioms ArgvStringsAt
#print axioms MappingArrayProfile
#print axioms PinnedPasswdProfile
#print axioms PinnedBufferSpare
#print axioms PinnedAdmissionState
#print axioms GetMapRangesAdmission
#print axioms VerifyRangesAdmission
#print axioms WriteMappingAdmission
#print axioms OracleTotalPost
#print axioms PinnedWorldFrame
#print axioms PinnedWorldFrameNoCreds
#print axioms FramedPost
#print axioms PinnedErrorReportPre
#print axioms PinnedExitPre
#print axioms PinnedCallocPre
#print axioms PinnedCallocPost
#print axioms PinnedStrcmpPre
#print axioms PinnedStrcmpPost
#print axioms PinnedSeteuidPre
#print axioms PinnedClosePre
#print axioms PinnedExternContract
#print axioms pinnedTrivialTotalOracle
#print axioms pinned_total_oracle_witness
#print axioms PinnedEntry
#print axioms SelectedStringsPinned
#print axioms ResolvesTo
#print axioms SelectedHelperResolutionPinned
#print axioms SelectedBodiesPinned
#print axioms PinnedHelperPre
#print axioms PinnedHelperPost
#print axioms StatusCellOnlyChange
#print axioms PinnedHelperPreserves
#print axioms PinnedHelperContract
#print axioms PinnedProfileContract
#print axioms pinned_model_context_witness
#print axioms pinned_get_map_ranges_total
#print axioms pinned_verify_ranges_total
#print axioms pinned_write_mapping_total
#print axioms pinned_selected_bodies_total
#print axioms totalityArgStrings
#print axioms pinned_totality_success_witness
#print axioms pinned_totality_malformed_witness
#print axioms pinned_totality_refusal_witness
#print axioms pinned_totality_allocation_witness
#print axioms pinned_totality_write_failure_witness
