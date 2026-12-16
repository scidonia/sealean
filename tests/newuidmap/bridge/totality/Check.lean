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

#print axioms Sealean.Newuidmap.Bridge.pinnedProfileFuel
#print axioms Sealean.Newuidmap.Bridge.getMapRangesFuel
#print axioms Sealean.Newuidmap.Bridge.verifyRangesFuel
#print axioms Sealean.Newuidmap.Bridge.writeMappingFuel
#print axioms Sealean.Newuidmap.Bridge.GetMapRangesOutcome
#print axioms Sealean.Newuidmap.Bridge.VerifyRangesOutcome
#print axioms Sealean.Newuidmap.Bridge.WriteMappingOutcome
#print axioms Sealean.Newuidmap.Bridge.pinned_fuel_bounds
#print axioms Sealean.Newuidmap.Bridge.PinnedMemProfile
#print axioms Sealean.Newuidmap.Bridge.PinnedPointerGlobal
#print axioms Sealean.Newuidmap.Bridge.PinnedOptionalPointerGlobals
#print axioms Sealean.Newuidmap.Bridge.PinnedDbNssProfile
#print axioms Sealean.Newuidmap.Bridge.PinnedLiteralReady
#print axioms Sealean.Newuidmap.Bridge.PinnedStringsProfile
#print axioms Sealean.Newuidmap.Bridge.PinnedFrameInvariant
#print axioms Sealean.Newuidmap.Bridge.PinnedStateProfile
#print axioms Sealean.Newuidmap.Bridge.PinnedRuntimeInvariant
#print axioms Sealean.Newuidmap.Bridge.ArgvStringsAt
#print axioms Sealean.Newuidmap.Bridge.MappingArrayProfile
#print axioms Sealean.Newuidmap.Bridge.PinnedPasswdProfile
#print axioms Sealean.Newuidmap.Bridge.PinnedBufferSpare
#print axioms Sealean.Newuidmap.Bridge.PinnedAdmissionState
#print axioms Sealean.Newuidmap.Bridge.GetMapRangesAdmission
#print axioms Sealean.Newuidmap.Bridge.VerifyRangesAdmission
#print axioms Sealean.Newuidmap.Bridge.WriteMappingAdmission
#print axioms Sealean.Newuidmap.Bridge.OracleTotalPost
#print axioms Sealean.Newuidmap.Bridge.PinnedWorldFrame
#print axioms Sealean.Newuidmap.Bridge.PinnedWorldFrameNoCreds
#print axioms Sealean.Newuidmap.Bridge.FramedPost
#print axioms Sealean.Newuidmap.Bridge.PinnedErrorReportPre
#print axioms Sealean.Newuidmap.Bridge.PinnedExitPre
#print axioms Sealean.Newuidmap.Bridge.PinnedCallocPre
#print axioms Sealean.Newuidmap.Bridge.PinnedCallocPost
#print axioms Sealean.Newuidmap.Bridge.PinnedStrcmpPre
#print axioms Sealean.Newuidmap.Bridge.PinnedStrcmpPost
#print axioms Sealean.Newuidmap.Bridge.PinnedSeteuidPre
#print axioms Sealean.Newuidmap.Bridge.PinnedClosePre
#print axioms Sealean.Newuidmap.Bridge.PinnedExternContract
#print axioms Sealean.Newuidmap.Bridge.pinnedTrivialTotalOracle
#print axioms Sealean.Newuidmap.Bridge.pinned_total_oracle_witness
#print axioms Sealean.Newuidmap.Bridge.PinnedEntry
#print axioms Sealean.Newuidmap.Bridge.SelectedStringsPinned
#print axioms Sealean.Newuidmap.Bridge.ResolvesTo
#print axioms Sealean.Newuidmap.Bridge.SelectedHelperResolutionPinned
#print axioms Sealean.Newuidmap.Bridge.SelectedBodiesPinned
#print axioms Sealean.Newuidmap.Bridge.StatusCellSafe
#print axioms Sealean.Newuidmap.Bridge.PinnedHelperPre
#print axioms Sealean.Newuidmap.Bridge.PinnedHelperPost
#print axioms Sealean.Newuidmap.Bridge.StatusCellOnlyChange
#print axioms Sealean.Newuidmap.Bridge.PinnedHelperPreserves
#print axioms Sealean.Newuidmap.Bridge.PinnedHelperContract
#print axioms Sealean.Newuidmap.Bridge.PinnedProfileContract
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.evalExpr_ident_local
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.evalExpr_ident_global
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.evalExpr_intConst
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.evalExpr_strLit
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.evalExpr_call_direct
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.evalExpr_call_indirect
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.evalExpr_memberPtr_none
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.evalExpr_member_none
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.evalExpr_postIncr
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.evalExpr_unary_not
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.evalExpr_unary_indirection
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.evalExpr_binary
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.evalExpr_assign
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.evalExpr_comma
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.evalExpr_stmtExpr
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.evalExpr_compound
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.evalLValue_ident_local
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.evalLValue_memberPtr_none
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.evalArgs_nil
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.evalArgs_cons
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.runInstrsWith_nop
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.runInstrsWith_enterScope
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.runInstrsWith_exitScope
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.runInstrsWith_goto
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.runInstrsWith_eval
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.runInstrsWith_jumpIfFalse
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.runInstrsWith_jumpIfTrue
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.runInstrsWith_ret_none
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.runInstrsWith_ret_some
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.runInstrsWith_decl
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.evalLValue_unary_indirection
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.evalExpr_ident_func
#print axioms Sealean.Newuidmap.Bridge.VerifyLemmas.evalExpr_cond
#print axioms Sealean.Newuidmap.Bridge.pinned_model_context_witness
#print axioms Sealean.Newuidmap.Bridge.totalityArgStrings
#print axioms Sealean.Newuidmap.Bridge.pinned_get_map_ranges_total
#print axioms Sealean.Newuidmap.Bridge.pinned_verify_ranges_total
#print axioms Sealean.Newuidmap.Bridge.pinned_write_mapping_total
#print axioms Sealean.Newuidmap.Bridge.pinned_selected_bodies_total
#print axioms Sealean.Newuidmap.Bridge.pinned_totality_refusal_witness
#print axioms Sealean.Newuidmap.Bridge.pinned_totality_allocation_witness
#print axioms Sealean.Newuidmap.Bridge.pinned_totality_write_failure_witness
#print axioms Sealean.Newuidmap.Bridge.pinned_totality_success_witness
#print axioms Sealean.Newuidmap.Bridge.pinned_totality_malformed_witness
