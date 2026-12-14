/-
The kernel census and executable guards of the pinned continuous witness.

`run.sh --witness-axioms` builds `Sealean.Newuidmap.Bridge.Pinned`, elaborates
this file, and requires exactly one `#print axioms` report per listed theorem,
naming only the repository's allowed axioms with no `sorryAx`. The eight
`#guard` rows exercise the fixture constants, state readiness, static
`verify_ranges` dispatch, the base-0 digit scanner, and two oracle answers.
-/
import Sealean.Newuidmap.Bridge.Pinned

open Sealean.Newuidmap.Bridge

#guard witnessRowUpper == 1000 && witnessRowLower == 100000 &&
  witnessRowCount == 1 && witnessRowUpper != witnessRowLower
#guard witnessRowBytes ==
  [49, 48, 48, 48, 32, 49, 48, 48, 48, 48, 48, 32, 49, 10]
#guard witnessBufsize == 67 && witnessFormatBytes ==
  [37, 108, 117, 32, 37, 108, 117, 32, 37, 108, 117, 10]
#guard WitnessStateReadyB witnessState
#guard witnessVerifyRangesFunc.name == "verify_ranges" &&
  witnessVerifyRangesFunc.unit == "newuidmap" &&
  witnessVerifyRangesFunc.static
#guard witnessBase0Scan [49, 48, 48, 48] == some (1000, 4) &&
  witnessBase0Scan [49, 48, 48, 48, 48, 48] == some (100000, 6) &&
  witnessBase0Scan [49] == some (1, 1)
#guard (witnessOracle witnessState.world "__errno_location" []).map Prod.snd ==
  some Sealean.Extern.errnoPointer
#guard (witnessOracle witnessState.world "geteuid" []).map Prod.snd ==
  some (.int (witnessPwUid : Int))

#print axioms witness_imported_bodies
#print axioms witnessState_ready
#print axioms witness_verify_ranges_dispatch
#print axioms witnessOracle_realizes
#print axioms witness_stages
#print axioms witness_continuous
#print axioms have_range_grant_reachable
#print axioms selfmap_branch_reachable
#print axioms verify_range_refusal_reachable
#print axioms witness_row_encoding
#print axioms pinned_witness_delivery
