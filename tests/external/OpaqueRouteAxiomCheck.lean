/-
The axiom census for the nine generated theorems of the E3 C-text route
fixture. `check-e3.sh` elaborates this file and requires exactly one
`#print axioms` report per listed theorem within `{propext, Classical.choice,
Quot.sound}` with no `sorryAx`.
-/
import Sealean.External
import OpaqueRouteFixture

#print axioms RoutePinnedHelper_check
#print axioms RoutePinnedHelper_mutant_check
#print axioms RouteCandidateHelper_check
#print axioms RouteCandidateBound_check
#print axioms RoutePinnedHelper_typed
#print axioms RoutePinnedHelper_mutant_typed
#print axioms RouteCandidateHelper_typed
#print axioms RouteCandidateBound_typed
#print axioms RoutePinnedHelper_mutation
