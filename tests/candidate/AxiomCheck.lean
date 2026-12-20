/-
The axiom census for the candidate commands' generated verdict and typing
theorems. `check.sh` stages `CandidateFixtures`, elaborates this file, and
requires exactly one `#print axioms` report per theorem within
`{propext, Classical.choice, Quot.sound}` with no `sorryAx`.
-/
import Sealean.C.Source.Candidate
import CandidateFixtures

#print axioms CandidateA_check
#print axioms CandidateB_check
#print axioms PinnedOriginal_check
#print axioms PinnedEdited_check
#print axioms SyncRead_check
#print axioms ExplicitHelper_check
#print axioms CandidateA_typed
#print axioms CandidateB_typed
#print axioms PinnedOriginal_typed
#print axioms PinnedEdited_typed
#print axioms SyncRead_typed
#print axioms ExplicitHelper_typed
