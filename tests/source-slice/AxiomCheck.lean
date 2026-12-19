/-
The axiom census for the pinned-slice commands' generated verdict, typing and
mutation theorems. `check.sh` stages `SliceFixtures`, elaborates this file,
and requires exactly one `#print axioms` report per theorem within
`{propext, Classical.choice, Quot.sound}` with no `sorryAx`.
-/
import Sealean.C.Source.PinnedSlice
import SliceFixtures

#print axioms SliceA_check
#print axioms SliceA_typed
#print axioms SliceA_mutant_check
#print axioms SliceA_mutant_typed
#print axioms SliceA_mutation
#print axioms SliceB_check
#print axioms SliceB_typed
#print axioms SliceB_mutant_check
#print axioms SliceB_mutant_typed
#print axioms SliceB_mutation
#print axioms FieldStoreSlice_check
#print axioms FieldStoreSlice_typed
#print axioms FieldStoreSlice_mutant_check
#print axioms FieldStoreSlice_mutant_typed
#print axioms FieldStoreSlice_mutation
