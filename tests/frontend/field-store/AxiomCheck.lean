/-
The axiom census for the field-address and field-store inference laws and the
field-store fixture theorems. `check.sh` builds the modules, stages
`FieldStoreFixture`, elaborates this file, and requires exactly one
`#print axioms` report per census name within `{propext, Classical.choice,
Quot.sound}` with no `sorryAx`.
-/
import Sealean.C.Source.Typing
import FieldStoreFixture

#print axioms Sealean.C.Source.inferExprWith_addrOfField_lowers
#print axioms Sealean.C.Source.inferLValueWith_field_lowers
#print axioms Sealean.C.Source.inferExprWith_checks
#print axioms Sealean.C.Source.inferLValueWith_checks
#print axioms Sealean.C.Source.inferExprWith_sound
#print axioms Sealean.C.Source.inferLValueWith_sound
#print axioms fieldStore_inferLValue
#print axioms fieldAddr_inferExpr
#print axioms unknownField_refusal_named
#print axioms syncSlice_prog_checks
#print axioms syncSlice_prog_typed
#print axioms shipped_progs_check
#print axioms shipped_progs_typed
#print axioms mutation_changes_term
