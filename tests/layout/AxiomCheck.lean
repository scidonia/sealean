/-
The axiom census for the layout-registry soundness theorems and the layout
fixture theorems. `check.sh` builds the modules, stages
`LayoutFixture`, elaborates this file, and requires exactly one `#print axioms`
report per census name within `{propext, Classical.choice, Quot.sound}` with no
`sorryAx`.
-/
import Sealean.C.Source.Typing
import LayoutFixture

#print axioms Sealean.C.Source.layoutError?_none_iff
#print axioms Sealean.C.Source.fieldCheckWith_sound
#print axioms Sealean.C.Source.addrFieldCheckWith_sound
#print axioms Sealean.C.Source.decayCheckWith_sound
#print axioms Sealean.C.Source.offsetofCheckWith_sound
#print axioms Sealean.C.Source.checkExprWith_sound
#print axioms Sealean.C.Source.checkLValueWith_sound
#print axioms Sealean.C.Source.checkArgsWith_sound
#print axioms Sealean.C.Source.checkVarArgsWith_sound
#print axioms Sealean.C.Source.checkLibArgsWith_sound
#print axioms Sealean.C.Source.initTypingBWith_sound
#print axioms Sealean.C.Source.checkStmtWith_sound
#print axioms Sealean.C.Source.checkProgramWith_sound
#print axioms layoutOK_syncSem
#print axioms layoutOK_rejects_outOfBounds
#print axioms layoutOK_rejects_misaligned
#print axioms layoutOK_rejects_nonMultiple
#print axioms registries_coexist
#print axioms checkExprWith_syncSem
#print axioms sliceProgram_checks_syncSem
#print axioms shipped_registry_rejects_syncSem
#print axioms inferExprWith_wrongOffset_refused
#print axioms inferExprWith_wrongSize_refused
#print axioms layoutOK_gates_field_check
