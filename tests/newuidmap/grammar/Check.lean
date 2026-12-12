/-
The axiom census for the source-typing surface the newuidmap admission
extends.

Every soundness theorem the admission rests on is reported here.
`check.sh --axioms` elaborates this file and requires each report to name only
the repository's allowed axioms (`propext`, `Classical.choice`, `Quot.sound`)
and no `sorryAx`.
-/
import Sealean.C.Source.Typing

#print axioms Sealean.C.Source.libAssignable_sound
#print axioms Sealean.C.Source.checkVarArgs_sound
#print axioms Sealean.C.Source.checkLibArgs_sound
#print axioms Sealean.C.Source.checkExpr_sound
#print axioms Sealean.C.Source.checkStmt_sound
#print axioms Sealean.C.Source.offsetofCheck_sound
