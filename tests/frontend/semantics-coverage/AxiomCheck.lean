/-
The kernel axiom census for the semantics-coverage item's theorem modules.

`tests/frontend/semantics-coverage/run.sh --axioms` requires exactly one
`#print axioms` report per name below, each naming only `propext`,
`Classical.choice` and `Quot.sound` (or no axiom at all), and no `sorryAx`
anywhere. `ExecutorRefines` is a definition, not a theorem, and is therefore
not censused. This file defines nothing; it is elaborated with `lake env lean`,
not run with `--run`.
-/
import Sealean.C.Source.Admission.Coverage
import Sealean.C.Source.Admission.Reconcile
import Sealean.C.Source.Admission.Refinement

#print axioms Sealean.C.Source.Admission.ladder_length
#print axioms Sealean.C.Source.Admission.ladder_nodup
#print axioms Sealean.C.Source.Admission.ladder_covers
#print axioms Sealean.C.Source.Admission.ladder_no_orphan
#print axioms Sealean.C.Source.Admission.ladder_reasoned
#print axioms Sealean.C.Source.Admission.ladder_no_unowned_residual
#print axioms Sealean.C.Source.Admission.errnoOfCode_errnoCodeOf
#print axioms Sealean.C.Source.Admission.readErrno_writeErrno
#print axioms Sealean.C.Source.Admission.externStep_post
#print axioms Sealean.C.Source.Admission.externStep_malloc_reconciled
#print axioms Sealean.C.Source.Admission.executorRefines_witness
