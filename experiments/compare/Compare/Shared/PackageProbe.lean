import Iris.ProgramLogic.Language
import Iris.ProgramLogic.WeakestPre
import Iris.ProgramLogic.TotalWeakestPre
import Iris.ProgramLogic.Adequacy
import Iris.ProgramLogic.TotalAdequacy
import Iris.ProgramLogic.Atomic

#check @Iris.ProgramLogic.Language
#check @Iris.ProgramLogic.PrimStep
#check @Iris.ProgramLogic.ToVal
#check @Iris.ProgramLogic.PrimStep.NotStuck
#check @Iris.ProgramLogic.Language.val_stuck
#check @Iris.StateInterp
#check @Iris.IrisGS_gen
#check @Iris.wp.pre
#check @Iris.wp_unfold
#check @Iris.twp.unfold
#check @Iris.twp.induction
#check @Iris.twp.value_fupd'
#check @Iris.ProgramLogic.wp_step
#check @Iris.ProgramLogic.wptp
#check @Iris.ProgramLogic.wp_not_stuck
#check @Iris.ProgramLogic.wp_strong_adequacy_gen
#check @Iris.ProgramLogic.wp_strong_adequacy
#check @Iris.ProgramLogic.wp_adequacy_gen
#check @Iris.ProgramLogic.wp_adequacy
#check @Iris.ProgramLogic.twptp.unfold
#check @Iris.ProgramLogic.twp_total
#check @Iris.atomic_wp
#check @Iris.atomic_wp_seq

#print axioms Iris.wp_unfold
#print axioms Iris.twp.unfold
#print axioms Iris.twp.induction
#print axioms Iris.twp.value_fupd'
#print axioms Iris.ProgramLogic.wp_not_stuck
#print axioms Iris.ProgramLogic.wp_strong_adequacy_gen
#print axioms Iris.ProgramLogic.wp_adequacy_gen
#print axioms Iris.ProgramLogic.twp_total
#print axioms Iris.atomic_wp_seq
