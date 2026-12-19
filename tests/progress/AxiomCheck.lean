/-
The axiom census for the typing, progress, classification and witness
theorems of the source semantics.
-/
import Sealean.C.Source.Progress

#print axioms Sealean.C.Source.stmtTyping_retSafe
#print axioms Sealean.C.Source.funcTyping_retSafe
#print axioms Sealean.C.Source.programTyping_retSafe
#print axioms Sealean.C.Source.programTyping_lookup_retSafe
#print axioms Sealean.C.Source.initState_stateSafe
#print axioms Sealean.C.Source.admittedEntry_stateSafe
#print axioms Sealean.C.Source.SResume_safe
#print axioms Sealean.C.Source.SResumeRet_safe
#print axioms Sealean.C.Source.resume_step_stateSafe
#print axioms Sealean.C.Source.resumeRet_step_stateSafe
#print axioms Sealean.C.Source.loopEnter_step_stateSafe
#print axioms Sealean.C.Source.SStep_safe
#print axioms Sealean.C.Source.stuck_shape
#print axioms Sealean.C.Source.stuck_of_retNone
#print axioms Sealean.C.Source.safe_has_step
#print axioms Sealean.C.Source.safe_terminal_or_step
#print axioms Sealean.C.Source.reach_stateSafe
#print axioms Sealean.C.Source.reachable_progress
#print axioms Sealean.C.Source.reachable_step_closed
#print axioms Sealean.C.Source.call_step_stateSafe
#print axioms Sealean.C.Source.return_step_stateSafe
#print axioms Sealean.C.Source.admittedEntry_progress
#print axioms Sealean.C.Source.admittedEntry_not_stuck
#print axioms Sealean.C.Source.no_step_SRunN
#print axioms Sealean.C.Source.stuck_not_halts
#print axioms Sealean.C.Source.stuck_not_diverges
#print axioms Sealean.C.Source.halting_not_diverging
#print axioms Sealean.C.Source.SHaltsTo_exists_step
#print axioms Sealean.C.Source.returning_not_stuck
#print axioms Sealean.C.Source.faulting_not_stuck
#print axioms Sealean.C.Source.diverging_not_stuck
#print axioms Sealean.C.Source.returning_not_diverging
#print axioms Sealean.C.Source.faulting_not_diverging
#print axioms Sealean.C.Source.returning_not_faulting
#print axioms Sealean.C.Source.faulting_not_returning
#print axioms Sealean.C.Source.stuckState_stuck
#print axioms Sealean.C.Source.stuckState_not_halts
#print axioms Sealean.C.Source.stuckState_not_diverges
#print axioms Sealean.C.Source.stuckState_not_admitted
#print axioms Sealean.C.Source.callStuck_step
#print axioms Sealean.C.Source.callStuckReached_stuck
#print axioms Sealean.C.Source.callStuck_reachable_stuck
#print axioms Sealean.C.Source.callStuck_unadmitted
#print axioms Sealean.C.Source.spinProg_check
#print axioms Sealean.C.Source.spin_admitted
#print axioms Sealean.C.Source.spinState_diverges
#print axioms Sealean.C.Source.spinState_not_halts
#print axioms Sealean.C.Source.twoStmt_returning
#print axioms Sealean.C.Source.unresolved_faulting
#print axioms Sealean.C.Source.unresolved_not_returning
#print axioms Sealean.C.Source.twoStmt_not_faulting
#print axioms Sealean.C.Source.four_witnesses_distinct
#print axioms Sealean.C.Source.twoStmtProg_check
#print axioms Sealean.C.Source.twoStmtProg_not_wellFormed
#print axioms Sealean.C.Source.spinProg_not_wellFormed
#print axioms Sealean.C.Source.unresolvedProg_not_check
#print axioms Sealean.C.Source.returnState_admitted
#print axioms Sealean.C.Source.faultState_not_admitted
#print axioms Sealean.C.Source.four_witnesses_pairwise_distinct
