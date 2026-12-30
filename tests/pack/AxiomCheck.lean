/-
The axiom census for the source-pinned pack kernel: the emitted check and
typing theorems, the contract satisfaction and retained-result theorems, and
the exported source rules and relocated continuation helpers.
-/
import Sealean.C.Source.PackNonzero

#print axioms Sealean.C.Source.cPackProgram_check
#print axioms Sealean.C.Source.cPackProgram_typed
#print axioms Sealean.C.Source.cPack_satisfies
#print axioms Sealean.C.Source.cPack_result

#print axioms Sealean.C.Source.sRunN_append
#print axioms Sealean.C.Source.plugK
#print axioms Sealean.C.Source.SResume_not_ret
#print axioms Sealean.C.Source.SResume_plug_step
#print axioms Sealean.C.Source.SResumeRet_plug_step
#print axioms Sealean.C.Source.SStep_plug_step
#print axioms Sealean.C.Source.SRunN_plug_step

#print axioms Sealean.C.Source.sStep_seq
#print axioms Sealean.C.Source.sStep_block
#print axioms Sealean.C.Source.sStep_ite_true
#print axioms Sealean.C.Source.sStep_ite_false
#print axioms Sealean.C.Source.sStep_decl_seq
#print axioms Sealean.C.Source.sStep_assignLocal_seq
#print axioms Sealean.C.Source.sStep_assignHeap_seq
#print axioms Sealean.C.Source.sStep_retSome_stop
#print axioms Sealean.C.Source.sStep_loop_true
#print axioms Sealean.C.Source.sStep_loop_false
#print axioms Sealean.C.Source.sRunN_loop_iterations_from
#print axioms Sealean.C.Source.sRunN_loop_counted
#print axioms Sealean.C.Source.sRunN_loop_exit
