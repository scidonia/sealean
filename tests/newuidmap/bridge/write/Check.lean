/-
The axiom census for the write-request bridge.

`run.sh` builds `Sealean.Newuidmap.Bridge.Write`, elaborates this file and
`Fixtures.lean`, and requires exactly one `#print axioms` report per listed
declaration, naming only the repository's allowed axioms with no `sorryAx`. The
evaluator-level fixture rows live in `Fixtures.lean`; the kernel-checked
statements live in the module and their reports are the evidence.
-/
import Sealean.Newuidmap.Bridge.Write

open Sealean.Newuidmap.Bridge

#print axioms cWriteFull_bytes_spec
#print axioms cWriteFullGo_eintr
#print axioms eintr_is_not_eio
#print axioms writePost_outcome
#print axioms writePost_failure_errno
#print axioms writeFullKernel_post_heap
#print axioms allocation_failure_caller_side
#print axioms writeAdmitted
#print axioms writeRequest_observable
#print axioms shippedProgram_no_write_full
#print axioms externStep_write_full
#print axioms externStep_write_eio
#print axioms executorRefines_transfer
#print axioms seven_run_ok
#print axioms executorRefines_transfer_seven
#print axioms cWriteFull_not_value_determined
#print axioms seven_frame_block_outside_source_heap
#print axioms writeTranscribe_witness
