/-
The axiom census for the pilot flow bridge.

`run.sh` builds `Sealean.Newuidmap.Bridge.Pilot`, elaborates this file, and
requires exactly one `#print axioms` report per listed declaration, naming only
the repository's allowed axioms with no `sorryAx`. The kernel-checked statements
live in the module; the three witness theorems are its non-vacuity evidence.
-/
import Sealean.Newuidmap.Bridge.Pilot

open Sealean.Newuidmap.Bridge

#print axioms flow_getMapRanges
#print axioms flow_verify_of_decision
#print axioms flow_delivered
#print axioms flow_auth_reject
#print axioms flow_parse_reject
#print axioms flow_row_alloc_reject
#print axioms flow_buffer_alloc_failure
#print axioms flow_write_failure
#print axioms shippedProgram_no_flow
#print axioms flow_externs_unrouted
#print axioms haveSubUids_frame_shortfall
#print axioms flow_delivered_emptyRequest
#print axioms flow_auth_reject_gapped
#print axioms flow_buffer_alloc_failure_occupiedHeap
