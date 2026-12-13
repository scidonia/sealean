/-
The axiom census for the newuidmap C-semantics bridge interface and the
conversion pilot's measured gap.

`run.sh` builds the two bridge modules, elaborates this file and `Fixtures.lean`,
and requires exactly one `#print axioms` report per listed declaration, naming
only the repository's allowed axioms with no `sorryAx`. The evaluator-level
fixture rows live in `Fixtures.lean`; the kernel-checked statements live in the
modules and their reports are the evidence.
-/
import Sealean.Newuidmap.Bridge.Interface
import Sealean.Newuidmap.Bridge.Conversion

open Sealean.Newuidmap.Bridge

#print axioms returned_eq_some
#print axioms ExecBridge.obs_unique
#print axioms twoStmt_halts
#print axioms twoStmt_returns
#print axioms twoStmtBridge
#print axioms shippedProgram_no_conversion
#print axioms extern_layer_strtoumax
#print axioms sStep_strtoumax_externCall
#print axioms strtoumax_contract_base_zero
#print axioms contractCall_strtoumax_base_zero
#print axioms memOfWorld_errno_blind
#print axioms evalAddr_local_faults
#print axioms externContractsHold_memcpy
#print axioms not_externContractsHold_unregistered
