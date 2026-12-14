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
#print axioms byteDenotes_iff_denotes
#print axioms base0Accepts_iff_accepts
#print axioms base0_parseRef_ok_iff
#print axioms parseRowsBytes_sound
#print axioms parseRowsBytes_accepts
#print axioms a2iRefBytes_eq_zero_iff
#print axioms a2iRefBytes_eq_neg_one_iff
#print axioms a2iErrnoBytes_eq_range_iff
#print axioms strtoumaxBase0_hex_witness
#print axioms strtoumaxBase0_octal_witness
#print axioms strtoumaxBase0_negative_witness
#print axioms strtoumaxBase0_overflow_witness
#print axioms strtoimaxBase0_min_witness
#print axioms strtoimaxBase0_overflow_witness
#print axioms externStep_base0_post
#print axioms witnessOracle_base0_witnessArgs
#print axioms pinned_conversion_externStep
#print axioms pinned_conversion_consumer
