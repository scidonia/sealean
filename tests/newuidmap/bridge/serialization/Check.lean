/-
The axiom census for the serialization bridge.

`run.sh` builds `Sealean.Newuidmap.Bridge.Serialization`, elaborates this file,
and requires exactly one `#print axioms` report per listed declaration, naming
only the repository's allowed axioms with no `sorryAx`. Twenty-seven names are
the module's own theorems; nine are the inherited carriers its proofs rest on.
The thirty-six reports in total include the eight row-formatting contracts. The
evaluator-level guard rows live in `Fixtures.lean`, so this file stays a pure
census.
-/
import Sealean.Newuidmap.Bridge.Serialization

#print axioms Sealean.Newuidmap.Bridge.seprintfStep_some_iff
#print axioms Sealean.Newuidmap.Bridge.bytesAt_length
#print axioms Sealean.Newuidmap.Bridge.memBytesEq_memWriteBytes
#print axioms Sealean.Newuidmap.Bridge.bytesAt_memWriteBytes
#print axioms Sealean.Newuidmap.Bridge.bytesAt_memWriteBytes_disjoint
#print axioms Sealean.Newuidmap.Bridge.bytesAt_of_BytesAt
#print axioms Sealean.Newuidmap.Bridge.sourceRequestBytes_of_executor
#print axioms Sealean.Newuidmap.Bridge.emptyRequest_run
#print axioms Sealean.Newuidmap.Bridge.emptyRequest_refines
#print axioms Sealean.Newuidmap.Bridge.executorRequestBytes_nil
#print axioms Sealean.Newuidmap.Bridge.sourceRequestBytes_nil
#print axioms Sealean.Newuidmap.Bridge.vsnprintfPost_underdetermined
#print axioms Sealean.Newuidmap.Bridge.externExec_seprintf
#print axioms Sealean.Newuidmap.Bridge.externCallExec_seprintf_ne_ok
#print axioms Sealean.Newuidmap.Bridge.sStep_seprintf_faults
#print axioms Sealean.Newuidmap.Bridge.seprintf_not_a_row
#print axioms Sealean.Newuidmap.Bridge.vsnprintf_is_a_row
#print axioms Sealean.Newuidmap.Bridge.executorBytes_of_externStep
#print axioms Sealean.Newuidmap.Bridge.mallocMem_fresh_ne_errnoCell
#print axioms Sealean.C.Source.Admission.ExecutorRefines
#print axioms Sealean.C.Source.Admission.externStep_post
#print axioms Sealean.Extern.memWriteBytes_cell_self
#print axioms Sealean.Extern.memWriteBytes_cell_out
#print axioms Sealean.C.Obj.storeScalar_frame
#print axioms Sealean.Newuidmap.loopEncode_from_zero
#print axioms Sealean.Newuidmap.loopEncode_rows
#print axioms Sealean.Newuidmap.bytesAt_writeBytes
#print axioms Sealean.C.Source.Admission.executorRefines_witness
#print axioms Sealean.Newuidmap.Bridge.formatRowPost_unique
#print axioms Sealean.Newuidmap.Bridge.formatRowPost_implies_vsnprintfPost
#print axioms Sealean.Newuidmap.Bridge.formatRowArgs_bytesAt_decode
#print axioms Sealean.Newuidmap.Bridge.formatRowPost_exact_bytes
#print axioms Sealean.Newuidmap.Bridge.externStep_vsnprintf_post
#print axioms Sealean.Newuidmap.Bridge.executorFormatRow_of_externStep
#print axioms Sealean.Newuidmap.Bridge.witnessOracle_formatterContract
#print axioms Sealean.Newuidmap.Bridge.pinned_serialization_consumer
