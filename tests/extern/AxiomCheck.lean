/-
The axiom census for the typed-call extern contract registry, the registry-
aware typing/execution soundness theorems, the source-registry reconciliation
theorems, the frozen signature-table invariants, and the downstream and
negative fixtures. `check.sh` builds the modules, stages `Fixture` and
`Negative`, elaborates this file, and requires exactly one `#print axioms`
report per census name within `{propext, Classical.choice, Quot.sound}` with
no `sorryAx`.
-/
import Sealean.C.Source.ExternStep
import Sealean.C.Source.ExternSig
import Fixture
import Negative

#print axioms Sealean.C.Source.ExternRegistry.lookup_extend
#print axioms Sealean.C.Source.ExternRegistry.assumptions_extend
#print axioms Sealean.C.Source.kernel_satisfies_exec
#print axioms Sealean.C.Source.ExternEntry.toKernel
#print axioms Sealean.C.Source.opaque_entry_shape
#print axioms Sealean.C.Source.ResolveError.message_names_symbol
#print axioms Sealean.C.Source.mallocKernel_satisfies
#print axioms Sealean.C.Source.mallocPost_fresh
#print axioms Sealean.C.Source.freePost_release'
#print axioms Sealean.C.Source.calloc_satisfies
#print axioms Sealean.C.Source.callocPost_ownership
#print axioms Sealean.C.Source.realloc_satisfies
#print axioms Sealean.C.Source.reallocPost_ownership
#print axioms Sealean.C.Source.memcpy_satisfies
#print axioms Sealean.C.Source.memcpyPost_result
#print axioms Sealean.C.Source.opaque_call_under_assumption
#print axioms Sealean.C.Source.defaultExternRegistry_assumptions
#print axioms Sealean.C.Source.defaultExternRegistry_all_modeled
#print axioms Sealean.C.Source.assignable_sound
#print axioms Sealean.C.Source.void_ptr_assignable
#print axioms Sealean.C.Source.resolveTypedCall_sound
#print axioms Sealean.C.Source.checkStmtWithExtern_sound
#print axioms Sealean.C.Source.checkProgramWithExtern_sound
#print axioms Sealean.C.Source.externExecWith_modeled_post
#print axioms Sealean.C.Source.externOpaque_step_under_realized
#print axioms Sealean.C.Source.memcpyPost_footprint
#print axioms Sealean.C.Source.allocPost_not_CallEffect_Holds
#print axioms Sealean.C.Source.libSig_realloc_none
#print axioms Sealean.C.Source.registry_signatures_agree_frozen
#print axioms Sealean.C.Source.libSig_covers_rows
#print axioms Sealean.C.Source.libSig_agrees_signatures
#print axioms Sealean.C.Source.externSigTable_length
#print axioms Sealean.C.Source.externSigTable_frozen_length
#print axioms Sealean.C.Source.externSigTable_names_nodup
#print axioms Sealean.C.Source.libSig_witness_getpwnam
#print axioms Sealean.C.Source.libSig_witness_memcpy_unchanged
#print axioms acme_registered_and_assumed
#print axioms acme_call_under_assumption
#print axioms acme_registration_usable
#print axioms malloc_dest_typed
#print axioms acme_program_checks
#print axioms acme_program_typed
#print axioms witnessOpaqueContract_realized
#print axioms witness_opaque_step
#print axioms negative_resolution_failures
#print axioms negative_diagnostics_name_symbol
