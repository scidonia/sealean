/-
The axiom census for the external contract interface and its fixture.
`check.sh` stages `Fixture.lean`, `OpaqueFixture.lean` and
`ContractFixture.lean`, elaborates this file, and requires exactly one
`#print axioms` report per listed theorem
within `{propext, Classical.choice, Quot.sound}` with no `sorryAx`.
-/
import Sealean.External
import Fixture
import OpaqueFixture
import ContractFixture

#print axioms Sealean.External.declareOpaque_shape
#print axioms Sealean.External.addOpaque_assumptions
#print axioms Sealean.External.addOpaque_lookup
#print axioms Sealean.External.trustBoundary_assumptions
#print axioms Sealean.External.trustBoundary_opaque_mem
#print axioms Sealean.External.modeled_entry_no_assumption
#print axioms Sealean.External.opaque_entry_no_transition
#print axioms Sealean.External.trustBoundary_modeled_mem
#print axioms Sealean.External.NamedAssumption.trust_label
#print axioms Sealean.External.NamedAssumption.assumption_id?
#print axioms Sealean.External.NamedAssumption.post
#print axioms Sealean.External.composed_single_thread
#print axioms Sealean.External.composed_assumption_visible
#print axioms Sealean.External.composed_assumption_post
#print axioms Sealean.External.composed_modeled_no_assumption
#print axioms Sealean.External.composed_opaque_no_transition
#print axioms ExternalBody_check
#print axioms ExternalBody_typed
#print axioms ExternalBody_mutant_check
#print axioms ExternalBody_mutant_typed
#print axioms ExternalBody_mutation
#print axioms ExternalBody_single_thread
#print axioms externalOpaqueAdd_trust
#print axioms externalOpaqueAdd_realized
#print axioms externalOpaqueAddEntry_shape
#print axioms externalRegistry_assumptions_eq
#print axioms externalComposed_single_thread_eq
#print axioms externalComposed_inputs_eq
#print axioms externalComposed_registry_eq
#print axioms externalComposed_boundary_eq
#print axioms externalComposed_assumptions_eq
#print axioms externalComposedBoundaryAssumptions
#print axioms externalNamedAssumptionFacts
#print axioms externalNamedAssumptionPost
#print axioms externalComposedPostWitness
#print axioms externalAccessorFacts
#print axioms Sealean.C.Source.ssStepAssumed_of_step
#print axioms Sealean.C.Source.ssStepAssumed_admissible
#print axioms Sealean.C.Source.ssStepAssumed_iff_sStepWith_of_not_externCall
#print axioms Sealean.C.Source.callStepAdmissible_opaque_iff
#print axioms Sealean.C.Source.callStepAdmissible_opaque_witness
#print axioms Sealean.C.Source.no_fault_ssStepAssumed_of_opaque_witness
#print axioms Sealean.C.Source.ssStepAssumed_of_externOpaque
#print axioms Sealean.External.composedWith_single_thread
#print axioms Sealean.External.composedWith_assumption_visible
#print axioms Sealean.External.composedWith_assumption_post
#print axioms Sealean.External.composedWith_modeled_no_assumption
#print axioms Sealean.External.composedWith_opaque_no_transition
#print axioms Sealean.External.composedWith_boundary_assumptions
#print axioms ExternalOpaqueBody_check
#print axioms ExternalOpaqueBody_typed
#print axioms ExternalOpaqueBody_mutant_check
#print axioms ExternalOpaqueBody_mutant_typed
#print axioms ExternalOpaqueBody_mutation
#print axioms opaqueAdd_trust
#print axioms opaqueAdd_realized
#print axioms opaqueRegistry_assumptions_eq
#print axioms ExternalOpaqueBody_returns_undef_heap
#print axioms ExternalOpaqueBody_single_thread
#print axioms opaqueComposed_boundary_eq
#print axioms opaqueComposed_assumptions_eq
#print axioms opaqueComposed_registry_eq
#print axioms opaqueComposed_single_thread_eq
#print axioms opaqueComposed_single_thread_claim
#print axioms opaqueComposed_assumption_visible
#print axioms opaqueComposed_named_assumption_in_boundary
#print axioms opaqueComposed_boundary_assumptions
#print axioms opaqueComposed_assumption_post
#print axioms opaqueComposed_modeled_no_assumption
#print axioms opaqueComposed_opaque_no_transition
#print axioms Sealean.External.SequentialContract.toSingleThreadTheorem
#print axioms Sealean.External.SequentialContract.toSingleThreadTheoremWith
#print axioms contractOpaqueAdd_trust
#print axioms contractOpaqueRegistry_assumptions_eq
#print axioms ContractBody_returns_undef_heap
#print axioms ContractBody_no_faults
#print axioms ContractBody_frame
#print axioms contractBodyFaults_empty
#print axioms contractBodyAssumptions_visible
#print axioms contractBodyAssumptions_pair
#print axioms contractBodyAssumptions_nonempty
#print axioms contractBodySatisfies
#print axioms contractBodySingleThread
#print axioms ContractOpaqueHelper_returns_undef_heap
#print axioms ContractOpaqueHelper_no_faults
#print axioms ContractOpaqueHelper_frame
#print axioms contractHelperFaults_empty
#print axioms contractHelperAssumptions_visible
#print axioms contractHelperAssumptions_pair
#print axioms contractHelperAssumptions_nonempty
#print axioms contractHelperSatisfiesWith
#print axioms contractHelperSingleThreadWith
#print axioms ContractBody_check
#print axioms ContractBody_typed
#print axioms ContractBody_mutant_check
#print axioms ContractBody_mutant_typed
#print axioms ContractBody_mutation
#print axioms ContractOpaqueHelper_check
#print axioms ContractOpaqueHelper_typed
#print axioms ContractOpaqueHelper_mutant_check
#print axioms ContractOpaqueHelper_mutant_typed
#print axioms ContractOpaqueHelper_mutation
#print axioms contractOpaqueAdd_realized
#print axioms contractLegacySupplied_retention
#print axioms contractRegistrySupplied_retention
#print axioms contractLegacyDefault_compatibility
#print axioms contractRegistryDefault_compatibility
