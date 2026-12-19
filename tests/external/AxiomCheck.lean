/-
The axiom census for the external contract interface and its fixture.
`check.sh` stages `Fixture.lean`, elaborates this file, and requires exactly
one `#print axioms` report per listed theorem within
`{propext, Classical.choice, Quot.sound}` with no `sorryAx`.
-/
import Sealean.External
import Fixture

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
