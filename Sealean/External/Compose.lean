/-
Single-thread theorem consumption and composition over external inputs,
registry entries and named assumptions.

`SingleThreadTheorem` is the stable consumed statement over SeaLean's
sequential source semantics: existence, terminal uniqueness, fault freedom and
non-divergence, with no additional premise or conclusion. `composeExternal`
packages a caller-supplied theorem with the supplied inputs, effective
registry, trust-boundary metadata and visible named assumptions, and exposes
them through the `ComposedResult` accessors. An optional `SequentialContract`
supplied to composition is carried on the result, with its postcondition and
heap footprint available through the contract accessors. SeaLean does not
invent the body theorem and does not discharge an assumption.
-/
import Sealean.External.Inputs
import Sealean.External.Contract
import Sealean.C.Source.SourceRun
import Sealean.Contracts.Assertion

namespace Sealean.External

open Sealean.C.Source

/-! ## The consumed single-thread theorem -/

/-- The stable consumed theorem shape for a source program at a named entry:
every admitted call has a run returning `r`, and every maximal run returns the
same result without fault or divergence. It carries no additional premise or
conclusion. -/
def SingleThreadTheorem (p : Program) (entry : String)
    (Admits : List Val → Mem → Prop) : Prop :=
  ∀ args m, Admits args m →
    ∃ r : SourceResult,
      CReturns p entry args m r ∧ AllMaximalSourceRunsReturn p entry args m r

/-! ## Sequential contract vocabulary -/

/-- A sequential contract for a source program at a named entry: a
precondition on the initial arguments and heap, a postcondition on the initial
state, returned value and final heap, a heap footprint, the permitted fault
outcomes (empty means fault-free), and the named assumptions it relies on. -/
structure SequentialContract where
  pre : List Val → Mem → Prop
  post : List Val → Mem → Val → Mem → Prop
  footprint : Sealean.Contracts.Footprint
  faults : List Fault
  assumptions : List (String × AssumptionId)

/-! ## Composed result -/

/-- The composed result of a single-thread theorem, supplied inputs, effective
registry, derived trust-boundary metadata, named assumptions and an optional
sequential contract. The boundary is definitionally `trustBoundary registry`,
and every carried assumption is proven visible in `boundary.assumptions`. -/
structure ComposedResult (p : Program) (entry : String)
    (Admits : List Val → Mem → Prop) where
  single_thread : SingleThreadTheorem p entry Admits
  inputs : ExternalInputs
  registry : ExternRegistry
  boundary : TrustBoundary
  boundary_eq : boundary = trustBoundary registry
  assumptions : List NamedAssumption
  assumption_visible : ∀ a, a ∈ assumptions → (a.name, a.id) ∈ boundary.assumptions
  contract : Option SequentialContract := none

private theorem lookup_mem (registry : ExternRegistry) (name : String)
    (e : ExternEntry) (h : registry.lookup name = some e) : e ∈ registry := by
  unfold ExternRegistry.lookup at h
  induction registry with
  | nil => simp at h
  | cons x xs ih =>
      simp only [List.find?_cons] at h
      by_cases hx : x.contract.name = name
      · simp [hx] at h
        subst h
        exact List.mem_cons_self ..
      · simp [hx] at h
        exact List.mem_cons_of_mem x (ih h)

/-- Compose a caller-supplied single-thread theorem with explicit inputs, an
effective registry and named assumptions. The evidence requires every named
assumption to name an opaque registry entry whose contract, id and trust label
agree with the assumption. -/
def composeExternal (p : Program) (entry : String)
    (Admits : List Val → Mem → Prop)
    (thm : SingleThreadTheorem p entry Admits)
    (inputs : ExternalInputs)
    (registry : ExternRegistry)
    (assumptions : List NamedAssumption)
    (evidence : ∀ a, a ∈ assumptions →
      a.contract.name = a.name ∧
        registry.lookup a.name = some (.opaque a.contract a.id a.trust))
    (contract : Option SequentialContract := none) :
    ComposedResult p entry Admits where
  single_thread := thm
  inputs := inputs
  registry := registry
  boundary := trustBoundary registry
  boundary_eq := rfl
  assumptions := assumptions
  contract := contract
  assumption_visible := by
    intro a ha
    obtain ⟨hname, hlookup⟩ := evidence a ha
    have hmem := lookup_mem registry a.name
      (.opaque a.contract a.id a.trust) hlookup
    have hbound := (trustBoundary_opaque_mem registry a.contract a.id
      a.trust hmem).1
    simpa [hname] using hbound

/-! ## Accessors -/

/-- The composed theorem is the supplied single-thread claim. -/
theorem composed_single_thread (r : ComposedResult p entry Admits) :
    SingleThreadTheorem p entry Admits :=
  r.single_thread

/-- Every carried named assumption is visible in the result's trust-boundary
assumptions. -/
theorem composed_assumption_visible (r : ComposedResult p entry Admits)
    {a : NamedAssumption} (ha : a ∈ r.assumptions) :
    (a.name, a.id) ∈ r.boundary.assumptions :=
  r.assumption_visible a ha

/-- A carried named assumption yields its contract's postcondition for any
precondition-satisfying call, through its explicit realization hypothesis. -/
theorem composed_assumption_post (r : ComposedResult p entry Admits)
    {a : NamedAssumption} (_ha : a ∈ r.assumptions) {args : List Val} {m : Mem}
    (hpre : a.contract.pre args m = true) :
    ∃ v m', a.contract.post args m v m' :=
  a.post hpre

/-- A modeled entry in the composed registry carries no assumption id. -/
theorem composed_modeled_no_assumption (r : ComposedResult p entry Admits)
    (e : ExternEntry) (_hmem : e ∈ r.registry)
    (h : e.contract.trust = .modeled) :
    e.assumptionId? = none :=
  modeled_entry_no_assumption e h

/-- An opaque entry in the composed registry has no executable transition and
no verified kernel. -/
theorem composed_opaque_no_transition (r : ComposedResult p entry Admits)
    (e : ExternEntry) (_hmem : e ∈ r.registry) (id : AssumptionId)
    (h : e.contract.trust = .assumed id) :
    e.exec? = none ∧ e.toKernel = none :=
  opaque_entry_no_transition e id h

/-- The sequential contract supplied to composition, if any. -/
def composed_contract? (r : ComposedResult p entry Admits) :
    Option SequentialContract :=
  r.contract

/-- The postcondition of the sequential contract supplied to composition, if
any. -/
def composed_contract_post? (r : ComposedResult p entry Admits) :
    Option (List Val → Mem → Val → Mem → Prop) :=
  r.contract.map SequentialContract.post

/-- The heap footprint of the sequential contract supplied to composition, if
any. -/
def composed_contract_footprint? (r : ComposedResult p entry Admits) :
    Option Sealean.Contracts.Footprint :=
  r.contract.map SequentialContract.footprint

/-! ## Registry-aware single-thread theorem and composition -/

/-- The consumed registry-aware theorem shape for a source program at a named
entry: every admitted call has an admissible run returning `r`, and every
maximal admissible run returns the same result without fault or divergence. -/
def SingleThreadTheoremWith (R : ExternRegistry) (p : Program) (entry : String)
    (Admits : List Val → Mem → Prop) : Prop :=
  ∀ args m, Admits args m →
    ∃ r : SourceResult,
      CReturnsWith R p entry args m r ∧
        AllMaximalSourceRunsReturnWith R p entry args m r

/-- The composed result of a registry-aware single-thread theorem, supplied
inputs, effective registry, derived trust-boundary metadata, named assumptions
and an optional sequential contract. The boundary is definitionally
`trustBoundary registry`, and every carried assumption is proven visible in
`boundary.assumptions`. -/
structure ComposedResultWith (R : ExternRegistry) (p : Program) (entry : String)
    (Admits : List Val → Mem → Prop) where
  single_thread : SingleThreadTheoremWith R p entry Admits
  inputs : ExternalInputs
  registry : ExternRegistry
  registry_eq : registry = R
  boundary : TrustBoundary
  boundary_eq : boundary = trustBoundary R
  assumptions : List NamedAssumption
  assumption_registered : ∀ a, a ∈ assumptions →
    R.lookup a.name = some (.opaque a.contract a.id a.trust)
  assumption_visible : ∀ a, a ∈ assumptions → (a.name, a.id) ∈ boundary.assumptions
  contract : Option SequentialContract := none

/-- Compose a caller-supplied registry-aware single-thread theorem with
explicit inputs, an effective registry and named assumptions. The evidence
requires every named assumption to name an opaque registry entry whose
contract, id and trust label agree with the assumption. -/
def composeExternalWith (R : ExternRegistry) (p : Program) (entry : String)
    (Admits : List Val → Mem → Prop)
    (thm : SingleThreadTheoremWith R p entry Admits)
    (inputs : ExternalInputs)
    (assumptions : List NamedAssumption)
    (evidence : ∀ a, a ∈ assumptions →
      a.contract.name = a.name ∧
        R.lookup a.name = some (.opaque a.contract a.id a.trust))
    (contract : Option SequentialContract := none) :
    ComposedResultWith R p entry Admits where
  single_thread := thm
  inputs := inputs
  registry := R
  registry_eq := rfl
  boundary := trustBoundary R
  boundary_eq := rfl
  assumptions := assumptions
  assumption_registered := fun a ha => (evidence a ha).2
  contract := contract
  assumption_visible := by
    intro a ha
    obtain ⟨hname, hlookup⟩ := evidence a ha
    have hmem := lookup_mem R a.name
      (.opaque a.contract a.id a.trust) hlookup
    have hbound := (trustBoundary_opaque_mem R a.contract a.id
      a.trust hmem).1
    simpa [hname] using hbound

/-! ## Registry-aware accessors -/

/-- The composed theorem is the supplied registry-aware single-thread
claim. -/
theorem composedWith_single_thread (r : ComposedResultWith R p entry Admits) :
    SingleThreadTheoremWith R p entry Admits :=
  r.single_thread

/-- Every carried named assumption is visible in the result's trust-boundary
assumptions. -/
theorem composedWith_assumption_visible
    (r : ComposedResultWith R p entry Admits)
    {a : NamedAssumption} (ha : a ∈ r.assumptions) :
    (a.name, a.id) ∈ r.boundary.assumptions :=
  r.assumption_visible a ha

/-- A carried named assumption yields its contract's postcondition for any
precondition-satisfying call, through its explicit realization hypothesis. -/
theorem composedWith_assumption_post (r : ComposedResultWith R p entry Admits)
    {a : NamedAssumption} (_ha : a ∈ r.assumptions) {args : List Val} {m : Mem}
    (hpre : a.contract.pre args m = true) :
    ∃ v m', a.contract.post args m v m' :=
  a.post hpre

/-- A modeled entry in the composed registry carries no assumption id. -/
theorem composedWith_modeled_no_assumption
    (r : ComposedResultWith R p entry Admits)
    (e : ExternEntry) (_hmem : e ∈ r.registry)
    (h : e.contract.trust = .modeled) :
    e.assumptionId? = none :=
  modeled_entry_no_assumption e h

/-- An opaque entry in the composed registry has no executable transition and
no verified kernel. -/
theorem composedWith_opaque_no_transition
    (r : ComposedResultWith R p entry Admits)
    (e : ExternEntry) (_hmem : e ∈ r.registry) (id : AssumptionId)
    (h : e.contract.trust = .assumed id) :
    e.exec? = none ∧ e.toKernel = none :=
  opaque_entry_no_transition e id h

/-- The composed result's trust-boundary assumptions are exactly its
effective registry's opaque assumptions. -/
theorem composedWith_boundary_assumptions
    (r : ComposedResultWith R p entry Admits) :
    r.boundary.assumptions = r.registry.assumptions := by
  rw [r.boundary_eq, r.registry_eq]
  exact trustBoundary_assumptions R

/-- The sequential contract supplied to composition, if any. -/
def composedWith_contract? (r : ComposedResultWith R p entry Admits) :
    Option SequentialContract :=
  r.contract

/-- The postcondition of the sequential contract supplied to composition, if
any. -/
def composedWith_contract_post? (r : ComposedResultWith R p entry Admits) :
    Option (List Val → Mem → Val → Mem → Prop) :=
  r.contract.map SequentialContract.post

/-- The heap footprint of the sequential contract supplied to composition, if
any. -/
def composedWith_contract_footprint? (r : ComposedResultWith R p entry Admits) :
    Option Sealean.Contracts.Footprint :=
  r.contract.map SequentialContract.footprint

/-! ## Sequential contracts -/

/-- A contract is satisfied by the legacy source semantics: every
precondition-satisfying call has a returning run whose result and heap meet the
postcondition, the heap agrees outside the footprint, every source fault is in
the contract's permitted fault list, and every contract assumption is visible
in the registry's trust boundary. -/
def SequentialContract.Satisfies (c : SequentialContract) (R : ExternRegistry)
    (p : Program) (entry : String) : Prop :=
  ∀ args m, c.pre args m →
    ∃ r : SourceResult,
      CReturns p entry args m r ∧
      c.post args m r.v r.mem ∧
      Sealean.Contracts.agreesOutside m r.mem c.footprint ∧
      (∀ fl, CFaults p entry args m fl → fl ∈ c.faults) ∧
      (∀ pair, pair ∈ c.assumptions →
        pair ∈ (trustBoundary R).assumptions)

/-- A contract is satisfied by the registry-aware source semantics: every
precondition-satisfying call has a maximal admissible run returning `r` whose
result and heap meet the postcondition, the heap agrees outside the footprint,
every admissible fault is in the contract's permitted fault list, and every
contract assumption is visible in the registry's trust boundary. -/
def SequentialContract.SatisfiesWith (c : SequentialContract)
    (R : ExternRegistry) (p : Program) (entry : String) : Prop :=
  ∀ args m, c.pre args m →
    ∃ r : SourceResult,
      AllMaximalSourceRunsReturnWith R p entry args m r ∧
      c.post args m r.v r.mem ∧
      Sealean.Contracts.agreesOutside m r.mem c.footprint ∧
      (∀ fl, CFaultsWith R p entry args m fl → fl ∈ c.faults) ∧
      (∀ pair, pair ∈ c.assumptions →
        pair ∈ (trustBoundary R).assumptions)

/-- A sequential contract with no permitted faults normalizes to the legacy
single-thread theorem: the returning run is unique, no fault can halt the
program, and it does not diverge. -/
theorem SequentialContract.toSingleThreadTheorem {c : SequentialContract}
    {R : ExternRegistry} {p : Program} {entry : String}
    (hs : c.Satisfies R p entry) (hf : c.faults = []) :
    SingleThreadTheorem p entry c.pre := by
  intro args m hpre
  obtain ⟨r, hcr, _hpost, _hagree, hfault, _hassume⟩ := hs args m hpre
  obtain ⟨f, hlookup, hhalts⟩ := hcr
  refine ⟨r, ⟨f, hlookup, hhalts⟩, ?_⟩
  refine ⟨f, hlookup, hhalts, ?_, ?_, ?_⟩
  · intro v' m' h'
    have heq := SHaltsTo_deterministic h' hhalts
    cases heq
    exact ⟨rfl, rfl⟩
  · intro fl hfl
    have hmem : fl ∈ c.faults := hfault fl ⟨f, hlookup, hfl⟩
    rw [hf] at hmem
    exact List.not_mem_nil hmem
  · intro hdiv
    exact SDiverges_not_halts hdiv hhalts

/-- A registry-aware sequential contract normalizes to the registry-aware
single-thread theorem: the maximal admissible run returns uniquely and does
not fault or diverge. -/
theorem SequentialContract.toSingleThreadTheoremWith {c : SequentialContract}
    {R : ExternRegistry} {p : Program} {entry : String}
    (hs : c.SatisfiesWith R p entry) :
    SingleThreadTheoremWith R p entry c.pre := by
  intro args m hpre
  obtain ⟨r, hret, _hpost, _hagree, _hfault, _hassume⟩ := hs args m hpre
  have hmax := hret
  obtain ⟨f, hlookup, hhalts, _huniq, _hnofault, _hnodiv⟩ := hret
  exact ⟨r, ⟨f, hlookup, hhalts⟩, hmax⟩

end Sealean.External
