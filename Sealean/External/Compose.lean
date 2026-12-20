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

/-! ## Partial sequential contracts and composition -/

/-- A partial sequential contract for a source program at a named entry: a
precondition, a postcondition on the returning branch, a heap footprint, the
permitted fault outcomes and the named assumptions it relies on. A
precondition-satisfying call either returns satisfying the postcondition or
reaches a declared non-returning call. -/
structure PartialSequentialContract where
  pre : List Val → Mem → Prop
  post : List Val → Mem → Val → Mem → Prop
  footprint : Sealean.Contracts.Footprint
  faults : List Fault
  assumptions : List (String × AssumptionId)

/-- A partial contract is satisfied by the legacy source semantics: every
precondition-satisfying call either has a returning run meeting the
postcondition, the heap footprint and the permitted fault list, or reaches a
declared non-returning call with every admissible fault in the permitted list,
and every contract assumption is visible in the registry's trust boundary. -/
def PartialSequentialContract.Satisfies (c : PartialSequentialContract)
    (R : ExternRegistry) (p : Program) (entry : String) : Prop :=
  ∀ args m, c.pre args m →
    (∃ r : SourceResult,
      CReturns p entry args m r ∧
      c.post args m r.v r.mem ∧
      Sealean.Contracts.agreesOutside m r.mem c.footprint ∧
      (∀ fl, CFaults p entry args m fl → fl ∈ c.faults) ∧
      (∀ pair, pair ∈ c.assumptions →
        pair ∈ (trustBoundary R).assumptions)) ∨
    (AbortsWith R p entry args m ∧
      (∀ fl, CFaultsWith R p entry args m fl → fl ∈ c.faults) ∧
      (∀ pair, pair ∈ c.assumptions →
        pair ∈ (trustBoundary R).assumptions))

/-- A partial contract is satisfied by the registry-aware source semantics:
every precondition-satisfying call either has a maximal admissible run meeting
the postcondition, the heap footprint and the permitted fault list, or reaches
a declared non-returning call with every admissible fault in the permitted
list, and every contract assumption is visible in the registry's trust
boundary. -/
def PartialSequentialContract.SatisfiesWith (c : PartialSequentialContract)
    (R : ExternRegistry) (p : Program) (entry : String) : Prop :=
  ∀ args m, c.pre args m →
    (∃ r : SourceResult,
      AllMaximalSourceRunsReturnWith R p entry args m r ∧
      c.post args m r.v r.mem ∧
      Sealean.Contracts.agreesOutside m r.mem c.footprint ∧
      (∀ fl, CFaultsWith R p entry args m fl → fl ∈ c.faults) ∧
      (∀ pair, pair ∈ c.assumptions →
        pair ∈ (trustBoundary R).assumptions)) ∨
    (AbortsWith R p entry args m ∧
      (∀ fl, CFaultsWith R p entry args m fl → fl ∈ c.faults) ∧
      (∀ pair, pair ∈ c.assumptions →
        pair ∈ (trustBoundary R).assumptions))

/-- The legacy partial single-thread theorem shape: every admitted call either
returns satisfying the postcondition or reaches a declared non-returning
call. -/
def PartialSingleThreadTheorem (R : ExternRegistry) (p : Program) (entry : String)
    (Admits : List Val → Mem → Prop)
    (post : List Val → Mem → Val → Mem → Prop) : Prop :=
  ∀ args m, Admits args m →
    (∃ r : SourceResult, CReturns p entry args m r ∧ post args m r.v r.mem) ∨
    AbortsWith R p entry args m

/-- The registry-aware partial single-thread theorem shape: every admitted
call either has a maximal admissible run returning a postcondition-satisfying
result or reaches a declared non-returning call. -/
def PartialSingleThreadTheoremWith (R : ExternRegistry) (p : Program)
    (entry : String) (Admits : List Val → Mem → Prop)
    (post : List Val → Mem → Val → Mem → Prop) : Prop :=
  ∀ args m, Admits args m →
    (∃ r : SourceResult,
      AllMaximalSourceRunsReturnWith R p entry args m r ∧
      post args m r.v r.mem) ∨
    AbortsWith R p entry args m

/-- The composed result of a registry-aware partial single-thread theorem,
supplied inputs, effective registry, derived trust-boundary metadata, partial
named assumptions and an optional partial sequential contract. The boundary is
definitionally `trustBoundary registry`, and every carried partial assumption
is proven visible in `boundary.assumptions`. -/
structure PartialComposedResultWith (R : ExternRegistry) (p : Program)
    (entry : String) (Admits : List Val → Mem → Prop)
    (post : List Val → Mem → Val → Mem → Prop) where
  single_thread : PartialSingleThreadTheoremWith R p entry Admits post
  inputs : ExternalInputs
  registry : ExternRegistry
  registry_eq : registry = R
  boundary : TrustBoundary
  boundary_eq : boundary = trustBoundary R
  assumptions : List PartialNamedAssumption
  assumption_registered : ∀ a, a ∈ assumptions →
    R.lookup a.name = some (.opaque a.contract a.id a.trust)
  assumption_visible : ∀ a, a ∈ assumptions → (a.name, a.id) ∈ boundary.assumptions
  contract : Option PartialSequentialContract := none

/-- Compose a caller-supplied registry-aware partial single-thread theorem with
explicit inputs, an effective registry and partial named assumptions. The
evidence requires every partial named assumption to name an opaque registry
entry whose contract, id and trust label agree with the assumption. -/
def composeExternalPartialWith (R : ExternRegistry) (p : Program)
    (entry : String) (Admits : List Val → Mem → Prop)
    (post : List Val → Mem → Val → Mem → Prop)
    (thm : PartialSingleThreadTheoremWith R p entry Admits post)
    (inputs : ExternalInputs)
    (assumptions : List PartialNamedAssumption)
    (evidence : ∀ a, a ∈ assumptions →
      a.contract.name = a.name ∧
        R.lookup a.name = some (.opaque a.contract a.id a.trust))
    (contract : Option PartialSequentialContract := none) :
    PartialComposedResultWith R p entry Admits post where
  single_thread := thm
  inputs := inputs
  registry := R
  registry_eq := rfl
  boundary := trustBoundary R
  boundary_eq := rfl
  assumptions := assumptions
  assumption_registered := fun a ha => (evidence a ha).2
  assumption_visible := by
    intro a ha
    obtain ⟨hname, hlookup⟩ := evidence a ha
    have hmem := lookup_mem R a.name (.opaque a.contract a.id a.trust) hlookup
    have hbound := (trustBoundary_opaque_mem R a.contract a.id a.trust hmem).1
    simpa [hname] using hbound
  contract := contract

/-- A partial sequential contract normalizes to the legacy partial theorem
shape, keeping the returning postcondition on the returning branch and
`AbortsWith` on the non-returning branch. -/
theorem PartialSequentialContract.toPartialSingleThreadTheorem
    {c : PartialSequentialContract} {R : ExternRegistry} {p : Program}
    {entry : String} (hs : c.Satisfies R p entry) :
    PartialSingleThreadTheorem R p entry c.pre c.post := by
  intro args m hpre
  rcases hs args m hpre with ⟨r, hcr, hpost, _hagree, _hfault, _hassume⟩ |
    ⟨hab, _hfault, _hassume⟩
  · exact Or.inl ⟨r, hcr, hpost⟩
  · exact Or.inr hab

/-- A registry-aware partial sequential contract normalizes to the partial
theorem shape over `AllMaximalSourceRunsReturnWith` and `AbortsWith`. -/
theorem PartialSequentialContract.toPartialSingleThreadTheoremWith
    {c : PartialSequentialContract} {R : ExternRegistry} {p : Program}
    {entry : String} (hs : c.SatisfiesWith R p entry) :
    PartialSingleThreadTheoremWith R p entry c.pre c.post := by
  intro args m hpre
  rcases hs args m hpre with ⟨r, hret, hpost, _hagree, _hfault, _hassume⟩ |
    ⟨hab, _hfault, _hassume⟩
  · exact Or.inl ⟨r, hret, hpost⟩
  · exact Or.inr hab

/-- The composed partial result returns the supplied partial theorem
unchanged. -/
theorem composedPartialWith_single_thread {R : ExternRegistry} {p : Program}
    {entry : String} {Admits : List Val → Mem → Prop}
    {post : List Val → Mem → Val → Mem → Prop}
    (r : PartialComposedResultWith R p entry Admits post) :
    PartialSingleThreadTheoremWith R p entry Admits post :=
  r.single_thread

/-- Every carried partial named assumption remains visible in the composed
trust boundary. -/
theorem composedPartialWith_assumption_visible
    {R : ExternRegistry} {p : Program} {entry : String}
    {Admits : List Val → Mem → Prop}
    {post : List Val → Mem → Val → Mem → Prop}
    (r : PartialComposedResultWith R p entry Admits post)
    {a : PartialNamedAssumption} (ha : a ∈ r.assumptions) :
    (a.name, a.id) ∈ r.boundary.assumptions :=
  r.assumption_visible a ha

/-- A carried partial named assumption yields its exclusive outcome for any
precondition-satisfying call in the composed result. -/
theorem composedPartialWith_assumption_outcome
    {R : ExternRegistry} {p : Program} {entry : String}
    {Admits : List Val → Mem → Prop}
    {post : List Val → Mem → Val → Mem → Prop}
    (r : PartialComposedResultWith R p entry Admits post)
    {a : PartialNamedAssumption} (_ha : a ∈ r.assumptions)
    {args : List Val} {m : Mem}
    (hpre : a.contract.pre args m = true) :
    (¬ a.contract.aborts args m ∧ ∃ v m', a.contract.post args m v m') ∨
      (a.contract.aborts args m ∧ ¬ ∃ v m', a.contract.post args m v m') :=
  a.outcome hpre

/-- The composed partial result's boundary assumptions equal its effective
registry's assumptions. -/
theorem composedPartialWith_boundary_assumptions
    {R : ExternRegistry} {p : Program} {entry : String}
    {Admits : List Val → Mem → Prop}
    {post : List Val → Mem → Val → Mem → Prop}
    (r : PartialComposedResultWith R p entry Admits post) :
    r.boundary.assumptions = r.registry.assumptions := by
  rw [r.boundary_eq, r.registry_eq]
  exact trustBoundary_assumptions R

/-! ## Concrete witnesses -/

private def witnessFunc : SFunc where
  name := "entry"
  ret := .void
  params := []
  body := .ret none

private def witnessProgram : Program :=
  { funcs := [witnessFunc] }

private theorem witness_legacy_step_eq {args : List Val} {m : Mem}
    {o : SOutcome}
    (h : SStep (initState witnessFunc witnessProgram args m) o) :
    o = .ret .undef m := by
  unfold initState witnessFunc at h
  cases h with
  | retNone _ hres =>
      cases hres with
      | stop v => rfl

private theorem witness_stepWith_eq (R : ExternRegistry) {args : List Val}
    {m : Mem} {o : SOutcome}
    (h : SStepWith R (initState witnessFunc witnessProgram args m) o) :
    o = .ret .undef m := by
  unfold initState witnessFunc at h
  cases h with
  | retNone _ hres =>
      cases hres with
      | stop v => rfl

private theorem witness_assumed_step_eq (R : ExternRegistry) {args : List Val}
    {m : Mem} {o : SOutcome}
    (h : SStepAssumed R (initState witnessFunc witnessProgram args m) o) :
    o = .ret .undef m :=
  witness_stepWith_eq R (ssStepAssumed_of_step h)

private theorem witness_runN_eq {args : List Val} {m : Mem}
    {s : SState} (hs : s = initState witnessFunc witnessProgram args m)
    {n : Nat} {o : SOutcome} (h : SRunN s n o) :
    (n = 0 ∧ o = .step s) ∨ o = .ret .undef m := by
  induction h with
  | zero st => exact Or.inl ⟨rfl, rfl⟩
  | ret hstep =>
      rw [hs] at hstep
      exact Or.inr (witness_legacy_step_eq hstep)
  | fault hstep =>
      rw [hs] at hstep
      have ho := witness_legacy_step_eq hstep
      cases ho
  | step hstep _ _ =>
      rw [hs] at hstep
      have ho := witness_legacy_step_eq hstep
      cases ho

private theorem witness_runWith_eq {R : ExternRegistry} {args : List Val}
    {m : Mem} {s : SState}
    (hs : s = initState witnessFunc witnessProgram args m)
    {n : Nat} {o : SOutcome} (h : SRunWith R s n o) :
    (n = 0 ∧ o = .step s) ∨ o = .ret .undef m := by
  induction h with
  | zero st => exact Or.inl ⟨rfl, rfl⟩
  | ret hstep =>
      rw [hs] at hstep
      exact Or.inr (witness_assumed_step_eq R hstep)
  | fault hstep =>
      rw [hs] at hstep
      have ho := witness_assumed_step_eq R hstep
      cases ho
  | step hstep _ _ =>
      rw [hs] at hstep
      have ho := witness_assumed_step_eq R hstep
      cases ho

private theorem witness_legacy_returns (args : List Val) (m : Mem) :
    CReturns witnessProgram "entry" args m ⟨.undef, m⟩ := by
  have hlookup : witnessProgram.lookup "entry" = some witnessFunc := rfl
  have hstep : SStep (initState witnessFunc witnessProgram args m)
      (.ret .undef m) :=
    SStep.retNone (retTy := .void)
      (env := Sealean.C.Source.bindParams witnessFunc.params args)
      (m := m) (p := witnessProgram) (k := .stop) rfl
      (SResumeRet.stop .undef)
  have hhalt : SHaltsTo (initState witnessFunc witnessProgram args m)
      (.ret .undef m) :=
    SHaltsTo.ret (SRunN.ret hstep)
  exact ⟨witnessFunc, hlookup, hhalt⟩

private theorem witness_legacy_no_fault_halts (args : List Val) (m : Mem)
    (fl : Fault) :
    ¬ SHaltsTo (initState witnessFunc witnessProgram args m) (.fault fl) := by
  intro h
  cases h with
  | fault hrun =>
      rcases witness_runN_eq rfl hrun with ⟨_, heq⟩ | heq
      · cases heq
      · cases heq

private theorem witness_legacy_no_faults (args : List Val) (m : Mem)
    (fl : Fault) :
    ¬ CFaults witnessProgram "entry" args m fl := by
  intro hfl
  obtain ⟨f, hlookup, hhalt⟩ := hfl
  have hf : f = witnessFunc := by
    have hlookup' : witnessProgram.lookup "entry" = some witnessFunc := rfl
    rw [hlookup'] at hlookup
    exact (Option.some.inj hlookup).symm
  rw [hf] at hhalt
  exact witness_legacy_no_fault_halts args m fl hhalt

private theorem witness_stepWith_ssStepAssumed (R : ExternRegistry)
    (args : List Val) (m : Mem) :
    SStepAssumed R (initState witnessFunc witnessProgram args m)
      (.ret .undef m) := by
  refine ⟨?_, trivial⟩
  exact SStepWith.retNone (retTy := .void)
    (env := Sealean.C.Source.bindParams witnessFunc.params args)
    (m := m) (p := witnessProgram) (k := .stop) rfl
    (SResumeRet.stop .undef)

private theorem witness_haltsWith (R : ExternRegistry) (args : List Val)
    (m : Mem) :
    SHaltsToWith R (initState witnessFunc witnessProgram args m)
      (.ret .undef m) :=
  SHaltsToWith.ret (SRunWith.ret (witness_stepWith_ssStepAssumed R args m))

private theorem witness_no_fault_haltsWith (R : ExternRegistry)
    (args : List Val) (m : Mem) (fl : Fault) :
    ¬ SHaltsToWith R (initState witnessFunc witnessProgram args m)
      (.fault fl) := by
  intro h
  cases h with
  | fault hrun =>
      rcases witness_runWith_eq (R := R) rfl hrun with ⟨_, heq⟩ | heq
      · cases heq
      · cases heq

private theorem witness_no_faultsWith (R : ExternRegistry) (args : List Val)
    (m : Mem) (fl : Fault) :
    ¬ CFaultsWith R witnessProgram "entry" args m fl := by
  intro hfl
  obtain ⟨f, hlookup, hhalt⟩ := hfl
  have hf : f = witnessFunc := by
    have hlookup' : witnessProgram.lookup "entry" = some witnessFunc := rfl
    rw [hlookup'] at hlookup
    exact (Option.some.inj hlookup).symm
  rw [hf] at hhalt
  exact witness_no_fault_haltsWith R args m fl hhalt

private theorem witness_allMaximal (R : ExternRegistry) (args : List Val)
    (m : Mem) :
    AllMaximalSourceRunsReturnWith R witnessProgram "entry" args m
      ⟨.undef, m⟩ := by
  refine ⟨witnessFunc, rfl, witness_haltsWith R args m, ?_, ?_, ?_⟩
  · intro v' m' h
    cases h with
    | ret hrun =>
        rcases witness_runWith_eq (R := R) rfl hrun with ⟨_, heq⟩ | heq
        · cases heq
        · injection heq with hv hm
          exact ⟨hv, hm⟩
  · intro fl h
    exact witness_no_fault_haltsWith R args m fl h
  · intro hd
    obtain ⟨s', hrun⟩ := hd 0
    rcases witness_runWith_eq (R := R) rfl hrun with ⟨hn, _⟩ | heq
    · exact absurd hn (by decide)
    · cases heq

private def witnessPartialSequentialContract : PartialSequentialContract where
  pre := fun _ _ => True
  post := fun _ m v m' => v = .undef ∧ m' = m
  footprint := Sealean.Contracts.Footprint.empty
  faults := []
  assumptions := []

private theorem witness_agreesOutside (m : Mem) :
    Sealean.Contracts.agreesOutside m m
      witnessPartialSequentialContract.footprint := by
  intro b o _
  rfl

private theorem witness_satisfies (R : ExternRegistry) :
    witnessPartialSequentialContract.Satisfies R witnessProgram "entry" := by
  intro args m _
  refine Or.inl ⟨⟨.undef, m⟩, witness_legacy_returns args m, ⟨rfl, rfl⟩, ?_,
    ?_, ?_⟩
  · exact witness_agreesOutside m
  · intro fl hfl
    exact (witness_legacy_no_faults args m fl hfl).elim
  · intro pair hpair
    simp [witnessPartialSequentialContract] at hpair

private theorem witness_satisfiesWith (R : ExternRegistry) :
    witnessPartialSequentialContract.SatisfiesWith R witnessProgram "entry" := by
  intro args m _
  refine Or.inl ⟨⟨.undef, m⟩, witness_allMaximal R args m, ⟨rfl, rfl⟩, ?_,
    ?_, ?_⟩
  · exact witness_agreesOutside m
  · intro fl hfl
    exact (witness_no_faultsWith R args m fl hfl).elim
  · intro pair hpair
    simp [witnessPartialSequentialContract] at hpair

private def witnessPanicPrimitive : NonReturningPrimitive where
  name := "witness_panic"
  params := []
  result := .void
  pre := fun _ _ => true
  effect := {}
  assumptionId := "witness.panic"

private def witnessPanicRegistry : ExternRegistry :=
  addNonReturning defaultExternRegistry witnessPanicPrimitive

private def witnessPartialAssumption : PartialNamedAssumption where
  name := "witness_panic"
  id := "witness.panic"
  contract := (declareNonReturning witnessPanicPrimitive).contract
  partialRealized := partialRealized_of_nonReturning
    (declareNonReturning_nonReturning witnessPanicPrimitive)
  trust := rfl

private theorem witnessPartialAssumption_lookup :
    witnessPanicRegistry.lookup "witness_panic" =
      some (.opaque witnessPartialAssumption.contract "witness.panic" rfl) := by
  unfold witnessPanicRegistry addNonReturning
  rw [ExternRegistry.lookup_extend]
  simp [declareNonReturning, mkNonReturningOpaque, ExternEntry.contract,
    witnessPartialAssumption, witnessPanicPrimitive, ExternRegistry.lookup]

private def witnessComposedPartial : PartialComposedResultWith
    witnessPanicRegistry witnessProgram "entry"
    witnessPartialSequentialContract.pre witnessPartialSequentialContract.post :=
  composeExternalPartialWith witnessPanicRegistry witnessProgram "entry"
    witnessPartialSequentialContract.pre witnessPartialSequentialContract.post
    (witnessPartialSequentialContract.toPartialSingleThreadTheoremWith
      (witness_satisfiesWith witnessPanicRegistry))
    { layout := shippedRegistry }
    [witnessPartialAssumption]
    (by
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      exact ⟨rfl, witnessPartialAssumption_lookup⟩)
    none

private theorem witnessPartialAssumption_mem :
    witnessPartialAssumption ∈ witnessComposedPartial.assumptions := by
  simp [witnessComposedPartial, composeExternalPartialWith]

example :
    PartialSingleThreadTheorem defaultExternRegistry witnessProgram "entry"
      witnessPartialSequentialContract.pre witnessPartialSequentialContract.post :=
  witnessPartialSequentialContract.toPartialSingleThreadTheorem
    (witness_satisfies defaultExternRegistry)

example :
    PartialSingleThreadTheoremWith witnessPanicRegistry witnessProgram "entry"
      witnessPartialSequentialContract.pre witnessPartialSequentialContract.post :=
  witnessPartialSequentialContract.toPartialSingleThreadTheoremWith
    (witness_satisfiesWith witnessPanicRegistry)

example :
    PartialSingleThreadTheoremWith witnessPanicRegistry witnessProgram "entry"
      witnessPartialSequentialContract.pre witnessPartialSequentialContract.post :=
  composedPartialWith_single_thread witnessComposedPartial

example :
    (witnessPartialAssumption.name, witnessPartialAssumption.id) ∈
      witnessComposedPartial.boundary.assumptions :=
  composedPartialWith_assumption_visible witnessComposedPartial
    witnessPartialAssumption_mem

example :
    (¬ witnessPartialAssumption.contract.aborts [] Mem.empty ∧
        ∃ v m', witnessPartialAssumption.contract.post [] Mem.empty v m') ∨
      (witnessPartialAssumption.contract.aborts [] Mem.empty ∧
        ¬ ∃ v m', witnessPartialAssumption.contract.post [] Mem.empty v m') :=
  composedPartialWith_assumption_outcome witnessComposedPartial
    witnessPartialAssumption_mem (args := []) (m := Mem.empty) rfl

example :
    witnessComposedPartial.boundary.assumptions =
      witnessComposedPartial.registry.assumptions :=
  composedPartialWith_boundary_assumptions witnessComposedPartial

end Sealean.External
