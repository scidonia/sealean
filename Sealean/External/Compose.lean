/-
Single-thread theorem consumption and composition over external inputs,
registry entries and named assumptions.

`SingleThreadTheorem` is the stable consumed statement over SeaLean's
sequential source semantics: existence, terminal uniqueness, fault freedom and
non-divergence, with no additional premise or conclusion. `composeExternal`
packages a caller-supplied theorem with the supplied inputs, effective
registry, trust-boundary metadata and visible named assumptions, and exposes
them through the `ComposedResult` accessors. SeaLean does not invent the body
theorem and does not discharge an assumption.
-/
import Sealean.External.Inputs
import Sealean.External.Contract
import Sealean.C.Source.SourceRun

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

/-! ## Composed result -/

/-- The composed result of a single-thread theorem, supplied inputs, effective
registry, derived trust-boundary metadata and named assumptions. The boundary
is definitionally `trustBoundary registry`, and every carried assumption is
proven visible in `boundary.assumptions`. -/
structure ComposedResult (p : Program) (entry : String)
    (Admits : List Val → Mem → Prop) where
  single_thread : SingleThreadTheorem p entry Admits
  inputs : ExternalInputs
  registry : ExternRegistry
  boundary : TrustBoundary
  boundary_eq : boundary = trustBoundary registry
  assumptions : List NamedAssumption
  assumption_visible : ∀ a, a ∈ assumptions → (a.name, a.id) ∈ boundary.assumptions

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
        registry.lookup a.name = some (.opaque a.contract a.id a.trust)) :
    ComposedResult p entry Admits where
  single_thread := thm
  inputs := inputs
  registry := registry
  boundary := trustBoundary registry
  boundary_eq := rfl
  assumptions := assumptions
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

end Sealean.External
