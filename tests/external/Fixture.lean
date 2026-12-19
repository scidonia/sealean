/-
The downstream external contract fixture: it imports only `Sealean.External`,
supplies its own layout registry, prelude, typedef and macro, declares the
opaque primitive `external_opaque_add`, imports a small admitted body through
`pinnedSliceProgram`, proves the body's `SingleThreadTheorem`, and composes
that theorem with its inputs, effective registry, trust-boundary metadata and
named assumption through `composeExternal`.
-/
import Sealean.External

open Sealean
open Sealean.External
open Sealean.C.Source

/-- The accessed fields of the supplied `sync_sem_t` layout. -/
def externalSyncSemFields : List Field :=
  [("limbs", 0, .array .u64 4), ("len", 32, .u32)]

/-- The supplied `sync_sem_t` layout layered over the shipped registry. -/
def externalSyncSemRegistry : LayoutRegistry :=
  LayoutRegistry.extend shippedRegistry
    (fun s =>
      if s = "sync_sem_t" then
        some (40, 8, externalSyncSemFields)
      else none)

/-- The verbatim prelude supplied to the pinned-slice input. -/
def externalPrelude : String := "typedef EXT_WIDTH uint32_t;\n"

/-- The supplied typedef entry. -/
def externalTypes : List SliceType :=
  [SliceType.mk "uint64_t" "unsigned long"]

/-- The supplied single-line macro participating in the prelude. -/
def externalMacros : List SliceMacro :=
  [SliceMacro.mk "EXT_WIDTH" [] "unsigned int"]

/-- The explicit external inputs supplied to the body import. -/
def externalInputs : ExternalInputs where
  layout := externalSyncSemRegistry
  prelude := externalPrelude
  types := externalTypes
  macros := externalMacros

/- The small admitted body imported with the explicit external inputs. -/
pinnedSliceProgram ExternalBody
  (entry := "entry")
  (sig := ([.ptr (.struct "sync_sem_t" 40 8), .u32, .u64], .void))
  (prelude := externalPrelude)
  (types := externalTypes)
  (macros := externalMacros)
  (layout := externalSyncSemRegistry)
  (mutation := SliceMutation.mk "return;" "return; return;")
  (src := include_str "fixtures/body.c.i")

/-- The admission predicate of the imported body: every call is admitted. -/
def externalAdmits : List Val → Mem → Prop := fun _ _ => True

private def externalBodyFunc : SFunc where
  name := "entry"
  ret := .void
  params := [("sem", .ptr (.struct "sync_sem_t" 40 8)), ("a", .u32), ("b", .u64)]
  body := .ret none

private theorem externalBody_step_eq {args : List Val} {m : Mem} {o : SOutcome}
    (h : SStep (initState externalBodyFunc ExternalBody args m) o) :
    o = .ret .undef m := by
  unfold initState externalBodyFunc at h
  cases h with
  | retNone _ hres =>
      cases hres with
      | stop v => rfl

private theorem externalBody_run_eq {args : List Val} {m : Mem}
    {s : SState} (hs : s = initState externalBodyFunc ExternalBody args m)
    {n : Nat} {o : SOutcome} (h : SRunN s n o) :
    (n = 0 ∧ o = .step s) ∨ o = .ret .undef m := by
  induction h with
  | zero st =>
      exact Or.inl ⟨rfl, rfl⟩
  | ret hstep =>
      rw [hs] at hstep
      exact Or.inr (externalBody_step_eq hstep)
  | fault hstep =>
      rw [hs] at hstep
      have ho := externalBody_step_eq hstep
      cases ho
  | step hstep _ _ =>
      rw [hs] at hstep
      have ho := externalBody_step_eq hstep
      cases ho

/-- The imported body's single-thread theorem: every admitted call returns
with the body's result and heap, with no fault and no divergence. -/
theorem ExternalBody_single_thread :
    SingleThreadTheorem ExternalBody "entry" externalAdmits := by
  intro args m _
  have hlookup : ExternalBody.lookup "entry" = some externalBodyFunc := rfl
  have hstep : SStep (initState externalBodyFunc ExternalBody args m)
      (.ret .undef m) :=
    SStep.retNone (retTy := .void)
      (env := bindParams externalBodyFunc.params args)
      (m := m) (p := ExternalBody) (k := .stop) rfl
      (SResumeRet.stop .undef)
  have hhalt : SHaltsTo (initState externalBodyFunc ExternalBody args m)
      (.ret .undef m) :=
    SHaltsTo.ret (SRunN.ret hstep)
  refine ⟨⟨.undef, m⟩, ⟨externalBodyFunc, hlookup, hhalt⟩, ?_⟩
  refine ⟨externalBodyFunc, hlookup, hhalt, ?_, ?_, ?_⟩
  · intro v' m' hv
    cases hv with
    | ret hrun =>
        rcases externalBody_run_eq rfl hrun with ⟨_, heq⟩ | heq
        · cases heq
        · injection heq with hv' hm'
          exact ⟨hv', hm'⟩
  · intro fl hfl
    cases hfl with
    | fault hrun =>
        rcases externalBody_run_eq rfl hrun with ⟨_, heq⟩ | heq
        · cases heq
        · cases heq
  · intro hd
    obtain ⟨s', hrun⟩ := hd 0
    rcases externalBody_run_eq rfl hrun with ⟨hzero, _⟩ | heq
    · exact absurd hzero (by decide)
    · cases heq

/-! ## Opaque primitive, registry and named assumption -/

/-- The opaque primitive's precondition: two integer arguments. -/
def externalAddPre (args : List Val) (_m : Mem) : Bool :=
  match args with
  | [.int _, .int _] => true
  | _ => false

/-- The opaque primitive's postcondition: the sum of the two integer arguments
on the unchanged heap. -/
def externalAddPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  match args with
  | [.int a, .int b] => v = .int (a + b) ∧ m' = m
  | _ => False

/-- The caller-supplied opaque primitive `external_opaque_add`. -/
def externalOpaqueAdd : OpaquePrimitive where
  name := "external_opaque_add"
  params := [.size, .size]
  result := .u64
  pre := externalAddPre
  post := externalAddPost
  effect := {}
  assumptionId := "external.assumption.opaque_add"

/-- The registry entry produced by `declareOpaque` for the opaque primitive. -/
def externalOpaqueAddEntry : ExternEntry := declareOpaque externalOpaqueAdd

/-- The opaque primitive's contract. -/
def externalOpaqueAddContract : ExternContract :=
  externalOpaqueAddEntry.contract

/-- The effective registry: the opaque primitive layered over the shipped
default registry. -/
def externalRegistry : ExternRegistry :=
  addOpaque defaultExternRegistry externalOpaqueAdd

/-- The opaque contract's trust label is its declared assumption id. -/
theorem externalOpaqueAdd_trust :
    externalOpaqueAddContract.trust = .assumed "external.assumption.opaque_add" :=
  rfl

/-- An explicit realization witness for the opaque contract. -/
theorem externalOpaqueAdd_realized :
    externalOpaqueAddContract.Realized := by
  intro args m hpre
  cases args with
  | nil =>
      simp [externalOpaqueAddContract, externalOpaqueAddEntry, declareOpaque,
        mkOpaque, ExternEntry.contract, externalOpaqueAdd, externalAddPre] at hpre
  | cons v1 rest =>
      cases rest with
      | nil =>
          simp [externalOpaqueAddContract, externalOpaqueAddEntry, declareOpaque,
            mkOpaque, ExternEntry.contract, externalOpaqueAdd, externalAddPre] at hpre
      | cons v2 rest2 =>
          cases rest2 with
          | nil =>
              cases v1 with
              | int a =>
                  cases v2 with
                  | int b =>
                      exact ⟨.int (a + b), m, by
                        simp [externalOpaqueAddContract, externalOpaqueAddEntry,
                          declareOpaque, mkOpaque, ExternEntry.contract,
                          externalOpaqueAdd, externalAddPost]⟩
                  | ptr _ _ =>
                      simp [externalOpaqueAddContract, externalOpaqueAddEntry,
                        declareOpaque, mkOpaque, ExternEntry.contract,
                        externalOpaqueAdd, externalAddPre] at hpre
                  | undef =>
                      simp [externalOpaqueAddContract, externalOpaqueAddEntry,
                        declareOpaque, mkOpaque, ExternEntry.contract,
                        externalOpaqueAdd, externalAddPre] at hpre
              | ptr _ _ =>
                  simp [externalOpaqueAddContract, externalOpaqueAddEntry,
                    declareOpaque, mkOpaque, ExternEntry.contract,
                    externalOpaqueAdd, externalAddPre] at hpre
              | undef =>
                  simp [externalOpaqueAddContract, externalOpaqueAddEntry,
                    declareOpaque, mkOpaque, ExternEntry.contract,
                    externalOpaqueAdd, externalAddPre] at hpre
          | cons _ _ =>
              simp [externalOpaqueAddContract, externalOpaqueAddEntry, declareOpaque,
                mkOpaque, ExternEntry.contract, externalOpaqueAdd, externalAddPre] at hpre

theorem externalOpaqueAddEntry_shape :
    externalOpaqueAddEntry.exec? = none ∧
      externalOpaqueAddEntry.assumptionId? = some "external.assumption.opaque_add" ∧
      externalOpaqueAddEntry.toKernel = none :=
  declareOpaque_shape externalOpaqueAdd

theorem externalRegistry_assumptions_eq :
    externalRegistry.assumptions =
      [("external_opaque_add", "external.assumption.opaque_add")] := by
  unfold externalRegistry
  rw [addOpaque_assumptions, defaultExternRegistry_assumptions]
  rfl

/-- A second opaque primitive for registry-extension precedence. -/
def externalOpaqueScale : OpaquePrimitive where
  name := "external_opaque_scale"
  params := [.size]
  result := .u64
  pre := fun args _ =>
    match args with
    | [.int _] => true
    | _ => false
  post := fun args m v m' =>
    match args with
    | [.int a] => v = .int (a * 2) ∧ m' = m
    | _ => False
  effect := {}
  assumptionId := "external.assumption.opaque_scale"

/-- The registry with a second opaque primitive layered over the first. -/
def externalRegistryTwo : ExternRegistry :=
  addOpaque externalRegistry externalOpaqueScale

/-- An opaque primitive shadowing the shipped modeled `malloc` entry. -/
def externalOpaqueMalloc : OpaquePrimitive where
  name := "malloc"
  params := [.size]
  result := .ptr .void
  pre := fun _ _ => true
  post := fun _ _ _ _ => True
  effect := {}
  assumptionId := "external.assumption.malloc_shadow"

/-- The registry with the shadowing opaque entry layered over the default
registry. -/
def externalShadowRegistry : ExternRegistry :=
  addOpaque defaultExternRegistry externalOpaqueMalloc

/-- The caller-visible named assumption carrying the opaque contract and its
explicit realization witness. -/
def externalNamedAssumption : NamedAssumption where
  name := "external_opaque_add"
  id := "external.assumption.opaque_add"
  contract := externalOpaqueAddContract
  realized := externalOpaqueAdd_realized
  trust := externalOpaqueAdd_trust

/-- The composed result of the imported body's single-thread theorem with the
supplied inputs, effective registry and named assumption. -/
def externalComposedResult :
    ComposedResult ExternalBody "entry" externalAdmits :=
  composeExternal ExternalBody "entry" externalAdmits
    ExternalBody_single_thread externalInputs externalRegistry
    [externalNamedAssumption]
    (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hnil
      · exact ⟨rfl, rfl⟩
      · simp at hnil)

/-! ## Composed-result and trust-boundary facts -/

theorem externalComposed_single_thread_eq :
    externalComposedResult.single_thread = ExternalBody_single_thread := rfl

theorem externalComposed_inputs_eq :
    externalComposedResult.inputs = externalInputs := rfl

theorem externalComposed_registry_eq :
    externalComposedResult.registry = externalRegistry := rfl

theorem externalComposed_boundary_eq :
    externalComposedResult.boundary = trustBoundary externalRegistry := rfl

theorem externalComposed_assumptions_eq :
    externalComposedResult.assumptions = [externalNamedAssumption] := rfl

theorem externalComposedBoundaryAssumptions :
    externalComposedResult.boundary.assumptions =
      externalComposedResult.registry.assumptions :=
  trustBoundary_assumptions externalComposedResult.registry

theorem externalNamedAssumptionFacts :
    externalNamedAssumption.contract.trust =
        .assumed externalNamedAssumption.id ∧
      externalNamedAssumption.contract.assumptionId? =
        some externalNamedAssumption.id :=
  ⟨externalNamedAssumption.trust_label,
    externalNamedAssumption.assumption_id?⟩

theorem externalNamedAssumptionPost :
    ∃ v m', externalOpaqueAddContract.post [.int 1, .int 2] Mem.empty v m' := by
  have hpre : externalNamedAssumption.contract.pre [.int 1, .int 2] Mem.empty = true := by
    simp [externalNamedAssumption, externalOpaqueAddContract, externalOpaqueAddEntry,
      declareOpaque, mkOpaque, ExternEntry.contract, externalOpaqueAdd, externalAddPre]
  obtain ⟨v, m', hpost⟩ := externalNamedAssumption.post hpre
  exact ⟨v, m', hpost⟩

theorem externalComposedPostWitness :
    ∃ v m', externalOpaqueAddContract.post [.int 1, .int 2] Mem.empty v m' ∧
      v = .int 3 ∧ m' = Mem.empty := by
  have hmem : externalNamedAssumption ∈ externalComposedResult.assumptions := by
    rw [externalComposed_assumptions_eq]
    exact List.mem_cons_self ..
  have hpre : externalNamedAssumption.contract.pre [.int 1, .int 2] Mem.empty = true := by
    simp [externalNamedAssumption, externalOpaqueAddContract, externalOpaqueAddEntry,
      declareOpaque, mkOpaque, ExternEntry.contract, externalOpaqueAdd, externalAddPre]
  obtain ⟨v, m', hpost⟩ :=
    composed_assumption_post externalComposedResult hmem (args := [.int 1, .int 2])
      (m := Mem.empty) hpre
  have hpost' : v = .int 3 ∧ m' = Mem.empty := by
    simpa [externalNamedAssumption, externalOpaqueAddContract, externalOpaqueAddEntry,
      declareOpaque, mkOpaque, ExternEntry.contract, externalOpaqueAdd,
      externalAddPost] using hpost
  refine ⟨v, m', ?_, hpost'.1, hpost'.2⟩
  simpa [externalNamedAssumption, externalOpaqueAddContract, externalOpaqueAddEntry,
    declareOpaque, mkOpaque, ExternEntry.contract, externalOpaqueAdd,
    externalAddPost] using hpost'

theorem externalAccessorFacts :
    (externalNamedAssumption.name, externalNamedAssumption.id) ∈
        externalComposedResult.boundary.assumptions ∧
      (∀ e ∈ externalComposedResult.registry,
        e.contract.trust = .modeled → e.assumptionId? = none) ∧
      (∀ e ∈ externalComposedResult.registry, ∀ id,
        e.contract.trust = .assumed id →
          e.exec? = none ∧ e.toKernel = none) := by
  refine ⟨?_, ?_, ?_⟩
  · apply composed_assumption_visible externalComposedResult
    rw [externalComposed_assumptions_eq]
    exact List.mem_cons_self ..
  · intro e hmem htrust
    exact composed_modeled_no_assumption externalComposedResult e hmem htrust
  · intro e hmem id htrust
    exact composed_opaque_no_transition externalComposedResult e hmem id htrust
