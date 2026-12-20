/-
The downstream external registry-aware theorem fixture: it imports only
`Sealean.External`, supplies its own layout registry, typedef, opaque primitive
contract, explicit realization witness and named assumption, imports the frozen
local C helper bytes through the public registry-aware pinned C-text command,
proves the registry-aware single-thread theorem for the emitted helper, and
composes it with the effective registry, trust-boundary metadata and named
assumption.
-/
import Sealean.External

open Sealean
open Sealean.External
open Sealean.C.Source

/-- The layout registry used by the C-text import. -/
def opaqueLayout : LayoutRegistry := shippedRegistry

/-- The supplied typedef entry for `uint64_t`. -/
def opaqueTypes : List SliceType :=
  [SliceType.mk "uint64_t" "unsigned long"]

/-- The explicit external inputs supplied to composition. -/
def opaqueInputs : ExternalInputs where
  layout := opaqueLayout
  prelude := ""
  types := opaqueTypes
  macros := []

/-- The opaque primitive's precondition: two integer arguments. -/
def opaqueAddPre (args : List Val) (_m : Mem) : Bool :=
  match args with
  | [.int _, .int _] => true
  | _ => false

/-- The opaque primitive's postcondition: the sum of the two integer arguments
on the unchanged heap. -/
def opaqueAddPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  match args with
  | [.int a, .int b] => v = .int (a + b) ∧ m' = m
  | _ => False

/-- The caller-supplied opaque primitive `external_opaque_add`. -/
def opaqueAdd : OpaquePrimitive where
  name := "external_opaque_add"
  params := [.size, .size]
  result := .u64
  pre := opaqueAddPre
  post := opaqueAddPost
  effect := {}
  assumptionId := "external.assumption.opaque_add"

/-- The registry entry produced by `declareOpaque` for the opaque primitive. -/
def opaqueAddEntry : ExternEntry := declareOpaque opaqueAdd

/-- The opaque primitive's contract. -/
def opaqueAddContract : ExternContract := opaqueAddEntry.contract

/-- The effective registry: the opaque primitive layered over the shipped
default registry. -/
def opaqueRegistry : ExternRegistry :=
  addOpaque defaultExternRegistry opaqueAdd

/-- The opaque contract's trust label is its declared assumption id. -/
theorem opaqueAdd_trust :
    opaqueAddContract.trust = .assumed "external.assumption.opaque_add" :=
  rfl

/-- An explicit realization witness for the opaque contract. -/
theorem opaqueAdd_realized :
    opaqueAddContract.Realized := by
  intro args m hpre
  cases args with
  | nil =>
      simp [opaqueAddContract, opaqueAddEntry, declareOpaque,
        mkOpaque, ExternEntry.contract, opaqueAdd, opaqueAddPre] at hpre
  | cons v1 rest =>
      cases rest with
      | nil =>
          simp [opaqueAddContract, opaqueAddEntry, declareOpaque,
            mkOpaque, ExternEntry.contract, opaqueAdd, opaqueAddPre] at hpre
      | cons v2 rest2 =>
          cases rest2 with
          | nil =>
              cases v1 with
              | int a =>
                  cases v2 with
                  | int b =>
                      exact ⟨.int (a + b), m, by
                        simp [opaqueAddContract, opaqueAddEntry,
                          declareOpaque, mkOpaque, ExternEntry.contract,
                          opaqueAdd, opaqueAddPost]⟩
                  | ptr _ _ =>
                      simp [opaqueAddContract, opaqueAddEntry,
                        declareOpaque, mkOpaque, ExternEntry.contract,
                        opaqueAdd, opaqueAddPre] at hpre
                  | undef =>
                      simp [opaqueAddContract, opaqueAddEntry,
                        declareOpaque, mkOpaque, ExternEntry.contract,
                        opaqueAdd, opaqueAddPre] at hpre
              | ptr _ _ =>
                  simp [opaqueAddContract, opaqueAddEntry,
                    declareOpaque, mkOpaque, ExternEntry.contract,
                    opaqueAdd, opaqueAddPre] at hpre
              | undef =>
                  simp [opaqueAddContract, opaqueAddEntry,
                    declareOpaque, mkOpaque, ExternEntry.contract,
                    opaqueAdd, opaqueAddPre] at hpre
          | cons _ _ =>
              simp [opaqueAddContract, opaqueAddEntry, declareOpaque,
                mkOpaque, ExternEntry.contract, opaqueAdd, opaqueAddPre] at hpre

theorem opaqueRegistry_assumptions_eq :
    opaqueRegistry.assumptions =
      [("external_opaque_add", "external.assumption.opaque_add")] := by
  unfold opaqueRegistry
  rw [addOpaque_assumptions, defaultExternRegistry_assumptions]
  rfl

/- The helper emitted through the registry-aware pinned C-text command. -/
pinnedSliceProgramWithExtern ExternalOpaqueBody
  (entry := "helper")
  (sig := ([.u64], .void))
  (prelude := "")
  (types := opaqueTypes)
  (macros := [])
  (layout := opaqueLayout)
  (extern := opaqueRegistry)
  (mutation := SliceMutation.mk "external_opaque_add(x, 7)" "external_opaque_add(x, 8)")
  (src := include_str "fixtures/opaque_helper.c.i")

/-- The admission predicate: one integer argument. -/
def opaqueAdmits : List Val → Mem → Prop := fun args _ => ∃ k, args = [.int k]

/-! ## Extracting the emitted helper without spelling its AST -/

private theorem opaqueHelperFuncs_ne_nil : ExternalOpaqueBody.funcs ≠ [] := by
  intro h
  have hlen : ExternalOpaqueBody.funcs.length = 1 := by decide
  rw [h] at hlen
  exact absurd hlen (by decide)

private def opaqueHelperFunc : SFunc :=
  match h : ExternalOpaqueBody.funcs with
  | f :: _ => f
  | [] => False.elim (opaqueHelperFuncs_ne_nil h)

private theorem opaqueHelperFunc_shape :
    opaqueHelperFunc.name = "helper" ∧
      opaqueHelperFunc.ret = .void ∧
      opaqueHelperFunc.params = [("x", .u64)] :=
  ⟨rfl, rfl, rfl⟩

private theorem opaqueHelper_lookup :
    ExternalOpaqueBody.lookup "helper" = some opaqueHelperFunc :=
  rfl

private def opaqueHelperFirst : SStmt :=
  match opaqueHelperFunc.body with
  | .seq a _ => a
  | other => other

private def opaqueHelperSecond : SStmt :=
  match opaqueHelperFunc.body with
  | .seq _ b => b
  | other => other

private theorem opaqueHelperFunc_body :
    opaqueHelperFunc.body = .seq opaqueHelperFirst opaqueHelperSecond :=
  rfl

private theorem opaqueHelperSecond_eq : opaqueHelperSecond = .ret none :=
  rfl

private theorem norm64_idem (x : Int) :
    Val.normalize 64 (Val.normalize 64 x) = Val.normalize 64 x := by
  simp only [Val.normalize]
  exact Int.emod_eq_of_lt (Int.emod_nonneg x (by decide))
    (Int.emod_lt_of_pos x (by decide))

private theorem opaqueAddPre_pair (a b : Int) (m : Mem) :
    opaqueAddContract.pre [.int a, .int b] m = true := by
  change opaqueAddPre [.int a, .int b] m = true
  rfl

private theorem opaqueAddPost_pair (a b : Int) (m : Mem) :
    opaqueAddContract.post [.int a, .int b] m (.int (a + b)) m := by
  change opaqueAddPost [.int a, .int b] m (.int (a + b)) m
  exact ⟨rfl, rfl⟩

private theorem opaqueAddPost_heap_eq {args : List Val} {m : Mem} {v : Val}
    {m' : Mem} (h : opaqueAddContract.post args m v m') : m' = m := by
  change opaqueAddPost args m v m' at h
  unfold opaqueAddPost at h
  split at h
  · exact h.2
  · cases h

private def opaqueInitialState (k : Int) (m : Mem) : SState :=
  initState opaqueHelperFunc ExternalOpaqueBody [.int k] m

private def opaqueCallState (k : Int) (m : Mem) : SState :=
  ⟨bindParams opaqueHelperFunc.params [.int k], m, ExternalOpaqueBody,
    opaqueHelperFunc.ret, opaqueHelperFirst, .seq opaqueHelperSecond .stop⟩

private def opaqueReturnState (k : Int) (m : Mem) : SState :=
  ⟨bindParams opaqueHelperFunc.params [.int k], m, ExternalOpaqueBody,
    opaqueHelperFunc.ret, opaqueHelperSecond, .stop⟩

/-! ## Generic step inversion for the three concrete states -/

private theorem sStepWith_seq_eq {R : ExternRegistry} {env : Env} {mem : Mem}
    {p : Program} {retTy : STy} {a b : SStmt} {k : SCont} {o : SOutcome}
    (h : SStepWith R ⟨env, mem, p, retTy, .seq a b, k⟩ o) :
    o = .step ⟨env, mem, p, retTy, a, .seq b k⟩ := by
  cases h with
  | seqStep => rfl

private theorem sStepWith_retNone_stop_eq {R : ExternRegistry} {env : Env}
    {mem : Mem} {p : Program} {retTy : STy} {o : SOutcome}
    (hrt : retTy = .void)
    (h : SStepWith R ⟨env, mem, p, retTy, .ret none, .stop⟩ o) :
    o = .ret .undef mem := by
  cases hrt
  cases h with
  | retNone _ hres =>
      cases hres with
      | stop => rfl

private theorem sResume_seq_eq {env : Env} {mem : Mem} {p : Program}
    {retTy : STy} {b : SStmt} {k : SCont} {o : SOutcome}
    (h : SResume env mem p retTy (.seq b k) o) :
    o = .step ⟨env, mem, p, retTy, b, k⟩ := by
  cases h with
  | seq => rfl

private theorem opaqueInitial_step {k : Int} {m : Mem} {o : SOutcome}
    (h : SStepAssumed opaqueRegistry (opaqueInitialState k m) o) :
    o = .step (opaqueCallState k m) := by
  have h1 : SStepWith opaqueRegistry
      ⟨bindParams opaqueHelperFunc.params [.int k], m, ExternalOpaqueBody,
        opaqueHelperFunc.ret, .seq opaqueHelperFirst opaqueHelperSecond,
        .stop⟩ o := by
    simpa [opaqueInitialState, initState, opaqueHelperFunc_body]
      using ssStepAssumed_of_step h
  have := sStepWith_seq_eq h1
  simpa [opaqueCallState] using this

private theorem opaqueReturn_step {k : Int} {m : Mem} {o : SOutcome}
    (h : SStepAssumed opaqueRegistry (opaqueReturnState k m) o) :
    o = .ret .undef m := by
  have hrt : opaqueHelperFunc.ret = .void := opaqueHelperFunc_shape.2.1
  have h1 : SStepWith opaqueRegistry
      ⟨bindParams opaqueHelperFunc.params [.int k], m, ExternalOpaqueBody,
        .void, .ret none, .stop⟩ o := by
    simpa [opaqueReturnState, opaqueHelperSecond_eq, hrt]
      using ssStepAssumed_of_step h
  exact sStepWith_retNone_stop_eq rfl h1

private theorem opaqueCall_step {k : Int} {m : Mem} {o : SOutcome}
    (h : SStepAssumed opaqueRegistry (opaqueCallState k m) o) :
    o = .step (opaqueReturnState k m) := by
  have hAdm := ssStepAssumed_admissible h
  dsimp only [opaqueCallState, opaqueHelperFirst, opaqueHelperFunc,
    ExternalOpaqueBody] at hAdm
  obtain ⟨v, m', env', hpre, hpost, hb, hres⟩ :=
    callStepAdmissible_opaque_witness
      (R := opaqueRegistry)
      (env := bindParams opaqueHelperFunc.params [.int k]) (m := m)
      (p := ExternalOpaqueBody) (retTy := opaqueHelperFunc.ret)
      (name := "external_opaque_add") (dest := none)
      (ps := [.size, .size]) (ret := .u64)
      (c := opaqueAddContract) (id := "external.assumption.opaque_add")
      (h := opaqueAdd_trust)
      (vs := [.int (Val.normalize 64 k), .int 7])
      (k := .seq opaqueHelperSecond .stop)
      (hsig := by rfl)
      (hlookup := by rfl)
      (hargs := by
        simp only [Sealean.C.Source.evalLibArgs, Sealean.C.Source.evalExpr,
          Sealean.C.Source.castVal, Sealean.C.Source.bindParams, SExpr.ty,
          STy.target, Ty.interpret, Ty.isSigned, Ty.isInteger, Ty.bitWidth,
          reduceIte, Bool.false_eq_true, Val.cast,
          Val.signedValue, opaqueHelperFunc_shape.2.2, norm64_idem]
        rfl)
      (hbind := ⟨.int (Val.normalize 64 k + 7), m,
        bindParams opaqueHelperFunc.params [.int k],
        opaqueAddPre_pair (Val.normalize 64 k) 7 m,
        opaqueAddPost_pair (Val.normalize 64 k) 7 m,
        by rfl⟩)
      hAdm
  have hres' : SResume env' m' ExternalOpaqueBody opaqueHelperFunc.ret
      (.seq opaqueHelperSecond .stop) o := hres
  have ho := sResume_seq_eq hres'
  have henv' : env' = bindParams opaqueHelperFunc.params [.int k] := by
    simpa [externBind] using hb.symm
  have hm' := opaqueAddPost_heap_eq hpost
  rw [ho]
  simp [opaqueReturnState, henv', hm']

/-! ## Existence of the halting run -/

private theorem opaqueHelper_steps (k : Int) (m : Mem) :
    SStepAssumed opaqueRegistry (opaqueInitialState k m)
        (.step (opaqueCallState k m)) ∧
      SStepAssumed opaqueRegistry (opaqueCallState k m)
        (.step (opaqueReturnState k m)) ∧
      SStepAssumed opaqueRegistry (opaqueReturnState k m) (.ret .undef m) := by
  refine ⟨?_, ?_, ?_⟩
  · have hseq : SStepAssumed opaqueRegistry
        ⟨bindParams opaqueHelperFunc.params [.int k], m, ExternalOpaqueBody,
          opaqueHelperFunc.ret, .seq opaqueHelperFirst opaqueHelperSecond,
          .stop⟩ (.step (opaqueCallState k m)) :=
      ⟨SStepWith.seqStep, by trivial⟩
    simpa [opaqueInitialState, initState, opaqueHelperFunc_body] using hseq
  · dsimp only [opaqueCallState, opaqueHelperFirst, opaqueHelperFunc,
      ExternalOpaqueBody]
    refine ssStepAssumed_of_externOpaque (R := opaqueRegistry)
      (env := bindParams opaqueHelperFunc.params [.int k]) (m := m)
      (p := ExternalOpaqueBody) (retTy := opaqueHelperFunc.ret)
      (name := "external_opaque_add") (dest := none)
      (ps := [.size, .size]) (ret := .u64)
      (vs := [.int (Val.normalize 64 k), .int 7])
      (m' := m) (r := .int (Val.normalize 64 k + 7))
      (env' := bindParams opaqueHelperFunc.params [.int k])
      (o := .step (opaqueReturnState k m))
      (hsig := by rfl)
      (hargs := by
        simp only [Sealean.C.Source.evalLibArgs, Sealean.C.Source.evalExpr,
          Sealean.C.Source.castVal, Sealean.C.Source.bindParams, SExpr.ty,
          STy.target, Ty.interpret, Ty.isSigned, Ty.isInteger, Ty.bitWidth,
          reduceIte, Bool.false_eq_true, Val.cast,
          Val.signedValue, opaqueHelperFunc_shape.2.2, norm64_idem]
        rfl)
      (hassumed := AssumedCall.mk (by rfl)
        (opaqueAddPre_pair (Val.normalize 64 k) 7 m)
        (opaqueAddPost_pair (Val.normalize 64 k) 7 m))
      (hlookup := by rfl)
      (hnoab := fun h => h.2)
      (hb := by rfl)
      SResume.seq
  · have hret : SStepAssumed opaqueRegistry
        ⟨bindParams opaqueHelperFunc.params [.int k], m, ExternalOpaqueBody,
          .void, .ret none, .stop⟩ (.ret .undef m) :=
      ⟨SStepWith.retNone rfl (SResumeRet.stop .undef), by trivial⟩
    simpa [opaqueReturnState, opaqueHelperSecond_eq, opaqueHelperFunc_shape.2.1]
      using hret

private theorem opaqueHelper_halting {k : Int} {m : Mem} :
    SHaltsToWith opaqueRegistry (opaqueInitialState k m) (.ret .undef m) := by
  obtain ⟨h1, h2, h3⟩ := opaqueHelper_steps k m
  exact SHaltsToWith.ret (SRunWith.step h1 (SRunWith.step h2 (SRunWith.ret h3)))

/-! ## Run classification, uniqueness, fault freedom and non-divergence -/

private theorem opaqueReturn_run_eq {k : Int} {m : Mem} {n : Nat}
    {o : SOutcome} (h : SRunWith opaqueRegistry (opaqueReturnState k m) n o) :
    (n = 0 ∧ o = .step (opaqueReturnState k m)) ∨
      (n = 1 ∧ o = .ret .undef m) := by
  cases h with
  | zero s => exact Or.inl ⟨rfl, rfl⟩
  | ret hstep =>
      have ho := opaqueReturn_step hstep
      exact Or.inr ⟨rfl, ho⟩
  | fault hstep =>
      have ho := opaqueReturn_step hstep
      cases ho
  | step hstep _ =>
      have ho := opaqueReturn_step hstep
      cases ho

private theorem opaqueCall_run_eq {k : Int} {m : Mem} {n : Nat}
    {o : SOutcome} (h : SRunWith opaqueRegistry (opaqueCallState k m) n o) :
    (n = 0 ∧ o = .step (opaqueCallState k m)) ∨
      (n = 1 ∧ o = .step (opaqueReturnState k m)) ∨
      (n = 2 ∧ o = .ret .undef m) := by
  cases h with
  | zero s => exact Or.inl ⟨rfl, rfl⟩
  | ret hstep =>
      have ho := opaqueCall_step hstep
      cases ho
  | fault hstep =>
      have ho := opaqueCall_step hstep
      cases ho
  | step hstep ht =>
      have ho := opaqueCall_step hstep
      injection ho with hs'
      subst hs'
      rcases opaqueReturn_run_eq ht with ⟨h0, ho0⟩ | ⟨h1, ho1⟩
      · exact Or.inr (Or.inl ⟨by omega, by rw [ho0]⟩)
      · exact Or.inr (Or.inr ⟨by omega, by rw [ho1]⟩)

private theorem opaqueInitial_run_eq {k : Int} {m : Mem} {n : Nat}
    {o : SOutcome} (h : SRunWith opaqueRegistry (opaqueInitialState k m) n o) :
    (n = 0 ∧ o = .step (opaqueInitialState k m)) ∨
      (n = 1 ∧ o = .step (opaqueCallState k m)) ∨
      (n = 2 ∧ o = .step (opaqueReturnState k m)) ∨
      (n = 3 ∧ o = .ret .undef m) := by
  cases h with
  | zero s => exact Or.inl ⟨rfl, rfl⟩
  | ret hstep =>
      have ho := opaqueInitial_step hstep
      cases ho
  | fault hstep =>
      have ho := opaqueInitial_step hstep
      cases ho
  | step hstep ht =>
      have ho := opaqueInitial_step hstep
      injection ho with hs'
      subst hs'
      rcases opaqueCall_run_eq ht with ⟨h0, ho0⟩ | ⟨h1, ho1⟩ | ⟨h2, ho2⟩
      · exact Or.inr (Or.inl ⟨by omega, by rw [ho0]⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by rw [ho1]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by rw [ho2]⟩))

private theorem opaqueHelper_unique {k : Int} {m : Mem} {v' : Val} {m' : Mem}
    (h : SHaltsToWith opaqueRegistry (opaqueInitialState k m) (.ret v' m')) :
    v' = .undef ∧ m' = m := by
  cases h with
  | ret hrun =>
      rcases opaqueInitial_run_eq hrun with
        ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩
      · cases ho
      · cases ho
      · cases ho
      · injection ho with hv hm
        exact ⟨hv, hm⟩

private theorem opaqueHelper_no_fault {k : Int} {m : Mem} {fl : Fault} :
    ¬ SHaltsToWith opaqueRegistry (opaqueInitialState k m) (.fault fl) := by
  intro h
  cases h with
  | fault hrun =>
      rcases opaqueInitial_run_eq hrun with
        ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ <;> cases ho

private theorem opaqueHelper_no_diverge {k : Int} {m : Mem} :
    ¬ SDivergesWith opaqueRegistry (opaqueInitialState k m) := by
  intro hd
  obtain ⟨s', hrun⟩ := hd 3
  rcases opaqueInitial_run_eq hrun with
    ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ <;> omega

/-- The emitted helper returns `undef` with the unchanged heap on every admitted
call, along every maximal admissible run. -/
theorem ExternalOpaqueBody_returns_undef_heap :
    ∀ args m, opaqueAdmits args m →
      CReturnsWith opaqueRegistry ExternalOpaqueBody "helper" args m ⟨.undef, m⟩ ∧
        AllMaximalSourceRunsReturnWith opaqueRegistry ExternalOpaqueBody
          "helper" args m ⟨.undef, m⟩ := by
  intro args m h
  obtain ⟨k, rfl⟩ := h
  have hret := opaqueHelper_halting (k := k) (m := m)
  refine ⟨⟨opaqueHelperFunc, opaqueHelper_lookup, hret⟩, ?_⟩
  refine ⟨opaqueHelperFunc, opaqueHelper_lookup, hret, ?_, ?_, ?_⟩
  · intro v' m' hv
    exact opaqueHelper_unique hv
  · intro fl hfl
    exact opaqueHelper_no_fault hfl
  · intro hd
    exact opaqueHelper_no_diverge hd

/-- The emitted helper's registry-aware single-thread theorem. -/
theorem ExternalOpaqueBody_single_thread :
    SingleThreadTheoremWith opaqueRegistry ExternalOpaqueBody "helper" opaqueAdmits := by
  intro args m h
  obtain ⟨hc, ha⟩ := ExternalOpaqueBody_returns_undef_heap args m h
  exact ⟨⟨.undef, m⟩, hc, ha⟩

/-- The caller-visible named assumption carrying the opaque contract and its
explicit realization witness. -/
def opaqueNamedAssumption : NamedAssumption where
  name := "external_opaque_add"
  id := "external.assumption.opaque_add"
  contract := opaqueAddContract
  realized := opaqueAdd_realized
  trust := opaqueAdd_trust

/-- The composed result of the emitted helper's registry-aware single-thread
theorem with the supplied inputs, effective registry and named assumption. -/
def opaqueComposedResult :
    ComposedResultWith opaqueRegistry ExternalOpaqueBody "helper" opaqueAdmits :=
  composeExternalWith opaqueRegistry ExternalOpaqueBody "helper" opaqueAdmits
    ExternalOpaqueBody_single_thread opaqueInputs [opaqueNamedAssumption]
    (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hnil
      · exact ⟨rfl, rfl⟩
      · simp at hnil)

/-! ## Composed-result, trust-boundary and named-assumption facts -/

theorem opaqueComposed_boundary_eq :
    opaqueComposedResult.boundary = trustBoundary opaqueRegistry := rfl

theorem opaqueComposed_assumptions_eq :
    opaqueComposedResult.assumptions = [opaqueNamedAssumption] := rfl

theorem opaqueComposed_registry_eq :
    opaqueComposedResult.registry = opaqueRegistry := rfl

theorem opaqueComposed_single_thread_eq :
    opaqueComposedResult.single_thread = ExternalOpaqueBody_single_thread := rfl

theorem opaqueComposed_single_thread_claim :
    SingleThreadTheoremWith opaqueRegistry ExternalOpaqueBody "helper" opaqueAdmits :=
  composedWith_single_thread opaqueComposedResult

theorem opaqueComposed_assumption_visible :
    (opaqueNamedAssumption.name, opaqueNamedAssumption.id) ∈
      opaqueComposedResult.boundary.assumptions :=
  composedWith_assumption_visible opaqueComposedResult (by
    rw [opaqueComposed_assumptions_eq]
    exact List.mem_cons_self ..)

theorem opaqueComposed_named_assumption_in_boundary :
    ("external_opaque_add", "external.assumption.opaque_add") ∈
      opaqueComposedResult.boundary.assumptions := by
  simpa [opaqueNamedAssumption] using opaqueComposed_assumption_visible

theorem opaqueComposed_boundary_assumptions :
    opaqueComposedResult.boundary.assumptions = opaqueRegistry.assumptions :=
  composedWith_boundary_assumptions opaqueComposedResult

theorem opaqueComposed_assumption_post :
    ∃ v m', opaqueNamedAssumption.contract.post [.int 3, .int 4] Mem.empty v m' ∧
      v = .int 7 ∧ m' = Mem.empty := by
  have hmem : opaqueNamedAssumption ∈ opaqueComposedResult.assumptions := by
    rw [opaqueComposed_assumptions_eq]
    exact List.mem_cons_self ..
  have hpre :
      opaqueNamedAssumption.contract.pre [.int 3, .int 4] Mem.empty = true :=
    rfl
  obtain ⟨v, m', hpost⟩ :=
    composedWith_assumption_post opaqueComposedResult hmem hpre
  have hpost' :
      opaqueNamedAssumption.contract.post [.int 3, .int 4] Mem.empty v m' := hpost
  have hv : v = .int 7 ∧ m' = Mem.empty := by
    simpa [opaqueNamedAssumption, opaqueAddContract, opaqueAddEntry,
      declareOpaque, mkOpaque, ExternEntry.contract, opaqueAdd,
      opaqueAddPost] using hpost'
  exact ⟨v, m', hpost, hv.1, hv.2⟩

theorem opaqueComposed_modeled_no_assumption :
    ∀ e ∈ opaqueRegistry, e.contract.trust = .modeled →
      e.assumptionId? = none := by
  intro e hmem htrust
  exact composedWith_modeled_no_assumption opaqueComposedResult e hmem htrust

theorem opaqueComposed_opaque_no_transition :
    ∀ e ∈ opaqueRegistry, ∀ id, e.contract.trust = .assumed id →
      e.exec? = none ∧ e.toKernel = none := by
  intro e hmem id htrust
  exact composedWith_opaque_no_transition opaqueComposedResult e hmem id htrust
