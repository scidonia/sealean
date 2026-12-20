/-
The downstream external partial and non-returning fixture: it imports only
`Sealean.External`, declares a non-returning panic primitive, imports the
guarded local C helper bytes through the public registry-aware pinned C-text
command, proves the panic branch unreachable under the admitted guard
precondition, obtains a sound partial outcome for every admitted call,
exercises a modeled partial registry entry, and composes the partial outcome
with the effective registry, trust-boundary metadata and partial named
assumption.
-/
import Sealean.External

open Sealean
open Sealean.External
open Sealean.C.Source

/-! ## Non-returning panic primitive and effective registry -/

/-- The caller-supplied non-returning panic primitive `external_panic`. -/
def externalPanic : NonReturningPrimitive where
  name := "external_panic"
  params := []
  result := .void
  pre := fun _ _ => true
  effect := {}
  assumptionId := "external.assumption.external_panic"

/-- The registry entry produced by `declareNonReturning` for the panic
primitive. -/
def partialPanicEntry : ExternEntry := declareNonReturning externalPanic

/-- The effective registry: the panic primitive layered over the shipped
default registry. -/
def partialRegistry : ExternRegistry :=
  addNonReturning defaultExternRegistry externalPanic

/-- The layout registry used by the C-text import. -/
def partialLayout : LayoutRegistry := shippedRegistry

/-- The supplied typedef entry for `uint64_t`. -/
def partialTypes : List SliceType :=
  [SliceType.mk "uint64_t" "unsigned long"]

/-- The explicit external inputs supplied to composition. -/
def partialInputs : ExternalInputs where
  layout := partialLayout
  prelude := ""
  types := partialTypes
  macros := []

/- The guard helper emitted through the registry-aware pinned C-text command. -/
pinnedSliceProgramWithExtern PartialPanicHelper
  (entry := "guard")
  (sig := ([.u64], .void))
  (prelude := "")
  (types := partialTypes)
  (macros := [])
  (layout := partialLayout)
  (extern := partialRegistry)
  (mutation := SliceMutation.mk "x == 0" "x == 1")
  (src := include_str "fixtures/panic_helper.c.i")

/-! ## Declaration facts for the panic primitive and registry -/

/-- The downstream non-returning primitive's contract is fail-stop with no
returning post on its precondition-satisfying call. -/
theorem partialPanic_nonReturning : partialPanicEntry.contract.NonReturning :=
  declareNonReturning_nonReturning externalPanic

/-- The panic primitive with its satisfiable precondition has no returning
realization. -/
theorem partialPanic_not_realized : ¬ partialPanicEntry.contract.Realized := by
  simpa [partialPanicEntry] using
    declareNonReturning_not_realized externalPanic (args := []) (m := Mem.empty)
      (by rfl)

/-- The effective registry exposes the panic assumption pair exactly. -/
theorem partialRegistry_assumptions_eq :
    partialRegistry.assumptions =
      [("external_panic", "external.assumption.external_panic")] := by
  unfold partialRegistry
  rw [addNonReturning_assumptions, defaultExternRegistry_assumptions]
  rfl

/-! ## Admission predicates and the partial sequential contract -/

/-- The guard admission predicate admitting the concrete argument `1`. -/
def partialGuardAdmits : List Val → Mem → Prop := fun args _ => args = [.int 1]

/-- The all-inputs admission predicate: one integer argument. -/
def partialAllAdmits : List Val → Mem → Prop :=
  fun args _ => ∃ k, args = [.int k]

/-- The witness partial sequential contract for the guard helper. -/
def partialHelperSequential : PartialSequentialContract where
  pre := partialAllAdmits
  post := fun _ m v m' => v = .undef ∧ m' = m
  footprint := Sealean.Contracts.Footprint.empty
  faults := []
  assumptions := [("external_panic", "external.assumption.external_panic")]

/-! ## Extracting the emitted helper without spelling its AST -/

private theorem partialHelperFuncs_ne_nil : PartialPanicHelper.funcs ≠ [] := by
  intro h
  have hlen : PartialPanicHelper.funcs.length = 1 := by decide
  rw [h] at hlen
  exact absurd hlen (by decide)

private def partialHelperFunc : SFunc :=
  match h : PartialPanicHelper.funcs with
  | f :: _ => f
  | [] => False.elim (partialHelperFuncs_ne_nil h)

private theorem partialHelperFunc_shape :
    partialHelperFunc.name = "guard" ∧
      partialHelperFunc.ret = .void ∧
      partialHelperFunc.params = [("x", .u64)] :=
  ⟨rfl, rfl, rfl⟩

private theorem partialHelper_lookup :
    PartialPanicHelper.lookup "guard" = some partialHelperFunc :=
  rfl

private def partialHelperBodyFirst : SStmt :=
  match partialHelperFunc.body with
  | .seq a _ => a
  | other => other

private def partialHelperBodySecond : SStmt :=
  match partialHelperFunc.body with
  | .seq _ b => b
  | other => other

private theorem partialHelperFunc_body :
    partialHelperFunc.body = .seq partialHelperBodyFirst partialHelperBodySecond :=
  rfl

private theorem partialHelperBodySecond_eq : partialHelperBodySecond = .ret none :=
  rfl

private def partialHelperCond : SExpr :=
  match partialHelperBodyFirst with
  | .ite c _ _ => c
  | _ => .num 0 .int

private def partialHelperThen : SStmt :=
  match partialHelperBodyFirst with
  | .ite _ t _ => t
  | other => other

private def partialHelperElse : SStmt :=
  match partialHelperBodyFirst with
  | .ite _ _ e => e
  | other => other

private theorem partialHelperBodyFirst_eq :
    partialHelperBodyFirst =
      .ite partialHelperCond partialHelperThen partialHelperElse :=
  rfl

private theorem partialHelperCond_eq :
    partialHelperCond = .cmp .eq (.var "x" .u64) (.num 0 .int) :=
  rfl

private theorem partialHelperElse_eq : partialHelperElse = .skip :=
  rfl

private def partialHelperEnv (k : Int) : Env :=
  bindParams partialHelperFunc.params [.int k]

private theorem partialHelperEnv_x (k : Int) :
    partialHelperEnv k "x" = some (.int k) := by
  unfold partialHelperEnv
  rw [show partialHelperFunc.params = [("x", .u64)] from
    partialHelperFunc_shape.2.2]
  simp [Sealean.C.Source.bindParams]

private def partialInitialState (k : Int) (m : Mem) : SState :=
  initState partialHelperFunc PartialPanicHelper [.int k] m

private def partialIteState (k : Int) (m : Mem) : SState :=
  ⟨partialHelperEnv k, m, PartialPanicHelper, partialHelperFunc.ret,
    partialHelperBodyFirst, .seq partialHelperBodySecond .stop⟩

private def partialElseState (k : Int) (m : Mem) : SState :=
  ⟨partialHelperEnv k, m, PartialPanicHelper, partialHelperFunc.ret,
    partialHelperElse, .seq partialHelperBodySecond .stop⟩

private def partialCallState (k : Int) (m : Mem) : SState :=
  ⟨partialHelperEnv k, m, PartialPanicHelper, partialHelperFunc.ret,
    partialHelperThen, .seq partialHelperBodySecond .stop⟩

private def partialReturnState (k : Int) (m : Mem) : SState :=
  ⟨partialHelperEnv k, m, PartialPanicHelper, partialHelperFunc.ret,
    partialHelperBodySecond, .stop⟩

/-! ## Condition evaluation -/

private theorem partialCond_eval_false {k : Int} {m : Mem}
    (hnz : Val.normalize 64 k ≠ 0) :
    Sealean.C.Source.evalCond (partialHelperEnv k) m partialHelperCond =
      .ok false := by
  rw [partialHelperCond_eq]
  have hcast1 : castVal STy.u64 STy.u64 (.int k) =
      .ok (.int (Val.normalize 64 k)) := by
    simp [castVal, Val.cast, STy.target, Ty.interpret, Ty.isSigned,
      Ty.bitWidth, Ty.isInteger, Val.normalize]
  have hcast2 : castVal STy.int STy.u64 (.int 0) = .ok (.int 0) := by
    simp [castVal, Val.cast, STy.target, Ty.interpret, Ty.isSigned,
      Ty.bitWidth, Ty.isInteger, Val.normalize, Val.signedValue]
  simp [Sealean.C.Source.evalCond, Sealean.C.Source.evalExpr,
    partialHelperEnv_x k, STy.usualConversion, STy.usualArith, STy.promote,
    STy.rank, STy.isIntegral, STy.isSigned, hcast1, hcast2, Val.compare,
    Val.truthy, SExpr.ty, cmpOpToVal, hnz]

private theorem partialCond_eval_true {k : Int} {m : Mem}
    (hz : Val.normalize 64 k = 0) :
    Sealean.C.Source.evalCond (partialHelperEnv k) m partialHelperCond =
      .ok true := by
  rw [partialHelperCond_eq]
  have hcast1 : castVal STy.u64 STy.u64 (.int k) =
      .ok (.int (Val.normalize 64 k)) := by
    simp [castVal, Val.cast, STy.target, Ty.interpret, Ty.isSigned,
      Ty.bitWidth, Ty.isInteger, Val.normalize]
  have hcast2 : castVal STy.int STy.u64 (.int 0) = .ok (.int 0) := by
    simp [castVal, Val.cast, STy.target, Ty.interpret, Ty.isSigned,
      Ty.bitWidth, Ty.isInteger, Val.normalize, Val.signedValue]
  simp [Sealean.C.Source.evalCond, Sealean.C.Source.evalExpr,
    partialHelperEnv_x k, STy.usualConversion, STy.usualArith, STy.promote,
    STy.rank, STy.isIntegral, STy.isSigned, hcast1, hcast2, Val.compare,
    Val.truthy, SExpr.ty, cmpOpToVal, hz]

/-! ## Generic step inversion for the concrete states -/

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

private theorem partialInitial_step {k : Int} {m : Mem} {o : SOutcome}
    (h : SStepAssumed partialRegistry (partialInitialState k m) o) :
    o = .step (partialIteState k m) := by
  have h1 : SStepWith partialRegistry
      ⟨partialHelperEnv k, m, PartialPanicHelper, partialHelperFunc.ret,
        .seq partialHelperBodyFirst partialHelperBodySecond, .stop⟩ o := by
    simpa [partialInitialState, initState, partialHelperEnv,
      partialHelperFunc_body] using ssStepAssumed_of_step h
  have := sStepWith_seq_eq h1
  simpa [partialIteState] using this

private theorem partialIte_step_false {k : Int} {m : Mem} {o : SOutcome}
    (hcond : evalCond (partialHelperEnv k) m partialHelperCond = .ok false)
    (h : SStepAssumed partialRegistry (partialIteState k m) o) :
    o = .step (partialElseState k m) := by
  have h1 : SStepWith partialRegistry
      ⟨partialHelperEnv k, m, PartialPanicHelper, partialHelperFunc.ret,
        .ite partialHelperCond partialHelperThen partialHelperElse,
        .seq partialHelperBodySecond .stop⟩ o := by
    simpa [partialIteState, partialHelperBodyFirst_eq]
      using ssStepAssumed_of_step h
  cases h1 with
  | iteTrue hc =>
      rw [hcond] at hc
      cases hc
  | iteFalse _ =>
      rfl
  | iteFault hc =>
      rw [hcond] at hc
      cases hc

private theorem partialIte_step_true {k : Int} {m : Mem} {o : SOutcome}
    (hcond : evalCond (partialHelperEnv k) m partialHelperCond = .ok true)
    (h : SStepAssumed partialRegistry (partialIteState k m) o) :
    o = .step (partialCallState k m) := by
  have h1 : SStepWith partialRegistry
      ⟨partialHelperEnv k, m, PartialPanicHelper, partialHelperFunc.ret,
        .ite partialHelperCond partialHelperThen partialHelperElse,
        .seq partialHelperBodySecond .stop⟩ o := by
    simpa [partialIteState, partialHelperBodyFirst_eq]
      using ssStepAssumed_of_step h
  cases h1 with
  | iteTrue _ => rfl
  | iteFalse hc =>
      rw [hcond] at hc
      cases hc
  | iteFault hc =>
      rw [hcond] at hc
      cases hc

private theorem partialElse_step {k : Int} {m : Mem} {o : SOutcome}
    (h : SStepAssumed partialRegistry (partialElseState k m) o) :
    o = .step (partialReturnState k m) := by
  have h1 : SStepWith partialRegistry
      ⟨partialHelperEnv k, m, PartialPanicHelper, partialHelperFunc.ret,
        .skip, .seq partialHelperBodySecond .stop⟩ o := by
    simpa [partialElseState, partialHelperElse_eq]
      using ssStepAssumed_of_step h
  cases h1 with
  | skipStep hres =>
      have ho := sResume_seq_eq hres
      simpa [partialReturnState] using ho

private theorem partialReturn_step {k : Int} {m : Mem} {o : SOutcome}
    (h : SStepAssumed partialRegistry (partialReturnState k m) o) :
    o = .ret .undef m := by
  have hrt : partialHelperFunc.ret = .void := partialHelperFunc_shape.2.1
  have h1 : SStepWith partialRegistry
      ⟨partialHelperEnv k, m, PartialPanicHelper, .void, .ret none, .stop⟩ o := by
    simpa [partialReturnState, partialHelperBodySecond_eq, hrt]
      using ssStepAssumed_of_step h
  exact sStepWith_retNone_stop_eq rfl h1

/-! ## The declared non-returning call state -/

private theorem partialCall_nonReturning {k : Int} {m : Mem} :
    NonReturningCall partialRegistry (partialCallState k m) := by
  unfold NonReturningCall
  dsimp only [partialCallState, partialHelperThen, partialHelperBodyFirst,
    partialHelperFunc, PartialPanicHelper, partialRegistry, addNonReturning,
    declareNonReturning, mkNonReturningOpaque, externalPanic,
    ExternEntry.contract, partialHelperEnv, Sealean.C.Source.bindParams,
    Sealean.C.Source.resolveTypedCall, Sealean.C.Source.libSig,
    Sealean.C.Source.externSigs, ExternRegistry.lookup,
    ExternRegistry.extend, List.find?]
  and_intros <;> rfl

/-! ## Admissible steps -/

private theorem partialInitial_step_admissible (k : Int) (m : Mem) :
    SStepAssumed partialRegistry (partialInitialState k m)
      (.step (partialIteState k m)) := by
  have hseq : SStepAssumed partialRegistry
      ⟨partialHelperEnv k, m, PartialPanicHelper, partialHelperFunc.ret,
        .seq partialHelperBodyFirst partialHelperBodySecond, .stop⟩
      (.step (partialIteState k m)) :=
    ⟨SStepWith.seqStep, by trivial⟩
  simpa [partialInitialState, initState, partialHelperEnv,
    partialHelperFunc_body] using hseq

private theorem partialIte_step_admissible_false {k : Int} {m : Mem}
    (hcond : evalCond (partialHelperEnv k) m partialHelperCond = .ok false) :
    SStepAssumed partialRegistry (partialIteState k m)
      (.step (partialElseState k m)) := by
  have h : SStepWith partialRegistry (partialIteState k m)
      (.step (partialElseState k m)) := by
    simpa [partialIteState, partialElseState, partialHelperBodyFirst_eq]
      using (SStepWith.iteFalse (R := partialRegistry)
        (env := partialHelperEnv k) (m := m) (p := PartialPanicHelper)
        (retTy := partialHelperFunc.ret) (c := partialHelperCond)
        (t := partialHelperThen) (e := partialHelperElse)
        (k := .seq partialHelperBodySecond .stop) hcond)
  exact ⟨h, by trivial⟩

private theorem partialIte_step_admissible_true {k : Int} {m : Mem}
    (hcond : evalCond (partialHelperEnv k) m partialHelperCond = .ok true) :
    SStepAssumed partialRegistry (partialIteState k m)
      (.step (partialCallState k m)) := by
  have h : SStepWith partialRegistry (partialIteState k m)
      (.step (partialCallState k m)) := by
    simpa [partialIteState, partialCallState, partialHelperBodyFirst_eq]
      using (SStepWith.iteTrue (R := partialRegistry)
        (env := partialHelperEnv k) (m := m) (p := PartialPanicHelper)
        (retTy := partialHelperFunc.ret) (c := partialHelperCond)
        (t := partialHelperThen) (e := partialHelperElse)
        (k := .seq partialHelperBodySecond .stop) hcond)
  exact ⟨h, by trivial⟩

private theorem partialElse_step_admissible (k : Int) (m : Mem) :
    SStepAssumed partialRegistry (partialElseState k m)
      (.step (partialReturnState k m)) := by
  have h : SStepWith partialRegistry (partialElseState k m)
      (.step (partialReturnState k m)) := by
    have hres : SResume (partialHelperEnv k) m PartialPanicHelper
        partialHelperFunc.ret (.seq partialHelperBodySecond .stop)
        (.step (partialReturnState k m)) :=
      SResume.seq
    simpa [partialElseState, partialHelperElse_eq, partialReturnState]
      using (SStepWith.skipStep (R := partialRegistry)
        (env := partialHelperEnv k) (m := m) (p := PartialPanicHelper)
        (retTy := partialHelperFunc.ret)
        (k := .seq partialHelperBodySecond .stop) hres)
  exact ⟨h, by trivial⟩

private theorem partialReturn_step_admissible (k : Int) (m : Mem) :
    SStepAssumed partialRegistry (partialReturnState k m) (.ret .undef m) := by
  have hret : SStepAssumed partialRegistry
      ⟨partialHelperEnv k, m, PartialPanicHelper, .void, .ret none, .stop⟩
      (.ret .undef m) :=
    ⟨SStepWith.retNone rfl (SResumeRet.stop .undef), by trivial⟩
  simpa [partialReturnState, partialHelperBodySecond_eq,
    partialHelperFunc_shape.2.1] using hret

/-! ## Non-returning-call reachability facts -/

private theorem partialInitial_not_nonReturning {k : Int} {m : Mem} :
    ¬ NonReturningCall partialRegistry (partialInitialState k m) := by
  simp [NonReturningCall, partialInitialState, initState, partialHelperFunc_body]

private theorem partialIte_not_nonReturning {k : Int} {m : Mem} :
    ¬ NonReturningCall partialRegistry (partialIteState k m) := by
  simp [NonReturningCall, partialIteState, partialHelperBodyFirst_eq]

private theorem partialElse_not_nonReturning {k : Int} {m : Mem} :
    ¬ NonReturningCall partialRegistry (partialElseState k m) := by
  simp [NonReturningCall, partialElseState, partialHelperElse_eq]

private theorem partialReturn_not_nonReturning {k : Int} {m : Mem} :
    ¬ NonReturningCall partialRegistry (partialReturnState k m) := by
  simp [NonReturningCall, partialReturnState, partialHelperBodySecond_eq]

private theorem partialReturn_no_reach {k : Int} {m : Mem} :
    ¬ SReachesNonReturningWith partialRegistry (partialReturnState k m) := by
  intro h
  cases h with
  | here hnr => exact partialReturn_not_nonReturning hnr
  | step hstep _ =>
      have ho := partialReturn_step hstep
      cases ho

private theorem partialElse_no_reach {k : Int} {m : Mem} :
    ¬ SReachesNonReturningWith partialRegistry (partialElseState k m) := by
  intro h
  cases h with
  | here hnr => exact partialElse_not_nonReturning hnr
  | step hstep ht =>
      have ho := partialElse_step hstep
      cases ho
      exact partialReturn_no_reach ht

private theorem partialIte_no_reach_false {k : Int} {m : Mem}
    (hcond : evalCond (partialHelperEnv k) m partialHelperCond = .ok false) :
    ¬ SReachesNonReturningWith partialRegistry (partialIteState k m) := by
  intro h
  cases h with
  | here hnr => exact partialIte_not_nonReturning hnr
  | step hstep ht =>
      have ho := partialIte_step_false hcond hstep
      cases ho
      exact partialElse_no_reach ht

private theorem partialInitial_no_reach_false {k : Int} {m : Mem}
    (hcond : evalCond (partialHelperEnv k) m partialHelperCond = .ok false) :
    ¬ SReachesNonReturningWith partialRegistry (partialInitialState k m) := by
  intro h
  cases h with
  | here hnr => exact partialInitial_not_nonReturning hnr
  | step hstep ht =>
      have ho := partialInitial_step hstep
      cases ho
      exact partialIte_no_reach_false hcond ht

/-! ## Run classification -/

private theorem partialCall_run_eq {k : Int} {m : Mem} {n : Nat}
    {o : SOutcome}
    (h : SRunWith partialRegistry (partialCallState k m) n o) :
    n = 0 ∧ o = .step (partialCallState k m) := by
  cases h with
  | zero s => exact ⟨rfl, rfl⟩
  | ret hstep =>
      exact False.elim
        (no_ssStepAssumed_of_nonReturningCall
          (partialCall_nonReturning (k := k) (m := m)) hstep)
  | fault hstep =>
      exact False.elim
        (no_ssStepAssumed_of_nonReturningCall
          (partialCall_nonReturning (k := k) (m := m)) hstep)
  | step hstep _ =>
      exact False.elim
        (no_ssStepAssumed_of_nonReturningCall
          (partialCall_nonReturning (k := k) (m := m)) hstep)

private theorem partialReturn_run_eq {k : Int} {m : Mem} {n : Nat}
    {o : SOutcome} (h : SRunWith partialRegistry
      (partialReturnState k m) n o) :
    (n = 0 ∧ o = .step (partialReturnState k m)) ∨
      (n = 1 ∧ o = .ret .undef m) := by
  cases h with
  | zero s => exact Or.inl ⟨rfl, rfl⟩
  | ret hstep =>
      have ho := partialReturn_step hstep
      exact Or.inr ⟨rfl, ho⟩
  | fault hstep =>
      have ho := partialReturn_step hstep
      cases ho
  | step hstep _ =>
      have ho := partialReturn_step hstep
      cases ho

private theorem partialElse_run_eq {k : Int} {m : Mem} {n : Nat}
    {o : SOutcome} (h : SRunWith partialRegistry
      (partialElseState k m) n o) :
    (n = 0 ∧ o = .step (partialElseState k m)) ∨
      (n = 1 ∧ o = .step (partialReturnState k m)) ∨
      (n = 2 ∧ o = .ret .undef m) := by
  cases h with
  | zero s => exact Or.inl ⟨rfl, rfl⟩
  | ret hstep =>
      have ho := partialElse_step hstep
      cases ho
  | fault hstep =>
      have ho := partialElse_step hstep
      cases ho
  | step hstep ht =>
      have ho := partialElse_step hstep
      injection ho with hs'
      subst hs'
      rcases partialReturn_run_eq ht with ⟨h0, ho0⟩ | ⟨h1, ho1⟩
      · exact Or.inr (Or.inl ⟨by omega, by rw [ho0]⟩)
      · exact Or.inr (Or.inr ⟨by omega, by rw [ho1]⟩)

private theorem partialIte_run_eq_false {k : Int} {m : Mem} {n : Nat}
    {o : SOutcome}
    (hcond : evalCond (partialHelperEnv k) m partialHelperCond = .ok false)
    (h : SRunWith partialRegistry (partialIteState k m) n o) :
    (n = 0 ∧ o = .step (partialIteState k m)) ∨
      (n = 1 ∧ o = .step (partialElseState k m)) ∨
      (n = 2 ∧ o = .step (partialReturnState k m)) ∨
      (n = 3 ∧ o = .ret .undef m) := by
  cases h with
  | zero s => exact Or.inl ⟨rfl, rfl⟩
  | ret hstep =>
      have ho := partialIte_step_false hcond hstep
      cases ho
  | fault hstep =>
      have ho := partialIte_step_false hcond hstep
      cases ho
  | step hstep ht =>
      have ho := partialIte_step_false hcond hstep
      injection ho with hs'
      subst hs'
      rcases partialElse_run_eq ht with ⟨h0, ho0⟩ | ⟨h1, ho1⟩ | ⟨h2, ho2⟩
      · exact Or.inr (Or.inl ⟨by omega, by rw [ho0]⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by rw [ho1]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by rw [ho2]⟩))

private theorem partialIte_run_eq_true {k : Int} {m : Mem} {n : Nat}
    {o : SOutcome}
    (hcond : evalCond (partialHelperEnv k) m partialHelperCond = .ok true)
    (h : SRunWith partialRegistry (partialIteState k m) n o) :
    (n = 0 ∧ o = .step (partialIteState k m)) ∨
      (n = 1 ∧ o = .step (partialCallState k m)) := by
  cases h with
  | zero s => exact Or.inl ⟨rfl, rfl⟩
  | ret hstep =>
      have ho := partialIte_step_true hcond hstep
      cases ho
  | fault hstep =>
      have ho := partialIte_step_true hcond hstep
      cases ho
  | step hstep ht =>
      have ho := partialIte_step_true hcond hstep
      injection ho with hs'
      subst hs'
      have hzero := partialCall_run_eq ht
      exact Or.inr ⟨by omega, by rw [hzero.2]⟩

private theorem partialInitial_run_eq_false {k : Int} {m : Mem} {n : Nat}
    {o : SOutcome}
    (hcond : evalCond (partialHelperEnv k) m partialHelperCond = .ok false)
    (h : SRunWith partialRegistry (partialInitialState k m) n o) :
    (n = 0 ∧ o = .step (partialInitialState k m)) ∨
      (n = 1 ∧ o = .step (partialIteState k m)) ∨
      (n = 2 ∧ o = .step (partialElseState k m)) ∨
      (n = 3 ∧ o = .step (partialReturnState k m)) ∨
      (n = 4 ∧ o = .ret .undef m) := by
  cases h with
  | zero s => exact Or.inl ⟨rfl, rfl⟩
  | ret hstep =>
      have ho := partialInitial_step hstep
      cases ho
  | fault hstep =>
      have ho := partialInitial_step hstep
      cases ho
  | step hstep ht =>
      have ho := partialInitial_step hstep
      injection ho with hs'
      subst hs'
      rcases partialIte_run_eq_false hcond ht with
        ⟨h0, ho0⟩ | ⟨h1, ho1⟩ | ⟨h2, ho2⟩ | ⟨h3, ho3⟩
      · exact Or.inr (Or.inl ⟨by omega, by rw [ho0]⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by rw [ho1]⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by rw [ho2]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by rw [ho3]⟩)))

private theorem partialInitial_run_eq_true {k : Int} {m : Mem} {n : Nat}
    {o : SOutcome}
    (hcond : evalCond (partialHelperEnv k) m partialHelperCond = .ok true)
    (h : SRunWith partialRegistry (partialInitialState k m) n o) :
    (n = 0 ∧ o = .step (partialInitialState k m)) ∨
      (n = 1 ∧ o = .step (partialIteState k m)) ∨
      (n = 2 ∧ o = .step (partialCallState k m)) := by
  cases h with
  | zero s => exact Or.inl ⟨rfl, rfl⟩
  | ret hstep =>
      have ho := partialInitial_step hstep
      cases ho
  | fault hstep =>
      have ho := partialInitial_step hstep
      cases ho
  | step hstep ht =>
      have ho := partialInitial_step hstep
      injection ho with hs'
      subst hs'
      rcases partialIte_run_eq_true hcond ht with ⟨h0, ho0⟩ | ⟨h1, ho1⟩
      · exact Or.inr (Or.inl ⟨by omega, by rw [ho0]⟩)
      · exact Or.inr (Or.inr ⟨by omega, by rw [ho1]⟩)

/-! ## Guard unreachability and the returning theorem under `partialGuardAdmits` -/

private theorem partialHelper_allMaximal_nonzero {k : Int} {m : Mem}
    (hnz : Val.normalize 64 k ≠ 0) :
    AllMaximalSourceRunsReturnWith partialRegistry PartialPanicHelper "guard"
      [.int k] m ⟨.undef, m⟩ := by
  have hcond := partialCond_eval_false (k := k) (m := m) hnz
  have h1 := partialInitial_step_admissible k m
  have h2 := partialIte_step_admissible_false (k := k) (m := m) hcond
  have h3 := partialElse_step_admissible k m
  have h4 := partialReturn_step_admissible k m
  have hhalt : SHaltsToWith partialRegistry (partialInitialState k m)
      (.ret .undef m) :=
    SHaltsToWith.ret
      (SRunWith.step h1 (SRunWith.step h2
        (SRunWith.step h3 (SRunWith.ret h4))))
  refine ⟨partialHelperFunc, partialHelper_lookup, hhalt, ?_, ?_, ?_⟩
  · intro v' m' hv
    cases hv with
    | ret hrun =>
        rcases partialInitial_run_eq_false hcond hrun with
          ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩
        · cases ho
        · cases ho
        · cases ho
        · cases ho
        · injection ho with hv' hm'
          exact ⟨hv', hm'⟩
  · intro fl hfl
    cases hfl with
    | fault hrun =>
        rcases partialInitial_run_eq_false hcond hrun with
          ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ <;> cases ho
  · intro hd
    obtain ⟨s', hrun⟩ := hd 4
    rcases partialInitial_run_eq_false hcond hrun with
      ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ <;> omega

private theorem partialHelper_no_faultsWith_nonzero {k : Int} {m : Mem}
    (hnz : Val.normalize 64 k ≠ 0) (fl : Fault) :
    ¬ CFaultsWith partialRegistry PartialPanicHelper "guard" [.int k] m fl := by
  intro hfl
  obtain ⟨f, hlookup, hhalt⟩ := hfl
  have hf : f = partialHelperFunc := by
    rw [partialHelper_lookup] at hlookup
    exact (Option.some.inj hlookup).symm
  rw [hf] at hhalt
  have hno := partialHelper_allMaximal_nonzero (k := k) (m := m) hnz
  obtain ⟨f0, hlookup0, _, _, hnf, _⟩ := hno
  have hf0 : f0 = partialHelperFunc := by
    rw [partialHelper_lookup] at hlookup0
    exact (Option.some.inj hlookup0).symm
  rw [hf0] at hnf
  exact hnf fl (by simpa [partialInitialState] using hhalt)

private theorem partialHelper_no_aborts_nonzero {k : Int} {m : Mem}
    (hnz : Val.normalize 64 k ≠ 0) :
    ¬ AbortsWith partialRegistry PartialPanicHelper "guard" [.int k] m := by
  have hcond := partialCond_eval_false (k := k) (m := m) hnz
  intro h
  obtain ⟨f, hlookup, hreach⟩ := h
  have hf : f = partialHelperFunc := by
    rw [partialHelper_lookup] at hlookup
    exact (Option.some.inj hlookup).symm
  rw [hf] at hreach
  exact partialInitial_no_reach_false hcond (by simpa [partialInitialState] using hreach)

/-- Under `partialGuardAdmits`, no admissible run reaches the declared
non-returning call. -/
theorem PartialPanicHelper_guard_unreachable :
    ∀ args m, partialGuardAdmits args m →
      ¬ AbortsWith partialRegistry PartialPanicHelper "guard" args m := by
  intro args m hadm
  unfold partialGuardAdmits at hadm
  subst args
  exact partialHelper_no_aborts_nonzero (k := 1) (by decide)

private theorem partialHelper_returns_at_one (m : Mem) :
    CReturnsWith partialRegistry PartialPanicHelper "guard" [.int 1] m
        ⟨.undef, m⟩ ∧
      AllMaximalSourceRunsReturnWith partialRegistry PartialPanicHelper
        "guard" [.int 1] m ⟨.undef, m⟩ := by
  have hnz : Val.normalize 64 1 ≠ 0 := by decide
  obtain ⟨f, hlookup, hret, huniq, hnofault, hnodiv⟩ :=
    partialHelper_allMaximal_nonzero (k := 1) (m := m) hnz
  exact ⟨⟨f, hlookup, hret⟩, ⟨f, hlookup, hret, huniq, hnofault, hnodiv⟩⟩

/-- Under `partialGuardAdmits`, the guard helper returns `undef` on the
unchanged heap with no fault and no divergence. -/
theorem PartialPanicHelper_guarded_returns :
    SingleThreadTheoremWith partialRegistry PartialPanicHelper "guard"
      partialGuardAdmits := by
  intro args m hadm
  unfold partialGuardAdmits at hadm
  subst args
  obtain ⟨hcr, hall⟩ := partialHelper_returns_at_one m
  exact ⟨⟨.undef, m⟩, hcr, hall⟩

/-! ## All-inputs sound partial outcome -/

/-! The all-inputs partial outcome: returning on a non-zero normalised
argument, or reaching the declared panic call on a zero one. -/
private theorem partialHelper_aborts_zero {k : Int} {m : Mem}
    (hz : Val.normalize 64 k = 0) :
    AbortsWith partialRegistry PartialPanicHelper "guard" [.int k] m := by
  have hcond := partialCond_eval_true (k := k) (m := m) hz
  have h1 := partialInitial_step_admissible (k := k) (m := m)
  have h2 := partialIte_step_admissible_true (k := k) (m := m) hcond
  have hnr := partialCall_nonReturning (k := k) (m := m)
  exact ⟨partialHelperFunc, partialHelper_lookup,
    SReachesNonReturningWith.step h1
      (SReachesNonReturningWith.step h2 (SReachesNonReturningWith.here hnr))⟩

private theorem partialHelper_no_fault_zero {k : Int} {m : Mem}
    (hz : Val.normalize 64 k = 0) (fl : Fault) :
    ¬ SHaltsToWith partialRegistry (partialInitialState k m) (.fault fl) := by
  intro hfl
  cases hfl with
  | fault hrun =>
      have hcond := partialCond_eval_true (k := k) (m := m) hz
      rcases partialInitial_run_eq_true hcond hrun with
        ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ <;> cases ho

private theorem partialHelper_no_faultsWith_zero {k : Int} {m : Mem}
    (hz : Val.normalize 64 k = 0) (fl : Fault) :
    ¬ CFaultsWith partialRegistry PartialPanicHelper "guard" [.int k] m fl := by
  intro hfl
  obtain ⟨f, hlookup, hhalt⟩ := hfl
  have hf : f = partialHelperFunc := by
    rw [partialHelper_lookup] at hlookup
    exact (Option.some.inj hlookup).symm
  rw [hf] at hhalt
  exact partialHelper_no_fault_zero hz fl
    (by simpa [partialInitialState] using hhalt)

private theorem partialAssumptions_visible :
    ∀ pair, pair ∈ partialHelperSequential.assumptions →
      pair ∈ (trustBoundary partialRegistry).assumptions := by
  intro pair hpair
  rw [trustBoundary_assumptions, partialRegistry_assumptions_eq]
  simpa [partialHelperSequential] using hpair

private theorem partialHelperFrame (m : Mem) :
    Sealean.Contracts.agreesOutside m m
      partialHelperSequential.footprint := by
  intro b o _
  rfl

/-- The guard helper's partial sequential contract is satisfied by the
registry-aware source semantics. -/
theorem PartialPanicHelper_partial_satisfies :
    partialHelperSequential.SatisfiesWith partialRegistry
      PartialPanicHelper "guard" := by
  intro args m hpre
  change ∃ k, args = [.int k] at hpre
  obtain ⟨k, rfl⟩ := hpre
  by_cases hz : Val.normalize 64 k = 0
  · refine Or.inr ⟨partialHelper_aborts_zero hz, ?_, ?_⟩
    · intro fl hfl
      exact (partialHelper_no_faultsWith_zero hz fl hfl).elim
    · exact partialAssumptions_visible
  · refine Or.inl ⟨⟨.undef, m⟩, ?_, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
    · exact partialHelper_allMaximal_nonzero hz
    · exact partialHelperFrame m
    · intro fl hfl
      exact (partialHelper_no_faultsWith_nonzero hz fl hfl).elim
    · exact partialAssumptions_visible

/-- The all-inputs partial single-thread theorem for the guard helper. -/
theorem PartialPanicHelper_partial_outcome :
    PartialSingleThreadTheoremWith partialRegistry PartialPanicHelper "guard"
      partialHelperSequential.pre partialHelperSequential.post :=
  partialHelperSequential.toPartialSingleThreadTheoremWith
    PartialPanicHelper_partial_satisfies

/-! ## Modeled partial registry entry -/

private def partialModeledPre (args : List Val) (_m : Mem) : Bool :=
  decide (args = [] ∨ args = [.int 0])

private def partialModeledPost (args : List Val) (_m : Mem) (v : Val)
    (m' : Mem) : Prop :=
  args = [] ∧ v = .undef ∧ m' = Mem.empty

private def partialModeledAborts (args : List Val) (_m : Mem) : Prop :=
  args = [.int 0]

private def partialModeledExec (args : List Val) (_m : Mem) :
    Except Fault ExternRun :=
  if args = [] then .ok (.returns Mem.empty .undef) else .ok .aborts

private theorem partialModeledSound :
    ∀ args m, partialModeledPre args m = true →
      (partialModeledExec args m = .ok .aborts ∧
          partialModeledAborts args m ∧
          ¬ ∃ v m', partialModeledPost args m v m') ∨
        (∃ v m',
          partialModeledExec args m = .ok (.returns m' v) ∧
            ¬ partialModeledAborts args m ∧
            partialModeledPost args m v m') := by
  intro args m hpre
  unfold partialModeledPre at hpre
  simp only [decide_eq_true_eq] at hpre
  rcases hpre with rfl | rfl
  · refine Or.inr ⟨.undef, Mem.empty, ?_, ?_, ?_⟩
    · simp [partialModeledExec]
    · simp [partialModeledAborts]
    · simp [partialModeledPost]
  · refine Or.inl ⟨?_, ?_, ?_⟩
    · simp [partialModeledExec]
    · simp [partialModeledAborts]
    · rintro ⟨v, m', hp⟩
      simp [partialModeledPost] at hp

/-- The modeled partial registry entry `external_partial_modeled`, with a
returning input `[]` and an aborting input `[.int 0]`. -/
def partialModeledEntry : ExternEntry :=
  mkPartialModeled "external_partial_modeled" [] .void
    partialModeledPre partialModeledPost partialModeledAborts {}
    partialModeledExec partialModeledSound

/-- The modeled partial entry's contract is partial-realized. -/
theorem PartialModeledEntry_partialRealized :
    partialModeledEntry.contract.PartialRealized := by
  simpa [partialModeledEntry, mkPartialModeled, ExternEntry.contract] using
    (modeledPartial_partialRealized
      (c := { name := "external_partial_modeled", params := [],
              result := .void, pre := partialModeledPre,
              post := partialModeledPost, effect := {},
              trust := .modeled, aborts := partialModeledAborts })
      rfl partialModeledExec partialModeledSound)

/-- The modeled partial entry's contract has no returning realization because
its satisfiable abort input has no returning post witness. -/
theorem PartialModeledEntry_not_realized :
    ¬ partialModeledEntry.contract.Realized := by
  intro hreal
  have hpre : partialModeledEntry.contract.pre [.int 0] Mem.empty = true := by
    simp [partialModeledEntry, mkPartialModeled, ExternEntry.contract,
      partialModeledPre]
  obtain ⟨v, m', hpost⟩ := hreal [.int 0] Mem.empty hpre
  simp [partialModeledEntry, mkPartialModeled, ExternEntry.contract,
    partialModeledPost] at hpost

/-- The modeled partial entry's returning input yields `.ok` with no declared
abort and the postcondition. -/
theorem PartialModeledEntry_returns_ok :
    externExecWith [partialModeledEntry] "external_partial_modeled"
        Mem.empty [] = .ok (Mem.empty, .undef) ∧
      ¬ partialModeledEntry.contract.aborts [] Mem.empty ∧
      partialModeledEntry.contract.post [] Mem.empty .undef Mem.empty := by
  refine ⟨?_, ?_, ?_⟩
  · simp [externExecWith, partialModeledEntry, mkPartialModeled,
      ExternRegistry.lookup, ExternEntry.contract, partialModeledExec]
  · simp [partialModeledEntry, mkPartialModeled, ExternEntry.contract,
      partialModeledAborts]
  · simp [partialModeledEntry, mkPartialModeled, ExternEntry.contract,
      partialModeledPost]

/-! ## Opaque partial primitive and trust-boundary visibility -/

/-- The caller-supplied partial primitive `external_partial_opaque`. -/
def externalPartialOpaque : PartialPrimitive where
  name := "external_partial_opaque"
  params := []
  result := .void
  pre := fun args _ => decide (args = [] ∨ args = [.int 0])
  post := fun args _ v m' => args = [] ∧ v = .undef ∧ m' = Mem.empty
  aborts := fun args _ => args = [.int 0]
  effect := {}
  assumptionId := "external.assumption.external_partial_opaque"

private theorem externalPartialOpaque_partial :
    ∀ args m, externalPartialOpaque.pre args m = true →
      (¬ externalPartialOpaque.aborts args m ∧
        ∃ v m', externalPartialOpaque.post args m v m') ∨
      (externalPartialOpaque.aborts args m ∧
        ¬ ∃ v m', externalPartialOpaque.post args m v m') := by
  intro args m hpre
  unfold externalPartialOpaque at hpre ⊢
  simp only [decide_eq_true_eq] at hpre
  rcases hpre with rfl | rfl
  · left
    refine ⟨?_, .undef, Mem.empty, ?_⟩
    · simp
    · simp
  · right
    refine ⟨rfl, ?_⟩
    rintro ⟨v, m', h⟩
    simp at h

/-- The opaque partial registry entry produced by `declarePartial`. -/
def partialOpaqueEntry : ExternEntry :=
  declarePartial externalPartialOpaque externalPartialOpaque_partial

/-- The opaque partial entry's contract is partial-realized. -/
theorem partialOpaqueEntry_partialRealized :
    partialOpaqueEntry.contract.PartialRealized :=
  declarePartial_partialRealized externalPartialOpaque
    externalPartialOpaque_partial

/-- The effective registry layering the opaque partial primitive over the
panic registry, with the opaque pair ahead of the panic pair. -/
def partialOpaqueRegistry : ExternRegistry :=
  addPartial partialRegistry externalPartialOpaque externalPartialOpaque_partial

/-- The opaque partial entry's contract has no returning realization because
its satisfiable abort input has no returning post witness. -/
theorem partialOpaqueEntry_not_realized :
    ¬ partialOpaqueEntry.contract.Realized := by
  intro hreal
  have hpre : partialOpaqueEntry.contract.pre [.int 0] Mem.empty = true := by
    simp [partialOpaqueEntry, declarePartial, mkPartialOpaque,
      ExternEntry.contract, externalPartialOpaque]
  obtain ⟨v, m', hpost⟩ := hreal [.int 0] Mem.empty hpre
  simp [partialOpaqueEntry, declarePartial, mkPartialOpaque,
    ExternEntry.contract, externalPartialOpaque] at hpost

/-- The opaque partial entry has no transition, exposes its assumption id and
has no verified kernel. -/
theorem partialOpaqueEntry_shape :
    partialOpaqueEntry.exec? = none ∧
      partialOpaqueEntry.assumptionId? =
        some "external.assumption.external_partial_opaque" ∧
      partialOpaqueEntry.toKernel = none :=
  declarePartial_shape externalPartialOpaque externalPartialOpaque_partial

/-- The layered registry exposes the opaque partial pair ahead of the panic
pair. -/
theorem partialOpaqueRegistry_assumptions_eq :
    partialOpaqueRegistry.assumptions =
      [("external_partial_opaque", "external.assumption.external_partial_opaque"),
       ("external_panic", "external.assumption.external_panic")] := by
  unfold partialOpaqueRegistry
  rw [addPartial_assumptions, partialRegistry_assumptions_eq]
  rfl

/-- The opaque partial assumption pair is visible in the effective trust
boundary. -/
theorem partialOpaqueEntry_assumption_visible :
    ("external_partial_opaque", "external.assumption.external_partial_opaque") ∈
      (trustBoundary partialOpaqueRegistry).assumptions := by
  rw [trustBoundary_assumptions, partialOpaqueRegistry_assumptions_eq]
  simp

/-- The caller-visible partial named assumption carrying the opaque partial
contract and its explicit partial-realization hypothesis. -/
def partialOpaqueAssumption : PartialNamedAssumption where
  name := "external_partial_opaque"
  id := "external.assumption.external_partial_opaque"
  contract := partialOpaqueEntry.contract
  partialRealized := partialOpaqueEntry_partialRealized
  trust := rfl

/-- The opaque partial assumption yields the returning outcome on the empty
argument list. -/
theorem partialOpaqueAssumption_returning_input :
    ¬ partialOpaqueAssumption.contract.aborts [] Mem.empty ∧
      ∃ v m', partialOpaqueAssumption.contract.post [] Mem.empty v m' := by
  have hpre : partialOpaqueAssumption.contract.pre [] Mem.empty = true := by
    simp [partialOpaqueAssumption, partialOpaqueEntry, declarePartial,
      mkPartialOpaque, ExternEntry.contract, externalPartialOpaque]
  rcases PartialNamedAssumption.outcome partialOpaqueAssumption hpre with
    hret | ⟨hab, _⟩
  · exact hret
  · simp [partialOpaqueAssumption, partialOpaqueEntry, declarePartial,
      mkPartialOpaque, ExternEntry.contract, externalPartialOpaque] at hab

/-- The opaque partial assumption yields the declared abort outcome and no
returning post witness on `[.int 0]`. -/
theorem partialOpaqueAssumption_abort_input :
    partialOpaqueAssumption.contract.aborts [.int 0] Mem.empty ∧
      ¬ ∃ v m', partialOpaqueAssumption.contract.post [.int 0] Mem.empty v m' := by
  have hpre : partialOpaqueAssumption.contract.pre [.int 0] Mem.empty = true := by
    simp [partialOpaqueAssumption, partialOpaqueEntry, declarePartial,
      mkPartialOpaque, ExternEntry.contract, externalPartialOpaque]
  rcases PartialNamedAssumption.outcome partialOpaqueAssumption hpre with
    ⟨hnoab, _⟩ | hab
  · exfalso
    simp [partialOpaqueAssumption, partialOpaqueEntry, declarePartial,
      mkPartialOpaque, ExternEntry.contract, externalPartialOpaque] at hnoab
  · exact hab

/-! ## Partial named assumption and partial composition -/

/-- The caller-visible partial named assumption carrying the panic contract
and its explicit partial-realization hypothesis. -/
def partialPanicAssumption : PartialNamedAssumption where
  name := "external_panic"
  id := "external.assumption.external_panic"
  contract := partialPanicEntry.contract
  partialRealized := partialRealized_of_nonReturning
    (declareNonReturning_nonReturning externalPanic)
  trust := rfl

private theorem partialPanicAssumption_lookup :
    partialRegistry.lookup partialPanicAssumption.name =
      some (.opaque partialPanicAssumption.contract
        partialPanicAssumption.id partialPanicAssumption.trust) := by
  unfold partialRegistry addNonReturning
  rw [ExternRegistry.lookup_extend]
  simp [partialPanicAssumption, partialPanicEntry, declareNonReturning,
    mkNonReturningOpaque, externalPanic, ExternRegistry.lookup,
    ExternEntry.contract]

/-- The composed partial result of the guard helper's all-inputs partial
outcome with the supplied inputs, effective registry and partial named
assumption. -/
def partialComposedResult : PartialComposedResultWith partialRegistry
    PartialPanicHelper "guard" partialHelperSequential.pre
    partialHelperSequential.post :=
  composeExternalPartialWith partialRegistry PartialPanicHelper "guard"
    partialHelperSequential.pre partialHelperSequential.post
    PartialPanicHelper_partial_outcome partialInputs [partialPanicAssumption]
    (by
      intro a ha
      rcases List.mem_singleton.mp ha with rfl
      exact ⟨rfl, partialPanicAssumption_lookup⟩)
    none

/-- The composed partial result carries the registry's assumption list
unchanged into its boundary. -/
theorem partialComposed_boundary_assumptions :
    partialComposedResult.boundary.assumptions = partialRegistry.assumptions :=
  composedPartialWith_boundary_assumptions partialComposedResult

/-- The carried panic assumption remains visible in the composed boundary. -/
theorem partialComposed_assumption_visible :
    (partialPanicAssumption.name, partialPanicAssumption.id) ∈
      partialComposedResult.boundary.assumptions :=
  composedPartialWith_assumption_visible partialComposedResult
    (a := partialPanicAssumption)
    (by
      change partialPanicAssumption ∈ [partialPanicAssumption]
      exact List.mem_cons_self ..)

/-- The carried panic assumption yields its exclusive returning-or-abort
outcome for the empty argument list. -/
theorem partialComposed_assumption_outcome :
    (¬ partialPanicAssumption.contract.aborts [] Mem.empty ∧
        ∃ v m', partialPanicAssumption.contract.post [] Mem.empty v m') ∨
      (partialPanicAssumption.contract.aborts [] Mem.empty ∧
        ¬ ∃ v m', partialPanicAssumption.contract.post [] Mem.empty v m') :=
  composedPartialWith_assumption_outcome partialComposedResult
    (a := partialPanicAssumption)
    (by
      change partialPanicAssumption ∈ [partialPanicAssumption]
      exact List.mem_cons_self ..)
    (args := []) (m := Mem.empty) rfl
