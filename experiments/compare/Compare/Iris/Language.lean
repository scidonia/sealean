import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun
import Iris.Std.Relation
import Iris.ProgramLogic.Language

namespace Compare.Iris

open Sealean Sealean.C.Source FromMathlib

/-- Observations of the source language: none. -/
abbrev Obs := Empty

/-- Iris expressions: a running source state's components without its
physical memory, a finished source result, or a fault. -/
inductive Expr where
  | running (env : Env) (prog : Program) (retTy : STy) (stmt : SStmt) (k : SCont)
  | done (r : SourceResult)
  | faulted (f : Fault)

def Expr.runningExpr (s : SState) : Expr :=
  .running s.env s.prog s.retTy s.stmt s.k

def Expr.toSState : Expr → Mem → Option SState
  | .running env prog retTy stmt k, m => some ⟨env, m, prog, retTy, stmt, k⟩
  | _, _ => none

def Expr.initExpr (f : SFunc) (p : Program) (args : List Val) : Expr :=
  .running (Sealean.C.Source.bindParams f.params args) p f.ret f.body .stop

instance : Iris.ProgramLogic.ToVal Expr SourceResult where
  toVal
    | .done r => some r
    | .running .. => none
    | .faulted _ => none
  ofVal := Expr.done
  coe_of_toVal_eq_some := by
    intro e v h
    cases e with
    | running env prog retTy stmt k => cases h
    | done r =>
      injection h with h
      subst h
      rfl
    | faulted f => cases h
  toVal_coe := by
    intro v
    rfl

theorem Expr.toSState_eq_some_iff (e : Expr) (m : Mem) (s : SState) :
    Expr.toSState e m = some s ↔ e = Expr.runningExpr s ∧ m = s.mem := by
  cases e with
  | running env prog retTy stmt k =>
    constructor
    · intro h
      have hs : (⟨env, m, prog, retTy, stmt, k⟩ : SState) = s :=
        Option.some.inj h
      obtain rfl : s = ⟨env, m, prog, retTy, stmt, k⟩ := hs.symm
      exact ⟨rfl, rfl⟩
    · rintro ⟨he, hm⟩
      cases s with
      | mk s_env s_mem s_prog s_retTy s_stmt s_k =>
        simp only [Expr.runningExpr] at he
        injection he with h1 h2 h3 h4 h5
        subst h1
        subst h2
        subst h3
        subst h4
        subst h5
        subst hm
        rfl
  | done r =>
    constructor
    · intro h
      cases h
    · rintro ⟨he, _⟩
      have hfalse : False := by
        simp [Expr.runningExpr] at he
      exact hfalse.elim
  | faulted f =>
    constructor
    · intro h
      cases h
    · rintro ⟨he, _⟩
      have hfalse : False := by
        simp [Expr.runningExpr] at he
      exact hfalse.elim

theorem Expr.toSState_initExpr (f : SFunc) (p : Program) (args : List Val) (m : Mem) :
    Expr.toSState (Expr.initExpr f p args) m = some (initState f p args m) := by
  rfl

theorem Expr.initExpr_eq_runningExpr (f : SFunc) (p : Program) (args : List Val) (m : Mem) :
    Expr.initExpr f p args = Expr.runningExpr (initState f p args m) := by
  rfl

theorem Expr.toVal_eq_some_iff (e : Expr) (r : SourceResult) :
    Iris.ProgramLogic.ToVal.toVal e = some r ↔ e = Expr.done r := by
  cases e with
  | running env prog retTy stmt k =>
    simp [Iris.ProgramLogic.ToVal.toVal]
  | done r' =>
    constructor
    · intro h
      injection h with h
      cases h
      rfl
    · intro h
      injection h with h
      cases h
      rfl
  | faulted f =>
    simp [Iris.ProgramLogic.ToVal.toVal]

inductive PrimStepRel : Expr × Mem → List Empty → Expr × Mem → List Expr → Prop where
  | step {s s' : SState} (h : SStep s (.step s')) :
      PrimStepRel (Expr.runningExpr s, s.mem) [] (Expr.runningExpr s', s'.mem) []
  | ret {s : SState} {v : Val} {m' : Mem} (h : SStep s (.ret v m')) :
      PrimStepRel (Expr.runningExpr s, s.mem) [] (Expr.done ⟨v, m'⟩, m') []
  | fault {s : SState} {f : Fault} (h : SStep s (.fault f)) :
      PrimStepRel (Expr.runningExpr s, s.mem) [] (Expr.faulted f, s.mem) []

instance : Iris.ProgramLogic.PrimStep Expr Mem (List Empty) where
  primStep conf obs res := PrimStepRel conf obs (res.1, res.2.1) res.2.2

theorem PrimStepRel_iff (e : Expr) (m : Mem) (obs : List Empty) (e' : Expr) (m' : Mem)
    (efs : List Expr) :
    PrimStepRel (e, m) obs (e', m') efs ↔
      obs = [] ∧ efs = [] ∧ ∃ s : SState, Expr.toSState e m = some s ∧
        ((∃ s' : SState, SStep s (.step s') ∧ Expr.toSState e' m' = some s') ∨
         (∃ v : Val, ∃ mret : Mem, SStep s (.ret v mret) ∧
           e' = Expr.done ⟨v, mret⟩ ∧ m' = mret) ∨
         (∃ f : Fault, SStep s (.fault f) ∧
           e' = Expr.faulted f ∧ m' = m)) := by
  constructor
  · intro h
    cases h with
    | @step s s' hs =>
      exact ⟨rfl, rfl, s, rfl, Or.inl ⟨s', hs, rfl⟩⟩
    | ret hs =>
      rename_i s v
      exact ⟨rfl, rfl, s, rfl, Or.inr (Or.inl ⟨v, m', hs, rfl, rfl⟩)⟩
    | @fault s f hs =>
      exact ⟨rfl, rfl, s, rfl, Or.inr (Or.inr ⟨f, hs, rfl, rfl⟩)⟩
  · rintro ⟨hobs, hefs, s, hs, h⟩
    subst hobs
    subst hefs
    obtain ⟨he, hm⟩ := (Expr.toSState_eq_some_iff e m s).1 hs
    subst he
    subst hm
    rcases h with ⟨s', hstep, hs'⟩ | ⟨v, mret, hstep, he', hm'⟩ | ⟨f, hstep, he', hm'⟩
    · obtain ⟨he', hm'⟩ := (Expr.toSState_eq_some_iff e' m' s').1 hs'
      subst he'
      subst hm'
      exact PrimStepRel.step hstep
    · subst he'
      subst hm'
      exact PrimStepRel.ret hstep
    · subst he'
      subst hm'
      exact PrimStepRel.fault hstep

theorem PrimStepRel_obs_nil (e : Expr) (m : Mem) (obs : List Empty) (e' : Expr) (m' : Mem)
    (efs : List Expr) (h : PrimStepRel (e, m) obs (e', m') efs) : obs = [] := by
  obtain ⟨hobs, -, -⟩ := (PrimStepRel_iff e m obs e' m' efs).1 h
  exact hobs

theorem PrimStepRel_efs_nil (e : Expr) (m : Mem) (obs : List Empty) (e' : Expr) (m' : Mem)
    (efs : List Expr) (h : PrimStepRel (e, m) obs (e', m') efs) : efs = [] := by
  obtain ⟨-, hefs, -⟩ := (PrimStepRel_iff e m obs e' m' efs).1 h
  exact hefs

theorem not_primStep_done (r : SourceResult) (m : Mem) (obs : List Empty) (e' : Expr)
    (m' : Mem) (efs : List Expr) : ¬ PrimStepRel (Expr.done r, m) obs (e', m') efs := by
  intro h
  obtain ⟨-, -, s, hs, -⟩ := (PrimStepRel_iff (Expr.done r) m obs e' m' efs).1 h
  have hfalse : False := by
    simp [Expr.toSState] at hs
  exact hfalse.elim

theorem not_primStep_faulted (f : Fault) (m : Mem) (obs : List Empty) (e' : Expr)
    (m' : Mem) (efs : List Expr) : ¬ PrimStepRel (Expr.faulted f, m) obs (e', m') efs := by
  intro h
  obtain ⟨-, -, s, hs, -⟩ := (PrimStepRel_iff (Expr.faulted f) m obs e' m' efs).1 h
  have hfalse : False := by
    simp [Expr.toSState] at hs
  exact hfalse.elim

instance : Iris.ProgramLogic.Language Expr Mem Empty SourceResult where
  toPrimStep := inferInstance
  toToVal := inferInstance
  val_stuck := by
    rintro e σ obs e' σ' eₜ h
    change PrimStepRel (e, σ) obs (e', σ') eₜ at h
    obtain ⟨-, -, s, hs, -⟩ := (PrimStepRel_iff e σ obs e' σ' eₜ).1 h
    obtain ⟨rfl, rfl⟩ := (Expr.toSState_eq_some_iff e σ s).1 hs
    rfl

theorem done_notStuck (r : SourceResult) (m : Mem) :
    Iris.ProgramLogic.PrimStep.NotStuck ((Expr.done r), m) := by
  unfold Iris.ProgramLogic.PrimStep.NotStuck
  left
  simp [Iris.ProgramLogic.ToVal.toVal]

theorem done_irreducible (r : SourceResult) (m : Mem) :
    Iris.ProgramLogic.PrimStep.Irreducible ((Expr.done r), m) := by
  intro obs e' σ' eₜ h
  change PrimStepRel (Expr.done r, m) obs (e', σ') eₜ at h
  exact not_primStep_done r m obs e' σ' eₜ h

theorem faulted_stuck (f : Fault) (m : Mem) :
    Iris.ProgramLogic.PrimStep.Stuck ((Expr.faulted f), m) := by
  constructor
  · rfl
  · intro obs e' σ' eₜ h
    change PrimStepRel (Expr.faulted f, m) obs (e', σ') eₜ at h
    exact not_primStep_faulted f m obs e' σ' eₜ h

theorem faulted_notStuck (f : Fault) (m : Mem) :
    ¬ Iris.ProgramLogic.PrimStep.NotStuck ((Expr.faulted f), m) := by
  intro h
  have hstuck := faulted_stuck f m
  unfold Iris.ProgramLogic.PrimStep.NotStuck at h
  rcases h with hsome | ⟨obs, e', σ', eₜ, hstep⟩
  · rw [hstuck.1] at hsome
    simp at hsome
  · change PrimStepRel (Expr.faulted f, m) obs (e', σ') eₜ at hstep
    exact not_primStep_faulted f m obs e' σ' eₜ hstep

theorem running_stuck_iff_no_ssStep (env : Env) (prog : Program) (retTy : STy)
    (stmt : SStmt) (k : SCont) (m : Mem) :
    Iris.ProgramLogic.PrimStep.Stuck ((Expr.running env prog retTy stmt k), m) ↔
      ∀ o : SOutcome, ¬ SStep ⟨env, m, prog, retTy, stmt, k⟩ o := by
  constructor
  · intro hstuck o hstep
    rcases hstuck with ⟨-, hirr⟩
    cases o with
    | step s' =>
      exact hirr [] (Expr.runningExpr s') s'.mem [] (PrimStepRel.step hstep)
    | ret v m' =>
      exact hirr [] (Expr.done ⟨v, m'⟩) m' [] (PrimStepRel.ret hstep)
    | fault f =>
      exact hirr [] (Expr.faulted f) m [] (PrimStepRel.fault hstep)
  · intro hno
    constructor
    · rfl
    · intro obs e' σ' eₜ h
      change PrimStepRel (Expr.running env prog retTy stmt k, m) obs (e', σ') eₜ at h
      obtain ⟨hobs, hefs, s, hs, hdisj⟩ := (PrimStepRel_iff _ _ _ _ _ _).1 h
      have hstate : s = ⟨env, m, prog, retTy, stmt, k⟩ := by
        have hsome : (⟨env, m, prog, retTy, stmt, k⟩ : SState) = s :=
          Option.some.inj hs
        exact hsome.symm
      subst hstate
      rcases hdisj with ⟨s', hstep, -⟩ | ⟨v, mret, hstep, -⟩ | ⟨f, hstep, -⟩
      · exact hno (.step s') hstep
      · exact hno (.ret v mret) hstep
      · exact hno (.fault f) hstep

theorem running_notStuck_iff_ssStep (env : Env) (prog : Program) (retTy : STy)
    (stmt : SStmt) (k : SCont) (m : Mem) :
    Iris.ProgramLogic.PrimStep.NotStuck ((Expr.running env prog retTy stmt k), m) ↔
      ∃ o : SOutcome, SStep ⟨env, m, prog, retTy, stmt, k⟩ o := by
  constructor
  · intro h
    unfold Iris.ProgramLogic.PrimStep.NotStuck at h
    rcases h with hsome | ⟨obs, e', σ', eₜ, hstep⟩
    · simp [Iris.ProgramLogic.ToVal.toVal, Expr.runningExpr] at hsome
    · change PrimStepRel (Expr.running env prog retTy stmt k, m) obs (e', σ') eₜ at hstep
      obtain ⟨-, -, s, hs, hdisj⟩ := (PrimStepRel_iff _ _ _ _ _ _).1 hstep
      have hstate : s = ⟨env, m, prog, retTy, stmt, k⟩ := by
        have hsome : (⟨env, m, prog, retTy, stmt, k⟩ : SState) = s :=
          Option.some.inj hs
        exact hsome.symm
      subst hstate
      rcases hdisj with ⟨s', hstep, -⟩ | ⟨v, mret, hstep, -⟩ | ⟨f, hstep, -⟩
      · exact ⟨.step s', hstep⟩
      · exact ⟨.ret v mret, hstep⟩
      · exact ⟨.fault f, hstep⟩
  · rintro ⟨o, hstep⟩
    unfold Iris.ProgramLogic.PrimStep.NotStuck
    right
    refine ⟨[], ?_, ?_, [], ?_⟩
    · cases o with
      | step s' => exact Expr.runningExpr s'
      | ret v m' => exact Expr.done ⟨v, m'⟩
      | fault f => exact Expr.faulted f
    · cases o with
      | step s' => exact s'.mem
      | ret v m' => exact m'
      | fault f => exact m
    · cases o with
      | step s' => exact PrimStepRel.step hstep
      | ret v m' => exact PrimStepRel.ret hstep
      | fault f => exact PrimStepRel.fault hstep

private theorem state_eq_of_runningExpr_eq_mem_eq {s t : SState}
    (h : Expr.runningExpr s = Expr.runningExpr t) (hm : s.mem = t.mem) : s = t := by
  cases s; cases t
  simp only [Expr.runningExpr, Expr.running.injEq] at h
  simp only at hm
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases h1; cases h2; cases h3; cases h4; cases h5; simp only [hm]

private theorem pstep_cases {e : Expr} {m : Mem} {obs : List Empty} {e' : Expr}
    {m' : Mem} {efs : List Expr} (h : PrimStepRel (e, m) obs (e', m') efs) :
    ∃ s : SState, e = Expr.runningExpr s ∧ m = s.mem ∧ obs = [] ∧ efs = [] ∧
      ((∃ s', SStep s (.step s') ∧ e' = Expr.runningExpr s' ∧ m' = s'.mem) ∨
       (∃ v mret, SStep s (.ret v mret) ∧ e' = Expr.done ⟨v, mret⟩ ∧ m' = mret) ∨
       (∃ f, SStep s (.fault f) ∧ e' = Expr.faulted f ∧ m' = s.mem)) := by
  cases h with
  | step hs => exact ⟨_, rfl, rfl, rfl, rfl, Or.inl ⟨_, hs, rfl, rfl⟩⟩
  | ret hs => exact ⟨_, rfl, rfl, rfl, rfl, Or.inr (Or.inl ⟨_, _, hs, rfl, rfl⟩)⟩
  | fault hs => exact ⟨_, rfl, rfl, rfl, rfl, Or.inr (Or.inr ⟨_, hs, rfl, rfl⟩)⟩

private theorem pstep_det {e : Expr} {m : Mem} {obs1 : List Empty} {e1 : Expr}
    {m1 : Mem} {efs1 : List Expr} {obs2 : List Empty} {e2 : Expr} {m2 : Mem}
    {efs2 : List Expr}
    (h1 : PrimStepRel (e, m) obs1 (e1, m1) efs1)
    (h2 : PrimStepRel (e, m) obs2 (e2, m2) efs2) :
    e1 = e2 ∧ m1 = m2 := by
  obtain ⟨s1, he1, hm1, _, _, d1⟩ := pstep_cases h1
  obtain ⟨s2, he2, hm2, _, _, d2⟩ := pstep_cases h2
  have hs : s1 = s2 :=
    state_eq_of_runningExpr_eq_mem_eq (he1.symm.trans he2) (hm1.symm.trans hm2)
  subst hs
  rcases d1 with ⟨s1', hs1s, he1t, hm1t⟩ | ⟨v1, mr1, hs1s, he1t, hm1t⟩ |
    ⟨f1, hs1s, he1t, hm1t⟩ <;>
  rcases d2 with ⟨s2', hs2s, he2t, hm2t⟩ | ⟨v2, mr2, hs2s, he2t, hm2t⟩ |
    ⟨f2, hs2s, he2t, hm2t⟩
  · have ho := SStep_deterministic hs1s hs2s
    cases ho
    subst he1t; subst he2t; subst hm1t; subst hm2t
    exact ⟨rfl, rfl⟩
  · have ho := SStep_deterministic hs1s hs2s
    cases ho
  · have ho := SStep_deterministic hs1s hs2s
    cases ho
  · have ho := SStep_deterministic hs1s hs2s
    cases ho
  · have ho := SStep_deterministic hs1s hs2s
    cases ho
    subst he1t; subst he2t; subst hm1t; subst hm2t
    exact ⟨rfl, rfl⟩
  · have ho := SStep_deterministic hs1s hs2s
    cases ho
  · have ho := SStep_deterministic hs1s hs2s
    cases ho
  · have ho := SStep_deterministic hs1s hs2s
    cases ho
  · have ho := SStep_deterministic hs1s hs2s
    cases ho
    subst he1t; subst he2t; subst hm1t; subst hm2t
    exact ⟨rfl, rfl⟩

private theorem step_singleton_shape {e : Expr} {m : Mem} {obs : List Empty}
    {ρ : List Expr × Mem} (h : Iris.ProgramLogic.Language.Step ([e], m) obs ρ) :
    ∃ e' m', ρ = ([e'], m') ∧ obs = [] ∧ PrimStepRel (e, m) [] (e', m') [] := by
  have key : ∀ (ρ₁ : List Expr × Mem) (obs : List Empty) (ρ₂ : List Expr × Mem),
      Iris.ProgramLogic.Language.Step ρ₁ obs ρ₂ → ρ₁ = ([e], m) →
      ∃ e' m', ρ₂ = ([e'], m') ∧ obs = [] ∧ PrimStepRel (e, m) [] (e', m') [] := by
    intro ρ₁ obs ρ₂ hstep
    induction hstep with
    | atomic H t₁ t₂ =>
      intro hsrc
      rename_i e0 σ obs0 e0' σ' eₜ
      have hpair : (t₁ ++ e0 :: t₂, σ) = ([e], m) := hsrc
      have hpool : t₁ ++ e0 :: t₂ = [e] := congrArg Prod.fst hpair
      have hσ : σ = m := congrArg Prod.snd hpair
      have hlen := congrArg List.length hpool
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      have ht1 : t₁ = [] := List.length_eq_zero_iff.1 (by omega)
      have ht2 : t₂ = [] := List.length_eq_zero_iff.1 (by omega)
      subst ht1; subst ht2
      obtain ⟨s, he0, hσ0, hobs0, hefs0, -⟩ := pstep_cases H
      have he_eq : e0 = e := by
        have := congrArg (fun l => l.head?) hpool
        simpa using this
      have heₜ : eₜ = [] := hefs0
      change PrimStepRel (e0, σ) obs0 (e0', σ') eₜ at H
      refine ⟨e0', σ', ?_, hobs0, ?_⟩
      · subst heₜ
        rfl
      · subst heₜ
        simpa [he_eq, hσ, hobs0] using H
  exact key ([e], m) obs ρ h rfl

private theorem nSteps_singleton_inv_aux :
    ∀ {ρ : List Expr × Mem} {n : Nat} {obs : List Empty} {ρ₂ : List Expr × Mem},
      Iris.ProgramLogic.Language.NSteps n ρ obs ρ₂ →
      (∃ e m, ρ = ([e], m)) →
      obs = [] ∧ ∃ e' m', ρ₂ = ([e'], m') := by
  intro ρ n obs ρ₂ h
  induction h with
  | refl ρ =>
    intro hsrc
    obtain ⟨e, m, rfl⟩ := hsrc
    exact ⟨rfl, e, m, rfl⟩
  | cons H ht ih =>
    intro hsrc
    obtain ⟨e, m, rfl⟩ := hsrc
    obtain ⟨e₂, m₂, hρ₂, hobs1, -⟩ := step_singleton_shape H
    subst hρ₂
    obtain ⟨hobs2, e', m', hρ3⟩ := ih ⟨e₂, m₂, rfl⟩
    refine ⟨?_, e', m', hρ3⟩
    simp [hobs1, hobs2]

theorem step_obs_nil (ρ : List Expr × Mem) (obs : List Empty) (ρ' : List Expr × Mem)
    (h : Iris.ProgramLogic.Language.Step ρ obs ρ') : obs = [] := by
  cases h with
  | atomic H t₁ t₂ =>
    change PrimStepRel _ _ _ _ at H
    exact PrimStepRel_obs_nil _ _ _ _ _ _ H

theorem step_singleton_iff (e : Expr) (m : Mem) (obs : List Empty) (e' : Expr) (m' : Mem) :
    Iris.ProgramLogic.Language.Step ([e], m) obs ([e'], m') ↔
      obs = [] ∧ PrimStepRel (e, m) [] (e', m') [] := by
  constructor
  · intro h
    obtain ⟨e'', m'', hρ, hobs, hP⟩ := step_singleton_shape h
    injection hρ with h1 h2
    injection h1 with h1'
    subst h1'
    subst h2
    exact ⟨hobs, hP⟩
  · rintro ⟨rfl, hP⟩
    exact Iris.ProgramLogic.Language.Step.atomic hP [] []

theorem nSteps_singleton_inv (e : Expr) (m : Mem) (n : Nat) (obs : List Empty)
    (es : List Expr) (m' : Mem)
    (h : Iris.ProgramLogic.Language.NSteps n ([e], m) obs (es, m')) :
    obs = [] ∧ ∃ e', es = [e'] := by
  obtain ⟨hobs, e', m'', hρ⟩ := nSteps_singleton_inv_aux h ⟨e, m, rfl⟩
  refine ⟨hobs, e', ?_⟩
  have h1 : es = [e'] := congrArg Prod.fst hρ
  exact h1

private theorem step_atomic_singleton {e : Expr} {m : Mem} {obs : List Empty}
    {e' : Expr} {m' : Mem}
    (h : PrimStepRel (e, m) obs (e', m') []) :
    Iris.ProgramLogic.Language.Step ([e], m) obs ([e'], m') := by
  exact Iris.ProgramLogic.Language.Step.atomic h [] []

private theorem not_nSteps_done_succ {r : SourceResult} {m : Mem} {n : Nat}
    {obs : List Empty} {ρ : List Expr × Mem}
    (h : Iris.ProgramLogic.Language.NSteps (n + 1) ([Expr.done r], m) obs ρ) :
    False := by
  cases h with
  | cons H ht =>
    obtain ⟨e', m', -, -, hP⟩ := step_singleton_shape H
    exact not_primStep_done r m [] e' m' [] hP

private theorem not_nSteps_faulted_succ {f : Fault} {m : Mem} {n : Nat}
    {obs : List Empty} {ρ : List Expr × Mem}
    (h : Iris.ProgramLogic.Language.NSteps (n + 1) ([Expr.faulted f], m) obs ρ) :
    False := by
  cases h with
  | cons H ht =>
    obtain ⟨e', m', -, -, hP⟩ := step_singleton_shape H
    exact not_primStep_faulted f m [] e' m' [] hP

private theorem sRunFun_step_imp_nSteps (n : Nat) :
    ∀ (s s' : SState), sRunFun n s = some (.step s') →
      Iris.ProgramLogic.Language.NSteps n ([Expr.runningExpr s], s.mem) []
        ([Expr.runningExpr s'], s'.mem) := by
  induction n with
  | zero =>
    intro s s' h
    change some (SOutcome.step s) = some (SOutcome.step s') at h
    injection h with h
    injection h with hs
    obtain rfl : s' = s := hs.symm
    exact Iris.ProgramLogic.Language.NSteps.refl _
  | succ n ih =>
    intro s s' h
    cases n with
    | zero =>
      have hs : sStepFun s = some (.step s') := by simpa [sRunFun] using h
      have hSS : SStep s (.step s') := (SStep_iff_sStepFun s (.step s')).2 hs
      exact Iris.ProgramLogic.Language.NSteps.cons
        (step_atomic_singleton (PrimStepRel.step hSS))
        (Iris.ProgramLogic.Language.NSteps.refl _)
    | succ m =>
      have hd : sRunFun (m + 2) s =
          (match sStepFun s with
           | some (.step s1) => sRunFun (m + 1) s1
           | _ => none) := rfl
      rw [hd] at h
      cases hs : sStepFun s with
      | none =>
        rw [hs] at h
        simp at h
      | some o =>
        cases o with
        | step s1 =>
          have hrec : sRunFun (m + 1) s1 = some (.step s') := by
            rw [hs] at h
            exact h
          have hSS : SStep s (.step s1) := (SStep_iff_sStepFun s (.step s1)).2 hs
          exact Iris.ProgramLogic.Language.NSteps.cons
            (step_atomic_singleton (PrimStepRel.step hSS))
            (ih s1 s' hrec)
        | ret v mm =>
          rw [hs] at h
          simp at h
        | fault f =>
          rw [hs] at h
          simp at h

private theorem sRunFun_ret_imp_nSteps (n : Nat) :
    ∀ (s : SState) (v : Val) (m : Mem),
      sRunFun n s = some (.ret v m) →
      Iris.ProgramLogic.Language.NSteps n ([Expr.runningExpr s], s.mem) []
        ([Expr.done ⟨v, m⟩], m) := by
  induction n with
  | zero =>
    intro s v m h
    have hfalse : False := by
      change some (SOutcome.step s) = some (SOutcome.ret v m) at h
      cases h
    exact hfalse.elim
  | succ n ih =>
    intro s v m h
    cases n with
    | zero =>
      have hs : sStepFun s = some (.ret v m) := by simpa [sRunFun] using h
      have hSS : SStep s (.ret v m) := (SStep_iff_sStepFun s (.ret v m)).2 hs
      exact Iris.ProgramLogic.Language.NSteps.cons
        (step_atomic_singleton (PrimStepRel.ret hSS))
        (Iris.ProgramLogic.Language.NSteps.refl _)
    | succ k =>
      have hd : sRunFun (k + 2) s =
          (match sStepFun s with
           | some (.step s1) => sRunFun (k + 1) s1
           | _ => none) := rfl
      rw [hd] at h
      cases hs : sStepFun s with
      | none =>
        rw [hs] at h
        simp at h
      | some o =>
        cases o with
        | step s1 =>
          have hrec : sRunFun (k + 1) s1 = some (.ret v m) := by
            rw [hs] at h
            exact h
          have hSS : SStep s (.step s1) := (SStep_iff_sStepFun s (.step s1)).2 hs
          exact Iris.ProgramLogic.Language.NSteps.cons
            (step_atomic_singleton (PrimStepRel.step hSS))
            (ih s1 v m hrec)
        | ret _ _ =>
          rw [hs] at h
          simp at h
        | fault _ =>
          rw [hs] at h
          simp at h

private theorem sRunFun_fault_imp_nSteps (n : Nat) :
    ∀ (s : SState) (f : Fault),
      sRunFun n s = some (.fault f) →
      ∃ mf : Mem, Iris.ProgramLogic.Language.NSteps n
        ([Expr.runningExpr s], s.mem) [] ([Expr.faulted f], mf) := by
  induction n with
  | zero =>
    intro s f h
    have hfalse : False := by
      change some (SOutcome.step s) = some (SOutcome.fault f) at h
      cases h
    exact hfalse.elim
  | succ n ih =>
    intro s f h
    cases n with
    | zero =>
      have hs : sStepFun s = some (.fault f) := by simpa [sRunFun] using h
      have hSS : SStep s (.fault f) := (SStep_iff_sStepFun s (.fault f)).2 hs
      refine ⟨s.mem, ?_⟩
      exact Iris.ProgramLogic.Language.NSteps.cons
        (step_atomic_singleton (PrimStepRel.fault hSS))
        (Iris.ProgramLogic.Language.NSteps.refl _)
    | succ k =>
      have hd : sRunFun (k + 2) s =
          (match sStepFun s with
           | some (.step s1) => sRunFun (k + 1) s1
           | _ => none) := rfl
      rw [hd] at h
      cases hs : sStepFun s with
      | none =>
        rw [hs] at h
        simp at h
      | some o =>
        cases o with
        | step s1 =>
          have hrec : sRunFun (k + 1) s1 = some (.fault f) := by
            rw [hs] at h
            exact h
          obtain ⟨mf, hN⟩ := ih s1 f hrec
          have hSS : SStep s (.step s1) := (SStep_iff_sStepFun s (.step s1)).2 hs
          exact ⟨mf, Iris.ProgramLogic.Language.NSteps.cons
            (step_atomic_singleton (PrimStepRel.step hSS)) hN⟩
        | ret _ _ =>
          rw [hs] at h
          simp at h
        | fault _ =>
          rw [hs] at h
          simp at h

private theorem sRunN_imp_nSteps {s : SState} {n : Nat} {o : SOutcome}
    (h : SRunN s n o) :
    match o with
      | .step s' =>
          Iris.ProgramLogic.Language.NSteps n ([Expr.runningExpr s], s.mem) []
            ([Expr.runningExpr s'], s'.mem)
      | .ret v m' =>
          Iris.ProgramLogic.Language.NSteps n ([Expr.runningExpr s], s.mem) []
            ([Expr.done ⟨v, m'⟩], m')
      | .fault f =>
          ∃ m' : Mem, Iris.ProgramLogic.Language.NSteps n
            ([Expr.runningExpr s], s.mem) [] ([Expr.faulted f], m') := by
  cases o with
  | step s' =>
    exact sRunFun_step_imp_nSteps n s s' ((SRunN_iff_sRunFun s n (.step s')).1 h)
  | ret v m' =>
    exact sRunFun_ret_imp_nSteps n s v m' ((SRunN_iff_sRunFun s n (.ret v m')).1 h)
  | fault f =>
    exact sRunFun_fault_imp_nSteps n s f ((SRunN_iff_sRunFun s n (.fault f)).1 h)

private theorem sRunFun_succ_step (k : Nat) :
    ∀ (s q : SState), sRunFun k s = some (.step q) →
      sRunFun (k + 1) s = sStepFun q := by
  induction k with
  | zero =>
    intro s q h
    change some (SOutcome.step s) = some (SOutcome.step q) at h
    injection h with h
    injection h with hs
    subst hs
    rfl
  | succ k ih =>
    intro s q h
    cases k with
    | zero =>
      change sRunFun 1 s = some (.step q) at h
      have hd : sRunFun 2 s =
          (match sStepFun s with
           | some (.step s1) => sRunFun 1 s1
           | _ => none) := rfl
      rw [hd]
      change sStepFun s = some (.step q) at h
      rw [h]
      rfl
    | succ m =>
      change sRunFun (m + 2) s = some (.step q) at h
      have hd : sRunFun (m + 2) s =
          (match sStepFun s with
           | some (.step s1) => sRunFun (m + 1) s1
           | _ => none) := rfl
      rw [hd] at h
      cases hs : sStepFun s with
      | none =>
        rw [hs] at h
        simp at h
      | some o =>
        cases o with
        | step s1 =>
          have hrec : sRunFun (m + 1) s1 = some (.step q) := by
            rw [hs] at h
            exact h
          have hih := ih s1 q hrec
          have hd2 : sRunFun (m + 3) s =
              (match sStepFun s with
               | some (.step s1') => sRunFun (m + 2) s1'
               | _ => none) := rfl
          rw [hd2, hs]
          exact hih
        | ret _ _ =>
          rw [hs] at h
          simp at h
        | fault _ =>
          rw [hs] at h
          simp at h

private theorem sRunN_step_fault {s q : SState} {k : Nat} {f : Fault}
    (h : SRunN s k (.step q)) (hs : SStep q (.fault f)) :
    SRunN s (k + 1) (.fault f) := by
  have hrun := (SRunN_iff_sRunFun s k (.step q)).1 h
  have hnext := sRunFun_succ_step k s q hrun
  have hstep : sStepFun q = some (.fault f) := (SStep_iff_sStepFun q (.fault f)).1 hs
  exact (SRunN_iff_sRunFun s (k + 1) (.fault f)).2 (by rw [hnext, hstep])

private theorem nSteps_running_imp {s : SState} {n : Nat} {obs : List Empty}
    {es : List Expr} {m' : Mem}
    (h : Iris.ProgramLogic.Language.NSteps n ([Expr.runningExpr s], s.mem) obs (es, m')) :
    obs = [] ∧
      ((∃ s' : SState, SRunN s n (.step s') ∧ es = [Expr.runningExpr s'] ∧
          m' = s'.mem) ∨
       (∃ v : Val, ∃ mret : Mem, SRunN s n (.ret v mret) ∧
         es = [Expr.done ⟨v, mret⟩] ∧ m' = mret) ∨
       (∃ f : Fault, ∃ q : SState, ∃ k : Nat,
         n = k + 1 ∧ SRunN s k (.step q) ∧ SStep q (.fault f) ∧
         es = [Expr.faulted f] ∧ m' = q.mem)) := by
  induction n generalizing s obs es m' with
  | zero =>
    cases h
    exact ⟨rfl, Or.inl ⟨s, SRunN.zero s, rfl, rfl⟩⟩
  | succ n ih =>
    cases h with
    | cons H ht =>
      obtain ⟨e1, m1, hρ₂, hobs1, hP⟩ := step_singleton_shape H
      subst hρ₂
      obtain ⟨st, he0, hm0, -, -, d⟩ := pstep_cases hP
      have hs0 : st = s := (state_eq_of_runningExpr_eq_mem_eq he0 hm0).symm
      subst st
      rcases d with ⟨s1, hstep, he1, hm1⟩ | ⟨v, mret, hstep, he1, hm1⟩ |
        ⟨f, hstep, he1, hm1⟩
      · subst he1
        subst hm1
        obtain ⟨hobs2, hdisj⟩ := ih ht
        rcases hdisj with ⟨s'', hrun, hes, hm⟩ | ⟨v', mret', hrun, hes, hm⟩ |
          ⟨f', q, k, hnk, hrun, hstepf, hes, hm⟩
        · exact ⟨by simp [hobs1, hobs2],
            Or.inl ⟨s'', SRunN.step hstep hrun, hes, hm⟩⟩
        · exact ⟨by simp [hobs1, hobs2],
            Or.inr (Or.inl ⟨v', mret', SRunN.step hstep hrun, hes, hm⟩)⟩
        · have hrun' : SRunN s n (.step q) := by
            rw [hnk]
            exact SRunN.step hstep hrun
          exact ⟨by simp [hobs1, hobs2],
            Or.inr (Or.inr ⟨f', q, n, rfl, hrun', hstepf, hes, hm⟩)⟩
      · subst he1
        cases n with
        | zero =>
          cases ht
          exact ⟨by simp [hobs1],
            Or.inr (Or.inl ⟨v, mret, SRunN.ret hstep, rfl, hm1⟩)⟩
        | succ n' =>
          exact (not_nSteps_done_succ ht).elim
      · subst he1
        cases n with
        | zero =>
          cases ht
          exact ⟨by simp [hobs1],
            Or.inr (Or.inr ⟨f, s, 0, rfl, SRunN.zero s, hstep, rfl, hm1⟩)⟩
        | succ n' =>
          exact (not_nSteps_faulted_succ ht).elim

private theorem NSteps.trans {n m : Nat} {ρ₁ ρ₂ ρ₃ : List Expr × Mem}
    {obs₁ obs₂ : List Empty}
    (h1 : Iris.ProgramLogic.Language.NSteps n ρ₁ obs₁ ρ₂)
    (h2 : Iris.ProgramLogic.Language.NSteps m ρ₂ obs₂ ρ₃) :
    Iris.ProgramLogic.Language.NSteps (n + m) ρ₁ (obs₁ ++ obs₂) ρ₃ := by
  revert h2
  induction h1 with
  | refl ρ => intro h2; simpa using h2
  | cons H ht ih =>
    intro h2
    simp only [Nat.succ_add, List.append_assoc]
    exact Iris.ProgramLogic.Language.NSteps.cons H (ih h2)

theorem nSteps_iff_sRunN (s : SState) (n : Nat) (o : SOutcome) :
    SRunN s n o ↔
      match o with
      | .step s' =>
          Iris.ProgramLogic.Language.NSteps n ([Expr.runningExpr s], s.mem) []
            ([Expr.runningExpr s'], s'.mem)
      | .ret v m' =>
          Iris.ProgramLogic.Language.NSteps n ([Expr.runningExpr s], s.mem) []
            ([Expr.done ⟨v, m'⟩], m')
      | .fault f =>
          ∃ m' : Mem, Iris.ProgramLogic.Language.NSteps n
            ([Expr.runningExpr s], s.mem) [] ([Expr.faulted f], m') := by
  cases o with
  | step s' =>
    constructor
    · intro h
      exact sRunN_imp_nSteps h
    · intro hN
      obtain ⟨-, hdisj⟩ := nSteps_running_imp hN
      rcases hdisj with ⟨s'', hrun, hes, hm⟩ | ⟨v, mret, hrun, hes, hm⟩ |
        ⟨f, q, k, hnk, hrun, hs, hes, hm⟩
      · injection hes with h
        have hs_eq : s' = s'' := state_eq_of_runningExpr_eq_mem_eq h hm
        subst hs_eq
        exact hrun
      · have hfalse : False := by simp [Expr.runningExpr] at hes
        exact hfalse.elim
      · have hfalse : False := by simp [Expr.runningExpr] at hes
        exact hfalse.elim
  | ret v m' =>
    constructor
    · intro h
      exact sRunN_imp_nSteps h
    · intro hN
      obtain ⟨-, hdisj⟩ := nSteps_running_imp hN
      rcases hdisj with ⟨s'', hrun, hes, hm⟩ | ⟨v', mret, hrun, hes, hm⟩ |
        ⟨f, q, k, hnk, hrun, hs, hes, hm⟩
      · have hfalse : False := by simp [Expr.runningExpr] at hes
        exact hfalse.elim
      · injection hes with h
        injection h with hsrc
        injection hsrc with hv hm'
        simpa [hv, hm'] using hrun
      · have hfalse : False := by simp [Expr.runningExpr] at hes
        exact hfalse.elim
  | fault f =>
    constructor
    · intro hrun
      obtain ⟨mf, hN⟩ := sRunN_imp_nSteps hrun
      exact ⟨mf, hN⟩
    · rintro ⟨mf, hN⟩
      obtain ⟨-, hdisj⟩ := nSteps_running_imp hN
      rcases hdisj with ⟨s'', hrun, hes, hm⟩ | ⟨v, mret, hrun, hes, hm⟩ |
        ⟨f', q, k, hnk, hrun, hstep, hes, hm⟩
      · have hfalse : False := by simp [Expr.runningExpr] at hes
        exact hfalse.elim
      · have hfalse : False := by simp [Expr.runningExpr] at hes
        exact hfalse.elim
      · injection hes with h
        injection h with hf
        have hrunF : SRunN s (k + 1) (.fault f') := sRunN_step_fault hrun hstep
        rw [hnk]
        simpa [hf] using hrunF

theorem nSteps_iff_exists_sRunN (s : SState) (n : Nat) (obs : List Empty)
    (es : List Expr) (m' : Mem) :
    Iris.ProgramLogic.Language.NSteps n ([Expr.runningExpr s], s.mem) obs (es, m') ↔
      obs = [] ∧
        ((∃ s' : SState, SRunN s n (.step s') ∧ es = [Expr.runningExpr s'] ∧
            m' = s'.mem) ∨
         (∃ v : Val, ∃ mret : Mem, SRunN s n (.ret v mret) ∧
           es = [Expr.done ⟨v, mret⟩] ∧ m' = mret) ∨
         (∃ f : Fault, ∃ q : SState, ∃ k : Nat,
           n = k + 1 ∧ SRunN s k (.step q) ∧ SStep q (.fault f) ∧
           es = [Expr.faulted f] ∧ m' = q.mem)) := by
  constructor
  · intro hN
    exact nSteps_running_imp hN
  · rintro ⟨hobs, hdisj⟩
    subst hobs
    rcases hdisj with ⟨s', hrun, hes, hm⟩ | ⟨v, mret, hrun, hes, hm⟩ |
      ⟨f, q, k, hnk, hrun, hstep, hes, hm⟩
    · subst hes
      simpa [hm] using sRunN_imp_nSteps hrun
    · subst hes
      simpa [hm] using sRunN_imp_nSteps hrun
    · subst hes
      have hNrun : Iris.ProgramLogic.Language.NSteps k
          ([Expr.runningExpr s], s.mem) [] ([Expr.runningExpr q], q.mem) :=
        sRunN_imp_nSteps hrun
      have hstepN : Iris.ProgramLogic.Language.NSteps 1
          ([Expr.runningExpr q], q.mem) [] ([Expr.faulted f], q.mem) := by
        exact Iris.ProgramLogic.Language.NSteps.cons
          (step_atomic_singleton (PrimStepRel.fault hstep))
          (Iris.ProgramLogic.Language.NSteps.refl _)
      have htrans := NSteps.trans hNrun hstepN
      rw [hnk]
      simpa [hm] using htrans

private theorem erasedStepStar_of_nSteps {n : Nat} {ρ₁ ρ₂ : List Expr × Mem}
    {obs : List Empty}
    (h : Iris.ProgramLogic.Language.NSteps n ρ₁ obs ρ₂) :
    Relation.ReflTransGen Iris.ProgramLogic.Language.ErasedStep ρ₁ ρ₂ := by
  induction h with
  | refl ρ => exact Relation.ReflTransGen.refl
  | cons H ht ih =>
    exact Relation.ReflTransGen.head ⟨_, H⟩ ih

theorem haltsTo_iff_erasedStepStar (s : SState) (o : SOutcome) :
    SHaltsTo s o ↔
      match o with
      | .ret v m' =>
          Relation.ReflTransGen Iris.ProgramLogic.Language.ErasedStep
            ([Expr.runningExpr s], s.mem) ([Expr.done ⟨v, m'⟩], m')
      | .fault f =>
          ∃ m' : Mem, Relation.ReflTransGen Iris.ProgramLogic.Language.ErasedStep
            ([Expr.runningExpr s], s.mem) ([Expr.faulted f], m')
      | .step _ => False := by
  cases o with
  | step s' =>
    constructor
    · intro h
      cases h
    · intro h
      exact h.elim
  | ret v m' =>
    constructor
    · intro h
      cases h with
      | ret hrun =>
        exact erasedStepStar_of_nSteps (sRunN_imp_nSteps hrun)
    · intro hstar
      obtain ⟨n, obs, hN⟩ := (Iris.ProgramLogic.Language.erasedStep_nSteps _ _).1 hstar
      obtain ⟨-, hdisj⟩ := nSteps_running_imp hN
      rcases hdisj with ⟨s'', hrun, hes, hm⟩ | ⟨v', mret, hrun, hes, hm⟩ |
        ⟨f, q, k, hnk, hrun, hstep, hes, hm⟩
      · have hfalse : False := by simp [Expr.runningExpr] at hes
        exact hfalse.elim
      · injection hes with h
        injection h with hsrc
        injection hsrc with hv hm'
        simpa [hv, hm'] using SHaltsTo.ret hrun
      · have hfalse : False := by simp [Expr.runningExpr] at hes
        exact hfalse.elim
  | fault f =>
    constructor
    · intro h
      cases h with
      | fault hrun =>
        obtain ⟨mf, hN⟩ := sRunN_imp_nSteps hrun
        exact ⟨mf, erasedStepStar_of_nSteps hN⟩
    · rintro ⟨mf, hstar⟩
      obtain ⟨n, obs, hN⟩ := (Iris.ProgramLogic.Language.erasedStep_nSteps _ _).1 hstar
      obtain ⟨-, hdisj⟩ := nSteps_running_imp hN
      rcases hdisj with ⟨s'', hrun, hes, hm⟩ | ⟨v, mret, hrun, hes, hm⟩ |
        ⟨f', q, k, hnk, hrun, hstep, hes, hm⟩
      · have hfalse : False := by simp [Expr.runningExpr] at hes
        exact hfalse.elim
      · have hfalse : False := by simp [Expr.runningExpr] at hes
        exact hfalse.elim
      · injection hes with h
        injection h with hf
        simpa [hf] using SHaltsTo.fault (sRunN_step_fault hrun hstep)

private theorem erasedStepStar_singleton_inv_aux {e : Expr} {m : Mem}
    {ρ : List Expr × Mem}
    (h : Relation.ReflTransGen Iris.ProgramLogic.Language.ErasedStep ([e], m) ρ) :
    ∃ e' m', ρ = ([e'], m') := by
  induction h with
  | refl => exact ⟨e, m, rfl⟩
  | tail hprev hstep ih =>
    obtain ⟨e1, m1, hmid⟩ := ih
    subst hmid
    obtain ⟨obs, hstep'⟩ := hstep
    obtain ⟨e2, m2, hρ, -, -⟩ := step_singleton_shape hstep'
    exact ⟨e2, m2, hρ⟩

theorem erasedStepStar_singleton_inv (e : Expr) (m : Mem) (es : List Expr) (m' : Mem)
    (h : Relation.ReflTransGen Iris.ProgramLogic.Language.ErasedStep
      ([e], m) (es, m')) : ∃ e', es = [e'] := by
  obtain ⟨e', m'', hρ⟩ := erasedStepStar_singleton_inv_aux h
  exact ⟨e', congrArg Prod.fst hρ⟩

def ConfigOK : List Expr × Mem → Prop
  | ([Expr.done r], m) => m = r.mem
  | ([Expr.running _ _ _ _ _], _) => True
  | ([Expr.faulted _], _) => True
  | _ => False

private theorem configOK_step {ρ ρ' : List Expr × Mem}
    (hok : ConfigOK ρ) (hstep : Iris.ProgramLogic.Language.ErasedStep ρ ρ') :
    ConfigOK ρ' := by
  rcases ρ with ⟨es, m⟩
  cases es with
  | nil =>
    have hfalse : False := by simpa [ConfigOK] using hok
    exact hfalse.elim
  | cons e rest =>
    cases rest with
    | cons e2 rest2 =>
      have hfalse : False := by simpa [ConfigOK] using hok
      exact hfalse.elim
    | nil =>
      obtain ⟨obs, hste⟩ := hstep
      obtain ⟨e', m', hρ', -, hP⟩ := step_singleton_shape hste
      cases e with
      | running env prog retTy stmt k =>
        obtain ⟨s, he, hm, -, -, d⟩ := pstep_cases hP
        rcases d with ⟨s', hstepS, he', hm'⟩ | ⟨v, mret, hstepS, he', hm'⟩ |
          ⟨f, hstepS, he', hm'⟩
        · rw [hρ', he']
          simp [ConfigOK, Expr.runningExpr]
        · rw [hρ', he', hm']
          rfl
        · rw [hρ', he']
          simp [ConfigOK, Expr.runningExpr]
      | done r =>
        obtain ⟨s, he, -⟩ := pstep_cases hP
        have hfalse : False := by simp [Expr.runningExpr] at he
        exact hfalse.elim
      | faulted f =>
        obtain ⟨s, he, -⟩ := pstep_cases hP
        have hfalse : False := by simp [Expr.runningExpr] at he
        exact hfalse.elim

private theorem reachable_configOK_aux {s : SState} {ρ : List Expr × Mem}
    (h : Relation.ReflTransGen Iris.ProgramLogic.Language.ErasedStep
      ([Expr.runningExpr s], s.mem) ρ) : ConfigOK ρ := by
  induction h with
  | refl => simp [ConfigOK, Expr.runningExpr]
  | tail hprev hstep ih => exact configOK_step ih hstep

theorem reachable_configOK (s : SState) (es : List Expr) (m' : Mem)
    (h : Relation.ReflTransGen Iris.ProgramLogic.Language.ErasedStep
      ([Expr.runningExpr s], s.mem) (es, m')) : ConfigOK (es, m') := by
  exact reachable_configOK_aux h

theorem reachable_singleton (s : SState) (es : List Expr) (m' : Mem)
    (h : Relation.ReflTransGen Iris.ProgramLogic.Language.ErasedStep
      ([Expr.runningExpr s], s.mem) (es, m')) : ∃ e', es = [e'] := by
  exact erasedStepStar_singleton_inv (Expr.runningExpr s) s.mem es m' h

theorem reachable_done_mem (s : SState) (r : SourceResult) (m' : Mem)
    (h : Relation.ReflTransGen Iris.ProgramLogic.Language.ErasedStep
      ([Expr.runningExpr s], s.mem) ([Expr.done r], m')) : m' = r.mem := by
  simpa [ConfigOK] using reachable_configOK s [Expr.done r] m' h

private theorem not_sRunN_terminal_and_nSteps_succ {s : SState} {n : Nat}
    {o : SOutcome} (hterm : o.isTerminal) (hrun : SRunN s n o)
    {ρ : List Expr × Mem}
    (hN : Iris.ProgramLogic.Language.NSteps (n + 1)
      ([Expr.runningExpr s], s.mem) [] ρ) : False := by
  rcases ρ with ⟨es, m'⟩
  obtain ⟨-, hdisj⟩ := nSteps_running_imp hN
  have hrun2 : ∃ o2 : SOutcome, SRunN s (n + 1) o2 := by
    rcases hdisj with ⟨s', h, -⟩ | ⟨v, m, h, -⟩ | ⟨f, q, k, hnk, h, hs, -⟩
    · exact ⟨.step s', h⟩
    · exact ⟨.ret v m, h⟩
    · refine ⟨.fault f, ?_⟩
      have hF := sRunN_step_fault h hs
      rw [← hnk] at hF
      exact hF
  obtain ⟨o2, hrun2⟩ := hrun2
  have h1 : sRunFun n s = some o := (SRunN_iff_sRunFun s n o).1 hrun
  have hnone : sRunFun (n + 1) s = none := sRunFun_terminal_succ h1 hterm
  have h2 : sRunFun (n + 1) s = some o2 := (SRunN_iff_sRunFun s (n + 1) o2).1 hrun2
  rw [h2] at hnone
  cases hnone

theorem sDiverges_iff_nSteps_infinite (s : SState) :
    SDiverges s ↔ ∀ n : Nat, ∃ e' : Expr, ∃ m' : Mem,
      Iris.ProgramLogic.Language.NSteps n ([Expr.runningExpr s], s.mem) [] ([e'], m') := by
  constructor
  · intro hd n
    cases n with
    | zero =>
      exact ⟨Expr.runningExpr s, s.mem, Iris.ProgramLogic.Language.NSteps.refl _⟩
    | succ k =>
      obtain ⟨s', hrun⟩ := hd k
      exact ⟨Expr.runningExpr s', s'.mem, sRunN_imp_nSteps hrun⟩
  · intro hH n
    obtain ⟨e', m', hN⟩ := hH (n + 1)
    obtain ⟨-, hdisj⟩ := nSteps_running_imp hN
    rcases hdisj with ⟨s', hrun, hes, hm⟩ | ⟨v, mret, hrun, hes, hm⟩ |
      ⟨f, q, k, hnk, hrun, hstep, hes, hm⟩
    · exact ⟨s', hrun⟩
    · exfalso
      obtain ⟨e2, m2, hN2⟩ := hH (n + 2)
      exact not_sRunN_terminal_and_nSteps_succ (s := s) (n := n + 1)
        (o := .ret v mret) trivial hrun (ρ := ([e2], m2)) (by simpa using hN2)
    · exfalso
      have hrunF : SRunN s (n + 1) (.fault f) := by
        rw [hnk]
        exact sRunN_step_fault hrun hstep
      obtain ⟨e2, m2, hN2⟩ := hH (n + 2)
      exact not_sRunN_terminal_and_nSteps_succ (s := s) (n := n + 1)
        (o := .fault f) trivial hrunF (ρ := ([e2], m2)) (by simpa using hN2)

theorem sDiverges_iff_running_forever (s : SState) :
    SDiverges s ↔ ∀ n : Nat, ∃ env prog retTy stmt k m',
      Iris.ProgramLogic.Language.NSteps (n + 1) ([Expr.runningExpr s], s.mem) []
        ([Expr.running env prog retTy stmt k], m') := by
  constructor
  · intro hd n
    obtain ⟨s', hrun⟩ := hd n
    have hN := sRunN_imp_nSteps hrun
    exact ⟨s'.env, s'.prog, s'.retTy, s'.stmt, s'.k, s'.mem,
      by simpa [Expr.runningExpr] using hN⟩
  · intro hF n
    obtain ⟨env, prog, retTy, stmt, k, m', hN⟩ := hF n
    obtain ⟨-, hdisj⟩ := nSteps_running_imp hN
    rcases hdisj with ⟨s', hrun, hes, hm⟩ | ⟨v, mret, hrun, hes, hm⟩ |
      ⟨f, q, k', hnk, hrun, hstep, hes, hm⟩
    · exact ⟨s', hrun⟩
    · exfalso
      have hfalse : False := by simp [Expr.runningExpr] at hes
      exact hfalse.elim
    · exfalso
      have hfalse : False := by simp [Expr.runningExpr] at hes
      exact hfalse.elim

private theorem erasedStep_singleton_functional {e : Expr} {m : Mem}
    {ρ₁ ρ₂ : List Expr × Mem}
    (h1 : Iris.ProgramLogic.Language.ErasedStep ([e], m) ρ₁)
    (h2 : Iris.ProgramLogic.Language.ErasedStep ([e], m) ρ₂) :
    ρ₁ = ρ₂ := by
  obtain ⟨obs1, hs1⟩ := h1
  obtain ⟨obs2, hs2⟩ := h2
  obtain ⟨e1, m1, hρ1, -, hP1⟩ := step_singleton_shape hs1
  obtain ⟨e2, m2, hρ2, -, hP2⟩ := step_singleton_shape hs2
  obtain ⟨he, hm⟩ := pstep_det hP1 hP2
  rw [hρ1, hρ2, he, hm]

private theorem nSteps_bound_of_acc (x : List Expr × Mem)
    (hx : ∃ e m, x = ([e], m))
    (hacc : Acc (flip Iris.ProgramLogic.Language.ErasedStep) x) :
    ∃ N : Nat, ∀ {n : Nat} {obs : List Empty} {ρ : List Expr × Mem},
      Iris.ProgramLogic.Language.NSteps n x obs ρ → n ≤ N := by
  revert hx
  induction hacc with
  | intro x hstep ih =>
    intro hx
    obtain ⟨e, m, rfl⟩ := hx
    classical
    by_cases hsome : ∃ ρ, Iris.ProgramLogic.Language.ErasedStep ([e], m) ρ
    · obtain ⟨y, hystep⟩ := hsome
      obtain ⟨obsy, hystep'⟩ := hystep
      have hystep : Iris.ProgramLogic.Language.ErasedStep ([e], m) y :=
        ⟨obsy, hystep'⟩
      obtain ⟨e', m', hy, -, -⟩ := step_singleton_shape hystep'
      obtain ⟨Ny, hNy⟩ := ih y hystep ⟨e', m', hy⟩
      refine ⟨Ny + 1, ?_⟩
      intro n obs ρ hN
      cases n with
      | zero => exact Nat.zero_le _
      | succ k =>
        cases hN with
        | cons H ht =>
          obtain ⟨e1', m1', hρ2, -, -⟩ := step_singleton_shape H
          subst hρ2
          have hEr : Iris.ProgramLogic.Language.ErasedStep ([e], m) ([e1'], m1') :=
            ⟨_, H⟩
          have hyEq : ([e1'], m1') = y :=
            erasedStep_singleton_functional hEr hystep
          rw [hyEq] at ht
          exact Nat.succ_le_succ (hNy ht)
    · refine ⟨0, ?_⟩
      intro n obs ρ hN
      cases n with
      | zero => exact Nat.zero_le 0
      | succ k =>
        cases hN with
        | cons H ht =>
          exact (hsome ⟨_, ⟨_, H⟩⟩).elim

theorem nSteps_length_bounded_of_sn (e : Expr) (m : Mem)
    (hSN : Relation.StronglyNormalizing Iris.ProgramLogic.Language.ErasedStep ([e], m)) :
    ∃ N : Nat, ∀ n : Nat, ∀ obs : List Empty, ∀ es : List Expr, ∀ m' : Mem,
      Iris.ProgramLogic.Language.NSteps n ([e], m) obs (es, m') → n ≤ N := by
  obtain ⟨N, hN⟩ := nSteps_bound_of_acc ([e], m) ⟨e, m, rfl⟩ hSN
  refine ⟨N, ?_⟩
  intro n obs es m' hsteps
  exact hN hsteps

theorem not_sDiverges_of_sn (s : SState)
    (hSN : Relation.StronglyNormalizing Iris.ProgramLogic.Language.ErasedStep
      ([Expr.runningExpr s], s.mem)) : ¬ SDiverges s := by
  intro hd
  obtain ⟨N, hN⟩ := nSteps_bound_of_acc ([Expr.runningExpr s], s.mem)
    ⟨Expr.runningExpr s, s.mem, rfl⟩ hSN
  obtain ⟨e', m', hsteps⟩ := (sDiverges_iff_nSteps_infinite s).1 hd (N + 1)
  have hle : N + 1 ≤ N := hN hsteps
  omega

def stuckRetFunc : SFunc :=
  { name := "stuckRet", ret := .u64, params := [], body := .ret none }

def stuckRetProg : Program := { funcs := [stuckRetFunc] }

theorem stuckRet_no_ssStep (m : Mem) :
    ∀ o : SOutcome, ¬ SStep (initState stuckRetFunc stuckRetProg [] m) o := by
  intro o h
  have hsome : sStepFun (initState stuckRetFunc stuckRetProg [] m) = some o :=
    (SStep_iff_sStepFun _ o).1 h
  have hne : (STy.u64 = STy.void) = False := by decide
  simp [sStepFun, initState, stuckRetFunc, stuckRetProg, hne] at hsome

theorem stuckRet_stuck (m : Mem) :
    Iris.ProgramLogic.PrimStep.Stuck
      (Expr.runningExpr (initState stuckRetFunc stuckRetProg [] m), m) := by
  exact (running_stuck_iff_no_ssStep (Sealean.C.Source.bindParams [] []) stuckRetProg
    .u64 (.ret none) .stop m).2 (by
      intro o hstep
      exact stuckRet_no_ssStep m o hstep)

private theorem sRunFun_eq_none_of_sStepFun_none {s : SState} (hs : sStepFun s = none) :
    ∀ n : Nat, n ≠ 0 → sRunFun n s = none := by
  intro n
  cases n with
  | zero =>
    intro h
    exact absurd rfl h
  | succ m =>
    intro _
    cases m with
    | zero => simpa [sRunFun] using hs
    | succ k =>
      have hd : sRunFun (Nat.succ (Nat.succ k)) s =
          (match sStepFun s with
           | some (.step s1) => sRunFun (Nat.succ k) s1
           | _ => none) := rfl
      rw [hd, hs]

private theorem sRunN_of_no_step {s : SState} (hno : ∀ o, ¬ SStep s o)
    {n : Nat} {o : SOutcome} (h : SRunN s n o) :
    n = 0 ∧ o = .step s := by
  have hs : sStepFun s = none :=
    (sStepFun_none_iff s).2 (by
      rintro ⟨o, hstep⟩
      exact hno o hstep)
  cases n with
  | zero =>
    have hr : sRunFun 0 s = some o := (SRunN_iff_sRunFun s 0 o).1 h
    change some (SOutcome.step s) = some o at hr
    injection hr with ho
    exact ⟨rfl, ho.symm⟩
  | succ m =>
    have hr : sRunFun (m + 1) s = some o := (SRunN_iff_sRunFun s (m + 1) o).1 h
    have hnone : sRunFun (m + 1) s = none :=
      sRunFun_eq_none_of_sStepFun_none hs (m + 1) (Nat.succ_ne_zero m)
    rw [hr] at hnone
    cases hnone

theorem stuckRet_not_halts (m : Mem) (o : SOutcome) :
    ¬ SHaltsTo (initState stuckRetFunc stuckRetProg [] m) o := by
  intro hH
  cases hH with
  | ret hrun =>
    obtain ⟨-, ho⟩ := sRunN_of_no_step (stuckRet_no_ssStep m) hrun
    cases ho
  | fault hrun =>
    obtain ⟨-, ho⟩ := sRunN_of_no_step (stuckRet_no_ssStep m) hrun
    cases ho

theorem unresolved_faulted_reach :
    Iris.ProgramLogic.Language.NSteps 4
      ([Expr.runningExpr (initState unresolvedFunc unresolvedProg [] Mem.empty)], Mem.empty)
      [] ([Expr.faulted .unboundVariable], Mem.empty) := by
  let s0 := initState unresolvedFunc unresolvedProg [] Mem.empty
  let s1 : SState := ⟨Sealean.C.Source.bindParams [] [], Mem.empty, unresolvedProg, .u64,
    .decl "x" .u64 (.num 0 .int),
    .seq (.seq (.call "helper" [] (some ("x", .u64)))
      (.ret (some (.var "x" .u64)))) SCont.stop⟩
  let s2 : SState := ⟨Env.update (Sealean.C.Source.bindParams [] []) "x" (.int 0), Mem.empty,
    unresolvedProg, .u64,
    .seq (.call "helper" [] (some ("x", .u64)))
      (.ret (some (.var "x" .u64))), SCont.stop⟩
  let s3 : SState := ⟨Env.update (Sealean.C.Source.bindParams [] []) "x" (.int 0), Mem.empty,
    unresolvedProg, .u64, .call "helper" [] (some ("x", .u64)),
    .seq (.ret (some (.var "x" .u64))) SCont.stop⟩
  have h1 : SStep s0 (.step s1) := by
    dsimp [s0, s1, initState, unresolvedFunc, unresolvedProg]
    exact SStep.seqStep
  have h2 : SStep s1 (.step s2) := by
    dsimp [s1, s2]
    exact SStep.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq
  have h3 : SStep s2 (.step s3) := by
    dsimp [s2, s3]
    exact SStep.seqStep
  have h4 : SStep s3 (.fault .unboundVariable) := by
    dsimp [s3]
    exact SStep.callUnresolved (by rfl)
  have hn1 : Iris.ProgramLogic.Language.NSteps 1
      ([Expr.runningExpr s0], s0.mem) [] ([Expr.runningExpr s1], s1.mem) :=
    Iris.ProgramLogic.Language.NSteps.cons
      (step_atomic_singleton (PrimStepRel.step h1))
      (Iris.ProgramLogic.Language.NSteps.refl _)
  have hn2 : Iris.ProgramLogic.Language.NSteps 1
      ([Expr.runningExpr s1], s1.mem) [] ([Expr.runningExpr s2], s2.mem) :=
    Iris.ProgramLogic.Language.NSteps.cons
      (step_atomic_singleton (PrimStepRel.step h2))
      (Iris.ProgramLogic.Language.NSteps.refl _)
  have hn3 : Iris.ProgramLogic.Language.NSteps 1
      ([Expr.runningExpr s2], s2.mem) [] ([Expr.runningExpr s3], s3.mem) :=
    Iris.ProgramLogic.Language.NSteps.cons
      (step_atomic_singleton (PrimStepRel.step h3))
      (Iris.ProgramLogic.Language.NSteps.refl _)
  have hn4 : Iris.ProgramLogic.Language.NSteps 1
      ([Expr.runningExpr s3], s3.mem) []
      ([Expr.faulted .unboundVariable], s3.mem) :=
    Iris.ProgramLogic.Language.NSteps.cons
      (step_atomic_singleton (PrimStepRel.fault h4))
      (Iris.ProgramLogic.Language.NSteps.refl _)
  have h12 := NSteps.trans hn1 hn2
  have h123 := NSteps.trans h12 hn3
  have h1234 := NSteps.trans h123 hn4
  simpa [s0, s1, s2, s3, initState] using h1234

theorem unresolved_faulted_star :
    Relation.ReflTransGen Iris.ProgramLogic.Language.ErasedStep
      ([Expr.runningExpr (initState unresolvedFunc unresolvedProg [] Mem.empty)], Mem.empty)
      ([Expr.faulted .unboundVariable], Mem.empty) := by
  exact erasedStepStar_of_nSteps unresolved_faulted_reach

def spinLoopState : SState :=
  ⟨Sealean.C.Source.bindParams [] [], Mem.empty, spinProg, .u64, .skip,
    .loop (.num 1 .int) .skip .stop⟩

theorem spin_first_step :
    Iris.ProgramLogic.Language.ErasedStep
      ([Expr.runningExpr (initState spinFunc spinProg [] Mem.empty)], Mem.empty)
      ([Expr.runningExpr spinLoopState], Mem.empty) := by
  have hstep : SStep (initState spinFunc spinProg [] Mem.empty) (.step spinLoopState) := by
    dsimp [initState, spinFunc, spinLoopState]
    exact SStep.loopEnter (SResume.loopTrue rfl)
  refine ⟨[], ?_⟩
  exact step_atomic_singleton (PrimStepRel.step hstep)

theorem spin_loop_step :
    Iris.ProgramLogic.Language.ErasedStep
      ([Expr.runningExpr spinLoopState], Mem.empty)
      ([Expr.runningExpr spinLoopState], Mem.empty) := by
  have hstep : SStep spinLoopState (.step spinLoopState) := by
    exact SStep.skipStep (SResume.loopTrue rfl)
  refine ⟨[], ?_⟩
  exact step_atomic_singleton (PrimStepRel.step hstep)

theorem spin_infinite_chain :
    ∃ f : Nat → List Expr × Mem,
      f 0 = ([Expr.runningExpr (initState spinFunc spinProg [] Mem.empty)], Mem.empty) ∧
      ∀ n : Nat, Iris.ProgramLogic.Language.ErasedStep (f n) (f (n + 1)) := by
  let initial : List Expr × Mem :=
    ([Expr.runningExpr (initState spinFunc spinProg [] Mem.empty)], Mem.empty)
  let loopCfg : List Expr × Mem := ([Expr.runningExpr spinLoopState], Mem.empty)
  let f : Nat → List Expr × Mem := fun n =>
    match n with
    | 0 => initial
    | _ + 1 => loopCfg
  refine ⟨f, rfl, ?_⟩
  intro n
  cases n with
  | zero => exact spin_first_step
  | succ k => simpa [f, loopCfg] using spin_loop_step

private theorem no_infinite_chain_of_acc {α : Type _} {r : α → α → Prop} {x : α}
    (hacc : Acc (flip r) x) :
    ∀ (f : Nat → α), f 0 = x →
      (∀ n, r (f n) (f (n + 1))) → False := by
  induction hacc with
  | intro x hstep ih =>
    intro f h0 hchain
    have hstep0 : flip r (f 1) x := by
      rw [← h0]
      exact hchain 0
    exact ih (f 1) hstep0 (fun n => f (n + 1)) rfl (fun n => hchain (n + 1))

theorem spin_not_stronglyNormalizing :
    ¬ Relation.StronglyNormalizing Iris.ProgramLogic.Language.ErasedStep
      ([Expr.runningExpr (initState spinFunc spinProg [] Mem.empty)], Mem.empty) := by
  intro hacc
  obtain ⟨f, hf0, hstep⟩ := spin_infinite_chain
  exact no_infinite_chain_of_acc hacc f hf0 (fun n => hstep n)

end Compare.Iris
