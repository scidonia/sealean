import Compare.CTT.Rules
import Compare.CTT.Proc
import Compare.CTT.PER
import Compare.Shared.Statements
import Compare.Shared.LowLevel
import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun
import Sealean.Contracts.Footprint
import Sealean.Contracts.Assertion
import Sealean.External.Compose

namespace Compare.CTT
open Compare Sealean.C.Source Sealean.Contracts Sealean.External
open Sealean (Env Mem Fault)

private theorem loop_run_append {s s' : SState} {n : Nat}
    (h : SRunN s n (.step s')) {n' : Nat} {o : SOutcome}
    (h' : SRunN s' n' o) : SRunN s (n + n') o := by
  have general : ∀ (s : SState) (n : Nat) (o' : SOutcome),
      SRunN s n o' → ∀ (s' : SState) (n' : Nat) (o : SOutcome),
      o' = .step s' → SRunN s' n' o → SRunN s (n + n') o := by
    intro s n o' hrun
    induction hrun with
    | zero s =>
        intro s' n' o heq h'
        cases heq
        simpa using h'
    | ret hstep =>
        intro s' n' o heq h'
        cases heq
    | fault hstep =>
        intro s' n' o heq h'
        cases heq
    | step hstep ht ih =>
        intro s' n' o heq h'
        subst heq
        have hrec := ih s' n' o rfl h'
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using SRunN.step hstep hrec
  exact general s n (.step s') h s' n' o rfl h'

private theorem SHaltsTo_of_step_back {s s' : SState} {o : SOutcome}
    (hstep : SStep s (.step s')) (h : SHaltsTo s' o) : SHaltsTo s o := by
  cases h with
  | ret hrun => exact SHaltsTo.ret (SRunN.step hstep hrun)
  | fault hrun => exact SHaltsTo.fault (SRunN.step hstep hrun)

private theorem SHaltsTo_append_run {s s' : SState} {n : Nat} {o : SOutcome}
    (hrun : SRunN s n (.step s')) (h : SHaltsTo s' o) : SHaltsTo s o := by
  cases h with
  | ret h' => exact SHaltsTo.ret (loop_run_append hrun h')
  | fault h' => exact SHaltsTo.fault (loop_run_append hrun h')

private theorem retNone_halts (env : Env) (m : Mem) :
    SHaltsTo ⟨env, m, { funcs := [] }, STy.void, .ret none, .stop⟩ (.ret .undef m) :=
  SHaltsTo.ret (SRunN.ret (SStep.retNone rfl (SResumeRet.stop .undef)))

private theorem normalize32_nonneg (x : Int) : 0 ≤ Sealean.Val.normalize 32 x :=
  Int.emod_nonneg x (by decide)

private theorem normalize32_lt (x : Int) :
    Sealean.Val.normalize 32 x < (2 : Int) ^ 32 :=
  Int.emod_lt_of_pos x (by decide)

private theorem normalize32_eq_of_range {x : Int} (h0 : 0 ≤ x)
    (hlt : x < (2 : Int) ^ 32) : Sealean.Val.normalize 32 x = x :=
  Int.emod_eq_of_lt h0 hlt

private def countdownWord (x : Int) : Nat := (Sealean.Val.normalize 32 x).toNat

private theorem countdownWord_lt (x : Int) : countdownWord x < 2 ^ 32 := by
  have h0 := normalize32_nonneg x
  have hlt := normalize32_lt x
  have hcast : ((Sealean.Val.normalize 32 x).toNat : Int) = Sealean.Val.normalize 32 x :=
    Int.toNat_of_nonneg h0
  have hpow : ((2 ^ 32 : Nat) : Int) = (2 : Int) ^ 32 := rfl
  have hNat : ((countdownWord x : Nat) : Int) < ((2 ^ 32 : Nat) : Int) := by
    unfold countdownWord
    rw [hcast, hpow]
    exact hlt
  exact_mod_cast hNat

private theorem countdownWord_eq_zero_iff (x : Int) :
    countdownWord x = 0 ↔ Sealean.Val.normalize 32 x = 0 := by
  constructor
  · intro h
    have hnn := normalize32_nonneg x
    have hcast : ((Sealean.Val.normalize 32 x).toNat : Int) = Sealean.Val.normalize 32 x :=
      Int.toNat_of_nonneg hnn
    have hh : (Sealean.Val.normalize 32 x).toNat = 0 := h
    rw [← hcast, hh]
    rfl
  · intro h
    rw [countdownWord, h]
    rfl

private theorem decide_countdownWord_ne_zero (x : Int) :
    decide (Sealean.Val.normalize 32 x ≠ 0) = decide (countdownWord x ≠ 0) := by
  by_cases h : Sealean.Val.normalize 32 x = 0
  · have hw : countdownWord x = 0 := (countdownWord_eq_zero_iff x).mpr h
    simp [h, hw]
  · have hw : countdownWord x ≠ 0 := by
      intro hh
      exact h ((countdownWord_eq_zero_iff x).mp hh)
    simp [h, hw]

private theorem castVal_u32_u32_norm (x : Int) :
    castVal STy.u32 STy.u32 (.int x) = .ok (.int (Sealean.Val.normalize 32 x)) := by
  simp [castVal, STy.target, Sealean.Val.cast, Sealean.Ty.interpret,
    Sealean.Ty.isSigned, Sealean.Ty.isInteger, Sealean.Val.normalize]

private theorem castVal_u32_u32_range {x : Int} (h0 : 0 ≤ x)
    (hlt : x < (2 : Int) ^ 32) :
    castVal STy.u32 STy.u32 (.int x) = .ok (.int x) := by
  rw [castVal_u32_u32_norm x, normalize32_eq_of_range h0 hlt]

private theorem castVal_int_u32_one :
    castVal STy.int STy.u32 (.int 1) = .ok (.int 1) := by
  simp [castVal, STy.target, Sealean.Val.cast, Sealean.Ty.interpret,
    Sealean.Ty.isSigned, Sealean.Ty.isInteger, Sealean.Ty.bitWidth,
    Sealean.Val.signedValue, Sealean.Val.normalize]

private theorem normalize32_one : Sealean.Val.normalize 32 (1 : Int) = 1 := by
  rw [normalize32_eq_of_range (by decide) (by decide)]

private theorem val_arith_sub_u32_norm (w : Int) (h0 : 0 ≤ w)
    (hlt : w < (2 : Int) ^ 32) :
    Sealean.Val.arith Sealean.Ty.u32 .sub (.int w) (.int 1) =
      .ok (.int (Sealean.Val.normalize 32 (w - 1))) := by
  have hw : Sealean.Val.normalize 32 w = w := normalize32_eq_of_range h0 hlt
  simp [Sealean.Val.arith, Sealean.Ty.interpret, Sealean.Ty.isSigned,
    Sealean.Ty.bitWidth, Sealean.Val.ofSigned, hw, normalize32_one]

private theorem evalExpr_countdownBody {env : Env} {m : Mem} {x : Int}
    (henv : env "i" = some (.int x)) :
    evalExpr env m
      (SExpr.arith SArithOp.sub (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32) =
      .ok (.int (Sealean.Val.normalize 32 (Sealean.Val.normalize 32 x - 1))) := by
  have ha : evalExpr env m (.var "i" STy.u32) = .ok (.int x) := by
    simp [evalExpr, henv]
  have hb : evalExpr env m (.num 1 STy.int) = .ok (.int 1) := rfl
  rw [Sealean.C.Source.Fragment.frag_evalExpr_arith (op := SArithOp.sub)
    (a := .var "i" STy.u32) (b := .num 1 STy.int) (t := STy.u32)
    (va := .int x) (vb := .int 1) ha hb]
  have hca : castVal (SExpr.var "i" STy.u32).ty STy.u32 (.int x) =
      .ok (.int (Sealean.Val.normalize 32 x)) := castVal_u32_u32_norm x
  have hcb : castVal (SExpr.num 1 STy.int).ty STy.u32 (.int 1) =
      .ok (.int 1) := castVal_int_u32_one
  rw [hca, hcb]
  exact val_arith_sub_u32_norm (Sealean.Val.normalize 32 x)
    (normalize32_nonneg x) (normalize32_lt x)

private theorem normalize32_sub_one_of_pos {x : Int}
    (hne : Sealean.Val.normalize 32 x ≠ 0) :
    Sealean.Val.normalize 32 (Sealean.Val.normalize 32 x - 1) = Sealean.Val.normalize 32 x - 1 := by
  have h0 := normalize32_nonneg x
  have hlt := normalize32_lt x
  have hpos : 0 < Sealean.Val.normalize 32 x := by omega
  exact normalize32_eq_of_range (by omega) (by omega)

private theorem countdownWord_sub_one_lt {x : Int}
    (hne : Sealean.Val.normalize 32 x ≠ 0) :
    countdownWord (Sealean.Val.normalize 32 x - 1) < countdownWord x := by
  have h0 := normalize32_nonneg x
  have hlt := normalize32_lt x
  have hpos : 0 < Sealean.Val.normalize 32 x := by omega
  have hnorm : Sealean.Val.normalize 32 (Sealean.Val.normalize 32 x - 1) = Sealean.Val.normalize 32 x - 1 :=
    normalize32_sub_one_of_pos hne
  unfold countdownWord
  rw [hnorm]
  have ha : (((Sealean.Val.normalize 32 x - 1).toNat : Nat) : Int) = Sealean.Val.normalize 32 x - 1 :=
    Int.toNat_of_nonneg (by omega)
  have hb : (((Sealean.Val.normalize 32 x).toNat : Nat) : Int) = Sealean.Val.normalize 32 x :=
    Int.toNat_of_nonneg h0
  have hInt : (((Sealean.Val.normalize 32 x - 1).toNat : Nat) : Int) <
      (((Sealean.Val.normalize 32 x).toNat : Nat) : Int) := by
    rw [ha, hb]
    omega
  exact_mod_cast hInt

structure LoopGhost (G : Type) where
  inv : G → Env → Mem → Prop
  rank : G → Env → Mem → Nat
  own : Footprint

theorem rule_loop {G : Type} (T : CType) (env0 : Env) (m0 : Mem) (p : Program) (retTy : STy)
  (c : SExpr) (body rest : SStmt) (g0 : G) (L : LoopGhost G)
  (hpre : T.pre ⟨env0, m0, p, retTy, .loop c body, .seq rest .stop⟩)
  (hOwn : FootprintSubset L.own T.fp)
  (hOwned : ∀ g env m, L.inv g env m → WithinFootprint m0 m L.own)
  (hInit : L.inv g0 env0 m0)
  (hGuard : ∀ g env m, L.inv g env m → ∃ b : Bool, evalCond env m c = .ok b)
  (hFalse : ∀ g env m, L.inv g env m → evalCond env m c = .ok false →
    ∃ v m', SHaltsTo ⟨env, m, p, retTy, rest, .stop⟩ (.ret v m') ∧
      T.post ⟨env0, m0, p, retTy, .loop c body, .seq rest .stop⟩ v m' ∧
      WithinFootprint m m' T.fp)
  (hTrue : ∀ g env m, L.inv g env m → evalCond env m c = .ok true →
    ∃ (steps : Nat) (o : SOutcome),
      SRunN ⟨env, m, p, retTy, body, .loop c body (.seq rest .stop)⟩ steps o ∧
      ((∃ g' env' m', L.rank g' env' m' < L.rank g env m ∧ L.inv g' env' m' ∧
          evalCond env' m' c = .ok true ∧
          o = .step ⟨env', m', p, retTy, body, .loop c body (.seq rest .stop)⟩) ∨
       (∃ v m', o = .ret v m' ∧
          T.post ⟨env0, m0, p, retTy, .loop c body, .seq rest .stop⟩ v m' ∧
          WithinFootprint m m' T.fp) ∨
       (∃ g' env' m', L.inv g' env' m' ∧ evalCond env' m' c = .ok false ∧
          o = .step ⟨env', m', p, retTy, rest, .stop⟩)))
  : T.Member ⟨env0, m0, p, retTy, .loop c body, .seq rest .stop⟩ := by
  have hbody : ∀ (n : Nat) (g : G) (env : Env) (m : Mem),
      L.rank g env m = n → L.inv g env m → evalCond env m c = .ok true →
      ∃ v m',
        SHaltsTo ⟨env, m, p, retTy, body, .loop c body (.seq rest .stop)⟩
          (.ret v m') ∧
        T.post ⟨env0, m0, p, retTy, .loop c body, .seq rest .stop⟩ v m' ∧
        WithinFootprint m0 m' T.fp := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro g env m hrank hinv hcond
      obtain ⟨steps, o, hrun, hcase⟩ := hTrue g env m hinv hcond
      rcases hcase with
        ⟨g', env', m', hlt, hinv', hcond', ho⟩
        | ⟨v, m', ho, hpost, hfp⟩
        | ⟨g', env', m', hinv', hcondFalse, ho⟩
      · rw [ho] at hrun
        have hltn : L.rank g' env' m' < n := by
          simpa [hrank] using hlt
        obtain ⟨v', m'', hbody', hpost', hfp'⟩ :=
          ih (L.rank g' env' m') hltn g' env' m' rfl hinv' hcond'
        exact ⟨v', m'', SHaltsTo_append_run hrun hbody', hpost', hfp'⟩
      · rw [ho] at hrun
        have hown : WithinFootprint m0 m T.fp :=
          WithinFootprint.mono (hOwned g env m hinv) hOwn
        have hfp0 : WithinFootprint m0 m' T.fp :=
          WithinFootprint.trans hown hfp
        exact ⟨v, m', SHaltsTo.ret hrun, hpost, hfp0⟩
      · rw [ho] at hrun
        obtain ⟨v', m'', hrest, hpost', hfpM'⟩ :=
          hFalse g' env' m' hinv' hcondFalse
        have hown' : WithinFootprint m0 m' T.fp :=
          WithinFootprint.mono (hOwned g' env' m' hinv') hOwn
        have hfp0 : WithinFootprint m0 m'' T.fp :=
          WithinFootprint.trans hown' hfpM'
        exact ⟨v', m'', SHaltsTo_append_run hrun hrest, hpost', hfp0⟩
  obtain ⟨b, hb⟩ := hGuard g0 env0 m0 hInit
  cases b with
  | false =>
      obtain ⟨v, m', hrest, hpost, hfp⟩ := hFalse g0 env0 m0 hInit hb
      have hstep : SStep ⟨env0, m0, p, retTy, .loop c body, .seq rest .stop⟩
          (.step ⟨env0, m0, p, retTy, rest, .stop⟩) :=
        SStep.loopEnter (SResume.loopFalse hb SResume.seq)
      exact ⟨hpre, v, m', SHaltsTo_of_step_back hstep hrest, hpost, hfp⟩
  | true =>
      obtain ⟨v, m', hhalts, hpost, hfp⟩ :=
        hbody (L.rank g0 env0 m0) g0 env0 m0 rfl hInit hb
      have hstep : SStep ⟨env0, m0, p, retTy, .loop c body, .seq rest .stop⟩
          (.step ⟨env0, m0, p, retTy, body, .loop c body (.seq rest .stop)⟩) :=
        SStep.loopEnter (SResume.loopTrue hb)
      exact ⟨hpre, v, m', SHaltsTo_of_step_back hstep hhalts, hpost, hfp⟩

theorem rule_loop_guard_fault {env : Env} {m : Mem} {p : Program} {retTy : STy} {c : SExpr} {body rest : SStmt} {f : Fault} (h : evalCond env m c = .error f) : SStep ⟨env, m, p, retTy, .loop c body, .seq rest .stop⟩ (.fault f) ∧ SHaltsTo ⟨env, m, p, retTy, .loop c body, .seq rest .stop⟩ (.fault f) := by
  have hstep : SStep ⟨env, m, p, retTy, .loop c body, .seq rest .stop⟩ (.fault f) :=
    SStep.loopEnter (SResume.loopFault h)
  exact ⟨hstep, SHaltsTo.fault (SRunN.fault hstep)⟩

theorem rule_loop_guard_fault_rejects {T : CType} {env : Env} {m : Mem} {p : Program} {retTy : STy} {c : SExpr} {body rest : SStmt} {f : Fault} (hpre : T.pre ⟨env, m, p, retTy, .loop c body, .seq rest .stop⟩) (h : evalCond env m c = .error f) : ¬ T.Member ⟨env, m, p, retTy, .loop c body, .seq rest .stop⟩ := by
  intro hmem
  have _ := hpre
  obtain ⟨_hpre, v, m', hhalts, _hpost, _hfp⟩ := hmem
  have hfault := (rule_loop_guard_fault (p := p) (retTy := retTy) (body := body)
    (rest := rest) h).2
  have heq := SHaltsTo_deterministic hhalts hfault
  cases heq

def countdownCond : SExpr := SExpr.cmp SCmpOp.ne (SExpr.var "i" STy.u32) (SExpr.num 0 STy.int)

def countdownBody : SStmt := SStmt.assign (SLValue.var "i" STy.u32) (SExpr.arith SArithOp.sub (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32)

def countdownEnv (n : Nat) : Env := fun x => if x = "i" then some (.int (n : Int)) else none

def countdownType : CType := { pre := fun _ => True, post := fun _ v m => v = .undef ∧ m = Mem.empty, fp := Footprint.empty }

private theorem evalCond_countdown {env : Env} {m : Mem} {x : Int}
    (henv : env "i" = some (.int x)) :
    evalCond env m countdownCond = .ok (decide (countdownWord x ≠ 0)) := by
  unfold countdownCond
  have ha : evalExpr env m (.var "i" STy.u32) = .ok (.int x) := by
    simp [evalExpr, henv]
  have hb : evalExpr env m (.num 0 STy.int) = .ok (.int 0) := rfl
  have hcmp := Sealean.C.Source.Fragment.frag_evalExpr_cmp
    (env := env) (m := m) (op := SCmpOp.ne)
    (a := .var "i" STy.u32) (b := .num 0 STy.int)
    (tc := STy.u32) (va := .int x) (vb := .int 0)
    rfl ha hb
  unfold evalCond
  rw [hcmp]
  have hca : castVal (SExpr.var "i" STy.u32).ty STy.u32 (.int x) =
      .ok (.int (Sealean.Val.normalize 32 x)) := castVal_u32_u32_norm x
  have hcb : castVal (SExpr.num 0 STy.int).ty STy.u32 (.int 0) =
      .ok (.int 0) := rfl
  simp [hca, hcb, Sealean.Val.compare, Sealean.Val.truthy]
  exact decide_countdownWord_ne_zero x

private def countdownInv (g : Nat) (env : Env) (m : Mem) : Prop :=
  g < 2 ^ 32 ∧
    (∃ x : Int, env "i" = some (.int x) ∧ countdownWord x = g) ∧
    m = Mem.empty

private def countdownRank (g : Nat) (_env : Env) (_m : Mem) : Nat := g

private def countdownGhost : LoopGhost Nat :=
  { inv := countdownInv
    rank := countdownRank
    own := Footprint.empty }

theorem countdown_loop_member (start : Nat) : countdownType.Member ⟨countdownEnv start, Mem.empty, { funcs := [] }, STy.void, .loop countdownCond countdownBody, .seq (.ret none) .stop⟩ := by
  let L : LoopGhost Nat := countdownGhost
  let g0 : Nat := countdownWord (start : Int)
  refine rule_loop countdownType (countdownEnv start) Mem.empty { funcs := [] } STy.void
    countdownCond countdownBody (.ret none) g0 L ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact trivial
  · exact FootprintSubset.refl Footprint.empty
  · intro g env m hinv
    have hm : m = Mem.empty := hinv.2.2
    rw [hm]
    exact WithinFootprint.refl Mem.empty Footprint.empty
  · refine ⟨countdownWord_lt (start : Int), ⟨(start : Int), ?_, rfl⟩, rfl⟩
    simp [countdownEnv]
  · intro g env m hinv
    obtain ⟨x, henv, _hword⟩ := hinv.2.1
    refine ⟨decide (countdownWord x ≠ 0), ?_⟩
    exact evalCond_countdown henv
  · intro g env m hinv _hguard
    have hm : m = Mem.empty := hinv.2.2
    exact ⟨.undef, m, retNone_halts env m, ⟨rfl, hm⟩,
      WithinFootprint.refl m Footprint.empty⟩
  · intro g env m hinv hguard
    obtain ⟨x, henv, hword⟩ := hinv.2.1
    have hm : m = Mem.empty := hinv.2.2
    rw [evalCond_countdown henv] at hguard
    have hdec : decide (countdownWord x ≠ 0) = true := by
      injection hguard
    have hne : countdownWord x ≠ 0 := of_decide_eq_true hdec
    have hgne : g ≠ 0 := by
      intro hg
      exact hne (hword.trans hg)
    have hwne : Sealean.Val.normalize 32 x ≠ 0 := by
      intro hwzero
      exact hne ((countdownWord_eq_zero_iff x).mpr hwzero)
    have hw0 := normalize32_nonneg x
    have hwLt := normalize32_lt x
    have hwpos : 0 < Sealean.Val.normalize 32 x := by omega
    have hnorm := normalize32_sub_one_of_pos hwne
    have he : evalExpr env m
        (SExpr.arith SArithOp.sub (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32) =
        .ok (.int (Sealean.Val.normalize 32 x - 1)) := by
      rw [evalExpr_countdownBody henv, hnorm]
    have hcast : castVal STy.u32 STy.u32 (.int (Sealean.Val.normalize 32 x - 1)) =
        .ok (.int (Sealean.Val.normalize 32 x - 1)) :=
      castVal_u32_u32_range (by omega) (by omega)
    let env' : Env := Env.update env "i" (.int (Sealean.Val.normalize 32 x - 1))
    have henv' : env' "i" = some (.int (Sealean.Val.normalize 32 x - 1)) := by
      simp [env', Env.update]
    let g' : Nat := countdownWord (Sealean.Val.normalize 32 x - 1)
    have hinv' : countdownInv g' env' m :=
      ⟨countdownWord_lt (Sealean.Val.normalize 32 x - 1),
        ⟨Sealean.Val.normalize 32 x - 1, henv', rfl⟩, hm⟩
    have hguard' : evalCond env' m countdownCond = .ok (decide (g' ≠ 0)) :=
      evalCond_countdown henv'
    have hranklt : countdownRank g' env' m < countdownRank g env m := by
      dsimp only [countdownRank]
      have hlt := countdownWord_sub_one_lt (x := x) hwne
      rw [hword] at hlt
      exact hlt
    by_cases hg'zero : g' = 0
    · have hcondF : evalCond env' m countdownCond = .ok false := by
        rw [hguard']
        simp [hg'zero]
      have hstep : SStep
          ⟨env, m, { funcs := [] }, STy.void, countdownBody,
            .loop countdownCond countdownBody (.seq (.ret none) .stop)⟩
          (.step ⟨env', m, { funcs := [] }, STy.void, .ret none, .stop⟩) :=
        SStep.assignLocal (v := .int (Sealean.Val.normalize 32 x - 1))
          (v' := .int (Sealean.Val.normalize 32 x - 1)) he hcast
          (SResume.loopFalse hcondF SResume.seq)
      have hrun : SRunN
          ⟨env, m, { funcs := [] }, STy.void, countdownBody,
            .loop countdownCond countdownBody (.seq (.ret none) .stop)⟩ 1
          (.step ⟨env', m, { funcs := [] }, STy.void, .ret none, .stop⟩) :=
        SRunN.step hstep (SRunN.zero _)
      have hinv0 : countdownInv 0 env' m := by
        refine ⟨by decide, ⟨Sealean.Val.normalize 32 x - 1, henv', ?_⟩, hm⟩
        simpa [g'] using hg'zero
      refine ⟨1, .step ⟨env', m, { funcs := [] }, STy.void, .ret none, .stop⟩,
        hrun, Or.inr (Or.inr ⟨0, env', m, hinv0, hcondF, rfl⟩)⟩
    · have hcondT : evalCond env' m countdownCond = .ok true := by
        rw [hguard']
        simp [hg'zero]
      have hstep : SStep
          ⟨env, m, { funcs := [] }, STy.void, countdownBody,
            .loop countdownCond countdownBody (.seq (.ret none) .stop)⟩
          (.step ⟨env', m, { funcs := [] }, STy.void, countdownBody,
            .loop countdownCond countdownBody (.seq (.ret none) .stop)⟩) :=
        SStep.assignLocal (v := .int (Sealean.Val.normalize 32 x - 1))
          (v' := .int (Sealean.Val.normalize 32 x - 1)) he hcast
          (SResume.loopTrue hcondT)
      have hrun : SRunN
          ⟨env, m, { funcs := [] }, STy.void, countdownBody,
            .loop countdownCond countdownBody (.seq (.ret none) .stop)⟩ 1
          (.step ⟨env', m, { funcs := [] }, STy.void, countdownBody,
            .loop countdownCond countdownBody (.seq (.ret none) .stop)⟩) :=
        SRunN.step hstep (SRunN.zero _)
      refine ⟨1, .step ⟨env', m, { funcs := [] }, STy.void, countdownBody,
          .loop countdownCond countdownBody (.seq (.ret none) .stop)⟩,
        hrun, Or.inl ⟨g', env', m, hranklt, hinv', hcondT, rfl⟩⟩

theorem rule_loop_witness_zero : countdownType.Member ⟨countdownEnv 0, Mem.empty, { funcs := [] }, STy.void, .loop countdownCond countdownBody, .seq (.ret none) .stop⟩ := by
  exact countdown_loop_member 0

theorem rule_loop_witness_one : countdownType.Member ⟨countdownEnv 1, Mem.empty, { funcs := [] }, STy.void, .loop countdownCond countdownBody, .seq (.ret none) .stop⟩ := by
  exact countdown_loop_member 1

theorem rule_loop_witness_several : countdownType.Member ⟨countdownEnv 3, Mem.empty, { funcs := [] }, STy.void, .loop countdownCond countdownBody, .seq (.ret none) .stop⟩ := by
  exact countdown_loop_member 3

theorem rule_loop_guard_fault_witness : evalCond (fun _ => none) Mem.empty (.var "missing" STy.u32) = .error .unboundVariable ∧ SStep ⟨fun _ => none, Mem.empty, { funcs := [] }, STy.void, .loop (.var "missing" STy.u32) .skip, .seq (.ret none) .stop⟩ (.fault .unboundVariable) ∧ ¬ ({ pre := fun _ => True, post := fun _ _ _ => True, fp := Footprint.empty } : CType).Member ⟨fun _ => none, Mem.empty, { funcs := [] }, STy.void, .loop (.var "missing" STy.u32) .skip, .seq (.ret none) .stop⟩ := by
  have hguard : evalCond (fun _ => none) Mem.empty (.var "missing" STy.u32) =
      .error .unboundVariable := by
    simp [evalCond, evalExpr]
  refine ⟨hguard, (rule_loop_guard_fault hguard).1, ?_⟩
  exact rule_loop_guard_fault_rejects
    (T := { pre := fun _ => True, post := fun _ _ _ => True, fp := Footprint.empty })
    trivial hguard

theorem spin_loop_guard_true : evalCond (bindParams [] []) Mem.empty (.num 1 STy.int) = .ok true := by
  rfl

theorem spin_loop_step_repeats : SStep ⟨bindParams [] [], Mem.empty, spinProg, STy.u64, .skip, .loop (.num 1 STy.int) .skip .stop⟩ (.step ⟨bindParams [] [], Mem.empty, spinProg, STy.u64, .skip, .loop (.num 1 STy.int) .skip .stop⟩) := by
  exact SStep.skipStep (SResume.loopTrue spin_loop_guard_true)

theorem spin_loop_not_member : SDiverges (initState spinFunc spinProg [] Mem.empty) ∧ (∀ o : SOutcome, ¬ SHaltsTo (initState spinFunc spinProg [] Mem.empty) o) ∧ ¬ ({ pre := fun _ => True, post := fun _ _ _ => True, fp := Footprint.empty } : CType).Member (initState spinFunc spinProg [] Mem.empty) := by
  refine ⟨spin_diverges, ?_, ?_⟩
  · intro o
    exact spin_not_halts
  · intro hmem
    obtain ⟨_hpre, v, m', hhalts, _hpost, _hfp⟩ := hmem
    exact spin_not_halts hhalts

end Compare.CTT
