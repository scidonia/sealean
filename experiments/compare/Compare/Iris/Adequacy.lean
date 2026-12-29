import Compare.Iris.Language
import Compare.Shared.Statements
import Sealean.C.Source.SourceRun
import Sealean.External.Compose
import Sealean.Contracts.Footprint
import Iris.ProofMode
import Iris.Algebra
import Iris.Algebra.IProp
import Iris.Algebra.Auth
import Iris.Algebra.LeibnizSet
import Iris.Instances.IProp.Instance
import Iris.Instances.Lib.WSat
import Iris.Instances.Lib.LaterCredits
import Iris.Instances.Lib.FUpd
import Iris.Std.HeapInstances
import Iris.ProgramLogic.Language
import Iris.ProgramLogic.WeakestPre
import Iris.ProgramLogic.TotalWeakestPre
import Iris.ProgramLogic.Adequacy
import Iris.ProgramLogic.TotalAdequacy

namespace Compare.Iris

open Sealean Sealean.C.Source Sealean.Contracts Sealean.External
open _root_.Iris _root_.Iris.BI _root_.Iris.Std _root_.Auth _root_.FromMathlib

noncomputable def IrisGF : BundledGFunctors
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨constOF CoPsetDisjL⟩
  | 2 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 3 => ⟨AuthURF (constOF Credit)⟩
  | _ => ⟨constOF Unit⟩

instance : Iris.WsatGpreS IrisGF where
  inv := { τ := 0, transp := by unfold IrisGF; rfl }
  enabled := { τ := 1, transp := by unfold IrisGF; rfl }
  disabled := { τ := 2, transp := by unfold IrisGF; rfl }

instance : Iris.LcGpreS IrisGF where
  lc_elem := { τ := 3, transp := by unfold IrisGF; rfl }

instance : Iris.InvGpreS IrisGF where
  toWsatGpreS := inferInstance
  toLcGpreS := inferInstance

def TWPFor (GF : BundledGFunctors) (e : Expr) (m : Mem) (φ : SourceResult → Prop) : Prop :=
  ∀ (hlc : Iris.HasLC) [Iris.InvGS_gen hlc GF],
    ⊢ |={⊤}=> ∃ (stateI : Mem → Nat → List Empty → Nat → Iris.IProp GF)
      (forkPost : SourceResult → Iris.IProp GF)
      (mono : ∀ σ ns obs nt, stateI σ ns obs nt ⊢ |={∅}=> stateI σ (ns + 1) obs nt),
      let _ : Iris.IrisGS_gen hlc Expr GF :=
        .mk (toStateInterp := ⟨stateI⟩) (fun _ => 0) forkPost mono;
      iprop(stateI m 0 [] 0 ∗ WP e @ Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }])

theorem adequate_noFork_of_adequate {s : Iris.Stuckness} {e : Expr} {m : Mem}
    {Q : SourceResult → Mem → Prop} (h : Iris.ProgramLogic.adequate s e m Q) :
    Iris.ProgramLogic.AdequateNoFork s e m Q := by
  refine ⟨?_, ?_, ?_⟩
  · intro t₂ σ₂ hreach
    obtain ⟨e', he'⟩ := erasedStepStar_singleton_inv e m t₂ σ₂ hreach
    simp [he']
  · intro t₂ σ₂ v₂ hreach
    exact h.adequate_result t₂ σ₂ v₂ hreach
  · intro t₂ σ₂ e₂ hs hreach hel
    exact h.adequate_not_stuck t₂ σ₂ e₂ hs hreach hel

private theorem nSteps_obs_nil {ρ₁ ρ₂ : List Expr × Mem} {n : Nat} {obs : List Empty}
    (h : Iris.ProgramLogic.Language.NSteps n ρ₁ obs ρ₂) : obs = [] := by
  induction h with
  | refl ρ => rfl
  | cons hstep _ ih =>
    simp [step_obs_nil _ _ _ hstep, ih]

theorem adequate_of_TWPFor {GF : BundledGFunctors} [Iris.InvGpreS GF] {e : Expr} {m : Mem}
    {φ : SourceResult → Prop} (h : TWPFor GF e m φ) :
    Iris.ProgramLogic.adequate Iris.Stuckness.NotStuck e m (fun r _ => φ r) := by
  refine (Iris.ProgramLogic.adequate_alt _ _ _ _).mpr ?_
  intro t2 σ2 hreach
  obtain ⟨n, κs, hsteps⟩ :=
    (Iris.ProgramLogic.Language.erasedStep_nSteps ([e], m) (t2, σ2)).mp hreach
  have hobs : κs = [] := nSteps_obs_nil hsteps
  subst hobs
  apply Iris.ProgramLogic.wp_strong_adequacy_gen (GF := GF) (hlc := .hasLC)
    (s := Iris.Stuckness.NotStuck) (es := [e]) (σ1 := m) (n := n) (κs := [])
    (t2 := t2) (σ2 := σ2) (numLaters := fun _ => 0) (Hsteps := hsteps)
  iintro %Hinv
  imod (h .hasLC) with ⟨%stateI, %forkPost, %mono, Hbody⟩
  letI iG : Iris.IrisGS_gen .hasLC Expr GF :=
    .mk (toStateInterp := ⟨stateI⟩) (fun _ => 0) forkPost mono
  iexists stateI, [(fun r => iprop(⌜φ r⌝))], forkPost, mono
  dsimp only
  imodintro
  icases Hbody with ⟨Hst, Htwp⟩
  ihave Hwp := Iris.twp.to_wp $$ Htwp
  iframe
  isplitl
  · iapply Iris.BI.BigSepL2.bigSepL2_nil; itrivial
  iintro %_ %_ %Heq %_ %HNS Hst Hwptp _
  iapply Iris.fupd_mask_intro_discard LawfulSet.empty_subset
  icases Iris.BI.BigSepL2.bigSepL2_cons_inv_right $$ Hwptp with ⟨%e', %_, %Heq', Hpost, H⟩
  subst Heq' Heq
  dsimp only [List.cons_append, List.length_cons, Nat.pred_eq_sub_one, Nat.add_one_sub_one]
  icases Iris.BI.BigSepL2.bigSepL2_nil_inv_right $$ H with %Heq
  subst Heq
  cases hval : Iris.ProgramLogic.ToVal.toVal e'
  · ipureintro; grind
  · dsimp only [Option.elim_some]; icases Hpost with %Hpost
    ipureintro; grind

theorem adequate_running_of_TWPFor {GF : BundledGFunctors} [Iris.InvGpreS GF] {s : SState}
    {φ : SourceResult → Prop} (h : TWPFor GF (Expr.runningExpr s) s.mem φ) :
    Iris.ProgramLogic.adequate Iris.Stuckness.NotStuck (Expr.runningExpr s) s.mem
      (fun r σ => φ r ∧ σ = r.mem) := by
  refine (Iris.ProgramLogic.adequate_alt _ _ _ _).mpr ?_
  intro t2 σ2 hreach
  have had := adequate_of_TWPFor h
  refine ⟨?_, ?_⟩
  · intro v2 t2' hcons
    have hreach' : Relation.ReflTransGen Iris.ProgramLogic.Language.ErasedStep
        ([Expr.runningExpr s], s.mem)
        (Iris.ProgramLogic.ToVal.ofVal v2 :: t2', σ2) := by
      rw [← hcons]
      exact hreach
    have hφ : φ v2 := had.adequate_result t2' σ2 v2 hreach'
    have hmem : σ2 = v2.mem := by
      obtain ⟨e', he'⟩ := erasedStepStar_singleton_inv (Expr.runningExpr s) s.mem t2 σ2 hreach
      rw [he'] at hcons
      have htoVal : Iris.ProgramLogic.ToVal.ofVal v2 = Expr.done v2 := rfl
      rw [htoVal] at hcons
      have ht2' : t2' = [] := by
        have h := congrArg List.tail hcons
        simpa using h.symm
      subst ht2'
      have heq' : e' = Expr.done v2 := by
        have h := congrArg List.head? hcons
        simpa using h
      have hreachDone : Relation.ReflTransGen Iris.ProgramLogic.Language.ErasedStep
          ([Expr.runningExpr s], s.mem) ([Expr.done v2], σ2) := by
        simpa [he', heq'] using hreach
      exact reachable_done_mem s v2 σ2 hreachDone
    exact ⟨hφ, hmem⟩
  · intro e2 hs hmem
    exact had.adequate_not_stuck t2 σ2 e2 hs hreach hmem

theorem stronglyNormalizing_of_TWPFor {GF : BundledGFunctors} [Iris.InvGpreS GF] {e : Expr}
    {m : Mem} {φ : SourceResult → Prop} (h : TWPFor GF e m φ) :
    Relation.StronglyNormalizing Iris.ProgramLogic.Language.ErasedStep ([e], m) := by
  apply Iris.ProgramLogic.twp_total (hlc := .hasLC) (GF := GF)
    Iris.Stuckness.NotStuck e m (fun r => iprop(⌜φ r⌝)) 0 0
  iintro %Hinv
  imod (h .hasLC) with ⟨%stateI, %forkPost, %mono, Hbody⟩
  iexists stateI, (fun _ => 0), forkPost, mono
  dsimp only
  imodintro
  icases Hbody with ⟨Hst, Hwp⟩
  iframe Hst
  iintro Hcred
  iexact Hwp

private theorem configOK_of_primStep {e : Expr} {m : Mem} {e' : Expr} {m' : Mem}
    (h : PrimStepRel (e, m) [] (e', m') []) : ConfigOK ([e'], m') := by
  cases h with
  | step _ => exact True.intro
  | ret _ => rfl
  | fault _ => exact True.intro

private theorem exists_done_aux {Q : SourceResult → Mem → Prop}
    (x : List Expr × Mem)
    (hacc : Acc (flip Iris.ProgramLogic.Language.ErasedStep) x) :
    ∀ (e : Expr) (m : Mem), x = ([e], m) → ConfigOK ([e], m) →
      Iris.ProgramLogic.AdequateNoFork Iris.Stuckness.NotStuck e m Q →
      ∃ r : SourceResult,
        Relation.ReflTransGen Iris.ProgramLogic.Language.ErasedStep x
          ([Expr.done r], r.mem) ∧ Q r r.mem := by
  induction hacc with
  | intro y _ ih =>
    intro e m hx hcfg had
    subst hx
    cases e with
    | done r =>
      have hmem : m = r.mem := hcfg
      subst hmem
      have hQ : Q r r.mem :=
        had.result (t₂ := []) (σ₂ := r.mem) (v₂ := r) Relation.ReflTransGen.refl
      exact ⟨r, Relation.ReflTransGen.refl, hQ⟩
    | faulted f =>
      have hns : Iris.ProgramLogic.PrimStep.NotStuck (Expr.faulted f, m) :=
        had.not_stuck (t₂ := [Expr.faulted f]) (σ₂ := m) (e₂ := Expr.faulted f)
          rfl Relation.ReflTransGen.refl (by simp)
      exact absurd hns (faulted_notStuck f m)
    | running env prog retTy stmt k =>
      have hns : Iris.ProgramLogic.PrimStep.NotStuck
          (Expr.running env prog retTy stmt k, m) :=
        had.not_stuck (t₂ := [Expr.running env prog retTy stmt k]) (σ₂ := m)
          (e₂ := Expr.running env prog retTy stmt k)
          rfl Relation.ReflTransGen.refl (by simp)
      have htv : Iris.ProgramLogic.ToVal.toVal
          (Expr.running env prog retTy stmt k) = none := rfl
      have hred : Iris.ProgramLogic.PrimStep.Reducible
          (Expr.running env prog retTy stmt k, m) := by
        simpa [Iris.ProgramLogic.PrimStep.NotStuck, htv] using hns
      obtain ⟨obs, e2, σ2, efs, hprim⟩ := hred
      have hefs : efs = [] :=
        PrimStepRel_efs_nil _ _ _ _ _ _ hprim
      have hobs : obs = [] :=
        PrimStepRel_obs_nil _ _ _ _ _ _ hprim
      subst hefs
      subst hobs
      have hstep : Iris.ProgramLogic.Language.ErasedStep
          ([Expr.running env prog retTy stmt k], m) ([e2], σ2) :=
        ⟨[], Iris.ProgramLogic.Language.Step.atomic hprim [] []⟩
      have hcfg2 : ConfigOK ([e2], σ2) := configOK_of_primStep hprim
      have had2 : Iris.ProgramLogic.AdequateNoFork Iris.Stuckness.NotStuck e2 σ2 Q :=
        Iris.ProgramLogic.adequateNoFork_primStep hprim had
      have hflip : flip Iris.ProgramLogic.Language.ErasedStep ([e2], σ2)
          ([Expr.running env prog retTy stmt k], m) := hstep
      obtain ⟨r, hpath, hQ⟩ :=
        ih ([e2], σ2) hflip e2 σ2 rfl hcfg2 had2
      exact ⟨r, Relation.ReflTransGen.head hstep hpath, hQ⟩

theorem exists_done_of_adequateNoFork_sn {e : Expr} {m : Mem}
    {Q : SourceResult → Mem → Prop}
    (hSN : Relation.StronglyNormalizing Iris.ProgramLogic.Language.ErasedStep ([e], m))
    (hCFG : ConfigOK ([e], m))
    (h : Iris.ProgramLogic.AdequateNoFork Iris.Stuckness.NotStuck e m Q) :
    ∃ r : SourceResult,
      Relation.ReflTransGen Iris.ProgramLogic.Language.ErasedStep ([e], m)
        ([Expr.done r], r.mem) ∧
      Q r r.mem :=
  exists_done_aux ([e], m) hSN e m rfl hCFG h

theorem haltsTo_of_reachable_done {s : SState} {r : SourceResult}
    (h : Relation.ReflTransGen Iris.ProgramLogic.Language.ErasedStep
      ([Expr.runningExpr s], s.mem) ([Expr.done r], r.mem)) :
    SHaltsTo s (.ret r.v r.mem) := by
  exact (haltsTo_iff_erasedStepStar s (.ret r.v r.mem)).mpr h

theorem run_of_TWPFor {GF : BundledGFunctors} [Iris.InvGpreS GF] {p : Program}
    {entry : String} {f : SFunc} (hfn : p.lookup entry = some f) {args : List Val} {m : Mem}
    {φ : SourceResult → Prop} (h : TWPFor GF (Expr.initExpr f p args) m φ) :
    ∃ r : SourceResult, Compare.Run p entry args m r ∧ φ r := by
  have hsm : (initState f p args m).mem = m := rfl
  have had : Iris.ProgramLogic.adequate Iris.Stuckness.NotStuck
      (Expr.runningExpr (initState f p args m)) (initState f p args m).mem
      (fun r _ => φ r) := by
    rw [hsm]
    simpa [Expr.initExpr_eq_runningExpr f p args m] using adequate_of_TWPFor h
  have hSN : Relation.StronglyNormalizing Iris.ProgramLogic.Language.ErasedStep
      ([Expr.runningExpr (initState f p args m)], (initState f p args m).mem) := by
    rw [hsm]
    simpa [Expr.initExpr_eq_runningExpr f p args m] using stronglyNormalizing_of_TWPFor h
  have hNF := adequate_noFork_of_adequate had
  have hCFG : ConfigOK ([Expr.runningExpr (initState f p args m)],
      (initState f p args m).mem) := trivial
  obtain ⟨r, hreach, hQ⟩ := exists_done_of_adequateNoFork_sn hSN hCFG hNF
  have hhalts : SHaltsTo (initState f p args m) (.ret r.v r.mem) :=
    haltsTo_of_reachable_done hreach
  have hcr : CReturns p entry args m r := ⟨f, hfn, hhalts⟩
  have huniq : ∀ v' m', SHaltsTo (initState f p args m) (.ret v' m') →
      v' = r.v ∧ m' = r.mem := by
    intro v' m' h'
    have heq := SHaltsTo_deterministic h' hhalts
    cases heq
    exact ⟨rfl, rfl⟩
  have hnoflt : ∀ fl, ¬ SHaltsTo (initState f p args m) (.fault fl) := by
    intro fl hfl
    have heq := SHaltsTo_deterministic hfl hhalts
    cases heq
  have hnodiv : ¬ SDiverges (initState f p args m) :=
    fun hd => SDiverges_not_halts hd hhalts
  exact ⟨r, ⟨hcr, ⟨f, hfn, hhalts, huniq, hnoflt, hnodiv⟩⟩, hQ⟩

theorem verified_of_TWPFor {GF : BundledGFunctors} [Iris.InvGpreS GF] {p : Program}
    {entry : String} {f : SFunc} {c : SequentialContract}
    (hfn : p.lookup entry = some f) (hfaults : c.faults = [])
    (hassumptions : c.assumptions = [])
    (h : ∀ args m, c.pre args m → TWPFor GF (Expr.initExpr f p args) m
      (fun r => c.post args m r.v r.mem ∧ Compare.WithinFootprint m r.mem c.footprint)) :
    Compare.Verified p entry c := by
  have hrun : ∀ args m, c.pre args m →
      ∃ r : SourceResult, Compare.Run p entry args m r ∧
        (c.post args m r.v r.mem ∧ Compare.WithinFootprint m r.mem c.footprint) :=
    fun args m hpre => run_of_TWPFor (GF := GF) hfn (h args m hpre)
  refine ⟨hfaults, hassumptions, ?_, ?_⟩
  · intro args m hpre
    obtain ⟨r, hrunr, hpost, hwf⟩ := hrun args m hpre
    obtain ⟨hcr, hall⟩ := hrunr
    obtain ⟨f0, hlookup0, _hhalts0, _huniq0, hnoflt0, _hnodiv0⟩ := hall
    refine ⟨r, hcr, hpost, hwf.1.1, ?_, ?_⟩
    · intro fl hfl
      exfalso
      obtain ⟨f1, hlookup1, hhalts1⟩ := hfl
      have hf1 : f1 = f := by
        rw [hfn] at hlookup1
        exact (Option.some.inj hlookup1).symm
      have hf0 : f0 = f := by
        rw [hfn] at hlookup0
        exact (Option.some.inj hlookup0).symm
      subst hf1
      subst hf0
      exact hnoflt0 fl hhalts1
    · intro pair hp
      rw [hassumptions] at hp
      exact False.elim (List.not_mem_nil hp)
  · refine ⟨?_, ?_⟩
    · intro args m hpre r hcr
      obtain ⟨r0, hrunr0, _hpost0, hwf0⟩ := hrun args m hpre
      obtain ⟨hcr0, _⟩ := hrunr0
      obtain ⟨f1, hlookup1, hhalts1⟩ := hcr
      obtain ⟨f2, hlookup2, hhalts2⟩ := hcr0
      have hf1 : f1 = f := by
        rw [hfn] at hlookup1
        exact (Option.some.inj hlookup1).symm
      have hf2 : f2 = f := by
        rw [hfn] at hlookup2
        exact (Option.some.inj hlookup2).symm
      subst hf1
      subst hf2
      have hmem : r.mem = r0.mem := by
        have heq := SHaltsTo_deterministic hhalts1 hhalts2
        injection heq with _hv hm
      rwa [hmem]
    · intro args m hpre fl hfl
      exfalso
      obtain ⟨r0, hrunr0, _hpost0, _hwf0⟩ := hrun args m hpre
      obtain ⟨_, hall0⟩ := hrunr0
      obtain ⟨f0, hlookup0, _hhalts0, _huniq0, hnoflt0, _hnodiv0⟩ := hall0
      obtain ⟨f1, hlookup1, hhalts1⟩ := hfl
      have hf1 : f1 = f := by
        rw [hfn] at hlookup1
        exact (Option.some.inj hlookup1).symm
      have hf0 : f0 = f := by
        rw [hfn] at hlookup0
        exact (Option.some.inj hlookup0).symm
      subst hf1
      subst hf0
      exact hnoflt0 fl hhalts1

theorem TWPFor.mono {GF : BundledGFunctors} {e : Expr} {m : Mem}
    {φ ψ : SourceResult → Prop} (h : TWPFor GF e m φ)
    (hφ : ∀ r : SourceResult, φ r → ψ r) : TWPFor GF e m ψ := by
  intro hlc
  iintro %Hinv
  imod (h hlc) with ⟨%stateI, %forkPost, %mono, Hbody⟩
  letI iG : Iris.IrisGS_gen hlc Expr GF :=
    .mk (toStateInterp := ⟨stateI⟩) (fun _ => 0) forkPost mono
  iexists stateI, forkPost, mono
  dsimp only
  imodintro
  have hmono : ∀ r : SourceResult, iprop(⌜φ r⌝) ⊢@{Iris.IProp GF} iprop(⌜ψ r⌝) := by
    intro r
    exact Iris.BI.pure_mono (hφ r)
  icases Hbody with ⟨Hst, Hwp⟩
  iframe Hst
  iapply (Iris.twp.mono hmono) $$ Hwp

private theorem SStep_unique {s : SState} {o o' : SOutcome}
    (h : SStep s o) (h' : SStep s o') : o = o' := by
  have h1 := (Sealean.C.Source.SStep_iff_sStepFun s o).mp h
  have h2 := (Sealean.C.Source.SStep_iff_sStepFun s o').mp h'
  rw [h1] at h2
  exact Option.some.inj h2

private theorem SState.ext_running {s t : SState}
    (h : Expr.runningExpr s = Expr.runningExpr t) (hm : s.mem = t.mem) : s = t := by
  rcases s with ⟨env, mem, prog, retTy, stmt, k⟩
  rcases t with ⟨env', mem', prog', retTy', stmt', k'⟩
  simp only [Expr.runningExpr] at h
  injection h with h1 h2 h3 h4 h5
  subst h1
  subst h2
  subst h3
  subst h4
  subst h5
  subst hm
  rfl

private theorem twp_singleton_step {hlc : Iris.HasLC}
    [iG : Iris.IrisGS_gen hlc Expr IrisGF] {m : Mem}
    (hSI : ∀ σ ns obs nt,
      @Iris.stateInterp Mem Empty IrisGF
        (Iris.IrisGS_gen.toStateInterp (Expr := Expr) (Val := SourceResult)
          (self := iG))
        σ ns obs nt = iprop(⌜σ = m⌝))
    {s s' : SState} (hsm : s.mem = m) (hs'm : s'.mem = m)
    (hstep : SStep s (.step s'))
    {Φ : SourceResult → IProp IrisGF}
    (hnext : ⊢ WP (Expr.runningExpr s') @ Iris.Stuckness.NotStuck ; ⊤ [{ r, Φ r }]) :
    ⊢ WP (Expr.runningExpr s) @ Iris.Stuckness.NotStuck ; ⊤ [{ r, Φ r }] := by
  have hval : Iris.ProgramLogic.ToVal.toVal (Expr.runningExpr s) = none := rfl
  rw [Iris.twp.unfold.to_eq, Iris.twp.pre, hval]
  simp only [hSI]
  iintro %σ₁ %ns %obs %nt %hσ
  subst σ₁
  iapply Iris.fupd_mask_intro LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    change Iris.ProgramLogic.PrimStep.ReducibleNoObs (Expr.runningExpr s, m)
    refine ⟨Expr.runningExpr s', m, [], ?_⟩
    change PrimStepRel (Expr.runningExpr s, m) [] (Expr.runningExpr s', m) []
    simpa [hsm, hs'm] using (PrimStepRel.step (s := s) (s' := s') hstep)
  · iintro %κ %e₂ %σ₂ %eₜ %Hstep
    obtain ⟨hκ, hε, t, ht, hcases⟩ :=
      (PrimStepRel_iff (Expr.runningExpr s) m κ e₂ σ₂ eₜ).mp Hstep
    rw [Expr.toSState_eq_some_iff] at ht
    obtain ⟨hrt, htm⟩ := ht
    have hts : t = s := (SState.ext_running hrt (hsm.trans htm)).symm
    subst t
    rcases hcases with ⟨t', hstep', ht'⟩ | ⟨v, mret, hret, heq, _hm⟩ |
      ⟨f, hfault, heq, _hm⟩
    · rw [Expr.toSState_eq_some_iff] at ht'
      obtain ⟨he2, hσ2⟩ := ht'
      have hst : s' = t' := by
        injection SStep_unique hstep hstep'
      rw [← hst] at he2 hσ2
      have hσ2m : σ₂ = m := hσ2.trans hs'm
      clear hσ2
      subst e₂
      subst σ₂
      subst κ
      subst eₜ
      imod Hclose with -
      iapply Iris.fupd_intro
      isimp
      isplitl
      · itrivial
      isplitl
      · itrivial
      isplitl
      · exact hnext
      · itrivial
    · exfalso
      cases SStep_unique hstep hret
    · exfalso
      cases SStep_unique hstep hfault

private theorem twp_singleton_ret {hlc : Iris.HasLC}
    [iG : Iris.IrisGS_gen hlc Expr IrisGF] {m : Mem}
    (hSI : ∀ σ ns obs nt,
      @Iris.stateInterp Mem Empty IrisGF
        (Iris.IrisGS_gen.toStateInterp (Expr := Expr) (Val := SourceResult)
          (self := iG))
        σ ns obs nt = iprop(⌜σ = m⌝))
    {s : SState} (hsm : s.mem = m)
    {v : Val} {mret : Mem} (hret : SStep s (.ret v mret)) (hmret : mret = m)
    {Φ : SourceResult → IProp IrisGF}
    (hnext : ⊢ WP (Expr.done ⟨v, mret⟩) @ Iris.Stuckness.NotStuck ; ⊤ [{ r, Φ r }]) :
    ⊢ WP (Expr.runningExpr s) @ Iris.Stuckness.NotStuck ; ⊤ [{ r, Φ r }] := by
  have hval : Iris.ProgramLogic.ToVal.toVal (Expr.runningExpr s) = none := rfl
  rw [Iris.twp.unfold.to_eq, Iris.twp.pre, hval]
  simp only [hSI]
  iintro %σ₁ %ns %obs %nt %hσ
  subst σ₁
  iapply Iris.fupd_mask_intro LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    change Iris.ProgramLogic.PrimStep.ReducibleNoObs (Expr.runningExpr s, m)
    refine ⟨Expr.done ⟨v, mret⟩, mret, [], ?_⟩
    change PrimStepRel (Expr.runningExpr s, m) [] (Expr.done ⟨v, mret⟩, mret) []
    simpa [hsm] using (PrimStepRel.ret (s := s) hret)
  · iintro %κ %e₂ %σ₂ %eₜ %Hstep
    obtain ⟨hκ, hε, t, ht, hcases⟩ :=
      (PrimStepRel_iff (Expr.runningExpr s) m κ e₂ σ₂ eₜ).mp Hstep
    rw [Expr.toSState_eq_some_iff] at ht
    obtain ⟨hrt, htm⟩ := ht
    have hts : t = s := (SState.ext_running hrt (hsm.trans htm)).symm
    subst t
    rcases hcases with ⟨t', hstep', _ht'⟩ | ⟨v', mret', hret', he2, hσ2⟩ |
      ⟨f, hfault, _heq, _hm⟩
    · exfalso
      cases SStep_unique hret hstep'
    · have hveq : v = v' ∧ mret = mret' := by
        have heqo := SStep_unique hret hret'
        injection heqo with hv hm
        exact ⟨hv, hm⟩
      obtain ⟨hv, hm'⟩ := hveq
      rw [← hv] at he2
      rw [← hm'] at he2 hσ2
      have hσ2m : σ₂ = m := hσ2.trans hmret
      clear hσ2
      subst e₂
      subst σ₂
      subst κ
      subst eₜ
      imod Hclose with -
      iapply Iris.fupd_intro
      isimp
      isplitl
      · itrivial
      isplitl
      · itrivial
      isplitl
      · exact hnext
      · itrivial
    · exfalso
      cases SStep_unique hret hfault

private theorem twp_singleton_done {hlc : Iris.HasLC}
    [iG : Iris.IrisGS_gen hlc Expr IrisGF]
    (m : Mem) (Φ : SourceResult → IProp IrisGF)
    (hΦ : ⊢ Φ ⟨.int 1, m⟩) :
    ⊢ WP (Expr.done ⟨.int 1, m⟩) @ Iris.Stuckness.NotStuck ; ⊤ [{ r, Φ r }] := by
  have h := Iris.twp.value' (hlc := hlc) (Expr := Expr) (State := Mem)
    (Obs := Empty) (Val := SourceResult) (GF := IrisGF)
    (s := Iris.Stuckness.NotStuck) (E := ⊤)
    (v := (⟨.int 1, m⟩ : SourceResult)) (Φ := Φ)
  have hcoe : (Iris.ProgramLogic.ToVal.ofVal (⟨.int 1, m⟩ : SourceResult) : Expr) =
      Expr.done ⟨.int 1, m⟩ := rfl
  rw [← hcoe]
  exact hΦ.trans h

private noncomputable def twoStmtPost (m : Mem) : SourceResult → IProp IrisGF :=
  fun r => iprop(⌜r = ⟨.int 1, m⟩⌝)

private theorem twoStmt_WP {hlc : Iris.HasLC}
    [iG : Iris.IrisGS_gen hlc Expr IrisGF] {m : Mem}
    (hSI : ∀ σ ns obs nt,
      @Iris.stateInterp Mem Empty IrisGF
        (Iris.IrisGS_gen.toStateInterp (Expr := Expr) (Val := SourceResult)
          (self := iG))
        σ ns obs nt = iprop(⌜σ = m⌝))
    (args : List Val) :
    ⊢ WP (Expr.runningExpr (initState twoStmtFunc twoStmtProg args m))
        @ Iris.Stuckness.NotStuck ; ⊤ [{ twoStmtPost m }] := by
  let s0 : SState := initState twoStmtFunc twoStmtProg args m
  let s1 : SState :=
    ⟨Sealean.C.Source.bindParams [] args, m, twoStmtProg, .u64,
      .decl "x" .u64 (.num 0 .int),
      .seq (.seq (.assign (.var "x" .u64) (.num 1 .int))
            (.ret (some (.var "x" .u64)))) SCont.stop⟩
  let s2 : SState :=
    ⟨Env.update (Sealean.C.Source.bindParams [] args) "x" (.int 0), m,
      twoStmtProg, .u64,
      .seq (.assign (.var "x" .u64) (.num 1 .int))
            (.ret (some (.var "x" .u64))), SCont.stop⟩
  let s3 : SState :=
    ⟨Env.update (Sealean.C.Source.bindParams [] args) "x" (.int 0), m,
      twoStmtProg, .u64, .assign (.var "x" .u64) (.num 1 .int),
      .seq (.ret (some (.var "x" .u64))) SCont.stop⟩
  let s4 : SState :=
    ⟨Env.update (Env.update (Sealean.C.Source.bindParams [] args) "x" (.int 0))
        "x" (.int 1), m, twoStmtProg, .u64, .ret (some (.var "x" .u64)),
      SCont.stop⟩
  have h1 : SStep s0 (.step s1) := SStep.seqStep
  have h2 : SStep s1 (.step s2) :=
    SStep.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq
  have h3 : SStep s2 (.step s3) := SStep.seqStep
  have h4 : SStep s3 (.step s4) :=
    SStep.assignLocal (v := .int 1) (v' := .int 1) rfl rfl SResume.seq
  have h5 : SStep s4 (.ret (.int 1) m) :=
    SStep.retSome (v := .int 1) (v' := .int 1) rfl rfl
      (SResumeRet.stop (.int 1))
  have hbase : ⊢ WP (Expr.done ⟨.int 1, m⟩) @ Iris.Stuckness.NotStuck ; ⊤
      [{ twoStmtPost m }] := by
    refine twp_singleton_done (iG := iG) (hlc := hlc) m (twoStmtPost m) ?_
    exact Iris.BI.pure_intro rfl
  have hwp4 : ⊢ WP (Expr.runningExpr s4) @ Iris.Stuckness.NotStuck ; ⊤
      [{ twoStmtPost m }] :=
    twp_singleton_ret (iG := iG) (hlc := hlc) (m := m) hSI
      (s := s4) (hsm := rfl) (v := .int 1) (mret := m) h5 rfl hbase
  have hwp3 : ⊢ WP (Expr.runningExpr s3) @ Iris.Stuckness.NotStuck ; ⊤
      [{ twoStmtPost m }] :=
    twp_singleton_step (iG := iG) (hlc := hlc) (m := m) hSI
      (s := s3) (s' := s4) (hsm := rfl) (hs'm := rfl) h4 hwp4
  have hwp2 : ⊢ WP (Expr.runningExpr s2) @ Iris.Stuckness.NotStuck ; ⊤
      [{ twoStmtPost m }] :=
    twp_singleton_step (iG := iG) (hlc := hlc) (m := m) hSI
      (s := s2) (s' := s3) (hsm := rfl) (hs'm := rfl) h3 hwp3
  have hwp1 : ⊢ WP (Expr.runningExpr s1) @ Iris.Stuckness.NotStuck ; ⊤
      [{ twoStmtPost m }] :=
    twp_singleton_step (iG := iG) (hlc := hlc) (m := m) hSI
      (s := s1) (s' := s2) (hsm := rfl) (hs'm := rfl) h2 hwp2
  have hwp0 : ⊢ WP (Expr.runningExpr s0) @ Iris.Stuckness.NotStuck ; ⊤
      [{ twoStmtPost m }] :=
    twp_singleton_step (iG := iG) (hlc := hlc) (m := m) hSI
      (s := s0) (s' := s1) (hsm := rfl) (hs'm := rfl) h1 hwp1
  exact hwp0

theorem twoStmt_TWPFor (args : List Val) (m : Mem) :
    TWPFor IrisGF (Expr.initExpr twoStmtFunc twoStmtProg args) m
      (fun r => r = ⟨.int 1, m⟩) := by
  intro hlc
  iintro %Hinv
  iapply Iris.fupd_intro
  iexists (fun σ _ _ _ => iprop(⌜σ = m⌝)), (fun _ => iprop(True)),
    (fun _ _ _ _ => Iris.fupd_intro)
  dsimp only
  letI iG : Iris.IrisGS_gen hlc Expr IrisGF :=
    { stateInterp := fun σ _ _ _ => iprop(⌜σ = m⌝)
      invGS := Hinv
      numLatersPerStep := fun _ => 0
      forkPost := fun _ => iprop(True)
      stateInterp_mono := fun _ _ _ _ => Iris.fupd_intro }
  have hSI : ∀ σ ns obs nt,
      @Iris.stateInterp Mem Empty IrisGF
        (Iris.IrisGS_gen.toStateInterp (Expr := Expr) (Val := SourceResult)
          (self := iG))
        σ ns obs nt = iprop(⌜σ = m⌝) := fun _ _ _ _ => rfl
  isplitl
  · ipureintro; rfl
  · rw [Expr.initExpr_eq_runningExpr twoStmtFunc twoStmtProg args m]
    exact twoStmt_WP (iG := iG) (hlc := hlc) (m := m) hSI args

theorem twoStmt_Run_from_bridge (args : List Val) (m : Mem) :
    Compare.Run twoStmtProg "twoStmt" args m ⟨.int 1, m⟩ := by
  have hfn : twoStmtProg.lookup "twoStmt" = some twoStmtFunc := rfl
  obtain ⟨r, hrun, hr⟩ :=
    run_of_TWPFor (GF := IrisGF) hfn (twoStmt_TWPFor args m)
  subst hr
  exact hrun

theorem twoStmt_Verified_from_bridge :
    Compare.Verified twoStmtProg "twoStmt"
      { pre := fun args m => args = [] ∧ m = Mem.empty
        post := fun _ _ _ _ => True
        footprint := Sealean.Contracts.Footprint.empty
        faults := []
        assumptions := [] } := by
  have hfn : twoStmtProg.lookup "twoStmt" = some twoStmtFunc := rfl
  refine verified_of_TWPFor (GF := IrisGF) (f := twoStmtFunc) hfn rfl rfl ?_
  intro args m _hpre
  refine TWPFor.mono (twoStmt_TWPFor args m) ?_
  intro r hr
  subst hr
  exact ⟨trivial, WithinFootprint.refl m Sealean.Contracts.Footprint.empty⟩

theorem unresolved_not_adequate :
    ¬ ∃ Q : SourceResult → Mem → Prop,
      Iris.ProgramLogic.adequate Iris.Stuckness.NotStuck
        (Expr.initExpr unresolvedFunc unresolvedProg []) Mem.empty Q := by
  rintro ⟨Q, had⟩
  have hreach := unresolved_faulted_star
  rw [← Expr.initExpr_eq_runningExpr unresolvedFunc unresolvedProg [] Mem.empty] at hreach
  have hns : Iris.ProgramLogic.PrimStep.NotStuck
      (Expr.faulted .unboundVariable, Mem.empty) :=
    had.adequate_not_stuck [Expr.faulted .unboundVariable] Mem.empty
      (Expr.faulted .unboundVariable) rfl hreach (by simp)
  exact faulted_notStuck .unboundVariable Mem.empty hns

theorem unresolved_not_TWPFor {GF : BundledGFunctors} [Iris.InvGpreS GF]
    {φ : SourceResult → Prop} :
    ¬ TWPFor GF (Expr.initExpr unresolvedFunc unresolvedProg []) Mem.empty φ := by
  intro h
  exact unresolved_not_adequate
    ⟨fun r _ => φ r, adequate_of_TWPFor h⟩

theorem unresolved_no_Run :
    ¬ ∃ r : SourceResult, Compare.Run unresolvedProg "unresolved" [] Mem.empty r := by
  rintro ⟨r, hrun⟩
  obtain ⟨_, hall⟩ := hrun
  obtain ⟨f, hlookup, _, _, hnoflt, _⟩ := hall
  have hf : f = unresolvedFunc := by
    have hl : unresolvedProg.lookup "unresolved" = some unresolvedFunc := rfl
    rw [hl] at hlookup
    exact (Option.some.inj hlookup).symm
  subst hf
  exact hnoflt .unboundVariable source_step_inhabited.2

theorem stuckRet_not_adequate :
    ¬ ∃ Q : SourceResult → Mem → Prop,
      Iris.ProgramLogic.adequate Iris.Stuckness.NotStuck
        (Expr.initExpr stuckRetFunc stuckRetProg []) Mem.empty Q := by
  rintro ⟨Q, had⟩
  have hreach : Relation.ReflTransGen Iris.ProgramLogic.Language.ErasedStep
      ([Expr.initExpr stuckRetFunc stuckRetProg []], Mem.empty)
      ([Expr.initExpr stuckRetFunc stuckRetProg []], Mem.empty) :=
    Relation.ReflTransGen.refl
  have hns : Iris.ProgramLogic.PrimStep.NotStuck
      (Expr.initExpr stuckRetFunc stuckRetProg [], Mem.empty) :=
    had.adequate_not_stuck [Expr.initExpr stuckRetFunc stuckRetProg []] Mem.empty
      (Expr.initExpr stuckRetFunc stuckRetProg []) rfl hreach (by simp)
  rw [Expr.initExpr_eq_runningExpr stuckRetFunc stuckRetProg [] Mem.empty] at hns
  exact (Iris.ProgramLogic.Language.not_not_suck.mpr (stuckRet_stuck Mem.empty)) hns

theorem stuckRet_not_TWPFor {GF : BundledGFunctors} [Iris.InvGpreS GF]
    {φ : SourceResult → Prop} :
    ¬ TWPFor GF (Expr.initExpr stuckRetFunc stuckRetProg []) Mem.empty φ := by
  intro h
  exact stuckRet_not_adequate
    ⟨fun r _ => φ r, adequate_of_TWPFor h⟩

theorem stuckRet_no_Run :
    ¬ ∃ r : SourceResult, Compare.Run stuckRetProg "stuckRet" [] Mem.empty r := by
  rintro ⟨r, hrun⟩
  obtain ⟨hcr, _⟩ := hrun
  obtain ⟨f, hlookup, hhalts⟩ := hcr
  have hf : f = stuckRetFunc := by
    have hl : stuckRetProg.lookup "stuckRet" = some stuckRetFunc := rfl
    rw [hl] at hlookup
    exact (Option.some.inj hlookup).symm
  subst hf
  exact stuckRet_not_halts Mem.empty (.ret r.v r.mem) hhalts

theorem spin_not_TWPFor {GF : BundledGFunctors} [Iris.InvGpreS GF]
    {φ : SourceResult → Prop} :
    ¬ TWPFor GF (Expr.initExpr spinFunc spinProg []) Mem.empty φ := by
  intro h
  have hSN := stronglyNormalizing_of_TWPFor h
  rw [Expr.initExpr_eq_runningExpr spinFunc spinProg [] Mem.empty] at hSN
  exact spin_not_stronglyNormalizing hSN

theorem spin_no_Run :
    ¬ ∃ r : SourceResult, Compare.Run spinProg "spin" [] Mem.empty r := by
  rintro ⟨r, hrun⟩
  obtain ⟨hcr, _⟩ := hrun
  obtain ⟨f, hlookup, hhalts⟩ := hcr
  have hf : f = spinFunc := by
    have hl : spinProg.lookup "spin" = some spinFunc := rfl
    rw [hl] at hlookup
    exact (Option.some.inj hlookup).symm
  subst hf
  exact spin_not_halts hhalts

end Compare.Iris
