import Compare.Iris.SpecMachine
import Compare.Iris.Language
import Compare.Iris.Adequacy
import Compare.Iris.StateInterp
import Compare.Iris.TWP
import Compare.Iris.Loop
import Compare.Iris.Examples.W0
import Compare.Iris.Examples.W1
import Compare.Shared.Statements
import Compare.Shared.LowLevel
import Compare.Shared.Workloads
import Compare.Shared.SourceBinding
import Sealean.C.Source.Exec
import Sealean.C.Source.Fragment
import Sealean.C.Source.SourceRun
import Sealean.Contracts.Footprint
import Sealean.Contracts.Assertion
import Sealean.External.Compose

namespace Compare.Iris

open Sealean Sealean.C.Source Sealean.Contracts Sealean.External
open Compare
open _root_.Iris _root_.Iris.BI _root_.Iris.Std _root_.Iris.Std.PartialMap
  _root_.Auth _root_.FromMathlib

private theorem run_of_halts {p : Program} {entry : String} {args : List Val}
    {m : Mem} {r0 r : SourceResult} {f : SFunc}
    (hlookup : p.lookup entry = some f) (hrun : Compare.Run p entry args m r0)
    (hhalts : SHaltsTo (initState f p args m) (.ret r.v r.mem)) :
    Compare.Run p entry args m r := by
  have hcr0 := hrun.1
  obtain ⟨f0, hcr0body⟩ := hcr0
  obtain ⟨hlookup0, hhalts0⟩ := hcr0body
  have hf0 : f0 = f := by
    rw [hlookup] at hlookup0
    exact (Option.some.inj hlookup0).symm
  rw [hf0] at hhalts0
  have heq := SHaltsTo_deterministic hhalts0 hhalts
  injection heq with hv hm
  rcases r with ⟨rv, rm⟩
  rcases r0 with ⟨r0v, r0m⟩
  have hv' : rv = r0v := hv.symm
  have hm' : rm = r0m := hm.symm
  rw [hv', hm']
  exact hrun

private theorem w1_post_val {D : W1Placement} {args : List Val} {m m' : Mem}
    {v : Val} (h : (w1Contract D).post args m v m') : v = .undef := by
  unfold w1Contract at h
  dsimp only at h
  split at h
  · obtain ⟨_x, _y, _h1, _h2, _h3, _h4, hv⟩ := h
    exact hv
  · exact h.elim

private theorem twoStmt_lookup_local :
    twoStmtProg.lookup "twoStmt" = some twoStmtFunc := by
  decide

/-! ## Relational trace and adequacy -/

inductive RelTrace (M : SpecMachine) (Ψ : SourceResult → SourceResult → Prop) :
    SState → RightToken M → Prop where
  | ret {sL : SState} {tok : RightToken M} {rL rR : SourceResult}
      (hL : SHaltsTo sL (.ret rL.v rL.mem))
      (hR : SHaltsTo tok.config.state (.ret rR.v rR.mem))
      (hΨ : Ψ rL rR) : RelTrace M Ψ sL tok
  | leftStep {sL sL' : SState} {tok : RightToken M}
      (h : RelTrace M Ψ sL' tok) (hstep : SStep sL (.step sL')) :
      RelTrace M Ψ sL tok
  | rightAdvance {sL : SState} {tok tok' : RightToken M}
      (h : RelTrace M Ψ sL tok') (hadv : RightAdvance tok tok') :
      RelTrace M Ψ sL tok

theorem relTrace_adequacy {M : SpecMachine} {Ψ : SourceResult → SourceResult → Prop}
    {sL : SState} {tok : RightToken M} (h : RelTrace M Ψ sL tok) :
    ∃ rL rR : SourceResult,
      SHaltsTo sL (.ret rL.v rL.mem) ∧
        SHaltsTo tok.initial (.ret rR.v rR.mem) ∧ Ψ rL rR := by
  induction h with
  | @ret sL tok rL rR hL hR hΨ =>
      exact ⟨rL, rR, hL, tok.reach.shaltsTo hR, hΨ⟩
  | @leftStep sL sL' tok _ hstep ih =>
      obtain ⟨rL, rR, hL, hR, hΨ⟩ := ih
      exact ⟨rL, rR, SHaltsTo.step_prepend hstep hL, hR, hΨ⟩
  | @rightAdvance sL tok tok' _ hadv ih =>
      obtain ⟨rL, rR, hL, hR, hΨ⟩ := ih
      exact ⟨rL, rR, hL, hadv.same_initial ▸ hR, hΨ⟩

/-! ## Rule schemas: return, left step, and right advances -/

theorem relTrace_return {M : SpecMachine} {Ψ : SourceResult → SourceResult → Prop}
    {sL : SState} {tok : RightToken M} {rL rR : SourceResult}
    (hL : SHaltsTo sL (.ret rL.v rL.mem))
    (hR : SHaltsTo tok.config.state (.ret rR.v rR.mem))
    (hΨ : Ψ rL rR) : RelTrace M Ψ sL tok := by
  exact RelTrace.ret hL hR hΨ

theorem relTrace_left_step {M : SpecMachine} {Ψ : SourceResult → SourceResult → Prop}
    {sL sL' : SState} {tok : RightToken M}
    (h : RelTrace M Ψ sL' tok) (hstep : SStep sL (.step sL')) :
    RelTrace M Ψ sL tok := by
  exact RelTrace.leftStep h hstep

theorem relTrace_right_steps {M : SpecMachine} {Ψ : SourceResult → SourceResult → Prop}
    {sL : SState} {tok tok' : RightToken M}
    (h : RelTrace M Ψ sL tok') (hadv : RightAdvance tok tok') :
    RelTrace M Ψ sL tok := by
  exact RelTrace.rightAdvance h hadv

theorem relTrace_right_zero {M : SpecMachine} {Ψ : SourceResult → SourceResult → Prop}
    {sL : SState} {tok : RightToken M} (h : RelTrace M Ψ sL tok) :
    RelTrace M Ψ sL tok := by
  exact relTrace_right_steps h (RightAdvance.zero tok)

/-! ## Relational framing with access confinement and third resource -/

inductive RelTraceF (M : SpecMachine) (F : Footprint)
    (Ψ : SourceResult → SourceResult → Prop) :
    SState → RightToken M → Prop where
  | ret {sL : SState} {tok : RightToken M} {rL rR : SourceResult}
      (hL : SStep sL (.ret rL.v rL.mem))
      (hR : SStep tok.config.state (.ret rR.v rR.mem))
      (hΨ : Ψ rL rR) : RelTraceF M F Ψ sL tok
  | leftStep {sL sL' : SState} {tok : RightToken M}
      (h : RelTraceF M F Ψ sL' tok)
      (hacc : StepAccess sL (.step sL'))
      (hmeta : BlockShapeAgree sL.mem sL'.mem)
      (hdisj : hacc.writes.Disjoint F) : RelTraceF M F Ψ sL tok
  | rightAdvance {sL : SState} {tok tok' : RightToken M}
      (h : RelTraceF M F Ψ sL tok')
      (hadv : RightAdvance tok tok')
      (hdisj : hadv.writes.Disjoint F) : RelTraceF M F Ψ sL tok

theorem relTraceF_toRelTrace {M : SpecMachine} {F : Footprint}
    {Ψ : SourceResult → SourceResult → Prop} {sL : SState} {tok : RightToken M}
    (h : RelTraceF M F Ψ sL tok) : RelTrace M Ψ sL tok := by
  induction h with
  | @ret sL tok rL rR hL hR hΨ =>
      exact RelTrace.ret (rL := rL) (rR := rR)
        (SHaltsTo.ret (SRunN.ret hL)) (SHaltsTo.ret (SRunN.ret hR)) hΨ
  | @leftStep sL sL' tok _ hacc _hmeta _hdisj ih =>
      exact RelTrace.leftStep ih hacc.step
  | @rightAdvance sL tok tok' _ hadv _hdisj ih =>
      exact RelTrace.rightAdvance ih hadv

theorem relTraceF_frame {M : SpecMachine} {F : Footprint}
    {Ψ : SourceResult → SourceResult → Prop} {sL : SState} {tok : RightToken M}
    {P : Mem → Prop} (h : RelTraceF M F Ψ sL tok) (hP : FramedOn P F)
    (hpre : P sL.mem ∧ P tok.config.state.mem) :
    RelTrace M (fun rL rR => Ψ rL rR ∧ P rL.mem ∧ P rR.mem) sL tok := by
  revert hpre
  induction h with
  | @ret sL tok rL rR hL hR hΨ =>
      intro hpre
      have hLm : rL.mem = sL.mem := SStep.ret_mem hL
      have hRm : rR.mem = tok.config.state.mem := SStep.ret_mem hR
      refine RelTrace.ret (rL := rL) (rR := rR)
        (SHaltsTo.ret (SRunN.ret hL)) (SHaltsTo.ret (SRunN.ret hR)) ⟨hΨ, ?_⟩
      exact ⟨by rw [hLm]; exact hpre.1, by rw [hRm]; exact hpre.2⟩
  | @leftStep sL sL' tok _ hacc hmeta hdisj ih =>
      intro hpre
      have hwf : WithinFootprint sL.mem sL'.mem hacc.writes :=
        stepAccess_withinFootprint hacc hmeta
      have hP' : P sL'.mem := FramedOn.of_withinFootprint hP hdisj hwf hpre.1
      have hrec := ih ⟨hP', hpre.2⟩
      exact RelTrace.leftStep hrec hacc.step
  | @rightAdvance sL tok tok' _ hadv hdisj ih =>
      intro hpre
      have hP' : P tok'.config.state.mem :=
        FramedOn.of_withinFootprint hP hdisj hadv.within hpre.2
      have hrec := ih ⟨hpre.1, hP'⟩
      exact RelTrace.rightAdvance hrec hadv

theorem paired_step_frame {P₁ P₂ : Mem → Prop} {F : Footprint}
    {sL sL' sR sR' : SState} (hP₁ : FramedOn P₁ F) (hP₂ : FramedOn P₂ F)
    (haccL : StepAccess sL (.step sL')) (haccR : StepAccess sR (.step sR'))
    (hdisjL : haccL.writes.Disjoint F) (hdisjR : haccR.writes.Disjoint F)
    (hmetaL : sL'.mem.next = sL.mem.next ∧ BlockShapeAgree sL.mem sL'.mem)
    (hmetaR : sR'.mem.next = sR.mem.next ∧ BlockShapeAgree sR.mem sR'.mem)
    (hpre : P₁ sL.mem ∧ P₂ sR.mem) : P₁ sL'.mem ∧ P₂ sR'.mem := by
  have hwfL := stepAccess_withinFootprint haccL hmetaL.2
  have hwfR := stepAccess_withinFootprint haccR hmetaR.2
  exact ⟨FramedOn.of_withinFootprint hP₁ hdisjL hwfL hpre.1,
    FramedOn.of_withinFootprint hP₂ hdisjR hwfR hpre.2⟩

theorem rel_frame_third_resource {P₁ P₂ P₃ : Mem → Prop}
    {F priv₁ pub₁ priv₂ pub₂ : Footprint} {snap₁ σ₁ snap₂ σ₂ : Mem}
    (hshape₁ : HeapShape2 priv₁ pub₁ snap₁ σ₁)
    (hshape₂ : HeapShape2 priv₂ pub₂ snap₂ σ₂)
    (hF₁ : F.Disjoint priv₁) (hF₁pub : F.Disjoint pub₁)
    (hF₂ : F.Disjoint priv₂) (hF₂pub : F.Disjoint pub₂)
    (hP₁ : FramedOn P₁ F) (hP₂ : FramedOn P₂ F) (hP₃ : FramedOn P₃ F) :
    (P₁ snap₁ ∧ P₂ snap₂ ∧ P₃ snap₁) → (P₁ σ₁ ∧ P₂ σ₂ ∧ P₃ σ₁) := by
  intro h
  obtain ⟨h1, hrest⟩ := h
  obtain ⟨h2, h3⟩ := hrest
  have h12 := third_resource_preserved_pair hshape₁ hshape₂
    hF₁ hF₁pub hF₂ hF₂pub hP₁ hP₂ ⟨h1, h2⟩
  have h3' := third_resource_preserved hshape₁ hF₁ hF₁pub hP₃ h3
  exact ⟨h12.1, h12.2, h3'⟩

/-! ## Sequencing across source continuation boundaries -/

def stepAccess_seq_step (env : Env) (m : Mem) (p : Program) (retTy : STy)
    (a b : SStmt) (k : SCont) :
    StepAccess ⟨env, m, p, retTy, .seq a b, k⟩
      (.step ⟨env, m, p, retTy, a, .seq b k⟩) := by
  refine
    { reads := Footprint.empty
      writes := Footprint.empty
      step := SStep.seqStep
      read_step := ?_ }
  intro m' hagree
  refine ⟨.step ⟨env, m', p, retTy, a, .seq b k⟩, SStep.seqStep, ?_⟩
  dsimp only [OutcomeTransport]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact hagree.1.symm
  · exact hagree.2.1
  · intro l _
    rfl
  · intro l _
    rfl
  · intro l hl
    exact (Footprint.mem_empty l hl).elim

def stepAccess_skip_seq (env : Env) (m : Mem) (p : Program) (retTy : STy)
    (b : SStmt) (k : SCont) :
    StepAccess ⟨env, m, p, retTy, .skip, .seq b k⟩
      (.step ⟨env, m, p, retTy, b, k⟩) := by
  refine
    { reads := Footprint.empty
      writes := Footprint.empty
      step := SStep.skipStep SResume.seq
      read_step := ?_ }
  intro m' hagree
  refine ⟨.step ⟨env, m', p, retTy, b, k⟩, SStep.skipStep SResume.seq, ?_⟩
  dsimp only [OutcomeTransport]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact hagree.1.symm
  · exact hagree.2.1
  · intro l _
    rfl
  · intro l _
    rfl
  · intro l hl
    exact (Footprint.mem_empty l hl).elim

theorem relTrace_seq_left {M : SpecMachine} {Ψ : SourceResult → SourceResult → Prop}
    {env : Env} {m : Mem} {p : Program} {retTy : STy} {a b : SStmt} {k : SCont}
    {tok : RightToken M}
    (h : RelTrace M Ψ ⟨env, m, p, retTy, a, .seq b k⟩ tok) :
    RelTrace M Ψ ⟨env, m, p, retTy, .seq a b, k⟩ tok := by
  exact RelTrace.leftStep h SStep.seqStep

theorem relTrace_skip_seq {M : SpecMachine} {Ψ : SourceResult → SourceResult → Prop}
    {env : Env} {m : Mem} {p : Program} {retTy : STy} {b : SStmt} {k : SCont}
    {tok : RightToken M}
    (h : RelTrace M Ψ ⟨env, m, p, retTy, b, k⟩ tok) :
    RelTrace M Ψ ⟨env, m, p, retTy, .skip, .seq b k⟩ tok := by
  exact RelTrace.leftStep h (SStep.skipStep SResume.seq)

/-! ## The refinement judgment -/

def Refines (L R : Program) (left right : String)
    (Rin : List Val → Mem → List Val → Mem → Prop)
    (Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop) : Prop :=
  ∃ (fL fR : SFunc) (hLlookup : L.lookup left = some fL)
      (hRlookup : R.lookup right = some fR),
    (∀ a m b n, Rin a m b n → ∃ r, Compare.Run L left a m r) ∧
      (∀ a m b n, Rin a m b n → ∃ t, Compare.Run R right b n t) ∧
        ∀ a m b n, Rin a m b n →
          let M : SpecMachine := { prog := R, entry := right };
          let tok0 : RightToken M := rightInit M fR b n hRlookup;
          let sL : SState := initState fL L a m;
          (MemIdentity.mk .left sL.mem).Distinct tok0.ident ∧
            tok0.config.state = initState fR R b n ∧
            tok0.config.owned = Footprint.empty ∧
            RelTrace M (fun rL rR => Ψ a m b n rL rR) sL tok0

private theorem refines_decomp {L R : Program} {left right : String}
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop}
    (h : Refines L R left right Rin Ψ) :
    ∃ (fL fR : SFunc) (_hLlookup : L.lookup left = some fL)
      (_hRlookup : R.lookup right = some fR),
      (∀ a m b n, Rin a m b n →
        ∃ r t : SourceResult,
          Compare.Run L left a m r ∧ Compare.Run R right b n t ∧
          Ψ a m b n r t ∧
          SHaltsTo (initState fR R b n) (.ret t.v t.mem)) := by
  obtain ⟨fL, fR, hLlookup, hRlookup, hbody⟩ := h
  obtain ⟨htotL, hbody2⟩ := hbody
  obtain ⟨htotR, hmain⟩ := hbody2
  refine ⟨fL, fR, hLlookup, hRlookup, ?_⟩
  intro a m b n hrin
  obtain ⟨r0, hrunL⟩ := htotL a m b n hrin
  obtain ⟨t0, hrunR⟩ := htotR a m b n hrin
  obtain ⟨_hd, hbody3⟩ := hmain a m b n hrin
  obtain ⟨_hstate, hbody4⟩ := hbody3
  obtain ⟨_howned, htrace⟩ := hbody4
  obtain ⟨rL, rR, hLhalt, hRhalt, hΨ⟩ := relTrace_adequacy htrace
  refine ⟨rL, rR, ?_, ?_, hΨ, hRhalt⟩
  · exact run_of_halts hLlookup hrunL hLhalt
  · exact run_of_halts hRlookup hrunR hRhalt

/-! ## Initialization at the related right input -/

theorem refines_paired_init {L R : Program} {left right : String}
    {fL fR : SFunc} {a : List Val} {m : Mem} {b : List Val} {n : Mem}
    (hLlookup : L.lookup left = some fL) (hRlookup : R.lookup right = some fR) :
    let M : SpecMachine := { prog := R, entry := right };
    let tok0 : RightToken M := rightInit M fR b n hRlookup;
    (MemIdentity.mk .left (initState fL L a m).mem).Distinct tok0.ident ∧
      tok0.config.state = initState fR R b n ∧
      tok0.config.owned = Footprint.empty ∧
      RightReachFrom tok0.initial tok0.config.state := by
  have _ := hLlookup
  dsimp only
  refine ⟨?_, rfl, rfl, ?_⟩
  · exact distinct_left_right _ _
  · exact RightReachFrom.refl

/-! ## Generic lifting from unary functional specifications -/

theorem verified_run {p : Program} {entry : String} {c : SequentialContract}
    (h : Compare.Verified p entry c) {args : List Val} {m : Mem}
    (hpre : c.pre args m) :
    ∃ r : SourceResult, Compare.Run p entry args m r ∧ c.post args m r.v r.mem := by
  obtain ⟨r, hsat⟩ := Verified.satisfies h args m hpre
  obtain ⟨hcr, hsat2⟩ := hsat
  obtain ⟨hpost, _⟩ := hsat2
  obtain ⟨r', hrun'⟩ :=
    SingleThreadTheorem.iff_run.mp (Verified.toSingleThreadTheorem h) args m hpre
  have hmax' := hrun'.2
  obtain ⟨f, hcrbody⟩ := hcr
  obtain ⟨hlookup, hhalts⟩ := hcrbody
  obtain ⟨f'', hmaxbody⟩ := hmax'
  obtain ⟨hlookup'', hmaxbody2⟩ := hmaxbody
  obtain ⟨hhalts'', hmaxbody3⟩ := hmaxbody2
  obtain ⟨huniq, _⟩ := hmaxbody3
  have hf'' : f'' = f := by
    rw [hlookup] at hlookup''
    exact (Option.some.inj hlookup'').symm
  rw [hf''] at huniq
  obtain ⟨hv, hm⟩ := huniq r.v r.mem hhalts
  refine ⟨r', hrun', ?_⟩
  rw [← hv, ← hm]
  exact hpost

structure UnarySpec where
  pre : List Val → Mem → Prop
  post : List Val → Mem → SourceResult → Prop

def UnarySpec.RealizedBy (S : UnarySpec) (p : Program) (entry : String) : Prop :=
  (∃ f, p.lookup entry = some f) ∧
    ∀ args m, S.pre args m →
      ∃ r, Compare.Run p entry args m r ∧ S.post args m r

private theorem w1_realized_one (D : W1Placement) :
    UnarySpec.RealizedBy
      { pre := (w1Contract D).pre
        post := fun args m r => (w1Contract D).post args m r.v r.mem }
      w1Prog "transfer_one" := by
  refine ⟨⟨w1OneFunc, w1_one_lookup⟩, ?_⟩
  intro args m hpre
  obtain ⟨r, hrun, hpost⟩ := verified_run (w1_one_verified D) hpre
  exact ⟨r, hrun, hpost⟩

private theorem w1_realized_two (D : W1Placement) :
    UnarySpec.RealizedBy
      { pre := (w1Contract D).pre
        post := fun args m r => (w1Contract D).post args m r.v r.mem }
      w1Prog "transfer_two" := by
  refine ⟨⟨w1TwoFunc, w1_two_lookup⟩, ?_⟩
  intro args m hpre
  obtain ⟨r, hrun, hpost⟩ := verified_run (w1_two_verified D) hpre
  exact ⟨r, hrun, hpost⟩

theorem unary_lifting_refines {L R : Program} {left right : String}
    {SL SR : UnarySpec} (hL : SL.RealizedBy L left) (hR : SR.RealizedBy R right)
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop}
    (hpre : ∀ a m b n, Rin a m b n → SL.pre a m ∧ SR.pre b n)
    (hpost : ∀ a m b n r t, SL.post a m r → SR.post b n t → Ψ a m b n r t) :
    Refines L R left right Rin Ψ := by
  obtain ⟨hLexists, hLtot⟩ := hL
  obtain ⟨hRexists, hRtot⟩ := hR
  obtain ⟨fL, hLlookup⟩ := hLexists
  obtain ⟨fR, hRlookup⟩ := hRexists
  refine ⟨fL, fR, hLlookup, hRlookup, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a m b n hrin
    obtain ⟨hLa, _⟩ := hpre a m b n hrin
    obtain ⟨r, hrun, _⟩ := hLtot a m hLa
    exact ⟨r, hrun⟩
  · intro a m b n hrin
    obtain ⟨_, hRb⟩ := hpre a m b n hrin
    obtain ⟨t, hrun, _⟩ := hRtot b n hRb
    exact ⟨t, hrun⟩
  · intro a m b n hrin
    obtain ⟨hLa, hRb⟩ := hpre a m b n hrin
    obtain ⟨r, hrunL, hpostL⟩ := hLtot a m hLa
    obtain ⟨t, hrunR, hpostR⟩ := hRtot b n hRb
    obtain ⟨fL', hcrL⟩ := hrunL.1
    obtain ⟨hlookupL, hhaltsL⟩ := hcrL
    have hfL' : fL' = fL := by
      rw [hLlookup] at hlookupL
      exact (Option.some.inj hlookupL).symm
    rw [hfL'] at hhaltsL
    obtain ⟨fR', hcrR⟩ := hrunR.1
    obtain ⟨hlookupR, hhaltsR⟩ := hcrR
    have hfR' : fR' = fR := by
      rw [hRlookup] at hlookupR
      exact (Option.some.inj hlookupR).symm
    rw [hfR'] at hhaltsR
    dsimp only
    refine ⟨distinct_left_right _ _, rfl, rfl, ?_⟩
    exact RelTrace.ret (rL := r) (rR := t) hhaltsL hhaltsR
      (hpost a m b n r t hpostL hpostR)

theorem unary_lifting_compare {L R : Program} {left right : String}
    {SL SR : UnarySpec} (hL : SL.RealizedBy L left) (hR : SR.RealizedBy R right)
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop}
    (hpre : ∀ a m b n, Rin a m b n → SL.pre a m ∧ SR.pre b n)
    (hpost : ∀ a m b n r t, SL.post a m r → SR.post b n t → Ψ a m b n r t) :
    ∀ a m b n, Rin a m b n →
      ∃ r t, Compare.Run L left a m r ∧ Compare.Run R right b n t ∧
        Ψ a m b n r t := by
  obtain ⟨hLexists, hLtot⟩ := hL
  obtain ⟨hRexists, hRtot⟩ := hR
  intro a m b n hrin
  obtain ⟨hLa, hRb⟩ := hpre a m b n hrin
  obtain ⟨r, hrunL, hpostL⟩ := hLtot a m hLa
  obtain ⟨t, hrunR, hpostR⟩ := hRtot b n hRb
  exact ⟨r, t, hrunL, hrunR, hpost a m b n r t hpostL hpostR⟩

/-! ## Abstract operation call -/

structure AbstractOp where
  name : String
  pre : List Val → Mem → Prop
  post : List Val → Mem → SourceResult → Prop

def AbstractOp.RealizedBy (op : AbstractOp) (p : Program) (entry : String) : Prop :=
  (∃ f, p.lookup entry = some f) ∧
    ∀ args m, op.pre args m →
      ∃ r, Compare.Run p entry args m r ∧ op.post args m r

def contractOp (c : SequentialContract) : AbstractOp :=
  { name := "", pre := c.pre, post := fun args m r => c.post args m r.v r.mem }

theorem verified_realizes_op {p : Program} {entry : String}
    {c : SequentialContract} (h : Compare.Verified p entry c)
    (hlookup : ∃ f, p.lookup entry = some f) :
    (contractOp c).RealizedBy p entry := by
  refine ⟨hlookup, ?_⟩
  intro args m hpre
  obtain ⟨r, hrun, hpost⟩ := verified_run h hpre
  exact ⟨r, hrun, hpost⟩

theorem abstract_operation_rule {L R : Program} {left right : String}
    {op : AbstractOp} (hL : op.RealizedBy L left) (hR : op.RealizedBy R right)
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop}
    (hpre : ∀ a m b n, Rin a m b n → op.pre a m ∧ op.pre b n)
    (hrel : ∀ a m b n r t, op.post a m r → op.post b n t → Ψ a m b n r t) :
    Refines L R left right Rin Ψ := by
  obtain ⟨hLexists, hLtot⟩ := hL
  obtain ⟨hRexists, hRtot⟩ := hR
  obtain ⟨fL, hLlookup⟩ := hLexists
  obtain ⟨fR, hRlookup⟩ := hRexists
  refine ⟨fL, fR, hLlookup, hRlookup, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a m b n hrin
    obtain ⟨hLa, _⟩ := hpre a m b n hrin
    obtain ⟨r, hrun, _⟩ := hLtot a m hLa
    exact ⟨r, hrun⟩
  · intro a m b n hrin
    obtain ⟨_, hRb⟩ := hpre a m b n hrin
    obtain ⟨t, hrun, _⟩ := hRtot b n hRb
    exact ⟨t, hrun⟩
  · intro a m b n hrin
    obtain ⟨hLa, hRb⟩ := hpre a m b n hrin
    obtain ⟨r, hrunL, hpostL⟩ := hLtot a m hLa
    obtain ⟨t, hrunR, hpostR⟩ := hRtot b n hRb
    obtain ⟨fL', hcrL⟩ := hrunL.1
    obtain ⟨hlookupL, hhaltsL⟩ := hcrL
    have hfL' : fL' = fL := by
      rw [hLlookup] at hlookupL
      exact (Option.some.inj hlookupL).symm
    rw [hfL'] at hhaltsL
    obtain ⟨fR', hcrR⟩ := hrunR.1
    obtain ⟨hlookupR, hhaltsR⟩ := hcrR
    have hfR' : fR' = fR := by
      rw [hRlookup] at hlookupR
      exact (Option.some.inj hlookupR).symm
    rw [hfR'] at hhaltsR
    dsimp only
    refine ⟨distinct_left_right _ _, rfl, rfl, ?_⟩
    exact RelTrace.ret (rL := r) (rR := t) hhaltsL hhaltsR
      (hrel a m b n r t hpostL hpostR)

theorem w0_abstract_call (D : W0Placement) :
    Refines w0Prog w0Prog "w0" "w0"
      (fun a m b n => (w0Contract D).pre a m ∧ (w0Contract D).pre b n)
      (fun a m b n r t =>
        (w0Contract D).post a m r.v r.mem ∧ (w0Contract D).post b n t.v t.mem) := by
  refine abstract_operation_rule (op := contractOp (w0Contract D))
    (verified_realizes_op (w0_verified D) ⟨w0Entry, w0_lookup⟩)
    (verified_realizes_op (w0_verified D) ⟨w0Entry, w0_lookup⟩) ?_ ?_
  · intro a m b n hpre
    exact hpre
  · intro a m b n r t hpostL hpostR
    exact ⟨hpostL, hpostR⟩

theorem w1_abstract_call (D : W1Placement) :
    Refines w1Prog w1Prog "transfer_one" "transfer_two"
      (fun a m b n => (w1Contract D).pre a m ∧ (w1Contract D).pre b n)
      (fun a m b n r t =>
        (w1Contract D).post a m r.v r.mem ∧ (w1Contract D).post b n t.v t.mem ∧
          r.v = t.v) := by
  refine abstract_operation_rule (op := contractOp (w1Contract D))
    (verified_realizes_op (w1_one_verified D) ⟨w1OneFunc, w1_one_lookup⟩)
    (verified_realizes_op (w1_two_verified D) ⟨w1TwoFunc, w1_two_lookup⟩) ?_ ?_
  · intro a m b n hpre
    exact hpre
  · intro a m b n r t hpostL hpostR
    exact ⟨hpostL, hpostR, (w1_post_val hpostL).trans (w1_post_val hpostR).symm⟩

/-! ## Client compatibility -/

structure ClientSpec where
  pre : List Val → Mem → List Val → Mem → Prop
  post : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop
  invariant : Mem → Mem → Prop
  rank : Mem → Mem → Nat
  failure : SourceResult → SourceResult → Prop

theorem client_compatibility {L R : Program} {left right : String}
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop}
    (h : Refines L R left right Rin Ψ) (C : ClientSpec)
    (hpre : ∀ a m b n, C.pre a m b n → Rin a m b n)
    (hpost : ∀ a m b n r t, Ψ a m b n r t → C.post a m b n r t)
    (hInv : ∀ a m b n r t, C.post a m b n r t → C.invariant r.mem t.mem)
    (hRank : ∀ a m b n r t, C.post a m b n r t → C.rank r.mem t.mem = 0)
    (hFail : ∀ a m b n r t, C.post a m b n r t → C.failure r t) :
    ∀ a m b n, C.pre a m b n →
      ∃ r t, Compare.Run L left a m r ∧ Compare.Run R right b n t ∧
        C.post a m b n r t ∧ C.invariant r.mem t.mem ∧
        C.rank r.mem t.mem = 0 ∧ C.failure r t := by
  intro a m b n hCpre
  obtain ⟨_, _, _, _, hprop⟩ := refines_decomp h
  obtain ⟨r, t, hrunL, hrunR, hΨ, _⟩ := hprop a m b n (hpre a m b n hCpre)
  have hpost' : C.post a m b n r t := hpost a m b n r t hΨ
  exact ⟨r, t, hrunL, hrunR, hpost',
    hInv a m b n r t hpost', hRank a m b n r t hpost', hFail a m b n r t hpost'⟩

theorem w1_client_compatibility (D₁ D₂ : W1Placement) :
    ∀ a m b n, (w1Contract D₁).pre a m ∧ (w1Contract D₂).pre b n →
      ∃ r t, Compare.Run w1Prog "transfer_one" a m r ∧
        Compare.Run w1Prog "transfer_two" b n t ∧
        (w1Contract D₁).post a m r.v r.mem ∧
        (w1Contract D₂).post b n t.v t.mem ∧ r.v = t.v := by
  exact unary_lifting_compare
    (L := w1Prog) (R := w1Prog) (left := "transfer_one") (right := "transfer_two")
    (SL := { pre := (w1Contract D₁).pre
             post := fun args m r => (w1Contract D₁).post args m r.v r.mem })
    (SR := { pre := (w1Contract D₂).pre
             post := fun args m r => (w1Contract D₂).post args m r.v r.mem })
    (Rin := fun a m b n => (w1Contract D₁).pre a m ∧ (w1Contract D₂).pre b n)
    (Ψ := fun a m b n r t =>
      (w1Contract D₁).post a m r.v r.mem ∧ (w1Contract D₂).post b n t.v t.mem ∧
        r.v = t.v)
    (hL := w1_realized_one D₁) (hR := w1_realized_two D₂)
    (hpre := fun a m b n hp => hp)
    (hpost := fun a m b n r t hpostL hpostR =>
      ⟨hpostL, hpostR, (w1_post_val hpostL).trans (w1_post_val hpostR).symm⟩)

/-! ## Unary totality, adequacy and postconditions -/

theorem refines_left_total {L R : Program} {left right : String}
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop}
    (h : Refines L R left right Rin Ψ) :
    ∀ a m b n, Rin a m b n → ∃ r, Compare.Run L left a m r := by
  intro a m b n hrin
  obtain ⟨_, _, _, _, hbody⟩ := h
  obtain ⟨htotL, _⟩ := hbody
  exact htotL a m b n hrin

theorem refines_right_total {L R : Program} {left right : String}
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop}
    (h : Refines L R left right Rin Ψ) :
    ∀ a m b n, Rin a m b n → ∃ t, Compare.Run R right b n t := by
  intro a m b n hrin
  obtain ⟨_, _, _, _, hbody⟩ := h
  obtain ⟨_, hbody2⟩ := hbody
  obtain ⟨htotR, _⟩ := hbody2
  exact htotR a m b n hrin

theorem refines_adequate {L R : Program} {left right : String}
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop}
    (h : Refines L R left right Rin Ψ) :
    ∀ a m b n, Rin a m b n →
      ∃ r t, Compare.Run L left a m r ∧ Compare.Run R right b n t ∧
        Ψ a m b n r t := by
  intro a m b n hrin
  obtain ⟨_, _, _, _, hprop⟩ := refines_decomp h
  obtain ⟨r, t, hrunL, hrunR, hΨ, _⟩ := hprop a m b n hrin
  exact ⟨r, t, hrunL, hrunR, hΨ⟩

theorem refines_right_terminal {L R : Program} {left right : String}
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop}
    (h : Refines L R left right Rin Ψ) :
    ∀ a m b n, Rin a m b n →
      ∃ (r t : SourceResult) (fR : SFunc) (hRlookup : R.lookup right = some fR),
        Compare.Run L left a m r ∧ Compare.Run R right b n t ∧
        Ψ a m b n r t ∧
        RightTerminal (rightInit { prog := R, entry := right } fR b n hRlookup) t := by
  intro a m b n hrin
  obtain ⟨_fL, fR, _hLlookup, hRlookup, hprop⟩ := refines_decomp h
  obtain ⟨r, t, hrunL, hrunR, hΨ, hhaltsR⟩ := hprop a m b n hrin
  refine ⟨r, t, fR, hRlookup, hrunL, hrunR, hΨ, ?_⟩
  refine ⟨(rightInit { prog := R, entry := right } fR b n hRlookup).initial,
    RightReachFrom.refl, ?_⟩
  exact hhaltsR

theorem refines_both_postconditions {L R : Program} {left right : String}
    {cL cR : SequentialContract}
    {Rin : List Val → Mem → List Val → Mem → Prop}
    (h : Refines L R left right Rin
      (fun a m b n r t => cL.post a m r.v r.mem ∧ cR.post b n t.v t.mem ∧ r.v = t.v)) :
    ∀ a m b n, Rin a m b n →
      ∃ r t, Compare.Run L left a m r ∧ Compare.Run R right b n t ∧
        cL.post a m r.v r.mem ∧ cR.post b n t.v t.mem ∧ r.v = t.v := by
  intro a m b n hrin
  obtain ⟨r, t, hrunL, hrunR, hΨ⟩ := refines_adequate h a m b n hrin
  refine ⟨r, t, hrunL, hrunR, ?_⟩
  exact hΨ

theorem refines_twoStmt_witness :
    Refines twoStmtProg twoStmtProg "twoStmt" "twoStmt"
      (fun a m b n => a = [] ∧ b = [] ∧ m = Mem.empty ∧ n = Mem.empty)
      (fun a m b n r t => r = t) := by
  refine ⟨twoStmtFunc, twoStmtFunc, twoStmt_lookup_local, twoStmt_lookup_local,
    ?_, ?_, ?_⟩
  · intro a m b n _hrin
    exact ⟨⟨.int 1, m⟩, twoStmtRun_any a m⟩
  · intro a m b n _hrin
    exact ⟨⟨.int 1, n⟩, twoStmtRun_any b n⟩
  · intro a m b n hrin
    obtain ⟨ha, hrin2⟩ := hrin
    obtain ⟨hb, hrin3⟩ := hrin2
    obtain ⟨hm, hn⟩ := hrin3
    dsimp only
    rw [ha, hb, hm, hn]
    have hhalts : SHaltsTo (initState twoStmtFunc twoStmtProg [] Mem.empty)
        (.ret (.int 1) Mem.empty) := by
      obtain ⟨f, hcrbody⟩ := twoStmtRun.1
      obtain ⟨hf, hhalts⟩ := hcrbody
      rw [twoStmt_lookup_local] at hf
      injection hf with hfeq
      rw [← hfeq] at hhalts
      exact hhalts
    refine ⟨?_, rfl, rfl, ?_⟩
    · exact distinct_left_right _ _
    · refine RelTrace.ret (rL := ⟨.int 1, Mem.empty⟩) (rR := ⟨.int 1, Mem.empty⟩)
        hhalts ?_ rfl
      exact hhalts

/-! ## Directed refinements and equality sufficient conditions -/

def RefinesBoth (L R : Program) (left right : String)
    (Rin : List Val → Mem → List Val → Mem → Prop)
    (Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop) : Prop :=
  Refines L R left right Rin Ψ ∧
    Refines R L right left (fun b n a m => Rin a m b n)
      (fun b n a m t r => Ψ a m b n r t)

theorem refines_decoded_eq {L R : Program} {left right : String}
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop}
    {decode : Val → Option Nat} (h : Refines L R left right Rin Ψ)
    (hΨ : ∀ a m b n r t, Rin a m b n → Ψ a m b n r t → decode r.v = decode t.v) :
    ∀ a m b n, Rin a m b n →
      ∃ r t, Compare.Run L left a m r ∧ Compare.Run R right b n t ∧
        decode r.v = decode t.v := by
  intro a m b n hrin
  obtain ⟨r, t, hrunL, hrunR, hΨ'⟩ := refines_adequate h a m b n hrin
  exact ⟨r, t, hrunL, hrunR, hΨ a m b n r t hrin hΨ'⟩

theorem refines_equality_of_both {L R : Program} {left right : String}
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop}
    (h : RefinesBoth L R left right Rin Ψ)
    (hΨeq : ∀ a m b n r t, Rin a m b n → Ψ a m b n r t → r.v = t.v) :
    (∀ a m b n, Rin a m b n →
      ∃ r t, Compare.Run L left a m r ∧ Compare.Run R right b n t ∧ r.v = t.v) ∧
    (∀ b n a m, Rin a m b n →
      ∃ t r, Compare.Run R right b n t ∧ Compare.Run L left a m r ∧ t.v = r.v) := by
  obtain ⟨hLR, hRL⟩ := h
  refine ⟨?_, ?_⟩
  · intro a m b n hrin
    obtain ⟨r, t, hrunL, hrunR, hΨ⟩ := refines_adequate hLR a m b n hrin
    exact ⟨r, t, hrunL, hrunR, hΨeq a m b n r t hrin hΨ⟩
  · intro b n a m hrin
    obtain ⟨t, r, hrunR, hrunL, hΨ⟩ := refines_adequate hRL b n a m hrin
    exact ⟨t, r, hrunR, hrunL, (hΨeq a m b n r t hrin hΨ).symm⟩

theorem w1_refines (D₁ D₂ : W1Placement) :
    Refines w1Prog w1Prog "transfer_one" "transfer_two"
      (fun a m b n => (w1Contract D₁).pre a m ∧ (w1Contract D₂).pre b n)
      (fun a m b n r t =>
        (w1Contract D₁).post a m r.v r.mem ∧ (w1Contract D₂).post b n t.v t.mem ∧
          r.v = t.v) := by
  exact unary_lifting_refines
    (L := w1Prog) (R := w1Prog) (left := "transfer_one") (right := "transfer_two")
    (SL := { pre := (w1Contract D₁).pre
             post := fun args m r => (w1Contract D₁).post args m r.v r.mem })
    (SR := { pre := (w1Contract D₂).pre
             post := fun args m r => (w1Contract D₂).post args m r.v r.mem })
    (Rin := fun a m b n => (w1Contract D₁).pre a m ∧ (w1Contract D₂).pre b n)
    (Ψ := fun a m b n r t =>
      (w1Contract D₁).post a m r.v r.mem ∧ (w1Contract D₂).post b n t.v t.mem ∧
        r.v = t.v)
    (hL := w1_realized_one D₁) (hR := w1_realized_two D₂)
    (hpre := fun a m b n hp => hp)
    (hpost := fun a m b n r t hpostL hpostR =>
      ⟨hpostL, hpostR, (w1_post_val hpostL).trans (w1_post_val hpostR).symm⟩)

theorem w1_refines_rev (D₁ D₂ : W1Placement) :
    Refines w1Prog w1Prog "transfer_two" "transfer_one"
      (fun a m b n => (w1Contract D₂).pre a m ∧ (w1Contract D₁).pre b n)
      (fun a m b n r t =>
        (w1Contract D₂).post a m r.v r.mem ∧ (w1Contract D₁).post b n t.v t.mem ∧
          r.v = t.v) := by
  exact unary_lifting_refines
    (L := w1Prog) (R := w1Prog) (left := "transfer_two") (right := "transfer_one")
    (SL := { pre := (w1Contract D₂).pre
             post := fun args m r => (w1Contract D₂).post args m r.v r.mem })
    (SR := { pre := (w1Contract D₁).pre
             post := fun args m r => (w1Contract D₁).post args m r.v r.mem })
    (Rin := fun a m b n => (w1Contract D₂).pre a m ∧ (w1Contract D₁).pre b n)
    (Ψ := fun a m b n r t =>
      (w1Contract D₂).post a m r.v r.mem ∧ (w1Contract D₁).post b n t.v t.mem ∧
        r.v = t.v)
    (hL := w1_realized_two D₂) (hR := w1_realized_one D₁)
    (hpre := fun a m b n hp => hp)
    (hpost := fun a m b n r t hpostL hpostR =>
      ⟨hpostL, hpostR, (w1_post_val hpostL).trans (w1_post_val hpostR).symm⟩)

/-! ## Relational iteration progress -/

inductive RelIterSim (M : SpecMachine)
    (Ψ : SourceResult → SourceResult → Prop)
    (μ : SState → RightToken M → Nat) :
    SState → RightToken M → Prop where
  | done {sL : SState} {tok : RightToken M} {rL rR : SourceResult}
      (hL : SHaltsTo sL (.ret rL.v rL.mem))
      (hR : SHaltsTo tok.config.state (.ret rR.v rR.mem))
      (hΨ : Ψ rL rR) : RelIterSim M Ψ μ sL tok
  | stretch {sL : SState} {tok : RightToken M} {sL' : SState}
      {tok' : RightToken M} {nL : Nat}
      (h : RelIterSim M Ψ μ sL' tok')
      (hLrun : SRunN sL nL (.step sL'))
      (hRadv : RightAdvance tok tok')
      (hdec : μ sL' tok' < μ sL tok) : RelIterSim M Ψ μ sL tok

theorem relIterSim_adequacy {M : SpecMachine}
    {Ψ : SourceResult → SourceResult → Prop}
    {μ : SState → RightToken M → Nat} {sL : SState} {tok : RightToken M}
    (h : RelIterSim M Ψ μ sL tok) :
    ∃ rL rR : SourceResult,
      SHaltsTo sL (.ret rL.v rL.mem) ∧ RightTerminal tok rR ∧ Ψ rL rR := by
  induction h with
  | @done sL tok rL rR hL hR hΨ =>
      exact ⟨rL, rR, hL, ⟨tok.config.state, tok.reach, hR⟩, hΨ⟩
  | @stretch sL tok sL' tok' nL _ hLrun hRadv _hdec ih =>
      obtain ⟨rL, rR, hL', hRT', hΨ⟩ := ih
      refine ⟨rL, rR, ?_, ?_, hΨ⟩
      · exact SRunN_step_shaltsTo hLrun hL'
      · obtain ⟨s, hreach, hhalt⟩ := hRT'
        rw [hRadv.same_initial] at hreach
        exact ⟨s, hreach, hhalt⟩

private def oddFunc : SFunc where
  name := "odd"
  ret := STy.void
  params := []
  body := .seq .skip (.ret none)

private def oddProg : Program := { funcs := [oddFunc] }

private def oddM : SpecMachine := { prog := oddProg, entry := "odd" }

private theorem odd_lookup : oddProg.lookup "odd" = some oddFunc := by
  decide

private def oddTok0 : RightToken oddM :=
  rightInit oddM oddFunc [] Mem.empty odd_lookup

private def oddInit : SState := initState oddFunc oddProg [] Mem.empty

private def oddSeq : SState :=
  ⟨bindParams oddFunc.params [], Mem.empty, oddProg, STy.void, .skip,
    .seq (.ret none) .stop⟩

private def oddRet : SState :=
  ⟨bindParams oddFunc.params [], Mem.empty, oddProg, STy.void, .ret none, .stop⟩

private theorem odd_seq_step : SStep oddInit (.step oddSeq) := SStep.seqStep

private theorem odd_skip_step : SStep oddSeq (.step oddRet) :=
  SStep.skipStep SResume.seq

private theorem odd_runN : SRunN oddInit 2 (.step oddRet) :=
  SRunN.step odd_seq_step (SRunN.step odd_skip_step (SRunN.zero oddRet))

private theorem odd_left_runN : SRunN oddSeq 1 (.step oddRet) :=
  SRunN.step odd_skip_step (SRunN.zero oddRet)

private def oddTok1 : RightToken oddM :=
  oddTok0.advanceRunN (by decide : 0 < 2) odd_runN Footprint.empty
    (WithinFootprint.refl Mem.empty Footprint.empty)

private def odd_advance : RightAdvance oddTok0 oddTok1 :=
  RightAdvance.runN oddTok0 (by decide : 0 < 2) odd_runN Footprint.empty
    (WithinFootprint.refl Mem.empty Footprint.empty)

private theorem odd_ret_step : SStep oddRet (.ret .undef Mem.empty) :=
  SStep.retNone rfl (SResumeRet.stop .undef)

private theorem odd_ret_halts : SHaltsTo oddRet (.ret .undef Mem.empty) :=
  SHaltsTo.ret (SRunN.ret odd_ret_step)

private def oddMu {M : SpecMachine} (s : SState) (_ : RightToken M) : Nat :=
  match s.stmt with
  | .ret none => 0
  | _ => 1

theorem rel_iter_odd_stretch_witness :
    ∃ (M : SpecMachine) (Ψ : SourceResult → SourceResult → Prop)
      (μ : SState → RightToken M → Nat) (sL : SState) (tok : RightToken M),
      RelIterSim M Ψ μ sL tok := by
  refine ⟨oddM, fun rL rR => rL = rR, @oddMu oddM, oddSeq, oddTok0, ?_⟩
  have hdone : RelIterSim oddM (fun rL rR => rL = rR) oddMu oddRet oddTok1 :=
    RelIterSim.done (rL := ⟨.undef, Mem.empty⟩) (rR := ⟨.undef, Mem.empty⟩)
      odd_ret_halts odd_ret_halts rfl
  have hdec : oddMu oddRet oddTok1 < oddMu oddSeq oddTok0 := by
    simp [oddMu, oddRet, oddSeq]
  exact RelIterSim.stretch hdone odd_left_runN odd_advance hdec

/-! ## Forged right configuration negative control -/

theorem forged_right_config_no_terminal :
    ¬ ∃ tok : RightToken retOnlyMachine,
      tok.initial = retOnlyInit ∧ tok.config.state = retOnlyForged := by
  exact forged_right_token_rejected

theorem forged_right_config_no_refines_terminal :
    ¬ ∃ tok : RightToken retOnlyMachine,
      tok.initial = retOnlyInit ∧ tok.config.state = retOnlyForged ∧
        ∃ r : SourceResult, RightTerminal tok r := by
  rintro ⟨tok, hinit, hstate, _hterm⟩
  exact forged_right_config_no_terminal ⟨tok, hinit, hstate⟩

end Compare.Iris
