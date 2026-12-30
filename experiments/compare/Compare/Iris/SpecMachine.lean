import Compare.Iris.Language
import Compare.Iris.Adequacy
import Compare.Iris.StateInterp
import Compare.Iris.TWP
import Compare.Iris.Loop
import Compare.Shared.LowLevel
import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun
import Sealean.Contracts.Footprint
import Sealean.External.Compose

namespace Compare.Iris

open Sealean Sealean.C.Source Sealean.Contracts Sealean.External
open Compare
open _root_.Iris _root_.Iris.BI _root_.Iris.Std _root_.Iris.Std.PartialMap
  _root_.Auth _root_.FromMathlib

/-! ## Memory-side identity -/

inductive SideId
  | left
  | right
deriving Repr, DecidableEq

structure MemIdentity where
  side : SideId
  mem : Mem

def MemIdentity.Distinct (a b : MemIdentity) : Prop := a.side ≠ b.side

theorem distinct_left_right (mL mR : Mem) :
    (MemIdentity.mk .left mL).Distinct (MemIdentity.mk .right mR) := by
  simp [MemIdentity.Distinct]

/-! ## Sealed right reachability chain -/

inductive RightReachFrom (s0 : SState) : SState → Prop where
  | refl : RightReachFrom s0 s0
  | step {s s' : SState} (hreach : RightReachFrom s0 s)
      (hstep : SStep s (.step s')) : RightReachFrom s0 s'
  | runN {s s' : SState} {n : Nat} (hn : 0 < n)
      (hreach : RightReachFrom s0 s) (hrun : SRunN s n (.step s')) :
      RightReachFrom s0 s'

theorem SRunN.trans {s s' : SState} {o : SOutcome} {n m : Nat}
    (h1 : SRunN s n (.step s')) (h2 : SRunN s' m o) : SRunN s (n + m) o := by
  have general : ∀ (a : SState) (k : Nat) (o' : SOutcome),
      SRunN a k o' → ∀ (b : SState) (l : Nat) (o'' : SOutcome),
      o' = .step b → SRunN b l o'' → SRunN a (k + l) o'' := by
    intro a k o' hrun
    induction hrun with
    | zero a0 =>
        intro b l o'' heq hrest
        cases heq
        simpa using hrest
    | ret hstep =>
        intro b l o'' heq hrest
        cases heq
    | fault hstep =>
        intro b l o'' heq hrest
        cases heq
    | step hstep ht ih =>
        intro b l o'' heq hrest
        subst heq
        have hrec := ih b l o'' rfl hrest
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          SRunN.step hstep hrec
  exact general s n (.step s') h1 s' m o rfl h2

theorem SHaltsTo.step_prepend {s s' : SState} {o : SOutcome}
    (hstep : SStep s (.step s')) (hh : SHaltsTo s' o) : SHaltsTo s o := by
  cases hh with
  | ret hrun => exact SHaltsTo.ret (SRunN.step hstep hrun)
  | fault hrun => exact SHaltsTo.fault (SRunN.step hstep hrun)

theorem SRunN_step_shaltsTo {s s' : SState} {o : SOutcome} {n : Nat}
    (hrun : SRunN s n (.step s')) (hh : SHaltsTo s' o) : SHaltsTo s o := by
  cases hh with
  | ret h2 => exact SHaltsTo.ret (SRunN.trans hrun h2)
  | fault h2 => exact SHaltsTo.fault (SRunN.trans hrun h2)

theorem RightReachFrom.shaltsTo {s0 s : SState} {o : SOutcome}
    (hreach : RightReachFrom s0 s) (hh : SHaltsTo s o) : SHaltsTo s0 o := by
  revert hh
  induction hreach with
  | refl =>
      intro hh
      exact hh
  | step _ hstep ih =>
      intro hh
      exact ih (SHaltsTo.step_prepend hstep hh)
  | runN _ _ hrun ih =>
      intro hh
      exact ih (SRunN_step_shaltsTo hrun hh)

theorem RightReachFrom.trans {s0 s s' : SState}
    (hreach : RightReachFrom s0 s) (hnext : RightReachFrom s s') :
    RightReachFrom s0 s' := by
  induction hnext with
  | refl => exact hreach
  | step _ hstep ih => exact RightReachFrom.step ih hstep
  | runN hn _ hrun ih => exact RightReachFrom.runN hn ih hrun

/-! ## Specification machine, token and ghost authority -/

structure SpecMachine where
  prog : Program
  entry : String

structure RightConfig where
  state : SState
  owned : Footprint

structure RightToken (M : SpecMachine) where
  initial : SState
  init_ok : ∃ (f : SFunc) (args : List Val) (m : Mem),
    M.prog.lookup M.entry = some f ∧ initial = initState f M.prog args m
  config : RightConfig
  reach : RightReachFrom initial config.state
  owned_agrees : WithinFootprint initial.mem config.state.mem config.owned

def RightToken.ident {M : SpecMachine} (tok : RightToken M) : MemIdentity :=
  MemIdentity.mk .right tok.config.state.mem

def RightAuthority (M : SpecMachine) (tok : RightToken M) : Prop :=
  RightReachFrom tok.initial tok.config.state ∧
    WithinFootprint tok.initial.mem tok.config.state.mem tok.config.owned ∧
      ∃ (f : SFunc) (args : List Val) (m : Mem),
        M.prog.lookup M.entry = some f ∧ tok.initial = initState f M.prog args m

theorem RightToken.authority {M : SpecMachine} (tok : RightToken M) :
    RightAuthority M tok := by
  exact ⟨tok.reach, tok.owned_agrees, tok.init_ok⟩

def rightInit (M : SpecMachine) (f : SFunc) (args : List Val) (m : Mem)
    (hlookup : M.prog.lookup M.entry = some f) : RightToken M :=
  { initial := initState f M.prog args m
    init_ok := ⟨f, args, m, hlookup, rfl⟩
    config := { state := initState f M.prog args m, owned := Footprint.empty }
    reach := RightReachFrom.refl
    owned_agrees :=
      WithinFootprint.refl (initState f M.prog args m).mem Footprint.empty }

/-! ## Source access and ownership helpers -/

theorem stepAccess_withinFootprint {s s' : SState}
    (hacc : StepAccess s (.step s')) (hshape : BlockShapeAgree s.mem s'.mem) :
    WithinFootprint s.mem s'.mem hacc.writes := by
  have hagree : AgreesOn s.mem s.mem (hacc.reads.union hacc.writes) := by
    refine ⟨rfl, ⟨rfl, ?_⟩, ?_⟩
    · intro b
      cases s.mem.block? b with
      | none => trivial
      | some blk => exact ⟨rfl, fun _ => rfl⟩
    · intro l _
      rfl
  obtain ⟨o', hstep', htrans⟩ := hacc.read_step s.mem hagree
  cases o' with
  | step b =>
      unfold OutcomeTransport at htrans
      obtain ⟨_, _, _, _, _, _, _, hcellout, _, _⟩ := htrans
      have hb : b = s' := by
        have hdet : SOutcome.step s' = SOutcome.step b :=
          SStep_deterministic hacc.step hstep'
        injection hdet with h
        exact h.symm
      subst b
      refine ⟨?_, ?_⟩
      · refine ⟨?_, hshape.1, hshape.2⟩
        intro b' o' hnot
        exact (hcellout ⟨b', o'⟩ hnot).symm
      · intro b' o' hne
        by_cases hmem : (Loc.mk b' o') ∈ hacc.writes
        · exact hmem
        · exact absurd (hcellout (Loc.mk b' o') hmem).symm hne
  | ret v m =>
      have hfalse : False := by
        unfold OutcomeTransport at htrans
        exact htrans
      exact hfalse.elim
  | fault f =>
      have hfalse : False := by
        unfold OutcomeTransport at htrans
        exact htrans
      exact hfalse.elim

theorem WithinFootprint.trans_union {m₁ m₂ m₃ : Mem} {fp fq : Footprint}
    (h₁ : WithinFootprint m₁ m₂ fp) (h₂ : WithinFootprint m₂ m₃ fq) :
    WithinFootprint m₁ m₃ (fp.union fq) := by
  exact WithinFootprint.trans
    (WithinFootprint.mono h₁ (FootprintSubset.union_left fp fq))
    (WithinFootprint.mono h₂ (FootprintSubset.union_right fp fq))

theorem FramedOn.of_withinFootprint {P : Mem → Prop} {F W : Footprint}
    (hP : FramedOn P F) {m m' : Mem} (hdisj : W.Disjoint F)
    (hwf : WithinFootprint m m' W) (hm : P m) : P m' := by
  have hcells : ∀ l ∈ F, m.cell? l.block l.off = m'.cell? l.block l.off := by
    intro l hl
    by_cases heq : m.cell? l.block l.off = m'.cell? l.block l.off
    · exact heq
    · exact (hdisj l (hwf.2 l.block l.off heq) hl).elim
  have hshape : BlockShapeAgree m m' := hwf.1.2
  exact (hP m m' hcells hshape.1.symm hshape).mp hm

private theorem resume_not_ret :
    ∀ (env : Env) (m : Mem) (p : Program) (rt : STy) (c : SCont)
      {v : Val} {m' : Mem},
      ¬ SResume env m p rt c (.ret v m') := by
  intro env m p rt c
  induction c with
  | stop => intro v m' h; cases h
  | seq b k ih => intro v m' h; cases h
  | loop c body k ih =>
      intro v m' h
      cases h with
      | loopFalse _ hk => exact ih hk
  | frame env' d rt' k ih => intro v m' h; cases h

private theorem resumeRet_ret_mem {env : Env} {m₀ : Mem} {p : Program} {rt : STy}
    {v₀ : Val} {o : SOutcome} :
    ∀ (k : SCont), SResumeRet env m₀ p rt k v₀ o →
      ∀ {v : Val} {m : Mem}, o = .ret v m → m = m₀ := by
  intro k
  induction k with
  | stop =>
      intro h v m he
      cases h with
      | stop =>
          cases he
          rfl
  | seq b k ih =>
      intro h v m he
      cases h with
      | seq h' => exact ih h' he
  | loop c body k ih =>
      intro h v m he
      cases h with
      | loop h' => exact ih h' he
  | frame env' dest rt' k ih =>
      intro h v m he
      cases dest with
      | none =>
          cases h with
          | frameNone hres =>
              exact (resume_not_ret _ _ _ _ _ (he ▸ hres)).elim
      | some xt =>
          obtain ⟨x, t⟩ := xt
          cases h with
          | frameSome _ hres =>
              exact (resume_not_ret _ _ _ _ _ (he ▸ hres)).elim
          | frameCastFault _ =>
              cases he

theorem SStep.ret_mem {s : SState} {v : Val} {m : Mem}
    (h : SStep s (.ret v m)) : m = s.mem := by
  cases h with
  | skipStep hr => exact (resume_not_ret _ _ _ _ _ hr).elim
  | declOk _ _ hr => exact (resume_not_ret _ _ _ _ _ hr).elim
  | declCell _ hr => exact (resume_not_ret _ _ _ _ _ hr).elim
  | declArrayOk _ hr => exact (resume_not_ret _ _ _ _ _ hr).elim
  | assignLocal _ _ hr => exact (resume_not_ret _ _ _ _ _ hr).elim
  | assignHeap _ _ hr => exact (resume_not_ret _ _ _ _ _ hr).elim
  | loopEnter hr => exact (resume_not_ret _ _ _ _ _ hr).elim
  | externOk _ _ _ hr => exact (resume_not_ret _ _ _ _ _ hr).elim
  | retNone _ hr => exact resumeRet_ret_mem _ hr rfl
  | retSome _ _ hr => exact resumeRet_ret_mem _ hr rfl

def StepAccess.pure {s s' : SState} (hstep : SStep s (.step s'))
    (hmem : s'.mem = s.mem)
    (htransport : ∀ (m : Mem), AgreesOn s.mem m Footprint.empty →
      SStep { s with mem := m } (.step { s' with mem := m })) :
    StepAccess s (.step s') := by
  refine
    { reads := Footprint.empty
      writes := Footprint.empty
      step := hstep
      read_step := ?_ }
  intro m hagree
  refine ⟨.step { s' with mem := m }, htransport m hagree, ?_⟩
  dsimp only [OutcomeTransport]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmem]
    exact hagree.1.symm
  · rw [hmem]
    exact hagree.2.1
  · intro l _
    rw [hmem]
  · intro l _
    rfl
  · intro l hl
    exact (Footprint.mem_empty l hl).elim

/-! ## Checked right advances and token update -/

structure RightAdvance {M : SpecMachine} (tok tok' : RightToken M) where
  same_initial : tok'.initial = tok.initial
  reach : RightReachFrom tok.config.state tok'.config.state
  writes : Footprint
  writes_owned : ∀ l, l ∈ writes → l ∈ tok'.config.owned
  within : WithinFootprint tok.config.state.mem tok'.config.state.mem writes
  step_count : Nat

def RightAdvance.zero {M : SpecMachine} (tok : RightToken M) :
    RightAdvance tok tok :=
  { same_initial := rfl
    reach := RightReachFrom.refl
    writes := Footprint.empty
    writes_owned := fun l hl => (Footprint.mem_empty l hl).elim
    within := WithinFootprint.refl tok.config.state.mem Footprint.empty
    step_count := 0 }

def RightToken.advanceStep {M : SpecMachine} (tok : RightToken M) {s' : SState}
    (hstep : SStep tok.config.state (.step s'))
    (hacc : StepAccess tok.config.state (.step s'))
    (hshape : BlockShapeAgree tok.config.state.mem s'.mem) : RightToken M :=
  { initial := tok.initial
    init_ok := tok.init_ok
    config := { state := s', owned := tok.config.owned.union hacc.writes }
    reach := RightReachFrom.step tok.reach hstep
    owned_agrees :=
      WithinFootprint.trans_union tok.owned_agrees
        (stepAccess_withinFootprint hacc hshape) }

def RightAdvance.step {M : SpecMachine} (tok : RightToken M) {s' : SState}
    (hstep : SStep tok.config.state (.step s'))
    (hacc : StepAccess tok.config.state (.step s'))
    (hshape : BlockShapeAgree tok.config.state.mem s'.mem) :
    RightAdvance tok (tok.advanceStep hstep hacc hshape) :=
  { same_initial := rfl
    reach := RightReachFrom.step RightReachFrom.refl hstep
    writes := hacc.writes
    writes_owned := fun l hl =>
      (Footprint.mem_union tok.config.owned hacc.writes l).mpr (Or.inr hl)
    within := stepAccess_withinFootprint hacc hshape
    step_count := 1 }

def RightToken.advanceRunN {M : SpecMachine} (tok : RightToken M) {s' : SState}
    {n : Nat} (hn : 0 < n) (hrun : SRunN tok.config.state n (.step s'))
    (hwrite : Footprint)
    (hwithin : WithinFootprint tok.config.state.mem s'.mem hwrite) :
    RightToken M :=
  { initial := tok.initial
    init_ok := tok.init_ok
    config := { state := s', owned := tok.config.owned.union hwrite }
    reach := RightReachFrom.runN hn tok.reach hrun
    owned_agrees := WithinFootprint.trans_union tok.owned_agrees hwithin }

def RightAdvance.runN {M : SpecMachine} (tok : RightToken M) {s' : SState}
    {n : Nat} (hn : 0 < n) (hrun : SRunN tok.config.state n (.step s'))
    (hwrite : Footprint)
    (hwithin : WithinFootprint tok.config.state.mem s'.mem hwrite) :
    RightAdvance tok (tok.advanceRunN hn hrun hwrite hwithin) :=
  { same_initial := rfl
    reach := RightReachFrom.runN hn RightReachFrom.refl hrun
    writes := hwrite
    writes_owned := fun l hl =>
      (Footprint.mem_union tok.config.owned hwrite l).mpr (Or.inr hl)
    within := hwithin
    step_count := n }

/-! ## Right terminal witness -/

def RightTerminal {M : SpecMachine} (tok : RightToken M) (r : SourceResult) : Prop :=
  ∃ s : SState, RightReachFrom tok.initial s ∧ SHaltsTo s (.ret r.v r.mem)

/-! ## Right initialization at the related input -/

theorem rightInit_props {M : SpecMachine} (f : SFunc) (args : List Val) (m : Mem)
    (hlookup : M.prog.lookup M.entry = some f) :
    (rightInit M f args m hlookup).initial = initState f M.prog args m ∧
      (rightInit M f args m hlookup).config.state = initState f M.prog args m ∧
      (rightInit M f args m hlookup).config.owned = Footprint.empty ∧
      RightReachFrom (rightInit M f args m hlookup).initial
        (rightInit M f args m hlookup).config.state ∧
      WithinFootprint (rightInit M f args m hlookup).initial.mem
        (rightInit M f args m hlookup).config.state.mem
        (rightInit M f args m hlookup).config.owned := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · dsimp [rightInit]
    exact RightReachFrom.refl
  · dsimp [rightInit]
    exact WithinFootprint.refl _ _

theorem rightToken_initial_is_init {M : SpecMachine} (tok : RightToken M) :
    ∃ (f : SFunc) (args : List Val) (m : Mem),
      M.prog.lookup M.entry = some f ∧ tok.initial = initState f M.prog args m := by
  exact tok.init_ok

/-! ## Return-only negative control -/

def retOnlyFunc : SFunc :=
  { name := "retOnly", ret := STy.void, params := [], body := .ret none }

def retOnlyProg : Program := { funcs := [retOnlyFunc] }

def retOnlyMachine : SpecMachine := { prog := retOnlyProg, entry := "retOnly" }

def retOnlyInit : SState := initState retOnlyFunc retOnlyProg [] Mem.empty

def retOnlyForged : SState :=
  ⟨retOnlyInit.env, retOnlyInit.mem, retOnlyInit.prog, retOnlyInit.retTy,
    .skip, .stop⟩

theorem retOnly_lookup : retOnlyProg.lookup "retOnly" = some retOnlyFunc := by
  rfl

theorem retNone_stop_outcome {env : Env} {m : Mem} {p : Program} {retTy : STy}
    {o : SOutcome} (h : SStep ⟨env, m, p, retTy, .ret none, .stop⟩ o) :
    o = .ret .undef m := by
  cases h with
  | retNone _ hr =>
      cases hr with
      | stop => rfl

theorem no_step_retOnlyInit : ¬ ∃ s', SStep retOnlyInit (.step s') := by
  rintro ⟨s', hs⟩
  dsimp only [retOnlyInit, retOnlyFunc, Sealean.C.Source.initState] at hs
  cases hs with
  | retNone _ hr => cases hr

theorem rightReachFrom_retOnlyInit {s : SState} :
    RightReachFrom retOnlyInit s ↔ s = retOnlyInit := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | step _ hstep ih =>
        subst ih
        exact (no_step_retOnlyInit ⟨_, hstep⟩).elim
    | runN hn _ hrun ih =>
        subst ih
        cases hrun with
        | zero => exact absurd hn (Nat.lt_irrefl 0)
        | step hstep _ => exact (no_step_retOnlyInit ⟨_, hstep⟩).elim
  · intro hs
    rw [hs]
    exact RightReachFrom.refl

theorem unreached_right_config_rejected :
    ¬ RightReachFrom retOnlyInit retOnlyForged := by
  intro h
  have hs : retOnlyForged = retOnlyInit := rightReachFrom_retOnlyInit.mp h
  have hstmt : SStmt.skip = SStmt.ret none := by
    have h' := congrArg (fun s : SState => s.stmt) hs
    dsimp only [retOnlyForged, retOnlyInit, retOnlyFunc,
      Sealean.C.Source.initState] at h'
    exact h'
  cases hstmt

theorem forged_right_token_rejected :
    ¬ ∃ tok : RightToken retOnlyMachine,
      tok.initial = retOnlyInit ∧ tok.config.state = retOnlyForged := by
  rintro ⟨tok, hinit, hstate⟩
  have hreach : RightReachFrom retOnlyInit retOnlyForged := by
    have h := tok.reach
    rw [hinit, hstate] at h
    exact h
  exact unreached_right_config_rejected hreach

end Compare.Iris
