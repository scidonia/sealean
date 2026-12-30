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
  sorry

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
  sorry

theorem SHaltsTo.step_prepend {s s' : SState} {o : SOutcome}
    (hstep : SStep s (.step s')) (hh : SHaltsTo s' o) : SHaltsTo s o := by
  sorry

theorem SRunN_step_shaltsTo {s s' : SState} {o : SOutcome} {n : Nat}
    (hrun : SRunN s n (.step s')) (hh : SHaltsTo s' o) : SHaltsTo s o := by
  sorry

theorem RightReachFrom.shaltsTo {s0 s : SState} {o : SOutcome}
    (hreach : RightReachFrom s0 s) (hh : SHaltsTo s o) : SHaltsTo s0 o := by
  sorry

theorem RightReachFrom.trans {s0 s s' : SState}
    (hreach : RightReachFrom s0 s) (hnext : RightReachFrom s s') :
    RightReachFrom s0 s' := by
  sorry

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
  sorry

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
  sorry

theorem WithinFootprint.trans_union {m₁ m₂ m₃ : Mem} {fp fq : Footprint}
    (h₁ : WithinFootprint m₁ m₂ fp) (h₂ : WithinFootprint m₂ m₃ fq) :
    WithinFootprint m₁ m₃ (fp.union fq) := by
  sorry

theorem FramedOn.of_withinFootprint {P : Mem → Prop} {F W : Footprint}
    (hP : FramedOn P F) {m m' : Mem} (hdisj : W.Disjoint F)
    (hwf : WithinFootprint m m' W) (hm : P m) : P m' := by
  sorry

theorem SStep.ret_mem {s : SState} {v : Val} {m : Mem}
    (h : SStep s (.ret v m)) : m = s.mem := by
  sorry

def StepAccess.pure {s s' : SState} (hstep : SStep s (.step s'))
    (hmem : s'.mem = s.mem)
    (htransport : ∀ (m : Mem), AgreesOn s.mem m Footprint.empty →
      SStep { s with mem := m } (.step { s' with mem := m })) :
    StepAccess s (.step s') := by
  sorry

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
  sorry

theorem rightToken_initial_is_init {M : SpecMachine} (tok : RightToken M) :
    ∃ (f : SFunc) (args : List Val) (m : Mem),
      M.prog.lookup M.entry = some f ∧ tok.initial = initState f M.prog args m := by
  sorry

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
  sorry

theorem retNone_stop_outcome {env : Env} {m : Mem} {p : Program} {retTy : STy}
    {o : SOutcome} (h : SStep ⟨env, m, p, retTy, .ret none, .stop⟩ o) :
    o = .ret .undef m := by
  sorry

theorem no_step_retOnlyInit : ¬ ∃ s', SStep retOnlyInit (.step s') := by
  sorry

theorem rightReachFrom_retOnlyInit {s : SState} :
    RightReachFrom retOnlyInit s ↔ s = retOnlyInit := by
  sorry

theorem unreached_right_config_rejected :
    ¬ RightReachFrom retOnlyInit retOnlyForged := by
  sorry

theorem forged_right_token_rejected :
    ¬ ∃ tok : RightToken retOnlyMachine,
      tok.initial = retOnlyInit ∧ tok.config.state = retOnlyForged := by
  sorry

end Compare.Iris
