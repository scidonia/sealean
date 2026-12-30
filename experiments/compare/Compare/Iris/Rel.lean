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
  sorry

/-! ## Rule schemas: return, left step, and right advances -/

theorem relTrace_return {M : SpecMachine} {Ψ : SourceResult → SourceResult → Prop}
    {sL : SState} {tok : RightToken M} {rL rR : SourceResult}
    (hL : SHaltsTo sL (.ret rL.v rL.mem))
    (hR : SHaltsTo tok.config.state (.ret rR.v rR.mem))
    (hΨ : Ψ rL rR) : RelTrace M Ψ sL tok := by
  sorry

theorem relTrace_left_step {M : SpecMachine} {Ψ : SourceResult → SourceResult → Prop}
    {sL sL' : SState} {tok : RightToken M}
    (h : RelTrace M Ψ sL' tok) (hstep : SStep sL (.step sL')) :
    RelTrace M Ψ sL tok := by
  sorry

theorem relTrace_right_steps {M : SpecMachine} {Ψ : SourceResult → SourceResult → Prop}
    {sL : SState} {tok tok' : RightToken M}
    (h : RelTrace M Ψ sL tok') (hadv : RightAdvance tok tok') :
    RelTrace M Ψ sL tok := by
  sorry

theorem relTrace_right_zero {M : SpecMachine} {Ψ : SourceResult → SourceResult → Prop}
    {sL : SState} {tok : RightToken M} (h : RelTrace M Ψ sL tok) :
    RelTrace M Ψ sL tok := by
  sorry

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
  sorry

theorem relTraceF_frame {M : SpecMachine} {F : Footprint}
    {Ψ : SourceResult → SourceResult → Prop} {sL : SState} {tok : RightToken M}
    {P : Mem → Prop} (h : RelTraceF M F Ψ sL tok) (hP : FramedOn P F)
    (hpre : P sL.mem ∧ P tok.config.state.mem) :
    RelTrace M (fun rL rR => Ψ rL rR ∧ P rL.mem ∧ P rR.mem) sL tok := by
  sorry

theorem paired_step_frame {P₁ P₂ : Mem → Prop} {F : Footprint}
    {sL sL' sR sR' : SState} (hP₁ : FramedOn P₁ F) (hP₂ : FramedOn P₂ F)
    (haccL : StepAccess sL (.step sL')) (haccR : StepAccess sR (.step sR'))
    (hdisjL : haccL.writes.Disjoint F) (hdisjR : haccR.writes.Disjoint F)
    (hmetaL : sL'.mem.next = sL.mem.next ∧ BlockShapeAgree sL.mem sL'.mem)
    (hmetaR : sR'.mem.next = sR.mem.next ∧ BlockShapeAgree sR.mem sR'.mem)
    (hpre : P₁ sL.mem ∧ P₂ sR.mem) : P₁ sL'.mem ∧ P₂ sR'.mem := by
  sorry

theorem rel_frame_third_resource {P₁ P₂ P₃ : Mem → Prop}
    {F priv₁ pub₁ priv₂ pub₂ : Footprint} {snap₁ σ₁ snap₂ σ₂ : Mem}
    (hshape₁ : HeapShape2 priv₁ pub₁ snap₁ σ₁)
    (hshape₂ : HeapShape2 priv₂ pub₂ snap₂ σ₂)
    (hF₁ : F.Disjoint priv₁) (hF₁pub : F.Disjoint pub₁)
    (hF₂ : F.Disjoint priv₂) (hF₂pub : F.Disjoint pub₂)
    (hP₁ : FramedOn P₁ F) (hP₂ : FramedOn P₂ F) (hP₃ : FramedOn P₃ F) :
    (P₁ snap₁ ∧ P₂ snap₂ ∧ P₃ snap₁) → (P₁ σ₁ ∧ P₂ σ₂ ∧ P₃ σ₁) := by
  sorry

/-! ## Sequencing across source continuation boundaries -/

def stepAccess_seq_step (env : Env) (m : Mem) (p : Program) (retTy : STy)
    (a b : SStmt) (k : SCont) :
    StepAccess ⟨env, m, p, retTy, .seq a b, k⟩
      (.step ⟨env, m, p, retTy, a, .seq b k⟩) := by
  sorry

def stepAccess_skip_seq (env : Env) (m : Mem) (p : Program) (retTy : STy)
    (b : SStmt) (k : SCont) :
    StepAccess ⟨env, m, p, retTy, .skip, .seq b k⟩
      (.step ⟨env, m, p, retTy, b, k⟩) := by
  sorry

theorem relTrace_seq_left {M : SpecMachine} {Ψ : SourceResult → SourceResult → Prop}
    {env : Env} {m : Mem} {p : Program} {retTy : STy} {a b : SStmt} {k : SCont}
    {tok : RightToken M}
    (h : RelTrace M Ψ ⟨env, m, p, retTy, a, .seq b k⟩ tok) :
    RelTrace M Ψ ⟨env, m, p, retTy, .seq a b, k⟩ tok := by
  sorry

theorem relTrace_skip_seq {M : SpecMachine} {Ψ : SourceResult → SourceResult → Prop}
    {env : Env} {m : Mem} {p : Program} {retTy : STy} {b : SStmt} {k : SCont}
    {tok : RightToken M}
    (h : RelTrace M Ψ ⟨env, m, p, retTy, b, k⟩ tok) :
    RelTrace M Ψ ⟨env, m, p, retTy, .skip, .seq b k⟩ tok := by
  sorry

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
  sorry

/-! ## Generic lifting from unary functional specifications -/

theorem verified_run {p : Program} {entry : String} {c : SequentialContract}
    (h : Compare.Verified p entry c) {args : List Val} {m : Mem}
    (hpre : c.pre args m) :
    ∃ r : SourceResult, Compare.Run p entry args m r ∧ c.post args m r.v r.mem := by
  sorry

structure UnarySpec where
  pre : List Val → Mem → Prop
  post : List Val → Mem → SourceResult → Prop

def UnarySpec.RealizedBy (S : UnarySpec) (p : Program) (entry : String) : Prop :=
  (∃ f, p.lookup entry = some f) ∧
    ∀ args m, S.pre args m →
      ∃ r, Compare.Run p entry args m r ∧ S.post args m r

theorem unary_lifting_refines {L R : Program} {left right : String}
    {SL SR : UnarySpec} (hL : SL.RealizedBy L left) (hR : SR.RealizedBy R right)
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop}
    (hpre : ∀ a m b n, Rin a m b n → SL.pre a m ∧ SR.pre b n)
    (hpost : ∀ a m b n r t, SL.post a m r → SR.post b n t → Ψ a m b n r t) :
    Refines L R left right Rin Ψ := by
  sorry

theorem unary_lifting_compare {L R : Program} {left right : String}
    {SL SR : UnarySpec} (hL : SL.RealizedBy L left) (hR : SR.RealizedBy R right)
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop}
    (hpre : ∀ a m b n, Rin a m b n → SL.pre a m ∧ SR.pre b n)
    (hpost : ∀ a m b n r t, SL.post a m r → SR.post b n t → Ψ a m b n r t) :
    ∀ a m b n, Rin a m b n →
      ∃ r t, Compare.Run L left a m r ∧ Compare.Run R right b n t ∧
        Ψ a m b n r t := by
  sorry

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
  sorry

theorem abstract_operation_rule {L R : Program} {left right : String}
    {op : AbstractOp} (hL : op.RealizedBy L left) (hR : op.RealizedBy R right)
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop}
    (hpre : ∀ a m b n, Rin a m b n → op.pre a m ∧ op.pre b n)
    (hrel : ∀ a m b n r t, op.post a m r → op.post b n t → Ψ a m b n r t) :
    Refines L R left right Rin Ψ := by
  sorry

theorem w0_abstract_call (D : W0Placement) :
    Refines w0Prog w0Prog "w0" "w0"
      (fun a m b n => (w0Contract D).pre a m ∧ (w0Contract D).pre b n)
      (fun a m b n r t =>
        (w0Contract D).post a m r.v r.mem ∧ (w0Contract D).post b n t.v t.mem) := by
  sorry

theorem w1_abstract_call (D : W1Placement) :
    Refines w1Prog w1Prog "transfer_one" "transfer_two"
      (fun a m b n => (w1Contract D).pre a m ∧ (w1Contract D).pre b n)
      (fun a m b n r t =>
        (w1Contract D).post a m r.v r.mem ∧ (w1Contract D).post b n t.v t.mem ∧
          r.v = t.v) := by
  sorry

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
  sorry

theorem w1_client_compatibility (D₁ D₂ : W1Placement) :
    ∀ a m b n, (w1Contract D₁).pre a m ∧ (w1Contract D₂).pre b n →
      ∃ r t, Compare.Run w1Prog "transfer_one" a m r ∧
        Compare.Run w1Prog "transfer_two" b n t ∧
        (w1Contract D₁).post a m r.v r.mem ∧
        (w1Contract D₂).post b n t.v t.mem ∧ r.v = t.v := by
  sorry

/-! ## Unary totality, adequacy and postconditions -/

theorem refines_left_total {L R : Program} {left right : String}
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop}
    (h : Refines L R left right Rin Ψ) :
    ∀ a m b n, Rin a m b n → ∃ r, Compare.Run L left a m r := by
  sorry

theorem refines_right_total {L R : Program} {left right : String}
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop}
    (h : Refines L R left right Rin Ψ) :
    ∀ a m b n, Rin a m b n → ∃ t, Compare.Run R right b n t := by
  sorry

theorem refines_adequate {L R : Program} {left right : String}
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop}
    (h : Refines L R left right Rin Ψ) :
    ∀ a m b n, Rin a m b n →
      ∃ r t, Compare.Run L left a m r ∧ Compare.Run R right b n t ∧
        Ψ a m b n r t := by
  sorry

theorem refines_right_terminal {L R : Program} {left right : String}
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop}
    (h : Refines L R left right Rin Ψ) :
    ∀ a m b n, Rin a m b n →
      ∃ (r t : SourceResult) (fR : SFunc) (hRlookup : R.lookup right = some fR),
        Compare.Run L left a m r ∧ Compare.Run R right b n t ∧
        Ψ a m b n r t ∧
        RightTerminal (rightInit { prog := R, entry := right } fR b n hRlookup) t := by
  sorry

theorem refines_both_postconditions {L R : Program} {left right : String}
    {cL cR : SequentialContract}
    {Rin : List Val → Mem → List Val → Mem → Prop}
    (h : Refines L R left right Rin
      (fun a m b n r t => cL.post a m r.v r.mem ∧ cR.post b n t.v t.mem ∧ r.v = t.v)) :
    ∀ a m b n, Rin a m b n →
      ∃ r t, Compare.Run L left a m r ∧ Compare.Run R right b n t ∧
        cL.post a m r.v r.mem ∧ cR.post b n t.v t.mem ∧ r.v = t.v := by
  sorry

theorem refines_twoStmt_witness :
    Refines twoStmtProg twoStmtProg "twoStmt" "twoStmt"
      (fun a m b n => a = [] ∧ b = [] ∧ m = Mem.empty ∧ n = Mem.empty)
      (fun a m b n r t => r = t) := by
  sorry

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
  sorry

theorem refines_equality_of_both {L R : Program} {left right : String}
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop}
    (h : RefinesBoth L R left right Rin Ψ)
    (hΨeq : ∀ a m b n r t, Rin a m b n → Ψ a m b n r t → r.v = t.v) :
    (∀ a m b n, Rin a m b n →
      ∃ r t, Compare.Run L left a m r ∧ Compare.Run R right b n t ∧ r.v = t.v) ∧
    (∀ b n a m, Rin a m b n →
      ∃ t r, Compare.Run R right b n t ∧ Compare.Run L left a m r ∧ t.v = r.v) := by
  sorry

theorem w1_refines (D₁ D₂ : W1Placement) :
    Refines w1Prog w1Prog "transfer_one" "transfer_two"
      (fun a m b n => (w1Contract D₁).pre a m ∧ (w1Contract D₂).pre b n)
      (fun a m b n r t =>
        (w1Contract D₁).post a m r.v r.mem ∧ (w1Contract D₂).post b n t.v t.mem ∧
          r.v = t.v) := by
  sorry

theorem w1_refines_rev (D₁ D₂ : W1Placement) :
    Refines w1Prog w1Prog "transfer_two" "transfer_one"
      (fun a m b n => (w1Contract D₂).pre a m ∧ (w1Contract D₁).pre b n)
      (fun a m b n r t =>
        (w1Contract D₂).post a m r.v r.mem ∧ (w1Contract D₁).post b n t.v t.mem ∧
          r.v = t.v) := by
  sorry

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
  sorry

theorem rel_iter_odd_stretch_witness :
    ∃ (M : SpecMachine) (Ψ : SourceResult → SourceResult → Prop)
      (μ : SState → RightToken M → Nat) (sL : SState) (tok : RightToken M),
      RelIterSim M Ψ μ sL tok := by
  sorry

/-! ## Forged right configuration negative control -/

theorem forged_right_config_no_terminal :
    ¬ ∃ tok : RightToken retOnlyMachine,
      tok.initial = retOnlyInit ∧ tok.config.state = retOnlyForged := by
  sorry

theorem forged_right_config_no_refines_terminal :
    ¬ ∃ tok : RightToken retOnlyMachine,
      tok.initial = retOnlyInit ∧ tok.config.state = retOnlyForged ∧
        ∃ r : SourceResult, RightTerminal tok r := by
  sorry

end Compare.Iris
