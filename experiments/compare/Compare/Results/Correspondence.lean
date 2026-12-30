import Compare.CTT.Proc
import Compare.CTT.Rules
import Compare.CTT.Loop
import Compare.CTT.Fifo.Abstract
import Compare.CTT.Fifo.Client
import Compare.CTT.Fifo.Replace
import Compare.CTT.Examples.W0
import Compare.CTT.Examples.W1
import Compare.Iris.Adequacy
import Compare.Iris.StateInterp
import Compare.Iris.Loop
import Compare.Iris.Rel
import Compare.Iris.Fifo.Abstract
import Compare.Iris.Fifo.Client
import Compare.Iris.Fifo.Replace
import Compare.Iris.Examples.W0
import Compare.Iris.Examples.W1
import Compare.Shared.Statements
import Compare.Shared.LowLevel
import Compare.Shared.Workloads
import Compare.Shared.SourceBinding
import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun
import Sealean.C.Source.Compose
import Sealean.Contracts.Footprint
import Sealean.Contracts.Assertion
import Sealean.External.Compose

namespace Compare.Results

open Compare Sealean Sealean.C.Source Sealean.Contracts Sealean.External

/-! ## Public statements -/

def UnaryPublic (p : Program) (entry : String) (pre : List Val → Mem → Prop)
    (post : List Val → Mem → Val → Mem → Prop) (fp : Footprint) : Prop :=
  ∀ args m, pre args m →
    ∃ r : SourceResult, Compare.Run p entry args m r ∧
      post args m r.v r.mem ∧ WithinFootprint m r.mem fp

def CommonObservation (L R : Program) (left right : String)
    (Rin : List Val → Mem → List Val → Mem → Prop)
    (decode : Val → Option Nat) : Prop :=
  ∀ a m b n, Rin a m b n →
    ∃ r t : SourceResult, Compare.Run L left a m r ∧ Compare.Run R right b n t ∧
      decode r.v = decode t.v

/-! ## Unary correspondence -/

theorem verified_unary {p : Program} {entry : String} {c : SequentialContract}
    (h : Compare.Verified p entry c) :
    UnaryPublic p entry c.pre c.post c.footprint := by
  intro args m hpre
  obtain ⟨r, hcr, hpost, _hagree, _hf, _ha⟩ :=
    Compare.Verified.satisfies h args m hpre
  obtain ⟨r', hrun'⟩ :=
    Compare.SingleThreadTheorem.iff_run.mp (Compare.Verified.toSingleThreadTheorem h)
      args m hpre
  have hrr : r = r' := by
    obtain ⟨f, hf, hhal⟩ := hcr
    obtain ⟨f', hf', hhalt⟩ := hrun'.1
    have hff : f = f' := Option.some.inj (hf.symm.trans hf')
    subst f'
    have heq := SHaltsTo_deterministic hhal hhalt
    injection heq with hv hm
    cases r with
    | mk rv rm =>
      cases r' with
      | mk rv' rm' =>
        dsimp only at hv hm
        rw [hv, hm]
  subst r
  exact ⟨r', hrun', hpost, h.2.2.2.1 args m hpre r' hrun'.1⟩

theorem ctt_membership_unary {P : Compare.CTT.Procedure}
    {c : SequentialContract} (h : Compare.CTT.ContractTyping P c) :
    UnaryPublic P.prog P.entry c.pre c.post c.footprint := by
  exact verified_unary (Compare.CTT.membership_implies_verified h)

theorem ctt_member_unary_at {p : Program} {entry : String} {f : SFunc}
    {T : Compare.CTT.CType} {args : List Val} {m : Mem}
    (hlookup : p.lookup entry = some f) (h : T.Member (initState f p args m)) :
    ∃ r : SourceResult, Compare.Run p entry args m r ∧
      T.post (initState f p args m) r.v r.mem ∧ WithinFootprint m r.mem T.fp := by
  obtain ⟨_hpre, v, m', hhalt, hpost, hfp⟩ := h
  exact ⟨⟨v, m'⟩, Compare.CTT.run_of_halts hlookup hhalt, hpost, hfp⟩

theorem iris_total_verification_unary {GF : _root_.Iris.BundledGFunctors}
    [_root_.Iris.InvGpreS GF] {p : Program} {entry : String} {f : SFunc}
    {c : SequentialContract} (hfn : p.lookup entry = some f)
    (h : ∀ args m, c.pre args m →
      Compare.Iris.TWPFor GF (Compare.Iris.Expr.initExpr f p args) m
        (fun r => c.post args m r.v r.mem ∧ WithinFootprint m r.mem c.footprint)) :
    UnaryPublic p entry c.pre c.post c.footprint := by
  intro args m hpre
  obtain ⟨r, hrun, hpost, hfp⟩ := Compare.Iris.run_of_TWPFor hfn (h args m hpre)
  exact ⟨r, hrun, hpost, hfp⟩

/-! ## Common observational theorem and binary judgments -/

theorem common_observation_ctt_pair {Obs : Type}
    {P Q : Compare.CTT.Procedure} {Out : Compare.CTT.OutputSpec Obs}
    {x y : Compare.CTT.Config} (h : Compare.CTT.ProcPairRel P Q Out x y) :
    ∃ r t : SourceResult, P.Run x.args x.mem r ∧ Q.Run y.args y.mem t ∧
      Out.rel x.args x.mem r.v r.mem ∧ Out.rel y.args y.mem t.v t.mem ∧
      Out.observe r = Out.observe t := by
  obtain ⟨_hfx, _hfy, r, t, hrun, hrun', hrel, hrel', hobs, _hres, _hres'⟩ := h
  exact ⟨r, t, hrun, hrun', hrel, hrel', hobs⟩

theorem ctt_binary_common_observation {ι : Type}
    {InOf : ι → Compare.CTT.PER Compare.CTT.Config}
    {OutOf : ι → Compare.CTT.OutputSpec (Option Nat)}
    {P Q : Compare.CTT.Package ι}
    (h : Compare.CTT.Package.Rel InOf OutOf P Q) (i : ι)
    {L R : Program} {left right : String} {sigL sigR : List STy × STy}
    (hL : (P.proc i).prog = L) (hle : (P.proc i).entry = left)
    (hR : (Q.proc i).prog = R) (hre : (Q.proc i).entry = right)
    (hAdmL : AdmissionWitness L left sigL) (hAdmR : AdmissionWitness R right sigR)
    (Rin : List Val → Mem → List Val → Mem → Prop)
    (hRin : ∀ a m b n, Rin a m b n →
      (InOf i).rel ⟨a, m, Footprint.empty⟩ ⟨b, n, Footprint.empty⟩)
    (decode : Val → Option Nat) (hObs : ∀ r : SourceResult, (OutOf i).observe r = decode r.v) :
    CommonObservation L R left right Rin decode := by
  intro a m b n hrin
  have hpair := h.2.1 i ⟨a, m, Footprint.empty⟩ ⟨b, n, Footprint.empty⟩ (hRin a m b n hrin)
  obtain ⟨_hfx, _hfy, r, t, hrun, hrun', hrel, hrel', hobs, _hres, _hres'⟩ := hpair
  refine ⟨r, t, ?_, ?_, ?_⟩
  · have hrun'' : Compare.Run L left a m r := by
      rw [← hL, ← hle]
      exact hrun
    exact hrun''
  · have hrun'' : Compare.Run R right b n t := by
      rw [← hR, ← hre]
      exact hrun'
    exact hrun''
  · rw [← hObs r, ← hObs t]
    exact hobs

theorem iris_binary_common_observation {L R : Program} {left right : String}
    {sigL sigR : List STy × STy} (hAdmL : AdmissionWitness L left sigL)
    (hAdmR : AdmissionWitness R right sigR)
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop}
    (h : Compare.Iris.Refines L R left right Rin Ψ)
    (decode : Val → Option Nat)
    (hΨ : ∀ a m b n r t, Rin a m b n → Ψ a m b n r t → decode r.v = decode t.v) :
    CommonObservation L R left right Rin decode := by
  intro a m b n hrin
  obtain ⟨r, t, hrun, hrun', hdecode⟩ := Compare.Iris.refines_decoded_eq h hΨ a m b n hrin
  exact ⟨r, t, hrun, hrun', hdecode⟩

theorem iris_unary_lifting_common {L R : Program} {left right : String}
    {sigL sigR : List STy × STy} (hAdmL : AdmissionWitness L left sigL)
    (hAdmR : AdmissionWitness R right sigR)
    {SL SR : Compare.Iris.UnarySpec}
    (hL : SL.RealizedBy L left) (hR : SR.RealizedBy R right)
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {decode : Val → Option Nat}
    (hPre : ∀ a m b n, Rin a m b n → SL.pre a m ∧ SR.pre b n)
    (hPost : ∀ a m b n r t, SL.post a m r → SR.post b n t → decode r.v = decode t.v) :
    CommonObservation L R left right Rin decode := by
  intro a m b n hrin
  obtain ⟨r, t, hrun, hrun', hdecode⟩ :=
    Compare.Iris.unary_lifting_compare
      (hL := hL) (hR := hR)
      (Ψ := fun a m b n r t => decode r.v = decode t.v) hPre hPost a m b n hrin
  exact ⟨r, t, hrun, hrun', hdecode⟩

theorem unary_equality_sufficient {L R : Program} {left right : String}
    {sigL sigR : List STy × STy} (hAdmL : AdmissionWitness L left sigL)
    (hAdmR : AdmissionWitness R right sigR)
    {preL preR : List Val → Mem → Prop}
    {postL postR : List Val → Mem → Val → Mem → Prop}
    {fpL fpR : Footprint}
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {decode : Val → Option Nat}
    (hL : UnaryPublic L left preL postL fpL)
    (hR : UnaryPublic R right preR postR fpR)
    (hPre : ∀ a m b n, Rin a m b n → preL a m ∧ preR b n)
    (hPost : ∀ a m b n (r t : SourceResult), Rin a m b n → postL a m r.v r.mem →
      postR b n t.v t.mem → decode r.v = decode t.v) :
    CommonObservation L R left right Rin decode := by
  intro a m b n hrin
  obtain ⟨hpreL, hpreR⟩ := hPre a m b n hrin
  obtain ⟨r, hrunL, hpostL, _⟩ := hL a m hpreL
  obtain ⟨t, hrunR, hpostR, _⟩ := hR b n hpreR
  exact ⟨r, t, hrunL, hrunR, hPost a m b n r t hrin hpostL hpostR⟩

theorem iris_refines_both_common_observation {L R : Program} {left right : String}
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop}
    (h : Compare.Iris.RefinesBoth L R left right Rin Ψ)
    {decode : Val → Option Nat}
    (hΨ : ∀ a m b n r t, Rin a m b n → Ψ a m b n r t → decode r.v = decode t.v) :
    CommonObservation L R left right Rin decode ∧
      CommonObservation R L right left (fun b n a m => Rin a m b n) decode := by
  obtain ⟨hLR, hRL⟩ := h
  constructor
  · intro a m b n hrin
    obtain ⟨r, t, hrun, hrun', hΨ'⟩ := Compare.Iris.refines_adequate hLR a m b n hrin
    exact ⟨r, t, hrun, hrun', hΨ a m b n r t hrin hΨ'⟩
  · intro b n a m hrin
    obtain ⟨t, r, hrunR, hrunL, hΨ'⟩ := Compare.Iris.refines_adequate hRL b n a m hrin
    exact ⟨t, r, hrunR, hrunL, (hΨ a m b n r t hrin hΨ').symm⟩

/-! ## Framing with dependent sequencing and iteration -/

theorem ctt_frame_dependent_sequence (n : Nat) (hn : n < 2 ^ 31) (F : Footprint) :
    ({ (Compare.CTT.bindDepType n) with
        fp := (Compare.CTT.bindDepType n).fp.union F }).Member
      (initState (Compare.CTT.bindDepFunc n) (Compare.CTT.bindDepProg n) [] Mem.empty) := by
  exact Compare.CTT.rule_frame (Compare.CTT.bindDepType n) _ F
    (Compare.CTT.bind_dependent_example n hn)

theorem ctt_frame_iteration (start : Nat) (F : Footprint) :
    ({ (Compare.CTT.countdownType) with
        fp := Compare.CTT.countdownType.fp.union F }).Member
      ⟨Compare.CTT.countdownEnv start, Mem.empty, { funcs := [] }, STy.void,
        .loop Compare.CTT.countdownCond Compare.CTT.countdownBody,
        .seq (.ret none) .stop⟩ := by
  exact Compare.CTT.rule_frame Compare.CTT.countdownType _ F
    (Compare.CTT.countdown_loop_member start)

theorem iris_frame_dependent_sequence {M : Compare.Iris.SpecMachine}
    {Ψ : SourceResult → SourceResult → Prop}
    {env : Env} {m : Mem} {p : Program} {retTy : STy}
    {a b : SStmt} {k : SCont} {tok : Compare.Iris.RightToken M}
    (h : Compare.Iris.RelTrace M Ψ ⟨env, m, p, retTy, a, .seq b k⟩ tok) :
    Compare.Iris.RelTrace M Ψ ⟨env, m, p, retTy, .seq a b, k⟩ tok := by
  exact Compare.Iris.relTrace_seq_left h

theorem iris_frame_third_resource {M : Compare.Iris.SpecMachine}
    {F : Footprint} {Ψ : SourceResult → SourceResult → Prop}
    {sL : SState} {tok : Compare.Iris.RightToken M} {P : Mem → Prop}
    (h : Compare.Iris.RelTraceF M F Ψ sL tok) (hP : Compare.Iris.FramedOn P F)
    (hpre : P sL.mem ∧ P tok.config.state.mem) :
    Compare.Iris.RelTrace M (fun rL rR => Ψ rL rR ∧ P rL.mem ∧ P rR.mem) sL tok := by
  exact Compare.Iris.relTraceF_frame h hP hpre

theorem iris_frame_iteration {M : Compare.Iris.SpecMachine}
    {Ψ : SourceResult → SourceResult → Prop}
    {μ : SState → Compare.Iris.RightToken M → Nat}
    {sL : SState} {tok : Compare.Iris.RightToken M}
    (h : Compare.Iris.RelIterSim M Ψ μ sL tok) :
    ∃ rL rR : SourceResult, SHaltsTo sL (.ret rL.v rL.mem) ∧
      Compare.Iris.RightTerminal tok rR ∧ Ψ rL rR := by
  exact Compare.Iris.relIterSim_adequacy h

def iris_loop_access {p : Program} {retTy : STy} {c : SExpr}
    {body : SStmt} {k : SCont} {env : Env} {m : Mem} {R : Footprint}
    (h : evalCond env m c = .ok true) (hreads : Compare.Iris.CondReads env m c R) :
    Compare.Iris.StepAccess (Compare.Iris.loopHeadState p retTy c body k env m)
      (.step (Compare.Iris.loopBodyState p retTy c body k env m)) := by
  exact Compare.Iris.stepAccess_loop_true h hreads

theorem common_observation_twoStmt :
    CommonObservation twoStmtProg twoStmtProg "twoStmt" "twoStmt"
      (fun _ _ _ _ => True)
      (fun v => match v with | .int x => some x.toNat | _ => none) := by
  intro a m b n _hrin
  exact ⟨⟨.int 1, m⟩, ⟨.int 1, n⟩, twoStmtRun_any a m, twoStmtRun_any b n, rfl⟩

end Compare.Results
