import Compare.Results.Correspondence
import Compare.Results.Counterexamples
import Compare.CTT.Checks
import Compare.Iris.Checks
import Compare.CTT.Fifo.Abstract
import Compare.CTT.Fifo.Ring
import Compare.CTT.Fifo.Replace
import Compare.Iris.Fifo.Abstract
import Compare.Iris.Fifo.Ring
import Compare.Iris.Fifo.Replace
import Compare.CTT.Examples.W0
import Compare.CTT.Examples.W1
import Compare.Iris.Examples.W0
import Compare.Iris.Examples.W1
import Compare.Shared.Statements
import Compare.Shared.LowLevel
import Compare.Shared.Workloads
import Compare.Shared.SourceBinding
import Compare.Shared.Coverage
import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun
import Sealean.C.Source.Progress
import Sealean.Contracts.Footprint
import Sealean.Contracts.Assertion
import Sealean.External.Compose

namespace Compare.Checks

open Compare Sealean Sealean.C.Source Sealean.Contracts Sealean.External
open Compare.Results

/-! ## Frozen statements shared by both arms -/

def twoStmtFrozenContract : SequentialContract :=
  { pre := fun args m => args = [] ∧ m = Mem.empty
    post := fun _ _ _ _ => True
    footprint := Footprint.empty
    faults := []
    assumptions := [] }

def frozenDecodeUndef : Val → Option Nat := fun v =>
  match v with
  | .undef => some 0
  | _ => none

def w1FrozenConclusion (D₁ D₂ : W1Placement) (F : Footprint) (a : List Val)
    (m₁ : Mem) (b : List Val) (m₂ : Mem) : Prop :=
  ∃ r t : SourceResult,
    Compare.Run w1Prog "transfer_one" a m₁ r ∧
    Compare.Run w1Prog "transfer_two" b m₂ t ∧
    Compare.RelatedOutputs D₁.toPlacement D₂.toPlacement
      (fun a m₁ b m₂ r t => (w1Contract D₁).post a m₁ r.v r.mem ∧
        (w1Contract D₂).post b m₂ t.v t.mem ∧ r.v = t.v)
      frozenDecodeUndef a m₁ r b m₂ t ∧
    WithinFootprint m₁ r.mem (D₁.toPlacement.writeFootprint.union F) ∧
    WithinFootprint m₂ t.mem (D₂.toPlacement.writeFootprint.union F)

/-! ## Frozen-statement ascriptions -/

theorem check_ctt_twoStmt_verified :
    Compare.Verified twoStmtProg "twoStmt" twoStmtFrozenContract := by
  exact Compare.CTT.twoStmtProcedure_verified

theorem check_iris_twoStmt_verified :
    Compare.Verified twoStmtProg "twoStmt" twoStmtFrozenContract := by
  exact Compare.Iris.twoStmt_Verified_from_bridge

theorem check_ctt_w0_verified (D : W0Placement) :
    Compare.Verified w0Prog "w0" (w0Contract D) := by
  exact Compare.CTT.w0_verified D

theorem check_iris_w0_verified (D : W0Placement) :
    Compare.Verified w0Prog "w0" (w0Contract D) := by
  exact Compare.Iris.w0_verified D

theorem check_ctt_w1_one_verified (D : W1Placement) :
    Compare.Verified w1Prog "transfer_one" (w1Contract D) := by
  exact Compare.CTT.w1_one_verified D

theorem check_iris_w1_one_verified (D : W1Placement) :
    Compare.Verified w1Prog "transfer_one" (w1Contract D) := by
  exact Compare.Iris.w1_one_verified D

theorem check_ctt_w1_two_verified (D : W1Placement) :
    Compare.Verified w1Prog "transfer_two" (w1Contract D) := by
  exact Compare.CTT.w1_two_verified D

theorem check_iris_w1_two_verified (D : W1Placement) :
    Compare.Verified w1Prog "transfer_two" (w1Contract D) := by
  exact Compare.Iris.w1_two_verified D

theorem check_ctt_w1_replacement (D₁ D₂ : W1Placement) (F : Footprint)
    (hF : ∀ l, l ∈ F → l ∉ D₁.toPlacement.writeFootprint ∧
      l ∉ D₂.toPlacement.writeFootprint)
    (a : List Val) (m₁ : Mem) (b : List Val) (m₂ : Mem)
    (hrel : Compare.RelatedInputs D₁.toPlacement D₂.toPlacement
      (fun a m₁ b m₂ => (w1Contract D₁).pre a m₁ ∧ (w1Contract D₂).pre b m₂)
      a m₁ b m₂) :
    w1FrozenConclusion D₁ D₂ F a m₁ b m₂ := by
  exact Compare.CTT.w1_replacement D₁ D₂ F hF a m₁ b m₂ hrel

theorem check_iris_w1_replacement (D₁ D₂ : W1Placement) (F : Footprint)
    (hF : ∀ l, l ∈ F → l ∉ D₁.toPlacement.writeFootprint ∧
      l ∉ D₂.toPlacement.writeFootprint)
    (a : List Val) (m₁ : Mem) (b : List Val) (m₂ : Mem)
    (hrel : Compare.RelatedInputs D₁.toPlacement D₂.toPlacement
      (fun a m₁ b m₂ => (w1Contract D₁).pre a m₁ ∧ (w1Contract D₂).pre b m₂)
      a m₁ b m₂) :
    w1FrozenConclusion D₁ D₂ F a m₁ b m₂ := by
  exact Compare.Iris.w1_replacement D₁ D₂ F hF a m₁ b m₂ hrel

/-! ## W2 controls -/

theorem check_ctt_ring_wrong_tail_mutation :
    FifoLayout.slotIndex .ring 2 1 3 = 0 ∧
    Compare.CTT.ringWrongTailIndex 2 1 3 = 1 ∧
    Compare.CTT.ringWrongTailIndex 2 1 3 < 3 ∧
    Compare.CTT.ringFifoRep w2PlacementWitness 3 [7, 9]
      (Compare.CTT.ringWitnessMem 2 [7, 9] 99) ∧
    Compare.CTT.w2SlotWord Compare.CTT.ringWrongTailMem w2PlacementWitness 0 = some 99 ∧
    Compare.CTT.w2SlotWord Compare.CTT.ringWrongTailMem w2PlacementWitness 1 = some 9 ∧
    Compare.CTT.w2SlotWord Compare.CTT.ringWrongTailMem w2PlacementWitness 2 = some 7 ∧
    Compare.CTT.w2SlotWord (Compare.CTT.ringWitnessMem 2 [7, 9] 99)
      w2PlacementWitness 0 = some 9 ∧
    ¬ Compare.CTT.ringFifoRep w2PlacementWitness 3 [7, 9]
      Compare.CTT.ringWrongTailMem := by
  exact Compare.CTT.ring_wrong_tail_mutation_rejected

theorem check_iris_ring_wrong_tail_mutation :
    FifoLayout.slotIndex .ring 2 1 3 = 0 ∧
    Compare.Iris.ringWrongTailIndex 2 1 3 = 1 ∧
    Compare.Iris.ringWrongTailIndex 2 1 3 < 3 ∧
    Compare.Iris.ringFifoRep w2PlacementWitness 3 [7, 9]
      (Compare.Iris.ringWitnessMem 2 [7, 9] 99) ∧
    Compare.Iris.w2SlotWord Compare.Iris.ringWrongTailMem w2PlacementWitness 0 = some 99 ∧
    Compare.Iris.w2SlotWord Compare.Iris.ringWrongTailMem w2PlacementWitness 1 = some 9 ∧
    Compare.Iris.w2SlotWord Compare.Iris.ringWrongTailMem w2PlacementWitness 2 = some 7 ∧
    Compare.Iris.w2SlotWord (Compare.Iris.ringWitnessMem 2 [7, 9] 99)
      w2PlacementWitness 0 = some 9 ∧
    ¬ Compare.Iris.ringFifoRep w2PlacementWitness 3 [7, 9]
      Compare.Iris.ringWrongTailMem := by
  exact Compare.Iris.ring_wrong_tail_mutation_rejected

theorem check_ctt_ring_full_push_control :
    ∃ res : SourceResult, Compare.Run w2RingProg "fifo_push"
      (Compare.CTT.w2PushArgs w2PlacementWitness 3 10)
      (Compare.CTT.ringWitnessMem 2 [7, 8, 9] 99) res ∧
    res.v = .int 1 ∧
    res.mem = Compare.CTT.ringWitnessMem 2 [7, 8, 9] 99 ∧
    Compare.CTT.ringFifoRep w2PlacementWitness 3 [7, 8, 9] res.mem := by
  exact Compare.CTT.ring_full_push_control

theorem check_iris_ring_full_push_control :
    ∃ res : SourceResult, Compare.Run w2RingProg "fifo_push"
      (Compare.Iris.w2PushArgs w2PlacementWitness 3 10)
      (Compare.Iris.ringWitnessMem 2 [7, 8, 9] 99) res ∧
    res.v = .int 1 ∧
    res.mem = Compare.Iris.ringWitnessMem 2 [7, 8, 9] 99 ∧
    Compare.Iris.ringFifoRep w2PlacementWitness 3 [7, 8, 9] res.mem := by
  exact Compare.Iris.ring_full_push_control

theorem check_ctt_ring_empty_pop_control :
    ∃ res : SourceResult, Compare.Run w2RingProg "fifo_pop"
      (Compare.CTT.w2PopArgs w2PlacementWitness 3)
      (Compare.CTT.ringWitnessMem 2 [] 99) res ∧
    res.v = .int 2 ∧
    res.mem = Compare.CTT.ringWitnessMem 2 [] 99 ∧
    Compare.CTT.ringFifoRep w2PlacementWitness 3 [] res.mem := by
  exact Compare.CTT.ring_empty_pop_control

theorem check_iris_ring_empty_pop_control :
    ∃ res : SourceResult, Compare.Run w2RingProg "fifo_pop"
      (Compare.Iris.w2PopArgs w2PlacementWitness 3)
      (Compare.Iris.ringWitnessMem 2 [] 99) res ∧
    res.v = .int 2 ∧
    res.mem = Compare.Iris.ringWitnessMem 2 [] 99 ∧
    Compare.Iris.ringFifoRep w2PlacementWitness 3 [] res.mem := by
  exact Compare.Iris.ring_empty_pop_control

/-! ## Framing checks -/

theorem check_ctt_bind_dependent (n : Nat) (hn : n < 2 ^ 31) :
    (Compare.CTT.bindDepType n).Member
      (initState (Compare.CTT.bindDepFunc n) (Compare.CTT.bindDepProg n) [] Mem.empty) := by
  exact Compare.CTT.bind_dependent_example n hn

theorem check_ctt_countdown_loop (start : Nat) :
    Compare.CTT.countdownType.Member
      ⟨Compare.CTT.countdownEnv start, Mem.empty, { funcs := [] }, STy.void,
        .loop Compare.CTT.countdownCond Compare.CTT.countdownBody,
        .seq (.ret none) .stop⟩ := by
  exact Compare.CTT.countdown_loop_member start

theorem check_ctt_frame_dependent_sequence (n : Nat) (hn : n < 2 ^ 31) (F : Footprint) :
    ({ (Compare.CTT.bindDepType n) with
        fp := (Compare.CTT.bindDepType n).fp.union F }).Member
      (initState (Compare.CTT.bindDepFunc n) (Compare.CTT.bindDepProg n) [] Mem.empty) := by
  exact Compare.Results.ctt_frame_dependent_sequence n hn F

theorem check_ctt_frame_iteration (start : Nat) (F : Footprint) :
    ({ (Compare.CTT.countdownType) with
        fp := Compare.CTT.countdownType.fp.union F }).Member
      ⟨Compare.CTT.countdownEnv start, Mem.empty, { funcs := [] }, STy.void,
        .loop Compare.CTT.countdownCond Compare.CTT.countdownBody,
        .seq (.ret none) .stop⟩ := by
  exact Compare.Results.ctt_frame_iteration start F

theorem check_iris_frame_dependent_sequence {M : Compare.Iris.SpecMachine}
    {Ψ : SourceResult → SourceResult → Prop}
    {env : Env} {m : Mem} {p : Program} {retTy : STy}
    {a b : SStmt} {k : SCont} {tok : Compare.Iris.RightToken M}
    (h : Compare.Iris.RelTrace M Ψ ⟨env, m, p, retTy, a, .seq b k⟩ tok) :
    Compare.Iris.RelTrace M Ψ ⟨env, m, p, retTy, .seq a b, k⟩ tok := by
  exact Compare.Results.iris_frame_dependent_sequence h

theorem check_iris_frame_third_resource {M : Compare.Iris.SpecMachine}
    {F : Footprint} {Ψ : SourceResult → SourceResult → Prop}
    {sL : SState} {tok : Compare.Iris.RightToken M} {P : Mem → Prop}
    (h : Compare.Iris.RelTraceF M F Ψ sL tok) (hP : Compare.Iris.FramedOn P F)
    (hpre : P sL.mem ∧ P tok.config.state.mem) :
    Compare.Iris.RelTrace M (fun rL rR => Ψ rL rR ∧ P rL.mem ∧ P rR.mem) sL tok := by
  exact Compare.Results.iris_frame_third_resource h hP hpre

theorem check_iris_frame_iteration {M : Compare.Iris.SpecMachine}
    {Ψ : SourceResult → SourceResult → Prop}
    {μ : SState → Compare.Iris.RightToken M → Nat}
    {sL : SState} {tok : Compare.Iris.RightToken M}
    (h : Compare.Iris.RelIterSim M Ψ μ sL tok) :
    ∃ rL rR : SourceResult, SHaltsTo sL (.ret rL.v rL.mem) ∧
      Compare.Iris.RightTerminal tok rR ∧ Ψ rL rR := by
  exact Compare.Results.iris_frame_iteration h

def check_iris_loop_access {p : Program} {retTy : STy} {c : SExpr}
    {body : SStmt} {k : SCont} {env : Env} {m : Mem} {R : Footprint}
    (h : evalCond env m c = .ok true) (hreads : Compare.Iris.CondReads env m c R) :
    Compare.Iris.StepAccess (Compare.Iris.loopHeadState p retTy c body k env m)
      (.step (Compare.Iris.loopBodyState p retTy c body k env m)) := by
  exact Compare.Results.iris_loop_access h hreads

/-! ## Correspondence ascriptions -/

theorem check_verified_unary {p : Program} {entry : String}
    {c : SequentialContract} (h : Compare.Verified p entry c) :
    Compare.Results.UnaryPublic p entry c.pre c.post c.footprint := by
  exact Compare.Results.verified_unary h

theorem check_ctt_membership_unary {P : Compare.CTT.Procedure}
    {c : SequentialContract} (h : Compare.CTT.ContractTyping P c) :
    Compare.Results.UnaryPublic P.prog P.entry c.pre c.post c.footprint := by
  exact Compare.Results.ctt_membership_unary h

theorem check_ctt_member_unary_at {p : Program} {entry : String} {f : SFunc}
    {T : Compare.CTT.CType} {args : List Val} {m : Mem}
    (hlookup : p.lookup entry = some f) (h : T.Member (initState f p args m)) :
    ∃ r : SourceResult, Compare.Run p entry args m r ∧
      T.post (initState f p args m) r.v r.mem ∧ WithinFootprint m r.mem T.fp := by
  exact Compare.Results.ctt_member_unary_at hlookup h

theorem check_iris_total_verification_unary {GF : _root_.Iris.BundledGFunctors}
    [_root_.Iris.InvGpreS GF] {p : Program} {entry : String} {f : SFunc}
    {c : SequentialContract} (hfn : p.lookup entry = some f)
    (h : ∀ args m, c.pre args m →
      Compare.Iris.TWPFor GF (Compare.Iris.Expr.initExpr f p args) m
        (fun r => c.post args m r.v r.mem ∧ WithinFootprint m r.mem c.footprint)) :
    Compare.Results.UnaryPublic p entry c.pre c.post c.footprint := by
  exact Compare.Results.iris_total_verification_unary hfn h

theorem check_ctt_binary_common_observation {ι : Type}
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
    Compare.Results.CommonObservation L R left right Rin decode := by
  exact Compare.Results.ctt_binary_common_observation h i hL hle hR hre hAdmL hAdmR
    Rin hRin decode hObs

theorem check_iris_binary_common_observation {L R : Program} {left right : String}
    {sigL sigR : List STy × STy} (hAdmL : AdmissionWitness L left sigL)
    (hAdmR : AdmissionWitness R right sigR)
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop}
    (h : Compare.Iris.Refines L R left right Rin Ψ)
    (decode : Val → Option Nat)
    (hΨ : ∀ a m b n r t, Rin a m b n → Ψ a m b n r t → decode r.v = decode t.v) :
    Compare.Results.CommonObservation L R left right Rin decode := by
  exact Compare.Results.iris_binary_common_observation hAdmL hAdmR h decode hΨ

theorem check_unary_equality_sufficient {L R : Program} {left right : String}
    {sigL sigR : List STy × STy} (hAdmL : AdmissionWitness L left sigL)
    (hAdmR : AdmissionWitness R right sigR)
    {preL preR : List Val → Mem → Prop}
    {postL postR : List Val → Mem → Val → Mem → Prop}
    {fpL fpR : Footprint}
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {decode : Val → Option Nat}
    (hL : Compare.Results.UnaryPublic L left preL postL fpL)
    (hR : Compare.Results.UnaryPublic R right preR postR fpR)
    (hPre : ∀ a m b n, Rin a m b n → preL a m ∧ preR b n)
    (hPost : ∀ a m b n (r t : SourceResult), Rin a m b n → postL a m r.v r.mem →
      postR b n t.v t.mem → decode r.v = decode t.v) :
    Compare.Results.CommonObservation L R left right Rin decode := by
  exact Compare.Results.unary_equality_sufficient hAdmL hAdmR hL hR hPre hPost

theorem check_iris_unary_lifting_common {L R : Program} {left right : String}
    {sigL sigR : List STy × STy} (hAdmL : AdmissionWitness L left sigL)
    (hAdmR : AdmissionWitness R right sigR)
    {SL SR : Compare.Iris.UnarySpec}
    (hL : SL.RealizedBy L left) (hR : SR.RealizedBy R right)
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {decode : Val → Option Nat}
    (hPre : ∀ a m b n, Rin a m b n → SL.pre a m ∧ SR.pre b n)
    (hPost : ∀ a m b n r t, SL.post a m r → SR.post b n t → decode r.v = decode t.v) :
    Compare.Results.CommonObservation L R left right Rin decode := by
  exact Compare.Results.iris_unary_lifting_common hAdmL hAdmR hL hR hPre hPost

theorem check_iris_refines_both_common_observation {L R : Program}
    {left right : String}
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop}
    (h : Compare.Iris.RefinesBoth L R left right Rin Ψ)
    {decode : Val → Option Nat}
    (hΨ : ∀ a m b n r t, Rin a m b n → Ψ a m b n r t → decode r.v = decode t.v) :
    Compare.Results.CommonObservation L R left right Rin decode ∧
      Compare.Results.CommonObservation R L right left
        (fun b n a m => Rin a m b n) decode := by
  exact Compare.Results.iris_refines_both_common_observation h hΨ

theorem check_common_observation_twoStmt :
    Compare.Results.CommonObservation twoStmtProg twoStmtProg "twoStmt" "twoStmt"
      (fun _ _ _ _ => True)
      (fun v => match v with | .int x => some x.toNat | _ => none) := by
  exact Compare.Results.common_observation_twoStmt

/-! ## Semantic falsification ascriptions -/

theorem check_semantic_unary_converse :
    Compare.Results.UnaryPublic twoStmtProg "twoStmt" (fun _ _ => True)
      (fun _ _ _ _ => True) Footprint.empty ∧
    Compare.Results.UnaryPublic constTwoProg "const2" (fun _ _ => True)
      (fun _ _ _ _ => True) Footprint.empty ∧
    ¬ Compare.Results.CommonObservation twoStmtProg constTwoProg "twoStmt" "const2"
      (fun _ _ _ _ => True)
      (fun v => match v with | .int x => some x.toNat | _ => none) := by
  exact Compare.Results.unary_converse_refuted

theorem check_semantic_overlap_rejected :
    ¬ Compare.Results.overlapPlacement.WellFormed ∧
      ∀ m : Mem, ¬ Compare.Results.overlapPlacement.Valid m := by
  exact Compare.Results.overlap_rejected

theorem check_semantic_hidden_read_rejected :
    ¬ Compare.Iris.ExprReads Compare.CTT.wordEnv (Compare.CTT.wordMemWith 0)
      Compare.Results.readWordExpr Footprint.empty := by
  exact Compare.Results.hidden_read_rejected

theorem check_semantic_restoration_write_rejected :
    SStep Compare.Results.wordStoreState (.step Compare.Results.wordStoreNextState) ∧
    (∀ hacc : Compare.Iris.StepAccess Compare.Results.wordStoreState
        (.step Compare.Results.wordStoreNextState), Loc.mk 1 0 ∈ hacc.writes) ∧
    Compare.Results.wordStoreMem.cell? 1 0 ≠
      (Compare.CTT.wordMemWith 0).cell? 1 0 := by
  exact Compare.Results.restoration_write_rejected

theorem check_semantic_forged_token_rejected :
    (¬ ∃ tok : Compare.Iris.RightToken Compare.Iris.retOnlyMachine,
      tok.initial = Compare.Iris.retOnlyInit ∧
        tok.config.state = Compare.Iris.retOnlyForged) ∧
    (¬ ∃ tok : Compare.Iris.RightToken Compare.Iris.retOnlyMachine,
      tok.initial = Compare.Iris.retOnlyInit ∧
        tok.config.state = Compare.Iris.retOnlyForged ∧
        ∃ r : SourceResult, Compare.Iris.RightTerminal tok r) := by
  exact Compare.Results.forged_token_rejected

theorem check_semantic_spin_total_correctness_refuted :
    Sealean.C.Source.checkProgram Sealean.C.Source.spinProg = true ∧
    Sealean.C.Source.AdmittedEntryState "spin"
      (initState Sealean.C.Source.spinFunc Sealean.C.Source.spinProg [] Mem.empty) ∧
    Sealean.C.Source.SDiverges
      (initState Sealean.C.Source.spinFunc Sealean.C.Source.spinProg [] Mem.empty) ∧
    ¬ Compare.Verified Sealean.C.Source.spinProg "spin"
      Compare.Results.spinTotalContract ∧
    ¬ Compare.CTT.ContractTyping
      { prog := Sealean.C.Source.spinProg, entry := "spin" }
      Compare.Results.spinTotalContract ∧
    ¬ Compare.Iris.TWPFor Compare.Iris.IrisGF
      (Compare.Iris.Expr.initExpr Sealean.C.Source.spinFunc
        Sealean.C.Source.spinProg []) Mem.empty (fun _ => True) := by
  exact Compare.Results.spin_total_correctness_refuted

/-! ## Separation of syntactic rejection and divergence -/

theorem check_syntactic_rejection :
    Sealean.C.Source.checkProgram Sealean.C.Source.callStuckProg = false ∧
    Sealean.C.Source.checkProgram Sealean.C.Source.unresolvedProg = false ∧
    Compare.CTT.w2HeadClientBody ≠ Compare.w2ClientExpectedBody ∧
    Compare.Iris.w2HeadClientBody ≠ Compare.w2ClientExpectedBody := by
  exact ⟨Sealean.C.Source.callStuck_unadmitted,
    Sealean.C.Source.unresolvedProg_not_check,
    (Compare.CTT.head_reading_client_violates_premise).2.1,
    (Compare.Iris.head_reading_client_violates_premise).2.1⟩

theorem check_divergence_separation :
    Sealean.C.Source.checkProgram Sealean.C.Source.spinProg = true ∧
    Sealean.C.Source.SDiverges
      (initState Sealean.C.Source.spinFunc Sealean.C.Source.spinProg [] Mem.empty) ∧
    ∀ o : SOutcome, ¬ SHaltsTo
      (initState Sealean.C.Source.spinFunc Sealean.C.Source.spinProg [] Mem.empty) o := by
  refine ⟨Sealean.C.Source.spinProg_check, Sealean.C.Source.spin_diverges, ?_⟩
  intro o
  exact Sealean.C.Source.spin_not_halts

/-! ## Assumption report -/

#print axioms Compare.Results.UnaryPublic
#print axioms Compare.Results.CommonObservation
#print axioms Compare.Results.verified_unary
#print axioms Compare.Results.ctt_membership_unary
#print axioms Compare.Results.ctt_member_unary_at
#print axioms Compare.Results.iris_total_verification_unary
#print axioms Compare.Results.common_observation_ctt_pair
#print axioms Compare.Results.ctt_binary_common_observation
#print axioms Compare.Results.iris_binary_common_observation
#print axioms Compare.Results.iris_unary_lifting_common
#print axioms Compare.Results.unary_equality_sufficient
#print axioms Compare.Results.iris_refines_both_common_observation
#print axioms Compare.Results.ctt_frame_dependent_sequence
#print axioms Compare.Results.ctt_frame_iteration
#print axioms Compare.Results.iris_frame_dependent_sequence
#print axioms Compare.Results.iris_frame_third_resource
#print axioms Compare.Results.iris_frame_iteration
#print axioms Compare.Results.iris_loop_access
#print axioms Compare.Results.common_observation_twoStmt
#print axioms Compare.Results.constTwoFunc
#print axioms Compare.Results.constTwoProg
#print axioms Compare.Results.overlapPlacement
#print axioms Compare.Results.readWordExpr
#print axioms Compare.Results.wordStoreMem
#print axioms Compare.Results.wordStoreState
#print axioms Compare.Results.wordStoreNextState
#print axioms Compare.Results.spinTotalContract
#print axioms Compare.Results.constTwo_halts
#print axioms Compare.Results.constTwo_run_any
#print axioms Compare.Results.twoStmt_unary
#print axioms Compare.Results.constTwo_unary
#print axioms Compare.Results.unary_converse_refuted
#print axioms Compare.Results.overlap_rejected
#print axioms Compare.Results.hidden_read_rejected
#print axioms Compare.Results.stepAccess_writes_covers_change
#print axioms Compare.Results.wordStore_step
#print axioms Compare.Results.restoration_write_rejected
#print axioms Compare.Results.forged_token_rejected
#print axioms Compare.Results.spin_total_correctness_refuted
#print axioms Compare.Checks.twoStmtFrozenContract
#print axioms Compare.Checks.frozenDecodeUndef
#print axioms Compare.Checks.w1FrozenConclusion
#print axioms Compare.Checks.check_ctt_twoStmt_verified
#print axioms Compare.Checks.check_iris_twoStmt_verified
#print axioms Compare.Checks.check_ctt_w0_verified
#print axioms Compare.Checks.check_iris_w0_verified
#print axioms Compare.Checks.check_ctt_w1_one_verified
#print axioms Compare.Checks.check_iris_w1_one_verified
#print axioms Compare.Checks.check_ctt_w1_two_verified
#print axioms Compare.Checks.check_iris_w1_two_verified
#print axioms Compare.Checks.check_ctt_w1_replacement
#print axioms Compare.Checks.check_iris_w1_replacement
#print axioms Compare.Checks.check_ctt_ring_wrong_tail_mutation
#print axioms Compare.Checks.check_iris_ring_wrong_tail_mutation
#print axioms Compare.Checks.check_ctt_ring_full_push_control
#print axioms Compare.Checks.check_iris_ring_full_push_control
#print axioms Compare.Checks.check_ctt_ring_empty_pop_control
#print axioms Compare.Checks.check_iris_ring_empty_pop_control
#print axioms Compare.Checks.check_ctt_bind_dependent
#print axioms Compare.Checks.check_ctt_countdown_loop
#print axioms Compare.Checks.check_ctt_frame_dependent_sequence
#print axioms Compare.Checks.check_ctt_frame_iteration
#print axioms Compare.Checks.check_iris_frame_dependent_sequence
#print axioms Compare.Checks.check_iris_frame_third_resource
#print axioms Compare.Checks.check_iris_frame_iteration
#print axioms Compare.Checks.check_iris_loop_access
#print axioms Compare.Checks.check_verified_unary
#print axioms Compare.Checks.check_ctt_membership_unary
#print axioms Compare.Checks.check_ctt_member_unary_at
#print axioms Compare.Checks.check_iris_total_verification_unary
#print axioms Compare.Checks.check_ctt_binary_common_observation
#print axioms Compare.Checks.check_iris_binary_common_observation
#print axioms Compare.Checks.check_unary_equality_sufficient
#print axioms Compare.Checks.check_iris_unary_lifting_common
#print axioms Compare.Checks.check_iris_refines_both_common_observation
#print axioms Compare.Checks.check_common_observation_twoStmt
#print axioms Compare.Checks.check_semantic_unary_converse
#print axioms Compare.Checks.check_semantic_overlap_rejected
#print axioms Compare.Checks.check_semantic_hidden_read_rejected
#print axioms Compare.Checks.check_semantic_restoration_write_rejected
#print axioms Compare.Checks.check_semantic_forged_token_rejected
#print axioms Compare.Checks.check_semantic_spin_total_correctness_refuted
#print axioms Compare.Checks.check_syntactic_rejection
#print axioms Compare.Checks.check_divergence_separation
#print axioms Compare.CTT.w0_verified
#print axioms Compare.Iris.w0_verified
#print axioms Compare.CTT.w1_one_verified
#print axioms Compare.Iris.w1_one_verified
#print axioms Compare.CTT.w1_two_verified
#print axioms Compare.Iris.w1_two_verified
#print axioms Compare.CTT.w2_fifo_replacement_all
#print axioms Compare.Iris.w2_fifo_replacement_all
#print axioms Compare.CTT.ring_wrong_tail_mutation_rejected
#print axioms Compare.Iris.ring_wrong_tail_mutation_rejected
#print axioms Compare.CTT.ring_full_push_control
#print axioms Compare.Iris.ring_full_push_control
#print axioms Compare.CTT.ring_empty_pop_control
#print axioms Compare.Iris.ring_empty_pop_control

end Compare.Checks
