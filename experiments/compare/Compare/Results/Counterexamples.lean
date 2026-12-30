import Compare.Results.Correspondence
import Compare.CTT.Rules
import Compare.Iris.StateInterp
import Compare.Iris.SpecMachine
import Compare.Iris.TWP
import Compare.Iris.Rel
import Compare.Iris.Adequacy
import Compare.Shared.Statements
import Compare.Shared.LowLevel
import Compare.Shared.Workloads
import Compare.Shared.SourceBinding
import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun
import Sealean.C.Source.Progress
import Sealean.Contracts.Footprint
import Sealean.Contracts.Assertion
import Sealean.External.Compose

namespace Compare.Results

open Compare Sealean Sealean.C.Source Sealean.Contracts Sealean.External

/-! ## Unary-converse counterexample -/

def constTwoFunc : SFunc :=
  { name := "const2", ret := STy.u32, params := [],
    body := SStmt.ret (some (SExpr.num 2 STy.int)) }

def constTwoProg : Program := { funcs := [constTwoFunc] }

def overlapPlacement : Placement :=
  { writable := [⟨1, 0, 4⟩, ⟨1, 2, 4⟩], readable := [], scratch := [] }

def readWordExpr : SExpr :=
  SExpr.index (SExpr.var "word" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32

def wordStoreMem : Mem :=
  match (Compare.CTT.wordMemWith 0).store .u32 1 0 (.int 7) with
  | .ok m' => m'
  | .error _ => Compare.CTT.wordMemWith 0

def wordStoreState : SState :=
  ⟨Compare.CTT.wordEnv, Compare.CTT.wordMemWith 0, { funcs := [] }, STy.u32,
    SStmt.assign
      (SLValue.index (SExpr.var "word" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32)
      (SExpr.num 7 STy.int),
    SCont.seq (SStmt.ret none) SCont.stop⟩

def wordStoreNextState : SState :=
  ⟨Compare.CTT.wordEnv, wordStoreMem, { funcs := [] }, STy.u32,
    SStmt.ret none, SCont.stop⟩

def spinTotalContract : SequentialContract :=
  { pre := fun _ _ => True
    post := fun _ _ _ _ => True
    footprint := Footprint.empty
    faults := []
    assumptions := [] }

/-! ## Counterexample theorems -/

theorem constTwo_halts (args : List Val) (m : Mem) :
    SHaltsTo (initState constTwoFunc constTwoProg args m) (.ret (.int 2) m) := by
  refine SHaltsTo.ret (SRunN.ret ?_)
  refine SStep.retSome (e := SExpr.num 2 STy.int) (v := .int 2) (v' := .int 2)
    ?_ ?_ (SResumeRet.stop (.int 2))
  · rfl
  · rfl

theorem constTwo_run_any (args : List Val) (m : Mem) :
    Compare.Run constTwoProg "const2" args m ⟨.int 2, m⟩ := by
  exact Compare.CTT.run_of_halts (p := constTwoProg) (entry := "const2")
    (args := args) (m := m) (v := .int 2) (m' := m) (f := constTwoFunc)
    (by decide) (constTwo_halts args m)

theorem twoStmt_unary :
    UnaryPublic twoStmtProg "twoStmt" (fun _ _ => True) (fun _ _ _ _ => True)
      Footprint.empty := by
  intro args m _hpre
  exact ⟨⟨.int 1, m⟩, twoStmtRun_any args m, trivial,
    WithinFootprint.refl m Footprint.empty⟩

theorem constTwo_unary :
    UnaryPublic constTwoProg "const2" (fun _ _ => True) (fun _ _ _ _ => True)
      Footprint.empty := by
  intro args m _hpre
  exact ⟨⟨.int 2, m⟩, constTwo_run_any args m, trivial,
    WithinFootprint.refl m Footprint.empty⟩

theorem unary_converse_refuted :
    UnaryPublic twoStmtProg "twoStmt" (fun _ _ => True) (fun _ _ _ _ => True)
      Footprint.empty ∧
    UnaryPublic constTwoProg "const2" (fun _ _ => True) (fun _ _ _ _ => True)
      Footprint.empty ∧
    ¬ CommonObservation twoStmtProg constTwoProg "twoStmt" "const2"
      (fun _ _ _ _ => True)
      (fun v => match v with | .int x => some x.toNat | _ => none) := by
  have hrun_det : ∀ {p : Program} {entry : String} {args : List Val} {m : Mem}
      {r t : SourceResult}, Compare.Run p entry args m r →
      Compare.Run p entry args m t → r = t := by
    intro p entry args m r t hr ht
    obtain ⟨⟨f, hf, hhal⟩, _⟩ := hr
    obtain ⟨⟨g, hg, hhalt⟩, _⟩ := ht
    have hfg : f = g := Option.some.inj (hf.symm.trans hg)
    subst g
    have heq := SHaltsTo_deterministic hhal hhalt
    injection heq with hv hm
    cases r with
    | mk rv rm =>
      cases t with
      | mk tv tm =>
        dsimp only at hv hm
        rw [hv, hm]
  refine ⟨twoStmt_unary, constTwo_unary, ?_⟩
  intro hobs
  obtain ⟨r, t, hr, ht, hdec⟩ := hobs [] Mem.empty [] Mem.empty trivial
  have hr1 : r = ⟨.int 1, Mem.empty⟩ := hrun_det hr (twoStmtRun_any [] Mem.empty)
  have ht2 : t = ⟨.int 2, Mem.empty⟩ := hrun_det ht (constTwo_run_any [] Mem.empty)
  subst r
  subst t
  exact absurd hdec (by decide)

theorem overlap_rejected :
    ¬ overlapPlacement.WellFormed ∧ ∀ m : Mem, ¬ overlapPlacement.Valid m := by
  have hnot : ¬ overlapPlacement.WellFormed := by
    intro hwf
    have h := hwf
    simp only [overlapPlacement, Placement.WellFormed, Placement.allRegions,
      List.append_nil] at h
    have hdisj : (⟨1, 0, 4⟩ : Region).Disjoint ⟨1, 2, 4⟩ := by
      have hstep := h
      unfold RegionsDisjoint at hstep
      exact hstep.1 ⟨1, 2, 4⟩ (by simp)
    have hmem1 : (⟨1, 2⟩ : Loc) ∈ (⟨1, 0, 4⟩ : Region).footprint := by
      rw [Region.footprint, Footprint.mem_range_iff]
      exact ⟨rfl, by decide, by decide⟩
    have hmem2 : (⟨1, 2⟩ : Loc) ∈ (⟨1, 2, 4⟩ : Region).footprint := by
      rw [Region.footprint, Footprint.mem_range_iff]
      exact ⟨rfl, by decide, by decide⟩
    exact (hdisj ⟨1, 2⟩ hmem1) hmem2
  refine ⟨hnot, ?_⟩
  intro m hvalid
  exact hnot hvalid.1

theorem hidden_read_rejected :
    ¬ Compare.Iris.ExprReads Compare.CTT.wordEnv (Compare.CTT.wordMemWith 0)
      readWordExpr Footprint.empty := by
  intro hreads
  have hshape : Compare.Iris.BlockShapeAgree (Compare.CTT.wordMemWith 0)
      (Compare.CTT.wordMemWith 1) := by
    refine ⟨rfl, ?_⟩
    intro b
    by_cases hb : b = 1 <;> simp [Compare.CTT.wordMemWith, Mem.block?, hb]
  have hagree : Compare.Iris.AgreesOn (Compare.CTT.wordMemWith 0)
      (Compare.CTT.wordMemWith 1) Footprint.empty := by
    refine ⟨rfl, hshape, ?_⟩
    intro l hl
    exact (Footprint.mem_empty l hl).elim
  have hstep := hreads (Compare.CTT.wordMemWith 1) hagree
  have h0 : evalExpr Compare.CTT.wordEnv (Compare.CTT.wordMemWith 0) readWordExpr =
      .ok (.int 0) := by rfl
  have h1 : evalExpr Compare.CTT.wordEnv (Compare.CTT.wordMemWith 1) readWordExpr =
      .ok (.int 1) := by rfl
  rw [h1, h0] at hstep
  injection hstep with hv
  injection hv with hx
  exact absurd hx (by decide)

theorem stepAccess_writes_covers_change {s s' : SState}
    {hacc : Compare.Iris.StepAccess s (.step s')} {l : Loc}
    (hne : s.mem.cell? l.block l.off ≠ s'.mem.cell? l.block l.off) :
    l ∈ hacc.writes := by
  have hbsa : Compare.Iris.BlockShapeAgree s.mem s.mem := by
    refine ⟨rfl, ?_⟩
    intro b
    cases hb : s.mem.block? b with
    | none => simp
    | some blk => simp
  have hagree : Compare.Iris.AgreesOn s.mem s.mem
      (hacc.reads.union hacc.writes) :=
    ⟨rfl, hbsa, fun _ _ => rfl⟩
  obtain ⟨o', hstep', htrans⟩ := hacc.read_step s.mem hagree
  have ho : o' = .step s' :=
    (Compare.Iris.SStep_unique hacc.step hstep').symm
  rw [ho] at htrans
  unfold Compare.Iris.OutcomeTransport at htrans
  obtain ⟨_, _, _, _, _, _, _, hout, _, _⟩ := htrans
  by_cases hnot : l ∈ hacc.writes
  · exact hnot
  · exact absurd (hout l hnot).symm hne

theorem wordStore_step : SStep wordStoreState (.step wordStoreNextState) := by
  refine SStep.assignHeap (e := SExpr.num 7 STy.int) (v := .int 7)
    (m' := wordStoreMem) ?_ ?_ ?_
  · rfl
  · rfl
  · exact SResume.seq

theorem restoration_write_rejected :
    SStep wordStoreState (.step wordStoreNextState) ∧
    (∀ hacc : Compare.Iris.StepAccess wordStoreState (.step wordStoreNextState),
      Loc.mk 1 0 ∈ hacc.writes) ∧
    wordStoreMem.cell? 1 0 ≠ (Compare.CTT.wordMemWith 0).cell? 1 0 := by
  have hcell : wordStoreMem.cell? 1 0 ≠ (Compare.CTT.wordMemWith 0).cell? 1 0 := by
    decide
  refine ⟨wordStore_step, ?_, hcell⟩
  intro hacc
  exact stepAccess_writes_covers_change (hacc := hacc) (l := Loc.mk 1 0)
    (Ne.symm hcell)

theorem forged_token_rejected :
    (¬ ∃ tok : Compare.Iris.RightToken Compare.Iris.retOnlyMachine,
      tok.initial = Compare.Iris.retOnlyInit ∧
        tok.config.state = Compare.Iris.retOnlyForged) ∧
    (¬ ∃ tok : Compare.Iris.RightToken Compare.Iris.retOnlyMachine,
      tok.initial = Compare.Iris.retOnlyInit ∧
        tok.config.state = Compare.Iris.retOnlyForged ∧
        ∃ r : SourceResult, Compare.Iris.RightTerminal tok r) := by
  exact ⟨Compare.Iris.forged_right_token_rejected,
    Compare.Iris.forged_right_config_no_refines_terminal⟩

theorem spin_total_correctness_refuted :
    Sealean.C.Source.checkProgram Sealean.C.Source.spinProg = true ∧
    Sealean.C.Source.AdmittedEntryState "spin"
      (initState Sealean.C.Source.spinFunc Sealean.C.Source.spinProg [] Mem.empty) ∧
    Sealean.C.Source.SDiverges
      (initState Sealean.C.Source.spinFunc Sealean.C.Source.spinProg [] Mem.empty) ∧
    ¬ Compare.Verified Sealean.C.Source.spinProg "spin" spinTotalContract ∧
    ¬ Compare.CTT.ContractTyping
      { prog := Sealean.C.Source.spinProg, entry := "spin" } spinTotalContract ∧
    ¬ Compare.Iris.TWPFor Compare.Iris.IrisGF
      (Compare.Iris.Expr.initExpr Sealean.C.Source.spinFunc
        Sealean.C.Source.spinProg []) Mem.empty (fun _ => True) := by
  have hnotver : ¬ Compare.Verified Sealean.C.Source.spinProg "spin" spinTotalContract := by
    intro hver
    obtain ⟨r, hrun, _⟩ := Compare.Iris.verified_run hver (args := []) (m := Mem.empty) trivial
    exact Compare.Iris.spin_no_Run ⟨r, hrun⟩
  refine ⟨Sealean.C.Source.spinProg_check, Sealean.C.Source.spin_admitted,
    Sealean.C.Source.spin_diverges, hnotver, ?_, ?_⟩
  · intro htyping
    exact hnotver (Compare.CTT.membership_implies_verified htyping)
  · exact Compare.Iris.spin_not_TWPFor (GF := Compare.Iris.IrisGF) (φ := fun _ => True)

end Compare.Results
