import Compare.Iris.Language
import Compare.Iris.Adequacy
import Compare.Iris.StateInterp
import Compare.Iris.TWP
import Iris.ProofMode
import Iris.ProgramLogic.TotalAdequacy
import Sealean.C.Source.Exec
import Sealean.C.Source.Fragment
import Sealean.C.Source.SourceRun
import Sealean.Contracts.Footprint
import Sealean.External.Compose

namespace Compare.Iris

open Sealean Sealean.C.Source Sealean.Contracts Sealean.External
open _root_.Iris _root_.Iris.BI _root_.Iris.Std _root_.Iris.Std.PartialMap
  _root_.Auth _root_.FromMathlib

/-! ## Loop ghost and state vocabulary -/

structure LoopGhost (G : Type) where
  inv : G → Env → Mem → Prop
  rank : G → Env → Mem → Nat

def loopHeadState (p : Program) (retTy : STy) (c : SExpr) (body : SStmt)
    (k : SCont) (env : Env) (m : Mem) : SState :=
  ⟨env, m, p, retTy, .loop c body, k⟩

def loopBodyState (p : Program) (retTy : STy) (c : SExpr) (body : SStmt)
    (k : SCont) (env : Env) (m : Mem) : SState :=
  ⟨env, m, p, retTy, body, .loop c body k⟩

/-! ## Source loop-step and access binding lemmas -/

private theorem agreesOn_mono {m m' : Mem} {fp fq : Footprint}
    (hsub : ∀ l, l ∈ fp → l ∈ fq) (h : AgreesOn m m' fq) : AgreesOn m m' fp := by
  rcases h with ⟨hn, hb, hc⟩
  exact ⟨hn, hb, fun l hl => hc l (hsub l hl)⟩

theorem loop_true_step {p : Program} {retTy : STy} {c : SExpr} {body : SStmt}
    {k : SCont} {env : Env} {m : Mem} (h : evalCond env m c = .ok true) :
    SStep (loopHeadState p retTy c body k env m)
      (.step (loopBodyState p retTy c body k env m)) := by
  exact SStep.loopEnter (SResume.loopTrue h)

theorem loop_false_seq_step {p : Program} {retTy : STy} {c : SExpr}
    {body rest : SStmt} {k : SCont} {env : Env} {m : Mem}
    (h : evalCond env m c = .ok false) :
    SStep (loopHeadState p retTy c body (.seq rest k) env m)
      (.step ⟨env, m, p, retTy, rest, k⟩) := by
  exact SStep.loopEnter (SResume.loopFalse h SResume.seq)

theorem loop_fault_step {p : Program} {retTy : STy} {c : SExpr} {body : SStmt}
    {k : SCont} {env : Env} {m : Mem} {f : Fault}
    (h : evalCond env m c = .error f) :
    SStep (loopHeadState p retTy c body k env m) (.fault f) := by
  exact SStep.loopEnter (SResume.loopFault h)

def stepAccess_loop_true {p : Program} {retTy : STy} {c : SExpr}
    {body : SStmt} {k : SCont} {env : Env} {m : Mem} {R : Footprint}
    (h : evalCond env m c = .ok true) (hreads : CondReads env m c R) :
    StepAccess (loopHeadState p retTy c body k env m)
      (.step (loopBodyState p retTy c body k env m)) := by
  refine ⟨R, Footprint.empty, loop_true_step h, ?_⟩
  intro μ hA
  have hR : AgreesOn m μ R :=
    agreesOn_mono (fun l hl => (Footprint.mem_union R Footprint.empty l).mpr (Or.inl hl)) hA
  have hcondμ : evalCond env μ c = .ok true := by
    rw [hreads μ hR]
    exact h
  refine ⟨.step (loopBodyState p retTy c body k env μ), ?_, ?_⟩
  · exact SStep.loopEnter (SResume.loopTrue hcondμ)
  · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · exact hA.1.symm
    · exact hA.2.1
    · intro l _; rfl
    · intro l _; rfl
    · intro l hl; exact (Footprint.mem_empty l hl).elim

def stepAccess_loop_false_seq {p : Program} {retTy : STy} {c : SExpr}
    {body rest : SStmt} {k : SCont} {env : Env} {m : Mem} {R : Footprint}
    (h : evalCond env m c = .ok false) (hreads : CondReads env m c R) :
    StepAccess (loopHeadState p retTy c body (.seq rest k) env m)
      (.step ⟨env, m, p, retTy, rest, k⟩) := by
  refine ⟨R, Footprint.empty, loop_false_seq_step h, ?_⟩
  intro μ hA
  have hR : AgreesOn m μ R :=
    agreesOn_mono (fun l hl => (Footprint.mem_union R Footprint.empty l).mpr (Or.inl hl)) hA
  have hcondμ : evalCond env μ c = .ok false := by
    rw [hreads μ hR]
    exact h
  refine ⟨.step ⟨env, μ, p, retTy, rest, k⟩, ?_, ?_⟩
  · exact SStep.loopEnter (SResume.loopFalse hcondμ SResume.seq)
  · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · exact hA.1.symm
    · exact hA.2.1
    · intro l _; rfl
    · intro l _; rfl
    · intro l hl; exact (Footprint.mem_empty l hl).elim

/-! ## Main Iris TWP loop rule -/

theorem rule_loop {hlc : Iris.HasLC}
    [iG : Iris.IrisGS_gen hlc Expr HeapGF] {γ : GName}
    {priv pub : Footprint} {snap : Mem} {M0 : HeapMap}
    {p : Program} {retTy : STy} {c : SExpr} {body : SStmt} {k : SCont}
    {G : Type} {g0 : G} {env0 : Env} {m0 : Mem} (L : LoopGhost G)
    {φ : SourceResult → Prop}
    (hSI : StateIso iG γ priv pub snap)
    (hshape0 : HeapShape2 priv pub snap m0)
    (hdom0 : CellDomain M0 priv) (hcont0 : CellContents M0 m0)
    (hInit : L.inv g0 env0 m0)
    (hGuard : ∀ g env m, L.inv g env m → ∃ b : Bool, evalCond env m c = .ok b)
    (hTrueAccess : ∀ g env m, L.inv g env m → evalCond env m c = .ok true →
      StepAccess (loopHeadState p retTy c body k env m)
        (.step (loopBodyState p retTy c body k env m)))
    (hFalse : ∀ g env m M, L.inv g env m → HeapShape2 priv pub snap m →
      CellDomain M priv → CellContents M m → evalCond env m c = .ok false →
      ∃ s' : SState, SResume env m p retTy k (.step s') ∧
        HeapShape2 priv pub snap s'.mem ∧ CellDomain M priv ∧
        CellContents M s'.mem ∧
        Nonempty (StepAccess (loopHeadState p retTy c body k env m) (.step s')) ∧
        (heapOwn γ M -∗ WP (Expr.runningExpr s') @ Iris.Stuckness.NotStuck ;
          ⊤ [{ r, iprop(⌜φ r⌝) }]))
    (hBody : ∀ g env m M, L.inv g env m → HeapShape2 priv pub snap m →
      CellDomain M priv → CellContents M m → evalCond env m c = .ok true →
      (∀ g' env' m' M', L.inv g' env' m' → L.rank g' env' m' < L.rank g env m →
        HeapShape2 priv pub snap m' → CellDomain M' priv → CellContents M' m' →
        evalCond env' m' c = .ok true →
        heapOwn γ M' -∗ WP (Expr.runningExpr (loopBodyState p retTy c body k env' m')) @
          Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]) →
      heapOwn γ M -∗ WP (Expr.runningExpr (loopBodyState p retTy c body k env m)) @
        Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]) :
    heapOwn γ M0 -∗ WP (Expr.runningExpr (loopHeadState p retTy c body k env0 m0)) @
      Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }] := by
  have bodyWP : ∀ (n : Nat) (g : G) (env : Env) (m : Mem) (M : HeapMap),
      L.rank g env m = n → L.inv g env m → HeapShape2 priv pub snap m →
      CellDomain M priv → CellContents M m → evalCond env m c = .ok true →
      heapOwn γ M -∗
        WP (Expr.runningExpr (loopBodyState p retTy c body k env m)) @
          Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }] := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro g env m M hrank hinv hshape hdom hcont hcond
      refine hBody g env m M hinv hshape hdom hcont hcond ?_
      intro g' env' m' M' hinv' hlt hshape' hdom' hcont' hcond'
      have hltn : L.rank g' env' m' < n := by
        rw [← hrank]
        exact hlt
      exact ih (L.rank g' env' m') hltn g' env' m' M' rfl hinv'
        hshape' hdom' hcont' hcond'
  have headWP : ∀ (g : G) (env : Env) (m : Mem) (M : HeapMap),
      L.inv g env m → HeapShape2 priv pub snap m → CellDomain M priv →
      CellContents M m →
      heapOwn γ M -∗
        WP (Expr.runningExpr (loopHeadState p retTy c body k env m)) @
          Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }] := by
    intro g env m M hinv hshape hdom hcont
    obtain ⟨b, hb⟩ := hGuard g env m hinv
    cases b with
    | false =>
      obtain ⟨s', _hres, hshapes, hdoms, hconts, haccN, hwp⟩ :=
        hFalse g env m M hinv hshape hdom hcont hb
      let hacc : StepAccess (loopHeadState p retTy c body k env m) (.step s') :=
        Classical.choice haccN
      exact twp_step_continue (hlc := hlc) (iG := iG) (γ := γ) (priv := priv)
        (pub := pub) (snap := snap) (M := M) (M' := M)
        (s := loopHeadState p retTy c body k env m) (s' := s') (φ := φ)
        (fun σ ns obs nt => hSI σ ns obs nt)
        hshape hshapes hdom hcont hdoms hconts hacc hwp
    | true =>
      exact twp_step_continue (hlc := hlc) (iG := iG) (γ := γ) (priv := priv)
        (pub := pub) (snap := snap) (M := M) (M' := M)
        (s := loopHeadState p retTy c body k env m)
        (s' := loopBodyState p retTy c body k env m) (φ := φ)
        (fun σ ns obs nt => hSI σ ns obs nt)
        hshape hshape hdom hcont hdom hcont
        (hTrueAccess g env m hinv hb)
        (bodyWP (L.rank g env m) g env m M rfl hinv hshape hdom hcont hb)
  exact headWP g0 env0 m0 M0 hInit hshape0 hdom0 hcont0

/-! ## TWPFor packaging of the loop rule -/

theorem rule_loop_TWPFor {p : Program} {retTy : STy} {c : SExpr} {body : SStmt}
    {k : SCont} {G : Type} {g0 : G} {env0 : Env} {m0 : Mem} (L : LoopGhost G)
    {priv pub : Footprint} {φ : SourceResult → Prop}
    (hclosed : priv.Closed)
    (hcell : ∀ l ∈ priv, ∃ v, m0.cell? l.block l.off = some v)
    (hshape0 : HeapShape2 priv pub m0 m0)
    (hInit : L.inv g0 env0 m0)
    (hGuard : ∀ g env m, L.inv g env m → ∃ b : Bool, evalCond env m c = .ok b)
    (hTrueAccess : ∀ g env m, L.inv g env m → evalCond env m c = .ok true →
      StepAccess (loopHeadState p retTy c body k env m)
        (.step (loopBodyState p retTy c body k env m)))
    (hFalse : ∀ {hlc' : Iris.HasLC} [iG' : Iris.IrisGS_gen hlc' Expr HeapGF]
      (γ : GName) (M : HeapMap) (g : G) (env : Env) (m : Mem),
      StateIso iG' γ priv pub m0 →
      L.inv g env m → HeapShape2 priv pub m0 m → CellDomain M priv →
      CellContents M m → evalCond env m c = .ok false →
      ∃ s' : SState, SResume env m p retTy k (.step s') ∧
        HeapShape2 priv pub m0 s'.mem ∧ CellDomain M priv ∧
        CellContents M s'.mem ∧
        Nonempty (StepAccess (loopHeadState p retTy c body k env m) (.step s')) ∧
        (heapOwn γ M -∗ WP (Expr.runningExpr s') @ Iris.Stuckness.NotStuck ;
          ⊤ [{ r, iprop(⌜φ r⌝) }]))
    (hBody : ∀ {hlc' : Iris.HasLC} [iG' : Iris.IrisGS_gen hlc' Expr HeapGF]
      (γ : GName) (M : HeapMap) (g : G) (env : Env) (m : Mem),
      StateIso iG' γ priv pub m0 →
      L.inv g env m → HeapShape2 priv pub m0 m → CellDomain M priv →
      CellContents M m → evalCond env m c = .ok true →
      (∀ g' env' m' M', L.inv g' env' m' → L.rank g' env' m' < L.rank g env m →
        HeapShape2 priv pub m0 m' → CellDomain M' priv → CellContents M' m' →
        evalCond env' m' c = .ok true →
        heapOwn γ M' -∗ WP (Expr.runningExpr (loopBodyState p retTy c body k env' m')) @
          Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]) →
      heapOwn γ M -∗ WP (Expr.runningExpr (loopBodyState p retTy c body k env m)) @
        Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]) :
    TWPFor HeapGF (Expr.runningExpr (loopHeadState p retTy c body k env0 m0)) m0 φ := by
  intro hlc
  iintro %Hinv
  letI : Iris.InvGS_gen hlc HeapGF := Hinv
  imod (heap_init (hlc := hlc) m0 priv hclosed hcell) with
    ⟨%γ, %M0, Hauth, Hown, %hfacts⟩
  have hcont0 : CellContents M0 m0 := hfacts.2.1
  have hdom0 : CellDomain M0 priv := hfacts.2.2
  let stateI := physStateI γ priv pub Footprint.empty m0
  iexists stateI, (fun _ => iprop(True)),
    (fun _ _ _ _ => Iris.fupd_intro)
  dsimp only
  imodintro
  letI iG : Iris.IrisGS_gen hlc Compare.Iris.Expr HeapGF :=
    { stateInterp := stateI
      invGS := Hinv
      numLatersPerStep := fun _ => 0
      forkPost := fun _ => iprop(True)
      stateInterp_mono := fun _ _ _ _ => Iris.fupd_intro }
  have hSI : StateIso iG γ priv pub m0 := fun _ _ _ _ => rfl
  have hF' : ∀ g env m M, L.inv g env m → HeapShape2 priv pub m0 m →
      CellDomain M priv → CellContents M m → evalCond env m c = .ok false →
      ∃ s' : SState, SResume env m p retTy k (.step s') ∧
        HeapShape2 priv pub m0 s'.mem ∧ CellDomain M priv ∧
        CellContents M s'.mem ∧
        Nonempty (StepAccess (loopHeadState p retTy c body k env m) (.step s')) ∧
        (heapOwn γ M -∗ WP (Expr.runningExpr s') @ Iris.Stuckness.NotStuck ;
          ⊤ [{ r, iprop(⌜φ r⌝) }]) := by
    intro g env m M hinv hshape hdom hcont hfalse
    exact hFalse (hlc' := hlc) (iG' := iG) γ M g env m hSI hinv hshape hdom hcont hfalse
  have hB' : ∀ g env m M, L.inv g env m → HeapShape2 priv pub m0 m →
      CellDomain M priv → CellContents M m → evalCond env m c = .ok true →
      (∀ g' env' m' M', L.inv g' env' m' → L.rank g' env' m' < L.rank g env m →
        HeapShape2 priv pub m0 m' → CellDomain M' priv → CellContents M' m' →
        evalCond env' m' c = .ok true →
        heapOwn γ M' -∗ WP (Expr.runningExpr (loopBodyState p retTy c body k env' m')) @
          Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]) →
      heapOwn γ M -∗ WP (Expr.runningExpr (loopBodyState p retTy c body k env m)) @
        Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }] := by
    intro g env m M hinv hshape hdom hcont hcond hIH
    exact hBody (hlc' := hlc) (iG' := iG) γ M g env m hSI hinv hshape hdom hcont hcond hIH
  have hWP : heapOwn γ M0 -∗
      WP (Expr.runningExpr (loopHeadState p retTy c body k env0 m0)) @
        Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }] :=
    rule_loop (hlc := hlc) (iG := iG) (γ := γ) (priv := priv) (pub := pub)
      (snap := m0) (M0 := M0) (p := p) (retTy := retTy) (c := c) (body := body)
      (k := k) (G := G) (g0 := g0) (env0 := env0) (m0 := m0) (φ := φ) L
      hSI hshape0 hdom0 hcont0 hInit hGuard hTrueAccess hF' hB'
  isplitl [Hauth]
  · iunfold stateI
    iunfold physStateI
    iunfold physInterp
    iexists M0
    iunfold heapAuth at Hauth
    iframe Hauth
    ipureintro
    exact ⟨hcont0, hdom0, hshape0⟩
  · iapply hWP $$ Hown

/-! ## Total normalisation and return corollary -/

theorem rule_loop_normalizes {p : Program} {retTy : STy} {c : SExpr}
    {body : SStmt} {k : SCont} {env : Env} {m : Mem} {φ : SourceResult → Prop}
    (h : TWPFor HeapGF (Expr.runningExpr (loopHeadState p retTy c body k env m)) m φ) :
    Relation.StronglyNormalizing Iris.ProgramLogic.Language.ErasedStep
        ([Expr.runningExpr (loopHeadState p retTy c body k env m)], m) ∧
      ∃ r : SourceResult,
        SHaltsTo (loopHeadState p retTy c body k env m) (.ret r.v r.mem) ∧ φ r := by
  have hSN := stronglyNormalizing_of_TWPFor h
  have had := adequate_running_of_TWPFor h
  have hNF := adequate_noFork_of_adequate had
  have hCFG : ConfigOK ([Expr.runningExpr (loopHeadState p retTy c body k env m)], m) :=
    trivial
  obtain ⟨r, hreach, hQ⟩ := exists_done_of_adequateNoFork_sn hSN hCFG hNF
  exact ⟨hSN, ⟨r, haltsTo_of_reachable_done hreach, hQ.1⟩⟩

/-! ## Guard fault derivation, rejection and witness -/

theorem rule_loop_guard_fault {p : Program} {retTy : STy} {c : SExpr}
    {body : SStmt} {k : SCont} {env : Env} {m : Mem} {f : Fault}
    (h : evalCond env m c = .error f) :
    SStep (loopHeadState p retTy c body k env m) (.fault f) ∧
      SHaltsTo (loopHeadState p retTy c body k env m) (.fault f) := by
  refine ⟨loop_fault_step h, ?_⟩
  exact SHaltsTo.fault (SRunN.fault (loop_fault_step h))

theorem rule_loop_guard_fault_not_TWPFor {p : Program} {retTy : STy} {c : SExpr}
    {body : SStmt} {k : SCont} {env : Env} {m : Mem} {f : Fault}
    {φ : SourceResult → Prop} (h : evalCond env m c = .error f) :
    ¬ TWPFor HeapGF (Expr.runningExpr (loopHeadState p retTy c body k env m)) m φ := by
  intro htwp
  have hres := rule_loop_normalizes htwp
  obtain ⟨r, hhalts, _⟩ := hres.2
  have hf := (rule_loop_guard_fault (p := p) (retTy := retTy) (c := c)
    (body := body) (k := k) (env := env) (m := m) (f := f) h).2
  have heq := SHaltsTo_deterministic hhalts hf
  cases heq

theorem rule_loop_guard_fault_witness :
    evalCond (fun _ => none) Mem.empty (.var "missing" STy.u32) =
        .error .unboundVariable ∧
      SStep (loopHeadState { funcs := [] } STy.void (.var "missing" STy.u32)
          .skip .stop (fun _ => none) Mem.empty) (.fault .unboundVariable) ∧
      ¬ TWPFor HeapGF
          (Expr.runningExpr (loopHeadState { funcs := [] } STy.void
            (.var "missing" STy.u32) .skip .stop (fun _ => none) Mem.empty))
          Mem.empty (fun _ => True) := by
  have hguard : evalCond (fun _ => none) Mem.empty (.var "missing" STy.u32) =
      .error .unboundVariable := by
    simp [Sealean.C.Source.evalCond, Sealean.C.Source.evalExpr]
  refine ⟨hguard, (rule_loop_guard_fault (p := { funcs := [] }) (retTy := STy.void)
    (c := .var "missing" STy.u32) (body := .skip) (k := .stop)
    (env := fun _ => none) (m := Mem.empty) (f := .unboundVariable) hguard).1, ?_⟩
  exact rule_loop_guard_fault_not_TWPFor (p := { funcs := [] }) (retTy := STy.void)
    (c := .var "missing" STy.u32) (body := .skip) (k := .stop)
    (env := fun _ => none) (m := Mem.empty) (f := .unboundVariable)
    (φ := fun _ => True) hguard

/-! ## Countdown loop vocabulary -/

def countdownCond : SExpr :=
  SExpr.cmp SCmpOp.ne (SExpr.var "i" STy.u32) (SExpr.num 0 STy.int)

def countdownBody : SStmt :=
  SStmt.assign (SLValue.var "i" STy.u32)
    (SExpr.arith SArithOp.sub (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32)

def countdownEnv (n : Nat) : Env :=
  fun x => if x = "i" then some (.int (n : Int)) else none

def countdownGoal : SourceResult → Prop :=
  fun r => r.v = .undef ∧ r.mem = Mem.empty

def countdownLoopState (start : Nat) : SState :=
  loopHeadState { funcs := [] } STy.void countdownCond countdownBody
    (.seq (.ret none) .stop) (countdownEnv start) Mem.empty

/-! ## Countdown TWP rule and zero/one/several witnesses -/

private theorem normalize32_nonneg (x : Int) : 0 ≤ Val.normalize 32 x :=
  Int.emod_nonneg x (by decide)

private theorem normalize32_lt (x : Int) : Val.normalize 32 x < (2 : Int) ^ 32 :=
  Int.emod_lt_of_pos x (by decide)

private theorem normalize32_eq_of_range {x : Int} (h0 : 0 ≤ x)
    (hlt : x < (2 : Int) ^ 32) : Val.normalize 32 x = x :=
  Int.emod_eq_of_lt h0 hlt

private def countdownWord (x : Int) : Nat := (Val.normalize 32 x).toNat

private theorem countdownWord_lt (x : Int) : countdownWord x < 2 ^ 32 := by
  have h0 := normalize32_nonneg x
  have hlt := normalize32_lt x
  have hcast : ((Val.normalize 32 x).toNat : Int) = Val.normalize 32 x :=
    Int.toNat_of_nonneg h0
  have hpow : ((2 ^ 32 : Nat) : Int) = (2 : Int) ^ 32 := rfl
  have hNat : ((countdownWord x : Nat) : Int) < ((2 ^ 32 : Nat) : Int) := by
    unfold countdownWord
    rw [hcast, hpow]
    exact hlt
  exact_mod_cast hNat

private theorem countdownWord_eq_zero_iff (x : Int) :
    countdownWord x = 0 ↔ Val.normalize 32 x = 0 := by
  constructor
  · intro h
    have hnn := normalize32_nonneg x
    have hcast : ((Val.normalize 32 x).toNat : Int) = Val.normalize 32 x :=
      Int.toNat_of_nonneg hnn
    have hh : (Val.normalize 32 x).toNat = 0 := h
    rw [← hcast, hh]
    rfl
  · intro h
    rw [countdownWord, h]
    rfl

private theorem decide_countdownWord_ne_zero (x : Int) :
    decide (Val.normalize 32 x ≠ 0) = decide (countdownWord x ≠ 0) := by
  by_cases h : Val.normalize 32 x = 0
  · have hw : countdownWord x = 0 := (countdownWord_eq_zero_iff x).mpr h
    simp [h, hw]
  · have hw : countdownWord x ≠ 0 := by
      intro hh
      exact h ((countdownWord_eq_zero_iff x).mp hh)
    simp [h, hw]

private theorem castVal_u32_u32_norm (x : Int) :
    castVal STy.u32 STy.u32 (.int x) = .ok (.int (Val.normalize 32 x)) := by
  simp [castVal, STy.target, Val.cast, Ty.interpret,
    Ty.isSigned, Ty.isInteger, Val.normalize]

private theorem castVal_u32_u32_range {x : Int} (h0 : 0 ≤ x)
    (hlt : x < (2 : Int) ^ 32) :
    castVal STy.u32 STy.u32 (.int x) = .ok (.int x) := by
  rw [castVal_u32_u32_norm x, normalize32_eq_of_range h0 hlt]

private theorem castVal_int_u32_one :
    castVal STy.int STy.u32 (.int 1) = .ok (.int 1) := by
  simp [castVal, STy.target, Val.cast, Ty.interpret,
    Ty.isSigned, Ty.isInteger, Ty.bitWidth,
    Val.signedValue, Val.normalize]

private theorem normalize32_one : Val.normalize 32 (1 : Int) = 1 := by
  rw [normalize32_eq_of_range (by decide) (by decide)]

private theorem val_arith_sub_u32_norm (w : Int) (h0 : 0 ≤ w)
    (hlt : w < (2 : Int) ^ 32) :
    Val.arith Ty.u32 .sub (.int w) (.int 1) =
      .ok (.int (Val.normalize 32 (w - 1))) := by
  have hw : Val.normalize 32 w = w := normalize32_eq_of_range h0 hlt
  simp [Val.arith, Ty.interpret, Ty.isSigned,
    Ty.bitWidth, Val.ofSigned, hw, normalize32_one]

private theorem evalExpr_countdownBody {env : Env} {m : Mem} {x : Int}
    (henv : env "i" = some (.int x)) :
    evalExpr env m
      (SExpr.arith SArithOp.sub (SExpr.var "i" STy.u32)
        (SExpr.num 1 STy.int) STy.u32) =
      .ok (.int (Val.normalize 32 (Val.normalize 32 x - 1))) := by
  have ha : evalExpr env m (.var "i" STy.u32) = .ok (.int x) := by
    simp [Sealean.C.Source.evalExpr, henv]
  have hb : evalExpr env m (.num 1 STy.int) = .ok (.int 1) := rfl
  rw [Sealean.C.Source.Fragment.frag_evalExpr_arith (op := SArithOp.sub)
    (a := .var "i" STy.u32) (b := .num 1 STy.int) (t := STy.u32)
    (va := .int x) (vb := .int 1) ha hb]
  have hca : castVal (SExpr.var "i" STy.u32).ty STy.u32 (.int x) =
      .ok (.int (Val.normalize 32 x)) := castVal_u32_u32_norm x
  have hcb : castVal (SExpr.num 1 STy.int).ty STy.u32 (.int 1) =
      .ok (.int 1) := castVal_int_u32_one
  rw [hca, hcb]
  exact val_arith_sub_u32_norm (Val.normalize 32 x)
    (normalize32_nonneg x) (normalize32_lt x)

private theorem normalize32_sub_one_of_pos {x : Int}
    (hne : Val.normalize 32 x ≠ 0) :
    Val.normalize 32 (Val.normalize 32 x - 1) = Val.normalize 32 x - 1 := by
  have h0 := normalize32_nonneg x
  have hlt := normalize32_lt x
  have hpos : 0 < Val.normalize 32 x := by omega
  exact normalize32_eq_of_range (by omega) (by omega)

private theorem countdownWord_sub_one_lt {x : Int}
    (hne : Val.normalize 32 x ≠ 0) :
    countdownWord (Val.normalize 32 x - 1) < countdownWord x := by
  have h0 := normalize32_nonneg x
  have hlt := normalize32_lt x
  have hpos : 0 < Val.normalize 32 x := by omega
  have hnorm : Val.normalize 32 (Val.normalize 32 x - 1) = Val.normalize 32 x - 1 :=
    normalize32_sub_one_of_pos hne
  unfold countdownWord
  rw [hnorm]
  have ha : (((Val.normalize 32 x - 1).toNat : Nat) : Int) = Val.normalize 32 x - 1 :=
    Int.toNat_of_nonneg (by omega)
  have hb : (((Val.normalize 32 x).toNat : Nat) : Int) = Val.normalize 32 x :=
    Int.toNat_of_nonneg h0
  have hInt : (((Val.normalize 32 x - 1).toNat : Nat) : Int) <
      (((Val.normalize 32 x).toNat : Nat) : Int) := by
    rw [ha, hb]
    omega
  exact_mod_cast hInt

private theorem evalCond_countdown {env : Env} {m : Mem} {x : Int}
    (henv : env "i" = some (.int x)) :
    evalCond env m countdownCond = .ok (decide (countdownWord x ≠ 0)) := by
  unfold countdownCond
  have ha : evalExpr env m (.var "i" STy.u32) = .ok (.int x) := by
    simp [Sealean.C.Source.evalExpr, henv]
  have hb : evalExpr env m (.num 0 STy.int) = .ok (.int 0) := rfl
  have hcmp := Sealean.C.Source.Fragment.frag_evalExpr_cmp (env := env) (m := m) (op := SCmpOp.ne)
    (a := .var "i" STy.u32) (b := .num 0 STy.int)
    (tc := STy.u32) (va := .int x) (vb := .int 0)
    rfl ha hb
  unfold Sealean.C.Source.evalCond
  rw [hcmp]
  have hca : castVal (SExpr.var "i" STy.u32).ty STy.u32 (.int x) =
      .ok (.int (Val.normalize 32 x)) := castVal_u32_u32_norm x
  have hcb : castVal (SExpr.num 0 STy.int).ty STy.u32 (.int 0) =
      .ok (.int 0) := rfl
  simp [hca, hcb, Val.compare, Val.truthy]
  exact decide_countdownWord_ne_zero x

private theorem condReads_countdown (env : Env) (m : Mem) :
    CondReads env m countdownCond Footprint.empty := by
  unfold countdownCond
  have h := condReads_cmp (env := env) (m := m) (op := SCmpOp.ne)
    (a := SExpr.var "i" STy.u32) (b := SExpr.num 0 STy.int)
    (Ra := Footprint.empty) (Rb := Footprint.empty)
    (exprReads_var env m "i" STy.u32) (exprReads_num env m 0 STy.int)
  simpa [Footprint.union, Footprint.empty] using h

private def countdownInv (g : Nat) (env : Env) (m : Mem) : Prop :=
  g < 2 ^ 32 ∧
    (∃ x : Int, env "i" = some (.int x) ∧ countdownWord x = g) ∧
    m = Mem.empty

private def countdownRank (g : Nat) (_env : Env) (_m : Mem) : Nat := g

private def countdownGhost : LoopGhost Nat :=
  { inv := countdownInv
    rank := countdownRank }

private theorem heapShape2_empty :
    HeapShape2 Footprint.empty Footprint.empty Mem.empty Mem.empty := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl; exact (Footprint.mem_empty l hl).elim
  · intro l hl; exact (Footprint.mem_empty l hl).elim
  · intro l hl; exact (Footprint.mem_empty l hl).elim
  · refine ⟨rfl, ?_⟩
    intro b
    simp [Mem.empty, Mem.block?]
  · intro b o _ _ _; rfl
  · intro l _; rfl

private theorem mem_eq_empty_of_heapAgreesOutside_empty {m' : Mem}
    (h : HeapAgreesOutside Mem.empty m' Footprint.empty) : m' = Mem.empty := by
  obtain ⟨_hcell, hnext, hblock⟩ := h
  cases m' with
  | mk blocks' next' =>
    have hnext' : next' = 1 := by
      simpa [Mem.empty] using hnext
    have hblocks : blocks' = fun _ => none := by
      funext b
      have hb := hblock b
      simp only [Mem.empty, Mem.block?] at hb
      cases h2 : blocks' b with
      | none => rfl
      | some blk' => simp [h2] at hb
    subst hnext'
    subst hblocks
    rfl

private def stepAccess_of_assign {s s' : SState}
    (hstep : SStep s (.step s')) (hmem : s'.mem = s.mem)
    (hstepMem : ∀ μ : Mem, SStep { s with mem := μ } (.step { s' with mem := μ })) :
    StepAccess s (.step s') := by
  refine ⟨Footprint.empty, Footprint.empty, hstep, ?_⟩
  intro μ hA
  refine ⟨.step { s' with mem := μ }, hstepMem μ, ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmem]; exact hA.1.symm
  · rw [hmem]; exact hA.2.1
  · intro l _
    exact congrArg (fun mm : Mem => mm.cell? l.block l.off) hmem
  · intro l _; rfl
  · intro l hl; exact (Footprint.mem_empty l hl).elim

private def stepAccess_retNone (env : Env) (m : Mem) (p : Program) :
    StepAccess ⟨env, m, p, STy.void, .ret none, .stop⟩ (.ret .undef m) := by
  refine ⟨Footprint.empty, Footprint.empty, ?_, ?_⟩
  · exact SStep.retNone rfl (SResumeRet.stop .undef)
  · intro μ _
    refine ⟨.ret .undef μ, ?_, rfl⟩
    exact SStep.retNone (env := env) (m := μ) (p := p) (k := .stop) rfl
      (SResumeRet.stop .undef)

private noncomputable def stepAccess_cd_assign_true
    {p : Program} {retTy : STy} {k : SCont} {env : Env} {x : Int}
    (henv : env "i" = some (.int x)) (hwne : Val.normalize 32 x ≠ 0)
    (hcond : evalCond (Env.update env "i" (.int (Val.normalize 32 x - 1)))
      Mem.empty countdownCond = .ok true) :
    StepAccess
      ⟨env, Mem.empty, p, retTy, countdownBody,
        .loop countdownCond countdownBody k⟩
      (.step ⟨Env.update env "i" (.int (Val.normalize 32 x - 1)),
        Mem.empty, p, retTy, countdownBody, .loop countdownCond countdownBody k⟩) := by
  let env' : Env := Env.update env "i" (.int (Val.normalize 32 x - 1))
  have henv' : env' "i" = some (.int (Val.normalize 32 x - 1)) := by
    simp [env', Env.update]
  have hval : ∀ m : Mem, evalExpr env m
      (SExpr.arith SArithOp.sub (SExpr.var "i" STy.u32)
        (SExpr.num 1 STy.int) STy.u32) =
      .ok (.int (Val.normalize 32 x - 1)) := by
    intro m
    have h := evalExpr_countdownBody (env := env) (m := m) henv
    rwa [normalize32_sub_one_of_pos hwne] at h
  have hcast : castVal STy.u32 STy.u32 (.int (Val.normalize 32 x - 1)) =
      .ok (.int (Val.normalize 32 x - 1)) := by
    apply castVal_u32_u32_range
    · have h0 := normalize32_nonneg x
      have hpos : 0 < Val.normalize 32 x := by omega
      omega
    · have hlt := normalize32_lt x
      omega
  have hguard' : ∀ m : Mem, evalCond env' m countdownCond = .ok true := by
    intro m
    have h3 := hcond
    rw [evalCond_countdown (env := env') (m := Mem.empty)
      (x := Val.normalize 32 x - 1) henv'] at h3
    have hdec : decide (countdownWord (Val.normalize 32 x - 1) ≠ 0) = true := by
      injection h3
    have h1 : evalCond env' m countdownCond =
        .ok (decide (countdownWord (Val.normalize 32 x - 1) ≠ 0)) :=
      evalCond_countdown (env := env') (m := m)
        (x := Val.normalize 32 x - 1) henv'
    rw [h1]
    simp [hdec]
  have mkStep : ∀ m' : Mem, SStep
      ⟨env, m', p, retTy, countdownBody, .loop countdownCond countdownBody k⟩
      (.step ⟨env', m', p, retTy, countdownBody,
        .loop countdownCond countdownBody k⟩) := by
    intro m'
    apply SStep.assignLocal (v := .int (Val.normalize 32 x - 1))
      (v' := .int (Val.normalize 32 x - 1))
    · exact hval m'
    · exact hcast
    · exact SResume.loopTrue (hguard' m')
  exact stepAccess_of_assign (mkStep Mem.empty) rfl (fun μ => mkStep μ)

private noncomputable def stepAccess_cd_assign_false
    {p : Program} {retTy : STy} {env : Env} {x : Int}
    (henv : env "i" = some (.int x)) (hwne : Val.normalize 32 x ≠ 0)
    (hcond : evalCond (Env.update env "i" (.int (Val.normalize 32 x - 1)))
      Mem.empty countdownCond = .ok false) :
    StepAccess
      ⟨env, Mem.empty, p, retTy, countdownBody,
        .loop countdownCond countdownBody (.seq (.ret none) .stop)⟩
      (.step ⟨Env.update env "i" (.int (Val.normalize 32 x - 1)),
        Mem.empty, p, retTy, .ret none, .stop⟩) := by
  let env' : Env := Env.update env "i" (.int (Val.normalize 32 x - 1))
  have henv' : env' "i" = some (.int (Val.normalize 32 x - 1)) := by
    simp [env', Env.update]
  have hval : ∀ m : Mem, evalExpr env m
      (SExpr.arith SArithOp.sub (SExpr.var "i" STy.u32)
        (SExpr.num 1 STy.int) STy.u32) =
      .ok (.int (Val.normalize 32 x - 1)) := by
    intro m
    have h := evalExpr_countdownBody (env := env) (m := m) henv
    rwa [normalize32_sub_one_of_pos hwne] at h
  have hcast : castVal STy.u32 STy.u32 (.int (Val.normalize 32 x - 1)) =
      .ok (.int (Val.normalize 32 x - 1)) := by
    apply castVal_u32_u32_range
    · have h0 := normalize32_nonneg x
      have hpos : 0 < Val.normalize 32 x := by omega
      omega
    · have hlt := normalize32_lt x
      omega
  have hguard' : ∀ m : Mem, evalCond env' m countdownCond = .ok false := by
    intro m
    have h3 := hcond
    rw [evalCond_countdown (env := env') (m := Mem.empty)
      (x := Val.normalize 32 x - 1) henv'] at h3
    have hdec : decide (countdownWord (Val.normalize 32 x - 1) ≠ 0) = false := by
      injection h3
    have h1 : evalCond env' m countdownCond =
        .ok (decide (countdownWord (Val.normalize 32 x - 1) ≠ 0)) :=
      evalCond_countdown (env := env') (m := m)
        (x := Val.normalize 32 x - 1) henv'
    rw [h1]
    simp [hdec]
  have mkStep : ∀ m' : Mem, SStep
      ⟨env, m', p, retTy, countdownBody,
        .loop countdownCond countdownBody (.seq (.ret none) .stop)⟩
      (.step ⟨env', m', p, retTy, .ret none, .stop⟩) := by
    intro m'
    apply SStep.assignLocal (v := .int (Val.normalize 32 x - 1))
      (v' := .int (Val.normalize 32 x - 1))
    · exact hval m'
    · exact hcast
    · exact SResume.loopFalse (hguard' m') SResume.seq
  exact stepAccess_of_assign (mkStep Mem.empty) rfl (fun μ => mkStep μ)

theorem countdown_loop_TWPFor (start : Nat) :
    TWPFor HeapGF (Expr.runningExpr (countdownLoopState start)) Mem.empty countdownGoal := by
  refine rule_loop_TWPFor (p := { funcs := [] }) (retTy := STy.void)
    (c := countdownCond) (body := countdownBody) (k := .seq (.ret none) .stop)
    (G := Nat) (g0 := countdownWord (start : Int)) (env0 := countdownEnv start)
    (m0 := Mem.empty) (L := countdownGhost) (priv := Footprint.empty)
    (pub := Footprint.empty) (φ := countdownGoal) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Footprint.closed_empty
  · intro l hl; exact (Footprint.mem_empty l hl).elim
  · exact heapShape2_empty
  · refine ⟨countdownWord_lt (start : Int), ?_, rfl⟩
    refine ⟨(start : Int), ?_, rfl⟩
    simp [countdownEnv]
  · intro g env m hinv
    obtain ⟨x, henv, _⟩ := hinv.2.1
    exact ⟨decide (countdownWord x ≠ 0), evalCond_countdown henv⟩
  · intro g env m hinv hcond
    exact stepAccess_loop_true (p := { funcs := [] }) (retTy := STy.void)
      (c := countdownCond) (body := countdownBody) (k := .seq (.ret none) .stop)
      (env := env) (m := m) (R := Footprint.empty) hcond
      (condReads_countdown env m)
  · intro hlc' iG' γ M g env m hSI hinv hshape hdom hcont hfalse
    have hm : m = Mem.empty := hinv.2.2
    subst hm
    let sExit : SState :=
      ⟨env, Mem.empty, { funcs := [] }, STy.void, .ret none, .stop⟩
    have hacc : StepAccess
        (loopHeadState { funcs := [] } STy.void countdownCond countdownBody
          (.seq (.ret none) .stop) env Mem.empty) (.step sExit) :=
      stepAccess_loop_false_seq (p := { funcs := [] }) (retTy := STy.void)
        (c := countdownCond) (body := countdownBody) (rest := .ret none)
        (k := .stop) (env := env) (m := Mem.empty) (R := Footprint.empty)
        hfalse (condReads_countdown env Mem.empty)
    refine ⟨sExit, ?_, hshape, hdom, hcont, ⟨hacc⟩, ?_⟩
    · exact SResume.seq
    · have haccRet : StepAccess sExit (.ret .undef Mem.empty) :=
        stepAccess_retNone env Mem.empty { funcs := [] }
      refine twp_step_return (hlc := hlc') (iG := iG') (γ := γ)
        (priv := Footprint.empty) (pub := Footprint.empty) (snap := Mem.empty)
        (M := M) (s := sExit) (v := .undef) (m' := Mem.empty)
        (φ := countdownGoal) hSI hshape hdom hcont haccRet ?_
      intro mstar hAgree
      exact ⟨rfl, mem_eq_empty_of_heapAgreesOutside_empty hAgree⟩
  · intro hlc' iG' γ M g env m hSI hinv hshape hdom hcont hcond hIH
    have hm : m = Mem.empty := hinv.2.2
    subst hm
    obtain ⟨x, henv, hword⟩ := hinv.2.1
    have hguardT := hcond
    rw [evalCond_countdown (m := Mem.empty) henv] at hguardT
    have hdec : decide (countdownWord x ≠ 0) = true := by
      injection hguardT
    have hne : countdownWord x ≠ 0 := of_decide_eq_true hdec
    have hwne : Val.normalize 32 x ≠ 0 := by
      intro hwz
      exact hne ((countdownWord_eq_zero_iff x).mpr hwz)
    let w' : Int := Val.normalize 32 x - 1
    let env' : Env := Env.update env "i" (.int w')
    have henv' : env' "i" = some (.int w') := by
      simp [env', Env.update]
    let g' : Nat := countdownWord w'
    have hguard' : evalCond env' Mem.empty countdownCond = .ok (decide (g' ≠ 0)) := by
      have h := evalCond_countdown (env := env') (m := Mem.empty) (x := w') henv'
      simpa [g'] using h
    have hlt : countdownRank g' env' Mem.empty < countdownRank g env Mem.empty := by
      dsimp only [countdownRank]
      have hlt' := countdownWord_sub_one_lt (x := x) hwne
      rw [hword] at hlt'
      dsimp only [g', w']
      exact hlt'
    have hinv' : countdownInv g' env' Mem.empty :=
      ⟨countdownWord_lt w', ⟨w', henv', rfl⟩, rfl⟩
    by_cases hg'zero : g' = 0
    · have hcondF : evalCond env' Mem.empty countdownCond = .ok false := by
        rw [hguard']
        simp [hg'zero]
      let sExit : SState :=
        ⟨env', Mem.empty, { funcs := [] }, STy.void, .ret none, .stop⟩
      have hacc : StepAccess
          ⟨env, Mem.empty, { funcs := [] }, STy.void, countdownBody,
            .loop countdownCond countdownBody (.seq (.ret none) .stop)⟩
          (.step sExit) :=
        stepAccess_cd_assign_false (p := { funcs := [] }) (retTy := STy.void)
          (env := env) (x := x) henv hwne hcondF
      have haccRet : StepAccess sExit (.ret .undef Mem.empty) :=
        stepAccess_retNone env' Mem.empty { funcs := [] }
      have hnextExit : heapOwn γ M -∗
          WP (Expr.runningExpr sExit) @ Iris.Stuckness.NotStuck ;
            ⊤ [{ r, iprop(⌜countdownGoal r⌝) }] := by
        refine twp_step_return (hlc := hlc') (iG := iG') (γ := γ)
          (priv := Footprint.empty) (pub := Footprint.empty) (snap := Mem.empty)
          (M := M) (s := sExit) (v := .undef) (m' := Mem.empty)
          (φ := countdownGoal) hSI hshape hdom hcont haccRet ?_
        intro mstar hAgree
        exact ⟨rfl, mem_eq_empty_of_heapAgreesOutside_empty hAgree⟩
      exact twp_assignLocal (hlc := hlc') (iG := iG') (γ := γ)
        (priv := Footprint.empty) (pub := Footprint.empty) (snap := Mem.empty)
        (M := M) (M' := M) (env := env) (m := Mem.empty)
        (p := { funcs := [] }) (retTy := STy.void)
        (x := "i") (t := STy.u32)
        (rhs := SExpr.arith SArithOp.sub (SExpr.var "i" STy.u32)
          (SExpr.num 1 STy.int) STy.u32)
        (k := .loop countdownCond countdownBody (.seq (.ret none) .stop))
        (s' := sExit) (v := .int w') (v' := .int w')
        (φ := countdownGoal) hSI hshape hshape hdom hcont hdom hcont
        hacc.step hacc hnextExit
    · have hcondT : evalCond env' Mem.empty countdownCond = .ok true := by
        rw [hguard']
        simp [hg'zero]
      have hacc : StepAccess
          ⟨env, Mem.empty, { funcs := [] }, STy.void, countdownBody,
            .loop countdownCond countdownBody (.seq (.ret none) .stop)⟩
          (.step ⟨env', Mem.empty, { funcs := [] }, STy.void, countdownBody,
            .loop countdownCond countdownBody (.seq (.ret none) .stop)⟩) :=
        stepAccess_cd_assign_true (p := { funcs := [] }) (retTy := STy.void)
          (k := .seq (.ret none) .stop) (env := env) (x := x)
          henv hwne hcondT
      have hnext : heapOwn γ M -∗
          WP (Expr.runningExpr (loopBodyState { funcs := [] } STy.void
            countdownCond countdownBody (.seq (.ret none) .stop) env' Mem.empty)) @
              Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜countdownGoal r⌝) }] :=
        hIH g' env' Mem.empty M hinv' hlt hshape hdom hcont hcondT
      exact twp_assignLocal (hlc := hlc') (iG := iG') (γ := γ)
        (priv := Footprint.empty) (pub := Footprint.empty) (snap := Mem.empty)
        (M := M) (M' := M) (env := env) (m := Mem.empty)
        (p := { funcs := [] }) (retTy := STy.void)
        (x := "i") (t := STy.u32)
        (rhs := SExpr.arith SArithOp.sub (SExpr.var "i" STy.u32)
          (SExpr.num 1 STy.int) STy.u32)
        (k := .loop countdownCond countdownBody (.seq (.ret none) .stop))
        (s' := ⟨env', Mem.empty, { funcs := [] }, STy.void, countdownBody,
          .loop countdownCond countdownBody (.seq (.ret none) .stop)⟩)
        (v := .int w') (v' := .int w')
        (φ := countdownGoal) hSI hshape hshape hdom hcont hdom hcont
        hacc.step hacc hnext

theorem rule_loop_witness_zero :
    TWPFor HeapGF (Expr.runningExpr (countdownLoopState 0)) Mem.empty countdownGoal := by
  exact countdown_loop_TWPFor 0

theorem rule_loop_witness_one :
    TWPFor HeapGF (Expr.runningExpr (countdownLoopState 1)) Mem.empty countdownGoal := by
  exact countdown_loop_TWPFor 1

theorem rule_loop_witness_several :
    TWPFor HeapGF (Expr.runningExpr (countdownLoopState 3)) Mem.empty countdownGoal := by
  exact countdown_loop_TWPFor 3

/-! ## Spin divergence witness and TWP rejection -/

theorem spin_loop_guard_true :
    evalCond (Sealean.C.Source.bindParams [] []) Mem.empty (.num 1 STy.int) = .ok true := by
  rfl

theorem spin_loop_step_repeats :
    SStep ⟨Sealean.C.Source.bindParams [] [], Mem.empty, spinProg, STy.u64, .skip,
        .loop (.num 1 STy.int) .skip .stop⟩
      (.step ⟨Sealean.C.Source.bindParams [] [], Mem.empty, spinProg, STy.u64, .skip,
        .loop (.num 1 STy.int) .skip .stop⟩) := by
  exact SStep.skipStep (SResume.loopTrue spin_loop_guard_true)

theorem spin_loop_not_TWPFor :
    ¬ TWPFor HeapGF (Expr.runningExpr (initState spinFunc spinProg [] Mem.empty))
      Mem.empty (fun _ => True) := by
  intro h
  have hres := rule_loop_normalizes
    (p := spinProg) (retTy := STy.u64) (c := .num 1 STy.int) (body := .skip)
    (k := .stop) (env := Sealean.C.Source.bindParams [] []) (m := Mem.empty)
    (φ := fun _ => True) h
  obtain ⟨r, hhalts, _⟩ := hres.2
  exact spin_not_halts (o := .ret r.v r.mem) hhalts

end Compare.Iris
