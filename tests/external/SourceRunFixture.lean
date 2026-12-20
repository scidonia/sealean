/-
The downstream external source-run fixture: it imports only `Sealean.External`
and derives concrete normalization facts from the public JSON-free source-run
and determinism vocabulary: an exact unique halting outcome, the computable and
relational step and run agreement, non-halting from divergence, and the fault
vocabulary over the existing witness programs.
-/
import Sealean.External

open Sealean
open Sealean.External
open Sealean.C.Source

/-- The initial state of the two-statement witness. -/
def twoStmtInitial : SState :=
  initState twoStmtFunc twoStmtProg [] Mem.empty

/-- The state after the two-statement witness's first sequence step. -/
def twoStmtAfterSeq : SState :=
  ⟨Sealean.C.Source.bindParams [] [], Mem.empty, twoStmtProg, .u64,
    .decl "x" .u64 (.num 0 .int),
    .seq (.seq (.assign (.var "x" .u64) (.num 1 .int))
      (.ret (some (.var "x" .u64)))) .stop⟩

/-- The initial state of the divergent spin witness. -/
def spinInitial : SState :=
  initState spinFunc spinProg [] Mem.empty

/-- Every halting outcome of the two-statement initial state is the exact
return of `.int 1` with the unchanged initial heap. -/
theorem twoStmt_halting_outcome_exact {o : SOutcome}
    (h : SHaltsTo twoStmtInitial o) :
    o = .ret (.int 1) Mem.empty :=
  SHaltsTo_deterministic h source_step_inhabited.1

/-- Any two halting outcomes of the same initial state agree and both equal
the exact outcome. -/
theorem twoStmt_halting_outcomes_agree {o o' : SOutcome}
    (h : SHaltsTo twoStmtInitial o) (h' : SHaltsTo twoStmtInitial o') :
    o = o' ∧ o = .ret (.int 1) Mem.empty ∧
      o' = .ret (.int 1) Mem.empty :=
  ⟨SHaltsTo_deterministic h h',
    twoStmt_halting_outcome_exact h,
    twoStmt_halting_outcome_exact h'⟩

/-- The computable step function yields the exact first step of the
two-statement witness. -/
theorem twoStmt_stepFun_exact :
    sStepFun twoStmtInitial = some (.step twoStmtAfterSeq) := by
  unfold sStepFun twoStmtInitial initState twoStmtFunc twoStmtAfterSeq
  rfl

/-- The relational first step agrees with the computable step function at the
same state and outcome. -/
theorem twoStmt_first_step_agreement :
    SStep twoStmtInitial (.step twoStmtAfterSeq) ↔
      sStepFun twoStmtInitial = some (.step twoStmtAfterSeq) :=
  SStep_iff_sStepFun twoStmtInitial (.step twoStmtAfterSeq)

/-- The relational first step of the two-statement witness is its computed
`.step` outcome. -/
theorem twoStmt_first_step :
    SStep twoStmtInitial (.step twoStmtAfterSeq) :=
  (SStep_iff_sStepFun twoStmtInitial (.step twoStmtAfterSeq)).2
    twoStmt_stepFun_exact

/-- One fuel of the computable runner reaches the exact computed first outcome
of the two-statement witness. -/
theorem twoStmt_runFun_one_exact :
    sRunFun 1 twoStmtInitial = some (.step twoStmtAfterSeq) := by
  unfold sRunFun
  exact twoStmt_stepFun_exact

/-- The relational one-step run binds to the exact computed outcome through the
runner agreement. -/
theorem twoStmt_runN_one_exact (o : SOutcome) :
    SRunN twoStmtInitial 1 o ↔ o = .step twoStmtAfterSeq := by
  rw [SRunN_iff_sRunFun, twoStmt_runFun_one_exact]
  constructor
  · intro h
    exact (Option.some.inj h).symm
  · intro h
    subst h
    rfl

/-- Same-fuel relational runs of the two-statement witness agree. -/
theorem twoStmt_runN_one_deterministic {o o' : SOutcome}
    (h : SRunN twoStmtInitial 1 o) (h' : SRunN twoStmtInitial 1 o') :
    o = o' :=
  SRunN_deterministic h h'

/-- The resumption function faults `fellOffEnd` at a stopped continuation. -/
theorem stopResume_faults :
    sResumeFun (Sealean.C.Source.bindParams [] []) Mem.empty twoStmtProg
      .u64 .stop = .fault .fellOffEnd := rfl

/-- Two steps from the same state have one outcome. -/
theorem twoStmt_step_deterministic {o o' : SOutcome}
    (h : SStep twoStmtInitial o) (h' : SStep twoStmtInitial o') : o = o' :=
  SStep_deterministic h h'

/-- The spin witness diverges, so no outcome halts from its initial state. -/
theorem spin_divergence_no_halting {o : SOutcome}
    (h : SHaltsTo spinInitial o) : False :=
  SDiverges_not_halts spin_diverges h

/-- The public spin non-halting lemma denies every halting outcome. -/
theorem spin_halts_impossible (o : SOutcome) :
    ¬ SHaltsTo spinInitial o :=
  spin_not_halts (o := o)

/-- A void `return;` state with an empty environment. -/
def voidReturnInitial : SState :=
  ⟨Sealean.C.Source.bindParams [] [], Mem.empty, twoStmtProg, .void,
    .ret none, .stop⟩

/-- The void return reaches its terminal `.ret .undef` outcome at fuel one. -/
theorem voidReturn_runFun_one_exact :
    sRunFun 1 voidReturnInitial = some (.ret .undef Mem.empty) := by
  unfold sRunFun sStepFun voidReturnInitial
  rfl

/-- Fuel after a terminal outcome yields no value. -/
theorem voidReturn_runFun_two_none :
    sRunFun 2 voidReturnInitial = none :=
  sRunFun_terminal_succ voidReturn_runFun_one_exact (by trivial)

/-- A failed fuel value stays failed at the next fuel. -/
theorem voidReturn_runFun_three_none :
    sRunFun 3 voidReturnInitial = none :=
  sRunFun_none_succ voidReturn_runFun_two_none

/-- No later fuel after a terminal outcome yields a value. -/
theorem voidReturn_runFun_no_later (k : Nat) :
    sRunFun (1 + k + 1) voidReturnInitial = none :=
  sRunFun_terminal_no_later voidReturn_runFun_one_exact (by trivial) k

/-- The unresolved-callee witness faults `unboundVariable` at its entry. -/
theorem unresolved_faults_unbound :
    CFaults unresolvedProg "unresolved" [] Mem.empty .unboundVariable :=
  ⟨unresolvedFunc, rfl, source_step_inhabited.2⟩

/-- The registry-aware fault vocabulary reports the same unresolved-callee fault
under any registry. -/
theorem unresolved_faults_unbound_with (R : ExternRegistry) :
    CFaultsWith R unresolvedProg "unresolved" [] Mem.empty .unboundVariable := by
  refine ⟨unresolvedFunc, rfl, ?_⟩
  let s0 : SState := initState unresolvedFunc unresolvedProg [] Mem.empty
  let s1 : SState :=
    ⟨Sealean.C.Source.bindParams [] [], Mem.empty, unresolvedProg, .u64,
      .decl "x" .u64 (.num 0 .int),
      .seq (.seq (.call "helper" [] (some ("x", .u64)))
        (.ret (some (.var "x" .u64)))) .stop⟩
  let s2 : SState :=
    ⟨Env.update (Sealean.C.Source.bindParams [] []) "x" (.int 0), Mem.empty,
      unresolvedProg, .u64, .seq (.call "helper" [] (some ("x", .u64)))
        (.ret (some (.var "x" .u64))), .stop⟩
  let s3 : SState :=
    ⟨Env.update (Sealean.C.Source.bindParams [] []) "x" (.int 0), Mem.empty,
      unresolvedProg, .u64, .call "helper" [] (some ("x", .u64)),
      .seq (.ret (some (.var "x" .u64))) .stop⟩
  have h1 : SStepAssumed R s0 (.step s1) := by
    refine ⟨?_, trivial⟩
    dsimp only [s0, initState, unresolvedFunc]
    exact SStepWith.seqStep
  have h2 : SStepAssumed R s1 (.step s2) := by
    refine ⟨?_, trivial⟩
    dsimp only [s1]
    exact SStepWith.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq
  have h3 : SStepAssumed R s2 (.step s3) := by
    refine ⟨?_, trivial⟩
    dsimp only [s2]
    exact SStepWith.seqStep
  have h4 : SStepAssumed R s3 (.fault .unboundVariable) := by
    refine ⟨?_, trivial⟩
    dsimp only [s3]
    exact SStepWith.callUnresolved (by rfl)
  exact SHaltsToWith.fault
    (SRunWith.step h1 (SRunWith.step h2 (SRunWith.step h3 (SRunWith.fault h4))))
