/-
A computable interpreter for the statement semantics.

`finish` evaluates a continuation; `stepFun` is the one-step function the
relational `Step` describes; `run` iterates it under fuel. `Step_stepFun`
proves the function is a legal step, and `run_sound` turns any interpreter run
into a `HaltsTo` derivation. Loop and parser proofs can therefore induct on a
computable fuel instead of inverting the relational derivations.
-/

import Sealean.Semantics.Step

namespace Sealean

/-- The outcome of resuming a continuation. -/
def finish (env : Env) (m : Mem) : Cont → Outcome
  | .stop => .fault .fellOffEnd
  | .seq b k => .step ⟨env, m, b, k⟩
  | .block k => finish env m k
  | .loop c body k =>
      match evalCond env m c with
      | .ok true => .step ⟨env, m, body, .loop c body k⟩
      | .ok false => finish env m k
      | .error f => .fault f

/-- The outcome of unwinding a `break` to the nearest loop. -/
def finishBreak (env : Env) (m : Mem) : Cont → Outcome
  | .stop => .fault .breakOutsideLoop
  | .seq _ k => finishBreak env m k
  | .block k => finishBreak env m k
  | .loop _ _ k => finish env m k

/-- The outcome of unwinding a `continue` to the nearest loop. -/
def finishContinue (env : Env) (m : Mem) : Cont → Outcome
  | .stop => .fault .continueOutsideLoop
  | .seq _ k => finishContinue env m k
  | .block k => finishContinue env m k
  | .loop c body k => finish env m (.loop c body k)

/-- One step as a function. -/
def stepFun (s : State) : Outcome :=
  match s.stmt with
  | .skip => finish s.env s.mem s.k
  | .seq a b => .step ⟨s.env, s.mem, a, .seq b s.k⟩
  | .assign lv e =>
      match lv with
      | .local x =>
          match evalExpr s.env s.mem e with
          | .ok v => finish (s.env.update x v) s.mem s.k
          | .error f => .fault f
      | _ =>
          match evalExpr s.env s.mem e with
          | .ok v =>
              match storeLValue s.env s.mem lv v with
              | .ok m' => finish s.env m' s.k
              | .error f => .fault f
          | .error f => .fault f
  | .ite c t e =>
      match evalCond s.env s.mem c with
      | .ok true => .step ⟨s.env, s.mem, t, s.k⟩
      | .ok false => .step ⟨s.env, s.mem, e, s.k⟩
      | .error f => .fault f
  | .while c body => finish s.env s.mem (.loop c body s.k)
  | .block b => .step ⟨s.env, s.mem, b, .block s.k⟩
  | .ret none => .ret .undef s.mem
  | .ret (some e) =>
      match evalExpr s.env s.mem e with
      | .ok v => .ret v s.mem
      | .error f => .fault f
  | .break => finishBreak s.env s.mem s.k
  | .continue => finishContinue s.env s.mem s.k

/-- The relational `Resume` is the function `finish`. -/
theorem Resume_finish (env : Env) (m : Mem) (k : Cont) :
    Resume env m k (finish env m k) := by
  induction k with
  | stop => exact Resume.stop env m
  | seq b k ih => exact Resume.seq env m b k
  | block k ih => exact Resume.block ih
  | loop c body k ih =>
      simp only [finish]
      cases h : evalCond env m c with
      | ok b =>
          cases b
          · exact Resume.loopFalse h ih
          · exact Resume.loopTrue h
      | error f => exact Resume.loopFault h

/-- The relational `ResumeBreak` is the function `finishBreak`. -/
theorem ResumeBreak_finish (env : Env) (m : Mem) (k : Cont) :
    ResumeBreak env m k (finishBreak env m k) := by
  induction k with
  | stop => exact ResumeBreak.stop env m
  | seq b k ih => exact ResumeBreak.seq ih
  | block k ih => exact ResumeBreak.block ih
  | loop c body k ih => exact ResumeBreak.loop (Resume_finish env m k)

/-- The relational `ResumeContinue` is the function `finishContinue`. -/
theorem ResumeContinue_finish (env : Env) (m : Mem) (k : Cont) :
    ResumeContinue env m k (finishContinue env m k) := by
  induction k with
  | stop => exact ResumeContinue.stop env m
  | seq b k ih => exact ResumeContinue.seq ih
  | block k ih => exact ResumeContinue.block ih
  | loop c body k ih => exact ResumeContinue.loop (Resume_finish env m (.loop c body k))

/-- The computable one-step function is a legal `Step`. -/
theorem Step_stepFun (s : State) : Step s (stepFun s) := by
  rcases s with ⟨env, m, stmt, k⟩
  cases stmt with
  | skip => simpa [stepFun] using Step.skip (Resume_finish env m k)
  | seq a b => simpa [stepFun] using Step.seq
  | assign lv e =>
      cases lv with
      | «local» x =>
          cases h : evalExpr env m e with
          | ok v => simpa [stepFun, h] using
              Step.assignLocal h (Resume_finish (env.update x v) m k)
          | error f => simpa [stepFun, h] using Step.assignLocalFault h
      | deref p t =>
          cases he : evalExpr env m e with
          | error f => simpa [stepFun, he] using Step.assignHeapEvalFault he
          | ok v =>
              cases hs : storeLValue env m (.deref p t) v with
              | ok m' => simpa [stepFun, he, hs] using
                  Step.assignHeap he hs (Resume_finish env m' k)
              | error f => simpa [stepFun, he, hs] using
                  Step.assignHeapStoreFault he hs
      | index a i t =>
          cases he : evalExpr env m e with
          | error f => simpa [stepFun, he] using Step.assignHeapEvalFault he
          | ok v =>
              cases hs : storeLValue env m (.index a i t) v with
              | ok m' => simpa [stepFun, he, hs] using
                  Step.assignHeap he hs (Resume_finish env m' k)
              | error f => simpa [stepFun, he, hs] using
                  Step.assignHeapStoreFault he hs
  | ite c t e =>
      cases h : evalCond env m c with
      | ok b =>
          cases b
          · simpa [stepFun, h] using Step.iteFalse h
          · simpa [stepFun, h] using Step.iteTrue h
      | error f => simpa [stepFun, h] using Step.iteFault h
  | «while» c body => exact Step.whileEnter (Resume_finish env m (.loop c body k))
  | «block» b => exact Step.blockEnter
  | «ret» e =>
      cases e with
      | none => exact Step.retNone
      | some ex =>
          cases h : evalExpr env m ex with
          | ok v => simpa [stepFun, h] using Step.retSome h
          | error f => simpa [stepFun, h] using Step.retFault h
  | «break» => exact Step.breakStep (ResumeBreak_finish env m k)
  | «continue» => exact Step.continueStep (ResumeContinue_finish env m k)

/-- Run the machine under fuel. `none` means the fuel was exhausted. -/
def run : Nat → State → Option Outcome
  | 0, _ => none
  | n + 1, s =>
      match stepFun s with
      | .step s' => run n s'
      | o => some o

/-- An interpreter run is a `HaltsTo` derivation. -/
theorem run_sound {n : Nat} {s : State} {o : Outcome}
    (h : run n s = some o) : HaltsTo s o := by
  induction n generalizing s with
  | zero => simp [run] at h
  | succ n ih =>
      cases hs : stepFun s with
      | step s' =>
          have hrun : run n s' = some o := by simpa [run, hs] using h
          have hstep : Step s (.step s') := by simpa [hs] using Step_stepFun s
          exact HaltsTo.step hstep (ih hrun)
      | ret v m =>
          have ho : some (Outcome.ret v m) = some o := by simpa [run, hs] using h
          injection ho with ho
          subst ho
          have hstep : Step s (.ret v m) := by simpa [hs] using Step_stepFun s
          exact HaltsTo.ret hstep
      | fault f =>
          have ho : some (Outcome.fault f) = some o := by simpa [run, hs] using h
          injection ho with ho
          subst ho
          have hstep : Step s (.fault f) := by simpa [hs] using Step_stepFun s
          exact HaltsTo.fault hstep

end Sealean
