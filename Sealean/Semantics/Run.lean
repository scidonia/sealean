/-
A computable interpreter for the statement semantics.

`finish` evaluates a continuation; `finishRet` unwinds a return to its call
frame; `stepFun` is the one-step function the relational `Step` describes;
`run` iterates it under fuel. `Step_stepFun` proves the function is a legal
step, and `run_sound` turns any interpreter run into a `HaltsTo` derivation.
Loop and parser proofs can therefore induct on a computable fuel instead of
inverting the relational derivations.
-/

import Sealean.Semantics.Step
import Sealean.Contracts.Contract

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
  | .frame _ _ _ => .fault .fellOffEnd

/-- The outcome of unwinding a `break` to the nearest loop. -/
def finishBreak (env : Env) (m : Mem) : Cont → Outcome
  | .stop => .fault .breakOutsideLoop
  | .seq _ k => finishBreak env m k
  | .block k => finishBreak env m k
  | .loop _ _ k => finish env m k
  | .frame _ _ _ => .fault .breakOutsideLoop

/-- The outcome of unwinding a `continue` to the nearest loop. -/
def finishContinue (env : Env) (m : Mem) : Cont → Outcome
  | .stop => .fault .continueOutsideLoop
  | .seq _ k => finishContinue env m k
  | .block k => finishContinue env m k
  | .loop c body k => finish env m (.loop c body k)
  | .frame _ _ _ => .fault .continueOutsideLoop

/-- The outcome of returning `v` through a continuation: discard the callee's
remaining statements, and at the call frame restore the caller's locals, bind
the result into the caller's destination when it named one, and resume the
caller's continuation. -/
def finishRet (env : Env) (m : Mem) : Cont → Val → Outcome
  | .stop, v => .ret v m
  | .seq _ k, v => finishRet env m k v
  | .block k, v => finishRet env m k v
  | .loop _ _ k, v => finishRet env m k v
  | .frame env' dest k, v =>
      match dest with
      | some x => finish (env'.update x v) m k
      | none => finish env' m k

attribute [simp] finishRet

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
  | .call f args dest =>
      match evalExprs s.env s.mem args with
      | .ok vs =>
          .step ⟨bindParams f.params vs, s.mem, f.body, .frame s.env dest s.k⟩
      | .error f => .fault f
  | .extern kd args dest =>
      match evalExprs s.env s.mem args with
      | .error f => .fault f
      | .ok vs =>
          match kd.kernel.exec vs s.mem with
          | .ok v m' => finish (bindDest s.env dest v) m' s.k
          | .fault f => .fault f
  | .ret none => finishRet s.env s.mem s.k .undef
  | .ret (some e) =>
      match evalExpr s.env s.mem e with
      | .ok v => finishRet s.env s.mem s.k v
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
  | frame env' dest k => exact Resume.frame

/-- The relational `ResumeRet` is the function `finishRet`. -/
theorem ResumeRet_finishRet (env : Env) (m : Mem) (k : Cont) (v : Val) :
    ResumeRet env m k v (finishRet env m k v) := by
  induction k with
  | stop => exact ResumeRet.stop env m v
  | seq b k ih => exact ResumeRet.seq ih
  | block k ih => exact ResumeRet.block ih
  | loop c body k ih => exact ResumeRet.loop ih
  | frame env' dest k ih =>
      cases dest with
      | some x => exact ResumeRet.frameSome (Resume_finish (env'.update x v) m k)
      | none => exact ResumeRet.frameNone (Resume_finish env' m k)

/-- The relational `ResumeBreak` is the function `finishBreak`. -/
theorem ResumeBreak_finish (env : Env) (m : Mem) (k : Cont) :
    ResumeBreak env m k (finishBreak env m k) := by
  induction k with
  | stop => exact ResumeBreak.stop env m
  | seq b k ih => exact ResumeBreak.seq ih
  | block k ih => exact ResumeBreak.block ih
  | loop c body k ih => exact ResumeBreak.loop (Resume_finish env m k)
  | frame env' dest k => exact ResumeBreak.frame

/-- The relational `ResumeContinue` is the function `finishContinue`. -/
theorem ResumeContinue_finish (env : Env) (m : Mem) (k : Cont) :
    ResumeContinue env m k (finishContinue env m k) := by
  induction k with
  | stop => exact ResumeContinue.stop env m
  | seq b k ih => exact ResumeContinue.seq ih
  | block k ih => exact ResumeContinue.block ih
  | loop c body k ih => exact ResumeContinue.loop (Resume_finish env m (.loop c body k))
  | frame env' dest k => exact ResumeContinue.frame

/-- `Resume`, `ResumeBreak` and `ResumeContinue` are mutually inductive, while
`ResumeRet` is a separate inductive that `induction` alone could handle. The
soundness lemmas recurse structurally on the continuation for uniformity, not
because the mutual definition forces it. -/
private theorem Resume_eq_finish_aux (env : Env) (m : Mem) :
    ∀ (k : Cont) {o : Outcome}, Resume env m k o → finish env m k = o
  | .stop, o, h => by cases h; rfl
  | .seq b k', o, h => by cases h; rfl
  | .block k', o, h => by
      cases h with
      | block h' => exact Resume_eq_finish_aux env m k' h'
  | .loop c body k', o, h => by
      cases h with
      | loopTrue hc => simp [finish, hc]
      | loopFalse hc hk => simp [finish, hc, Resume_eq_finish_aux env m k' hk]
      | loopFault hc => simp [finish, hc]
  | .frame env' dest k', o, h => by cases h; rfl

/-- A relational resume always produces the computable continuation result. -/
theorem Resume_eq_finish {env : Env} {m : Mem} {k : Cont} {o : Outcome}
    (h : Resume env m k o) : finish env m k = o :=
  Resume_eq_finish_aux env m k h

private theorem ResumeRet_eq_finishRet_aux (env : Env) (m : Mem) :
    ∀ (k : Cont) (v : Val) {o : Outcome}, ResumeRet env m k v o → finishRet env m k v = o
  | .stop, v, o, h => by cases h; rfl
  | .seq b k', v, o, h => by
      cases h with
      | seq h' => exact ResumeRet_eq_finishRet_aux env m k' v h'
  | .block k', v, o, h => by
      cases h with
      | block h' => exact ResumeRet_eq_finishRet_aux env m k' v h'
  | .loop c body k', v, o, h => by
      cases h with
      | loop h' => exact ResumeRet_eq_finishRet_aux env m k' v h'
  | .frame env' dest k', v, o, h => by
      cases dest with
      | none =>
          cases h with
          | frameNone h' => simpa [finishRet] using Resume_eq_finish_aux env' m k' h'
      | some x =>
          cases h with
          | frameSome h' =>
              simpa [finishRet] using Resume_eq_finish_aux (env'.update x v) m k' h'

/-- A relational return always produces the computable continuation result. -/
theorem ResumeRet_eq_finishRet {env : Env} {m : Mem} {k : Cont} {v : Val} {o : Outcome}
    (h : ResumeRet env m k v o) : finishRet env m k v = o :=
  ResumeRet_eq_finishRet_aux env m k v h

private theorem ResumeBreak_eq_finish_aux (env : Env) (m : Mem) :
    ∀ (k : Cont) {o : Outcome}, ResumeBreak env m k o → finishBreak env m k = o
  | .stop, o, h => by cases h; rfl
  | .seq b k', o, h => by
      cases h with
      | seq h' => exact ResumeBreak_eq_finish_aux env m k' h'
  | .block k', o, h => by
      cases h with
      | block h' => exact ResumeBreak_eq_finish_aux env m k' h'
  | .loop c body k', o, h => by
      cases h with
      | loop h' => exact Resume_eq_finish_aux env m k' h'
  | .frame env' dest k', o, h => by cases h; rfl

/-- A relational `break` always produces the computable continuation result. -/
theorem ResumeBreak_eq_finish {env : Env} {m : Mem} {k : Cont} {o : Outcome}
    (h : ResumeBreak env m k o) : finishBreak env m k = o :=
  ResumeBreak_eq_finish_aux env m k h

private theorem ResumeContinue_eq_finish_aux (env : Env) (m : Mem) :
    ∀ (k : Cont) {o : Outcome}, ResumeContinue env m k o → finishContinue env m k = o
  | .stop, o, h => by cases h; rfl
  | .seq b k', o, h => by
      cases h with
      | seq h' => exact ResumeContinue_eq_finish_aux env m k' h'
  | .block k', o, h => by
      cases h with
      | block h' => exact ResumeContinue_eq_finish_aux env m k' h'
  | .loop c body k', o, h => by
      cases h with
      | loop h' => exact Resume_eq_finish_aux env m (.loop c body k') h'
  | .frame env' dest k', o, h => by cases h; rfl

/-- A relational `continue` always produces the computable continuation result. -/
theorem ResumeContinue_eq_finish {env : Env} {m : Mem} {k : Cont} {o : Outcome}
    (h : ResumeContinue env m k o) : finishContinue env m k = o :=
  ResumeContinue_eq_finish_aux env m k h

/-- The computable one-step function is a legal `Step`. The three heap-store
rules name their nonlocal lvalue explicitly, because the patterns bound in this
proof are not closed terms. -/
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
          | error f => simpa [stepFun, he] using Step.assignHeapEvalFault he (.deref p t)
          | ok v =>
              cases hs : storeLValue env m (.deref p t) v with
              | ok m' => simpa [stepFun, he, hs] using
                  Step.assignHeap he hs (Resume_finish env m' k) (.deref p t)
              | error f => simpa [stepFun, he, hs] using
                  Step.assignHeapStoreFault he hs (.deref p t)
      | index a i t =>
          cases he : evalExpr env m e with
          | error f => simpa [stepFun, he] using Step.assignHeapEvalFault he (.index a i t)
          | ok v =>
              cases hs : storeLValue env m (.index a i t) v with
              | ok m' => simpa [stepFun, he, hs] using
                  Step.assignHeap he hs (Resume_finish env m' k) (.index a i t)
              | error f => simpa [stepFun, he, hs] using
                  Step.assignHeapStoreFault he hs (.index a i t)
      | field base off t =>
          cases he : evalExpr env m e with
          | error f => simpa [stepFun, he] using
              Step.assignHeapEvalFault he (.field base off t)
          | ok v =>
              cases hs : storeLValue env m (.field base off t) v with
              | ok m' => simpa [stepFun, he, hs] using
                  Step.assignHeap he hs (Resume_finish env m' k) (.field base off t)
              | error f => simpa [stepFun, he, hs] using
                  Step.assignHeapStoreFault he hs (.field base off t)
  | ite c t e =>
      cases h : evalCond env m c with
      | ok b =>
          cases b
          · simpa [stepFun, h] using Step.iteFalse h
          · simpa [stepFun, h] using Step.iteTrue h
      | error f => simpa [stepFun, h] using Step.iteFault h
  | «while» c body => exact Step.whileEnter (Resume_finish env m (.loop c body k))
  | «block» b => exact Step.blockEnter
  | call f args dest =>
      cases hargs : evalExprs env m args with
      | ok vs => simpa [stepFun, hargs] using Step.call hargs
      | error f => simpa [stepFun, hargs] using Step.callFault hargs
  | «ret» e =>
      cases e with
      | none => simpa [stepFun] using
          Step.retNoneResume (ResumeRet_finishRet env m k .undef)
      | some ex =>
          cases h : evalExpr env m ex with
          | ok v => simpa [stepFun, h] using
              Step.retSomeResume h (ResumeRet_finishRet env m k v)
          | error f => simpa [stepFun, h] using Step.retFault h
  | «break» => exact Step.breakStep (ResumeBreak_finish env m k)
  | «continue» => exact Step.continueStep (ResumeContinue_finish env m k)
  | «extern» kd args dest =>
      cases hargs : evalExprs env m args with
      | error f => simpa [stepFun, hargs] using Step.externArgFault hargs
      | ok vs =>
          cases hpre : kd.kernel.pre vs m with
          | false =>
              cases hexec : kd.kernel.exec vs m with
              | ok v m' =>
                  have hstep : Step ⟨env, m, .extern kd args dest, k⟩
                      (finish (bindDest env dest v) m' k) :=
                    Step.externOutOfContract hargs hpre hexec
                      (Resume_finish (bindDest env dest v) m' k)
                  simpa [stepFun, hargs, hpre, hexec] using hstep
              | fault f =>
                  simpa [stepFun, hargs, hpre, hexec] using
                    Step.externOutOfContractFault hargs hpre hexec
          | true =>
              cases hexec : kd.kernel.exec vs m with
              | ok v m' =>
                  have hstep : Step ⟨env, m, .extern kd args dest, k⟩
                      (finish (bindDest env dest v) m' k) :=
                    Step.extern hargs hpre hexec
                      (Resume_finish (bindDest env dest v) m' k)
                  simpa [stepFun, hargs, hpre, hexec] using hstep
              | fault f =>
                  obtain ⟨v', m', hexec', _⟩ := kd.sound vs m hpre
                  rw [hexec] at hexec'
                  exact absurd hexec' (by simp)

/-- The relational step's outcome is what the computable step function returns. -/
theorem Step_stepFun_eq {s : State} {o : Outcome} (h : Step s o) :
    stepFun s = o := by
  rcases s with ⟨env, m, stmt, k⟩
  cases stmt with
  | skip =>
      cases h with
      | skip hres => simpa [stepFun] using Resume_eq_finish hres
  | seq a b =>
      cases h with
      | seq => simp [stepFun]
  | assign lv e =>
      cases h with
      | assignLocal he hres => simpa [stepFun, he] using Resume_eq_finish hres
      | assignLocalFault he => simp [stepFun, he]
      | assignHeap he hs hres hlv =>
          cases lv with
          | «local» x => cases hlv
          | deref p t => simpa [stepFun, he, hs] using Resume_eq_finish hres
          | index a i t => simpa [stepFun, he, hs] using Resume_eq_finish hres
          | field b o t => simpa [stepFun, he, hs] using Resume_eq_finish hres
      | assignHeapEvalFault he hlv =>
          cases lv with
          | «local» x => cases hlv
          | deref p t => simp [stepFun, he]
          | index a i t => simp [stepFun, he]
          | field b o t => simp [stepFun, he]
      | assignHeapStoreFault he hs hlv =>
          cases lv with
          | «local» x => cases hlv
          | deref p t => simp [stepFun, he, hs]
          | index a i t => simp [stepFun, he, hs]
          | field b o t => simp [stepFun, he, hs]
  | ite c t e =>
      cases h with
      | iteTrue hc => simp [stepFun, hc]
      | iteFalse hc => simp [stepFun, hc]
      | iteFault hc => simp [stepFun, hc]
  | «while» c body =>
      cases h with
      | whileEnter hres => simpa [stepFun] using Resume_eq_finish hres
  | «block» b =>
      cases h with
      | blockEnter => simp [stepFun]
  | «ret» ex =>
      cases ex with
      | none =>
          cases h with
          | retNoneResume hres => simpa [stepFun] using ResumeRet_eq_finishRet hres
      | some e =>
          cases h with
          | retSomeResume he hres => simpa [stepFun, he] using ResumeRet_eq_finishRet hres
          | retFault he => simp [stepFun, he]
  | «break» =>
      cases h with
      | breakStep hres => simpa [stepFun] using ResumeBreak_eq_finish hres
  | «continue» =>
      cases h with
      | continueStep hres => simpa [stepFun] using ResumeContinue_eq_finish hres
  | call f args dest =>
      cases h with
      | call hargs => simp [stepFun, hargs]
      | callFault hargs => simp [stepFun, hargs]
  | extern kd args dest =>
      cases h with
      | extern hargs hpre hexec hres =>
          simpa [stepFun, hargs, hexec] using Resume_eq_finish hres
      | externOutOfContract hargs hpre hexec hres =>
          simpa [stepFun, hargs, hexec] using Resume_eq_finish hres
      | externOutOfContractFault hargs hpre hexec => simp [stepFun, hargs, hexec]
      | externArgFault hargs => simp [stepFun, hargs]

/-- The relational step and the computable step function are interderivable. -/
theorem Step_iff_stepFun (s : State) (o : Outcome) :
    Step s o ↔ stepFun s = o :=
  ⟨Step_stepFun_eq, fun h => h ▸ Step_stepFun s⟩

/-- A state has at most one outcome. -/
theorem Step_deterministic {s : State} {o₁ o₂ : Outcome}
    (h₁ : Step s o₁) (h₂ : Step s o₂) : o₁ = o₂ := by
  rw [← Step_stepFun_eq h₁, ← Step_stepFun_eq h₂]

/-- Run the machine under fuel. `none` means the fuel was exhausted. -/
def run : Nat → State → Option Outcome
  | 0, _ => none
  | n + 1, s =>
      match stepFun s with
      | .step s' => run n s'
      | o => some o

/-- Two fuels from one state cannot disagree. -/
theorem run_deterministic {n k : Nat} {s : State} {o₁ o₂ : Outcome}
    (h₁ : run n s = some o₁) (h₂ : run k s = some o₂) : o₁ = o₂ := by
  induction n generalizing s k with
  | zero => simp [run] at h₁
  | succ n ih =>
      cases k with
      | zero => simp [run] at h₂
      | succ k =>
          cases hs : stepFun s with
          | step s' =>
              have h1 : run n s' = some o₁ := by simpa [run, hs] using h₁
              have h2 : run k s' = some o₂ := by simpa [run, hs] using h₂
              exact ih h1 h2
          | ret v m =>
              have h1 : some (.ret v m) = some o₁ := by simpa [run, hs] using h₁
              have h2 : some (.ret v m) = some o₂ := by simpa [run, hs] using h₂
              simpa using h1.symm.trans h2
          | fault f =>
              have h1 : some (.fault f) = some o₁ := by simpa [run, hs] using h₁
              have h2 : some (.fault f) = some o₂ := by simpa [run, hs] using h₂
              simpa using h1.symm.trans h2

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

/-- Every halting derivation is produced by some finite run. -/
theorem HaltsTo.exists_run {s : State} {o : Outcome} (h : HaltsTo s o) :
    ∃ n, run n s = some o := by
  induction h with
  | ret hstep => exact ⟨1, by simp [run, Step_stepFun_eq hstep]⟩
  | fault hstep => exact ⟨1, by simp [run, Step_stepFun_eq hstep]⟩
  | step hstep ht ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by simpa [run, Step_stepFun_eq hstep] using hn⟩

/-- A halting outcome is determined. -/
theorem HaltsTo_deterministic {s : State} {o₁ o₂ : Outcome}
    (h₁ : HaltsTo s o₁) (h₂ : HaltsTo s o₂) : o₁ = o₂ := by
  obtain ⟨n, hn⟩ := h₁.exists_run
  obtain ⟨k, hk⟩ := h₂.exists_run
  exact run_deterministic hn hk

namespace Contracts

/-- Total correctness packages as `Verified`: fault-freedom follows from
determinism rather than being a separate obligation. -/
theorem satisfiesTotal_verified {f : Func} {c : Contract}
    (h : SatisfiesTotal f c) : Verified f c := by
  refine ⟨h, ?_⟩
  intro args m hpre fl hf
  obtain ⟨v, m', hr, _⟩ := h args m hpre
  exact nomatch HaltsTo_deterministic hr hf

end Contracts

/-! ## Axiom report -/

#print axioms Step_stepFun
#print axioms run_sound
#print axioms Resume_eq_finish
#print axioms ResumeRet_eq_finishRet
#print axioms ResumeBreak_eq_finish
#print axioms ResumeContinue_eq_finish
#print axioms Step_stepFun_eq
#print axioms Step_iff_stepFun
#print axioms Step_deterministic
#print axioms run_deterministic
#print axioms HaltsTo.exists_run
#print axioms HaltsTo_deterministic
#print axioms Contracts.satisfiesTotal_verified

end Sealean
