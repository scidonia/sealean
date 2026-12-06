/-
The operational semantics of statements, as a deterministic small-step
relation over `(locals, memory, statement, continuation)` states, with the
outcome vocabulary a contract talks about: the next state, a scalar return, or
a fault.

Expressions are evaluated by `Sealean.evalExpr`; statements are relational, so
the semantics needs no termination proof and derivations are inductive data a
proof can recurse on. Continuations carry the surrounding statement and the
enclosing loop, which is what gives `break` and `continue` their target. A
`frame` continuation marks a call boundary: it holds the caller's locals, where
the result is bound, and the caller's continuation.
-/

import Sealean.Semantics.Eval

namespace Sealean

/-- Bind a parameter list to an argument list in the local environment. -/
def bindParams : List Param → List Val → Env
  | p :: ps, v :: vs => fun x => if x = p.name then some v else bindParams ps vs x
  | _, _ => fun _ => none

/-- Bind a call's result into its destination, when it names one; the same
binder the call frame performs. -/
def bindDest (env : Env) : Option VarName → Val → Env
  | none, _ => env
  | some x, v => env.update x v

/-- A continuation: what to do when the current statement finishes. -/
inductive Cont where
  /-- Function body boundary. Falling off the end is a fault. -/
  | stop
  /-- Run `b` next. -/
  | seq (b : Stmt) (k : Cont)
  /-- The enclosing loop: re-evaluate the condition after the body finishes. -/
  | loop (c : Expr) (body : Stmt) (k : Cont)
  /-- Leave a nested block. -/
  | block (k : Cont)
  /-- A call boundary: restore the caller's locals, bind the result into `dest`
  when there is one, and resume the caller's continuation. Falling off the end
  of the callee body at a frame faults `fellOffEnd`. -/
  | frame (env : Env) (dest : Option VarName) (k : Cont)

/-- A machine state. -/
structure State where
  env : Env
  mem : Mem
  stmt : Stmt
  k : Cont

/-- The result of one step or a finished execution. -/
inductive Outcome where
  | step (s : State)
  | ret (v : Val) (m : Mem)
  | fault (f : Fault)

mutual

/-- What happens when the current statement finishes: resume the enclosing
continuation. -/
inductive Resume : Env → Mem → Cont → Outcome → Prop
  | stop (env m) : Resume env m .stop (.fault .fellOffEnd)
  | seq (env m b k) : Resume env m (.seq b k) (.step ⟨env, m, b, k⟩)
  | block {env m k o} (h : Resume env m k o) : Resume env m (.block k) o
  | loopTrue {env m c body k} (h : evalCond env m c = .ok true) :
      Resume env m (.loop c body k) (.step ⟨env, m, body, .loop c body k⟩)
  | loopFalse {env m c body k o} (h : evalCond env m c = .ok false)
      (hk : Resume env m k o) : Resume env m (.loop c body k) o
  | loopFault {env m c body k f} (h : evalCond env m c = .error f) :
      Resume env m (.loop c body k) (.fault f)
  | frame {env m env' dest k} : Resume env m (.frame env' dest k) (.fault .fellOffEnd)

/-- `break` unwinds to the nearest loop and continues after it. -/
inductive ResumeBreak : Env → Mem → Cont → Outcome → Prop
  | stop (env m) : ResumeBreak env m .stop (.fault .breakOutsideLoop)
  | seq {env m b k o} (h : ResumeBreak env m k o) : ResumeBreak env m (.seq b k) o
  | block {env m k o} (h : ResumeBreak env m k o) : ResumeBreak env m (.block k) o
  | loop {env m c body k o} (h : Resume env m k o) : ResumeBreak env m (.loop c body k) o
  | frame {env m env' dest k} :
      ResumeBreak env m (.frame env' dest k) (.fault .breakOutsideLoop)

/-- `continue` unwinds to the nearest loop and re-tests its condition. -/
inductive ResumeContinue : Env → Mem → Cont → Outcome → Prop
  | stop (env m) : ResumeContinue env m .stop (.fault .continueOutsideLoop)
  | seq {env m b k o} (h : ResumeContinue env m k o) : ResumeContinue env m (.seq b k) o
  | block {env m k o} (h : ResumeContinue env m k o) : ResumeContinue env m (.block k) o
  | loop {env m c body k o} (h : Resume env m (.loop c body k) o) :
      ResumeContinue env m (.loop c body k) o
  | frame {env m env' dest k} :
      ResumeContinue env m (.frame env' dest k) (.fault .continueOutsideLoop)

end

/-- A return unwinds the callee's continuations, binds the result at the call
frame, and resumes the caller's continuation. -/
inductive ResumeRet : Env → Mem → Cont → Val → Outcome → Prop
  | stop (env m v) : ResumeRet env m .stop v (.ret v m)
  | seq {env m b k v o} (h : ResumeRet env m k v o) : ResumeRet env m (.seq b k) v o
  | block {env m k v o} (h : ResumeRet env m k v o) : ResumeRet env m (.block k) v o
  | loop {env m c body k v o} (h : ResumeRet env m k v o) :
      ResumeRet env m (.loop c body k) v o
  | frameSome {env m env' x k v o} (h : Resume (env'.update x v) m k o) :
      ResumeRet env m (.frame env' (some x) k) v o
  | frameNone {env m env' k v o} (h : Resume env' m k o) :
      ResumeRet env m (.frame env' none k) v o

/-- One step. -/
inductive Step : State → Outcome → Prop
  | skip {env m k o} (h : Resume env m k o) : Step ⟨env, m, .skip, k⟩ o
  | seq {env m a b k} :
      Step ⟨env, m, .seq a b, k⟩ (.step ⟨env, m, a, .seq b k⟩)
  | assignLocal {env m x e v k o} (he : evalExpr env m e = .ok v)
      (h : Resume (env.update x v) m k o) :
      Step ⟨env, m, .assign (.local x) e, k⟩ o
  | assignLocalFault {env m x e f k} (he : evalExpr env m e = .error f) :
      Step ⟨env, m, .assign (.local x) e, k⟩ (.fault f)
  | assignHeap {env m lv e v m' k o} (he : evalExpr env m e = .ok v)
      (hs : storeLValue env m lv v = .ok m') (h : Resume env m' k o)
      (hlv : lv.IsNonlocal := by decide) :
      Step ⟨env, m, .assign lv e, k⟩ o
  | assignHeapEvalFault {env m lv e f k} (he : evalExpr env m e = .error f)
      (hlv : lv.IsNonlocal := by decide) :
      Step ⟨env, m, .assign lv e, k⟩ (.fault f)
  | assignHeapStoreFault {env m lv e v f k} (he : evalExpr env m e = .ok v)
      (hs : storeLValue env m lv v = .error f) (hlv : lv.IsNonlocal := by decide) :
      Step ⟨env, m, .assign lv e, k⟩ (.fault f)
  | iteTrue {env m c t e k} (h : evalCond env m c = .ok true) :
      Step ⟨env, m, .ite c t e, k⟩ (.step ⟨env, m, t, k⟩)
  | iteFalse {env m c t e k} (h : evalCond env m c = .ok false) :
      Step ⟨env, m, .ite c t e, k⟩ (.step ⟨env, m, e, k⟩)
  | iteFault {env m c t e f k} (h : evalCond env m c = .error f) :
      Step ⟨env, m, .ite c t e, k⟩ (.fault f)
  | whileEnter {env m c body k o} (h : Resume env m (.loop c body k) o) :
      Step ⟨env, m, .while c body, k⟩ o
  | blockEnter {env m s k} :
      Step ⟨env, m, .block s, k⟩ (.step ⟨env, m, s, .block k⟩)
  | retNoneResume {env m k o} (h : ResumeRet env m k .undef o) :
      Step ⟨env, m, .ret none, k⟩ o
  | retSomeResume {env m e v k o} (he : evalExpr env m e = .ok v)
      (h : ResumeRet env m k v o) :
      Step ⟨env, m, .ret (some e), k⟩ o
  | retFault {env m e f k} (h : evalExpr env m e = .error f) :
      Step ⟨env, m, .ret (some e), k⟩ (.fault f)
  | call {env m f args dest k vs} (hargs : evalExprs env m args = .ok vs) :
      Step ⟨env, m, .call f args dest, k⟩
        (.step ⟨bindParams f.params vs, m, f.body, .frame env dest k⟩)
  | callFault {env m f args dest k f'} (hargs : evalExprs env m args = .error f') :
      Step ⟨env, m, .call f args dest, k⟩ (.fault f')
  | breakStep {env m k o} (h : ResumeBreak env m k o) :
      Step ⟨env, m, .break, k⟩ o
  | continueStep {env m k o} (h : ResumeContinue env m k o) :
      Step ⟨env, m, .continue, k⟩ o
  | extern {env m kd args dest k vs v m' o}
      (hargs : evalExprs env m args = .ok vs)
      (hpre : kd.kernel.pre vs m = true)
      (hexec : kd.kernel.exec vs m = .ok v m')
      (h : Resume (bindDest env dest v) m' k o) :
      Step ⟨env, m, .extern kd args dest, k⟩ o
  | externOutOfContract {env m kd args dest k vs v m' o}
      (hargs : evalExprs env m args = .ok vs)
      (hpre : kd.kernel.pre vs m = false)
      (hexec : kd.kernel.exec vs m = .ok v m')
      (h : Resume (bindDest env dest v) m' k o) :
      Step ⟨env, m, .extern kd args dest, k⟩ o
  | externOutOfContractFault {env m kd args dest k vs f}
      (hargs : evalExprs env m args = .ok vs)
      (hpre : kd.kernel.pre vs m = false)
      (hexec : kd.kernel.exec vs m = .fault f) :
      Step ⟨env, m, .extern kd args dest, k⟩ (.fault f)
  | externArgFault {env m kd args dest k f}
      (hargs : evalExprs env m args = .error f) :
      Step ⟨env, m, .extern kd args dest, k⟩ (.fault f)

namespace Step

/-- A `void` return at the function-body boundary. -/
theorem retNone {env m} : Step ⟨env, m, .ret none, .stop⟩ (.ret .undef m) :=
  Step.retNoneResume (ResumeRet.stop env m .undef)

/-- A value return at the function-body boundary. -/
theorem retSome {env m e v} (h : evalExpr env m e = .ok v) :
    Step ⟨env, m, .ret (some e), .stop⟩ (.ret v m) :=
  Step.retSomeResume h (ResumeRet.stop env m v)

end Step

/-- A local assignment has only the two local step shapes: the updated local
resuming the continuation, or the evaluated expression's fault. -/
theorem Step.assignLocal_cases {env : Env} {m : Mem} {x : VarName}
    {e : Expr} {k : Cont} {o : Outcome}
    (h : Step ⟨env, m, .assign (.local x) e, k⟩ o) :
    (∃ v, evalExpr env m e = .ok v ∧ Resume (env.update x v) m k o) ∨
      (∃ f, evalExpr env m e = .error f ∧ o = .fault f) := by
  cases h with
  | assignLocal he hres => exact .inl ⟨_, he, hres⟩
  | assignLocalFault he => exact .inr ⟨_, he, rfl⟩
  | assignHeap he hs hres hlv => cases hlv
  | assignHeapEvalFault he hlv => cases hlv
  | assignHeapStoreFault he hs hlv => cases hlv

/-- A run that ends in an outcome. -/
inductive HaltsTo : State → Outcome → Prop
  | ret {s v m} (h : Step s (.ret v m)) : HaltsTo s (.ret v m)
  | fault {s f} (h : Step s (.fault f)) : HaltsTo s (.fault f)
  | step {s s' o} (h : Step s (.step s')) (ht : HaltsTo s' o) : HaltsTo s o

namespace HaltsTo

/-- Every prefix state of a halting run reaches the same outcome. -/
theorem trans {s s' o} (h : Step s (.step s')) (ht : HaltsTo s' o) : HaltsTo s o :=
  .step h ht

end HaltsTo

end Sealean
