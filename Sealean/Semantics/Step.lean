/-
The operational semantics of statements, as a deterministic small-step
relation over `(locals, memory, statement, continuation)` states, with the
outcome vocabulary a contract talks about: the next state, a scalar return, or
a fault.

Expressions are evaluated by `Sealean.evalExpr`; statements are relational, so
the semantics needs no termination proof and derivations are inductive data a
proof can recurse on. Continuations carry the surrounding statement and the
enclosing loop, which is what gives `break` and `continue` their target.
-/

import Sealean.Semantics.Eval

namespace Sealean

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
deriving Repr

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

/-- `break` unwinds to the nearest loop and continues after it. -/
inductive ResumeBreak : Env → Mem → Cont → Outcome → Prop
  | stop (env m) : ResumeBreak env m .stop (.fault .breakOutsideLoop)
  | seq {env m b k o} (h : ResumeBreak env m k o) : ResumeBreak env m (.seq b k) o
  | block {env m k o} (h : ResumeBreak env m k o) : ResumeBreak env m (.block k) o
  | loop {env m c body k o} (h : Resume env m k o) : ResumeBreak env m (.loop c body k) o

/-- `continue` unwinds to the nearest loop and re-tests its condition. -/
inductive ResumeContinue : Env → Mem → Cont → Outcome → Prop
  | stop (env m) : ResumeContinue env m .stop (.fault .continueOutsideLoop)
  | seq {env m b k o} (h : ResumeContinue env m k o) : ResumeContinue env m (.seq b k) o
  | block {env m k o} (h : ResumeContinue env m k o) : ResumeContinue env m (.block k) o
  | loop {env m c body k o} (h : Resume env m (.loop c body k) o) :
      ResumeContinue env m (.loop c body k) o

end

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
      (hs : storeLValue env m lv v = .ok m') (h : Resume env m' k o) :
      Step ⟨env, m, .assign lv e, k⟩ o
  | assignHeapEvalFault {env m lv e f k} (he : evalExpr env m e = .error f) :
      Step ⟨env, m, .assign lv e, k⟩ (.fault f)
  | assignHeapStoreFault {env m lv e v f k} (he : evalExpr env m e = .ok v)
      (hs : storeLValue env m lv v = .error f) :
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
  | retNone {env m k} : Step ⟨env, m, .ret none, k⟩ (.ret .undef m)
  | retSome {env m e v k} (h : evalExpr env m e = .ok v) :
      Step ⟨env, m, .ret (some e), k⟩ (.ret v m)
  | retFault {env m e f k} (h : evalExpr env m e = .error f) :
      Step ⟨env, m, .ret (some e), k⟩ (.fault f)
  | breakStep {env m k o} (h : ResumeBreak env m k o) :
      Step ⟨env, m, .break, k⟩ o
  | continueStep {env m k o} (h : ResumeContinue env m k o) :
      Step ⟨env, m, .continue, k⟩ o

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
