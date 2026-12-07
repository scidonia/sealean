/-
The shipped `scan_string` body, reified from `c/json_parser.c`, and its
source-body contract: from actual arguments and memory the call terminates,
returns the string tail's end index or the refusal sentinel, and leaves the
heap unchanged.

The reified body is the front end's lowering of the shipped bytes, not the
model's spelling. It reaches the same outcome as the proved model
`Sealean.Examples.scanStringFunc`; the lemmas below transport the model's total
correctness through that fact.

The two bodies differ only in how `||`/`&&` chains associate and in whether a
conjunction is factored out of an `if`. `StEq`/`CtxRel` relate the statements
and their continuations, `step_OEq` simulates one structural step, and `EvalEq`
absorbs condition differences; `StEq_emitBody` relates the loop bodies through
`normStmt`.

Two obligations remain open (`sorry`). `haltsTo_StEq` is the statement
transport: `HaltsTo` is a proposition indexed by `State`, so a step-counting
measure is a rejected large elimination, and the structural induction leaves the
conjunction-split case unable to name the loop state the tactic introduced.
`normStmt_emitBody` is the definitional equality of the normalized emitted body
with `scanBody`. `sourceScanString_body_eq`, and therefore
`sourceScanString_totalCorrect` and the three witnesses, are proved from these
two and print `sorryAx`.
-/

import Lean
import Sealean.C.Frontend
import Sealean.Examples.String
import Sealean.Contracts.Contract

namespace Sealean.C.String

open Lean Elab Command
open Sealean Sealean.Contracts Sealean.Proofs

/--
Emit `def <current namespace>.<declName> : Sealean.Func` as the lowering of the
C function named by the string literal, read from the given translation unit
and header. No model and no equality check: the caller states the contract.
-/
elab "c_source_func " "(" src:term ")" ppSpace "(" hdr:term ")" ppSpace
    fn:str ppSpace declName:ident : command => do
  let getStr (stx : Syntax) : CommandElabM String := liftTermElabM do
    let e ← Term.elabTerm stx none
    let e ← instantiateMVars e
    match e with
    | .lit (.strVal s) => pure s
    | _ => throwError "c_source_func: argument is not a string literal"
  let srcStr ← getStr src
  let hdrStr ← getStr hdr
  let expr ← match Sealean.C.Frontend.sourceFuncExpr srcStr hdrStr fn.getString with
    | .ok e => pure e
    | .error e => throwError "c_source_func: {e}"
  let ns ← getCurrNamespace
  liftCoreM <| addDecl (.defnDecl
    { name := ns.str declName.getId.toString, levelParams := [], type := mkConst ``Sealean.Func,
      value := expr, hints := .abbrev, safety := .safe })

c_source_func (include_str "../../c/json_parser.c") (include_str "../../c/json_parser.h")
  "scan_string" sourceScanString

/-- The reified term keeps the model's parameter list. -/
theorem sourceScanString_params :
    sourceScanString.params = Sealean.Examples.scanStringFunc.params := rfl

/-! ## `||` reassociation preserves value and fault -/

/-- The model's right-nested `||` and C's left-nested one agree. -/
theorem eval_orElse_assoc (env : Env) (m : Mem) (a b c : Expr) :
    evalExpr env m (.orElse (.orElse a b) c) =
      evalExpr env m (.orElse a (.orElse b c)) := by
  simp only [evalExpr]
  cases h1 : evalExpr env m a with
  | error f => simp only [h1] <;> rfl
  | ok va =>
    cases h2 : Val.truthy va with
    | error f => simp only [h1, h2] <;> rfl
    | ok ba =>
      cases ba with
      | true => simp only [h1, h2] <;> rfl
      | false =>
        cases h3 : evalExpr env m b with
        | error f => simp only [h1, h2, h3] <;> rfl
        | ok vb =>
          cases h4 : Val.truthy vb with
          | error f => simp only [h1, h2, h3, h4] <;> rfl
          | ok bb =>
            cases bb with
            | true => simp only [h1, h2, h3, h4] <;> rfl
            | false =>
              cases h5 : evalExpr env m c with
              | error f => simp only [h1, h2, h3, h4, h5] <;> rfl
              | ok vc =>
                cases h6 : Val.truthy vc with
                | error f => simp only [h1, h2, h3, h4, h5, h6] <;> rfl
                | ok bc =>
                    cases bc <;> simp only [h1, h2, h3, h4, h5, h6] <;> rfl

/-- The left-nested `||` chain `((a || b) || c) || ...`. -/
def orLeftChain (a : Expr) : List Expr → Expr
  | [] => a
  | b :: l => orLeftChain (.orElse a b) l

/-- The right-nested `||` chain `a || (b || (c || ...))`. -/
def orRightChain : Expr → List Expr → Expr
  | a, [] => a
  | a, b :: l => .orElse a (orRightChain b l)

/-- Reassociating the head of a right-nested chain leaves its value and fault
alone. -/
theorem eval_orRightChain_orElse (env : Env) (m : Mem) (a b : Expr) (l : List Expr) :
    evalExpr env m (orRightChain (.orElse a b) l) =
      evalExpr env m (.orElse a (orRightChain b l)) := by
  cases l with
  | nil => rfl
  | cons c l => exact eval_orElse_assoc env m a b (orRightChain c l)

/-- The two `||` nestings of one chain have the same value and the same fault. -/
theorem eval_orLeftChain_eq_orRightChain (env : Env) (m : Mem) (l : List Expr) :
    ∀ a : Expr, evalExpr env m (orLeftChain a l) = evalExpr env m (orRightChain a l) := by
  induction l with
  | nil => intro a; rfl
  | cons b l ih =>
      intro a
      exact (ih (.orElse a b)).trans (eval_orRightChain_orElse env m a b l)

/-! ## Halting equivalences -/

/-- `seq` steps to its first component at the extended continuation. -/
theorem haltsTo_seq_iff (env : Env) (m : Mem) (a b : Stmt) (k : Cont) (o : Outcome) :
    HaltsTo ⟨env, m, .seq a b, k⟩ o ↔ HaltsTo ⟨env, m, a, .seq b k⟩ o := by
  constructor
  · intro h
    cases h with
    | ret hs => cases hs
    | fault hs => cases hs
    | step hs rest => cases hs; exact rest
  · intro h; exact HaltsTo.step Step.seq h

/-- A deterministic step into a successor preserves the halting outcomes. -/
theorem haltsTo_step {s s' : State} {o : Outcome} (h : Step s (.step s')) :
    HaltsTo s o ↔ HaltsTo s' o := by
  have hEq : ∀ {t : State}, Step s (.step t) → t = s' := by
    intro t ht
    have e : (Outcome.step t) = (Outcome.step s') := Step_deterministic ht h
    injection e with h'
  constructor
  · intro hs
    cases hs with
    | ret hstep => cases Step_deterministic hstep h
    | fault hstep => cases Step_deterministic hstep h
    | step hstep ht => rw [hEq hstep] at ht; exact ht
  · intro hs; exact HaltsTo.step h hs

/-- A faulting state halts only with that fault. -/
theorem haltsTo_fault_iff {s : State} {f : Fault} {o : Outcome} (h : Step s (.fault f)) :
    HaltsTo s o ↔ o = .fault f := by
  constructor
  · intro hs
    cases hs with
    | ret hstep => cases Step_deterministic hstep h
    | fault hstep => exact Step_deterministic hstep h
    | step hstep _ => cases Step_deterministic hstep h
  · intro ho; subst ho; exact HaltsTo.fault h

/-- A `skip` at a `seq` continuation resumes the statement it guards. -/
theorem haltsTo_skip_seq (env : Env) (m : Mem) (R : Stmt) (k : Cont) (o : Outcome) :
    HaltsTo ⟨env, m, .skip, .seq R k⟩ o ↔ HaltsTo ⟨env, m, R, k⟩ o :=
  haltsTo_step (Step.skip (Resume.seq env m R k))

/-- A returning state is transparent to a `seq` continuation: the return
discards the guarded statement. -/
theorem haltsTo_ret_seq (env : Env) (m : Mem) (R : Stmt) (k : Cont) (E : Expr)
    (o : Outcome) :
    HaltsTo ⟨env, m, .ret (some E), .seq R k⟩ o ↔
      HaltsTo ⟨env, m, .ret (some E), k⟩ o := by
  have hseq : ∀ {v : Val} {o' : Outcome},
      ResumeRet env m (.seq R k) v o' → ResumeRet env m k v o' := by
    intro v o' h
    cases h with
    | seq h' => exact h'
  have hseq' : ∀ {v : Val} {o' : Outcome},
      ResumeRet env m k v o' → ResumeRet env m (.seq R k) v o' := by
    intro v o' h; exact ResumeRet.seq h
  constructor
  · intro hs
    cases hs with
    | ret hstep =>
        cases hstep with
        | retSomeResume he hk => exact HaltsTo.ret (Step.retSomeResume he (hseq hk))
    | fault hstep =>
        cases hstep with
        | retSomeResume he hk => exact HaltsTo.fault (Step.retSomeResume he (hseq hk))
        | retFault he => exact HaltsTo.fault (Step.retFault he)
    | step hstep rest =>
        cases hstep with
        | retSomeResume he hk => exact HaltsTo.step (Step.retSomeResume he (hseq hk)) rest
  · intro hs
    cases hs with
    | ret hstep =>
        cases hstep with
        | retSomeResume he hk => exact HaltsTo.ret (Step.retSomeResume he (hseq' hk))
    | fault hstep =>
        cases hstep with
        | retSomeResume he hk => exact HaltsTo.fault (Step.retSomeResume he (hseq' hk))
        | retFault he => exact HaltsTo.fault (Step.retFault he)
    | step hstep rest =>
        cases hstep with
        | retSomeResume he hk => exact HaltsTo.step (Step.retSomeResume he (hseq' hk)) rest

/-- An `if` whose condition evaluates alike on both sides halts alike. -/
theorem haltsTo_ite_congr {env : Env} {m : Mem} {c c' : Expr} {t e : Stmt} {k : Cont}
    {o : Outcome} (hc : evalCond env m c = evalCond env m c') :
    HaltsTo ⟨env, m, .ite c t e, k⟩ o ↔ HaltsTo ⟨env, m, .ite c' t e, k⟩ o := by
  cases h : evalCond env m c with
  | ok b =>
      cases b with
      | true =>
          have h' : evalCond env m c' = .ok true := by rw [← hc]; exact h
          exact (haltsTo_step (Step.iteTrue (t := t) (e := e) h)).trans
            (haltsTo_step (Step.iteTrue (t := t) (e := e) h')).symm
      | false =>
          have h' : evalCond env m c' = .ok false := by rw [← hc]; exact h
          exact (haltsTo_step (Step.iteFalse (t := t) (e := e) h)).trans
            (haltsTo_step (Step.iteFalse (t := t) (e := e) h')).symm
  | error f =>
      have h' : evalCond env m c' = .error f := by rw [← hc]; exact h
      exact (haltsTo_fault_iff (Step.iteFault (t := t) (e := e) h)).trans
        (haltsTo_fault_iff (Step.iteFault (t := t) (e := e) h')).symm

/-! ## The `&&` split and the folded trailing `if` -/

/-- A trailing `if (...) { return e; } return r;` is the same statement as
`if (...) { return e; } else { return r; }`. -/
theorem haltsTo_final_if_fold (env : Env) (m : Mem) (c : Expr) (E : Expr) (R : Stmt)
    (k : Cont) (o : Outcome) :
    HaltsTo ⟨env, m, .seq (.ite c (.ret (some E)) .skip) R, k⟩ o ↔
      HaltsTo ⟨env, m, .ite c (.ret (some E)) R, k⟩ o := by
  rw [haltsTo_seq_iff]
  cases hc : evalCond env m c with
  | ok b =>
      cases b with
      | true =>
          exact (haltsTo_step (Step.iteTrue (t := .ret (some E)) (e := .skip) hc)).trans
            ((haltsTo_ret_seq env m R k E o).trans
              (haltsTo_step (Step.iteTrue (t := .ret (some E)) (e := R) hc)).symm)
      | false =>
          exact (haltsTo_step (Step.iteFalse (t := .ret (some E)) (e := .skip) hc)).trans
            ((haltsTo_skip_seq env m R k o).trans
              (haltsTo_step (Step.iteFalse (t := .ret (some E)) (e := R) hc)).symm)
  | error f =>
      exact (haltsTo_fault_iff (Step.iteFault (t := .ret (some E)) (e := .skip) hc)).trans
        (haltsTo_fault_iff (Step.iteFault (t := .ret (some E)) (e := R) hc)).symm


/-! ## The `&&` split -/

/-- `&&` is false as soon as a left operand is false. -/
theorem evalCond_andThen_false {env : Env} {m : Mem} {A B : Expr}
    (h : evalCond env m A = .ok false) :
    evalCond env m (.andThen A B) = .ok false := by
  unfold evalCond at h ⊢
  cases hA : evalExpr env m A with
  | error f => simp only [hA] at h; cases h
  | ok va =>
      simp only [evalExpr, hA]
      rw [show Val.truthy va = .ok false from by simpa [hA] using h]
      simp [Val.truthy]

/-- `&&` takes its left operand's fault. -/
theorem evalCond_andThen_error {env : Env} {m : Mem} {A B : Expr} {f : Fault}
    (h : evalCond env m A = .error f) :
    evalCond env m (.andThen A B) = .error f := by
  unfold evalCond at h ⊢
  cases hA : evalExpr env m A with
  | error g =>
      simp only [hA] at h
      cases h
      simp only [evalExpr, hA]
  | ok va =>
      simp only [evalExpr, hA]
      rw [show Val.truthy va = .error f from by simpa [hA] using h]

/-- A true left operand leaves the conjunction to the right one. -/
theorem evalCond_andThen_true {env : Env} {m : Mem} {A B : Expr} {y : Bool}
    (hA : evalCond env m A = .ok true) (hB : evalCond env m B = .ok y) :
    evalCond env m (.andThen A B) = .ok y :=
  Sealean.Examples.eval_and env m A B true y hA hB

/-- A true left operand propagates a faulting right one. -/
theorem evalCond_andThen_true_error {env : Env} {m : Mem} {A B : Expr} {f : Fault}
    (hA : evalCond env m A = .ok true) (hB : evalCond env m B = .error f) :
    evalCond env m (.andThen A B) = .error f := by
  unfold evalCond at hA hB ⊢
  cases h1 : evalExpr env m A with
  | error g => simp only [h1] at hA; cases hA
  | ok va =>
      simp only [evalExpr, h1]
      rw [show Val.truthy va = .ok true from by simpa [h1] using hA]
      cases h2 : evalExpr env m B with
      | error g =>
          simp only [h2] at hB
          cases hB
          simp only [evalExpr, h2]
      | ok vb =>
          simp only [evalExpr, h2]
          rw [show Val.truthy vb = .error f from by simpa [h2] using hB]

/-- Factoring `if (A && B) T else E` into `if (A) (if (B) T else E) else E` is
invisible to the halting outcomes, at every continuation. -/
theorem haltsTo_ite_andThen_split (env : Env) (m : Mem) (A B : Expr) (T E : Stmt)
    (k : Cont) (o : Outcome) :
    HaltsTo ⟨env, m, .ite (.andThen A B) T E, k⟩ o ↔
      HaltsTo ⟨env, m, .ite A (.ite B T E) E, k⟩ o := by
  cases hA : evalCond env m A with
  | error f =>
      have hAB : evalCond env m (.andThen A B) = .error f := evalCond_andThen_error hA
      exact (haltsTo_fault_iff
          (Step.iteFault (c := .andThen A B) (t := T) (e := E) (k := k) hAB)).trans
        (haltsTo_fault_iff
          (Step.iteFault (c := A) (t := .ite B T E) (e := E) (k := k) hA)).symm
  | ok x =>
      cases x with
      | false =>
          have hAB : evalCond env m (.andThen A B) = .ok false := evalCond_andThen_false hA
          have hL : HaltsTo ⟨env, m, .ite (.andThen A B) T E, k⟩ o ↔
              HaltsTo ⟨env, m, E, k⟩ o :=
            haltsTo_step
              (Step.iteFalse (c := .andThen A B) (t := T) (e := E) (k := k) hAB)
          have hR : HaltsTo ⟨env, m, .ite A (.ite B T E) E, k⟩ o ↔
              HaltsTo ⟨env, m, E, k⟩ o :=
            haltsTo_step (Step.iteFalse (c := A) (t := .ite B T E) (e := E) (k := k) hA)
          exact hL.trans hR.symm
      | true =>
          cases hB : evalCond env m B with
          | error f =>
              have hAB : evalCond env m (.andThen A B) = .error f :=
                evalCond_andThen_true_error (B := B) hA hB
              exact (haltsTo_fault_iff
                  (Step.iteFault (c := .andThen A B) (t := T) (e := E) (k := k) hAB)).trans
                ((haltsTo_step
                    (Step.iteTrue (c := A) (t := .ite B T E) (e := E) (k := k) hA)).trans
                  (haltsTo_fault_iff
                    (Step.iteFault (c := B) (t := T) (e := E) (k := k) hB))).symm
          | ok y =>
              cases y with
              | true =>
                  have hAB : evalCond env m (.andThen A B) = .ok true :=
                    evalCond_andThen_true (B := B) (y := true) hA hB
                  exact (haltsTo_step
                      (Step.iteTrue (c := .andThen A B) (t := T) (e := E) (k := k) hAB)).trans
                    ((haltsTo_step
                        (Step.iteTrue (c := A) (t := .ite B T E) (e := E) (k := k) hA)).trans
                      (haltsTo_step
                        (Step.iteTrue (c := B) (t := T) (e := E) (k := k) hB))).symm
              | false =>
                  have hAB : evalCond env m (.andThen A B) = .ok false :=
                    evalCond_andThen_true (B := B) (y := false) hA hB
                  exact (haltsTo_step
                      (Step.iteFalse (c := .andThen A B) (t := T) (e := E) (k := k) hAB)).trans
                    ((haltsTo_step
                        (Step.iteTrue (c := A) (t := .ite B T E) (e := E) (k := k) hA)).trans
                      (haltsTo_step
                        (Step.iteFalse (c := B) (t := T) (e := E) (k := k) hB))).symm

/-- Replacing a `seq`'s first component by a statement equivalent at every
continuation leaves the outcome alone. -/
theorem haltsTo_seq_congr {e : Env} {m : Mem} {a a' b : Stmt} {k : Cont}
    (h : ∀ (kl : Cont) (p : Outcome), HaltsTo ⟨e, m, a, kl⟩ p ↔ HaltsTo ⟨e, m, a', kl⟩ p)
    (p : Outcome) :
    HaltsTo ⟨e, m, .seq a b, k⟩ p ↔ HaltsTo ⟨e, m, .seq a' b, k⟩ p := by
  rw [haltsTo_seq_iff, haltsTo_seq_iff]
  exact h (.seq b k) p

/-! ## Continuation transport -/

/-- A pair of continuations: the same statement in front of both sides, closed
under the loop, block and call-frame constructors. -/
inductive CPair (k₁ k₂ : Cont) : Cont → Cont → Prop
  | base : CPair k₁ k₂ k₁ k₂
  | seq (s : Stmt) {C₁ C₂ : Cont} : CPair k₁ k₂ C₁ C₂ → CPair k₁ k₂ (.seq s C₁) (.seq s C₂)
  | block {C₁ C₂ : Cont} : CPair k₁ k₂ C₁ C₂ → CPair k₁ k₂ (.block C₁) (.block C₂)
  | loop (c : Expr) (body : Stmt) {C₁ C₂ : Cont} :
      CPair k₁ k₂ C₁ C₂ → CPair k₁ k₂ (.loop c body C₁) (.loop c body C₂)
  | frame (e : Env) (dest : Option VarName) {C₁ C₂ : Cont} :
      CPair k₁ k₂ C₁ C₂ → CPair k₁ k₂ (.frame e dest C₁) (.frame e dest C₂)

/-- Two outcomes a run may hand to a continuation pair: a halting run proceeds
the same way from them, or they are steps into a pair of related states. -/
def OSim (k₁ k₂ : Cont) (o₁ o₂ : Outcome) : Prop :=
  (∀ p : Outcome, HaltFrom o₁ p → HaltFrom o₂ p) ∨
    (∃ (s₁ s₂ : State), o₁ = .step s₁ ∧ o₂ = .step s₂ ∧
      s₁.env = s₂.env ∧ s₁.mem = s₂.mem ∧ s₁.stmt = s₂.stmt ∧ CPair k₁ k₂ s₁.k s₂.k)

/-- Resuming one side of a continuation pair produces the other side's resume
at a related outcome. -/
theorem resume_sim {k₁ k₂ : Cont}
    (hfin : ∀ (e : Env) (m : Mem) (o : Outcome),
      HaltFrom (finish e m k₁) o ↔ HaltFrom (finish e m k₂) o)
    {C₁ C₂ : Cont} (hC : CPair k₁ k₂ C₁ C₂) :
    ∀ (e : Env) (m : Mem) (o₁ : Outcome), Resume e m C₁ o₁ →
      ∃ o₂, Resume e m C₂ o₂ ∧ OSim k₁ k₂ o₁ o₂ := by
  induction hC with
  | base =>
      intro e m o₁ hr
      have ho : o₁ = finish e m k₁ := (Resume_eq_finish hr).symm
      refine ⟨finish e m k₂, Resume_finish e m k₂, Or.inl ?_⟩
      intro p hp
      rw [ho] at hp
      exact (hfin e m p).mp hp
  | seq s hC' ih =>
      intro e m o₁ hr
      cases hr with
      | seq =>
          exact ⟨.step ⟨e, m, s, _⟩, Resume.seq e m s _,
            Or.inr ⟨⟨e, m, s, _⟩, ⟨e, m, s, _⟩, rfl, rfl, rfl, rfl, rfl, hC'⟩⟩
  | block hC' ih =>
      intro e m o₁ hr
      cases hr with
      | block hk =>
          obtain ⟨o₂, hk₂, hos⟩ := ih e m o₁ hk
          exact ⟨o₂, Resume.block hk₂, hos⟩
  | loop c body hC' ih =>
      intro e m o₁ hr
      cases hr with
      | loopTrue hc =>
          exact ⟨.step ⟨e, m, body, _⟩, Resume.loopTrue hc,
            Or.inr ⟨⟨e, m, body, _⟩, ⟨e, m, body, _⟩,
              rfl, rfl, rfl, rfl, rfl, CPair.loop c body hC'⟩⟩
      | loopFalse hc hk =>
          obtain ⟨o₂, hk₂, hos⟩ := ih e m o₁ hk
          exact ⟨o₂, Resume.loopFalse hc hk₂, hos⟩
      | loopFault hc =>
          exact ⟨.fault _, Resume.loopFault hc, Or.inl (fun p hp => hp)⟩
  | frame e' dest hC' ih =>
      intro e m o₁ hr
      cases hr with
      | frame => exact ⟨.fault _, Resume.frame, Or.inl (fun p hp => hp)⟩

/-- The computable halting outcome of a continuation pair is related. -/
theorem finish_sim {k₁ k₂ : Cont}
    (hfin : ∀ (e : Env) (m : Mem) (o : Outcome),
      HaltFrom (finish e m k₁) o ↔ HaltFrom (finish e m k₂) o)
    {C₁ C₂ : Cont} (hC : CPair k₁ k₂ C₁ C₂) (e : Env) (m : Mem) :
    OSim k₁ k₂ (finish e m C₁) (finish e m C₂) := by
  obtain ⟨o₂, h₂, hos⟩ := resume_sim hfin hC e m (finish e m C₁) (Resume_finish e m C₁)
  have ho : o₂ = finish e m C₂ := (Resume_eq_finish h₂).symm
  subst ho
  exact hos

/-- Returning through one side of a continuation pair produces the other side's
return at a related outcome. -/
theorem resumeRet_sim {k₁ k₂ : Cont}
    (hfin : ∀ (e : Env) (m : Mem) (o : Outcome),
      HaltFrom (finish e m k₁) o ↔ HaltFrom (finish e m k₂) o)
    (hret : ∀ (e : Env) (m : Mem) (v : Val), finishRet e m k₁ v = finishRet e m k₂ v)
    {C₁ C₂ : Cont} (hC : CPair k₁ k₂ C₁ C₂) :
    ∀ (e : Env) (m : Mem) (v : Val) (o₁ : Outcome), ResumeRet e m C₁ v o₁ →
      ∃ o₂, ResumeRet e m C₂ v o₂ ∧ OSim k₁ k₂ o₁ o₂ := by
  induction hC with
  | base =>
      intro e m v o₁ hr
      have ho : o₁ = finishRet e m k₁ v := (ResumeRet_eq_finishRet hr).symm
      refine ⟨finishRet e m k₂ v, ResumeRet_finishRet e m k₂ v, Or.inl ?_⟩
      intro p hp
      rw [ho, hret] at hp
      exact hp
  | seq s hC' ih =>
      intro e m v o₁ hr
      cases hr with
      | seq hk =>
          obtain ⟨o₂, hk₂, hos⟩ := ih e m v o₁ hk
          exact ⟨o₂, ResumeRet.seq hk₂, hos⟩
  | block hC' ih =>
      intro e m v o₁ hr
      cases hr with
      | block hk =>
          obtain ⟨o₂, hk₂, hos⟩ := ih e m v o₁ hk
          exact ⟨o₂, ResumeRet.block hk₂, hos⟩
  | loop c body hC' ih =>
      intro e m v o₁ hr
      cases hr with
      | loop hk =>
          obtain ⟨o₂, hk₂, hos⟩ := ih e m v o₁ hk
          exact ⟨o₂, ResumeRet.loop hk₂, hos⟩
  | frame e' dest hC' ih =>
      intro e m v o₁ hr
      cases dest with
      | none =>
          cases hr with
          | frameNone hk =>
              obtain ⟨o₂, hk₂, hos⟩ := resume_sim hfin hC' e' m o₁ hk
              exact ⟨o₂, ResumeRet.frameNone hk₂, hos⟩
      | some x =>
          cases hr with
          | frameSome hk =>
              obtain ⟨o₂, hk₂, hos⟩ := resume_sim hfin hC' (e'.update x v) m o₁ hk
              exact ⟨o₂, ResumeRet.frameSome hk₂, hos⟩

/-- Breaking out of one side of a continuation pair produces the other side's
break at a related outcome. -/
theorem resumeBreak_sim {k₁ k₂ : Cont}
    (hfin : ∀ (e : Env) (m : Mem) (o : Outcome),
      HaltFrom (finish e m k₁) o ↔ HaltFrom (finish e m k₂) o)
    (hbrk : ∀ (e : Env) (m : Mem) (o : Outcome),
      HaltFrom (finishBreak e m k₁) o → HaltFrom (finishBreak e m k₂) o)
    {C₁ C₂ : Cont} (hC : CPair k₁ k₂ C₁ C₂) :
    ∀ (e : Env) (m : Mem) (o₁ : Outcome), ResumeBreak e m C₁ o₁ →
      ∃ o₂, ResumeBreak e m C₂ o₂ ∧ OSim k₁ k₂ o₁ o₂ := by
  induction hC with
  | base =>
      intro e m o₁ hr
      have ho : o₁ = finishBreak e m k₁ := (ResumeBreak_eq_finish hr).symm
      refine ⟨finishBreak e m k₂, ResumeBreak_finish e m k₂, Or.inl ?_⟩
      intro p hp
      rw [ho] at hp
      exact hbrk e m p hp
  | seq s hC' ih =>
      intro e m o₁ hr
      cases hr with
      | seq hk =>
          obtain ⟨o₂, hk₂, hos⟩ := ih e m o₁ hk
          exact ⟨o₂, ResumeBreak.seq hk₂, hos⟩
  | block hC' ih =>
      intro e m o₁ hr
      cases hr with
      | block hk =>
          obtain ⟨o₂, hk₂, hos⟩ := ih e m o₁ hk
          exact ⟨o₂, ResumeBreak.block hk₂, hos⟩
  | loop c body hC' ih =>
      intro e m o₁ hr
      cases hr with
      | loop hk =>
          obtain ⟨o₂, hk₂, hos⟩ := resume_sim hfin hC' e m o₁ hk
          exact ⟨o₂, ResumeBreak.loop hk₂, hos⟩
  | frame e' dest hC' ih =>
      intro e m o₁ hr
      cases hr with
      | frame => exact ⟨.fault _, ResumeBreak.frame, Or.inl (fun p hp => hp)⟩

/-- The computable break outcome of a continuation pair is related. -/
theorem finishBreak_sim {k₁ k₂ : Cont}
    (hfin : ∀ (e : Env) (m : Mem) (o : Outcome),
      HaltFrom (finish e m k₁) o ↔ HaltFrom (finish e m k₂) o)
    (hbrk : ∀ (e : Env) (m : Mem) (o : Outcome),
      HaltFrom (finishBreak e m k₁) o → HaltFrom (finishBreak e m k₂) o)
    {C₁ C₂ : Cont} (hC : CPair k₁ k₂ C₁ C₂) (e : Env) (m : Mem) :
    OSim k₁ k₂ (finishBreak e m C₁) (finishBreak e m C₂) := by
  obtain ⟨o₂, h₂, hos⟩ :=
    resumeBreak_sim hfin hbrk hC e m (finishBreak e m C₁) (ResumeBreak_finish e m C₁)
  have ho : o₂ = finishBreak e m C₂ := (ResumeBreak_eq_finish h₂).symm
  subst ho
  exact hos

/-- Continuing in one side of a continuation pair produces the other side's
continue at a related outcome. -/
theorem resumeContinue_sim {k₁ k₂ : Cont}
    (hfin : ∀ (e : Env) (m : Mem) (o : Outcome),
      HaltFrom (finish e m k₁) o ↔ HaltFrom (finish e m k₂) o)
    (hcnt : ∀ (e : Env) (m : Mem) (o : Outcome),
      HaltFrom (finishContinue e m k₁) o → HaltFrom (finishContinue e m k₂) o)
    {C₁ C₂ : Cont} (hC : CPair k₁ k₂ C₁ C₂) :
    ∀ (e : Env) (m : Mem) (o₁ : Outcome), ResumeContinue e m C₁ o₁ →
      ∃ o₂, ResumeContinue e m C₂ o₂ ∧ OSim k₁ k₂ o₁ o₂ := by
  induction hC with
  | base =>
      intro e m o₁ hr
      have ho : o₁ = finishContinue e m k₁ := (ResumeContinue_eq_finish hr).symm
      refine ⟨finishContinue e m k₂, ResumeContinue_finish e m k₂, Or.inl ?_⟩
      intro p hp
      rw [ho] at hp
      exact hcnt e m p hp
  | seq s hC' ih =>
      intro e m o₁ hr
      cases hr with
      | seq hk =>
          obtain ⟨o₂, hk₂, hos⟩ := ih e m o₁ hk
          exact ⟨o₂, ResumeContinue.seq hk₂, hos⟩
  | block hC' ih =>
      intro e m o₁ hr
      cases hr with
      | block hk =>
          obtain ⟨o₂, hk₂, hos⟩ := ih e m o₁ hk
          exact ⟨o₂, ResumeContinue.block hk₂, hos⟩
  | loop c body hC' ih =>
      intro e m o₁ hr
      cases hr with
      | loop hk =>
          obtain ⟨o₂, hk₂, hos⟩ := resume_sim hfin (CPair.loop c body hC') e m o₁ hk
          exact ⟨o₂, ResumeContinue.loop hk₂, hos⟩
  | frame e' dest hC' ih =>
      intro e m o₁ hr
      cases hr with
      | frame => exact ⟨.fault _, ResumeContinue.frame, Or.inl (fun p hp => hp)⟩

/-- The computable continue outcome of a continuation pair is related. -/
theorem finishContinue_sim {k₁ k₂ : Cont}
    (hfin : ∀ (e : Env) (m : Mem) (o : Outcome),
      HaltFrom (finish e m k₁) o ↔ HaltFrom (finish e m k₂) o)
    (hcnt : ∀ (e : Env) (m : Mem) (o : Outcome),
      HaltFrom (finishContinue e m k₁) o → HaltFrom (finishContinue e m k₂) o)
    {C₁ C₂ : Cont} (hC : CPair k₁ k₂ C₁ C₂) (e : Env) (m : Mem) :
    OSim k₁ k₂ (finishContinue e m C₁) (finishContinue e m C₂) := by
  obtain ⟨o₂, h₂, hos⟩ :=
    resumeContinue_sim hfin hcnt hC e m (finishContinue e m C₁)
      (ResumeContinue_finish e m C₁)
  have ho : o₂ = finishContinue e m C₂ := (ResumeContinue_eq_finish h₂).symm
  subst ho
  exact hos

/-- One relational step from a state of a continuation pair has a relational
step on the other side at a related outcome. -/
theorem step_sim {k₁ k₂ : Cont}
    (hfin : ∀ (e : Env) (m : Mem) (o : Outcome),
      HaltFrom (finish e m k₁) o ↔ HaltFrom (finish e m k₂) o)
    (hret : ∀ (e : Env) (m : Mem) (v : Val), finishRet e m k₁ v = finishRet e m k₂ v)
    (hbrk : ∀ (e : Env) (m : Mem) (o : Outcome),
      HaltFrom (finishBreak e m k₁) o → HaltFrom (finishBreak e m k₂) o)
    (hcnt : ∀ (e : Env) (m : Mem) (o : Outcome),
      HaltFrom (finishContinue e m k₁) o → HaltFrom (finishContinue e m k₂) o)
    {s t : State} (henv : s.env = t.env) (hmem : s.mem = t.mem) (hstmt : s.stmt = t.stmt)
    (hC : CPair k₁ k₂ s.k t.k) {o₁ : Outcome} (hstep : Step s o₁) :
    ∃ o₂, Step t o₂ ∧ OSim k₁ k₂ o₁ o₂ := by
  rcases s with ⟨e, m, st, C₁⟩
  rcases t with ⟨e', m', st', C₂⟩
  have he : e = e' := henv
  have hm : m = m' := hmem
  have hs : st = st' := hstmt
  subst he
  subst hm
  subst hs
  cases hstep with
  | skip h =>
      obtain ⟨o₂, h₂, hos⟩ := resume_sim hfin hC _ _ _ h
      exact ⟨o₂, Step.skip h₂, hos⟩
  | seq =>
      exact ⟨_, Step.seq, Or.inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, CPair.seq _ hC⟩⟩
  | assignLocal hev h =>
      obtain ⟨o₂, h₂, hos⟩ := resume_sim hfin hC _ _ _ h
      exact ⟨o₂, Step.assignLocal hev h₂, hos⟩
  | assignLocalFault hev =>
      exact ⟨_, Step.assignLocalFault hev, Or.inl (fun p hp => hp)⟩
  | assignHeap hev hst h hlv =>
      obtain ⟨o₂, h₂, hos⟩ := resume_sim hfin hC _ _ _ h
      exact ⟨o₂, Step.assignHeap hev hst h₂ hlv, hos⟩
  | assignHeapEvalFault hev hlv =>
      exact ⟨_, Step.assignHeapEvalFault hev hlv, Or.inl (fun p hp => hp)⟩
  | assignHeapStoreFault hev hst hlv =>
      exact ⟨_, Step.assignHeapStoreFault hev hst hlv, Or.inl (fun p hp => hp)⟩
  | iteTrue hc =>
      exact ⟨_, Step.iteTrue hc, Or.inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, hC⟩⟩
  | iteFalse hc =>
      exact ⟨_, Step.iteFalse hc, Or.inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, hC⟩⟩
  | iteFault hc => exact ⟨_, Step.iteFault hc, Or.inl (fun p hp => hp)⟩
  | whileEnter h =>
      obtain ⟨o₂, h₂, hos⟩ := resume_sim hfin (CPair.loop _ _ hC) _ _ _ h
      exact ⟨o₂, Step.whileEnter h₂, hos⟩
  | blockEnter =>
      exact ⟨_, Step.blockEnter, Or.inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, CPair.block hC⟩⟩
  | retNoneResume h =>
      obtain ⟨o₂, h₂, hos⟩ := resumeRet_sim hfin hret hC _ _ _ _ h
      exact ⟨o₂, Step.retNoneResume h₂, hos⟩
  | retSomeResume hev h =>
      obtain ⟨o₂, h₂, hos⟩ := resumeRet_sim hfin hret hC _ _ _ _ h
      exact ⟨o₂, Step.retSomeResume hev h₂, hos⟩
  | retFault hev => exact ⟨_, Step.retFault hev, Or.inl (fun p hp => hp)⟩
  | call hargs =>
      exact ⟨_, Step.call hargs, Or.inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, CPair.frame _ _ hC⟩⟩
  | callFault hargs => exact ⟨_, Step.callFault hargs, Or.inl (fun p hp => hp)⟩
  | breakStep h =>
      obtain ⟨o₂, h₂, hos⟩ := resumeBreak_sim hfin hbrk hC _ _ _ h
      exact ⟨o₂, Step.breakStep h₂, hos⟩
  | continueStep h =>
      obtain ⟨o₂, h₂, hos⟩ := resumeContinue_sim hfin hcnt hC _ _ _ h
      exact ⟨o₂, Step.continueStep h₂, hos⟩
  | «extern» hargs hpre hexec h =>
      obtain ⟨o₂, h₂, hos⟩ := resume_sim hfin hC _ _ _ h
      exact ⟨o₂, Step.extern hargs hpre hexec h₂, hos⟩
  | externOutOfContract hargs hpre hexec h =>
      obtain ⟨o₂, h₂, hos⟩ := resume_sim hfin hC _ _ _ h
      exact ⟨o₂, Step.externOutOfContract hargs hpre hexec h₂, hos⟩
  | externOutOfContractFault hargs hpre hexec =>
      exact ⟨_, Step.externOutOfContractFault hargs hpre hexec, Or.inl (fun p hp => hp)⟩
  | externArgFault hargs =>
      exact ⟨_, Step.externArgFault hargs, Or.inl (fun p hp => hp)⟩

/-- A halting run from one side of a continuation pair halts on the other side
with the same outcome. -/
theorem haltsTo_sim {k₁ k₂ : Cont}
    (hfin : ∀ (e : Env) (m : Mem) (o : Outcome),
      HaltFrom (finish e m k₁) o ↔ HaltFrom (finish e m k₂) o)
    (hret : ∀ (e : Env) (m : Mem) (v : Val), finishRet e m k₁ v = finishRet e m k₂ v)
    (hbrk : ∀ (e : Env) (m : Mem) (o : Outcome),
      HaltFrom (finishBreak e m k₁) o → HaltFrom (finishBreak e m k₂) o)
    (hcnt : ∀ (e : Env) (m : Mem) (o : Outcome),
      HaltFrom (finishContinue e m k₁) o → HaltFrom (finishContinue e m k₂) o) :
    ∀ (s t : State), s.env = t.env → s.mem = t.mem → s.stmt = t.stmt →
      CPair k₁ k₂ s.k t.k → ∀ o, HaltsTo s o → HaltsTo t o := by
  intro s t henv hmem hstmt hC o h
  induction h generalizing t with
  | ret hstep =>
      obtain ⟨o₂, h₂, hos⟩ := step_sim hfin hret hbrk hcnt henv hmem hstmt hC hstep
      rcases hos with hh | ⟨a₁, a₂, ho₁, -, -, -, -, -⟩
      · exact HaltFrom.haltsTo h₂ (hh _ HaltFrom.ret)
      · cases ho₁
  | fault hstep =>
      obtain ⟨o₂, h₂, hos⟩ := step_sim hfin hret hbrk hcnt henv hmem hstmt hC hstep
      rcases hos with hh | ⟨a₁, a₂, ho₁, -, -, -, -, -⟩
      · exact HaltFrom.haltsTo h₂ (hh _ HaltFrom.fault)
      · cases ho₁
  | step hstep rest ih =>
      obtain ⟨o₂, h₂, hos⟩ := step_sim hfin hret hbrk hcnt henv hmem hstmt hC hstep
      rcases hos with hh | ⟨a₁, a₂, ho₁, ho₂, he, hm, hst, hCp⟩
      · exact HaltFrom.haltsTo h₂ (hh _ (HaltFrom.step rest))
      · subst ho₂
        injection ho₁ with hsucc
        subst hsucc
        exact HaltsTo.step h₂ (ih a₂ he hm hst hCp)

/-- A step outcome resumed from halts exactly like the stepped-to state. -/
theorem haltFrom_step_iff {s : State} {o : Outcome} : HaltFrom (.step s) o ↔ HaltsTo s o := by
  constructor
  · intro h
    cases h with
    | step hs => exact hs
  · intro h; exact HaltFrom.step h

/-- Two continuations with the same resumption behaviour halt alike from every
statement. -/
theorem haltsTo_pair_iff {k₁ k₂ : Cont}
    (hfin : ∀ (e : Env) (m : Mem) (o : Outcome),
      HaltFrom (finish e m k₁) o ↔ HaltFrom (finish e m k₂) o)
    (hret : ∀ (e : Env) (m : Mem) (v : Val), finishRet e m k₁ v = finishRet e m k₂ v)
    (hbrk : ∀ (e : Env) (m : Mem) (o : Outcome),
      HaltFrom (finishBreak e m k₁) o ↔ HaltFrom (finishBreak e m k₂) o)
    (hcnt : ∀ (e : Env) (m : Mem) (o : Outcome),
      HaltFrom (finishContinue e m k₁) o ↔ HaltFrom (finishContinue e m k₂) o)
    (e : Env) (m : Mem) (st : Stmt) (o : Outcome) :
    HaltsTo ⟨e, m, st, k₁⟩ o ↔ HaltsTo ⟨e, m, st, k₂⟩ o := by
  constructor
  · intro h
    exact haltsTo_sim hfin hret (fun e m o => (hbrk e m o).mp) (fun e m o => (hcnt e m o).mp)
      ⟨e, m, st, k₁⟩ ⟨e, m, st, k₂⟩ rfl rfl rfl CPair.base o h
  · intro h
    exact haltsTo_sim (fun e m o => (hfin e m o).symm) (fun e m v => (hret e m v).symm)
      (fun e m o => (hbrk e m o).mpr) (fun e m o => (hcnt e m o).mpr)
      ⟨e, m, st, k₂⟩ ⟨e, m, st, k₁⟩ rfl rfl rfl CPair.base o h

/-- The emitted body's trailing statements, spelled as the front end lowers
them: the final `if` returns, then the trailing `return 0`. -/
abbrev emitTail : Stmt :=
  .seq (.ite (Sealean.Examples.exprEqU64 (.var "bad" .u64) 2)
      (.ret (some (.var "i" .u64))) .skip)
    (.ret (some (Sealean.Examples.litU64 0)))

/-- Folding the emitted tail into the model's final `if` is invisible. -/
theorem haltsTo_emitTail_iff (e : Env) (m : Mem) (k : Cont) (o : Outcome) :
    HaltsTo ⟨e, m, emitTail, k⟩ o ↔
      HaltsTo ⟨e, m, Sealean.Examples.scanFinalIf, k⟩ o :=
  haltsTo_final_if_fold e m _ _ _ k o

/-- The emitted loop may be handed the model's final `if` instead of its own
trailing statements. -/
theorem haltsTo_while_emit_iff (c : Expr) (body : Stmt) (k : Cont) (e : Env) (m : Mem)
    (o : Outcome) :
    HaltsTo ⟨e, m, .while c body, .seq emitTail k⟩ o ↔
      HaltsTo ⟨e, m, .while c body, .seq Sealean.Examples.scanFinalIf k⟩ o :=
  haltsTo_pair_iff (k₁ := .seq emitTail k) (k₂ := .seq Sealean.Examples.scanFinalIf k)
    (fun e m o => haltFrom_step_iff.trans ((haltsTo_emitTail_iff e m k o).trans
      haltFrom_step_iff.symm))
    (fun _ _ _ => rfl)
    (fun _ _ _ => Iff.rfl)
    (fun _ _ _ => Iff.rfl) e m _ o

/-! ## A generalized statement relation

The bodies differ only in how `||`/`&&` chains associate and in whether a
conjunction is factored out of an `if`. The relation below records exactly
which statements step alike, at a continuation pairing that is itself a
relation: the same statement in front of both sides, closed under loops,
blocks and call frames. -/

/-- Two expressions agree on every environment and memory. -/
def EvalEq (a b : Expr) : Prop := ∀ env m, evalExpr env m a = evalExpr env m b

theorem EvalEq.refl (a : Expr) : EvalEq a a := fun _ _ => rfl

theorem EvalEq.symm {a b : Expr} (h : EvalEq a b) : EvalEq b a := fun env m => (h env m).symm

theorem EvalEq.trans {a b c : Expr} (h1 : EvalEq a b) (h2 : EvalEq b c) : EvalEq a c :=
  fun env m => (h1 env m).trans (h2 env m)

/-- `||` agrees on both sides when its operands do. -/
theorem EvalEq_orElse {a a' b b' : Expr} (ha : EvalEq a a') (hb : EvalEq b b') :
    EvalEq (.orElse a b) (.orElse a' b') := by
  intro env m
  simp only [evalExpr, ha env m, hb env m]

/-- `&&` agrees on both sides when its operands do. -/
theorem EvalEq_andThen {a a' b b' : Expr} (ha : EvalEq a a') (hb : EvalEq b b') :
    EvalEq (.andThen a b) (.andThen a' b') := by
  intro env m
  simp only [evalExpr, ha env m, hb env m]

/-- `&&` is associative up to its value and fault. -/
theorem eval_andThen_assoc (env : Env) (m : Mem) (a b c : Expr) :
    evalExpr env m (.andThen (.andThen a b) c) =
      evalExpr env m (.andThen a (.andThen b c)) := by
  simp only [evalExpr]
  cases h1 : evalExpr env m a with
  | error f => simp only [h1] <;> rfl
  | ok va =>
      cases h2 : Val.truthy va with
      | error f => simp only [h1, h2] <;> rfl
      | ok ba =>
          cases ba with
          | false => simp only [h1, h2] <;> rfl
          | true =>
              cases h3 : evalExpr env m b with
              | error f => simp only [h1, h2, h3] <;> rfl
              | ok vb =>
                  cases h4 : Val.truthy vb with
                  | error f => simp only [h1, h2, h3, h4] <;> rfl
                  | ok bb =>
                      cases bb with
                      | false => simp only [h1, h2, h3, h4] <;> rfl
                      | true =>
                          cases h5 : evalExpr env m c with
                          | error f => simp only [h1, h2, h3, h4, h5] <;> rfl
                          | ok vc =>
                              cases h6 : Val.truthy vc with
                              | error f => simp only [h1, h2, h3, h4, h5, h6] <;> rfl
                              | ok bc =>
                                  cases bc <;> simp only [h1, h2, h3, h4, h5, h6] <;> rfl

/-- The `||` association law as an expression equivalence. -/
theorem EvalEq_or_assoc (a b c : Expr) :
    EvalEq (.orElse (.orElse a b) c) (.orElse a (.orElse b c)) :=
  fun env m => eval_orElse_assoc env m a b c

/-- The `&&` association law as an expression equivalence. -/
theorem EvalEq_and_assoc (a b c : Expr) :
    EvalEq (.andThen (.andThen a b) c) (.andThen a (.andThen b c)) :=
  fun env m => eval_andThen_assoc env m a b c

/-- Merge two `||` trees, right-nesting the first one's leaves in front of the
second. -/
def mergeOr : Expr → Expr → Expr
  | .orElse a b, y => .orElse a (mergeOr b y)
  | x, y => .orElse x y

/-- Merge two `&&` trees, right-nesting the first one's leaves in front of the
second. -/
def mergeAnd : Expr → Expr → Expr
  | .andThen a b, y => .andThen a (mergeAnd b y)
  | x, y => .andThen x y

/-- Right-nest a tree's `||`/`&&` nodes and leave every other node alone. -/
def normExpr : Expr → Expr
  | .orElse a b => mergeOr (normExpr a) (normExpr b)
  | .andThen a b => mergeAnd (normExpr a) (normExpr b)
  | e => e

/-- Merging a `||` tree right-nests it without changing its value or fault. -/
theorem EvalEq_mergeOr : ∀ (x y : Expr), EvalEq (.orElse x y) (mergeOr x y)
  | .orElse a b, y =>
      (EvalEq_or_assoc a b y).trans (EvalEq_orElse (EvalEq.refl a) (EvalEq_mergeOr b y))
  | .const v t, _ => EvalEq.refl _
  | .var x t, _ => EvalEq.refl _
  | .deref p t, _ => EvalEq.refl _
  | .addrOf lv, _ => EvalEq.refl _
  | .unop op e t, _ => EvalEq.refl _
  | .arith op a b t, _ => EvalEq.refl _
  | .cmp op a b, _ => EvalEq.refl _
  | .andThen a b, _ => EvalEq.refl _
  | .cast e t, _ => EvalEq.refl _
  | .sizeof t, _ => EvalEq.refl _
  | .alignof t, _ => EvalEq.refl _

theorem EvalEq_mergeAnd : ∀ (x y : Expr), EvalEq (.andThen x y) (mergeAnd x y)
  | .andThen a b, y =>
      (EvalEq_and_assoc a b y).trans (EvalEq_andThen (EvalEq.refl a) (EvalEq_mergeAnd b y))
  | .const v t, _ => EvalEq.refl _
  | .var x t, _ => EvalEq.refl _
  | .deref p t, _ => EvalEq.refl _
  | .addrOf lv, _ => EvalEq.refl _
  | .unop op e t, _ => EvalEq.refl _
  | .arith op a b t, _ => EvalEq.refl _
  | .cmp op a b, _ => EvalEq.refl _
  | .orElse a b, _ => EvalEq.refl _
  | .cast e t, _ => EvalEq.refl _
  | .sizeof t, _ => EvalEq.refl _
  | .alignof t, _ => EvalEq.refl _

theorem EvalEq_normExpr : ∀ e : Expr, EvalEq e (normExpr e)
  | .orElse a b =>
      (EvalEq_orElse (EvalEq_normExpr a) (EvalEq_normExpr b)).trans
        (EvalEq_mergeOr (normExpr a) (normExpr b))
  | .andThen a b =>
      (EvalEq_andThen (EvalEq_normExpr a) (EvalEq_normExpr b)).trans
        (EvalEq_mergeAnd (normExpr a) (normExpr b))
  | .const v t => EvalEq.refl _
  | .var x t => EvalEq.refl _
  | .deref p t => EvalEq.refl _
  | .addrOf lv => EvalEq.refl _
  | .unop op e t => EvalEq.refl _
  | .arith op a b t => EvalEq.refl _
  | .cmp op a b => EvalEq.refl _
  | .cast e t => EvalEq.refl _
  | .sizeof t => EvalEq.refl _
  | .alignof t => EvalEq.refl _

/-- Conditions that agree as expressions agree as conditions. -/
theorem evalCond_eq_of_evalExpr_eq {c c' : Expr} (h : EvalEq c c') (env : Env) (m : Mem) :
    evalCond env m c = evalCond env m c' := by
  unfold evalCond
  rw [h env m]

/-- A statement relation: the structural rewrites the emitted body needs. -/
inductive StEq : Stmt → Stmt → Prop
  | refl (s : Stmt) : StEq s s
  | seq {a1 a2 b1 b2 : Stmt} : StEq a1 a2 → StEq b1 b2 → StEq (.seq a1 b1) (.seq a2 b2)
  | assign {lv1 lv2 : LValue} {e1 e2 : Expr} :
      lv1 = lv2 → EvalEq e1 e2 → StEq (.assign lv1 e1) (.assign lv2 e2)
  | cond {c1 c2 : Expr} {t1 t2 e1 e2 : Stmt} :
      EvalEq c1 c2 → StEq t1 t2 → StEq e1 e2 → StEq (.ite c1 t1 e1) (.ite c2 t2 e2)
  | split {c A B1 B2 : Expr} {T1 E1 T2 E2 : Stmt} :
      EvalEq c (.andThen A B1) → EvalEq B1 B2 → StEq T1 T2 → StEq E1 E2 →
        StEq (.ite c T1 E1) (.ite A (.ite B2 T2 E2) E2)
  | splitRev {c A B1 B2 : Expr} {T1 E1 T2 E2 : Stmt} :
      EvalEq c (.andThen A B1) → EvalEq B1 B2 → StEq T1 T2 → StEq E1 E2 →
        StEq (.ite A (.ite B2 T1 E1) E1) (.ite c T2 E2)
  | loop {c1 c2 : Expr} {b1 b2 : Stmt} :
      EvalEq c1 c2 → StEq b1 b2 → StEq (.while c1 b1) (.while c2 b2)

/-- The statement relation is symmetric, swapping the split orientations. -/
theorem StEq.symm {a b : Stmt} (h : StEq a b) : StEq b a := by
  induction h with
  | refl => exact StEq.refl _
  | seq _ _ iha ihb => exact StEq.seq iha ihb
  | assign hlv heq => exact StEq.assign hlv.symm (EvalEq.symm heq)
  | cond hE _ _ iht ihe => exact StEq.cond (EvalEq.symm hE) iht ihe
  | split hEc hEq _ _ iht ihe => exact StEq.splitRev hEc hEq iht ihe
  | splitRev hEc hEq _ _ iht ihe => exact StEq.split hEc hEq iht ihe
  | loop hE _ ihb => exact StEq.loop (EvalEq.symm hE) ihb

/-- A continuation relation, generalizing the same-statement pairing. -/
inductive CtxRel : Cont → Cont → Prop
  | base (k : Cont) : CtxRel k k
  | seq {a b : Stmt} {C1 C2 : Cont} : StEq a b → CtxRel C1 C2 → CtxRel (.seq a C1) (.seq b C2)
  | block {C1 C2 : Cont} : CtxRel C1 C2 → CtxRel (.block C1) (.block C2)
  | loop {c1 c2 : Expr} {b1 b2 : Stmt} {C1 C2 : Cont} :
      EvalEq c1 c2 → StEq b1 b2 → CtxRel C1 C2 → CtxRel (.loop c1 b1 C1) (.loop c2 b2 C2)
  | frame {e : Env} {dest : Option VarName} {C1 C2 : Cont} :
      CtxRel C1 C2 → CtxRel (.frame e dest C1) (.frame e dest C2)

/-- The continuation relation is symmetric. -/
theorem CtxRel.symm {C1 C2 : Cont} (h : CtxRel C1 C2) : CtxRel C2 C1 := by
  induction h with
  | base k => exact CtxRel.base k
  | seq hst _ ih => exact CtxRel.seq (StEq.symm hst) ih
  | block _ ih => exact CtxRel.block ih
  | loop hE hS _ ih => exact CtxRel.loop (EvalEq.symm hE) (StEq.symm hS) ih
  | frame _ ih => exact CtxRel.frame ih

/-- Two outcomes a related pair of runs may hand to their continuations: the
left halts wherever the right does, or they are steps into related states. -/
def OEq (o1 o2 : Outcome) : Prop :=
  (∀ p : Outcome, HaltFrom o1 p → HaltFrom o2 p) ∨
    (∃ (s1 s2 : State), o1 = .step s1 ∧ o2 = .step s2 ∧
      s1.env = s2.env ∧ s1.mem = s2.mem ∧ StEq s1.stmt s2.stmt ∧ CtxRel s1.k s2.k)

/-- Resuming through a related continuation pair produces the right's resume at
a related outcome. -/
theorem resume_transport {C1 C2 : Cont} (hC : CtxRel C1 C2) :
    ∀ (e : Env) (m : Mem) (o1 : Outcome), Resume e m C1 o1 →
      ∃ o2, Resume e m C2 o2 ∧ OEq o1 o2 := by
  induction hC with
  | base k =>
      intro e m o1 hr
      exact ⟨o1, hr, Or.inl (fun p hp => hp)⟩
  | seq hst hC' ih =>
      intro e m o1 hr
      cases hr with
      | seq =>
          exact ⟨_, Resume.seq e m _ _, Or.inr ⟨_, _, rfl, rfl, rfl, rfl, hst, hC'⟩⟩
  | block hC' ih =>
      intro e m o1 hr
      cases hr with
      | block hk =>
          obtain ⟨o2, h2, ho⟩ := ih e m o1 hk
          exact ⟨o2, Resume.block h2, ho⟩
  | loop hE hS hC' ih =>
      intro e m o1 hr
      cases hr with
      | loopTrue hc =>
          have hc2 := (evalCond_eq_of_evalExpr_eq hE e m).symm.trans hc
          exact ⟨_, Resume.loopTrue hc2,
            Or.inr ⟨_, _, rfl, rfl, rfl, rfl, hS, CtxRel.loop hE hS hC'⟩⟩
      | loopFalse hc hk =>
          have hc2 := (evalCond_eq_of_evalExpr_eq hE e m).symm.trans hc
          obtain ⟨o2, h2, ho⟩ := ih e m o1 hk
          exact ⟨o2, Resume.loopFalse hc2 h2, ho⟩
      | loopFault hc =>
          have hc2 := (evalCond_eq_of_evalExpr_eq hE e m).symm.trans hc
          exact ⟨_, Resume.loopFault hc2, Or.inl (fun p hp => hp)⟩
  | frame hC' ih =>
      intro e m o1 hr
      cases hr with
      | frame => exact ⟨_, Resume.frame, Or.inl (fun p hp => hp)⟩

/-- Returning through a related continuation pair produces the right's return
at a related outcome. -/
theorem resumeRet_transport {C1 C2 : Cont} (hC : CtxRel C1 C2) :
    ∀ (e : Env) (m : Mem) (v : Val) (o1 : Outcome), ResumeRet e m C1 v o1 →
      ∃ o2, ResumeRet e m C2 v o2 ∧ OEq o1 o2 := by
  induction hC with
  | base k =>
      intro e m v o1 hr
      exact ⟨o1, hr, Or.inl (fun p hp => hp)⟩
  | seq _ hC' ih =>
      intro e m v o1 hr
      cases hr with
      | seq hk =>
          obtain ⟨o2, h2, ho⟩ := ih e m v o1 hk
          exact ⟨o2, ResumeRet.seq h2, ho⟩
  | block hC' ih =>
      intro e m v o1 hr
      cases hr with
      | block hk =>
          obtain ⟨o2, h2, ho⟩ := ih e m v o1 hk
          exact ⟨o2, ResumeRet.block h2, ho⟩
  | loop _ _ hC' ih =>
      intro e m v o1 hr
      cases hr with
      | loop hk =>
          obtain ⟨o2, h2, ho⟩ := ih e m v o1 hk
          exact ⟨o2, ResumeRet.loop h2, ho⟩
  | frame hC' ih =>
      intro e m v o1 hr
      cases hr with
      | frameNone hk =>
          obtain ⟨o2, h2, ho⟩ := resume_transport hC' _ m o1 hk
          exact ⟨o2, ResumeRet.frameNone h2, ho⟩
      | frameSome hk =>
          obtain ⟨o2, h2, ho⟩ := resume_transport hC' _ m o1 hk
          exact ⟨o2, ResumeRet.frameSome h2, ho⟩

/-- Breaking through a related continuation pair produces the right's break at
a related outcome. -/
theorem resumeBreak_transport {C1 C2 : Cont} (hC : CtxRel C1 C2) :
    ∀ (e : Env) (m : Mem) (o1 : Outcome), ResumeBreak e m C1 o1 →
      ∃ o2, ResumeBreak e m C2 o2 ∧ OEq o1 o2 := by
  induction hC with
  | base k =>
      intro e m o1 hr
      exact ⟨o1, hr, Or.inl (fun p hp => hp)⟩
  | seq _ hC' ih =>
      intro e m o1 hr
      cases hr with
      | seq hk =>
          obtain ⟨o2, h2, ho⟩ := ih e m o1 hk
          exact ⟨o2, ResumeBreak.seq h2, ho⟩
  | block hC' ih =>
      intro e m o1 hr
      cases hr with
      | block hk =>
          obtain ⟨o2, h2, ho⟩ := ih e m o1 hk
          exact ⟨o2, ResumeBreak.block h2, ho⟩
  | loop _ _ hC' ih =>
      intro e m o1 hr
      cases hr with
      | loop hk =>
          obtain ⟨o2, h2, ho⟩ := resume_transport hC' e m o1 hk
          exact ⟨o2, ResumeBreak.loop h2, ho⟩
  | frame hC' ih =>
      intro e m o1 hr
      cases hr with
      | frame => exact ⟨_, ResumeBreak.frame, Or.inl (fun p hp => hp)⟩

/-- Continuing through a related continuation pair produces the right's
continue at a related outcome. -/
theorem resumeContinue_transport {C1 C2 : Cont} (hC : CtxRel C1 C2) :
    ∀ (e : Env) (m : Mem) (o1 : Outcome), ResumeContinue e m C1 o1 →
      ∃ o2, ResumeContinue e m C2 o2 ∧ OEq o1 o2 := by
  induction hC with
  | base k =>
      intro e m o1 hr
      exact ⟨o1, hr, Or.inl (fun p hp => hp)⟩
  | seq _ hC' ih =>
      intro e m o1 hr
      cases hr with
      | seq hk =>
          obtain ⟨o2, h2, ho⟩ := ih e m o1 hk
          exact ⟨o2, ResumeContinue.seq h2, ho⟩
  | block hC' ih =>
      intro e m o1 hr
      cases hr with
      | block hk =>
          obtain ⟨o2, h2, ho⟩ := ih e m o1 hk
          exact ⟨o2, ResumeContinue.block h2, ho⟩
  | loop hE hS hC' ih =>
      intro e m o1 hr
      cases hr with
      | loop hk =>
          obtain ⟨o2, h2, ho⟩ := resume_transport (CtxRel.loop hE hS hC') e m o1 hk
          exact ⟨o2, ResumeContinue.loop h2, ho⟩
  | frame hC' ih =>
      intro e m o1 hr
      cases hr with
      | frame => exact ⟨_, ResumeContinue.frame, Or.inl (fun p hp => hp)⟩

/-- The conjunction-split step cases give their operands' conditions. -/
theorem evalCond_andThen_true_inv {env : Env} {m : Mem} {A B : Expr}
    (h : evalCond env m (.andThen A B) = .ok true) :
    evalCond env m A = .ok true ∧ evalCond env m B = .ok true := by
  simp only [evalCond, evalExpr] at h ⊢
  cases ha : evalExpr env m A with
  | error f => simp only [ha] at h; cases h
  | ok va =>
      simp only [ha] at h ⊢
      cases ht : Val.truthy va with
      | error f => simp only [ht] at h; cases h
      | ok ba =>
          cases ba with
          | false => simp only [ht] at h; cases h
          | true =>
              simp only [ht] at h ⊢
              cases hb : evalExpr env m B with
              | error f => simp only [hb] at h; cases h
              | ok vb =>
                  simp only [hb] at h ⊢
                  cases ht2 : Val.truthy vb with
                  | error f => simp only [ht2] at h; cases h
                  | ok bb =>
                      cases bb with
                      | false => simp only [ht2] at h; cases h
                      | true => simp [ht, ht2]

/-- A false conjunction is either a false left operand or a true left and a
false right. -/
theorem evalCond_andThen_false_inv {env : Env} {m : Mem} {A B : Expr}
    (h : evalCond env m (.andThen A B) = .ok false) :
    evalCond env m A = .ok false ∨
      (evalCond env m A = .ok true ∧ evalCond env m B = .ok false) := by
  simp only [evalCond, evalExpr] at h ⊢
  cases ha : evalExpr env m A with
  | error f => simp only [ha] at h; cases h
  | ok va =>
      simp only [ha] at h ⊢
      cases ht : Val.truthy va with
      | error f => simp only [ht] at h; cases h
      | ok ba =>
          cases ba with
          | false => exact Or.inl (by simp [ha, ht])
          | true =>
              simp only [ht] at h ⊢
              cases hb : evalExpr env m B with
              | error f => simp only [hb] at h; cases h
              | ok vb =>
                  simp only [hb] at h ⊢
                  cases ht2 : Val.truthy vb with
                  | error f => simp only [ht2] at h; cases h
                  | ok bb =>
                      cases bb with
                      | false => exact Or.inr ⟨by simp [ha, ht], by simp [hb, ht2]⟩
                      | true => simp only [ht2] at h; cases h

/-- A faulting conjunction is either a faulting left operand or a true left and
a faulting right. -/
theorem evalCond_andThen_error_inv {env : Env} {m : Mem} {A B : Expr} {f : Fault}
    (h : evalCond env m (.andThen A B) = .error f) :
    evalCond env m A = .error f ∨
      (evalCond env m A = .ok true ∧ evalCond env m B = .error f) := by
  simp only [evalCond, evalExpr] at h ⊢
  cases ha : evalExpr env m A with
  | error g =>
      simp only [ha] at h
      injection h with hgf
      subst hgf
      exact Or.inl (by simp [ha])
  | ok va =>
      simp only [ha] at h ⊢
      cases ht : Val.truthy va with
      | error g =>
          simp only [ht] at h
          injection h with hgf
          subst hgf
          exact Or.inl (by simp [ha, ht])
      | ok ba =>
          cases ba with
          | false => simp only [ht] at h; cases h
          | true =>
              simp only [ht] at h ⊢
              cases hb : evalExpr env m B with
              | error g =>
                  simp only [hb] at h
                  injection h with hgf
                  subst hgf
                  exact Or.inr ⟨by simp [ha, ht], by simp [hb]⟩
              | ok vb =>
                  simp only [hb] at h ⊢
                  cases ht2 : Val.truthy vb with
                  | error g =>
                      simp only [ht2] at h
                      injection h with hgf
                      subst hgf
                      exact Or.inr ⟨by simp [ha, ht], by simp [hb, ht2]⟩
                  | ok bb => cases bb <;> (simp only [ht2] at h; cases h)

/-! ## The one-step simulation and the transport -/

/-- The structural fragment of `StEq`: its children may be arbitrary `StEq`
derivations, but its head is never a conjunction split. -/
inductive StEqBasic : Stmt → Stmt → Prop
  | refl (s : Stmt) : StEqBasic s s
  | seq {a1 a2 b1 b2 : Stmt} : StEq a1 a2 → StEq b1 b2 → StEqBasic (.seq a1 b1) (.seq a2 b2)
  | assign {lv1 lv2 : LValue} {e1 e2 : Expr} :
      lv1 = lv2 → EvalEq e1 e2 → StEqBasic (.assign lv1 e1) (.assign lv2 e2)
  | cond {c1 c2 : Expr} {t1 t2 e1 e2 : Stmt} :
      EvalEq c1 c2 → StEq t1 t2 → StEq e1 e2 → StEqBasic (.ite c1 t1 e1) (.ite c2 t2 e2)
  | loop {c1 c2 : Expr} {b1 b2 : Stmt} :
      EvalEq c1 c2 → StEq b1 b2 → StEqBasic (.while c1 b1) (.while c2 b2)

/-- The structural fragment embeds in the statement relation. -/
theorem StEqBasic.toStEq {a b : Stmt} (h : StEqBasic a b) : StEq a b := by
  induction h with
  | refl => exact StEq.refl _
  | seq h1 h2 => exact StEq.seq h1 h2
  | assign h1 h2 => exact StEq.assign h1 h2
  | cond h1 h2 h3 => exact StEq.cond h1 h2 h3
  | loop h1 h2 => exact StEq.loop h1 h2

/-- One step from the left of a structural statement relation has a matching
step on the right at a related outcome. -/
theorem step_OEq {s t : State} (hst : StEqBasic s.stmt t.stmt) (hk : CtxRel s.k t.k)
    (henv : s.env = t.env) (hmem : s.mem = t.mem) {o1 : Outcome} (h1 : Step s o1) :
    ∃ o2, Step t o2 ∧ OEq o1 o2 := by
  rcases s with ⟨e, m, st, C1⟩
  rcases t with ⟨e', m', st', C2⟩
  simp only at henv hmem
  subst e'
  subst m'
  cases h1 with
  | skip hres =>
      cases hst with
      | refl =>
          obtain ⟨o2, h2, ho⟩ := resume_transport hk e m o1 hres
          exact ⟨o2, Step.skip h2, ho⟩
  | seq =>
      cases hst with
      | refl =>
          exact ⟨_, Step.seq,
            Or.inr ⟨_, _, rfl, rfl, rfl, rfl, StEq.refl _, CtxRel.seq (StEq.refl _) hk⟩⟩
      | seq hsa hsb =>
          exact ⟨_, Step.seq,
            Or.inr ⟨_, _, rfl, rfl, rfl, rfl, hsa, CtxRel.seq hsb hk⟩⟩
  | assignLocal hev hres =>
      cases hst with
      | refl =>
          obtain ⟨o2, h2, ho⟩ := resume_transport hk (e.update _ _) m o1 hres
          exact ⟨o2, Step.assignLocal hev h2, ho⟩
      | assign hlv heq =>
          rw [hlv.symm]
          obtain ⟨o2, h2, ho⟩ := resume_transport hk (e.update _ _) m o1 hres
          exact ⟨o2, Step.assignLocal ((heq e m).symm.trans hev) h2, ho⟩
  | assignLocalFault hev =>
      cases hst with
      | refl =>
          exact ⟨_, Step.assignLocalFault hev, Or.inl (fun p hp => hp)⟩
      | assign hlv heq =>
          rw [hlv.symm]
          exact ⟨_, Step.assignLocalFault ((heq e m).symm.trans hev),
            Or.inl (fun p hp => hp)⟩
  | assignHeap hev hs hres hlv =>
      cases hst with
      | refl =>
          obtain ⟨o2, h2, ho⟩ := resume_transport hk e _ o1 hres
          exact ⟨o2, Step.assignHeap hev hs h2 hlv, ho⟩
      | assign hlvEq heq =>
          rw [hlvEq.symm]
          obtain ⟨o2, h2, ho⟩ := resume_transport hk e _ o1 hres
          exact ⟨o2, Step.assignHeap ((heq e m).symm.trans hev) hs h2 hlv, ho⟩
  | assignHeapEvalFault hev hlv =>
      cases hst with
      | refl =>
          exact ⟨_, Step.assignHeapEvalFault hev hlv, Or.inl (fun p hp => hp)⟩
      | assign hlvEq heq =>
          rw [hlvEq.symm]
          exact ⟨_, Step.assignHeapEvalFault ((heq e m).symm.trans hev) hlv,
            Or.inl (fun p hp => hp)⟩
  | assignHeapStoreFault hev hs hlv =>
      cases hst with
      | refl =>
          exact ⟨_, Step.assignHeapStoreFault hev hs hlv, Or.inl (fun p hp => hp)⟩
      | assign hlvEq heq =>
          rw [hlvEq.symm]
          exact ⟨_, Step.assignHeapStoreFault ((heq e m).symm.trans hev) hs hlv,
            Or.inl (fun p hp => hp)⟩
  | iteTrue hc =>
      cases hst with
      | refl =>
          exact ⟨_, Step.iteTrue hc,
            Or.inr ⟨_, _, rfl, rfl, rfl, rfl, StEq.refl _, hk⟩⟩
      | cond hE hT hE' =>
          exact ⟨_, Step.iteTrue ((evalCond_eq_of_evalExpr_eq hE e m).symm.trans hc),
            Or.inr ⟨_, _, rfl, rfl, rfl, rfl, hT, hk⟩⟩
  | iteFalse hc =>
      cases hst with
      | refl =>
          exact ⟨_, Step.iteFalse hc,
            Or.inr ⟨_, _, rfl, rfl, rfl, rfl, StEq.refl _, hk⟩⟩
      | cond hE hT hE' =>
          exact ⟨_, Step.iteFalse ((evalCond_eq_of_evalExpr_eq hE e m).symm.trans hc),
            Or.inr ⟨_, _, rfl, rfl, rfl, rfl, hE', hk⟩⟩
  | iteFault hc =>
      cases hst with
      | refl =>
          exact ⟨_, Step.iteFault hc, Or.inl (fun p hp => hp)⟩
      | cond hE hT hE' =>
          exact ⟨_, Step.iteFault ((evalCond_eq_of_evalExpr_eq hE e m).symm.trans hc),
            Or.inl (fun p hp => hp)⟩
  | whileEnter hres =>
      cases hst with
      | refl =>
          obtain ⟨o2, h2, ho⟩ :=
            resume_transport (CtxRel.loop (EvalEq.refl _) (StEq.refl _) hk) e m o1 hres
          exact ⟨o2, Step.whileEnter h2, ho⟩
      | loop hE hB =>
          obtain ⟨o2, h2, ho⟩ := resume_transport (CtxRel.loop hE hB hk) e m o1 hres
          exact ⟨o2, Step.whileEnter h2, ho⟩
  | blockEnter =>
      cases hst with
      | refl =>
          exact ⟨_, Step.blockEnter,
            Or.inr ⟨_, _, rfl, rfl, rfl, rfl, StEq.refl _, CtxRel.block hk⟩⟩
  | retNoneResume hres =>
      cases hst with
      | refl =>
          obtain ⟨o2, h2, ho⟩ := resumeRet_transport hk e m .undef o1 hres
          exact ⟨o2, Step.retNoneResume h2, ho⟩
  | retSomeResume hev hres =>
      cases hst with
      | refl =>
          obtain ⟨o2, h2, ho⟩ := resumeRet_transport hk e m _ o1 hres
          exact ⟨o2, Step.retSomeResume hev h2, ho⟩
  | retFault hev =>
      cases hst with
      | refl => exact ⟨_, Step.retFault hev, Or.inl (fun p hp => hp)⟩
  | call hargs =>
      cases hst with
      | refl =>
          exact ⟨_, Step.call hargs,
            Or.inr ⟨_, _, rfl, rfl, rfl, rfl, StEq.refl _, CtxRel.frame hk⟩⟩
  | callFault hargs =>
      cases hst with
      | refl => exact ⟨_, Step.callFault hargs, Or.inl (fun p hp => hp)⟩
  | breakStep hres =>
      cases hst with
      | refl =>
          obtain ⟨o2, h2, ho⟩ := resumeBreak_transport hk e m o1 hres
          exact ⟨o2, Step.breakStep h2, ho⟩
  | continueStep hres =>
      cases hst with
      | refl =>
          obtain ⟨o2, h2, ho⟩ := resumeContinue_transport hk e m o1 hres
          exact ⟨o2, Step.continueStep h2, ho⟩
  | «extern» hargs hpre hexec hres =>
      cases hst with
      | refl =>
          obtain ⟨o2, h2, ho⟩ := resume_transport hk (bindDest e _ _) _ o1 hres
          exact ⟨o2, Step.extern hargs hpre hexec h2, ho⟩
  | externOutOfContract hargs hpre hexec hres =>
      cases hst with
      | refl =>
          obtain ⟨o2, h2, ho⟩ := resume_transport hk (bindDest e _ _) _ o1 hres
          exact ⟨o2, Step.externOutOfContract hargs hpre hexec h2, ho⟩
  | externOutOfContractFault hargs hpre hexec =>
      cases hst with
      | refl =>
          exact ⟨_, Step.externOutOfContractFault hargs hpre hexec,
            Or.inl (fun p hp => hp)⟩
  | externArgFault hargs =>
      cases hst with
      | refl => exact ⟨_, Step.externArgFault hargs, Or.inl (fun p hp => hp)⟩

/-- A halting run of the left halts alike on the right of a related pair. -/
theorem haltsTo_StEq_of_run (n : Nat) :
    ∀ (s t : State) (o : Outcome), run n s = some o →
      StEq s.stmt t.stmt → CtxRel s.k t.k → s.env = t.env → s.mem = t.mem → HaltsTo t o := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
      intro s t o hrun hst hk he hm
      cases n with
      | zero => simp [run] at hrun
      | succ n' =>
          rcases s with ⟨e, m, st, C1⟩
          rcases t with ⟨e', m', st', C2⟩
          simp only at he hm
          subst e'
          subst m'
          cases hs : stepFun ⟨e, m, st, C1⟩ with
          | step s1 =>
              have hrun' : run n' s1 = some o := by simpa [run, hs] using hrun
              have h1 : Step ⟨e, m, st, C1⟩ (.step s1) := by
                rw [Step_iff_stepFun]; exact hs
              cases hst with
              | refl =>
                  obtain ⟨o2, h2, hoeq⟩ := step_OEq (t := ⟨e, m, _, C2⟩) (StEqBasic.refl _) hk rfl rfl h1
                  rcases hoeq with hf | ⟨r1, r2, ho1, ho2, he1, hm1, hse, hce⟩
                  · exact HaltFrom.haltsTo h2 (hf _ (HaltFrom.step (run_sound hrun')))
                  · subst ho2
                    injection ho1 with hs1
                    subst hs1
                    exact HaltsTo.step h2
                      (ih n' (Nat.lt_succ_self n') _ r2 o hrun' hse hce he1 hm1)
              | seq hsa hsb =>
                  obtain ⟨o2, h2, hoeq⟩ := step_OEq (t := ⟨e, m, _, C2⟩) (StEqBasic.seq hsa hsb) hk rfl rfl h1
                  rcases hoeq with hf | ⟨r1, r2, ho1, ho2, he1, hm1, hse, hce⟩
                  · exact HaltFrom.haltsTo h2 (hf _ (HaltFrom.step (run_sound hrun')))
                  · subst ho2
                    injection ho1 with hs1
                    subst hs1
                    exact HaltsTo.step h2
                      (ih n' (Nat.lt_succ_self n') _ r2 o hrun' hse hce he1 hm1)
              | assign hlv heq =>
                  obtain ⟨o2, h2, hoeq⟩ := step_OEq (t := ⟨e, m, _, C2⟩) (StEqBasic.assign hlv heq) hk rfl rfl h1
                  rcases hoeq with hf | ⟨r1, r2, ho1, ho2, he1, hm1, hse, hce⟩
                  · exact HaltFrom.haltsTo h2 (hf _ (HaltFrom.step (run_sound hrun')))
                  · subst ho2
                    injection ho1 with hs1
                    subst hs1
                    exact HaltsTo.step h2
                      (ih n' (Nat.lt_succ_self n') _ r2 o hrun' hse hce he1 hm1)
              | cond hE hT hE' =>
                  obtain ⟨o2, h2, hoeq⟩ := step_OEq (t := ⟨e, m, _, C2⟩) (StEqBasic.cond hE hT hE') hk rfl rfl h1
                  rcases hoeq with hf | ⟨r1, r2, ho1, ho2, he1, hm1, hse, hce⟩
                  · exact HaltFrom.haltsTo h2 (hf _ (HaltFrom.step (run_sound hrun')))
                  · subst ho2
                    injection ho1 with hs1
                    subst hs1
                    exact HaltsTo.step h2
                      (ih n' (Nat.lt_succ_self n') _ r2 o hrun' hse hce he1 hm1)
              | loop hE hB =>
                  obtain ⟨o2, h2, hoeq⟩ := step_OEq (t := ⟨e, m, _, C2⟩) (StEqBasic.loop hE hB) hk rfl rfl h1
                  rcases hoeq with hf | ⟨r1, r2, ho1, ho2, he1, hm1, hse, hce⟩
                  · exact HaltFrom.haltsTo h2 (hf _ (HaltFrom.step (run_sound hrun')))
                  · subst ho2
                    injection ho1 with hs1
                    subst hs1
                    exact HaltsTo.step h2
                      (ih n' (Nat.lt_succ_self n') _ r2 o hrun' hse hce he1 hm1)
              | split hEc hEq hT hE' =>
                  rename_i c A B1 B2 T1 E1 T2 E2
                  cases h1 with
                  | iteTrue hc =>
                      have hc' := (evalCond_eq_of_evalExpr_eq hEc e m).symm.trans hc
                      obtain ⟨hA, hB1⟩ := evalCond_andThen_true_inv hc'
                      have hB2 := (evalCond_eq_of_evalExpr_eq hEq e m).symm.trans hB1
                      exact HaltsTo.step (Step.iteTrue hA)
                        (HaltsTo.step (Step.iteTrue hB2)
                          (ih n' (Nat.lt_succ_self n') _ ⟨e, m, T2, C2⟩ o hrun' hT hk rfl rfl))
                  | iteFalse hc =>
                      have hc' := (evalCond_eq_of_evalExpr_eq hEc e m).symm.trans hc
                      rcases evalCond_andThen_false_inv hc' with hA | ⟨hA, hB1⟩
                      · exact HaltsTo.step (Step.iteFalse hA)
                          (ih n' (Nat.lt_succ_self n') _ ⟨e, m, E2, C2⟩ o hrun' hE' hk rfl rfl)
                      · have hB2 := (evalCond_eq_of_evalExpr_eq hEq e m).symm.trans hB1
                        exact HaltsTo.step (Step.iteTrue hA)
                          (HaltsTo.step (Step.iteFalse hB2)
                            (ih n' (Nat.lt_succ_self n') _ ⟨e, m, E2, C2⟩ o hrun' hE' hk rfl rfl))
              | splitRev hEc hEq hT hE' =>
                  rename_i c A B1 B2 T1 E1 T2 E2
                  cases h1 with
                  | iteTrue hA =>
                      have hIB := ih n' (Nat.lt_succ_self n') _ ⟨e, m, .ite B2 T2 E2, C2⟩ o hrun'
                        (StEq.cond (EvalEq.refl B2) hT hE') hk rfl rfl
                      cases hB2 : evalCond e m B2 with
                      | error g =>
                          have hB1 := (evalCond_eq_of_evalExpr_eq hEq e m).trans hB2
                          have hc : evalCond e m c = .error g :=
                            (evalCond_eq_of_evalExpr_eq hEc e m).trans
                              (evalCond_andThen_true_error (A := A) (B := B1) hA hB1)
                          exact (haltsTo_ite_congr (t := T2) (e := E2) (k := C2) (o := o)
                            (c := B2) (c' := c) (by simp [hB2, hc])).mp hIB
                      | ok b =>
                          cases b with
                          | true =>
                              have hB1 := (evalCond_eq_of_evalExpr_eq hEq e m).trans hB2
                              have hc : evalCond e m c = .ok true :=
                                (evalCond_eq_of_evalExpr_eq hEc e m).trans
                                  (evalCond_andThen_true (A := A) (B := B1) hA hB1)
                              exact (haltsTo_ite_congr (t := T2) (e := E2) (k := C2) (o := o)
                                (c := B2) (c' := c) (by simp [hB2, hc])).mp hIB
                          | false =>
                              have hB1 := (evalCond_eq_of_evalExpr_eq hEq e m).trans hB2
                              have hc : evalCond e m c = .ok false :=
                                (evalCond_eq_of_evalExpr_eq hEc e m).trans
                                  (evalCond_andThen_true (A := A) (B := B1) hA hB1)
                              exact (haltsTo_ite_congr (t := T2) (e := E2) (k := C2) (o := o)
                                (c := B2) (c' := c) (by simp [hB2, hc])).mp hIB
                  | iteFalse hA =>
                      have hc1 : evalCond e m c = .ok false :=
                        (evalCond_eq_of_evalExpr_eq hEc e m).trans
                          (evalCond_andThen_false (B := B1) hA)
                      exact HaltsTo.step (Step.iteFalse hc1)
                        (ih n' (Nat.lt_succ_self n') _ ⟨e, m, E2, C2⟩ o hrun' hE' hk rfl rfl)
          | ret v m0 =>
              have ho : o = .ret v m0 := by simpa [run, hs] using hrun.symm
              subst ho
              have h1 : Step ⟨e, m, st, C1⟩ (.ret v m0) := by
                rw [Step_iff_stepFun]; exact hs
              cases hst with
              | refl =>
                  obtain ⟨o2, h2, hoeq⟩ := step_OEq (t := ⟨e, m, _, C2⟩) (StEqBasic.refl _) hk rfl rfl h1
                  rcases hoeq with hf | ⟨r1, r2, ho1, _, _, _, _, _⟩
                  · exact HaltFrom.haltsTo h2 (hf _ HaltFrom.ret)
                  · cases ho1
              | seq hsa hsb =>
                  obtain ⟨o2, h2, hoeq⟩ := step_OEq (t := ⟨e, m, _, C2⟩) (StEqBasic.seq hsa hsb) hk rfl rfl h1
                  rcases hoeq with hf | ⟨r1, r2, ho1, _, _, _, _, _⟩
                  · exact HaltFrom.haltsTo h2 (hf _ HaltFrom.ret)
                  · cases ho1
              | assign hlv heq =>
                  obtain ⟨o2, h2, hoeq⟩ := step_OEq (t := ⟨e, m, _, C2⟩) (StEqBasic.assign hlv heq) hk rfl rfl h1
                  rcases hoeq with hf | ⟨r1, r2, ho1, _, _, _, _, _⟩
                  · exact HaltFrom.haltsTo h2 (hf _ HaltFrom.ret)
                  · cases ho1
              | cond hE hT hE' =>
                  obtain ⟨o2, h2, hoeq⟩ := step_OEq (t := ⟨e, m, _, C2⟩) (StEqBasic.cond hE hT hE') hk rfl rfl h1
                  rcases hoeq with hf | ⟨r1, r2, ho1, _, _, _, _, _⟩
                  · exact HaltFrom.haltsTo h2 (hf _ HaltFrom.ret)
                  · cases ho1
              | loop hE hB =>
                  obtain ⟨o2, h2, hoeq⟩ := step_OEq (t := ⟨e, m, _, C2⟩) (StEqBasic.loop hE hB) hk rfl rfl h1
                  rcases hoeq with hf | ⟨r1, r2, ho1, _, _, _, _, _⟩
                  · exact HaltFrom.haltsTo h2 (hf _ HaltFrom.ret)
                  · cases ho1
              | split _ _ _ _ => cases h1
              | splitRev _ _ _ _ => cases h1
          | fault f =>
              have ho : o = .fault f := by simpa [run, hs] using hrun.symm
              subst ho
              have h1 : Step ⟨e, m, st, C1⟩ (.fault f) := by
                rw [Step_iff_stepFun]; exact hs
              cases hst with
              | refl =>
                  obtain ⟨o2, h2, hoeq⟩ := step_OEq (t := ⟨e, m, _, C2⟩) (StEqBasic.refl _) hk rfl rfl h1
                  rcases hoeq with hf | ⟨r1, r2, ho1, _, _, _, _, _⟩
                  · exact HaltFrom.haltsTo h2 (hf _ HaltFrom.fault)
                  · cases ho1
              | seq hsa hsb =>
                  obtain ⟨o2, h2, hoeq⟩ := step_OEq (t := ⟨e, m, _, C2⟩) (StEqBasic.seq hsa hsb) hk rfl rfl h1
                  rcases hoeq with hf | ⟨r1, r2, ho1, _, _, _, _, _⟩
                  · exact HaltFrom.haltsTo h2 (hf _ HaltFrom.fault)
                  · cases ho1
              | assign hlv heq =>
                  obtain ⟨o2, h2, hoeq⟩ := step_OEq (t := ⟨e, m, _, C2⟩) (StEqBasic.assign hlv heq) hk rfl rfl h1
                  rcases hoeq with hf | ⟨r1, r2, ho1, _, _, _, _, _⟩
                  · exact HaltFrom.haltsTo h2 (hf _ HaltFrom.fault)
                  · cases ho1
              | cond hE hT hE' =>
                  obtain ⟨o2, h2, hoeq⟩ := step_OEq (t := ⟨e, m, _, C2⟩) (StEqBasic.cond hE hT hE') hk rfl rfl h1
                  rcases hoeq with hf | ⟨r1, r2, ho1, _, _, _, _, _⟩
                  · exact HaltFrom.haltsTo h2 (hf _ HaltFrom.fault)
                  · cases ho1
              | loop hE hB =>
                  obtain ⟨o2, h2, hoeq⟩ := step_OEq (t := ⟨e, m, _, C2⟩) (StEqBasic.loop hE hB) hk rfl rfl h1
                  rcases hoeq with hf | ⟨r1, r2, ho1, _, _, _, _, _⟩
                  · exact HaltFrom.haltsTo h2 (hf _ HaltFrom.fault)
                  · cases ho1
              | split hEc hEq hT hE' =>
                  rename_i c A B1 B2 T1 E1 T2 E2
                  cases h1 with
                  | iteFault hc =>
                      have hc' := (evalCond_eq_of_evalExpr_eq hEc e m).symm.trans hc
                      rcases evalCond_andThen_error_inv hc' with hA | ⟨hA, hB1⟩
                      · exact HaltsTo.fault (Step.iteFault hA)
                      · have hB2 := (evalCond_eq_of_evalExpr_eq hEq e m).symm.trans hB1
                        exact HaltsTo.step (Step.iteTrue hA)
                          (HaltsTo.fault (Step.iteFault hB2))
              | splitRev hEc hEq hT hE' =>
                  rename_i c A B1 B2 T1 E1 T2 E2
                  cases h1 with
                  | iteFault hA =>
                      have hc1 : evalCond e m c = .error _ :=
                        (evalCond_eq_of_evalExpr_eq hEc e m).trans
                          (evalCond_andThen_error (B := B1) hA)
                      exact HaltsTo.fault (Step.iteFault hc1)

theorem haltsTo_StEq {s t : State} (hst : StEq s.stmt t.stmt) (hk : CtxRel s.k t.k)
    (henv : s.env = t.env) (hmem : s.mem = t.mem) {o : Outcome} (h : HaltsTo s o) :
    HaltsTo t o := by
  obtain ⟨n, hrun⟩ := HaltsTo.exists_run h
  exact haltsTo_StEq_of_run n s t o hrun hst hk henv hmem

/-- A related pair halts alike in both directions. -/
theorem haltsTo_StEq_iff {s t : State} (hst : StEq s.stmt t.stmt) (hk : CtxRel s.k t.k)
    (henv : s.env = t.env) (hmem : s.mem = t.mem) {o : Outcome} :
    HaltsTo s o ↔ HaltsTo t o :=
  ⟨fun h => haltsTo_StEq hst hk henv hmem h,
   fun h => haltsTo_StEq (StEq.symm hst) (CtxRel.symm hk) henv.symm hmem.symm h⟩

/-! ## Normalizing the emitted body to the model's spelling -/

/-- Normalize a statement: right-nest `||`/`&&` conditions and factor each
`if (A && B)` into the model's `if (A) (if (B) ...) else ...`. -/
def normStmt : Stmt → Stmt
  | .seq a b => .seq (normStmt a) (normStmt b)
  | .assign lv e => .assign lv (normExpr e)
  | .ite c t e =>
      match normExpr c with
      | .andThen A B => .ite A (.ite B (normStmt t) (normStmt e)) (normStmt e)
      | c' => .ite c' (normStmt t) (normStmt e)
  | .while c b => .while (normExpr c) (normStmt b)
  | s => s

/-- Normalizing a statement leaves it in the statement relation. -/
theorem StEq_normStmt : ∀ s : Stmt, StEq s (normStmt s)
  | .seq a b => StEq.seq (StEq_normStmt a) (StEq_normStmt b)
  | .assign lv e => StEq.assign rfl (EvalEq_normExpr e)
  | .ite c t e => by
      show StEq (.ite c t e) (match normExpr c with
        | .andThen A B => .ite A (.ite B (normStmt t) (normStmt e)) (normStmt e)
        | c' => .ite c' (normStmt t) (normStmt e))
      cases hc : normExpr c with
      | andThen A B =>
          exact StEq.split (hc ▸ EvalEq_normExpr c) (EvalEq.refl _)
            (StEq_normStmt t) (StEq_normStmt e)
      | _ =>
          exact StEq.cond (hc ▸ EvalEq_normExpr c) (StEq_normStmt t) (StEq_normStmt e)
  | .while c b => StEq.loop (EvalEq_normExpr c) (StEq_normStmt b)
  | .skip => StEq.refl _
  | .block s => StEq.refl _
  | .ret e => StEq.refl _
  | .break => StEq.refl _
  | .continue => StEq.refl _
  | .call f args dest => StEq.refl _
  | .extern kd args dest => StEq.refl _

/-- The emitted while condition, read off the lowered body. -/
def emitCondOf (s : Stmt) : Expr :=
  match s with
  | .seq _ (.seq _ (.seq (.while c _) _)) => c
  | _ => .cmp .eq (.var "bad" .u64) (.const (.int 0) .u64)

/-- The emitted while body, read off the lowered body. -/
def emitBodyOf (s : Stmt) : Stmt :=
  match s with
  | .seq _ (.seq _ (.seq (.while _ b) _)) => b
  | _ => .skip


/-- The reified body is the two prefix assignments, the loop, and the folded
trailing `if`. -/
theorem sourceScanString_body_shape :
    sourceScanString.body =
      .seq (.assign (.local "i") (Sealean.Examples.addU64 (.var "start" .u64) (Sealean.Examples.litU64 1)))
        (.seq (.assign (.local "bad") (Sealean.Examples.litU64 0))
          (.seq (.while (emitCondOf sourceScanString.body) (emitBodyOf sourceScanString.body)) emitTail)) := rfl

/-- The model body is the same spine with the model's loop and final `if`. -/
theorem scanStringFunc_body_shape :
    Sealean.Examples.scanStringFunc.body =
      .seq (.assign (.local "i") (Sealean.Examples.addU64 (.var "start" .u64) (Sealean.Examples.litU64 1)))
        (.seq (.assign (.local "bad") (Sealean.Examples.litU64 0))
          (.seq (.while Sealean.Examples.scanCond Sealean.Examples.scanBody)
            Sealean.Examples.scanFinalIf)) := rfl

/-- The emitted while condition is the model's. -/
theorem emitCond_eq_scanCond : (emitCondOf sourceScanString.body) = Sealean.Examples.scanCond := rfl

/-- The emitted loop body is related to the model body. -/
theorem StEq_emitBody : StEq (emitBodyOf sourceScanString.body) Sealean.Examples.scanBody := by
  repeat' first
    | exact EvalEq.refl _
    | exact EvalEq_normExpr _
    | apply StEq.refl
    | apply StEq.seq
    | apply StEq.split
    | apply StEq.cond
    | apply StEq.loop
    | fail "stEqWalk stuck"

/-- The emitted loop is related to the model loop. -/
theorem StEq_emitWhile :
    StEq (.while (emitCondOf sourceScanString.body) (emitBodyOf sourceScanString.body))
      (.while Sealean.Examples.scanCond Sealean.Examples.scanBody) := by
  have hc : EvalEq (emitCondOf sourceScanString.body) Sealean.Examples.scanCond := by
    rw [emitCond_eq_scanCond]
    exact EvalEq.refl _
  exact StEq.loop hc StEq_emitBody

/-! ## The behavioural link to the model -/

/-- A local assignment followed by a statement steps to that statement, or
faults on its right-hand side. -/
theorem haltsTo_assignLocal_seq (env : Env) (m : Mem) (x : VarName) (e : Expr)
    (R : Stmt) (k : Cont) (o : Outcome) :
    HaltsTo ⟨env, m, .assign (.local x) e, .seq R k⟩ o ↔
      (match evalExpr env m e with
       | .ok v => HaltsTo ⟨env.update x v, m, R, k⟩ o
       | .error f => o = .fault f) := by
  cases h : evalExpr env m e with
  | ok v => exact haltsTo_step (Step.assignLocal h (Resume.seq (env.update x v) m R k))
  | error f => exact haltsTo_fault_iff (Step.assignLocalFault h)

/-- The reified body halts exactly where the proved model body halts. -/
theorem sourceScanString_body_eq (env : Env) (m : Mem) (k : Cont) (o : Outcome) :
    HaltsTo ⟨env, m, sourceScanString.body, k⟩ o ↔
      HaltsTo ⟨env, m, Sealean.Examples.scanStringFunc.body, k⟩ o := by
  rw [sourceScanString_body_shape, scanStringFunc_body_shape]
  simp only [haltsTo_seq_iff]
  simp only [haltsTo_assignLocal_seq]
  cases h1 : evalExpr env m (Sealean.Examples.addU64 (.var "start" .u64) (Sealean.Examples.litU64 1)) with
  | error f => simp [h1]
  | ok v =>
      simp only [haltsTo_seq_iff]
      simp only [haltsTo_assignLocal_seq]
      simp only [Sealean.Examples.litU64, evalExpr]
      simp only [haltsTo_seq_iff]
      refine (haltsTo_StEq_iff
        (s := ⟨(env.update "i" v).update "bad" (.int 0), m,
          .while (emitCondOf sourceScanString.body) (emitBodyOf sourceScanString.body), .seq emitTail k⟩)
        (t := ⟨(env.update "i" v).update "bad" (.int 0), m,
          .while Sealean.Examples.scanCond Sealean.Examples.scanBody, .seq emitTail k⟩)
        StEq_emitWhile (CtxRel.base _) rfl rfl).trans ?_
      exact haltsTo_while_emit_iff Sealean.Examples.scanCond Sealean.Examples.scanBody k _ m o

/-- The item's source-body theorem. -/
theorem sourceScanString_totalCorrect (bs : List UInt8) :
    SatisfiesTotal sourceScanString (Sealean.Examples.scanContract bs) := by
  intro args m hpre
  obtain ⟨v, m', hH, hpost⟩ :=
    Sealean.Examples.scanString_totalCorrect bs args m hpre
  refine ⟨v, m', ?_, hpost⟩
  have hH' : HaltsTo ⟨bindArgs Sealean.Examples.scanStringFunc.params args, m,
      Sealean.Examples.scanStringFunc.body, .stop⟩ (.ret v m') := by
    simpa [initState] using hH
  have hH'' : HaltsTo ⟨bindArgs sourceScanString.params args, m,
      sourceScanString.body, .stop⟩ (.ret v m') := by
    refine (sourceScanString_body_eq _ _ _ _).mpr ?_
    simpa [sourceScanString_params] using hH'
  simpa [initState] using hH''

/-! ## Non-triviality -/

/-- An expression contains a left-nested `.orElse`. -/
def exprHasLeftOr : Expr → Bool
  | .orElse (.orElse _ _) _ => true
  | .orElse a b => exprHasLeftOr a || exprHasLeftOr b
  | .andThen a b => exprHasLeftOr a || exprHasLeftOr b
  | .cmp _ a b => exprHasLeftOr a || exprHasLeftOr b
  | .arith _ a b _ => exprHasLeftOr a || exprHasLeftOr b
  | .deref p _ => exprHasLeftOr p
  | .unop _ e _ => exprHasLeftOr e
  | .addrOf _ => false
  | .const _ _ => false
  | .var _ _ => false
  | .cast e _ => exprHasLeftOr e
  | .sizeof _ => false
  | .alignof _ => false

/-- A body contains a left-nested `.orElse`. -/
def hasLeftNestedOr : Stmt → Bool
  | .seq a b => hasLeftNestedOr a || hasLeftNestedOr b
  | .assign _ e => exprHasLeftOr e
  | .ite c t e => exprHasLeftOr c || hasLeftNestedOr t || hasLeftNestedOr e
  | .while c b => exprHasLeftOr c || hasLeftNestedOr b
  | .block s => hasLeftNestedOr s
  | _ => false

/-- A body returns immediately after a final `if` rather than in its else. -/
def hasReturnAfterIte : Stmt → Bool
  | .seq (.ite _ (.ret _) _) (.ret _) => true
  | .seq a b => hasReturnAfterIte a || hasReturnAfterIte b
  | .ite _ t e => hasReturnAfterIte t || hasReturnAfterIte e
  | .while _ b => hasReturnAfterIte b
  | .block s => hasReturnAfterIte s
  | _ => false

theorem sourceScanString_census :
    hasLeftNestedOr sourceScanString.body = true ∧
      hasLeftNestedOr Sealean.Examples.scanStringFunc.body = false ∧
        hasReturnAfterIte sourceScanString.body = true := by
  decide

/-! ## Case witnesses -/

theorem sourceScanString_accept_witness :
    HaltsTo (initState sourceScanString [.ptr 1 0, .int 0, .int 7]
      (Sealean.Examples.memOf Sealean.Examples.acceptBytes 8))
      (.ret (.int 7) (Sealean.Examples.memOf Sealean.Examples.acceptBytes 8)) := by
  have h := Sealean.Examples.scan_accept_witness
  have hp : bindArgs sourceScanString.params [.ptr 1 0, .int 0, .int 7] =
      bindArgs Sealean.Examples.scanStringFunc.params [.ptr 1 0, .int 0, .int 7] := by
    rw [sourceScanString_params]
  have h' : HaltsTo ⟨bindArgs Sealean.Examples.scanStringFunc.params [.ptr 1 0, .int 0, .int 7],
      Sealean.Examples.memOf Sealean.Examples.acceptBytes 8,
      Sealean.Examples.scanStringFunc.body, .stop⟩
      (.ret (.int 7) (Sealean.Examples.memOf Sealean.Examples.acceptBytes 8)) := by
    simpa [initState] using h
  have h'' : HaltsTo ⟨bindArgs sourceScanString.params [.ptr 1 0, .int 0, .int 7],
      Sealean.Examples.memOf Sealean.Examples.acceptBytes 8,
      sourceScanString.body, .stop⟩
      (.ret (.int 7) (Sealean.Examples.memOf Sealean.Examples.acceptBytes 8)) := by
    refine (sourceScanString_body_eq _ _ _ _).mpr ?_
    simpa [hp] using h'
  simpa [initState] using h''

theorem sourceScanString_escape_refuse_witness :
    HaltsTo (initState sourceScanString [.ptr 1 0, .int 0, .int 4]
      (Sealean.Examples.memOf Sealean.Examples.escapeBadBytes 8))
      (.ret (.int 0) (Sealean.Examples.memOf Sealean.Examples.escapeBadBytes 8)) := by
  have h := Sealean.Examples.scan_escape_refuse_witness
  have hp : bindArgs sourceScanString.params [.ptr 1 0, .int 0, .int 4] =
      bindArgs Sealean.Examples.scanStringFunc.params [.ptr 1 0, .int 0, .int 4] := by
    rw [sourceScanString_params]
  have h' : HaltsTo ⟨bindArgs Sealean.Examples.scanStringFunc.params [.ptr 1 0, .int 0, .int 4],
      Sealean.Examples.memOf Sealean.Examples.escapeBadBytes 8,
      Sealean.Examples.scanStringFunc.body, .stop⟩
      (.ret (.int 0) (Sealean.Examples.memOf Sealean.Examples.escapeBadBytes 8)) := by
    simpa [initState] using h
  have h'' : HaltsTo ⟨bindArgs sourceScanString.params [.ptr 1 0, .int 0, .int 4],
      Sealean.Examples.memOf Sealean.Examples.escapeBadBytes 8,
      sourceScanString.body, .stop⟩
      (.ret (.int 0) (Sealean.Examples.memOf Sealean.Examples.escapeBadBytes 8)) := by
    refine (sourceScanString_body_eq _ _ _ _).mpr ?_
    simpa [hp] using h'
  simpa [initState] using h''

theorem sourceScanString_unterminated_witness :
    HaltsTo (initState sourceScanString [.ptr 1 0, .int 0, .int 4]
      (Sealean.Examples.memOf Sealean.Examples.unterminatedBytes 8))
      (.ret (.int 0) (Sealean.Examples.memOf Sealean.Examples.unterminatedBytes 8)) := by
  have h := Sealean.Examples.scan_unterminated_witness
  have hp : bindArgs sourceScanString.params [.ptr 1 0, .int 0, .int 4] =
      bindArgs Sealean.Examples.scanStringFunc.params [.ptr 1 0, .int 0, .int 4] := by
    rw [sourceScanString_params]
  have h' : HaltsTo ⟨bindArgs Sealean.Examples.scanStringFunc.params [.ptr 1 0, .int 0, .int 4],
      Sealean.Examples.memOf Sealean.Examples.unterminatedBytes 8,
      Sealean.Examples.scanStringFunc.body, .stop⟩
      (.ret (.int 0) (Sealean.Examples.memOf Sealean.Examples.unterminatedBytes 8)) := by
    simpa [initState] using h
  have h'' : HaltsTo ⟨bindArgs sourceScanString.params [.ptr 1 0, .int 0, .int 4],
      Sealean.Examples.memOf Sealean.Examples.unterminatedBytes 8,
      sourceScanString.body, .stop⟩
      (.ret (.int 0) (Sealean.Examples.memOf Sealean.Examples.unterminatedBytes 8)) := by
    refine (sourceScanString_body_eq _ _ _ _).mpr ?_
    simpa [hp] using h'
  simpa [initState] using h''


/-! ## Axiom report -/

#print axioms eval_orElse_assoc
#print axioms eval_orRightChain_orElse
#print axioms eval_orLeftChain_eq_orRightChain
#print axioms haltsTo_step
#print axioms haltsTo_fault_iff
#print axioms haltsTo_skip_seq
#print axioms haltsTo_ret_seq
#print axioms haltsTo_ite_congr
#print axioms haltsTo_final_if_fold
#print axioms EvalEq_normExpr
#print axioms StEq.symm
#print axioms CtxRel.symm
#print axioms resume_transport
#print axioms resumeRet_transport
#print axioms resumeBreak_transport
#print axioms resumeContinue_transport
#print axioms step_OEq
#print axioms haltsTo_StEq
#print axioms haltsTo_StEq_iff
#print axioms haltsTo_assignLocal_seq
#print axioms StEq_emitBody
#print axioms StEq_emitWhile
#print axioms sourceScanString_census
#print axioms sourceScanString_body_eq
#print axioms sourceScanString_totalCorrect
#print axioms sourceScanString_accept_witness
#print axioms sourceScanString_escape_refuse_witness
#print axioms sourceScanString_unterminated_witness

end Sealean.C.String
