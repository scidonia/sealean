/-
The shipped `scan_string` body, reified from `c/json_parser.c`, and its
source-body contract: from actual arguments and memory the call terminates,
returns the string tail's end index or the refusal sentinel, and leaves the
heap unchanged.

The reified body is the front end's lowering of the shipped bytes, not the
model's spelling. It reaches the same outcome as the proved model
`Sealean.Examples.scanStringFunc`; the lemmas below transport the model's total
correctness through that fact.

`sourceScanString_body_eq` — the behavioural link to `scanStringFunc` — is open
(`sorry`), so `sourceScanString_totalCorrect` and the three witnesses are
conditional on it and print `sorryAx`. Closing it needs a `Steps`-level
`&&`-split congruence (one emitted step against the model's two) and the
per-iteration loop rule; `HaltsTo`-level equivalence alone does not preserve the
step correspondence the rule needs.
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

/-! ## The behavioural link to the model -/

/-- The reified body halts exactly where the proved model body halts. -/
theorem sourceScanString_body_eq (env : Env) (m : Mem) (k : Cont) (o : Outcome) :
    HaltsTo ⟨env, m, sourceScanString.body, k⟩ o ↔
      HaltsTo ⟨env, m, Sealean.Examples.scanStringFunc.body, k⟩ o := by
  -- open: the emitted body runs at its own loop continuation; needs the
  -- Steps-level split and the per-iteration rule described in the header.
  sorry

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
  -- open: transported through `sourceScanString_body_eq`, which is open.
  sorry

theorem sourceScanString_unterminated_witness :
    HaltsTo (initState sourceScanString [.ptr 1 0, .int 0, .int 4]
      (Sealean.Examples.memOf Sealean.Examples.unterminatedBytes 8))
      (.ret (.int 0) (Sealean.Examples.memOf Sealean.Examples.unterminatedBytes 8)) := by
  -- open: transported through `sourceScanString_body_eq`, which is open.
  sorry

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
#print axioms sourceScanString_census
#print axioms sourceScanString_body_eq
#print axioms sourceScanString_totalCorrect
#print axioms sourceScanString_accept_witness
#print axioms sourceScanString_escape_refuse_witness
#print axioms sourceScanString_unterminated_witness

end Sealean.C.String
