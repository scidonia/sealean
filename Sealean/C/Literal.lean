/-
The shipped `literal` body, reified from `c/json_parser.c`, and its
source-body contract: from actual arguments and memory the call terminates,
returns the keyword's end index or the refusal sentinel, and leaves the heap
unchanged.

The reified body is the front end's lowering of the shipped bytes; it spells
`literal`'s `else if` chain as nested conditionals, while the proved model
`Sealean.Examples.literalFunc` spells it as sequential tests. The lemmas below
transport the model's total correctness through that equivalence.
-/

import Lean
import Sealean.C.String
import Sealean.Examples.Literal

namespace Sealean.C.Literal

open Lean Elab Command
open Sealean Sealean.Contracts Sealean.Proofs
open Sealean.Examples

c_source_func (include_str "../../c/json_parser.c") (include_str "../../c/json_parser.h")
  "literal" sourceLiteral

/-- The reified term keeps the model's parameter list. -/
theorem sourceLiteral_params :
    sourceLiteral.params = Sealean.Examples.literalFunc.params := rfl

/-! ## The two statement spines

The lowering keeps the three tests as an `else if` chain inside a single
statement, while the model spells them as three sequential tests and folds the
triple into the continuation. The conditions themselves differ only in how the
head byte is addressed: the C source `p[i]` lowers to the index `i`, while the
model writes `p[i + 0]`. -/

/-- `p[i]` as a `uint8_t` load, as the front end lowers it. -/
private def emitExprAt0 : Expr :=
  .deref (.addrOf (.index (.var "p" (.ptr .u8)) (.var "i" .u64) .u8)) .u8

/-- The head-byte test `p[i] == d`, as the front end lowers it. -/
private def emitByte (d : Nat) : Expr :=
  .cmp .eq emitExprAt0 (.const (.int (d : Int)) .u8)

private def srcNullTail : Expr :=
  .andThen (literalWithin 4)
    (.andThen (literalByteIs 1 117) (.andThen (literalByteIs 2 108) (literalByteIs 3 108)))

private def srcTrueTail : Expr :=
  .andThen (literalWithin 4)
    (.andThen (literalByteIs 1 114) (.andThen (literalByteIs 2 117) (literalByteIs 3 101)))

private def srcFalseTail : Expr :=
  .andThen (literalWithin 5)
    (.andThen (literalByteIs 1 97)
      (.andThen (literalByteIs 2 108) (.andThen (literalByteIs 3 115) (literalByteIs 4 101))))

private def srcNull : Expr := .andThen literalInRange (.andThen (emitByte 110) srcNullTail)
private def srcTrue : Expr := .andThen literalInRange (.andThen (emitByte 116) srcTrueTail)
private def srcFalse : Expr := .andThen literalInRange (.andThen (emitByte 102) srcFalseTail)

private def assign0 : Stmt := .assign (.local "r") (.const (.int 0) .u64)
private def assign4 : Stmt :=
  .assign (.local "r") (.arith .add (.var "i" .u64) (.const (.int 4) .u64) .u64)
private def assign5 : Stmt :=
  .assign (.local "r") (.arith .add (.var "i" .u64) (.const (.int 5) .u64) .u64)
private def retR : Stmt := .ret (some (.var "r" .u64))

private def srcRest3 : Stmt := .ite srcFalse assign5 .skip
private def srcRest2 : Stmt := .ite srcTrue assign4 srcRest3
private def srcInner : Stmt := .ite srcNull assign4 srcRest2
private def srcRest : Stmt := .seq srcInner retR
private def srcBody : Stmt := .seq assign0 srcRest

private def modelI3 : Stmt := .ite (Sealean.Examples.literalFalseCond) assign5 .skip
private def modelI2 : Stmt := .ite (Sealean.Examples.literalTrueCond) assign4 .skip
private def modelI1 : Stmt := .ite (Sealean.Examples.literalNullCond) assign4 .skip
private def modelRest4 : Stmt := .seq modelI3 retR
private def modelRest3 : Stmt := .seq modelI2 modelRest4
private def modelRest : Stmt := .seq modelI1 modelRest3
private def modelBody : Stmt := .seq assign0 modelRest

/-- The emitted term is the expected spine. -/
private theorem sourceLiteral_shape : sourceLiteral.body = srcBody := rfl

/-- The model term is the expected spine. -/
private theorem model_shape : Sealean.Examples.literalFunc.body = modelBody := rfl

/-! ## Expression evaluation helpers -/

private theorem norm64_idem (x : Int) :
    Val.normalize 64 (Val.normalize 64 x) = Val.normalize 64 x := by
  simp only [Val.normalize]
  exact Int.emod_eq_of_lt (Int.emod_nonneg x (by decide))
    (Int.emod_lt_of_pos x (by decide))

/-- Adding zero at `.u64` yields the canonical `uint64_t` interpretation of the
operand; on any other operand value the addition faults. -/
private theorem evalExpr_arith_add_zero (env : Env) (m : Mem) :
    evalExpr env m (.arith .add (.var "i" .u64) (.const (.int 0) .u64) .u64) =
      (match evalExpr env m (.var "i" .u64) with
       | .error f => .error f
       | .ok (.int x) => .ok (.int (Val.normalize 64 x))
       | .ok _ => .error .undefinedValue) := by
  simp only [evalExpr]
  cases hi : env "i" with
  | none => simp only [hi]
  | some vi =>
      cases vi with
      | int x =>
          simp [hi, Val.arith, Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.ofSigned,
            Val.normalize, norm64_idem]
      | ptr b o => simp [hi, Val.arith]
      | undef => simp [hi, Val.arith]

private theorem evalAddr_index_zero (env : Env) (m : Mem) :
    evalAddr env m (.index (.var "p" (.ptr .u8))
        (.arith .add (.var "i" .u64) (.const (.int 0) .u64) .u64) .u8) =
      evalAddr env m (.index (.var "p" (.ptr .u8)) (.var "i" .u64) .u8) := by
  simp only [evalAddr]
  cases hp : evalExpr env m (.var "p" (.ptr .u8)) with
  | error f => simp only [hp]
  | ok av =>
      rw [evalExpr_arith_add_zero]
      cases hi : evalExpr env m (.var "i" .u64) with
      | error f => simp only [hi]
      | ok iv =>
          cases av with
          | undef => cases iv <;> simp [hi]
          | int z => cases iv <;> simp [hi]
          | ptr b o =>
              cases iv with
              | undef => simp [hi]
              | ptr b2 o2 => simp [hi]
              | int x =>
                  simp [hi, Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize,
                    Ty.sizeOf, Expr.ty, norm64_idem]

private theorem evalExpr_deref_congr {p p' : Expr} {t : Ty}
    (hp : ∀ env m, evalExpr env m p = evalExpr env m p') (env : Env) (m : Mem) :
    evalExpr env m (.deref p t) = evalExpr env m (.deref p' t) := by
  simp only [evalExpr]
  rw [hp env m]

private theorem evalExpr_addrOf_congr {lv lv' : LValue}
    (h : ∀ env m, evalAddr env m lv = evalAddr env m lv') (env : Env) (m : Mem) :
    evalExpr env m (.addrOf lv) = evalExpr env m (.addrOf lv') := by
  simp only [evalExpr]
  rw [h env m]

private theorem evalExpr_cmp_congr {op : Val.CmpOp} {a a' b b' : Expr}
    (hty : a.ty = a'.ty)
    (ha : ∀ env m, evalExpr env m a = evalExpr env m a')
    (hb : ∀ env m, evalExpr env m b = evalExpr env m b') (env : Env) (m : Mem) :
    evalExpr env m (.cmp op a b) = evalExpr env m (.cmp op a' b') := by
  simp only [evalExpr]
  rw [ha env m, hb env m, hty]

private theorem evalExpr_andThen_congr {a a' b b' : Expr}
    (ha : ∀ env m, evalExpr env m a = evalExpr env m a')
    (hb : ∀ env m, evalExpr env m b = evalExpr env m b') (env : Env) (m : Mem) :
    evalExpr env m (.andThen a b) = evalExpr env m (.andThen a' b') := by
  simp only [evalExpr]
  rw [ha env m, hb env m]

/-- The lowering's `p[i]` load and the model's `p[i + 0]` load evaluate the
same. -/
private theorem evalExpr_addrOf_index_zero (env : Env) (m : Mem) :
    evalExpr env m (.addrOf (.index (.var "p" (.ptr .u8)) (.var "i" .u64) .u8)) =
      evalExpr env m (.addrOf (.index (.var "p" (.ptr .u8))
        (.arith .add (.var "i" .u64) (.const (.int 0) .u64) .u64) .u8)) := by
  exact evalExpr_addrOf_congr (fun env m => (evalAddr_index_zero env m).symm) env m

private theorem evalExpr_emitExprAt0_eq (env : Env) (m : Mem) :
    evalExpr env m emitExprAt0 = evalExpr env m (literalExprAt 0) := by
  simp only [emitExprAt0, literalExprAt]
  exact evalExpr_deref_congr (fun env m => evalExpr_addrOf_index_zero env m) env m

/-- The head-byte tests evaluate the same as the model's `p[i + 0]` tests. -/
private theorem evalExpr_emitByte (env : Env) (m : Mem) (d : Nat) :
    evalExpr env m (emitByte d) = evalExpr env m (literalByteIs 0 d) := by
  exact evalExpr_cmp_congr (op := Val.CmpOp.eq) (a := emitExprAt0)
    (a' := literalExprAt 0) (b := (.const (.int (d : Int)) .u8))
    (b' := (.const (.int (d : Int)) .u8)) rfl
    (fun env m => evalExpr_emitExprAt0_eq env m) (fun _ _ => rfl) env m

/-! ## Evaluation of conjunctions -/

private theorem evalCond_andThen_true {env : Env} {m : Mem} {a b : Expr}
    (h : evalCond env m (.andThen a b) = .ok true) :
    evalCond env m a = .ok true ∧ evalCond env m b = .ok true := by
  simp only [evalCond, evalExpr] at h ⊢
  cases ha : evalExpr env m a with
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
              cases hb : evalExpr env m b with
              | error f => simp only [hb] at h; cases h
              | ok vb =>
                  simp only [hb] at h ⊢
                  cases ht2 : Val.truthy vb with
                  | error f => simp only [ht2] at h; cases h
                  | ok bb =>
                      cases bb with
                      | false => simp only [ht2] at h; cases h
                      | true => simp [ht, ht2]

private theorem evalCond_andThen_of_false {env : Env} {m : Mem} {a b : Expr}
    (ha : evalCond env m a = .ok false) :
    evalCond env m (.andThen a b) = .ok false := by
  simp only [evalCond, evalExpr] at ha ⊢
  cases hx : evalExpr env m a with
  | error f => simp only [hx] at ha; cases ha
  | ok va =>
      simp only [hx] at ha ⊢
      rw [ha]
      simp [Val.truthy]

private theorem evalCond_andThen_false {env : Env} {m : Mem} {a b : Expr}
    (ha : evalCond env m a = .ok true) (hb : evalCond env m b = .ok false) :
    evalCond env m (.andThen a b) = .ok false := by
  simp only [evalCond, evalExpr] at ha hb ⊢
  cases hx : evalExpr env m a with
  | error f => simp only [hx] at ha; cases ha
  | ok va =>
      simp only [hx] at ha ⊢
      cases hy : evalExpr env m b with
      | error f => simp only [hy] at hb; cases hb
      | ok vb =>
          simp only [hy] at hb ⊢
          rw [ha, hb]
          simp [Val.truthy]

/-! ## The head byte decides the other tests -/

/-- A true head-byte test fixes the loaded byte. -/
private theorem evalCond_emitByte_true {env : Env} {m : Mem} {d : Nat}
    (h : evalCond env m (emitByte d) = .ok true) :
    evalExpr env m emitExprAt0 = .ok (.int (d : Int)) := by
  simp only [emitByte, evalCond, evalExpr] at h
  cases hx : evalExpr env m emitExprAt0 with
  | error f => simp only [hx] at h; cases h
  | ok v =>
      cases v with
      | int x =>
          have hxd : decide (x = (d : Int)) = true := by
            simpa [hx, Val.compare, Val.truthy, Expr.ty] using h
          have hxd' : x = (d : Int) := of_decide_eq_true hxd
          rw [hxd']
      | ptr b o => simp only [hx, Val.compare] at h; cases h
      | undef => simp only [hx, Val.compare] at h; cases h

/-- Two distinct byte constants cannot both match the same loaded cell. -/
private theorem emitByte_disjoint {env : Env} {m : Mem} {d1 d2 : Nat}
    (hne : d1 ≠ d2) (h : evalCond env m (emitByte d1) = .ok true) :
    evalCond env m (literalByteIs 0 d2) = .ok false := by
  have hv : evalExpr env m emitExprAt0 = .ok (.int (d1 : Int)) :=
    evalCond_emitByte_true h
  have hv2 : evalExpr env m (literalExprAt 0) = .ok (.int (d1 : Int)) := by
    rw [← evalExpr_emitExprAt0_eq]
    exact hv
  have hneInt : (d1 : Int) ≠ (d2 : Int) := fun hh => hne (Int.ofNat_inj.mp hh)
  simp only [literalByteIs, evalCond, evalExpr, hv2]
  simp [Val.compare, Val.truthy, hneInt]

/-- The head-byte tests do not read `r`. -/
private theorem evalCond_literalByteIs_update (env : Env) (m : Mem) (v : Val) (d : Nat) :
    evalCond (env.update "r" v) m (literalByteIs 0 d) =
      evalCond env m (literalByteIs 0 d) := by
  have hp : ("p" : String) ≠ "r" := by decide
  have hi : ("i" : String) ≠ "r" := by decide
  simp [literalByteIs, literalExprAt, evalCond, evalExpr, evalAddr, Env.update, hp, hi]

/-- The range test does not read `r`. -/
private theorem evalCond_inRange_update (env : Env) (m : Mem) (v : Val) :
    evalCond (env.update "r" v) m literalInRange = evalCond env m literalInRange := by
  have hi : ("i" : String) ≠ "r" := by decide
  have hn : ("n" : String) ≠ "r" := by decide
  simp [literalInRange, evalCond, evalExpr, Env.update, hi, hn]

/-! ## Mutual exclusion of the three keywords

If the emitted chain selects `null`, the model's `true` and `false` tests (run
after the assignment to `r`) both fail, because the head byte cannot be two of
`110`, `116`, `102` at once. The model's `null` and `true` arms both assign
`i + 4`, so their co-truth is harmless. -/

private theorem srcNull_true_trueFalse {E : Env} {m : Mem} {v : Val}
    (h : evalCond E m srcNull = .ok true) :
    evalCond (E.update "r" v) m Sealean.Examples.literalTrueCond = .ok false := by
  have h' : evalCond E m (.andThen literalInRange (.andThen (emitByte 110) srcNullTail))
      = .ok true := by simpa only [srcNull] using h
  have hIn : evalCond E m literalInRange = .ok true := (evalCond_andThen_true h').1
  have hHead : evalCond E m (emitByte 110) = .ok true :=
    (evalCond_andThen_true (evalCond_andThen_true h').2).1
  have hDis : evalCond E m (literalByteIs 0 116) = .ok false :=
    emitByte_disjoint (by decide) hHead
  have hIn' : evalCond (E.update "r" v) m literalInRange = .ok true := by
    rw [evalCond_inRange_update]; exact hIn
  have hDis' : evalCond (E.update "r" v) m (literalByteIs 0 116) = .ok false := by
    rw [evalCond_literalByteIs_update]; exact hDis
  have hInner : evalCond (E.update "r" v) m (.andThen (literalByteIs 0 116) srcTrueTail)
      = .ok false := evalCond_andThen_of_false hDis'
  have hFull : evalCond (E.update "r" v) m
      (.andThen literalInRange (.andThen (literalByteIs 0 116) srcTrueTail)) = .ok false :=
    evalCond_andThen_false hIn' hInner
  simpa only [Sealean.Examples.literalTrueCond, srcTrueTail] using hFull

private theorem srcNull_true_falseFalse {E : Env} {m : Mem} {v : Val}
    (h : evalCond E m srcNull = .ok true) :
    evalCond (E.update "r" v) m Sealean.Examples.literalFalseCond = .ok false := by
  have h' : evalCond E m (.andThen literalInRange (.andThen (emitByte 110) srcNullTail))
      = .ok true := by simpa only [srcNull] using h
  have hIn : evalCond E m literalInRange = .ok true := (evalCond_andThen_true h').1
  have hHead : evalCond E m (emitByte 110) = .ok true :=
    (evalCond_andThen_true (evalCond_andThen_true h').2).1
  have hDis : evalCond E m (literalByteIs 0 102) = .ok false :=
    emitByte_disjoint (by decide) hHead
  have hIn' : evalCond (E.update "r" v) m literalInRange = .ok true := by
    rw [evalCond_inRange_update]; exact hIn
  have hDis' : evalCond (E.update "r" v) m (literalByteIs 0 102) = .ok false := by
    rw [evalCond_literalByteIs_update]; exact hDis
  have hInner : evalCond (E.update "r" v) m (.andThen (literalByteIs 0 102) srcFalseTail)
      = .ok false := evalCond_andThen_of_false hDis'
  have hFull : evalCond (E.update "r" v) m
      (.andThen literalInRange (.andThen (literalByteIs 0 102) srcFalseTail)) = .ok false :=
    evalCond_andThen_false hIn' hInner
  simpa only [Sealean.Examples.literalFalseCond, srcFalseTail] using hFull

private theorem srcTrue_true_falseFalse {E : Env} {m : Mem} {v : Val}
    (h : evalCond E m srcTrue = .ok true) :
    evalCond (E.update "r" v) m Sealean.Examples.literalFalseCond = .ok false := by
  have h' : evalCond E m (.andThen literalInRange (.andThen (emitByte 116) srcTrueTail))
      = .ok true := by simpa only [srcTrue] using h
  have hIn : evalCond E m literalInRange = .ok true := (evalCond_andThen_true h').1
  have hHead : evalCond E m (emitByte 116) = .ok true :=
    (evalCond_andThen_true (evalCond_andThen_true h').2).1
  have hDis : evalCond E m (literalByteIs 0 102) = .ok false :=
    emitByte_disjoint (by decide) hHead
  have hIn' : evalCond (E.update "r" v) m literalInRange = .ok true := by
    rw [evalCond_inRange_update]; exact hIn
  have hDis' : evalCond (E.update "r" v) m (literalByteIs 0 102) = .ok false := by
    rw [evalCond_literalByteIs_update]; exact hDis
  have hInner : evalCond (E.update "r" v) m (.andThen (literalByteIs 0 102) srcFalseTail)
      = .ok false := evalCond_andThen_of_false hDis'
  have hFull : evalCond (E.update "r" v) m
      (.andThen literalInRange (.andThen (literalByteIs 0 102) srcFalseTail)) = .ok false :=
    evalCond_andThen_false hIn' hInner
  simpa only [Sealean.Examples.literalFalseCond, srcFalseTail] using hFull

/-! ## The reified conditions equal the model's -/

private theorem evalExpr_srcNull (env : Env) (m : Mem) :
    evalExpr env m srcNull = evalExpr env m Sealean.Examples.literalNullCond := by
  simp only [srcNull, Sealean.Examples.literalNullCond]
  exact evalExpr_andThen_congr (fun _ _ => rfl)
    (fun env m => evalExpr_andThen_congr (fun env m => evalExpr_emitByte env m 110)
      (fun _ _ => rfl) env m) env m

private theorem evalExpr_srcTrue (env : Env) (m : Mem) :
    evalExpr env m srcTrue = evalExpr env m Sealean.Examples.literalTrueCond := by
  simp only [srcTrue, Sealean.Examples.literalTrueCond]
  exact evalExpr_andThen_congr (fun _ _ => rfl)
    (fun env m => evalExpr_andThen_congr (fun env m => evalExpr_emitByte env m 116)
      (fun _ _ => rfl) env m) env m

private theorem evalExpr_srcFalse (env : Env) (m : Mem) :
    evalExpr env m srcFalse = evalExpr env m Sealean.Examples.literalFalseCond := by
  simp only [srcFalse, Sealean.Examples.literalFalseCond]
  exact evalExpr_andThen_congr (fun _ _ => rfl)
    (fun env m => evalExpr_andThen_congr (fun env m => evalExpr_emitByte env m 102)
      (fun _ _ => rfl) env m) env m

private theorem evalCond_srcNull (env : Env) (m : Mem) :
    evalCond env m srcNull = evalCond env m Sealean.Examples.literalNullCond := by
  simp only [evalCond]
  rw [evalExpr_srcNull]

private theorem evalCond_srcTrue (env : Env) (m : Mem) :
    evalCond env m srcTrue = evalCond env m Sealean.Examples.literalTrueCond := by
  simp only [evalCond]
  rw [evalExpr_srcTrue]

private theorem evalCond_srcFalse (env : Env) (m : Mem) :
    evalCond env m srcFalse = evalCond env m Sealean.Examples.literalFalseCond := by
  simp only [evalCond]
  rw [evalExpr_srcFalse]

/-! ## Deterministic stepping helpers -/

private theorem haltsTo_step {s s' : State} {o : Outcome}
    (h : Step s (.step s')) : HaltsTo s o ↔ HaltsTo s' o := by
  constructor
  · intro hs
    cases hs with
    | ret hstep => cases Step_deterministic hstep h
    | fault hstep => cases Step_deterministic hstep h
    | step hstep ht =>
        injection Step_deterministic hstep h with heq
        rw [heq] at ht
        exact ht
  · intro hs; exact HaltsTo.step h hs

private theorem haltsTo_steps {s t : State} (h : Steps s t) :
    ∀ o, HaltsTo s o ↔ HaltsTo t o := by
  induction h with
  | refl s => intro o; exact Iff.rfl
  | step hstep _ ih => intro o; exact (haltsTo_step hstep).trans (ih o)

/-- Two states with a common halting run have the same halting outcomes. -/
private theorem haltsTo_unique {s t : State} {out o : Outcome}
    (hs : HaltsTo s out) (ht : HaltsTo t out) :
    HaltsTo s o ↔ HaltsTo t o := by
  constructor
  · intro h
    rw [HaltsTo_deterministic h hs]
    exact ht
  · intro h
    rw [HaltsTo_deterministic h ht]
    exact hs

private theorem steps_trans {s t u : State} (h : Steps s t) (h' : Steps t u) : Steps s u := by
  induction h with
  | refl => exact h'
  | step hs _ ih => exact Steps.step hs (ih h')

/-! ## The two spines halt alike -/

private theorem rest_eq (env : Env) (m : Mem) (k : Cont) (o : Outcome) :
    HaltsTo ⟨env, m, srcRest, k⟩ o ↔ HaltsTo ⟨env, m, modelRest, k⟩ o := by
  have hsL : Step ⟨env, m, srcRest, k⟩ (.step ⟨env, m, srcInner, .seq retR k⟩) := Step.seq
  have hsR : Step ⟨env, m, modelRest, k⟩ (.step ⟨env, m, modelI1, .seq modelRest3 k⟩) :=
    Step.seq
  rw [haltsTo_step hsL, haltsTo_step hsR]
  cases e1 : evalCond env m srcNull with
  | error f =>
      have e1' : evalCond env m Sealean.Examples.literalNullCond = .error f := by
        rw [← evalCond_srcNull env m]; exact e1
      exact haltsTo_unique (HaltsTo.fault (Step.iteFault e1))
        (HaltsTo.fault (Step.iteFault e1'))
  | ok b1 =>
      cases b1 with
      | true =>
          have e1' : evalCond env m Sealean.Examples.literalNullCond = .ok true := by
            rw [← evalCond_srcNull env m]; exact e1
          cases ea : evalExpr env m
              (.arith .add (.var "i" .u64) (.const (.int 4) .u64) .u64) with
          | error g =>
              exact haltsTo_unique
                (HaltsTo.step (Step.iteTrue e1)
                  (HaltsTo.fault (Step.assignLocalFault ea)))
                (HaltsTo.step (Step.iteTrue e1')
                  (HaltsTo.fault (Step.assignLocalFault ea)))
          | ok v4 =>
              have hd2 : evalCond (env.update "r" v4) m
                  Sealean.Examples.literalTrueCond = .ok false :=
                srcNull_true_trueFalse e1
              have hd3 : evalCond (env.update "r" v4) m
                  Sealean.Examples.literalFalseCond = .ok false :=
                srcNull_true_falseFalse e1
              have hsL2 : Steps ⟨env, m, srcInner, .seq retR k⟩
                  ⟨env.update "r" v4, m, retR, k⟩ := by
                refine Steps.step (Step.iteTrue e1) ?_
                refine Steps.step (Step.assignLocal ea (Resume.seq _ _ _ _)) ?_
                exact Steps.refl _
              have hsR2 : Steps ⟨env, m, modelI1, .seq modelRest3 k⟩
                  ⟨env.update "r" v4, m, retR, k⟩ := by
                refine Steps.step (Step.iteTrue e1') ?_
                refine Steps.step (Step.assignLocal ea (Resume.seq _ _ _ _)) ?_
                refine Steps.step (Step.seq) ?_
                refine Steps.step (Step.iteFalse hd2) ?_
                refine Steps.step (Step.skip (Resume.seq _ _ _ _)) ?_
                refine Steps.step (Step.seq) ?_
                refine Steps.step (Step.iteFalse hd3) ?_
                refine Steps.step (Step.skip (Resume.seq _ _ _ _)) ?_
                exact Steps.refl _
              exact (haltsTo_steps hsL2 o).trans (haltsTo_steps hsR2 o).symm
      | false =>
          have e1' : evalCond env m Sealean.Examples.literalNullCond = .ok false := by
            rw [← evalCond_srcNull env m]; exact e1
          cases e2 : evalCond env m srcTrue with
          | error g =>
              have e2' : evalCond env m Sealean.Examples.literalTrueCond = .error g := by
                rw [← evalCond_srcTrue env m]; exact e2
              exact haltsTo_unique
                (HaltsTo.step (Step.iteFalse e1)
                  (HaltsTo.fault (Step.iteFault e2)))
                (HaltsTo.step (Step.iteFalse e1')
                  (HaltsTo.step (Step.skip (Resume.seq _ _ _ _))
                    (HaltsTo.step (Step.seq)
                      (HaltsTo.fault (Step.iteFault e2')))))
          | ok b2 =>
              cases b2 with
              | true =>
                  have e2' : evalCond env m Sealean.Examples.literalTrueCond = .ok true := by
                    rw [← evalCond_srcTrue env m]; exact e2
                  cases ea : evalExpr env m
                      (.arith .add (.var "i" .u64) (.const (.int 4) .u64) .u64) with
                  | error g =>
                      exact haltsTo_unique
                        (HaltsTo.step (Step.iteFalse e1)
                          (HaltsTo.step (Step.iteTrue e2)
                            (HaltsTo.fault (Step.assignLocalFault ea))))
                        (HaltsTo.step (Step.iteFalse e1')
                          (HaltsTo.step (Step.skip (Resume.seq _ _ _ _))
                            (HaltsTo.step (Step.seq)
                              (HaltsTo.step (Step.iteTrue e2')
                                (HaltsTo.fault (Step.assignLocalFault ea))))))
                  | ok v4 =>
                      have hd3 : evalCond (env.update "r" v4) m
                          Sealean.Examples.literalFalseCond = .ok false :=
                        srcTrue_true_falseFalse e2
                      have hsL2 : Steps ⟨env, m, srcInner, .seq retR k⟩
                          ⟨env.update "r" v4, m, retR, k⟩ := by
                        refine Steps.step (Step.iteFalse e1) ?_
                        refine Steps.step (Step.iteTrue e2) ?_
                        refine Steps.step (Step.assignLocal ea (Resume.seq _ _ _ _)) ?_
                        exact Steps.refl _
                      have hsR2 : Steps ⟨env, m, modelI1, .seq modelRest3 k⟩
                          ⟨env.update "r" v4, m, retR, k⟩ := by
                        refine Steps.step (Step.iteFalse e1') ?_
                        refine Steps.step (Step.skip (Resume.seq _ _ _ _)) ?_
                        refine Steps.step (Step.seq) ?_
                        refine Steps.step (Step.iteTrue e2') ?_
                        refine Steps.step (Step.assignLocal ea (Resume.seq _ _ _ _)) ?_
                        refine Steps.step (Step.seq) ?_
                        refine Steps.step (Step.iteFalse hd3) ?_
                        refine Steps.step (Step.skip (Resume.seq _ _ _ _)) ?_
                        exact Steps.refl _
                      exact (haltsTo_steps hsL2 o).trans (haltsTo_steps hsR2 o).symm
              | false =>
                  have e2' : evalCond env m Sealean.Examples.literalTrueCond = .ok false := by
                    rw [← evalCond_srcTrue env m]; exact e2
                  cases e3 : evalCond env m srcFalse with
                  | error g =>
                      have e3' : evalCond env m Sealean.Examples.literalFalseCond = .error g := by
                        rw [← evalCond_srcFalse env m]; exact e3
                      exact haltsTo_unique
                        (HaltsTo.step (Step.iteFalse e1)
                          (HaltsTo.step (Step.iteFalse e2)
                            (HaltsTo.fault (Step.iteFault e3))))
                        (HaltsTo.step (Step.iteFalse e1')
                          (HaltsTo.step (Step.skip (Resume.seq _ _ _ _))
                            (HaltsTo.step (Step.seq)
                              (HaltsTo.step (Step.iteFalse e2')
                                (HaltsTo.step (Step.skip (Resume.seq _ _ _ _))
                                  (HaltsTo.step (Step.seq)
                                    (HaltsTo.fault (Step.iteFault e3'))))))))
                  | ok b3 =>
                      cases b3 with
                      | true =>
                          have e3' : evalCond env m
                              Sealean.Examples.literalFalseCond = .ok true := by
                            rw [← evalCond_srcFalse env m]; exact e3
                          cases ea : evalExpr env m
                              (.arith .add (.var "i" .u64) (.const (.int 5) .u64) .u64) with
                          | error g =>
                              exact haltsTo_unique
                                (HaltsTo.step (Step.iteFalse e1)
                                  (HaltsTo.step (Step.iteFalse e2)
                                    (HaltsTo.step (Step.iteTrue e3)
                                      (HaltsTo.fault (Step.assignLocalFault ea)))))
                                (HaltsTo.step (Step.iteFalse e1')
                                  (HaltsTo.step (Step.skip (Resume.seq _ _ _ _))
                                    (HaltsTo.step (Step.seq)
                                      (HaltsTo.step (Step.iteFalse e2')
                                        (HaltsTo.step (Step.skip (Resume.seq _ _ _ _))
                                          (HaltsTo.step (Step.seq)
                                            (HaltsTo.step (Step.iteTrue e3')
                                              (HaltsTo.fault
                                                (Step.assignLocalFault ea)))))))))
                          | ok v5 =>
                              have hsL2 : Steps ⟨env, m, srcInner, .seq retR k⟩
                                  ⟨env.update "r" v5, m, retR, k⟩ := by
                                refine Steps.step (Step.iteFalse e1) ?_
                                refine Steps.step (Step.iteFalse e2) ?_
                                refine Steps.step (Step.iteTrue e3) ?_
                                refine Steps.step
                                  (Step.assignLocal ea (Resume.seq _ _ _ _)) ?_
                                exact Steps.refl _
                              have hsR2 : Steps ⟨env, m, modelI1, .seq modelRest3 k⟩
                                  ⟨env.update "r" v5, m, retR, k⟩ := by
                                refine Steps.step (Step.iteFalse e1') ?_
                                refine Steps.step (Step.skip (Resume.seq _ _ _ _)) ?_
                                refine Steps.step (Step.seq) ?_
                                refine Steps.step (Step.iteFalse e2') ?_
                                refine Steps.step (Step.skip (Resume.seq _ _ _ _)) ?_
                                refine Steps.step (Step.seq) ?_
                                refine Steps.step (Step.iteTrue e3') ?_
                                refine Steps.step
                                  (Step.assignLocal ea (Resume.seq _ _ _ _)) ?_
                                exact Steps.refl _
                              exact (haltsTo_steps hsL2 o).trans (haltsTo_steps hsR2 o).symm
                      | false =>
                          have e3' : evalCond env m
                              Sealean.Examples.literalFalseCond = .ok false := by
                            rw [← evalCond_srcFalse env m]; exact e3
                          have hsL2 : Steps ⟨env, m, srcInner, .seq retR k⟩
                              ⟨env, m, retR, k⟩ := by
                            refine Steps.step (Step.iteFalse e1) ?_
                            refine Steps.step (Step.iteFalse e2) ?_
                            refine Steps.step (Step.iteFalse e3) ?_
                            refine Steps.step (Step.skip (Resume.seq _ _ _ _)) ?_
                            exact Steps.refl _
                          have hsR2 : Steps ⟨env, m, modelI1, .seq modelRest3 k⟩
                              ⟨env, m, retR, k⟩ := by
                            refine Steps.step (Step.iteFalse e1') ?_
                            refine Steps.step (Step.skip (Resume.seq _ _ _ _)) ?_
                            refine Steps.step (Step.seq) ?_
                            refine Steps.step (Step.iteFalse e2') ?_
                            refine Steps.step (Step.skip (Resume.seq _ _ _ _)) ?_
                            refine Steps.step (Step.seq) ?_
                            refine Steps.step (Step.iteFalse e3') ?_
                            refine Steps.step (Step.skip (Resume.seq _ _ _ _)) ?_
                            exact Steps.refl _
                          exact (haltsTo_steps hsL2 o).trans (haltsTo_steps hsR2 o).symm

/-! ## The behavioural link to the model -/

/-- The reified body halts exactly where the proved model body halts. -/
theorem sourceLiteral_body_eq (env : Env) (m : Mem) (k : Cont) (o : Outcome) :
    HaltsTo ⟨env, m, sourceLiteral.body, k⟩ o ↔
      HaltsTo ⟨env, m, Sealean.Examples.literalFunc.body, k⟩ o := by
  rw [sourceLiteral_shape, model_shape]
  have hseqL : Step ⟨env, m, srcBody, k⟩ (.step ⟨env, m, assign0, .seq srcRest k⟩) :=
    Step.seq
  have hseqR : Step ⟨env, m, modelBody, k⟩ (.step ⟨env, m, assign0, .seq modelRest k⟩) :=
    Step.seq
  rw [haltsTo_step hseqL, haltsTo_step hseqR]
  have hval : evalExpr env m (.const (.int 0) .u64) = .ok (.int 0) := rfl
  have haL : Step ⟨env, m, assign0, .seq srcRest k⟩
      (.step ⟨env.update "r" (.int 0), m, srcRest, k⟩) :=
    Step.assignLocal hval (Resume.seq _ _ _ _)
  have haR : Step ⟨env, m, assign0, .seq modelRest k⟩
      (.step ⟨env.update "r" (.int 0), m, modelRest, k⟩) :=
    Step.assignLocal hval (Resume.seq _ _ _ _)
  rw [haltsTo_step haL, haltsTo_step haR]
  exact rest_eq _ _ _ o

/-- The item's source-body theorem. -/
theorem sourceLiteral_totalCorrect :
    SatisfiesTotal sourceLiteral Sealean.Examples.literalContract := by
  intro args m hpre
  obtain ⟨v, m', hH, hpost⟩ :=
    Sealean.Examples.literal_totalCorrect args m hpre
  refine ⟨v, m', ?_, hpost⟩
  have hH' : HaltsTo ⟨bindArgs Sealean.Examples.literalFunc.params args, m,
      Sealean.Examples.literalFunc.body, .stop⟩ (.ret v m') := by
    simpa [initState] using hH
  have hH'' : HaltsTo ⟨bindArgs sourceLiteral.params args, m,
      sourceLiteral.body, .stop⟩ (.ret v m') := by
    refine (sourceLiteral_body_eq _ _ _ _).mpr ?_
    simpa [sourceLiteral_params] using hH'
  simpa [initState] using hH''

/-! ## Non-triviality -/

/-- A body carries a nested conditional in an else branch. -/
def hasNestedIteElse : Stmt → Bool
  | .ite _ _ (.ite _ _ _) => true
  | .seq a b => hasNestedIteElse a || hasNestedIteElse b
  | .ite _ t e => hasNestedIteElse t || hasNestedIteElse e
  | .while _ b => hasNestedIteElse b
  | .block s => hasNestedIteElse s
  | _ => false

theorem sourceLiteral_census :
    hasNestedIteElse sourceLiteral.body = true ∧
      hasNestedIteElse Sealean.Examples.literalFunc.body = false := by
  decide

/-! ## Case witnesses -/

theorem sourceLiteral_null_witness :
    HaltsTo (initState sourceLiteral [.ptr 1 0, .int 0, .int 4]
      (Sealean.Examples.literalBufMem Sealean.Examples.literalBytesNull))
      (.ret (.int 4) (Sealean.Examples.literalBufMem Sealean.Examples.literalBytesNull)) :=
  run_sound (n := 12) (by rfl)

theorem sourceLiteral_true_witness :
    HaltsTo (initState sourceLiteral [.ptr 1 0, .int 0, .int 4]
      (Sealean.Examples.literalBufMem Sealean.Examples.literalBytesTrue))
      (.ret (.int 4) (Sealean.Examples.literalBufMem Sealean.Examples.literalBytesTrue)) :=
  run_sound (n := 12) (by rfl)

theorem sourceLiteral_false_witness :
    HaltsTo (initState sourceLiteral [.ptr 1 0, .int 0, .int 5]
      (Sealean.Examples.literalBufMem Sealean.Examples.literalBytesFalse))
      (.ret (.int 5) (Sealean.Examples.literalBufMem Sealean.Examples.literalBytesFalse)) :=
  run_sound (n := 12) (by rfl)

theorem sourceLiteral_refuse_witness :
    HaltsTo (initState sourceLiteral [.ptr 1 0, .int 0, .int 4]
      (Sealean.Examples.literalBufMem [110, 117, 108, 120]))
      (.ret (.int 0) (Sealean.Examples.literalBufMem [110, 117, 108, 120])) :=
  run_sound (n := 12) (by rfl)

#print axioms sourceLiteral_body_eq
#print axioms sourceLiteral_totalCorrect
#print axioms sourceLiteral_census
#print axioms sourceLiteral_null_witness
#print axioms sourceLiteral_true_witness
#print axioms sourceLiteral_false_witness
#print axioms sourceLiteral_refuse_witness

end Sealean.C.Literal
