/-
A generic total-correctness rule for `while` over the computable semantics.

The finite-run relation `Steps` a loop pass needs is declared in
`Sealean.Proofs.Facts`; `HaltFrom` (defined in `Sealean/Proofs/Hoare.lean`) is
the outcome-level resumption relation the zero-iteration exit is stated against,
and `while_rule` turns an invariant, a
strictly decreasing natural-number variant, and three premises on the condition
into a `HaltsTo` at the loop head. One concrete loop is then discharged through
the rule, and its run extracted to a concrete outcome.
-/

import Sealean.Proofs.Facts
import Sealean.Proofs.Hoare
import Sealean.Semantics.Run

namespace Sealean.Proofs

open Sealean

/-- A run into a halting run extends it. -/
theorem Steps.sound {s s' : State} {o : Outcome} (h : Steps s s') (ht : HaltsTo s' o) :
    HaltsTo s o := by
  induction h with
  | refl => exact ht
  | step hstep _ ih => exact HaltsTo.step hstep (ih ht)

/-- The generic loop rule. -/
theorem while_rule {c : Expr} {body : Stmt} {k : Cont}
    (I : Env → Mem → Prop) (V : Env → Mem → Nat) (P : Outcome → Prop)
    {env₀ : Env} {m₀ : Mem}
    (hinit : I env₀ m₀)
    (hpass : ∀ env m, I env m → evalCond env m c = .ok true →
      (∃ env' m', I env' m' ∧ evalCond env' m' c = .ok true ∧ V env' m' < V env m ∧
        Steps ⟨env, m, body, .loop c body k⟩ ⟨env', m', body, .loop c body k⟩)
      ∨ (∃ o, P o ∧ HaltsTo ⟨env, m, body, .loop c body k⟩ o))
    (hexit : ∀ env m, I env m → evalCond env m c = .ok false →
      ∃ o, P o ∧ HaltFrom (finish env m k) o)
    (hfault : ∀ env m f, I env m → evalCond env m c = .error f → P (.fault f)) :
    ∃ o, P o ∧ HaltsTo ⟨env₀, m₀, .while c body, k⟩ o := by
  have hbody : ∀ env m, I env m → evalCond env m c = .ok true →
      ∃ o, P o ∧ HaltsTo ⟨env, m, body, .loop c body k⟩ o := by
    suffices H : ∀ n env m, V env m = n → I env m → evalCond env m c = .ok true →
        ∃ o, P o ∧ HaltsTo ⟨env, m, body, .loop c body k⟩ o by
      intro env m hI hc
      exact H (V env m) env m rfl hI hc
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
        intro env m hv hI hc
        rcases hpass env m hI hc with ⟨env', m', hI', hc', hlt, hsteps⟩ | ⟨o, hP, hH⟩
        · obtain ⟨o, hP, hH⟩ := ih (V env' m') (by omega) env' m' rfl hI' hc'
          exact ⟨o, hP, Steps.sound hsteps hH⟩
        · exact ⟨o, hP, hH⟩
  cases hc : evalCond env₀ m₀ c with
  | ok b =>
      cases b with
      | true =>
          exact ⟨_, (hbody env₀ m₀ hinit hc).choose_spec.1,
            HaltsTo.step (Step.whileEnter (Resume.loopTrue hc)) (hbody env₀ m₀ hinit hc).choose_spec.2⟩
      | false =>
          obtain ⟨o, hP, hF⟩ := hexit env₀ m₀ hinit hc
          exact ⟨o, hP, HaltFrom.haltsTo
            (Step.whileEnter (Resume.loopFalse hc (Resume_finish env₀ m₀ k))) hF⟩
  | error f =>
      exact ⟨.fault f, hfault env₀ m₀ f hinit hc,
        HaltsTo.fault (Step.whileEnter (Resume.loopFault hc))⟩

/-- The loop rule over the triple: the same three premise groups as
`while_rule` (it drops the initial-state hypothesis), with the conclusion closed
over the loop head, so a loop composes with the straight-line rules.
`while_rule` is its instance at one start state. -/
theorem while_triple {c : Expr} {body : Stmt} {k : Cont}
    (I : Env → Mem → Prop) (V : Env → Mem → Nat) (Q : Outcome → Prop)
    (hpass : ∀ env m, I env m → evalCond env m c = .ok true →
      (∃ env' m', I env' m' ∧ evalCond env' m' c = .ok true ∧ V env' m' < V env m ∧
        Steps ⟨env, m, body, .loop c body k⟩ ⟨env', m', body, .loop c body k⟩)
      ∨ (∃ o, Q o ∧ HaltsTo ⟨env, m, body, .loop c body k⟩ o))
    (hexit : ∀ env m, I env m → evalCond env m c = .ok false →
      ∃ o, Q o ∧ HaltFrom (finish env m k) o)
    (hfault : ∀ env m f, I env m → evalCond env m c = .error f → Q (.fault f)) :
    Triple I (.while c body) k Q :=
  fun env m hI => while_rule (env₀ := env) (m₀ := m) I V Q hI hpass hexit hfault

/-- The fixture condition `i < n`. -/
def loopCond : Expr := .cmp .lt (.var "i" .u64) (.var "n" .u64)

/-- The fixture body `i = i + 1`. -/
def loopBody : Stmt :=
  .assign (.local "i") (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64)

/-- The fixture continuation, return `i`. -/
def loopK : Cont := .seq (.ret (some (.var "i" .u64))) .stop

/-- The fixture locals. -/
def loopEnv (i n : Nat) : Env :=
  fun x => if x = "i" then some (.int (i : Int))
    else if x = "n" then some (.int (n : Int)) else none

/-- The body-start state at `(i, n)`. -/
def loopStart (i n : Nat) (m : Mem) : State :=
  ⟨loopEnv i n, m, loopBody, .loop loopCond loopBody loopK⟩

/-- The return state at `(i, n)`. -/
def loopRet (i n : Nat) (m : Mem) : State :=
  ⟨loopEnv i n, m, .ret (some (.var "i" .u64)), .stop⟩

/-- The fixture invariant. -/
def loopInv (n : Nat) (m₀ : Mem) : Env → Mem → Prop :=
  fun env m => ∃ i, i ≤ n ∧ n < 2 ^ 64 ∧ m = m₀ ∧ env = loopEnv i n

/-- The fixture variant: the passes still to run. -/
def loopVar (env : Env) (m : Mem) : Nat :=
  match env "n", env "i" with
  | some (.int n), some (.int i) => n.toNat - i.toNat
  | _, _ => 0

/-- The fixture post on the loop's outcome. -/
def loopPost (n : Nat) (m₀ : Mem) : Outcome → Prop :=
  fun o => o = .ret (.int (n : Int)) m₀

/-- `loopEnv` binds `i`. -/
theorem loopEnv_i (i n : Nat) : loopEnv i n "i" = some (.int (i : Int)) := by
  simp [loopEnv]

/-- `loopEnv` binds `n`. -/
theorem loopEnv_n (i n : Nat) : loopEnv i n "n" = some (.int (n : Int)) := by
  simp [loopEnv]

/-- Assigning the incremented counter is the next environment. -/
theorem loopEnv_update (i n : Nat) :
    (loopEnv i n).update "i" (.int (i + 1)) = loopEnv (i + 1) n := by
  funext x
  by_cases hx : x = "i"
  · subst hx
    simp [loopEnv, Env.update]
  · by_cases hx2 : x = "n"
    · subst hx2
      simp [loopEnv, Env.update, hx]
    · simp [loopEnv, Env.update, hx, hx2]

/-- The condition evaluates to true when `i < n`. -/
theorem loop_cond_true (i n : Nat) (m : Mem) (hi : i < 2 ^ 64) (hn : n < 2 ^ 64)
    (h : i < n) : evalCond (loopEnv i n) m loopCond = .ok true := by
  simp [evalCond, evalExpr, loopCond, loopEnv, Val.compare, Ty.interpret,
    Val.normalize, Val.truthy, Expr.ty, Ty.bitWidth, Ty.isSigned]
  change (i : Int) % ((2 : Int) ^ 64) < (n : Int) % ((2 : Int) ^ 64)
  rw [nat_mod_2_64 i hi, nat_mod_2_64 n hn]
  exact_mod_cast h

/-- The condition evaluates to false when `¬ i < n`. -/
theorem loop_cond_false (i n : Nat) (m : Mem) (hi : i < 2 ^ 64) (hn : n < 2 ^ 64)
    (h : ¬ i < n) : evalCond (loopEnv i n) m loopCond = .ok false := by
  simp [evalCond, evalExpr, loopCond, loopEnv, Val.compare, Ty.interpret,
    Val.normalize, Val.truthy, Expr.ty, Ty.bitWidth, Ty.isSigned]
  change (n : Int) % ((2 : Int) ^ 64) ≤ (i : Int) % ((2 : Int) ^ 64)
  rw [nat_mod_2_64 i hi, nat_mod_2_64 n hn]
  exact_mod_cast Nat.le_of_not_lt h

/-- The body's right-hand side evaluates to `i + 1`. -/
theorem loop_inc (i n : Nat) (m : Mem) (hi1 : i + 1 < 2 ^ 64) :
    evalExpr (loopEnv i n) m
      (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64) = .ok (.int (i + 1)) := by
  simp [evalExpr, loopEnv_i i n, Val.arith, Val.ofSigned, Ty.isSigned,
    Ty.bitWidth, Ty.interpret, Val.normalize]
  change (↑(i + 1) : Int) % ((2 : Int) ^ 64) = (↑(i + 1) : Int)
  rw [nat_mod_2_64 (i + 1) hi1]

/-- The variant at `(i, n)` is `n - i`. -/
theorem loopVar_env (i n : Nat) (m : Mem) : loopVar (loopEnv i n) m = n - i := by
  simp [loopVar, loopEnv]

/-- A pass that does not exhaust the counter steps back into the body. -/
theorem step_body_back (i n : Nat) (m : Mem) (hn : n < 2 ^ 64) (h : i + 1 < n) :
    stepFun (loopStart i n m) = .step (loopStart (i + 1) n m) := by
  have hi1 : i + 1 < 2 ^ 64 := by omega
  simp [loopStart, stepFun, loopBody, loop_inc i n m hi1, loopEnv_update,
    finish, loop_cond_true (i + 1) n m hi1 hn h]

/-- The exiting pass steps into the return. -/
theorem step_body_exit (i n : Nat) (m : Mem) (hn : n < 2 ^ 64) (h : i + 1 = n) :
    stepFun (loopStart i n m) = .step (loopRet (i + 1) n m) := by
  have hi1 : i + 1 < 2 ^ 64 := by omega
  have hnot : ¬ n < n := by omega
  simp [loopStart, loopRet, stepFun, loopBody, loop_inc i n m hi1, loopEnv_update,
    finish, loopK, h, loop_cond_false n n m hn hn hnot]

/-- The return state returns `i`. -/
theorem step_loop_ret (i n : Nat) (m : Mem) : stepFun (loopRet i n m) = .ret (.int (i : Int)) m := by
  simp [loopRet, stepFun, evalExpr, loopEnv_i]

/-- The invariant holds at the initial loop head. -/
theorem loopInv_init (n : Nat) (m : Mem) (h64 : n < 2 ^ 64) :
    loopInv n m (loopEnv 0 n) m := by
  exact ⟨0, Nat.zero_le n, h64, rfl, rfl⟩

/-- One pass satisfies the rule's pass hypothesis. -/
theorem loop_step (n : Nat) (m₀ : Mem) :
    ∀ (env : Env) (m : Mem), loopInv n m₀ env m → evalCond env m loopCond = .ok true →
      (∃ env' m', loopInv n m₀ env' m' ∧ evalCond env' m' loopCond = .ok true ∧
        loopVar env' m' < loopVar env m ∧
        Steps ⟨env, m, loopBody, .loop loopCond loopBody loopK⟩
          ⟨env', m', loopBody, .loop loopCond loopBody loopK⟩)
      ∨ (∃ o, loopPost n m₀ o ∧
        HaltsTo ⟨env, m, loopBody, .loop loopCond loopBody loopK⟩ o) := by
  intro env m hInv htrue
  rcases hInv with ⟨i, hi, hn, hm, envEq⟩
  subst hm
  subst envEq
  have hi64 : i < 2 ^ 64 := by omega
  have hin : i < n := by
    by_cases hlt : i < n
    · exact hlt
    · rw [loop_cond_false i n m hi64 hn hlt] at htrue
      simp at htrue
  by_cases hnext : i + 1 < n
  · left
    have hi1 : i + 1 ≤ n := by omega
    have hi164 : i + 1 < 2 ^ 64 := by omega
    refine ⟨loopEnv (i + 1) n, m, ⟨i + 1, hi1, hn, rfl, rfl⟩,
      loop_cond_true (i + 1) n m hi164 hn hnext, ?_, ?_⟩
    · rw [loopVar_env, loopVar_env]
      omega
    · refine Steps.step ?_ (.refl _)
      show Step (loopStart i n m) (.step (loopStart (i + 1) n m))
      simpa [step_body_back i n m hn hnext] using Step_stepFun (loopStart i n m)
  · right
    have heq : i + 1 = n := by omega
    refine ⟨.ret (.int (n : Int)) m, rfl, ?_⟩
    have hret : HaltsTo (loopRet (i + 1) n m) (.ret (.int (n : Int)) m) := by
      rw [heq]
      exact HaltsTo.ret (by
        simpa [step_loop_ret n n m] using Step_stepFun (loopRet n n m))
    have hsteps : Steps (loopStart i n m) (loopRet (i + 1) n m) := by
      refine Steps.step ?_ (.refl _)
      show Step (loopStart i n m) (.step (loopRet (i + 1) n m))
      simpa [step_body_exit i n m hn heq] using Step_stepFun (loopStart i n m)
    exact Steps.sound hsteps hret

/-- The zero-iteration exit satisfies the rule's exit hypothesis. -/
theorem loop_exit (n : Nat) (m₀ : Mem) :
    ∀ (env : Env) (m : Mem), loopInv n m₀ env m → evalCond env m loopCond = .ok false →
      ∃ o, loopPost n m₀ o ∧ HaltFrom (finish env m loopK) o := by
  intro env m hInv hfalse
  rcases hInv with ⟨i, hi, hn, hm, envEq⟩
  subst hm
  subst envEq
  have hi64 : i < 2 ^ 64 := by omega
  have hge : ¬ i < n := by
    intro hlt
    rw [loop_cond_true i n m hi64 hn hlt] at hfalse
    simp at hfalse
  have hin : i = n := by omega
  rw [hin]
  refine ⟨.ret (.int (n : Int)) m, rfl, ?_⟩
  have hfin : finish (loopEnv n n) m loopK = .step (loopRet n n m) := by
    simp [finish, loopK, loopRet]
  rw [hfin]
  exact HaltFrom.step (HaltsTo.ret (by
    simpa [step_loop_ret n n m] using Step_stepFun (loopRet n n m)))

/-- The condition never faults under the invariant. -/
theorem loop_fault (n : Nat) (m₀ : Mem) :
    ∀ (env : Env) (m : Mem) (f : Fault), loopInv n m₀ env m →
      evalCond env m loopCond = .error f → loopPost n m₀ (.fault f) := by
  intro env m f hInv herr
  rcases hInv with ⟨i, hi, hn, hm, envEq⟩
  subst hm
  subst envEq
  have hi64 : i < 2 ^ 64 := by omega
  by_cases hlt : i < n
  · rw [loop_cond_true i n m hi64 hn hlt] at herr
    simp at herr
  · rw [loop_cond_false i n m hi64 hn hlt] at herr
    simp at herr

/-- The fixture loop, proved by the rule. -/
theorem loop_total (n : Nat) (m : Mem) (h64 : n < 2 ^ 64) :
    ∃ o, loopPost n m o ∧
      HaltsTo ⟨loopEnv 0 n, m, .while loopCond loopBody, loopK⟩ o :=
  while_triple (I := loopInv n m) (V := loopVar) (Q := loopPost n m)
    (loop_step n m) (loop_exit n m) (loop_fault n m)
    (loopEnv 0 n) m (loopInv_init n m h64)

/-- The fixture's concrete outcome. -/
theorem loop_total_ret (n : Nat) (m : Mem) (h64 : n < 2 ^ 64) :
    HaltsTo ⟨loopEnv 0 n, m, .while loopCond loopBody, loopK⟩ (.ret (.int (n : Int)) m) := by
  obtain ⟨o, ho, hh⟩ := loop_total n m h64
  exact ho ▸ hh

end Sealean.Proofs
