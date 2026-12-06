/-
The first scanner loop: `size_t skip(size_t i, size_t n)` advances `i` to `n`.

It is the simplest JSON parser phase and the template for the whitespace and
digit loops: a while over a counter, proved with the computable interpreter's
fuel. The proof exhibits the machine's step count, so it is a total-correctness
proof, not a partial one.
-/

import Sealean.Semantics.Run
import Sealean.Contracts.Contract

namespace Sealean.Examples

open Sealean
open Sealean.Contracts

/-- The loop condition `i < n`. -/
def skipCond : Expr := .cmp .lt (.var "i" .u64) (.var "n" .u64)

/-- The loop body `i = i + 1`. -/
def skipBody : Stmt :=
  .assign (.local "i") (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64)

/-- `size_t skip(size_t i, size_t n) { while (i < n) { i = i + 1; } return i; }` -/
def skipFunc : Func where
  name := "skip"
  params := [{ name := "i", ty := .u64 }, { name := "n", ty := .u64 }]
  ret := .u64
  body :=
    .seq (.while skipCond skipBody) (.ret (some (.var "i" .u64)))

/-- The locals of a call at `(i, n)`. -/
def skipEnv (i n : Nat) : Env := bindArgs skipFunc.params [.int i, .int n]

/-- The loop continuation: return `i` after the loop. -/
def skipK : Cont := .seq (.ret (some (.var "i" .u64))) .stop

/-- The state at the loop head. -/
def whileAt (i n : Nat) (m : Mem) : State :=
  ⟨skipEnv i n, m, .while skipCond skipBody, skipK⟩

/-- The state at the body start. -/
def bodyAt (i n : Nat) (m : Mem) : State :=
  ⟨skipEnv i n, m, skipBody, .loop skipCond skipBody skipK⟩

/-- The return state after the loop exits. -/
def retAt (i n : Nat) (m : Mem) : State :=
  ⟨skipEnv i n, m, .ret (some (.var "i" .u64)), .stop⟩

theorem skipEnv_i (i n : Nat) : skipEnv i n "i" = some (.int i) := by
  simp [skipEnv, skipFunc, bindArgs]

theorem skipEnv_n (i n : Nat) : skipEnv i n "n" = some (.int n) := by
  simp [skipEnv, skipFunc, bindArgs]

theorem nat_mod_2_64 (a : Nat) (h : a < 2 ^ 64) :
    (a : Int) % (2 ^ 64 : Int) = (a : Int) := by
  rw [Int.emod_eq_of_lt]
  · exact Int.natCast_nonneg a
  · exact_mod_cast h

theorem eval_skip_cond_true (i n : Nat) (m : Mem) (hi : i < 2 ^ 64)
    (hn : n < 2 ^ 64) (h : i < n) :
    evalCond (skipEnv i n) m skipCond = .ok true := by
  simp [evalCond, evalExpr, skipCond, skipEnv, skipFunc, bindArgs, Val.compare,
    Ty.interpret, Val.normalize, Val.truthy, Expr.ty, Ty.bitWidth, Ty.isSigned]
  change (i : Int) % ((2 : Int) ^ 64) < (n : Int) % ((2 : Int) ^ 64)
  rw [nat_mod_2_64 i hi, nat_mod_2_64 n hn]
  exact_mod_cast h

theorem eval_skip_cond_false (i n : Nat) (m : Mem) (hi : i < 2 ^ 64)
    (hn : n < 2 ^ 64) (h : ¬ i < n) :
    evalCond (skipEnv i n) m skipCond = .ok false := by
  simp [evalCond, evalExpr, skipCond, skipEnv, skipFunc, bindArgs, Val.compare,
    Ty.interpret, Val.normalize, Val.truthy, Expr.ty, Ty.bitWidth, Ty.isSigned]
  change (n : Int) % ((2 : Int) ^ 64) ≤ (i : Int) % ((2 : Int) ^ 64)
  rw [nat_mod_2_64 i hi, nat_mod_2_64 n hn]
  exact_mod_cast Nat.le_of_not_lt h

theorem skipEnv_update (i n : Nat) :
    (skipEnv i n).update "i" (.int (i + 1)) = skipEnv (i + 1) n := by
  funext x
  by_cases hx : x = "i"
  · subst hx
    simp [skipEnv, skipFunc, bindArgs, Env.update]
  · by_cases hx2 : x = "n"
    · subst hx2
      simp [skipEnv, skipFunc, bindArgs, Env.update, hx]
    · simp [skipEnv, skipFunc, bindArgs, Env.update, hx, hx2]

theorem eval_skip_inc (i n : Nat) (m : Mem) (hi : i < 2 ^ 64)
    (hi1 : i + 1 < 2 ^ 64) :
    evalExpr (skipEnv i n) m
      (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64) =
      .ok (.int (i + 1)) := by
  simp [evalExpr, skipEnv_i i n, Val.arith, Val.ofSigned, Ty.isSigned,
    Ty.bitWidth, Ty.interpret, Val.normalize]
  change (↑(i + 1) : Int) % ((2 : Int) ^ 64) = (↑(i + 1) : Int)
  rw [nat_mod_2_64 (i + 1) hi1]

theorem step_while_true (i n : Nat) (m : Mem) (hi : i < 2 ^ 64)
    (hn : n < 2 ^ 64) (h : i < n) :
    stepFun (whileAt i n m) = .step (bodyAt i n m) := by
  simp [stepFun, whileAt, bodyAt, finish, eval_skip_cond_true i n m hi hn h]

theorem step_while_false (i n : Nat) (m : Mem) (hi : i < 2 ^ 64)
    (hn : n < 2 ^ 64) (h : ¬ i < n) :
    stepFun (whileAt i n m) = .step (retAt i n m) := by
  simp [stepFun, whileAt, retAt, finish, skipK, eval_skip_cond_false i n m hi hn h]

theorem step_body_true (i n : Nat) (m : Mem) (hi : i < 2 ^ 64)
    (hn : n < 2 ^ 64) (h : i + 1 < n) :
    stepFun (bodyAt i n m) = .step (bodyAt (i + 1) n m) := by
  have hi1 : i + 1 < 2 ^ 64 := by omega
  simp [stepFun, bodyAt, skipBody, eval_skip_inc i n m hi hi1,
    skipEnv_update, finish, eval_skip_cond_true (i + 1) n m hi1 hn h]

theorem step_body_exit (i n : Nat) (m : Mem) (hi : i < 2 ^ 64)
    (hn : n < 2 ^ 64) (h : i + 1 = n) :
    stepFun (bodyAt i n m) = .step (retAt n n m) := by
  have hi1 : i + 1 < 2 ^ 64 := by omega
  have hnot : ¬ n < n := by omega
  simp [stepFun, bodyAt, retAt, skipBody, eval_skip_inc i n m hi hi1,
    skipEnv_update, finish, skipK, h, eval_skip_cond_false n n m hn hn hnot]

theorem step_ret (i n : Nat) (m : Mem) (hi : i < 2 ^ 64) :
    stepFun (retAt i n m) = .ret (.int i) m := by
  simp [stepFun, retAt, evalExpr, skipEnv_i, hi]

theorem run_step {fuel : Nat} {s s' : State}
    (h : stepFun s = .step s') : run (fuel + 1) s = run fuel s' := by
  simp [run, h]

theorem run_ret {fuel : Nat} {s : State} {v : Val} {m : Mem}
    (h : stepFun s = .ret v m) : run (fuel + 1) s = some (.ret v m) := by
  simp [run, h]

theorem step_init (i n : Nat) (m : Mem) :
    stepFun (initState skipFunc [.int i, .int n] m) = .step (whileAt i n m) := by
  simp [initState, skipFunc, skipK, whileAt, skipEnv, stepFun]

/-- Extra fuel never loses a result: `run` stops at the first final outcome. -/
theorem run_mono {f : Nat} : ∀ {g : Nat} {s : State} {o : Outcome},
    f ≤ g → run f s = some o → run g s = some o := by
  induction f with
  | zero => intro g s o hle h; simp [run] at h
  | succ f ih =>
      intro g s o hle h
      cases g with
      | zero => omega
      | succ g =>
          cases hs : stepFun s with
          | step s' =>
              have hf : run f s' = some o := by simpa [run, hs] using h
              simpa [run, hs] using ih (by omega) hf
          | ret v m => simpa [run, hs] using h
          | fault fl => simpa [run, hs] using h

/-- The body run: `n - i` iterations, two machine steps each, ending in the
return. The fuel is an upper bound; `run_mono` lets each recursive call use its
own bound. -/
theorem run_body (i n : Nat) (m : Mem) (hi : i < n) (h64 : n < 2 ^ 64) :
    run (2 * (n - i) + 2) (bodyAt i n m) = some (.ret (.int n) m) := by
  have H : ∀ d i, n - i = d → i < n → i < 2 ^ 64 →
      run (2 * (n - i) + 2) (bodyAt i n m) = some (.ret (.int n) m) := by
    intro d
    induction d using Nat.strongRecOn with
    | _ d ih =>
      intro i hd hi hi64
      have hi1 : i + 1 < 2 ^ 64 := by omega
      by_cases hnext : i + 1 < n
      · have hb := step_body_true i n m hi64 h64 hnext
        rw [show 2 * (n - i) + 2 = (2 * (n - i) + 1) + 1 by omega, run_step hb]
        have hdpos : 0 < d := by omega
        have hd' : n - (i + 1) = d - 1 := by omega
        have hdlt : d - 1 < d := Nat.sub_lt hdpos (by decide)
        have hrec := ih (d - 1) hdlt (i + 1) hd' hnext (by omega)
        exact run_mono (by omega) hrec
      · have heq : i + 1 = n := by omega
        have hb := step_body_exit i n m hi64 h64 heq
        rw [show 2 * (n - i) + 2 = (2 * (n - i) + 1) + 1 by omega, run_step hb]
        have hfuel : 2 * (n - i) + 1 = 2 + 1 := by omega
        rw [hfuel]
        exact run_ret (step_ret n n m h64)
  exact H (n - i) i rfl hi (by omega)

/-- The head run when the condition can hold at least once: one head step plus
the body run. -/
theorem run_while_lt (i n : Nat) (m : Mem) (hi : i < n) (h64 : n < 2 ^ 64) :
    run (2 * (n - i) + 3) (whileAt i n m) = some (.ret (.int n) m) := by
  have hi64 : i < 2 ^ 64 := by omega
  have hstep := step_while_true i n m hi64 h64 hi
  rw [show 2 * (n - i) + 3 = (2 * (n - i) + 2) + 1 by omega, run_step hstep]
  exact run_body i n m hi h64

/-- The head run at the terminal index. -/
theorem run_while_eq (n : Nat) (m : Mem) (h64 : n < 2 ^ 64) :
    run 2 (whileAt n n m) = some (.ret (.int n) m) := by
  have hstep := step_while_false n n m h64 h64 (by omega)
  rw [show 2 = 1 + 1 by omega, run_step hstep]
  exact run_ret (step_ret n n m h64)

/-- The whole call reaches its return. -/
theorem run_skip (i n : Nat) (m : Mem) (hi : i ≤ n) (h64 : n < 2 ^ 64) :
    ∃ fuel, run fuel (initState skipFunc [.int i, .int n] m) =
      some (.ret (.int n) m) := by
  have hstep := step_init i n m
  by_cases hin : i < n
  · refine ⟨2 * (n - i) + 4, ?_⟩
    rw [show 2 * (n - i) + 4 = (2 * (n - i) + 3) + 1 by omega, run_step hstep]
    exact run_while_lt i n m hin h64
  · have heq : i = n := by omega
    subst i
    refine ⟨3, ?_⟩
    rw [show 3 = 2 + 1 by omega, run_step hstep]
    exact run_while_eq n m h64

/-- The call's precondition: the two `size_t` arguments, `i ≤ n`, representable. -/
def skipPre (args : List Val) (m : Mem) : Prop :=
  ∃ (i n : Nat), args = [.int (i : Int), .int (n : Int)] ∧ i ≤ n ∧ n < 2 ^ 64

/-- The call's postcondition: the returned value is `n`, and the heap is
unchanged. -/
def skipPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ (i n : Nat), args = [.int (i : Int), .int (n : Int)] ∧ i ≤ n ∧
    v = .int (n : Int) ∧ m' = m

/-- Total correctness of the loop at the contract boundary: every admitted call
has a finite run returning `n` with the heap unchanged. -/
theorem skip_totalCorrect :
    SatisfiesTotal skipFunc { pre := skipPre, post := skipPost } := by
  intro args m hpre
  rcases hpre with ⟨i, n, hargs, hin, h64⟩
  subst hargs
  rcases run_skip i n m hin h64 with ⟨fuel, hrun⟩
  exact ⟨.int n, m, run_sound hrun, ⟨i, n, rfl, hin, rfl, rfl⟩⟩

/-- The scanner example carries the full `Verified` package. -/
theorem skip_verified :
    Verified skipFunc { pre := skipPre, post := skipPost } :=
  satisfiesTotal_verified skip_totalCorrect

/-- No admitted `skip` call reaches a fault. -/
theorem skip_faultFree :
    FaultFree skipFunc { pre := skipPre, post := skipPost } :=
  skip_verified.2

/-- `skip(0, 1)` takes exactly four machine steps to return `1` with the heap
unchanged. -/
theorem run_skip_zero_one (m : Mem) :
    run 4 (initState skipFunc [.int 0, .int 1] m) = some (.ret (.int 1) m) := by
  change run 4 (initState skipFunc [.int (0 : Nat), .int (1 : Nat)] m) = _
  rw [show 4 = 3 + 1 by omega, run_step (step_init 0 1 m)]
  rw [show 3 = 2 + 1 by omega,
    run_step (step_while_true 0 1 m (by decide) (by decide) (by decide))]
  rw [show 2 = 1 + 1 by omega,
    run_step (step_body_exit 0 1 m (by decide) (by decide) (by omega))]
  exact run_ret (step_ret 1 1 m (by decide))

/-- The `addressOfLocal` fault the base semantics admitted for `skip(0, 1)` is
unreachable. -/
theorem skip_zero_one_no_addressOfLocal (m : Mem) :
    ¬ HaltsTo (initState skipFunc [.int 0, .int 1] m) (.fault .addressOfLocal) := by
  intro hf
  have hr : HaltsTo (initState skipFunc [.int 0, .int 1] m) (.ret (.int 1) m) :=
    run_sound (run_skip_zero_one m)
  exact nomatch HaltsTo_deterministic hr hf

end Sealean.Examples
