import Sealean.Contracts.Contract
import Sealean.Proofs.While

namespace Sealean.Examples

open Sealean
open Sealean.Contracts
open Sealean.Proofs

def isWhitespace (x : Int) : Prop :=
  x = 32 ∨ x = 9 ∨ x = 10 ∨ x = 13
instance isWhitespaceDecidable (x : Int) : Decidable (isWhitespace x) := by
  unfold isWhitespace
  infer_instance

def wsLoad : Expr :=
  .deref (.addrOf (.index (.var "s" (.ptr .u8)) (.var "i" .u64) .u8)) .u8

def isWsExpr (e : Expr) : Expr :=
  .orElse (.orElse (.orElse
      (.cmp .eq e (.const (.int 32) .u8))
      (.cmp .eq e (.const (.int 9) .u8)))
    (.cmp .eq e (.const (.int 10) .u8)))
    (.cmp .eq e (.const (.int 13) .u8))

def wsCond : Expr :=
  .andThen (.cmp .lt (.var "i" .u64) (.var "n" .u64)) (isWsExpr wsLoad)

def wsBody : Stmt :=
  .assign (.local "i") (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64)

def skipWsFunc : Func where
  name := "skip_ws"
  params := [{ name := "s", ty := .ptr .u8 }, { name := "i", ty := .u64 },
    { name := "n", ty := .u64 }]
  ret := .u64
  body := .seq (.while wsCond wsBody) (.ret (some (.var "i" .u64)))

def wsEnv (b : Block) (o : Offset) (i n : Nat) : Env :=
  bindArgs skipWsFunc.params [.ptr b o, .int (i : Int), .int (n : Int)]

def wsK : Cont := .seq (.ret (some (.var "i" .u64))) .stop

def wsHead (b : Block) (o : Offset) (i n : Nat) (m : Mem) : State :=
  ⟨wsEnv b o i n, m, .while wsCond wsBody, wsK⟩

def wsBodyAt (b : Block) (o : Offset) (i n : Nat) (m : Mem) : State :=
  ⟨wsEnv b o i n, m, wsBody, .loop wsCond wsBody wsK⟩

def wsRet (b : Block) (o : Offset) (i n : Nat) (m : Mem) : State :=
  ⟨wsEnv b o i n, m, .ret (some (.var "i" .u64)), .stop⟩

def wsReadableAt (m : Mem) (b : Block) (o : Offset) (k : Nat) : Prop :=
  ∃ x : Int, m.load .u8 b (o + k) = .ok (.int x)

def wsReadable (m : Mem) (b : Block) (o : Offset) (n : Nat) : Prop :=
  ∀ k, k < n → wsReadableAt m b o k

def wsPrefix (m : Mem) (b : Block) (o : Offset) (lo hi : Nat) : Prop :=
  ∀ k, lo ≤ k → k < hi → ∃ x : Int,
    m.load .u8 b (o + k) = .ok (.int x) ∧ isWhitespace x

def wsNonWs (m : Mem) (b : Block) (o : Offset) (k : Nat) : Prop :=
  ∃ x : Int, m.load .u8 b (o + k) = .ok (.int x) ∧ ¬ isWhitespace x

def wsPre (args : List Val) (m : Mem) : Prop :=
  ∃ (blk : Alloc) (b : Block) (o : Offset) (i n : Nat),
    args = [.ptr b o, .int (i : Int), .int (n : Int)] ∧
    m.blocks b = some blk ∧
    i ≤ n ∧ n < 2 ^ 64 ∧
    m.inBounds b o n = true ∧
    wsReadable m b o n

def wsPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ (b : Block) (o : Offset) (i n r : Nat),
    args = [.ptr b o, .int (i : Int), .int (n : Int)] ∧
    v = .int (r : Int) ∧
    i ≤ r ∧ r ≤ n ∧
    wsPrefix m b o i r ∧
    (r = n ∨ wsNonWs m b o r) ∧
    m' = m

def wsContract : Contract where
  pre := wsPre
  post := wsPost

def wsInv (b : Block) (o : Offset) (i₀ n : Nat) (m₀ : Mem) : Env → Mem → Prop :=
  fun env m => ∃ i, i₀ ≤ i ∧ i ≤ n ∧ m = m₀ ∧ env = wsEnv b o i n ∧
    wsPrefix m₀ b o i₀ i

def wsVar (env : Env) (m : Mem) : Nat :=
  match env "n", env "i" with
  | some (.int n), some (.int i) => n.toNat - i.toNat
  | _, _ => 0

def wsOutcomePost (b : Block) (o : Offset) (i₀ n : Nat) (m₀ : Mem) : Outcome → Prop :=
  fun out => ∃ r, i₀ ≤ r ∧ r ≤ n ∧ wsPrefix m₀ b o i₀ r ∧
    (r = n ∨ wsNonWs m₀ b o r) ∧ out = .ret (.int (r : Int)) m₀

theorem wsEnv_s (b : Block) (o : Offset) (i n : Nat) :
    wsEnv b o i n "s" = some (.ptr b o) := by
  simp [wsEnv, skipWsFunc, bindArgs]

theorem wsEnv_i (b : Block) (o : Offset) (i n : Nat) :
    wsEnv b o i n "i" = some (.int (i : Int)) := by
  simp [wsEnv, skipWsFunc, bindArgs]

theorem wsEnv_n (b : Block) (o : Offset) (i n : Nat) :
    wsEnv b o i n "n" = some (.int (n : Int)) := by
  simp [wsEnv, skipWsFunc, bindArgs]

theorem wsEnv_update (b : Block) (o : Offset) (i n : Nat) :
    (wsEnv b o i n).update "i" (.int (i + 1)) = wsEnv b o (i + 1) n := by
  funext x
  by_cases hx : x = "s"
  · subst hx
    simp [wsEnv, skipWsFunc, bindArgs, Env.update]
  · by_cases hx2 : x = "i"
    · subst hx2
      simp [wsEnv, skipWsFunc, bindArgs, Env.update, hx]
    · by_cases hx3 : x = "n"
      · subst hx3
        simp [wsEnv, skipWsFunc, bindArgs, Env.update, hx, hx2]
      · simp [wsEnv, skipWsFunc, bindArgs, Env.update, hx, hx2, hx3]

theorem ws_load_eval (env : Env) (m : Mem) (blk : Alloc) (b : Block) (o : Offset)
    (i : Nat) (x : Int)
    (h_s : env "s" = some (.ptr b o))
    (h_i : env "i" = some (.int (i : Int)))
    (hi : i < 2 ^ 64)
    (h_blk : m.blocks b = some blk)
    (hin : o + i + 1 ≤ blk.size)
    (h_load : m.load .u8 b (o + i) = .ok (.int x)) :
    evalExpr env m wsLoad = .ok (.int x) := by
  have hmod : (i : Int) % 18446744073709551616 = (i : Int) := nat_mod_2_64 i hi
  have hle : o + i ≤ blk.size := Nat.le_of_succ_le hin
  have hnonneg : ¬ ((o : Int) + (i : Int) < 0) := by omega
  have hcast : (o : Int) + (i : Int) = ((o + i : Nat) : Int) := by omega
  have htoNat : ((o : Int) + (i : Int)).toNat = o + i := by
    rw [hcast, Int.toNat_natCast]
  have hptr0 : m.ptrAdd (.ptr b o) (i : Int) = .ok (.ptr b (o + i)) := by
    simp [Mem.ptrAdd, h_blk, hnonneg, htoNat, hle]
  have hptr : m.ptrAdd (.ptr b o) ((i : Int) % 18446744073709551616) =
      .ok (.ptr b (o + i)) := by
    rw [hmod]
    exact hptr0
  simp [wsLoad, evalExpr, evalAddr, Expr.ty, Ty.interpret, Ty.isSigned,
    Ty.bitWidth, Val.normalize, Chunk.ofTy?, h_s, h_i, hptr, h_load]

theorem ws_test_eval (env : Env) (m : Mem) (x : Int)
    (h_load : evalExpr env m wsLoad = .ok (.int x)) :
    evalExpr env m (isWsExpr wsLoad) =
      .ok (.int (if isWhitespace x then 1 else 0)) := by
  by_cases hw : isWhitespace x
  · rw [ite_eq_left hw]
    simp [isWhitespace] at hw
    rcases hw with h32 | h9 | h10 | h13
    · subst h32
      simp [isWsExpr, evalExpr, h_load, Val.compare, Val.truthy]
    · subst h9
      simp [isWsExpr, evalExpr, h_load, Val.compare, Val.truthy]
    · subst h10
      simp [isWsExpr, evalExpr, h_load, Val.compare, Val.truthy]
    · subst h13
      simp [isWsExpr, evalExpr, h_load, Val.compare, Val.truthy]
  · rw [ite_eq_right hw]
    have h1 : x ≠ 32 := fun h => hw (Or.inl h)
    have h2 : x ≠ 9 := fun h => hw (Or.inr (Or.inl h))
    have h3 : x ≠ 10 := fun h => hw (Or.inr (Or.inr (Or.inl h)))
    have h4 : x ≠ 13 := fun h => hw (Or.inr (Or.inr (Or.inr h)))
    simp [isWsExpr, evalExpr, h_load, Val.compare, Val.truthy, h1, h2, h3, h4]

theorem ws_cond_true (env : Env) (m : Mem) (i n : Nat) (x : Int)
    (h_i : env "i" = some (.int (i : Int)))
    (h_n : env "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hin : i < n)
    (h_load : evalExpr env m wsLoad = .ok (.int x))
    (h_ws : isWhitespace x) :
    evalCond env m wsCond = .ok true := by
  have hlt : evalExpr env m (.cmp .lt (.var "i" .u64) (.var "n" .u64)) = .ok (.int 1) := by
    simp [evalExpr, h_i, h_n, Val.compare, Ty.interpret, Ty.isSigned, Ty.bitWidth,
      Val.normalize, Expr.ty]
    change (i : Int) % (2 ^ 64 : Int) < (n : Int) % (2 ^ 64 : Int)
    rw [nat_mod_2_64 i hi, nat_mod_2_64 n hn]
    exact_mod_cast hin
  have hand : evalExpr env m wsCond = .ok (.int 1) := by
    have key : ∀ (a b : Expr), evalExpr env m a = .ok (.int 1) →
        evalExpr env m b = .ok (.int 1) →
        evalExpr env m (.andThen a b) = .ok (.int 1) := by
      intro a b ha hb
      simp [evalExpr, ha, hb, Val.truthy]
    have hws : evalExpr env m (isWsExpr wsLoad) = .ok (.int 1) := by
      rw [ws_test_eval env m x h_load, ite_eq_left h_ws]
    simpa [wsCond] using key _ _ hlt hws
  simp [evalCond, hand, Val.truthy]

theorem ws_cond_false_lt (env : Env) (m : Mem) (i n : Nat)
    (h_i : env "i" = some (.int (i : Int)))
    (h_n : env "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hin : ¬ i < n) :
    evalCond env m wsCond = .ok false := by
  have hlt : evalExpr env m (.cmp .lt (.var "i" .u64) (.var "n" .u64)) = .ok (.int 0) := by
    simp [evalExpr, h_i, h_n, Val.compare, Ty.interpret, Ty.isSigned, Ty.bitWidth,
      Val.normalize, Expr.ty]
    change (n : Int) % (2 ^ 64 : Int) ≤ (i : Int) % (2 ^ 64 : Int)
    rw [nat_mod_2_64 i hi, nat_mod_2_64 n hn]
    exact_mod_cast Nat.le_of_not_lt hin
  have hand : evalExpr env m wsCond = .ok (.int 0) := by
    have key : ∀ (a b : Expr), evalExpr env m a = .ok (.int 0) →
        evalExpr env m (.andThen a b) = .ok (.int 0) := by
      intro a b ha
      simp [evalExpr, ha, Val.truthy]
    simpa [wsCond] using key _ _ hlt
  simp [evalCond, hand, Val.truthy]

theorem ws_cond_false_nonws (env : Env) (m : Mem) (i n : Nat) (x : Int)
    (h_i : env "i" = some (.int (i : Int)))
    (h_n : env "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hin : i < n)
    (h_load : evalExpr env m wsLoad = .ok (.int x))
    (h_ws : ¬ isWhitespace x) :
    evalCond env m wsCond = .ok false := by
  have hlt : evalExpr env m (.cmp .lt (.var "i" .u64) (.var "n" .u64)) = .ok (.int 1) := by
    simp [evalExpr, h_i, h_n, Val.compare, Ty.interpret, Ty.isSigned, Ty.bitWidth,
      Val.normalize, Expr.ty]
    change (i : Int) % (2 ^ 64 : Int) < (n : Int) % (2 ^ 64 : Int)
    rw [nat_mod_2_64 i hi, nat_mod_2_64 n hn]
    exact_mod_cast hin
  have hws : evalExpr env m (isWsExpr wsLoad) = .ok (.int 0) := by
    rw [ws_test_eval env m x h_load, ite_eq_right h_ws]
  have hand : evalExpr env m wsCond = .ok (.int 0) := by
    have key : ∀ (a b : Expr), evalExpr env m a = .ok (.int 1) →
        evalExpr env m b = .ok (.int 0) →
        evalExpr env m (.andThen a b) = .ok (.int 0) := by
      intro a b ha hb
      simp [evalExpr, ha, hb, Val.truthy]
    simpa [wsCond] using key _ _ hlt hws
  simp [evalCond, hand, Val.truthy]

theorem ws_cond_true_split (env : Env) (m : Mem) (i n : Nat) (x : Int)
    (h_i : env "i" = some (.int (i : Int)))
    (h_n : env "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64)
    (h_load : evalExpr env m wsLoad = .ok (.int x))
    (h_cond : evalCond env m wsCond = .ok true) :
    i < n ∧ isWhitespace x := by
  have hin : i < n := by
    by_cases h : i < n
    · exact h
    · exfalso
      have hf := ws_cond_false_lt env m i n h_i h_n hi hn h
      rw [hf] at h_cond
      simp at h_cond
  refine ⟨hin, ?_⟩
  by_cases hws : isWhitespace x
  · exact hws
  · exfalso
    have hf := ws_cond_false_nonws env m i n x h_i h_n hi hn hin h_load hws
    rw [hf] at h_cond
    simp at h_cond

theorem ws_cond_false_split (env : Env) (m : Mem) (i n : Nat) (x : Int)
    (h_i : env "i" = some (.int (i : Int)))
    (h_n : env "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hin : i < n)
    (h_load : evalExpr env m wsLoad = .ok (.int x))
    (h_cond : evalCond env m wsCond = .ok false) :
    ¬ isWhitespace x := by
  intro hws
  have ht := ws_cond_true env m i n x h_i h_n hi hn hin h_load hws
  rw [ht] at h_cond
  simp at h_cond

theorem ws_inc (b : Block) (o : Offset) (i n : Nat) (m : Mem) (hi1 : i + 1 < 2 ^ 64) :
    evalExpr (wsEnv b o i n) m
      (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64) =
      .ok (.int (i + 1)) := by
  simp [evalExpr, wsEnv_i, Val.arith, Val.ofSigned, Ty.isSigned, Ty.bitWidth,
    Ty.interpret, Val.normalize]
  change ((i + 1 : Nat) : Int) % (2 ^ 64 : Int) = ((i + 1 : Nat) : Int)
  rw [nat_mod_2_64 (i + 1) hi1]

theorem wsVar_env (b : Block) (o : Offset) (i n : Nat) (m : Mem) :
    wsVar (wsEnv b o i n) m = n - i := by
  simp [wsVar, wsEnv_i, wsEnv_n]

theorem finish_wsK (b : Block) (o : Offset) (i n : Nat) (m : Mem) :
    finish (wsEnv b o i n) m wsK = .step (wsRet b o i n m) := by
  simp [finish, wsK, wsRet]

theorem step_ws_head_true (b : Block) (o : Offset) (i n : Nat) (m : Mem)
    (h_cond : evalCond (wsEnv b o i n) m wsCond = .ok true) :
    stepFun (wsHead b o i n m) = .step (wsBodyAt b o i n m) := by
  simp [wsHead, wsBodyAt, stepFun, finish, h_cond]

theorem step_ws_head_false (b : Block) (o : Offset) (i n : Nat) (m : Mem)
    (h_cond : evalCond (wsEnv b o i n) m wsCond = .ok false) :
    stepFun (wsHead b o i n m) = .step (wsRet b o i n m) := by
  simp [wsHead, wsRet, stepFun, finish, wsK, h_cond]

theorem step_ws_body_back (b : Block) (o : Offset) (i n : Nat) (m : Mem)
    (hi1 : i + 1 < 2 ^ 64)
    (h_inc : evalExpr (wsEnv b o i n) m
      (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64) = .ok (.int (i + 1)))
    (h_cond : evalCond (wsEnv b o (i + 1) n) m wsCond = .ok true) :
    stepFun (wsBodyAt b o i n m) = .step (wsBodyAt b o (i + 1) n m) := by
  simp [wsBodyAt, wsBody, stepFun, h_inc, wsEnv_update, finish, h_cond]

theorem step_ws_body_exit (b : Block) (o : Offset) (i n : Nat) (m : Mem)
    (hi1 : i + 1 < 2 ^ 64)
    (h_inc : evalExpr (wsEnv b o i n) m
      (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64) = .ok (.int (i + 1)))
    (h_cond : evalCond (wsEnv b o (i + 1) n) m wsCond = .ok false) :
    stepFun (wsBodyAt b o i n m) = .step (wsRet b o (i + 1) n m) := by
  simp [wsBodyAt, wsRet, wsBody, stepFun, h_inc, wsEnv_update, finish, wsK, h_cond]

theorem step_ws_ret (b : Block) (o : Offset) (i n : Nat) (m : Mem) :
    stepFun (wsRet b o i n m) = .ret (.int (i : Int)) m := by
  simp [wsRet, stepFun, evalExpr, wsEnv_i]

theorem step_ws_init (b : Block) (o : Offset) (i n : Nat) (m : Mem) :
    stepFun (initState skipWsFunc [.ptr b o, .int (i : Int), .int (n : Int)] m) =
      .step (wsHead b o i n m) := by
  simp [initState, skipWsFunc, wsHead, wsK, stepFun, wsEnv]

theorem wsInv_init (b : Block) (o : Offset) (i₀ n : Nat) (m : Mem) (hle : i₀ ≤ n) :
    wsInv b o i₀ n m (wsEnv b o i₀ n) m := by
  refine ⟨i₀, Nat.le_refl i₀, hle, rfl, rfl, ?_⟩
  intro k hk hlt
  exact absurd hk (Nat.not_le.mpr hlt)

theorem wsPrefix_snoc {m : Mem} {b : Block} {o : Offset} {lo hi : Nat} {x : Int}
    (hpre : wsPrefix m b o lo hi)
    (h_load : m.load .u8 b (o + hi) = .ok (.int x))
    (h_ws : isWhitespace x) :
    wsPrefix m b o lo (hi + 1) := by
  intro k hk0 hk1
  by_cases hk : k < hi
  · exact hpre k hk0 hk
  · have hkeq : k = hi := by omega
    subst hkeq
    exact ⟨x, h_load, h_ws⟩

theorem ws_pass (blk : Alloc) (b : Block) (o : Offset) (i₀ n : Nat) (m₀ : Mem)
    (h_blk : m₀.blocks b = some blk)
    (h_inb : m₀.inBounds b o n = true)
    (hn : n < 2 ^ 64)
    (h_read : wsReadable m₀ b o n) :
    ∀ (env : Env) (m : Mem), wsInv b o i₀ n m₀ env m →
      evalCond env m wsCond = .ok true →
      (∃ env' m', wsInv b o i₀ n m₀ env' m' ∧
        evalCond env' m' wsCond = .ok true ∧
        wsVar env' m' < wsVar env m ∧
        Steps ⟨env, m, wsBody, .loop wsCond wsBody wsK⟩
          ⟨env', m', wsBody, .loop wsCond wsBody wsK⟩)
      ∨ (∃ out, wsOutcomePost b o i₀ n m₀ out ∧
        HaltsTo ⟨env, m, wsBody, .loop wsCond wsBody wsK⟩ out) := by
  intro env m hI hc
  rcases hI with ⟨i, hi0, hin_le, hm, henv, hpre⟩
  subst hm
  subst henv
  have hi64 : i < 2 ^ 64 := by omega
  have hin : i < n := by
    by_cases hlt : i < n
    · exact hlt
    · exfalso
      have hf := ws_cond_false_lt (wsEnv b o i n) m i n (wsEnv_i b o i n)
        (wsEnv_n b o i n) hi64 hn hlt
      rw [hf] at hc
      simp at hc
  have hsize : o + n ≤ blk.size := by
    simp [Mem.inBounds, h_blk] at h_inb
    exact h_inb
  rcases h_read i hin with ⟨x, hx⟩
  have hbnd : o + i + 1 ≤ blk.size :=
    Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_of_lt hin) o) hsize
  have hload_expr : evalExpr (wsEnv b o i n) m wsLoad = .ok (.int x) :=
    ws_load_eval (wsEnv b o i n) m blk b o i x (wsEnv_s b o i n) (wsEnv_i b o i n)
      hi64 h_blk hbnd hx
  have hsplit := ws_cond_true_split (wsEnv b o i n) m i n x (wsEnv_i b o i n)
    (wsEnv_n b o i n) hi64 hn hload_expr hc
  have hcur : isWhitespace x := hsplit.2
  have hi1 : i + 1 < 2 ^ 64 := by omega
  have hpre' : wsPrefix m b o i₀ (i + 1) := wsPrefix_snoc hpre hx hcur
  by_cases hnext : i + 1 < n
  · rcases h_read (i + 1) hnext with ⟨x1, hx1⟩
    have hbnd1 : o + (i + 1) + 1 ≤ blk.size :=
      Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_of_lt hnext) o) hsize
    have hload1 : evalExpr (wsEnv b o (i + 1) n) m wsLoad = .ok (.int x1) :=
      ws_load_eval (wsEnv b o (i + 1) n) m blk b o (i + 1) x1 (wsEnv_s b o (i + 1) n)
        (wsEnv_i b o (i + 1) n) (by omega) h_blk hbnd1 hx1
    by_cases hw1 : isWhitespace x1
    · left
      have hcond1 : evalCond (wsEnv b o (i + 1) n) m wsCond = .ok true :=
        ws_cond_true (wsEnv b o (i + 1) n) m (i + 1) n x1 (wsEnv_i b o (i + 1) n)
          (wsEnv_n b o (i + 1) n) (by omega) hn hnext hload1 hw1
      refine ⟨wsEnv b o (i + 1) n, m,
        ⟨i + 1, by omega, by omega, rfl, rfl, hpre'⟩, hcond1, ?_, ?_⟩
      · rw [wsVar_env, wsVar_env]
        omega
      · refine Steps.step (show Step (wsBodyAt b o i n m)
          (.step (wsBodyAt b o (i + 1) n m)) from ?_) (.refl _)
        have hstep := step_ws_body_back b o i n m hi1 (ws_inc b o i n m hi1) hcond1
        simpa [hstep] using Step_stepFun (wsBodyAt b o i n m)
    · right
      have hcond0 : evalCond (wsEnv b o (i + 1) n) m wsCond = .ok false :=
        ws_cond_false_nonws (wsEnv b o (i + 1) n) m (i + 1) n x1 (wsEnv_i b o (i + 1) n)
          (wsEnv_n b o (i + 1) n) (by omega) hn hnext hload1 hw1
      refine ⟨.ret (.int ((i + 1 : Nat) : Int)) m,
        ⟨i + 1, by omega, by omega, hpre', Or.inr ⟨x1, hx1, hw1⟩, rfl⟩, ?_⟩
      have hstep := step_ws_body_exit b o i n m hi1 (ws_inc b o i n m hi1) hcond0
      have hsteps : Steps (wsBodyAt b o i n m) (wsRet b o (i + 1) n m) :=
        Steps.step (show Step (wsBodyAt b o i n m) (.step (wsRet b o (i + 1) n m)) from by
          simpa [hstep] using Step_stepFun (wsBodyAt b o i n m)) (.refl _)
      have hret : HaltsTo (wsRet b o (i + 1) n m)
          (.ret (.int ((i + 1 : Nat) : Int)) m) :=
        HaltsTo.ret (by
          simpa [step_ws_ret b o (i + 1) n m] using Step_stepFun (wsRet b o (i + 1) n m))
      exact Steps.sound hsteps hret
  · right
    have heq : i + 1 = n := by omega
    have hcond0 : evalCond (wsEnv b o (i + 1) n) m wsCond = .ok false :=
      ws_cond_false_lt (wsEnv b o (i + 1) n) m (i + 1) n (wsEnv_i b o (i + 1) n)
        (wsEnv_n b o (i + 1) n) (by omega) hn (by omega)
    refine ⟨.ret (.int ((i + 1 : Nat) : Int)) m,
      ⟨i + 1, by omega, by omega, hpre', Or.inl heq, rfl⟩, ?_⟩
    have hstep := step_ws_body_exit b o i n m hi1 (ws_inc b o i n m hi1) hcond0
    have hsteps : Steps (wsBodyAt b o i n m) (wsRet b o (i + 1) n m) :=
      Steps.step (show Step (wsBodyAt b o i n m) (.step (wsRet b o (i + 1) n m)) from by
        simpa [hstep] using Step_stepFun (wsBodyAt b o i n m)) (.refl _)
    have hret : HaltsTo (wsRet b o (i + 1) n m)
        (.ret (.int ((i + 1 : Nat) : Int)) m) :=
      HaltsTo.ret (by
        simpa [step_ws_ret b o (i + 1) n m] using Step_stepFun (wsRet b o (i + 1) n m))
    exact Steps.sound hsteps hret

theorem ws_exit (blk : Alloc) (b : Block) (o : Offset) (i₀ n : Nat) (m₀ : Mem)
    (h_blk : m₀.blocks b = some blk)
    (h_inb : m₀.inBounds b o n = true)
    (hn : n < 2 ^ 64)
    (h_read : wsReadable m₀ b o n) :
    ∀ (env : Env) (m : Mem), wsInv b o i₀ n m₀ env m →
      evalCond env m wsCond = .ok false →
      ∃ out, wsOutcomePost b o i₀ n m₀ out ∧
        HaltFrom (finish env m wsK) out := by
  intro env m hI hc
  rcases hI with ⟨i, hi0, hin_le, hm, henv, hpre⟩
  subst hm
  subst henv
  have hi64 : i < 2 ^ 64 := by omega
  have hcases : i = n ∨ (i < n ∧ wsNonWs m b o i) := by
    by_cases hin : i < n
    · right
      refine ⟨hin, ?_⟩
      have hsize : o + n ≤ blk.size := by
        simp [Mem.inBounds, h_blk] at h_inb
        exact h_inb
      rcases h_read i hin with ⟨x, hx⟩
      have hbnd : o + i + 1 ≤ blk.size :=
        Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_of_lt hin) o) hsize
      have hload : evalExpr (wsEnv b o i n) m wsLoad = .ok (.int x) :=
        ws_load_eval (wsEnv b o i n) m blk b o i x (wsEnv_s b o i n) (wsEnv_i b o i n)
          hi64 h_blk hbnd hx
      exact ⟨x, hx, ws_cond_false_split (wsEnv b o i n) m i n x (wsEnv_i b o i n)
        (wsEnv_n b o i n) hi64 hn hin hload hc⟩
    · left
      omega
  refine ⟨.ret (.int (i : Int)) m, ⟨i, hi0, hin_le, hpre, ?_⟩, ?_⟩
  · rcases hcases with heq | ⟨_, hnonws⟩
    · exact ⟨Or.inl heq, rfl⟩
    · exact ⟨Or.inr hnonws, rfl⟩
  · rw [finish_wsK b o i n m]
    exact HaltFrom.step (HaltsTo.ret (by
      simpa [step_ws_ret b o i n m] using Step_stepFun (wsRet b o i n m)))

theorem ws_fault (blk : Alloc) (b : Block) (o : Offset) (i₀ n : Nat) (m₀ : Mem)
    (h_blk : m₀.blocks b = some blk)
    (h_inb : m₀.inBounds b o n = true)
    (hn : n < 2 ^ 64)
    (h_read : wsReadable m₀ b o n) :
    ∀ (env : Env) (m : Mem) (f : Fault), wsInv b o i₀ n m₀ env m →
      evalCond env m wsCond = .error f → wsOutcomePost b o i₀ n m₀ (.fault f) := by
  intro env m f hI herr
  rcases hI with ⟨i, hi0, hin_le, hm, henv, hpre⟩
  subst hm
  subst henv
  have hi64 : i < 2 ^ 64 := by omega
  by_cases hin : i < n
  · have hsize : o + n ≤ blk.size := by
      simp [Mem.inBounds, h_blk] at h_inb
      exact h_inb
    rcases h_read i hin with ⟨x, hx⟩
    have hbnd : o + i + 1 ≤ blk.size :=
      Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_of_lt hin) o) hsize
    have hload : evalExpr (wsEnv b o i n) m wsLoad = .ok (.int x) :=
      ws_load_eval (wsEnv b o i n) m blk b o i x (wsEnv_s b o i n) (wsEnv_i b o i n)
        hi64 h_blk hbnd hx
    by_cases hw : isWhitespace x
    · have ht := ws_cond_true (wsEnv b o i n) m i n x (wsEnv_i b o i n)
        (wsEnv_n b o i n) hi64 hn hin hload hw
      rw [ht] at herr
      simp at herr
    · have hf := ws_cond_false_nonws (wsEnv b o i n) m i n x (wsEnv_i b o i n)
        (wsEnv_n b o i n) hi64 hn hin hload hw
      rw [hf] at herr
      simp at herr
  · have hf := ws_cond_false_lt (wsEnv b o i n) m i n (wsEnv_i b o i n)
      (wsEnv_n b o i n) hi64 hn hin
    rw [hf] at herr
    simp at herr

theorem ws_total (blk : Alloc) (b : Block) (o : Offset) (i₀ n : Nat) (m₀ : Mem)
    (h_blk : m₀.blocks b = some blk)
    (h_inb : m₀.inBounds b o n = true)
    (hn : n < 2 ^ 64)
    (h_read : wsReadable m₀ b o n)
    (h_le : i₀ ≤ n) :
    ∃ out, wsOutcomePost b o i₀ n m₀ out ∧ HaltsTo (wsHead b o i₀ n m₀) out := by
  simpa [wsHead] using
    while_rule (c := wsCond) (body := wsBody) (k := wsK)
      (env₀ := wsEnv b o i₀ n) (m₀ := m₀)
      (I := wsInv b o i₀ n m₀) (V := wsVar) (P := wsOutcomePost b o i₀ n m₀)
      (wsInv_init b o i₀ n m₀ h_le)
      (ws_pass blk b o i₀ n m₀ h_blk h_inb hn h_read)
      (ws_exit blk b o i₀ n m₀ h_blk h_inb hn h_read)
      (ws_fault blk b o i₀ n m₀ h_blk h_inb hn h_read)

theorem skipWs_totalCorrect : SatisfiesTotal skipWsFunc wsContract := by
  intro args m hpre
  rcases hpre with ⟨blk, b, o, i, n, hargs, hblk, hin, hn, hinb, hread⟩
  subst hargs
  obtain ⟨out, hout, hhalts⟩ := ws_total blk b o i n m hblk hinb hn hread hin
  rcases hout with ⟨r, hi0, hrn, hpref, hlast, houteq⟩
  subst houteq
  have hinit : Step (initState skipWsFunc [.ptr b o, .int (i : Int), .int (n : Int)] m)
      (.step (wsHead b o i n m)) := by
    simpa [step_ws_init b o i n m] using
      Step_stepFun (initState skipWsFunc [.ptr b o, .int (i : Int), .int (n : Int)] m)
  exact ⟨.int (r : Int), m, HaltsTo.step hinit hhalts,
    ⟨b, o, i, n, r, rfl, rfl, hi0, hrn, hpref, hlast, rfl⟩⟩

def wsWitnessAlloc : Alloc where
  size := 3
  data := fun j => if j = 0 ∨ j = 1 then MemVal.byte 32 else MemVal.byte 42
  writable := fun _ => true

def wsWitnessMem : Mem where
  blocks := fun x => if x = 1 then some wsWitnessAlloc else none
  next := 2

theorem ws_witness_pre :
    wsPre [.ptr 1 0, .int (0 : Int), .int (3 : Int)] wsWitnessMem := by
  have hload : ∀ k, k < 3 → wsReadableAt wsWitnessMem 1 0 k := by
    intro k hk
    rcases k with _ | k
    · exact ⟨32, by
        simp [Mem.load, wsWitnessMem, wsWitnessAlloc, Chunk.decode,
          Chunk.decodeBytes, Chunk.interpret, Val.normalize]⟩
    rcases k with _ | k
    · exact ⟨32, by
        simp [Mem.load, wsWitnessMem, wsWitnessAlloc, Chunk.decode,
          Chunk.decodeBytes, Chunk.interpret, Val.normalize]⟩
    rcases k with _ | k
    · exact ⟨42, by
        simp [Mem.load, wsWitnessMem, wsWitnessAlloc, Chunk.decode,
          Chunk.decodeBytes, Chunk.interpret, Val.normalize]⟩
    · omega
  exact ⟨wsWitnessAlloc, 1, 0, 0, 3, rfl, by simp [wsWitnessMem], by omega, by omega,
    by simp [Mem.inBounds, wsWitnessMem, wsWitnessAlloc], hload⟩

example : wsPre [.ptr 1 0, .int (0 : Int), .int (3 : Int)] wsWitnessMem :=
  ws_witness_pre

theorem ws_one_space_forces {b : Block} {o : Offset} {m m' : Mem} {v : Val}
    (hpost : wsPost [.ptr b o, .int (0 : Int), .int (1 : Int)] m v m')
    (hbyte : m.load .u8 b o = .ok (.int 32)) :
    v = .int (1 : Int) := by
  rcases hpost with ⟨b', o', i, n, r, hargs, hv, hi, hrn, hpref, hlast, hm⟩
  injection hargs with h1 hrest
  injection hrest with h2 hrest2
  injection hrest2 with h3 _
  injection h1 with hb ho
  injection h2 with hi_eq
  injection h3 with hn_eq
  subst hb
  subst ho
  have hi0 : i = 0 := by omega
  have hn1 : n = 1 := by omega
  subst hi0
  subst hn1
  rw [hv]
  rcases hlast with heq | hnonws
  · have hr : r = 1 := by omega
    subst hr
    rfl
  · rcases hnonws with ⟨x, hx, hxw⟩
    have hr : r = 1 := by
      by_cases hr0 : r = 0
      · exfalso
        subst hr0
        have hx' : m.load .u8 b o = .ok (.int x) := by simpa using hx
        rw [hbyte] at hx'
        injection hx' with hv
        injection hv with hxx
        have hx32 : x = 32 := hxx.symm
        subst hx32
        exact hxw (Or.inl rfl)
      · omega
    subst hr
    rfl

#print axioms skipWs_totalCorrect
#print axioms ws_witness_pre
#print axioms ws_one_space_forces

end Sealean.Examples
