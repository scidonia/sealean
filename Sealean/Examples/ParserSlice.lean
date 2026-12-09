import Sealean.Examples.Whitespace
import Sealean.Examples.Emit
import Sealean.Json.Abi
import Sealean.Contracts.Contract
import Sealean.Contracts.Frame
import Sealean.Proofs.While

namespace Sealean.Examples

open Sealean
open Sealean.Contracts
open Sealean.Proofs
open Sealean.Json

/-! ## The Lean transcription of the pre-container entry body

The shipped entry — the limit check, `json_lex`, `json_machine` and the header
stores — is transcribed and bound by `Sealean/Examples/ParserFull.lean`. This
module keeps the `null`-only body it proved total, which is no longer the
shipped entry's text. -/

def parserLimitCond : Expr := .cmp .gt (.var "n" .u64) (.const (.int 8) .u64)

def parserTapeIdx (k : Nat) : LValue :=
  .index (.var "tape" (.ptr .u64)) (.const (.int (k : Int)) .u64) .u64

def parserLimitThen : Stmt :=
  .seq (.assign (parserTapeIdx 0) (.const (.int 2) .u64))
    (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
      (.ret (some (.const (.int 2) .u64))))

def parserWsLoad : Expr :=
  .deref (.addrOf (.index (.var "data" (.ptr .u8)) (.var "i" .u64) .u8)) .u8

def parserWsCond : Expr :=
  .andThen (.cmp .lt (.var "i" .u64) (.var "n" .u64)) (isWsExpr parserWsLoad)

def parserWsBody : Stmt :=
  .assign (.local "i") (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64)

def parserNullByte (j m : Nat) : Expr :=
  .cmp .eq
    (.deref (.addrOf (.index (.var "data" (.ptr .u8))
      (.arith .add (.var "i" .u64) (.const (.int (j : Int)) .u64) .u64) .u8)) .u8)
    (.const (.int (m : Int)) .u8)

def parserNullCond : Expr :=
  .andThen
    (.cmp .le (.arith .add (.var "i" .u64) (.const (.int 4) .u64) .u64) (.var "n" .u64))
    (.andThen (parserNullByte 0 110)
      (.andThen (parserNullByte 1 117)
        (.andThen (parserNullByte 2 108) (parserNullByte 3 108))))

def parserCapCond : Expr := .cmp .lt (.var "cap" .u64) (.const (.int 3) .u64)

def parserCapThen : Stmt :=
  .seq (.assign (parserTapeIdx 0) (.const (.int 4) .u64))
    (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
      (.ret (some (.const (.int 4) .u64))))

def parserRecordWord : Expr :=
  .arith .add
    (.arith .add (.const (.int 6) .u64)
      (.arith .mul (.var "i" .u64) (.const (.int 16) .u64) .u64) .u64)
    (.arith .mul (.arith .add (.var "i" .u64) (.const (.int 4) .u64) .u64)
      (.const (.int 17179869184) .u64) .u64) .u64

def parserOkThen : Stmt :=
  .seq (.assign (parserTapeIdx 0) (.const (.int 0) .u64))
    (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
      (.seq (.assign (parserTapeIdx 2) parserRecordWord)
        (.ret (some (.const (.int 0) .u64)))))

def parserNullThen : Stmt := .ite parserCapCond parserCapThen parserOkThen

def parserInvalidThen : Stmt :=
  .seq (.assign (parserTapeIdx 0) (.const (.int 1) .u64))
    (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
      (.ret (some (.const (.int 1) .u64))))

def parserTail : Stmt := .seq (.ite parserNullCond parserNullThen .skip) parserInvalidThen

def jsonParseFunc : Func where
  name := "json_parse"
  params := [{ name := "data", ty := .ptr .u8 }, { name := "n", ty := .u64 },
    { name := "tape", ty := .ptr .u64 }, { name := "cap", ty := .u64 }]
  ret := .u64
  body :=
    .seq (.assign (.local "i") (.const (.int 0) .u64))
      (.seq (.ite parserLimitCond parserLimitThen .skip)
        (.seq (.while parserWsCond parserWsBody) parserTail))

example : jsonParseFunc.name = "json_parse" := rfl
example : jsonParseFunc.params.length = 4 := rfl
example : jsonParseFunc.ret = .u64 := rfl

/-! ## Headers, tape predicates, and the contract -/

def okHeader : Json.Abi.Header := ⟨.ok, none⟩
def invalidHeader : Json.Abi.Header := ⟨.invalid, some ⟨0, 0, 0, 0⟩⟩
def tooLongHeader : Json.Abi.Header := ⟨.inputTooLong, some ⟨0, 0, 0, 0⟩⟩
def capacityHeader : Json.Abi.Header := ⟨.outOfCapacity, some ⟨0, 0, 0, 0⟩⟩

def twoWords (m : Mem) (tb : Block) (to' : Offset) (h : Json.Abi.Header) : Prop :=
  m.load .u64 tb to' = .ok (.int (Json.Abi.statusWord h : Int)) ∧
    m.load .u64 tb (to' + 8) = .ok (.int (Json.Abi.offsetWord h : Int))

def jsonFrame (m m' : Mem) (tb : Block) (to' len : Nat) : Prop :=
  (∀ b, b ≠ tb → m'.blocks b = m.blocks b) ∧
    ∀ j, ¬ (to' ≤ j ∧ j < to' + len) → m'.cell? tb j = m.cell? tb j

def jsonNullAt (m : Mem) (db : Block) (do' : Offset) (k : Nat) : Prop :=
  m.load .u8 db (do' + k) = .ok (.int 110) ∧
    m.load .u8 db (do' + k + 1) = .ok (.int 117) ∧
    m.load .u8 db (do' + k + 2) = .ok (.int 108) ∧
    m.load .u8 db (do' + k + 3) = .ok (.int 108)

def jsonNullAccepted (m : Mem) (db : Block) (do' : Offset) (n : Nat) : Prop :=
  ∃ k, k + 4 ≤ n ∧ wsPrefix m db do' 0 k ∧ wsNonWs m db do' k ∧ jsonNullAt m db do' k

def jsonTapePre (m : Mem) (tb : Block) (to' : Offset) (cap : Nat) : Prop :=
  to' % 8 = 0 ∧
    m.inBounds tb to' 8 = true ∧ m.writable tb to' 8 = true ∧
    m.inBounds tb (to' + 8) 8 = true ∧ m.writable tb (to' + 8) 8 = true ∧
    (3 ≤ cap → m.inBounds tb (to' + 16) 8 = true ∧ m.writable tb (to' + 16) 8 = true)

def jsonInputPre (m : Mem) (db : Block) (do' : Offset) (n : Nat) : Prop :=
  8 < n ∨ (n ≤ 8 ∧ m.inBounds db do' n = true ∧ wsReadable m db do' n)

def jsonParsePre (args : List Val) (m : Mem) : Prop :=
  ∃ (db tb : Block) (do' to' : Offset) (n cap : Nat),
    args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
    n < 2 ^ 64 ∧ cap < 2 ^ 64 ∧ jsonTapePre m tb to' cap ∧ jsonInputPre m db do' n

def jsonParsePost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ (db tb : Block) (do' to' : Offset) (n cap : Nat),
    args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
    ((8 < n ∧ v = .int 2 ∧ twoWords m' tb to' tooLongHeader ∧
        jsonFrame m m' tb to' 16) ∨
     (n ≤ 8 ∧
        ((∃ k, k + 4 ≤ n ∧ wsPrefix m db do' 0 k ∧ wsNonWs m db do' k ∧
            jsonNullAt m db do' k ∧ 3 ≤ cap ∧ v = .int 0 ∧
            twoWords m' tb to' okHeader ∧
            m'.load .u64 tb (to' + 16) =
              .ok (.int (encodeRecord .null k (k + 4) : Int)) ∧
            jsonFrame m m' tb to' 24) ∨
        (cap < 3 ∧ jsonNullAccepted m db do' n ∧ v = .int 4 ∧
            twoWords m' tb to' capacityHeader ∧ jsonFrame m m' tb to' 16) ∨
        (¬ jsonNullAccepted m db do' n ∧ v = .int 1 ∧
            twoWords m' tb to' invalidHeader ∧ jsonFrame m m' tb to' 16))))

def jsonParseContract : Contract where
  pre := jsonParsePre
  post := jsonParsePost

example : Json.Abi.statusCode .ok = 0 := by decide
example : Json.Abi.statusCode .invalid = 1 := by decide
example : Json.Abi.statusCode .inputTooLong = 2 := by decide
example : Json.Abi.statusCode .outOfCapacity = 4 := by decide
example : Json.Abi.statusWord tooLongHeader = 2 := by decide
example : Json.Abi.offsetWord tooLongHeader = 0 := by decide

/-! ## Environment, initial state, and one-step lemmas -/

def jsonEnv (db tb : Block) (do' to' : Offset) (n cap : Nat) : Env :=
  bindArgs jsonParseFunc.params
    [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]

def jsonLoopEnv (db tb : Block) (do' to' : Offset) (i n cap : Nat) : Env :=
  (jsonEnv db tb do' to' n cap).update "i" (.int (i : Int))

theorem jsonEnv_data (db tb : Block) (do' to' : Offset) (n cap : Nat) :
    jsonEnv db tb do' to' n cap "data" = some (.ptr db do') := by
  simp [jsonEnv, jsonParseFunc, bindArgs]

private theorem jsonLoopEnv_data (db tb : Block) (do' to' : Offset) (i n cap : Nat) :
    jsonLoopEnv db tb do' to' i n cap "data" = some (.ptr db do') := by
  simp [jsonLoopEnv, Env.update, jsonEnv, jsonParseFunc, bindArgs]

theorem jsonLoopEnv_i (db tb : Block) (do' to' : Offset) (i n cap : Nat) :
    jsonLoopEnv db tb do' to' i n cap "i" = some (.int (i : Int)) := by
  simp [jsonLoopEnv, Env.update, jsonEnv, jsonParseFunc, bindArgs]

theorem jsonLoopEnv_n (db tb : Block) (do' to' : Offset) (i n cap : Nat) :
    jsonLoopEnv db tb do' to' i n cap "n" = some (.int (n : Int)) := by
  simp [jsonLoopEnv, Env.update, jsonEnv, jsonParseFunc, bindArgs]

theorem jsonLoopEnv_tape (db tb : Block) (do' to' : Offset) (i n cap : Nat) :
    jsonLoopEnv db tb do' to' i n cap "tape" = some (.ptr tb to') := by
  simp [jsonLoopEnv, Env.update, jsonEnv, jsonParseFunc, bindArgs]

theorem jsonLoopEnv_cap (db tb : Block) (do' to' : Offset) (i n cap : Nat) :
    jsonLoopEnv db tb do' to' i n cap "cap" = some (.int (cap : Int)) := by
  simp [jsonLoopEnv, Env.update, jsonEnv, jsonParseFunc, bindArgs]

theorem jsonLoopEnv_update (db tb : Block) (do' to' : Offset) (i n cap : Nat) :
    (jsonLoopEnv db tb do' to' i n cap).update "i" (.int (i + 1)) =
      jsonLoopEnv db tb do' to' (i + 1) n cap := by
  funext x
  by_cases hx : x = "i"
  · subst hx
    simp [jsonLoopEnv, Env.update]
  · simp [jsonLoopEnv, Env.update, hx]

theorem step_json_assign_i (db tb : Block) (do' to' : Offset) (n cap : Nat) (m : Mem) :
    stepFun ⟨jsonEnv db tb do' to' n cap, m, .assign (.local "i") (.const (.int 0) .u64),
        .seq (.seq (.ite parserLimitCond parserLimitThen .skip)
                (.seq (.while parserWsCond parserWsBody) parserTail)) .stop⟩ =
      .step ⟨jsonLoopEnv db tb do' to' 0 n cap, m,
        .seq (.ite parserLimitCond parserLimitThen .skip)
          (.seq (.while parserWsCond parserWsBody) parserTail),
        .stop⟩ := by
  simp [stepFun, finish, evalExpr, jsonEnv, jsonParseFunc, bindArgs, jsonLoopEnv, Env.update]

theorem step_json_skip (db tb : Block) (do' to' : Offset) (i n cap : Nat) (m : Mem) :
    stepFun ⟨jsonLoopEnv db tb do' to' i n cap, m, .skip,
        .seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop⟩ =
      .step ⟨jsonLoopEnv db tb do' to' i n cap, m,
        .seq (.while parserWsCond parserWsBody) parserTail, .stop⟩ := by
  simp [stepFun, finish]

theorem step_json_ret_const (db tb : Block) (do' to' : Offset) (i n cap w : Nat) (m : Mem)
    (h1 : (w : Int) < 2 ^ 64) :
    stepFun ⟨jsonLoopEnv db tb do' to' i n cap, m,
        .ret (some (.const (.int (w : Int)) .u64)), .stop⟩ = .ret (.int (w : Int)) m := by
  simp [stepFun, finishRet, evalExpr]

/-! ## The data-variable load, test, condition, and store lemmas -/

theorem json_load_eval (env : Env) (m : Mem) (blk : Alloc) (db : Block)
    (do' : Offset) (i : Nat) (x : Int)
    (h_data : env "data" = some (.ptr db do'))
    (h_i : env "i" = some (.int (i : Int)))
    (hi : i < 2 ^ 64)
    (h_blk : m.blocks db = some blk)
    (hin : do' + i + 1 ≤ blk.size)
    (h_load : m.load .u8 db (do' + i) = .ok (.int x)) :
    evalExpr env m parserWsLoad = .ok (.int x) := by
  have hmod : (i : Int) % 18446744073709551616 = (i : Int) := nat_mod_2_64 i hi
  have hle : do' + i ≤ blk.size := Nat.le_of_succ_le hin
  have hnonneg : ¬ ((do' : Int) + (i : Int) < 0) := by omega
  have hcast : (do' : Int) + (i : Int) = ((do' + i : Nat) : Int) := by omega
  have htoNat : ((do' : Int) + (i : Int)).toNat = do' + i := by
    rw [hcast, Int.toNat_natCast]
  have hptr0 : m.ptrAdd (.ptr db do') (i : Int) = .ok (.ptr db (do' + i)) := by
    simp [Mem.ptrAdd, h_blk, hnonneg, htoNat, hle]
  have hptr : m.ptrAdd (.ptr db do') ((i : Int) % 18446744073709551616) =
      .ok (.ptr db (do' + i)) := by
    rw [hmod]
    exact hptr0
  simp [parserWsLoad, evalExpr, evalAddr, Expr.ty, Ty.interpret, Ty.isSigned,
    Ty.bitWidth, Val.normalize, Chunk.ofTy?, h_data, h_i, hptr, h_load]

theorem json_test_eval (env : Env) (m : Mem) (x : Int)
    (h_load : evalExpr env m parserWsLoad = .ok (.int x)) :
    evalExpr env m (isWsExpr parserWsLoad) =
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

theorem json_ws_cond_true (env : Env) (m : Mem) (i n : Nat) (x : Int)
    (h_i : env "i" = some (.int (i : Int)))
    (h_n : env "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hin : i < n)
    (h_load : evalExpr env m parserWsLoad = .ok (.int x))
    (h_ws : isWhitespace x) :
    evalCond env m parserWsCond = .ok true := by
  have hlt : evalExpr env m (.cmp .lt (.var "i" .u64) (.var "n" .u64)) = .ok (.int 1) := by
    simp [evalExpr, h_i, h_n, Val.compare, Ty.interpret, Ty.isSigned, Ty.bitWidth,
      Val.normalize, Expr.ty]
    change (i : Int) % (2 ^ 64 : Int) < (n : Int) % (2 ^ 64 : Int)
    rw [nat_mod_2_64 i hi, nat_mod_2_64 n hn]
    exact_mod_cast hin
  have hand : evalExpr env m parserWsCond = .ok (.int 1) := by
    have key : ∀ (a b : Expr), evalExpr env m a = .ok (.int 1) →
        evalExpr env m b = .ok (.int 1) →
        evalExpr env m (.andThen a b) = .ok (.int 1) := by
      intro a b ha hb
      simp [evalExpr, ha, hb, Val.truthy]
    have hws : evalExpr env m (isWsExpr parserWsLoad) = .ok (.int 1) := by
      rw [json_test_eval env m x h_load, ite_eq_left h_ws]
    simpa [parserWsCond] using key _ _ hlt hws
  simp [evalCond, hand, Val.truthy]

theorem json_ws_cond_false_lt (env : Env) (m : Mem) (i n : Nat)
    (h_i : env "i" = some (.int (i : Int)))
    (h_n : env "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hin : ¬ i < n) :
    evalCond env m parserWsCond = .ok false := by
  have hlt : evalExpr env m (.cmp .lt (.var "i" .u64) (.var "n" .u64)) = .ok (.int 0) := by
    simp [evalExpr, h_i, h_n, Val.compare, Ty.interpret, Ty.isSigned, Ty.bitWidth,
      Val.normalize, Expr.ty]
    change (n : Int) % (2 ^ 64 : Int) ≤ (i : Int) % (2 ^ 64 : Int)
    rw [nat_mod_2_64 i hi, nat_mod_2_64 n hn]
    exact_mod_cast Nat.le_of_not_lt hin
  have hand : evalExpr env m parserWsCond = .ok (.int 0) := by
    have key : ∀ (a b : Expr), evalExpr env m a = .ok (.int 0) →
        evalExpr env m (.andThen a b) = .ok (.int 0) := by
      intro a b ha
      simp [evalExpr, ha, Val.truthy]
    simpa [parserWsCond] using key _ _ hlt
  simp [evalCond, hand, Val.truthy]

theorem json_ws_cond_false_nonws (env : Env) (m : Mem) (i n : Nat) (x : Int)
    (h_i : env "i" = some (.int (i : Int)))
    (h_n : env "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hin : i < n)
    (h_load : evalExpr env m parserWsLoad = .ok (.int x))
    (h_ws : ¬ isWhitespace x) :
    evalCond env m parserWsCond = .ok false := by
  have hlt : evalExpr env m (.cmp .lt (.var "i" .u64) (.var "n" .u64)) = .ok (.int 1) := by
    simp [evalExpr, h_i, h_n, Val.compare, Ty.interpret, Ty.isSigned, Ty.bitWidth,
      Val.normalize, Expr.ty]
    change (i : Int) % (2 ^ 64 : Int) < (n : Int) % (2 ^ 64 : Int)
    rw [nat_mod_2_64 i hi, nat_mod_2_64 n hn]
    exact_mod_cast hin
  have hws : evalExpr env m (isWsExpr parserWsLoad) = .ok (.int 0) := by
    rw [json_test_eval env m x h_load, ite_eq_right h_ws]
  have hand : evalExpr env m parserWsCond = .ok (.int 0) := by
    have key : ∀ (a b : Expr), evalExpr env m a = .ok (.int 1) →
        evalExpr env m b = .ok (.int 0) →
        evalExpr env m (.andThen a b) = .ok (.int 0) := by
      intro a b ha hb
      simp [evalExpr, ha, hb, Val.truthy]
    simpa [parserWsCond] using key _ _ hlt hws
  simp [evalCond, hand, Val.truthy]

theorem json_ws_cond_true_split (env : Env) (m : Mem) (i n : Nat) (x : Int)
    (h_i : env "i" = some (.int (i : Int)))
    (h_n : env "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64)
    (h_load : evalExpr env m parserWsLoad = .ok (.int x))
    (h_cond : evalCond env m parserWsCond = .ok true) :
    i < n ∧ isWhitespace x := by
  have hin : i < n := by
    by_cases h : i < n
    · exact h
    · exfalso
      have hf := json_ws_cond_false_lt env m i n h_i h_n hi hn h
      rw [hf] at h_cond
      simp at h_cond
  refine ⟨hin, ?_⟩
  by_cases hws : isWhitespace x
  · exact hws
  · exfalso
    have hf := json_ws_cond_false_nonws env m i n x h_i h_n hi hn hin h_load hws
    rw [hf] at h_cond
    simp at h_cond

theorem json_ws_cond_false_split (env : Env) (m : Mem) (i n : Nat) (x : Int)
    (h_i : env "i" = some (.int (i : Int)))
    (h_n : env "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hin : i < n)
    (h_load : evalExpr env m parserWsLoad = .ok (.int x))
    (h_cond : evalCond env m parserWsCond = .ok false) :
    ¬ isWhitespace x := by
  intro hws
  have ht := json_ws_cond_true env m i n x h_i h_n hi hn hin h_load hws
  rw [ht] at h_cond
  simp at h_cond

theorem ws_stop_unique {m : Mem} {db : Block} {do' : Offset} {n i k : Nat}
    (hi : i ≤ n) (hpi : wsPrefix m db do' 0 i) (hsi : i = n ∨ wsNonWs m db do' i)
    (hk : k + 4 ≤ n) (hpk : wsPrefix m db do' 0 k) (hnk : wsNonWs m db do' k) :
    k = i := by
  rcases Nat.lt_trichotomy k i with hlt | heq | hgt
  · obtain ⟨x, hx, hwx⟩ := hpi k (Nat.zero_le k) hlt
    obtain ⟨y, hy, hwy⟩ := hnk
    have hxy : x = y := by
      have h1 : (Val.int x : Val) = .int y := by simpa using hx.symm.trans hy
      injection h1
    exact absurd (hxy ▸ hwx) hwy
  · exact heq
  · obtain ⟨x, hx, hwx⟩ := hpk i (Nat.zero_le i) hgt
    rcases hsi with hdec | hnw
    · omega
    · obtain ⟨y, hy, hwy⟩ := hnw
      have hxy : x = y := by
        have h1 : (Val.int x : Val) = .int y := by simpa using hx.symm.trans hy
        injection h1
      exact absurd (hxy ▸ hwx) hwy

theorem json_inc (db tb : Block) (do' to' : Offset) (i n cap : Nat) (m : Mem)
    (hi1 : i + 1 < 2 ^ 64) :
    evalExpr (jsonLoopEnv db tb do' to' i n cap) m
      (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64) = .ok (.int (i + 1)) := by
  simp [evalExpr, jsonLoopEnv_i, Val.arith, Val.ofSigned, Ty.isSigned, Ty.bitWidth,
    Ty.interpret, Val.normalize]
  change ((i + 1 : Nat) : Int) % (2 ^ 64 : Int) = ((i + 1 : Nat) : Int)
  rw [nat_mod_2_64 (i + 1) hi1]

theorem json_limit_cond_gt (db tb : Block) (do' to' : Offset) (i n cap : Nat) (m : Mem)
    (hn : n < 2 ^ 64) (h : 8 < n) :
    evalCond (jsonLoopEnv db tb do' to' i n cap) m parserLimitCond = .ok true := by
  have hcmp : evalExpr (jsonLoopEnv db tb do' to' i n cap) m parserLimitCond = .ok (.int 1) := by
    simp [evalExpr, parserLimitCond, jsonLoopEnv_n, Val.compare, Ty.interpret, Ty.isSigned,
      Ty.bitWidth, Val.normalize, Expr.ty]
    change ((8 : Nat) : Int) % (2 ^ 64 : Int) < ((n : Nat) : Int) % (2 ^ 64 : Int)
    rw [nat_mod_2_64 8 (by decide), nat_mod_2_64 n hn]
    exact_mod_cast h
  simp [evalCond, hcmp, Val.truthy]

theorem json_limit_cond_le (db tb : Block) (do' to' : Offset) (i n cap : Nat) (m : Mem)
    (hn : n < 2 ^ 64) (h : ¬ 8 < n) :
    evalCond (jsonLoopEnv db tb do' to' i n cap) m parserLimitCond = .ok false := by
  have hcmp : evalExpr (jsonLoopEnv db tb do' to' i n cap) m parserLimitCond = .ok (.int 0) := by
    simp [evalExpr, parserLimitCond, jsonLoopEnv_n, Val.compare, Ty.interpret, Ty.isSigned,
      Ty.bitWidth, Val.normalize, Expr.ty]
    change ((n : Nat) : Int) % (2 ^ 64 : Int) ≤ ((8 : Nat) : Int) % (2 ^ 64 : Int)
    rw [nat_mod_2_64 8 (by decide), nat_mod_2_64 n hn]
    exact_mod_cast Nat.le_of_not_lt h
  simp [evalCond, hcmp, Val.truthy]

theorem json_cap_cond_lt (db tb : Block) (do' to' : Offset) (i n cap : Nat) (m : Mem)
    (hc : cap < 2 ^ 64) (h : cap < 3) :
    evalCond (jsonLoopEnv db tb do' to' i n cap) m parserCapCond = .ok true := by
  have hcmp : evalExpr (jsonLoopEnv db tb do' to' i n cap) m parserCapCond = .ok (.int 1) := by
    simp [evalExpr, parserCapCond, jsonLoopEnv_cap, Val.compare, Ty.interpret, Ty.isSigned,
      Ty.bitWidth, Val.normalize, Expr.ty]
    change ((cap : Nat) : Int) % (2 ^ 64 : Int) < ((3 : Nat) : Int) % (2 ^ 64 : Int)
    rw [nat_mod_2_64 cap hc, nat_mod_2_64 3 (by decide)]
    exact_mod_cast h
  simp [evalCond, hcmp, Val.truthy]

theorem json_cap_cond_ge (db tb : Block) (do' to' : Offset) (i n cap : Nat) (m : Mem)
    (hc : cap < 2 ^ 64) (h : ¬ cap < 3) :
    evalCond (jsonLoopEnv db tb do' to' i n cap) m parserCapCond = .ok false := by
  have hcmp : evalExpr (jsonLoopEnv db tb do' to' i n cap) m parserCapCond = .ok (.int 0) := by
    simp [evalExpr, parserCapCond, jsonLoopEnv_cap, Val.compare, Ty.interpret, Ty.isSigned,
      Ty.bitWidth, Val.normalize, Expr.ty]
    change ((3 : Nat) : Int) % (2 ^ 64 : Int) ≤ ((cap : Nat) : Int) % (2 ^ 64 : Int)
    rw [nat_mod_2_64 cap hc, nat_mod_2_64 3 (by decide)]
    exact_mod_cast Nat.le_of_not_lt h
  simp [evalCond, hcmp, Val.truthy]

private theorem json_byte_eval (env : Env) (m : Mem) (blk : Alloc) (db : Block)
    (do' : Offset) (i j c : Nat) (x : Int)
    (h_blk : m.blocks db = some blk)
    (h_data : env "data" = some (.ptr db do'))
    (h_i : env "i" = some (.int (i : Int)))
    (hij : i + j < 2 ^ 64)
    (hin : do' + (i + j) + 1 ≤ blk.size)
    (h_load : m.load .u8 db (do' + (i + j)) = .ok (.int x)) :
    evalExpr env m (parserNullByte j c) =
      .ok (.int (if decide (x = (c : Int)) then 1 else 0)) := by
  have hidx : evalExpr env m (.arith .add (.var "i" .u64) (.const (.int (j : Int)) .u64) .u64)
      = .ok (.int ((i + j : Nat) : Int)) := by
    simp [evalExpr, h_i, Val.arith, Val.ofSigned, Ty.isSigned, Ty.bitWidth, Ty.interpret,
      Val.normalize]
    have hcast : ((i : Int) + (j : Int)) = ((i + j : Nat) : Int) := by omega
    rw [hcast]
    exact nat_mod_2_64 (i + j) hij
  have hint : Ty.interpret .u64 ((i + j : Nat) : Int) = ((i + j : Nat) : Int) := by
    simp [Ty.interpret, Ty.isSigned, Val.normalize]
    exact nat_mod_2_64 (i + j) hij
  have harr : evalExpr env m (.var "data" (.ptr .u8)) = .ok (.ptr db do') := by
    simp [evalExpr, h_data]
  have hin' : do' + (i + j) * Ty.sizeOf .u8 ≤ blk.size := by
    have h1 : do' + (i + j) ≤ blk.size := Nat.le_of_succ_le hin
    simpa [Ty.sizeOf, Nat.mul_one] using h1
  have haddr := evalAddr_index_scale env m (.var "data" (.ptr .u8))
    (.arith .add (.var "i" .u64) (.const (.int (j : Int)) .u64) .u64) .u8 db do' (i + j) blk
    harr hidx hint h_blk hin'
  simp [parserNullByte, evalExpr, haddr, Chunk.ofTy?, h_load, Val.compare]

private theorem json_andThen_chain5 (env : Env) (m : Mem) (a b c d e : Expr)
    (wa wb wc wd we : Int)
    (ha : evalExpr env m a = .ok (.int wa))
    (hb : evalExpr env m b = .ok (.int wb))
    (hc : evalExpr env m c = .ok (.int wc))
    (hd : evalExpr env m d = .ok (.int wd))
    (he : evalExpr env m e = .ok (.int we)) :
    evalExpr env m (.andThen a (.andThen b (.andThen c (.andThen d e)))) =
      .ok (.int (if wa ≠ 0 ∧ wb ≠ 0 ∧ wc ≠ 0 ∧ wd ≠ 0 ∧ we ≠ 0 then 1 else 0)) := by
  by_cases h0 : wa = 0 <;> by_cases h1 : wb = 0 <;> by_cases h2 : wc = 0 <;>
    by_cases h3 : wd = 0 <;> by_cases h4 : we = 0 <;>
    simp [evalExpr, ha, hb, hc, hd, he, Val.truthy, h0, h1, h2, h3, h4]

private theorem eval_cmp_le_ok {env : Env} {m : Mem} {a b : Expr} {wa wb : Int}
    (ha : evalExpr env m a = .ok (.int wa))
    (hb : evalExpr env m b = .ok (.int wb))
    (h : Ty.interpret a.ty wa ≤ Ty.interpret a.ty wb) :
    evalExpr env m (.cmp .le a b) = .ok (.int 1) := by
  rw [show evalExpr env m (.cmp .le a b) = (match evalExpr env m a with
      | .error f => .error f
      | .ok va => match evalExpr env m b with
        | .error f => .error f
        | .ok vb => Val.compare a.ty .le va vb) from rfl]
  rw [ha, hb]
  simp [Val.compare, h]

private theorem eval_cmp_le_zero {env : Env} {m : Mem} {a b : Expr} {wa wb : Int}
    (ha : evalExpr env m a = .ok (.int wa))
    (hb : evalExpr env m b = .ok (.int wb))
    (h : ¬ Ty.interpret a.ty wa ≤ Ty.interpret a.ty wb) :
    evalExpr env m (.cmp .le a b) = .ok (.int 0) := by
  rw [show evalExpr env m (.cmp .le a b) = (match evalExpr env m a with
      | .error f => .error f
      | .ok va => match evalExpr env m b with
        | .error f => .error f
        | .ok vb => Val.compare a.ty .le va vb) from rfl]
  rw [ha, hb]
  simp [Val.compare, h]

theorem json_null_cond_true (db tb : Block) (do' to' : Offset) (i n cap : Nat) (m : Mem)
    (blk : Alloc) (h_blk : m.blocks db = some blk) (hinb : m.inBounds db do' n = true)
    (hn : n < 2 ^ 64) (hread : wsReadable m db do' n) (hi : i ≤ n)
    (hk : i + 4 ≤ n) (hnull : jsonNullAt m db do' i) :
    evalCond (jsonLoopEnv db tb do' to' i n cap) m parserNullCond = .ok true := by
  have hdata := jsonLoopEnv_data db tb do' to' i n cap
  have hsize : do' + n ≤ blk.size := by simpa [Mem.inBounds, h_blk] using hinb
  have hi4 : i + 4 < 2 ^ 64 := by omega
  have harith : evalExpr (jsonLoopEnv db tb do' to' i n cap) m
      (.arith .add (.var "i" .u64) (.const (.int 4) .u64) .u64) =
      .ok (.int ((i + 4 : Nat) : Int)) := by
    simp [evalExpr, jsonLoopEnv_i, Val.arith, Val.ofSigned, Ty.isSigned, Ty.bitWidth,
      Ty.interpret, Val.normalize]
    have hcast : ((i : Int) + 4) = ((i + 4 : Nat) : Int) := by omega
    rw [hcast]
    exact nat_mod_2_64 (i + 4) hi4
  have hn_eval : evalExpr (jsonLoopEnv db tb do' to' i n cap) m (.var "n" .u64) =
      .ok (.int (n : Int)) := by
    simp [evalExpr, jsonLoopEnv_n]
  have hle : evalExpr (jsonLoopEnv db tb do' to' i n cap) m
      (.cmp .le (.arith .add (.var "i" .u64) (.const (.int 4) .u64) .u64) (.var "n" .u64)) =
      .ok (.int 1) := by
    refine eval_cmp_le_ok harith hn_eval ?_
    have h1 : Ty.interpret .u64 ((i + 4 : Nat) : Int) = ((i + 4 : Nat) : Int) := by
      simp [Ty.interpret, Ty.isSigned, Val.normalize]
      exact nat_mod_2_64 (i + 4) hi4
    have h2 : Ty.interpret .u64 ((n : Nat) : Int) = ((n : Nat) : Int) := by
      simp [Ty.interpret, Ty.isSigned, Val.normalize]
      exact nat_mod_2_64 n hn
    change Ty.interpret .u64 ((i + 4 : Nat) : Int) ≤ Ty.interpret .u64 ((n : Nat) : Int)
    rw [h1, h2]
    exact_mod_cast hk
  have hb0 : evalExpr (jsonLoopEnv db tb do' to' i n cap) m (parserNullByte 0 110) =
      .ok (.int 1) := by
    have hij : i + 0 < 2 ^ 64 := by omega
    have hin : do' + (i + 0) + 1 ≤ blk.size := by
      have h1 : i + 0 + 1 ≤ n := by omega
      exact Nat.le_trans (Nat.add_le_add_left h1 do') hsize
    have h := json_byte_eval (jsonLoopEnv db tb do' to' i n cap) m blk db do' i 0 110 110
      h_blk hdata (jsonLoopEnv_i db tb do' to' i n cap) hij hin hnull.1
    simpa using h
  have hb1 : evalExpr (jsonLoopEnv db tb do' to' i n cap) m (parserNullByte 1 117) =
      .ok (.int 1) := by
    have hij : i + 1 < 2 ^ 64 := by omega
    have hin : do' + (i + 1) + 1 ≤ blk.size := by
      have h1 : i + 1 + 1 ≤ n := by omega
      exact Nat.le_trans (Nat.add_le_add_left h1 do') hsize
    have h := json_byte_eval (jsonLoopEnv db tb do' to' i n cap) m blk db do' i 1 117 117
      h_blk hdata (jsonLoopEnv_i db tb do' to' i n cap) hij hin hnull.2.1
    simpa using h
  have hb2 : evalExpr (jsonLoopEnv db tb do' to' i n cap) m (parserNullByte 2 108) =
      .ok (.int 1) := by
    have hij : i + 2 < 2 ^ 64 := by omega
    have hin : do' + (i + 2) + 1 ≤ blk.size := by
      have h1 : i + 2 + 1 ≤ n := by omega
      exact Nat.le_trans (Nat.add_le_add_left h1 do') hsize
    have h := json_byte_eval (jsonLoopEnv db tb do' to' i n cap) m blk db do' i 2 108 108
      h_blk hdata (jsonLoopEnv_i db tb do' to' i n cap) hij hin hnull.2.2.1
    simpa using h
  have hb3 : evalExpr (jsonLoopEnv db tb do' to' i n cap) m (parserNullByte 3 108) =
      .ok (.int 1) := by
    have hij : i + 3 < 2 ^ 64 := by omega
    have hin : do' + (i + 3) + 1 ≤ blk.size := by
      have h1 : i + 3 + 1 ≤ n := by omega
      exact Nat.le_trans (Nat.add_le_add_left h1 do') hsize
    have h := json_byte_eval (jsonLoopEnv db tb do' to' i n cap) m blk db do' i 3 108 108
      h_blk hdata (jsonLoopEnv_i db tb do' to' i n cap) hij hin hnull.2.2.2
    simpa using h
  have hchain := json_andThen_chain5 (env := jsonLoopEnv db tb do' to' i n cap) (m := m)
    (.cmp .le (.arith .add (.var "i" .u64) (.const (.int 4) .u64) .u64) (.var "n" .u64))
    (parserNullByte 0 110) (parserNullByte 1 117) (parserNullByte 2 108)
    (parserNullByte 3 108) (wa := 1) (wb := 1) (wc := 1) (wd := 1) (we := 1)
    hle hb0 hb1 hb2 hb3
  unfold parserNullCond evalCond
  rw [hchain]
  simp [Val.truthy]

theorem json_null_cond_false (db tb : Block) (do' to' : Offset) (i n cap : Nat) (m : Mem)
    (blk : Alloc) (h_blk : m.blocks db = some blk) (hinb : m.inBounds db do' n = true)
    (hn : n < 2 ^ 64) (hread : wsReadable m db do' n) (hi : i ≤ n)
    (hi4 : i + 4 < 2 ^ 64)
    (h : ¬ (i + 4 ≤ n ∧ jsonNullAt m db do' i)) :
    evalCond (jsonLoopEnv db tb do' to' i n cap) m parserNullCond = .ok false := by
  have hdata := jsonLoopEnv_data db tb do' to' i n cap
  have hsize : do' + n ≤ blk.size := by simpa [Mem.inBounds, h_blk] using hinb
  have harith : evalExpr (jsonLoopEnv db tb do' to' i n cap) m
      (.arith .add (.var "i" .u64) (.const (.int 4) .u64) .u64) =
      .ok (.int ((i + 4 : Nat) : Int)) := by
    simp [evalExpr, jsonLoopEnv_i, Val.arith, Val.ofSigned, Ty.isSigned, Ty.bitWidth,
      Ty.interpret, Val.normalize]
    have hcast : ((i : Int) + 4) = ((i + 4 : Nat) : Int) := by omega
    rw [hcast]
    exact nat_mod_2_64 (i + 4) hi4
  by_cases hle : i + 4 ≤ n
  · obtain ⟨x0, hx0⟩ := hread i (by omega)
    obtain ⟨x1, hx1⟩ := hread (i + 1) (by omega)
    obtain ⟨x2, hx2⟩ := hread (i + 2) (by omega)
    obtain ⟨x3, hx3⟩ := hread (i + 3) (by omega)
    have hn_eval : evalExpr (jsonLoopEnv db tb do' to' i n cap) m (.var "n" .u64) =
        .ok (.int (n : Int)) := by
      simp [evalExpr, jsonLoopEnv_n]
    have hleok : evalExpr (jsonLoopEnv db tb do' to' i n cap) m
        (.cmp .le (.arith .add (.var "i" .u64) (.const (.int 4) .u64) .u64) (.var "n" .u64)) =
        .ok (.int 1) := by
      refine eval_cmp_le_ok harith hn_eval ?_
      have h1 : Ty.interpret .u64 ((i + 4 : Nat) : Int) = ((i + 4 : Nat) : Int) := by
        simp [Ty.interpret, Ty.isSigned, Val.normalize]
        exact nat_mod_2_64 (i + 4) hi4
      have h2 : Ty.interpret .u64 ((n : Nat) : Int) = ((n : Nat) : Int) := by
        simp [Ty.interpret, Ty.isSigned, Val.normalize]
        exact nat_mod_2_64 n hn
      change Ty.interpret .u64 ((i + 4 : Nat) : Int) ≤ Ty.interpret .u64 ((n : Nat) : Int)
      rw [h1, h2]
      exact_mod_cast hle
    have hb0 : evalExpr (jsonLoopEnv db tb do' to' i n cap) m (parserNullByte 0 110) =
        .ok (.int (if decide (x0 = (110 : Int)) then 1 else 0)) := by
      have hij : i + 0 < 2 ^ 64 := by omega
      have hin : do' + (i + 0) + 1 ≤ blk.size := by
        have h1 : i + 0 + 1 ≤ n := by omega
        exact Nat.le_trans (Nat.add_le_add_left h1 do') hsize
      exact json_byte_eval (jsonLoopEnv db tb do' to' i n cap) m blk db do' i 0 110 x0
        h_blk hdata (jsonLoopEnv_i db tb do' to' i n cap) hij hin hx0
    have hb1 : evalExpr (jsonLoopEnv db tb do' to' i n cap) m (parserNullByte 1 117) =
        .ok (.int (if decide (x1 = (117 : Int)) then 1 else 0)) := by
      have hij : i + 1 < 2 ^ 64 := by omega
      have hin : do' + (i + 1) + 1 ≤ blk.size := by
        have h1 : i + 1 + 1 ≤ n := by omega
        exact Nat.le_trans (Nat.add_le_add_left h1 do') hsize
      exact json_byte_eval (jsonLoopEnv db tb do' to' i n cap) m blk db do' i 1 117 x1
        h_blk hdata (jsonLoopEnv_i db tb do' to' i n cap) hij hin hx1
    have hb2 : evalExpr (jsonLoopEnv db tb do' to' i n cap) m (parserNullByte 2 108) =
        .ok (.int (if decide (x2 = (108 : Int)) then 1 else 0)) := by
      have hij : i + 2 < 2 ^ 64 := by omega
      have hin : do' + (i + 2) + 1 ≤ blk.size := by
        have h1 : i + 2 + 1 ≤ n := by omega
        exact Nat.le_trans (Nat.add_le_add_left h1 do') hsize
      exact json_byte_eval (jsonLoopEnv db tb do' to' i n cap) m blk db do' i 2 108 x2
        h_blk hdata (jsonLoopEnv_i db tb do' to' i n cap) hij hin hx2
    have hb3 : evalExpr (jsonLoopEnv db tb do' to' i n cap) m (parserNullByte 3 108) =
        .ok (.int (if decide (x3 = (108 : Int)) then 1 else 0)) := by
      have hij : i + 3 < 2 ^ 64 := by omega
      have hin : do' + (i + 3) + 1 ≤ blk.size := by
        have h1 : i + 3 + 1 ≤ n := by omega
        exact Nat.le_trans (Nat.add_le_add_left h1 do') hsize
      exact json_byte_eval (jsonLoopEnv db tb do' to' i n cap) m blk db do' i 3 108 x3
        h_blk hdata (jsonLoopEnv_i db tb do' to' i n cap) hij hin hx3
    have hnotall : ¬ (((1 : Int) ≠ 0) ∧ (if decide (x0 = (110 : Int)) then (1 : Int) else 0) ≠ 0 ∧
        (if decide (x1 = (117 : Int)) then (1 : Int) else 0) ≠ 0 ∧
        (if decide (x2 = (108 : Int)) then (1 : Int) else 0) ≠ 0 ∧
        (if decide (x3 = (108 : Int)) then (1 : Int) else 0) ≠ 0) := by
      intro ⟨_, p0, p1, p2, p3⟩
      have e0 : x0 = 110 := by
        by_cases hne : x0 = 110
        · exact hne
        · simp [hne] at p0
      have e1 : x1 = 117 := by
        by_cases hne : x1 = 117
        · exact hne
        · simp [hne] at p1
      have e2 : x2 = 108 := by
        by_cases hne : x2 = 108
        · exact hne
        · simp [hne] at p2
      have e3 : x3 = 108 := by
        by_cases hne : x3 = 108
        · exact hne
        · simp [hne] at p3
      have j0 : m.load .u8 db (do' + i) = .ok (.int 110) := by
        rw [← e0]; exact hx0
      have j1 : m.load .u8 db (do' + i + 1) = .ok (.int 117) := by
        rw [← e1]; exact hx1
      have j2 : m.load .u8 db (do' + i + 2) = .ok (.int 108) := by
        rw [← e2]; exact hx2
      have j3 : m.load .u8 db (do' + i + 3) = .ok (.int 108) := by
        rw [← e3]; exact hx3
      exact h ⟨hle, j0, j1, j2, j3⟩
    have hchain := json_andThen_chain5 (env := jsonLoopEnv db tb do' to' i n cap) (m := m)
      (.cmp .le (.arith .add (.var "i" .u64) (.const (.int 4) .u64) .u64) (.var "n" .u64))
      (parserNullByte 0 110) (parserNullByte 1 117) (parserNullByte 2 108)
      (parserNullByte 3 108) (wa := 1) (wb := if decide (x0 = (110 : Int)) then 1 else 0)
      (wc := if decide (x1 = (117 : Int)) then 1 else 0)
      (wd := if decide (x2 = (108 : Int)) then 1 else 0)
      (we := if decide (x3 = (108 : Int)) then 1 else 0) hleok hb0 hb1 hb2 hb3
    unfold parserNullCond evalCond
    rw [hchain]
    dsimp only
    have hc0 : (if (((1 : Int) ≠ 0) ∧ (if decide (x0 = (110 : Int)) then (1 : Int) else 0) ≠ 0 ∧
        (if decide (x1 = (117 : Int)) then (1 : Int) else 0) ≠ 0 ∧
        (if decide (x2 = (108 : Int)) then (1 : Int) else 0) ≠ 0 ∧
        (if decide (x3 = (108 : Int)) then (1 : Int) else 0) ≠ 0)
        then (1 : Int) else 0) = 0 := by
      by_cases hc : (((1 : Int) ≠ 0) ∧ (if decide (x0 = (110 : Int)) then (1 : Int) else 0) ≠ 0 ∧
        (if decide (x1 = (117 : Int)) then (1 : Int) else 0) ≠ 0 ∧
        (if decide (x2 = (108 : Int)) then (1 : Int) else 0) ≠ 0 ∧
        (if decide (x3 = (108 : Int)) then (1 : Int) else 0) ≠ 0)
      · exact absurd hc hnotall
      · exact if_neg hc
    have hkey := congrArg (fun z : Int => (Val.int z : Val).truthy) hc0
    rw [show (Val.int (0 : Int) : Val).truthy = .ok false from rfl] at hkey
    exact hkey
  · have hn_eval : evalExpr (jsonLoopEnv db tb do' to' i n cap) m (.var "n" .u64) =
        .ok (.int (n : Int)) := by
      simp [evalExpr, jsonLoopEnv_n]
    have hlefalse : evalExpr (jsonLoopEnv db tb do' to' i n cap) m
        (.cmp .le (.arith .add (.var "i" .u64) (.const (.int 4) .u64) .u64) (.var "n" .u64)) =
        .ok (.int 0) := by
      refine eval_cmp_le_zero harith hn_eval ?_
      have h1 : Ty.interpret .u64 ((i + 4 : Nat) : Int) = ((i + 4 : Nat) : Int) := by
        simp [Ty.interpret, Ty.isSigned, Val.normalize]
        exact nat_mod_2_64 (i + 4) hi4
      have h2 : Ty.interpret .u64 ((n : Nat) : Int) = ((n : Nat) : Int) := by
        simp [Ty.interpret, Ty.isSigned, Val.normalize]
        exact nat_mod_2_64 n hn
      change ¬ Ty.interpret .u64 ((i + 4 : Nat) : Int) ≤ Ty.interpret .u64 ((n : Nat) : Int)
      rw [h1, h2]
      intro hc
      exact hle (by exact_mod_cast hc)
    have key : ∀ (a b : Expr), evalExpr (jsonLoopEnv db tb do' to' i n cap) m a = .ok (.int 0) →
        evalExpr (jsonLoopEnv db tb do' to' i n cap) m (.andThen a b) = .ok (.int 0) := by
      intro a b ha
      simp [evalExpr, ha, Val.truthy]
    have hand : evalExpr (jsonLoopEnv db tb do' to' i n cap) m parserNullCond = .ok (.int 0) := by
      unfold parserNullCond
      exact key _ _ hlefalse
    unfold evalCond
    rw [hand]
    simp [Val.truthy]

theorem json_store_word (db tb : Block) (do' to' : Offset) (i n cap q w : Nat) (m : Mem)
    (blk : Alloc) (hblk : m.blocks tb = some blk)
    (hin : to' + 8 * q + 8 ≤ blk.size) (hq : q < 2 ^ 64) (hal : to' % 8 = 0)
    (hw : blk.canWrite (to' + 8 * q) 8 = true) (h1 : (w : Int) < 2 ^ 64) :
    storeLValue (jsonLoopEnv db tb do' to' i n cap) m (parserTapeIdx q) (.int (w : Int)) =
      .ok (storedU64 m blk tb (to' + 8 * q) (w : Int)) := by
  have htape : evalExpr (jsonLoopEnv db tb do' to' i n cap) m (.var "tape" (.ptr .u64)) =
      .ok (.ptr tb to') := by
    simp [evalExpr, jsonLoopEnv_tape]
  have hidx : evalExpr (jsonLoopEnv db tb do' to' i n cap) m (.const (.int (q : Int)) .u64) =
      .ok (.int (q : Int)) := by
    simp [evalExpr]
  have hint : Ty.interpret .u64 (q : Int) = (q : Int) := by
    simp [Ty.interpret, Ty.isSigned, Val.normalize]
    exact nat_mod_2_64 q hq
  have hin' : to' + q * Ty.sizeOf .u64 ≤ blk.size := by
    have h1 : to' + 8 * q ≤ blk.size := Nat.le_trans (Nat.le_add_right (to' + 8 * q) 8) hin
    have hq8 : q * 8 = 8 * q := Nat.mul_comm q 8
    simpa [Ty.sizeOf, Nat.mul_one, hq8] using h1
  have haddr : evalAddr (jsonLoopEnv db tb do' to' i n cap) m
      (LValue.index (.var "tape" (.ptr .u64)) (.const (.int (q : Int)) .u64) .u64) =
      .ok (tb, to' + 8 * q) := by
    have h := evalAddr_index_scale (jsonLoopEnv db tb do' to' i n cap) m
      (.var "tape" (.ptr .u64)) (.const (.int (q : Int)) .u64) .u64 tb to' q blk
      htape hidx hint hblk hin'
    have hq8 : to' + q * Ty.sizeOf .u64 = to' + 8 * q := by
      rw [show Ty.sizeOf .u64 = 8 from rfl, Nat.mul_comm q 8]
    rw [hq8] at h
    exact h
  have hal' : (to' + 8 * q) % 8 = 0 := by
    have h8 : (8 * q) % 8 = 0 := by omega
    rw [Nat.add_mod, hal, h8]
  simp [storeLValue, parserTapeIdx, haddr, LValue.ty, Chunk.ofTy?,
    storeU64_eq_stored hblk hin hal' hw]

private theorem jsonFrame_refl (m : Mem) (tb : Block) (to' : Offset) (len : Nat) :
    jsonFrame m m tb to' len :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem jsonFrame_store {m m' : Mem} {blk : Alloc} {tb : Block} {to' o : Offset}
    {len : Nat} {w : Int}
    (hframe : jsonFrame m m' tb to' len) (hblk : m'.blocks tb = some blk)
    (ho : to' ≤ o ∧ o + 8 ≤ to' + len) :
    jsonFrame m (storedU64 m' blk tb o w) tb to' len := by
  refine ⟨?_, ?_⟩
  · intro b hb
    show (if b = tb then some (blk.writeRange o (Chunk.encode .u64 (.int w))) else m'.blocks b) =
      m.blocks b
    rw [if_neg hb]
    exact hframe.1 b hb
  · intro j hj
    rw [storedU64_cell_same_out hblk ?_]
    exact hframe.2 j hj
    intro hmem
    obtain ⟨ho1, ho2⟩ := ho
    obtain ⟨hm1, hm2⟩ := hmem
    exact hj ⟨Nat.le_trans ho1 hm1, Nat.lt_of_lt_of_le hm2 ho2⟩

/-! ## Record word, token decode, and object extent -/

theorem json_record_word_form (k : Nat) :
    encodeRecord .null k (k + 4) = 6 + k * 16 + (k + 4) * 2 ^ 34 := by
  simp [encodeRecord, kindTag]

theorem decodeRecord_encodeRecord_null {k : Nat} (hk : k + 4 < 2 ^ 30) :
    decodeRecord (encodeRecord .null k (k + 4)) = some ⟨.null, k, k + 4⟩ := by
  exact decodeRecord_encodeRecord .null (by omega) hk

theorem json_tape_extent (k : Nat) :
    (Json.Abi.encodeTape okHeader [⟨.null, k, k + 4⟩]).length = 24 := by
  rw [Json.Abi.encodeTape_length]
  simp

theorem json_tape_decode (k : Nat) (hk : k + 4 < 2 ^ 30) :
    Json.Abi.decodeTape (Json.Abi.encodeTape okHeader [⟨.null, k, k + 4⟩]) =
      some ⟨.ok, none, [⟨.null, k, k + 4⟩]⟩ := by
  have hwf : Json.Abi.WellFormed okHeader [⟨.null, k, k + 4⟩] := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [okHeader]
    · intro r hr
      simp [okHeader] at hr
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl
      refine ⟨?_, ?_⟩
      · show k < 2 ^ 30
        omega
      · show k + 4 < 2 ^ 30
        exact hk
  have h := Json.Abi.decodeTape_encodeTape okHeader [⟨.null, k, k + 4⟩] hwf
  simpa [okHeader, Json.Abi.Header.observation] using h

theorem okHeader_wellFormed : Json.Abi.HeaderWellFormed okHeader := by
  refine ⟨?_, ?_⟩
  · simp [okHeader]
  · intro r hr
    simp [okHeader] at hr

private theorem val_u64_add_int {a b : Int} (ha0 : 0 ≤ a) (ha : a < 2 ^ 64)
    (hb0 : 0 ≤ b) (hb : b < 2 ^ 64) (hs : a + b < 2 ^ 64) :
    Val.arith .u64 .add (.int a) (.int b) = .ok (.int (a + b)) := by
  have hra : a % 18446744073709551616 = a := Int.emod_eq_of_lt ha0 ha
  have hrb : b % 18446744073709551616 = b := Int.emod_eq_of_lt hb0 hb
  simp [Val.arith, Val.ofSigned, Ty.isSigned, Ty.bitWidth, Ty.interpret, Val.normalize, hra, hrb]
  exact Int.emod_eq_of_lt (by omega) hs

private theorem val_u64_mul_int {a b : Int} (ha0 : 0 ≤ a) (ha : a < 2 ^ 64)
    (hb0 : 0 ≤ b) (hb : b < 2 ^ 64) (hs : a * b < 2 ^ 64) :
    Val.arith .u64 .mul (.int a) (.int b) = .ok (.int (a * b)) := by
  have hra : a % 18446744073709551616 = a := Int.emod_eq_of_lt ha0 ha
  have hrb : b % 18446744073709551616 = b := Int.emod_eq_of_lt hb0 hb
  simp [Val.arith, Val.ofSigned, Ty.isSigned, Ty.bitWidth, Ty.interpret, Val.normalize, hra, hrb]
  exact Int.emod_eq_of_lt (Int.mul_nonneg ha0 hb0) hs

private theorem eval_arith_add_ok {env : Env} {m : Mem} {a b : Expr} {wa wb : Int}
    (ha : evalExpr env m a = .ok (.int wa))
    (hb : evalExpr env m b = .ok (.int wb))
    (h : Val.arith .u64 .add (.int wa) (.int wb) = .ok (.int (wa + wb))) :
    evalExpr env m (.arith .add a b .u64) = .ok (.int (wa + wb)) := by
  rw [show evalExpr env m (.arith .add a b .u64) = (match evalExpr env m a with
      | .error f => .error f
      | .ok va => match evalExpr env m b with
        | .error f => .error f
        | .ok vb => Val.arith .u64 .add va vb) from rfl]
  rw [ha, hb]
  exact h

private theorem eval_arith_mul_ok {env : Env} {m : Mem} {a b : Expr} {wa wb : Int}
    (ha : evalExpr env m a = .ok (.int wa))
    (hb : evalExpr env m b = .ok (.int wb))
    (h : Val.arith .u64 .mul (.int wa) (.int wb) = .ok (.int (wa * wb))) :
    evalExpr env m (.arith .mul a b .u64) = .ok (.int (wa * wb)) := by
  rw [show evalExpr env m (.arith .mul a b .u64) = (match evalExpr env m a with
      | .error f => .error f
      | .ok va => match evalExpr env m b with
        | .error f => .error f
        | .ok vb => Val.arith .u64 .mul va vb) from rfl]
  rw [ha, hb]
  exact h

private theorem json_record_word_eval (db tb : Block) (do' to' : Offset) (i n cap : Nat)
    (m : Mem) (hi : i ≤ 8) :
    evalExpr (jsonLoopEnv db tb do' to' i n cap) m parserRecordWord =
      .ok (.int ((6 + i * 16 + (i + 4) * 2 ^ 34 : Nat) : Int)) := by
  have hi0 : (0 : Int) ≤ (i : Int) := Int.natCast_nonneg i
  have hi64 : (i : Int) < 2 ^ 64 := by exact_mod_cast (show i < 2 ^ 64 by omega)
  have hvar : evalExpr (jsonLoopEnv db tb do' to' i n cap) m (.var "i" .u64) = .ok (.int (i : Int)) := by
    simp [evalExpr, jsonLoopEnv_i]
  have hc6 : evalExpr (jsonLoopEnv db tb do' to' i n cap) m (.const (.int 6) .u64) = .ok (.int 6) := by
    simp [evalExpr]
  have hc4 : evalExpr (jsonLoopEnv db tb do' to' i n cap) m (.const (.int 4) .u64) = .ok (.int 4) := by
    simp [evalExpr]
  have hc16 : evalExpr (jsonLoopEnv db tb do' to' i n cap) m (.const (.int 16) .u64) = .ok (.int 16) := by
    simp [evalExpr]
  have hcB : evalExpr (jsonLoopEnv db tb do' to' i n cap) m (.const (.int 17179869184) .u64) =
      .ok (.int 17179869184) := by
    simp [evalExpr]
  have hmulb : (i : Int) * 16 < 2 ^ 64 := by
    have h : ((i * 16 : Nat) : Int) < 2 ^ 64 := by
      exact_mod_cast (show i * 16 < 2 ^ 64 by omega)
    simpa using h
  have hmul : evalExpr (jsonLoopEnv db tb do' to' i n cap) m
      (.arith .mul (.var "i" .u64) (.const (.int 16) .u64) .u64) = .ok (.int ((i : Int) * 16)) := by
    exact eval_arith_mul_ok hvar hc16
      (val_u64_mul_int (a := (i : Int)) (b := 16) hi0 hi64 (by decide) (by decide) hmulb)
  have hmul0 : (0 : Int) ≤ (i : Int) * 16 := Int.mul_nonneg hi0 (by decide)
  have hadd1 : evalExpr (jsonLoopEnv db tb do' to' i n cap) m
      (.arith .add (.const (.int 6) .u64)
        (.arith .mul (.var "i" .u64) (.const (.int 16) .u64) .u64) .u64) =
      .ok (.int (6 + (i : Int) * 16)) := by
    have hs : (6 : Int) + (i : Int) * 16 < 2 ^ 64 := by
      have h : ((6 + i * 16 : Nat) : Int) < 2 ^ 64 := by
        exact_mod_cast (show 6 + i * 16 < 2 ^ 64 by omega)
      simpa using h
    exact eval_arith_add_ok hc6 hmul
      (val_u64_add_int (a := (6 : Int)) (b := (i : Int) * 16) (by decide) (by decide)
        hmul0 hmulb hs)
  have hadd2 : evalExpr (jsonLoopEnv db tb do' to' i n cap) m
      (.arith .add (.var "i" .u64) (.const (.int 4) .u64) .u64) =
      .ok (.int ((i : Int) + 4)) := by
    have hs : (i : Int) + 4 < 2 ^ 64 := by
      have h : ((i + 4 : Nat) : Int) < 2 ^ 64 := by
        exact_mod_cast (show i + 4 < 2 ^ 64 by omega)
      simpa using h
    exact eval_arith_add_ok hvar hc4
      (val_u64_add_int (a := (i : Int)) (b := 4) hi0 hi64 (by decide) (by decide) hs)
  have hmul2 : evalExpr (jsonLoopEnv db tb do' to' i n cap) m
      (.arith .mul (.arith .add (.var "i" .u64) (.const (.int 4) .u64) .u64)
        (.const (.int 17179869184) .u64) .u64) =
      .ok (.int (((i : Int) + 4) * 17179869184)) := by
    have hs : ((i : Int) + 4) * 17179869184 < 2 ^ 64 := by
      have h : (((i + 4) * 17179869184 : Nat) : Int) < 2 ^ 64 := by
        exact_mod_cast (show (i + 4) * 17179869184 < 2 ^ 64 by omega)
      simpa using h
    have hb0 : (0 : Int) ≤ (i : Int) + 4 := by omega
    have hb64 : (i : Int) + 4 < 2 ^ 64 := by
      have h : ((i + 4 : Nat) : Int) < 2 ^ 64 := by
        exact_mod_cast (show i + 4 < 2 ^ 64 by omega)
      simpa using h
    exact eval_arith_mul_ok hadd2 hcB
      (val_u64_mul_int (a := (i : Int) + 4) (b := 17179869184) hb0 hb64 (by decide) (by decide) hs)
  have hmul20 : (0 : Int) ≤ (6 + (i : Int) * 16) := by omega
  have hmul2b : (6 : Int) + (i : Int) * 16 < 2 ^ 64 := by
    have h : ((6 + i * 16 : Nat) : Int) < 2 ^ 64 := by
      exact_mod_cast (show 6 + i * 16 < 2 ^ 64 by omega)
    simpa using h
  have hmul2c : (0 : Int) ≤ ((i : Int) + 4) * 17179869184 := by
    have h : (0 : Int) ≤ (i : Int) + 4 := by omega
    exact Int.mul_nonneg h (by decide)
  have hmul2d : ((i : Int) + 4) * 17179869184 < 2 ^ 64 := by
    have h : (((i + 4) * 17179869184 : Nat) : Int) < 2 ^ 64 := by
      exact_mod_cast (show (i + 4) * 17179869184 < 2 ^ 64 by omega)
    simpa using h
  have hs3 : (6 + (i : Int) * 16) + ((i : Int) + 4) * 17179869184 < 2 ^ 64 := by
    have h : ((6 + i * 16 + (i + 4) * 17179869184 : Nat) : Int) < 2 ^ 64 := by
      exact_mod_cast (show 6 + i * 16 + (i + 4) * 17179869184 < 2 ^ 64 by omega)
    simpa using h
  have hsum : evalExpr (jsonLoopEnv db tb do' to' i n cap) m parserRecordWord =
      .ok (.int (6 + (i : Int) * 16 + ((i : Int) + 4) * 17179869184)) :=
    eval_arith_add_ok hadd1 hmul2
      (val_u64_add_int (a := (6 + (i : Int) * 16)) (b := ((i : Int) + 4) * 17179869184)
        hmul20 hmul2b hmul2c hmul2d hs3)
  rw [hsum]
  apply congrArg (fun v : Val => (Except.ok v : Except Fault Val))
  apply congrArg (fun z : Int => (Val.int z : Val))
  omega

example : encodeRecord .null 1 5 = 85899345942 := by decide
example : decodeRecord (encodeRecord .null 1 5) = some ⟨.null, 1, 5⟩ := by decide
example : (Json.Abi.encodeTape okHeader [⟨.null, 1, 5⟩]).length = 24 := by decide

/-! ## The tail: null test, capacity test, and invalid fallthrough -/

private theorem storedU64_load_other {m : Mem} {blk : Alloc} {b : Block} {o o' : Offset}
    {w : Int}
    (hblk : m.blocks b = some blk) (ho8 : o + 8 ≤ blk.size) (hal : o % 8 = 0)
    (hdisj : o + 8 ≤ o' ∨ o' + 8 ≤ o) :
    (storedU64 m blk b o' w).load .u64 b o = m.load .u64 b o := by
  have hlen : (Chunk.encode .u64 (.int w)).length = 8 := by simp [Chunk.encode, Chunk.encodeInt]
  have hsz : (blk.writeRange o' (Chunk.encode .u64 (.int w))).size = blk.size := rfl
  have hcells : (List.range 8).map
        (fun j => (blk.writeRange o' (Chunk.encode .u64 (.int w))).data (o + j)) =
      (List.range 8).map (fun j => blk.data (o + j)) := by
    apply List.map_congr_left
    intro j hj
    have hj8 : j < 8 := by simpa using hj
    apply Alloc.writeRange_out
    intro hmem
    obtain ⟨h1, h2⟩ := hmem
    simp only [hlen] at h2
    rcases hdisj with hd | hd
    · have h8 : 8 ≤ j := Nat.add_le_add_iff_left.mp (Nat.le_trans hd h1)
      omega
    · exact absurd (Nat.le_trans hd (Nat.le_add_right o j)) (Nat.not_le.mpr h2)
  have hblk' : (storedU64 m blk b o' w).blocks b =
      some (blk.writeRange o' (Chunk.encode .u64 (.int w))) := by
    show (if b = b then some (blk.writeRange o' (Chunk.encode .u64 (.int w))) else m.blocks b) = _
    exact if_pos rfl
  have hnot : ¬ blk.size < o + 8 := Nat.not_lt.mpr ho8
  simp only [Mem.load]
  rw [hblk', hblk]
  simp [hsz, hnot, hal, hcells]

private theorem storedU64_blocks_self (m : Mem) (blk : Alloc) (b : Block) (o : Offset)
    (w : Int) :
    (storedU64 m blk b o w).blocks b =
      some (blk.writeRange o (Chunk.encode .u64 (.int w))) := by
  show (if b = b then some (blk.writeRange o (Chunk.encode .u64 (.int w))) else m.blocks b) = _
  exact if_pos rfl

private theorem json_store_expr_step (db tb : Block) (do' to' : Offset) (i n cap q w : Nat)
    (m : Mem) (blk : Alloc) (e : Expr) (s : Stmt) (k : Cont)
    (he : evalExpr (jsonLoopEnv db tb do' to' i n cap) m e = .ok (.int (w : Int)))
    (hblk : m.blocks tb = some blk)
    (hin : to' + 8 * q + 8 ≤ blk.size) (hq : q < 2 ^ 64) (hal : to' % 8 = 0)
    (hw : blk.canWrite (to' + 8 * q) 8 = true) (h1 : (w : Int) < 2 ^ 64) :
    Step ⟨jsonLoopEnv db tb do' to' i n cap, m,
        .assign (parserTapeIdx q) e, .seq s k⟩
      (.step ⟨jsonLoopEnv db tb do' to' i n cap, storedU64 m blk tb (to' + 8 * q) (w : Int), s, k⟩) := by
  have hstore : storeLValue (jsonLoopEnv db tb do' to' i n cap) m
      (LValue.index (.var "tape" (.ptr .u64)) (.const (.int (q : Int)) .u64) .u64)
      (.int (w : Int)) =
      .ok (storedU64 m blk tb (to' + 8 * q) (w : Int)) :=
    json_store_word db tb do' to' i n cap q w m blk hblk hin hq hal hw h1
  have hstep : stepFun ⟨jsonLoopEnv db tb do' to' i n cap, m,
      .assign (parserTapeIdx q) e, .seq s k⟩ =
      .step ⟨jsonLoopEnv db tb do' to' i n cap, storedU64 m blk tb (to' + 8 * q) (w : Int), s, k⟩ := by
    unfold stepFun
    simp only [parserTapeIdx]
    rw [he]
    dsimp only
    rw [hstore]
    simp [finish]
  simpa [hstep] using Step_stepFun ⟨jsonLoopEnv db tb do' to' i n cap, m,
    .assign (parserTapeIdx q) e, .seq s k⟩

theorem json_tail_total
    (db tb : Block) (do' to' : Offset) (i n cap : Nat) (m₀ : Mem)
    (htape : jsonTapePre m₀ tb to' cap)
    (hinb : m₀.inBounds db do' n = true)
    (hn : n < 2 ^ 64)
    (hn8 : n ≤ 8)
    (hread : wsReadable m₀ db do' n)
    (hi : i ≤ n)
    (hpre : wsPrefix m₀ db do' 0 i)
    (hstop : i = n ∨ wsNonWs m₀ db do' i)
    (hcap64 : cap < 2 ^ 64) :
    ∃ v m', HaltsTo ⟨jsonLoopEnv db tb do' to' i n cap, m₀, parserTail, .stop⟩ (.ret v m') ∧
      jsonParsePost [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m₀ v m' := by
  cases hdb : m₀.blocks db with
  | none => simp [Mem.inBounds, hdb] at hinb
  | some dblk =>
    have hsize : do' + n ≤ dblk.size := by simpa [Mem.inBounds, hdb] using hinb
    cases htb : m₀.blocks tb with
    | none => simp [jsonTapePre, Mem.inBounds, htb] at htape
    | some tblk =>
      obtain ⟨hal, hin0, hw0, hin1, hw1, hrest⟩ := htape
      have hb0 : to' + 8 ≤ tblk.size := by simpa [Mem.inBounds, htb] using hin0
      have hc0 : tblk.canWrite to' 8 = true := by simpa [Mem.writable, htb] using hw0
      have hb1 : (to' + 8) + 8 ≤ tblk.size := by simpa [Mem.inBounds, htb] using hin1
      have hc1 : tblk.canWrite (to' + 8) 8 = true := by simpa [Mem.writable, htb] using hw1
      have hal1 : (to' + 8 * 1) % 8 = 0 := by simp [hal]
      by_cases hnull : i + 4 ≤ n ∧ jsonNullAt m₀ db do' i
      · have hcond : evalCond (jsonLoopEnv db tb do' to' i n cap) m₀ parserNullCond = .ok true :=
          json_null_cond_true db tb do' to' i n cap m₀ dblk hdb hinb hn hread hi hnull.1 hnull.2
        have hnw : wsNonWs m₀ db do' i := by
          rcases hstop with heq | h
          · exfalso
            have hk := hnull.1
            omega
          · exact h
        have hstep1 : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, parserTail, .stop⟩
            (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
              .ite parserNullCond parserNullThen .skip, .seq parserInvalidThen .stop⟩) := Step.seq
        have hstep2 : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
            .ite parserNullCond parserNullThen .skip, .seq parserInvalidThen .stop⟩
            (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, parserNullThen,
              .seq parserInvalidThen .stop⟩) := Step.iteTrue hcond
        by_cases hcap3 : cap < 3
        · have hcapcond : evalCond (jsonLoopEnv db tb do' to' i n cap) m₀ parserCapCond = .ok true :=
            json_cap_cond_lt db tb do' to' i n cap m₀ hcap64 hcap3
          have hstep3 : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, parserNullThen,
              .seq parserInvalidThen .stop⟩
              (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, parserCapThen,
                .seq parserInvalidThen .stop⟩) := Step.iteTrue hcapcond
          have hstep4 : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, parserCapThen,
              .seq parserInvalidThen .stop⟩
              (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                .assign (parserTapeIdx 0) (.const (.int 4) .u64),
                .seq (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
                  (.ret (some (.const (.int 4) .u64)))) (.seq parserInvalidThen .stop)⟩) := Step.seq
          have hb0q : to' + 8 * 0 + 8 ≤ tblk.size := by simpa using hb0
          have hstep5 : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
              .assign (parserTapeIdx 0) (.const (.int 4) .u64),
              .seq (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
                (.ret (some (.const (.int 4) .u64)))) (.seq parserInvalidThen .stop)⟩
              (.step ⟨jsonLoopEnv db tb do' to' i n cap,
                storedU64 m₀ tblk tb (to' + 8 * 0) 4,
                .seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
                  (.ret (some (.const (.int 4) .u64))),
                .seq parserInvalidThen .stop⟩) :=
            json_store_expr_step db tb do' to' i n cap 0 4 m₀ tblk (.const (.int 4) .u64)
              (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
                (.ret (some (.const (.int 4) .u64))))
              (.seq parserInvalidThen .stop) (by simp [evalExpr]) htb hb0q (by decide) hal hc0
              (by decide)
          have hstep6 : Step ⟨jsonLoopEnv db tb do' to' i n cap,
              storedU64 m₀ tblk tb (to' + 8 * 0) 4,
              .seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
                (.ret (some (.const (.int 4) .u64))), .seq parserInvalidThen .stop⟩
              (.step ⟨jsonLoopEnv db tb do' to' i n cap,
                storedU64 m₀ tblk tb (to' + 8 * 0) 4,
                .assign (parserTapeIdx 1) (.const (.int 0) .u64),
                .seq (.ret (some (.const (.int 4) .u64))) (.seq parserInvalidThen .stop)⟩) := Step.seq
          have hm1blk : (storedU64 m₀ tblk tb (to' + 8 * 0) 4).blocks tb =
              some (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 4))) :=
            storedU64_blocks_self m₀ tblk tb (to' + 8 * 0) 4
          have hb1q : to' + 8 * 1 + 8 ≤
              (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 4))).size := by
            simpa [Alloc.writeRange_size] using hb1
          have hc1q : (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 4))).canWrite
              (to' + 8 * 1) 8 = true := by
            simpa [Alloc.canWrite, Alloc.writeRange] using hc1
          have hstep7 : Step ⟨jsonLoopEnv db tb do' to' i n cap,
              storedU64 m₀ tblk tb (to' + 8 * 0) 4,
              .assign (parserTapeIdx 1) (.const (.int 0) .u64),
              .seq (.ret (some (.const (.int 4) .u64))) (.seq parserInvalidThen .stop)⟩
              (.step ⟨jsonLoopEnv db tb do' to' i n cap,
                storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 4)
                  (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 4)))
                  tb (to' + 8 * 1) 0,
                .ret (some (.const (.int 4) .u64)), .seq parserInvalidThen .stop⟩) :=
            json_store_expr_step db tb do' to' i n cap 1 0
              (storedU64 m₀ tblk tb (to' + 8 * 0) 4)
              (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 4)))
              (.const (.int 0) .u64) (.ret (some (.const (.int 4) .u64)))
              (.seq parserInvalidThen .stop) (by simp [evalExpr]) hm1blk hb1q (by decide) hal
              hc1q (by decide)
          have hstep8 : Step ⟨jsonLoopEnv db tb do' to' i n cap,
              storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 4)
                (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 4)))
                tb (to' + 8 * 1) 0,
              .ret (some (.const (.int 4) .u64)), .seq parserInvalidThen .stop⟩
              (.ret (.int 4) (storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 4)
                (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 4)))
                tb (to' + 8 * 1) 0)) :=
            Step.retSomeResume (by simp [evalExpr])
              (ResumeRet.seq (ResumeRet.stop _ _ (.int 4)))
          have hm2load : (storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 4)
                (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 4)))
                tb (to' + 8 * 1) 0).load .u64 tb (to' + 8 * 1) = .ok (.int 0) :=
            storedU64_load (m := storedU64 m₀ tblk tb (to' + 8 * 0) 4)
              (blk := tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 4)))
              (b := tb) (o := to' + 8 * 1) (w := 0) hm1blk hb1q hal1 (by decide) (by decide)
          have hm1load : (storedU64 m₀ tblk tb (to' + 8 * 0) 4).load .u64 tb to' = .ok (.int 4) :=
            storedU64_load (m := m₀) (blk := tblk) (b := tb) (o := to') (w := 4)
              htb hb0 hal (by decide) (by decide)
          have hm2frame : (storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 4)
                (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 4)))
                tb (to' + 8 * 1) 0).load .u64 tb to' = .ok (.int 4) := by
            have hfr := storedU64_load_other (m := storedU64 m₀ tblk tb (to' + 8 * 0) 4)
              (blk := tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 4)))
              (b := tb) (o := to') (o' := to' + 8 * 1) (w := 0) hm1blk hb0 hal
              (Or.inl (Nat.le_refl _))
            rw [hfr]
            exact hm1load
          refine ⟨.int 4, storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 4)
            (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 4)))
            tb (to' + 8 * 1) 0, ?_, ?_⟩
          · exact HaltsTo.step hstep1 (HaltsTo.step hstep2 (HaltsTo.step hstep3
              (HaltsTo.step hstep4 (HaltsTo.step hstep5 (HaltsTo.step hstep6
              (HaltsTo.step hstep7 (HaltsTo.ret hstep8)))))))
          · refine ⟨db, tb, do', to', n, cap, rfl,
              Or.inr ⟨hn8, Or.inr (Or.inl ⟨hcap3, ⟨i, hnull.1, hpre, hnw, hnull.2⟩, rfl,
                ⟨?_, ?_⟩, ?_⟩)⟩⟩
            · simpa [Json.Abi.statusWord, Json.Abi.statusCode, capacityHeader] using hm2frame
            · have h0 : (storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 4)
                  (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 4)))
                  tb (to' + 8 * 1) 0).load .u64 tb (to' + 8) = .ok (.int 0) := by
                simpa using hm2load
              simpa [Json.Abi.offsetWord, capacityHeader] using h0
            · have hf0 : jsonFrame m₀ m₀ tb to' 16 := jsonFrame_refl m₀ tb to' 16
              have hf1 : jsonFrame m₀ (storedU64 m₀ tblk tb (to' + 8 * 0) 4) tb to' 16 :=
                jsonFrame_store (o := to' + 8 * 0) (len := 16) (w := 4) hf0 htb
                  ⟨Nat.le_refl _, Nat.add_le_add_left (by decide : 8 ≤ 16) to'⟩
              have hf2 : jsonFrame m₀ (storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 4)
                  (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 4)))
                  tb (to' + 8 * 1) 0) tb to' 16 :=
                jsonFrame_store (o := to' + 8 * 1) (len := 16) (w := 0) hf1 hm1blk
                  ⟨Nat.le_add_right to' 8, Nat.le_refl _⟩
              exact hf2
        · have hcapge : 3 ≤ cap := by omega
          have hcapcond : evalCond (jsonLoopEnv db tb do' to' i n cap) m₀ parserCapCond = .ok false :=
            json_cap_cond_ge db tb do' to' i n cap m₀ hcap64 hcap3
          have hstep3 : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, parserNullThen,
              .seq parserInvalidThen .stop⟩
              (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, parserOkThen,
                .seq parserInvalidThen .stop⟩) := Step.iteFalse hcapcond
          have hstep4 : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, parserOkThen,
              .seq parserInvalidThen .stop⟩
              (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
                .assign (parserTapeIdx 0) (.const (.int 0) .u64),
                .seq (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
                  (.seq (.assign (parserTapeIdx 2) parserRecordWord)
                    (.ret (some (.const (.int 0) .u64))))) (.seq parserInvalidThen .stop)⟩) := Step.seq
          have hb0q : to' + 8 * 0 + 8 ≤ tblk.size := by simpa using hb0
          have hstep5 : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
              .assign (parserTapeIdx 0) (.const (.int 0) .u64),
              .seq (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
                (.seq (.assign (parserTapeIdx 2) parserRecordWord)
                  (.ret (some (.const (.int 0) .u64))))) (.seq parserInvalidThen .stop)⟩
              (.step ⟨jsonLoopEnv db tb do' to' i n cap, storedU64 m₀ tblk tb (to' + 8 * 0) 0,
                .seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
                  (.seq (.assign (parserTapeIdx 2) parserRecordWord)
                    (.ret (some (.const (.int 0) .u64)))),
                .seq parserInvalidThen .stop⟩) :=
            json_store_expr_step db tb do' to' i n cap 0 0 m₀ tblk (.const (.int 0) .u64)
              (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
                (.seq (.assign (parserTapeIdx 2) parserRecordWord)
                  (.ret (some (.const (.int 0) .u64)))))
              (.seq parserInvalidThen .stop) (by simp [evalExpr]) htb hb0q (by decide) hal hc0
              (by decide)
          have hstep6 : Step ⟨jsonLoopEnv db tb do' to' i n cap,
              storedU64 m₀ tblk tb (to' + 8 * 0) 0,
              .seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
                (.seq (.assign (parserTapeIdx 2) parserRecordWord)
                  (.ret (some (.const (.int 0) .u64)))), .seq parserInvalidThen .stop⟩
              (.step ⟨jsonLoopEnv db tb do' to' i n cap, storedU64 m₀ tblk tb (to' + 8 * 0) 0,
                .assign (parserTapeIdx 1) (.const (.int 0) .u64),
                .seq (.seq (.assign (parserTapeIdx 2) parserRecordWord)
                  (.ret (some (.const (.int 0) .u64)))) (.seq parserInvalidThen .stop)⟩) := Step.seq
          have hm1blk : (storedU64 m₀ tblk tb (to' + 8 * 0) 0).blocks tb =
              some (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0))) :=
            storedU64_blocks_self m₀ tblk tb (to' + 8 * 0) 0
          have hb1q : to' + 8 * 1 + 8 ≤
              (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0))).size := by
            simpa [Alloc.writeRange_size] using hb1
          have hc1q : (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0))).canWrite
              (to' + 8 * 1) 8 = true := by
            simpa [Alloc.canWrite, Alloc.writeRange] using hc1
          have hstep7 : Step ⟨jsonLoopEnv db tb do' to' i n cap,
              storedU64 m₀ tblk tb (to' + 8 * 0) 0,
              .assign (parserTapeIdx 1) (.const (.int 0) .u64),
              .seq (.seq (.assign (parserTapeIdx 2) parserRecordWord)
                (.ret (some (.const (.int 0) .u64)))) (.seq parserInvalidThen .stop)⟩
              (.step ⟨jsonLoopEnv db tb do' to' i n cap,
                storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 0)
                  (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0)))
                  tb (to' + 8 * 1) 0,
                .seq (.assign (parserTapeIdx 2) parserRecordWord)
                  (.ret (some (.const (.int 0) .u64))), .seq parserInvalidThen .stop⟩) :=
            json_store_expr_step db tb do' to' i n cap 1 0
              (storedU64 m₀ tblk tb (to' + 8 * 0) 0)
              (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0)))
              (.const (.int 0) .u64)
              (.seq (.assign (parserTapeIdx 2) parserRecordWord)
                (.ret (some (.const (.int 0) .u64))))
              (.seq parserInvalidThen .stop) (by simp [evalExpr]) hm1blk hb1q (by decide) hal
              hc1q (by decide)
          have hstep8 : Step ⟨jsonLoopEnv db tb do' to' i n cap,
              storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 0)
                (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0)))
                tb (to' + 8 * 1) 0,
              .seq (.assign (parserTapeIdx 2) parserRecordWord)
                (.ret (some (.const (.int 0) .u64))), .seq parserInvalidThen .stop⟩
              (.step ⟨jsonLoopEnv db tb do' to' i n cap,
                storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 0)
                  (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0)))
                  tb (to' + 8 * 1) 0,
                .assign (parserTapeIdx 2) parserRecordWord,
                .seq (.ret (some (.const (.int 0) .u64))) (.seq parserInvalidThen .stop)⟩) := Step.seq
          have hm2blk : (storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 0)
                (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0)))
                tb (to' + 8 * 1) 0).blocks tb =
              some ((tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0))).writeRange
                (to' + 8 * 1) (Chunk.encode .u64 (.int 0))) :=
            storedU64_blocks_self _ _ tb (to' + 8 * 1) 0
          have hal2 : (to' + 8 * 2) % 8 = 0 := by simp [Nat.add_mod, hal]
          have hb2q : to' + 8 * 2 + 8 ≤
              ((tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0))).writeRange
                (to' + 8 * 1) (Chunk.encode .u64 (.int 0))).size := by
            have h2 : (to' + 16) + 8 ≤ tblk.size := by
              have := hrest (by omega)
              simpa [Mem.inBounds, htb] using this.1
            simpa [Alloc.writeRange_size] using h2
          have hc2q : ((tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0))).writeRange
              (to' + 8 * 1) (Chunk.encode .u64 (.int 0))).canWrite (to' + 8 * 2) 8 = true := by
            have h2 : tblk.canWrite (to' + 16) 8 = true := by
              have := hrest (by omega)
              simpa [Mem.writable, htb] using this.2
            simpa [Alloc.canWrite, Alloc.writeRange] using h2
          have hrecword : evalExpr (jsonLoopEnv db tb do' to' i n cap)
              (storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 0)
                (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0)))
                tb (to' + 8 * 1) 0) parserRecordWord =
              .ok (.int ((6 + i * 16 + (i + 4) * 2 ^ 34 : Nat) : Int)) :=
            json_record_word_eval db tb do' to' i n cap _ (by omega)
          have hwbound : ((6 + i * 16 + (i + 4) * 2 ^ 34 : Nat) : Int) < 2 ^ 64 := by
            exact_mod_cast (show 6 + i * 16 + (i + 4) * 2 ^ 34 < 2 ^ 64 by omega)
          have hstep9 : Step ⟨jsonLoopEnv db tb do' to' i n cap,
              storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 0)
                (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0)))
                tb (to' + 8 * 1) 0,
              .assign (parserTapeIdx 2) parserRecordWord,
              .seq (.ret (some (.const (.int 0) .u64))) (.seq parserInvalidThen .stop)⟩
              (.step ⟨jsonLoopEnv db tb do' to' i n cap,
                storedU64 (storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 0)
                  (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0)))
                  tb (to' + 8 * 1) 0)
                  ((tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0))).writeRange
                    (to' + 8 * 1) (Chunk.encode .u64 (.int 0)))
                  tb (to' + 8 * 2) ((6 + i * 16 + (i + 4) * 2 ^ 34 : Nat) : Int),
                .ret (some (.const (.int 0) .u64)), .seq parserInvalidThen .stop⟩) :=
            json_store_expr_step db tb do' to' i n cap 2 (6 + i * 16 + (i + 4) * 2 ^ 34)
              (storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 0)
                (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0)))
                tb (to' + 8 * 1) 0)
              ((tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0))).writeRange
                (to' + 8 * 1) (Chunk.encode .u64 (.int 0)))
              parserRecordWord (.ret (some (.const (.int 0) .u64)))
              (.seq parserInvalidThen .stop) hrecword hm2blk hb2q (by decide) hal hc2q hwbound
          have hstep10 : Step ⟨jsonLoopEnv db tb do' to' i n cap,
              storedU64 (storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 0)
                (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0)))
                tb (to' + 8 * 1) 0)
                ((tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0))).writeRange
                  (to' + 8 * 1) (Chunk.encode .u64 (.int 0)))
                tb (to' + 8 * 2) ((6 + i * 16 + (i + 4) * 2 ^ 34 : Nat) : Int),
              .ret (some (.const (.int 0) .u64)), .seq parserInvalidThen .stop⟩
              (.ret (.int 0) _) :=
            Step.retSomeResume (by simp [evalExpr]) (ResumeRet.seq (ResumeRet.stop _ _ (.int 0)))
          have hm2load : (storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 0)
                (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0)))
                tb (to' + 8 * 1) 0).load .u64 tb (to' + 8 * 1) = .ok (.int 0) :=
            storedU64_load (m := storedU64 m₀ tblk tb (to' + 8 * 0) 0)
              (blk := tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0)))
              (b := tb) (o := to' + 8 * 1) (w := 0) hm1blk hb1q hal1 (by decide) (by decide)
          have hm1load : (storedU64 m₀ tblk tb (to' + 8 * 0) 0).load .u64 tb to' = .ok (.int 0) :=
            storedU64_load (m := m₀) (blk := tblk) (b := tb) (o := to') (w := 0)
              htb hb0 hal (by decide) (by decide)
          have hm2load0 : (storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 0)
                (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0)))
                tb (to' + 8 * 1) 0).load .u64 tb to' = .ok (.int 0) := by
            have hfr := storedU64_load_other (m := storedU64 m₀ tblk tb (to' + 8 * 0) 0)
              (blk := tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0)))
              (b := tb) (o := to') (o' := to' + 8 * 1) (w := 0) hm1blk hb0 hal
              (Or.inl (Nat.le_refl _))
            rw [hfr]
            exact hm1load
          have hm2load1 : (storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 0)
                (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0)))
                tb (to' + 8 * 1) 0).load .u64 tb (to' + 8) = .ok (.int 0) := by
            simpa using hm2load
          have hm3load0 : (storedU64 (storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 0)
                (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0)))
                tb (to' + 8 * 1) 0)
                ((tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0))).writeRange
                  (to' + 8 * 1) (Chunk.encode .u64 (.int 0)))
                tb (to' + 8 * 2) ((6 + i * 16 + (i + 4) * 2 ^ 34 : Nat) : Int)).load .u64 tb to' =
              .ok (.int 0) := by
            have ho8 : to' + 8 ≤
                ((tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0))).writeRange
                  (to' + 8 * 1) (Chunk.encode .u64 (.int 0))).size := by
              simpa [Alloc.writeRange_size] using hb0
            have hfr := storedU64_load_other
              (m := storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 0)
                (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0)))
                tb (to' + 8 * 1) 0)
              (blk := (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0))).writeRange
                (to' + 8 * 1) (Chunk.encode .u64 (.int 0)))
              (b := tb) (o := to') (o' := to' + 8 * 2)
              (w := ((6 + i * 16 + (i + 4) * 2 ^ 34 : Nat) : Int)) hm2blk ho8 hal
              (Or.inl (Nat.add_le_add_left (by decide : 8 ≤ 16) to'))
            rw [hfr]
            exact hm2load0
          have hm3load1 : (storedU64 (storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 0)
                (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0)))
                tb (to' + 8 * 1) 0)
                ((tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0))).writeRange
                  (to' + 8 * 1) (Chunk.encode .u64 (.int 0)))
                tb (to' + 8 * 2) ((6 + i * 16 + (i + 4) * 2 ^ 34 : Nat) : Int)).load .u64 tb (to' + 8) =
              .ok (.int 0) := by
            have ho8 : (to' + 8) + 8 ≤
                ((tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0))).writeRange
                  (to' + 8 * 1) (Chunk.encode .u64 (.int 0))).size := by
              simpa [Alloc.writeRange_size] using hb1
            have hfr := storedU64_load_other
              (m := storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 0)
                (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0)))
                tb (to' + 8 * 1) 0)
              (blk := (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0))).writeRange
                (to' + 8 * 1) (Chunk.encode .u64 (.int 0)))
              (b := tb) (o := to' + 8) (o' := to' + 8 * 2)
              (w := ((6 + i * 16 + (i + 4) * 2 ^ 34 : Nat) : Int)) hm2blk ho8 hal1
              (Or.inl (Nat.le_refl _))
            rw [hfr]
            exact hm2load1
          refine ⟨.int 0, storedU64 (storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 0)
            (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0)))
            tb (to' + 8 * 1) 0)
            ((tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0))).writeRange
              (to' + 8 * 1) (Chunk.encode .u64 (.int 0)))
            tb (to' + 8 * 2) ((6 + i * 16 + (i + 4) * 2 ^ 34 : Nat) : Int), ?_, ?_⟩
          · exact HaltsTo.step hstep1 (HaltsTo.step hstep2 (HaltsTo.step hstep3
              (HaltsTo.step hstep4 (HaltsTo.step hstep5 (HaltsTo.step hstep6
              (HaltsTo.step hstep7 (HaltsTo.step hstep8 (HaltsTo.step hstep9
              (HaltsTo.ret hstep10)))))))))
          · refine ⟨db, tb, do', to', n, cap, rfl,
              Or.inr ⟨hn8, Or.inl ⟨i, hnull.1, hpre, hnw, hnull.2, hcapge, rfl, ⟨?_, ?_⟩, ?_, ?_⟩⟩⟩
            · simpa [Json.Abi.statusWord, Json.Abi.statusCode, okHeader] using hm3load0
            · simpa [Json.Abi.offsetWord, okHeader] using hm3load1
            · have hl3 : (storedU64 (storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 0)
                  (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0)))
                  tb (to' + 8 * 1) 0)
                  ((tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0))).writeRange
                    (to' + 8 * 1) (Chunk.encode .u64 (.int 0)))
                  tb (to' + 8 * 2) ((6 + i * 16 + (i + 4) * 2 ^ 34 : Nat) : Int)).load
                  .u64 tb (to' + 8 * 2) =
                  .ok (.int ((6 + i * 16 + (i + 4) * 2 ^ 34 : Nat) : Int)) :=
                storedU64_load (m := storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 0)
                    (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0)))
                    tb (to' + 8 * 1) 0)
                  (blk := (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0))).writeRange
                    (to' + 8 * 1) (Chunk.encode .u64 (.int 0)))
                  (b := tb) (o := to' + 8 * 2)
                  (w := ((6 + i * 16 + (i + 4) * 2 ^ 34 : Nat) : Int))
                  hm2blk hb2q hal2 (by exact_mod_cast (Nat.zero_le _)) hwbound
              rw [json_record_word_form]
              simpa using hl3
            · have hf0 : jsonFrame m₀ m₀ tb to' 24 := jsonFrame_refl m₀ tb to' 24
              have hf1 : jsonFrame m₀ (storedU64 m₀ tblk tb (to' + 8 * 0) 0) tb to' 24 :=
                jsonFrame_store (o := to' + 8 * 0) (len := 24) (w := 0) hf0 htb
                  ⟨Nat.le_refl _, Nat.add_le_add_left (by decide : 8 ≤ 24) to'⟩
              have hf2 : jsonFrame m₀ (storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 0)
                  (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 0)))
                  tb (to' + 8 * 1) 0) tb to' 24 :=
                jsonFrame_store (o := to' + 8 * 1) (len := 24) (w := 0) hf1 hm1blk
                  ⟨Nat.le_add_right to' 8, Nat.add_le_add_left (by decide : 8 ≤ 16) (to' + 8)⟩
              exact jsonFrame_store (o := to' + 8 * 2) (len := 24)
                (w := ((6 + i * 16 + (i + 4) * 2 ^ 34 : Nat) : Int)) hf2 hm2blk
                ⟨Nat.le_add_right to' 16, Nat.le_refl _⟩
      · have hi8 : i ≤ 8 := Nat.le_trans hi hn8
        have hi4 : i + 4 < 2 ^ 64 := by omega
        have hcond : evalCond (jsonLoopEnv db tb do' to' i n cap) m₀ parserNullCond = .ok false :=
          json_null_cond_false db tb do' to' i n cap m₀ dblk hdb hinb hn hread hi hi4 hnull
        have hstep1 : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, parserTail, .stop⟩
            (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
              .ite parserNullCond parserNullThen .skip, .seq parserInvalidThen .stop⟩) := Step.seq
        have hstep2 : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
            .ite parserNullCond parserNullThen .skip, .seq parserInvalidThen .stop⟩
            (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, .skip,
              .seq parserInvalidThen .stop⟩) := Step.iteFalse hcond
        have hstep3 : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, .skip,
            .seq parserInvalidThen .stop⟩
            (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, parserInvalidThen, .stop⟩) :=
          Step.skip (Resume.seq _ _ _ _)
        have hstep4 : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀, parserInvalidThen, .stop⟩
            (.step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
              .assign (parserTapeIdx 0) (.const (.int 1) .u64),
              .seq (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
                (.ret (some (.const (.int 1) .u64)))) .stop⟩) := Step.seq
        have hb0q : to' + 8 * 0 + 8 ≤ tblk.size := by simpa using hb0
        have hstep5 : Step ⟨jsonLoopEnv db tb do' to' i n cap, m₀,
            .assign (parserTapeIdx 0) (.const (.int 1) .u64),
            .seq (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
              (.ret (some (.const (.int 1) .u64)))) .stop⟩
            (.step ⟨jsonLoopEnv db tb do' to' i n cap, storedU64 m₀ tblk tb (to' + 8 * 0) 1,
              .seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
                (.ret (some (.const (.int 1) .u64))), .stop⟩) :=
          json_store_expr_step db tb do' to' i n cap 0 1 m₀ tblk (.const (.int 1) .u64)
            (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
              (.ret (some (.const (.int 1) .u64)))) .stop
            (by simp [evalExpr]) htb hb0q (by decide) hal hc0 (by decide)
        have hstep6 : Step ⟨jsonLoopEnv db tb do' to' i n cap, storedU64 m₀ tblk tb (to' + 8 * 0) 1,
            .seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
              (.ret (some (.const (.int 1) .u64))), .stop⟩
            (.step ⟨jsonLoopEnv db tb do' to' i n cap, storedU64 m₀ tblk tb (to' + 8 * 0) 1,
              .assign (parserTapeIdx 1) (.const (.int 0) .u64),
              .seq (.ret (some (.const (.int 1) .u64))) .stop⟩) := Step.seq
        have hm1blk : (storedU64 m₀ tblk tb (to' + 8 * 0) 1).blocks tb =
            some (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 1))) :=
          storedU64_blocks_self m₀ tblk tb (to' + 8 * 0) 1
        have hb1q : to' + 8 * 1 + 8 ≤
            (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 1))).size := by
          simpa [Alloc.writeRange_size] using hb1
        have hc1q : (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 1))).canWrite
            (to' + 8 * 1) 8 = true := by
          simpa [Alloc.canWrite, Alloc.writeRange] using hc1
        have hstep7 : Step ⟨jsonLoopEnv db tb do' to' i n cap, storedU64 m₀ tblk tb (to' + 8 * 0) 1,
            .assign (parserTapeIdx 1) (.const (.int 0) .u64),
            .seq (.ret (some (.const (.int 1) .u64))) .stop⟩
            (.step ⟨jsonLoopEnv db tb do' to' i n cap,
              storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 1)
                (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 1)))
                tb (to' + 8 * 1) 0,
              .ret (some (.const (.int 1) .u64)), .stop⟩) :=
          json_store_expr_step db tb do' to' i n cap 1 0
            (storedU64 m₀ tblk tb (to' + 8 * 0) 1)
            (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 1)))
            (.const (.int 0) .u64) (.ret (some (.const (.int 1) .u64))) .stop
            (by simp [evalExpr]) hm1blk hb1q (by decide) hal hc1q (by decide)
        have hstep8 : Step ⟨jsonLoopEnv db tb do' to' i n cap,
            storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 1)
              (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 1)))
              tb (to' + 8 * 1) 0,
            .ret (some (.const (.int 1) .u64)), .stop⟩
            (.ret (.int 1) _) :=
          Step.retSomeResume (by simp [evalExpr]) (ResumeRet.stop _ _ (.int 1))
        have hm1load : (storedU64 m₀ tblk tb (to' + 8 * 0) 1).load .u64 tb to' = .ok (.int 1) :=
          storedU64_load (m := m₀) (blk := tblk) (b := tb) (o := to') (w := 1)
            htb hb0 hal (by decide) (by decide)
        have hm2load : (storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 1)
              (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 1)))
              tb (to' + 8 * 1) 0).load .u64 tb to' = .ok (.int 1) := by
          have hfr := storedU64_load_other (m := storedU64 m₀ tblk tb (to' + 8 * 0) 1)
            (blk := tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 1)))
            (b := tb) (o := to') (o' := to' + 8 * 1) (w := 0) hm1blk hb0 hal
            (Or.inl (Nat.le_refl _))
          rw [hfr]
          exact hm1load
        have hm2load1 : (storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 1)
              (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 1)))
              tb (to' + 8 * 1) 0).load .u64 tb (to' + 8) = .ok (.int 0) :=
          storedU64_load (m := storedU64 m₀ tblk tb (to' + 8 * 0) 1)
            (blk := tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 1)))
            (b := tb) (o := to' + 8 * 1) (w := 0) hm1blk hb1q hal1 (by decide) (by decide)
        refine ⟨.int 1, storedU64 (storedU64 m₀ tblk tb (to' + 8 * 0) 1)
          (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 1)))
          tb (to' + 8 * 1) 0, ?_, ?_⟩
        · exact HaltsTo.step hstep1 (HaltsTo.step hstep2 (HaltsTo.step hstep3
            (HaltsTo.step hstep4 (HaltsTo.step hstep5 (HaltsTo.step hstep6
            (HaltsTo.step hstep7 (HaltsTo.ret hstep8)))))))
        · refine ⟨db, tb, do', to', n, cap, rfl,
            Or.inr ⟨hn8, Or.inr (Or.inr ⟨?_, rfl, ⟨?_, ?_⟩, ?_⟩)⟩⟩
          · intro hacc
            obtain ⟨k, hk, hpk, hnk', hnullk⟩ := hacc
            have hik : k = i := ws_stop_unique hi hpre hstop hk hpk hnk'
            subst hik
            exact hnull ⟨hk, hnullk⟩
          · simpa [Json.Abi.statusWord, Json.Abi.statusCode, invalidHeader] using hm2load
          · simpa [Json.Abi.offsetWord, invalidHeader] using hm2load1
          · have hf0 : jsonFrame m₀ m₀ tb to' 16 := jsonFrame_refl m₀ tb to' 16
            have hf1 : jsonFrame m₀ (storedU64 m₀ tblk tb (to' + 8 * 0) 1) tb to' 16 :=
              jsonFrame_store (o := to' + 8 * 0) (len := 16) (w := 1) hf0 htb
                ⟨Nat.le_refl _, Nat.add_le_add_left (by decide : 8 ≤ 16) to'⟩
            exact jsonFrame_store (o := to' + 8 * 1) (len := 16) (w := 0) hf1 hm1blk
              ⟨Nat.le_add_right to' 8, Nat.le_refl _⟩

/-! ## The whitespace loop -/

def jsonWsInv (db tb : Block) (do' to' : Offset) (n cap : Nat) (m₀ : Mem) : Env → Mem → Prop :=
  fun env m => ∃ i, i ≤ n ∧ m = m₀ ∧
    env = jsonLoopEnv db tb do' to' i n cap ∧ wsPrefix m₀ db do' 0 i

def jsonVar (env : Env) (m : Mem) : Nat :=
  match env "n", env "i" with
  | some (.int n), some (.int i) => n.toNat - i.toNat
  | _, _ => 0

private theorem jsonVar_env (db tb : Block) (do' to' : Offset) (i n cap : Nat) (m : Mem) :
    jsonVar (jsonLoopEnv db tb do' to' i n cap) m = n - i := by
  simp [jsonVar, jsonLoopEnv_i, jsonLoopEnv_n]

theorem json_ws_total_for
    (blk : Alloc) (db tb : Block) (do' to' : Offset) (n cap : Nat) (m₀ : Mem)
    (tail : Stmt) (P : Val → Mem → Prop)
    (hblk : m₀.blocks db = some blk)
    (htape : jsonTapePre m₀ tb to' cap)
    (hinb : m₀.inBounds db do' n = true)
    (hn : n < 2 ^ 64)
    (hn8 : n ≤ 8)
    (hread : wsReadable m₀ db do' n)
    (hcap64 : cap < 2 ^ 64)
    (htail : ∀ (i : Nat), i ≤ n → wsPrefix m₀ db do' 0 i →
      (i = n ∨ wsNonWs m₀ db do' i) →
      ∃ v m', HaltsTo ⟨jsonLoopEnv db tb do' to' i n cap, m₀, tail, .stop⟩ (.ret v m') ∧
        P v m') :
    ∃ v m', HaltsTo ⟨jsonLoopEnv db tb do' to' 0 n cap, m₀,
        .while parserWsCond parserWsBody, .seq tail .stop⟩ (.ret v m') ∧ P v m' := by

  have hinit : jsonWsInv db tb do' to' n cap m₀ (jsonLoopEnv db tb do' to' 0 n cap) m₀ := by
    refine ⟨0, Nat.zero_le n, rfl, rfl, ?_⟩
    intro k hk0 hk1
    omega
  have hpass : ∀ (env : Env) (m : Mem), jsonWsInv db tb do' to' n cap m₀ env m →
      evalCond env m parserWsCond = .ok true →
      (∃ env' m', jsonWsInv db tb do' to' n cap m₀ env' m' ∧
        evalCond env' m' parserWsCond = .ok true ∧ jsonVar env' m' < jsonVar env m ∧
        Steps ⟨env, m, parserWsBody, .loop parserWsCond parserWsBody (.seq tail .stop)⟩
          ⟨env', m', parserWsBody, .loop parserWsCond parserWsBody (.seq tail .stop)⟩)
      ∨ (∃ o, (∃ (v : Val) (m' : Mem), o = Outcome.ret v m' ∧
          P v m') ∧
        HaltsTo ⟨env, m, parserWsBody, .loop parserWsCond parserWsBody (.seq tail .stop)⟩ o) := by
    intro env m hI hc
    rcases hI with ⟨i, hin_le, hm, henv, hpre⟩
    subst hm
    subst henv
    have hi64 : i < 2 ^ 64 := by omega
    have hin : i < n := by
      by_cases hlt : i < n
      · exact hlt
      · exfalso
        have hf := json_ws_cond_false_lt (jsonLoopEnv db tb do' to' i n cap) m i n
          (jsonLoopEnv_i db tb do' to' i n cap) (jsonLoopEnv_n db tb do' to' i n cap) hi64 hn hlt
        rw [hf] at hc
        simp at hc
    have hsize : do' + n ≤ blk.size := by simpa [Mem.inBounds, hblk] using hinb
    obtain ⟨x, hx⟩ := hread i hin
    have hbnd : do' + i + 1 ≤ blk.size := by
      have h1 : i + 1 ≤ n := by omega
      exact Nat.le_trans (Nat.add_le_add_left h1 do') hsize
    have hload : evalExpr (jsonLoopEnv db tb do' to' i n cap) m parserWsLoad = .ok (.int x) :=
      json_load_eval _ m blk db do' i x (jsonLoopEnv_data db tb do' to' i n cap)
        (jsonLoopEnv_i db tb do' to' i n cap) hi64 hblk hbnd hx
    have hsplit := json_ws_cond_true_split (jsonLoopEnv db tb do' to' i n cap) m i n x
      (jsonLoopEnv_i db tb do' to' i n cap) (jsonLoopEnv_n db tb do' to' i n cap) hi64 hn hload hc
    have hcur : isWhitespace x := hsplit.2
    have hi1 : i + 1 < 2 ^ 64 := by omega
    have hpre' : wsPrefix m db do' 0 (i + 1) := wsPrefix_snoc hpre hx hcur
    by_cases hnext : i + 1 < n
    · obtain ⟨x1, hx1⟩ := hread (i + 1) hnext
      have hbnd1 : do' + (i + 1) + 1 ≤ blk.size := by
        have h1 : (i + 1) + 1 ≤ n := by omega
        exact Nat.le_trans (Nat.add_le_add_left h1 do') hsize
      have hload1 : evalExpr (jsonLoopEnv db tb do' to' (i + 1) n cap) m parserWsLoad =
          .ok (.int x1) :=
        json_load_eval _ m blk db do' (i + 1) x1 (jsonLoopEnv_data db tb do' to' (i + 1) n cap)
          (jsonLoopEnv_i db tb do' to' (i + 1) n cap) (by omega) hblk hbnd1 hx1
      by_cases hw1 : isWhitespace x1
      · left
        have hcond1 : evalCond (jsonLoopEnv db tb do' to' (i + 1) n cap) m parserWsCond = .ok true :=
          json_ws_cond_true _ m (i + 1) n x1 (jsonLoopEnv_i db tb do' to' (i + 1) n cap)
            (jsonLoopEnv_n db tb do' to' (i + 1) n cap) (by omega) hn hnext hload1 hw1
        refine ⟨jsonLoopEnv db tb do' to' (i + 1) n cap, m,
          ⟨i + 1, by omega, rfl, rfl, hpre'⟩, hcond1, ?_, ?_⟩
        · rw [jsonVar_env, jsonVar_env]
          omega
        · have hstep : stepFun ⟨jsonLoopEnv db tb do' to' i n cap, m, parserWsBody,
              .loop parserWsCond parserWsBody (.seq tail .stop)⟩ =
              .step ⟨jsonLoopEnv db tb do' to' (i + 1) n cap, m, parserWsBody,
                .loop parserWsCond parserWsBody (.seq tail .stop)⟩ := by
            simp [stepFun, parserWsBody, json_inc db tb do' to' i n cap m hi1,
              jsonLoopEnv_update, finish, hcond1]
          exact Steps.step (by simpa [hstep] using Step_stepFun ⟨jsonLoopEnv db tb do' to' i n cap,
            m, parserWsBody, .loop parserWsCond parserWsBody (.seq tail .stop)⟩) (.refl _)
      · right
        have hcond0 : evalCond (jsonLoopEnv db tb do' to' (i + 1) n cap) m parserWsCond = .ok false :=
          json_ws_cond_false_nonws _ m (i + 1) n x1 (jsonLoopEnv_i db tb do' to' (i + 1) n cap)
            (jsonLoopEnv_n db tb do' to' (i + 1) n cap) (by omega) hn hnext hload1 hw1
        have hstep : stepFun ⟨jsonLoopEnv db tb do' to' i n cap, m, parserWsBody,
            .loop parserWsCond parserWsBody (.seq tail .stop)⟩ =
            .step ⟨jsonLoopEnv db tb do' to' (i + 1) n cap, m, tail, .stop⟩ := by
          simp [stepFun, parserWsBody, json_inc db tb do' to' i n cap m hi1,
            jsonLoopEnv_update, finish, hcond0]
        have hstep' : Step ⟨jsonLoopEnv db tb do' to' i n cap, m, parserWsBody,
            .loop parserWsCond parserWsBody (.seq tail .stop)⟩
            (.step ⟨jsonLoopEnv db tb do' to' (i + 1) n cap, m, tail, .stop⟩) := by
          simpa [hstep] using Step_stepFun ⟨jsonLoopEnv db tb do' to' i n cap, m, parserWsBody,
            .loop parserWsCond parserWsBody (.seq tail .stop)⟩
        obtain ⟨v, m', hhalts, hpost⟩ :=
          htail (i + 1) (by omega) hpre' (Or.inr ⟨x1, hx1, hw1⟩)
        exact ⟨.ret v m', ⟨v, m', rfl, hpost⟩, HaltsTo.step hstep' hhalts⟩
    · right
      have heq : i + 1 = n := by omega
      have hcond0 : evalCond (jsonLoopEnv db tb do' to' (i + 1) n cap) m parserWsCond = .ok false :=
        json_ws_cond_false_lt _ m (i + 1) n (jsonLoopEnv_i db tb do' to' (i + 1) n cap)
          (jsonLoopEnv_n db tb do' to' (i + 1) n cap) (by omega) hn (by omega)
      have hstep : stepFun ⟨jsonLoopEnv db tb do' to' i n cap, m, parserWsBody,
          .loop parserWsCond parserWsBody (.seq tail .stop)⟩ =
          .step ⟨jsonLoopEnv db tb do' to' (i + 1) n cap, m, tail, .stop⟩ := by
        simp [stepFun, parserWsBody, json_inc db tb do' to' i n cap m hi1,
          jsonLoopEnv_update, finish, hcond0]
      have hstep' : Step ⟨jsonLoopEnv db tb do' to' i n cap, m, parserWsBody,
          .loop parserWsCond parserWsBody (.seq tail .stop)⟩
          (.step ⟨jsonLoopEnv db tb do' to' (i + 1) n cap, m, tail, .stop⟩) := by
        simpa [hstep] using Step_stepFun ⟨jsonLoopEnv db tb do' to' i n cap, m, parserWsBody,
          .loop parserWsCond parserWsBody (.seq tail .stop)⟩
      obtain ⟨v, m', hhalts, hpost⟩ :=
        htail (i + 1) (by omega) hpre' (Or.inl heq)
      exact ⟨.ret v m', ⟨v, m', rfl, hpost⟩, HaltsTo.step hstep' hhalts⟩
  have hexit : ∀ (env : Env) (m : Mem), jsonWsInv db tb do' to' n cap m₀ env m →
      evalCond env m parserWsCond = .ok false →
      ∃ o, (∃ (v : Val) (m' : Mem), o = Outcome.ret v m' ∧ P v m') ∧
        HaltFrom (finish env m (.seq tail .stop)) o := by
    intro env m hI hc
    rcases hI with ⟨i, hin_le, hm, henv, hpre⟩
    subst hm
    subst henv
    have hi64 : i < 2 ^ 64 := by omega
    have hcases : i = n ∨ wsNonWs m db do' i := by
      by_cases hin : i < n
      · right
        have hsize : do' + n ≤ blk.size := by simpa [Mem.inBounds, hblk] using hinb
        obtain ⟨x, hx⟩ := hread i hin
        have hbnd : do' + i + 1 ≤ blk.size := by
          have h1 : i + 1 ≤ n := by omega
          exact Nat.le_trans (Nat.add_le_add_left h1 do') hsize
        have hload : evalExpr (jsonLoopEnv db tb do' to' i n cap) m parserWsLoad = .ok (.int x) :=
          json_load_eval _ m blk db do' i x (jsonLoopEnv_data db tb do' to' i n cap)
            (jsonLoopEnv_i db tb do' to' i n cap) hi64 hblk hbnd hx
        exact ⟨x, hx, json_ws_cond_false_split (jsonLoopEnv db tb do' to' i n cap) m i n x
          (jsonLoopEnv_i db tb do' to' i n cap) (jsonLoopEnv_n db tb do' to' i n cap) hi64 hn
          hin hload hc⟩
      · left
        omega
    have hfin : finish (jsonLoopEnv db tb do' to' i n cap) m
        (.seq tail .stop) =
        .step ⟨jsonLoopEnv db tb do' to' i n cap, m, tail, .stop⟩ := rfl
    obtain ⟨v, m', hhalts, hpost⟩ :=
      htail i hin_le hpre hcases
    exact ⟨.ret v m', ⟨v, m', rfl, hpost⟩, by rw [hfin]; exact HaltFrom.step hhalts⟩
  have hfault : ∀ (env : Env) (m : Mem) (f : Fault), jsonWsInv db tb do' to' n cap m₀ env m →
      evalCond env m parserWsCond = .error f →
      (∃ (v : Val) (m' : Mem), Outcome.fault f = Outcome.ret v m' ∧ P v m') := by
    intro env m f hI herr
    rcases hI with ⟨i, hin_le, hm, henv, hpre⟩
    subst hm
    subst henv
    have hi64 : i < 2 ^ 64 := by omega
    by_cases hin : i < n
    · have hsize : do' + n ≤ blk.size := by simpa [Mem.inBounds, hblk] using hinb
      obtain ⟨x, hx⟩ := hread i hin
      have hbnd : do' + i + 1 ≤ blk.size := by
        have h1 : i + 1 ≤ n := by omega
        exact Nat.le_trans (Nat.add_le_add_left h1 do') hsize
      have hload : evalExpr (jsonLoopEnv db tb do' to' i n cap) m parserWsLoad = .ok (.int x) :=
        json_load_eval _ m blk db do' i x (jsonLoopEnv_data db tb do' to' i n cap)
          (jsonLoopEnv_i db tb do' to' i n cap) hi64 hblk hbnd hx
      by_cases hw : isWhitespace x
      · rw [json_ws_cond_true (jsonLoopEnv db tb do' to' i n cap) m i n x
          (jsonLoopEnv_i db tb do' to' i n cap) (jsonLoopEnv_n db tb do' to' i n cap) hi64 hn
          hin hload hw] at herr
        simp at herr
      · rw [json_ws_cond_false_nonws (jsonLoopEnv db tb do' to' i n cap) m i n x
          (jsonLoopEnv_i db tb do' to' i n cap) (jsonLoopEnv_n db tb do' to' i n cap) hi64 hn
          hin hload hw] at herr
        simp at herr
    · rw [json_ws_cond_false_lt (jsonLoopEnv db tb do' to' i n cap) m i n
        (jsonLoopEnv_i db tb do' to' i n cap) (jsonLoopEnv_n db tb do' to' i n cap) hi64 hn
        hin] at herr
      simp at herr
  obtain ⟨o, hP, hhalts⟩ :=
    while_rule (c := parserWsCond) (body := parserWsBody) (k := .seq tail .stop)
      (env₀ := jsonLoopEnv db tb do' to' 0 n cap) (m₀ := m₀)
      (I := jsonWsInv db tb do' to' n cap m₀) (V := jsonVar)
      (P := fun o => ∃ (v : Val) (m' : Mem), o = Outcome.ret v m' ∧
        P v m')
      hinit hpass hexit hfault
  rcases hP with ⟨v, m', rfl, hpost⟩
  exact ⟨v, m', hhalts, hpost⟩

theorem json_ws_total
    (blk : Alloc) (db tb : Block) (do' to' : Offset) (n cap : Nat) (m₀ : Mem)
    (hblk : m₀.blocks db = some blk)
    (htape : jsonTapePre m₀ tb to' cap)
    (hinb : m₀.inBounds db do' n = true)
    (hn : n < 2 ^ 64)
    (hn8 : n ≤ 8)
    (hread : wsReadable m₀ db do' n)
    (hcap64 : cap < 2 ^ 64) :
    ∃ v m', HaltsTo ⟨jsonLoopEnv db tb do' to' 0 n cap, m₀,
        .while parserWsCond parserWsBody, .seq parserTail .stop⟩ (.ret v m') ∧
      jsonParsePost [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m₀ v m' := by
  exact json_ws_total_for blk db tb do' to' n cap m₀ parserTail
    (fun v m' => jsonParsePost [.ptr db do', .int (n : Int), .ptr tb to',
      .int (cap : Int)] m₀ v m')
    hblk htape hinb hn hn8 hread hcap64
    (fun i hi hpre hstop =>
      json_tail_total db tb do' to' i n cap m₀ htape hinb hn hn8 hread hi hpre hstop hcap64)

/-! ## Entry-to-return total correctness -/

theorem jsonParse_totalCorrect :
    SatisfiesTotal jsonParseFunc jsonParseContract := by
  intro args m hpre
  rcases hpre with ⟨db, tb, do', to', n, cap, hargs, hn64, hcap64, htape, hinp⟩
  subst hargs
  have hstep1 : Step ⟨jsonEnv db tb do' to' n cap, m, jsonParseFunc.body, .stop⟩
      (.step ⟨jsonEnv db tb do' to' n cap, m, .assign (.local "i") (.const (.int 0) .u64),
        .seq (.seq (.ite parserLimitCond parserLimitThen .skip)
          (.seq (.while parserWsCond parserWsBody) parserTail)) .stop⟩) := Step.seq
  have hstep2 : Step ⟨jsonEnv db tb do' to' n cap, m,
      .assign (.local "i") (.const (.int 0) .u64),
      .seq (.seq (.ite parserLimitCond parserLimitThen .skip)
        (.seq (.while parserWsCond parserWsBody) parserTail)) .stop⟩
      (.step ⟨jsonLoopEnv db tb do' to' 0 n cap, m,
        .seq (.ite parserLimitCond parserLimitThen .skip)
          (.seq (.while parserWsCond parserWsBody) parserTail), .stop⟩) := by
    simpa [step_json_assign_i db tb do' to' n cap m] using
      Step_stepFun ⟨jsonEnv db tb do' to' n cap, m, .assign (.local "i") (.const (.int 0) .u64),
        .seq (.seq (.ite parserLimitCond parserLimitThen .skip)
          (.seq (.while parserWsCond parserWsBody) parserTail)) .stop⟩
  have hstep3 : Step ⟨jsonLoopEnv db tb do' to' 0 n cap, m,
      .seq (.ite parserLimitCond parserLimitThen .skip)
        (.seq (.while parserWsCond parserWsBody) parserTail), .stop⟩
      (.step ⟨jsonLoopEnv db tb do' to' 0 n cap, m,
        .ite parserLimitCond parserLimitThen .skip,
        .seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop⟩) := Step.seq
  by_cases h8 : 8 < n
  · have hcond : evalCond (jsonLoopEnv db tb do' to' 0 n cap) m parserLimitCond = .ok true :=
      json_limit_cond_gt db tb do' to' 0 n cap m hn64 h8
    have hstep4 : Step ⟨jsonLoopEnv db tb do' to' 0 n cap, m,
        .ite parserLimitCond parserLimitThen .skip,
        .seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' 0 n cap, m, parserLimitThen,
          .seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop⟩) := Step.iteTrue hcond
    have hstep5 : Step ⟨jsonLoopEnv db tb do' to' 0 n cap, m, parserLimitThen,
        .seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' 0 n cap, m,
          .assign (parserTapeIdx 0) (.const (.int 2) .u64),
          .seq (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
            (.ret (some (.const (.int 2) .u64))))
            (.seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop)⟩) := Step.seq
    cases htb : m.blocks tb with
    | none =>
        have hin0 : m.inBounds tb to' 8 = true := htape.2.1
        simp [Mem.inBounds, htb] at hin0
    | some tblk =>
      have hin0 : m.inBounds tb to' 8 = true := htape.2.1
      have hw0 : m.writable tb to' 8 = true := htape.2.2.1
      have hin1 : m.inBounds tb (to' + 8) 8 = true := htape.2.2.2.1
      have hw1 : m.writable tb (to' + 8) 8 = true := htape.2.2.2.2.1
      have hb0 : to' + 8 ≤ tblk.size := by simpa [Mem.inBounds, htb] using hin0
      have hc0 : tblk.canWrite to' 8 = true := by simpa [Mem.writable, htb] using hw0
      have hb1 : (to' + 8) + 8 ≤ tblk.size := by simpa [Mem.inBounds, htb] using hin1
      have hc1 : tblk.canWrite (to' + 8) 8 = true := by simpa [Mem.writable, htb] using hw1
      have hal : to' % 8 = 0 := htape.1
      have hstep6 : Step ⟨jsonLoopEnv db tb do' to' 0 n cap, m,
          .assign (parserTapeIdx 0) (.const (.int 2) .u64),
          .seq (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
            (.ret (some (.const (.int 2) .u64))))
            (.seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop)⟩
          (.step ⟨jsonLoopEnv db tb do' to' 0 n cap, storedU64 m tblk tb (to' + 8 * 0) 2,
            .seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
              (.ret (some (.const (.int 2) .u64))),
            .seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop⟩) :=
        json_store_expr_step db tb do' to' 0 n cap 0 2 m tblk (.const (.int 2) .u64)
          (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
            (.ret (some (.const (.int 2) .u64))))
          (.seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop)
          (by simp [evalExpr]) htb (by simpa using hb0) (by decide) hal hc0 (by decide)
      have hstep7 : Step ⟨jsonLoopEnv db tb do' to' 0 n cap, storedU64 m tblk tb (to' + 8 * 0) 2,
          .seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
            (.ret (some (.const (.int 2) .u64))),
          .seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop⟩
          (.step ⟨jsonLoopEnv db tb do' to' 0 n cap, storedU64 m tblk tb (to' + 8 * 0) 2,
            .assign (parserTapeIdx 1) (.const (.int 0) .u64),
            .seq (.ret (some (.const (.int 2) .u64)))
              (.seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop)⟩) := Step.seq
      have hm1blk : (storedU64 m tblk tb (to' + 8 * 0) 2).blocks tb =
          some (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 2))) :=
        storedU64_blocks_self m tblk tb (to' + 8 * 0) 2
      have hb1q : to' + 8 * 1 + 8 ≤
          (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 2))).size := by
        simpa [Alloc.writeRange_size] using hb1
      have hc1q : (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 2))).canWrite
          (to' + 8 * 1) 8 = true := by
        simpa [Alloc.canWrite, Alloc.writeRange] using hc1
      have hal1 : (to' + 8 * 1) % 8 = 0 := by simp [hal]
      have hstep8 : Step ⟨jsonLoopEnv db tb do' to' 0 n cap, storedU64 m tblk tb (to' + 8 * 0) 2,
          .assign (parserTapeIdx 1) (.const (.int 0) .u64),
          .seq (.ret (some (.const (.int 2) .u64)))
            (.seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop)⟩
          (.step ⟨jsonLoopEnv db tb do' to' 0 n cap,
            storedU64 (storedU64 m tblk tb (to' + 8 * 0) 2)
              (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 2)))
              tb (to' + 8 * 1) 0,
            .ret (some (.const (.int 2) .u64)),
            .seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop⟩) :=
        json_store_expr_step db tb do' to' 0 n cap 1 0
          (storedU64 m tblk tb (to' + 8 * 0) 2)
          (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 2)))
          (.const (.int 0) .u64) (.ret (some (.const (.int 2) .u64)))
          (.seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop)
          (by simp [evalExpr]) hm1blk hb1q (by decide) hal hc1q (by decide)
      have hstep9 : Step ⟨jsonLoopEnv db tb do' to' 0 n cap,
          storedU64 (storedU64 m tblk tb (to' + 8 * 0) 2)
            (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 2)))
            tb (to' + 8 * 1) 0,
          .ret (some (.const (.int 2) .u64)),
          .seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop⟩
          (.ret (.int 2) (storedU64 (storedU64 m tblk tb (to' + 8 * 0) 2)
            (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 2)))
            tb (to' + 8 * 1) 0)) :=
        Step.retSomeResume (by simp [evalExpr])
          (ResumeRet.seq (ResumeRet.stop _ _ (.int 2)))
      have hm1load : (storedU64 m tblk tb (to' + 8 * 0) 2).load .u64 tb to' = .ok (.int 2) :=
        storedU64_load (m := m) (blk := tblk) (b := tb) (o := to') (w := 2)
          htb hb0 hal (by decide) (by decide)
      have hm2load : (storedU64 (storedU64 m tblk tb (to' + 8 * 0) 2)
            (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 2)))
            tb (to' + 8 * 1) 0).load .u64 tb to' = .ok (.int 2) := by
        have hfr := storedU64_load_other (m := storedU64 m tblk tb (to' + 8 * 0) 2)
          (blk := tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 2)))
          (b := tb) (o := to') (o' := to' + 8 * 1) (w := 0) hm1blk hb0 hal
          (Or.inl (Nat.le_refl _))
        rw [hfr]
        exact hm1load
      have hm2load1 : (storedU64 (storedU64 m tblk tb (to' + 8 * 0) 2)
            (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 2)))
            tb (to' + 8 * 1) 0).load .u64 tb (to' + 8) = .ok (.int 0) :=
        storedU64_load (m := storedU64 m tblk tb (to' + 8 * 0) 2)
          (blk := tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 2)))
          (b := tb) (o := to' + 8 * 1) (w := 0) hm1blk hb1q hal1 (by decide) (by decide)
      refine ⟨.int 2, storedU64 (storedU64 m tblk tb (to' + 8 * 0) 2)
        (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 2)))
        tb (to' + 8 * 1) 0, ?_, ?_⟩
      · exact HaltsTo.step hstep1 (HaltsTo.step hstep2 (HaltsTo.step hstep3
          (HaltsTo.step hstep4 (HaltsTo.step hstep5 (HaltsTo.step hstep6
          (HaltsTo.step hstep7 (HaltsTo.step hstep8 (HaltsTo.ret hstep9))))))))
      · refine ⟨db, tb, do', to', n, cap, rfl, Or.inl ⟨h8, rfl, ⟨?_, ?_⟩, ?_⟩⟩
        · simpa [Json.Abi.statusWord, Json.Abi.statusCode, tooLongHeader] using hm2load
        · simpa [Json.Abi.offsetWord, tooLongHeader] using hm2load1
        · have hf0 : jsonFrame m m tb to' 16 := jsonFrame_refl m tb to' 16
          have hf1 : jsonFrame m (storedU64 m tblk tb (to' + 8 * 0) 2) tb to' 16 :=
            jsonFrame_store (o := to' + 8 * 0) (len := 16) (w := 2) hf0 htb
              ⟨Nat.le_refl _, Nat.add_le_add_left (by decide : 8 ≤ 16) to'⟩
          exact jsonFrame_store (o := to' + 8 * 1) (len := 16) (w := 0) hf1 hm1blk
            ⟨Nat.le_add_right to' 8, Nat.le_refl _⟩
  · have hcond : evalCond (jsonLoopEnv db tb do' to' 0 n cap) m parserLimitCond = .ok false :=
      json_limit_cond_le db tb do' to' 0 n cap m hn64 h8
    have hstep4 : Step ⟨jsonLoopEnv db tb do' to' 0 n cap, m,
        .ite parserLimitCond parserLimitThen .skip,
        .seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' 0 n cap, m, .skip,
          .seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop⟩) := Step.iteFalse hcond
    have hstep5 : Step ⟨jsonLoopEnv db tb do' to' 0 n cap, m, .skip,
        .seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' 0 n cap, m,
          .seq (.while parserWsCond parserWsBody) parserTail, .stop⟩) :=
      Step.skip (Resume.seq _ _ _ _)
    have hstep6 : Step ⟨jsonLoopEnv db tb do' to' 0 n cap, m,
        .seq (.while parserWsCond parserWsBody) parserTail, .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' 0 n cap, m,
          .while parserWsCond parserWsBody, .seq parserTail .stop⟩) := Step.seq
    have hn8 : n ≤ 8 := by
      rcases hinp with hbig | hsl
      · omega
      · exact hsl.1
    rcases hinp with hbig | hsl
    · omega
    · obtain ⟨-, hinb, hread⟩ := hsl
      cases hdb : m.blocks db with
      | none => simp [Mem.inBounds, hdb] at hinb
      | some dblk =>
        obtain ⟨v, m', hhalts, hpost⟩ :=
          json_ws_total dblk db tb do' to' n cap m hdb htape hinb hn64 hn8 hread hcap64
        refine ⟨v, m', ?_, ?_⟩
        · exact HaltsTo.step hstep1 (HaltsTo.step hstep2 (HaltsTo.step hstep3
            (HaltsTo.step hstep4 (HaltsTo.step hstep5 (HaltsTo.step hstep6 hhalts)))))
        · exact hpost

/-! ## Corollaries: null document, invalid input, and limit -/

theorem jsonParse_null_slice
    {db tb : Block} {do' to' : Offset} {m : Mem} {k cap : Nat}
    (hpre : jsonParsePre [.ptr db do', .int ((k + 4 : Nat) : Int), .ptr tb to',
      .int (cap : Int)] m)
    (hk : k + 4 ≤ 8)
    (hws : wsPrefix m db do' 0 k)
    (hnw : wsNonWs m db do' k)
    (hnull : jsonNullAt m db do' k)
    (hcap : 3 ≤ cap) :
    ∃ m', HaltsTo (initState jsonParseFunc
        [.ptr db do', .int ((k + 4 : Nat) : Int), .ptr tb to', .int (cap : Int)] m)
        (.ret (.int 0) m') ∧
      m'.load .u64 tb to' = .ok (.int (Json.Abi.statusWord okHeader : Int)) ∧
      m'.load .u64 tb (to' + 8) = .ok (.int (Json.Abi.offsetWord okHeader : Int)) ∧
      m'.load .u64 tb (to' + 16) = .ok (.int (encodeRecord .null k (k + 4) : Int)) ∧
      decodeRecord (encodeRecord .null k (k + 4)) = some ⟨.null, k, k + 4⟩ ∧
      (Json.Abi.encodeTape okHeader [⟨.null, k, k + 4⟩]).length = 24 ∧
      jsonFrame m m' tb to' 24 := by
  obtain ⟨v, m', hhalts, hpost⟩ := jsonParse_totalCorrect _ _ hpre
  rcases hpost with ⟨db', tb', do'', to'', n', cap', hargs', hcase⟩
  simp only [List.cons.injEq, and_true] at hargs'
  rcases hargs' with ⟨e1, e2, e3, e4⟩
  injection e1 with hdb hdo
  injection e2 with h2
  have hn' : k + 4 = n' := by exact_mod_cast h2
  injection e3 with htb hto
  injection e4 with h4
  have hcap' : cap = cap' := by exact_mod_cast h4
  subst hdb
  subst hdo
  subst htb
  subst hto
  subst hn'
  subst hcap'
  rcases hcase with ⟨h8, -, -, -⟩ | ⟨hnle, hinner⟩
  · exfalso
    omega
  · rcases hinner with ⟨k', hk', hpk', hnk', hnull', hcap3, hv0, hw, hld, hf⟩
      | ⟨hc3, hacc, hv4, hw4, hf4⟩ | ⟨hnacc, hv1, hw1, hf1⟩
    · have hik : k' = k :=
        ws_stop_unique (i := k) (n := k + 4) (k := k') (by omega) hws (Or.inr hnw) hk' hpk' hnk'
      rw [hik] at hld
      refine ⟨m', ?_, hw.1, hw.2, ?_, decodeRecord_encodeRecord_null (by omega),
        json_tape_extent k, hf⟩
      · rw [hv0] at hhalts
        exact hhalts
      · rw [json_record_word_form]
        exact hld
    · exfalso
      omega
    · exact absurd ⟨k, Nat.le_refl _, hws, hnw, hnull⟩ hnacc

theorem jsonParse_invalid_return
    {db tb : Block} {do' to' : Offset} {m : Mem} {n cap : Nat}
    (hpre : jsonParsePre [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m)
    (hn : n ≤ 8)
    (hno : ¬ jsonNullAccepted m db do' n) :
    ∃ m', HaltsTo (initState jsonParseFunc
        [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m)
        (.ret (.int 1) m') ∧
      m'.load .u64 tb to' = .ok (.int (Json.Abi.statusWord invalidHeader : Int)) ∧
      m'.load .u64 tb (to' + 8) = .ok (.int (Json.Abi.offsetWord invalidHeader : Int)) ∧
      jsonFrame m m' tb to' 16 := by
  obtain ⟨v, m', hhalts, hpost⟩ := jsonParse_totalCorrect _ _ hpre
  rcases hpost with ⟨db', tb', do'', to'', n', cap', hargs', hcase⟩
  simp only [List.cons.injEq, and_true] at hargs'
  rcases hargs' with ⟨e1, e2, e3, e4⟩
  injection e1 with hdb hdo
  injection e2 with h2
  have hn' : n = n' := by exact_mod_cast h2
  injection e3 with htb hto
  injection e4 with h4
  have hcap' : cap = cap' := by exact_mod_cast h4
  subst hdb
  subst hdo
  subst htb
  subst hto
  subst hn'
  subst hcap'
  rcases hcase with ⟨h8, -, -, -⟩ | ⟨hnle, hinner⟩
  · exfalso
    omega
  · rcases hinner with ⟨k', hk', hpk', hnk', hnull', hcap3, hv0, hw, hld, hf⟩
      | ⟨hc3, hacc, hv4, hw4, hf4⟩ | ⟨hnacc, hv1, hw1, hf1⟩
    · exact absurd ⟨k', hk', hpk', hnk', hnull'⟩ hno
    · exact absurd hacc hno
    · refine ⟨m', ?_, hw1.1, hw1.2, hf1⟩
      rw [hv1] at hhalts
      exact hhalts

theorem jsonParse_limit_return
    {db tb : Block} {do' to' : Offset} {m : Mem} {n cap : Nat}
    (hpre : jsonParsePre [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m)
    (hn : 8 < n) :
    ∃ m', HaltsTo (initState jsonParseFunc
        [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] m)
        (.ret (.int 2) m') ∧
      m'.load .u64 tb to' = .ok (.int (Json.Abi.statusWord tooLongHeader : Int)) ∧
      m'.load .u64 tb (to' + 8) = .ok (.int (Json.Abi.offsetWord tooLongHeader : Int)) ∧
      jsonFrame m m' tb to' 16 := by
  obtain ⟨db', tb', do'', to'', n', cap', hargs, hn64, hcap64, htape, hinp⟩ := hpre
  simp only [List.cons.injEq, and_true] at hargs
  rcases hargs with ⟨e1, e2, e3, e4⟩
  injection e1 with hdb hdo
  injection e2 with h2
  injection e3 with htb hto
  have hn'' : n' = n := by exact_mod_cast h2.symm
  injection e4 with h4
  have hcap'' : cap' = cap := by exact_mod_cast h4.symm
  subst db'
  subst do''
  subst tb'
  subst to''
  subst n'
  subst cap'
  have hstep1 : Step ⟨jsonEnv db tb do' to' n cap, m, jsonParseFunc.body, .stop⟩
      (.step ⟨jsonEnv db tb do' to' n cap, m, .assign (.local "i") (.const (.int 0) .u64),
        .seq (.seq (.ite parserLimitCond parserLimitThen .skip)
          (.seq (.while parserWsCond parserWsBody) parserTail)) .stop⟩) := Step.seq
  have hstep2 : Step ⟨jsonEnv db tb do' to' n cap, m,
      .assign (.local "i") (.const (.int 0) .u64),
      .seq (.seq (.ite parserLimitCond parserLimitThen .skip)
        (.seq (.while parserWsCond parserWsBody) parserTail)) .stop⟩
      (.step ⟨jsonLoopEnv db tb do' to' 0 n cap, m,
        .seq (.ite parserLimitCond parserLimitThen .skip)
          (.seq (.while parserWsCond parserWsBody) parserTail), .stop⟩) := by
    simpa [step_json_assign_i db tb do' to' n cap m] using
      Step_stepFun ⟨jsonEnv db tb do' to' n cap, m, .assign (.local "i") (.const (.int 0) .u64),
        .seq (.seq (.ite parserLimitCond parserLimitThen .skip)
          (.seq (.while parserWsCond parserWsBody) parserTail)) .stop⟩
  have hstep3 : Step ⟨jsonLoopEnv db tb do' to' 0 n cap, m,
      .seq (.ite parserLimitCond parserLimitThen .skip)
        (.seq (.while parserWsCond parserWsBody) parserTail), .stop⟩
      (.step ⟨jsonLoopEnv db tb do' to' 0 n cap, m,
        .ite parserLimitCond parserLimitThen .skip,
        .seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop⟩) := Step.seq
  have hcond : evalCond (jsonLoopEnv db tb do' to' 0 n cap) m parserLimitCond = .ok true :=
    json_limit_cond_gt db tb do' to' 0 n cap m hn64 hn
  have hstep4 : Step ⟨jsonLoopEnv db tb do' to' 0 n cap, m,
      .ite parserLimitCond parserLimitThen .skip,
      .seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop⟩
      (.step ⟨jsonLoopEnv db tb do' to' 0 n cap, m, parserLimitThen,
        .seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop⟩) := Step.iteTrue hcond
  have hstep5 : Step ⟨jsonLoopEnv db tb do' to' 0 n cap, m, parserLimitThen,
      .seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop⟩
      (.step ⟨jsonLoopEnv db tb do' to' 0 n cap, m,
        .assign (parserTapeIdx 0) (.const (.int 2) .u64),
        .seq (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
          (.ret (some (.const (.int 2) .u64))))
          (.seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop)⟩) := Step.seq
  cases htb : m.blocks tb with
  | none =>
      have hin0 : m.inBounds tb to' 8 = true := htape.2.1
      simp [Mem.inBounds, htb] at hin0
  | some tblk =>
    have hin0 : m.inBounds tb to' 8 = true := htape.2.1
    have hw0 : m.writable tb to' 8 = true := htape.2.2.1
    have hin1 : m.inBounds tb (to' + 8) 8 = true := htape.2.2.2.1
    have hw1 : m.writable tb (to' + 8) 8 = true := htape.2.2.2.2.1
    have hb0 : to' + 8 ≤ tblk.size := by simpa [Mem.inBounds, htb] using hin0
    have hc0 : tblk.canWrite to' 8 = true := by simpa [Mem.writable, htb] using hw0
    have hb1 : (to' + 8) + 8 ≤ tblk.size := by simpa [Mem.inBounds, htb] using hin1
    have hc1 : tblk.canWrite (to' + 8) 8 = true := by simpa [Mem.writable, htb] using hw1
    have hal : to' % 8 = 0 := htape.1
    have hstep6 : Step ⟨jsonLoopEnv db tb do' to' 0 n cap, m,
        .assign (parserTapeIdx 0) (.const (.int 2) .u64),
        .seq (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
          (.ret (some (.const (.int 2) .u64))))
          (.seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop)⟩
        (.step ⟨jsonLoopEnv db tb do' to' 0 n cap, storedU64 m tblk tb (to' + 8 * 0) 2,
          .seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
            (.ret (some (.const (.int 2) .u64))),
          .seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop⟩) :=
      json_store_expr_step db tb do' to' 0 n cap 0 2 m tblk (.const (.int 2) .u64)
        (.seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
          (.ret (some (.const (.int 2) .u64))))
        (.seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop)
        (by simp [evalExpr]) htb (by simpa using hb0) (by decide) hal hc0 (by decide)
    have hal1 : (to' + 8 * 1) % 8 = 0 := by simp [hal]
    have hstep7 : Step ⟨jsonLoopEnv db tb do' to' 0 n cap, storedU64 m tblk tb (to' + 8 * 0) 2,
        .seq (.assign (parserTapeIdx 1) (.const (.int 0) .u64))
          (.ret (some (.const (.int 2) .u64))),
        .seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop⟩
        (.step ⟨jsonLoopEnv db tb do' to' 0 n cap, storedU64 m tblk tb (to' + 8 * 0) 2,
          .assign (parserTapeIdx 1) (.const (.int 0) .u64),
          .seq (.ret (some (.const (.int 2) .u64)))
            (.seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop)⟩) := Step.seq
    have hm1blk : (storedU64 m tblk tb (to' + 8 * 0) 2).blocks tb =
        some (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 2))) :=
      storedU64_blocks_self m tblk tb (to' + 8 * 0) 2
    have hb1q : to' + 8 * 1 + 8 ≤
        (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 2))).size := by
      simpa [Alloc.writeRange_size] using hb1
    have hc1q : (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 2))).canWrite
        (to' + 8 * 1) 8 = true := by
      simpa [Alloc.canWrite, Alloc.writeRange] using hc1
    have hstep8 : Step ⟨jsonLoopEnv db tb do' to' 0 n cap, storedU64 m tblk tb (to' + 8 * 0) 2,
        .assign (parserTapeIdx 1) (.const (.int 0) .u64),
        .seq (.ret (some (.const (.int 2) .u64)))
          (.seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop)⟩
        (.step ⟨jsonLoopEnv db tb do' to' 0 n cap,
          storedU64 (storedU64 m tblk tb (to' + 8 * 0) 2)
            (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 2)))
            tb (to' + 8 * 1) 0,
          .ret (some (.const (.int 2) .u64)),
          .seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop⟩) :=
      json_store_expr_step db tb do' to' 0 n cap 1 0
        (storedU64 m tblk tb (to' + 8 * 0) 2)
        (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 2)))
        (.const (.int 0) .u64) (.ret (some (.const (.int 2) .u64)))
        (.seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop)
        (by simp [evalExpr]) hm1blk hb1q (by decide) hal hc1q (by decide)
    have hstep9 : Step ⟨jsonLoopEnv db tb do' to' 0 n cap,
        storedU64 (storedU64 m tblk tb (to' + 8 * 0) 2)
          (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 2)))
          tb (to' + 8 * 1) 0,
        .ret (some (.const (.int 2) .u64)),
        .seq (.seq (.while parserWsCond parserWsBody) parserTail) .stop⟩
        (.ret (.int 2) (storedU64 (storedU64 m tblk tb (to' + 8 * 0) 2)
          (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 2)))
          tb (to' + 8 * 1) 0)) :=
      Step.retSomeResume (by simp [evalExpr])
        (ResumeRet.seq (ResumeRet.stop _ _ (.int 2)))
    have hm1load : (storedU64 m tblk tb (to' + 8 * 0) 2).load .u64 tb to' = .ok (.int 2) :=
      storedU64_load (m := m) (blk := tblk) (b := tb) (o := to') (w := 2)
        htb hb0 hal (by decide) (by decide)
    have hm2load : (storedU64 (storedU64 m tblk tb (to' + 8 * 0) 2)
          (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 2)))
          tb (to' + 8 * 1) 0).load .u64 tb to' = .ok (.int 2) := by
      have hfr := storedU64_load_other (m := storedU64 m tblk tb (to' + 8 * 0) 2)
        (blk := tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 2)))
        (b := tb) (o := to') (o' := to' + 8 * 1) (w := 0) hm1blk hb0 hal
        (Or.inl (Nat.le_refl _))
      rw [hfr]
      exact hm1load
    have hm2load1 : (storedU64 (storedU64 m tblk tb (to' + 8 * 0) 2)
          (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 2)))
          tb (to' + 8 * 1) 0).load .u64 tb (to' + 8) = .ok (.int 0) :=
      storedU64_load (m := storedU64 m tblk tb (to' + 8 * 0) 2)
        (blk := tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 2)))
        (b := tb) (o := to' + 8 * 1) (w := 0) hm1blk hb1q hal1 (by decide) (by decide)
    refine ⟨storedU64 (storedU64 m tblk tb (to' + 8 * 0) 2)
      (tblk.writeRange (to' + 8 * 0) (Chunk.encode .u64 (.int 2)))
      tb (to' + 8 * 1) 0, ?_, ?_, ?_, ?_⟩
    · exact HaltsTo.step hstep1 (HaltsTo.step hstep2 (HaltsTo.step hstep3
        (HaltsTo.step hstep4 (HaltsTo.step hstep5 (HaltsTo.step hstep6
        (HaltsTo.step hstep7 (HaltsTo.step hstep8 (HaltsTo.ret hstep9))))))))
    · simpa [Json.Abi.statusWord, Json.Abi.statusCode, tooLongHeader] using hm2load
    · simpa [Json.Abi.offsetWord, tooLongHeader] using hm2load1
    · have hf0 : jsonFrame m m tb to' 16 := jsonFrame_refl m tb to' 16
      have hf1 : jsonFrame m (storedU64 m tblk tb (to' + 8 * 0) 2) tb to' 16 :=
        jsonFrame_store (o := to' + 8 * 0) (len := 16) (w := 2) hf0 htb
          ⟨Nat.le_refl _, Nat.add_le_add_left (by decide : 8 ≤ 16) to'⟩
      exact jsonFrame_store (o := to' + 8 * 1) (len := 16) (w := 0) hf1 hm1blk
        ⟨Nat.le_add_right to' 8, Nat.le_refl _⟩

/-! ## The Verified package and fault freedom -/

theorem jsonParse_verified : Verified jsonParseFunc jsonParseContract :=
  satisfiesTotal_verified jsonParse_totalCorrect

theorem jsonParse_faultFree : FaultFree jsonParseFunc jsonParseContract :=
  jsonParse_verified.2

/-! ## Non-triviality witnesses -/

def jsonWitnessData : Alloc where
  size := 5
  data := fun j => match j with
    | 0 => .byte 32 | 1 => .byte 110 | 2 => .byte 117
    | 3 => .byte 108 | 4 => .byte 108 | _ => .undef
  writable := fun _ => true

def jsonWitnessTape : Alloc where
  size := 24
  data := fun _ => .byte 0
  writable := fun _ => true

def jsonWitnessMem : Mem where
  blocks := fun x =>
    if x = 1 then some jsonWitnessData else if x = 2 then some jsonWitnessTape else none
  next := 3

private theorem jsonWitness_load_0 : jsonWitnessMem.load .u8 1 0 = .ok (.int 32) := by
  simp [Mem.load, jsonWitnessMem, jsonWitnessData, Chunk.decode, Chunk.decodeBytes,
    Chunk.interpret, Val.normalize]

private theorem jsonWitness_load_1 : jsonWitnessMem.load .u8 1 1 = .ok (.int 110) := by
  simp [Mem.load, jsonWitnessMem, jsonWitnessData, Chunk.decode, Chunk.decodeBytes,
    Chunk.interpret, Val.normalize]

private theorem jsonWitness_load_2 : jsonWitnessMem.load .u8 1 2 = .ok (.int 117) := by
  simp [Mem.load, jsonWitnessMem, jsonWitnessData, Chunk.decode, Chunk.decodeBytes,
    Chunk.interpret, Val.normalize]

private theorem jsonWitness_load_3 : jsonWitnessMem.load .u8 1 3 = .ok (.int 108) := by
  simp [Mem.load, jsonWitnessMem, jsonWitnessData, Chunk.decode, Chunk.decodeBytes,
    Chunk.interpret, Val.normalize]

private theorem jsonWitness_load_4 : jsonWitnessMem.load .u8 1 4 = .ok (.int 108) := by
  simp [Mem.load, jsonWitnessMem, jsonWitnessData, Chunk.decode, Chunk.decodeBytes,
    Chunk.interpret, Val.normalize]

theorem jsonWitness_pre :
    jsonParsePre [.ptr 1 0, .int (5 : Int), .ptr 2 0, .int (3 : Int)] jsonWitnessMem := by
  refine ⟨1, 2, 0, 0, 5, 3, rfl, by decide, by decide, ?_, ?_⟩
  · refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Mem.inBounds, jsonWitnessMem, jsonWitnessTape]
    · simp [Mem.writable, jsonWitnessMem, jsonWitnessTape, Alloc.canWrite]
    · simp [Mem.inBounds, jsonWitnessMem, jsonWitnessTape]
    · simp [Mem.writable, jsonWitnessMem, jsonWitnessTape, Alloc.canWrite]
    · intro _
      refine ⟨?_, ?_⟩
      · simp [Mem.inBounds, jsonWitnessMem, jsonWitnessTape]
      · simp [Mem.writable, jsonWitnessMem, jsonWitnessTape, Alloc.canWrite]
  · refine Or.inr ⟨by decide, ?_, ?_⟩
    · simp [Mem.inBounds, jsonWitnessMem, jsonWitnessData]
    · intro k hk
      match k, hk with
      | 0, _ => exact ⟨32, jsonWitness_load_0⟩
      | 1, _ => exact ⟨110, jsonWitness_load_1⟩
      | 2, _ => exact ⟨117, jsonWitness_load_2⟩
      | 3, _ => exact ⟨108, jsonWitness_load_3⟩
      | 4, _ => exact ⟨108, jsonWitness_load_4⟩
      | n + 5, h => omega

theorem jsonWitness_null_slice :
    ∃ m', HaltsTo (initState jsonParseFunc
        [.ptr 1 0, .int (5 : Int), .ptr 2 0, .int (3 : Int)] jsonWitnessMem)
        (.ret (.int 0) m') ∧
      m'.load .u64 2 16 = .ok (.int (encodeRecord .null 1 5 : Int)) ∧
      decodeRecord (encodeRecord .null 1 5) = some ⟨.null, 1, 5⟩ ∧
      (Json.Abi.encodeTape okHeader [⟨.null, 1, 5⟩]).length = 24 := by
  have hws : wsPrefix jsonWitnessMem 1 0 0 1 := by
    intro j hj0 hj1
    have hj : j = 0 := by omega
    subst hj
    exact ⟨32, by simpa using jsonWitness_load_0, by simp [isWhitespace]⟩
  have hnw : wsNonWs jsonWitnessMem 1 0 1 :=
    ⟨110, jsonWitness_load_1, by simp [isWhitespace]⟩
  have hnull : jsonNullAt jsonWitnessMem 1 0 1 :=
    ⟨jsonWitness_load_1, jsonWitness_load_2, jsonWitness_load_3, jsonWitness_load_4⟩
  obtain ⟨m', hhalts, -, -, hrec, hdec, hext, -⟩ :=
    jsonParse_null_slice (db := 1) (tb := 2) (do' := 0) (to' := 0) (m := jsonWitnessMem)
      (k := 1) (cap := 3) jsonWitness_pre (by decide) hws hnw hnull (by decide)
  exact ⟨m', hhalts, hrec, hdec, hext⟩

theorem jsonWitness_empty_invalid :
    ∃ m', HaltsTo (initState jsonParseFunc
        [.ptr 1 0, .int (0 : Int), .ptr 2 0, .int (3 : Int)] jsonWitnessMem)
        (.ret (.int 1) m') ∧
      m'.load .u64 2 0 = .ok (.int 1) ∧ m'.load .u64 2 8 = .ok (.int 0) := by
  have hpre0 : jsonParsePre [.ptr 1 0, .int (0 : Int), .ptr 2 0, .int (3 : Int)]
      jsonWitnessMem := by
    refine ⟨1, 2, 0, 0, 0, 3, rfl, by decide, by decide, ?_, ?_⟩
    · refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Mem.inBounds, jsonWitnessMem, jsonWitnessTape]
      · simp [Mem.writable, jsonWitnessMem, jsonWitnessTape, Alloc.canWrite]
      · simp [Mem.inBounds, jsonWitnessMem, jsonWitnessTape]
      · simp [Mem.writable, jsonWitnessMem, jsonWitnessTape, Alloc.canWrite]
      · intro _
        refine ⟨?_, ?_⟩
        · simp [Mem.inBounds, jsonWitnessMem, jsonWitnessTape]
        · simp [Mem.writable, jsonWitnessMem, jsonWitnessTape, Alloc.canWrite]
    · refine Or.inr ⟨by decide, ?_, ?_⟩
      · simp [Mem.inBounds, jsonWitnessMem, jsonWitnessData]
      · intro k hk
        omega
  have hno : ¬ jsonNullAccepted jsonWitnessMem 1 0 0 := by
    intro hacc
    obtain ⟨k, hk, -, -, -⟩ := hacc
    omega
  obtain ⟨m', hhalts, hw0, hw1, -⟩ :=
    jsonParse_invalid_return (n := 0) (cap := 3) hpre0 (by decide) hno
  exact ⟨m', hhalts, hw0, hw1⟩

theorem jsonWitness_limit_pre :
    jsonParsePre [.ptr 7 0, .int (9 : Int), .ptr 2 0, .int (1 : Int)] jsonWitnessMem := by
  refine ⟨7, 2, 0, 0, 9, 1, rfl, by decide, by decide, ?_, ?_⟩
  · refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Mem.inBounds, jsonWitnessMem, jsonWitnessTape]
    · simp [Mem.writable, jsonWitnessMem, jsonWitnessTape, Alloc.canWrite]
    · simp [Mem.inBounds, jsonWitnessMem, jsonWitnessTape]
    · simp [Mem.writable, jsonWitnessMem, jsonWitnessTape, Alloc.canWrite]
    · intro h
      omega
  · exact Or.inl (by decide)

theorem jsonWitness_limit_return :
    ∃ m', HaltsTo (initState jsonParseFunc
        [.ptr 7 0, .int (9 : Int), .ptr 2 0, .int (1 : Int)] jsonWitnessMem)
        (.ret (.int 2) m') ∧
      m'.load .u64 2 0 = .ok (.int 2) ∧ m'.load .u64 2 8 = .ok (.int 0) := by
  obtain ⟨m', hhalts, hw0, hw1, -⟩ :=
    jsonParse_limit_return (db := 7) (tb := 2) (do' := 0) (to' := 0) (m := jsonWitnessMem)
      (n := 9) (cap := 1) jsonWitness_limit_pre (by decide)
  exact ⟨m', hhalts, hw0, hw1⟩

example : encodeRecord .null 1 5 = 6 + 1 * 16 + 5 * 17179869184 := by decide
example : (Json.Abi.wordBytes (encodeRecord .null 1 5)).length = 8 := Json.Abi.wordBytes_length _
example : Json.Abi.wordOf (Json.Abi.wordBytes (encodeRecord .null 1 5)) = encodeRecord .null 1 5 :=
  Json.Abi.wordOf_wordBytes (by decide)

/-! ## The layered source binding in the module

The shipped entry's canonical lines are bound in
`Sealean/Examples/ParserFull.lean`; the lines kept here are the ones the
transcribed body still shares with the shipped unit: the include and the entry
signature. -/

def parserSource : String := include_str "../../c/json_parser.c"
def parserHeader : String := include_str "../../c/json_parser.h"
def parserSourceLines : List String := parserSource.splitOn "\n"
def parserHeaderLines : List String := parserHeader.splitOn "\n"
def parserBodyLines : List String :=
  [ "#include \"json_parser.h\"",
    "uint64_t json_parse(const uint8_t *data, uint64_t n, uint64_t *tape, uint64_t cap) {" ]

def parserHeaderPins : List String :=
  [ "#define JSON_MAX_DEPTH ((uint64_t)8)",
    "#define JSON_STATUS_OK ((uint64_t)0)",
    "#define JSON_STATUS_INVALID ((uint64_t)1)",
    "#define JSON_STATUS_INPUT_TOO_LONG ((uint64_t)2)",
    "#define JSON_STATUS_DEPTH_EXCEEDED ((uint64_t)3)",
    "#define JSON_STATUS_OUT_OF_CAPACITY ((uint64_t)4)",
    "   from tape + 2. The input is n < 2^30 bytes and nesting is limited to",
    "   depth 8 (JSON_MAX_DEPTH). The caller owns the tape; the entry writes",
    "   only its two header words and at most cap - 2 record words. */",
    "uint64_t json_parse(const uint8_t *data, uint64_t n, uint64_t *tape, uint64_t cap);" ]

def parserEntryDefinition : String :=
  "uint64_t json_parse(const uint8_t *data, uint64_t n, uint64_t *tape, uint64_t cap) {"
def parserEntryDeclaration : String :=
  "uint64_t json_parse(const uint8_t *data, uint64_t n, uint64_t *tape, uint64_t cap);"

#guard parserBodyLines.all parserSourceLines.contains
#guard parserHeaderPins.all parserHeaderLines.contains
#guard parserSourceLines.contains parserEntryDefinition
#guard parserHeaderLines.contains parserEntryDeclaration

set_option maxRecDepth 100000 in
theorem parserBodyLines_nonempty : parserBodyLines.all (fun l => l.length != 0) = true := by
  decide

set_option maxRecDepth 100000 in
theorem parserHeaderPins_nonempty : parserHeaderPins.all (fun l => l.length != 0) = true := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem parserHeader_length_lower_bound : parserHeaderPins.length ≤ parserHeader.length := by
  decide

/-! ## Axiom report -/

#print axioms jsonParse_totalCorrect
#print axioms jsonParse_verified
#print axioms jsonParse_faultFree
#print axioms jsonParse_null_slice
#print axioms jsonParse_invalid_return
#print axioms jsonParse_limit_return
#print axioms json_tape_decode
#print axioms json_tape_extent
#print axioms decodeRecord_encodeRecord_null
#print axioms jsonWitness_pre
#print axioms jsonWitness_null_slice
#print axioms jsonWitness_empty_invalid
#print axioms jsonWitness_limit_pre
#print axioms jsonWitness_limit_return
#print axioms parserHeader_length_lower_bound

end Sealean.Examples
