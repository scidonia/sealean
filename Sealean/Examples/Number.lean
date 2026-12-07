/-
The number scanner: `uint64_t scan_number(const uint8_t *data, uint64_t n,
uint64_t i)` consumes the maximal run of ASCII decimal digits beginning at
`i` and returns the index one past the run.

The module has two halves. The pure model (`isDigitNat`, `byteOf`, `scanStop`,
`MaximalDigitRun`) says what the run is, independently of the semantics. The
program AST (`byteAt`, `numberDigit`, `numberCond`, `numberFunc`) is the C loop.
The proof connects them: the loop invariant keeps the cursor inside the digit
run, and the exit condition makes the returned index the scan stop.
-/

import Sealean.Proofs.While
import Sealean.Contracts.Contract
import Sealean.Semantics.Run

namespace Sealean.Examples

open Sealean
open Sealean.Contracts
open Sealean.Proofs

/-- The ASCII-decimal digit predicate on a byte's numeric value. -/
def isDigitNat (c : Nat) : Prop := 48 ≤ c ∧ c ≤ 57

instance (c : Nat) : Decidable (isDigitNat c) := by
  unfold isDigitNat
  infer_instance

/-- The byte at index `k` of the caller's buffer, as a natural number; `0` when
the cell is absent or not a concrete byte. The contract's buffer condition
makes this coincide with the stored byte for every `k < n`. -/
def byteOf (m : Mem) (b : Block) (o : Offset) (k : Nat) : Nat :=
  match m.cell? b (o + k) with
  | some (.byte c) => c.toNat
  | _ => 0

/-- The first index at or after `i` that is not the start of a digit inside
`[i, n)`: the end of the maximal digit run beginning at `i`. -/
def scanStop (get : Nat → Nat) (n i : Nat) : Nat :=
  if h : i < n ∧ isDigitNat (get i) then
    scanStop get n (i + 1)
  else i
termination_by n - i
decreasing_by omega

/-- `[i, e)` is a maximal digit run: every byte in it is a digit, and `e` is
either the buffer end or the first non-digit. -/
def MaximalDigitRun (get : Nat → Nat) (n i e : Nat) : Prop :=
  i ≤ e ∧ e ≤ n ∧
    (∀ k, i ≤ k → k < e → isDigitNat (get k)) ∧
      (e = n ∨ ¬ isDigitNat (get e))

/-- `data[idx]` read as an unsigned byte. -/
def byteAt (idx : Expr) : Expr :=
  .deref (.addrOf (.index (.var "data" (.ptr .u8)) idx .u8)) .u8

/-- `48 <= data[idx] && data[idx] <= 57`, the ASCII-digit test at `idx`. -/
def numberDigit (idx : Expr) : Expr :=
  .andThen
    (.cmp .le (.const (.int 48) .u8) (byteAt idx))
    (.cmp .le (byteAt idx) (.const (.int 57) .u8))

/-- `i < n && isdigit(data[i])`: the loop condition. The `&&` is short-circuit,
so the byte is read only when `i < n`. -/
def numberCond : Expr :=
  .andThen (.cmp .lt (.var "i" .u64) (.var "n" .u64)) (numberDigit (.var "i" .u64))

/-- `i = i + 1` at `uint64_t`. -/
def numberIncExpr : Expr :=
  .arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64

/-- `uint64_t scan_number(const uint8_t *data, uint64_t n, uint64_t i)`:
scan the maximal digit run from `i` and return the run's end. -/
def numberFunc : Func where
  name := "scan_number"
  params :=
    [{ name := "data", ty := .ptr .u8 },
     { name := "n", ty := .u64 },
     { name := "i", ty := .u64 }]
  ret := .u64
  body :=
    .seq (.while numberCond (.assign (.local "i") numberIncExpr))
      (.ret (some (.var "i" .u64)))

/-- The scanner precondition: the arguments are a live `n`-byte buffer, a
length below `2^64`, and an index `i < n` whose byte is an ASCII digit, so the
run starting at `i` is nonempty. -/
def numberPre (args : List Val) (m : Mem) : Prop :=
  ∃ (b : Block) (o : Offset) (n i : Nat),
    args = [.ptr b o, .int (n : Int), .int (i : Int)] ∧
      i < n ∧ n < 2 ^ 64 ∧
        (∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c)) ∧
          isDigitNat (byteOf m b o i)

/-- The scalar result of a scan: the run's end. -/
def numberResult (get : Nat → Nat) (n i : Nat) : Nat :=
  scanStop get n i

/-- The scanner postcondition: the heap is unchanged, the value is the scan's
scalar result, and the end of the run is a maximal digit run. -/
def numberPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ (b : Block) (o : Offset) (n i : Nat),
    args = [.ptr b o, .int (n : Int), .int (i : Int)] ∧
      m' = m ∧
        v = .int (numberResult (byteOf m b o) n i : Int) ∧
          MaximalDigitRun (byteOf m b o) n i (scanStop (byteOf m b o) n i)

/-- The scanner's contract. -/
def numberContract : Contract :=
  { pre := numberPre, post := numberPost }

/-- The witness heap: block `1` holds `bytes` followed by undefined bytes;
block `0` is null. -/
def numberTestMem (bytes : List UInt8) : Mem where
  blocks := fun b =>
    if b = 1 then
      some { size := bytes.length,
             data := fun j => if h : j < bytes.length then .byte (bytes[j]'h) else .undef,
             writable := fun _ => true }
    else none
  next := 2

/-- The witness heap with `size` copies of byte `c` in block `1`. -/
def numberTestConstMem (c : UInt8) (size : Nat) : Mem where
  blocks := fun b =>
    if b = 1 then
      some { size := size, data := fun _ => .byte c, writable := fun _ => true }
    else none
  next := 2

/-- Inside the witness heap, the cell at index `k < bytes.length` is the byte
`bytes[k]`. -/
theorem numberTestMem_cell (bytes : List UInt8) {k : Nat} (hk : k < bytes.length) :
    (numberTestMem bytes).cell? 1 k = some (.byte (bytes[k]'hk)) := by
  simp [numberTestMem, Mem.cell?, hk]

set_option linter.unusedVariables false in
/-- The defining equation of `scanStop`, usable as a rewrite rule. -/
theorem scanStop_def (get : Nat → Nat) (n i : Nat) :
    scanStop get n i =
      (if h : i < n ∧ isDigitNat (get i) then scanStop get n (i + 1) else i) := by
  rw [scanStop]

/-- A run that starts at `i`, is all digits, and stops at `e` (buffer end or
first non-digit) has `e` as its scan stop. -/
theorem scanStop_eq (get : Nat → Nat) {n i e : Nat}
    (hstop : e = n ∨ ¬ isDigitNat (get e))
    (hdig : ∀ k, i ≤ k → k < e → isDigitNat (get k))
    (hie : i ≤ e) (hen : e ≤ n) :
    scanStop get n i = e := by
  have shift : ∀ j, j < n → isDigitNat (get j) →
      scanStop get n j = scanStop get n (j + 1) := by
    intro j hjn hd
    rw [scanStop_def]
    split
    · rfl
    · rename_i h
      exact absurd ⟨hjn, hd⟩ h
  have H : ∀ d, d ≤ e - i → scanStop get n i = scanStop get n (i + d) := by
    intro d
    induction d with
    | zero => intro _; rw [Nat.add_zero]
    | succ d ih =>
        intro hdle
        have hstep : scanStop get n (i + d) = scanStop get n (i + d + 1) := by
          apply shift
          · omega
          · exact hdig (i + d) (by omega) (by omega)
        rw [ih (by omega)]
        rw [Nat.add_succ]
        exact hstep
  have h := H (e - i) (by omega)
  rw [Nat.add_sub_of_le hie] at h
  have hself : scanStop get n e = e := by
    rw [scanStop_def]
    split
    · rename_i hc
      rcases hstop with h' | h'
      · omega
      · exact absurd hc.2 h'
    · rfl
  rw [hself] at h
  exact h

/-- The scan stop is the end of a maximal digit run. -/
theorem scanStop_maximal (get : Nat → Nat) {n i : Nat} (h : i ≤ n) :
    MaximalDigitRun get n i (scanStop get n i) := by
  have H : ∀ d, ∀ i, n - i = d → i ≤ n →
      MaximalDigitRun get n i (scanStop get n i) := by
    intro d
    induction d using Nat.strongRecOn with
    | _ d ih =>
        intro i hd hin
        rw [scanStop_def]
        split
        · rename_i hcond
          have hlt : i < n := hcond.1
          have hle1 : i + 1 ≤ n := by omega
          have hrec := ih (n - (i + 1)) (by omega) (i + 1) rfl hle1
          have hrec1 : i + 1 ≤ scanStop get n (i + 1) := hrec.1
          refine ⟨by omega, hrec.2.1, ?_, hrec.2.2.2⟩
          intro k hik hke
          by_cases hki : k = i
          · subst hki
            exact hcond.2
          · exact hrec.2.2.1 k (by omega) hke
        · rename_i hcond
          refine ⟨by omega, hin, ?_, ?_⟩
          · intro k hik hke
            omega
          · by_cases hlt : i < n
            · right
              intro hd
              exact hcond ⟨hlt, hd⟩
            · left
              omega
  exact H (n - i) i rfl h

/-! ## Proof-side environment and evaluation lemmas -/

/-- The loop continuation: after the loop, return `i`. -/
def numberK : Cont := .seq (.ret (some (.var "i" .u64))) .stop

/-- The environment of a call at `(b, o, n, i)`. -/
def numberEnv (b o n i : Nat) : Env :=
  bindArgs numberFunc.params [.ptr b o, .int (n : Int), .int (i : Int)]

theorem numberEnv_data (b o n i : Nat) : numberEnv b o n i "data" = some (.ptr b o) := by
  simp [numberEnv, bindArgs, numberFunc]

theorem numberEnv_n (b o n i : Nat) : numberEnv b o n i "n" = some (.int (n : Int)) := by
  simp [numberEnv, bindArgs, numberFunc]

theorem numberEnv_i (b o n i : Nat) : numberEnv b o n i "i" = some (.int (i : Int)) := by
  simp [numberEnv, bindArgs, numberFunc]

theorem numberEnv_update_i (b o n i i' : Nat) :
    (numberEnv b o n i).update "i" (.int (i' : Int)) = numberEnv b o n i' := by
  funext x
  by_cases hx : x = "i"
  · subst hx
    simp [numberEnv, bindArgs, numberFunc, Env.update]
  · by_cases hx4 : x = "n"
    · subst hx4
      simp [numberEnv, bindArgs, numberFunc, Env.update, hx]
    · by_cases hx5 : x = "data"
      · subst hx5
        simp [numberEnv, bindArgs, numberFunc, Env.update, hx]
      · simp [numberEnv, bindArgs, numberFunc, Env.update, hx, hx4, hx5]

theorem number_mod_2_64 (a : Nat) (h : a < 2 ^ 64) :
    (a : Int) % (2 ^ 64 : Int) = (a : Int) := by
  rw [Int.emod_eq_of_lt]
  · exact Int.natCast_nonneg a
  · exact Int.ofNat_lt.mpr h

theorem interpret_u8_nat (c : UInt8) :
    Chunk.interpret .u8 (c.toNat : Int) = (c.toNat : Int) := by
  simp [Chunk.interpret, Val.normalize]
  rw [Int.emod_eq_of_lt]
  · exact Int.natCast_nonneg _
  · exact Int.ofNat_lt.mpr c.toNat_lt

theorem eval_byteAt (env : Env) (m : Mem) (b : Block) (o : Offset) (i : Nat) (c : UInt8)
    (hdata : env "data" = some (.ptr b o)) (hi : env "i" = some (.int (i : Int)))
    (hlt : i < 2 ^ 64)
    (hcell : m.cell? b (o + i) = some (.byte c)) :
    evalExpr env m (byteAt (.var "i" .u64)) = .ok (.int (c.toNat : Int)) := by
  have hcell' : ∃ blk, m.blocks b = some blk ∧ o + i < blk.size ∧ blk.data (o + i) = .byte c := by
    cases hblk : m.blocks b with
    | none => simp [Mem.cell?, hblk] at hcell
    | some blk =>
        by_cases hlt' : o + i < blk.size
        · exact ⟨blk, rfl, hlt', by simpa [Mem.cell?, hblk, hlt'] using hcell⟩
        · simp [Mem.cell?, hblk, hlt'] at hcell
  obtain ⟨blk, hblk, hsize, hdata'⟩ := hcell'
  have hk : Ty.interpret .u64 (i : Int) = (i : Int) := by
    simp [Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg i) (Int.ofNat_lt.mpr hlt)
  have hadd : m.ptrAdd (.ptr b o) (Ty.interpret .u64 (i : Int)) = .ok (.ptr b (o + i)) := by
    rw [show Ty.interpret .u64 (i : Int) = (i : Int) from hk]
    clear hk
    unfold Mem.ptrAdd
    simp [hblk]
    have h1 : ¬ ((o : Int) + (i : Int) < 0) := by omega
    have h2 : (o : Int) + (i : Int) ≤ (blk.size : Int) := by
      have hs : ((o + i : Nat) : Int) ≤ (blk.size : Int) := by
        exact_mod_cast Nat.le_of_lt hsize
      have hc : ((o + i : Nat) : Int) = (o : Int) + (i : Int) := by
        push_cast
        rfl
      rw [hc] at hs
      exact hs
    have h3 : ((o : Int) + (i : Int)).toNat = o + i := by
      have hnn : 0 ≤ (o : Int) + (i : Int) :=
        Int.add_nonneg (Int.natCast_nonneg o) (Int.natCast_nonneg i)
      have hthis := Int.toNat_of_nonneg hnn
      have hc : ((o + i : Nat) : Int) = (o : Int) + (i : Int) := by
        push_cast
        rfl
      rw [← hc] at hthis
      exact Int.ofNat.inj hthis
    have hle : o + i ≤ blk.size := Nat.le_of_lt hsize
    simp only [h1, h2, h3, ite_false, ite_true]
  have hnot : ¬ blk.size < o + i + 1 := Nat.not_lt.mpr (Nat.succ_le_of_lt hsize)
  have hload : m.load .u8 b (o + i) = .ok (.int (c.toNat : Int)) := by
    simp [Mem.load, hblk, hnot, Chunk.decode, Chunk.decodeBytes, interpret_u8_nat,
      hdata', Nat.mod_one]
  simp [byteAt, evalExpr, evalAddr, hdata, hi, Expr.ty, hadd, Chunk.ofTy?, hload]

theorem eval_i_lt (b o n i : Nat) (m : Mem) (hlt : i < 2 ^ 64) (hn : n < 2 ^ 64) :
    evalExpr (numberEnv b o n i) m
      (.cmp .lt (.var "i" .u64) (.var "n" .u64)) =
      .ok (.int (if i < n then 1 else 0)) := by
  simp [evalExpr, numberEnv_i, numberEnv_n, Val.compare, Ty.interpret, Val.normalize,
    Expr.ty, Ty.isSigned, Ty.bitWidth]
  omega

theorem eval_le48_const (env : Env) (m : Mem) (b : Block) (o i : Nat) (c : UInt8)
    (hdata : env "data" = some (.ptr b o)) (hi : env "i" = some (.int (i : Int)))
    (hlt : i < 2 ^ 64) (hcell : m.cell? b (o + i) = some (.byte c)) :
    evalExpr env m (.cmp .le (.const (.int 48) .u8) (byteAt (.var "i" .u64))) =
      .ok (.int (if 48 ≤ c.toNat then 1 else 0)) := by
  simp only [evalExpr]
  rw [eval_byteAt env m b o i c hdata hi hlt hcell]
  have hc256 : (c.toNat : Int) % 256 = (c.toNat : Int) := by
    rw [Int.emod_eq_of_lt]
    · exact Int.natCast_nonneg _
    · exact Int.ofNat_lt.mpr c.toNat_lt
  simp [Val.compare, Expr.ty, Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize, hc256]
  by_cases h : 48 ≤ c.toNat
  · have hP : (48 : Int) ≤ (c.toNat : Int) := Int.ofNat_le.mpr h
    simp [hP, h]
  · have hP : ¬ (48 : Int) ≤ (c.toNat : Int) := fun hh => h (Int.ofNat_le.mp hh)
    simp [hP, h]

theorem eval_le57 (env : Env) (m : Mem) (b : Block) (o i : Nat) (c : UInt8)
    (hdata : env "data" = some (.ptr b o)) (hi : env "i" = some (.int (i : Int)))
    (hlt : i < 2 ^ 64) (hcell : m.cell? b (o + i) = some (.byte c)) :
    evalExpr env m (.cmp .le (byteAt (.var "i" .u64)) (.const (.int 57) .u8)) =
      .ok (.int (if c.toNat ≤ 57 then 1 else 0)) := by
  simp only [evalExpr]
  rw [eval_byteAt env m b o i c hdata hi hlt hcell]
  have hc256 : (c.toNat : Int) % 256 = (c.toNat : Int) := by
    rw [Int.emod_eq_of_lt]
    · exact Int.natCast_nonneg _
    · exact Int.ofNat_lt.mpr c.toNat_lt
  simp [Val.compare, byteAt, Expr.ty, Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize,
    hc256]
  by_cases h : c.toNat ≤ 57
  · have hP : (c.toNat : Int) ≤ (57 : Int) := Int.ofNat_le.mpr h
    simp [hP, h]
  · have hP : ¬ (c.toNat : Int) ≤ (57 : Int) := fun hh => h (Int.ofNat_le.mp hh)
    simp [hP, h]

theorem eval_andThen_one (env : Env) (m : Mem) (a b : Expr)
    (h1 : evalExpr env m a = .ok (.int 1))
    (h2 : evalExpr env m b = .ok (.int 1)) :
    evalExpr env m (.andThen a b) = .ok (.int 1) := by
  simp [evalExpr, h1, h2, Val.truthy]

theorem eval_andThen_zero_left (env : Env) (m : Mem) (a b : Expr)
    (h1 : evalExpr env m a = .ok (.int 0)) :
    evalExpr env m (.andThen a b) = .ok (.int 0) := by
  simp [evalExpr, h1, Val.truthy]

theorem eval_andThen_zero_right (env : Env) (m : Mem) (a b : Expr)
    (h1 : evalExpr env m a = .ok (.int 1))
    (h2 : evalExpr env m b = .ok (.int 0)) :
    evalExpr env m (.andThen a b) = .ok (.int 0) := by
  simp [evalExpr, h1, h2, Val.truthy]

theorem eval_orElse_of (env : Env) (m : Mem) (a b : Expr) (x y : Int)
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (ha : evalExpr env m a = .ok (.int x))
    (hb : evalExpr env m b = .ok (.int y)) :
    evalExpr env m (.orElse a b) = .ok (.int (if x = 1 ∨ y = 1 then 1 else 0)) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp [evalExpr, ha, hb, Val.truthy]

theorem eval_andThen_of (env : Env) (m : Mem) (a b : Expr) (x y : Int)
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (ha : evalExpr env m a = .ok (.int x))
    (hb : evalExpr env m b = .ok (.int y)) :
    evalExpr env m (.andThen a b) = .ok (.int (if x = 1 ∧ y = 1 then 1 else 0)) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp [evalExpr, ha, hb, Val.truthy]

theorem eval_numberDigit_one (env : Env) (m : Mem) (b o i : Nat) (c : UInt8)
    (hdata : env "data" = some (.ptr b o)) (hi : env "i" = some (.int (i : Int)))
    (hlt : i < 2 ^ 64) (hcell : m.cell? b (o + i) = some (.byte c))
    (h48 : 48 ≤ c.toNat) (h57 : c.toNat ≤ 57) :
    evalExpr env m (numberDigit (.var "i" .u64)) = .ok (.int 1) := by
  have h1 := eval_le48_const env m b o i c hdata hi hlt hcell
  have h2 := eval_le57 env m b o i c hdata hi hlt hcell
  have h1' : evalExpr env m (.cmp .le (.const (.int 48) .u8) (byteAt (.var "i" .u64))) =
      .ok (.int 1) := by rw [h1]; simp [h48]
  have h2' : evalExpr env m (.cmp .le (byteAt (.var "i" .u64)) (.const (.int 57) .u8)) =
      .ok (.int 1) := by rw [h2]; simp [h57]
  simp only [numberDigit]
  exact eval_andThen_one _ _ _ _ h1' h2'

theorem eval_numberDigit_zero_left (env : Env) (m : Mem) (b o i : Nat) (c : UInt8)
    (hdata : env "data" = some (.ptr b o)) (hi : env "i" = some (.int (i : Int)))
    (hlt : i < 2 ^ 64) (hcell : m.cell? b (o + i) = some (.byte c))
    (h48 : ¬ 48 ≤ c.toNat) :
    evalExpr env m (numberDigit (.var "i" .u64)) = .ok (.int 0) := by
  have h1 := eval_le48_const env m b o i c hdata hi hlt hcell
  have h1' : evalExpr env m (.cmp .le (.const (.int 48) .u8) (byteAt (.var "i" .u64))) =
      .ok (.int 0) := by rw [h1]; simp [h48]
  simp only [numberDigit]
  exact eval_andThen_zero_left _ _ _ _ h1'

theorem eval_numberDigit_zero_right (env : Env) (m : Mem) (b o i : Nat) (c : UInt8)
    (hdata : env "data" = some (.ptr b o)) (hi : env "i" = some (.int (i : Int)))
    (hlt : i < 2 ^ 64) (hcell : m.cell? b (o + i) = some (.byte c))
    (h48 : 48 ≤ c.toNat) (h57 : ¬ c.toNat ≤ 57) :
    evalExpr env m (numberDigit (.var "i" .u64)) = .ok (.int 0) := by
  have h1 := eval_le48_const env m b o i c hdata hi hlt hcell
  have h2 := eval_le57 env m b o i c hdata hi hlt hcell
  have h1' : evalExpr env m (.cmp .le (.const (.int 48) .u8) (byteAt (.var "i" .u64))) =
      .ok (.int 1) := by rw [h1]; simp [h48]
  have h2' : evalExpr env m (.cmp .le (byteAt (.var "i" .u64)) (.const (.int 57) .u8)) =
      .ok (.int 0) := by rw [h2]; simp [h57]
  simp only [numberDigit]
  exact eval_andThen_zero_right _ _ _ _ h1' h2'

theorem eval_cond_ok (b o n i : Nat) (m : Mem) (hn : n < 2 ^ 64)
    (hlt : i < 2 ^ 64)
    (hbuf : ∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c)) :
    evalCond (numberEnv b o n i) m numberCond =
      .ok (decide (i < n ∧ isDigitNat (byteOf m b o i))) := by
  by_cases hin : i < n
  · obtain ⟨c, hc⟩ := hbuf i hin
    have hbo : byteOf m b o i = c.toNat := by simp [byteOf, hc]
    have hlt1 : evalExpr (numberEnv b o n i) m
        (.cmp .lt (.var "i" .u64) (.var "n" .u64)) = .ok (.int 1) := by
      rw [eval_i_lt b o n i m hlt hn]; simp [hin]
    by_cases h48 : 48 ≤ c.toNat
    · by_cases h57 : c.toNat ≤ 57
      · have hdig := eval_numberDigit_one (numberEnv b o n i) m b o i c
          (numberEnv_data b o n i) (numberEnv_i b o n i) hlt hc h48 h57
        have houter := eval_andThen_one _ _ _ _ hlt1 hdig
        simp [evalCond, numberCond, houter, hin, hbo, isDigitNat, h48, h57, Val.truthy]
      · have hdig := eval_numberDigit_zero_right (numberEnv b o n i) m b o i c
          (numberEnv_data b o n i) (numberEnv_i b o n i) hlt hc h48 h57
        have houter := eval_andThen_zero_right _ _ _ _ hlt1 hdig
        simp [evalCond, numberCond, houter, hin, hbo, isDigitNat, h48, h57, Val.truthy]
    · have hdig := eval_numberDigit_zero_left (numberEnv b o n i) m b o i c
        (numberEnv_data b o n i) (numberEnv_i b o n i) hlt hc h48
      have houter := eval_andThen_zero_right _ _ _ _ hlt1 hdig
      simp [evalCond, numberCond, houter, hin, hbo, isDigitNat, h48, Val.truthy]
  · have hlt0 : evalExpr (numberEnv b o n i) m
        (.cmp .lt (.var "i" .u64) (.var "n" .u64)) = .ok (.int 0) := by
      rw [eval_i_lt b o n i m hlt hn]; simp [hin]
    have houter := eval_andThen_zero_left (numberEnv b o n i) m
      (.cmp .lt (.var "i" .u64) (.var "n" .u64)) (numberDigit (.var "i" .u64)) hlt0
    simp [evalCond, numberCond, houter, hin, Val.truthy]

theorem eval_cond_no_fault (b o n i : Nat) (m : Mem) (hn : n < 2 ^ 64)
    (hlt : i < 2 ^ 64)
    (hbuf : ∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c))
    (f : Fault) :
    evalCond (numberEnv b o n i) m numberCond ≠ .error f := by
  rw [eval_cond_ok b o n i m hn hlt hbuf]
  intro h
  cases h

theorem numberCond_true (b o n i : Nat) (m : Mem) (hn : n < 2 ^ 64)
    (hlt : i < 2 ^ 64)
    (hbuf : ∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c))
    (h : evalCond (numberEnv b o n i) m numberCond = .ok true) :
    i < n ∧ isDigitNat (byteOf m b o i) := by
  have hok := eval_cond_ok b o n i m hn hlt hbuf
  rw [hok] at h
  have hp : decide (i < n ∧ isDigitNat (byteOf m b o i)) = true := by simpa using h
  exact of_decide_eq_true hp

theorem numberCond_false (b o n i : Nat) (m : Mem) (hn : n < 2 ^ 64)
    (hlt : i < 2 ^ 64)
    (hbuf : ∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c))
    (hle : i ≤ n)
    (h : evalCond (numberEnv b o n i) m numberCond = .ok false) :
    i = n ∨ ¬ isDigitNat (byteOf m b o i) := by
  have hok := eval_cond_ok b o n i m hn hlt hbuf
  rw [hok] at h
  have hp : decide (i < n ∧ isDigitNat (byteOf m b o i)) = false := by simpa using h
  by_cases hin : i < n
  · right
    intro hd
    have htrue : decide (i < n ∧ isDigitNat (byteOf m b o i)) = true := by simp [hin, hd]
    rw [htrue] at hp
    exact absurd hp (by decide)
  · left
    omega

theorem eval_inc (b o n i : Nat) (m : Mem) (hi1 : i + 1 < 2 ^ 64) :
    evalExpr (numberEnv b o n i) m numberIncExpr = .ok (.int ((i + 1 : Nat) : Int)) := by
  simp [numberIncExpr, evalExpr, numberEnv_i, Val.arith, Val.ofSigned, Ty.isSigned,
    Ty.bitWidth, Ty.interpret, Val.normalize]
  change (↑(i + 1) : Int) % ((2 : Int) ^ 64) = (↑(i + 1) : Int)
  rw [number_mod_2_64 (i + 1) hi1]

/-! ## The loop invariant and its proof -/

/-- The loop invariant at the loop head: the cursor is between `i0` and `n`,
and every byte from `i0` up to it is a digit. -/
def numberInv (b o n i0 : Nat) (m : Mem) (env : Env) (m' : Mem) : Prop :=
  ∃ i', i0 ≤ i' ∧ i' ≤ n ∧ m' = m ∧ env = numberEnv b o n i' ∧
    (∀ k, i0 ≤ k → k < i' → isDigitNat (byteOf m b o k))

/-- The loop variant: the distance from the index to the buffer end. -/
def numberVar (n : Nat) (env : Env) (_m : Mem) : Nat :=
  match env "i" with
  | some (.int x) => n - x.toNat
  | _ => 0

/-- The loop post, before the return: the value is the scan result, the heap is
unchanged. -/
def numberLoopPost (b o n i0 : Nat) (m : Mem) : Outcome → Prop :=
  fun out =>
    ∃ v m', out = .ret v m' ∧ m' = m ∧
      v = .int (numberResult (byteOf m b o) n i0 : Int)

theorem numberVar_env (b o n i : Nat) (m : Mem) :
    numberVar n (numberEnv b o n i) m = n - i := by
  simp only [numberVar, numberEnv_i]
  have h : ((i : Int)).toNat = i :=
    Int.natCast_inj.mp (Int.toNat_of_nonneg (Int.natCast_nonneg i))
  rw [h]

theorem numberInv_init (b o n i0 : Nat) (m : Mem) (hin : i0 < n) :
    numberInv b o n i0 m (numberEnv b o n i0) m := by
  refine ⟨i0, by omega, by omega, rfl, rfl, ?_⟩
  intro k hk hlt
  omega

theorem Steps_trans {s t u : State} (h : Steps s t) (h' : Steps t u) : Steps s u := by
  induction h with
  | refl => exact h'
  | step hs _ ih => exact Steps.step hs (ih h')

/-- One pass: either it reaches the next loop head with a smaller variant, or it
finishes with the scan result. -/
theorem numberInv_step (b o n i0 : Nat) (m : Mem) (hn : n < 2 ^ 64)
    (hbuf : ∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c)) :
    ∀ (env : Env) (mem : Mem), numberInv b o n i0 m env mem →
      evalCond env mem numberCond = .ok true →
      (∃ env' mem', numberInv b o n i0 m env' mem' ∧
          evalCond env' mem' numberCond = .ok true ∧
            numberVar n env' mem' < numberVar n env mem' ∧
              Steps ⟨env, mem, .assign (.local "i") numberIncExpr,
                  .loop numberCond (.assign (.local "i") numberIncExpr) numberK⟩
                ⟨env', mem', .assign (.local "i") numberIncExpr,
                  .loop numberCond (.assign (.local "i") numberIncExpr) numberK⟩)
      ∨ (∃ out, numberLoopPost b o n i0 m out ∧
          HaltsTo ⟨env, mem, .assign (.local "i") numberIncExpr,
              .loop numberCond (.assign (.local "i") numberIncExpr) numberK⟩ out) := by
  intro env mem hI hcond
  rcases hI with ⟨i', hi0i', hi'n, hmem, henv, hdigits⟩
  subst mem
  subst henv
  have hi64 : i' < 2 ^ 64 := by omega
  obtain ⟨hin', hdig'⟩ := numberCond_true b o n i' m hn hi64 hbuf hcond
  obtain ⟨c, hc⟩ := hbuf i' hin'
  have hbo : byteOf m b o i' = c.toNat := by simp [byteOf, hc]
  have hdig'nat : isDigitNat (byteOf m b o i') := hdig'
  have hdigits1 : ∀ k, i0 ≤ k → k < i' + 1 → isDigitNat (byteOf m b o k) := by
    intro k hk hklt
    by_cases hki : k = i'
    · subst hki
      exact hdig'nat
    · exact hdigits k hk (by omega)
  have hlt1 : i' + 1 < 2 ^ 64 := by omega
  have hincE : evalExpr (numberEnv b o n i') m numberIncExpr = .ok (.int (i' + 1)) :=
    eval_inc b o n i' m hlt1
  by_cases hnext : i' + 1 < n ∧ isDigitNat (byteOf m b o (i' + 1))
  · have hcond3 : evalCond (numberEnv b o n (i' + 1)) m numberCond = .ok true := by
      rw [eval_cond_ok b o n (i' + 1) m hn hlt1 hbuf]
      rw [decide_eq_true hnext]
    have hstep : Step (⟨numberEnv b o n i', m,
          .assign (.local "i") numberIncExpr,
          .loop numberCond (.assign (.local "i") numberIncExpr) numberK⟩ : State)
        (.step ⟨numberEnv b o n (i' + 1), m,
          .assign (.local "i") numberIncExpr,
          .loop numberCond (.assign (.local "i") numberIncExpr) numberK⟩) := by
      have hc' : evalCond ((numberEnv b o n i').update "i" (.int ((i' + 1 : Nat) : Int))) m
          numberCond = .ok true := by
        rw [numberEnv_update_i]
        exact hcond3
      have h := Step.assignLocal (x := "i") (e := numberIncExpr)
        (v := .int ((i' + 1 : Nat) : Int)) hincE
        (Resume.loopTrue (env := (numberEnv b o n i').update "i" (.int ((i' + 1 : Nat) : Int)))
          (m := m) (c := numberCond) (body := .assign (.local "i") numberIncExpr)
          (k := numberK) hc')
      rw [numberEnv_update_i] at h
      exact h
    have hI' : numberInv b o n i0 m (numberEnv b o n (i' + 1)) m :=
      ⟨i' + 1, by omega, by omega, rfl, rfl, hdigits1⟩
    refine Or.inl ⟨_, m, hI', hcond3, ?_, Steps.step hstep (Steps.refl _)⟩
    rw [numberVar_env, numberVar_env]
    omega
  · have hi1n : i' + 1 ≤ n := by omega
    have hstop : i' + 1 = n ∨ ¬ isDigitNat (byteOf m b o (i' + 1)) := by
      by_cases heq : i' + 1 = n
      · exact Or.inl heq
      · exact Or.inr (fun hd => hnext ⟨by omega, hd⟩)
    have hcond3f : evalCond (numberEnv b o n (i' + 1)) m numberCond = .ok false := by
      rw [eval_cond_ok b o n (i' + 1) m hn hlt1 hbuf]
      rw [decide_eq_false_iff_not.mpr hnext]
    have hscan : scanStop (byteOf m b o) n i0 = i' + 1 :=
      scanStop_eq (byteOf m b o) hstop hdigits1 (by omega) hi1n
    have hretE : evalExpr (numberEnv b o n (i' + 1)) m (.var "i" .u64) =
        .ok (.int ((i' + 1 : Nat) : Int)) := by
      simp [evalExpr, numberEnv_i]
    have hstep : Step (⟨numberEnv b o n i', m,
          .assign (.local "i") numberIncExpr,
          .loop numberCond (.assign (.local "i") numberIncExpr) numberK⟩ : State)
        (.step ⟨numberEnv b o n (i' + 1), m,
          .ret (some (.var "i" .u64)), .stop⟩) := by
      have hc' : evalCond ((numberEnv b o n i').update "i" (.int ((i' + 1 : Nat) : Int))) m
          numberCond = .ok false := by
        rw [numberEnv_update_i]
        exact hcond3f
      have h := Step.assignLocal (x := "i") (e := numberIncExpr)
        (v := .int ((i' + 1 : Nat) : Int)) hincE
        (Resume.loopFalse (env := (numberEnv b o n i').update "i" (.int ((i' + 1 : Nat) : Int)))
          (m := m) (c := numberCond) (body := .assign (.local "i") numberIncExpr)
          (k := numberK) hc'
          (Resume.seq (env := (numberEnv b o n i').update "i" (.int ((i' + 1 : Nat) : Int)))
            (m := m) (b := .ret (some (.var "i" .u64))) (k := .stop)))
      rw [numberEnv_update_i] at h
      exact h
    have hstepsT : Steps ⟨numberEnv b o n i', m,
          .assign (.local "i") numberIncExpr,
          .loop numberCond (.assign (.local "i") numberIncExpr) numberK⟩
        ⟨numberEnv b o n (i' + 1), m, .ret (some (.var "i" .u64)), .stop⟩ :=
      Steps.step hstep (Steps.refl _)
    have hhalts : HaltsTo ⟨numberEnv b o n i', m,
          .assign (.local "i") numberIncExpr,
          .loop numberCond (.assign (.local "i") numberIncExpr) numberK⟩
        (.ret (.int ((i' + 1 : Nat) : Int)) m) :=
      Steps.sound hstepsT (HaltsTo.ret (Step.retSome hretE))
    have hres : numberResult (byteOf m b o) n i0 = i' + 1 := by
      simp only [numberResult]
      exact hscan
    refine Or.inr ⟨_, ⟨_, m, rfl, rfl, ?_⟩, hhalts⟩
    simp only [hres]

/-- The loop's zero-iteration exit: the return value is the scan result. -/
theorem numberInv_exit (b o n i0 : Nat) (m : Mem) (hn : n < 2 ^ 64)
    (hbuf : ∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c)) :
    ∀ (env : Env) (mem : Mem), numberInv b o n i0 m env mem →
      evalCond env mem numberCond = .ok false →
      ∃ out, numberLoopPost b o n i0 m out ∧ HaltFrom (finish env mem numberK) out := by
  intro env mem hI hcond
  rcases hI with ⟨i', hi0i', hi'n, hmem, henv, hdigits⟩
  subst mem
  subst henv
  have hi64 : i' < 2 ^ 64 := by omega
  have hstop : i' = n ∨ ¬ isDigitNat (byteOf m b o i') :=
    numberCond_false b o n i' m hn hi64 hbuf hi'n hcond
  have hscan : scanStop (byteOf m b o) n i0 = i' :=
    scanStop_eq (byteOf m b o) hstop hdigits hi0i' hi'n
  have hretE : evalExpr (numberEnv b o n i') m (.var "i" .u64) = .ok (.int (i' : Int)) := by
    simp [evalExpr, numberEnv_i]
  have hfin : finish (numberEnv b o n i') m numberK =
      .step ⟨numberEnv b o n i', m, .ret (some (.var "i" .u64)), .stop⟩ := by
    simp [finish, numberK]
  refine ⟨.ret (.int (i' : Int)) m, ⟨_, m, rfl, rfl, ?_⟩, ?_⟩
  · simp only [numberResult, hscan]
  · rw [hfin]
    exact HaltFrom.step (HaltsTo.ret (Step.retSome hretE))

/-- The condition never faults under the invariant. -/
theorem numberInv_fault (b o n i0 : Nat) (m : Mem) (hn : n < 2 ^ 64)
    (hbuf : ∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c)) :
    ∀ (env : Env) (mem : Mem) (f : Fault), numberInv b o n i0 m env mem →
      evalCond env mem numberCond = .error f → numberLoopPost b o n i0 m (.fault f) := by
  intro env mem f hI hcond
  rcases hI with ⟨i', hi0i', hi'n, hmem, henv, hdigits⟩
  subst mem
  subst henv
  have hi64 : i' < 2 ^ 64 := by omega
  exact absurd hcond (eval_cond_no_fault b o n i' m hn hi64 hbuf f)

/-- The two statements before the loop: the `seq` transition, from the bound
parameters to the loop with its continuation. -/
theorem number_init_steps (b o n i0 : Nat) (m : Mem) :
    Steps (initState numberFunc [.ptr b o, .int (n : Int), .int (i0 : Int)] m)
      ⟨numberEnv b o n i0, m,
        .while numberCond (.assign (.local "i") numberIncExpr), numberK⟩ := by
  have h1 : Step (initState numberFunc [.ptr b o, .int (n : Int), .int (i0 : Int)] m)
      (.step ⟨numberEnv b o n i0, m,
        .while numberCond (.assign (.local "i") numberIncExpr), numberK⟩) := by
    simpa [stepFun, initState, numberFunc, numberEnv, numberK] using
      Step_stepFun (initState numberFunc [.ptr b o, .int (n : Int), .int (i0 : Int)] m)
  exact Steps.step h1 (Steps.refl _)

/-- Total correctness of the number scanner at `numberContract`. -/
theorem number_totalCorrect : SatisfiesTotal numberFunc numberContract := by
  intro args m hpre
  rcases hpre with ⟨b, o, n, i0, hargs, hin, hn64, hbuf, hdig0⟩
  subst hargs
  obtain ⟨out, hP, hhalt⟩ := while_rule
    (c := numberCond) (body := .assign (.local "i") numberIncExpr) (k := numberK)
    (I := numberInv b o n i0 m) (V := numberVar n) (P := numberLoopPost b o n i0 m)
    (env₀ := numberEnv b o n i0) (m₀ := m)
    (numberInv_init b o n i0 m hin)
    (numberInv_step b o n i0 m hn64 hbuf)
    (numberInv_exit b o n i0 m hn64 hbuf)
    (numberInv_fault b o n i0 m hn64 hbuf)
  rcases hP with ⟨v, m', hout, hm', hv⟩
  subst hout
  refine ⟨v, m', ?_, ?_⟩
  · exact Steps.sound (number_init_steps b o n i0 m) hhalt
  · exact ⟨b, o, n, i0, rfl, hm', hv, scanStop_maximal (byteOf m b o) (by omega)⟩

/-- The run the contract's post names is maximal and nonempty. -/
theorem number_maximal (args : List Val) (m : Mem) (h : numberPre args m) :
    ∃ (b : Block) (o : Offset) (n i e : Nat),
      args = [.ptr b o, .int (n : Int), .int (i : Int)] ∧
        e = scanStop (byteOf m b o) n i ∧
          MaximalDigitRun (byteOf m b o) n i e ∧ i < e := by
  rcases h with ⟨b, o, n, i, hargs, hin, hn, hbuf, hdig⟩
  have hie : i ≤ n := by omega
  have hmax := scanStop_maximal (byteOf m b o) hie
  have hstop : scanStop (byteOf m b o) n i = scanStop (byteOf m b o) n (i + 1) := by
    rw [scanStop_def]
    split
    · rfl
    · rename_i hc
      exact absurd ⟨hin, hdig⟩ hc
  have hle1 : i + 1 ≤ n := by omega
  have hmax1 := scanStop_maximal (byteOf m b o) hle1
  have hle' : i + 1 ≤ scanStop (byteOf m b o) n (i + 1) := hmax1.1
  refine ⟨b, o, n, i, scanStop (byteOf m b o) n i, hargs, rfl, hmax, ?_⟩
  rw [hstop]
  omega

/-- The scanner returns the run's end, and that end is the maximal digit run
starting at the argument index. -/
theorem number_value_bound (args : List Val) (m : Mem) (h : numberPre args m) :
    ∃ (b : Block) (o : Offset) (n i e : Nat) (v : Val) (m' : Mem),
      args = [.ptr b o, .int (n : Int), .int (i : Int)] ∧
        e = scanStop (byteOf m b o) n i ∧
          MaximalDigitRun (byteOf m b o) n i e ∧
            HaltsTo (initState numberFunc args m) (.ret v m') ∧
              m' = m ∧ i < e ∧ e ≠ 0 ∧ v = .int (e : Int) := by
  rcases h with ⟨b, o, n, i, hargs, hin, hn, hbuf, hdig⟩
  obtain ⟨v, m', hhalts, hpost⟩ :=
    number_totalCorrect args m ⟨b, o, n, i, hargs, hin, hn, hbuf, hdig⟩
  rcases hpost with ⟨b', o', n', i', hargs', hm', hv, hmax⟩
  have hargs'' : ([.ptr b o, .int (n : Int), .int (i : Int)] : List Val)
      = [.ptr b' o', .int (n' : Int), .int (i' : Int)] := by
    rw [← hargs, hargs']
  injection hargs'' with h1 h2
  injection h1 with hb ho
  injection h2 with h3 h4
  injection h3 with hn'
  injection h4 with h5
  injection h5 with hi'
  have hn'' : n' = n := (Int.ofNat_inj.mp hn').symm
  have hi'' : i' = i := (Int.ofNat_inj.mp hi').symm
  subst b'
  subst o'
  subst n'
  subst i'
  have he : scanStop (byteOf m b o) n i ≠ 0 := by
    have hie : i ≤ n := by omega
    have hlt : i < scanStop (byteOf m b o) n i := by
      have hstop : scanStop (byteOf m b o) n i = scanStop (byteOf m b o) n (i + 1) := by
        rw [scanStop_def]
        split
        · rfl
        · rename_i hc
          exact absurd ⟨hin, hdig⟩ hc
      have hmax1 := scanStop_maximal (byteOf m b o) (by omega : i + 1 ≤ n)
      have hie' : i + 1 ≤ scanStop (byteOf m b o) n (i + 1) := hmax1.1
      rw [hstop]
      omega
    omega
  refine ⟨b, o, n, i, scanStop (byteOf m b o) n i, v, m',
    hargs, rfl, hmax, hhalts, hm', ?_, he, ?_⟩
  · have hinlt : i < scanStop (byteOf m b o) n i := by
      have hstop : scanStop (byteOf m b o) n i = scanStop (byteOf m b o) n (i + 1) := by
        rw [scanStop_def]
        split
        · rfl
        · rename_i hc
          exact absurd ⟨hin, hdig⟩ hc
      have hmax1 := scanStop_maximal (byteOf m b o) (by omega : i + 1 ≤ n)
      have hie' : i + 1 ≤ scanStop (byteOf m b o) n (i + 1) := hmax1.1
      rw [hstop]
      omega
    exact hinlt
  · rw [hv]
    simp only [numberResult]

/-- Non-triviality: `"123"` scans to `3`, a twenty-nine run scans to `20`, and
a twenty-one-ones run scans to `21`. -/
example :
    numberPre [.ptr 1 0, .int 3, .int 0] (numberTestMem [49, 50, 51]) ∧
      (∃ v m', HaltsTo
        (initState numberFunc [.ptr 1 0, .int 3, .int 0]
          (numberTestMem [49, 50, 51])) (.ret v m') ∧ v = .int 3) ∧
        (∃ v m', HaltsTo
          (initState numberFunc [.ptr 1 0, .int 20, .int 0]
            (numberTestConstMem 57 20)) (.ret v m') ∧ v = .int 20) ∧
          (∃ v m', HaltsTo
            (initState numberFunc [.ptr 1 0, .int 21, .int 0]
              (numberTestConstMem 49 21)) (.ret v m') ∧ v = .int 21) := by
  have hpre123 : numberPre [.ptr 1 0, .int 3, .int 0] (numberTestMem [49, 50, 51]) := by
    refine ⟨1, 0, 3, 0, rfl, by decide, by decide, ?_, ?_⟩
    · intro k hk
      exact ⟨_, by simpa using numberTestMem_cell [49, 50, 51] (k := k) hk⟩
    · simp [byteOf, numberTestMem, Mem.cell?, isDigitNat]
  have hpre999 : numberPre [.ptr 1 0, .int 20, .int 0] (numberTestConstMem 57 20) := by
    refine ⟨1, 0, 20, 0, rfl, by decide, by decide, ?_, ?_⟩
    · intro k hk
      exact ⟨57, by simp [numberTestConstMem, Mem.cell?, hk]⟩
    · simp [byteOf, numberTestConstMem, Mem.cell?, isDigitNat]
  have hpre111 : numberPre [.ptr 1 0, .int 21, .int 0] (numberTestConstMem 49 21) := by
    refine ⟨1, 0, 21, 0, rfl, by decide, by decide, ?_, ?_⟩
    · intro k hk
      exact ⟨49, by simp [numberTestConstMem, Mem.cell?, hk]⟩
    · simp [byteOf, numberTestConstMem, Mem.cell?, isDigitNat]
  refine ⟨hpre123, ?_, ?_, ?_⟩
  · obtain ⟨b, o, n, i, e, v, m', hargs, he, _hmax, hhalts, _hm', _hlt, _hne, hv⟩ :=
      number_value_bound _ _ hpre123
    injection hargs with h1 h2
    injection h1 with hb ho
    injection h2 with h3 h4
    injection h3 with hn
    injection h4 with h5
    injection h5 with hi
    have hn' : 3 = n := Int.ofNat_inj.mp hn
    have hi' : 0 = i := Int.ofNat_inj.mp hi
    subst b; subst o; subst n; subst i
    have hstop3 : scanStop (byteOf (numberTestMem [49, 50, 51]) 1 0) 3 0 = 3 := by
      refine scanStop_eq _ (Or.inl rfl) ?_ (by omega) (by omega)
      intro k _ hk
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk' with rfl | rfl | rfl <;> decide
    have he3 : e = 3 := by rw [he, hstop3]
    exact ⟨v, m', hhalts, by rw [hv, he3]; rfl⟩
  · obtain ⟨b, o, n, i, e, v, m', hargs, he, _hmax, hhalts, _hm', _hlt, _hne, hv⟩ :=
      number_value_bound _ _ hpre999
    injection hargs with h1 h2
    injection h1 with hb ho
    injection h2 with h3 h4
    injection h3 with hn
    injection h4 with h5
    injection h5 with hi
    have hn' : 20 = n := Int.ofNat_inj.mp hn
    have hi' : 0 = i := Int.ofNat_inj.mp hi
    subst b; subst o; subst n; subst i
    have hstop20 : scanStop (byteOf (numberTestConstMem 57 20) 1 0) 20 0 = 20 := by
      refine scanStop_eq _ (Or.inl rfl) ?_ (by omega) (by omega)
      intro k _ hk
      simp [byteOf, numberTestConstMem, Mem.cell?, hk, isDigitNat]
    have he20 : e = 20 := by rw [he, hstop20]
    exact ⟨v, m', hhalts, by rw [hv, he20]; rfl⟩
  · obtain ⟨b, o, n, i, e, v, m', hargs, he, _hmax, hhalts, _hm', _hlt, _hne, hv⟩ :=
      number_value_bound _ _ hpre111
    injection hargs with h1 h2
    injection h1 with hb ho
    injection h2 with h3 h4
    injection h3 with hn
    injection h4 with h5
    injection h5 with hi
    have hn' : 21 = n := Int.ofNat_inj.mp hn
    have hi' : 0 = i := Int.ofNat_inj.mp hi
    subst b; subst o; subst n; subst i
    have hstop21 : scanStop (byteOf (numberTestConstMem 49 21) 1 0) 21 0 = 21 := by
      refine scanStop_eq _ (Or.inl rfl) ?_ (by omega) (by omega)
      intro k _ hk
      simp [byteOf, numberTestConstMem, Mem.cell?, hk, isDigitNat]
    have he21 : e = 21 := by rw [he, hstop21]
    exact ⟨v, m', hhalts, by rw [hv, he21]; rfl⟩

#print axioms number_totalCorrect
#print axioms number_maximal
#print axioms number_value_bound

end Sealean.Examples
