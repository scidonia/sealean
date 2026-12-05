/-
The number scanner: `uint64_t scan_number(const uint8_t *data, uint64_t n,
uint64_t i)` consumes the maximal run of ASCII decimal digits beginning at
`i`, accumulating their decimal value in a `uint64_t` with an overflow guard,
and returns the index one past the run — or `0` when the run's value does not
fit in `uint64_t`.

The module has two halves. The pure model (`isDigitNat`, `byteOf`, `decVal`,
`scanStop`, `MaximalDigitRun`) says what the run is and what it is worth,
independently of the semantics. The program AST (`byteAt`, `digitVal`,
`numberCond`, `numberBody`, `numberFunc`) is the C loop. The proof connects
them: the loop invariant keeps the accumulator equal to the model value modulo
`2^64` and the overflow flag equal to the model's refusal bit, and the exit
condition makes the index the scan stop.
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

/-- The decimal value of the `k` bytes starting at `start`: the value an
unsigned decimal accumulator holds after `k` digits. -/
def decVal (get : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => decVal get start k * 10 + (get (start + k) - 48)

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

/-- `(uint64_t) data[idx] - 48`. -/
def digitVal (idx : Expr) : Expr :=
  .arith .sub (.cast (byteAt idx) .u64) (.const (.int 48) .u64) .u64

/-- The overflow guard: `over || value > 1844674407370955161 ||
(value == 1844674407370955161 && digit > 5)`. -/
def numberOverExpr : Expr :=
  .orElse
    (.orElse (.var "over" .u64)
      (.cmp .gt (.var "value" .u64) (.const (.int 1844674407370955161) .u64)))
    (.andThen
      (.cmp .eq (.var "value" .u64) (.const (.int 1844674407370955161) .u64))
      (.cmp .gt (digitVal (.var "i" .u64)) (.const (.int 5) .u64)))

/-- `value = value * 10 + digit` at `uint64_t`. -/
def numberValueExpr : Expr :=
  .arith .add
    (.arith .mul (.var "value" .u64) (.const (.int 10) .u64) .u64)
    (digitVal (.var "i" .u64)) .u64

/-- `i = i + 1` at `uint64_t`. -/
def numberIncExpr : Expr :=
  .arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64

/-- One loop iteration, in order: `over`, `value`, `i`. -/
def numberBody : Stmt :=
  .seq (.assign (.local "over") numberOverExpr)
    (.seq (.assign (.local "value") numberValueExpr)
      (.assign (.local "i") numberIncExpr))

/-- `i * (1 - over)`: `i` on success, `0` on overflow, without a branch. -/
def numberRetExpr : Expr :=
  .arith .mul (.var "i" .u64)
    (.arith .sub (.const (.int 1) .u64) (.var "over" .u64) .u64) .u64

/-- `uint64_t scan_number(const uint8_t *data, uint64_t n, uint64_t i)`:
scan the maximal digit run from `i`, accumulating its decimal value with an
overflow guard, and return the run's end, or `0` when its value does not fit
in `uint64_t`. -/
def numberFunc : Func where
  name := "scan_number"
  params :=
    [{ name := "data", ty := .ptr .u8 },
     { name := "n", ty := .u64 },
     { name := "i", ty := .u64 }]
  ret := .u64
  body :=
    .seq (.assign (.local "value") (.const (.int 0) .u64))
      (.seq (.assign (.local "over") (.const (.int 0) .u64))
        (.seq (.while numberCond numberBody) (.ret (some numberRetExpr))))

/-- The scanner precondition: the arguments are a live `n`-byte buffer, a
length below `2^64`, and an index `i < n` whose byte is an ASCII digit, so the
run starting at `i` is nonempty. -/
def numberPre (args : List Val) (m : Mem) : Prop :=
  ∃ (b : Block) (o : Offset) (n i : Nat),
    args = [.ptr b o, .int (n : Int), .int (i : Int)] ∧
      i < n ∧ n < 2 ^ 64 ∧
        (∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c)) ∧
          isDigitNat (byteOf m b o i)

/-- The scalar result of a scan: the run's end `e` when its value fits in
`uint64_t`, and `0` when it does not. Since the precondition makes the run
nonempty, `e > i >= 0`, so `0` is an unambiguous overflow sentinel. -/
def numberResult (get : Nat → Nat) (n i : Nat) : Nat :=
  let e := scanStop get n i
  if decVal get i (e - i) < 2 ^ 64 then e else 0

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

/-- The overflow guard's arithmetic: for a `uint64_t` accumulator `p` and a
digit `d`, `p * 10 + d` still fits exactly below the decimal threshold. -/
theorem number_guard (p d : Nat) (hp : p < 2 ^ 64) (hd : d ≤ 9) :
    p * 10 + d < 2 ^ 64 ↔
      p < 1844674407370955161 ∨ (p = 1844674407370955161 ∧ d ≤ 5) := by
  have h : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  rw [h]
  constructor <;> intro hh <;> omega

/-! ## Proof-side environment and evaluation lemmas -/

/-- The loop continuation: after the loop, return `numberRetExpr`. -/
def numberK : Cont := .seq (.ret (some numberRetExpr)) .stop

/-- The locals of a call at `(b, o, n, i)` with accumulator `value` and flag
`over`. -/
def numberEnv (b o n i value over : Nat) : Env :=
  (((bindArgs numberFunc.params [.ptr b o, .int (n : Int), .int (i : Int)]).update "value"
      (.int (value : Int))).update "over" (.int (over : Int)))

theorem numberEnv_data (b o n i value over : Nat) :
    numberEnv b o n i value over "data" = some (.ptr b o) := by
  simp [numberEnv, bindArgs, numberFunc, Env.update]

theorem numberEnv_n (b o n i value over : Nat) :
    numberEnv b o n i value over "n" = some (.int (n : Int)) := by
  simp [numberEnv, bindArgs, numberFunc, Env.update]

theorem numberEnv_i (b o n i value over : Nat) :
    numberEnv b o n i value over "i" = some (.int (i : Int)) := by
  simp [numberEnv, bindArgs, numberFunc, Env.update]

theorem numberEnv_value (b o n i value over : Nat) :
    numberEnv b o n i value over "value" = some (.int (value : Int)) := by
  simp [numberEnv, Env.update]

theorem numberEnv_over (b o n i value over : Nat) :
    numberEnv b o n i value over "over" = some (.int (over : Int)) := by
  simp [numberEnv, Env.update]

theorem numberEnv_update_over (b o n i value over over' : Nat) :
    (numberEnv b o n i value over).update "over" (.int (over' : Int)) =
      numberEnv b o n i value over' := by
  funext x
  by_cases hx : x = "over"
  · subst hx
    simp [numberEnv, Env.update]
  · simp [numberEnv, bindArgs, numberFunc, Env.update, hx]

theorem numberEnv_update_value (b o n i value value' over : Nat) :
    (numberEnv b o n i value over).update "value" (.int (value' : Int)) =
      numberEnv b o n i value' over := by
  funext x
  by_cases hx : x = "value"
  · subst hx
    simp [numberEnv, Env.update]
  · by_cases hx2 : x = "over"
    · subst hx2
      simp [numberEnv, Env.update, hx]
    · simp [numberEnv, bindArgs, numberFunc, Env.update, hx, hx2]

theorem numberEnv_update_i (b o n i value over i' : Nat) :
    (numberEnv b o n i value over).update "i" (.int (i' : Int)) =
      numberEnv b o n i' value over := by
  funext x
  by_cases hx : x = "i"
  · subst hx
    simp [numberEnv, bindArgs, numberFunc, Env.update]
  · by_cases hx2 : x = "value"
    · subst hx2
      simp [numberEnv, Env.update, hx]
    · by_cases hx3 : x = "over"
      · subst hx3
        simp [numberEnv, Env.update, hx]
      · by_cases hx4 : x = "n"
        · subst hx4
          simp [numberEnv, bindArgs, numberFunc, Env.update, hx, hx2, hx3]
        · by_cases hx5 : x = "data"
          · subst hx5
            simp [numberEnv, bindArgs, numberFunc, Env.update, hx, hx2, hx3]
          · simp [numberEnv, bindArgs, numberFunc, Env.update, hx, hx2, hx3, hx4, hx5]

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

theorem eval_i_lt (b o n i value over : Nat) (m : Mem) (hlt : i < 2 ^ 64) (hn : n < 2 ^ 64) :
    evalExpr (numberEnv b o n i value over) m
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

theorem eval_cond_ok (b o n i value over : Nat) (m : Mem) (hn : n < 2 ^ 64)
    (hlt : i < 2 ^ 64)
    (hbuf : ∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c)) :
    evalCond (numberEnv b o n i value over) m numberCond =
      .ok (decide (i < n ∧ isDigitNat (byteOf m b o i))) := by
  by_cases hin : i < n
  · obtain ⟨c, hc⟩ := hbuf i hin
    have hbo : byteOf m b o i = c.toNat := by simp [byteOf, hc]
    have hlt1 : evalExpr (numberEnv b o n i value over) m
        (.cmp .lt (.var "i" .u64) (.var "n" .u64)) = .ok (.int 1) := by
      rw [eval_i_lt b o n i value over m hlt hn]; simp [hin]
    by_cases h48 : 48 ≤ c.toNat
    · by_cases h57 : c.toNat ≤ 57
      · have hdig := eval_numberDigit_one (numberEnv b o n i value over) m b o i c
          (numberEnv_data b o n i value over) (numberEnv_i b o n i value over) hlt hc h48 h57
        have houter := eval_andThen_one _ _ _ _ hlt1 hdig
        simp [evalCond, numberCond, houter, hin, hbo, isDigitNat, h48, h57, Val.truthy]
      · have hdig := eval_numberDigit_zero_right (numberEnv b o n i value over) m b o i c
          (numberEnv_data b o n i value over) (numberEnv_i b o n i value over) hlt hc h48 h57
        have houter := eval_andThen_zero_right _ _ _ _ hlt1 hdig
        simp [evalCond, numberCond, houter, hin, hbo, isDigitNat, h48, h57, Val.truthy]
    · have hdig := eval_numberDigit_zero_left (numberEnv b o n i value over) m b o i c
        (numberEnv_data b o n i value over) (numberEnv_i b o n i value over) hlt hc h48
      have houter := eval_andThen_zero_right _ _ _ _ hlt1 hdig
      simp [evalCond, numberCond, houter, hin, hbo, isDigitNat, h48, Val.truthy]
  · have hlt0 : evalExpr (numberEnv b o n i value over) m
        (.cmp .lt (.var "i" .u64) (.var "n" .u64)) = .ok (.int 0) := by
      rw [eval_i_lt b o n i value over m hlt hn]; simp [hin]
    have houter := eval_andThen_zero_left (numberEnv b o n i value over) m
      (.cmp .lt (.var "i" .u64) (.var "n" .u64)) (numberDigit (.var "i" .u64)) hlt0
    simp [evalCond, numberCond, houter, hin, Val.truthy]

theorem eval_cond_no_fault (b o n i value over : Nat) (m : Mem) (hn : n < 2 ^ 64)
    (hlt : i < 2 ^ 64)
    (hbuf : ∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c))
    (f : Fault) :
    evalCond (numberEnv b o n i value over) m numberCond ≠ .error f := by
  rw [eval_cond_ok b o n i value over m hn hlt hbuf]
  intro h
  cases h

theorem numberCond_true (b o n i value over : Nat) (m : Mem) (hn : n < 2 ^ 64)
    (hlt : i < 2 ^ 64)
    (hbuf : ∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c))
    (h : evalCond (numberEnv b o n i value over) m numberCond = .ok true) :
    i < n ∧ isDigitNat (byteOf m b o i) := by
  have hok := eval_cond_ok b o n i value over m hn hlt hbuf
  rw [hok] at h
  have hp : decide (i < n ∧ isDigitNat (byteOf m b o i)) = true := by simpa using h
  exact of_decide_eq_true hp

theorem numberCond_false (b o n i value over : Nat) (m : Mem) (hn : n < 2 ^ 64)
    (hlt : i < 2 ^ 64)
    (hbuf : ∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c))
    (hle : i ≤ n)
    (h : evalCond (numberEnv b o n i value over) m numberCond = .ok false) :
    i = n ∨ ¬ isDigitNat (byteOf m b o i) := by
  have hok := eval_cond_ok b o n i value over m hn hlt hbuf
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

theorem eval_digitVal (b o n i value over : Nat) (m : Mem) (c : UInt8) (hlt : i < 2 ^ 64)
    (hcell : m.cell? b (o + i) = some (.byte c)) (h48 : 48 ≤ c.toNat) :
    evalExpr (numberEnv b o n i value over) m (digitVal (.var "i" .u64)) =
      .ok (.int (c.toNat - 48)) := by
  have hbyte := eval_byteAt (numberEnv b o n i value over) m b o i c
    (numberEnv_data b o n i value over) (numberEnv_i b o n i value over) hlt hcell
  have h256 : (c.toNat : Int) % 256 = (c.toNat : Int) := by
    rw [Int.emod_eq_of_lt]
    · exact Int.natCast_nonneg _
    · exact Int.ofNat_lt.mpr c.toNat_lt
  have hmodc : (c.toNat : Int) % 18446744073709551616 = (c.toNat : Int) := by
    rw [Int.emod_eq_of_lt]
    · exact Int.natCast_nonneg _
    · have h256lt : (c.toNat : Int) < 256 := by exact Int.ofNat_lt.mpr c.toNat_lt
      have hbig : (256 : Int) < 18446744073709551616 := by decide
      omega
  have hsrc : (byteAt (.var "i" .u64)).ty = .u8 := rfl
  have hcast : evalExpr (numberEnv b o n i value over) m (.cast (byteAt (.var "i" .u64)) .u64) =
      .ok (.int (c.toNat : Int)) := by
    rw [evalExpr]
    simp only [hbyte, hsrc, Val.cast]
    simp [Ty.isInteger, Val.normalize, Ty.interpret, Ty.isSigned, Ty.bitWidth]
    rw [h256, hmodc]
  simp only [digitVal]
  rw [evalExpr]
  rw [hcast]
  simp [evalExpr, Val.arith, Val.ofSigned, Ty.isSigned, Ty.bitWidth,
    Ty.interpret, Val.normalize]
  have hmodsub : ((c.toNat : Int) - 48) % 18446744073709551616 = ((c.toNat : Int) - 48) := by
    rw [Int.emod_eq_of_lt]
    · have h48' : (0 : Int) ≤ (c.toNat : Int) - 48 := by
        have : (48 : Int) ≤ (c.toNat : Int) := by exact Int.ofNat_le.mpr h48
        omega
      exact h48'
    · have h256lt : (c.toNat : Int) < 256 := by exact Int.ofNat_lt.mpr c.toNat_lt
      have hbig : (256 : Int) < 18446744073709551616 := by decide
      omega
  rw [hmodsub]

theorem eval_mul10 (b o n i value over : Nat) (m : Mem) (hvalue : value < 2 ^ 64) :
    evalExpr (numberEnv b o n i value over) m
      (.arith .mul (.var "value" .u64) (.const (.int 10) .u64) .u64) =
      .ok (.int ((value * 10) % 2 ^ 64)) := by
  have hmod : (value : Int) % 18446744073709551616 = (value : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg value) (by exact Int.ofNat_lt.mpr hvalue)
  simp [evalExpr, numberEnv_value, Val.arith, Ty.isSigned, Ty.bitWidth, Ty.interpret,
    Val.normalize]
  rw [hmod]
  simp only [Val.ofSigned, Ty.isSigned]
  simp only [Val.normalize, Ty.bitWidth]
  rw [show ((2 : Int) ^ 64) = 18446744073709551616 by decide]
  simp

theorem eval_valueExpr (b o n i value over : Nat) (m : Mem) (c : UInt8)
    (hlt : i < 2 ^ 64) (hcell : m.cell? b (o + i) = some (.byte c)) (h48 : 48 ≤ c.toNat)
    (hvalue : value < 2 ^ 64) :
    evalExpr (numberEnv b o n i value over) m numberValueExpr =
      .ok (.int ((value * 10 + (c.toNat - 48)) % 2 ^ 64)) := by
  have hdig := eval_digitVal b o n i value over m c hlt hcell h48
  have hmul := eval_mul10 b o n i value over m hvalue
  simp only [numberValueExpr]
  rw [evalExpr]
  rw [hmul]
  simp [hdig, Val.arith, Ty.isSigned, Ty.bitWidth, Ty.interpret,
    Val.normalize]
  simp [Val.ofSigned, Ty.isSigned, Val.normalize, Ty.bitWidth]

set_option linter.unusedSimpArgs false in
theorem eval_value_gt_max (b o n i value over : Nat) (m : Mem) (hvalue : value < 2 ^ 64) :
    evalExpr (numberEnv b o n i value over) m
      (.cmp .gt (.var "value" .u64) (.const (.int 1844674407370955161) .u64)) =
      .ok (.int (if value > 1844674407370955161 then 1 else 0)) := by
  have hmod : (value : Int) % 18446744073709551616 = (value : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg value) (by exact Int.ofNat_lt.mpr hvalue)
  simp [evalExpr, numberEnv_value, Val.compare, Expr.ty, Ty.interpret, Ty.isSigned,
    Ty.bitWidth, Val.normalize]
  omega

set_option linter.unusedSimpArgs false in
theorem eval_value_eq_max (b o n i value over : Nat) (m : Mem) (hvalue : value < 2 ^ 64) :
    evalExpr (numberEnv b o n i value over) m
      (.cmp .eq (.var "value" .u64) (.const (.int 1844674407370955161) .u64)) =
      .ok (.int (if value = 1844674407370955161 then 1 else 0)) := by
  have hmod : (value : Int) % 18446744073709551616 = (value : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg value) (by exact Int.ofNat_lt.mpr hvalue)
  simp [evalExpr, numberEnv_value, Val.compare, Expr.ty, Ty.interpret, Ty.isSigned,
    Ty.bitWidth, Val.normalize]
  omega

theorem eval_digit_gt5 (b o n i value over : Nat) (m : Mem) (c : UInt8)
    (hlt : i < 2 ^ 64) (hcell : m.cell? b (o + i) = some (.byte c)) (h48 : 48 ≤ c.toNat) :
    evalExpr (numberEnv b o n i value over) m
      (.cmp .gt (digitVal (.var "i" .u64)) (.const (.int 5) .u64)) =
      .ok (.int (if c.toNat - 48 > 5 then 1 else 0)) := by
  have hdig := eval_digitVal b o n i value over m c hlt hcell h48
  have hcast : ((c.toNat - 48 : Nat) : Int) = (c.toNat : Int) - 48 := by omega
  have hmodsub : ((c.toNat : Int) - 48) % 18446744073709551616 = ((c.toNat : Int) - 48) := by
    rw [Int.emod_eq_of_lt]
    · have : (48 : Int) ≤ (c.toNat : Int) := by exact Int.ofNat_le.mpr h48
      omega
    · have h256lt : (c.toNat : Int) < 256 := by exact Int.ofNat_lt.mpr c.toNat_lt
      have hbig : (256 : Int) < 18446744073709551616 := by decide
      omega
  rw [evalExpr]
  rw [hdig]
  simp [evalExpr, digitVal, byteAt, Val.compare, Expr.ty, Ty.interpret, Ty.isSigned, Ty.bitWidth,
    Val.normalize]
  rw [hmodsub]
  by_cases h : 5 < c.toNat - 48
  · have h' : 5 < (c.toNat : Int) - 48 := by omega
    simp [h, h']
  · have h' : ¬ 5 < (c.toNat : Int) - 48 := by omega
    simp [h, h']

theorem eval_inc (b o n i value over : Nat) (m : Mem) (hi1 : i + 1 < 2 ^ 64) :
    evalExpr (numberEnv b o n i value over) m numberIncExpr = .ok (.int (i + 1)) := by
  simp [numberIncExpr, evalExpr, numberEnv_i, Val.arith, Val.ofSigned, Ty.isSigned,
    Ty.bitWidth, Ty.interpret, Val.normalize]
  change (↑(i + 1) : Int) % ((2 : Int) ^ 64) = (↑(i + 1) : Int)
  rw [number_mod_2_64 (i + 1) hi1]

theorem eval_ret (b o n i value over : Nat) (m : Mem) (hlt : i < 2 ^ 64)
    (hov : over ≤ 1) :
    evalExpr (numberEnv b o n i value over) m numberRetExpr =
      .ok (.int (i * (1 - over))) := by
  have hov' : over = 0 ∨ over = 1 := by omega
  have hmod : (i : Int) % 18446744073709551616 = (i : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg i) (by exact Int.ofNat_lt.mpr hlt)
  rcases hov' with rfl | rfl
  · simp [numberRetExpr, evalExpr, numberEnv_i, numberEnv_over, Val.arith, Val.ofSigned,
      Ty.isSigned, Ty.bitWidth, Ty.interpret, Val.normalize]
    exact hmod
  · simp [numberRetExpr, evalExpr, numberEnv_i, numberEnv_over, Val.arith, Val.ofSigned,
      Ty.isSigned, Ty.bitWidth, Ty.interpret, Val.normalize]

theorem eval_numberOverExpr (b o n i value over : Nat) (m : Mem) (c : UInt8)
    (hlt : i < 2 ^ 64) (hcell : m.cell? b (o + i) = some (.byte c)) (h48 : 48 ≤ c.toNat)
    (hvalue : value < 2 ^ 64) (hov : over ≤ 1) :
    evalExpr (numberEnv b o n i value over) m numberOverExpr =
      .ok (.int (if over = 1 ∨ value > 1844674407370955161 ∨
        (value = 1844674407370955161 ∧ 5 < c.toNat - 48) then 1 else 0)) := by
  have hgt := eval_value_gt_max b o n i value over m hvalue
  have heq := eval_value_eq_max b o n i value over m hvalue
  have hd5 := eval_digit_gt5 b o n i value over m c hlt hcell h48
  have hovE : evalExpr (numberEnv b o n i value over) m (.var "over" .u64) =
      .ok (.int (over : Int)) := by
    simp [evalExpr, numberEnv_over]
  have hov01 : ((over : Int)) = 0 ∨ ((over : Int)) = 1 := by
    have h : over = 0 ∨ over = 1 := by omega
    rcases h with h | h <;> simp [h]
  have hgt01 : (if value > 1844674407370955161 then (1 : Int) else 0) = 0 ∨
      (if value > 1844674407370955161 then (1 : Int) else 0) = 1 := by
    by_cases hg : value > 1844674407370955161 <;> simp [hg]
  have hd501 : (if 5 < c.toNat - 48 then (1 : Int) else 0) = 0 ∨
      (if 5 < c.toNat - 48 then (1 : Int) else 0) = 1 := by
    by_cases h5 : 5 < c.toNat - 48 <;> simp [h5]
  have hinner : evalExpr (numberEnv b o n i value over) m
      (.andThen (.cmp .eq (.var "value" .u64) (.const (.int 1844674407370955161) .u64))
                (.cmp .gt (digitVal (.var "i" .u64)) (.const (.int 5) .u64))) =
      .ok (.int (if value = 1844674407370955161 ∧ 5 < c.toNat - 48 then 1 else 0)) := by
    have h := eval_andThen_of (numberEnv b o n i value over) m
      (.cmp .eq (.var "value" .u64) (.const (.int 1844674407370955161) .u64))
      (.cmp .gt (digitVal (.var "i" .u64)) (.const (.int 5) .u64))
      (if value = 1844674407370955161 then 1 else 0) (if 5 < c.toNat - 48 then 1 else 0)
      (by by_cases he : value = 1844674407370955161 <;> simp [he]) hd501 heq hd5
    rw [h]
    by_cases he : value = 1844674407370955161 <;> by_cases h5 : 5 < c.toNat - 48 <;>
      simp [he, h5]
  have hinner01 : (if value = 1844674407370955161 ∧ 5 < c.toNat - 48 then (1 : Int) else 0) = 0 ∨
      (if value = 1844674407370955161 ∧ 5 < c.toNat - 48 then (1 : Int) else 0) = 1 := by
    by_cases he : value = 1844674407370955161 <;> by_cases h5 : 5 < c.toNat - 48 <;> simp [he, h5]
  have hleft : evalExpr (numberEnv b o n i value over) m
      (.orElse (.var "over" .u64) (.cmp .gt (.var "value" .u64)
        (.const (.int 1844674407370955161) .u64))) =
      .ok (.int (if over = 1 ∨ value > 1844674407370955161 then 1 else 0)) := by
    have h := eval_orElse_of (numberEnv b o n i value over) m
      (.var "over" .u64) (.cmp .gt (.var "value" .u64) (.const (.int 1844674407370955161) .u64))
      (over : Int) (if value > 1844674407370955161 then 1 else 0) hov01 hgt01 hovE hgt
    rw [h]
    by_cases ho : over = 1
    · simp [ho]
    · have hov0 : ¬ (over : Int) = 1 := fun hh => ho (Int.ofNat_inj.mp hh)
      by_cases hg : value > 1844674407370955161
      · simp [hov0, hg, ho]
      · simp [hov0, hg, ho]
  have hleft01 : (if over = 1 ∨ value > 1844674407370955161 then (1 : Int) else 0) = 0 ∨
      (if over = 1 ∨ value > 1844674407370955161 then (1 : Int) else 0) = 1 := by
    by_cases ho : over = 1 <;> by_cases hg : value > 1844674407370955161 <;>
      simp [ho, hg]
  have houter := eval_orElse_of (numberEnv b o n i value over) m
    (.orElse (.var "over" .u64) (.cmp .gt (.var "value" .u64)
      (.const (.int 1844674407370955161) .u64)))
    (.andThen (.cmp .eq (.var "value" .u64) (.const (.int 1844674407370955161) .u64))
              (.cmp .gt (digitVal (.var "i" .u64)) (.const (.int 5) .u64)))
    (if over = 1 ∨ value > 1844674407370955161 then 1 else 0)
    (if value = 1844674407370955161 ∧ 5 < c.toNat - 48 then 1 else 0)
    hleft01 hinner01 hleft hinner
  simp only [numberOverExpr]
  rw [houter]
  by_cases ho : over = 1 <;> by_cases hg : value > 1844674407370955161 <;>
    by_cases he : value = 1844674407370955161 <;> by_cases h5 : 5 < c.toNat - 48 <;>
      simp [ho, hg, he, h5]

/-! ## The loop invariant and its arithmetic -/

theorem number_add_mul_mod (a d : Nat) :
    (a % 2 ^ 64 * 10 + d) % 2 ^ 64 = (a * 10 + d) % 2 ^ 64 := by
  have h : a % 2 ^ 64 * 10 % 2 ^ 64 = a * 10 % 2 ^ 64 := by
    rw [Nat.mul_mod, Nat.mul_mod a 10]
    simp
  rw [Nat.add_mod (a % 2 ^ 64 * 10) d, Nat.add_mod (a * 10) d, h]

theorem number_mod_step (D d value : Nat) (hvalue : value = D % 2 ^ 64) :
    (value * 10 + d) % 2 ^ 64 = (D * 10 + d) % 2 ^ 64 := by
  rw [hvalue]
  exact number_add_mul_mod D d

theorem number_decVal_step (get : Nat → Nat) (i0 i' : Nat) (hd : i0 ≤ i') :
    decVal get i0 (i' + 1 - i0) = decVal get i0 (i' - i0) * 10 + (get i' - 48) := by
  have h : i' + 1 - i0 = (i' - i0) + 1 := by omega
  rw [h]
  show decVal get i0 (i' - i0) * 10 + (get (i0 + (i' - i0)) - 48) =
    decVal get i0 (i' - i0) * 10 + (get i' - 48)
  rw [Nat.add_sub_of_le hd]

theorem number_over_step (D d value over : Nat)
    (hd : d ≤ 9) (hvalue : value = D % 2 ^ 64)
    (hover : over = (if D < 2 ^ 64 then 0 else 1)) :
    (if over = 1 ∨ value > 1844674407370955161 ∨
        (value = 1844674407370955161 ∧ 5 < d) then 1 else 0)
      = (if D * 10 + d < 2 ^ 64 then 0 else 1) := by
  by_cases hD : D < 2 ^ 64
  · have hval : value = D := by rw [hvalue, Nat.mod_eq_of_lt hD]
    have hov : over = 0 := by rw [hover]; simp [hD]
    have hguard := number_guard D d hD hd
    have hcond : (D > 1844674407370955161 ∨ (D = 1844674407370955161 ∧ 5 < d)) ↔
        ¬ (D * 10 + d < 2 ^ 64) := by
      rw [hguard]
      constructor <;> intro hh <;> omega
    rw [hval, hov]
    by_cases hlt : D * 10 + d < 2 ^ 64
    · have hnc : ¬ (D > 1844674407370955161 ∨ (D = 1844674407370955161 ∧ 5 < d)) :=
        fun hc => (hcond.mp hc) hlt
      simp [hlt, hnc]
    · have hc : D > 1844674407370955161 ∨ (D = 1844674407370955161 ∧ 5 < d) :=
        hcond.mpr hlt
      simp [hlt, hc]
  · have hov : over = 1 := by rw [hover]; simp [hD]
    have hDge : 2 ^ 64 ≤ D := by omega
    have hnotlt : ¬ D * 10 + d < 2 ^ 64 := by
      have hmul : 2 ^ 64 * 10 ≤ D * 10 := Nat.mul_le_mul_right 10 hDge
      have h10 : 2 ^ 64 ≤ 2 ^ 64 * 10 := Nat.le_mul_of_pos_right _ (by decide)
      omega
    rw [hov]
    simp [hnotlt]

/-- The loop invariant at the loop head. -/
def numberInv (b o n i0 : Nat) (m : Mem) (env : Env) (m' : Mem) : Prop :=
  ∃ (i' value over : Nat),
    i0 ≤ i' ∧ i' ≤ n ∧ m' = m ∧ env = numberEnv b o n i' value over ∧
      (∀ k, i0 ≤ k → k < i' → isDigitNat (byteOf m b o k)) ∧
        value = decVal (byteOf m b o) i0 (i' - i0) % 2 ^ 64 ∧
          over = (if decVal (byteOf m b o) i0 (i' - i0) < 2 ^ 64 then 0 else 1)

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

theorem numberVar_env (b o n i' value over : Nat) (m : Mem) :
    numberVar n (numberEnv b o n i' value over) m = n - i' := by
  simp only [numberVar, numberEnv_i]
  have h : ((i' : Int)).toNat = i' :=
    Int.natCast_inj.mp (Int.toNat_of_nonneg (Int.natCast_nonneg i'))
  rw [h]

theorem numberInv_init (b o n i0 : Nat) (m : Mem) (hin : i0 < n) :
    numberInv b o n i0 m (numberEnv b o n i0 0 0) m := by
  refine ⟨i0, 0, 0, by omega, by omega, rfl, rfl, ?_, ?_, ?_⟩
  · intro k hk hlt
    omega
  · rw [Nat.sub_self]
    rfl
  · rw [Nat.sub_self]
    have h0 : decVal (byteOf m b o) i0 0 = 0 := rfl
    rw [h0]
    simp

theorem Steps_trans {s t u : State} (h : Steps s t) (h' : Steps t u) : Steps s u := by
  induction h with
  | refl => exact h'
  | step hs _ ih => exact Steps.step hs (ih h')

/-- The overflow flag after one pass: set once the next digit would not fit. -/
def numberOverNext (value d over : Nat) : Nat :=
  if over = 1 ∨ value > 1844674407370955161 ∨
      (value = 1844674407370955161 ∧ 5 < d) then 1 else 0

/-- The accumulator after one pass, modulo `2^64`. -/
def numberValueNext (value d : Nat) : Nat := (value * 10 + d) % 2 ^ 64

theorem number_natCast_mod (a : Nat) :
    ((a % 2 ^ 64 : Nat) : Int) = (a : Int) % 18446744073709551616 := by
  rw [Int.natCast_emod]
  have h : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by
    rw [show (2 ^ 64 : Nat) = 18446744073709551616 by decide]
    rfl
  rw [h]

/-- The four machine steps of one pass up to the increment: `over`, `value`,
then the enclosing `seq` transitions. -/
theorem numberBody_steps_prefix (b o n i' value over : Nat) (m : Mem) (c : UInt8)
    (hlt : i' < 2 ^ 64) (hcell : m.cell? b (o + i') = some (.byte c))
    (h48 : 48 ≤ c.toNat) (hvalue : value < 2 ^ 64) (hover : over ≤ 1) :
    Steps ⟨numberEnv b o n i' value over, m, numberBody,
        .loop numberCond numberBody numberK⟩
      ⟨numberEnv b o n i' (numberValueNext value (c.toNat - 48))
          (numberOverNext value (c.toNat - 48) over),
        m, .assign (.local "i") numberIncExpr, .loop numberCond numberBody numberK⟩ := by
  have hovE : evalExpr (numberEnv b o n i' value over) m numberOverExpr =
      .ok (.int ((numberOverNext value (c.toNat - 48) over) : Int)) := by
    have h := eval_numberOverExpr b o n i' value over m c hlt hcell h48 hvalue hover
    rw [h]
    congr 1
    simp only [Val.int.injEq, numberOverNext]
    by_cases hc : over = 1 ∨ value > 1844674407370955161 ∨
        (value = 1844674407370955161 ∧ 5 < c.toNat - 48) <;> simp [hc]
  have hvalE : evalExpr (numberEnv b o n i' value
        (numberOverNext value (c.toNat - 48) over)) m numberValueExpr =
      .ok (.int (numberValueNext value (c.toNat - 48))) := by
    have h := eval_valueExpr b o n i' value (numberOverNext value (c.toNat - 48) over) m c
      hlt hcell h48 hvalue
    rw [h]
    simp only [Except.ok.injEq, Val.int.injEq]
    simp only [numberValueNext]
    have hb : ((value : Int) * 10 + ((c.toNat : Int) - 48))
        = ((value * 10 + (c.toNat - 48) : Nat) : Int) := by
      have hd : ((c.toNat - 48 : Nat) : Int) = (c.toNat : Int) - 48 := by omega
      push_cast
      rw [hd]
    rw [hb]
    exact (number_natCast_mod (value * 10 + (c.toNat - 48))).symm
  have s1 : stepFun ⟨numberEnv b o n i' value over, m, numberBody,
        .loop numberCond numberBody numberK⟩ =
      .step ⟨numberEnv b o n i' value over, m, .assign (.local "over") numberOverExpr,
        .seq (.seq (.assign (.local "value") numberValueExpr) (.assign (.local "i") numberIncExpr))
          (.loop numberCond numberBody numberK)⟩ := by
    simp [stepFun, numberBody]
  have s2 : stepFun ⟨numberEnv b o n i' value over, m, .assign (.local "over") numberOverExpr,
        .seq (.seq (.assign (.local "value") numberValueExpr) (.assign (.local "i") numberIncExpr))
          (.loop numberCond numberBody numberK)⟩ =
      .step ⟨numberEnv b o n i' value (numberOverNext value (c.toNat - 48) over), m,
        .seq (.assign (.local "value") numberValueExpr) (.assign (.local "i") numberIncExpr),
        .loop numberCond numberBody numberK⟩ := by
    simp [stepFun, finish, hovE, numberEnv_update_over]
  have s3 : stepFun ⟨numberEnv b o n i' value (numberOverNext value (c.toNat - 48) over), m,
        .seq (.assign (.local "value") numberValueExpr) (.assign (.local "i") numberIncExpr),
        .loop numberCond numberBody numberK⟩ =
      .step ⟨numberEnv b o n i' value (numberOverNext value (c.toNat - 48) over), m,
        .assign (.local "value") numberValueExpr,
        .seq (.assign (.local "i") numberIncExpr) (.loop numberCond numberBody numberK)⟩ := by
    simp [stepFun]
  have s4 : stepFun ⟨numberEnv b o n i' value (numberOverNext value (c.toNat - 48) over), m,
        .assign (.local "value") numberValueExpr,
        .seq (.assign (.local "i") numberIncExpr) (.loop numberCond numberBody numberK)⟩ =
      .step ⟨numberEnv b o n i' (numberValueNext value (c.toNat - 48))
          (numberOverNext value (c.toNat - 48) over), m,
        .assign (.local "i") numberIncExpr, .loop numberCond numberBody numberK⟩ := by
    simp [stepFun, finish, hvalE, numberEnv_update_value]
  have hstep1 : Step (⟨numberEnv b o n i' value over, m, numberBody,
        .loop numberCond numberBody numberK⟩ : State)
      (.step ⟨numberEnv b o n i' value over, m, .assign (.local "over") numberOverExpr,
        .seq (.seq (.assign (.local "value") numberValueExpr) (.assign (.local "i") numberIncExpr))
          (.loop numberCond numberBody numberK)⟩) := by
    simpa [s1] using Step_stepFun
      (⟨numberEnv b o n i' value over, m, numberBody, .loop numberCond numberBody numberK⟩ : State)
  have hstep2 : Step (⟨numberEnv b o n i' value over, m, .assign (.local "over") numberOverExpr,
        .seq (.seq (.assign (.local "value") numberValueExpr) (.assign (.local "i") numberIncExpr))
          (.loop numberCond numberBody numberK)⟩ : State)
      (.step ⟨numberEnv b o n i' value (numberOverNext value (c.toNat - 48) over), m,
        .seq (.assign (.local "value") numberValueExpr) (.assign (.local "i") numberIncExpr),
        .loop numberCond numberBody numberK⟩) := by
    simpa [s2] using Step_stepFun
      (⟨numberEnv b o n i' value over, m, .assign (.local "over") numberOverExpr,
        .seq (.seq (.assign (.local "value") numberValueExpr) (.assign (.local "i") numberIncExpr))
          (.loop numberCond numberBody numberK)⟩ : State)
  have hstep3 : Step (⟨numberEnv b o n i' value (numberOverNext value (c.toNat - 48) over), m,
        .seq (.assign (.local "value") numberValueExpr) (.assign (.local "i") numberIncExpr),
        .loop numberCond numberBody numberK⟩ : State)
      (.step ⟨numberEnv b o n i' value (numberOverNext value (c.toNat - 48) over), m,
        .assign (.local "value") numberValueExpr,
        .seq (.assign (.local "i") numberIncExpr) (.loop numberCond numberBody numberK)⟩) := by
    simpa [s3] using Step_stepFun
      (⟨numberEnv b o n i' value (numberOverNext value (c.toNat - 48) over), m,
        .seq (.assign (.local "value") numberValueExpr) (.assign (.local "i") numberIncExpr),
        .loop numberCond numberBody numberK⟩ : State)
  have hstep4 : Step (⟨numberEnv b o n i' value (numberOverNext value (c.toNat - 48) over), m,
        .assign (.local "value") numberValueExpr,
        .seq (.assign (.local "i") numberIncExpr) (.loop numberCond numberBody numberK)⟩ : State)
      (.step ⟨numberEnv b o n i' (numberValueNext value (c.toNat - 48))
          (numberOverNext value (c.toNat - 48) over), m,
        .assign (.local "i") numberIncExpr, .loop numberCond numberBody numberK⟩) := by
    simpa [s4] using Step_stepFun
      (⟨numberEnv b o n i' value (numberOverNext value (c.toNat - 48) over), m,
        .assign (.local "value") numberValueExpr,
        .seq (.assign (.local "i") numberIncExpr) (.loop numberCond numberBody numberK)⟩ : State)
  exact Steps.step hstep1 (Steps.step hstep2 (Steps.step hstep3 (Steps.step hstep4 (Steps.refl _))))

/-- The five initializing steps: the two zero assignments, the enclosing `seq`
transitions, and entry to the loop. -/
theorem number_init_steps (b o n i0 : Nat) (m : Mem) :
    Steps (initState numberFunc [.ptr b o, .int (n : Int), .int (i0 : Int)] m)
      ⟨numberEnv b o n i0 0 0, m, .while numberCond numberBody, numberK⟩ := by
  have s1 : stepFun (initState numberFunc [.ptr b o, .int (n : Int), .int (i0 : Int)] m) =
      .step ⟨bindArgs numberFunc.params [.ptr b o, .int (n : Int), .int (i0 : Int)], m,
        .assign (.local "value") (.const (.int 0) .u64),
        .seq (.seq (.assign (.local "over") (.const (.int 0) .u64))
          (.seq (.while numberCond numberBody) (.ret (some numberRetExpr)))) .stop⟩ := by
    simp [stepFun, initState, numberFunc]
  have s2 : stepFun ⟨bindArgs numberFunc.params [.ptr b o, .int (n : Int), .int (i0 : Int)], m,
        .assign (.local "value") (.const (.int 0) .u64),
        .seq (.seq (.assign (.local "over") (.const (.int 0) .u64))
          (.seq (.while numberCond numberBody) (.ret (some numberRetExpr)))) .stop⟩ =
      .step ⟨(bindArgs numberFunc.params [.ptr b o, .int (n : Int), .int (i0 : Int)]).update
          "value" (.int 0),
        m, .seq (.assign (.local "over") (.const (.int 0) .u64))
          (.seq (.while numberCond numberBody) (.ret (some numberRetExpr))), .stop⟩ := by
    simp [stepFun, finish, evalExpr]
  have s3 : stepFun ⟨(bindArgs numberFunc.params [.ptr b o, .int (n : Int), .int (i0 : Int)]).update
          "value" (.int 0),
        m, .seq (.assign (.local "over") (.const (.int 0) .u64))
          (.seq (.while numberCond numberBody) (.ret (some numberRetExpr))), .stop⟩ =
      .step ⟨(bindArgs numberFunc.params [.ptr b o, .int (n : Int), .int (i0 : Int)]).update
          "value" (.int 0),
        m, .assign (.local "over") (.const (.int 0) .u64),
        .seq (.seq (.while numberCond numberBody) (.ret (some numberRetExpr))) .stop⟩ := by
    simp [stepFun]
  have s4 : stepFun ⟨(bindArgs numberFunc.params [.ptr b o, .int (n : Int), .int (i0 : Int)]).update
          "value" (.int 0),
        m, .assign (.local "over") (.const (.int 0) .u64),
        .seq (.seq (.while numberCond numberBody) (.ret (some numberRetExpr))) .stop⟩ =
      .step ⟨((bindArgs numberFunc.params [.ptr b o, .int (n : Int), .int (i0 : Int)]).update
          "value" (.int 0)).update "over" (.int 0),
        m, .seq (.while numberCond numberBody) (.ret (some numberRetExpr)), .stop⟩ := by
    simp [stepFun, finish, evalExpr]
  have s5 : stepFun ⟨((bindArgs numberFunc.params [.ptr b o, .int (n : Int), .int (i0 : Int)]).update
          "value" (.int 0)).update "over" (.int 0),
        m, .seq (.while numberCond numberBody) (.ret (some numberRetExpr)), .stop⟩ =
      .step ⟨numberEnv b o n i0 0 0, m, .while numberCond numberBody, numberK⟩ := by
    simp [stepFun, numberK, numberEnv]
  have h1 : Step (initState numberFunc [.ptr b o, .int (n : Int), .int (i0 : Int)] m)
      (.step ⟨bindArgs numberFunc.params [.ptr b o, .int (n : Int), .int (i0 : Int)], m,
        .assign (.local "value") (.const (.int 0) .u64),
        .seq (.seq (.assign (.local "over") (.const (.int 0) .u64))
          (.seq (.while numberCond numberBody) (.ret (some numberRetExpr)))) .stop⟩) := by
    simpa [s1] using Step_stepFun (initState numberFunc [.ptr b o, .int (n : Int), .int (i0 : Int)] m)
  have h2 : Step ⟨bindArgs numberFunc.params [.ptr b o, .int (n : Int), .int (i0 : Int)], m,
        .assign (.local "value") (.const (.int 0) .u64),
        .seq (.seq (.assign (.local "over") (.const (.int 0) .u64))
          (.seq (.while numberCond numberBody) (.ret (some numberRetExpr)))) .stop⟩
      (.step ⟨(bindArgs numberFunc.params [.ptr b o, .int (n : Int), .int (i0 : Int)]).update
          "value" (.int 0),
        m, .seq (.assign (.local "over") (.const (.int 0) .u64))
          (.seq (.while numberCond numberBody) (.ret (some numberRetExpr))), .stop⟩) := by
    simpa [s2] using Step_stepFun ⟨bindArgs numberFunc.params
        [.ptr b o, .int (n : Int), .int (i0 : Int)], m,
        .assign (.local "value") (.const (.int 0) .u64),
        .seq (.seq (.assign (.local "over") (.const (.int 0) .u64))
          (.seq (.while numberCond numberBody) (.ret (some numberRetExpr)))) .stop⟩
  have h3 : Step ⟨(bindArgs numberFunc.params [.ptr b o, .int (n : Int), .int (i0 : Int)]).update
          "value" (.int 0),
        m, .seq (.assign (.local "over") (.const (.int 0) .u64))
          (.seq (.while numberCond numberBody) (.ret (some numberRetExpr))), .stop⟩
      (.step ⟨(bindArgs numberFunc.params [.ptr b o, .int (n : Int), .int (i0 : Int)]).update
          "value" (.int 0),
        m, .assign (.local "over") (.const (.int 0) .u64),
        .seq (.seq (.while numberCond numberBody) (.ret (some numberRetExpr))) .stop⟩) := by
    simpa [s3] using Step_stepFun ⟨(bindArgs numberFunc.params
        [.ptr b o, .int (n : Int), .int (i0 : Int)]).update "value" (.int 0),
        m, .seq (.assign (.local "over") (.const (.int 0) .u64))
          (.seq (.while numberCond numberBody) (.ret (some numberRetExpr))), .stop⟩
  have h4 : Step ⟨(bindArgs numberFunc.params [.ptr b o, .int (n : Int), .int (i0 : Int)]).update
          "value" (.int 0),
        m, .assign (.local "over") (.const (.int 0) .u64),
        .seq (.seq (.while numberCond numberBody) (.ret (some numberRetExpr))) .stop⟩
      (.step ⟨((bindArgs numberFunc.params [.ptr b o, .int (n : Int), .int (i0 : Int)]).update
          "value" (.int 0)).update "over" (.int 0),
        m, .seq (.while numberCond numberBody) (.ret (some numberRetExpr)), .stop⟩) := by
    simpa [s4] using Step_stepFun ⟨(bindArgs numberFunc.params
        [.ptr b o, .int (n : Int), .int (i0 : Int)]).update "value" (.int 0),
        m, .assign (.local "over") (.const (.int 0) .u64),
        .seq (.seq (.while numberCond numberBody) (.ret (some numberRetExpr))) .stop⟩
  have h5 : Step ⟨((bindArgs numberFunc.params [.ptr b o, .int (n : Int), .int (i0 : Int)]).update
          "value" (.int 0)).update "over" (.int 0),
        m, .seq (.while numberCond numberBody) (.ret (some numberRetExpr)), .stop⟩
      (.step ⟨numberEnv b o n i0 0 0, m, .while numberCond numberBody, numberK⟩) := by
    simpa [s5] using Step_stepFun ⟨((bindArgs numberFunc.params
        [.ptr b o, .int (n : Int), .int (i0 : Int)]).update "value" (.int 0)).update "over" (.int 0),
        m, .seq (.while numberCond numberBody) (.ret (some numberRetExpr)), .stop⟩
  exact Steps.step h1 (Steps.step h2 (Steps.step h3 (Steps.step h4 (Steps.step h5 (Steps.refl _)))))

theorem numberEnv_update_i_inc (b o n i value over : Nat) :
    (numberEnv b o n i value over).update "i" (.int ((i : Int) + 1)) =
      numberEnv b o n (i + 1) value over := by
  have h : ((i : Int) + 1) = ((i + 1 : Nat) : Int) := by
    push_cast
    rfl
  rw [h]
  exact numberEnv_update_i b o n i value over (i + 1)

theorem number_ret_cast (i o : Nat) (ho : o ≤ 1) :
    ((i : Int) * (1 - (o : Int))) = ((i * (1 - o) : Nat) : Int) := by
  have ho' : o = 0 ∨ o = 1 := by omega
  rcases ho' with rfl | rfl <;> simp

/-- One pass: either it reaches the next loop head with a smaller variant, or it
finishes with the scan result. -/
theorem numberInv_step (b o n i0 : Nat) (m : Mem) (hn : n < 2 ^ 64)
    (hbuf : ∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c)) :
    ∀ (env : Env) (mem : Mem), numberInv b o n i0 m env mem →
      evalCond env mem numberCond = .ok true →
      (∃ env' mem', numberInv b o n i0 m env' mem' ∧
          evalCond env' mem' numberCond = .ok true ∧
            numberVar n env' mem' < numberVar n env mem' ∧
              Steps ⟨env, mem, numberBody, .loop numberCond numberBody numberK⟩
                ⟨env', mem', numberBody, .loop numberCond numberBody numberK⟩)
      ∨ (∃ out, numberLoopPost b o n i0 m out ∧
          HaltsTo ⟨env, mem, numberBody, .loop numberCond numberBody numberK⟩ out) := by
  intro env mem hI hcond
  rcases hI with ⟨i', value, over, hi0i', hi'n, hmem, henv, hdigits, hvalue, hover⟩
  subst mem
  subst henv
  have hi64 : i' < 2 ^ 64 := by omega
  have hvalue64 : value < 2 ^ 64 := by
    rw [hvalue]
    exact Nat.mod_lt _ (by decide)
  have hover1 : over ≤ 1 := by
    rw [hover]
    split <;> omega
  obtain ⟨hin', hdig'⟩ := numberCond_true b o n i' value over m hn hi64 hbuf hcond
  obtain ⟨c, hc⟩ := hbuf i' hin'
  have hbo : byteOf m b o i' = c.toNat := by simp [byteOf, hc]
  have h48 : 48 ≤ c.toNat := by simpa [hbo] using hdig'.1
  have h57 : c.toNat ≤ 57 := by simpa [hbo] using hdig'.2
  have hd9 : c.toNat - 48 ≤ 9 := by omega
  have hdigits1 : ∀ k, i0 ≤ k → k < i' + 1 → isDigitNat (byteOf m b o k) := by
    intro k hk hklt
    by_cases hki : k = i'
    · subst hki
      exact hdig'
    · exact hdigits k hk (by omega)
  have hDstep : decVal (byteOf m b o) i0 (i' + 1 - i0)
      = decVal (byteOf m b o) i0 (i' - i0) * 10 + (byteOf m b o i' - 48) :=
    number_decVal_step (byteOf m b o) i0 i' hi0i'
  have hovN : numberOverNext value (c.toNat - 48) over =
      (if decVal (byteOf m b o) i0 (i' + 1 - i0) < 2 ^ 64 then 0 else 1) := by
    simp only [numberOverNext]
    rw [hDstep, hbo]
    exact number_over_step (decVal (byteOf m b o) i0 (i' - i0)) (c.toNat - 48) value over
      hd9 hvalue hover
  have hvalN : numberValueNext value (c.toNat - 48) =
      decVal (byteOf m b o) i0 (i' + 1 - i0) % 2 ^ 64 := by
    simp only [numberValueNext]
    rw [hDstep, hbo]
    exact number_mod_step (decVal (byteOf m b o) i0 (i' - i0)) (c.toNat - 48) value hvalue
  have hlt1 : i' + 1 < 2 ^ 64 := by omega
  have hincE : evalExpr (numberEnv b o n i' (numberValueNext value (c.toNat - 48))
        (numberOverNext value (c.toNat - 48) over)) m numberIncExpr = .ok (.int (i' + 1)) :=
    eval_inc b o n i' _ _ m hlt1
  have hprefix := numberBody_steps_prefix b o n i' value over m c hi64 hc h48 hvalue64 hover1
  by_cases hnext : i' + 1 < n ∧ isDigitNat (byteOf m b o (i' + 1))
  · have hcond3 : evalCond (numberEnv b o n (i' + 1)
        (numberValueNext value (c.toNat - 48))
        (numberOverNext value (c.toNat - 48) over)) m numberCond = .ok true := by
      rw [eval_cond_ok b o n (i' + 1) _ _ m hn hlt1 hbuf]
      rw [decide_eq_true hnext]
    have hstep6 : Step (⟨numberEnv b o n i' (numberValueNext value (c.toNat - 48))
          (numberOverNext value (c.toNat - 48) over), m,
          .assign (.local "i") numberIncExpr, .loop numberCond numberBody numberK⟩ : State)
        (.step ⟨numberEnv b o n (i' + 1) (numberValueNext value (c.toNat - 48))
            (numberOverNext value (c.toNat - 48) over), m, numberBody,
          .loop numberCond numberBody numberK⟩) := by
      have hc' : evalCond ((numberEnv b o n i' (numberValueNext value (c.toNat - 48))
            (numberOverNext value (c.toNat - 48) over)).update "i"
            (.int ((i' : Int) + 1))) m numberCond = .ok true := by
        rw [numberEnv_update_i_inc]
        exact hcond3
      have h := Step.assignLocal (x := "i") (e := numberIncExpr) (v := .int (i' + 1)) hincE
        (Resume.loopTrue (env := (numberEnv b o n i' (numberValueNext value (c.toNat - 48))
              (numberOverNext value (c.toNat - 48) over)).update "i" (.int ((i' : Int) + 1)))
          (m := m) (c := numberCond) (body := numberBody) (k := numberK) hc')
      rw [numberEnv_update_i_inc] at h
      exact h
    have hsteps : Steps ⟨numberEnv b o n i' value over, m, numberBody,
          .loop numberCond numberBody numberK⟩
        ⟨numberEnv b o n (i' + 1) (numberValueNext value (c.toNat - 48))
          (numberOverNext value (c.toNat - 48) over), m, numberBody,
          .loop numberCond numberBody numberK⟩ :=
      Steps_trans hprefix (Steps.step hstep6 (Steps.refl _))
    have hI' : numberInv b o n i0 m
        (numberEnv b o n (i' + 1) (numberValueNext value (c.toNat - 48))
          (numberOverNext value (c.toNat - 48) over)) m :=
      ⟨i' + 1, numberValueNext value (c.toNat - 48),
        numberOverNext value (c.toNat - 48) over,
        by omega, by omega, rfl, rfl, hdigits1, hvalN, hovN⟩
    refine Or.inl ⟨_, m, hI', hcond3, ?_, hsteps⟩
    rw [numberVar_env, numberVar_env]
    omega
  · have hi1n : i' + 1 ≤ n := by omega
    have hstop : i' + 1 = n ∨ ¬ isDigitNat (byteOf m b o (i' + 1)) := by
      by_cases heq : i' + 1 = n
      · exact Or.inl heq
      · exact Or.inr (fun hd => hnext ⟨by omega, hd⟩)
    have hcond3f : evalCond (numberEnv b o n (i' + 1)
        (numberValueNext value (c.toNat - 48))
        (numberOverNext value (c.toNat - 48) over)) m numberCond = .ok false := by
      rw [eval_cond_ok b o n (i' + 1) _ _ m hn hlt1 hbuf]
      rw [decide_eq_false_iff_not.mpr hnext]
    have hscan : scanStop (byteOf m b o) n i0 = i' + 1 :=
      scanStop_eq (byteOf m b o) hstop hdigits1 (by omega) hi1n
    have hover3le : numberOverNext value (c.toNat - 48) over ≤ 1 := by
      rw [hovN]
      split <;> omega
    have hretE : evalExpr (numberEnv b o n (i' + 1)
          (numberValueNext value (c.toNat - 48))
          (numberOverNext value (c.toNat - 48) over)) m numberRetExpr =
        .ok (.int ((i' + 1) * (1 - numberOverNext value (c.toNat - 48) over))) :=
      eval_ret b o n (i' + 1) _ _ m hlt1 hover3le
    have hnum : ((i' + 1) * (1 - numberOverNext value (c.toNat - 48) over) : Nat)
        = numberResult (byteOf m b o) n i0 := by
      simp only [numberResult]
      rw [hscan]
      by_cases hD : decVal (byteOf m b o) i0 (i' + 1 - i0) < 2 ^ 64
      · have h0 : numberOverNext value (c.toNat - 48) over = 0 := by
          rw [hovN]; simp [hD]
        simp [hD, h0]
      · have h1 : numberOverNext value (c.toNat - 48) over = 1 := by
          rw [hovN]; simp [hD]
        simp [hD, h1]
    have hstep6 : Step (⟨numberEnv b o n i' (numberValueNext value (c.toNat - 48))
          (numberOverNext value (c.toNat - 48) over), m,
          .assign (.local "i") numberIncExpr, .loop numberCond numberBody numberK⟩ : State)
        (.step ⟨numberEnv b o n (i' + 1) (numberValueNext value (c.toNat - 48))
            (numberOverNext value (c.toNat - 48) over), m,
          .ret (some numberRetExpr), .stop⟩) := by
      have hc' : evalCond ((numberEnv b o n i' (numberValueNext value (c.toNat - 48))
            (numberOverNext value (c.toNat - 48) over)).update "i"
            (.int ((i' : Int) + 1))) m numberCond = .ok false := by
        rw [numberEnv_update_i_inc]
        exact hcond3f
      have h := Step.assignLocal (x := "i") (e := numberIncExpr) (v := .int (i' + 1)) hincE
        (Resume.loopFalse (env := (numberEnv b o n i' (numberValueNext value (c.toNat - 48))
              (numberOverNext value (c.toNat - 48) over)).update "i" (.int ((i' : Int) + 1)))
          (m := m) (c := numberCond) (body := numberBody) (k := numberK) hc'
          (Resume.seq (env := (numberEnv b o n i' (numberValueNext value (c.toNat - 48))
              (numberOverNext value (c.toNat - 48) over)).update "i" (.int ((i' : Int) + 1)))
            (m := m) (b := .ret (some numberRetExpr)) (k := .stop)))
      rw [numberEnv_update_i_inc] at h
      exact h
    have hstepsT : Steps ⟨numberEnv b o n i' value over, m, numberBody,
          .loop numberCond numberBody numberK⟩
        ⟨numberEnv b o n (i' + 1) (numberValueNext value (c.toNat - 48))
          (numberOverNext value (c.toNat - 48) over), m,
          .ret (some numberRetExpr), .stop⟩ :=
      Steps_trans hprefix (Steps.step hstep6 (Steps.refl _))
    have hhalts : HaltsTo ⟨numberEnv b o n i' value over, m, numberBody,
          .loop numberCond numberBody numberK⟩
        (.ret (.int ((i' + 1) * (1 - numberOverNext value (c.toNat - 48) over))) m) :=
      Steps.sound hstepsT (HaltsTo.ret (Step.retSome hretE))
    refine Or.inr ⟨_, ⟨_, m, rfl, rfl, ?_⟩, hhalts⟩
    have hnumI : (↑i' + 1) * (1 - (numberOverNext value (c.toNat - 48) over : Int))
        = (numberResult (byteOf m b o) n i0 : Int) := by
      have hcast : ((i' + 1 : Nat) : Int) = (↑i' + 1) := by push_cast; rfl
      rw [← hcast]
      have hret := number_ret_cast (i' + 1) (numberOverNext value (c.toNat - 48) over) hover3le
      rw [hret, hnum]
    rw [hnumI]

/-- The loop's zero-iteration exit: the return value is the scan result. -/
theorem numberInv_exit (b o n i0 : Nat) (m : Mem) (hn : n < 2 ^ 64)
    (hbuf : ∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c)) :
    ∀ (env : Env) (mem : Mem), numberInv b o n i0 m env mem →
      evalCond env mem numberCond = .ok false →
      ∃ out, numberLoopPost b o n i0 m out ∧ HaltFrom (finish env mem numberK) out := by
  intro env mem hI hcond
  rcases hI with ⟨i', value, over, hi0i', hi'n, hmem, henv, hdigits, hvalue, hover⟩
  subst mem
  subst henv
  have hi64 : i' < 2 ^ 64 := by omega
  have hover1 : over ≤ 1 := by
    rw [hover]
    split <;> omega
  have hstop : i' = n ∨ ¬ isDigitNat (byteOf m b o i') :=
    numberCond_false b o n i' value over m hn hi64 hbuf hi'n hcond
  have hscan : scanStop (byteOf m b o) n i0 = i' :=
    scanStop_eq (byteOf m b o) hstop hdigits hi0i' hi'n
  have hretE := eval_ret b o n i' value over m hi64 hover1
  have hnum : ((i' * (1 - over) : Nat)) = numberResult (byteOf m b o) n i0 := by
    simp only [numberResult]
    rw [hscan]
    by_cases hD : decVal (byteOf m b o) i0 (i' - i0) < 2 ^ 64
    · have h0 : over = 0 := by rw [hover]; simp [hD]
      simp [hD, h0]
    · have h1 : over = 1 := by rw [hover]; simp [hD]
      simp [hD, h1]
  have hfin : finish (numberEnv b o n i' value over) m numberK =
      .step ⟨numberEnv b o n i' value over, m, .ret (some numberRetExpr), .stop⟩ := by
    simp [finish, numberK]
  refine ⟨.ret (.int ((i' : Int) * (1 - (over : Int)))) m, ⟨_, m, rfl, rfl, ?_⟩, ?_⟩
  · have hcast := number_ret_cast i' over hover1
    rw [hcast, hnum]
  · rw [hfin]
    exact HaltFrom.step (HaltsTo.ret (Step.retSome hretE))

/-- The condition never faults under the invariant. -/
theorem numberInv_fault (b o n i0 : Nat) (m : Mem) (hn : n < 2 ^ 64)
    (hbuf : ∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c)) :
    ∀ (env : Env) (mem : Mem) (f : Fault), numberInv b o n i0 m env mem →
      evalCond env mem numberCond = .error f → numberLoopPost b o n i0 m (.fault f) := by
  intro env mem f hI hcond
  rcases hI with ⟨i', value, over, hi0i', hi'n, hmem, henv, hdigits, hvalue, hover⟩
  subst mem
  subst henv
  have hi64 : i' < 2 ^ 64 := by omega
  exact absurd hcond (eval_cond_no_fault b o n i' value over m hn hi64 hbuf f)

/-- Total correctness of the number scanner at `numberContract`. -/
theorem number_totalCorrect : SatisfiesTotal numberFunc numberContract := by
  intro args m hpre
  rcases hpre with ⟨b, o, n, i0, hargs, hin, hn64, hbuf, hdig0⟩
  subst hargs
  obtain ⟨out, hP, hhalt⟩ := while_rule (c := numberCond) (body := numberBody) (k := numberK)
    (I := numberInv b o n i0 m) (V := numberVar n) (P := numberLoopPost b o n i0 m)
    (env₀ := numberEnv b o n i0 0 0) (m₀ := m)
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

/-- The scanner returns the run's end when its decimal value is below `2^64`,
and `0` when it is not; the run end is positive, so `0` is unambiguous. -/
theorem number_value_bound (args : List Val) (m : Mem) (h : numberPre args m) :
    ∃ (b : Block) (o : Offset) (n i e D : Nat) (v : Val) (m' : Mem),
      args = [.ptr b o, .int (n : Int), .int (i : Int)] ∧
        e = scanStop (byteOf m b o) n i ∧
          D = decVal (byteOf m b o) i (e - i) ∧
            MaximalDigitRun (byteOf m b o) n i e ∧
              HaltsTo (initState numberFunc args m) (.ret v m') ∧
                m' = m ∧ i < e ∧ e ≠ 0 ∧
                  (D < 2 ^ 64 ↔ v = .int (e : Int)) ∧
                    (2 ^ 64 ≤ D ↔ v = .int 0) := by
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
  have hie : i ≤ n := by omega
  have hstop : scanStop (byteOf m b o) n i = scanStop (byteOf m b o) n (i + 1) := by
    rw [scanStop_def]
    split
    · rfl
    · rename_i hc
      exact absurd ⟨hin, hdig⟩ hc
  have hmax1 := scanStop_maximal (byteOf m b o) (by omega : i + 1 ≤ n)
  have hie' : i + 1 ≤ scanStop (byteOf m b o) n (i + 1) := hmax1.1
  have hlt : i < scanStop (byteOf m b o) n i := by
    rw [hstop]
    omega
  have hne : scanStop (byteOf m b o) n i ≠ 0 := by omega
  have hv' : v = .int ((if decVal (byteOf m b o) i (scanStop (byteOf m b o) n i - i) < 2 ^ 64
      then scanStop (byteOf m b o) n i else 0 : Nat) : Int) := by
    rw [hv]
    simp only [numberResult]
  refine ⟨b, o, n, i, scanStop (byteOf m b o) n i,
    decVal (byteOf m b o) i (scanStop (byteOf m b o) n i - i), v, m',
    hargs, rfl, rfl, hmax, hhalts, hm', hlt, hne, ?_, ?_⟩
  · constructor
    · intro hD
      rw [hv']
      simp [hD]
    · intro hvE
      false_or_by_contra
      rename_i hD
      have h0 : v = .int (0 : Int) := by
        rw [hv']
        simp [hD]
      rw [hvE] at h0
      have he0 : ((scanStop (byteOf m b o) n i : Nat) : Int) = 0 := by
        injection h0
      have : scanStop (byteOf m b o) n i = 0 := Int.ofNat_inj.mp he0
      omega
  · constructor
    · intro hDge
      have hnot : ¬ decVal (byteOf m b o) i (scanStop (byteOf m b o) n i - i) < 2 ^ 64 := by
        omega
      rw [hv']
      simp [hnot]
    · intro hv0
      false_or_by_contra
      rename_i hnot
      have hD : decVal (byteOf m b o) i (scanStop (byteOf m b o) n i - i) < 2 ^ 64 := by
        omega
      have hE : v = .int ((scanStop (byteOf m b o) n i : Nat) : Int) := by
        rw [hv']
        simp [hD]
      rw [hv0] at hE
      have he0 : ((scanStop (byteOf m b o) n i : Nat) : Int) = 0 := by
        injection hE with hE'
        exact hE'.symm
      have : scanStop (byteOf m b o) n i = 0 := Int.ofNat_inj.mp he0
      omega

/-- Non-triviality: the precondition is inhabited, `"123"` scans to `3`, and a
20-digit run of nines overflows to `0`. -/
example :
    numberPre [.ptr 1 0, .int 3, .int 0] (numberTestMem [49, 50, 51]) ∧
      (∃ v m', HaltsTo
        (initState numberFunc [.ptr 1 0, .int 3, .int 0]
          (numberTestMem [49, 50, 51])) (.ret v m') ∧ v = .int 3) ∧
        (∃ v m', HaltsTo
          (initState numberFunc [.ptr 1 0, .int 20, .int 0]
            (numberTestConstMem 57 20)) (.ret v m') ∧ v = .int 0) := by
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
  refine ⟨hpre123, ?_, ?_⟩
  · obtain ⟨b, o, n, i, e, D, v, m', hargs, he, hD, _hmax, hhalts, _hm', _hlt, _hne,
      hiff, _⟩ := number_value_bound _ _ hpre123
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
    have hD3 : D = 123 := by rw [hD, he3]; decide
    have hDlt : D < 2 ^ 64 := by rw [hD3]; decide
    exact ⟨v, m', hhalts, by rw [hiff.mp hDlt, he3]; rfl⟩
  · obtain ⟨b, o, n, i, e, D, v, m', hargs, he, hD, _hmax, hhalts, _hm', _hlt, _hne,
      _hiff1, hiff2⟩ := number_value_bound _ _ hpre999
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
    have hD20 : D = 99999999999999999999 := by rw [hD, he20]; decide
    have hDge : 2 ^ 64 ≤ D := by rw [hD20]; decide
    exact ⟨v, m', hhalts, hiff2.mp hDge⟩

#print axioms number_totalCorrect
#print axioms number_maximal
#print axioms number_value_bound
#print axioms number_guard

end Sealean.Examples
