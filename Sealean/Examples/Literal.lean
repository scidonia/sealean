import Sealean.Semantics.Run
import Sealean.Contracts.Contract

namespace Sealean.Examples

open Sealean
open Sealean.Contracts

/-- The bytes a `uint8_t` buffer holds for `null`. -/
def literalBytesNull : List UInt8 := [110, 117, 108, 108]

/-- The bytes for `true`. -/
def literalBytesTrue : List UInt8 := [116, 114, 117, 101]

/-- The bytes for `false`. -/
def literalBytesFalse : List UInt8 := [102, 97, 108, 115, 101]

/-- `literalReads m b o bs` holds when `bs` is stored as consecutive bytes at
`(b, o)`; a missing or non-byte cell reads `false`. -/
def literalReads (m : Mem) (b : Block) (o : Offset) : List UInt8 → Bool
  | [] => true
  | c :: cs => (m.cell? b o == some (.byte c)) && literalReads m b (o + 1) cs

/-- The end index the buffer's own bytes determine: the keyword's end when the
bounded prefix at `i` spells it, otherwise the refusal sentinel `0`. -/
def literalResult (m : Mem) (b : Block) (o i n : Nat) : Nat :=
  if i + 4 ≤ n ∧ (literalReads m b (o + i) literalBytesNull = true) then i + 4
  else if i + 4 ≤ n ∧ (literalReads m b (o + i) literalBytesTrue = true) then i + 4
  else if i + 5 ≤ n ∧ (literalReads m b (o + i) literalBytesFalse = true) then i + 5
  else 0

/-- `p[i + k]` as a `u8` value. -/
def literalExprAt (k : Nat) : Expr :=
  .deref (.addrOf (.index (.var "p" (.ptr .u8))
    (.arith .add (.var "i" .u64) (.const (.int (k : Int)) .u64) .u64) .u8)) .u8

/-- The test `p[i + k] == c`. -/
def literalByteIs (k c : Nat) : Expr :=
  .cmp .eq (literalExprAt k) (.const (.int (c : Int)) .u8)

/-- The test `i + k <= n`. -/
def literalWithin (k : Nat) : Expr :=
  .cmp .le (.arith .add (.var "i" .u64) (.const (.int (k : Int)) .u64) .u64)
    (.var "n" .u64)

/-- The test `i < n`. -/
def literalInRange : Expr := .cmp .lt (.var "i" .u64) (.var "n" .u64)

/-- `i < n && p[i] == 'n' && i + 4 <= n && p[i+1] == 'u' && p[i+2] == 'l' && p[i+3] == 'l'`. -/
def literalNullCond : Expr :=
  .andThen literalInRange
    (.andThen (literalByteIs 0 110)
      (.andThen (literalWithin 4)
        (.andThen (literalByteIs 1 117)
          (.andThen (literalByteIs 2 108) (literalByteIs 3 108)))))

/-- `i < n && p[i] == 't' && i + 4 <= n && p[i+1] == 'r' && p[i+2] == 'u' && p[i+3] == 'e'`. -/
def literalTrueCond : Expr :=
  .andThen literalInRange
    (.andThen (literalByteIs 0 116)
      (.andThen (literalWithin 4)
        (.andThen (literalByteIs 1 114)
          (.andThen (literalByteIs 2 117) (literalByteIs 3 101)))))

/-- `i < n && p[i] == 'f' && i + 5 <= n && p[i+1] == 'a' && p[i+2] == 'l' && p[i+3] == 's' && p[i+4] == 'e'`. -/
def literalFalseCond : Expr :=
  .andThen literalInRange
    (.andThen (literalByteIs 0 102)
      (.andThen (literalWithin 5)
        (.andThen (literalByteIs 1 97)
          (.andThen (literalByteIs 2 108)
            (.andThen (literalByteIs 3 115) (literalByteIs 4 101))))))

/-- `size_t literal(const uint8_t *p, size_t i, size_t n)`. -/
def literalFunc : Func where
  name := "literal"
  params :=
    [{ name := "p", ty := .ptr .u8 },
     { name := "i", ty := .u64 },
     { name := "n", ty := .u64 }]
  ret := .u64
  body :=
    .seq (.assign (.local "r") (.const (.int 0) .u64))
      (.seq (.ite literalNullCond
              (.assign (.local "r")
                (.arith .add (.var "i" .u64) (.const (.int 4) .u64) .u64)) .skip)
        (.seq (.ite literalTrueCond
                (.assign (.local "r")
                  (.arith .add (.var "i" .u64) (.const (.int 4) .u64) .u64)) .skip)
          (.seq (.ite literalFalseCond
                  (.assign (.local "r")
                    (.arith .add (.var "i" .u64) (.const (.int 5) .u64) .u64)) .skip)
            (.ret (some (.var "r" .u64))))))

/-- The call's precondition: `p` is the base of a live, in-bounds buffer of `n`
bytes, each stored as a byte; the cursor lies in the buffer and the keyword
bounds do not wrap the `u64` counter. -/
def literalPre (args : List Val) (m : Mem) : Prop :=
  ∃ (b : Block) (o : Offset) (i n : Nat),
    args = [.ptr b o, .int (i : Int), .int (n : Int)] ∧
    i ≤ n ∧
    n < 2 ^ 64 ∧
    i + 5 < 2 ^ 64 ∧
    m.inBounds b o n = true ∧
    (∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c))

/-- The call's postcondition: the returned value is the end index the buffer's
bytes determine, and the heap is unchanged. -/
def literalPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ (b : Block) (o : Offset) (i n : Nat),
    args = [.ptr b o, .int (i : Int), .int (n : Int)] ∧
    i ≤ n ∧
    n < 2 ^ 64 ∧
    v = .int (literalResult m b o i n : Int) ∧
    m' = m

/-- The scanner's contract. -/
def literalContract : Contract where
  pre := literalPre
  post := literalPost

private theorem literal_add_u64 (i k : Nat) (h : i + k < 2 ^ 64) :
    Val.arith .u64 .add (.int (i : Int)) (.int (k : Int)) =
      .ok (.int ((i + k : Nat) : Int)) := by
  simp [Val.arith, Val.ofSigned, Ty.isSigned, Ty.bitWidth, Ty.interpret, Val.normalize]
  omega

private theorem literal_interpret_u64 (x : Int) (h0 : 0 ≤ x) (h : x < 2 ^ 64) :
    Ty.interpret .u64 x = x := by
  show Val.normalize 64 x = x
  unfold Val.normalize
  rw [Int.emod_eq_of_lt h0 h]

private theorem literal_ptrAdd {m : Mem} {b o k : Nat} {blk : Alloc}
    (hblk : m.blocks b = some blk) (hk : o + k ≤ blk.size) :
    m.ptrAdd (.ptr b o) (k : Int) = .ok (.ptr b (o + k)) := by
  simp only [Mem.ptrAdd, hblk]
  have hge : ¬ ((o : Int) + (k : Int)) < 0 := by omega
  rw [if_neg hge]
  have hle : (((o : Int) + (k : Int)).toNat) ≤ blk.size := by omega
  rw [if_pos hle]
  have : (((o : Int) + (k : Int)).toNat) = o + k := by omega
  rw [this]

private theorem literal_u8_interpret (c : UInt8) :
    Chunk.interpret .u8 (c.toNat : Int) = (c.toNat : Int) := by
  show (c.toNat : Int) % (2 ^ 8 : Int) = (c.toNat : Int)
  rw [Int.emod_eq_of_lt]
  · exact Int.natCast_nonneg c.toNat
  · exact_mod_cast UInt8.toNat_lt c

private theorem literal_load_byte {m : Mem} {b o : Nat} {c : UInt8}
    (h : m.cell? b o = some (.byte c)) :
    m.load .u8 b o = .ok (.int (c.toNat : Int)) := by
  unfold Mem.cell? at h
  split at h
  · simp at h
  · rename_i blk hb
    split at h
    · rename_i hlt
      injection h with hv
      have h1 : ¬ o + 1 > blk.size := Nat.not_lt.mpr (Nat.succ_le_of_lt hlt)
      have h2 : ¬ o % 1 ≠ 0 := by rw [Nat.mod_one]; simp
      simp [Mem.load, hb, h1, h2, hv, Chunk.size, Chunk.align,
        Chunk.decode, Chunk.decodeBytes, literal_u8_interpret]
    · simp at h

/- Byte equality through the specification's Bool. -/

private theorem literal_option_some_beq (a b : MemVal) :
    (some a == some b) = (a == b) := rfl

private theorem literal_memval_byte_beq (a b : UInt8) :
    (MemVal.byte a == MemVal.byte b) = (a == b) := rfl

private theorem literal_byte_beq_iff (c : UInt8) (d : Nat) (hd : d < 256) :
    ((c == UInt8.ofNat d) = true) ↔ c.toNat = d := by
  rw [beq_iff_eq]
  constructor
  · intro h; rw [h]; simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hd]
  · intro h
    exact UInt8.toNat_inj.mp (by simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hd] using h)

private theorem literal_eval_at (E : Env) (m : Mem) (b o i k : Nat) {blk : Alloc} {c : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hcell : m.cell? b (o + i + k) = some (.byte c))
    (hblk : m.blocks b = some blk)
    (hsize : o + i + k < blk.size)
    (hadd : i + k < 2 ^ 64) :
    evalExpr E m (literalExprAt k) = .ok (.int (c.toNat : Int)) := by
  have hiki0 : 0 ≤ ((i + k : Nat) : Int) := Int.natCast_nonneg _
  have hiki64 : ((i + k : Nat) : Int) < 2 ^ 64 := by exact_mod_cast hadd
  have hcell' : m.cell? b (o + (i + k)) = some (.byte c) := by
    rw [show o + (i + k) = o + i + k by omega]; exact hcell
  simp only [literalExprAt, evalExpr, evalAddr, Expr.ty, Ty.sizeOf_u8, Int.natCast_one, Int.mul_one, Chunk.ofTy?, hp, hei,
    literal_add_u64 (i := i) (k := k) hadd,
    literal_interpret_u64 ((i + k : Nat) : Int) hiki0 hiki64,
    literal_ptrAdd (m := m) (b := b) (o := o) (k := i + k) hblk (by omega),
    literal_load_byte hcell']

private theorem literal_evalExpr_byte (E : Env) (m : Mem) (b o i k d : Nat) {blk : Alloc}
    {c : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hcell : m.cell? b (o + i + k) = some (.byte c))
    (hblk : m.blocks b = some blk)
    (hsize : o + i + k < blk.size)
    (hadd : i + k < 2 ^ 64) (hd : d < 256) :
    evalExpr E m (literalByteIs k d) =
      .ok (.int (if (c == UInt8.ofNat d) then 1 else 0)) := by
  simp only [literalByteIs, evalExpr, Val.compare, Int.ofNat_inj,
    literal_eval_at E m b o i k hp hei hcell hblk hsize hadd]
  by_cases h : c.toNat = d
  · have hb : (c == UInt8.ofNat d) = true := (literal_byte_beq_iff c d hd).mpr h
    simp [h, hb]
  · have hb : (c == UInt8.ofNat d) = false := by
      cases hh : (c == UInt8.ofNat d) with
      | false => rfl
      | true => exact absurd ((literal_byte_beq_iff c d hd).mp hh) h
    simp [h, hb]

private theorem literal_evalExpr_inRange (E : Env) (m : Mem) (i n : Nat)
    (hei : E "i" = some (.int (i : Int))) (hen : E "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) :
    evalExpr E m literalInRange = .ok (.int (if decide (i < n) then 1 else 0)) := by
  simp only [literalInRange, evalExpr, Val.compare, Expr.ty, Ty.bitWidth, hei, hen,
    decide_eq_true_eq]
  simp only [literal_interpret_u64 (i : Int) (Int.natCast_nonneg _) (by exact_mod_cast hi),
      literal_interpret_u64 (n : Int) (Int.natCast_nonneg _) (by exact_mod_cast hn)]
  by_cases h : i < n
  · have h' : ((i : Int) < (n : Int)) := by exact_mod_cast h
    simp [h, h', decide_eq_true_eq]
  · have h' : ¬ ((i : Int) < (n : Int)) := by omega
    simp [h, h', decide_eq_true_eq]

private theorem literal_evalExpr_within (E : Env) (m : Mem) (i n k : Nat)
    (hei : E "i" = some (.int (i : Int))) (hen : E "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hk : i + k < 2 ^ 64) :
    evalExpr E m (literalWithin k) = .ok (.int (if decide (i + k ≤ n) then 1 else 0)) := by
  have hof : ((i : Int) + (k : Int)) = ((i + k : Nat) : Int) := by omega
  simp only [literalWithin, evalExpr, Val.compare, Expr.ty, hei, hen,
    literal_add_u64 (i := i) (k := k) hk, decide_eq_true_eq, hof]
  simp only [literal_interpret_u64 ((i + k : Nat) : Int) (Int.natCast_nonneg _) (by exact_mod_cast hk),
      literal_interpret_u64 (n : Int) (Int.natCast_nonneg _) (by exact_mod_cast hn)]
  by_cases h : i + k ≤ n
  · have h' : ((i : Int) + (k : Int)) ≤ (n : Int) := by omega
    simp [h, h', decide_eq_true_eq]
  · have h' : ¬ (((i : Int) + (k : Int)) ≤ (n : Int)) := by omega
    simp [h, h', decide_eq_true_eq]

private theorem literal_eval_andThen_int {E : Env} {m : Mem} {a b : Expr} {p q : Bool}
    (ha : evalExpr E m a = .ok (.int (if p = true then 1 else 0)))
    (hb : evalExpr E m b = .ok (.int (if q = true then 1 else 0))) :
    evalExpr E m (.andThen a b) = .ok (.int (if (p && q) = true then 1 else 0)) := by
  simp [evalExpr, ha, hb, Val.truthy]
  cases p <;> cases q <;> simp

private theorem literal_evalCond_int {E : Env} {m : Mem} {e : Expr} {p : Bool}
    (h : evalExpr E m e = .ok (.int (if p = true then 1 else 0))) :
    evalCond E m e = .ok p := by
  simp [evalCond, h, Val.truthy]

/- Condition evaluations. -/

private theorem literal_nullCond_eval (E : Env) (m : Mem) (b o i n : Nat) {blk : Alloc}
    {c0 c1 c2 c3 : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hen : E "n" = some (.int (n : Int)))
    (hblk : m.blocks b = some blk) (hbound : o + n ≤ blk.size)
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hi5 : i + 5 < 2 ^ 64)
    (h4 : i + 4 ≤ n)
    (h0 : m.cell? b (o + i) = some (.byte c0))
    (h1 : m.cell? b (o + i + 1) = some (.byte c1))
    (h2 : m.cell? b (o + i + 2) = some (.byte c2))
    (h3 : m.cell? b (o + i + 3) = some (.byte c3)) :
    evalCond E m literalNullCond = .ok
      (decide (i < n) && ((c0 == (110 : UInt8)) && (decide (i + 4 ≤ n) &&
        ((c1 == (117 : UInt8)) && ((c2 == (108 : UInt8)) && (c3 == (108 : UInt8))))))) := by
  have eR := literal_evalExpr_inRange E m i n hei hen hi hn
  have e0 := literal_evalExpr_byte E m b o i 0 110 hp hei
    (by simpa using h0) hblk (by omega) (by omega) (by omega)
  have e4 := literal_evalExpr_within E m i n 4 hei hen hi hn (by omega)
  have e1 := literal_evalExpr_byte E m b o i 1 117 hp hei h1 hblk (by omega) (by omega) (by omega)
  have e2 := literal_evalExpr_byte E m b o i 2 108 hp hei h2 hblk (by omega) (by omega) (by omega)
  have e3 := literal_evalExpr_byte E m b o i 3 108 hp hei h3 hblk (by omega) (by omega) (by omega)
  have i1 := literal_eval_andThen_int e2 e3
  have i2 := literal_eval_andThen_int e1 i1
  have i3 := literal_eval_andThen_int e4 i2
  have i4 := literal_eval_andThen_int e0 i3
  have i5 := literal_eval_andThen_int eR i4
  simpa [literalNullCond] using literal_evalCond_int i5

private theorem literal_trueCond_eval (E : Env) (m : Mem) (b o i n : Nat) {blk : Alloc}
    {c0 c1 c2 c3 : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hen : E "n" = some (.int (n : Int)))
    (hblk : m.blocks b = some blk) (hbound : o + n ≤ blk.size)
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hi5 : i + 5 < 2 ^ 64)
    (h4 : i + 4 ≤ n)
    (h0 : m.cell? b (o + i) = some (.byte c0))
    (h1 : m.cell? b (o + i + 1) = some (.byte c1))
    (h2 : m.cell? b (o + i + 2) = some (.byte c2))
    (h3 : m.cell? b (o + i + 3) = some (.byte c3)) :
    evalCond E m literalTrueCond = .ok
      (decide (i < n) && ((c0 == (116 : UInt8)) && (decide (i + 4 ≤ n) &&
        ((c1 == (114 : UInt8)) && ((c2 == (117 : UInt8)) && (c3 == (101 : UInt8))))))) := by
  have eR := literal_evalExpr_inRange E m i n hei hen hi hn
  have e0 := literal_evalExpr_byte E m b o i 0 116 hp hei
    (by simpa using h0) hblk (by omega) (by omega) (by omega)
  have e4 := literal_evalExpr_within E m i n 4 hei hen hi hn (by omega)
  have e1 := literal_evalExpr_byte E m b o i 1 114 hp hei h1 hblk (by omega) (by omega) (by omega)
  have e2 := literal_evalExpr_byte E m b o i 2 117 hp hei h2 hblk (by omega) (by omega) (by omega)
  have e3 := literal_evalExpr_byte E m b o i 3 101 hp hei h3 hblk (by omega) (by omega) (by omega)
  have i1 := literal_eval_andThen_int e2 e3
  have i2 := literal_eval_andThen_int e1 i1
  have i3 := literal_eval_andThen_int e4 i2
  have i4 := literal_eval_andThen_int e0 i3
  have i5 := literal_eval_andThen_int eR i4
  simpa [literalTrueCond] using literal_evalCond_int i5

private theorem literal_falseCond_eval (E : Env) (m : Mem) (b o i n : Nat) {blk : Alloc}
    {c0 c1 c2 c3 c4 : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hen : E "n" = some (.int (n : Int)))
    (hblk : m.blocks b = some blk) (hbound : o + n ≤ blk.size)
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hi5 : i + 5 < 2 ^ 64)
    (h5 : i + 5 ≤ n)
    (h0 : m.cell? b (o + i) = some (.byte c0))
    (h1 : m.cell? b (o + i + 1) = some (.byte c1))
    (h2 : m.cell? b (o + i + 2) = some (.byte c2))
    (h3 : m.cell? b (o + i + 3) = some (.byte c3))
    (h4 : m.cell? b (o + i + 4) = some (.byte c4)) :
    evalCond E m literalFalseCond = .ok
      (decide (i < n) && ((c0 == (102 : UInt8)) && (decide (i + 5 ≤ n) &&
        ((c1 == (97 : UInt8)) && ((c2 == (108 : UInt8)) && ((c3 == (115 : UInt8)) &&
          (c4 == (101 : UInt8)))))))) := by
  have eR := literal_evalExpr_inRange E m i n hei hen hi hn
  have e0 := literal_evalExpr_byte E m b o i 0 102 hp hei
    (by simpa using h0) hblk (by omega) (by omega) (by omega)
  have e5 := literal_evalExpr_within E m i n 5 hei hen hi hn (by omega)
  have e1 := literal_evalExpr_byte E m b o i 1 97 hp hei h1 hblk (by omega) (by omega) (by omega)
  have e2 := literal_evalExpr_byte E m b o i 2 108 hp hei h2 hblk (by omega) (by omega) (by omega)
  have e3 := literal_evalExpr_byte E m b o i 3 115 hp hei h3 hblk (by omega) (by omega) (by omega)
  have e4 := literal_evalExpr_byte E m b o i 4 101 hp hei h4 hblk (by omega) (by omega) (by omega)
  have i1 := literal_eval_andThen_int e3 e4
  have i2 := literal_eval_andThen_int e2 i1
  have i3 := literal_eval_andThen_int e1 i2
  have i4 := literal_eval_andThen_int e5 i3
  have i5 := literal_eval_andThen_int e0 i4
  have i6 := literal_eval_andThen_int eR i5
  simpa [literalFalseCond] using literal_evalCond_int i6




private def literalEnv (b : Block) (o : Offset) (i n : Nat) : Env :=
  bindArgs literalFunc.params [.ptr b o, .int (i : Int), .int (n : Int)]

private theorem literalEnv_p (b o i n : Nat) :
    literalEnv b o i n "p" = some (.ptr b o) := by
  simp [literalEnv, literalFunc, bindArgs]

private theorem literalEnv_i (b o i n : Nat) :
    literalEnv b o i n "i" = some (.int (i : Int)) := by
  simp [literalEnv, literalFunc, bindArgs]

private theorem literalEnv_n (b o i n : Nat) :
    literalEnv b o i n "n" = some (.int (n : Int)) := by
  simp [literalEnv, literalFunc, bindArgs]

private theorem literal_update_r_p (E : Env) (v : Val) :
    (E.update "r" v) "p" = E "p" := by
  simp [Env.update]

private theorem literal_update_r_i (E : Env) (v : Val) :
    (E.update "r" v) "i" = E "i" := by
  simp [Env.update]

private theorem literal_update_r_n (E : Env) (v : Val) :
    (E.update "r" v) "n" = E "n" := by
  simp [Env.update]

private theorem literal_update_r_self (E : Env) (v : Val) :
    (E.update "r" v) "r" = some v := by
  simp [Env.update]

private theorem literal_reads_false_of_head_ne {m : Mem} {b o : Nat} {c c' : UInt8}
    {cs : List UInt8} (hcell : m.cell? b o = some (.byte c')) (hne : c' ≠ c) :
    literalReads m b o (c :: cs) = false := by
  simp only [literalReads, hcell, literal_option_some_beq, literal_memval_byte_beq]
  have hb : (c' == c) = false := by
    simp [beq_iff_eq, hne]
  simp [hb]

private theorem literal_reads_null_eq {m : Mem} {b o : Nat} {c0 c1 c2 c3 : UInt8}
    (h0 : m.cell? b o = some (.byte c0))
    (h1 : m.cell? b (o + 1) = some (.byte c1))
    (h2 : m.cell? b (o + 2) = some (.byte c2))
    (h3 : m.cell? b (o + 3) = some (.byte c3)) :
    literalReads m b o literalBytesNull =
      ((c0 == (110 : UInt8)) && ((c1 == (117 : UInt8)) &&
        ((c2 == (108 : UInt8)) && (c3 == (108 : UInt8))))) := by
  simp only [literalBytesNull, literalReads]
  rw [show o + 1 = o + 1 by rfl, show o + 1 + 1 = o + 2 by omega,
      show o + 1 + 1 + 1 = o + 3 by omega]
  rw [h0, h1, h2, h3]
  simp [literal_option_some_beq, literal_memval_byte_beq]

private theorem literal_reads_true_eq {m : Mem} {b o : Nat} {c0 c1 c2 c3 : UInt8}
    (h0 : m.cell? b o = some (.byte c0))
    (h1 : m.cell? b (o + 1) = some (.byte c1))
    (h2 : m.cell? b (o + 2) = some (.byte c2))
    (h3 : m.cell? b (o + 3) = some (.byte c3)) :
    literalReads m b o literalBytesTrue =
      ((c0 == (116 : UInt8)) && ((c1 == (114 : UInt8)) &&
        ((c2 == (117 : UInt8)) && (c3 == (101 : UInt8))))) := by
  simp only [literalBytesTrue, literalReads]
  rw [show o + 1 = o + 1 by rfl, show o + 1 + 1 = o + 2 by omega,
      show o + 1 + 1 + 1 = o + 3 by omega]
  rw [h0, h1, h2, h3]
  simp [literal_option_some_beq, literal_memval_byte_beq]

private theorem literal_reads_false_eq {m : Mem} {b o : Nat} {c0 c1 c2 c3 c4 : UInt8}
    (h0 : m.cell? b o = some (.byte c0))
    (h1 : m.cell? b (o + 1) = some (.byte c1))
    (h2 : m.cell? b (o + 2) = some (.byte c2))
    (h3 : m.cell? b (o + 3) = some (.byte c3))
    (h4 : m.cell? b (o + 4) = some (.byte c4)) :
    literalReads m b o literalBytesFalse =
      ((c0 == (102 : UInt8)) && ((c1 == (97 : UInt8)) &&
        ((c2 == (108 : UInt8)) && ((c3 == (115 : UInt8)) && (c4 == (101 : UInt8)))))) := by
  simp only [literalBytesFalse, literalReads]
  rw [show o + 1 = o + 1 by rfl, show o + 1 + 1 = o + 2 by omega,
      show o + 1 + 1 + 1 = o + 3 by omega, show o + 1 + 1 + 1 + 1 = o + 4 by omega]
  rw [h0, h1, h2, h3, h4]
  simp [literal_option_some_beq, literal_memval_byte_beq]




private def literalRetStmt : Stmt := .ret (some (.var "r" .u64))

private def literalNullAssign : Stmt :=
  .assign (.local "r") (.arith .add (.var "i" .u64) (.const (.int ((4 : Nat) : Int)) .u64) .u64)

private def literalTrueAssign : Stmt :=
  .assign (.local "r") (.arith .add (.var "i" .u64) (.const (.int ((4 : Nat) : Int)) .u64) .u64)

private def literalFalseAssign : Stmt :=
  .assign (.local "r") (.arith .add (.var "i" .u64) (.const (.int ((5 : Nat) : Int)) .u64) .u64)

private def literalNullIf : Stmt := .ite literalNullCond literalNullAssign .skip
private def literalTrueIf : Stmt := .ite literalTrueCond literalTrueAssign .skip
private def literalFalseIf : Stmt := .ite literalFalseCond literalFalseAssign .skip

private def literalRest3 : Stmt := .seq literalFalseIf literalRetStmt
private def literalRest2 : Stmt := .seq literalTrueIf literalRest3
private def literalRest1 : Stmt := .seq literalNullIf literalRest2

private theorem literal_body_eq :
    literalFunc.body = .seq (.assign (.local "r") (.const (.int 0) .u64)) literalRest1 := rfl

private theorem literal_step_seq (E : Env) (m : Mem) (a b : Stmt) (k : Cont) :
    stepFun ⟨E, m, .seq a b, k⟩ = .step ⟨E, m, a, .seq b k⟩ := rfl

private theorem literal_step_skip (E : Env) (m : Mem) (b : Stmt) (k : Cont) :
    stepFun ⟨E, m, .skip, .seq b k⟩ = .step ⟨E, m, b, k⟩ := by
  simp [stepFun, finish]

private theorem literal_step_ite_true {E : Env} {m : Mem} {c : Expr} {t e : Stmt} {k : Cont}
    (h : evalCond E m c = .ok true) :
    stepFun ⟨E, m, .ite c t e, k⟩ = .step ⟨E, m, t, k⟩ := by
  simp [stepFun, h]

private theorem literal_step_ite_false {E : Env} {m : Mem} {c : Expr} {t e : Stmt} {k : Cont}
    (h : evalCond E m c = .ok false) :
    stepFun ⟨E, m, .ite c t e, k⟩ = .step ⟨E, m, e, k⟩ := by
  simp [stepFun, h]

private theorem literal_step_assign_local {E : Env} {m : Mem} {x : VarName} {e : Expr}
    {v : Val} {b : Stmt} {k : Cont} (h : evalExpr E m e = .ok v) :
    stepFun ⟨E, m, .assign (.local x) e, .seq b k⟩ = .step ⟨E.update x v, m, b, k⟩ := by
  simp [stepFun, h, finish]

private theorem literal_step_ret {E : Env} {m : Mem} {v : Val}
    (h : E "r" = some v) :
    stepFun ⟨E, m, .ret (some (.var "r" .u64)), .stop⟩ = .ret v m := by
  simp [stepFun, evalExpr, h]

private theorem literal_eval_i_add (E : Env) (m : Mem) (i k : Nat)
    (hei : E "i" = some (.int (i : Int))) (hk : i + k < 2 ^ 64) :
    evalExpr E m (.arith .add (.var "i" .u64) (.const (.int (k : Int)) .u64) .u64) =
      .ok (.int ((i + k : Nat) : Int)) := by
  simp [evalExpr, hei, literal_add_u64 (i := i) (k := k) hk]

private theorem literal_run_step {fuel : Nat} {s s' : State}
    (h : stepFun s = .step s') : run (fuel + 1) s = run fuel s' := by
  simp [run, h]

private theorem literal_run_ret {fuel : Nat} {s : State} {v : Val} {m : Mem}
    (h : stepFun s = .ret v m) : run (fuel + 1) s = some (.ret v m) := by
  simp [run, h]

private theorem literal_run_rest2 (E : Env) (m : Mem) (i : Nat) (c1 c2 : Bool) (rv : Val)
    (hei : E "i" = some (.int (i : Int)))
    (hi5 : i + 5 < 2 ^ 64) (hi : i < 2 ^ 64)
    (h1 : evalCond E m literalTrueCond = .ok c1)
    (h2 : evalCond E m literalFalseCond = .ok c2)
    (h2u : ∀ v : Val, evalCond (E.update "r" v) m literalFalseCond = .ok c2)
    (hr : E "r" = some rv) :
    run 7 ⟨E, m, literalRest2, .stop⟩ =
      some (.ret (if c2 then .int ((i + 5 : Nat) : Int)
        else if c1 then .int ((i + 4 : Nat) : Int) else rv) m) := by
  change run (6 + 1) ⟨E, m, .seq literalTrueIf literalRest3, .stop⟩ = _
  rw [literal_run_step (literal_step_seq E m literalTrueIf literalRest3 .stop)]
  cases c1
  · -- c1 = false: skip the true arm, then run the false arm
    change run (5 + 1) ⟨E, m, .ite literalTrueCond literalTrueAssign .skip,
      .seq literalRest3 .stop⟩ = _
    rw [literal_run_step (literal_step_ite_false h1)]
    change run (4 + 1) ⟨E, m, .skip, .seq literalRest3 .stop⟩ = _
    rw [literal_run_step (literal_step_skip E m literalRest3 .stop)]
    change run (3 + 1) ⟨E, m, .seq literalFalseIf literalRetStmt, .stop⟩ = _
    rw [literal_run_step (literal_step_seq E m literalFalseIf literalRetStmt .stop)]
    cases c2
    · change run (2 + 1) ⟨E, m, .ite literalFalseCond literalFalseAssign .skip,
        .seq literalRetStmt .stop⟩ = _
      rw [literal_run_step (literal_step_ite_false h2)]
      change run (1 + 1) ⟨E, m, .skip, .seq literalRetStmt .stop⟩ = _
      rw [literal_run_step (literal_step_skip E m literalRetStmt .stop)]
      change run (0 + 1) ⟨E, m, .ret (some (.var "r" .u64)), .stop⟩ = _
      rw [literal_run_ret (literal_step_ret hr)]
      simp
    · change run (2 + 1) ⟨E, m, .ite literalFalseCond literalFalseAssign .skip,
        .seq literalRetStmt .stop⟩ = _
      rw [literal_run_step (literal_step_ite_true h2)]
      change run (1 + 1) ⟨E, m,
        .assign (.local "r") (.arith .add (.var "i" .u64) (.const (.int ((5 : Nat) : Int)) .u64) .u64),
        .seq literalRetStmt .stop⟩ = _
      rw [literal_run_step (literal_step_assign_local
        (literal_eval_i_add E m i 5 hei (by omega)))]
      change run (0 + 1) ⟨E.update "r" (.int ((i + 5 : Nat) : Int)), m,
        .ret (some (.var "r" .u64)), .stop⟩ = _
      rw [literal_run_ret (literal_step_ret (literal_update_r_self E (.int ((i + 5 : Nat) : Int))))]
      simp
  · -- c1 = true: assign i + 4, then run the false arm
    change run (5 + 1) ⟨E, m, .ite literalTrueCond literalTrueAssign .skip,
      .seq literalRest3 .stop⟩ = _
    rw [literal_run_step (literal_step_ite_true h1)]
    change run (4 + 1) ⟨E, m,
      .assign (.local "r") (.arith .add (.var "i" .u64) (.const (.int ((4 : Nat) : Int)) .u64) .u64),
      .seq literalRest3 .stop⟩ = _
    rw [literal_run_step (literal_step_assign_local
      (literal_eval_i_add E m i 4 hei (by omega)))]
    change run (3 + 1) ⟨E.update "r" (.int ((i + 4 : Nat) : Int)), m,
      .seq literalFalseIf literalRetStmt, .stop⟩ = _
    rw [literal_run_step (literal_step_seq (E.update "r" (.int ((i + 4 : Nat) : Int)))
      m literalFalseIf literalRetStmt .stop)]
    cases c2
    · change run (2 + 1) ⟨E.update "r" (.int ((i + 4 : Nat) : Int)), m,
        .ite literalFalseCond literalFalseAssign .skip, .seq literalRetStmt .stop⟩ = _
      rw [literal_run_step (literal_step_ite_false (h2u _))]
      change run (1 + 1) ⟨E.update "r" (.int ((i + 4 : Nat) : Int)), m,
        .skip, .seq literalRetStmt .stop⟩ = _
      rw [literal_run_step (literal_step_skip _ _ literalRetStmt .stop)]
      change run (0 + 1) ⟨E.update "r" (.int ((i + 4 : Nat) : Int)), m,
        .ret (some (.var "r" .u64)), .stop⟩ = _
      rw [literal_run_ret (literal_step_ret (literal_update_r_self E (.int ((i + 4 : Nat) : Int))))]
      simp
    · change run (2 + 1) ⟨E.update "r" (.int ((i + 4 : Nat) : Int)), m,
        .ite literalFalseCond literalFalseAssign .skip, .seq literalRetStmt .stop⟩ = _
      rw [literal_run_step (literal_step_ite_true (h2u _))]
      have hei' : (E.update "r" (.int ((i + 4 : Nat) : Int))) "i" = some (.int (i : Int)) := by
        rw [literal_update_r_i]; exact hei
      change run (1 + 1) ⟨E.update "r" (.int ((i + 4 : Nat) : Int)), m,
        .assign (.local "r") (.arith .add (.var "i" .u64) (.const (.int ((5 : Nat) : Int)) .u64) .u64),
        .seq literalRetStmt .stop⟩ = _
      rw [literal_run_step (literal_step_assign_local
        (literal_eval_i_add (E.update "r" (.int ((i + 4 : Nat) : Int))) m i 5 hei' (by omega)))]
      change run (0 + 1) ⟨(E.update "r" (.int ((i + 4 : Nat) : Int))).update "r"
        (.int ((i + 5 : Nat) : Int)), m, .ret (some (.var "r" .u64)), .stop⟩ = _
      rw [literal_run_ret (literal_step_ret (literal_update_r_self
        (E.update "r" (.int ((i + 4 : Nat) : Int))) (.int ((i + 5 : Nat) : Int))))]
      simp




private theorem literal_update_update_r (E : Env) (a b : Val) :
    (E.update "r" a).update "r" b = E.update "r" b := by
  funext x
  by_cases hx : x = "r" <;> simp [Env.update, hx]

private theorem literal_run_body (E : Env) (m : Mem) (b o i n : Nat) (c0 c1 c2 : Bool)
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hen : E "n" = some (.int (n : Int)))
    (hi5 : i + 5 < 2 ^ 64) (hi : i < 2 ^ 64)
    (h0 : evalCond (E.update "r" (.int 0)) m literalNullCond = .ok c0)
    (h1 : evalCond (E.update "r" (.int 0)) m literalTrueCond = .ok c1)
    (h2 : evalCond (E.update "r" (.int 0)) m literalFalseCond = .ok c2)
    (h1u : ∀ v : Val, evalCond ((E.update "r" (.int 0)).update "r" v) m
      literalTrueCond = .ok c1)
    (h2u : ∀ v : Val, evalCond ((E.update "r" (.int 0)).update "r" v) m
      literalFalseCond = .ok c2) :
    run 12 ⟨E, m, literalFunc.body, .stop⟩ =
      some (.ret (if c2 then .int ((i + 5 : Nat) : Int)
        else if c1 then .int ((i + 4 : Nat) : Int)
        else if c0 then .int ((i + 4 : Nat) : Int) else .int 0) m) := by
  rw [literal_body_eq]
  change run (11 + 1) ⟨E, m,
    .seq (.assign (.local "r") (.const (.int 0) .u64)) literalRest1, .stop⟩ = _
  rw [literal_run_step (literal_step_seq E m
    (.assign (.local "r") (.const (.int 0) .u64)) literalRest1 .stop)]
  change run (10 + 1) ⟨E, m,
    .assign (.local "r") (.const (.int 0) .u64), .seq literalRest1 .stop⟩ = _
  rw [literal_run_step (literal_step_assign_local (v := .int 0) (by simp [evalExpr]))]
  have hei0 : (E.update "r" (.int 0)) "i" = some (.int (i : Int)) := by
    rw [literal_update_r_i]; exact hei
  change run (9 + 1) ⟨E.update "r" (.int 0), m,
    .seq literalNullIf literalRest2, .stop⟩ = _
  rw [literal_run_step (literal_step_seq (E.update "r" (.int 0)) m literalNullIf literalRest2 .stop)]
  cases c0
  · change run (8 + 1) ⟨E.update "r" (.int 0), m,
      .ite literalNullCond literalNullAssign .skip, .seq literalRest2 .stop⟩ = _
    rw [literal_run_step (literal_step_ite_false h0)]
    change run (7 + 1) ⟨E.update "r" (.int 0), m,
      .skip, .seq literalRest2 .stop⟩ = _
    rw [literal_run_step (literal_step_skip (E.update "r" (.int 0)) m literalRest2 .stop)]
    change run 7 ⟨E.update "r" (.int 0), m, literalRest2, .stop⟩ = _
    rw [literal_run_rest2 (E.update "r" (.int 0)) m i c1 c2 (.int 0)
      hei0 hi5 hi h1 h2 h2u (literal_update_r_self E (.int 0))]
    simp
  · change run (8 + 1) ⟨E.update "r" (.int 0), m,
      .ite literalNullCond literalNullAssign .skip, .seq literalRest2 .stop⟩ = _
    rw [literal_run_step (literal_step_ite_true h0)]
    change run (7 + 1) ⟨E.update "r" (.int 0), m,
      .assign (.local "r") (.arith .add (.var "i" .u64) (.const (.int ((4 : Nat) : Int)) .u64) .u64),
      .seq literalRest2 .stop⟩ = _
    rw [literal_run_step (literal_step_assign_local
      (literal_eval_i_add (E.update "r" (.int 0)) m i 4 hei0 (by omega)))]
    have hei1 : ((E.update "r" (.int 0)).update "r" (.int ((i + 4 : Nat) : Int))) "i" =
        some (.int (i : Int)) := by
      rw [literal_update_r_i]; exact hei0
    change run 7 ⟨(E.update "r" (.int 0)).update "r" (.int ((i + 4 : Nat) : Int)), m,
      literalRest2, .stop⟩ = _
    rw [literal_run_rest2 ((E.update "r" (.int 0)).update "r" (.int ((i + 4 : Nat) : Int)))
      m i c1 c2 (.int ((i + 4 : Nat) : Int)) hei1 hi5 hi
      (h1u (.int ((i + 4 : Nat) : Int)))
      (by rw [literal_update_update_r]; exact h2)
      (fun v => by rw [literal_update_update_r]; exact h2u v)
      (literal_update_r_self _ (.int ((i + 4 : Nat) : Int)))]
    simp







private theorem literal_eval_andThen_int_false {E : Env} {m : Mem} {a b : Expr} {p : Bool}
    (ha : evalExpr E m a = .ok (.int (if p = true then 1 else 0))) (hp : p = false) :
    evalExpr E m (.andThen a b) = .ok (.int 0) := by
  simp [evalExpr, ha, hp, Val.truthy]

private theorem literal_eval_andThen_int_true_zero {E : Env} {m : Mem} {a b : Expr} {p : Bool}
    (ha : evalExpr E m a = .ok (.int (if p = true then 1 else 0))) (hp : p = true)
    (hb : evalExpr E m b = .ok (.int 0)) :
    evalExpr E m (.andThen a b) = .ok (.int 0) := by
  simp [evalExpr, ha, hp, hb, Val.truthy]

private theorem literal_evalCond_false {E : Env} {m : Mem} {e : Expr}
    (h : evalExpr E m e = .ok (.int 0)) : evalCond E m e = .ok false := by
  simp [evalCond, h, Val.truthy]

private def literalNullRest1 : Expr :=
  .andThen (literalByteIs 1 117) (.andThen (literalByteIs 2 108) (literalByteIs 3 108))
private def literalNullRest0 : Expr := .andThen (literalWithin 4) literalNullRest1
private def literalNullBody : Expr := .andThen (literalByteIs 0 110) literalNullRest0

private theorem literal_nullCond_eq_body :
    literalNullCond = .andThen literalInRange literalNullBody := rfl

private def literalTrueRest1 : Expr :=
  .andThen (literalByteIs 1 114) (.andThen (literalByteIs 2 117) (literalByteIs 3 101))
private def literalTrueRest0 : Expr := .andThen (literalWithin 4) literalTrueRest1
private def literalTrueBody : Expr := .andThen (literalByteIs 0 116) literalTrueRest0

private theorem literal_trueCond_eq_body :
    literalTrueCond = .andThen literalInRange literalTrueBody := rfl

private def literalFalseRest3 : Expr := .andThen (literalByteIs 3 115) (literalByteIs 4 101)
private def literalFalseRest2 : Expr := .andThen (literalByteIs 2 108) literalFalseRest3
private def literalFalseRest1 : Expr := .andThen (literalByteIs 1 97) literalFalseRest2
private def literalFalseRest0 : Expr := .andThen (literalWithin 5) literalFalseRest1
private def literalFalseBody : Expr := .andThen (literalByteIs 0 102) literalFalseRest0

private theorem literal_falseCond_eq_body :
    literalFalseCond = .andThen literalInRange literalFalseBody := rfl




private theorem literal_nullCond_false_norange (E : Env) (m : Mem) (i n : Nat)
    (hei : E "i" = some (.int (i : Int))) (hen : E "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hlt : ¬ i < n) :
    evalCond E m literalNullCond = .ok false := by
  have eR := literal_evalExpr_inRange E m i n hei hen hi hn
  have hR : evalExpr E m literalInRange = .ok (.int 0) := by
    simpa [hlt, decide_eq_true_eq] using eR
  have h := literal_eval_andThen_int_false (b := literalNullBody) hR rfl
  exact literal_evalCond_false (by simpa [literal_nullCond_eq_body, literalNullBody, literalNullRest0, literalNullRest1] using h)

private theorem literal_nullCond_false_head (E : Env) (m : Mem) (b o i n : Nat) {blk : Alloc}
    {c : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hen : E "n" = some (.int (n : Int)))
    (hblk : m.blocks b = some blk) (hbound : o + n ≤ blk.size)
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hi5 : i + 5 < 2 ^ 64)
    (hlt : i < n) (hne : c.toNat ≠ 110)
    (hcell : m.cell? b (o + i) = some (.byte c)) :
    evalCond E m literalNullCond = .ok false := by
  have eR := literal_evalExpr_inRange E m i n hei hen hi hn
  have hR : evalExpr E m literalInRange = .ok (.int 1) := by
    simpa [hlt, decide_eq_true_eq] using eR
  have e0 := literal_evalExpr_byte E m b o i 0 110 hp hei hcell hblk (by omega) (by omega) (by omega)
  have hb0 : (c == (110 : UInt8)) = false := by
    cases hh : (c == (110 : UInt8)) with
    | false => rfl
    | true => exact absurd ((literal_byte_beq_iff c 110 (by omega)).mp hh) hne
  have h0f : evalExpr E m (literalByteIs 0 110) = .ok (.int 0) := by
    simpa [hb0] using e0
  have hBody := literal_eval_andThen_int_false (b := literalNullRest0) h0f rfl
  have hFull := literal_eval_andThen_int_true_zero (a := literalInRange) hR rfl hBody
  exact literal_evalCond_false (by simpa [literal_nullCond_eq_body, literalNullBody, literalNullRest0, literalNullRest1] using hFull)

private theorem literal_nullCond_false_bound (E : Env) (m : Mem) (b o i n : Nat) {blk : Alloc}
    {c : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hen : E "n" = some (.int (n : Int)))
    (hblk : m.blocks b = some blk) (hbound : o + n ≤ blk.size)
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hi5 : i + 5 < 2 ^ 64)
    (hlt : i < n) (hb : ¬ i + 4 ≤ n) (hc0 : c.toNat = 110)
    (hcell : m.cell? b (o + i) = some (.byte c)) :
    evalCond E m literalNullCond = .ok false := by
  have eR := literal_evalExpr_inRange E m i n hei hen hi hn
  have hR : evalExpr E m literalInRange = .ok (.int 1) := by
    simpa [hlt, decide_eq_true_eq] using eR
  have e0 := literal_evalExpr_byte E m b o i 0 110 hp hei hcell hblk (by omega) (by omega) (by omega)
  have hb0 : (c == (110 : UInt8)) = true := (literal_byte_beq_iff c 110 (by omega)).mpr hc0
  have h0t : evalExpr E m (literalByteIs 0 110) = .ok (.int 1) := by
    simpa [hb0] using e0
  have e4 := literal_evalExpr_within E m i n 4 hei hen hi hn (by omega)
  have h4f : evalExpr E m (literalWithin 4) = .ok (.int 0) := by
    simpa [hb, decide_eq_true_eq] using e4
  have hInner := literal_eval_andThen_int_false (b := literalNullRest1) h4f rfl
  have hBody := literal_eval_andThen_int_true_zero (a := literalByteIs 0 110) h0t rfl hInner
  have hFull := literal_eval_andThen_int_true_zero (a := literalInRange) hR rfl hBody
  exact literal_evalCond_false (by simpa [literal_nullCond_eq_body, literalNullBody, literalNullRest0, literalNullRest1] using hFull)




private theorem literal_trueCond_false_norange (E : Env) (m : Mem) (i n : Nat)
    (hei : E "i" = some (.int (i : Int))) (hen : E "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hlt : ¬ i < n) :
    evalCond E m literalTrueCond = .ok false := by
  have eR := literal_evalExpr_inRange E m i n hei hen hi hn
  have hR : evalExpr E m literalInRange = .ok (.int 0) := by
    simpa [hlt, decide_eq_true_eq] using eR
  have h := literal_eval_andThen_int_false (b := literalTrueBody) hR rfl
  exact literal_evalCond_false (by simpa [literal_trueCond_eq_body] using h)

private theorem literal_trueCond_false_head (E : Env) (m : Mem) (b o i n : Nat) {blk : Alloc}
    {c : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hen : E "n" = some (.int (n : Int)))
    (hblk : m.blocks b = some blk) (hbound : o + n ≤ blk.size)
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hi5 : i + 5 < 2 ^ 64)
    (hlt : i < n) (hne : c.toNat ≠ 116)
    (hcell : m.cell? b (o + i) = some (.byte c)) :
    evalCond E m literalTrueCond = .ok false := by
  have eR := literal_evalExpr_inRange E m i n hei hen hi hn
  have hR : evalExpr E m literalInRange = .ok (.int 1) := by
    simpa [hlt, decide_eq_true_eq] using eR
  have e0 := literal_evalExpr_byte E m b o i 0 116 hp hei hcell hblk (by omega) (by omega) (by omega)
  have hb0 : (c == (116 : UInt8)) = false := by
    cases hh : (c == (116 : UInt8)) with
    | false => rfl
    | true => exact absurd ((literal_byte_beq_iff c 116 (by omega)).mp hh) hne
  have h0f : evalExpr E m (literalByteIs 0 116) = .ok (.int 0) := by
    simpa [hb0] using e0
  have hBody := literal_eval_andThen_int_false (b := literalTrueRest0) h0f rfl
  have hFull := literal_eval_andThen_int_true_zero (a := literalInRange) hR rfl hBody
  exact literal_evalCond_false (by simpa [literal_trueCond_eq_body, literalTrueBody,
    literalTrueRest0, literalTrueRest1] using hFull)

private theorem literal_trueCond_false_bound (E : Env) (m : Mem) (b o i n : Nat) {blk : Alloc}
    {c : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hen : E "n" = some (.int (n : Int)))
    (hblk : m.blocks b = some blk) (hbound : o + n ≤ blk.size)
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hi5 : i + 5 < 2 ^ 64)
    (hlt : i < n) (hb : ¬ i + 4 ≤ n) (hc0 : c.toNat = 116)
    (hcell : m.cell? b (o + i) = some (.byte c)) :
    evalCond E m literalTrueCond = .ok false := by
  have eR := literal_evalExpr_inRange E m i n hei hen hi hn
  have hR : evalExpr E m literalInRange = .ok (.int 1) := by
    simpa [hlt, decide_eq_true_eq] using eR
  have e0 := literal_evalExpr_byte E m b o i 0 116 hp hei hcell hblk (by omega) (by omega) (by omega)
  have hb0 : (c == (116 : UInt8)) = true := (literal_byte_beq_iff c 116 (by omega)).mpr hc0
  have h0t : evalExpr E m (literalByteIs 0 116) = .ok (.int 1) := by
    simpa [hb0] using e0
  have e4 := literal_evalExpr_within E m i n 4 hei hen hi hn (by omega)
  have h4f : evalExpr E m (literalWithin 4) = .ok (.int 0) := by
    simpa [hb, decide_eq_true_eq] using e4
  have hInner := literal_eval_andThen_int_false (b := literalTrueRest1) h4f rfl
  have hBody := literal_eval_andThen_int_true_zero (a := literalByteIs 0 116) h0t rfl hInner
  have hFull := literal_eval_andThen_int_true_zero (a := literalInRange) hR rfl hBody
  exact literal_evalCond_false (by simpa [literal_trueCond_eq_body, literalTrueBody,
    literalTrueRest0, literalTrueRest1] using hFull)

private theorem literal_falseCond_false_norange (E : Env) (m : Mem) (i n : Nat)
    (hei : E "i" = some (.int (i : Int))) (hen : E "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hlt : ¬ i < n) :
    evalCond E m literalFalseCond = .ok false := by
  have eR := literal_evalExpr_inRange E m i n hei hen hi hn
  have hR : evalExpr E m literalInRange = .ok (.int 0) := by
    simpa [hlt, decide_eq_true_eq] using eR
  have h := literal_eval_andThen_int_false (b := literalFalseBody) hR rfl
  exact literal_evalCond_false (by simpa [literal_falseCond_eq_body] using h)

private theorem literal_falseCond_false_head (E : Env) (m : Mem) (b o i n : Nat) {blk : Alloc}
    {c : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hen : E "n" = some (.int (n : Int)))
    (hblk : m.blocks b = some blk) (hbound : o + n ≤ blk.size)
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hi5 : i + 5 < 2 ^ 64)
    (hlt : i < n) (hne : c.toNat ≠ 102)
    (hcell : m.cell? b (o + i) = some (.byte c)) :
    evalCond E m literalFalseCond = .ok false := by
  have eR := literal_evalExpr_inRange E m i n hei hen hi hn
  have hR : evalExpr E m literalInRange = .ok (.int 1) := by
    simpa [hlt, decide_eq_true_eq] using eR
  have e0 := literal_evalExpr_byte E m b o i 0 102 hp hei hcell hblk (by omega) (by omega) (by omega)
  have hb0 : (c == (102 : UInt8)) = false := by
    cases hh : (c == (102 : UInt8)) with
    | false => rfl
    | true => exact absurd ((literal_byte_beq_iff c 102 (by omega)).mp hh) hne
  have h0f : evalExpr E m (literalByteIs 0 102) = .ok (.int 0) := by
    simpa [hb0] using e0
  have hBody := literal_eval_andThen_int_false (b := literalFalseRest0) h0f rfl
  have hFull := literal_eval_andThen_int_true_zero (a := literalInRange) hR rfl hBody
  exact literal_evalCond_false (by simpa [literal_falseCond_eq_body, literalFalseBody,
    literalFalseRest0, literalFalseRest1, literalFalseRest2, literalFalseRest3] using hFull)

private theorem literal_falseCond_false_bound (E : Env) (m : Mem) (b o i n : Nat) {blk : Alloc}
    {c : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hen : E "n" = some (.int (n : Int)))
    (hblk : m.blocks b = some blk) (hbound : o + n ≤ blk.size)
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hi5 : i + 5 < 2 ^ 64)
    (hlt : i < n) (hb : ¬ i + 5 ≤ n) (hc0 : c.toNat = 102)
    (hcell : m.cell? b (o + i) = some (.byte c)) :
    evalCond E m literalFalseCond = .ok false := by
  have eR := literal_evalExpr_inRange E m i n hei hen hi hn
  have hR : evalExpr E m literalInRange = .ok (.int 1) := by
    simpa [hlt, decide_eq_true_eq] using eR
  have e0 := literal_evalExpr_byte E m b o i 0 102 hp hei hcell hblk (by omega) (by omega) (by omega)
  have hb0 : (c == (102 : UInt8)) = true := (literal_byte_beq_iff c 102 (by omega)).mpr hc0
  have h0t : evalExpr E m (literalByteIs 0 102) = .ok (.int 1) := by
    simpa [hb0] using e0
  have e5 := literal_evalExpr_within E m i n 5 hei hen hi hn (by omega)
  have h5f : evalExpr E m (literalWithin 5) = .ok (.int 0) := by
    simpa [hb, decide_eq_true_eq] using e5
  have hInner := literal_eval_andThen_int_false (b := literalFalseRest1) h5f rfl
  have hBody := literal_eval_andThen_int_true_zero (a := literalByteIs 0 102) h0t rfl hInner
  have hFull := literal_eval_andThen_int_true_zero (a := literalInRange) hR rfl hBody
  exact literal_evalCond_false (by simpa [literal_falseCond_eq_body, literalFalseBody,
    literalFalseRest0, literalFalseRest1, literalFalseRest2, literalFalseRest3] using hFull)




private theorem literal_nullCond_eq_reads (E : Env) (m : Mem) (b o i n : Nat) {blk : Alloc}
    {c0 c1 c2 c3 : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hen : E "n" = some (.int (n : Int)))
    (hblk : m.blocks b = some blk) (hbound : o + n ≤ blk.size)
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hi5 : i + 5 < 2 ^ 64)
    (h4 : i + 4 ≤ n)
    (h0 : m.cell? b (o + i) = some (.byte c0))
    (h1 : m.cell? b (o + i + 1) = some (.byte c1))
    (h2 : m.cell? b (o + i + 2) = some (.byte c2))
    (h3 : m.cell? b (o + i + 3) = some (.byte c3))
    (hc0 : c0.toNat = 110) :
    evalCond E m literalNullCond = .ok (literalReads m b (o + i) literalBytesNull) := by
  rw [literal_nullCond_eval E m b o i n hp hei hen hblk hbound hi hn hi5 h4 h0 h1 h2 h3]
  rw [literal_reads_null_eq h0 h1 h2 h3]
  have hb0 : (c0 == (110 : UInt8)) = true := (literal_byte_beq_iff c0 110 (by omega)).mpr hc0
  have hlt : i < n := by omega
  simp [hb0, hlt, h4, decide_eq_true_eq]

private theorem literal_trueCond_eq_reads (E : Env) (m : Mem) (b o i n : Nat) {blk : Alloc}
    {c0 c1 c2 c3 : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hen : E "n" = some (.int (n : Int)))
    (hblk : m.blocks b = some blk) (hbound : o + n ≤ blk.size)
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hi5 : i + 5 < 2 ^ 64)
    (h4 : i + 4 ≤ n)
    (h0 : m.cell? b (o + i) = some (.byte c0))
    (h1 : m.cell? b (o + i + 1) = some (.byte c1))
    (h2 : m.cell? b (o + i + 2) = some (.byte c2))
    (h3 : m.cell? b (o + i + 3) = some (.byte c3))
    (hc0 : c0.toNat = 116) :
    evalCond E m literalTrueCond = .ok (literalReads m b (o + i) literalBytesTrue) := by
  rw [literal_trueCond_eval E m b o i n hp hei hen hblk hbound hi hn hi5 h4 h0 h1 h2 h3]
  rw [literal_reads_true_eq h0 h1 h2 h3]
  have hb0 : (c0 == (116 : UInt8)) = true := (literal_byte_beq_iff c0 116 (by omega)).mpr hc0
  have hlt : i < n := by omega
  simp [hb0, hlt, h4, decide_eq_true_eq]

private theorem literal_falseCond_eq_reads (E : Env) (m : Mem) (b o i n : Nat) {blk : Alloc}
    {c0 c1 c2 c3 c4 : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hen : E "n" = some (.int (n : Int)))
    (hblk : m.blocks b = some blk) (hbound : o + n ≤ blk.size)
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hi5 : i + 5 < 2 ^ 64)
    (h5 : i + 5 ≤ n)
    (h0 : m.cell? b (o + i) = some (.byte c0))
    (h1 : m.cell? b (o + i + 1) = some (.byte c1))
    (h2 : m.cell? b (o + i + 2) = some (.byte c2))
    (h3 : m.cell? b (o + i + 3) = some (.byte c3))
    (h4 : m.cell? b (o + i + 4) = some (.byte c4))
    (hc0 : c0.toNat = 102) :
    evalCond E m literalFalseCond = .ok (literalReads m b (o + i) literalBytesFalse) := by
  rw [literal_falseCond_eval E m b o i n hp hei hen hblk hbound hi hn hi5 h5 h0 h1 h2 h3 h4]
  rw [literal_reads_false_eq h0 h1 h2 h3 h4]
  have hb0 : (c0 == (102 : UInt8)) = true := (literal_byte_beq_iff c0 102 (by omega)).mpr hc0
  have hlt : i < n := by omega
  simp [hb0, hlt, h5, decide_eq_true_eq]




private theorem literal_result_null_head {m : Mem} {b o i n : Nat} {c : UInt8}
    (hhead : m.cell? b (o + i) = some (.byte c))
    (h4 : i + 4 ≤ n) (hc0 : c.toNat = 110) :
    literalResult m b o i n =
      (if literalReads m b (o + i) literalBytesNull then i + 4 else 0) := by
  have hTrue : literalReads m b (o + i) literalBytesTrue = false := by
    apply literal_reads_false_of_head_ne hhead
    intro h; rw [h] at hc0; simp at hc0
  have hFalse : literalReads m b (o + i) literalBytesFalse = false := by
    apply literal_reads_false_of_head_ne hhead
    intro h; rw [h] at hc0; simp at hc0
  simp [literalResult, h4, hTrue, hFalse]

private theorem literal_result_true_head {m : Mem} {b o i n : Nat} {c : UInt8}
    (hhead : m.cell? b (o + i) = some (.byte c))
    (h4 : i + 4 ≤ n) (hc0 : c.toNat = 116) :
    literalResult m b o i n =
      (if literalReads m b (o + i) literalBytesTrue then i + 4 else 0) := by
  have hNull : literalReads m b (o + i) literalBytesNull = false := by
    apply literal_reads_false_of_head_ne hhead
    intro h; rw [h] at hc0; simp at hc0
  have hFalse : literalReads m b (o + i) literalBytesFalse = false := by
    apply literal_reads_false_of_head_ne hhead
    intro h; rw [h] at hc0; simp at hc0
  simp [literalResult, h4, hNull, hFalse]

private theorem literal_result_false_head {m : Mem} {b o i n : Nat} {c : UInt8}
    (hhead : m.cell? b (o + i) = some (.byte c))
    (h5 : i + 5 ≤ n) (hc0 : c.toNat = 102) :
    literalResult m b o i n =
      (if literalReads m b (o + i) literalBytesFalse then i + 5 else 0) := by
  have hNull : literalReads m b (o + i) literalBytesNull = false := by
    apply literal_reads_false_of_head_ne hhead
    intro h; rw [h] at hc0; simp at hc0
  have hTrue : literalReads m b (o + i) literalBytesTrue = false := by
    apply literal_reads_false_of_head_ne hhead
    intro h; rw [h] at hc0; simp at hc0
  simp [literalResult, h5, hNull, hTrue]

private theorem literal_result_other_head {m : Mem} {b o i n : Nat} {c : UInt8}
    (hhead : m.cell? b (o + i) = some (.byte c))
    (hNullHead : c.toNat ≠ 110) (hTrueHead : c.toNat ≠ 116) (hFalseHead : c.toNat ≠ 102) :
    literalResult m b o i n = 0 := by
  have hNull : literalReads m b (o + i) literalBytesNull = false := by
    apply literal_reads_false_of_head_ne hhead
    intro h; exact hNullHead (by rw [h]; rfl)
  have hTrue : literalReads m b (o + i) literalBytesTrue = false := by
    apply literal_reads_false_of_head_ne hhead
    intro h; exact hTrueHead (by rw [h]; rfl)
  have hFalse : literalReads m b (o + i) literalBytesFalse = false := by
    apply literal_reads_false_of_head_ne hhead
    intro h; exact hFalseHead (by rw [h]; rfl)
  simp [literalResult, hNull, hTrue, hFalse]




private theorem literal_inBounds {m : Mem} {b o n : Nat}
    (h : m.inBounds b o n = true) :
    ∃ blk : Alloc, m.blocks b = some blk ∧ o + n ≤ blk.size := by
  unfold Mem.inBounds at h
  split at h
  · simp at h
  · rename_i blk hb
    exact ⟨blk, hb, of_decide_eq_true h⟩

private theorem literal_run_sound_init {b bo i n : Nat} {m : Mem} {out : Outcome}
    (h : run 12 ⟨literalEnv b bo i n, m, literalFunc.body, .stop⟩ = some out) :
    HaltsTo (initState literalFunc [.ptr b bo, .int (i : Int), .int (n : Int)] m) out := by
  simpa [initState, literalEnv] using run_sound h

/-- Every admitted call returns the keyword's end index or the refusal sentinel,
with the heap unchanged. -/
theorem literal_totalCorrect :
    SatisfiesTotal literalFunc literalContract := by
  intro args m hpre
  rcases hpre with ⟨b, o, i, n, hargs, hin, hn64, hi5, hinB, hbytes⟩
  subst hargs
  obtain ⟨blk, hblk, hbound⟩ := literal_inBounds hinB
  have hi64 : i < 2 ^ 64 := by omega
  let E : Env := literalEnv b o i n
  let E0 : Env := E.update "r" (.int 0)
  have hE : E = literalEnv b o i n := rfl
  have hp : E "p" = some (.ptr b o) := literalEnv_p b o i n
  have hei : E "i" = some (.int (i : Int)) := literalEnv_i b o i n
  have hen : E "n" = some (.int (n : Int)) := literalEnv_n b o i n
  have hp0 : E0 "p" = some (.ptr b o) := by
    simp only [E0, E, literal_update_r_p]; exact hp
  have hei0 : E0 "i" = some (.int (i : Int)) := by
    simp only [E0, E, literal_update_r_i]; exact hei
  have hen0 : E0 "n" = some (.int (n : Int)) := by
    simp only [E0, E, literal_update_r_n]; exact hen
  by_cases hlt : i < n
  · obtain ⟨c, hcellHead⟩ := hbytes i hlt
    by_cases h110 : c.toNat = 110
    · -- null head
      by_cases h4 : i + 4 ≤ n
      · obtain ⟨c1, hc1⟩ := hbytes (i + 1) (by have := h4; omega)
        obtain ⟨c2, hc2⟩ := hbytes (i + 2) (by have := h4; omega)
        obtain ⟨c3, hc3⟩ := hbytes (i + 3) (by have := h4; omega)
        have hc1' : m.cell? b (o + i + 1) = some (.byte c1) := by
              simpa [Nat.add_assoc] using hc1
        have hc2' : m.cell? b (o + i + 2) = some (.byte c2) := by
              simpa [Nat.add_assoc] using hc2
        have hc3' : m.cell? b (o + i + 3) = some (.byte c3) := by
              simpa [Nat.add_assoc] using hc3
        have h0 : evalCond E0 m literalNullCond =
            .ok (literalReads m b (o + i) literalBytesNull) :=
          literal_nullCond_eq_reads E0 m b o i n hp0 hei0 hen0 hblk hbound hi64 hn64 hi5 h4
            hcellHead hc1' hc2' hc3' h110
        have h1 : evalCond E0 m literalTrueCond = .ok false :=
          literal_trueCond_false_head E0 m b o i n hp0 hei0 hen0 hblk hbound hi64 hn64 hi5 hlt
            (by intro h; rw [h] at h110; exact absurd h110 (by decide)) hcellHead
        have h2 : evalCond E0 m literalFalseCond = .ok false :=
          literal_falseCond_false_head E0 m b o i n hp0 hei0 hen0 hblk hbound hi64 hn64 hi5 hlt
            (by intro h; rw [h] at h110; exact absurd h110 (by decide)) hcellHead
        have h1u : ∀ v : Val, evalCond (E0.update "r" v) m literalTrueCond = .ok false := by
          intro v
          exact literal_trueCond_false_head (E0.update "r" v) m b o i n
            (by rw [literal_update_r_p]; exact hp0)
            (by rw [literal_update_r_i]; exact hei0)
            (by rw [literal_update_r_n]; exact hen0)
            hblk hbound hi64 hn64 hi5 hlt
            (by intro h; rw [h] at h110; exact absurd h110 (by decide)) hcellHead
        have h2u : ∀ v : Val, evalCond (E0.update "r" v) m literalFalseCond = .ok false := by
          intro v
          exact literal_falseCond_false_head (E0.update "r" v) m b o i n
            (by rw [literal_update_r_p]; exact hp0)
            (by rw [literal_update_r_i]; exact hei0)
            (by rw [literal_update_r_n]; exact hen0)
            hblk hbound hi64 hn64 hi5 hlt
            (by intro h; rw [h] at h110; exact absurd h110 (by decide)) hcellHead
        have hrun := literal_run_body E m b o i n
          (literalReads m b (o + i) literalBytesNull) false false
          hp hei hen hi5 hi64 h0 h1 h2 h1u h2u
        have hres := literal_result_null_head hcellHead h4 h110
        by_cases hr : literalReads m b (o + i) literalBytesNull = true
        · refine ⟨.int ((i + 4 : Nat) : Int), m, ?_, ?_⟩
          · exact literal_run_sound_init (by
              simpa [hr] using hrun)
          · refine ⟨b, o, i, n, rfl, hin, hn64, ?_, rfl⟩
            simp [hres, hr]
        · refine ⟨.int 0, m, ?_, ?_⟩
          · exact literal_run_sound_init (by
              have : (literalReads m b (o + i) literalBytesNull) = false := by
                cases h : literalReads m b (o + i) literalBytesNull <;> simp_all
              simpa [hE, this] using hrun)
          · refine ⟨b, o, i, n, rfl, hin, hn64, ?_, rfl⟩
            simp [hres, hr]
      · -- null head, bound fails
        have h0 : evalCond E0 m literalNullCond = .ok false :=
          literal_nullCond_false_bound E0 m b o i n hp0 hei0 hen0 hblk hbound hi64 hn64 hi5 hlt
            h4 h110 hcellHead
        have h1 : evalCond E0 m literalTrueCond = .ok false :=
          literal_trueCond_false_head E0 m b o i n hp0 hei0 hen0 hblk hbound hi64 hn64 hi5 hlt
            (by intro h; rw [h] at h110; exact absurd h110 (by decide)) hcellHead
        have h2 : evalCond E0 m literalFalseCond = .ok false :=
          literal_falseCond_false_head E0 m b o i n hp0 hei0 hen0 hblk hbound hi64 hn64 hi5 hlt
            (by intro h; rw [h] at h110; exact absurd h110 (by decide)) hcellHead
        have h1u : ∀ v : Val, evalCond (E0.update "r" v) m literalTrueCond = .ok false := by
          intro v
          exact literal_trueCond_false_head (E0.update "r" v) m b o i n
            (by rw [literal_update_r_p]; exact hp0)
            (by rw [literal_update_r_i]; exact hei0)
            (by rw [literal_update_r_n]; exact hen0)
            hblk hbound hi64 hn64 hi5 hlt
            (by intro h; rw [h] at h110; exact absurd h110 (by decide)) hcellHead
        have h2u : ∀ v : Val, evalCond (E0.update "r" v) m literalFalseCond = .ok false := by
          intro v
          exact literal_falseCond_false_head (E0.update "r" v) m b o i n
            (by rw [literal_update_r_p]; exact hp0)
            (by rw [literal_update_r_i]; exact hei0)
            (by rw [literal_update_r_n]; exact hen0)
            hblk hbound hi64 hn64 hi5 hlt
            (by intro h; rw [h] at h110; exact absurd h110 (by decide)) hcellHead
        have hrun := literal_run_body E m b o i n false false false
          hp hei hen hi5 hi64 h0 h1 h2 h1u h2u
        have hres : literalResult m b o i n = 0 := by
          have hF : literalReads m b (o + i) literalBytesFalse = false := by
            apply literal_reads_false_of_head_ne hcellHead
            intro h; rw [h] at h110; exact absurd h110 (by decide)
          simp [literalResult, h4, hF]
        refine ⟨.int 0, m, ?_, ?_⟩
        · exact literal_run_sound_init (by simpa [hE] using hrun)
        · refine ⟨b, o, i, n, rfl, hin, hn64, ?_, rfl⟩
          simp [hres]
    · -- not the null head
      by_cases h116 : c.toNat = 116
      · -- true head
        by_cases h4 : i + 4 ≤ n
        · obtain ⟨c1, hc1⟩ := hbytes (i + 1) (by have := h4; omega)
          obtain ⟨c2, hc2⟩ := hbytes (i + 2) (by have := h4; omega)
          obtain ⟨c3, hc3⟩ := hbytes (i + 3) (by have := h4; omega)
          have hc1' : m.cell? b (o + i + 1) = some (.byte c1) := by
              simpa [Nat.add_assoc] using hc1
          have hc2' : m.cell? b (o + i + 2) = some (.byte c2) := by
              simpa [Nat.add_assoc] using hc2
          have hc3' : m.cell? b (o + i + 3) = some (.byte c3) := by
              simpa [Nat.add_assoc] using hc3
          have h1 : evalCond E0 m literalTrueCond =
              .ok (literalReads m b (o + i) literalBytesTrue) :=
            literal_trueCond_eq_reads E0 m b o i n hp0 hei0 hen0 hblk hbound hi64 hn64 hi5 h4
              hcellHead hc1' hc2' hc3' h116
          have h0 : evalCond E0 m literalNullCond = .ok false :=
            literal_nullCond_false_head E0 m b o i n hp0 hei0 hen0 hblk hbound hi64 hn64 hi5 hlt
              (by intro h; rw [h] at h116; exact absurd h116 (by decide)) hcellHead
          have h2 : evalCond E0 m literalFalseCond = .ok false :=
            literal_falseCond_false_head E0 m b o i n hp0 hei0 hen0 hblk hbound hi64 hn64 hi5 hlt
              (by intro h; rw [h] at h116; exact absurd h116 (by decide)) hcellHead
          have h1u : ∀ v : Val, evalCond (E0.update "r" v) m literalTrueCond =
              .ok (literalReads m b (o + i) literalBytesTrue) := by
            intro v
            exact literal_trueCond_eq_reads (E0.update "r" v) m b o i n
              (by rw [literal_update_r_p]; exact hp0)
              (by rw [literal_update_r_i]; exact hei0)
              (by rw [literal_update_r_n]; exact hen0)
              hblk hbound hi64 hn64 hi5 h4 hcellHead hc1' hc2' hc3' h116
          have h2u : ∀ v : Val, evalCond (E0.update "r" v) m literalFalseCond = .ok false := by
            intro v
            exact literal_falseCond_false_head (E0.update "r" v) m b o i n
              (by rw [literal_update_r_p]; exact hp0)
              (by rw [literal_update_r_i]; exact hei0)
              (by rw [literal_update_r_n]; exact hen0)
              hblk hbound hi64 hn64 hi5 hlt
              (by intro h; rw [h] at h116; exact absurd h116 (by decide)) hcellHead
          have hrun := literal_run_body E m b o i n false
            (literalReads m b (o + i) literalBytesTrue) false
            hp hei hen hi5 hi64 h0 h1 h2 h1u h2u
          have hres := literal_result_true_head hcellHead h4 h116
          by_cases hr : literalReads m b (o + i) literalBytesTrue = true
          · refine ⟨.int ((i + 4 : Nat) : Int), m, ?_, ?_⟩
            · exact literal_run_sound_init (by simpa [hE, hr] using hrun)
            · refine ⟨b, o, i, n, rfl, hin, hn64, ?_, rfl⟩
              simp [hres, hr]
          · refine ⟨.int 0, m, ?_, ?_⟩
            · exact literal_run_sound_init (by
                have : (literalReads m b (o + i) literalBytesTrue) = false := by
                  cases h : literalReads m b (o + i) literalBytesTrue <;> simp_all
                simpa [hE, this] using hrun)
            · refine ⟨b, o, i, n, rfl, hin, hn64, ?_, rfl⟩
              simp [hres, hr]
        · -- true head, bound fails
          have h1 : evalCond E0 m literalTrueCond = .ok false :=
            literal_trueCond_false_bound E0 m b o i n hp0 hei0 hen0 hblk hbound hi64 hn64 hi5 hlt
              h4 h116 hcellHead
          have h0 : evalCond E0 m literalNullCond = .ok false :=
            literal_nullCond_false_head E0 m b o i n hp0 hei0 hen0 hblk hbound hi64 hn64 hi5 hlt
              (by intro h; rw [h] at h116; exact absurd h116 (by decide)) hcellHead
          have h2 : evalCond E0 m literalFalseCond = .ok false :=
            literal_falseCond_false_head E0 m b o i n hp0 hei0 hen0 hblk hbound hi64 hn64 hi5 hlt
              (by intro h; rw [h] at h116; exact absurd h116 (by decide)) hcellHead
          have h1u : ∀ v : Val, evalCond (E0.update "r" v) m literalTrueCond = .ok false := by
            intro v
            exact literal_trueCond_false_bound (E0.update "r" v) m b o i n
              (by rw [literal_update_r_p]; exact hp0)
              (by rw [literal_update_r_i]; exact hei0)
              (by rw [literal_update_r_n]; exact hen0)
              hblk hbound hi64 hn64 hi5 hlt h4 h116 hcellHead
          have h2u : ∀ v : Val, evalCond (E0.update "r" v) m literalFalseCond = .ok false := by
            intro v
            exact literal_falseCond_false_head (E0.update "r" v) m b o i n
              (by rw [literal_update_r_p]; exact hp0)
              (by rw [literal_update_r_i]; exact hei0)
              (by rw [literal_update_r_n]; exact hen0)
              hblk hbound hi64 hn64 hi5 hlt
              (by intro h; rw [h] at h116; exact absurd h116 (by decide)) hcellHead
          have hrun := literal_run_body E m b o i n false false false
            hp hei hen hi5 hi64 h0 h1 h2 h1u h2u
          have hres : literalResult m b o i n = 0 := by
            have hF : literalReads m b (o + i) literalBytesFalse = false := by
              apply literal_reads_false_of_head_ne hcellHead
              intro h; rw [h] at h116; exact absurd h116 (by decide)
            simp [literalResult, h4, hF]
          refine ⟨.int 0, m, ?_, ?_⟩
          · exact literal_run_sound_init (by simpa [hE] using hrun)
          · refine ⟨b, o, i, n, rfl, hin, hn64, ?_, rfl⟩
            simp [hres]
      · by_cases h102 : c.toNat = 102
        · -- false head
          by_cases h5 : i + 5 ≤ n
          · obtain ⟨c1, hc1⟩ := hbytes (i + 1) (by have := h5; omega)
            obtain ⟨c2, hc2⟩ := hbytes (i + 2) (by have := h5; omega)
            obtain ⟨c3, hc3⟩ := hbytes (i + 3) (by have := h5; omega)
            obtain ⟨c4, hc4⟩ := hbytes (i + 4) (by have := h5; omega)
            have hc1' : m.cell? b (o + i + 1) = some (.byte c1) := by
              simpa [Nat.add_assoc] using hc1
            have hc2' : m.cell? b (o + i + 2) = some (.byte c2) := by
              simpa [Nat.add_assoc] using hc2
            have hc3' : m.cell? b (o + i + 3) = some (.byte c3) := by
              simpa [Nat.add_assoc] using hc3
            have hc4' : m.cell? b (o + i + 4) = some (.byte c4) := by
              simpa [Nat.add_assoc] using hc4
            have h2 : evalCond E0 m literalFalseCond =
                .ok (literalReads m b (o + i) literalBytesFalse) :=
              literal_falseCond_eq_reads E0 m b o i n hp0 hei0 hen0 hblk hbound hi64 hn64 hi5 h5
                hcellHead hc1' hc2' hc3' hc4' h102
            have h0 : evalCond E0 m literalNullCond = .ok false :=
              literal_nullCond_false_head E0 m b o i n hp0 hei0 hen0 hblk hbound hi64 hn64 hi5 hlt
                (by intro h; rw [h] at h102; exact absurd h102 (by decide)) hcellHead
            have h1 : evalCond E0 m literalTrueCond = .ok false :=
              literal_trueCond_false_head E0 m b o i n hp0 hei0 hen0 hblk hbound hi64 hn64 hi5 hlt
                (by intro h; rw [h] at h102; exact absurd h102 (by decide)) hcellHead
            have h1u : ∀ v : Val, evalCond (E0.update "r" v) m literalTrueCond = .ok false := by
              intro v
              exact literal_trueCond_false_head (E0.update "r" v) m b o i n
                (by rw [literal_update_r_p]; exact hp0)
                (by rw [literal_update_r_i]; exact hei0)
                (by rw [literal_update_r_n]; exact hen0)
                hblk hbound hi64 hn64 hi5 hlt
                (by intro h; rw [h] at h102; exact absurd h102 (by decide)) hcellHead
            have h2u : ∀ v : Val, evalCond (E0.update "r" v) m literalFalseCond =
                .ok (literalReads m b (o + i) literalBytesFalse) := by
              intro v
              exact literal_falseCond_eq_reads (E0.update "r" v) m b o i n
                (by rw [literal_update_r_p]; exact hp0)
                (by rw [literal_update_r_i]; exact hei0)
                (by rw [literal_update_r_n]; exact hen0)
                hblk hbound hi64 hn64 hi5 h5 hcellHead hc1' hc2' hc3' hc4' h102
            have hrun := literal_run_body E m b o i n false false
              (literalReads m b (o + i) literalBytesFalse)
              hp hei hen hi5 hi64 h0 h1 h2 h1u h2u
            have hres := literal_result_false_head hcellHead h5 h102
            by_cases hr : literalReads m b (o + i) literalBytesFalse = true
            · refine ⟨.int ((i + 5 : Nat) : Int), m, ?_, ?_⟩
              · exact literal_run_sound_init (by simpa [hE, hr] using hrun)
              · refine ⟨b, o, i, n, rfl, hin, hn64, ?_, rfl⟩
                simp [hres, hr]
            · refine ⟨.int 0, m, ?_, ?_⟩
              · exact literal_run_sound_init (by
                  have : (literalReads m b (o + i) literalBytesFalse) = false := by
                    cases h : literalReads m b (o + i) literalBytesFalse <;> simp_all
                  simpa [hE, this] using hrun)
              · refine ⟨b, o, i, n, rfl, hin, hn64, ?_, rfl⟩
                simp [hres, hr]
          · -- false head, bound fails
            have h2 : evalCond E0 m literalFalseCond = .ok false :=
              literal_falseCond_false_bound E0 m b o i n hp0 hei0 hen0 hblk hbound hi64 hn64 hi5 hlt
                h5 h102 hcellHead
            have h0 : evalCond E0 m literalNullCond = .ok false :=
              literal_nullCond_false_head E0 m b o i n hp0 hei0 hen0 hblk hbound hi64 hn64 hi5 hlt
                (by intro h; rw [h] at h102; exact absurd h102 (by decide)) hcellHead
            have h1 : evalCond E0 m literalTrueCond = .ok false :=
              literal_trueCond_false_head E0 m b o i n hp0 hei0 hen0 hblk hbound hi64 hn64 hi5 hlt
                (by intro h; rw [h] at h102; exact absurd h102 (by decide)) hcellHead
            have h1u : ∀ v : Val, evalCond (E0.update "r" v) m literalTrueCond = .ok false := by
              intro v
              exact literal_trueCond_false_head (E0.update "r" v) m b o i n
                (by rw [literal_update_r_p]; exact hp0)
                (by rw [literal_update_r_i]; exact hei0)
                (by rw [literal_update_r_n]; exact hen0)
                hblk hbound hi64 hn64 hi5 hlt
                (by intro h; rw [h] at h102; exact absurd h102 (by decide)) hcellHead
            have h2u : ∀ v : Val, evalCond (E0.update "r" v) m literalFalseCond = .ok false := by
              intro v
              exact literal_falseCond_false_bound (E0.update "r" v) m b o i n
                (by rw [literal_update_r_p]; exact hp0)
                (by rw [literal_update_r_i]; exact hei0)
                (by rw [literal_update_r_n]; exact hen0)
                hblk hbound hi64 hn64 hi5 hlt h5 h102 hcellHead
            have hrun := literal_run_body E m b o i n false false false
              hp hei hen hi5 hi64 h0 h1 h2 h1u h2u
            have hres : literalResult m b o i n = 0 := by
              have hN : literalReads m b (o + i) literalBytesNull = false := by
                apply literal_reads_false_of_head_ne hcellHead
                intro h; rw [h] at h102; exact absurd h102 (by decide)
              have hT : literalReads m b (o + i) literalBytesTrue = false := by
                apply literal_reads_false_of_head_ne hcellHead
                intro h; rw [h] at h102; exact absurd h102 (by decide)
              simp [literalResult, h5, hN, hT]
            refine ⟨.int 0, m, ?_, ?_⟩
            · exact literal_run_sound_init (by simpa [hE] using hrun)
            · refine ⟨b, o, i, n, rfl, hin, hn64, ?_, rfl⟩
              simp [hres]
        · -- other head
          have h0 : evalCond E0 m literalNullCond = .ok false :=
            literal_nullCond_false_head E0 m b o i n hp0 hei0 hen0 hblk hbound hi64 hn64 hi5 hlt
              (by intro h; exact h110 (by rw [h])) hcellHead
          have h1 : evalCond E0 m literalTrueCond = .ok false :=
            literal_trueCond_false_head E0 m b o i n hp0 hei0 hen0 hblk hbound hi64 hn64 hi5 hlt
              (by intro h; exact h116 (by rw [h])) hcellHead
          have h2 : evalCond E0 m literalFalseCond = .ok false :=
            literal_falseCond_false_head E0 m b o i n hp0 hei0 hen0 hblk hbound hi64 hn64 hi5 hlt
              (by intro h; exact h102 (by rw [h])) hcellHead
          have h1u : ∀ v : Val, evalCond (E0.update "r" v) m literalTrueCond = .ok false := by
            intro v
            exact literal_trueCond_false_head (E0.update "r" v) m b o i n
              (by rw [literal_update_r_p]; exact hp0)
              (by rw [literal_update_r_i]; exact hei0)
              (by rw [literal_update_r_n]; exact hen0)
              hblk hbound hi64 hn64 hi5 hlt
              (by intro h; exact h116 (by rw [h])) hcellHead
          have h2u : ∀ v : Val, evalCond (E0.update "r" v) m literalFalseCond = .ok false := by
            intro v
            exact literal_falseCond_false_head (E0.update "r" v) m b o i n
              (by rw [literal_update_r_p]; exact hp0)
              (by rw [literal_update_r_i]; exact hei0)
              (by rw [literal_update_r_n]; exact hen0)
              hblk hbound hi64 hn64 hi5 hlt
              (by intro h; exact h102 (by rw [h])) hcellHead
          have hrun := literal_run_body E m b o i n false false false
            hp hei hen hi5 hi64 h0 h1 h2 h1u h2u
          have hres := literal_result_other_head (n := n) hcellHead
            (by intro h; exact h110 h) (by intro h; exact h116 h) (by intro h; exact h102 h)
          refine ⟨.int 0, m, ?_, ?_⟩
          · exact literal_run_sound_init (by simpa [hE] using hrun)
          · refine ⟨b, o, i, n, rfl, hin, hn64, ?_, rfl⟩
            simp [hres]
  · -- not i < n
    have hnot : ¬ i < n := hlt
    have h0 : evalCond E0 m literalNullCond = .ok false :=
      literal_nullCond_false_norange E0 m i n hei0 hen0 hi64 hn64 hnot
    have h1 : evalCond E0 m literalTrueCond = .ok false :=
      literal_trueCond_false_norange E0 m i n hei0 hen0 hi64 hn64 hnot
    have h2 : evalCond E0 m literalFalseCond = .ok false :=
      literal_falseCond_false_norange E0 m i n hei0 hen0 hi64 hn64 hnot
    have h1u : ∀ v : Val, evalCond (E0.update "r" v) m literalTrueCond = .ok false := by
      intro v
      exact literal_trueCond_false_norange (E0.update "r" v) m i n
        (by rw [literal_update_r_i]; exact hei0)
        (by rw [literal_update_r_n]; exact hen0)
        hi64 hn64 hnot
    have h2u : ∀ v : Val, evalCond (E0.update "r" v) m literalFalseCond = .ok false := by
      intro v
      exact literal_falseCond_false_norange (E0.update "r" v) m i n
        (by rw [literal_update_r_i]; exact hei0)
        (by rw [literal_update_r_n]; exact hen0)
        hi64 hn64 hnot
    have hrun := literal_run_body E m b o i n false false false
      hp hei hen hi5 hi64 h0 h1 h2 h1u h2u
    have hres : literalResult m b o i n = 0 := by
      have h4 : ¬ i + 4 ≤ n := by omega
      have h5 : ¬ i + 5 ≤ n := by omega
      simp [literalResult, h4, h5]
    refine ⟨.int 0, m, ?_, ?_⟩
    · exact literal_run_sound_init (by simpa [hE] using hrun)
    · refine ⟨b, o, i, n, rfl, hin, hn64, ?_, rfl⟩
      simp [hres]


/-- A block holding exactly `bs` as bytes, then spaces. -/
def literalBufAlloc (bs : List UInt8) : Alloc where
  size := bs.length
  data := fun j => .byte (bs.getD j 32)
  writable := fun _ => true

/-- A heap with that block live as block `1`. -/
def literalBufMem (bs : List UInt8) : Mem where
  blocks := fun b => if b = 1 then some (literalBufAlloc bs) else none
  next := 2

/-- The contract is satisfiable: a buffer holding `null` at index `0` is
admitted and reaches a return of `4`. -/
theorem literal_witness :
    literalPre [.ptr 1 0, .int 0, .int 4] (literalBufMem literalBytesNull) ∧
    ∃ (v : Val) (m' : Mem),
      HaltsTo (initState literalFunc [.ptr 1 0, .int 0, .int 4]
        (literalBufMem literalBytesNull)) (.ret v m') ∧
      literalPost [.ptr 1 0, .int 0, .int 4] (literalBufMem literalBytesNull) v m' := by
  constructor
  · refine ⟨1, 0, 0, 4, rfl, by omega, by omega, by omega, ?_, ?_⟩
    · decide
    · intro k hk
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk' with rfl | rfl | rfl | rfl
      · exact ⟨110, by decide⟩
      · exact ⟨117, by decide⟩
      · exact ⟨108, by decide⟩
      · exact ⟨108, by decide⟩
  · refine ⟨.int 4, literalBufMem literalBytesNull, ?_, ?_⟩
    · exact run_sound (n := 12) (by rfl)
    · refine ⟨1, 0, 0, 4, rfl, by omega, by omega, ?_, rfl⟩
      decide


#guard (match run 12 (initState literalFunc [.ptr 1 0, .int 0, .int 4]
    (literalBufMem literalBytesNull)) with
  | some (.ret (.int 4) _) => true
  | _ => false)

#guard (match run 12 (initState literalFunc [.ptr 1 0, .int 0, .int 4]
    (literalBufMem literalBytesTrue)) with
  | some (.ret (.int 4) _) => true
  | _ => false)

#guard (match run 12 (initState literalFunc [.ptr 1 0, .int 0, .int 5]
    (literalBufMem literalBytesFalse)) with
  | some (.ret (.int 5) _) => true
  | _ => false)

#guard (match run 12 (initState literalFunc [.ptr 1 0, .int 0, .int 4]
    (literalBufMem [110, 117, 108, 120])) with
  | some (.ret (.int 0) _) => true
  | _ => false)

#print axioms literal_totalCorrect
#print axioms literal_witness
