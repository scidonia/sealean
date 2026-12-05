/-
Record emission: the packed 64-bit tape record, its kind/span codec, and the
`u64` store/load block that proves a caller buffer carries a token record.
-/

import Sealean.Contracts.Contract
import Sealean.Json.Contract

namespace Sealean.Examples

open Sealean
open Sealean.Contracts

/-! ## The packed record word and its codec -/

/-- The four-bit kind tag of a tape token kind. -/
def kindTag : Json.Kind → Nat
  | .openBracket => 0
  | .closeBracket => 1
  | .openBrace => 2
  | .closeBrace => 3
  | .comma => 4
  | .colon => 5
  | .null => 6
  | .boolTrue => 7
  | .boolFalse => 8
  | .number => 9
  | .string => 10

/-- The kind a four-bit tag denotes, where one does. -/
def kindOfTag? : Nat → Option Json.Kind
  | 0 => some .openBracket
  | 1 => some .closeBracket
  | 2 => some .openBrace
  | 3 => some .closeBrace
  | 4 => some .comma
  | 5 => some .colon
  | 6 => some .null
  | 7 => some .boolTrue
  | 8 => some .boolFalse
  | 9 => some .number
  | 10 => some .string
  | _ => none

/-- A record word: the kind tag in the low four bits, the start span in the
next thirty, and the stop span in the top thirty. -/
def encodeRecord (k : Json.Kind) (start stop : Nat) : Nat :=
  kindTag k + start * 2 ^ 4 + stop * 2 ^ 34

/-- Decode a record word to its token, or `none` when the tag is outside the
vocabulary. -/
def decodeRecord (w : Nat) : Option Json.Token :=
  (kindOfTag? (w % 2 ^ 4)).map fun k =>
    ({ kind := k, start := (w / 2 ^ 4) % 2 ^ 30, stop := w / 2 ^ 34 } : Json.Token)

/-! ## The `u64` chunk round trip -/

/-- The little-endian bytes of `x`, zero-extended to `n` bytes. -/
def encList (n : Nat) (x : Int) : List MemVal :=
  (List.range n).map fun i => MemVal.byte (UInt8.ofNat ((x / ((256 : Int) ^ i)) % 256).toNat)

/-- A little-endian byte of a nonnegative word carries that byte's value. -/
theorem byte_val (x : Int) (h0 : 0 ≤ x) :
    ((UInt8.ofNat ((x % 256).toNat)).toNat : Int) = x % 256 := by
  rw [UInt8.toNat_ofNat']
  have hm : (x % 256).toNat % 256 = (x % 256).toNat := by
    apply Nat.mod_eq_of_lt
    have h1 : 0 ≤ x % 256 := Int.emod_nonneg x (by decide)
    have h2 : x % 256 < 256 := Int.emod_lt_of_pos x (by decide)
    omega
  rw [hm, Int.toNat_of_nonneg (Int.emod_nonneg x (by decide))]

/-- Reading back the little-endian bytes of a word below `256 ^ n` returns it. -/
theorem dec_enc_aux (n : Nat) {x : Int} (h0 : 0 ≤ x) (hlt : x < (256 : Int) ^ n) :
    Chunk.decodeBytes (encList n x) = some x := by
  induction n generalizing x with
  | zero =>
      simp [encList, Chunk.decodeBytes] at hlt ⊢
      omega
  | succ n ih =>
      have hpow : (256 : Int) ^ (n + 1) = (256 : Int) ^ n * 256 := Int.pow_succ 256 n
      have hx0 : 0 ≤ x / 256 := Int.ediv_nonneg h0 (by decide)
      have hxlt : x / 256 < (256 : Int) ^ n := by
        by_cases hlt' : x / 256 < (256 : Int) ^ n
        · exact hlt'
        · exfalso
          have hge' : (256 : Int) ^ n ≤ x / 256 := by omega
          have hmul := Int.mul_le_mul_of_nonneg_right hge' (show (0:Int) ≤ 256 by decide)
          have hle : 256 * (x / 256) ≤ x := Int.mul_ediv_self_le (x := x) (by decide : (256:Int) ≠ 0)
          rw [hpow] at hlt
          rw [Int.mul_comm] at hmul
          omega
      have htail : List.map (fun i => MemVal.byte (UInt8.ofNat ((x / ((256 : Int) ^ i)) % 256).toNat))
            (List.map Nat.succ (List.range n)) = encList n (x / 256) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro j _
        simp only [Function.comp]
        congr 1
        rw [Int.pow_succ]
        rw [Int.ediv_ediv_of_nonneg (by decide : (0:Int) ≤ 256)]
        congr 1
        rw [Int.mul_comm]
      rw [encList, List.range_succ_eq_map, List.map_cons, htail]
      simp only [Chunk.decodeBytes]
      rw [ih hx0 hxlt]
      simp only [Option.map_some]
      have hb : ((UInt8.ofNat ((x / ((256:Int) ^ 0)) % 256).toNat).toNat : Int) = x % 256 := by
        simpa using byte_val x h0
      rw [hb]
      rw [Int.emod_add_mul_ediv]

theorem decode_encode_u64 (w : Int) (h0 : 0 ≤ w) (h1 : w < 2 ^ 64) :
    Chunk.decode .u64 (Chunk.encode .u64 (.int w)) = .int w := by
  have h : Chunk.decodeBytes (encList 8 w) = some w := by
    have := dec_enc_aux 8 (x := w) h0 (by simpa using h1)
    simpa [encList, Chunk.encodeInt] using this
  have henc : Chunk.encode .u64 (.int w) = encList 8 w := by
    simp [Chunk.encode, Chunk.encodeInt, Chunk.size, encList]
  rw [henc]
  simp [Chunk.decode, h, Chunk.interpret, Chunk.signed, Val.normalize]
  exact Int.emod_eq_of_lt h0 h1

/-! ## The `u64` store and its named heap -/

/-- The heap a `u64` store of `w` at `(b, o)` produces, given the block it
writes into. -/
def storedU64 (m : Mem) (blk : Alloc) (b : Block) (o : Offset) (w : Int) : Mem :=
  { m with blocks := fun x =>
      if x = b then some (blk.writeRange o (Chunk.encode .u64 (.int w))) else m.blocks x }

/-- A `u64` store succeeds exactly when the range is in bounds, aligned and
writable, and produces `storedU64`. -/
theorem storeU64_eq_stored {m : Mem} {blk : Alloc} {b : Block} {o : Offset} {w : Int}
    (hblk : m.blocks b = some blk) (hb : o + 8 ≤ blk.size) (hal : o % 8 = 0)
    (hw : blk.canWrite o 8 = true) :
    m.store .u64 b o (.int w) = .ok (storedU64 m blk b o w) := by
  have hnot : ¬ o + 8 > blk.size := Nat.not_lt.mpr hb
  have hmod : ¬ o % 8 ≠ 0 := by simpa using hal
  simp [Mem.store, storedU64, hblk, hnot, hmod, hw, Chunk.align]

/-! ## Tag and word bounds -/

theorem kindTag_lt (k : Json.Kind) : kindTag k < 16 := by
  cases k <;> decide

/-- Factoring the two span contributions by their common low four bits. -/
theorem mul16_form (start stop : Nat) :
    16 * (start + 2 ^ 30 * stop) = 16 * start + 2 ^ 34 * stop := by
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 16 (2 ^ 30), Nat.mul_assoc]

/-- `encodeRecord` as a tag plus sixteen times the packed spans. -/
theorem encodeRecord_form (k : Json.Kind) (start stop : Nat) :
    encodeRecord k start stop = kindTag k + 16 * (start + 2 ^ 30 * stop) := by
  unfold encodeRecord
  have h1 : start * 2 ^ 4 = 16 * start := by
    rw [show (2:Nat) ^ 4 = 16 from rfl, Nat.mul_comm start 16]
  have h2 : stop * 2 ^ 34 = 2 ^ 34 * stop := Nat.mul_comm _ _
  rw [h1, h2, mul16_form]
  omega

theorem encodeRecord_lt (k : Json.Kind) {start stop : Nat}
    (hs : start < 2 ^ 30) (ht : stop < 2 ^ 30) :
    encodeRecord k start stop < 2 ^ 64 := by
  rw [encodeRecord_form]
  have hk : kindTag k < 16 := kindTag_lt k
  have hstop : stop ≤ 2 ^ 30 - 1 := by omega
  have hstart : start ≤ 2 ^ 30 - 1 := by omega
  have hm : 2 ^ 30 * stop ≤ 2 ^ 30 * (2 ^ 30 - 1) := Nat.mul_le_mul_left _ hstop
  omega

/-! ## The record round trip -/

theorem kindOfTag?_kindTag (k : Json.Kind) : kindOfTag? (kindTag k) = some k := by
  cases k <;> rfl

/-- The low four bits of an encoded record are its kind tag. -/
theorem encodeRecord_mod (k : Json.Kind) (start stop : Nat) :
    encodeRecord k start stop % 16 = kindTag k := by
  rw [encodeRecord_form, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (kindTag_lt k)

/-- Shifting an encoded record down four bits leaves the packed spans. -/
theorem encodeRecord_div (k : Json.Kind) (start stop : Nat) :
    encodeRecord k start stop / 16 = start + 2 ^ 30 * stop := by
  rw [encodeRecord_form, Nat.add_mul_div_left (H := by decide)]
  rw [Nat.div_eq_of_lt (kindTag_lt k), Nat.zero_add]

/-- Shifting an encoded record down 34 bits leaves its stop span. -/
theorem encodeRecord_stop (k : Json.Kind) {start stop : Nat} (hs : start < 2 ^ 30) :
    encodeRecord k start stop / 2 ^ 34 = stop := by
  rw [encodeRecord_form, mul16_form, ← Nat.add_assoc]
  have hx : kindTag k + 16 * start < 2 ^ 34 := by
    have hk : kindTag k < 16 := kindTag_lt k
    have hstart : start ≤ 2 ^ 30 - 1 := by omega
    omega
  rw [Nat.add_mul_div_left (H := by decide)]
  rw [Nat.div_eq_of_lt hx, Nat.zero_add]

theorem decodeRecord_encodeRecord (k : Json.Kind) {start stop : Nat}
    (hs : start < 2 ^ 30) (ht : stop < 2 ^ 30) :
    decodeRecord (encodeRecord k start stop) = some ⟨k, start, stop⟩ := by
  unfold decodeRecord
  rw [encodeRecord_mod, kindOfTag?_kindTag]
  simp only [Option.map_some]
  rw [encodeRecord_div]
  rw [Nat.add_mul_mod_self_left]
  rw [Nat.mod_eq_of_lt hs]
  rw [encodeRecord_stop k hs]

/-! ## The store's frame over cells -/

theorem storedU64_cell_other {m : Mem} {blk : Alloc} {b b' : Block} {o j : Offset} {w : Int}
    (hne : b' ≠ b) :
    (storedU64 m blk b o w).cell? b' j = m.cell? b' j := by
  simp [storedU64, Mem.cell?, hne]

theorem storedU64_cell_same_out {m : Mem} {blk : Alloc} {b : Block} {o j : Offset} {w : Int}
    (hblk : m.blocks b = some blk) (hj : ¬ (o ≤ j ∧ j < o + 8)) :
    (storedU64 m blk b o w).cell? b j = m.cell? b j := by
  have hlen : (Chunk.encode .u64 (.int w)).length = 8 := by simp [Chunk.encode, Chunk.encodeInt]
  have hout : ¬ (o ≤ j ∧ j < o + (Chunk.encode .u64 (.int w)).length) := by simpa [hlen] using hj
  simp [storedU64, Mem.cell?, hblk, Alloc.writeRange_size, Alloc.writeRange_out, hout]

/-! ## Reading the stored word back -/

theorem storedU64_load {m : Mem} {blk : Alloc} {b : Block} {o : Offset} {w : Int}
    (hblk : m.blocks b = some blk) (hb : o + 8 ≤ blk.size) (hal : o % 8 = 0)
    (h0 : 0 ≤ w) (h1 : w < 2 ^ 64) :
    (storedU64 m blk b o w).load .u64 b o = .ok (.int w) := by
  have hany : (encList 8 w).any (fun cell => cell == MemVal.undef) = false := by
    simp [encList, memval_byte_beq_undef]
  have hcells : (List.range 8).map (fun i =>
      (blk.writeRange o (Chunk.encodeInt .u64 w)).data (o + i)) = encList 8 w := by
    apply List.map_congr_left
    intro i hi
    have hi8 : i < 8 := by simpa using hi
    have hlenE : (Chunk.encodeInt .u64 w).length = 8 := by simp [Chunk.encodeInt]
    rw [Alloc.writeRange_at blk o _ (by rw [hlenE]; exact hi8)]
    have hget : (Chunk.encodeInt .u64 w).getD i .undef
        = MemVal.byte (UInt8.ofNat ((w / ((256:Int) ^ i)) % 256).toNat) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlenE]; exact hi8)]
      simp [Chunk.encodeInt]
    rw [hget]
  have hany' : ((List.range 8).map (fun i =>
      (blk.writeRange o (Chunk.encodeInt .u64 w)).data (o + i))).any
        (fun c => c == MemVal.undef) = false := by
    rw [hcells, hany]
  have hany_range : (List.range 8).any (fun x =>
      ((blk.writeRange o (Chunk.encodeInt .u64 w)).data (o + x) == MemVal.undef)) = false := by
    change (List.range 8).any ((fun c => c == MemVal.undef) ∘
      (fun x => (blk.writeRange o (Chunk.encodeInt .u64 w)).data (o + x))) = false
    rw [← List.any_map]
    exact hany'
  have hnot : ¬ blk.size < o + 8 := Nat.not_lt.mpr hb
  have hcond : ¬ ∃ x, x < 8 ∧
      ((blk.writeRange o (Chunk.encodeInt .u64 w)).data (o + x) == MemVal.undef) = true := by
    rintro ⟨x, hx, hpx⟩
    have htrue : (List.range 8).any (fun x =>
        ((blk.writeRange o (Chunk.encodeInt .u64 w)).data (o + x) == MemVal.undef)) = true := by
      rw [List.any_eq_true]
      exact ⟨x, List.mem_range.mpr hx, hpx⟩
    rw [htrue] at hany_range
    exact Bool.noConfusion hany_range
  simp [storedU64, Mem.load, Alloc.writeRange_size, hnot, hal, Chunk.size, Chunk.align, Chunk.encode]
  split
  next h => exact absurd h hcond
  congr 1
  have henc : Chunk.encode .u64 (.int w) = encList 8 w := by
    simp [Chunk.encode, Chunk.encodeInt, Chunk.size, encList]
  rw [hcells, ← henc]
  exact decode_encode_u64 w h0 h1

/-! ## `emit_record` and its contract -/

/-- `void emit_record(uint64_t *out, size_t n, uint64_t rec) { out[n] = rec; }` -/
def emitRecordFunc : Func where
  name := "emit_record"
  params :=
    [{ name := "out", ty := .ptr .u64 },
     { name := "n", ty := .u64 },
     { name := "rec", ty := .u64 }]
  ret := .void
  body :=
    .seq
      (.assign (.index (.var "out" (.ptr .u64)) (.var "n" .u64) .u64)
        (.var "rec" .u64))
      (.ret none)

/-- `out[n]` is a live, writable, aligned `u64` and `rec` encodes the token the
caller means to emit. -/
def emitRecordPre (args : List Val) (m : Mem) : Prop :=
  ∃ (b : Block) (o : Offset) (n : Nat) (k : Json.Kind) (start stop : Nat),
    args = [.ptr b o, .int n, .int (encodeRecord k start stop)] ∧
    start < 2 ^ 30 ∧ stop < 2 ^ 30 ∧ n < 2 ^ 64 ∧
    m.inBounds b (o + 8 * n) 8 = true ∧
    m.writable b (o + 8 * n) 8 = true ∧
    (o + 8 * n) % 8 = 0

/-- The record word is at `out[n]`, reads back through the `u64` chunk, decodes
to the token, and no other cell changes. -/
def emitRecordPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ (b : Block) (o : Offset) (n : Nat) (k : Json.Kind) (start stop : Nat) (w : Int),
    args = [.ptr b o, .int n, .int (encodeRecord k start stop)] ∧
    v = .undef ∧
    m'.load .u64 b (o + 8 * n) = .ok (.int w) ∧
    decodeRecord w.toNat = some ⟨k, start, stop⟩ ∧
    (∀ b' j, b' ≠ b → m'.cell? b' j = m.cell? b' j) ∧
    (∀ j, ¬ (o + 8 * n ≤ j ∧ j < o + 8 * n + 8) → m'.cell? b j = m.cell? b j)

/-- The contract of `emit_record`. -/
def emitRecordContract : Contract where
  pre := emitRecordPre
  post := emitRecordPost

/-- Every admitted call reaches a return satisfying the postcondition. -/
theorem emitRecord_totalCorrect :
    SatisfiesTotal emitRecordFunc emitRecordContract := by
  intro args m hpre
  rcases hpre with ⟨b, o, n, k, start, stop, hargs, hstart, hstop, hn64, hin, hwr, hal⟩
  subst hargs
  cases hblk : m.blocks b with
  | none => simp [Mem.inBounds, hblk] at hin
  | some blk =>
      simp [Mem.inBounds, hblk] at hin
      simp [Mem.writable, hblk] at hwr
      let env : Env := bindArgs emitRecordFunc.params
        [.ptr b o, .int (n : Int), .int (encodeRecord k start stop : Int)]
      let off : Offset := o + 8 * n
      let word : Int := (encodeRecord k start stop : Int)
      let m' : Mem := storedU64 m blk b off word
      have henv0 : env "out" = some (.ptr b o) := by simp [env, bindArgs, emitRecordFunc]
      have henv1 : env "n" = some (.int (n : Int)) := by simp [env, bindArgs, emitRecordFunc]
      have henv2 : env "rec" = some (.int word) := by
        simp [env, bindArgs, emitRecordFunc, word]
      have hvarR : evalExpr env m (.var "rec" .u64) = .ok (.int word) := by
        simp [evalExpr, henv2]
      have hvarO : evalExpr env m (.var "out" (.ptr .u64)) = .ok (.ptr b o) := by
        simp [evalExpr, henv0]
      have hvarN : evalExpr env m (.var "n" .u64) = .ok (.int (n : Int)) := by
        simp [evalExpr, henv1]
      have hint : Ty.interpret .u64 (n : Int) = (n : Int) := by
        simp [Ty.interpret, Ty.isSigned, Val.normalize]
        show (n : Int) % 2 ^ 64 = (n : Int)
        exact Int.emod_eq_of_lt (Int.natCast_nonneg n) (by exact_mod_cast hn64)
      have hoff : off = o + n * Ty.sizeOf .u64 := by
        simp only [off, Ty.sizeOf]
        rw [Nat.mul_comm n 8]
      have hin' : o + n * Ty.sizeOf .u64 ≤ blk.size := by
        rw [show Ty.sizeOf .u64 = 8 from rfl]
        rw [Nat.mul_comm n 8]
        exact Nat.le_trans (Nat.le_add_right _ 8) hin
      have haddr : evalAddr env m (.index (.var "out" (.ptr .u64)) (.var "n" .u64) .u64)
          = .ok (b, off) := by
        have := evalAddr_index_scale env m (.var "out" (.ptr .u64)) (.var "n" .u64) .u64
          b o n blk hvarO hvarN hint hblk hin'
        simpa [off, Ty.sizeOf, Nat.mul_comm n 8] using this
      have hb8 : off + 8 ≤ blk.size := by simpa [off] using hin
      have ha8 : off % 8 = 0 := by simpa [off] using hal
      have hcan : blk.canWrite off 8 = true := by simpa [Mem.writable, hblk, off] using hwr
      have hstore : storeLValue env m (.index (.var "out" (.ptr .u64)) (.var "n" .u64) .u64)
          (.int word) = .ok m' := by
        simp [storeLValue, haddr, LValue.ty, Chunk.ofTy?, m', storedU64,
          storeU64_eq_stored hblk hb8 ha8 hcan]
      have h1 : Step ⟨env, m,
            .seq (.assign (.index (.var "out" (.ptr .u64)) (.var "n" .u64) .u64)
              (.var "rec" .u64)) (.ret none), .stop⟩
          (.step ⟨env, m,
            .assign (.index (.var "out" (.ptr .u64)) (.var "n" .u64) .u64) (.var "rec" .u64),
            .seq (.ret none) .stop⟩) := Step.seq
      have h2 : Step ⟨env, m,
            .assign (.index (.var "out" (.ptr .u64)) (.var "n" .u64) .u64) (.var "rec" .u64),
            .seq (.ret none) .stop⟩
          (.step ⟨env, m', .ret none, .stop⟩) :=
        Step.assignHeap (he := hvarR) (hs := hstore) (h := Resume.seq ..)
      have h3 : Step ⟨env, m', .ret none, .stop⟩ (.ret .undef m') := Step.retNone
      refine ⟨.undef, m', ?_, ?_⟩
      · exact HaltsTo.step h1 (HaltsTo.step h2 (HaltsTo.ret h3))
      · refine ⟨b, o, n, k, start, stop, word, rfl, rfl, ?_, ?_, ?_, ?_⟩
        · exact storedU64_load (m := m) (blk := blk) (b := b) (o := off) (w := word)
            hblk hb8 ha8 (by simp only [word]; exact Int.natCast_nonneg _)
            (by simp only [word]; exact_mod_cast encodeRecord_lt k hstart hstop)
        · have htoNat : word.toNat = encodeRecord k start stop := by
            simp [word]
          rw [htoNat]
          exact decodeRecord_encodeRecord k hstart hstop
        · intro b' j hne
          exact storedU64_cell_other (m := m) (blk := blk) (o := off) (w := word) hne
        · intro j hj
          exact storedU64_cell_same_out (m := m) (blk := blk) (o := off) (w := word) hblk
            (by simpa [off] using hj)

/-! ## Non-triviality witnesses -/

example : decodeRecord 0 = some ⟨Json.Kind.openBracket, 0, 0⟩ := by decide

example : encodeRecord .comma 0 0 = 4 := by decide

example : encodeRecord Json.Kind.string (2 ^ 30 - 1) (2 ^ 30 - 1) < 2 ^ 64 := by decide

example : decodeRecord (encodeRecord .number 5 9) = some ⟨Json.Kind.number, 5, 9⟩ := by decide

example : Chunk.decode .u64 (Chunk.encode .u64 (.int 42)) = .int 42 := by decide

example : ({ blocks := fun x => if x = 1 then some (Alloc.fresh 16) else none, next := 2 } : Mem).store .u64 1 0 (.int 7)
    = .ok (storedU64 { blocks := fun x => if x = 1 then some (Alloc.fresh 16) else none, next := 2 } (Alloc.fresh 16) 1 0 7) :=
  storeU64_eq_stored rfl (by decide) (by decide) (by decide)

example : (storedU64 { blocks := fun x => if x = 1 then some (Alloc.fresh 16) else none, next := 2 } (Alloc.fresh 16) 1 0 7).load .u64 1 0 = .ok (.int 7) :=
  storedU64_load rfl (by decide) (by decide) (by decide) (by decide)

example : (storedU64 { blocks := fun x => if x = 1 then some (Alloc.fresh 16) else none, next := 2 } (Alloc.fresh 16) 1 0 7).cell? 2 0
    = ({ blocks := fun x => if x = 1 then some (Alloc.fresh 16) else none, next := 2 } : Mem).cell? 2 0 :=
  storedU64_cell_other (by decide)

example : (storedU64 { blocks := fun x => if x = 1 then some (Alloc.fresh 16) else none, next := 2 } (Alloc.fresh 16) 1 0 7).cell? 1 8
    = ({ blocks := fun x => if x = 1 then some (Alloc.fresh 16) else none, next := 2 } : Mem).cell? 1 8 :=
  storedU64_cell_same_out rfl (by decide)

example : emitRecordPre [.ptr 1 0, .int 0, .int (encodeRecord .number 5 9)]
    ({ blocks := fun x => if x = 1 then some (Alloc.fresh 16) else none, next := 2 } : Mem) :=
  ⟨1, 0, 0, .number, 5, 9, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

#print axioms Sealean.Examples.kindTag_lt
#print axioms Sealean.Examples.encodeRecord_lt
#print axioms Sealean.Examples.kindOfTag?_kindTag
#print axioms Sealean.Examples.decodeRecord_encodeRecord
#print axioms Sealean.Examples.decode_encode_u64
#print axioms Sealean.Examples.storeU64_eq_stored
#print axioms Sealean.Examples.storedU64_load
#print axioms Sealean.Examples.storedU64_cell_other
#print axioms Sealean.Examples.storedU64_cell_same_out
#print axioms Sealean.Examples.emitRecord_totalCorrect

end Sealean.Examples
