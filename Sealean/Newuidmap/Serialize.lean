/-
The serialized text of a `newuidmap` mapping request.

`write_mapping` builds a text of one `"%lu %lu %lu\n"` row per `struct map_range`
and hands the buffer to `write_full`. This module models that text as a byte list:
an encoder `encode`, an independent byte-level decoder `decode`, the round trip
between them, the per-row and whole-text length arithmetic against
`ULONG_DIGITS`/`bufsize`, and the formatting loop that carries the position and
the emitted bytes.
-/

import Sealean.Newuidmap.Policy
import Init.Data.Nat.ToString
import Init.Data.Nat.Lemmas
import Init.Data.Char.Lemmas
import Init.Data.UInt.Lemmas
import Init.Data.List.Lemmas
import Init.Omega

namespace Sealean.Newuidmap

/-- C `ULONG_DIGITS` for a 64-bit `unsigned long`: `((WIDTHOF(unsigned long) + 9) / 10) * 3`. -/
def ulongDigits : Nat := ((64 + 9) / 10) * 3

/-- C `bufsize = (ULONG_DIGITS + 1) * 3 * ranges + 1`. -/
def bufsize (ranges : Nat) : Nat := (ulongDigits + 1) * 3 * ranges + 1

/-- One decimal digit character as the byte the pinned profile writes for it (ASCII `0x30`-`0x39`). -/
def digitByte (c : Char) : UInt8 := UInt8.ofNat c.toNat

/-- The canonical unsigned decimal bytes of `n`, most significant first (`%lu`). -/
def digitBytes (n : Nat) : List UInt8 := (Nat.toDigits 10 n).map digitByte

/-- The number of decimal digits `%lu` writes for `n`. -/
def digitCount (n : Nat) : Nat := (Nat.toDigits 10 n).length

/-- One request row exactly as the loop appends it: `"%lu %lu %lu\n"` of `upper`, `lower`, `count`. -/
def encodeRow (r : CMapRange) : List UInt8 :=
  digitBytes r.upper ++ [32] ++ digitBytes r.lower ++ [32] ++ digitBytes r.count ++ [10]

/-- The byte length of one row. -/
def encodeRowLen (r : CMapRange) : Nat :=
  digitCount r.upper + 1 + digitCount r.lower + 1 + digitCount r.count + 1

/-- The whole text: the rows in list order. -/
def encode : List CMapRange → List UInt8
  | [] => []
  | r :: rs => encodeRow r ++ encode rs

/-- Byte class test for a decimal digit. -/
def isDigitByte (b : UInt8) : Bool := decide (48 ≤ b.toNat ∧ b.toNat < 58)

/-- Place value of a digit byte; only meaningful where `isDigitByte` holds. -/
def digitValue (b : UInt8) : Nat := b.toNat - 48

/-- Numeric value of a digit byte list (proof device for the decoder's own lemmas). -/
def bytesValue : List UInt8 → Nat
  | [] => 0
  | b :: bs => (b.toNat - 48) * 10 ^ bs.length + bytesValue bs

/-- Consume a digit run; stop at the first non-digit and return it as the remainder. -/
def digitsRun : List UInt8 → Nat → Nat × List UInt8
  | [], acc => (acc, [])
  | b :: bs, acc =>
      if isDigitByte b then digitsRun bs (10 * acc + digitValue b) else (acc, b :: bs)

/-- One decimal field: a nonempty digit run. -/
def parseField : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: bs => if isDigitByte b then some (digitsRun (b :: bs) 0) else none

/-- Consume exactly the byte `b`. -/
def expectByte (b : UInt8) : List UInt8 → Option (List UInt8)
  | [] => none
  | b' :: bs' => if b' = b then some bs' else none

/-- One row: `upper` space `lower` space `count` newline. -/
def parseRow (bs : List UInt8) : Option (CMapRange × List UInt8) :=
  match parseField bs with
  | none => none
  | some (u, r1) =>
    match expectByte 32 r1 with
    | none => none
    | some r1' =>
      match parseField r1' with
      | none => none
      | some (l, r2) =>
        match expectByte 32 r2 with
        | none => none
        | some r2' =>
          match parseField r2' with
          | none => none
          | some (c, r3) =>
            match expectByte 10 r3 with
            | none => none
            | some r3' => some (⟨u, l, c⟩, r3')

/-- One row per fuel unit; fuel is the remaining byte count. -/
def decodeRowsAux : Nat → List UInt8 → Option (List CMapRange)
  | 0, [] => some []
  | 0, _ :: _ => none
  | _ + 1, [] => some []
  | n + 1, b :: bs =>
      match parseRow (b :: bs) with
      | none => none
      | some (r, rest) => (decodeRowsAux n rest).map (fun rs => r :: rs)

/-- The decoder, independent of the encoder. -/
def decode (bs : List UInt8) : Option (List CMapRange) := decodeRowsAux bs.length bs

/-- One `seprintf` step: succeeds exactly when the row plus its NUL fits before `limit`. -/
def seprintfStep (pos limit : Nat) (r : CMapRange) : Option Nat :=
  if pos + (encodeRow r).length < limit then some (pos + (encodeRow r).length) else none

/-- The formatting loop: one `seprintf` step per row, accumulating position and emitted bytes. -/
def loopEncode (pos limit : Nat) : List CMapRange → Option (Nat × List UInt8)
  | [] => some (pos, [])
  | r :: rs =>
      match seprintfStep pos limit r with
      | none => none
      | some pos' =>
          match loopEncode pos' limit rs with
          | none => none
          | some (q, bs) => some (q, encodeRow r ++ bs)

/-- The `unsigned long` value bound of the pinned LP64 profile. -/
def ULongBounded (r : CMapRange) : Prop := r.upper < 2 ^ 64 ∧ r.lower < 2 ^ 64 ∧ r.count < 2 ^ 64
attribute [reducible] ULongBounded

/-- Every row of the request is an `unsigned long` triple. -/
def RowsBounded (rows : List CMapRange) : Prop := ∀ r ∈ rows, ULongBounded r
attribute [reducible] RowsBounded

/-- Exchange the two decimal columns of a row (`upper` and `lower`). -/
def CMapRange.swap (r : CMapRange) : CMapRange := ⟨r.lower, r.upper, r.count⟩

/-- Two rows with pairwise distinct fields, the second using the LP64 maximum. -/
def sampleRows : List CMapRange :=
  [ { upper := 0, lower := 1000, count := 1 },
    { upper := 2 ^ 32, lower := 2 ^ 64 - 1, count := 65536 } ]

/-- The exact bytes the loop appends for `sampleRows` (`"0 1000 1\n4294967296 18446744073709551615 65536\n"`). -/
def sampleBytes : List UInt8 :=
  [48, 32, 49, 48, 48, 48, 32, 49, 10,
   52, 50, 57, 52, 57, 54, 55, 50, 57, 54, 32,
   49, 56, 52, 52, 54, 55, 52, 52, 48, 55, 51, 55, 48, 57, 53, 53, 49, 54, 49, 53, 32,
   54, 53, 53, 51, 54, 10]

theorem ulongDigits_eq : ulongDigits = 21 := by decide

theorem bufsize_eq (ranges : Nat) : bufsize ranges = 66 * ranges + 1 := by
  unfold bufsize
  rw [ulongDigits_eq]

theorem digitByte_toNat {c : Char} (h : c.isDigit) : (digitByte c).toNat = c.toNat := by
  have hb := Char.isDigit_iff_toNat.mp h
  have h0 : '0'.toNat = 48 := by decide
  have h9 : '9'.toNat = 57 := by decide
  rw [digitByte, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem isDigitByte_digitByte {c : Char} (h : c.isDigit) : isDigitByte (digitByte c) = true := by
  have hb := Char.isDigit_iff_toNat.mp h
  have h0 : '0'.toNat = 48 := by decide
  have h9 : '9'.toNat = 57 := by decide
  rw [isDigitByte, digitByte_toNat h, decide_eq_true_iff]
  omega

theorem digitValue_digitByte {c : Char} (h : c.isDigit) : digitValue (digitByte c) = c.toNat - 48 := by
  rw [digitValue, digitByte_toNat h]

theorem digitBytes_all_digits (n : Nat) : ∀ b ∈ digitBytes n, isDigitByte b = true := by
  intro b hb
  simp only [digitBytes, List.mem_map] at hb
  obtain ⟨c, hc, rfl⟩ := hb
  exact isDigitByte_digitByte (Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) hc)

theorem digitCount_pos (n : Nat) : 0 < digitCount n := by
  simpa [digitCount] using Nat.length_toDigits_pos (b := 10) (n := n)

theorem two_pow_64_le_ten_pow_20 : 2 ^ 64 ≤ 10 ^ 20 := by decide

theorem digitCount_le_twenty {n : Nat} (h : n < 2 ^ 64) : digitCount n ≤ 20 := by
  have key : (Nat.toDigits 10 n).length ≤ 20 ↔ n < 10 ^ 20 :=
    Nat.length_toDigits_le_iff (b := 10) (n := n) (k := 20) (by decide) (by decide)
  rw [digitCount, key]
  exact Nat.lt_of_lt_of_le h two_pow_64_le_ten_pow_20

theorem digitCount_le_ulongDigits {n : Nat} (h : n < 2 ^ 64) : digitCount n ≤ ulongDigits := by
  have h1 := digitCount_le_twenty h
  rw [ulongDigits_eq]
  omega

theorem encodeRow_length (r : CMapRange) : (encodeRow r).length = encodeRowLen r := by
  simp [encodeRow, encodeRowLen, digitBytes, digitCount]
  omega

theorem encodeRow_length_pos (r : CMapRange) : 0 < (encodeRow r).length := by
  rw [encodeRow_length]
  unfold encodeRowLen
  have h := digitCount_pos r.upper
  omega

theorem encode_length (rows : List CMapRange) : (encode rows).length = (rows.map encodeRowLen).sum := by
  induction rows with
  | nil => simp [encode]
  | cons r rs ih =>
    have hstep : (encode (r :: rs)).length = (encodeRow r).length + (encode rs).length := by
      simp [encode]
    rw [hstep, encodeRow_length, ih]
    simp

theorem encodeRow_length_le {r : CMapRange} (h : ULongBounded r) : (encodeRow r).length ≤ 66 := by
  have h1 : r.upper < 2 ^ 64 := h.1
  have h2 : r.lower < 2 ^ 64 := h.2.1
  have h3 : r.count < 2 ^ 64 := h.2.2
  have e1 := digitCount_le_ulongDigits h1
  have e2 := digitCount_le_ulongDigits h2
  have e3 := digitCount_le_ulongDigits h3
  rw [ulongDigits_eq] at e1 e2 e3
  rw [encodeRow_length]
  unfold encodeRowLen
  omega

theorem encode_length_le {rows : List CMapRange} (h : RowsBounded rows) :
    (encode rows).length ≤ 66 * rows.length := by
  induction rows with
  | nil => simp [encode]
  | cons r rs ih =>
    have hr : ULongBounded r := h r (by simp)
    have hsub : RowsBounded rs := fun x hx => h x (by simp [hx])
    have h1 := encodeRow_length_le hr
    have h2 := ih hsub
    have hstep : (encode (r :: rs)).length = (encodeRow r).length + (encode rs).length := by
      simp [encode]
    rw [hstep]
    simp only [List.length_cons]
    omega

theorem encode_length_add_one_le_bufsize {rows : List CMapRange} (h : RowsBounded rows) :
    (encode rows).length + 1 ≤ bufsize rows.length := by
  have h1 := encode_length_le h
  rw [bufsize_eq]
  omega

theorem encode_length_lt_bufsize {rows : List CMapRange} (h : RowsBounded rows) :
    (encode rows).length < bufsize rows.length := by
  have h1 := encode_length_add_one_le_bufsize h
  omega

/-- The Horner step of a decimal digit run: prepending one digit to a left fold. -/
private theorem ten_pow_succ_mul (n a d v : Nat) :
    10 ^ n * (10 * a + d) + v = 10 ^ (n + 1) * a + (d * 10 ^ n + v) := by
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (10 ^ n) d, Nat.add_assoc]

theorem bytesValue_map_digitByte {l : List Char} (h : ∀ c ∈ l, c.isDigit) :
    bytesValue (l.map digitByte) = Nat.ofDigitChars 10 l 0 := by
  induction l with
  | nil => simp [bytesValue, Nat.ofDigitChars]
  | cons c cs ih =>
    have hc : c.isDigit := h c (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, x.isDigit := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h0 : (10 : Nat) * 0 + (c.toNat - '0'.toNat) = c.toNat - 48 := by
      have hz : '0'.toNat = 48 := by decide
      omega
    have hZ : Nat.ofDigitChars 10 cs (c.toNat - 48) =
        10 ^ cs.length * (c.toNat - 48) + Nat.ofDigitChars 10 cs 0 :=
      Nat.ofDigitChars_eq_ofDigitChars_zero
    simp only [List.map_cons, bytesValue, digitByte_toNat hc, List.length_map, ih hcs,
      Nat.ofDigitChars_cons]
    rw [h0, hZ, Nat.mul_comm (10 ^ cs.length) (c.toNat - 48)]

theorem bytesValue_digitBytes (n : Nat) : bytesValue (digitBytes n) = n := by
  rw [digitBytes,
    bytesValue_map_digitByte
      (fun c hc => Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) hc)]
  exact Nat.ofDigitChars_ten_toDigits

theorem digitsRun_digits {l : List UInt8} {acc : Nat} (h : ∀ b ∈ l, isDigitByte b = true) :
    digitsRun l acc = (10 ^ l.length * acc + bytesValue l, []) := by
  induction l generalizing acc with
  | nil => simp [digitsRun, bytesValue]
  | cons b bs ih =>
    have hb : isDigitByte b = true := h b (by simp)
    have hbs : ∀ x ∈ bs, isDigitByte x = true := fun x hx => h x (by simp [hx])
    have e := ih (acc := 10 * acc + digitValue b) hbs
    simp only [digitsRun, hb, ite_true, digitValue, bytesValue, List.length_cons] at e ⊢
    rw [e, ten_pow_succ_mul bs.length acc (b.toNat - 48) (bytesValue bs)]

theorem digitsRun_append_sep {l rest : List UInt8} {s : UInt8} {acc : Nat}
    (hl : ∀ b ∈ l, isDigitByte b = true) (hs : isDigitByte s = false) :
    digitsRun (l ++ s :: rest) acc = (10 ^ l.length * acc + bytesValue l, s :: rest) := by
  induction l generalizing acc with
  | nil => simp [digitsRun, hs, bytesValue]
  | cons b bs ih =>
    have hb : isDigitByte b = true := hl b (by simp)
    have hbs : ∀ x ∈ bs, isDigitByte x = true := fun x hx => hl x (by simp [hx])
    have e := ih (acc := 10 * acc + digitValue b) hbs
    simp only [List.cons_append, digitsRun, hb, ite_true, digitValue, bytesValue,
      List.length_cons] at e ⊢
    rw [e, ten_pow_succ_mul bs.length acc (b.toNat - 48) (bytesValue bs)]

theorem digitsRun_digitBytes {n : Nat} {s : UInt8} {rest : List UInt8}
    (hs : isDigitByte s = false) :
    digitsRun (digitBytes n ++ s :: rest) 0 = (n, s :: rest) := by
  rw [digitsRun_append_sep (digitBytes_all_digits n) hs, bytesValue_digitBytes]
  simp

private theorem digitBytes_ne_nil (n : Nat) : digitBytes n ≠ [] := by
  have h := Nat.length_toDigits_pos (b := 10) (n := n)
  rw [← List.length_pos_iff]
  simpa [digitBytes] using h

theorem parseField_digitBytes {n : Nat} {s : UInt8} {rest : List UInt8}
    (hs : isDigitByte s = false) :
    parseField (digitBytes n ++ s :: rest) = some (n, s :: rest) := by
  obtain ⟨b, bs, hb⟩ := List.exists_cons_of_ne_nil (digitBytes_ne_nil n)
  have hall := digitBytes_all_digits n
  rw [hb] at hall
  have hd : isDigitByte b = true := hall b (by simp)
  have hrun : digitsRun (b :: (bs ++ s :: rest)) 0 = (n, s :: rest) := by
    have htxt : b :: (bs ++ s :: rest) = digitBytes n ++ s :: rest := by
      rw [hb, ← List.cons_append]
    rw [htxt, digitsRun_digitBytes hs]
  rw [hb]
  simp [List.cons_append, parseField, hd, hrun]

theorem parseRow_encodeRow (r : CMapRange) (rest : List UInt8) :
    parseRow (encodeRow r ++ rest) = some (r, rest) := by
  obtain ⟨u, l, c⟩ := r
  have h32 : isDigitByte (32 : UInt8) = false := by decide
  have h10 : isDigitByte (10 : UInt8) = false := by decide
  have hexp : encodeRow ⟨u, l, c⟩ ++ rest =
      digitBytes u ++ (32 : UInt8) ::
        (digitBytes l ++ (32 : UInt8) :: (digitBytes c ++ (10 : UInt8) :: rest)) := by
    simp [encodeRow]
  rw [hexp]
  simp only [parseRow, expectByte, ite_true, parseField_digitBytes h32,
    parseField_digitBytes h10]

private theorem decodeRowsAux_cons (n : Nat) (b : UInt8) (bs rest : List UInt8)
    (r : CMapRange) (h : parseRow (b :: bs) = some (r, rest)) :
    decodeRowsAux (n + 1) (b :: bs) = (decodeRowsAux n rest).map (fun rs => r :: rs) := by
  simp only [decodeRowsAux, h]

theorem decodeRowsAux_encode (rows : List CMapRange) (k : Nat) :
    decodeRowsAux ((encode rows).length + k) (encode rows) = some rows := by
  induction rows generalizing k with
  | nil =>
    show decodeRowsAux (0 + k) [] = some []
    rw [Nat.zero_add]
    cases k with
    | zero => rfl
    | succ k => rfl
  | cons r rs ih =>
    have hpos : 0 < (encodeRow r).length := encodeRow_length_pos r
    obtain ⟨b, bs, hb⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp hpos)
    have htext : encode (r :: rs) = b :: (bs ++ encode rs) := by
      show encodeRow r ++ encode rs = b :: (bs ++ encode rs)
      rw [hb]
      rfl
    have hlen : (encode (r :: rs)).length = (encodeRow r).length + (encode rs).length := by
      simp [encode]
    have hparse : parseRow (b :: (bs ++ encode rs)) = some (r, encode rs) := by
      have htxt : b :: (bs ++ encode rs) = encodeRow r ++ encode rs := by
        rw [hb]
        rfl
      rw [htxt]
      exact parseRow_encodeRow r (encode rs)
    have hfuel : (encodeRow r).length + (encode rs).length + k
        = ((encodeRow r).length + (encode rs).length + k - 1) + 1 := by omega
    have hfuel' : (encodeRow r).length + (encode rs).length + k - 1
        = (encode rs).length + ((encodeRow r).length - 1 + k) := by omega
    rw [hlen, htext, hfuel]
    rw [decodeRowsAux_cons ((encodeRow r).length + (encode rs).length + k - 1) b
      (bs ++ encode rs) (encode rs) r hparse]
    rw [hfuel', ih ((encodeRow r).length - 1 + k)]
    rfl

theorem decode_encode (rows : List CMapRange) : decode (encode rows) = some rows := by
  simpa [decode] using decodeRowsAux_encode rows 0

theorem encode_injective {rows rows' : List CMapRange} (h : encode rows = encode rows') :
    rows = rows' := by
  simpa [decode_encode] using congrArg decode h

theorem eq_of_map_swap_eq_self {l : List CMapRange} {r : CMapRange}
    (h : l.map CMapRange.swap = l) (hr : r ∈ l) : r.swap = r := by
  induction l with
  | nil => cases hr
  | cons a as ih =>
    rw [List.map_cons, List.cons.injEq] at h
    obtain ⟨ha, has⟩ := h
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact ha
    · exact ih has hmem

theorem encode_swap_ne {rows : List CMapRange} {r : CMapRange} (hr : r ∈ rows)
    (h : r.upper ≠ r.lower) : encode (rows.map CMapRange.swap) ≠ encode rows := by
  intro he
  have hmap : rows.map CMapRange.swap = rows := by
    have hh := congrArg decode he
    simpa [decode_encode] using hh
  have hs := eq_of_map_swap_eq_self hmap hr
  exact h (by simpa [CMapRange.swap] using (congrArg CMapRange.upper hs).symm)

theorem seprintfStep_fit (pos limit : Nat) (r : CMapRange)
    (h : pos + (encodeRow r).length < limit) :
    seprintfStep pos limit r = some (pos + (encodeRow r).length) := by
  simp [seprintfStep, h]

theorem seprintfStep_advance {pos limit q : Nat} {r : CMapRange}
    (h : seprintfStep pos limit r = some q) : pos < q := by
  by_cases hf : pos + (encodeRow r).length < limit
  · rw [seprintfStep_fit pos limit r hf] at h
    have hlen := encodeRow_length_pos r
    simp only [Option.some.injEq] at h
    omega
  · simp [seprintfStep, hf] at h

theorem loopEncode_fit (pos limit : Nat) (rows : List CMapRange)
    (h : pos + (encode rows).length < limit) :
    loopEncode pos limit rows = some (pos + (encode rows).length, encode rows) := by
  induction rows generalizing pos with
  | nil => rfl
  | cons r rs ih =>
    have hsplit : (encode (r :: rs)).length = (encodeRow r).length + (encode rs).length := by
      simp [encode]
    have hstep : pos + (encodeRow r).length < limit := by
      rw [hsplit] at h
      omega
    have hfit := seprintfStep_fit pos limit r hstep
    have hrec := ih (pos + (encodeRow r).length) (by rw [hsplit] at h; omega)
    simp only [loopEncode, hfit, hrec, hsplit, Nat.add_assoc]
    rfl

theorem loopEncode_from_zero {rows : List CMapRange} (h : RowsBounded rows) :
    loopEncode 0 (bufsize rows.length) rows = some ((encode rows).length, encode rows) := by
  have hcap := encode_length_lt_bufsize h
  have hfit := loopEncode_fit 0 (bufsize rows.length) rows (by omega)
  simpa using hfit

theorem decode_nil : decode [] = some [] := rfl

theorem decode_rejects_blank_row : decode [10] = none := by decide

theorem decode_rejects_missing_newline : decode [49, 32, 50, 32, 51] = none := by decide

theorem decode_rejects_missing_field : decode [49, 32, 50, 10] = none := by decide

theorem decode_rejects_non_digit : decode [49, 32, 50, 32, 51, 120, 10] = none := by decide

theorem encode_sampleRows : encode sampleRows = sampleBytes := by decide

theorem decode_sampleBytes : decode sampleBytes = some sampleRows := by decide

theorem encode_sampleRows_swap_ne :
    encode (sampleRows.map CMapRange.swap) ≠ encode sampleRows := by
  refine encode_swap_ne (r := ⟨2 ^ 32, 2 ^ 64 - 1, 65536⟩) ?_ ?_
  · simp [sampleRows]
  · decide

theorem loopEncode_emits {pos limit q : Nat} {rows : List CMapRange} {bs : List UInt8}
    (h : loopEncode pos limit rows = some (q, bs)) : bs = encode rows := by
  induction rows generalizing pos q bs with
  | nil =>
    simp only [loopEncode, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, hbs⟩ := h
    rw [← hbs]
    rfl
  | cons r rs ih =>
    simp only [loopEncode] at h
    cases hstep : seprintfStep pos limit r with
    | none =>
      simp only [hstep] at h
      simp at h
    | some pos' =>
      simp only [hstep] at h
      cases htail : loopEncode pos' limit rs with
      | none =>
        simp only [htail] at h
        simp at h
      | some p =>
        obtain ⟨p1, p2⟩ := p
        simp only [htail, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, hbs⟩ := h
        rw [← hbs, ih htail]
        rfl

end Sealean.Newuidmap
