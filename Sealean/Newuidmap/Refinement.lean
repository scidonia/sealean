/-
Per-unit refinements of the pinned `newuidmap` C functions.

The four groups this module covers are the C-side control flow of conversion
(`a2i`/`get_map_ranges`), authorization (`verify_range`/`verify_ranges`),
serialization (`%lu`, the row text, the `seprintf` loop and `bufsize`) and the
write request (`write_full`). Each C function is transcribed as a Lean
definition at the admitted vocabulary; each transcription is then proved equal
to the model's own definition over all admitted inputs. The correspondence of
the transcription to the admitted typed IR body is a trusted-transcription
boundary checked by `tests/newuidmap/refinement/units`, not proof evidence.

The transcription definitions feed the statements of the formalization ledger:
F1/F2 conversion, F3–F5 authorization, F6–F9 serialization, F10/F11 the write
request. The statements are the approved ledger's, byte for byte.
-/

import Sealean.Newuidmap.Conversion
import Sealean.Newuidmap.Policy
import Sealean.Newuidmap.Verify
import Sealean.Newuidmap.Serialize
import Sealean.Newuidmap.Write
import Init.Omega
import Init.Data.List.Lemmas
import Init.Data.Nat.Lemmas

namespace Sealean.Newuidmap

/-! ## Conversion -/

/-- The base-0 unsigned scan: value, first unparsed character, and whether
`strtoumax` reported `ERANGE`. -/
structure CScan where
  value : Nat
  rest : List Char
  erange : Bool
deriving DecidableEq, Repr

/-- `strtoumax(s, endp, 0)`: whitespace, sign, then the base-0 numeral body; a
negative sign negates modulo `2 ^ 64`. -/
def cStrtoumax (s : List Char) : Option CScan :=
  match scanSignedNum s with
  | none => none
  | some sc =>
      let v := if sc.sign = Sign.minus ∧ 0 < sc.value then 2 ^ 64 - sc.value else sc.value
      some { value := v, rest := sc.rest, erange := decide (convU64Max < sc.value) }

/-- `strtoi_(s, NULL, 0, 0, 1, status)`: the probe's returned value and status.
`strtou_noneg` reads exactly the `(0, .range)` test, so the probe's value is
exact there; every positive branch returns the clamped value `1`. -/
def cStrtoiProbe (s : List Char) : Int × ConvStatus :=
  match scanSignedNum s with
  | none => (0, .canceled)
  | some sc =>
      if sc.sign = Sign.minus ∧ 0 < sc.value then (0, .range)
      else if 1 < sc.value then (1, .range)
      else if sc.rest = [] then ((sc.value : Int), .ok)
      else ((sc.value : Int), .notsup)

/-- `strtou_(s, NULL, 0, lo, hi, status)`. -/
def cStrtou (s : List Char) (lo hi : Nat) : ConvResult :=
  match cStrtoumax s with
  | none => ⟨.canceled, clamp lo hi 0⟩
  | some sc =>
      if sc.erange = true ∨ sc.value < lo ∨ hi < sc.value then
        ⟨.range, clamp lo hi sc.value⟩
      else if sc.rest ≠ [] then ⟨.notsup, sc.value⟩
      else ⟨.ok, sc.value⟩

/-- `strtou_noneg(s, NULL, 0, lo, hi, status)`: the probe intercepts a negative
numeral and returns `lo`; otherwise `strtou_`. -/
def cStrtoUNoneg (s : List Char) (lo hi : Nat) : ConvResult :=
  match cStrtoiProbe s with
  | (0, .range) => ⟨.range, lo⟩
  | _ => cStrtou s lo hi

/-- `a2i(unsigned long, &v, s, NULL, 0, lo, hi)`: the stored value and status;
the macro returns `-!!status`. -/
def cA2i (s : List Char) (lo hi : Nat) : ConvResult :=
  cStrtoUNoneg s lo hi

/-- One C row: three `a2i` calls with the call site's bounds and the
`MAX(lower, upper)` count bound. -/
def cRow (i : RowInputs) : Option CMapRange :=
  match cA2i i.upper 0 rowUpperMax, cA2i i.lower 0 rowUpperMax with
  | ⟨.ok, u⟩, ⟨.ok, l⟩ =>
      match cA2i i.count 1 (convU32Max - Nat.max l u) with
      | ⟨.ok, c⟩ => some ⟨u, l, c⟩
      | _ => none
  | _, _ => none

/-- `get_map_ranges`' row loop: an independent transcription of the C read. -/
def cGetMapRangesGo : List RowInputs → Option (List CMapRange)
  | [] => some []
  | i :: is =>
      match cRow i with
      | none => none
      | some r => (cGetMapRangesGo is).map (fun rs => r :: rs)

/-- `get_map_ranges(ranges, argc, argv)`: the three refusals and the parsed rows;
`fresh` is the `calloc_T` success branch. The read is `argv[0..ranges)`. -/
def cGetMapRanges (ranges argc : Int) (argv : List RowInputs) (fresh : Bool) :
    Option (List CMapRange) :=
  if ranges < 0 ∨ argc < 0 then none
  else if ranges * 3 ≠ argc then none
  else if fresh then cGetMapRangesGo argv
  else none

/-! ## Authorization -/

/-- `verify_range`'s branch order. -/
def cVerifyRange (v : Verifier) (r : CMapRange) : Bool :=
  if r.count = 0 then false
  else if haveSubUids v.nss v.file v.owner r.lower r.count = true then true
  else if r.count = 1 ∧ v.snap.uid = r.lower then true
  else false

/-- `verify_ranges`' all-pass traversal. -/
def cVerifyRanges (v : Verifier) : List CMapRange → Bool
  | [] => true
  | r :: rs => cVerifyRange v r && cVerifyRanges v rs

/-! ## Serialization -/

/-- `%lu`'s div/mod rendering loop; each newly produced, more-significant digit
is prepended, so the accumulator is most-significant first. -/
def cPrintUGo : Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc
  | _ + 1, 0, acc => acc
  | fuel + 1, m + 1, acc =>
      cPrintUGo fuel ((m + 1) / 10)
        (digitByte (Char.ofNat (48 + (m + 1) % 10)) :: acc)

def cPrintU (n : Nat) : List UInt8 :=
  if n = 0 then [48] else cPrintUGo (n + 1) n []

def cEncodeRow (r : CMapRange) : List UInt8 :=
  cPrintU r.upper ++ [32] ++ cPrintU r.lower ++ [32] ++ cPrintU r.count ++ [10]

def cEncode : List CMapRange → List UInt8
  | [] => []
  | r :: rs => cEncodeRow r ++ cEncode rs

/-- `ULONG_DIGITS = ((WIDTHOF(unsigned long) + 9) / 10) * 3` at the LP64 width. -/
def cUlongDigits : Nat := ((64 + 9) / 10) * 3

/-- The C `bufsize = (ULONG_DIGITS + 1) * 3 * ranges + 1`. -/
def cBufsize (ranges : Nat) : Nat := (cUlongDigits + 1) * 3 * ranges + 1

def cSeprintfStep (pos limit : Nat) (r : CMapRange) : Option Nat :=
  if pos + (cEncodeRow r).length < limit then
    some (pos + (cEncodeRow r).length)
  else none

def cLoopEncode (pos limit : Nat) : List CMapRange → Option (Nat × List UInt8)
  | [] => some (pos, [])
  | r :: rs =>
      match cSeprintfStep pos limit r with
      | none => none
      | some pos' =>
          match cLoopEncode pos' limit rs with
          | none => none
          | some (q, bs) => some (q, cEncodeRow r ++ bs)

/-! ## The write request -/

/-- One abstract `write(2)` outcome: a count, an `EINTR`, or a failure. -/
inductive WriteStep where
  | wrote (n : Nat)
  | eintr
  | failed
deriving DecidableEq, Repr

/-- `write_full`'s loop; fuel is `steps.length + count + 1`, so every finite
outcome sequence is covered. Returns the C result (`0` or `-1`) and the bytes
accepted by successful writes. -/
def cWriteFullGo : Nat → Nat → Nat → List WriteStep → Int × Nat
  | 0, _, written, _ => (-1, written)
  | _ + 1, 0, written, _ => (0, written)
  | _ + 1, _ + 1, written, [] => (-1, written)
  | fuel + 1, count + 1, written, .eintr :: rest =>
      cWriteFullGo fuel (count + 1) written rest
  | _ + 1, _ + 1, written, .failed :: _ => (-1, written)
  | fuel + 1, count + 1, written, .wrote n :: rest =>
      if n ≤ count + 1 then
        cWriteFullGo fuel (count + 1 - n) (written + n) rest
      else (-1, written)

def cWriteFull (count : Nat) (steps : List WriteStep) : Int × Nat :=
  cWriteFullGo (steps.length + count + 1) count 0 steps

/-! ## Conversion: the base-0 scan's case lemmas -/

/-- The negative branch of `strtoumax` negates modulo `2 ^ 64`; every other
branch returns the scanned magnitude. -/
private theorem cStrtoumax_some {s : List Char} {sg : Sign} {v : Nat} {rest : List Char}
    (h : scanSignedNum s = some ⟨sg, v, rest⟩) :
    cStrtoumax s = some
      { value := if sg = Sign.minus ∧ 0 < v then 2 ^ 64 - v else v,
        rest := rest,
        erange := decide (convU64Max < v) } := by
  simp [cStrtoumax, h]

/-- The probe's classification after a successful scan. -/
private theorem cStrtoiProbe_some {s : List Char} {sg : Sign} {v : Nat} {rest : List Char}
    (h : scanSignedNum s = some ⟨sg, v, rest⟩) :
    cStrtoiProbe s =
      (if sg = Sign.minus ∧ 0 < v then (0, ConvStatus.range)
       else if 1 < v then (1, ConvStatus.range)
       else if rest = [] then ((v : Int), ConvStatus.ok)
       else ((v : Int), ConvStatus.notsup)) := by
  simp [cStrtoiProbe, h]

/-- A negative numeral is intercepted by the probe with `lo`. -/
private theorem cStrtoUNoneg_of_neg {s : List Char} {sg : Sign} {v : Nat} {rest : List Char}
    (h : scanSignedNum s = some ⟨sg, v, rest⟩)
    (hneg : sg = Sign.minus ∧ 0 < v) (lo hi : Nat) :
    cStrtoUNoneg s lo hi = ⟨ConvStatus.range, lo⟩ := by
  rw [cStrtoUNoneg, cStrtoiProbe_some h]
  simp [hneg]

/-- With no negative numeral the probe delegates to `strtou_`. -/
private theorem cStrtoUNoneg_of_not_neg {s : List Char} {sg : Sign} {v : Nat}
    {rest : List Char} (h : scanSignedNum s = some ⟨sg, v, rest⟩)
    (hneg : ¬ (sg = Sign.minus ∧ 0 < v)) (lo hi : Nat) :
    cStrtoUNoneg s lo hi = cStrtou s lo hi := by
  rw [cStrtoUNoneg, cStrtoiProbe_some h]
  simp only [hneg, ite_false]
  by_cases h1 : 1 < v
  · simp [h1]
  · by_cases hr : rest = []
    · simp [h1, hr]
    · simp [h1, hr]

/-- `strtou_`'s overflow branch: `ERANGE` is reported and the value clamped. -/
private theorem cStrtou_some_of_erange {s : List Char} {sg : Sign} {v : Nat}
    {rest : List Char} (h : scanSignedNum s = some ⟨sg, v, rest⟩)
    (hneg : ¬ (sg = Sign.minus ∧ 0 < v)) (hov : convU64Max < v) (lo hi : Nat) :
    cStrtou s lo hi = ⟨ConvStatus.range, clamp lo hi v⟩ := by
  rw [cStrtou, cStrtoumax_some h]
  simp [hneg, hov]

/-- `strtou_`'s bounds branch. -/
private theorem cStrtou_some_of_range {s : List Char} {sg : Sign} {v : Nat}
    {rest : List Char} (h : scanSignedNum s = some ⟨sg, v, rest⟩)
    (hneg : ¬ (sg = Sign.minus ∧ 0 < v)) (hov : ¬ convU64Max < v)
    (hrange : v < lo ∨ hi < v) : cStrtou s lo hi = ⟨ConvStatus.range, clamp lo hi v⟩ := by
  rw [cStrtou, cStrtoumax_some h]
  simp [hneg, hov, hrange]

/-- `strtou_`'s trailing-junk branch. -/
private theorem cStrtou_some_of_notsup {s : List Char} {sg : Sign} {v : Nat}
    {rest : List Char} (h : scanSignedNum s = some ⟨sg, v, rest⟩)
    (hneg : ¬ (sg = Sign.minus ∧ 0 < v)) (hov : ¬ convU64Max < v)
    (hrange : ¬ (v < lo ∨ hi < v)) (hrest : rest ≠ []) :
    cStrtou s lo hi = ⟨ConvStatus.notsup, v⟩ := by
  rw [cStrtou, cStrtoumax_some h]
  simp [hneg, hov, hrange, hrest]

/-- `strtou_`'s success branch. -/
private theorem cStrtou_some_of_ok {s : List Char} {sg : Sign} {v : Nat}
    {rest : List Char} (h : scanSignedNum s = some ⟨sg, v, rest⟩)
    (hneg : ¬ (sg = Sign.minus ∧ 0 < v)) (hov : ¬ convU64Max < v)
    (hrange : ¬ (v < lo ∨ hi < v)) (hrest : rest = []) :
    cStrtou s lo hi = ⟨ConvStatus.ok, v⟩ := by
  rw [cStrtou, cStrtoumax_some h]
  simp [hneg, hov, hrange, hrest]

/-! ## Formalization ledger -/

/-- F1: the `a2i` chain's stored value and status are exactly `parseRef`'s. -/
theorem a2i_refines (s : List Char) (lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ convU64Max) :
    cA2i s lo hi = parseRef s lo hi := by
  unfold cA2i
  cases hs : scanSignedNum s with
  | none =>
      simp [cStrtoUNoneg, cStrtoiProbe, cStrtou, cStrtoumax, parseRef, hs]
  | some sc =>
      obtain ⟨sg, v, rest⟩ := sc
      by_cases hneg : sg = Sign.minus ∧ 0 < v
      · rw [cStrtoUNoneg_of_neg hs hneg]
        simp [parseRef, hs, hneg]
      · by_cases hov : convU64Max < v
        · have hmin : clamp lo hi v = clamp lo hi convU64Max := by
            unfold clamp
            have hv : hi ≤ v := by omega
            simp [Nat.min_eq_left hv, Nat.min_eq_left hhi]
          rw [cStrtoUNoneg_of_not_neg hs hneg,
            cStrtou_some_of_erange hs hneg hov]
          simp [parseRef, hs, hneg, hov, hmin]
        · by_cases hrange : v < lo ∨ hi < v
          · rw [cStrtoUNoneg_of_not_neg hs hneg,
              cStrtou_some_of_range hs hneg hov hrange]
            simp [parseRef, hs, hneg, hov, hrange]
          · by_cases hrest : rest = []
            · rw [cStrtoUNoneg_of_not_neg hs hneg,
                cStrtou_some_of_ok hs hneg hov hrange hrest]
              simp [parseRef, hs, hneg, hov, hrange, hrest]
            · rw [cStrtoUNoneg_of_not_neg hs hneg,
                cStrtou_some_of_notsup hs hneg hov hrange hrest]
              simp [parseRef, hs, hneg, hov, hrange, hrest]

/-- F1: the macro's `-!!status` return is exactly `a2iRef`'s. -/
theorem a2iRef_refines (s : List Char) (lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ convU64Max) :
    (if (cA2i s lo hi).status = ConvStatus.ok then (0 : Int) else -1) = a2iRef s lo hi := by
  rw [a2i_refines s lo hi hlo hhi]
  rfl

/-- F2: one C row is the model's `parseRow` under the `struct map_range` view. -/
private theorem cRow_refines (i : RowInputs) :
    cRow i = (parseRow i).map ParsedRow.toC := by
  unfold cRow parseRow okValue
  rw [a2i_refines i.upper 0 rowUpperMax (by decide) (by decide),
      a2i_refines i.lower 0 rowUpperMax (by decide) (by decide)]
  cases hu : parseRef i.upper 0 rowUpperMax with
  | mk su vu =>
    cases hl : parseRef i.lower 0 rowUpperMax with
    | mk sl vl =>
      cases su with
      | ok =>
        cases sl with
        | ok =>
          dsimp only
          have hsu : (parseRef i.upper 0 rowUpperMax).status = ConvStatus.ok := by
            simp [hu]
          have hsl : (parseRef i.lower 0 rowUpperMax).status = ConvStatus.ok := by
            simp [hl]
          have hbu : vu ≤ rowUpperMax := by
            simpa [hu] using (parseRef_sound hsu).2.2
          have hbl : vl ≤ rowUpperMax := by
            simpa [hl] using (parseRef_sound hsl).2.2
          have h32 : convU32Max = 4294967295 := by decide
          have hrow : rowUpperMax = 4294967294 := by decide
          have hmax : Nat.max vl vu ≤ rowUpperMax := Nat.max_le.mpr ⟨hbl, hbu⟩
          have hlov : 1 ≤ convU32Max - Nat.max vl vu := by omega
          have hhiv : convU32Max - Nat.max vl vu ≤ convU64Max := by
            have h64 : convU32Max ≤ convU64Max := by decide
            omega
          rw [a2i_refines i.count 1 (convU32Max - Nat.max vl vu) hlov hhiv]
          cases hc : parseRef i.count 1 (convU32Max - Nat.max vl vu) with
          | mk sc vc =>
              cases sc <;> simp [ParsedRow.toC, hc]
        | canceled => simp
        | range => simp
        | notsup => simp
      | canceled => cases sl <;> simp
      | range => cases sl <;> simp
      | notsup => cases sl <;> simp

/-- F2: the row loop is `parseRows` under the `struct map_range` view. -/
private theorem cGetMapRangesGo_refines (argv : List RowInputs) :
    cGetMapRangesGo argv = (parseRows argv).map RowsToC := by
  induction argv with
  | nil => rfl
  | cons i is ih =>
      simp only [cGetMapRangesGo, parseRows]
      rw [cRow_refines i, ih]
      cases hr : parseRow i with
      | none => simp
      | some r =>
          cases hrs : parseRows is with
          | none => simp
          | some rs => simp [RowsToC]

/-- F2: `get_map_ranges`' rows are `parseRows`' rows. -/
theorem getMapRanges_refines (ranges argc : Int) (argv : List RowInputs)
    (hlo : 0 ≤ ranges) (hlen : argv.length = ranges.toNat)
    (hargc : ranges * 3 = argc) :
    cGetMapRanges ranges argc argv true = (parseRows argv).map RowsToC := by
  have hn : ¬ (ranges < 0 ∨ argc < 0) := by omega
  simp [cGetMapRanges, hn, hargc, cGetMapRangesGo_refines]

/-- F2: `get_map_ranges`' failure is exactly the parser's. -/
theorem getMapRanges_none_iff (ranges argc : Int) (argv : List RowInputs)
    (hlo : 0 ≤ ranges) (hlen : argv.length = ranges.toNat)
    (hargc : ranges * 3 = argc) :
    cGetMapRanges ranges argc argv true = none ↔ parseRows argv = none := by
  rw [getMapRanges_refines ranges argc argv hlo hlen hargc]
  constructor
  · intro h
    cases hp : parseRows argv with
    | none => rfl
    | some rs => rw [hp] at h; simp at h
  · intro h
    rw [h]
    rfl

/-- F2: the wrong-`argc` refusal. -/
theorem getMapRanges_argc_reject (ranges argc : Int) (argv : List RowInputs) (fresh : Bool)
    (h : ranges * 3 ≠ argc) :
    cGetMapRanges ranges argc argv fresh = none := by
  unfold cGetMapRanges
  by_cases hn : ranges < 0 ∨ argc < 0
  · simp [hn]
  · simp [hn, h]

/-- F2: the negative-count refusal. -/
theorem getMapRanges_negative (ranges argc : Int) (argv : List RowInputs) (fresh : Bool)
    (h : ranges < 0 ∨ argc < 0) :
    cGetMapRanges ranges argc argv fresh = none := by
  unfold cGetMapRanges
  simp [h]

/-- F2: the `calloc_T` failure branch issues no rows. -/
theorem getMapRanges_allocFailure (ranges argc : Int) (argv : List RowInputs) :
    cGetMapRanges ranges argc argv false = none := by
  unfold cGetMapRanges
  split <;> simp

/-- `verify_range`'s acceptance condition. -/
private theorem cVerifyRange_true_iff (v : Verifier) (r : CMapRange) :
    cVerifyRange v r = true ↔
      r.count ≠ 0 ∧
        (haveSubUids v.nss v.file v.owner r.lower r.count = true ∨
          (r.count = 1 ∧ v.snap.uid = r.lower)) := by
  unfold cVerifyRange
  by_cases h0 : r.count = 0
  · simp [h0]
  · by_cases hsub : haveSubUids v.nss v.file v.owner r.lower r.count = true
    · simp [h0, hsub]
    · by_cases hc : r.count = 1
      · by_cases hu : v.snap.uid = r.lower
        · simp [hc, hu]
        · simp [hc, hu]
      · simp [h0, hsub, hc]

/-- F3: `verify_range`'s decision is `verifyRange`'s. -/
theorem verifyRange_refines (v : Verifier) (r : CMapRange) :
    cVerifyRange v r = verifyRange v (MapRange.ofC r) := by
  apply Bool.eq_iff_iff.mpr
  rw [cVerifyRange_true_iff, verifyRange_true_iff]
  simp only [MapRange.ofC]
  constructor
  · rintro ⟨h0, hsub | ⟨hc, hu⟩⟩
    · exact ⟨h0, Or.inl hsub⟩
    · exact ⟨h0, Or.inr ⟨hc, hu.symm⟩⟩
  · rintro ⟨h0, hsub | ⟨hc, hu⟩⟩
    · exact ⟨h0, Or.inl hsub⟩
    · exact ⟨h0, Or.inr ⟨hc, hu.symm⟩⟩

/-- F3: a positive `verify_range` answer is `Authorized`. -/
theorem verifyRange_refines_authorized {v : Verifier} {r : CMapRange}
    (h : cVerifyRange v r = true) :
    Authorized v.rows v.snap (MapRange.ofC r) := by
  have h' : verifyRange v (MapRange.ofC r) = true := by
    rw [← verifyRange_refines]
    exact h
  exact verifyRange_sound h'

/-- F4: "every row passes" is exactly `verifyRows` returning a list. -/
theorem verifyRanges_refines (v : Verifier) (rs : List ParsedRow) :
    cVerifyRanges v (RowsToC rs) = (verifyRows v rs).isSome := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      have h1 : verifyRange v r.toMap = cVerifyRange v (ParsedRow.toC r) := by
        simpa [ParsedRow.toMap, ParsedRow.toC, MapRange.ofC] using
          (verifyRange_refines v (ParsedRow.toC r)).symm
      simp only [RowsToC, List.map_cons, cVerifyRanges]
      unfold verifyRows
      rw [h1]
      cases h : cVerifyRange v (ParsedRow.toC r) with
      | false => simp
      | true =>
          cases hv : verifyRows v rs with
          | none =>
              have hi := ih
              simp only [RowsToC] at hi
              rw [hi, hv]
              simp
          | some rs' =>
              have hi := ih
              simp only [RowsToC] at hi
              rw [hi, hv]
              simp

/-- F5: a rejected traversal yields `.rejected` and issues no request. -/
theorem verifyRanges_rejected {v : Verifier} {is : List RowInputs} {rs : List ParsedRow}
    (hparse : parseRows is = some rs)
    (hf : cVerifyRanges v (RowsToC rs) = false) (m : Mem) :
    newuidmapWrite v is m = .rejected ∧
      ¬ WriteResult.IsRequest (newuidmapWrite v is m) := by
  have hsome : (verifyRows v rs).isSome = false := by
    rw [← verifyRanges_refines v rs]
    exact hf
  have hnone : verifyRows v rs = none := by
    cases hv : verifyRows v rs with
    | none => rfl
    | some x => rw [hv] at hsome; simp at hsome
  have hvi : verifyInputs v is = none := by
    simp [verifyInputs, hparse, hnone]
  exact ⟨newuidmapWrite_rejected hvi m, writeRequest_rejected hvi m⟩

/-! ## Serialization: the decimal rendering -/

/-- `Nat.digitChar` and the C loop's `'0' + d` are the same byte for a digit. -/
private theorem digitByte_digitChar {d : Nat} (hd : d < 10) :
    digitByte (Nat.digitChar d) = digitByte (Char.ofNat (48 + d)) := by
  exact match d, hd with
    | 0, _ => by decide
    | 1, _ => by decide
    | 2, _ => by decide
    | 3, _ => by decide
    | 4, _ => by decide
    | 5, _ => by decide
    | 6, _ => by decide
    | 7, _ => by decide
    | 8, _ => by decide
    | 9, _ => by decide
    | _ + 10, h => absurd h (by omega)

private theorem toDigitsCore_zero (n : Nat) (ds : List Char) :
    Nat.toDigitsCore 10 0 n ds = ds := rfl

/-- One `toDigitsCore` step at the successor fuel. -/
private theorem toDigitsCore_succ (fuel n : Nat) (ds : List Char) :
    Nat.toDigitsCore 10 (fuel + 1) n ds =
      (let d := Nat.digitChar (n % 10)
       let n' := n / 10
       if n' = 0 then d :: ds else Nat.toDigitsCore 10 fuel n' (d :: ds)) := rfl

/-- `toDigitsCore` prepends the same digits it would have produced alone. -/
private theorem toDigitsCore_append (fuel n : Nat) (ds : List Char) :
    Nat.toDigitsCore 10 fuel n ds = Nat.toDigitsCore 10 fuel n [] ++ ds := by
  induction fuel generalizing n ds with
  | zero => rw [toDigitsCore_zero, toDigitsCore_zero]; rfl
  | succ f ih =>
      simp only [toDigitsCore_succ]
      by_cases h : n / 10 = 0
      · simp [h]
      · simp only [h, ite_false]
        rw [ih (n / 10) (Nat.digitChar (n % 10) :: ds),
            ih (n / 10) (Nat.digitChar (n % 10) :: [])]
        simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem cPrintUGo_zero (m : Nat) (acc : List UInt8) : cPrintUGo 0 m acc = acc := rfl

/-- The successor-fuel, zero-value `cPrintUGo` step. -/
private theorem cPrintUGo_succ_zero (fuel : Nat) (acc : List UInt8) :
    cPrintUGo (fuel + 1) 0 acc = acc := rfl

/-- One `cPrintUGo` div/mod step. -/
private theorem cPrintUGo_succ_succ (fuel m : Nat) (acc : List UInt8) :
    cPrintUGo (fuel + 1) (m + 1) acc =
      cPrintUGo fuel ((m + 1) / 10)
        (digitByte (Char.ofNat (48 + (m + 1) % 10)) :: acc) := rfl

/-- The C div/mod loop produces `toDigitsCore`'s digits, most significant
first, followed by the accumulator. -/
private theorem cPrintUGo_digits (fuel m : Nat) (acc : List UInt8) (hm : 0 < m) :
    cPrintUGo fuel m acc =
      (Nat.toDigitsCore 10 fuel m []).map digitByte ++ acc := by
  induction fuel generalizing m acc with
  | zero => rfl
  | succ f ih =>
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [cPrintUGo_succ_succ, toDigitsCore_succ]
      by_cases hq : (k + 1) / 10 = 0
      · simp only [hq, ite_true]
        cases f with
        | zero => simp [cPrintUGo_zero, digitByte_digitChar (Nat.mod_lt _ (by decide : 0 < 10))]
        | succ f =>
            simp [cPrintUGo_succ_zero, digitByte_digitChar (Nat.mod_lt _ (by decide : 0 < 10))]
      · have hqpos : 0 < (k + 1) / 10 := Nat.pos_of_ne_zero hq
        simp only [hq, ite_false]
        rw [ih ((k + 1) / 10)
            (digitByte (Char.ofNat (48 + (k + 1) % 10)) :: acc) hqpos,
          toDigitsCore_append f ((k + 1) / 10) [Nat.digitChar ((k + 1) % 10)]]
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.cons_append, List.nil_append]
        rw [digitByte_digitChar (Nat.mod_lt _ (by decide : 0 < 10))]

/-- F6: `%lu`'s div/mod loop is the canonical decimal rendering. -/
theorem cPrintU_refines (n : Nat) : cPrintU n = digitBytes n := by
  unfold cPrintU digitBytes
  by_cases h : n = 0
  · subst h
    rfl
  · have hpos : 0 < n := Nat.pos_of_ne_zero h
    simp only [h, ite_false]
    simpa [Nat.toDigits] using cPrintUGo_digits (n + 1) n [] hpos

/-- The C row rendering is `encodeRow`. -/
private theorem cEncodeRow_eq (r : CMapRange) : cEncodeRow r = encodeRow r := by
  simp [cEncodeRow, encodeRow, cPrintU_refines]

/-- F7: one row and the whole text are the model's encoder. -/
theorem encode_refines (rows : List CMapRange) : cEncode rows = encode rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp [cEncode, encode, cEncodeRow_eq, ih]

/-- One C `seprintf` step is the model's step. -/
private theorem cSeprintfStep_eq (pos limit : Nat) (r : CMapRange) :
    cSeprintfStep pos limit r = seprintfStep pos limit r := by
  simp [cSeprintfStep, seprintfStep, cEncodeRow_eq]

/-- F8: the `seprintf` loop is the model's formatting loop. -/
theorem loopEncode_refines (pos limit : Nat) (rows : List CMapRange) :
    cLoopEncode pos limit rows = loopEncode pos limit rows := by
  induction rows generalizing pos with
  | nil => rfl
  | cons r rs ih =>
      simp only [cLoopEncode, loopEncode, cSeprintfStep_eq]
      cases h : seprintfStep pos limit r with
      | none => rfl
      | some pos' => simp only [ih pos', cEncodeRow_eq]; rfl

/-- F8: on the `parseRows` image the loop succeeds with exactly `requestBytes`. -/
theorem writeMapping_refines {is : List RowInputs} {rs : List ParsedRow}
    (h : parseRows is = some rs) :
    cLoopEncode 0 (bufsize (RowsToC rs).length) (RowsToC rs) =
      some ((requestBytes rs).length, requestBytes rs) := by
  rw [loopEncode_refines]
  exact loopEncode_request (rowsBounded_toC_of_parseRows h)

/-- A successful `seprintf` step lands before the limit. -/
private theorem seprintfStep_lt {pos limit q : Nat} {r : CMapRange}
    (h : seprintfStep pos limit r = some q) : q < limit := by
  unfold seprintfStep at h
  split at h
  · simp only [Option.some.injEq] at h
    omega
  · cases h

/-- A nonempty successful loop finishes before the limit. -/
private theorem loopEncode_lt_of_ne_nil {pos limit q : Nat} {rows : List CMapRange}
    {bs : List UInt8} (h : loopEncode pos limit rows = some (q, bs)) (hne : rows ≠ []) :
    q < limit := by
  induction rows generalizing pos q bs with
  | nil => exact absurd rfl hne
  | cons r rs ih =>
      simp only [loopEncode] at h
      cases hs : seprintfStep pos limit r with
      | none => simp only [hs] at h; simp at h
      | some pos' =>
          simp only [hs] at h
          cases ht : loopEncode pos' limit rs with
          | none => simp only [ht] at h; simp at h
          | some p =>
              obtain ⟨q', bs'⟩ := p
              simp only [ht] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨hq, -⟩ := h
              by_cases hrs : rs = []
              · subst hrs
                simp only [loopEncode, Option.some.injEq, Prod.mk.injEq] at ht
                obtain ⟨hq', -⟩ := ht
                have hslt := seprintfStep_lt hs
                omega
              · have hlt := ih (pos := pos') (q := q') (bs := bs') ht hrs
                have hslt := seprintfStep_lt hs
                omega

/-- F8: a successful loop finishes before the buffer limit. -/
theorem loopEncode_some_lt {pos limit q : Nat} {rows : List CMapRange} {bs : List UInt8}
    (hpos : pos < limit) (h : cLoopEncode pos limit rows = some (q, bs)) : q < limit := by
  rw [loopEncode_refines] at h
  by_cases hne : rows = []
  · subst hne
    simp only [loopEncode, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hq, -⟩ := h
    omega
  · exact loopEncode_lt_of_ne_nil h hne

/-- F8: a failed loop names the row that does not fit. -/
theorem loopEncode_overflow {pos limit : Nat} {rows : List CMapRange}
    (h : cLoopEncode pos limit rows = none) :
    ∃ (pre : List CMapRange) (r : CMapRange) (post : List CMapRange),
      rows = pre ++ r :: post ∧
        limit ≤ pos + (encode pre).length + (encodeRow r).length := by
  rw [loopEncode_refines] at h
  induction rows generalizing pos with
  | nil => simp [loopEncode] at h
  | cons r rs ih =>
      simp only [loopEncode] at h
      cases hs : seprintfStep pos limit r with
      | none =>
          refine ⟨[], r, rs, rfl, ?_⟩
          have hfail : ¬ pos + (encodeRow r).length < limit := by
            intro hlt
            rw [seprintfStep_fit pos limit r hlt] at hs
            simp at hs
          simp only [encode, List.length_nil]
          omega
      | some pos' =>
          simp only [hs] at h
          cases ht : loopEncode pos' limit rs with
          | none =>
              obtain ⟨pre', r', post', hsplit, hbound⟩ := ih (pos := pos') ht
              refine ⟨r :: pre', r', post', by simp [hsplit], ?_⟩
              have hpos' : pos' = pos + (encodeRow r).length := by
                by_cases hlt : pos + (encodeRow r).length < limit
                · rw [seprintfStep_fit pos limit r hlt] at hs
                  simp only [Option.some.injEq] at hs
                  omega
                · rw [show seprintfStep pos limit r = none by simp [seprintfStep, hlt]] at hs
                  cases hs
              simp only [encode, List.length_append]
              rw [hpos'] at hbound
              omega
          | some p =>
              simp only [ht] at h
              simp at h

/-! ## Serialization: the buffer size and the allocation failure -/

/-- F9: the C `bufsize` macro is the model's `bufSize`. -/
theorem cBufsize_eq_bufSize (ranges : Nat) : cBufsize ranges = bufSize ranges := by
  unfold cBufsize cUlongDigits bufSize ulongDigits ulongWidth
  rfl

/-- F9: the `xmalloc_T` failure is an exit with no request. -/
theorem bufsize_allocFailure {v : Verifier} {is : List RowInputs} {rs : List ParsedRow}
    {m : Mem} (hv : verifyInputs v is = some rs) (hm : Mem.nextFresh m = false) :
    XmallocExit [.int ((cBufsize (RowsToC rs).length : Int))] m ∧
      newuidmapWrite v is m = .allocFailure := by
  have hparse : parseRows is = some rs := by
    cases hp : parseRows is with
    | none =>
        have hnone : verifyInputs v is = none := by simp [verifyInputs, hp]
        rw [hnone] at hv
        simp at hv
    | some rs' =>
        have hvr : verifyRows v rs' = some rs := by simpa [verifyInputs, hp] using hv
        have hout : rs = rs' := (verifyRows_some_iff.mp hvr).1
        rw [hout]
  have hb := rowsBounded_toC_of_parseRows hparse
  have hres := newuidmapWrite_allocFailure hv hb hm
  have hx := xmallocExit_of_writeMapping_none hb ((writeMapping_none_iff hb).mpr hm)
  refine ⟨?_, hres⟩
  simpa [cBufsize_eq_bufSize] using hx

/-! ## The write request -/

/-- The loop's result is `0` or `-1`; success accounts for the whole count and
failure for at most a prefix. -/
private theorem cWriteFullGo_spec (fuel count written : Nat) (steps : List WriteStep) :
    let r := cWriteFullGo fuel count written steps
    (r.1 = 0 ∨ r.1 = -1) ∧ (r.1 = 0 → r.2 = written + count) ∧
      (r.1 = -1 → r.2 ≤ written + count) := by
  induction fuel generalizing count written steps with
  | zero => simp [cWriteFullGo] <;> omega
  | succ fuel ih =>
      cases count with
      | zero => simp [cWriteFullGo]
      | succ count =>
          cases steps with
          | nil => simp [cWriteFullGo] <;> omega
          | cons s rest =>
              cases s with
              | eintr =>
                  simpa [cWriteFullGo] using ih (count + 1) written rest
              | failed => simp [cWriteFullGo] <;> omega
              | wrote n =>
                  by_cases hn : n ≤ count + 1
                  · have h := ih (count + 1 - n) (written + n) rest
                    simp only [cWriteFullGo, hn, ite_true]
                    obtain ⟨h1, h2, h3⟩ := h
                    refine ⟨h1, ?_, ?_⟩
                    · intro h0
                      rw [h2 h0]
                      omega
                    · intro h0
                      have := h3 h0
                      omega
                  · simp [cWriteFullGo, hn] <;> omega

/-- F10: `write_full` returns `0` or `-1`; success writes the whole count and
failure a prefix. -/
theorem writeFull_refines (count : Nat) (steps : List WriteStep) :
    ((cWriteFull count steps).1 = 0 ∨ (cWriteFull count steps).1 = -1) ∧
      ((cWriteFull count steps).1 = 0 → (cWriteFull count steps).2 = count) ∧
      ((cWriteFull count steps).1 = -1 → (cWriteFull count steps).2 ≤ count) := by
  have h := cWriteFullGo_spec (steps.length + count + 1) count 0 steps
  simpa [cWriteFull] using h

/-- F10: the single full-write step succeeds with the whole count. -/
theorem cWriteFull_full (count : Nat) :
    cWriteFull count [.wrote count] = (0, count) := by
  cases count with
  | zero => simp [cWriteFull, cWriteFullGo]
  | succ count => simp [cWriteFull, cWriteFullGo]

/-- F10: the model's `write_full` post holds at the loop's result. -/
theorem writeFull_kernel_post (buf : Block) (off : Nat) (request : List UInt8)
    (steps : List WriteStep) (m : Mem) (fd : Nat) :
    (writeFullKernel buf off request.length
      ((cWriteFull request.length steps).1 : Int)).pre
        [.int (fd : Int), .ptr buf off, .int (request.length : Int)] m = true →
      (writeFullKernel buf off request.length
        ((cWriteFull request.length steps).1 : Int)).post
        [.int (fd : Int), .ptr buf off, .int (request.length : Int)]
        m (.int ((cWriteFull request.length steps).1 : Int)) m := by
  intro _
  have h := writeFull_refines request.length steps
  exact ⟨rfl, rfl, h.1⟩

/-- F11: the C loop's `(0, count)` result is the `res = 0` at which the write
request hands the verified buffer to the model's `write_full` step. -/
theorem writeFull_pilot_compatible {v : Verifier} {is : List RowInputs}
    {rows : List ParsedRow} {m₀ m : Mem} {buf : Block}
    (h : newuidmapWrite v is m₀ = .request rows buf m)
    {fd : Nat} (env : Env) (dest : Option VarName) (k : Cont) :
    cWriteFull (requestBytes rows).length [.wrote (requestBytes rows).length] =
        (0, (requestBytes rows).length) ∧
      Step ⟨env, m,
          .extern (writeFullVerified buf 0 (requestBytes rows).length 0 (Or.inl rfl))
            [.const (.int (fd : Int)) .i32, .const (.ptr buf 0) (.ptr .void),
              .const (.int ((requestBytes rows).length : Int)) .u64] dest, k⟩
        (finish (bindDest env dest (.int 0)) m k) := by
  refine ⟨cWriteFull_full _, ?_⟩
  exact writeRequest_step h (Or.inl rfl) env dest k

end Sealean.Newuidmap
