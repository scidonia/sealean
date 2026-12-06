import Sealean.Examples.FullGrammar
import Sealean.Json.Abi
import Sealean.Json.Stage1
import Sealean.Proofs.While
import Sealean.Contracts.Contract

/-!
The stage-1 tape walk: the canonical tokenizer over the existing classifier
predicates, the total observation at C2's limits, the packed ABI record
agreement, and the C emission function's contract.

The proved object here is the emission source over caller-provided buffers, not
a traversal of the staged arrays. The canonical tokenizer is Lean code over the
same byte-class predicates `Sealean.Json.Stage1` uses; `walkObservation` is
FULL's `observe` at the walk's document; `walkHeader` and `walkPre`/`walkPost`
are the ABI's header/record words and the emission `Func` that stores them. The
literal staged-array C walk is not modelled: the staging kernel
(`tape_flat.c`, its AVX2/PCLMUL masks and the packed walk) is outside the
admitted subset and absent from this checkout, and Stage1 has no lemma mapping
`entryPositions`/`stagedEscapes` to token boundaries. That correspondence — the
staged entry/escape arrays to token starts and ends — is an explicit open gap for
this contract, and no theorem here claims a C traversal over those arrays. The
emission function takes caller-sized buffers, exactly as
`Sealean/Examples/Grammar.lean`'s `grammarFunc` does.
-/

namespace Sealean.Json.Walk
open Sealean Sealean.Contracts Sealean.Examples Sealean.Proofs
set_option maxRecDepth 1000000

/-! ## Byte classes and the tokenizer -/

/-- The stage-1 classifier's whitespace predicate, shared by definition. -/
abbrev isSpaceB (b : UInt8) : Bool := Sealean.Json.Stage1.isSpace b
/-- The stage-1 classifier's quote predicate. -/
abbrev isQuoteB (b : UInt8) : Bool := Sealean.Json.Stage1.isQuote b
/-- The stage-1 classifier's delimiter predicate. -/
abbrev isDelimB (b : UInt8) : Bool := Sealean.Json.Stage1.isDelim b
/-- A scalar byte outside a string: not a quote, delimiter or whitespace. -/
def isScalarByte (b : UInt8) : Bool :=
  !(isQuoteB b || isDelimB b || isSpaceB b)

/-- The cursor after the whitespace run from `i`. -/
def skipWs (bs : Bytes) (i : Nat) : Nat :=
  i + ((bs.drop i).takeWhile isSpaceB).length
/-- The cursor at the end of the scalar run from `i`. -/
def scalarEnd (bs : Bytes) (i : Nat) : Nat :=
  i + ((bs.drop i).takeWhile isScalarByte).length
/-- The scalar run's bytes. -/
def runOf (bs : Bytes) (i : Nat) : Bytes :=
  (bs.drop i).take (scalarEnd bs i - i)

/-- The token at a token start, or `none` when no token kind spells there. -/
def tokenAt (bs : Bytes) (i : Nat) : Option Json.Token :=
  match bs.get? i with
  | none => none
  | some b =>
      if b == 0x5B then some ⟨.openBracket, i, i + 1⟩
      else if b == 0x5D then some ⟨.closeBracket, i, i + 1⟩
      else if b == 0x7B then some ⟨.openBrace, i, i + 1⟩
      else if b == 0x7D then some ⟨.closeBrace, i, i + 1⟩
      else if b == 0x2C then some ⟨.comma, i, i + 1⟩
      else if b == 0x3A then some ⟨.colon, i, i + 1⟩
      else if isQuoteB b then
        match scanAhead (bs.drop (i + 1)) with
        | some k =>
            if i + 1 + k ≤ bs.length then some ⟨.string, i, i + 1 + k⟩ else none
        | none => none
      else if b == 0x74 then
        if runOf bs i = [0x74, 0x72, 0x75, 0x65] then
          some ⟨.boolTrue, i, scalarEnd bs i⟩ else none
      else if b == 0x66 then
        if runOf bs i = [0x66, 0x61, 0x6C, 0x73, 0x65] then
          some ⟨.boolFalse, i, scalarEnd bs i⟩ else none
      else if b == 0x6E then
        if runOf bs i = [0x6E, 0x75, 0x6C, 0x6C] then
          some ⟨.null, i, scalarEnd bs i⟩ else none
      else if b == 0x2D || isDigitByte b then
        if RfcNumber (runOf bs i) then
          some ⟨.number, i, scalarEnd bs i⟩ else none
      else none

/-! ## Tokenizer termination helpers -/

/-- A `takeWhile` result is no longer than its list. -/
theorem takeWhile_length_le (p : UInt8 → Bool) (l : List UInt8) :
    (l.takeWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
      by_cases hp : p a = true
      · rw [List.takeWhile_cons_of_pos hp]
        simp only [List.length_cons]
        omega
      · rw [List.takeWhile_cons_of_neg hp]
        simp

theorem skipWs_ge (bs : Bytes) (i : Nat) : i ≤ skipWs bs i := by
  unfold skipWs
  omega

theorem scalarEnd_le_length {bs : Bytes} {i : Nat} (h : i ≤ bs.length) :
    scalarEnd bs i ≤ bs.length := by
  unfold scalarEnd
  have hw := takeWhile_length_le isScalarByte (bs.drop i)
  rw [List.length_drop] at hw
  omega

theorem runOf_length (bs : Bytes) (i : Nat) :
    (runOf bs i).length = scalarEnd bs i - i := by
  unfold runOf
  rw [List.length_take]
  have hle : scalarEnd bs i - i ≤ (bs.drop i).length := by
    unfold scalarEnd
    rw [Nat.add_sub_cancel_left]
    exact takeWhile_length_le isScalarByte (bs.drop i)
  exact Nat.min_eq_left hle

theorem scalarEnd_gt_of_runOf_ne_nil {bs : Bytes} {i : Nat}
    (h : runOf bs i ≠ []) : i < scalarEnd bs i := by
  have hl := runOf_length bs i
  cases hr : runOf bs i with
  | nil => exact absurd hr h
  | cons a as =>
      simp [hr] at hl
      omega

/-- A byte found at an index is inside the list. -/
theorem get?_some_lt {l : List UInt8} {i : Nat} {a : UInt8}
    (h : l.get? i = some a) : i < l.length := by
  have hnot : ¬ l.length ≤ i := by
    intro hle
    have hnone : l[i]? = none := List.getElem?_eq_none hle
    have hnone' : l.get? i = none := hnone
    rw [hnone'] at h
    cases h
  omega

/-- The empty byte run is not an RFC 8259 number. -/
theorem RfcNumber_nil : RfcNumber [] = false := by
  decide

/-- Every token `tokenAt` produces starts at its cursor and stays in the bytes. -/
theorem tokenAt_stop_bounds {bs : Bytes} {i : Nat} {tk : Json.Token}
    (h : tokenAt bs i = some tk) :
    i < tk.stop ∧ tk.stop ≤ bs.length := by
  cases hget : bs.get? i with
  | none => simp [tokenAt, hget] at h
  | some b =>
      have hlen : i < bs.length := get?_some_lt hget
      simp only [tokenAt, hget] at h
      by_cases h1 : b = 0x5B
      · simp [h1] at h
        cases h
        show i < i + 1 ∧ i + 1 ≤ bs.length
        omega
      · simp [h1] at h
        by_cases h2 : b = 0x5D
        · simp [h2] at h
          cases h
          show i < i + 1 ∧ i + 1 ≤ bs.length
          omega
        · simp [h2] at h
          by_cases h3 : b = 0x7B
          · simp [h3] at h
            cases h
            show i < i + 1 ∧ i + 1 ≤ bs.length
            omega
          · simp [h3] at h
            by_cases h4 : b = 0x7D
            · simp [h4] at h
              cases h
              show i < i + 1 ∧ i + 1 ≤ bs.length
              omega
            · simp [h4] at h
              by_cases h5 : b = 0x2C
              · simp [h5] at h
                cases h
                show i < i + 1 ∧ i + 1 ≤ bs.length
                omega
              · simp [h5] at h
                by_cases h6 : b = 0x3A
                · simp [h6] at h
                  cases h
                  show i < i + 1 ∧ i + 1 ≤ bs.length
                  omega
                · simp [h6] at h
                  by_cases h7 : isQuoteB b = true
                  · simp [h7] at h
                    cases hs : scanAhead (bs.drop (i + 1)) with
                    | none => simp [hs] at h
                    | some k =>
                        by_cases hg : i + 1 + k ≤ bs.length
                        · simp [hs, hg] at h
                          cases h
                          show i < i + 1 + k ∧ i + 1 + k ≤ bs.length
                          omega
                        · simp [hs, hg] at h
                  · simp [h7] at h
                    by_cases h8 : b = 0x74
                    · simp [h8] at h
                      by_cases hr : runOf bs i = [0x74, 0x72, 0x75, 0x65]
                      · simp [hr] at h
                        cases h
                        have hrl : (runOf bs i).length = 4 := by rw [hr]; rfl
                        show i < scalarEnd bs i ∧ scalarEnd bs i ≤ bs.length
                        constructor
                        · have hl := runOf_length bs i
                          rw [hrl] at hl
                          omega
                        · exact scalarEnd_le_length (Nat.le_of_lt hlen)
                      · simp [hr] at h
                    · simp [h8] at h
                      by_cases h9 : b = 0x66
                      · simp [h9] at h
                        by_cases hr : runOf bs i = [0x66, 0x61, 0x6C, 0x73, 0x65]
                        · simp [hr] at h
                          cases h
                          have hrl : (runOf bs i).length = 5 := by rw [hr]; rfl
                          show i < scalarEnd bs i ∧ scalarEnd bs i ≤ bs.length
                          constructor
                          · have hl := runOf_length bs i
                            rw [hrl] at hl
                            omega
                          · exact scalarEnd_le_length (Nat.le_of_lt hlen)
                        · simp [hr] at h
                      · simp [h9] at h
                        by_cases h10 : b = 0x6E
                        · simp [h10] at h
                          by_cases hr : runOf bs i = [0x6E, 0x75, 0x6C, 0x6C]
                          · simp [hr] at h
                            cases h
                            have hrl : (runOf bs i).length = 4 := by rw [hr]; rfl
                            show i < scalarEnd bs i ∧ scalarEnd bs i ≤ bs.length
                            constructor
                            · have hl := runOf_length bs i
                              rw [hrl] at hl
                              omega
                            · exact scalarEnd_le_length (Nat.le_of_lt hlen)
                          · simp [hr] at h
                        · simp [h10] at h
                          obtain ⟨-, hrfc, htk⟩ := h
                          subst htk
                          have hne : runOf bs i ≠ [] := by
                            intro hnil
                            rw [hnil, RfcNumber_nil] at hrfc
                            exact Bool.noConfusion hrfc
                          show i < scalarEnd bs i ∧ scalarEnd bs i ≤ bs.length
                          exact ⟨scalarEnd_gt_of_runOf_ne_nil hne,
                            scalarEnd_le_length (Nat.le_of_lt hlen)⟩

theorem tokenAt_stop_gt {bs : Bytes} {i : Nat} {tk : Json.Token}
    (h : tokenAt bs i = some tk) : i < tk.stop :=
  (tokenAt_stop_bounds h).1

theorem tokenAt_stop_le {bs : Bytes} {i : Nat} {tk : Json.Token}
    (h : tokenAt bs i = some tk) : tk.stop ≤ bs.length :=
  (tokenAt_stop_bounds h).2

/-- A member of a `takeWhile` run satisfies the predicate. -/
theorem mem_takeWhile {p : UInt8 → Bool} {l : List UInt8} {a : UInt8}
    (h : a ∈ l.takeWhile p) : p a = true :=
  List.all_eq_true.mp (List.all_takeWhile (p := p) (l := l)) a h

/-- A byte read from inside a `takeWhile` run at the same position in the whole
list satisfies the predicate. -/
theorem takeWhile_get? {p : UInt8 → Bool} {l : List UInt8} {m : Nat} {c : UInt8}
    (hm : m < (l.takeWhile p).length) (hg : l.get? m = some c) : p c = true := by
  obtain ⟨hml, hlm⟩ := List.getElem?_eq_some_iff.1 hg
  have hget := List.IsPrefix.getElem (List.takeWhile_prefix p) hm
  have hmem : c ∈ l.takeWhile p := by
    have hm' : (l.takeWhile p)[m] ∈ l.takeWhile p := List.getElem_mem hm
    rw [hget] at hm'
    rw [hlm] at hm'
    exact hm'
  exact mem_takeWhile hmem

/-- The classifier's whitespace predicate is the JSON whitespace set. -/
theorem whitespace_of_isSpace {b : UInt8} (h : isSpaceB b = true) : Whitespace b := by
  unfold isSpaceB Sealean.Json.Stage1.isSpace at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- A byte inside the whitespace run ending at the `skipWs` cursor is
whitespace. -/
theorem space_of_lt_skipWs {bs : Bytes} {x m : Nat} {c : UInt8}
    (hx : x ≤ m) (hm : m < skipWs bs x) (hg : bs.get? m = some c) :
    Whitespace c := by
  have hlen : m - x < ((bs.drop x).takeWhile isSpaceB).length := by
    unfold skipWs at hm
    omega
  have hdrop : (bs.drop x).get? (m - x) = some c := by
    simp only [List.get?]
    rw [List.getElem?_drop]
    rw [show x + (m - x) = m by omega]
    simpa only [List.get?] using hg
  exact whitespace_of_isSpace (takeWhile_get? (p := isSpaceB) hlen hdrop)

/-- Every byte at or after the cursor of a fully consumed whitespace run is
whitespace. -/
theorem all_space_of_skipWs_ge {bs : Bytes} {x m : Nat} {c : UInt8}
    (hge : bs.length ≤ skipWs bs x) (hg : bs.get? m = some c) (hx : x ≤ m) :
    Whitespace c :=
  space_of_lt_skipWs hx (Nat.lt_of_lt_of_le (get?_some_lt hg) hge) hg

/-- The bytes of a one-byte span are the byte at its start. -/
theorem tokSpan_one {bs : Bytes} {i : Nat} {k : Json.Kind} {b : UInt8}
    (h : bs.get? i = some b) : tokSpan bs ⟨k, i, i + 1⟩ = [b] := by
  unfold tokSpan
  have hlen : i < bs.length := get?_some_lt h
  have hbi : bs[i] = b := (List.getElem?_eq_some_iff.1 h).2
  rw [List.drop_eq_getElem_cons (l := bs) hlen]
  show List.take (i + 1 - i) (bs[i] :: List.drop (i + 1) bs) = [b]
  rw [Nat.add_sub_cancel_left, hbi]
  rfl

/-- The token `tokenAt` finds at a cursor starts there, spans forward, and
spells the bytes it covers. -/
theorem tokenAt_spec {bs : Bytes} {i : Nat} {tk : Json.Token}
    (h30 : bs.length < 2 ^ 30) (h : tokenAt bs i = some tk) :
    tk.start = i ∧ i < tk.stop ∧ tk.stop ≤ bs.length ∧ TokSpell bs tk := by
  cases hget : bs.get? i with
  | none => simp [tokenAt, hget] at h
  | some b =>
      have hlen : i < bs.length := get?_some_lt hget
      simp only [tokenAt, hget] at h
      by_cases h1 : b = 0x5B
      · simp [h1] at h
        cases h
        have hsp : tokSpan bs ⟨.openBracket, i, i + 1⟩ = [0x5B] := by
          have ho := tokSpan_one (bs := bs) (i := i) (k := .openBracket) (b := b) hget
          rw [h1] at ho
          exact ho
        exact ⟨rfl, by dsimp only; omega, by dsimp only; omega, ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ⟨rfl, hsp⟩⟩⟩
      · simp [h1] at h
        by_cases h2 : b = 0x5D
        · simp [h2] at h
          cases h
          have hsp : tokSpan bs ⟨.closeBracket, i, i + 1⟩ = [0x5D] := by
            have ho := tokSpan_one (bs := bs) (i := i) (k := .closeBracket) (b := b) hget
            rw [h2] at ho
            exact ho
          exact ⟨rfl, by dsimp only; omega, by dsimp only; omega, ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ⟨rfl, hsp⟩⟩⟩
        · simp [h2] at h
          by_cases h3 : b = 0x7B
          · simp [h3] at h
            cases h
            have hsp : tokSpan bs ⟨.openBrace, i, i + 1⟩ = [0x7B] := by
              have ho := tokSpan_one (bs := bs) (i := i) (k := .openBrace) (b := b) hget
              rw [h3] at ho
              exact ho
            exact ⟨rfl, by dsimp only; omega, by dsimp only; omega, ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ⟨rfl, hsp⟩⟩⟩
          · simp [h3] at h
            by_cases h4 : b = 0x7D
            · simp [h4] at h
              cases h
              have hsp : tokSpan bs ⟨.closeBrace, i, i + 1⟩ = [0x7D] := by
                have ho := tokSpan_one (bs := bs) (i := i) (k := .closeBrace) (b := b) hget
                rw [h4] at ho
                exact ho
              exact ⟨rfl, by dsimp only; omega, by dsimp only; omega, ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ⟨rfl, hsp⟩⟩⟩
            · simp [h4] at h
              by_cases h5 : b = 0x2C
              · simp [h5] at h
                cases h
                have hsp : tokSpan bs ⟨.comma, i, i + 1⟩ = [0x2C] := by
                  have ho := tokSpan_one (bs := bs) (i := i) (k := .comma) (b := b) hget
                  rw [h5] at ho
                  exact ho
                exact ⟨rfl, by dsimp only; omega, by dsimp only; omega, ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ⟨rfl, hsp⟩⟩⟩
              · simp [h5] at h
                by_cases h6 : b = 0x3A
                · simp [h6] at h
                  cases h
                  have hsp : tokSpan bs ⟨.colon, i, i + 1⟩ = [0x3A] := by
                    have ho := tokSpan_one (bs := bs) (i := i) (k := .colon) (b := b) hget
                    rw [h6] at ho
                    exact ho
                  exact ⟨rfl, by dsimp only; omega, by dsimp only; omega, ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ⟨rfl, hsp⟩⟩⟩
                · simp [h6] at h
                  by_cases h7 : isQuoteB b = true
                  · have hq : b = 0x22 := by
                      simpa [isQuoteB, Sealean.Json.Stage1.isQuote] using h7
                    simp [h7] at h
                    cases hs : scanAhead (bs.drop (i + 1)) with
                    | none => simp [hs] at h
                    | some k =>
                        by_cases hg : i + 1 + k ≤ bs.length
                        · simp [hs, hg] at h
                          cases h
                          have hsp : StringSpell bs ⟨.string, i, i + 1 + k⟩ := by
                            refine ⟨?_, ?_⟩
                            · show bs.get? i = some 0x22
                              rw [← hq]
                              exact hget
                            · show scanAhead (bs.drop (i + 1)) = some (i + 1 + k - i - 1)
                              rw [show i + 1 + k - i - 1 = k by omega]
                              exact hs
                          exact ⟨rfl, by dsimp only; omega, hg, ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, hsp⟩⟩
                        · simp [hs, hg] at h
                  · simp [h7] at h
                    by_cases h8 : b = 0x74
                    · simp [h8] at h
                      by_cases hr : runOf bs i = [0x74, 0x72, 0x75, 0x65]
                      · simp [hr] at h
                        cases h
                        have hne : runOf bs i ≠ [] := by rw [hr]; simp
                        have hgt := scalarEnd_gt_of_runOf_ne_nil hne
                        have hsle' : scalarEnd bs i ≤ bs.length := scalarEnd_le_length (by omega)
                        have hlen4 : scalarEnd bs i - i = 4 := by
                          rw [← runOf_length bs i, hr]
                          rfl
                        have hsp : tokSpan bs ⟨.boolTrue, i, scalarEnd bs i⟩ =
                            [0x74, 0x72, 0x75, 0x65] := by
                          show runOf bs i = _
                          exact hr
                        exact ⟨rfl, hgt, hsle',
                          ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ⟨by dsimp only; show scalarEnd bs i = i + 4; omega, hsp⟩⟩⟩
                      · simp [hr] at h
                    · simp [h8] at h
                      by_cases h9 : b = 0x66
                      · simp [h9] at h
                        by_cases hr : runOf bs i = [0x66, 0x61, 0x6C, 0x73, 0x65]
                        · simp [hr] at h
                          cases h
                          have hne : runOf bs i ≠ [] := by rw [hr]; simp
                          have hgt := scalarEnd_gt_of_runOf_ne_nil hne
                          have hsle' : scalarEnd bs i ≤ bs.length := scalarEnd_le_length (by omega)
                          have hlen5 : scalarEnd bs i - i = 5 := by
                            rw [← runOf_length bs i, hr]
                            rfl
                          have hsp : tokSpan bs ⟨.boolFalse, i, scalarEnd bs i⟩ =
                              [0x66, 0x61, 0x6C, 0x73, 0x65] := by
                            show runOf bs i = _
                            exact hr
                          exact ⟨rfl, hgt, hsle',
                            ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ⟨by dsimp only; show scalarEnd bs i = i + 5; omega, hsp⟩⟩⟩
                        · simp [hr] at h
                      · simp [h9] at h
                        by_cases h10 : b = 0x6E
                        · simp [h10] at h
                          by_cases hr : runOf bs i = [0x6E, 0x75, 0x6C, 0x6C]
                          · simp [hr] at h
                            cases h
                            have hne : runOf bs i ≠ [] := by rw [hr]; simp
                            have hgt := scalarEnd_gt_of_runOf_ne_nil hne
                            have hsle' : scalarEnd bs i ≤ bs.length := scalarEnd_le_length (by omega)
                            have hlen4 : scalarEnd bs i - i = 4 := by
                              rw [← runOf_length bs i, hr]
                              rfl
                            have hsp : tokSpan bs ⟨.null, i, scalarEnd bs i⟩ =
                                [0x6E, 0x75, 0x6C, 0x6C] := by
                              show runOf bs i = _
                              exact hr
                            exact ⟨rfl, hgt, hsle',
                              ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ⟨by dsimp only; show scalarEnd bs i = i + 4; omega, hsp⟩⟩⟩
                          · simp [hr] at h
                        · simp [h10] at h
                          obtain ⟨-, hrfc, htk⟩ := h
                          subst htk
                          have hne : runOf bs i ≠ [] := by
                            intro hnil
                            rw [hnil, RfcNumber_nil] at hrfc
                            exact Bool.noConfusion hrfc
                          have hgt := scalarEnd_gt_of_runOf_ne_nil hne
                          have hsle' : scalarEnd bs i ≤ bs.length := scalarEnd_le_length (by omega)
                          have hsp : NumberSpell bs ⟨.number, i, scalarEnd bs i⟩ := by
                            show RfcNumber (runOf bs i) = true
                            exact hrfc
                          exact ⟨rfl, hgt, hsle',
                            ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, hsp⟩⟩

/-- The scan's strong invariant at a cursor: the tokens spell, are ordered,
start at or after the cursor, stay inside the bytes, and every byte from the
cursor on that no token covers is whitespace. -/
def SpellFrom (bs : Bytes) (i : Nat) (toks : List Json.Token) : Prop :=
  SpellsAll bs toks ∧ SpansOrdered toks ∧
  (∀ tk ∈ toks, i ≤ tk.start) ∧
  (∀ tk ∈ toks, tk.stop ≤ bs.length) ∧
  (∀ (j : Nat) (c : UInt8), bs.get? j = some c → i ≤ j →
    ¬ Covered toks j → Whitespace c)

/-- The empty token list satisfies the invariant past the run. -/
theorem spellFrom_nil {bs : Bytes} {i : Nat} (hge : bs.length ≤ skipWs bs i) :
    SpellFrom bs i [] := by
  refine ⟨?_, trivial, ?_, ?_, ?_⟩
  · intro tk htk
    simp at htk
  · intro tk htk
    simp at htk
  · intro tk htk
    simp at htk
  · intro j c hg hle hcov
    exact all_space_of_skipWs_ge hge hg hle

/-- The greedy scan from a cursor: whitespace, then one token, then the rest. -/
def tokenizeFrom (bs : Bytes) (i : Nat) : Option (List Json.Token) :=
  let j := skipWs bs i
  if j < bs.length then
    match _htk : tokenAt bs j with
    | none => none
    | some tk => (tokenizeFrom bs tk.stop).map fun rest => tk :: rest
  else some []
termination_by bs.length - i
decreasing_by
  simp_wf
  have hbound := tokenAt_stop_bounds _htk
  have hge : i ≤ j := skipWs_ge bs i
  omega

/-- The scan produces a list satisfying its invariant whenever it succeeds. -/
theorem spellFrom_tokenizeFrom {bs : Bytes} (h30 : bs.length < 2 ^ 30) :
    ∀ (i : Nat) (toks : List Json.Token), tokenizeFrom bs i = some toks →
      SpellFrom bs i toks := by
  have key : ∀ n : Nat, ∀ (i : Nat), bs.length - i = n → ∀ (toks : List Json.Token),
      tokenizeFrom bs i = some toks → SpellFrom bs i toks := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro i hn toks heq
        rw [tokenizeFrom.eq_1] at heq
        by_cases hlt : skipWs bs i < bs.length
        · rw [if_pos hlt] at heq
          cases htk : tokenAt bs (skipWs bs i) with
          | none =>
              rw [htk] at heq
              simp at heq
          | some tk =>
              rw [htk, Option.map_eq_some_iff] at heq
              obtain ⟨rest, hrec, hcons⟩ := heq
              subst hcons
              have hspec := tokenAt_spec h30 htk
              obtain ⟨hsstart, hsgt, hsle, hspell⟩ := hspec
              have hile : i ≤ skipWs bs i := skipWs_ge bs i
              have hrecSpell : SpellFrom bs tk.stop rest :=
                ih (bs.length - tk.stop) (by omega) tk.stop rfl rest hrec
              obtain ⟨hspall, horder, hmono, hstop, hgap⟩ := hrecSpell
              have hxle : i ≤ tk.start := by rw [hsstart]; exact hile
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · intro u hu
                rcases List.mem_cons.1 hu with rfl | hu
                · exact hspell
                · exact hspall u hu
              · cases rest with
                | nil => trivial
                | cons u us => exact ⟨hmono u (by simp), horder⟩
              · intro u hu
                rcases List.mem_cons.1 hu with rfl | hu
                · exact hxle
                · have := hmono u hu
                  omega
              · intro u hu
                rcases List.mem_cons.1 hu with rfl | hu
                · exact hsle
                · exact hstop u hu
              · intro m c hg hxm hcov
                by_cases hltmj : m < skipWs bs i
                · exact space_of_lt_skipWs hxm hltmj hg
                · have hstopm : tk.stop ≤ m := by
                    apply Nat.le_of_not_lt
                    intro hmstop
                    apply hcov
                    exact ⟨tk, by simp, by rw [hsstart]; omega, hmstop⟩
                  have hncrest : ¬ Covered rest m := by
                    intro hc
                    apply hcov
                    obtain ⟨u, hu, h1, h2⟩ := hc
                    exact ⟨u, List.mem_cons_of_mem _ hu, h1, h2⟩
                  exact hgap m c hg hstopm hncrest
        · rw [if_neg hlt] at heq
          cases heq
          exact spellFrom_nil (by omega)
  intro i toks h
  exact key (bs.length - i) i rfl toks h

/-- The walk's canonical tokenization. -/
def tokenize (bs : Bytes) : Option (List Json.Token) := tokenizeFrom bs 0
/-- The tokens the walk emits, empty when the scan refuses. -/
def walkTokens (bs : Bytes) : List Json.Token := (tokenize bs).getD []
/-- The staged document the walk observes. -/
def walkDoc (bs : Bytes) : Doc := ⟨bs, walkTokens bs⟩
/-- The walk's total observation at the limits. -/
def walkObservation (l : Limits) (bs : Bytes) : Json.Observation :=
  observe l (walkDoc bs)
/-- The ABI header the observation exposes. -/
def walkHeader (o : Json.Observation) : Abi.Header := ⟨o.status, o.refusal⟩

/-! ## The emission function and its contract -/

/-- `uint64_t walk(uint64_t *rec, size_t cap, const uint64_t *staged, size_t n,
uint64_t *out, uint64_t sw, uint64_t ow)`. -/
def walkArgsShape (br : Block) (or_ : Offset) (cap : Nat) (bs : Block)
    (os : Offset) (n : Nat) (bo : Block) (oo : Offset) (sw ow : Nat) : List Val :=
  [.ptr br or_, .int (cap : Int), .ptr bs os, .int (n : Int), .ptr bo oo,
   .int (sw : Int), .int (ow : Int)]

def walkSetup : Stmt :=
  .seq (.assign (.local "i") (.const (.int 0) .u64))
    (.seq (.assign (.index (.var "out" (.ptr .u64)) (.const (.int 0) .u64) .u64)
            (.var "sw" .u64))
      (.seq (.assign (.index (.var "out" (.ptr .u64)) (.const (.int 1) .u64) .u64)
              (.var "ow" .u64))
        (.assign (.index (.var "out" (.ptr .u64)) (.const (.int 2) .u64) .u64)
          (.var "n" .u64))))

def walkLoopCond : Expr := .cmp .lt (.var "i" .u64) (.var "n" .u64)
def walkLoopBody : Stmt :=
  .seq (.assign (.index (.var "rec" (.ptr .u64)) (.var "i" .u64) .u64)
          (.deref (.addrOf (.index (.var "staged" (.ptr .u64)) (.var "i" .u64) .u64)) .u64))
    (.assign (.local "i") (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64))

def walkFunc : Func where
  name := "walk"
  params :=
    [{ name := "rec", ty := .ptr .u64 }, { name := "cap", ty := .u64 },
     { name := "staged", ty := .ptr .u64 }, { name := "n", ty := .u64 },
     { name := "out", ty := .ptr .u64 }, { name := "sw", ty := .u64 },
     { name := "ow", ty := .u64 }]
  ret := .u64
  body := .seq walkSetup
    (.seq (.while walkLoopCond walkLoopBody) (.ret (some (.var "n" .u64))))

def walkPre (o : Json.Observation) (args : List Val) (m : Mem) : Prop :=
  ∃ (br : Block) (or_ : Offset) (cap : Nat) (bs : Block) (os : Offset)
    (bo : Block) (oo : Offset) (h : Abi.Header),
    h = walkHeader o ∧ Abi.HeaderWellFormed h ∧ Abi.TokensWellFormed o.tokens ∧
    o.tokens.length ≤ cap ∧ cap < 2 ^ 64 ∧
    args = walkArgsShape br or_ cap bs os o.tokens.length bo oo
      (Abi.statusWord h) (Abi.offsetWord h) ∧
    or_ % 8 = 0 ∧ os % 8 = 0 ∧ oo % 8 = 0 ∧
    br ≠ bs ∧ br ≠ bo ∧ bs ≠ bo ∧
    (∃ blk, m.blocks br = some blk ∧ or_ + 8 * cap ≤ blk.size ∧
      blk.canWrite or_ (8 * cap) = true) ∧
    (∃ blk, m.blocks bs = some blk ∧ os + 8 * o.tokens.length ≤ blk.size) ∧
    (∃ blk, m.blocks bo = some blk ∧ oo + 24 ≤ blk.size ∧
      blk.canWrite oo 24 = true) ∧
    (∀ j, j < o.tokens.length → ∃ tk, o.tokens.get? j = some tk ∧
      m.load .u64 bs (os + 8 * j) = .ok (.int (encodeRecord tk.kind tk.start tk.stop)))

def walkPost (o : Json.Observation) (args : List Val) (m : Mem) (v : Val)
    (m' : Mem) : Prop :=
  ∃ (br : Block) (or_ : Offset) (cap : Nat) (bs : Block) (os : Offset)
    (bo : Block) (oo : Offset) (h : Abi.Header),
    h = walkHeader o ∧
    args = walkArgsShape br or_ cap bs os o.tokens.length bo oo
      (Abi.statusWord h) (Abi.offsetWord h) ∧
    v = .int (o.tokens.length : Int) ∧
    m'.load .u64 bo oo = .ok (.int (Abi.statusWord h)) ∧
    m'.load .u64 bo (oo + 8) = .ok (.int (Abi.offsetWord h)) ∧
    m'.load .u64 bo (oo + 16) = .ok (.int (o.tokens.length : Int)) ∧
    (∀ j, j < o.tokens.length → ∃ tk, o.tokens.get? j = some tk ∧
      m'.load .u64 br (or_ + 8 * j) = .ok (.int (encodeRecord tk.kind tk.start tk.stop))) ∧
    (∀ b' j, b' ≠ br → b' ≠ bo → m'.cell? b' j = m.cell? b' j)

def walkContract (o : Json.Observation) : Contract :=
  { pre := walkPre o, post := walkPost o }

/-! ## Canonicalization helpers: the scan follows spelled spans -/

/-- A `takeWhile` run long enough to reach `m`, where every earlier byte of the
list satisfies the predicate. -/
theorem le_takeWhile_length {p : UInt8 → Bool} {l : List UInt8} {m : Nat}
    (hm : m ≤ l.length)
    (h : ∀ k c, k < m → l.get? k = some c → p c = true) :
    m ≤ (l.takeWhile p).length := by
  induction l generalizing m with
  | nil =>
      have : m = 0 := by
        simp only [List.length_nil] at hm
        omega
      subst this
      simp
  | cons a as ih =>
      by_cases hp : p a = true
      · rw [List.takeWhile_cons_of_pos hp]
        cases m with
        | zero => simp
        | succ m' =>
            simp only [List.length_cons]
            have hm' : m' ≤ as.length := by simpa using hm
            have h' : ∀ k c, k < m' → as.get? k = some c → p c = true := by
              intro k c hk hg
              exact h (k + 1) c (by omega) (by
                simp only [List.get?] at hg ⊢
                rw [List.getElem?_cons_succ]
                exact hg)
            have := ih hm' h'
            omega
      · rw [List.takeWhile_cons_of_neg hp]
        have hm0 : m = 0 := by
          cases m with
          | zero => rfl
          | succ m' =>
              exfalso
              have hp' : p a = true := h 0 a (by omega) (by
                simp only [List.get?]
                exact List.getElem?_cons_zero)
              exact hp hp'
        subst hm0
        simp

/-- A `takeWhile` run stops before a byte that fails the predicate. -/
theorem takeWhile_length_le_of_stop {p : UInt8 → Bool} {l : List UInt8} {m : Nat}
    {c : UInt8} (hm : l.get? m = some c) (hpc : p c = false) :
    (l.takeWhile p).length ≤ m := by
  apply Nat.le_of_not_lt
  intro hlt
  have htrue := takeWhile_get? (p := p) hlt hm
  rw [hpc] at htrue
  exact Bool.noConfusion htrue

/-- The whitespace predicate is the classifier's `isSpaceB`. -/
theorem isSpace_of_whitespace {b : UInt8} (h : Whitespace b) : isSpaceB b = true := by
  rcases h with h | h | h | h <;> subst h <;> decide

/-- The whitespace run from `i` ends exactly at `j` when the bytes up to `j`
are whitespace and the byte at `j` is not. -/
theorem skipWs_eq_of {bs : Bytes} {i j : Nat}
    (hij : i ≤ j) (hjlen : j ≤ bs.length)
    (hpre : ∀ k c, i ≤ k → k < j → bs.get? k = some c → isSpaceB c = true)
    (hstop : ∀ c, bs.get? j = some c → isSpaceB c = false) :
    skipWs bs i = j := by
  have hle1 : j - i ≤ ((bs.drop i).takeWhile isSpaceB).length := by
    apply le_takeWhile_length
    · rw [List.length_drop]; omega
    · intro k c _ hg
      simp only [List.get?] at hg
      rw [List.getElem?_drop] at hg
      have hg' : bs.get? (i + k) = some c := by simpa only [List.get?] using hg
      exact hpre (i + k) c (Nat.le_add_right i k) (by omega) hg'
  have hle2 : ((bs.drop i).takeWhile isSpaceB).length ≤ j - i := by
    by_cases hlt : j - i < ((bs.drop i).takeWhile isSpaceB).length
    · exfalso
      have hdlen : j - i < (bs.drop i).length :=
        Nat.lt_of_lt_of_le hlt (takeWhile_length_le isSpaceB (bs.drop i))
      rw [List.length_drop] at hdlen
      have hjl : j < bs.length := by omega
      obtain ⟨c, hcj⟩ : ∃ c, bs.get? j = some c := by
        refine ⟨bs[j], ?_⟩
        simp only [List.get?]
        exact List.getElem?_eq_getElem hjl
      have hdropj : (bs.drop i).get? (j - i) = some c := by
        simp only [List.get?] at hcj ⊢
        rw [List.getElem?_drop]
        rw [show i + (j - i) = j by omega]
        exact hcj
      have hspace : isSpaceB c = true := takeWhile_get? hlt hdropj
      have hfalse : isSpaceB c = false := hstop c hcj
      rw [hfalse] at hspace
      exact Bool.noConfusion hspace
    · omega
  unfold skipWs
  omega

/-- From a cursor whose remaining bytes are whitespace the scan returns the
empty list. -/
theorem scan_nil {bs : Bytes} {i : Nat}
    (h : ∀ k c, i ≤ k → bs.get? k = some c → isSpaceB c = true) :
    tokenizeFrom bs i = some [] := by
  have hlen_ge : (bs.drop i).length ≤ ((bs.drop i).takeWhile isSpaceB).length := by
    apply le_takeWhile_length
    · exact Nat.le_refl _
    · intro k c _ hg
      simp only [List.get?] at hg
      rw [List.getElem?_drop] at hg
      have hg' : bs.get? (i + k) = some c := by simpa only [List.get?] using hg
      exact h (i + k) c (Nat.le_add_right i k) hg'
  have hge : bs.length ≤ skipWs bs i := by
    unfold skipWs
    rw [List.length_drop] at hlen_ge
    omega
  rw [tokenizeFrom.eq_1]
  rw [if_neg (by omega)]

/-- The scan steps over the gap before a spelled token, takes that token, and
continues from its end. -/
theorem scan_cons {bs : Bytes} {i : Nat} {tk : Json.Token} {rest : List Json.Token}
    (hij : i ≤ tk.start)
    (hpre : ∀ k c, i ≤ k → k < tk.start → bs.get? k = some c → isSpaceB c = true)
    (hnonspace : ∀ c, bs.get? tk.start = some c → isSpaceB c = false)
    (htk : tokenAt bs tk.start = some tk)
    (hrec : tokenizeFrom bs tk.stop = some rest) :
    tokenizeFrom bs i = some (tk :: rest) := by
  have hjl : tk.start ≤ bs.length := by
    have := tokenAt_stop_gt htk
    have := tokenAt_stop_le htk
    omega
  have hj : skipWs bs i = tk.start := skipWs_eq_of hij hjl hpre hnonspace
  have hlt : tk.start < bs.length := by
    have := tokenAt_stop_gt htk
    have := tokenAt_stop_le htk
    omega
  rw [tokenizeFrom.eq_1, hj, if_pos hlt]
  cases htok : tokenAt bs tk.start with
  | none =>
      rw [htok] at htk
      exact absurd htk (by simp)
  | some u =>
      rw [htok] at htk
      have hu : u = tk := Option.some.inj htk
      have hstop : u.stop = tk.stop := by rw [hu]
      show Option.map (fun rest => u :: rest) (tokenizeFrom bs u.stop) = some (tk :: rest)
      rw [hstop, hrec]
      simp only [Option.map]
      rw [hu]

/-- The cursor condition `i` for a token list: `i` is at or before the first
token's start and every byte between is whitespace. -/
def CursorTo (bs : Bytes) : List Json.Token → Nat → Prop
  | [], i => ∀ k c, i ≤ k → bs.get? k = some c → isSpaceB c = true
  | tk :: _, i => i ≤ tk.start ∧
      ∀ k c, i ≤ k → k < tk.start → bs.get? k = some c → isSpaceB c = true

/-- From the cursor `i`, any byte not covered by the list is whitespace. -/
def GapFrom (bs : Bytes) (toks : List Json.Token) (i : Nat) : Prop :=
  ∀ k c, i ≤ k → bs.get? k = some c → ¬ Covered toks k → isSpaceB c = true

/-- In a span-ordered list every later token starts at or after the head. -/
theorem SpansOrdered.head_le_mem_tail (u : Json.Token) (us : List Json.Token) :
    SpansOrdered (u :: us) → u.start ≤ u.stop →
    (∀ w ∈ us, w.start ≤ w.stop) → ∀ w ∈ us, u.start ≤ w.start := by
  induction us generalizing u with
  | nil => intro _ _ _ w hw; simp at hw
  | cons v vs ih =>
      intro h hsu hsl w hw
      have h1 : u.stop ≤ v.start := h.1
      have h2 : SpansOrdered (v :: vs) := h.2
      have hsv : v.start ≤ v.stop := hsl v (by simp)
      have hsl' : ∀ w ∈ vs, w.start ≤ w.stop := fun w hw' => hsl w (by simp [hw'])
      rcases List.mem_cons.1 hw with rfl | hw
      · omega
      · exact Nat.le_trans (by omega) (ih v h2 hsv hsl' w hw)

/-- When every token is locally re-found by `tokenAt` and the cursor is a gap,
the scan reproduces the whole list. -/
theorem scan_all {bs : Bytes} :
    ∀ (toks : List Json.Token) (i : Nat),
      (∀ tk ∈ toks, tk.start ≤ tk.stop) → SpansOrdered toks →
      (∀ tk ∈ toks, tokenAt bs tk.start = some tk) →
      (∀ tk ∈ toks, ∀ c, bs.get? tk.start = some c → isSpaceB c = false) →
      CursorTo bs toks i → GapFrom bs toks i → tokenizeFrom bs i = some toks := by
  intro toks
  induction toks with
  | nil =>
      intro i _ _ _ _ hcur _
      exact scan_nil hcur
  | cons tk rest ih =>
      intro i hstartle horder htk hnonspace hcur hgap
      obtain ⟨hile, hpre⟩ := hcur
      have htk_tk : tokenAt bs tk.start = some tk := htk tk (by simp)
      have hns : ∀ c, bs.get? tk.start = some c → isSpaceB c = false :=
        hnonspace tk (by simp)
      have hstartle' : ∀ w ∈ rest, w.start ≤ w.stop := fun w hw => hstartle w (by simp [hw])
      have horder' : SpansOrdered rest := by
        cases rest with
        | nil => trivial
        | cons u us => exact horder.2
      have htk' : ∀ w ∈ rest, tokenAt bs w.start = some w := fun w hw => htk w (by simp [hw])
      have hns' : ∀ w ∈ rest, ∀ c, bs.get? w.start = some c → isSpaceB c = false :=
        fun w hw => hnonspace w (by simp [hw])
      have hgap' : GapFrom bs rest tk.stop := by
        intro k c hk hg hcov
        have htkstop : tk.start ≤ tk.stop := hstartle tk (by simp)
        exact hgap k c (by omega) hg (by
          intro hcov'
          obtain ⟨w, hw, h1, h2⟩ := hcov'
          rcases List.mem_cons.1 hw with rfl | hw
          · omega
          · exact hcov ⟨w, hw, h1, h2⟩)
      have hcur' : CursorTo bs rest tk.stop := by
        cases rest with
        | nil =>
            intro k c hk hg
            exact hgap' k c hk hg (by
              intro hcov
              obtain ⟨w, hw, -, -⟩ := hcov
              simp at hw)
        | cons u us =>
            refine ⟨horder.1, ?_⟩
            intro k c hk hklt hg
            exact hgap' k c hk hg (by
              intro hcov
              obtain ⟨w, hw, h1, h2⟩ := hcov
              rcases List.mem_cons.1 hw with rfl | hw
              · omega
              · have huw : u.start ≤ w.start :=
                  SpansOrdered.head_le_mem_tail u us horder.2
                    (hstartle u (by simp)) (fun z hz => hstartle z (by simp [hz])) w hw
                omega)
      have hrec : tokenizeFrom bs tk.stop = some rest :=
        ih tk.stop hstartle' horder' htk' hns' hcur' hgap'
      exact scan_cons hile hpre hns htk_tk hrec

/-! ## The token's first byte and its scalar run -/

/-- The first byte of a spelled one-byte-literal span. -/
theorem get?_eq_head_of_tokSpan {bs : Bytes} {tk : Json.Token} {lit : Json.Bytes}
    (hstop : tk.stop = tk.start + lit.length) (hspan : tokSpan bs tk = lit)
    (hne : lit ≠ []) : ∃ c, bs.get? tk.start = some c ∧ lit.head? = some c := by
  have hn : tk.stop - tk.start = lit.length := by omega
  have hspan' : (bs.drop tk.start).take lit.length = lit := by
    have h := hspan
    unfold tokSpan at h
    rwa [hn] at h
  have hne0 : lit.length ≠ 0 := by
    intro h0
    exact hne (List.length_eq_zero_iff.mp h0)
  have htake : ((bs.drop tk.start).take lit.length).head? = (bs.drop tk.start).head? := by
    rw [List.head?_take]
    simp [hne0]
  rw [hspan'] at htake
  cases hlit : lit.head? with
  | none =>
      exfalso
      cases lit with
      | nil => exact hne rfl
      | cons a as => simp at hlit
  | some c =>
      refine ⟨c, ?_, rfl⟩
      simp only [List.get?]
      rw [← List.head?_drop]
      rw [← htake]
      rw [hlit]

/-- A predicate that fails at the first byte of a spelled literal fails at the
token's first byte. -/
theorem head_pred_of_tokSpan {bs : Bytes} {tk : Json.Token} {lit : Json.Bytes}
    {b : UInt8} {P : UInt8 → Bool}
    (hstop : tk.stop = tk.start + lit.length) (hspan : tokSpan bs tk = lit)
    (hne : lit ≠ []) (hhead : lit.head? = some b) (hb : P b = false) :
    ∀ c, bs.get? tk.start = some c → P c = false := by
  intro c hc
  obtain ⟨d, hd, hld⟩ := get?_eq_head_of_tokSpan hstop hspan hne
  rw [hhead] at hld
  have hbd : b = d := Option.some.inj hld
  rw [hd] at hc
  have hdc : d = c := Option.some.inj hc
  rw [← hbd] at hdc
  rw [← hdc]
  exact hb

theorem beq_false_of_toNat_ne {a b : UInt8} (h : a.toNat ≠ b.toNat) : (a == b) = false := by
  cases hb : a == b with
  | false => rfl
  | true => exact absurd (congrArg UInt8.toNat (beq_iff_eq.mp hb)) h

/-- A decimal digit byte is a scalar byte. -/
theorem isScalarByte_of_digit {c : UInt8} (h : isDigitByte c = true) :
    isScalarByte c = true := by
  unfold isDigitByte at h
  simp only [decide_eq_true_eq] at h
  have h1 : (c == 0x22) = false := beq_false_of_toNat_ne (by show c.toNat ≠ 34; omega)
  have h2 : (c == 0x2C) = false := beq_false_of_toNat_ne (by show c.toNat ≠ 44; omega)
  have h3 : (c == 0x3A) = false := beq_false_of_toNat_ne (by show c.toNat ≠ 58; omega)
  have h4 : (c == 0x5B) = false := beq_false_of_toNat_ne (by show c.toNat ≠ 91; omega)
  have h5 : (c == 0x5D) = false := beq_false_of_toNat_ne (by show c.toNat ≠ 93; omega)
  have h6 : (c == 0x7B) = false := beq_false_of_toNat_ne (by show c.toNat ≠ 123; omega)
  have h7 : (c == 0x7D) = false := beq_false_of_toNat_ne (by show c.toNat ≠ 125; omega)
  have h8 : (c == 0x20) = false := beq_false_of_toNat_ne (by show c.toNat ≠ 32; omega)
  have h9 : (c == 0x09) = false := beq_false_of_toNat_ne (by show c.toNat ≠ 9; omega)
  have h10 : (c == 0x0A) = false := beq_false_of_toNat_ne (by show c.toNat ≠ 10; omega)
  have h11 : (c == 0x0D) = false := beq_false_of_toNat_ne (by show c.toNat ≠ 13; omega)
  unfold isScalarByte isQuoteB isDelimB isSpaceB
  simp only [Sealean.Json.Stage1.isQuote, Sealean.Json.Stage1.isDelim,
    Sealean.Json.Stage1.isSpace]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  rfl

/-- The byte at the head of a nonempty span is the token's first byte. -/
theorem head_of_nonempty_tokSpan {bs : Bytes} {tk : Json.Token}
    (hne : tokSpan bs tk ≠ []) {c : UInt8} (hc : (tokSpan bs tk).head? = some c) :
    bs.get? tk.start = some c := by
  have hso : tk.stop - tk.start ≠ 0 := by
    intro h0
    apply hne
    unfold tokSpan
    rw [h0]
    rfl
  have htake : ((bs.drop tk.start).take (tk.stop - tk.start)).head? =
      (bs.drop tk.start).head? := by
    rw [List.head?_take]
    simp [hso]
  have hch : ((bs.drop tk.start).take (tk.stop - tk.start)).head? = some c := by
    unfold tokSpan at hc
    exact hc
  simp only [List.get?]
  rw [← List.head?_drop]
  rw [← htake]
  rw [hch]

/-- An RFC number starts with a digit or the minus sign. -/
theorem RfcNumber_head_digit_or_minus {l : Bytes} (h : RfcNumber l = true) :
    ∀ c, l.head? = some c → isDigitByte c = true ∨ c = 0x2D := by
  intro c hc
  cases l with
  | nil => simp at hc
  | cons a as =>
      simp only [List.head?_cons, Option.some.injEq] at hc
      subst hc
      by_cases hd : isDigitByte a = true
      · exact Or.inl hd
      · right
        by_cases hm : a = 0x2D
        · exact hm
        · exfalso
          have hdrop : dropSign (a :: as) = a :: as := by
            rw [dropSign.eq_2]
            intro cs heq
            have ha : a = 0x2D := by injection heq
            exact hm ha
          have hdr : (digitRun (a :: as)).1 = [] := by
            rw [digitRun.eq_2, if_neg hd]
          have hfalse : RfcNumber (a :: as) = false := by
            unfold RfcNumber
            rw [hdrop, intPart?.eq_1, hdr]
            rfl
          rw [hfalse] at h
          exact Bool.noConfusion h

/-- A whitespace byte fails the head test of an RFC number. -/
theorem RfcNumber_head_nonspace {l : Bytes} (h : RfcNumber l = true) :
    ∀ c, l.head? = some c → isSpaceB c = false := by
  intro c hc
  cases l with
  | nil => simp at hc
  | cons a as =>
      simp only [List.head?_cons, Option.some.injEq] at hc
      subst hc
      cases hsp : isSpaceB a with
      | false => rfl
      | true =>
          have hfalse : RfcNumber (a :: as) = false := by
            have hw : Whitespace a := whitespace_of_isSpace hsp
            rcases hw with hw | hw | hw | hw <;> subst hw <;> rfl
          rw [hfalse] at h
          exact Bool.noConfusion h

/-- A whitespace-flexible head test: every spelled token starts at a
non-whitespace byte. -/
theorem tokSpell_nonspace {bs : Bytes} {tk : Json.Token} (h : TokSpell bs tk) :
    ∀ c, bs.get? tk.start = some c → isSpaceB c = false := by
  unfold TokSpell at h
  obtain ⟨hstart30, hstop30, hle, hkind⟩ := h
  cases hk : tk.kind with
  | openBracket =>
      simp only [hk] at hkind
      obtain ⟨hstop, hspan⟩ := hkind
      exact head_pred_of_tokSpan hstop hspan (by decide) rfl (by decide)
  | closeBracket =>
      simp only [hk] at hkind
      obtain ⟨hstop, hspan⟩ := hkind
      exact head_pred_of_tokSpan hstop hspan (by decide) rfl (by decide)
  | openBrace =>
      simp only [hk] at hkind
      obtain ⟨hstop, hspan⟩ := hkind
      exact head_pred_of_tokSpan hstop hspan (by decide) rfl (by decide)
  | closeBrace =>
      simp only [hk] at hkind
      obtain ⟨hstop, hspan⟩ := hkind
      exact head_pred_of_tokSpan hstop hspan (by decide) rfl (by decide)
  | comma =>
      simp only [hk] at hkind
      obtain ⟨hstop, hspan⟩ := hkind
      exact head_pred_of_tokSpan hstop hspan (by decide) rfl (by decide)
  | colon =>
      simp only [hk] at hkind
      obtain ⟨hstop, hspan⟩ := hkind
      exact head_pred_of_tokSpan hstop hspan (by decide) rfl (by decide)
  | string =>
      simp only [hk] at hkind
      unfold StringSpell at hkind
      obtain ⟨hget, -⟩ := hkind
      intro c hc
      rw [hget] at hc
      have hc' := Option.some.inj hc
      rw [← hc']
      decide
  | number =>
      simp only [hk] at hkind
      unfold NumberSpell at hkind
      intro c hc
      have hne : tokSpan bs tk ≠ [] := by
        intro hnil
        rw [hnil, RfcNumber_nil] at hkind
        exact Bool.noConfusion hkind
      cases hspanl : tokSpan bs tk with
      | nil => exact absurd hspanl hne
      | cons d ds =>
          have hR : RfcNumber (d :: ds) = true := by rw [← hspanl]; exact hkind
          have hns : isSpaceB d = false := RfcNumber_head_nonspace hR d rfl
          have hstartbyte : bs.get? tk.start = some d :=
            head_of_nonempty_tokSpan hne (by rw [hspanl]; rfl)
          rw [hstartbyte] at hc
          have hcd : d = c := Option.some.inj hc
          rw [← hcd]
          exact hns
  | boolTrue =>
      simp only [hk] at hkind
      obtain ⟨hstop, hspan⟩ := hkind
      exact head_pred_of_tokSpan hstop hspan (by decide) rfl (by decide)
  | boolFalse =>
      simp only [hk] at hkind
      obtain ⟨hstop, hspan⟩ := hkind
      exact head_pred_of_tokSpan hstop hspan (by decide) rfl (by decide)
  | null =>
      simp only [hk] at hkind
      obtain ⟨hstop, hspan⟩ := hkind
      exact head_pred_of_tokSpan hstop hspan (by decide) rfl (by decide)

/-! ## RFC numbers consist of scalar bytes -/

theorem isScalarByte_dot : isScalarByte 0x2E = true := by decide
theorem isScalarByte_minus : isScalarByte 0x2D = true := by decide
theorem isScalarByte_plus : isScalarByte 0x2B = true := by decide
theorem isScalarByte_e : isScalarByte 0x65 = true := by decide
theorem isScalarByte_E : isScalarByte 0x45 = true := by decide

def AllScalar (l : Bytes) : Prop := ∀ c ∈ l, isScalarByte c = true

theorem AllScalar.nil : AllScalar [] := by intro c hc; simp at hc

theorem AllScalar.append {a b : Bytes} (ha : AllScalar a) (hb : AllScalar b) :
    AllScalar (a ++ b) := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · exact ha c h
  · exact hb c h

theorem AllScalar.singleton {c : UInt8} (h : isScalarByte c = true) : AllScalar [c] := by
  intro d hd
  rcases List.mem_cons.1 hd with rfl | hd
  · exact h
  · simp at hd

theorem AllScalar.of_digits {l : Bytes} (h : ∀ c ∈ l, isDigitByte c = true) :
    AllScalar l := fun c hc => isScalarByte_of_digit (h c hc)

/-- The digit run's first component and the remainder split the list, and the
first component consists of digits. -/
theorem digitRun_spec (l : Bytes) :
    l = (digitRun l).1 ++ (digitRun l).2 ∧
      ∀ c ∈ (digitRun l).1, isDigitByte c = true := by
  induction l with
  | nil =>
      rw [digitRun.eq_1]
      exact ⟨rfl, by intro c hc; simp at hc⟩
  | cons a as ih =>
      rw [digitRun.eq_2]
      by_cases hd : isDigitByte a = true
      · rw [if_pos hd]
        cases hdr : digitRun as with
        | mk d e =>
            obtain ⟨hdec, hdig⟩ := ih
            rw [hdr] at hdec hdig
            try dsimp only at hdec hdig
            try dsimp only
            constructor
            · rw [hdec]; rfl
            · intro c hc
              rcases List.mem_cons.1 hc with rfl | hc
              · exact hd
              · exact hdig c hc
      · rw [if_neg hd]
        exact ⟨rfl, by intro c hc; simp at hc⟩

/-- The sign removed by `dropSign` is a scalar prefix. -/
theorem dropSign_all (l : Bytes) : ∃ p, l = p ++ dropSign l ∧ AllScalar p := by
  cases l with
  | nil => exact ⟨[], rfl, AllScalar.nil⟩
  | cons a as =>
      by_cases ha : a = 0x2D
      · subst ha
        exact ⟨[0x2D], by simp [dropSign], AllScalar.singleton isScalarByte_minus⟩
      · refine ⟨[], ?_, AllScalar.nil⟩
        show a :: as = dropSign (a :: as)
        simp [dropSign, ha]

/-- `intPart?` consumes a nonempty scalar prefix. -/
theorem intPart?_all {l r : Bytes} (h : intPart? l = some r) :
    ∃ p, l = p ++ r ∧ AllScalar p := by
  rw [intPart?.eq_1] at h
  cases hdr : digitRun l with
  | mk d e =>
      rw [hdr] at h
      try dsimp only at h
      by_cases hemp : d.isEmpty = true
      · rw [if_pos hemp] at h
        simp at h
      · rw [if_neg hemp] at h
        by_cases hcond : d.length = 1 ∨ d.head? ≠ some 0x30
        · rw [if_pos hcond] at h
          try dsimp only at h
          have hr : r = e := (Option.some.inj h).symm
          rw [hr]
          obtain ⟨hdec, hdig⟩ := digitRun_spec l
          rw [hdr] at hdec hdig
          exact ⟨d, hdec, AllScalar.of_digits hdig⟩
        · rw [if_neg hcond] at h
          simp at h

/-- `fracPart?` consumes an optional scalar prefix. -/
theorem fracPart?_all {l r : Bytes} (h : fracPart? l = some r) :
    l = r ∨ ∃ p, l = p ++ r ∧ AllScalar p := by
  cases l with
  | nil =>
      rw [fracPart?.eq_2 ([] : Bytes) (by intro cs heq; cases heq)] at h
      left
      exact Option.some.inj h
  | cons a as =>
      by_cases ha : a = 0x2E
      · subst ha
        rw [fracPart?.eq_1] at h
        cases hdr : digitRun as with
        | mk d e =>
            rw [hdr] at h
            try dsimp only at h
            by_cases hemp : d.isEmpty = true
            · rw [if_pos hemp] at h
              simp at h
            · rw [if_neg hemp] at h
              try dsimp only at h
              right
              have hr : r = e := (Option.some.inj h).symm
              rw [hr]
              obtain ⟨hdec, hdig⟩ := digitRun_spec as
              rw [hdr] at hdec hdig
              refine ⟨[0x2E] ++ d, ?_, ?_⟩
              · rw [hdec]; rfl
              · exact AllScalar.append (AllScalar.singleton isScalarByte_dot)
                  (AllScalar.of_digits hdig)
      · left
        rw [fracPart?.eq_2 (a :: as) (by
          intro cs heq
          have ha' : a = 0x2E := by injection heq
          exact ha ha')] at h
        exact Option.some.inj h

/-- The exponent sign is a scalar prefix. -/
theorem dropExpSign_all (l : Bytes) :
    ∃ p, l = p ++ dropExpSign l ∧ AllScalar p := by
  cases l with
  | nil => exact ⟨[], rfl, AllScalar.nil⟩
  | cons a as =>
      by_cases hplus : a = 0x2B
      · subst hplus
        exact ⟨[0x2B], by simp [dropExpSign], AllScalar.singleton isScalarByte_plus⟩
      · by_cases hminus : a = 0x2D
        · subst hminus
          exact ⟨[0x2D], by simp [dropExpSign], AllScalar.singleton isScalarByte_minus⟩
        · refine ⟨[], ?_, AllScalar.nil⟩
          show a :: as = dropExpSign (a :: as)
          simp [dropExpSign, hplus, hminus]

/-- `expPart?` consumes an optional `e`/`E` scalar prefix. -/
theorem expPart?_all {l r : Bytes} (h : expPart? l = some r) :
    l = r ∨ ∃ p, l = p ++ r ∧ AllScalar p := by
  cases l with
  | nil =>
      rw [expPart?.eq_2] at h
      left
      exact Option.some.inj h
  | cons a as =>
      by_cases he : a = 0x65 ∨ a = 0x45
      · rw [expPart?.eq_1] at h
        have hcond : (a == 0x65 || a == 0x45) = true := by
          rcases he with h | h <;> subst h <;> rfl
        rw [if_pos hcond] at h
        try dsimp only at h
        obtain ⟨p, hp, hall⟩ := dropExpSign_all as
        obtain ⟨hdec, hdig⟩ := digitRun_spec (dropExpSign as)
        cases hdr : digitRun (dropExpSign as) with
        | mk d e =>
            rw [hdr] at h
            try dsimp only at h
            rw [hdr] at hdec hdig
            by_cases hemp : d.isEmpty = true
            · rw [if_pos hemp] at h
              simp at h
            · rw [if_neg hemp] at h
              try dsimp only at h
              right
              have hr : r = e := (Option.some.inj h).symm
              rw [hr]
              refine ⟨[a] ++ p ++ d, ?_, ?_⟩
              · rw [hp, hdec]
                simp [List.append_assoc]
              · rcases he with h | h
                · subst h
                  have h1 : AllScalar [0x65] := AllScalar.singleton isScalarByte_e
                  have h3 : AllScalar d := AllScalar.of_digits hdig
                  simpa [List.append_assoc] using
                    AllScalar.append h1 (AllScalar.append hall h3)
                · subst h
                  have h1 : AllScalar [0x45] := AllScalar.singleton isScalarByte_E
                  have h3 : AllScalar d := AllScalar.of_digits hdig
                  simpa [List.append_assoc] using
                    AllScalar.append h1 (AllScalar.append hall h3)
      · left
        rw [expPart?.eq_1] at h
        have hcond : ¬ ((a == 0x65 || a == 0x45) = true) := by
          intro hc
          rw [Bool.or_eq_true] at hc
          rcases hc with hc | hc
          · exact he (Or.inl (beq_iff_eq.mp hc))
          · exact he (Or.inr (beq_iff_eq.mp hc))
        rw [if_neg hcond] at h
        exact Option.some.inj h

/-- Every byte of an RFC number is scalar. -/
theorem RfcNumber_all_scalar {l : Bytes} (h : RfcNumber l = true) : AllScalar l := by
  unfold RfcNumber at h
  cases hb : (intPart? (dropSign l)).bind fracPart? with
  | none =>
      rw [hb] at h
      try dsimp only at h
      simp at h
  | some r =>
      rw [hb] at h
      try dsimp only at h
      cases he : expPart? r with
      | none =>
          rw [he] at h
          try dsimp only at h
          simp at h
      | some r' =>
          rw [he] at h
          try dsimp only at h
          have hr' : r' = [] := List.isEmpty_iff.mp h
          subst hr'
          obtain ⟨r1, hr1, hfr1⟩ := Option.bind_eq_some_iff.1 hb
          obtain ⟨p0, hp0, hall0⟩ := dropSign_all l
          obtain ⟨p1, hp1, hall1⟩ := intPart?_all hr1
          rcases fracPart?_all hfr1 with hEq | ⟨p2, hp2, hall2⟩
          · rcases expPart?_all he with hEq' | ⟨p3, hp3, hall3⟩
            · -- r = []
              have hr1nil : r1 = [] := by rw [hEq, hEq']
              rw [hp0, hp1, hr1nil, List.append_nil]
              exact AllScalar.append hall0 hall1
            · -- r = p3
              have hr : r = p3 := by rw [hp3, List.append_nil]
              have hr1' : r1 = p3 := by rw [hEq, hr]
              rw [hp0, hp1, hr1']
              exact AllScalar.append hall0 (AllScalar.append hall1 hall3)
          · rcases expPart?_all he with hEq' | ⟨p3, hp3, hall3⟩
            · -- r = []
              have hr1' : r1 = p2 := by rw [hp2, hEq', List.append_nil]
              rw [hp0, hp1, hr1']
              exact AllScalar.append hall0 (AllScalar.append hall1 hall2)
            · -- r = p3
              have hr : r = p3 := by rw [hp3, List.append_nil]
              have hr1' : r1 = p2 ++ p3 := by rw [hp2, hr]
              rw [hp0, hp1, hr1']
              exact AllScalar.append hall0 (AllScalar.append hall1
                (AllScalar.append hall2 hall3))

/-! ## The token after a value starts at a delimiter -/

/-- The kinds that begin a value. -/
def ValueStart (k : Json.Kind) : Prop :=
  k = .number ∨ k = .boolTrue ∨ k = .boolFalse ∨ k = .null

/-- The kinds that can follow a value or a key. -/
def BoundaryKind (k : Json.Kind) : Prop :=
  k = .comma ∨ k = .colon ∨ k = .closeBracket ∨ k = .closeBrace

/-- Two adjacent tokens: a value-starting token is followed by a delimiter. -/
def BoundaryPair (a b : Json.Token) : Prop := ValueStart a.kind → BoundaryKind b.kind

/-- Every adjacent pair of the list obeys the boundary relation. -/
def PairsOK (L : List Json.Token) : Prop :=
  ∀ (pre : List Json.Token) (a b : Json.Token) (post : List Json.Token),
    L = pre ++ a :: b :: post → BoundaryPair a b

/-- The head of a suffix is a delimiter, if the suffix is nonempty. -/
def HeadBoundary (L : List Json.Token) : Prop :=
  L = [] ∨ ∃ u, L.head? = some u ∧ BoundaryKind u.kind

theorem PairsOK.nil : PairsOK [] := by
  intro pre a b post h
  cases pre with
  | nil => simp at h
  | cons p ps => simp at h

theorem pairsOK_singleton (a : Json.Token) : PairsOK [a] := by
  intro pre x y post h
  cases pre with
  | nil => simp at h
  | cons p ps => simp at h

theorem PairsOK.cons {a : Json.Token} {L : List Json.Token}
    (ha : ¬ ValueStart a.kind) (h : PairsOK L) : PairsOK (a :: L) := by
  intro pre x y post hdec
  cases pre with
  | nil =>
      simp only [List.nil_append, List.cons.injEq] at hdec
      obtain ⟨hax, -⟩ := hdec
      rw [← hax]
      intro hv
      exact absurd hv ha
  | cons p ps =>
      have hL : L = ps ++ x :: y :: post := by
        have h' := hdec
        simp only [List.cons_append, List.cons.injEq] at h'
        exact h'.2
      exact h ps x y post hL

theorem PairsOK.cons_cons {a b : Json.Token} {L : List Json.Token}
    (hab : BoundaryPair a b) (h : PairsOK (b :: L)) : PairsOK (a :: b :: L) := by
  intro pre x y post hdec
  cases pre with
  | nil =>
      simp only [List.nil_append, List.cons.injEq] at hdec
      obtain ⟨hax, hby, -⟩ := hdec
      rw [← hax, ← hby]
      exact hab
  | cons p ps =>
      have hL : b :: L = ps ++ x :: y :: post := by
        have h' := hdec
        simp only [List.cons_append, List.cons.injEq] at h'
        exact h'.2
      exact h ps x y post hL

/-- In every value, body, member or object derivation, adjacent tokens obey the
boundary relation, assuming the suffix does. -/
theorem PairsOK_of_JV_bodies {bs : Bytes} :
    (∀ (ks rem : List Json.Token) (v : JValue), JV bs ks rem v →
        PairsOK rem → HeadBoundary rem → PairsOK ks) ∧
    (∀ (ks : List Json.Token) (vs : List JValue) (rem : List Json.Token),
        JArrBody bs ks vs rem → PairsOK rem → HeadBoundary rem → PairsOK ks) ∧
    (∀ (ks rem : List Json.Token) (m : Json.Bytes × JValue),
        JMem bs ks rem m → PairsOK rem → HeadBoundary rem → PairsOK ks) ∧
    (∀ (ks : List Json.Token) (ms : List (Json.Bytes × JValue)) (rem : List Json.Token),
        JObjBody bs ks ms rem → PairsOK rem → HeadBoundary rem → PairsOK ks) := by
  have hAtom' : ∀ {tk : Json.Token} {rest : List Json.Token},
      PairsOK rest → HeadBoundary rest → PairsOK (tk :: rest) := by
    intro tk rest h1 h2
    cases rest with
    | nil => exact pairsOK_singleton tk
    | cons v vs =>
        rcases h2 with hnil | ⟨u, hu, hb⟩
        · simp at hnil
        · simp only [List.head?_cons, Option.some.injEq] at hu
          subst hu
          exact PairsOK.cons_cons (fun _ => hb) h1
  have hEmptyArr : ∀ {o c : Json.Token} {rest : List Json.Token},
      o.kind = .openBracket → c.kind = .closeBracket →
      PairsOK rest → HeadBoundary rest → PairsOK (o :: c :: rest) := by
    intro o c rest hok hck h1 h2
    exact PairsOK.cons (by rw [hok]; simp [ValueStart])
      (PairsOK.cons (by rw [hck]; simp [ValueStart]) h1)
  have hEmptyObj : ∀ {o c : Json.Token} {rest : List Json.Token},
      o.kind = .openBrace → c.kind = .closeBrace →
      PairsOK rest → HeadBoundary rest → PairsOK (o :: c :: rest) := by
    intro o c rest hok hck h1 h2
    exact PairsOK.cons (by rw [hok]; simp [ValueStart])
      (PairsOK.cons (by rw [hck]; simp [ValueStart]) h1)
  have hArr : ∀ {o : Json.Token} {body rest : List Json.Token} {vs : List JValue},
      o.kind = .openBracket → JArrBody bs body vs rest →
      (PairsOK rest → HeadBoundary rest → PairsOK body) →
      PairsOK rest → HeadBoundary rest → PairsOK (o :: body) := by
    intro o body rest vs hok hb ih h1 h2
    exact PairsOK.cons (by rw [hok]; simp [ValueStart]) (ih h1 h2)
  have hObj : ∀ {o : Json.Token} {body rest : List Json.Token}
      {ms : List (Json.Bytes × JValue)},
      o.kind = .openBrace → JObjBody bs body ms rest →
      (PairsOK rest → HeadBoundary rest → PairsOK body) →
      PairsOK rest → HeadBoundary rest → PairsOK (o :: body) := by
    intro o body rest ms hok hb ih h1 h2
    exact PairsOK.cons (by rw [hok]; simp [ValueStart]) (ih h1 h2)
  have hArrLast : ∀ {vToks : List Json.Token} {v : JValue} {c : Json.Token}
      {rest : List Json.Token},
      c.kind = .closeBracket → JV bs vToks (c :: rest) v →
      (PairsOK (c :: rest) → HeadBoundary (c :: rest) → PairsOK vToks) →
      PairsOK rest → HeadBoundary rest → PairsOK vToks := by
    intro vToks v c rest hck h ih h1 h2
    exact ih (PairsOK.cons (by rw [hck]; simp [ValueStart]) h1)
      (Or.inr ⟨c, rfl, by rw [hck]; exact Or.inr (Or.inr (Or.inl rfl))⟩)
  have hArrMore : ∀ {vToks : List Json.Token} {v : JValue} {cm : Json.Token}
      {body rest : List Json.Token} {vs : List JValue},
      cm.kind = .comma → JV bs vToks (cm :: body) v → JArrBody bs body vs rest →
      (PairsOK (cm :: body) → HeadBoundary (cm :: body) → PairsOK vToks) →
      (PairsOK rest → HeadBoundary rest → PairsOK body) →
      PairsOK rest → HeadBoundary rest → PairsOK vToks := by
    intro vToks v cm body rest vs hck h hr ih1 ih2 h1 h2
    exact ih1 (PairsOK.cons (by rw [hck]; simp [ValueStart]) (ih2 h1 h2))
      (Or.inr ⟨cm, rfl, by rw [hck]; exact Or.inl rfl⟩)
  have hMem : ∀ {k c : Json.Token} {vToks rest : List Json.Token}
      {key : Json.Bytes} {val : JValue},
      TokSpell bs k → k.kind = .string → key = tokInner bs k → c.kind = .colon →
      JV bs vToks rest val →
      (PairsOK rest → HeadBoundary rest → PairsOK vToks) →
      PairsOK rest → HeadBoundary rest → PairsOK (k :: c :: vToks) := by
    intro k c vToks rest key val hsp hk hkey hck h ih h1 h2
    exact PairsOK.cons_cons (fun hv => absurd hv (by rw [hk]; simp [ValueStart]))
      (PairsOK.cons (by rw [hck]; simp [ValueStart]) (ih h1 h2))
  have hObjLast : ∀ {mToks : List Json.Token} {m : Json.Bytes × JValue}
      {c : Json.Token} {rest : List Json.Token},
      c.kind = .closeBrace → JMem bs mToks (c :: rest) m →
      (PairsOK (c :: rest) → HeadBoundary (c :: rest) → PairsOK mToks) →
      PairsOK rest → HeadBoundary rest → PairsOK mToks := by
    intro mToks m c rest hck h ih h1 h2
    exact ih (PairsOK.cons (by rw [hck]; simp [ValueStart]) h1)
      (Or.inr ⟨c, rfl, by rw [hck]; exact Or.inr (Or.inr (Or.inr rfl))⟩)
  have hObjMore : ∀ {mToks : List Json.Token} {m : Json.Bytes × JValue}
      {cm : Json.Token} {body : List Json.Token} {rest : List Json.Token}
      {ms : List (Json.Bytes × JValue)},
      cm.kind = .comma → JMem bs mToks (cm :: body) m → JObjBody bs body ms rest →
      (PairsOK (cm :: body) → HeadBoundary (cm :: body) → PairsOK mToks) →
      (PairsOK rest → HeadBoundary rest → PairsOK body) →
      PairsOK rest → HeadBoundary rest → PairsOK mToks := by
    intro mToks m cm body rest ms hck h hr ih1 ih2 h1 h2
    exact ih1 (PairsOK.cons (by rw [hck]; simp [ValueStart]) (ih2 h1 h2))
      (Or.inr ⟨cm, rfl, by rw [hck]; exact Or.inl rfl⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ks rem v h
    exact JV.rec
      (motive_1 := fun ks rem v _ => PairsOK rem → HeadBoundary rem → PairsOK ks)
      (motive_2 := fun ks vs rem _ => PairsOK rem → HeadBoundary rem → PairsOK ks)
      (motive_3 := fun ks rem m _ => PairsOK rem → HeadBoundary rem → PairsOK ks)
      (motive_4 := fun ks ms rem _ => PairsOK rem → HeadBoundary rem → PairsOK ks)
      (fun _hk h1 h2 => hAtom' h1 h2)
      (fun _hk h1 h2 => hAtom' h1 h2)
      (fun _hk h1 h2 => hAtom' h1 h2)
      (fun _h _hk _hn h1 h2 => hAtom' h1 h2)
      (fun _h _hk _hs h1 h2 => hAtom' h1 h2)
      (fun hok hck h1 h2 => hEmptyArr hok hck h1 h2)
      (fun hok hck h1 h2 => hEmptyObj hok hck h1 h2)
      (fun hok hb ih h1 h2 => hArr hok hb ih h1 h2)
      (fun hok hb ih h1 h2 => hObj hok hb ih h1 h2)
      (fun hck h ih h1 h2 => hArrLast hck h ih h1 h2)
      (fun hck h hr ih1 ih2 h1 h2 => hArrMore hck h hr ih1 ih2 h1 h2)
      (fun hsp hk hkey hck h ih h1 h2 => hMem hsp hk hkey hck h ih h1 h2)
      (fun hck h ih h1 h2 => hObjLast hck h ih h1 h2)
      (fun hck h hr ih1 ih2 h1 h2 => hObjMore hck h hr ih1 ih2 h1 h2)
      h
  · intro ks vs rem h
    exact JArrBody.rec
      (motive_1 := fun ks rem v _ => PairsOK rem → HeadBoundary rem → PairsOK ks)
      (motive_2 := fun ks vs rem _ => PairsOK rem → HeadBoundary rem → PairsOK ks)
      (motive_3 := fun ks rem m _ => PairsOK rem → HeadBoundary rem → PairsOK ks)
      (motive_4 := fun ks ms rem _ => PairsOK rem → HeadBoundary rem → PairsOK ks)
      (fun _hk h1 h2 => hAtom' h1 h2)
      (fun _hk h1 h2 => hAtom' h1 h2)
      (fun _hk h1 h2 => hAtom' h1 h2)
      (fun _h _hk _hn h1 h2 => hAtom' h1 h2)
      (fun _h _hk _hs h1 h2 => hAtom' h1 h2)
      (fun hok hck h1 h2 => hEmptyArr hok hck h1 h2)
      (fun hok hck h1 h2 => hEmptyObj hok hck h1 h2)
      (fun hok hb ih h1 h2 => hArr hok hb ih h1 h2)
      (fun hok hb ih h1 h2 => hObj hok hb ih h1 h2)
      (fun hck h ih h1 h2 => hArrLast hck h ih h1 h2)
      (fun hck h hr ih1 ih2 h1 h2 => hArrMore hck h hr ih1 ih2 h1 h2)
      (fun hsp hk hkey hck h ih h1 h2 => hMem hsp hk hkey hck h ih h1 h2)
      (fun hck h ih h1 h2 => hObjLast hck h ih h1 h2)
      (fun hck h hr ih1 ih2 h1 h2 => hObjMore hck h hr ih1 ih2 h1 h2)
      h
  · intro ks rem m h
    exact JMem.rec
      (motive_1 := fun ks rem v _ => PairsOK rem → HeadBoundary rem → PairsOK ks)
      (motive_2 := fun ks vs rem _ => PairsOK rem → HeadBoundary rem → PairsOK ks)
      (motive_3 := fun ks rem m _ => PairsOK rem → HeadBoundary rem → PairsOK ks)
      (motive_4 := fun ks ms rem _ => PairsOK rem → HeadBoundary rem → PairsOK ks)
      (fun _hk h1 h2 => hAtom' h1 h2)
      (fun _hk h1 h2 => hAtom' h1 h2)
      (fun _hk h1 h2 => hAtom' h1 h2)
      (fun _h _hk _hn h1 h2 => hAtom' h1 h2)
      (fun _h _hk _hs h1 h2 => hAtom' h1 h2)
      (fun hok hck h1 h2 => hEmptyArr hok hck h1 h2)
      (fun hok hck h1 h2 => hEmptyObj hok hck h1 h2)
      (fun hok hb ih h1 h2 => hArr hok hb ih h1 h2)
      (fun hok hb ih h1 h2 => hObj hok hb ih h1 h2)
      (fun hck h ih h1 h2 => hArrLast hck h ih h1 h2)
      (fun hck h hr ih1 ih2 h1 h2 => hArrMore hck h hr ih1 ih2 h1 h2)
      (fun hsp hk hkey hck h ih h1 h2 => hMem hsp hk hkey hck h ih h1 h2)
      (fun hck h ih h1 h2 => hObjLast hck h ih h1 h2)
      (fun hck h hr ih1 ih2 h1 h2 => hObjMore hck h hr ih1 ih2 h1 h2)
      h
  · intro ks ms rem h
    exact JObjBody.rec
      (motive_1 := fun ks rem v _ => PairsOK rem → HeadBoundary rem → PairsOK ks)
      (motive_2 := fun ks vs rem _ => PairsOK rem → HeadBoundary rem → PairsOK ks)
      (motive_3 := fun ks rem m _ => PairsOK rem → HeadBoundary rem → PairsOK ks)
      (motive_4 := fun ks ms rem _ => PairsOK rem → HeadBoundary rem → PairsOK ks)
      (fun _hk h1 h2 => hAtom' h1 h2)
      (fun _hk h1 h2 => hAtom' h1 h2)
      (fun _hk h1 h2 => hAtom' h1 h2)
      (fun _h _hk _hn h1 h2 => hAtom' h1 h2)
      (fun _h _hk _hs h1 h2 => hAtom' h1 h2)
      (fun hok hck h1 h2 => hEmptyArr hok hck h1 h2)
      (fun hok hck h1 h2 => hEmptyObj hok hck h1 h2)
      (fun hok hb ih h1 h2 => hArr hok hb ih h1 h2)
      (fun hok hb ih h1 h2 => hObj hok hb ih h1 h2)
      (fun hck h ih h1 h2 => hArrLast hck h ih h1 h2)
      (fun hck h hr ih1 ih2 h1 h2 => hArrMore hck h hr ih1 ih2 h1 h2)
      (fun hsp hk hkey hck h ih h1 h2 => hMem hsp hk hkey hck h ih h1 h2)
      (fun hck h ih h1 h2 => hObjLast hck h ih h1 h2)
      (fun hck h hr ih1 ih2 h1 h2 => hObjMore hck h hr ih1 ih2 h1 h2)
      h

/-- Adjacent-pair boundaries at the document level. -/
theorem pairsOK_of_JVDoc {bs : Bytes} {toks : List Json.Token} {v : JValue}
    (h : JV bs toks [] v) : PairsOK toks :=
  (PairsOK_of_JV_bodies (bs := bs)).1 toks [] v h PairsOK.nil (Or.inl rfl)

/-- A delimiter token starts at a non-scalar byte. -/
theorem scalar_false_of_boundary {bs : Bytes} {tk : Json.Token} (h : TokSpell bs tk)
    (hb : BoundaryKind tk.kind) : ∀ c, bs.get? tk.start = some c → isScalarByte c = false := by
  unfold TokSpell at h
  obtain ⟨hstart30, hstop30, hle, hkind⟩ := h
  rcases hb with hk | hk | hk | hk
  · simp only [hk] at hkind
    obtain ⟨hstop, hspan⟩ := hkind
    exact head_pred_of_tokSpan hstop hspan (by decide) rfl (by decide)
  · simp only [hk] at hkind
    obtain ⟨hstop, hspan⟩ := hkind
    exact head_pred_of_tokSpan hstop hspan (by decide) rfl (by decide)
  · simp only [hk] at hkind
    obtain ⟨hstop, hspan⟩ := hkind
    exact head_pred_of_tokSpan hstop hspan (by decide) rfl (by decide)
  · simp only [hk] at hkind
    obtain ⟨hstop, hspan⟩ := hkind
    exact head_pred_of_tokSpan hstop hspan (by decide) rfl (by decide)

/-! ## Locating a token and its successor -/

theorem mem_decomp {l : List Json.Token} {tk : Json.Token} (h : tk ∈ l) :
    ∃ pre post, l = pre ++ tk :: post := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨[], xs, rfl⟩
      · obtain ⟨pre, post, hp⟩ := ih h
        exact ⟨x :: pre, post, by simp [hp]⟩

/-- Splitting a span-ordered list at a token: the prefix stops before it, and
its successor (when present) starts at or after it and orders the rest. -/
theorem spans_decomp {L : List Json.Token} (h : SpansOrdered L)
    (hsl : ∀ w ∈ L, w.start ≤ w.stop)
    (pre : List Json.Token) (tk : Json.Token) (post : List Json.Token)
    (hL : L = pre ++ tk :: post) :
    (∀ w ∈ pre, w.stop ≤ tk.start) ∧
    (post = [] ∨ ∃ u rest, post = u :: rest ∧ tk.stop ≤ u.start ∧
      SpansOrdered (u :: rest) ∧ ∀ w ∈ rest, u.start ≤ w.start) := by
  induction pre generalizing L with
  | nil =>
      subst hL
      constructor
      · intro w hw
        exact absurd hw List.not_mem_nil
      · cases post with
        | nil => exact Or.inl rfl
        | cons u rest =>
            have hh := h
            simp [SpansOrdered] at hh
            exact Or.inr ⟨u, rest, rfl, hh.1, hh.2,
              SpansOrdered.head_le_mem_tail u rest hh.2 (hsl u (by simp))
                (fun w hw => hsl w (List.mem_cons_of_mem tk (List.mem_cons_of_mem u hw)))⟩
  | cons p ps ih =>
      have h' : SpansOrdered (ps ++ tk :: post) := by
        have hh := h
        rw [hL] at hh
        cases ps with
        | nil => simpa [SpansOrdered] using hh.2
        | cons q qs => simpa [SpansOrdered] using hh.2
      have hsl' : ∀ w ∈ ps ++ tk :: post, w.start ≤ w.stop := by
        intro w hw
        exact hsl w (by rw [hL]; simp [hw])
      obtain ⟨hpre, hpost⟩ := ih h' hsl' rfl
      refine ⟨?_, hpost⟩
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · cases ps with
        | nil =>
            have hh := h
            rw [hL] at hh
            simp [SpansOrdered] at hh
            exact hh.1
        | cons q qs =>
            have hh := h
            rw [hL] at hh
            simp [SpansOrdered] at hh
            have hq : q.stop ≤ tk.start := hpre q (by simp)
            have hs : q.start ≤ q.stop := hsl q (by
              rw [hL]
              exact List.mem_append_left _ (by simp))
            omega
      · exact hpre w hw

/-- A whitespace byte is not a scalar byte. -/
theorem scalar_false_of_space {c : UInt8} (h : isSpaceB c = true) :
    isScalarByte c = false := by
  unfold isScalarByte
  rw [h]
  simp

/-- The byte after a value-starting token is not a scalar byte. -/
theorem stop_boundary {bs : Bytes} {toks : List Json.Token} {v : JValue}
    (hsp : ToksSpell ⟨bs, toks⟩) (hjv : JV bs toks [] v)
    {tk : Json.Token} (hmem : tk ∈ toks) (hval : ValueStart tk.kind) :
    ∀ c, bs.get? tk.stop = some c → isScalarByte c = false := by
  obtain ⟨hspell, horder, hgap, hstoplen⟩ := hsp
  have hsl : ∀ w ∈ toks, w.start ≤ w.stop := fun w hw => (hspell w hw).2.2.1
  have htk : TokSpell bs tk := hspell tk hmem
  have hstartle : tk.start ≤ tk.stop := htk.2.2.1
  obtain ⟨pre, post, hL⟩ := mem_decomp hmem
  obtain ⟨hpre, hpost⟩ := spans_decomp horder hsl pre tk post hL
  have hpairs : PairsOK toks := pairsOK_of_JVDoc hjv
  intro c hc
  by_cases hcov : Covered toks tk.stop
  · obtain ⟨w, hw, h1, h2⟩ := hcov
    have hwtk : w ∈ tk :: post := by
      have : w ∈ pre ++ tk :: post := by rw [← hL]; exact hw
      rcases List.mem_append.1 this with hwpre | hwtk
      · have := hpre w hwpre
        omega
      · exact hwtk
    have hwpost : w ∈ post := by
      rcases List.mem_cons.1 hwtk with rfl | hwpost
      · omega
      · exact hwpost
    obtain ⟨u, rest, hpost', htu, hord, huw⟩ := hpost.resolve_left (by
      intro hnil
      rw [hnil] at hwpost
      simp at hwpost)
    have hwrest : w ∈ u :: rest := by rw [← hpost']; exact hwpost
    have hu_le : u.start ≤ w.start := by
      rcases List.mem_cons.1 hwrest with rfl | hwrest
      · exact Nat.le_refl _
      · exact huw w hwrest
    have hstart_le : tk.stop ≤ u.start := htu
    have hueq : u.start = tk.stop := by omega
    have hbk : BoundaryKind u.kind :=
      hpairs pre tk u rest (by rw [hL, hpost']) hval
    have hspellu : TokSpell bs u := hspell u (by rw [hL]; simp [hpost'])
    exact scalar_false_of_boundary hspellu hbk c (by rw [hueq]; exact hc)
  · exact scalar_false_of_space (isSpace_of_whitespace (hgap tk.stop c hc hcov))

/-- When the span's bytes are scalar and the byte after it is not, the maximal
scalar run is exactly the span. -/
theorem scalarEnd_eq_stop_of_span {bs : Bytes} {k : Json.Kind} {s e : Nat}
    (hstart : s ≤ e) (hstoplen : e ≤ bs.length)
    (hscalar : AllScalar (tokSpan bs ⟨k, s, e⟩))
    (hbnd : ∀ c, bs.get? e = some c → isScalarByte c = false) :
    scalarEnd bs s = e := by
  have hge : e - s ≤ ((bs.drop s).takeWhile isScalarByte).length := by
    apply le_takeWhile_length
    · rw [List.length_drop]; omega
    · intro m c hm hg
      have hgetk : (tokSpan bs ⟨k, s, e⟩).get? m = some c := by
        unfold tokSpan
        simp only [List.get?] at hg ⊢
        rw [List.getElem?_take]
        rw [if_pos hm]
        exact hg
      exact hscalar c (List.mem_of_getElem? (by simpa only [List.get?] using hgetk))
  have hle : ((bs.drop s).takeWhile isScalarByte).length ≤ e - s := by
    by_cases hlt : e < bs.length
    · obtain ⟨c, hc⟩ : ∃ c, bs.get? e = some c := by
        refine ⟨bs[e], ?_⟩
        simp only [List.get?]
        exact List.getElem?_eq_getElem hlt
      have hdropc : (bs.drop s).get? (e - s) = some c := by
        simp only [List.get?] at hc ⊢
        rw [List.getElem?_drop]
        rw [show s + (e - s) = e by omega]
        exact hc
      exact takeWhile_length_le_of_stop hdropc (hbnd c hc)
    · have := takeWhile_length_le isScalarByte (bs.drop s)
      rw [List.length_drop] at this
      omega
  unfold scalarEnd
  omega

/-- The tokenizer's number branch finds the number token. -/
theorem tokenAt_number_aux {bs : Bytes} {s e : Nat} {c : UInt8}
    (hget : bs.get? s = some c)
    (h5b : (c == 0x5B) = false) (h5d : (c == 0x5D) = false)
    (h7b : (c == 0x7B) = false) (h7d : (c == 0x7D) = false)
    (h2c : (c == 0x2C) = false) (h3a : (c == 0x3A) = false)
    (hq : isQuoteB c = false) (h74 : (c == 0x74) = false)
    (h66 : (c == 0x66) = false) (h6e : (c == 0x6E) = false)
    (hnum : (c == 0x2D || isDigitByte c) = true)
    (hr : RfcNumber (runOf bs s) = true) (hse : scalarEnd bs s = e) :
    tokenAt bs s = some ⟨.number, s, e⟩ := by
  unfold tokenAt
  simp only [hget, h5b, h5d, h7b, h7d, h2c, h3a, hq, h74, h66, h6e, hnum,
    hr, Bool.false_eq_true, if_false, if_true, hse]

/-- Digits and the minus sign are not the tokenizer's earlier branch bytes. -/
theorem number_branch_facts {c : UInt8} (hd : isDigitByte c = true ∨ c = 0x2D) :
    (c == 0x5B) = false ∧ (c == 0x5D) = false ∧ (c == 0x7B) = false ∧
    (c == 0x7D) = false ∧ (c == 0x2C) = false ∧ (c == 0x3A) = false ∧
    isQuoteB c = false ∧ (c == 0x74) = false ∧ (c == 0x66) = false ∧
    (c == 0x6E) = false ∧ (c == 0x2D || isDigitByte c) = true := by
  rcases hd with hd | hm
  · have hd0 : isDigitByte c = true := hd
    unfold isDigitByte at hd
    simp only [decide_eq_true_eq] at hd
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact beq_false_of_toNat_ne (by show c.toNat ≠ 91; omega)
    · exact beq_false_of_toNat_ne (by show c.toNat ≠ 93; omega)
    · exact beq_false_of_toNat_ne (by show c.toNat ≠ 123; omega)
    · exact beq_false_of_toNat_ne (by show c.toNat ≠ 125; omega)
    · exact beq_false_of_toNat_ne (by show c.toNat ≠ 44; omega)
    · exact beq_false_of_toNat_ne (by show c.toNat ≠ 58; omega)
    · unfold isQuoteB Sealean.Json.Stage1.isQuote
      exact beq_false_of_toNat_ne (by show c.toNat ≠ 34; omega)
    · exact beq_false_of_toNat_ne (by show c.toNat ≠ 116; omega)
    · exact beq_false_of_toNat_ne (by show c.toNat ≠ 102; omega)
    · exact beq_false_of_toNat_ne (by show c.toNat ≠ 110; omega)
    · rw [Bool.or_eq_true]; exact Or.inr hd0
  · subst hm
    decide

/-- A string scan always advances past at least the closing quote. -/
theorem scanAhead_pos {l : List UInt8} {k : Nat} (h : scanAhead l = some k) : 0 < k := by
  rw [scanAhead.eq_def] at h
  repeat' split at h
  all_goals try (simp at h)
  all_goals try (rw [Option.map_eq_some_iff] at h)
  all_goals try (obtain ⟨k', -, hk⟩ := h)
  all_goals omega

/-- The tokenizer finds every spelled token at its start. -/
theorem tokenAt_eq_of_tokSpell {bs : Bytes} {toks : List Json.Token} {v : JValue}
    (hsp : ToksSpell ⟨bs, toks⟩) (hjv : JV bs toks [] v)
    {tk : Json.Token} (hmem : tk ∈ toks) : tokenAt bs tk.start = some tk := by
  have hsp0 := hsp
  obtain ⟨hspell, horder, hgap, hstoplen⟩ := hsp
  have htk : TokSpell bs tk := hspell tk hmem
  obtain ⟨k, s, e⟩ := tk
  unfold TokSpell at htk
  obtain ⟨hstart30, hstop30, hstartle, hkind⟩ := htk
  have hstartle' : s ≤ e := hstartle
  have hstoplen' : e ≤ bs.length := hstoplen ⟨k, s, e⟩ hmem
  cases hk : k with
  | openBracket =>
      simp only [hk] at hkind
      obtain ⟨hstop, hspan⟩ := hkind
      have hstop' : e = s + 1 := by
        have h := hstop
        dsimp only at h
        omega
      obtain ⟨c, hc, hcl⟩ := get?_eq_head_of_tokSpan hstop hspan (by decide)
      simp only [List.head?_cons, Option.some.injEq] at hcl
      subst hcl
      simp [tokenAt, hc, hk, hstop']
  | closeBracket =>
      simp only [hk] at hkind
      obtain ⟨hstop, hspan⟩ := hkind
      have hstop' : e = s + 1 := by
        have h := hstop
        dsimp only at h
        omega
      obtain ⟨c, hc, hcl⟩ := get?_eq_head_of_tokSpan hstop hspan (by decide)
      simp only [List.head?_cons, Option.some.injEq] at hcl
      subst hcl
      simp [tokenAt, hc, hk, hstop']
  | openBrace =>
      simp only [hk] at hkind
      obtain ⟨hstop, hspan⟩ := hkind
      have hstop' : e = s + 1 := by
        have h := hstop
        dsimp only at h
        omega
      obtain ⟨c, hc, hcl⟩ := get?_eq_head_of_tokSpan hstop hspan (by decide)
      simp only [List.head?_cons, Option.some.injEq] at hcl
      subst hcl
      simp [tokenAt, hc, hk, hstop']
  | closeBrace =>
      simp only [hk] at hkind
      obtain ⟨hstop, hspan⟩ := hkind
      have hstop' : e = s + 1 := by
        have h := hstop
        dsimp only at h
        omega
      obtain ⟨c, hc, hcl⟩ := get?_eq_head_of_tokSpan hstop hspan (by decide)
      simp only [List.head?_cons, Option.some.injEq] at hcl
      subst hcl
      simp [tokenAt, hc, hk, hstop']
  | comma =>
      simp only [hk] at hkind
      obtain ⟨hstop, hspan⟩ := hkind
      have hstop' : e = s + 1 := by
        have h := hstop
        dsimp only at h
        omega
      obtain ⟨c, hc, hcl⟩ := get?_eq_head_of_tokSpan hstop hspan (by decide)
      simp only [List.head?_cons, Option.some.injEq] at hcl
      subst hcl
      simp [tokenAt, hc, hk, hstop']
  | colon =>
      simp only [hk] at hkind
      obtain ⟨hstop, hspan⟩ := hkind
      have hstop' : e = s + 1 := by
        have h := hstop
        dsimp only at h
        omega
      obtain ⟨c, hc, hcl⟩ := get?_eq_head_of_tokSpan hstop hspan (by decide)
      simp only [List.head?_cons, Option.some.injEq] at hcl
      subst hcl
      simp [tokenAt, hc, hk, hstop']
  | string =>
      simp only [hk] at hkind
      unfold StringSpell at hkind
      obtain ⟨hget, hscan⟩ := hkind
      have hq : isQuoteB 0x22 = true := by decide
      have hpos : 0 < e - s - 1 := scanAhead_pos hscan
      have hs1 : s + 1 + (e - s - 1) = e := by omega
      simp [tokenAt, hget, hq, hscan, hs1, hstoplen', hk]
  | number =>
      simp only [hk] at hkind
      unfold NumberSpell at hkind
      have hkind' : RfcNumber (tokSpan bs ⟨k, s, e⟩) = true := by rw [hk]; exact hkind
      have hbnd' : ∀ c, bs.get? e = some c → isScalarByte c = false := by
        intro c hc
        exact stop_boundary hsp0 hjv hmem (Or.inl hk) c hc
      have hscalar : AllScalar (tokSpan bs ⟨k, s, e⟩) := RfcNumber_all_scalar hkind'
      have hse : scalarEnd bs s = e :=
        scalarEnd_eq_stop_of_span (k := k) hstartle' hstoplen' hscalar hbnd'
      have hne : tokSpan bs ⟨k, s, e⟩ ≠ [] := by
        intro hnil
        rw [hnil, RfcNumber_nil] at hkind'
        exact Bool.noConfusion hkind'
      cases hspanl : tokSpan bs ⟨k, s, e⟩ with
      | nil => exact absurd hspanl hne
      | cons c cs =>
          have hR : RfcNumber (c :: cs) = true := by rw [← hspanl]; exact hkind'
          have hcbyte : bs.get? s = some c :=
            head_of_nonempty_tokSpan hne (by rw [hspanl]; rfl)
          have hdm := RfcNumber_head_digit_or_minus hR c rfl
          obtain ⟨h5b, h5d, h7b, h7d, h2c, h3a, hq, h74, h66, h6e, hnum⟩ :=
            number_branch_facts hdm
          have hrun : runOf bs s = c :: cs := by
            show (bs.drop s).take (scalarEnd bs s - s) = c :: cs
            rw [hse]
            exact hspanl
          have hreq : RfcNumber (runOf bs s) = true := by rw [hrun]; exact hR
          simpa [hk] using tokenAt_number_aux hcbyte h5b h5d h7b h7d h2c h3a hq h74
            h66 h6e hnum hreq hse
  | boolTrue =>
      simp only [hk] at hkind
      obtain ⟨hstop, hspan⟩ := hkind
      have hstop' : e = s + 4 := by
        have h := hstop
        dsimp only at h
        omega
      have hspan' : tokSpan bs ⟨k, s, e⟩ = [0x74, 0x72, 0x75, 0x65] := by
        rw [hk]; exact hspan
      have hbnd' : ∀ c, bs.get? e = some c → isScalarByte c = false := by
        intro c hc
        exact stop_boundary hsp0 hjv hmem (Or.inr (Or.inl hk)) c hc
      have hscalar : AllScalar (tokSpan bs ⟨k, s, e⟩) := by
        rw [hspan']
        intro c hc'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl | rfl | rfl <;> decide
      have hse : scalarEnd bs s = e :=
        scalarEnd_eq_stop_of_span (k := k) hstartle' hstoplen' hscalar hbnd'
      have hrun : runOf bs s = [0x74, 0x72, 0x75, 0x65] := by
        show (bs.drop s).take (scalarEnd bs s - s) = _
        rw [hse]
        change (bs.drop s).take (e - s) = _
        exact hspan'
      obtain ⟨c, hc, hcl⟩ := get?_eq_head_of_tokSpan hstop hspan (by decide)
      simp only [List.head?_cons, Option.some.injEq] at hcl
      subst hcl
      simp [tokenAt, hc, hk, hstop', hrun, hse, (by decide : isQuoteB 0x74 = false)]
  | boolFalse =>
      simp only [hk] at hkind
      obtain ⟨hstop, hspan⟩ := hkind
      have hstop' : e = s + 5 := by
        have h := hstop
        dsimp only at h
        omega
      have hspan' : tokSpan bs ⟨k, s, e⟩ = [0x66, 0x61, 0x6C, 0x73, 0x65] := by
        rw [hk]; exact hspan
      have hbnd' : ∀ c, bs.get? e = some c → isScalarByte c = false := by
        intro c hc
        exact stop_boundary hsp0 hjv hmem (Or.inr (Or.inr (Or.inl hk))) c hc
      have hscalar : AllScalar (tokSpan bs ⟨k, s, e⟩) := by
        rw [hspan']
        intro c hc'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl | rfl | rfl | rfl <;> decide
      have hse : scalarEnd bs s = e :=
        scalarEnd_eq_stop_of_span (k := k) hstartle' hstoplen' hscalar hbnd'
      have hrun : runOf bs s = [0x66, 0x61, 0x6C, 0x73, 0x65] := by
        show (bs.drop s).take (scalarEnd bs s - s) = _
        rw [hse]
        change (bs.drop s).take (e - s) = _
        exact hspan'
      obtain ⟨c, hc, hcl⟩ := get?_eq_head_of_tokSpan hstop hspan (by decide)
      simp only [List.head?_cons, Option.some.injEq] at hcl
      subst hcl
      simp [tokenAt, hc, hk, hstop', hrun, hse,
        (by decide : ((0x66 : UInt8) == 0x74) = false),
        (by decide : isQuoteB 0x66 = false)]
  | null =>
      simp only [hk] at hkind
      obtain ⟨hstop, hspan⟩ := hkind
      have hstop' : e = s + 4 := by
        have h := hstop
        dsimp only at h
        omega
      have hspan' : tokSpan bs ⟨k, s, e⟩ = [0x6E, 0x75, 0x6C, 0x6C] := by
        rw [hk]; exact hspan
      have hbnd' : ∀ c, bs.get? e = some c → isScalarByte c = false := by
        intro c hc
        exact stop_boundary hsp0 hjv hmem (Or.inr (Or.inr (Or.inr hk))) c hc
      have hscalar : AllScalar (tokSpan bs ⟨k, s, e⟩) := by
        rw [hspan']
        intro c hc'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl | rfl | rfl <;> decide
      have hse : scalarEnd bs s = e :=
        scalarEnd_eq_stop_of_span (k := k) hstartle' hstoplen' hscalar hbnd'
      have hrun : runOf bs s = [0x6E, 0x75, 0x6C, 0x6C] := by
        show (bs.drop s).take (scalarEnd bs s - s) = _
        rw [hse]
        change (bs.drop s).take (e - s) = _
        exact hspan'
      obtain ⟨c, hc, hcl⟩ := get?_eq_head_of_tokSpan hstop hspan (by decide)
      simp only [List.head?_cons, Option.some.injEq] at hcl
      subst hcl
      simp [tokenAt, hc, hk, hstop', hrun, hse,
        (by decide : ((0x6E : UInt8) == 0x74) = false),
        (by decide : ((0x6E : UInt8) == 0x66) = false),
        (by decide : isQuoteB 0x6E = false)]

/-- The walk's canonical tokenization of every accepted document. -/
theorem tokenize_eq_of_valid {bs : Bytes} {toks : List Json.Token} {v : JValue}
    (h30 : bs.length < 2 ^ 30) (hjv : JV bs toks [] v) (hsp : ToksSpell ⟨bs, toks⟩) :
    tokenize bs = some toks := by
  have hsp0 := hsp
  obtain ⟨hspell, horder, hgap, hstoplen⟩ := hsp
  have hsl : ∀ w ∈ toks, w.start ≤ w.stop := fun w hw => (hspell w hw).2.2.1
  have htk : ∀ w ∈ toks, tokenAt bs w.start = some w :=
    fun w hw => tokenAt_eq_of_tokSpell hsp0 hjv hw
  have hns : ∀ w ∈ toks, ∀ c, bs.get? w.start = some c → isSpaceB c = false :=
    fun w hw => tokSpell_nonspace (hspell w hw)
  have hgap0 : GapFrom bs toks 0 := by
    intro j c _ hc hcov
    exact isSpace_of_whitespace (hgap j c hc hcov)
  have hcur0 : CursorTo bs toks 0 := by
    cases toks with
    | nil =>
        intro k c _ hc
        exact hgap0 k c (Nat.zero_le _) hc (by
          intro hcov
          obtain ⟨w, hw, -, -⟩ := hcov
          simp at hw)
    | cons tk rest =>
        refine ⟨Nat.zero_le _, ?_⟩
        intro k c _ hk hc
        exact hgap0 k c (Nat.zero_le _) hc (by
          intro hcov
          obtain ⟨w, hw, h1, h2⟩ := hcov
          rcases List.mem_cons.1 hw with rfl | hw
          · omega
          · -- w in rest starts after tk
            have hmono : tk.start ≤ w.start :=
              SpansOrdered.head_le_mem_tail tk rest horder
                (hsl tk (by simp)) (fun z hz => hsl z (by simp [hz])) w hw
            omega)
  have hres := scan_all toks 0 hsl horder htk hns hcur0 hgap0
  simpa [tokenize] using hres

/-! ## Tokenizer soundness, observation and record agreement -/

theorem tokenize_sound {bs : Bytes} {toks : List Json.Token}
    (h30 : bs.length < 2 ^ 30) (h : tokenize bs = some toks) :
    ToksSpell ⟨bs, toks⟩ := by
  obtain ⟨hspall, horder, hmono, hstop, hgap⟩ := spellFrom_tokenizeFrom h30 0 toks h
  exact ⟨hspall, horder, fun j c hg hcov => hgap j c hg (Nat.zero_le j) hcov, hstop⟩

theorem tokenize_canonical {bs : Bytes} {toks : List Json.Token} {v : JValue}
    (h30 : bs.length < 2 ^ 30) (h : ValidDocument ⟨bs, toks⟩ v) :
    tokenize bs = some toks := by
  obtain ⟨hsp, hjv⟩ := h
  exact tokenize_eq_of_valid h30 hjv hsp

/-! ## Observation and ABI helpers -/

theorem walkTokens_some {bs : Bytes} {toks : List Json.Token}
    (h : tokenize bs = some toks) : walkTokens bs = toks := by
  simp [walkTokens, h]

theorem walkTokens_none {bs : Bytes} (h : tokenize bs = none) : walkTokens bs = [] := by
  simp [walkTokens, h]

theorem not_structValid_nil : ¬ StructValid [] := by
  intro h
  cases h

/-- A status-parameterised refusal whose offset is inside a word is a
well-formed header payload. -/
theorem refusalOf_wf (st : Json.Status) (off : Nat) (hoff : off < 2 ^ 64) :
    (refusalOf st off).reason < 256 ∧ (refusalOf st off).found < 256 ∧
    (refusalOf st off).lit < 256 ∧ (refusalOf st off).offset < 2 ^ 64 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [refusalOf, refusalCode]
    cases st <;> decide
  · simp [refusalOf]
  · simp [refusalOf]
  · simpa [refusalOf] using hoff

/-- A start offset of the walk's token list stays inside a word. -/
theorem tokenStartAt_walk_lt (l : Limits) (bs : Bytes)
    (h30 : bs.length < 2 ^ 30) (k : Nat) :
    tokenStartAt (walkTokens bs) k < 2 ^ 64 := by
  cases htok : tokenize bs with
  | none =>
      have hwt : walkTokens bs = [] := walkTokens_none htok
      rw [hwt]
      unfold tokenStartAt
      simp only [List.get?]
      simp
  | some toks =>
      have hwt : walkTokens bs = toks := walkTokens_some htok
      have hsp := tokenize_sound h30 htok
      rw [hwt]
      unfold tokenStartAt
      cases hget : toks.get? k with
      | none => decide
      | some tk =>
          have hmem : tk ∈ toks := List.mem_of_getElem? hget
          have hstart : tk.start < 2 ^ 30 := (hsp.1 tk hmem).1
          show tk.start < 2 ^ 64
          omega

/-- The walk observation's tokens are empty or exactly the walk's tokens. -/
theorem walkObservation_tokens_cases (l : Limits) (bs : Bytes) :
    (walkObservation l bs).tokens = [] ∨ (walkObservation l bs).tokens = walkTokens bs := by
  have hobs : walkObservation l bs = observe l (walkDoc bs) := rfl
  by_cases h1 : l.maxInput < bs.length
  · left
    rw [hobs, observe_eq_inputTooLong h1]
  · by_cases h2 : l.maxTokens < (walkDoc bs).toks.length
    · left
      rw [hobs, observe_eq_outOfCapacity h1 h2]
    · by_cases h3 : (docRun l (walkDoc bs)).1 = (walkDoc bs).toks.length
      · by_cases h4 : (docRun l (walkDoc bs)).2 = [.docDone]
        · right
          rw [hobs, observe_eq_ok h1 h2 h3 h4]
          rfl
        · left
          rw [hobs, observe_eq_invalid_done h1 h2 h3 h4]
      · by_cases h5 : driveInf [.docValue] (tapeKinds (walkDoc bs).toks) = some [.docDone]
        · left
          rw [hobs, observe_eq_depthExceeded h1 h2 h3 h5]
        · left
          rw [hobs, observe_eq_invalid_short h1 h2 h3 h5]

/-- Every token the walk exposes is inside its thirty bits. -/
theorem walk_tokens_wellFormed (l : Limits) (bs : Bytes)
    (h30 : bs.length < 2 ^ 30) :
    Abi.TokensWellFormed (walkObservation l bs).tokens := by
  have hcases := walkObservation_tokens_cases l bs
  rcases hcases with hnil | hwt
  · rw [hnil]
    intro t ht
    simp at ht
  · rw [hwt]
    cases htok : tokenize bs with
    | none =>
        have hw : walkTokens bs = [] := walkTokens_none htok
        rw [hw]
        intro t ht
        simp at ht
    | some toks =>
        have hw : walkTokens bs = toks := walkTokens_some htok
        rw [hw]
        have hsp := tokenize_sound h30 htok
        intro t ht
        exact ⟨(hsp.1 t ht).1, (hsp.1 t ht).2.1⟩

theorem walk_simulation (l : Limits) (bs : Bytes) (h30 : bs.length < 2 ^ 30) :
    ((walkObservation l bs).status = .ok →
      ∃ toks v, tokenize bs = some toks ∧ ValidDocument ⟨bs, toks⟩ v ∧
        withinLimits l bs v ∧ (walkObservation l bs).tokens = toks) ∧
    ((walkObservation l bs).status = .invalid →
      ¬ ∃ toks v, ValidDocument ⟨bs, toks⟩ v) ∧
    ((walkObservation l bs).status = .inputTooLong ↔ l.maxInput < bs.length) ∧
    ((walkObservation l bs).status = .outOfCapacity ↔
      bs.length ≤ l.maxInput ∧ l.maxTokens < (walkTokens bs).length) ∧
    ((walkObservation l bs).status = .depthExceeded ↔
      bs.length ≤ l.maxInput ∧ (walkTokens bs).length ≤ l.maxTokens ∧
        (∃ v, ValidDocument ⟨bs, walkTokens bs⟩ v) ∧
        l.maxDepth < depth (tapeKinds (walkTokens bs))) ∧
    (∀ toks v, ValidDocument ⟨bs, toks⟩ v → withinLimits l bs v →
      (walkObservation l bs).status = .ok) := by
  have hobs : walkObservation l bs = observe l (walkDoc bs) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hok
    have hok' : (observe l (walkDoc bs)).status = .ok := by rw [← hobs]; exact hok
    cases htok : tokenize bs with
    | none =>
        have hwt : walkTokens bs = [] := walkTokens_none htok
        have hstruct := (observe_ok_sound l (walkDoc bs) hok').1
        rw [show (walkDoc bs).toks = [] by simp [walkDoc, hwt]] at hstruct
        exact absurd hstruct not_structValid_nil
    | some toks =>
        have hwt : walkTokens bs = toks := walkTokens_some htok
        have hsp : ToksSpell (walkDoc bs) := by
          show ToksSpell ⟨bs, walkTokens bs⟩
          rw [hwt]
          exact tokenize_sound h30 htok
        obtain ⟨v, hjv, hlim⟩ := (observe_ok_iff l (walkDoc bs) hsp).1 hok'
        have hsp0 : ToksSpell ⟨bs, walkTokens bs⟩ := hsp
        have hjv0 : JV bs (walkTokens bs) [] v := hjv
        have hsp' : ToksSpell ⟨bs, toks⟩ := hwt ▸ hsp0
        have hjv' : JV bs toks [] v := hwt ▸ hjv0
        refine ⟨toks, v, rfl, ⟨hsp', hjv'⟩, by simpa [walkDoc, hwt] using hlim, ?_⟩
        · rw [hobs]
          have := (observe_ok_sound l (walkDoc bs) hok').2.2.2.2
          simpa [walkDoc, hwt] using this
  · intro hinv hcontra
    have hinv' : (observe l (walkDoc bs)).status = .invalid := by rw [← hobs]; exact hinv
    obtain ⟨toks, v, hspd, hjv⟩ := hcontra
    have htoks := tokenize_canonical h30 ⟨hspd, hjv⟩
    have hwt : walkTokens bs = toks := walkTokens_some htoks
    have hsp : ToksSpell (walkDoc bs) := by
      show ToksSpell ⟨bs, walkTokens bs⟩
      rw [hwt]; exact hspd
    have hjv' : JV (walkDoc bs).bytes (walkDoc bs).toks [] v := by
      show JV bs (walkTokens bs) [] v
      rw [hwt]
      exact hjv
    exact observe_invalid_no_value l (walkDoc bs) hinv' ⟨v, ⟨hsp, hjv'⟩⟩
  · rw [hobs]
    exact observe_inputTooLong_iff l (walkDoc bs)
  · rw [hobs]
    exact observe_outOfCapacity_iff l (walkDoc bs)
  · constructor
    · intro hde
      have hde' : (observe l (walkDoc bs)).status = .depthExceeded := by rw [← hobs]; exact hde
      cases htok : tokenize bs with
      | none =>
          have hwt : walkTokens bs = [] := walkTokens_none htok
          have hstruct := (observe_depthExceeded_iff l (walkDoc bs)).1 hde'
          rw [show (walkDoc bs).toks = [] by simp [walkDoc, hwt]] at hstruct
          exact absurd hstruct.2.2.1 not_structValid_nil
      | some toks =>
          have hwt : walkTokens bs = toks := walkTokens_some htok
          have hsp : ToksSpell (walkDoc bs) := by
            show ToksSpell ⟨bs, walkTokens bs⟩
            rw [hwt]; exact tokenize_sound h30 htok
          obtain ⟨h1, h2, hv, h4⟩ :=
            (observe_depthExceeded_JV l (walkDoc bs) hsp).1 hde'
          obtain ⟨v, hjv⟩ := hv
          refine ⟨?_, ?_, ⟨v, ?_⟩, ?_⟩
          · simpa [walkDoc] using h1
          · simpa [walkDoc, hwt] using h2
          · exact ⟨hsp, hjv⟩
          · simpa [walkDoc, hwt] using h4
    · rintro ⟨h1, h2, hv, h4⟩
      obtain ⟨v, hspd, hjv⟩ := hv
      have htoks : tokenize bs = some (walkTokens bs) := tokenize_canonical h30 ⟨hspd, hjv⟩
      have hsp : ToksSpell (walkDoc bs) := by
        show ToksSpell ⟨bs, walkTokens bs⟩
        exact tokenize_sound h30 htoks
      have hde := (observe_depthExceeded_JV l (walkDoc bs) hsp).2
        ⟨by simpa [walkDoc] using h1, by simpa [walkDoc] using h2, ⟨v, hjv⟩,
          by simpa [walkDoc] using h4⟩
      rw [hobs]; exact hde
  · intro toks v hvd hlim
    obtain ⟨hspd, hjv⟩ := hvd
    have htoks := tokenize_canonical h30 ⟨hspd, hjv⟩
    have hwt : walkTokens bs = toks := walkTokens_some htoks
    have hsp : ToksSpell (walkDoc bs) := by
      show ToksSpell ⟨bs, walkTokens bs⟩
      rw [hwt]; exact hspd
    have hjv' : JV (walkDoc bs).bytes (walkDoc bs).toks [] v := by
      show JV bs (walkTokens bs) [] v
      rw [hwt]
      exact hjv
    rw [hobs]
    exact (observe_ok_iff l (walkDoc bs) hsp).2 ⟨v, hjv', hlim⟩

theorem walk_header_wellFormed (l : Limits) (bs : Bytes)
    (h30 : bs.length < 2 ^ 30) (hmax : l.maxInput < 2 ^ 64) :
    Abi.HeaderWellFormed (walkHeader (walkObservation l bs)) := by
  have hobs : walkObservation l bs = observe l (walkDoc bs) := rfl
  by_cases h1 : l.maxInput < bs.length
  · rw [hobs, observe_eq_inputTooLong h1]
    refine ⟨?_, ?_⟩
    · simp [walkHeader]
    · intro r hr
      have hr' : r = refusalOf .inputTooLong l.maxInput := by
        simpa [walkHeader] using hr.symm
      rw [hr']
      exact refusalOf_wf _ _ hmax
  · by_cases h2 : l.maxTokens < (walkDoc bs).toks.length
    · rw [hobs, observe_eq_outOfCapacity h1 h2]
      refine ⟨?_, ?_⟩
      · simp [walkHeader]
      · intro r hr
        have hr' : r = refusalOf .outOfCapacity
            (tokenStartAt (walkDoc bs).toks l.maxTokens) := by
          simpa [walkHeader] using hr.symm
        rw [hr']
        exact refusalOf_wf _ _ (by
          show tokenStartAt (walkTokens bs) l.maxTokens < 2 ^ 64
          exact tokenStartAt_walk_lt l bs h30 _)
    · by_cases h3 : (docRun l (walkDoc bs)).1 = (walkDoc bs).toks.length
      · by_cases h4 : (docRun l (walkDoc bs)).2 = [.docDone]
        · rw [hobs, observe_eq_ok h1 h2 h3 h4]
          refine ⟨?_, ?_⟩
          · simp [walkHeader]
          · intro r hr
            simp [walkHeader] at hr
        · rw [hobs, observe_eq_invalid_done h1 h2 h3 h4]
          refine ⟨?_, ?_⟩
          · simp [walkHeader]
          · intro r hr
            have hr' : r = refusalOf .invalid (walkDoc bs).bytes.length := by
              simpa [walkHeader] using hr.symm
            rw [hr']
            exact refusalOf_wf _ _ (by
              show bs.length < 2 ^ 64
              omega)
      · by_cases h5 : driveInf [.docValue] (tapeKinds (walkDoc bs).toks) = some [.docDone]
        · rw [hobs, observe_eq_depthExceeded h1 h2 h3 h5]
          refine ⟨?_, ?_⟩
          · simp [walkHeader]
          · intro r hr
            have hr' : r = refusalOf .depthExceeded
                (tokenStartAt (walkDoc bs).toks (docRun l (walkDoc bs)).1) := by
              simpa [walkHeader] using hr.symm
            rw [hr']
            exact refusalOf_wf _ _ (by
              show tokenStartAt (walkTokens bs) (docRun l (walkDoc bs)).1 < 2 ^ 64
              exact tokenStartAt_walk_lt l bs h30 _)
        · rw [hobs, observe_eq_invalid_short h1 h2 h3 h5]
          refine ⟨?_, ?_⟩
          · simp [walkHeader]
          · intro r hr
            have hr' : r = refusalOf .invalid
                (tokenStartAt (walkDoc bs).toks (docRun l (walkDoc bs)).1) := by
              simpa [walkHeader] using hr.symm
            rw [hr']
            exact refusalOf_wf _ _ (by
              show tokenStartAt (walkTokens bs) (docRun l (walkDoc bs)).1 < 2 ^ 64
              exact tokenStartAt_walk_lt l bs h30 _)

theorem walk_record_agreement (l : Limits) (bs : Bytes)
    (h30 : bs.length < 2 ^ 30) (hmax : l.maxInput < 2 ^ 64) :
    Abi.decodeTape
      (Abi.encodeTape (walkHeader (walkObservation l bs))
        (walkObservation l bs).tokens) = some (walkObservation l bs) := by
  have hwf := Abi.decodeTape_encodeTape (walkHeader (walkObservation l bs))
    (walkObservation l bs).tokens
    ⟨walk_header_wellFormed l bs h30 hmax, walk_tokens_wellFormed l bs h30⟩
  simpa [Abi.Header.observation, walkHeader] using hwf

/-! ## The emission loop's contract proof -/

/-- The loop's continuation: return the token count. -/
def walkK : Cont := .seq (.ret (some (.var "n" .u64))) .stop

/-- The environment after the setup stores: the parameters, with `i = 0`. -/
def walkSetupEnv (br : Block) (or_ : Offset) (cap : Nat) (bs : Block) (os : Offset)
    (bo : Block) (oo : Offset) (n sw ow : Nat) : Env :=
  (bindArgs walkFunc.params
    [.ptr br or_, .int (cap : Int), .ptr bs os, .int (n : Int), .ptr bo oo,
     .int (sw : Int), .int (ow : Int)]).update "i" (.int 0)

/-- The invariant's memory shape: the caller buffers keep the extents and
permissions the pre granted, the staged words still hold their records, and
nothing outside the two destination blocks changes. -/
def walkFootprint (o : Json.Observation) (br : Block) (or_ : Offset) (cap : Nat)
    (bs : Block) (os : Offset) (bo : Block) (oo : Offset) (m₀ : Mem) (m : Mem) : Prop :=
  o.tokens.length ≤ cap ∧ cap < 2 ^ 64 ∧ Abi.TokensWellFormed o.tokens ∧
  or_ % 8 = 0 ∧ os % 8 = 0 ∧ oo % 8 = 0 ∧
  br ≠ bs ∧ br ≠ bo ∧ bs ≠ bo ∧
  (∃ blk, m.blocks br = some blk ∧ or_ + 8 * cap ≤ blk.size ∧
    blk.canWrite or_ (8 * cap) = true) ∧
  (∃ blk, m.blocks bs = some blk ∧ os + 8 * o.tokens.length ≤ blk.size) ∧
  (∃ blk, m.blocks bo = some blk ∧ oo + 24 ≤ blk.size ∧
    blk.canWrite oo 24 = true) ∧
  (∀ j, j < o.tokens.length → ∃ tk, o.tokens.get? j = some tk ∧
    m.load .u64 bs (os + 8 * j) = .ok (.int (encodeRecord tk.kind tk.start tk.stop))) ∧
  (∀ b' j, b' ≠ br → b' ≠ bo → m.cell? b' j = m₀.cell? b' j)

/-- The loop invariant at the loop head: the fixed parameters, the counter
bound, the header words stored in `out`, and the written record prefix. -/
def walkInv (o : Json.Observation) (br : Block) (or_ : Offset) (cap : Nat)
    (bs : Block) (os : Offset) (bo : Block) (oo : Offset) (m₀ : Mem) :
    Env → Mem → Prop :=
  fun env m =>
    walkFootprint o br or_ cap bs os bo oo m₀ m ∧
    ∃ (i sw ow : Nat),
      env "rec" = some (.ptr br or_) ∧
      env "cap" = some (.int (cap : Int)) ∧
      env "staged" = some (.ptr bs os) ∧
      env "n" = some (.int (o.tokens.length : Int)) ∧
      env "out" = some (.ptr bo oo) ∧
      env "sw" = some (.int (sw : Int)) ∧
      env "ow" = some (.int (ow : Int)) ∧
      env "i" = some (.int (i : Int)) ∧
      i ≤ o.tokens.length ∧
      sw = Abi.statusWord (walkHeader o) ∧
      ow = Abi.offsetWord (walkHeader o) ∧
      m.load .u64 bo oo = .ok (.int (sw : Int)) ∧
      m.load .u64 bo (oo + 8) = .ok (.int (ow : Int)) ∧
      m.load .u64 bo (oo + 16) = .ok (.int (o.tokens.length : Int)) ∧
      (∀ j, j < i → ∃ tk, o.tokens.get? j = some tk ∧
        m.load .u64 br (or_ + 8 * j) = .ok (.int (encodeRecord tk.kind tk.start tk.stop)))

/-- The loop passes still remaining. -/
def walkVariant (env : Env) (m : Mem) : Nat :=
  match env "n", env "i" with
  | some (.int n), some (.int i) => n.toNat - i.toNat
  | _, _ => 0

/-- The postcondition at the loop's outcome. -/
def walkOutcomePost (o : Json.Observation) (br : Block) (or_ : Offset) (cap : Nat)
    (bs : Block) (os : Offset) (bo : Block) (oo : Offset) (m₀ : Mem) :
    Outcome → Prop :=
  fun out => ∃ (v : Val) (m : Mem), out = .ret v m ∧
    v = .int (o.tokens.length : Int) ∧
    m.load .u64 bo oo = .ok (.int (Abi.statusWord (walkHeader o) : Int)) ∧
    m.load .u64 bo (oo + 8) = .ok (.int (Abi.offsetWord (walkHeader o) : Int)) ∧
    m.load .u64 bo (oo + 16) = .ok (.int (o.tokens.length : Int)) ∧
    (∀ j, j < o.tokens.length → ∃ tk, o.tokens.get? j = some tk ∧
      m.load .u64 br (or_ + 8 * j) = .ok (.int (encodeRecord tk.kind tk.start tk.stop))) ∧
    (∀ b' j, b' ≠ br → b' ≠ bo → m.cell? b' j = m₀.cell? b' j)

theorem walkSetupEnv_rec (br : Block) (or_ : Offset) (cap : Nat) (bs : Block)
    (os : Offset) (bo : Block) (oo : Offset) (n sw ow : Nat) :
    walkSetupEnv br or_ cap bs os bo oo n sw ow "rec" = some (.ptr br or_) := by
  simp [walkSetupEnv, Env.update, bindArgs, walkFunc]

theorem walkSetupEnv_cap (br : Block) (or_ : Offset) (cap : Nat) (bs : Block)
    (os : Offset) (bo : Block) (oo : Offset) (n sw ow : Nat) :
    walkSetupEnv br or_ cap bs os bo oo n sw ow "cap" = some (.int (cap : Int)) := by
  simp [walkSetupEnv, Env.update, bindArgs, walkFunc]

theorem walkSetupEnv_staged (br : Block) (or_ : Offset) (cap : Nat) (bs : Block)
    (os : Offset) (bo : Block) (oo : Offset) (n sw ow : Nat) :
    walkSetupEnv br or_ cap bs os bo oo n sw ow "staged" = some (.ptr bs os) := by
  simp [walkSetupEnv, Env.update, bindArgs, walkFunc]

theorem walkSetupEnv_n (br : Block) (or_ : Offset) (cap : Nat) (bs : Block)
    (os : Offset) (bo : Block) (oo : Offset) (n sw ow : Nat) :
    walkSetupEnv br or_ cap bs os bo oo n sw ow "n" = some (.int (n : Int)) := by
  simp [walkSetupEnv, Env.update, bindArgs, walkFunc]

theorem walkSetupEnv_out (br : Block) (or_ : Offset) (cap : Nat) (bs : Block)
    (os : Offset) (bo : Block) (oo : Offset) (n sw ow : Nat) :
    walkSetupEnv br or_ cap bs os bo oo n sw ow "out" = some (.ptr bo oo) := by
  simp [walkSetupEnv, Env.update, bindArgs, walkFunc]

theorem walkSetupEnv_sw (br : Block) (or_ : Offset) (cap : Nat) (bs : Block)
    (os : Offset) (bo : Block) (oo : Offset) (n sw ow : Nat) :
    walkSetupEnv br or_ cap bs os bo oo n sw ow "sw" = some (.int (sw : Int)) := by
  simp [walkSetupEnv, Env.update, bindArgs, walkFunc]

theorem walkSetupEnv_ow (br : Block) (or_ : Offset) (cap : Nat) (bs : Block)
    (os : Offset) (bo : Block) (oo : Offset) (n sw ow : Nat) :
    walkSetupEnv br or_ cap bs os bo oo n sw ow "ow" = some (.int (ow : Int)) := by
  simp [walkSetupEnv, Env.update, bindArgs, walkFunc]

theorem walkSetupEnv_i (br : Block) (or_ : Offset) (cap : Nat) (bs : Block)
    (os : Offset) (bo : Block) (oo : Offset) (n sw ow : Nat) :
    walkSetupEnv br or_ cap bs os bo oo n sw ow "i" = some (.int 0) := by
  simp [walkSetupEnv, Env.update]

theorem walkVariant_eq (env : Env) (m : Mem) {i n : Nat}
    (hi : env "i" = some (.int (i : Int))) (hn : env "n" = some (.int (n : Int))) :
    walkVariant env m = n - i := by
  simp [walkVariant, hi, hn]

/-- A byte offset aligned to eight plus a multiple of eight stays aligned. -/
theorem mod8_add (a k : Nat) (ha : a % 8 = 0) (hk : k % 8 = 0) : (a + k) % 8 = 0 := by
  simp [Nat.add_mod, ha, hk]

/-- A word below `2 ^ 64` is its own residue in the `u64` type. -/
theorem walk_int_mod (a : Nat) (h : a < 2 ^ 64) :
    (a : Int) % (2 : Int) ^ 64 = (a : Int) :=
  Int.emod_eq_of_lt (Int.natCast_nonneg a) (by exact_mod_cast h)

theorem walk_cond_eval (env : Env) (m : Mem) (i n : Nat)
    (hi : env "i" = some (.int (i : Int))) (hn : env "n" = some (.int (n : Int))) :
    evalCond env m walkLoopCond =
      .ok (decide ((i : Int) % (2 : Int) ^ 64 < (n : Int) % (2 : Int) ^ 64)) := by
  by_cases hlt : (i : Int) % (2 : Int) ^ 64 < (n : Int) % (2 : Int) ^ 64
  · have hd : decide ((i : Int) % (2 : Int) ^ 64 < (n : Int) % (2 : Int) ^ 64) = true :=
      decide_eq_true hlt
    simp [walkLoopCond, evalCond, evalExpr, hi, hn, Val.compare, Val.truthy,
      Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize, Expr.ty, hd]
  · have hd : decide ((i : Int) % (2 : Int) ^ 64 < (n : Int) % (2 : Int) ^ 64) = false :=
      decide_eq_false hlt
    simp [walkLoopCond, evalCond, evalExpr, hi, hn, Val.compare, Val.truthy,
      Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize, Expr.ty, hd]

theorem walk_cond_true {env : Env} {m : Mem} {i n : Nat}
    (hi : env "i" = some (.int (i : Int))) (hn : env "n" = some (.int (n : Int)))
    (hi64 : i < 2 ^ 64) (hn64 : n < 2 ^ 64) (hlt : i < n) :
    evalCond env m walkLoopCond = .ok true := by
  rw [walk_cond_eval env m i n hi hn]
  have hmod : (i : Int) % (2 : Int) ^ 64 < (n : Int) % (2 : Int) ^ 64 := by
    rw [walk_int_mod i hi64, walk_int_mod n hn64]
    exact_mod_cast hlt
  rw [decide_eq_true_eq.mpr hmod]

theorem walk_cond_false {env : Env} {m : Mem} {i n : Nat}
    (hi : env "i" = some (.int (i : Int))) (hn : env "n" = some (.int (n : Int)))
    (hi64 : i < 2 ^ 64) (hn64 : n < 2 ^ 64) (hge : ¬ i < n) :
    evalCond env m walkLoopCond = .ok false := by
  rw [walk_cond_eval env m i n hi hn]
  have hmod : ¬ ((i : Int) % (2 : Int) ^ 64 < (n : Int) % (2 : Int) ^ 64) := by
    rw [walk_int_mod i hi64, walk_int_mod n hn64]
    intro hc
    exact hge (by exact_mod_cast hc)
  rw [decide_eq_false_iff_not.mpr hmod]

/-- A `u64` store to `out[k]` writes the word at `oo + k * 8`. -/
theorem walkOutStore (env : Env) (m : Mem) (blk : Alloc) (bo : Block) (oo : Offset)
    (k w : Nat) (hout : env "out" = some (.ptr bo oo))
    (hblk : m.blocks bo = some blk) (hsize : oo + 24 ≤ blk.size)
    (hwr : blk.canWrite oo 24 = true) (hal : oo % 8 = 0) (hk : k < 3) :
    storeLValue env m
        (.index (.var "out" (.ptr .u64)) (.const (.int (k : Int)) .u64) .u64)
        (.int (w : Int))
      = .ok (storedU64 m blk bo (oo + k * 8) (w : Int)) := by
  have hk2 : k ≤ 2 := by omega
  have hmul : k * 8 + 8 ≤ 24 := by
    have hm : k * 8 ≤ 2 * 8 := Nat.mul_le_mul_right 8 hk2
    have h : 2 * 8 + 8 ≤ 24 := by decide
    exact Nat.le_trans (Nat.add_le_add_right hm 8) h
  have h8 : oo + k * 8 + 8 ≤ blk.size := by
    rw [Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left hmul oo) hsize
  have hal' : (oo + k * 8) % 8 = 0 := by
    have hm : (k * 8) % 8 = 0 := by rw [Nat.mul_mod]; simp
    exact mod8_add oo (k * 8) hal hm
  have hcan : blk.canWrite (oo + k * 8) 8 = true := by
    refine Alloc.canWrite_mono (blk := blk) (o := oo) (len := 24) (o' := oo + k * 8)
      (len' := 8) hwr (Nat.le_add_right oo (k * 8)) ?_
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left hmul oo
  refine store_ptr_cell env m blk bo oo "out" (.const (.int (k : Int)) .u64) k w
    hout ?_ ?_ hblk h8 hal' hcan
  · simp [evalExpr]
  · simpa [Expr.ty] using interpret_u64_of_lt (x := k) (by omega)

/-- A `u64` store at or after a load's range leaves the load unchanged. -/
theorem storedU64_load_before {m : Mem} {blk : Alloc} {b : Block} {o o' : Offset}
    {w : Int} (hblk : m.blocks b = some blk) (h : o' + 8 ≤ o) :
    (storedU64 m blk b o w).load .u64 b o' = m.load .u64 b o' :=
  storedU64_load_disjoint hblk (Or.inl (by simpa [Chunk.size_u64] using h))

theorem walk_totalCorrect (o : Json.Observation) :
    SatisfiesTotal walkFunc (walkContract o) := by
  intro args m hpre
  obtain ⟨br, or_, cap, bs, os, bo, oo, h, hh, hhwf, htwf, hlen, hcap64, hargs,
    halr, hals, halo, hne1, hne2, hne3, hRblk, hSblk, hOblk, htape⟩ := hpre
  subst hh
  obtain ⟨blkR, hblkR, hRsize, hRwr⟩ := hRblk
  obtain ⟨blkS, hblkS, hSsize⟩ := hSblk
  obtain ⟨blkO, hblkO, hOsize, hOwr⟩ := hOblk
  let n := o.tokens.length
  let sw := Abi.statusWord (walkHeader o)
  let ow := Abi.offsetWord (walkHeader o)
  let blkO1 := blkO.writeRange oo (Chunk.encode .u64 (.int (sw : Int)))
  let blkO2 := blkO1.writeRange (oo + 8) (Chunk.encode .u64 (.int (ow : Int)))
  let m1 := storedU64 m blkO bo oo (sw : Int)
  let m2 := storedU64 m1 blkO1 bo (oo + 8) (ow : Int)
  let m3 := storedU64 m2 blkO2 bo (oo + 16) (n : Int)
  let env0 : Env := bindArgs walkFunc.params args
  let env1 : Env := env0.update "i" (.int 0)
  let A : Stmt := .assign (.local "i") (.const (.int 0) .u64)
  let B : Stmt := .assign (.index (.var "out" (.ptr .u64)) (.const (.int 0) .u64) .u64)
    (.var "sw" .u64)
  let C : Stmt := .assign (.index (.var "out" (.ptr .u64)) (.const (.int 1) .u64) .u64)
    (.var "ow" .u64)
  let D : Stmt := .assign (.index (.var "out" (.ptr .u64)) (.const (.int 2) .u64) .u64)
    (.var "n" .u64)
  let rest : Stmt := .seq (.while walkLoopCond walkLoopBody) (.ret (some (.var "n" .u64)))
  have hn64 : n < 2 ^ 64 := by dsimp only [n]; omega
  have hsw64 : sw < 2 ^ 64 := by dsimp only [sw]; exact Abi.statusWord_lt _ hhwf
  have how64 : ow < 2 ^ 64 := by dsimp only [ow]; exact Abi.offsetWord_lt _ hhwf
  have he1 : env1 = walkSetupEnv br or_ cap bs os bo oo n sw ow := by
    dsimp only [env1, env0, n, sw, ow]
    rw [hargs]
    rfl
  have hrec : env1 "rec" = some (.ptr br or_) := by
    rw [he1]; exact walkSetupEnv_rec ..
  have hcapenv : env1 "cap" = some (.int (cap : Int)) := by
    rw [he1]; exact walkSetupEnv_cap ..
  have hstagedPtr : env1 "staged" = some (.ptr bs os) := by
    rw [he1]; exact walkSetupEnv_staged ..
  have hnenv : env1 "n" = some (.int (n : Int)) := by
    rw [he1]; exact walkSetupEnv_n ..
  have houtPtr : env1 "out" = some (.ptr bo oo) := by
    rw [he1]; exact walkSetupEnv_out ..
  have hswenv : env1 "sw" = some (.int (sw : Int)) := by
    rw [he1]; exact walkSetupEnv_sw ..
  have howenv : env1 "ow" = some (.int (ow : Int)) := by
    rw [he1]; exact walkSetupEnv_ow ..
  have hienv0 : env1 "i" = some (.int 0) := by
    rw [he1]; exact walkSetupEnv_i ..
  have hblkO1 : m1.blocks bo = some blkO1 := by
    dsimp only [m1, blkO1]; exact storedU64_blocks_same
  have hblkO2 : m2.blocks bo = some blkO2 := by
    dsimp only [m2, blkO2]; exact storedU64_blocks_same
  have hsizeO1 : blkO1.size = blkO.size := by dsimp only [blkO1]; rfl
  have hsizeO2 : blkO2.size = blkO.size := by dsimp only [blkO2, blkO1]; rfl
  have hwrO1 : blkO1.canWrite oo 24 = true := by
    rw [show blkO1.canWrite oo 24 = blkO.canWrite oo 24 from
      Alloc.canWrite_writeRange blkO oo _ oo 24]
    exact hOwr
  have hwrO2 : blkO2.canWrite oo 24 = true := by
    rw [show blkO2.canWrite oo 24 = blkO1.canWrite oo 24 from
      Alloc.canWrite_writeRange blkO1 (oo + 8) _ oo 24]
    exact hwrO1
  let blkO3 := blkO2.writeRange (oo + 16) (Chunk.encode .u64 (.int (n : Int)))
  have hsizeO3 : blkO3.size = blkO.size := by dsimp only [blkO3, blkO2, blkO1]; rfl
  have hwrO3 : blkO3.canWrite oo 24 = true := by
    rw [show blkO3.canWrite oo 24 = blkO2.canWrite oo 24 from
      Alloc.canWrite_writeRange blkO2 (oo + 16) _ oo 24]
    exact hwrO2
  have hswEval : evalExpr env1 m (.var "sw" .u64) = .ok (.int (sw : Int)) := by
    simp [evalExpr, hswenv]
  have hBstore : storeLValue env1 m
      (.index (.var "out" (.ptr .u64)) (.const (.int 0) .u64) .u64) (.int (sw : Int))
      = .ok m1 := by
    simpa [m1] using walkOutStore env1 m blkO bo oo 0 sw houtPtr hblkO hOsize hOwr halo
      (by decide)
  have howEval : evalExpr env1 m1 (.var "ow" .u64) = .ok (.int (ow : Int)) := by
    simp [evalExpr, howenv]
  have hCstore : storeLValue env1 m1
      (.index (.var "out" (.ptr .u64)) (.const (.int 1) .u64) .u64) (.int (ow : Int))
      = .ok m2 := by
    have hsize1 : oo + 24 ≤ blkO1.size := by rw [hsizeO1]; exact hOsize
    simpa [m2] using walkOutStore env1 m1 blkO1 bo oo 1 ow houtPtr hblkO1 hsize1 hwrO1
      halo (by decide)
  have hnEval : evalExpr env1 m2 (.var "n" .u64) = .ok (.int (n : Int)) := by
    simp [evalExpr, hnenv]
  have hDstore : storeLValue env1 m2
      (.index (.var "out" (.ptr .u64)) (.const (.int 2) .u64) .u64) (.int (n : Int))
      = .ok m3 := by
    have hsize2 : oo + 24 ≤ blkO2.size := by rw [hsizeO2]; exact hOsize
    simpa [m3] using walkOutStore env1 m2 blkO2 bo oo 2 n houtPtr hblkO2 hsize2 hwrO2
      halo (by decide)
  have hfoot3 : walkFootprint o br or_ cap bs os bo oo m m3 := by
    refine ⟨hlen, hcap64, htwf, halr, hals, halo, hne1, hne2, hne3, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨blkR, ?_, hRsize, hRwr⟩
      dsimp only [m3, m2, m1]
      rw [storedU64_blocks_other (m := m2) (blk := blkO2) (b := bo) (b' := br)
        (o := oo + 16) (w := (n : Int)) hne2]
      rw [storedU64_blocks_other (m := m1) (blk := blkO1) (b := bo) (b' := br)
        (o := oo + 8) (w := (ow : Int)) hne2]
      rw [storedU64_blocks_other (m := m) (blk := blkO) (b := bo) (b' := br)
        (o := oo) (w := (sw : Int)) hne2]
      exact hblkR
    · refine ⟨blkS, ?_, hSsize⟩
      dsimp only [m3, m2, m1]
      rw [storedU64_blocks_other (m := m2) (blk := blkO2) (b := bo) (b' := bs)
        (o := oo + 16) (w := (n : Int)) hne3]
      rw [storedU64_blocks_other (m := m1) (blk := blkO1) (b := bo) (b' := bs)
        (o := oo + 8) (w := (ow : Int)) hne3]
      rw [storedU64_blocks_other (m := m) (blk := blkO) (b := bo) (b' := bs)
        (o := oo) (w := (sw : Int)) hne3]
      exact hblkS
    · refine ⟨blkO3, ?_, ?_, ?_⟩
      · dsimp only [m3, blkO3]; exact storedU64_blocks_same
      · rw [hsizeO3]; exact hOsize
      · exact hwrO3
    · intro j hj
      obtain ⟨tk, hget, hload⟩ := htape j hj
      refine ⟨tk, hget, ?_⟩
      dsimp only [m3, m2, m1]
      rw [storedU64_load_other (m := m2) (blk := blkO2) (b := bo) (b' := bs)
        (o := oo + 16) (w := (n : Int)) (c := .u64) (o' := os + 8 * j) hne3]
      rw [storedU64_load_other (m := m1) (blk := blkO1) (b := bo) (b' := bs)
        (o := oo + 8) (w := (ow : Int)) (c := .u64) (o' := os + 8 * j) hne3]
      rw [storedU64_load_other (m := m) (blk := blkO) (b := bo) (b' := bs)
        (o := oo) (w := (sw : Int)) (c := .u64) (o' := os + 8 * j) hne3]
      exact hload
    · intro b' j hb1 hb2
      dsimp only [m3, m2, m1]
      rw [storedU64_cell_other (m := m2) (blk := blkO2) (b := bo) (b' := b')
        (o := oo + 16) (j := j) (w := (n : Int)) hb2]
      rw [storedU64_cell_other (m := m1) (blk := blkO1) (b := bo) (b' := b')
        (o := oo + 8) (j := j) (w := (ow : Int)) hb2]
      rw [storedU64_cell_other (m := m) (blk := blkO) (b := bo) (b' := b')
        (o := oo) (j := j) (w := (sw : Int)) hb2]
  have hinit : walkInv o br or_ cap bs os bo oo m env1 m3 := by
    refine ⟨hfoot3, 0, sw, ow, hrec, hcapenv, hstagedPtr, hnenv, houtPtr, hswenv,
      howenv, hienv0, Nat.zero_le _, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · dsimp only [m3, m2, m1]
      rw [storedU64_load_before (m := m2) (blk := blkO2) (b := bo) (o := oo + 16)
        (w := (n : Int)) (o' := oo) hblkO2
        (Nat.add_le_add_left (by decide : 8 ≤ 16) oo)]
      rw [storedU64_load_before (m := m1) (blk := blkO1) (b := bo) (o := oo + 8)
        (w := (ow : Int)) (o' := oo) hblkO1 (Nat.le_refl _)]
      exact storedU64_load (m := m) (blk := blkO) (b := bo) (o := oo) (w := (sw : Int))
        hblkO (Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 24) oo) hOsize)
        halo (by exact_mod_cast Nat.zero_le sw) (by exact_mod_cast hsw64)
    · dsimp only [m3, m2, m1]
      rw [storedU64_load_before (m := m2) (blk := blkO2) (b := bo) (o := oo + 16)
        (w := (n : Int)) (o' := oo + 8) hblkO2
        (by rw [Nat.add_assoc]; exact Nat.le_refl _)]
      exact storedU64_load (m := m1) (blk := blkO1) (b := bo) (o := oo + 8)
        (w := (ow : Int)) hblkO1
        (by rw [hsizeO1]
            exact Nat.le_trans (Nat.add_le_add_left (by decide : 16 ≤ 24) oo) hOsize)
        (by simp [Nat.add_mod, halo])
        (by exact_mod_cast Nat.zero_le ow) (by exact_mod_cast how64)
    · dsimp only [m3, m2, m1]
      exact storedU64_load (m := m2) (blk := blkO2) (b := bo) (o := oo + 16)
        (w := (n : Int)) hblkO2 (by rw [hsizeO2]; exact hOsize)
        (by simp [Nat.add_mod, halo])
        (by exact_mod_cast Nat.zero_le n) (by exact_mod_cast hn64)
    · intro j hj
      omega
  have hStep1 : Steps ⟨env0, m, walkFunc.body, .stop⟩
      ⟨env0, m, walkSetup, .seq rest .stop⟩ :=
    Steps.step Step.seq (Steps.refl _)
  have hStep2 : Steps ⟨env0, m, walkSetup, .seq rest .stop⟩
      ⟨env0, m, A, .seq (.seq B (.seq C D)) (.seq rest .stop)⟩ :=
    Steps.step Step.seq (Steps.refl _)
  have hStep3 : Steps ⟨env0, m, A, .seq (.seq B (.seq C D)) (.seq rest .stop)⟩
      ⟨env1, m, .seq B (.seq C D), .seq rest .stop⟩ :=
    Steps.step (Step.assignLocal (by simp [evalExpr]) (Resume.seq _ _ _ _)) (Steps.refl _)
  have hStep4 : Steps ⟨env1, m, .seq B (.seq C D), .seq rest .stop⟩
      ⟨env1, m, B, .seq (.seq C D) (.seq rest .stop)⟩ :=
    Steps.step Step.seq (Steps.refl _)
  have hStep5 : Steps ⟨env1, m, B, .seq (.seq C D) (.seq rest .stop)⟩
      ⟨env1, m1, .seq C D, .seq rest .stop⟩ :=
    Steps.step (Step.assignHeap hswEval hBstore (Resume.seq _ _ _ _)) (Steps.refl _)
  have hStep6 : Steps ⟨env1, m1, .seq C D, .seq rest .stop⟩
      ⟨env1, m1, C, .seq D (.seq rest .stop)⟩ :=
    Steps.step Step.seq (Steps.refl _)
  have hStep7 : Steps ⟨env1, m1, C, .seq D (.seq rest .stop)⟩
      ⟨env1, m2, D, .seq rest .stop⟩ :=
    Steps.step (Step.assignHeap howEval hCstore (Resume.seq _ _ _ _)) (Steps.refl _)
  have hStep8 : Steps ⟨env1, m2, D, .seq rest .stop⟩
      ⟨env1, m3, rest, .stop⟩ :=
    Steps.step (Step.assignHeap hnEval hDstore (Resume.seq _ _ _ _)) (Steps.refl _)
  have hStep9 : Steps ⟨env1, m3, rest, .stop⟩
      ⟨env1, m3, .while walkLoopCond walkLoopBody, walkK⟩ :=
    Steps.step Step.seq (Steps.refl _)
  have hsetup : Steps ⟨env0, m, walkFunc.body, .stop⟩
      ⟨env1, m3, .while walkLoopCond walkLoopBody, walkK⟩ :=
    Steps_trans hStep1 (Steps_trans hStep2 (Steps_trans hStep3 (Steps_trans hStep4
      (Steps_trans hStep5 (Steps_trans hStep6
        (Steps_trans hStep7 (Steps_trans hStep8 hStep9)))))))
  have hpass : ∀ env mem, walkInv o br or_ cap bs os bo oo m env mem →
      evalCond env mem walkLoopCond = .ok true →
      (∃ env' m', walkInv o br or_ cap bs os bo oo m env' m' ∧
        evalCond env' m' walkLoopCond = .ok true ∧
        walkVariant env' m' < walkVariant env mem ∧
        Steps ⟨env, mem, walkLoopBody, .loop walkLoopCond walkLoopBody walkK⟩
          ⟨env', m', walkLoopBody, .loop walkLoopCond walkLoopBody walkK⟩)
      ∨ (∃ out, walkOutcomePost o br or_ cap bs os bo oo m out ∧
        HaltsTo ⟨env, mem, walkLoopBody, .loop walkLoopCond walkLoopBody walkK⟩ out) := by
    intro env mem hI hc
    obtain ⟨hfoot, i, sw, ow, hrec, hcapenv, hstagedPtr, hnenv, houtPtr, hswenv,
      howenv, hienv, hile, hswEq, howEq, hout0, hout1, hout2, hprefix⟩ := hI
    obtain ⟨hlen, hcap64, htwf, halr, hals, halo, hne1, hne2, hne3, hRblk, hSblk,
      hOblk, hstagedLoads, hframe⟩ := hfoot
    obtain ⟨blkR, hblkR, hRsize, hRwr⟩ := hRblk
    obtain ⟨blkS, hblkS, hSsize⟩ := hSblk
    obtain ⟨blkO, hblkO, hOsize, hOwr⟩ := hOblk
    have hn64 : o.tokens.length < 2 ^ 64 := by omega
    have hi64 : i < 2 ^ 64 := by omega
    have hcdec : decide ((i : Int) % (2 : Int) ^ 64 <
        (o.tokens.length : Int) % (2 : Int) ^ 64) = true := by
      rw [walk_cond_eval env mem i o.tokens.length hienv hnenv] at hc
      simpa using hc
    have hltInt : (i : Int) < (o.tokens.length : Int) := by
      have hlt := of_decide_eq_true hcdec
      rwa [walk_int_mod i hi64, walk_int_mod o.tokens.length hn64] at hlt
    have hin : i < o.tokens.length := by exact_mod_cast hltInt
    obtain ⟨tk, hgeti, hloadi⟩ := hstagedLoads i hin
    have hmemtk : tk ∈ o.tokens := List.mem_of_getElem? hgeti
    have hstart30 : tk.start < 2 ^ 30 := (htwf tk hmemtk).1
    have hstop30 : tk.stop < 2 ^ 30 := (htwf tk hmemtk).2
    let w : Int := (encodeRecord tk.kind tk.start tk.stop : Int)
    have hw0 : 0 ≤ w := by dsimp only [w]; exact_mod_cast Nat.zero_le _
    have hw64 : w < 2 ^ 64 := by
      dsimp only [w]; exact_mod_cast encodeRecord_lt tk.kind hstart30 hstop30
    have harrS : evalExpr env mem (.var "staged" (.ptr .u64)) = .ok (.ptr bs os) := by
      simp [evalExpr, hstagedPtr]
    have hidxE : evalExpr env mem (.var "i" .u64) = .ok (.int (i : Int)) := by
      simp [evalExpr, hienv]
    have hintI : (Expr.var "i" .u64).ty.interpret (i : Int) = (i : Int) :=
      interpret_u64_of_lt hi64
    have hinS : os + i * 8 ≤ blkS.size := by
      have hle : i * 8 ≤ 8 * o.tokens.length := by
        rw [Nat.mul_comm i 8]
        exact Nat.mul_le_mul_left 8 (Nat.le_of_lt hin)
      exact Nat.le_trans (Nat.add_le_add_left hle os) hSsize
    have haddrS : evalAddr env mem
        (.index (.var "staged" (.ptr .u64)) (.var "i" .u64) .u64)
        = .ok (bs, os + i * 8) := by
      have h := evalAddr_index_scale env mem (.var "staged" (.ptr .u64)) (.var "i" .u64)
        .u64 bs os i blkS harrS hidxE hintI hblkS (by simpa [Ty.sizeOf] using hinS)
      simpa [Ty.sizeOf] using h
    have hloadi' : mem.load .u64 bs (os + i * 8) =
        .ok (.int (encodeRecord tk.kind tk.start tk.stop)) := by
      rw [Nat.mul_comm i 8]
      exact hloadi
    have hloadiE : evalExpr env mem
        (.deref (.addrOf (.index (.var "staged" (.ptr .u64)) (.var "i" .u64) .u64)) .u64)
        = .ok (.int w) := by
      dsimp only [w]
      simp [evalExpr, haddrS, Chunk.ofTy?]
      simpa using hloadi'
    have harrR : evalExpr env mem (.var "rec" (.ptr .u64)) = .ok (.ptr br or_) := by
      simp [evalExpr, hrec]
    have hinR : or_ + i * 8 ≤ blkR.size := by
      have hle : i * 8 ≤ 8 * cap := by
        rw [Nat.mul_comm i 8]
        exact Nat.mul_le_mul_left 8 (by omega)
      exact Nat.le_trans (Nat.add_le_add_left hle or_) hRsize
    have haddrR : evalAddr env mem
        (.index (.var "rec" (.ptr .u64)) (.var "i" .u64) .u64)
        = .ok (br, or_ + i * 8) := by
      have h := evalAddr_index_scale env mem (.var "rec" (.ptr .u64)) (.var "i" .u64)
        .u64 br or_ i blkR harrR hidxE hintI hblkR (by simpa [Ty.sizeOf] using hinR)
      simpa [Ty.sizeOf] using h
    have h8R : or_ + i * 8 + 8 ≤ blkR.size := by
      have hle : i * 8 + 8 ≤ 8 * cap := by
        calc i * 8 + 8 = 8 * (i + 1) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm i 8]
          _ ≤ 8 * cap := Nat.mul_le_mul_left 8 (by omega)
      exact Nat.le_trans (Nat.add_le_add_left hle or_) hRsize
    have halR : (or_ + i * 8) % 8 = 0 := by
      have hm : (i * 8) % 8 = 0 := by rw [Nat.mul_mod]; simp
      exact mod8_add or_ (i * 8) halr hm
    have hcanR : blkR.canWrite (or_ + i * 8) 8 = true := by
      refine Alloc.canWrite_mono (blk := blkR) (o := or_) (len := 8 * cap)
        (o' := or_ + i * 8) (len' := 8) hRwr (by omega) ?_
      have hle : i * 8 + 8 ≤ 8 * cap := by
        calc i * 8 + 8 = 8 * (i + 1) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm i 8]
          _ ≤ 8 * cap := Nat.mul_le_mul_left 8 (by omega)
      omega
    let env' : Env := env.update "i" (.int ((i + 1 : Nat) : Int))
    let mem' : Mem := storedU64 mem blkR br (or_ + i * 8) w
    have hsRec : storeLValue env mem
        (.index (.var "rec" (.ptr .u64)) (.var "i" .u64) .u64) (.int w)
        = .ok mem' := by
      dsimp only [mem', w]
      exact store_ptr_cell env mem blkR br or_ "rec" (.var "i" .u64) i
        (encodeRecord tk.kind tk.start tk.stop) hrec hidxE hintI hblkR h8R halR hcanR
    have hfoot' : walkFootprint o br or_ cap bs os bo oo m mem' := by
      refine ⟨hlen, hcap64, htwf, halr, hals, halo, hne1, hne2, hne3, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨blkR.writeRange (or_ + i * 8) (Chunk.encode .u64 (.int w)), ?_, ?_, ?_⟩
        · dsimp only [mem']; exact storedU64_blocks_same
        · show or_ + 8 * cap ≤ blkR.size
          exact hRsize
        · show blkR.canWrite or_ (8 * cap) = true
          exact hRwr
      · refine ⟨blkS, ?_, hSsize⟩
        dsimp only [mem']
        rw [storedU64_blocks_other (m := mem) (blk := blkR) (b := br) (b' := bs)
          (o := or_ + i * 8) (w := w) (Ne.symm hne1)]
        exact hblkS
      · refine ⟨blkO, ?_, hOsize, hOwr⟩
        dsimp only [mem']
        rw [storedU64_blocks_other (m := mem) (blk := blkR) (b := br) (b' := bo)
          (o := or_ + i * 8) (w := w) (Ne.symm hne2)]
        exact hblkO
      · intro j hj
        obtain ⟨tk', hget', hload'⟩ := hstagedLoads j hj
        refine ⟨tk', hget', ?_⟩
        dsimp only [mem']
        rw [storedU64_load_other (m := mem) (blk := blkR) (b := br) (b' := bs)
          (o := or_ + i * 8) (w := w) (c := .u64) (o' := os + 8 * j) (Ne.symm hne1)]
        exact hload'
      · intro b' j hb1 hb2
        dsimp only [mem']
        rw [storedU64_cell_other (m := mem) (blk := blkR) (b := br) (b' := b')
          (o := or_ + i * 8) (j := j) (w := w) hb1]
        exact hframe b' j hb1 hb2
    have henvRec' : env' "rec" = some (.ptr br or_) := by
      dsimp only [env']; simp [Env.update, hrec]
    have henvCap' : env' "cap" = some (.int (cap : Int)) := by
      dsimp only [env']; simp [Env.update, hcapenv]
    have henvStaged' : env' "staged" = some (.ptr bs os) := by
      dsimp only [env']; simp [Env.update, hstagedPtr]
    have henvN' : env' "n" = some (.int (o.tokens.length : Int)) := by
      dsimp only [env']; simp [Env.update, hnenv]
    have henvOut' : env' "out" = some (.ptr bo oo) := by
      dsimp only [env']; simp [Env.update, houtPtr]
    have henvSw' : env' "sw" = some (.int (sw : Int)) := by
      dsimp only [env']; simp [Env.update, hswenv]
    have henvOw' : env' "ow" = some (.int (ow : Int)) := by
      dsimp only [env']; simp [Env.update, howenv]
    have henvI' : env' "i" = some (.int ((i + 1 : Nat) : Int)) := by
      dsimp only [env']; simp [Env.update]
    have hout0' : mem'.load .u64 bo oo = .ok (.int (sw : Int)) := by
      dsimp only [mem']
      rw [storedU64_load_other (m := mem) (blk := blkR) (b := br) (b' := bo)
        (o := or_ + i * 8) (w := w) (c := .u64) (o' := oo) (Ne.symm hne2)]
      exact hout0
    have hout1' : mem'.load .u64 bo (oo + 8) = .ok (.int (ow : Int)) := by
      dsimp only [mem']
      rw [storedU64_load_other (m := mem) (blk := blkR) (b := br) (b' := bo)
        (o := or_ + i * 8) (w := w) (c := .u64) (o' := oo + 8) (Ne.symm hne2)]
      exact hout1
    have hout2' : mem'.load .u64 bo (oo + 16) = .ok (.int (o.tokens.length : Int)) := by
      dsimp only [mem']
      rw [storedU64_load_other (m := mem) (blk := blkR) (b := br) (b' := bo)
        (o := or_ + i * 8) (w := w) (c := .u64) (o' := oo + 16) (Ne.symm hne2)]
      exact hout2
    have hprefix' : ∀ j, j < i + 1 → ∃ tk', o.tokens.get? j = some tk' ∧
        mem'.load .u64 br (or_ + 8 * j) =
          .ok (.int (encodeRecord tk'.kind tk'.start tk'.stop)) := by
      intro j hj
      by_cases hji : j < i
      · obtain ⟨tk', hget', hload'⟩ := hprefix j hji
        refine ⟨tk', hget', ?_⟩
        dsimp only [mem']
        rw [storedU64_load_before (m := mem) (blk := blkR) (b := br)
          (o := or_ + i * 8) (w := w) (o' := or_ + 8 * j) hblkR
          (by
            rw [Nat.add_assoc]
            have h8le : 8 * j + 8 ≤ 8 * i := by
              have hji' : j + 1 ≤ i := Nat.succ_le_of_lt hji
              calc 8 * j + 8 = 8 * (j + 1) := by rw [Nat.mul_add, Nat.mul_one]
                _ ≤ 8 * i := Nat.mul_le_mul_left 8 hji'
            have h := Nat.add_le_add_left h8le or_
            simpa [Nat.mul_comm i 8] using h)]
        exact hload'
      · have hjeq : j = i := by omega
        rw [hjeq]
        refine ⟨tk, hgeti, ?_⟩
        dsimp only [mem']
        rw [show or_ + 8 * i = or_ + i * 8 by rw [Nat.mul_comm i 8]]
        exact storedU64_load (m := mem) (blk := blkR) (b := br) (o := or_ + i * 8)
          (w := w) hblkR h8R halR hw0 hw64
    have hframe' : ∀ b' j, b' ≠ br → b' ≠ bo → mem'.cell? b' j = m.cell? b' j := by
      intro b' j hb1 hb2
      dsimp only [mem']
      rw [storedU64_cell_other (m := mem) (blk := blkR) (b := br) (b' := b')
        (o := or_ + i * 8) (j := j) (w := w) hb1]
      exact hframe b' j hb1 hb2
    have hI' : walkInv o br or_ cap bs os bo oo m env' mem' := by
      refine ⟨hfoot', i + 1, sw, ow, henvRec', henvCap', henvStaged', henvN', henvOut',
        henvSw', henvOw', henvI', by omega, hswEq, howEq, hout0', hout1', hout2', hprefix'⟩
    have hvar : walkVariant env mem = o.tokens.length - i :=
      walkVariant_eq env mem hienv hnenv
    have hvar' : walkVariant env' mem' = o.tokens.length - (i + 1) :=
      walkVariant_eq env' mem' henvI' henvN'
    have he2 : evalExpr env mem'
        (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64)
        = .ok (.int ((i + 1 : Nat) : Int)) := by
      simp [evalExpr, hienv, Val.arith, Val.ofSigned, Ty.isSigned, Ty.bitWidth,
        Ty.interpret, Val.normalize]
      change (↑(i + 1) : Int) % ((2 : Int) ^ 64) = (↑(i + 1) : Int)
      exact walk_int_mod (i + 1) (by omega)
    by_cases hnext : i + 1 < o.tokens.length
    · left
      have hi164 : i + 1 < 2 ^ 64 := by omega
      have hc' : evalCond env' mem' walkLoopCond = .ok true :=
        walk_cond_true henvI' henvN' hi164 hn64 hnext
      refine ⟨env', mem', hI', hc', ?_, ?_⟩
      · rw [hvar', hvar]; omega
      · have hstepA : Step ⟨env, mem, walkLoopBody,
            .loop walkLoopCond walkLoopBody walkK⟩
            (.step ⟨env, mem, .assign (.index (.var "rec" (.ptr .u64)) (.var "i" .u64) .u64)
              (.deref (.addrOf (.index (.var "staged" (.ptr .u64)) (.var "i" .u64) .u64))
                .u64),
              .seq (.assign (.local "i")
                (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64))
                (.loop walkLoopCond walkLoopBody walkK)⟩) := Step.seq
        have hstepB : Step ⟨env, mem,
              .assign (.index (.var "rec" (.ptr .u64)) (.var "i" .u64) .u64)
                (.deref (.addrOf (.index (.var "staged" (.ptr .u64)) (.var "i" .u64) .u64))
                  .u64),
              .seq (.assign (.local "i")
                (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64))
                (.loop walkLoopCond walkLoopBody walkK)⟩
            (.step ⟨env, mem', .assign (.local "i")
                (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64),
              .loop walkLoopCond walkLoopBody walkK⟩) :=
          Step.assignHeap hloadiE hsRec (Resume.seq _ _ _ _)
        have hstepC : Step ⟨env, mem', .assign (.local "i")
              (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64),
              .loop walkLoopCond walkLoopBody walkK⟩
            (.step ⟨env', mem', walkLoopBody, .loop walkLoopCond walkLoopBody walkK⟩) :=
          Step.assignLocal he2 (Resume.loopTrue hc')
        exact Steps.step hstepA (Steps.step hstepB (Steps.step hstepC (Steps.refl _)))
    · right
      have hieq : i + 1 = o.tokens.length := by omega
      have hi164 : i + 1 < 2 ^ 64 := by omega
      have hfalse' : evalCond env' mem' walkLoopCond = .ok false :=
        walk_cond_false henvI' henvN' hi164 hn64 (by omega)
      have hP : walkOutcomePost o br or_ cap bs os bo oo m
          (.ret (.int (o.tokens.length : Int)) mem') := by
        refine ⟨.int (o.tokens.length : Int), mem', rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [hswEq] using hout0'
        · simpa [howEq] using hout1'
        · exact hout2'
        · intro j hj
          exact hprefix' j (by omega)
        · exact hframe'
      have hstepA : Step ⟨env, mem, walkLoopBody, .loop walkLoopCond walkLoopBody walkK⟩
            (.step ⟨env, mem, .assign (.index (.var "rec" (.ptr .u64)) (.var "i" .u64) .u64)
              (.deref (.addrOf (.index (.var "staged" (.ptr .u64)) (.var "i" .u64) .u64))
                .u64),
              .seq (.assign (.local "i")
                (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64))
                (.loop walkLoopCond walkLoopBody walkK)⟩) := Step.seq
      have hstepB : Step ⟨env, mem,
            .assign (.index (.var "rec" (.ptr .u64)) (.var "i" .u64) .u64)
              (.deref (.addrOf (.index (.var "staged" (.ptr .u64)) (.var "i" .u64) .u64))
                .u64),
            .seq (.assign (.local "i")
              (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64))
              (.loop walkLoopCond walkLoopBody walkK)⟩
          (.step ⟨env, mem', .assign (.local "i")
              (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64),
            .loop walkLoopCond walkLoopBody walkK⟩) :=
        Step.assignHeap hloadiE hsRec (Resume.seq _ _ _ _)
      have hstepC : Step ⟨env, mem', .assign (.local "i")
            (.arith .add (.var "i" .u64) (.const (.int 1) .u64) .u64),
            .loop walkLoopCond walkLoopBody walkK⟩
          (.step ⟨env', mem', .ret (some (.var "n" .u64)), .stop⟩) :=
        Step.assignLocal he2 (Resume.loopFalse hfalse' (Resume.seq _ _ _ _))
      have hret : Step ⟨env', mem', .ret (some (.var "n" .u64)), .stop⟩
          (.ret (.int (o.tokens.length : Int)) mem') :=
        Step.retSomeResume (by simp [evalExpr, henvN']) (ResumeRet.stop env' mem' _)
      refine ⟨.ret (.int (o.tokens.length : Int)) mem', hP, ?_⟩
      exact HaltsTo.step hstepA (HaltsTo.step hstepB (HaltsTo.step hstepC (HaltsTo.ret hret)))
  have hexit : ∀ env mem, walkInv o br or_ cap bs os bo oo m env mem →
      evalCond env mem walkLoopCond = .ok false →
      ∃ out, walkOutcomePost o br or_ cap bs os bo oo m out ∧
        HaltFrom (finish env mem walkK) out := by
    intro env mem hI hc
    obtain ⟨hfoot, i, sw, ow, hrec, hcapenv, hstagedPtr, hnenv, houtPtr, hswenv,
      howenv, hienv, hile, hswEq, howEq, hout0, hout1, hout2, hprefix⟩ := hI
    obtain ⟨hlen, hcap64, htwf, halr, hals, halo, hne1, hne2, hne3, hRblk, hSblk,
      hOblk, hstagedLoads, hframe⟩ := hfoot
    have hn64 : o.tokens.length < 2 ^ 64 := by omega
    have hi64 : i < 2 ^ 64 := by omega
    have hge : ¬ i < o.tokens.length := by
      intro hlt
      have htrue : evalCond env mem walkLoopCond = .ok true :=
        walk_cond_true (m := mem) hienv hnenv hi64 hn64 hlt
      rw [htrue] at hc
      exact absurd hc (by simp)
    refine ⟨.ret (.int (o.tokens.length : Int)) mem, ?_, ?_⟩
    · refine ⟨.int (o.tokens.length : Int), mem, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [hswEq] using hout0
      · simpa [howEq] using hout1
      · exact hout2
      · intro j hj
        exact hprefix j (by omega)
      · exact hframe
    · change HaltFrom (.step ⟨env, mem, .ret (some (.var "n" .u64)), .stop⟩)
        (.ret (.int (o.tokens.length : Int)) mem)
      exact HaltFrom.step (HaltsTo.ret (Step.retSomeResume
        (by simp [evalExpr, hnenv]) (ResumeRet.stop env mem _)))
  have hfault : ∀ env mem f, walkInv o br or_ cap bs os bo oo m env mem →
      evalCond env mem walkLoopCond = .error f →
      walkOutcomePost o br or_ cap bs os bo oo m (.fault f) := by
    intro env mem f hI hc
    obtain ⟨hfoot, i, sw, ow, hrec, hcapenv, hstagedPtr, hnenv, houtPtr, hswenv,
      howenv, hienv, hile, hswEq, howEq, hout0, hout1, hout2, hprefix⟩ := hI
    have hok := walk_cond_eval env mem i o.tokens.length hienv hnenv
    rw [hok] at hc
    exact absurd hc (by simp)
  obtain ⟨out, hP, hHalt⟩ := @while_rule walkLoopCond walkLoopBody walkK
    (walkInv o br or_ cap bs os bo oo m) walkVariant
    (walkOutcomePost o br or_ cap bs os bo oo m) env1 m3 hinit hpass hexit hfault
  obtain ⟨v, mm, ho, hv, hload0, hload1, hload2, hpref, hframePost⟩ := hP
  subst ho
  refine ⟨v, mm, ?_, ?_⟩
  · exact Steps.sound hsetup hHalt
  · refine ⟨br, or_, cap, bs, os, bo, oo, walkHeader o, rfl, hargs, hv, hload0,
      hload1, hload2, hpref, hframePost⟩


theorem walk_totalCorrect_at_walk (l : Limits) (bs : Bytes) :
    SatisfiesTotal walkFunc (walkContract (walkObservation l bs)) := by
  exact walk_totalCorrect (walkObservation l bs)

theorem walk_outcome (l : Limits) (bs : Bytes)
    (h30 : bs.length < 2 ^ 30) (hmax : l.maxInput < 2 ^ 64) :
    ((walkObservation l bs).status = .ok →
      ∃ toks v, tokenize bs = some toks ∧ ValidDocument ⟨bs, toks⟩ v ∧
        withinLimits l bs v ∧ (walkObservation l bs).tokens = toks) ∧
    ((walkObservation l bs).status = .invalid →
      ¬ ∃ toks v, ValidDocument ⟨bs, toks⟩ v) ∧
    Abi.decodeTape
      (Abi.encodeTape (walkHeader (walkObservation l bs))
        (walkObservation l bs).tokens) = some (walkObservation l bs) ∧
    SatisfiesTotal walkFunc (walkContract (walkObservation l bs)) := by
  exact ⟨(walk_simulation l bs h30).1, (walk_simulation l bs h30).2.1,
    walk_record_agreement l bs h30 hmax, walk_totalCorrect_at_walk l bs⟩

/-! ## The two-byte worked instance -/

/-- A scan at or past the end of its bytes returns the empty list. -/
theorem tokenizeFrom_end (bs : Bytes) {i : Nat} (h : bs.length ≤ i) :
    tokenizeFrom bs i = some [] := by
  rw [tokenizeFrom.eq_1]
  have hnot : ¬ skipWs bs i < bs.length := by
    have := skipWs_ge bs i
    omega
  simp [hnot]

/-- One scan step: whitespace, then the token found at the cursor, then the
rest. -/
theorem tokenizeFrom_step (bs : Bytes) {i : Nat} {tk : Json.Token}
    (h1 : skipWs bs i < bs.length) (h2 : tokenAt bs (skipWs bs i) = some tk) :
    tokenizeFrom bs i = (tokenizeFrom bs tk.stop).map (fun rest => tk :: rest) := by
  rw [tokenizeFrom.eq_1]
  simp only [h1, if_pos]
  cases htk : tokenAt bs (skipWs bs i) with
  | none => simp [htk] at h2
  | some tk' =>
      simp only [htk]
      have hEq : tk' = tk := by
        rw [htk] at h2
        exact Option.some.inj h2
      subst hEq
      rfl

theorem skipWs_two_zero : skipWs [0x5B, 0x5D] 0 = 0 := by
  simp [skipWs, isSpaceB, Sealean.Json.Stage1.isSpace]

theorem skipWs_two_one : skipWs [0x5B, 0x5D] 1 = 1 := by
  simp [skipWs, isSpaceB, Sealean.Json.Stage1.isSpace]

theorem tokenAt_two_zero :
    tokenAt [0x5B, 0x5D] 0 = some ⟨.openBracket, 0, 1⟩ := by
  have hget : ([0x5B, 0x5D] : Bytes).get? 0 = some 0x5B := by simp [List.get?]
  simp [tokenAt, hget]

theorem tokenAt_two_one :
    tokenAt [0x5B, 0x5D] 1 = some ⟨.closeBracket, 1, 2⟩ := by
  have hget : ([0x5B, 0x5D] : Bytes).get? 1 = some 0x5D := by simp [List.get?]
  simp [tokenAt, hget]

/-- The two-byte bracket pair tokenizes to its two one-byte tokens. -/
theorem tokenize_two :
    tokenize [0x5B, 0x5D] = some [⟨.openBracket, 0, 1⟩, ⟨.closeBracket, 1, 2⟩] := by
  have h2 : tokenizeFrom [0x5B, 0x5D] 2 = some [] := tokenizeFrom_end _ (by simp)
  have h1 : tokenizeFrom [0x5B, 0x5D] 1 =
      some [⟨.closeBracket, 1, 2⟩] := by
    rw [tokenizeFrom_step (bs := [0x5B, 0x5D]) (i := 1) (tk := ⟨.closeBracket, 1, 2⟩)
      (by rw [skipWs_two_one]; decide) (by rw [skipWs_two_one]; exact tokenAt_two_one)]
    simp [h2]
  rw [tokenize, tokenizeFrom_step (bs := [0x5B, 0x5D]) (i := 0) (tk := ⟨.openBracket, 0, 1⟩)
    (by rw [skipWs_two_zero]; decide) (by rw [skipWs_two_zero]; exact tokenAt_two_zero)]
  simp [h1]

/-- The two-token document's run stops on `docDone` after consuming both
tokens. -/
theorem docRun_two :
    docRun ⟨100, 100, 100⟩ (walkDoc [0x5B, 0x5D]) = (2, [.docDone]) := by
  have hwt : walkTokens [0x5B, 0x5D] =
      [⟨.openBracket, 0, 1⟩, ⟨.closeBracket, 1, 2⟩] := walkTokens_some tokenize_two
  simp [docRun, walkDoc, hwt, consume, stepStk, stepState, stepDocValue,
    stepArrFirst, applyAction]

/-- The worked example: `[]` is accepted, exposes its two bracket tokens, and
its packed record decodes back to the same observation. -/
theorem walk_worked_example :
    (walkObservation ⟨100, 100, 100⟩ [0x5B, 0x5D]).status = .ok ∧
    (walkObservation ⟨100, 100, 100⟩ [0x5B, 0x5D]).tokens =
      [⟨.openBracket, 0, 1⟩, ⟨.closeBracket, 1, 2⟩] ∧
    Abi.decodeTape
      (Abi.encodeTape
        (walkHeader (walkObservation ⟨100, 100, 100⟩ [0x5B, 0x5D]))
        (walkObservation ⟨100, 100, 100⟩ [0x5B, 0x5D]).tokens) =
      some (walkObservation ⟨100, 100, 100⟩ [0x5B, 0x5D]) := by
  have hwt : walkTokens [0x5B, 0x5D] =
      [⟨.openBracket, 0, 1⟩, ⟨.closeBracket, 1, 2⟩] := walkTokens_some tokenize_two
  have hrun := docRun_two
  have h1 : ¬ (100 < [0x5B, 0x5D].length) := by decide
  have h2 : ¬ (100 < (walkDoc [0x5B, 0x5D]).toks.length) := by
    simp [walkDoc, hwt]
  have h3 : (docRun ⟨100, 100, 100⟩ (walkDoc [0x5B, 0x5D])).1 =
      (walkDoc [0x5B, 0x5D]).toks.length := by
    rw [hrun]
    simp [walkDoc, hwt]
  have h4 : (docRun ⟨100, 100, 100⟩ (walkDoc [0x5B, 0x5D])).2 = [.docDone] := by
    rw [hrun]
  have hobs : walkObservation ⟨100, 100, 100⟩ [0x5B, 0x5D] =
      ({ status := .ok, refusal := none,
         tokens := [⟨.openBracket, 0, 1⟩, ⟨.closeBracket, 1, 2⟩] } :
        Json.Observation) := by
    rw [show walkObservation ⟨100, 100, 100⟩ [0x5B, 0x5D] =
      observe ⟨100, 100, 100⟩ (walkDoc [0x5B, 0x5D]) from rfl]
    rw [observe_eq_ok h1 h2 h3 h4]
    simp [walkDoc, hwt]
  refine ⟨?_, ?_, ?_⟩
  · rw [hobs]
  · rw [hobs]
  · exact walk_record_agreement ⟨100, 100, 100⟩ [0x5B, 0x5D] (by decide) (by decide)

#print axioms tokenize_sound
#print axioms tokenize_canonical
#print axioms walk_simulation
#print axioms walk_header_wellFormed
#print axioms walk_tokens_wellFormed
#print axioms walk_record_agreement
#print axioms walk_totalCorrect
#print axioms walk_totalCorrect_at_walk
#print axioms walk_outcome
#print axioms walk_worked_example


end Sealean.Json.Walk
