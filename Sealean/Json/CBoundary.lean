import Sealean.Json.CReference
import Sealean.C.Lex
import Sealean.C.GrammarTable

set_option maxRecDepth 1000000

namespace Sealean.Json

open Sealean Sealean.Contracts Sealean.Examples
open Sealean.C.SourceSemantics

/-- The record words the entry left in the caller's tape, as `count` 64-bit
loads. -/
def heapRecordWords (m : Mem) (tb : Block) (base : Offset) (count : Nat) :
    List Nat :=
  match count with
  | 0 => []
  | k + 1 =>
      match m.load .u64 tb base with
      | .ok (.int w) => w.toNat :: heapRecordWords m tb (base + 8) k
      | _ => []

/-- The observation the caller decodes from the final heap: the two header
words through `Abi.decodeHeader` and `count` record words through
`Abi.decodeTokens`. -/
def decodeHeapWords (m : Mem) (tb : Block) (to' : Offset) (count : Nat) :
    Option Observation :=
  match m.load .u64 tb to', m.load .u64 tb (to' + 8) with
  | .ok (.int sw), .ok (.int ow) =>
      (Abi.decodeHeader sw.toNat ow.toNat).bind fun h =>
        (Abi.decodeTokens (heapRecordWords m tb (to' + 16) count)).map
          fun toks => h.observation toks
  | _, _ => none

/-! ## The observable-count ABI

Revision 2 of the tape ABI stores the status octet in word 0 and the committed
record count in word 1 on success (the refusal offset, zero here, off success).
A caller derives the count from word 1 and reads exactly that many record words
from `tape + 2`; no ghost token count is passed to the decoder. -/

/-- The record count the entry commits on success, or zero on refusal. This is
the value of the second header word. -/
def publicCount (bs : Bytes) (cap : Nat) : Nat :=
  Examples.tapeCountWord bs cap

/-- The header whose first word is the entry's status word and whose refusal
payload is the public zero payload. On success its `offsetWord` is not word 1;
the count is read separately from `publicCount`. -/
def publicHeader (bs : Bytes) (cap : Nat) : Abi.Header :=
  ⟨refStatus bs cap,
    if refStatus bs cap = .ok then none else some ⟨0, 0, 0, 0⟩⟩

/-- The two initialized header words at revision 2: the status word and the
count-or-zero word. -/
def publicWords (m : Mem) (tb : Block) (to' : Offset) (bs : Bytes) (cap : Nat) : Prop :=
  m.load .u64 tb to' = .ok (.int (Abi.statusWord (publicHeader bs cap) : Int)) ∧
    m.load .u64 tb (to' + 8) = .ok (.int (publicCount bs cap : Int))

/-- The record words of a declared count, or `none` at the first failed load.
Unlike the revision-1 `heapRecordWords`, a missing word inside the count is a
refusal, not a silently shortened tape. -/
def heapRecordWordsOpt (m : Mem) (tb : Block) (base : Offset) (count : Nat) :
    Option (List Nat) :=
  match count with
  | 0 => some []
  | k + 1 =>
      match m.load .u64 tb base with
      | .ok (.int w) => (heapRecordWordsOpt m tb (base + 8) k).map fun ws => w.toNat :: ws
      | _ => none

/-- The observable header and the count it declares, or `none` when a header
word is unreadable or the status octet is outside the vocabulary. -/
def decodePublicHeader (m : Mem) (tb : Block) (to' : Offset) :
    Option (Abi.Header × Nat) :=
  match m.load .u64 tb to', m.load .u64 tb (to' + 8) with
  | .ok (.int sw), .ok (.int cw) =>
      match Abi.decodeHeader sw.toNat cw.toNat with
      | none => none
      | some h => some (h, if h.status = .ok then cw.toNat else 0)
  | _, _ => none

/-- The public decoder: read word 0 and word 1, then exactly the declared
number of record words from `tape + 2`. It reads nothing past that prefix and
returns `none` when any word in it is uninitialized. -/
def decodePublicResult (m : Mem) (tb : Block) (to' : Offset) : Option Observation :=
  match decodePublicHeader m tb to' with
  | none => none
  | some (h, count) =>
      (heapRecordWordsOpt m tb (to' + 16) count).bind fun ws =>
        (Abi.decodeTokens ws).map fun toks => h.observation toks

/-- The final admission clause: the whole tape `[to', to' + 8*cap)`, both
header words included, is disjoint from the input `[do', do' + n)`. -/
def fullDisjointInputTape (db tb : Block) (do' to' : Offset) (n cap : Nat) : Prop :=
  db ≠ tb ∨ to' + 8 * cap ≤ do' ∨ do' + n ≤ to'

/-- The source-level admitted `json_parse` call: the revision-1 buffer
preconditions plus full input/tape disjointness and the input bytes. The
capacity counts 64-bit words, at least the two header words. -/
def sourceAdmittedCall (cap : Nat) (bs : Bytes) (args : List Val) (m : Mem) : Prop :=
  ∃ (db tb : Block) (do' to' : Offset) (n : Nat),
    args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
      n = bs.length ∧
      2 ≤ cap ∧
      cap < 2 ^ 64 ∧
      jsonTapePre m tb to' cap ∧
      jsonTapeRecordsPre m tb to' cap ∧
      jsonFullInputPre m db do' n ∧
      fullDisjointInputTape db tb do' to' n cap ∧
      (Assertion.bytes db do' bs).holds m

/-- The shipped entry's call boundary: the caller's actual arguments and
initial heap, with the input bytes the reference is stated over. -/
def jsonParseCall (cap : Nat) (bs : Bytes) (args : List Val) (m : Mem) : Prop :=
  jsonFullPre args m ∧
    ∃ (db tb : Block) (do' to' : Offset) (n : Nat),
      args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
        n = bs.length ∧
        (Assertion.bytes db do' bs).holds m

/-- A refusal header with a zero payload is well-formed off success. -/
theorem headerWellFormed_refusal {s : Status} (h : s ≠ .ok) :
    Abi.HeaderWellFormed ⟨s, some ⟨0, 0, 0, 0⟩⟩ := by
  refine ⟨?_, ?_⟩
  · simp [h]
  · intro r hr
    simp only [Option.some.injEq] at hr
    cases hr
    decide

/-- The heap's record words are the ABI's record words of the token list. -/
theorem heapRecordWords_recordBytes {m : Mem} {tb : Block} {base : Offset}
    {toks : List Token} (hwf : Abi.TokensWellFormed toks)
    (hrec : tapeRecords m tb base toks) :
    heapRecordWords m tb base toks.length =
      Abi.recordWords toks.length (Abi.recordBytes toks) := by
  have key : ∀ (toks : List Token) (base : Offset),
      Abi.TokensWellFormed toks → tapeRecords m tb base toks →
      heapRecordWords m tb base toks.length =
        Abi.recordWords toks.length (Abi.recordBytes toks) := by
    intro toks
    induction toks with
    | nil => intro base _ _; rfl
    | cons t ts ih =>
        intro base hwft hrect
        have ht : t.start < 2 ^ 30 ∧ t.stop < 2 ^ 30 := hwft t (by simp)
        have hwfT : Abi.TokensWellFormed ts := fun u hu => hwft u (by simp [hu])
        have hload : m.load .u64 tb base =
            .ok (.int (encodeRecord t.kind t.start t.stop : Int)) :=
          hrect 0 t (by simp [List.get?])
        have htail : tapeRecords m tb (base + 8) ts := by
          intro k tk hk
          have h0 := hrect (k + 1) tk (by simpa [List.get?] using hk)
          have hidx : base + 8 * (k + 1) = (base + 8) + 8 * k := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm 8 (8 * k)]
          rwa [hidx] at h0
        have hih := ih (base + 8) hwfT htail
        show (match m.load .u64 tb base with
              | .ok (.int w) => w.toNat :: heapRecordWords m tb (base + 8) ts.length
              | _ => []) =
          Abi.recordWords (ts.length + 1) (Abi.recordBytes (t :: ts))
        rw [hload]
        simp only
        rw [show (encodeRecord t.kind t.start t.stop : Int).toNat =
            encodeRecord t.kind t.start t.stop from Int.toNat_natCast _]
        rw [hih]
        rw [Abi.recordWords_succ]
        rw [show Abi.recordBytes (t :: ts) =
            Abi.wordBytes (encodeRecord t.kind t.start t.stop) ++ Abi.recordBytes ts
            from rfl]
        rw [Abi.take_wordBytes, Abi.drop_wordBytes]
        rw [Abi.wordOf_wordBytes (Examples.encodeRecord_lt t.kind ht.1 ht.2)]
  exact key toks base hwf hrec

/-- A written record prefix reads back as the ABI record words. -/
theorem heapRecordWordsOpt_eq_recordWords {m : Mem} {tb : Block} {base : Offset}
    {toks : List Token} (hwf : Abi.TokensWellFormed toks)
    (hrec : tapeRecords m tb base toks) :
    heapRecordWordsOpt m tb base toks.length =
      some (Abi.recordWords toks.length (Abi.recordBytes toks)) := by
  induction toks generalizing base with
  | nil => rfl
  | cons t ts ih =>
      have ht : t.start < 2 ^ 30 ∧ t.stop < 2 ^ 30 := hwf t (by simp)
      have hwfT : Abi.TokensWellFormed ts := fun u hu => hwf u (by simp [hu])
      have hload : m.load .u64 tb base =
          .ok (.int (encodeRecord t.kind t.start t.stop : Int)) :=
        hrec 0 t (by simp [List.get?])
      have htail : tapeRecords m tb (base + 8) ts := by
        intro k tk hk
        have h0 := hrec (k + 1) tk (by simpa [List.get?] using hk)
        have hidx : base + 8 * (k + 1) = (base + 8) + 8 * k := by
          rw [Nat.mul_succ]; ac_rfl
        rwa [hidx] at h0
      have hih := ih hwfT htail
      unfold heapRecordWordsOpt
      rw [hload]
      simp only [Option.map_eq_map, List.length_cons]
      rw [hih]
      simp only [Option.map_some, Option.some.injEq]
      rw [Abi.recordWords_succ]
      rw [show Abi.recordBytes (t :: ts) =
          Abi.wordBytes (encodeRecord t.kind t.start t.stop) ++ Abi.recordBytes ts
          from rfl]
      rw [Abi.take_wordBytes, Abi.drop_wordBytes,
        Abi.wordOf_wordBytes (Examples.encodeRecord_lt t.kind ht.1 ht.2)]
      simp [Int.toNat_natCast]

/-- The option record reader consults only the declared prefix. -/
theorem heapRecordWordsOpt_congr {m m' : Mem} {tb : Block} {base : Offset} {k : Nat}
    (h : ∀ j, j < k → m.load .u64 tb (base + 8 * j) = m'.load .u64 tb (base + 8 * j)) :
    heapRecordWordsOpt m tb base k = heapRecordWordsOpt m' tb base k := by
  induction k generalizing base with
  | zero => rfl
  | succ k ih =>
      have h0 : m.load .u64 tb base = m'.load .u64 tb base := by
        simpa using h 0 (by omega)
      have htail : ∀ j, j < k →
          m.load .u64 tb ((base + 8) + 8 * j) =
            m'.load .u64 tb ((base + 8) + 8 * j) := by
        intro j hj
        have h' := h (j + 1) (by omega)
        simpa [show base + 8 * (j + 1) = (base + 8) + 8 * j by
          rw [Nat.mul_succ]; ac_rfl] using h'
      unfold heapRecordWordsOpt
      rw [h0]
      cases hl : m'.load .u64 tb base with
      | error f => rfl
      | ok v =>
          cases v with
          | undef => rfl
          | ptr b o => rfl
          | int w => simp only; rw [ih htail]

/-- A failed load inside the declared count makes the reader refuse. -/
theorem heapRecordWordsOpt_eq_none_of_load_fail {m : Mem} {tb : Block} {base : Offset}
    {k j : Nat} (hj : j < k)
    (hfail : ∀ w : Int, m.load .u64 tb (base + 8 * j) ≠ .ok (.int w)) :
    heapRecordWordsOpt m tb base k = none := by
  induction k generalizing base j with
  | zero => omega
  | succ k ih =>
      unfold heapRecordWordsOpt
      cases hl : m.load .u64 tb base with
      | error f => rfl
      | ok v =>
          cases v with
          | undef => rfl
          | ptr b o => rfl
          | int w =>
              by_cases hj0 : j = 0
              · subst hj0
                exact absurd hl (hfail w)
              · have hj1 : 1 ≤ j := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hj0)
                have hj' : j - 1 < k := by omega
                have htail : ∀ w' : Int,
                    m.load .u64 tb ((base + 8) + 8 * (j - 1)) ≠
                      .ok (.int w') := by
                  intro w' hw'
                  apply hfail w'
                  have hsub : j - 1 + 1 = j := Nat.sub_add_cancel hj1
                  have hidx : (base + 8) + 8 * (j - 1) = base + 8 * j := by
                    rw [Nat.add_assoc, Nat.add_comm 8, ← Nat.mul_succ,
                      Nat.succ_eq_add_one, Nat.sub_add_cancel hj1]
                  rwa [hidx] at hw'
                have hnone := ih (base := base + 8) (j := j - 1) hj' htail
                simp [hnone]

/-- The entry's name is the shipped `json_parse`. -/
theorem jsonFullFunc_name : jsonFullFunc.name = "json_parse" := by
  rfl

/-- The witness heap's block 1 holds the input bytes. -/
theorem fullWitnessMem_bytes (bytes : Bytes) (cap : Nat) :
    (Assertion.bytes 1 0 bytes).holds (fullWitnessMem bytes cap) := by
  intro i hi
  simp [fullWitnessMem, Mem.cell?, hi]

/-- The header word decodes to an `ok` header whatever value the second word
holds: `decodeHeader` ignores it on success. -/
theorem decodeHeader_ok_any (ow : Nat) :
    Abi.decodeHeader (Abi.statusWord okHeader) ow = some okHeader := by
  simp [Abi.decodeHeader, okHeader, Abi.statusWord, Abi.statusCode,
    Abi.statusOfCode?]

/-- Decoding the final heap's words returns the header and record observation,
for any second word the header decode accepts on that status word. -/
theorem decodeHeapWords_eq {m : Mem} {tb : Block} {to' : Offset}
    {h : Abi.Header} {toks : List Token} {ow : Nat}
    (hwf : Abi.HeaderWellFormed h) (htoks : Abi.TokensWellFormed toks)
    (hsw : m.load .u64 tb to' = .ok (.int (Abi.statusWord h : Int)))
    (how : m.load .u64 tb (to' + 8) = .ok (.int (ow : Int)))
    (hdec : Abi.decodeHeader (Abi.statusWord h) ow = some h)
    (hrec : tapeRecords m tb (to' + 16) toks) :
    decodeHeapWords m tb to' toks.length = some (h.observation toks) := by
  unfold decodeHeapWords
  rw [hsw, how]
  simp only [Int.toNat_natCast]
  rw [hdec]
  rw [heapRecordWords_recordBytes htoks hrec]
  rw [Abi.decodeTokens_recordWords_recordBytes toks htoks]
  rfl

/-- On `ok` the lexer status is `ok`, so the committed prefix is the whole
token list. -/
theorem refLexStatus_ok_of_refStatus_ok {bs : Bytes} {cap : Nat}
    (h : refStatus bs cap = .ok) : refLexStatus bs cap = .ok := by
  unfold refStatus at h
  by_cases h30 : 2 ^ 30 ≤ bs.length
  · rw [if_pos h30] at h
    exact absurd h (by decide)
  · rw [if_neg h30] at h
    by_cases hc : fullRefMaxTokens cap < (refLex bs).length
    · rw [if_pos hc] at h
      exact absurd h (by decide)
    · rw [if_neg hc] at h
      by_cases ht : Walk.tokenize bs = none
      · rw [if_pos ht] at h
        exact absurd h (by decide)
      · unfold refLexStatus
        rw [if_neg hc, if_neg ht]

/-- The observable count is the decoded token count; no ghost count is needed. -/
theorem publicCount_eq_tokens_length (bs : Bytes) (cap : Nat) :
    publicCount bs cap = (cEntryObservation bs cap).tokens.length := by
  unfold publicCount cEntryObservation Examples.tapeCountWord
  by_cases h : refStatus bs cap = .ok
  · simp [h, refLexCount_eq_length (refLexStatus_ok_of_refStatus_ok h)]
  · simp [h]

/-- The public header is well formed. -/
theorem publicHeader_wellFormed (bs : Bytes) (cap : Nat) :
    Abi.HeaderWellFormed (publicHeader bs cap) := by
  unfold publicHeader
  by_cases h : refStatus bs cap = .ok
  · rw [if_pos h]
    simpa [h, okHeader] using Examples.okHeader_wellFormed
  · rw [if_neg h]
    exact headerWellFormed_refusal h

/-- A refusal payload of zeros contributes nothing to the status word. -/
theorem statusWord_zeroPayload (s : Status) :
    Abi.statusWord ⟨s, some ⟨0, 0, 0, 0⟩⟩ = Abi.statusCode s := by
  simp [Abi.statusWord]

/-- The public header's status word is its status code, on either status. -/
theorem statusWord_publicHeader (bs : Bytes) (cap : Nat) :
    Abi.statusWord (publicHeader bs cap) = Abi.statusCode (refStatus bs cap) := by
  by_cases h : refStatus bs cap = .ok
  · simp [publicHeader, h, Abi.statusWord]
  · simp [publicHeader, h, Abi.statusWord]

/-- The status word and the count word decode to the public header. -/
theorem decodeHeader_publicHeader (bs : Bytes) (cap : Nat) :
    Abi.decodeHeader (Abi.statusWord (publicHeader bs cap)) (publicCount bs cap) =
      some (publicHeader bs cap) := by
  unfold publicHeader publicCount
  by_cases h : refStatus bs cap = .ok
  · rw [if_pos h]
    simpa [h, okHeader] using decodeHeader_ok_any (Examples.tapeCountWord bs cap)
  · have hwf : Abi.HeaderWellFormed
        (⟨refStatus bs cap, some ⟨0, 0, 0, 0⟩⟩ : Abi.Header) :=
      headerWellFormed_refusal h
    have hcnt : Examples.tapeCountWord bs cap = 0 := by
      unfold Examples.tapeCountWord
      rw [if_neg h]
    rw [if_neg h, hcnt]
    have hdec := Abi.decodeHeader_statusWord
      (⟨refStatus bs cap, some ⟨0, 0, 0, 0⟩⟩ : Abi.Header) hwf
    simpa [Abi.offsetWord] using hdec

/-- The header's observation with the committed tokens is the entry
observation. -/
theorem publicHeader_observation (bs : Bytes) (cap : Nat) :
    (publicHeader bs cap).observation
        (if refStatus bs cap = .ok then refLex bs else []) =
      cEntryObservation bs cap := by
  unfold publicHeader cEntryObservation Abi.Header.observation
  by_cases h : refStatus bs cap = .ok <;> simp [h]

/-- The header/count pair depends only on the two header words. -/
theorem decodePublicHeader_congr {m m' : Mem} {tb : Block} {to' : Offset}
    (h0 : m.load .u64 tb to' = m'.load .u64 tb to')
    (h1 : m.load .u64 tb (to' + 8) = m'.load .u64 tb (to' + 8)) :
    decodePublicHeader m tb to' = decodePublicHeader m' tb to' := by
  unfold decodePublicHeader
  rw [h0, h1]

/-- On success the public decoder returns the entry observation from the two
header words and the written record prefix. -/
theorem decodePublicResult_public_ok {m : Mem} {tb : Block} {to' : Offset}
    {bs : Bytes} {cap : Nat}
    (h30 : bs.length < 2 ^ 30)
    (hst : refStatus bs cap = .ok)
    (hwords : publicWords m tb to' bs cap)
    (hrec : tapeRecords m tb (to' + 16) ((refLex bs).take (refLexCount bs cap))) :
    decodePublicResult m tb to' = some (cEntryObservation bs cap) := by
  have hcnt : publicCount bs cap = (refLex bs).length := by
    unfold publicCount Examples.tapeCountWord
    rw [if_pos hst]
    exact refLexCount_eq_length (refLexStatus_ok_of_refStatus_ok hst)
  have hrc : refLexCount bs cap = (refLex bs).length :=
    refLexCount_eq_length (refLexStatus_ok_of_refStatus_ok hst)
  have hrecFull : tapeRecords m tb (to' + 16) (refLex bs) := by
    have h2 := hrec
    rw [hrc, List.take_length] at h2
    exact h2
  have hhok : (publicHeader bs cap).status = .ok := by
    simp [publicHeader, hst]
  have hdh : decodePublicHeader m tb to' = some (publicHeader bs cap, publicCount bs cap) := by
    unfold decodePublicHeader
    obtain ⟨hw0, hw1⟩ := hwords
    rw [hw0, hw1]
    simp only [Int.toNat_natCast]
    rw [decodeHeader_publicHeader]
    simp [hhok]
  unfold decodePublicResult
  rw [hdh]
  simp only
  rw [hcnt]
  rw [heapRecordWordsOpt_eq_recordWords (Examples.refLex_tokensWellFormed h30) hrecFull]
  simp only [Option.bind_some]
  rw [Abi.decodeTokens_recordWords_recordBytes (refLex bs)
    (Examples.refLex_tokensWellFormed h30)]
  simpa [hst] using publicHeader_observation bs cap

/-- Off success the public decoder reads no record word at all. -/
theorem decodePublicResult_public_refusal {m : Mem} {tb : Block} {to' : Offset}
    {bs : Bytes} {cap : Nat}
    (hne : refStatus bs cap ≠ .ok)
    (hwords : publicWords m tb to' bs cap) :
    decodePublicResult m tb to' = some (cEntryObservation bs cap) := by
  have hdh : decodePublicHeader m tb to' = some (publicHeader bs cap, 0) := by
    unfold decodePublicHeader
    obtain ⟨hw0, hw1⟩ := hwords
    rw [hw0, hw1]
    simp only [Int.toNat_natCast]
    rw [decodeHeader_publicHeader]
    simp [publicHeader, hne]
  unfold decodePublicResult
  rw [hdh]
  dsimp only
  rw [show heapRecordWordsOpt m tb (to' + 16) 0 = some [] from rfl]
  simp only [Option.bind_some]
  rw [show Abi.decodeTokens ([] : List Nat) = some [] from rfl]
  simp only [Option.map_some]
  simpa [hne] using publicHeader_observation bs cap

/-- The public decoder reconstructs the entry observation from the two header
words and the prefix the entry commits. -/
theorem decodePublicResult_public {m : Mem} {tb : Block} {to' : Offset}
    {bs : Bytes} {cap : Nat}
    (h30 : bs.length < 2 ^ 30)
    (hwords : publicWords m tb to' bs cap)
    (hrec : tapeRecords m tb (to' + 16) ((refLex bs).take (publicCount bs cap))) :
    decodePublicResult m tb to' = some (cEntryObservation bs cap) := by
  by_cases hst : refStatus bs cap = .ok
  · have hcnt : publicCount bs cap = refLexCount bs cap := by
      unfold publicCount Examples.tapeCountWord
      rw [if_pos hst]
    have hrec' : tapeRecords m tb (to' + 16) ((refLex bs).take (refLexCount bs cap)) := by
      simpa [hcnt] using hrec
    exact decodePublicResult_public_ok h30 hst hwords hrec'
  · exact decodePublicResult_public_refusal hst hwords

/-- The decoder consults only the header pair and the declared record prefix. -/
theorem decodePublicResult_congr {m m' : Mem} {tb : Block} {to' : Offset}
    {h : Abi.Header} {count : Nat}
    (hdr : decodePublicHeader m tb to' = some (h, count))
    (hdr' : decodePublicHeader m' tb to' = some (h, count))
    (hrec : ∀ j, j < count →
      m.load .u64 tb (to' + 16 + 8 * j) = m'.load .u64 tb (to' + 16 + 8 * j)) :
    decodePublicResult m tb to' = decodePublicResult m' tb to' := by
  unfold decodePublicResult
  rw [hdr, hdr']
  simp only [Option.bind_some]
  rw [heapRecordWordsOpt_congr (h := by intro j hj; exact hrec j hj)]

/-- A missing record word inside the declared count makes the public decoder
refuse instead of returning a shortened tape. -/
theorem decodePublicResult_none_of_missing_prefix {m : Mem} {tb : Block} {to' : Offset}
    {sw ow j k : Nat}
    (h0 : m.load .u64 tb to' = .ok (.int (sw : Int)))
    (h1 : m.load .u64 tb (to' + 8) = .ok (.int (ow : Int)))
    (hok : ∃ h : Abi.Header, Abi.decodeHeader sw ow = some h ∧ h.status = .ok)
    (hcount : ow = k + 1) (hj : j < k + 1)
    (hfail : ∀ w : Int, m.load .u64 tb (to' + 16 + 8 * j) ≠ .ok (.int w)) :
    decodePublicResult m tb to' = none := by
  obtain ⟨h, hdec, hstatus⟩ := hok
  have hdh : decodePublicHeader m tb to' = some (h, k + 1) := by
    unfold decodePublicHeader
    rw [h0, h1]
    simp only [Int.toNat_natCast]
    rw [hdec]
    simp [hcount, hstatus]
  unfold decodePublicResult
  rw [hdh]
  simp only
  rw [heapRecordWordsOpt_eq_none_of_load_fail (k := k + 1) (j := j) hj]
  · simp
  · exact hfail

/-- **Entry to return over the shipped arguments and initial heap.** Every
admitted `json_parse` call terminates, does not fault, returns consistently,
returns the entry's status code, keeps its writes inside the tape region, and
leaves a heap whose words decode to the entry's observation. -/
theorem jsonParse_entry (cap : Nat) (bs : Bytes) (args : List Val) (m : Mem)
    (hcall : jsonParseCall cap bs args m) :
    ∃ (db tb : Block) (do' to' : Offset) (n : Nat) (v : Val) (m' : Mem),
      args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
        n = bs.length ∧
        HaltsTo (initState jsonFullFunc args m) (.ret v m') ∧
        (∀ v' m'', HaltsTo (initState jsonFullFunc args m) (.ret v' m'') →
          v' = v ∧ m'' = m') ∧
        (∀ fl, ¬ HaltsTo (initState jsonFullFunc args m) (.fault fl)) ∧
        v = .int (Abi.statusCode (refStatus bs cap) : Int) ∧
        jsonFrame m m' tb to' (16 + 8 * refLexCount bs cap) ∧
        decodeHeapWords m' tb to' ((cEntryObservation bs cap).tokens.length) =
          some (cEntryObservation bs cap) := by
  obtain ⟨hpre, db, tb, do', to', n, hargs, hn, hbytes⟩ := hcall
  obtain ⟨v, m', hhalts, hpost⟩ := Examples.jsonFull_totalCorrect args m hpre
  obtain ⟨db', tb', do'', to'', n', cap', bs', hargs', hbslen, hb30, hbytesM, hv,
    htwo, hrec, hframe, hokimp⟩ := hpost
  rw [hargs] at hargs'
  cases hargs'
  have hbsEq : bs' = bs := by
    have h := bytes_unique hn.symm hbslen hbytes hbytesM
    exact h.symm
  subst bs'
  have hcons : ∀ v' m'',
      HaltsTo (initState jsonFullFunc args m) (.ret v' m'') → v' = v ∧ m'' = m' := by
    intro v' m'' h'
    cases HaltsTo_deterministic hhalts h'
    exact ⟨rfl, rfl⟩
  have hff : ∀ fl, ¬ HaltsTo (initState jsonFullFunc args m) (.fault fl) :=
    Examples.jsonFull_faultFree args m hpre
  refine ⟨db, tb, do', to', n, v, m', hargs, hn, hhalts, hcons, hff, hv, hframe, ?_⟩
  by_cases hst : refStatus bs cap = .ok
  · obtain ⟨hcount, hwords2, -⟩ := hokimp hst
    have htoksw : Abi.TokensWellFormed (refLex bs) := Examples.refLex_tokensWellFormed hb30
    have hlen : (cEntryObservation bs cap).tokens.length = (refLex bs).length := by
      simp [cEntryObservation, hst]
    have hrecFull : tapeRecords m' tb (to' + 16) (refLex bs) := by
      have h2 := hrec
      rw [hcount, List.take_length] at h2
      exact h2
    have hdec := decodeHeapWords_eq (h := okHeader) Examples.okHeader_wellFormed
      htoksw hwords2.1 hwords2.2 (decodeHeader_ok_any _) hrecFull
    rw [hlen, hdec]
    congr 1
    simp [cEntryObservation, hst, Abi.Header.observation, Examples.okHeader]
  · have hne : refStatus bs cap ≠ .ok := hst
    have hlen : (cEntryObservation bs cap).tokens.length = 0 := by
      simp [cEntryObservation, hne]
    have hwf : Abi.HeaderWellFormed
        (⟨refStatus bs cap, some ⟨0, 0, 0, 0⟩⟩ : Abi.Header) :=
      headerWellFormed_refusal hne
    have htoksw : Abi.TokensWellFormed ([] : List Token) := by
      intro t ht
      simp at ht
    have hrec0 : tapeRecords m' tb (to' + 16) ([] : List Token) := by
      intro k tk hk
      simp [List.get?] at hk
    have hcw : Examples.tapeCountWord bs cap = 0 := by
      unfold Examples.tapeCountWord
      rw [if_neg hne]
    have hword1 : m'.load .u64 tb (to' + 8) = .ok (.int 0) := by
      simpa [hcw] using htwo.2
    have hdecHeader :
        Abi.decodeHeader
          (Abi.statusWord (⟨refStatus bs cap, some ⟨0, 0, 0, 0⟩⟩ : Abi.Header)) 0 =
          some (⟨refStatus bs cap, some ⟨0, 0, 0, 0⟩⟩ : Abi.Header) := by
      have h := Abi.decodeHeader_statusWord
        (⟨refStatus bs cap, some ⟨0, 0, 0, 0⟩⟩ : Abi.Header) hwf
      simpa [Abi.offsetWord] using h
    have hdec := decodeHeapWords_eq
      (h := (⟨refStatus bs cap, some ⟨0, 0, 0, 0⟩⟩ : Abi.Header)) hwf htoksw
      htwo.1 hword1 hdecHeader hrec0
    have hobsEq : (⟨refStatus bs cap, some ⟨0, 0, 0, 0⟩⟩ : Abi.Header).observation [] =
        cEntryObservation bs cap := by
      simp [cEntryObservation, hne, Abi.Header.observation]
    rw [show ([] : List Token).length = 0 from rfl, hobsEq] at hdec
    rw [hlen]
    exact hdec

/-- **The C call boundary and the reference agreement, under a general
reference premise.** This is the general-premise form; its premise-free
specialization to the canonical reference is
`jsonParse_entry_correct_cReference`. It names the shipped entry and starts from
its actual arguments and initial heap; the five-field premise supplies every
Lean-LLVM / `decodeNativeOut` equality. On success the decoded observation's
status is `ok` and its token spans are the reference tape's; on refusal its
status and public error fields are the reference error's; and the accepted
document is walk-valid within the entry's limits. -/
theorem jsonParse_entry_correct (cap : Nat) (r : Reference)
    (P : CReferencePremise cap r) (bs : Bytes) (args : List Val) (m : Mem)
    (hcall : jsonParseCall cap bs args m) :
    ∃ (db tb : Block) (do' to' : Offset) (n : Nat) (v : Val) (m' : Mem),
      args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
        n = bs.length ∧
        HaltsTo (initState jsonFullFunc args m) (.ret v m') ∧
        (∀ v' m'', HaltsTo (initState jsonFullFunc args m) (.ret v' m'') →
          v' = v ∧ m'' = m') ∧
        (∀ fl, ¬ HaltsTo (initState jsonFullFunc args m) (.fault fl)) ∧
        v = .int (Abi.statusCode (refStatus bs cap) : Int) ∧
        decodeHeapWords m' tb to' ((cEntryObservation bs cap).tokens.length) =
          some (cEntryObservation bs cap) ∧
        (match r.parse bs with
         | .ok t =>
             (cEntryObservation bs cap).status = .ok ∧
               (cEntryObservation bs cap).tokens = r.tokensOf t ∧
               ∃ w : JValue, walkValidDocument bs w ∧
                 withinLimits ⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩ bs w
         | .error e =>
             (cEntryObservation bs cap).status = r.statusOf e ∧
               (cEntryObservation bs cap).refusal = some (r.errorOf e)) := by
  obtain ⟨db, tb, do', to', n, v, m', hargs, hn, hhalts, hcons, hff, hv, _, hdec⟩ :=
    jsonParse_entry cap bs args m hcall
  refine ⟨db, tb, do', to', n, v, m', hargs, hn, hhalts, hcons, hff, hv, hdec, ?_⟩
  cases hp : r.parse bs with
  | ok t =>
      have hst := P.acceptStatus bs t hp
      have htok := P.acceptTokens bs t hp
      have hdoc := P.acceptDocument bs t hp
      exact ⟨hst, by simpa [cEntryObservation, hst] using htok.symm, hdoc⟩
  | error e =>
      have hst := P.refuseStatus bs e hp
      have hrf := P.refuseRefusal bs e hp
      have hne : refStatus bs cap ≠ .ok := by
        intro hok
        rw [hok] at hst
        exact r.error_not_ok e hst.symm
      exact ⟨hst, by simpa [cEntryObservation, hne] using hrf⟩

/-- The witness heap admits the entry call: for every input shorter than
`2 ^ 30` and every capacity in `[2, 2 ^ 64)`, the caller's arguments and the
witness heap satisfy the entry's call boundary. -/
theorem fullWitnessCall (bs : Bytes) (cap : Nat)
    (h30 : bs.length < 2 ^ 30) (h2 : 2 ≤ cap) (hcap : cap < 2 ^ 64) :
    jsonParseCall cap bs
      [.ptr 1 0, .int (bs.length : Int), .ptr 2 0, .int (cap : Int)]
      (fullWitnessMem bs cap) :=
  ⟨fullWitnessPre bs cap h30 h2 hcap, 1, 2, 0, 0, bs.length,
    rfl, rfl, fullWitnessMem_bytes bs cap⟩

/-- The unconditional shipped-entry theorem at `cReference`: every call
admitted by `jsonParseCall` runs to a unique fault-free return whose value is
the policy status code and whose heap decodes to the policy observation, with
the reference's token list and an in-limits walk-valid document on `ok`, and
exactly the policy status with the zero public refusal on any other status. -/
theorem jsonParse_entry_correct_cReference (cap : Nat) (bs : Bytes)
    (args : List Val) (m : Mem) (hcall : jsonParseCall cap bs args m) :
    jsonFullFunc.name = "json_parse" ∧
      ∃ (db tb : Block) (do' to' : Offset) (n : Nat) (v : Val) (m' : Mem),
        args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
          n = bs.length ∧
          HaltsTo (initState jsonFullFunc args m) (.ret v m') ∧
          (∀ v' m'', HaltsTo (initState jsonFullFunc args m) (.ret v' m'') →
            v' = v ∧ m'' = m') ∧
          (∀ fl, ¬ HaltsTo (initState jsonFullFunc args m) (.fault fl)) ∧
          v = .int (Abi.statusCode (refStatus bs cap) : Int) ∧
          decodeHeapWords m' tb to' ((cEntryObservation bs cap).tokens.length) =
            some (cEntryObservation bs cap) ∧
          (refStatus bs cap = .ok →
            (cEntryObservation bs cap).status = .ok ∧
              (cEntryObservation bs cap).tokens = refLex bs ∧
              ∃ w : JValue, walkValidDocument bs w ∧
                withinLimits ⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩ bs w) ∧
          (refStatus bs cap ≠ .ok →
            (cEntryObservation bs cap).status = refStatus bs cap ∧
              (cEntryObservation bs cap).refusal = some ⟨0, 0, 0, 0⟩) := by
  obtain ⟨db, tb, do', to', n, v, m', hargs, hn, hhalts, hcons, hff, hv, hdec,
    hpol⟩ :=
    jsonParse_entry_correct cap (cReference cap) (cReference_premise cap) bs args m hcall
  refine ⟨jsonFullFunc_name, db, tb, do', to', n, v, m', hargs, hn, hhalts, hcons, hff,
    hv, hdec, ?_, ?_⟩
  · intro hok
    have hparse_ok : ∃ t, (cReference cap).parse bs = .ok t := by
      cases hp : (cReference cap).parse bs with
      | ok t => exact ⟨t, rfl⟩
      | error e =>
          change cReferenceParse cap bs = .error e at hp
          unfold cReferenceParse at hp
          rw [dite_eq_left hok] at hp
          cases hp
    obtain ⟨t, hparse_ok⟩ := hparse_ok
    rw [hparse_ok] at hpol
    obtain ⟨hst, htok, hdoc⟩ := hpol
    exact ⟨hst, htok.trans ((cReference_premise cap).acceptTokens bs t hparse_ok), hdoc⟩
  · intro hne
    have hrr := cReference_parse_refuses (cap := cap) hne
    rw [hrr] at hpol
    simpa [cReference] using hpol

/-- On the witness heap the entry halts returning the policy status code and
its block-2, offset-0 heap decodes to the policy observation. -/
theorem jsonParse_entry_policy_run (bs : Bytes) (cap : Nat)
    (h30 : bs.length < 2 ^ 30) (h2 : 2 ≤ cap) (hcap : cap < 2 ^ 64) :
    ∃ m', HaltsTo (initState jsonFullFunc
        [.ptr 1 0, .int (bs.length : Int), .ptr 2 0, .int (cap : Int)]
        (fullWitnessMem bs cap))
        (.ret (.int (Abi.statusCode (refStatus bs cap) : Int)) m') ∧
      decodeHeapWords m' 2 0 ((cEntryObservation bs cap).tokens.length) =
        some (cEntryObservation bs cap) := by
  have hcall := fullWitnessCall bs cap h30 h2 hcap
  obtain ⟨-, db, tb, do', to', n, v, m', hargs, _, hhalts, _, _, hv, hdec, -, -⟩ :=
    jsonParse_entry_correct_cReference cap bs
      [.ptr 1 0, .int (bs.length : Int), .ptr 2 0, .int (cap : Int)]
      (fullWitnessMem bs cap) hcall
  cases hargs
  refine ⟨m', ?_, ?_⟩
  · simpa [hv] using hhalts
  · exact hdec

/-- For input `1 2` at capacity 5, the entry returns status code 1 and its
final heap decodes to the invalid, zero-payload, empty-token observation. -/
theorem jsonParse_entry_invalid :
    ∃ m', HaltsTo (initState jsonFullFunc
        [.ptr 1 0, .int (3 : Int), .ptr 2 0, .int (5 : Int)]
        (fullWitnessMem [0x31, 0x20, 0x32] 5)) (.ret (.int 1) m') ∧
      decodeHeapWords m' 2 0 0 =
        some ⟨.invalid, some ⟨0, 0, 0, 0⟩, []⟩ := by
  obtain ⟨m', hhalts, hdec⟩ :=
    jsonParse_entry_policy_run [0x31, 0x20, 0x32] 5 (by decide) (by decide) (by decide)
  refine ⟨m', ?_, ?_⟩
  · simpa [refStatus_spaced_two, Abi.statusCode] using hhalts
  · simpa [cEntryObservation, refStatus_spaced_two] using hdec

/-- For input `[1]` at capacity 3, the entry returns status code 4 and its
final heap decodes to the out-of-capacity, zero-payload, empty-token
observation. -/
theorem jsonParse_entry_capacity :
    ∃ m', HaltsTo (initState jsonFullFunc
        [.ptr 1 0, .int (3 : Int), .ptr 2 0, .int (3 : Int)]
        (fullWitnessMem [0x5B, 0x31, 0x5D] 3)) (.ret (.int 4) m') ∧
      decodeHeapWords m' 2 0 0 =
        some ⟨.outOfCapacity, some ⟨0, 0, 0, 0⟩, []⟩ := by
  obtain ⟨m', hhalts, hdec⟩ :=
    jsonParse_entry_policy_run [0x5B, 0x31, 0x5D] 3 (by decide) (by decide) (by decide)
  refine ⟨m', ?_, ?_⟩
  · simpa [refStatus_array_capacity, Abi.statusCode] using hhalts
  · simpa [cEntryObservation, refStatus_array_capacity] using hdec

/-- For the 19-byte nine-deep input at capacity 21, the entry returns status
code 3 and its final heap decodes to the depth-exceeded, zero-payload,
empty-token observation. -/
theorem jsonParse_entry_depth :
    ∃ m', HaltsTo (initState jsonFullFunc
        [.ptr 1 0, .int (19 : Int), .ptr 2 0, .int (21 : Int)]
        (fullWitnessMem [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B,
          0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 21))
        (.ret (.int 3) m') ∧
      decodeHeapWords m' 2 0 0 =
        some ⟨.depthExceeded, some ⟨0, 0, 0, 0⟩, []⟩ := by
  obtain ⟨m', hhalts, hdec⟩ :=
    jsonParse_entry_policy_run
      [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B,
        0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 21
      (by decide) (by decide) (by decide)
  refine ⟨m', ?_, ?_⟩
  · simpa [refStatus_tooDeep, Abi.statusCode] using hhalts
  · simpa [cEntryObservation, refStatus_tooDeep] using hdec

/-- For the 21-byte numeral at capacity 3, the entry returns status code 0 and
its final heap decodes to the ok observation with the single number token
spanning bytes 0 through 21. -/
theorem jsonParse_entry_longNumber :
    ∃ m', HaltsTo (initState jsonFullFunc
        [.ptr 1 0, .int (21 : Int), .ptr 2 0, .int (3 : Int)]
        (fullWitnessMem [0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31,
          0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31] 3))
        (.ret (.int 0) m') ∧
      decodeHeapWords m' 2 0 1 =
        some ⟨.ok, none, [⟨.number, 0, 21⟩]⟩ := by
  obtain ⟨m', hhalts, hdec⟩ :=
    jsonParse_entry_policy_run
      [0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31,
        0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31, 0x31] 3
      (by decide) (by decide) (by decide)
  refine ⟨m', ?_, ?_⟩
  · simpa [refStatus_longNumber, Abi.statusCode] using hhalts
  · simpa [cEntryObservation, refStatus_longNumber, refLex_longNumber] using hdec

/-- The null witness heap decodes, at one record, to the `ok` null observation. -/
example :
    ∃ m', HaltsTo (initState jsonFullFunc
        [.ptr 1 0, .int (4 : Int), .ptr 2 0, .int (3 : Int)]
        (fullWitnessMem [0x6E, 0x75, 0x6C, 0x6C] 3)) (.ret (.int 0) m') ∧
      decodeHeapWords m' 2 0 1 =
        some (Abi.Header.observation okHeader [⟨.null, 0, 4⟩]) := by
  obtain ⟨m', hhalts, h0, h8l, h16, -⟩ := Examples.jsonFullWitness_null
  refine ⟨m', hhalts, ?_⟩
  have hword0 : m'.load .u64 2 0 =
      .ok (.int (Abi.statusWord okHeader : Int)) := by
    simpa [Examples.okHeader, Abi.statusWord, Abi.statusCode] using h0
  have hword1 : m'.load .u64 2 8 = .ok (.int 1) := by simpa using h8l
  have hrec : tapeRecords m' 2 (0 + 16) [⟨.null, 0, 4⟩] := by
    intro k tk hk
    cases k with
    | zero =>
        simp only [List.get?] at hk
        cases hk
        simpa using h16
    | succ k =>
        simp [List.get?] at hk
  have htoksw : Abi.TokensWellFormed [⟨.null, 0, 4⟩] := by
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    decide
  exact decodeHeapWords_eq (h := okHeader) (ow := 1) Examples.okHeader_wellFormed
    htoksw hword0 hword1 (decodeHeader_ok_any 1) hrec

/-- The null witness call is admitted, and its final heap decodes to the
entry's observation. -/
example :
    jsonParseCall 3 nullBytes [.ptr 1 0, .int (4 : Int), .ptr 2 0, .int (3 : Int)]
        (fullWitnessMem nullBytes 3) ∧
      ∃ m', HaltsTo (initState jsonFullFunc
          [.ptr 1 0, .int (4 : Int), .ptr 2 0, .int (3 : Int)]
          (fullWitnessMem nullBytes 3)) (.ret (.int 0) m') ∧
        decodeHeapWords m' 2 0 ((cEntryObservation nullBytes 3).tokens.length) =
          some (cEntryObservation nullBytes 3) := by
  have hcall : jsonParseCall 3 nullBytes
      [.ptr 1 0, .int (4 : Int), .ptr 2 0, .int (3 : Int)]
      (fullWitnessMem nullBytes 3) := by
    refine ⟨Examples.fullWitnessPre nullBytes 3 (by decide) (by decide) (by decide),
      1, 2, 0, 0, 4, rfl, by decide, fullWitnessMem_bytes nullBytes 3⟩
  refine ⟨hcall, ?_⟩
  obtain ⟨m', hhalts, h0, h8l, h16, -⟩ := Examples.jsonFullWitness_null
  refine ⟨m', hhalts, ?_⟩
  rw [cEntryObservation_null]
  have hword0 : m'.load .u64 2 0 =
      .ok (.int (Abi.statusWord okHeader : Int)) := by
    simpa [Examples.okHeader, Abi.statusWord, Abi.statusCode] using h0
  have hword1 : m'.load .u64 2 8 = .ok (.int 1) := by simpa using h8l
  have hrec : tapeRecords m' 2 (0 + 16) [⟨.null, 0, 4⟩] := by
    intro k tk hk
    cases k with
    | zero =>
        simp only [List.get?] at hk
        cases hk
        simpa using h16
    | succ k =>
        simp [List.get?] at hk
  have htoksw : Abi.TokensWellFormed [⟨.null, 0, 4⟩] := by
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    decide
  have hdec := decodeHeapWords_eq (h := okHeader) (ow := 1)
    Examples.okHeader_wellFormed htoksw hword0 hword1 (decodeHeader_ok_any 1) hrec
  simpa [Examples.okHeader, Abi.Header.observation] using hdec

/-- The refusing input `]` takes the reference's `.error` branch with the
invalid status, and the entry exposes the invalid status with the zero public
payload. -/
example :
    ∃ e : { s : Status // s ≠ .ok },
      (cReference 3).parse [0x5D] = .error e ∧ e.1 = .invalid ∧
        (cEntryObservation [0x5D] 3).status = .invalid ∧
          (cEntryObservation [0x5D] 3).refusal = some ⟨0, 0, 0, 0⟩ := by
  have htk : Walk.tokenize [0x5D] = some [⟨.closeBracket, 0, 1⟩] := by
    have h0 : Walk.tokenizeFrom [0x5D] 0 =
        (Walk.tokenizeFrom [0x5D] 1).map (fun rest => ⟨.closeBracket, 0, 1⟩ :: rest) :=
      Walk.tokenizeFrom_step (bs := [0x5D]) (i := 0) (tk := ⟨.closeBracket, 0, 1⟩)
        (by decide) (by decide)
    have h1 : Walk.tokenizeFrom [0x5D] 1 = some [] :=
      Walk.tokenizeFrom_end [0x5D] (i := 1) (by decide)
    rw [Walk.tokenize, h0, h1]
    rfl
  have hst : refStatus [0x5D] 3 = .invalid := by
    unfold refStatus
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    rw [ite_eq_right (by rw [htk]; simp)]
    decide
  have hne : refStatus [0x5D] 3 ≠ .ok := by rw [hst]; decide
  refine ⟨⟨refStatus [0x5D] 3, hne⟩, cReference_parse_refuses hne, hst, ?_, ?_⟩
  · exact hst
  · simp [cEntryObservation, hne]

/-! ## The final admission and the observable-count entry -/

/-- The source admission implies the revision-1 model admission: the old
record-window clause follows from the full-disjointness disjunct. -/
theorem sourceAdmittedCall_jsonFullPre {cap : Nat} {bs : Bytes} {args : List Val}
    {m : Mem} (h : sourceAdmittedCall cap bs args m) : jsonFullPre args m := by
  obtain ⟨db, tb, do', to', n, hargs, hn, h2, hcap, htape, hrecpre, hinp, hdis, -⟩ := h
  refine ⟨db, tb, do', to', n, cap, hargs, h2, hcap, htape, hrecpre, hinp, ?_⟩
  rcases hdis with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Nat.le_trans h (Nat.le_add_right to' 16)))

/-- The source admission carries the tape's two-word minimum. -/
theorem sourceAdmittedCall_cap_two {cap : Nat} {bs : Bytes} {args : List Val} {m : Mem}
    (h : sourceAdmittedCall cap bs args m) : 2 ≤ cap := by
  obtain ⟨_, _, _, _, _, _, _, h2, _, _, _, _, _, _⟩ := h
  exact h2

/-- Inside one block the whole header, both words, is outside the input. -/
theorem fullDisjoint_header_safe {do' to' n cap i j : Nat}
    (h2 : 2 ≤ cap) (hd : do' + n ≤ to' ∨ to' + 8 * cap ≤ do')
    (hi : i < n) (hj : j < 16) : do' + i ≠ to' + j := by
  intro heq
  rcases hd with h | h <;> omega

/-- The memory-location form: no input byte address is a header byte address. -/
theorem fullDisjoint_input_header_ne {db tb : Block} {do' to' : Offset} {n cap i j : Nat}
    (h2 : 2 ≤ cap) (hd : fullDisjointInputTape db tb do' to' n cap)
    (hi : i < n) (hj : j < 16) :
    (db, do' + i) ≠ (tb, to' + j) := by
  intro heq
  have hdb : db = tb := congrArg Prod.fst heq
  have hoff : do' + i = to' + j := congrArg Prod.snd heq
  subst hdb
  rcases hd with h | h | h
  · exact h rfl
  · exact fullDisjoint_header_safe h2 (Or.inr h) hi hj hoff
  · exact fullDisjoint_header_safe h2 (Or.inl h) hi hj hoff

/-- The witness heap admits the source-level call. -/
theorem fullWitnessSourceCall (bs : Bytes) (cap : Nat)
    (h30 : bs.length < 2 ^ 30) (h2 : 2 ≤ cap) (hcap : cap < 2 ^ 64) :
    sourceAdmittedCall cap bs
      [.ptr 1 0, .int (bs.length : Int), .ptr 2 0, .int (cap : Int)]
      (fullWitnessMem bs cap) := by
  obtain ⟨db, tb, do', to', n, cap', hargs, h2', hcap64, htape, hrecpre, hinp, hdis⟩ :=
    fullWitnessPre bs cap h30 h2 hcap
  cases hargs
  exact ⟨1, 2, 0, 0, bs.length, rfl, rfl, h2', hcap64, htape, hrecpre, hinp,
    Or.inl (by decide), fullWitnessMem_bytes bs cap⟩

/-- **The observable-count entry contract.** Every source-admitted
`json_parse` call terminates at a unique fault-free return whose value is the
policy status code, keeps its writes inside the tape region, and leaves a heap
that the public decoder reads back to the entry observation using only the
returned count word. -/
theorem jsonParse_source_entry (cap : Nat) (bs : Bytes) (args : List Val) (m : Mem)
    (hcall : sourceAdmittedCall cap bs args m) :
    ∃ (db tb : Block) (do' to' : Offset) (n : Nat) (v : Val) (m' : Mem),
      args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
        n = bs.length ∧
        HaltsTo (initState jsonFullFunc args m) (.ret v m') ∧
        (∀ v' m'', HaltsTo (initState jsonFullFunc args m) (.ret v' m'') →
          v' = v ∧ m'' = m') ∧
        (∀ fl, ¬ HaltsTo (initState jsonFullFunc args m) (.fault fl)) ∧
        v = .int (Abi.statusCode (refStatus bs cap) : Int) ∧
        decodePublicResult m' tb to' = some (cEntryObservation bs cap) := by
  have hpre : jsonFullPre args m := sourceAdmittedCall_jsonFullPre hcall
  obtain ⟨v, m', hhalts, hpost⟩ := Examples.jsonFull_totalCorrect args m hpre
  obtain ⟨db, tb, do', to', n, cap', bs', hargs, hbslen, h30, hbytes, hv, htwo,
    hrec, hframe, hokimp⟩ := hpost
  obtain ⟨db0, tb0, do0, to0, n0, hargs0, hn0, -, hcap0, -, -, -, -, hbytes0⟩ := hcall
  have hcapEq : cap' = cap := by
    have h := congrArg (fun l => l.get? 3) (hargs.symm.trans hargs0)
    simp only [List.get?] at h
    injection h with hInt
    injection hInt with hInt'
    exact_mod_cast hInt'
  have hbsEq : bs' = bs := by
    rw [hargs] at hargs0
    cases hargs0
    exact (bytes_unique hn0.symm hbslen hbytes0 hbytes).symm
  subst cap'
  subst bs'
  have hff : ∀ fl, ¬ HaltsTo (initState jsonFullFunc args m) (.fault fl) :=
    Examples.jsonFull_faultFree args m hpre
  have hcons : ∀ v' m'', HaltsTo (initState jsonFullFunc args m) (.ret v' m'') →
      v' = v ∧ m'' = m' := by
    intro v' m'' h'
    cases HaltsTo_deterministic hhalts h'
    exact ⟨rfl, rfl⟩
  have hwords : publicWords m' tb to' bs cap := by
    refine ⟨?_, ?_⟩
    · simpa [publicWords, statusWord_publicHeader, statusWord_zeroPayload] using htwo.1
    · simpa [publicWords, publicCount] using htwo.2
  have hdec : decodePublicResult m' tb to' = some (cEntryObservation bs cap) := by
    by_cases hst : refStatus bs cap = .ok
    · have hcnt : publicCount bs cap = refLexCount bs cap := by
        unfold publicCount Examples.tapeCountWord
        rw [if_pos hst]
      have hrec' : tapeRecords m' tb (to' + 16)
          ((refLex bs).take (publicCount bs cap)) := by
        simpa [hcnt] using hrec
      exact decodePublicResult_public h30 hwords hrec'
    · have hcnt : publicCount bs cap = 0 := by
        unfold publicCount Examples.tapeCountWord
        rw [if_neg hst]
      have hrec' : tapeRecords m' tb (to' + 16)
          ((refLex bs).take (publicCount bs cap)) := by
        rw [hcnt]
        intro k tk hk
        simp [List.get?] at hk
      exact decodePublicResult_public h30 hwords hrec'
  exact ⟨db, tb, do', to', n, v, m', hargs, hbslen.symm, hhalts, hcons, hff, hv, hdec⟩

/-- The old record-window clause admits the header-aliasing shape that full
disjointness refuses. -/
theorem oldDisjoint_admits_overlap :
    (1 ≠ 1 ∨ 0 + 8 * 3 ≤ 8 ∨ 8 + 4 ≤ 0 + 16) ∧
      ¬ fullDisjointInputTape 1 1 8 0 4 3 := by
  refine ⟨by decide, ?_⟩
  simp [fullDisjointInputTape]

/-- The observable count of the `null` witness is one. -/
theorem publicCount_nullBytes : publicCount nullBytes 3 = 1 := by
  rw [publicCount_eq_tokens_length, cEntryObservation_null]
  rfl

/-- A heap whose second header word is zero: exactly the old `tape[1] = 0`
store, on an otherwise blank tape. -/
def oldStatusStoreMem : Mem where
  blocks := fun b =>
    if b = 2 then
      some { size := 24, data := fun _ => .byte 0, writable := fun _ => true }
    else none
  next := 3

/-- The old zero second word still decodes to an `ok` header with count zero. -/
theorem decodePublicHeader_oldStatusStore :
    decodePublicHeader oldStatusStoreMem 2 0 = some (okHeader, 0) := by
  decide

/-- A zero declared count decodes to an observation with no tokens. -/
theorem decodePublicResult_zeroCount {m : Mem} {tb : Block} {to' : Offset}
    {h : Abi.Header} (hdr : decodePublicHeader m tb to' = some (h, 0))
    (hok : h.status = .ok) :
    (decodePublicResult m tb to').map (fun o => o.tokens.length) = some 0 := by
  unfold decodePublicResult
  rw [hdr]
  simp [heapRecordWordsOpt, Abi.decodeTokens, Abi.Header.observation]

/-- **Status-store regression.** The old second-word store (`tape[1] = 0`)
loses the committed token on the accepting `null` input: the public decoder
returns zero tokens where the entry observation has one. The count store is
load-bearing. -/
theorem oldStatusStore_regression :
    (decodePublicResult oldStatusStoreMem 2 0).map (fun o => o.tokens.length) = some 0 ∧
      (cEntryObservation nullBytes 3).tokens.length = 1 := by
  refine ⟨decodePublicResult_zeroCount decodePublicHeader_oldStatusStore rfl, ?_⟩
  rw [cEntryObservation_null]
  rfl

/-- **Public decode non-vacuity.** On the `null` witness run the public decoder
returns the entry observation from the returned count word. -/
theorem decodePublicResult_null_run :
    ∃ m', HaltsTo (initState jsonFullFunc
        [.ptr 1 0, .int (4 : Int), .ptr 2 0, .int (3 : Int)]
        (fullWitnessMem nullBytes 3)) (.ret (.int 0) m') ∧
      decodePublicResult m' 2 0 = some (cEntryObservation nullBytes 3) := by
  obtain ⟨m', hhalts, h0, h8l, h16, hst⟩ := Examples.jsonFullWitness_null
  have hst' : refStatus nullBytes 3 = .ok := by simpa [nullBytes] using hst
  refine ⟨m', hhalts, ?_⟩
  have hwords : publicWords m' 2 0 nullBytes 3 := by
    refine ⟨?_, ?_⟩
    · simpa [publicHeader, hst', Abi.statusWord, Abi.statusCode] using h0
    · simpa [publicCount_nullBytes] using h8l
  have hrec0 : tapeRecords m' 2 (0 + 16) [⟨.null, 0, 4⟩] := by
    intro k tk hk
    cases k with
    | zero =>
        simp only [List.get?] at hk
        cases hk
        simpa using h16
    | succ k => simp [List.get?] at hk
  have hlex : refLex nullBytes = [⟨.null, 0, 4⟩] :=
    refLex_eq_of_tokenize
      (Walk.tokenize_canonical (by decide) Examples.w1_valid)
  have hrec : tapeRecords m' 2 (0 + 16) ((refLex nullBytes).take (publicCount nullBytes 3)) := by
    rw [hlex, publicCount_nullBytes]
    simpa using hrec0
  exact decodePublicResult_public (by decide) hwords hrec

/-! ## Public source entry statements

The entry contract at the reified shipped `json_parse`, its lex/machine summary
steps, the frame corollaries, and the boundary witnesses. -/

/-- The status code occupies the low nibble of the lexer's return word. -/
theorem statusCode_lt_sixteen (s : Status) : Abi.statusCode s < 16 := by
  cases s <;> decide

/-- Division by the status radix recovers the committed count. -/
theorem lexCode_div16 (st : Status) (count : Nat) : lexCode st count / 16 = count := by
  unfold lexCode
  rw [Nat.add_comm (count * 16) (Abi.statusCode st)]
  rw [Nat.mul_comm count 16]
  rw [Nat.add_mul_div_left _ _ (by decide : 0 < 16)]
  rw [Nat.div_eq_of_lt (statusCode_lt_sixteen st), Nat.zero_add]

/-- The reified `json_lex` body halts exactly where its kernel does. -/
theorem jsonLexKernel_exec_source {args : List Val} {m : Mem} {v : Val} {m' : Mem}
    (hexec : jsonLexKernel.kernel.exec args m = .ok v m') :
    HaltsTo (initState sourceJsonLex args m) (.ret v m') := by
  have hk := hexec
  dsimp only [jsonLexKernel] at hk
  obtain ⟨-, hhalt, -⟩ := ofContract_exec_halts (f := jsonLexFunc) (c := jsonLexContract)
    jsonLex_totalCorrect hk
  simpa [source_json_lex_eq] using hhalt

/-- The reified `json_machine` body halts exactly where its kernel does. -/
theorem jsonMachineKernel_exec_source {args : List Val} {m : Mem} {v : Val} {m' : Mem}
    (hexec : jsonMachineKernel.kernel.exec args m = .ok v m') :
    HaltsTo (initState sourceJsonMachine args m) (.ret v m') := by
  have hk := hexec
  dsimp only [jsonMachineKernel] at hk
  obtain ⟨-, hhalt, -⟩ := ofContract_exec_halts (f := jsonMachineFunc)
    (c := jsonMachineContract) jsonMachine_totalCorrect hk
  simpa [source_json_machine_eq] using hhalt

/-- The eight kernel/source executions a reachable parse can take: the two
`json_parse` summary sites and the six inner helpers, each stated at exactly its
proved execution statement. -/
theorem sourceReachableSteps :
    (∀ {args : List Val} {m : Mem} {v : Val} {m' : Mem}
        (hexec : jsonLexKernel.kernel.exec args m = .ok v m'),
      HaltsTo (initState sourceJsonLex args m) (.ret v m')) ∧
    (∀ {args : List Val} {m : Mem} {v : Val} {m' : Mem}
        (hexec : jsonMachineKernel.kernel.exec args m = .ok v m'),
      HaltsTo (initState sourceJsonMachine args m) (.ret v m')) ∧
    (∀ {bs : Json.Bytes} {b o i n : Nat} {m : Mem}
        (hi : i ≤ n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
        (hbytes : (Assertion.bytes b o bs).holds m),
      scanTokenKernel.kernel.exec [.ptr b o, .int (i : Int), .int (n : Int)] m =
          .ok (.int (scanTokenWord bs i : Int)) m ∧
        HaltsTo (initState Sealean.C.Lex.sourceScanToken
            [.ptr b o, .int (i : Int), .int (n : Int)] m)
          (.ret (.int (scanTokenWord bs i : Int)) m)) ∧
    (∀ {args : List Val} {m : Mem} {v : Val} {m' : Mem}
        (hexec : stringKernel.kernel.exec args m = .ok v m'),
      ∃ bs : List UInt8, scanPre bs args m ∧ scanPost bs args m v m' ∧
        HaltsTo (initState Sealean.C.String.sourceScanString args m) (.ret v m')) ∧
    (∀ {args : List Val} {m : Mem} {v : Val} {m' : Mem}
        (hexec : literalKernel.kernel.exec args m = .ok v m'),
      literalPre args m ∧ literalPost args m v m' ∧
        HaltsTo (initState Sealean.C.Literal.sourceLiteral args m) (.ret v m')) ∧
    (∀ {bs : Json.Bytes} {b o i n : Nat} {m : Mem}
        (hlen : bs.length = n) (hi : i < n) (hn30 : n < 2 ^ 30)
        (hbytes : (Assertion.bytes b o bs).holds m)
        (hhead : bs.get? i = some 0x2D ∨
          ∃ d : UInt8, bs.get? i = some d ∧ 48 ≤ d.toNat ∧ d.toNat ≤ 57),
      rfcNumberKernel.kernel.exec [.ptr b o, .int (i : Int), .int (n : Int)] m =
          .ok (.int (rfcEnd bs i : Int)) m ∧
        HaltsTo (initState Sealean.C.Lex.sourceRfcNumber
            [.ptr b o, .int (i : Int), .int (n : Int)] m)
          (.ret (.int (rfcEnd bs i : Int)) m)) ∧
    (∀ {b o n i : Nat} {m : Mem}
        (hin : i < n) (hn : n < 2 ^ 64)
        (hbuf : ∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c))
        (hdig : isDigitNat (byteOf m b o i)),
      numberKernel.kernel.exec [.ptr b o, .int (n : Int), .int (i : Int)] m =
          .ok (.int (scanStop (byteOf m b o) n i : Int)) m ∧
        HaltsTo (initState sourceScanNumber
            [.ptr b o, .int (n : Int), .int (i : Int)] m)
          (.ret (.int (scanStop (byteOf m b o) n i : Int)) m)) ∧
    (∀ (st tag : Nat) (m : Mem) (hst : st < 10) (htag : tag < 11),
      grammarStepVerified.kernel.exec [.int (st : Int), .int (tag : Int)] m =
          .ok (.int (grammarStepWord st tag)) m ∧
        HaltsTo (initState sourceGrammarStep
            [.int (st : Int), .int (tag : Int)] m)
          (.ret (.int (grammarStepWord st tag)) m)) :=
  ⟨jsonLexKernel_exec_source, jsonMachineKernel_exec_source,
    Sealean.C.Lex.scanTokenKernel_exec_source, Sealean.C.Lex.stringKernel_exec_source,
    Sealean.C.Lex.literalKernel_exec_source, Sealean.C.Lex.rfcNumberKernel_exec_source,
    Sealean.C.Lex.numberKernel_exec_source,
    Sealean.C.GrammarTable.grammarStep_kernel_exec⟩

/-- The reified `json_lex` body satisfies the model lexer contract. -/
theorem sourceJsonLex_totalCorrect : SatisfiesTotal sourceJsonLex jsonLexContract := by
  simpa [source_json_lex_eq] using jsonLex_totalCorrect

/-- The reified `json_machine` body satisfies the model machine contract. -/
theorem sourceJsonMachine_totalCorrect : SatisfiesTotal sourceJsonMachine jsonMachineContract := by
  simpa [source_json_machine_eq] using jsonMachine_totalCorrect

/-- The reified `json_parse` body satisfies the full entry contract. -/
theorem sourceJsonParse_totalCorrect : SatisfiesTotal sourceJsonParse jsonFullContract := by
  simpa [source_json_parse_eq] using jsonFull_totalCorrect

/-- The two summary steps the entry takes, and the source calls that replace
them. -/
def sourceSummarySteps (cap : Nat) (bs : Bytes) (args : List Val) (m : Mem) : Prop :=
  ∃ (db tb : Block) (do' to' : Offset) (n : Nat) (v : Val) (m1 : Mem),
    args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
      n = bs.length ∧
      jsonLexKernel.kernel.exec args m = .ok v m1 ∧
      v = .int (lexCode (refLexStatus bs cap) (refLexCount bs cap) : Int) ∧
      lexCode (refLexStatus bs cap) (refLexCount bs cap) / 16 = refLexCount bs cap ∧
      HaltsTo (initState sourceJsonLex args m) (.ret v m1) ∧
      (refLexStatus bs cap = .ok →
        jsonMachineKernel.kernel.exec
            [.ptr tb to', .int (refLexCount bs cap : Int)] m1 =
          .ok (.int (Abi.statusCode (machineStatus (refLex bs)) : Int)) m1 ∧
        HaltsTo (initState sourceJsonMachine
            [.ptr tb to', .int (refLexCount bs cap : Int)] m1)
          (.ret (.int (Abi.statusCode (machineStatus (refLex bs)) : Int)) m1))

/-- The admitted boundary takes both summary steps. -/
theorem sourceSummarySteps_holds (cap : Nat) (bs : Bytes) (args : List Val) (m : Mem)
    (hcall : sourceAdmittedCall cap bs args m) : sourceSummarySteps cap bs args m := by
  obtain ⟨db, tb, do', to', n, hargs, hn, h2, hcap64, htape, hrecpre, hinp, hdis,
    hbytes⟩ := hcall
  obtain ⟨h30, -, -⟩ := hinp
  have hdis' : db ≠ tb ∨ to' + 8 * cap ≤ do' ∨ do' + n ≤ to' + 16 := by
    rcases hdis with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Nat.le_trans h (Nat.le_add_right to' 16)))
  obtain ⟨v, m1, hexec, hpost, -⟩ :=
    jsonLexKernel_exec_full (db := db) (tb := tb) (do' := do') (to' := to')
      (n := n) (cap := cap) (bs := bs) (m := m)
      hn h30 hcap64 htape.1 hbytes hrecpre hdis' htape
  obtain ⟨dbL, tbL, doL, toL, nL, capL, bsL, hargsL, hnL, hbytesL, hvL, hrecL,
    -⟩ := hpost
  cases hargsL
  have hbsL : bsL = bs := (bytes_unique hn.symm hnL.symm hbytes hbytesL).symm
  rw [hbsL] at hvL hrecL
  have hvS : v = .int (lexCode (refLexStatus bs cap) (refLexCount bs cap) : Int) := hvL
  have hexecArgs : jsonLexKernel.kernel.exec args m = .ok v m1 := by
    rw [hargs]; exact hexec
  refine ⟨db, tb, do', to', n, v, m1, hargs, hn, hexecArgs, hvS, lexCode_div16 _ _,
    ?_, ?_⟩
  · exact sourceReachableSteps.1 hexecArgs
  · intro hst
    have hcnt : refLexCount bs cap = (refLex bs).length := refLexCount_eq_length hst
    have hcountLe : refLexCount bs cap ≤ cap - 2 := by
      unfold refLexCount
      calc Nat.min (refLex bs).length (fullRefMaxTokens cap)
          ≤ fullRefMaxTokens cap := Nat.min_le_right _ _
        _ = cap - 2 := by simp [fullRefMaxTokens, h2]
    have hc : refLexCount bs cap + 2 < 2 ^ 64 := by omega
    have hrecM : tapeRecords m1 tb (to' + 16) (refLex bs) := by
      have h := hrecL
      rw [hcnt, List.take_length] at h
      exact h
    obtain ⟨b, hexecM, hb⟩ :=
      jsonMachineKernel_exec (tb := tb) (to' := to') (count := refLexCount bs cap)
        (toks := refLex bs) (m := m1) hcnt hc htape.1 hrecM
    have hexecM' : jsonMachineKernel.kernel.exec
        [.ptr tb to', .int (refLexCount bs cap : Int)] m1 =
        .ok (.int (Abi.statusCode (machineStatus (refLex bs)) : Int)) m1 := by
      simpa [hb] using hexecM
    exact ⟨hexecM', sourceReachableSteps.2.1 hexecM'⟩

/-- The frame preserves the input bytes cell by cell. -/
theorem jsonFrame_input_preserved {m m' : Mem} {db tb : Block} {do' to' : Offset}
    {n cap len : Nat} (h : jsonFrame m m' tb to' len) (hlen : len ≤ 8 * cap)
    (hd : fullDisjointInputTape db tb do' to' n cap) :
    ∀ i, i < n → m'.cell? db (do' + i) = m.cell? db (do' + i) := by
  intro i hi
  obtain ⟨hblocks, hcells⟩ := h
  by_cases hdb : db = tb
  · subst hdb
    apply hcells
    intro hh
    obtain ⟨h1, h2⟩ := hh
    rcases hd with hdtb | hrest
    · exact hdtb rfl
    rcases hrest with h | h
    · have hlt : do' + i < do' :=
        Nat.lt_of_lt_of_le h2 (Nat.le_trans (Nat.add_le_add_left hlen to') h)
      exact (Nat.lt_irrefl do') (Nat.lt_of_le_of_lt (Nat.le_add_right do' i) hlt)
    · have hlt : do' + i < to' :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi do') h
      exact (Nat.not_le_of_gt hlt) h1
  · have hb := hblocks db hdb
    simp [Mem.cell?, hb]

/-- The frame leaves every other block's cells untouched. -/
theorem jsonFrame_other_cells {m m' : Mem} {tb : Block} {to' len : Nat}
    (h : jsonFrame m m' tb to' len) :
    ∀ (b : Block) (o : Offset), b ≠ tb → m'.cell? b o = m.cell? b o := by
  intro b o hb
  exact Frame.cell_other h b o hb

/-- The frame length fits inside the admitted tape region. -/
theorem frame_length_le_cap (bs : Bytes) {cap : Nat} (h2 : 2 ≤ cap) :
    16 + 8 * refLexCount bs cap ≤ 8 * cap := by
  have hle : refLexCount bs cap ≤ cap - 2 := by
    unfold refLexCount
    calc Nat.min (refLex bs).length (fullRefMaxTokens cap)
        ≤ fullRefMaxTokens cap := Nat.min_le_right _ _
      _ = cap - 2 := by simp [fullRefMaxTokens, h2]
  omega

/-- **The public source-entry contract.** Termination, terminal uniqueness, fault
freedom, the status word, the written-region frame with explicit input and
unrelated-cell preservation, the public decode, the replaced summary steps, and
the reference policy on success and on refusal. -/
theorem json_parse_c_total_correct (cap : Nat) (bs : Bytes) (args : List Val) (m : Mem)
    (hcall : sourceAdmittedCall cap bs args m) :
    sourceJsonParse.name = "json_parse" ∧
      ∃ (db tb : Block) (do' to' : Offset) (n : Nat) (v : Val) (m' : Mem),
        args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
          n = bs.length ∧
          HaltsTo (initState sourceJsonParse args m) (.ret v m') ∧
          (∀ v' m'', HaltsTo (initState sourceJsonParse args m) (.ret v' m'') →
            v' = v ∧ m'' = m') ∧
          (∀ fl, ¬ HaltsTo (initState sourceJsonParse args m) (.fault fl)) ∧
          v = .int (Abi.statusCode (refStatus bs cap) : Int) ∧
          jsonFrame m m' tb to' (16 + 8 * refLexCount bs cap) ∧
          (∀ i, i < bs.length → m'.cell? db (do' + i) = m.cell? db (do' + i)) ∧
          (∀ (b : Block) (o : Offset), b ≠ tb → m'.cell? b o = m.cell? b o) ∧
          decodePublicResult m' tb to' = some (cEntryObservation bs cap) ∧
          sourceSummarySteps cap bs args m ∧
          (refStatus bs cap = .ok →
            (cEntryObservation bs cap).status = .ok ∧
              (cEntryObservation bs cap).tokens = refLex bs ∧
              ∃ w : JValue, walkValidDocument bs w ∧
                withinLimits ⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩ bs w) ∧
          (refStatus bs cap ≠ .ok →
            (cEntryObservation bs cap).status = refStatus bs cap ∧
              (cEntryObservation bs cap).refusal = some ⟨0, 0, 0, 0⟩) := by
  have h2 : 2 ≤ cap := sourceAdmittedCall_cap_two hcall
  have hcallKeep := hcall
  obtain ⟨db, tb, do', to', n, hargs, hn, -, -, -, -, -, hdis, hbytes⟩ :=
    hcallKeep
  have hpre : jsonFullPre args m := sourceAdmittedCall_jsonFullPre hcall
  have hcall' : jsonParseCall cap bs args m :=
    ⟨hpre, db, tb, do', to', n, hargs, hn, hbytes⟩
  obtain ⟨hname, dbR, tbR, doR, toR, nR, v, m', hargsR, hnR, hhaltsF, hconsF, hffF,
    hv, -, hok, hne⟩ := jsonParse_entry_correct_cReference cap bs args m hcall'
  rw [hargs] at hargsR
  cases hargsR
  obtain ⟨v2, m2, hhalts2, hpost2⟩ := Examples.jsonFull_totalCorrect args m hpre
  obtain ⟨db2, tb2, do2, to2, n2, cap2, bs2, hargs2, hbslen, h30, hbytes2, hv2, htwo,
    hrec, hframe, -⟩ := hpost2
  rw [hargs] at hargs2
  cases hargs2
  have hbs2 : bs2 = bs := bytes_unique hbslen hn.symm hbytes2 hbytes
  subst bs2
  cases HaltsTo_deterministic hhalts2 hhaltsF
  have hname' : sourceJsonParse.name = "json_parse" := by
    simpa [source_json_parse_eq] using hname
  have hhalts : HaltsTo (initState sourceJsonParse args m) (.ret v m') := by
    simpa [source_json_parse_eq] using hhaltsF
  have hcons : ∀ v' m'', HaltsTo (initState sourceJsonParse args m) (.ret v' m'') →
      v' = v ∧ m'' = m' := by
    simpa [source_json_parse_eq] using hconsF
  have hff : ∀ fl, ¬ HaltsTo (initState sourceJsonParse args m) (.fault fl) := by
    simpa [source_json_parse_eq] using hffF
  have hwords : publicWords m' tb to' bs cap := by
    refine ⟨?_, ?_⟩
    · simpa [publicWords, statusWord_publicHeader, statusWord_zeroPayload] using htwo.1
    · simpa [publicWords, publicCount] using htwo.2
  have hdec : decodePublicResult m' tb to' = some (cEntryObservation bs cap) := by
    by_cases hst : refStatus bs cap = .ok
    · have hcnt : publicCount bs cap = refLexCount bs cap := by
        unfold publicCount Examples.tapeCountWord
        rw [if_pos hst]
      have hrecP : tapeRecords m' tb (to' + 16) ((refLex bs).take (publicCount bs cap)) := by
        simpa [hcnt] using hrec
      exact decodePublicResult_public h30 hwords hrecP
    · have hcnt : publicCount bs cap = 0 := by
        unfold publicCount Examples.tapeCountWord
        rw [if_neg hst]
      have hrecP : tapeRecords m' tb (to' + 16) ((refLex bs).take (publicCount bs cap)) := by
        rw [hcnt]
        intro k tk hk
        simp [List.get?] at hk
      exact decodePublicResult_public h30 hwords hrecP
  have hin : ∀ i, i < bs.length → m'.cell? db (do' + i) = m.cell? db (do' + i) := by
    intro i hi
    exact jsonFrame_input_preserved hframe (frame_length_le_cap bs h2) hdis i (by omega)
  have hother : ∀ (b : Block) (o : Offset), b ≠ tb → m'.cell? b o = m.cell? b o :=
    jsonFrame_other_cells hframe
  have hsteps : sourceSummarySteps cap bs args m :=
    sourceSummarySteps_holds cap bs args m hcall
  refine ⟨hname', db, tb, do', to', n, v, m', hargs, hn, hhalts, hcons, hff, hv, hframe,
    hin, hother, hdec, hsteps, hok, hne⟩

/-- At the admitted minimum capacity the `null` input is refused for capacity. -/
theorem refStatus_null_two : refStatus nullBytes 2 = .outOfCapacity := by
  decide

/-- A heap whose single block holds the input at `[4, 4 + n)` and the tape at
`[8, 24)`, so the input ends exactly at the tape start. -/
def boundaryWitnessMem (bytes : Bytes) : Mem where
  blocks := fun x =>
    if x = 1 then
      some { size := 24,
             data := fun j =>
               if h : 4 ≤ j ∧ j < 4 + bytes.length then
                 .byte (bytes[j - 4]'(by omega))
               else .byte 0,
             writable := fun _ => true }
    else none
  next := 2

/-- Malformed input `1 2` is admitted, terminates, and exposes the invalid status
with the zero payload and no records. -/
theorem json_parse_c_invalid :
    ∃ m', HaltsTo (initState sourceJsonParse
        [.ptr 1 0, .int (3 : Int), .ptr 2 0, .int (5 : Int)]
        (fullWitnessMem [0x31, 0x20, 0x32] 5)) (.ret (.int 1) m') ∧
      decodePublicResult m' 2 0 = some ⟨.invalid, some ⟨0, 0, 0, 0⟩, []⟩ := by
  obtain ⟨-, db, tb, do', to', n, v, m', hargs, -, hhalts, -, -, hv, -, -, -, hdec,
    -, -, -⟩ :=
    json_parse_c_total_correct 5 [0x31, 0x20, 0x32]
      [.ptr 1 0, .int (3 : Int), .ptr 2 0, .int (5 : Int)]
      (fullWitnessMem [0x31, 0x20, 0x32] 5)
      (fullWitnessSourceCall [0x31, 0x20, 0x32] 5 (by decide) (by decide) (by decide))
  cases hargs
  refine ⟨m', ?_, ?_⟩
  · simpa [hv, refStatus_spaced_two, Abi.statusCode] using hhalts
  · simpa [cEntryObservation, refStatus_spaced_two] using hdec

/-- The capacity refusal at a zero record budget: three records against a budget
of one. -/
theorem json_parse_c_capacity :
    ∃ m', HaltsTo (initState sourceJsonParse
        [.ptr 1 0, .int (3 : Int), .ptr 2 0, .int (3 : Int)]
        (fullWitnessMem [0x5B, 0x31, 0x5D] 3)) (.ret (.int 4) m') ∧
      decodePublicResult m' 2 0 = some ⟨.outOfCapacity, some ⟨0, 0, 0, 0⟩, []⟩ := by
  obtain ⟨-, db, tb, do', to', n, v, m', hargs, -, hhalts, -, -, hv, -, -, -, hdec,
    -, -, -⟩ :=
    json_parse_c_total_correct 3 [0x5B, 0x31, 0x5D]
      [.ptr 1 0, .int (3 : Int), .ptr 2 0, .int (3 : Int)]
      (fullWitnessMem [0x5B, 0x31, 0x5D] 3)
      (fullWitnessSourceCall [0x5B, 0x31, 0x5D] 3 (by decide) (by decide) (by decide))
  cases hargs
  refine ⟨m', ?_, ?_⟩
  · simpa [hv, refStatus_array_capacity, Abi.statusCode] using hhalts
  · simpa [cEntryObservation, refStatus_array_capacity] using hdec

/-- The nine-deep array is admitted and terminates with the depth-exceeded
status. -/
theorem json_parse_c_depth :
    ∃ m', HaltsTo (initState sourceJsonParse
        [.ptr 1 0, .int (19 : Int), .ptr 2 0, .int (21 : Int)]
        (fullWitnessMem [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B,
          0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 21))
        (.ret (.int 3) m') ∧
      decodePublicResult m' 2 0 = some ⟨.depthExceeded, some ⟨0, 0, 0, 0⟩, []⟩ := by
  obtain ⟨-, db, tb, do', to', n, v, m', hargs, -, hhalts, -, -, hv, -, -, -, hdec,
    -, -, -⟩ :=
    json_parse_c_total_correct 21
      [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B,
        0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D]
      [.ptr 1 0, .int (19 : Int), .ptr 2 0, .int (21 : Int)]
      (fullWitnessMem [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B,
        0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 21)
      (fullWitnessSourceCall [0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B, 0x5B,
        0x31, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D, 0x5D] 21
        (by decide) (by decide) (by decide))
  cases hargs
  refine ⟨m', ?_, ?_⟩
  · simpa [hv, refStatus_tooDeep, Abi.statusCode] using hhalts
  · simpa [cEntryObservation, refStatus_tooDeep] using hdec

/-- The same-block boundary case: the input ends exactly at the tape start, the
tape offset is nonzero, and the capacity is the admitted minimum. -/
theorem json_parse_c_boundary_offset :
    ∃ m', HaltsTo (initState sourceJsonParse
        [.ptr 1 4, .int (4 : Int), .ptr 1 8, .int (2 : Int)]
        (boundaryWitnessMem nullBytes)) (.ret (.int 4) m') ∧
      (Assertion.bytes 1 4 nullBytes).holds m' ∧
      decodePublicResult m' 1 8 = some ⟨.outOfCapacity, some ⟨0, 0, 0, 0⟩, []⟩ := by
  have hbytes : (Assertion.bytes 1 4 nullBytes).holds (boundaryWitnessMem nullBytes) := by
    intro i hi
    have hi4 : i < 4 := by simpa [nullBytes] using hi
    have hlt : 4 + i < 24 := by omega
    have hcond : 4 ≤ 4 + i ∧ 4 + i < 4 + (nullBytes : List UInt8).length := by
      refine ⟨by omega, ?_⟩
      rw [show (nullBytes : List UInt8).length = 4 from rfl]
      omega
    simp [Mem.cell?, boundaryWitnessMem, hlt, hcond]
  have htape : jsonTapePre (boundaryWitnessMem nullBytes) 1 8 2 := by
    refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
    · intro h3; omega
  have hrecpre : jsonTapeRecordsPre (boundaryWitnessMem nullBytes) 1 8 2 := by
    intro w hw2 hwcap; omega
  have hinp : jsonFullInputPre (boundaryWitnessMem nullBytes) 1 4 4 := by
    refine ⟨by decide, ?_, ?_⟩
    · decide
    · intro k hk
      exact ⟨_, Sealean.Proofs.mem_load_u8_byte (hbytes k hk)⟩
  have hcall : sourceAdmittedCall 2 nullBytes
      [.ptr 1 4, .int (4 : Int), .ptr 1 8, .int (2 : Int)]
      (boundaryWitnessMem nullBytes) :=
    ⟨1, 1, 4, 8, 4, rfl, rfl, by decide, by decide, htape, hrecpre, hinp,
      Or.inr (Or.inr (by decide)), hbytes⟩
  obtain ⟨-, db, tb, do', to', n, v, m', hargs, -, hhalts, -, -, hv, -, hin, -, hdec,
    -, -, -⟩ :=
    json_parse_c_total_correct 2 nullBytes
      [.ptr 1 4, .int (4 : Int), .ptr 1 8, .int (2 : Int)]
      (boundaryWitnessMem nullBytes) hcall
  cases hargs
  refine ⟨m', ?_, ?_, ?_⟩
  · simpa [hv, refStatus_null_two, Abi.statusCode] using hhalts
  · intro i hi
    exact (hin i hi).trans (hbytes i hi)
  · simpa [cEntryObservation, refStatus_null_two] using hdec

/-- On the accepting `null` input the public decoder returns the entry
observation. -/
theorem json_parse_c_null_decodes :
    ∃ m', HaltsTo (initState sourceJsonParse
        [.ptr 1 0, .int (4 : Int), .ptr 2 0, .int (3 : Int)]
        (fullWitnessMem nullBytes 3)) (.ret (.int 0) m') ∧
      decodePublicResult m' 2 0 = some (cEntryObservation nullBytes 3) := by
  obtain ⟨-, db, tb, do', to', n, v, m', hargs, -, hhalts, -, -, hv, -, -, -, hdec,
    -, -, -⟩ :=
    json_parse_c_total_correct 3 nullBytes
      [.ptr 1 0, .int (4 : Int), .ptr 2 0, .int (3 : Int)]
      (fullWitnessMem nullBytes 3)
      (fullWitnessSourceCall nullBytes 3 (by decide) (by decide) (by decide))
  cases hargs
  refine ⟨m', ?_, ?_⟩
  · simpa [hv, nullBytes, refStatus_null_four, Abi.statusCode] using hhalts
  · simpa using hdec

#print axioms heapRecordWords
#print axioms decodeHeapWords
#print axioms jsonParseCall
#print axioms headerWellFormed_refusal
#print axioms heapRecordWords_recordBytes
#print axioms jsonFullFunc_name
#print axioms fullWitnessMem_bytes
#print axioms decodeHeapWords_eq
#print axioms jsonParse_entry
#print axioms jsonParse_entry_correct
#print axioms fullWitnessCall
#print axioms jsonParse_entry_correct_cReference
#print axioms jsonParse_entry_policy_run
#print axioms jsonParse_entry_invalid
#print axioms jsonParse_entry_capacity
#print axioms jsonParse_entry_depth
#print axioms jsonParse_entry_longNumber

end Sealean.Json
