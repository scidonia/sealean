import Sealean.Json.CReference

set_option maxRecDepth 1000000

namespace Sealean.Json

open Sealean Sealean.Contracts Sealean.Examples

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

/-- The shipped entry's call boundary: the caller's actual arguments and
initial heap, with the input bytes the reference is stated over. -/
def jsonParseCall (cap : Nat) (bs : Bytes) (args : List Val) (m : Mem) : Prop :=
  jsonFullPre args m ∧
    ∃ (db tb : Block) (do' to' : Offset) (n : Nat),
      args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
        n = bs.length ∧
        (n ≤ 8 → (Assertion.bytes db do' bs).holds m)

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

/-- The entry's name is the shipped `json_parse`. -/
theorem jsonFullFunc_name : jsonFullFunc.name = "json_parse" := by
  rfl

/-- The witness heap's block 1 holds the input bytes. -/
theorem fullWitnessMem_bytes (bytes : Bytes) (cap : Nat) :
    (Assertion.bytes 1 0 bytes).holds (fullWitnessMem bytes cap) := by
  intro i hi
  simp [fullWitnessMem, Mem.cell?, hi]

/-- Decoding the final heap's words returns the header and record observation. -/
theorem decodeHeapWords_eq {m : Mem} {tb : Block} {to' : Offset}
    {h : Abi.Header} {toks : List Token}
    (hwf : Abi.HeaderWellFormed h) (htoks : Abi.TokensWellFormed toks)
    (hwords : twoWords m tb to' h)
    (hrec : tapeRecords m tb (to' + 16) toks) :
    decodeHeapWords m tb to' toks.length = some (h.observation toks) := by
  obtain ⟨hsw, how⟩ := hwords
  unfold decodeHeapWords
  rw [hsw, how]
  simp only [Int.toNat_natCast]
  rw [Abi.decodeHeader_statusWord h hwf]
  rw [heapRecordWords_recordBytes htoks hrec]
  rw [Abi.decodeTokens_recordWords_recordBytes toks htoks]
  rfl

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
        jsonFrame m m' tb to'
          (if 8 < bs.length then 16
            else 16 + 8 * (refLex bs).length) ∧
        decodeHeapWords m' tb to' ((cEntryObservation bs cap).tokens.length) =
          some (cEntryObservation bs cap) := by
  obtain ⟨hpre, db, tb, do', to', n, hargs, hn, hread⟩ := hcall
  obtain ⟨v, m', hhalts, hpost⟩ := Examples.jsonFull_totalCorrect args m hpre
  obtain ⟨db', tb', do'', to'', n', cap', hargs', hdisj⟩ := hpost
  rw [hargs] at hargs'
  cases hargs'
  have hcons : ∀ v' m'',
      HaltsTo (initState jsonFullFunc args m) (.ret v' m'') → v' = v ∧ m'' = m' := by
    intro v' m'' h'
    cases HaltsTo_deterministic hhalts h'
    exact ⟨rfl, rfl⟩
  have hff : ∀ fl, ¬ HaltsTo (initState jsonFullFunc args m) (.fault fl) :=
    Examples.jsonFull_faultFree args m hpre
  rcases hdisj with ⟨h8n, hv, hwords, hframe⟩ |
    ⟨hn8, bs', hbs'len, hbytes, hv, hokimp, hbad, hframe⟩
  · have hlt : 8 < bs.length := by omega
    have hst : refStatus bs cap = .inputTooLong := by
      unfold refStatus
      rw [ite_eq_left hlt]
    have hne : refStatus bs cap ≠ .ok := by rw [hst]; decide
    have hcount : (cEntryObservation bs cap).tokens.length = 0 := by
      simp [cEntryObservation, hne]
    have hwf : Abi.HeaderWellFormed tooLongHeader :=
      headerWellFormed_refusal (s := .inputTooLong) (by decide)
    have htoksw : Abi.TokensWellFormed ([] : List Token) := by
      intro t ht
      simp at ht
    have hrec0 : tapeRecords m' tb (to' + 16) ([] : List Token) := by
      intro k tk hk
      simp [List.get?] at hk
    have hdec : decodeHeapWords m' tb to' 0 =
        some (tooLongHeader.observation []) := by
      simpa using decodeHeapWords_eq (h := tooLongHeader) (toks := ([] : List Token))
        hwf htoksw hwords hrec0
    refine ⟨db, tb, do', to', n, v, m', hargs, hn, hhalts, hcons, hff, ?_, ?_, ?_⟩
    · rw [hv, hst]
      rfl
    · rw [ite_eq_left hlt]
      exact hframe
    · rw [hcount, hdec]
      congr 1
      simp [cEntryObservation, hst, Abi.Header.observation, Examples.tooLongHeader]
  · have hbsEq : bs' = bs :=
      (bytes_unique hn.symm hbs'len (hread hn8) hbytes).symm
    rw [hbsEq] at hokimp hbad hframe hv
    have hle8 : bs.length ≤ 8 := by omega
    refine ⟨db, tb, do', to', n, v, m', hargs, hn, hhalts, hcons, hff, ?_, ?_, ?_⟩
    · exact hv
    · rw [ite_eq_right (by omega)]
      exact hframe
    · by_cases hst : refStatus bs cap = .ok
      · obtain ⟨hwords, hrec, -⟩ := hokimp hst
        have htoksw : Abi.TokensWellFormed (refLex bs) :=
          Examples.refLex_tokensWellFormed hle8
        have hcount : (cEntryObservation bs cap).tokens.length = (refLex bs).length := by
          simp [cEntryObservation, hst]
        have hdec : decodeHeapWords m' tb to' (refLex bs).length =
            some (okHeader.observation (refLex bs)) :=
          decodeHeapWords_eq (h := okHeader) Examples.okHeader_wellFormed htoksw hwords hrec
        rw [hcount, hdec]
        congr 1
        simp [cEntryObservation, hst, Abi.Header.observation, Examples.okHeader]
      · have hne : refStatus bs cap ≠ .ok := hst
        have hcount : (cEntryObservation bs cap).tokens.length = 0 := by
          simp [cEntryObservation, hne]
        have hwords := hbad hne
        have hwf : Abi.HeaderWellFormed
            (⟨refStatus bs cap, some ⟨0, 0, 0, 0⟩⟩ : Abi.Header) :=
          headerWellFormed_refusal hne
        have htoksw : Abi.TokensWellFormed ([] : List Token) := by
          intro t ht
          simp at ht
        have hrec0 : tapeRecords m' tb (to' + 16) ([] : List Token) := by
          intro k tk hk
          simp [List.get?] at hk
        have hdec : decodeHeapWords m' tb to' 0 =
            some ((⟨refStatus bs cap, some ⟨0, 0, 0, 0⟩⟩ : Abi.Header).observation []) := by
          simpa using decodeHeapWords_eq
            (h := (⟨refStatus bs cap, some ⟨0, 0, 0, 0⟩⟩ : Abi.Header))
            hwf htoksw hwords hrec0
        rw [hcount, hdec]
        congr 1
        simp [cEntryObservation, hne, Abi.Header.observation]

/-- **The C call boundary and the reference agreement.** The final theorem
names the shipped entry and starts from its actual arguments and initial heap;
the five-field premise supplies every Lean-LLVM / `decodeNativeOut` equality.
On success the decoded observation's status is `ok` and its token spans are
the reference tape's; on refusal its status and public error fields are the
reference error's; and the accepted document is walk-valid within the entry's
limits. -/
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
                 withinLimits ⟨8, 8, fullRefMaxTokens cap⟩ bs w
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

/-- The null witness heap decodes, at one record, to the `ok` null observation. -/
example :
    ∃ m', HaltsTo (initState jsonFullFunc
        [.ptr 1 0, .int (4 : Int), .ptr 2 0, .int (3 : Int)]
        (fullWitnessMem [0x6E, 0x75, 0x6C, 0x6C] 3)) (.ret (.int 0) m') ∧
      decodeHeapWords m' 2 0 1 =
        some (Abi.Header.observation okHeader [⟨.null, 0, 4⟩]) := by
  obtain ⟨m', hhalts, h0, h8l, h16, -⟩ := Examples.jsonFullWitness_null
  refine ⟨m', hhalts, ?_⟩
  have hwords : twoWords m' 2 0 okHeader := by
    refine ⟨?_, ?_⟩
    · simpa [Examples.okHeader, Abi.statusWord, Abi.statusCode] using h0
    · simpa [Examples.okHeader, Abi.offsetWord] using h8l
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
  exact decodeHeapWords_eq (h := okHeader) Examples.okHeader_wellFormed htoksw hwords hrec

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
      1, 2, 0, 0, 4, rfl, by decide, ?_⟩
    intro _
    exact fullWitnessMem_bytes nullBytes 3
  refine ⟨hcall, ?_⟩
  obtain ⟨m', hhalts, h0, h8l, h16, -⟩ := Examples.jsonFullWitness_null
  refine ⟨m', hhalts, ?_⟩
  rw [cEntryObservation_null]
  have hwords : twoWords m' 2 0 okHeader := by
    refine ⟨?_, ?_⟩
    · simpa [Examples.okHeader, Abi.statusWord, Abi.statusCode] using h0
    · simpa [Examples.okHeader, Abi.offsetWord] using h8l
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
  have hdec := decodeHeapWords_eq (h := okHeader) Examples.okHeader_wellFormed
    htoksw hwords hrec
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
    rw [ite_eq_right (by decide)]
  have hne : refStatus [0x5D] 3 ≠ .ok := by rw [hst]; decide
  refine ⟨⟨refStatus [0x5D] 3, hne⟩, cReference_parse_refuses hne, hst, ?_, ?_⟩
  · exact hst
  · simp [cEntryObservation, hne]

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

end Sealean.Json
