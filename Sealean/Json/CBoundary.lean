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
      htoksw hwords2 hrecFull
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
    have hdec := decodeHeapWords_eq
      (h := (⟨refStatus bs cap, some ⟨0, 0, 0, 0⟩⟩ : Abi.Header)) hwf htoksw htwo hrec0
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
      1, 2, 0, 0, 4, rfl, by decide, fullWitnessMem_bytes nullBytes 3⟩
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
    decide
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
#print axioms fullWitnessCall
#print axioms jsonParse_entry_correct_cReference
#print axioms jsonParse_entry_policy_run
#print axioms jsonParse_entry_invalid
#print axioms jsonParse_entry_capacity
#print axioms jsonParse_entry_depth
#print axioms jsonParse_entry_longNumber

end Sealean.Json
