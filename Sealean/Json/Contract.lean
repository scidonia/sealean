/-
The JSON producer's specification, independent of any one implementation.

The reference side is an interface with the shape of Lean-LLVM's proved JSON
entry: a value relation, a tape decoder, a parser, and the parser's soundness,
completeness and refusal theorems. The producer side is its observable run: a
status, a refusal payload, and the ordered token records. `Agrees` is the whole
implementation obligation; `Correct` is the JSON-spec contract. The theorem
`correct_of_agrees` composes the two, so every remaining obligation is on the
implementation side and none is hidden inside the contract.

`docs/json-spec.md` records the instantiation with LeanLLVM's actual
`Value`, `ValidDocument`, `Tape`, `decodeTape` and `parseBytes` theorems, and the
C ABI's `NativeCRefines` premise.
-/

namespace Sealean.Json

/-- The byte carrier the whole specification is stated over. -/
abbrev Bytes := List UInt8

/-- The producer's status word, in `ParseError`'s order plus the octet's
staging outcome. -/
inductive Status where
  | ok
  | invalid
  | inputTooLong
  | depthExceeded
  | outOfCapacity
deriving Repr, DecidableEq, Inhabited

/-- A refusal payload: the reference's reason, found byte, literal selector and
byte offset. The producer writes these into its header; an implementation that
returns the reference's error returns this payload with it. -/
structure Refusal where
  reason : Nat
  found : Nat
  lit : Nat
  offset : Nat
deriving Repr, DecidableEq, Inhabited

/-- The tape's token kinds, in `Token.tag` order. -/
inductive Kind where
  | openBracket | closeBracket | openBrace | closeBrace | comma | colon
  | null | boolTrue | boolFalse | number | string
deriving Repr, DecidableEq, Inhabited

/-- A tape token: its kind and its source span. -/
structure Token where
  kind : Kind
  start : Nat
  stop : Nat
deriving Repr, DecidableEq, Inhabited

/-- What a producer call exposes: the status, the refusal payload when the
status is not `ok`, and the ordered token records. -/
structure Observation where
  status : Status
  refusal : Option Refusal
  tokens : List Token
deriving Repr

/-- The reference JSON entry. Every field is a LeanLLVM definition or theorem
under the instantiation in `docs/json-spec.md`. -/
structure Reference where
  /-- The logical JSON value. -/
  Value : Type
  /-- The accepted-document relation. -/
  ValidDocument : Bytes → Value → Prop
  /-- The source-backed tape. -/
  Tape : Type
  /-- Decode a tape back to the value it denotes. -/
  decodeTape : Tape → Option Value
  /-- The tape's ordered tokens. -/
  tokensOf : Tape → List Token
  /-- The configured input, depth and token limits. -/
  MaxInput : Nat
  MaxDepth : Nat
  MaxTokens : Nat
  /-- The input is within the configured limits. -/
  withinLimits : Bytes → Value → Prop
  /-- The public error type. -/
  Error : Type
  /-- The status an error carries. -/
  statusOf : Error → Status
  /-- The refusal payload an error carries. -/
  errorOf : Error → Refusal
  /-- The reference parser. -/
  parse : Bytes → Except Error Tape
  /-- A successful parse yields a value the relation assigns and a tape that
  decodes to it. -/
  sound : ∀ bs t, parse bs = .ok t →
    ∃ v, ValidDocument bs v ∧ decodeTape t = some v
  /-- Every valid document within the configured limits parses. -/
  complete : ∀ bs v, ValidDocument bs v → withinLimits bs v → ∃ t, parse bs = .ok t
  /-- A syntax refusal proves no value. -/
  invalid : ∀ bs e, parse bs = .error e → statusOf e = .invalid →
    ¬ ∃ v, ValidDocument bs v
  /-- No error carries the success status. -/
  error_not_ok : ∀ e, statusOf e ≠ .ok

/-- A producer implementation: one observable run per input. -/
structure Producer where
  run : Bytes → Observation

/-- The implementation obligation: on every input the producer's observation is
the reference's outcome, with the same tokens on success and the same refusal
payload on refusal. -/
def Agrees (r : Reference) (p : Producer) : Prop :=
  ∀ bs o, p.run bs = o →
    match r.parse bs with
    | .ok t => o.status = .ok ∧ o.tokens = r.tokensOf t
    | .error e => o.status = r.statusOf e ∧ o.refusal = some (r.errorOf e)

/-- The JSON-spec contract: a success is the reference's value and tokens, and a
syntax refusal proves that no value is assigned to the input. -/
def Correct (r : Reference) (p : Producer) : Prop :=
  ∀ bs,
    (∀ o, p.run bs = o → o.status = .ok →
      ∃ t v, r.parse bs = .ok t ∧ r.decodeTape t = some v ∧
        r.ValidDocument bs v ∧ o.tokens = r.tokensOf t) ∧
    (∀ o, p.run bs = o → o.status = .invalid →
      ¬ ∃ v, r.ValidDocument bs v) ∧
    (∀ o, p.run bs = o →
      (o.status = .inputTooLong ∨ o.status = .depthExceeded ∨
        o.status = .outOfCapacity) →
      ∃ e, r.parse bs = .error e ∧ r.statusOf e = o.status ∧
        o.refusal = some (r.errorOf e))

/-- The completeness direction: every document the reference accepts within its
limits is a success of the producer. -/
def Complete (r : Reference) (p : Producer) : Prop :=
  ∀ bs v, r.ValidDocument bs v → r.withinLimits bs v → (p.run bs).status = .ok

/-- The full specification: soundness and refusal semantics (`Correct`) plus
acceptance of every valid document within the limits (`Complete`). -/
def SpecCorrect (r : Reference) (p : Producer) : Prop :=
  Correct r p ∧ Complete r p

/-- **Agreement plus the reference's proved theorems gives the JSON contract.**
The producer is not required to know the grammar: it must return the reference's
tape or refusal, and the reference's soundness, completeness and refusal theorem
supply the relation to the specification. -/
theorem correct_of_agrees (r : Reference) (p : Producer)
    (h : Agrees r p) : Correct r p := by
  intro bs
  refine ⟨?_, ?_, ?_⟩
  · intro o ho hok
    have ha := h bs o ho
    cases hp : r.parse bs with
    | ok t =>
        have hpair : o.status = .ok ∧ o.tokens = r.tokensOf t := by
          simpa [hp] using ha
        rcases r.sound bs t hp with ⟨v, hvalid, hdec⟩
        exact ⟨t, v, rfl, hdec, hvalid, hpair.2⟩
    | error e =>
        have hpair : o.status = r.statusOf e ∧
            o.refusal = some (r.errorOf e) := by
          simpa [hp] using ha
        exact False.elim
          (absurd (hok.symm.trans hpair.1).symm (r.error_not_ok e))
  · intro o ho hinv
    have ha := h bs o ho
    cases hp : r.parse bs with
    | ok t =>
        have hpair : o.status = .ok ∧ o.tokens = r.tokensOf t := by
          simpa [hp] using ha
        exfalso
        exact absurd (hpair.1.symm.trans hinv) (by decide)
    | error e =>
        have hpair : o.status = r.statusOf e ∧
            o.refusal = some (r.errorOf e) := by
          simpa [hp] using ha
        have heinv : r.statusOf e = .invalid := by
          rw [← hpair.1]
          exact hinv
        exact r.invalid bs e hp heinv
  · intro o ho hlim
    have ha := h bs o ho
    cases hp : r.parse bs with
    | ok t =>
        have hpair : o.status = .ok ∧ o.tokens = r.tokensOf t := by
          simpa [hp] using ha
        rcases hlim with h | h | h <;> rw [hpair.1] at h <;> cases h
    | error e =>
        have hpair : o.status = r.statusOf e ∧
            o.refusal = some (r.errorOf e) := by
          simpa [hp] using ha
        exact ⟨e, rfl, hpair.1.symm, hpair.2⟩

/-- Agreement gives completeness too: the reference's completeness supplies the
tape, and agreement makes the producer's status the reference's. -/
theorem complete_of_agrees (r : Reference) (p : Producer)
    (h : Agrees r p) : Complete r p := by
  intro bs v hv hw
  rcases r.complete bs v hv hw with ⟨t, ht⟩
  have ha := h bs (p.run bs) rfl
  have hpair : (p.run bs).status = .ok ∧
      (p.run bs).tokens = r.tokensOf t := by
    simpa [ht] using ha
  exact hpair.1

/-- The full JSON-spec contract from agreement alone. -/
theorem specCorrect_of_agrees (r : Reference) (p : Producer)
    (h : Agrees r p) : SpecCorrect r p :=
  ⟨correct_of_agrees r p h, complete_of_agrees r p h⟩

/-! ## A witness that the interface is inhabited -/

/-- The document `null`. -/
def nullBytes : Bytes := [0x6E, 0x75, 0x6C, 0x6C]

/-- A one-document reference: `null` is the only accepted input, and it has an
empty tape. This witnesses that `Reference`, `Producer` and `Correct` are
inhabited; the real instance is LeanLLVM's JSON entry. -/
def toyReference : Reference where
  Value := Unit
  ValidDocument := fun bs _ => bs = nullBytes
  MaxInput := 4
  MaxDepth := 8
  MaxTokens := 8
  withinLimits := fun _ _ => True
  Tape := Unit
  decodeTape := fun _ => some ()
  tokensOf := fun _ => []
  Error := Unit
  statusOf := fun _ => .invalid
  errorOf := fun _ => ⟨0, 0, 0, 0⟩
  parse := fun bs => if bs = nullBytes then .ok () else .error ()
  sound := by
    intro bs t ht
    refine ⟨(), ?_, rfl⟩
    by_cases hb : bs = nullBytes
    · exact hb
    · simp [hb] at ht
  complete := by
    intro bs v hv hw
    refine ⟨(), ?_⟩
    simp [hv]
  invalid := by
    intro bs e he hst
    by_cases hb : bs = nullBytes
    · simp [hb] at he
    · rintro ⟨v, hv⟩
      exact hb hv
  error_not_ok := by
    intro e
    decide

/-- The producer that answers `null` with success and everything else with the
reference's invalid status. -/
def toyProducer : Producer where
  run := fun bs =>
    if bs = nullBytes then
      { status := .ok, refusal := none, tokens := [] }
    else
      { status := .invalid, refusal := some ⟨0, 0, 0, 0⟩, tokens := [] }

theorem toyReference_inhabited : Agrees toyReference toyProducer := by
  intro bs o ho
  by_cases hb : bs = nullBytes
  · rw [hb] at ho ⊢
    simp [toyProducer] at ho
    subst ho
    simp [toyReference]
  · simp [toyProducer, toyReference, hb] at ho ⊢
    subst ho
    simp [toyReference, hb]

theorem toyReference_correct : SpecCorrect toyReference toyProducer :=
  specCorrect_of_agrees toyReference toyProducer toyReference_inhabited

end Sealean.Json
