import Sealean.Json.Correct
import Sealean.Examples.ParserFull

set_option maxRecDepth 1000000

namespace Sealean.Json

open Sealean Sealean.Contracts Sealean.Examples

/-- The observation the shipped entry exposes on `bs` at capacity `cap`: its
status word, the public error field it writes (all zero: the entry stores only
the status octet and clears the offset word), and the records it commits on
success. -/
def cEntryObservation (bs : Bytes) (cap : Nat) : Observation :=
  { status := refStatus bs cap
    refusal := if refStatus bs cap = .ok then none else some ⟨0, 0, 0, 0⟩
    tokens := if refStatus bs cap = .ok then refLex bs else [] }

/-- The producer the entry implements at capacity `cap`. -/
def cEntryProducer (cap : Nat) : Producer where
  run := fun bs => cEntryObservation bs cap

/-- The reference facts the shipped entry cannot prove about Lean-LLVM: on
every input the reference's acceptance, tape tokens, accepted document,
refusal status and public error payload coincide with the entry's own
outcome. All five are hypotheses; nothing here constructs Lean-LLVM's parser
or `decodeNativeOut`. -/
structure CReferencePremise (cap : Nat) (r : Reference) : Prop where
  /-- Reference acceptance is entry acceptance. -/
  acceptStatus : ∀ (bs : Bytes) (t : r.Tape), r.parse bs = .ok t →
    refStatus bs cap = .ok
  /-- The reference tape's ordered token spans are the entry's committed
  records. -/
  acceptTokens : ∀ (bs : Bytes) (t : r.Tape), r.parse bs = .ok t →
    r.tokensOf t = refLex bs
  /-- The reference's accepted document is walk-valid and within the entry's
  limits. -/
  acceptDocument : ∀ (bs : Bytes) (t : r.Tape), r.parse bs = .ok t →
    ∃ w : JValue, walkValidDocument bs w ∧
      withinLimits ⟨8, 8, fullRefMaxTokens cap⟩ bs w
  /-- A refusal's status is the entry's status word. -/
  refuseStatus : ∀ (bs : Bytes) (e : r.Error), r.parse bs = .error e →
    refStatus bs cap = r.statusOf e
  /-- A refusal's public error fields are the entry's header payload. -/
  refuseRefusal : ∀ (bs : Bytes) (e : r.Error), r.parse bs = .error e →
    (some ⟨0, 0, 0, 0⟩ : Option Refusal) = some (r.errorOf e)

/-- The entry's success witness: `.ok` implies a walk-valid, within-limits
document (and therefore that the reference tokenizer observes `bs`). -/
theorem refStatus_ok_witness {bs : Bytes} {cap : Nat}
    (h : refStatus bs cap = .ok) :
    ∃ v : JValue, walkValidDocument bs v ∧
      withinLimits ⟨8, 8, fullRefMaxTokens cap⟩ bs v := by
  have h8 : ¬ 8 < bs.length := by
    intro hlt
    unfold refStatus at h
    rw [ite_eq_left hlt] at h
    exact absurd h (by decide)
  have h8' : bs.length ≤ 8 := by omega
  have hcap : ¬ fullRefMaxTokens cap < (refLex bs).length := by
    intro hc
    unfold refStatus at h
    rw [ite_eq_right h8, ite_eq_left hc] at h
    exact absurd h (by decide)
  cases htk : Walk.tokenize bs with
  | none =>
      unfold refStatus at h
      rw [ite_eq_right h8, ite_eq_right hcap, ite_eq_left htk] at h
      exact absurd h (by decide)
  | some toks =>
      have hlexEq : refLex bs = toks := refLex_eq_of_tokenize htk
      have hsp : ToksSpell (⟨bs, refLex bs⟩ : Doc) := by
        rw [hlexEq]
        exact Walk.tokenize_sound (by omega) htk
      have hobs : (observe ⟨8, 8, fullRefMaxTokens cap⟩ (⟨bs, refLex bs⟩ : Doc)).status = .ok := by
        rw [← (refStatus_refObservation bs cap h8' (by rw [htk]; simp)).1]
        exact h
      obtain ⟨v, hjv, hlim⟩ :=
        (observe_ok_iff ⟨8, 8, fullRefMaxTokens cap⟩ (⟨bs, refLex bs⟩ : Doc) hsp).1 hobs
      have hspT : ToksSpell ⟨bs, toks⟩ := by rw [← hlexEq]; exact hsp
      have hjvT : JV bs toks [] v := by rw [← hlexEq]; exact hjv
      refine ⟨v, ?_, hlim⟩
      exact ⟨toks, htk, hspT, hjvT⟩

/-- Every valid document within the entry's limits is accepted. -/
theorem refStatus_ok_of_valid {bs : Bytes} {cap : Nat} {v : JValue}
    (hv : walkValidDocument bs v)
    (hlim : withinLimits ⟨8, 8, fullRefMaxTokens cap⟩ bs v) :
    refStatus bs cap = .ok := by
  obtain ⟨toks, htk, hsp, hjv⟩ := hv
  have h8 : bs.length ≤ 8 := hlim.1
  have hlex : Walk.tokenize bs ≠ none := by rw [htk]; simp
  have hlexEq : refLex bs = toks := refLex_eq_of_tokenize htk
  have hspR : ToksSpell (⟨bs, refLex bs⟩ : Doc) := by
    rw [hlexEq]
    exact hsp
  have hjvR : JV bs (refLex bs) [] v := by
    rw [hlexEq]
    exact hjv
  have hobs : (observe ⟨8, 8, fullRefMaxTokens cap⟩ (⟨bs, refLex bs⟩ : Doc)).status = .ok :=
    (observe_ok_iff ⟨8, 8, fullRefMaxTokens cap⟩ (⟨bs, refLex bs⟩ : Doc) hspR).2
      ⟨v, hjvR, hlim⟩
  rw [(refStatus_refObservation bs cap h8 hlex).1]
  exact hobs

/-- An `invalid` status proves no walk-valid document. -/
theorem refStatus_invalid_no_document {bs : Bytes} {cap : Nat}
    (h : refStatus bs cap = .invalid) :
    ¬ ∃ v : JValue, walkValidDocument bs v := by
  rintro ⟨v, toks, htk, hvd⟩
  have h8 : ¬ 8 < bs.length := by
    intro hlt
    unfold refStatus at h
    rw [ite_eq_left hlt] at h
    exact absurd h (by decide)
  have h8' : bs.length ≤ 8 := by omega
  cases htk' : Walk.tokenize bs with
  | none =>
      rw [htk'] at htk
      cases htk
  | some toks' =>
      have hlexEq : refLex bs = toks' := refLex_eq_of_tokenize htk'
      have hinvObs : (observe ⟨8, 8, fullRefMaxTokens cap⟩ (⟨bs, refLex bs⟩ : Doc)).status = .invalid := by
        rw [← (refStatus_refObservation bs cap h8' (by rw [htk']; simp)).1]
        exact h
      have hspR : ToksSpell (⟨bs, refLex bs⟩ : Doc) := by
        rw [hlexEq]
        exact Walk.tokenize_sound (by omega) htk'
      have hwtoks : toks' = toks := by
        rw [htk'] at htk
        exact Option.some.inj htk
      have hvdR : ValidDocument (⟨bs, refLex bs⟩ : Doc) v := by
        refine ⟨hspR, ?_⟩
        show JV bs (refLex bs) [] v
        rw [hlexEq, hwtoks]
        exact hvd.2
      exact (observe_invalid_no_value ⟨8, 8, fullRefMaxTokens cap⟩ (⟨bs, refLex bs⟩ : Doc))
        hinvObs ⟨v, hvdR⟩

/-- The canonical parse for the entry's own policy. `cReference` is constructed: this
module does not build Lean-LLVM's parser. -/
noncomputable def cReferenceParse (cap : Nat) :
    Bytes → Except { s : Status // s ≠ .ok } WalkTape :=
  fun bs =>
    if h : refStatus bs cap = .ok then
      .ok ⟨(Classical.choose (refStatus_ok_witness h), ⟨bs, refLex bs⟩),
        (Classical.choose_spec (refStatus_ok_witness h)).1⟩
    else .error ⟨refStatus bs cap, h⟩

theorem cReferenceParse_sound (cap : Nat) :
    ∀ (bs : Bytes) (t : WalkTape), cReferenceParse cap bs = .ok t →
      ∃ v : JValue, walkValidDocument bs v ∧ walkDecodeTape t = some v := by
  intro bs t hp
  by_cases h : refStatus bs cap = .ok
  · unfold cReferenceParse at hp
    rw [dite_eq_left h] at hp
    cases hp
    exact ⟨_, (Classical.choose_spec (refStatus_ok_witness h)).1, rfl⟩
  · unfold cReferenceParse at hp
    rw [dite_eq_right h] at hp
    cases hp

theorem cReferenceParse_complete (cap : Nat) :
    ∀ (bs : Bytes) (v : JValue), walkValidDocument bs v →
      withinLimits ⟨8, 8, fullRefMaxTokens cap⟩ bs v →
      ∃ t : WalkTape, cReferenceParse cap bs = .ok t := by
  intro bs v hv hw
  have h : refStatus bs cap = .ok := refStatus_ok_of_valid hv hw
  refine ⟨⟨(Classical.choose (refStatus_ok_witness h), ⟨bs, refLex bs⟩),
      (Classical.choose_spec (refStatus_ok_witness h)).1⟩, ?_⟩
  unfold cReferenceParse
  rw [dite_eq_left h]

theorem cReferenceParse_invalid (cap : Nat) :
    ∀ (bs : Bytes) (e : { s : Status // s ≠ .ok }),
      cReferenceParse cap bs = .error e → e.1 = .invalid →
      ¬ ∃ v : JValue, walkValidDocument bs v := by
  intro bs e hp hinv
  by_cases h : refStatus bs cap = .ok
  · unfold cReferenceParse at hp
    rw [dite_eq_left h] at hp
    cases hp
  · unfold cReferenceParse at hp
    rw [dite_eq_right h] at hp
    cases hp
    exact refStatus_invalid_no_document hinv

theorem cReferenceParse_error_not_ok :
    ∀ e : { s : Status // s ≠ .ok }, e.1 ≠ .ok := by
  intro e
  exact e.2

noncomputable def cReference (cap : Nat) : Reference where
  Value := JValue
  ValidDocument := walkValidDocument
  Tape := WalkTape
  decodeTape := walkDecodeTape
  tokensOf := walkTokensOf
  MaxInput := 8
  MaxDepth := 8
  MaxTokens := fullRefMaxTokens cap
  withinLimits := withinLimits ⟨8, 8, fullRefMaxTokens cap⟩
  Error := { s : Status // s ≠ .ok }
  statusOf := fun e => e.1
  errorOf := fun _ => ⟨0, 0, 0, 0⟩
  parse := cReferenceParse cap
  sound := cReferenceParse_sound cap
  complete := cReferenceParse_complete cap
  invalid := cReferenceParse_invalid cap
  error_not_ok := cReferenceParse_error_not_ok

/-- A refusal names the `.error` branch of the canonical reference. -/
theorem cReference_parse_refuses {cap : Nat} {bs : Bytes}
    (h : refStatus bs cap ≠ .ok) :
    (cReference cap).parse bs = .error ⟨refStatus bs cap, h⟩ := by
  change cReferenceParse cap bs = .error ⟨refStatus bs cap, h⟩
  unfold cReferenceParse
  by_cases hok : refStatus bs cap = .ok
  · rw [dite_eq_left hok]
    exact absurd hok h
  · rw [dite_eq_right hok]

/-- The canonical reference realizes the five-field premise. -/
theorem cReference_premise (cap : Nat) :
    CReferencePremise cap (cReference cap) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro bs t hp
    change cReferenceParse cap bs = .ok t at hp
    by_cases h : refStatus bs cap = .ok
    · exact h
    · unfold cReferenceParse at hp
      rw [dite_eq_right h] at hp
      cases hp
  · intro bs t hp
    change cReferenceParse cap bs = .ok t at hp
    by_cases h : refStatus bs cap = .ok
    · unfold cReferenceParse at hp
      rw [dite_eq_left h] at hp
      cases hp
      rfl
    · unfold cReferenceParse at hp
      rw [dite_eq_right h] at hp
      cases hp
  · intro bs t hp
    change cReferenceParse cap bs = .ok t at hp
    by_cases h : refStatus bs cap = .ok
    · exact refStatus_ok_witness h
    · unfold cReferenceParse at hp
      rw [dite_eq_right h] at hp
      cases hp
  · intro bs e hp
    change cReferenceParse cap bs = .error e at hp
    by_cases h : refStatus bs cap = .ok
    · unfold cReferenceParse at hp
      rw [dite_eq_left h] at hp
      cases hp
    · unfold cReferenceParse at hp
      rw [dite_eq_right h] at hp
      cases hp
      rfl
  · intro bs e hp
    change cReferenceParse cap bs = .error e at hp
    by_cases h : refStatus bs cap = .ok
    · unfold cReferenceParse at hp
      rw [dite_eq_left h] at hp
      cases hp
    · unfold cReferenceParse at hp
      rw [dite_eq_right h] at hp
      cases hp
      rfl

/-- The premise gives agreement at the call boundary. -/
theorem cEntry_agrees (cap : Nat) (r : Reference)
    (P : CReferencePremise cap r) :
    Agrees r (cEntryProducer cap) := by
  intro bs o ho
  subst ho
  cases hp : r.parse bs with
  | ok t =>
      have hst := P.acceptStatus bs t hp
      have htok := P.acceptTokens bs t hp
      exact ⟨hst, by simpa [cEntryProducer, cEntryObservation, hst] using htok.symm⟩
  | error e =>
      have hst := P.refuseStatus bs e hp
      have hrf := P.refuseRefusal bs e hp
      have hne : refStatus bs cap ≠ .ok := by
        intro hok
        rw [hok] at hst
        exact r.error_not_ok e hst.symm
      exact ⟨hst, by simpa [cEntryProducer, cEntryObservation, hne] using hrf⟩

/-- The premise gives the JSON-spec contract at the call boundary. -/
theorem cEntry_specCorrect (cap : Nat) (r : Reference)
    (P : CReferencePremise cap r) :
    SpecCorrect r (cEntryProducer cap) := by
  exact specCorrect_of_agrees r (cEntryProducer cap) (cEntry_agrees cap r P)

/-- The unconditional canonical form: no hypothesis beyond `cap`. -/
theorem cReference_specCorrect (cap : Nat) :
    SpecCorrect (cReference cap) (cEntryProducer cap) := by
  exact cEntry_specCorrect cap (cReference cap) (cReference_premise cap)

/-- The premise instance at capacity 3. -/
example : CReferencePremise 3 (cReference 3) := cReference_premise 3

/-- Agreement at capacity 3. -/
example : Agrees (cReference 3) (cEntryProducer 3) :=
  cEntry_agrees 3 (cReference 3) (cReference_premise 3)

/-- The specification contract at capacity 3, from the premise. -/
example : SpecCorrect (cReference 3) (cEntryProducer 3) :=
  cEntry_specCorrect 3 (cReference 3) (cReference_premise 3)

/-- The specification contract at capacity 3, unconditionally. -/
example : SpecCorrect (cReference 3) (cEntryProducer 3) :=
  cReference_specCorrect 3

/-- The entry's observation on the accepted null input. -/
theorem cEntryObservation_null :
    cEntryObservation nullBytes 3 =
      { status := .ok, refusal := none, tokens := [⟨.null, 0, 4⟩] } := by
  have htok : Walk.tokenize nullBytes = some [⟨.null, 0, 4⟩] :=
    Walk.tokenize_canonical (by decide) Examples.w1_valid
  have hlex : refLex nullBytes = [⟨.null, 0, 4⟩] := refLex_eq_of_tokenize htok
  have hst : refStatus nullBytes 3 = .ok := refStatus_null_four
  simp [cEntryObservation, hst, hlex]

#print axioms cEntryObservation
#print axioms cEntryProducer
#print axioms CReferencePremise
#print axioms refStatus_ok_witness
#print axioms refStatus_ok_of_valid
#print axioms refStatus_invalid_no_document
#print axioms cReferenceParse
#print axioms cReferenceParse_sound
#print axioms cReferenceParse_complete
#print axioms cReferenceParse_invalid
#print axioms cReferenceParse_error_not_ok
#print axioms cReference
#print axioms cReference_parse_refuses
#print axioms cReference_premise
#print axioms cEntry_agrees
#print axioms cEntry_specCorrect
#print axioms cReference_specCorrect
#print axioms cEntryObservation_null

end Sealean.Json
