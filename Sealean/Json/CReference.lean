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
      withinLimits ⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩ bs w
  /-- A refusal's status is the entry's status word. -/
  refuseStatus : ∀ (bs : Bytes) (e : r.Error), r.parse bs = .error e →
    refStatus bs cap = r.statusOf e
  /-- A refusal's public error fields are the entry's header payload. -/
  refuseRefusal : ∀ (bs : Bytes) (e : r.Error), r.parse bs = .error e →
    (some ⟨0, 0, 0, 0⟩ : Option Refusal) = some (r.errorOf e)

/-- The observation at the 30-bit input bound and at the document's own length
agree: neither input-limit branch is taken. -/
theorem observe_limits_agree {bs : Bytes} {cap : Nat} (h30 : bs.length < 2 ^ 30) :
    observe ⟨bs.length, 8, fullRefMaxTokens cap⟩ (⟨bs, refLex bs⟩ : Doc) =
      observe ⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩ (⟨bs, refLex bs⟩ : Doc) := by
  unfold observe docRun
  rw [if_neg (Nat.lt_irrefl _), if_neg (by omega : ¬ 2 ^ 30 - 1 < bs.length)]

theorem refStatus_ok_witness {bs : Bytes} {cap : Nat}
    (h : refStatus bs cap = .ok) :
    ∃ v : JValue, walkValidDocument bs v ∧
      withinLimits ⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩ bs v := by
  have h30le : ¬ 2 ^ 30 ≤ bs.length := by
    intro hbig
    unfold refStatus at h
    rw [ite_eq_left hbig] at h
    exact absurd h (by decide)
  have h30 : bs.length < 2 ^ 30 := by omega
  have hcap : ¬ fullRefMaxTokens cap < (refLex bs).length := by
    intro hc
    unfold refStatus at h
    rw [ite_eq_right h30le, ite_eq_left hc] at h
    exact absurd h (by decide)
  have hlex : Walk.tokenize bs ≠ none := by
    intro ht
    unfold refStatus at h
    rw [ite_eq_right h30le, ite_eq_right hcap, ite_eq_left ht] at h
    exact absurd h (by decide)
  have hms : machineStatus (refLex bs) = .ok := by
    unfold refStatus at h
    rw [ite_eq_right h30le, ite_eq_right hcap, ite_eq_right hlex] at h
    exact h
  have hstruct : StructValid (tapeKinds (refLex bs)) := by
    have hdrive := (machineStatus_ok_iff (refLex bs)).1 hms
    exact (driveInf_accept_iff (tapeKinds (refLex bs))).1
      (drive_to_inf 9 [.docValue] (tapeKinds (refLex bs)) hdrive)
  cases htk : Walk.tokenize bs with
  | none => exact absurd htk hlex
  | some toks =>
      have hlexEq : refLex bs = toks := refLex_eq_of_tokenize htk
      have hsp : ToksSpell (⟨bs, refLex bs⟩ : Doc) := by
        rw [hlexEq]
        exact Walk.tokenize_sound (by omega) htk
      have hobs : (observe ⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩
          (⟨bs, refLex bs⟩ : Doc)).status = .ok := by
        rw [← observe_limits_agree h30,
          ← (refStatus_refObservation_general bs cap h30 hlex hstruct).1]
        exact h
      obtain ⟨v, hjv, hlim⟩ :=
        (observe_ok_iff ⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩
          (⟨bs, refLex bs⟩ : Doc) hsp).1 hobs
      refine ⟨v, ?_, hlim⟩
      exact ⟨toks, htk, by rw [← hlexEq]; exact hsp, by rw [← hlexEq]; exact hjv⟩

/-- Every valid document within the entry's limits is accepted. -/
theorem refStatus_ok_of_valid {bs : Bytes} {cap : Nat} {v : JValue}
    (hv : walkValidDocument bs v)
    (hlim : withinLimits ⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩ bs v) :
    refStatus bs cap = .ok := by
  obtain ⟨toks, htk, hsp, hjv⟩ := hv
  have h30 : bs.length < 2 ^ 30 := by
    have hle : bs.length ≤ 2 ^ 30 - 1 := hlim.1
    omega
  have hlex : Walk.tokenize bs ≠ none := by rw [htk]; simp
  have hlexEq : refLex bs = toks := refLex_eq_of_tokenize htk
  have hspR : ToksSpell (⟨bs, refLex bs⟩ : Doc) := by
    rw [hlexEq]
    exact hsp
  have hjvR : JV bs (refLex bs) [] v := by
    rw [hlexEq]
    exact hjv
  have hstruct : StructValid (tapeKinds (refLex bs)) := by
    have := (JV_to_V_bodies (bs := bs)).1 (refLex bs) [] v hjvR
    simpa [StructValid, tapeKinds] using this
  have hobs : (observe ⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩
      (⟨bs, refLex bs⟩ : Doc)).status = .ok :=
    (observe_ok_iff ⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩
      (⟨bs, refLex bs⟩ : Doc) hspR).2 ⟨v, hjvR, hlim⟩
  rw [(refStatus_refObservation_general bs cap h30 hlex hstruct).1,
    observe_limits_agree h30]
  exact hobs

/-- An `invalid` status proves no walk-valid document. -/
theorem refStatus_invalid_no_document {bs : Bytes} {cap : Nat}
    (h : refStatus bs cap = .invalid) :
    ¬ ∃ v : JValue, walkValidDocument bs v := by
  have h30le : ¬ 2 ^ 30 ≤ bs.length := by
    intro hbig
    unfold refStatus at h
    rw [ite_eq_left hbig] at h
    exact absurd h (by decide)
  have h30 : bs.length < 2 ^ 30 := by omega
  have hcap : ¬ fullRefMaxTokens cap < (refLex bs).length := by
    intro hc
    unfold refStatus at h
    rw [ite_eq_right h30le, ite_eq_left hc] at h
    exact absurd h (by decide)
  cases htk : Walk.tokenize bs with
  | none =>
      rintro ⟨v, toks, htk', -, -⟩
      rw [htk] at htk'
      cases htk'
  | some toks =>
      have hlex : Walk.tokenize bs ≠ none := by rw [htk]; simp
      have hms : machineStatus (refLex bs) = .invalid := by
        unfold refStatus at h
        rw [ite_eq_right h30le, ite_eq_right hcap, ite_eq_right hlex] at h
        exact h
      obtain ⟨hdrive_ne, hnoWit⟩ := (machineStatus_invalid_iff (refLex bs)).1 hms
      have h1 : ¬ (⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩ : Limits).maxInput <
          (⟨bs, refLex bs⟩ : Doc).bytes.length := by
        show ¬ 2 ^ 30 - 1 < bs.length
        omega
      have h2 : ¬ (⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩ : Limits).maxTokens <
          (⟨bs, refLex bs⟩ : Doc).toks.length := by
        show ¬ fullRefMaxTokens cap < (refLex bs).length
        exact hcap
      obtain ⟨k, stk, hcons⟩ : ∃ k stk, consume 9 [.docValue] (refLex bs) 0 = (k, stk) :=
        ⟨_, _, rfl⟩
      have hobs : (observe ⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩
          (⟨bs, refLex bs⟩ : Doc)).status = .invalid := by
        by_cases hk : k = (refLex bs).length
        · have hc : consume 9 [.docValue] (refLex bs) 0 = (0 + (refLex bs).length, stk) := by
            rw [hcons, hk]; simp
          have hdrive := drive_eq_of_consume 9 [.docValue] stk (refLex bs) 0 hc
          have hstk : ¬ stk = [.docDone] := by
            intro hs
            exact hdrive_ne (by rw [hdrive, hs])
          have h3 : (docRun ⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩
              (⟨bs, refLex bs⟩ : Doc)).1 = (refLex bs).length := by
            simp only [docRun, Doc.toks]
            rw [hcons, hk]
          have h4 : ¬ (docRun ⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩
              (⟨bs, refLex bs⟩ : Doc)).2 = [.docDone] := by
            intro hh
            simp only [docRun] at hh
            rw [hcons] at hh
            exact hstk hh
          rw [observe_eq_invalid_done (l := ⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩)
            (d := ⟨bs, refLex bs⟩) h1 h2 h3 h4]
        · have hklt : k < (refLex bs).length := by
            have := consume_fst_le 9 [.docValue] (refLex bs) 0
            rw [hcons] at this
            omega
          obtain ⟨tk, hget, hnone⟩ := consume_stop_step_none 9 [.docValue] (refLex bs) 0 (by
            rw [hcons]; simp only; omega)
          rw [hcons] at hget hnone
          simp only [Nat.sub_zero] at hget
          have hcons0 : consume 9 [.docValue] (refLex bs) 0 = (0 + k, stk) := by
            rw [hcons]; simp
          have hprefix : consume 9 [.docValue] ((refLex bs).take k) 0 = (0 + k, stk) :=
            consume_prefix 9 [.docValue] (refLex bs) 0 k stk hcons0 (by omega)
          have hdrive : drive 9 [.docValue] (tapeKinds ((refLex bs).take k)) = some stk :=
            drive_eq_of_consume 9 [.docValue] stk ((refLex bs).take k) 0 (by
              rw [hprefix]
              simp [tapeKinds, List.length_take]
              omega)
          have h5 : ¬ driveInf [.docValue] (tapeKinds (refLex bs)) = some [.docDone] := by
            intro hinf
            have hinfSome :=
              stepStkInf_some_of_driveInf (refLex bs) k stk tk hget hdrive hnone hinf
            exact hnoWit ⟨k, stk, tk, hklt, hget, hdrive, hnone, hinfSome⟩
          have h3 : ¬ (docRun ⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩
              (⟨bs, refLex bs⟩ : Doc)).1 = (refLex bs).length := by
            intro hh
            simp only [docRun, Doc.toks] at hh
            rw [hcons] at hh
            simp at hh
            omega
          rw [observe_eq_invalid_short (l := ⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩)
            (d := ⟨bs, refLex bs⟩) h1 h2 h3 h5]
      rintro ⟨v, toks', htk', hsp, hjv⟩
      have hlexEq : refLex bs = toks' := refLex_eq_of_tokenize htk'
      exact (observe_invalid_no_value ⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩
        (⟨bs, refLex bs⟩ : Doc)) hobs
        ⟨v, by rw [hlexEq]; exact hsp, by rw [hlexEq]; exact hjv⟩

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
      withinLimits ⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩ bs v →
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
  MaxInput := 2 ^ 30 - 1
  MaxDepth := 8
  MaxTokens := fullRefMaxTokens cap
  withinLimits := withinLimits ⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩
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
