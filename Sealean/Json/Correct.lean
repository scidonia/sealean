import Sealean.Json.Contract
import Sealean.Json.Abi
import Sealean.Json.Walk

set_option maxRecDepth 1000000

namespace Sealean.Json

/-- The model producer: the walk's total observation at the limits. -/
def cProducer (l : Examples.Limits) : Producer where
  run := fun bs => Walk.walkObservation l bs

/-- The model equalities an agreement proof needs from a reference. The fields
are unproved for an arbitrary reference; `walkReference_premise` proves them at
the canonical `walkReference` instance. -/
structure ReferencePremise (l : Examples.Limits) (r : Reference) : Prop where
  /-- Acceptance implies the 30-bit span the walk's record fields and its
  simulation theorem require. -/
  acceptedBounded : ∀ (bs : Bytes) (t : r.Tape), r.parse bs = .ok t → bs.length < 2 ^ 30
  /-- Acceptance implies the walk's canonical tape spells a valid document
  within the limits, so the walk accepts too. -/
  acceptedDocument : ∀ (bs : Bytes) (t : r.Tape), r.parse bs = .ok t →
    ∃ w : Examples.JValue,
      Examples.ValidDocument ⟨bs, Walk.walkTokens bs⟩ w ∧ Examples.withinLimits l bs w
  /-- The reference tape's token stream is the walk's canonical stream. -/
  tokensAgree : ∀ (bs : Bytes) (t : r.Tape), r.parse bs = .ok t → r.tokensOf t = Walk.walkTokens bs
  /-- A refusal's status is the walk's status. -/
  statusAgree : ∀ (bs : Bytes) (e : r.Error), r.parse bs = .error e →
    (Walk.walkObservation l bs).status = r.statusOf e
  /-- A refusal's payload is the walk's payload. -/
  refusalAgree : ∀ (bs : Bytes) (e : r.Error), r.parse bs = .error e →
    (Walk.walkObservation l bs).refusal = some (r.errorOf e)

/-- A reference together with the bridge equalities. `ref` is supplied: this
structure does not construct Lean-LLVM's parser. -/
structure LeanLLVM (l : Examples.Limits) where
  ref : Reference
  premise : ReferencePremise l ref

/-- The reference carried by a bundle. -/
def leanllvmReference {l : Examples.Limits} (L : LeanLLVM l) : Reference := L.ref

/-- The walk-validity relation the canonical reference accepts by. -/
def walkValidDocument (bs : Bytes) (v : Examples.JValue) : Prop :=
  ∃ toks : List Token, Walk.tokenize bs = some toks ∧ Examples.ValidDocument ⟨bs, toks⟩ v

/-- A canonical reference tape: the value it denotes and the staged document it
was read from. -/
def WalkTape : Type :=
  { p : Examples.JValue × Examples.Doc // walkValidDocument p.2.bytes p.1 }

/-- The value a canonical tape denotes. -/
def walkDecodeTape (t : WalkTape) : Option Examples.JValue := some t.1.1

/-- The record stream a canonical tape exposes. -/
def walkTokensOf (t : WalkTape) : List Token := t.1.2.toks

/-- A refusal: an observation that is not a success. -/
def WalkError : Type := { o : Observation // o.status ≠ .ok }

/-- A refusal's status. -/
def walkStatusOf (e : WalkError) : Status := e.1.status

/-- A refusal's payload. The default is unreachable for an observation that
`Examples.observe` produces (`observe_refusal_some`); an arbitrary `WalkError` may take it. -/
def walkErrorOf (e : WalkError) : Refusal := e.1.refusal.getD ⟨1, 0, 0, 0⟩

theorem observe_refusal_some (l : Examples.Limits) (d : Examples.Doc)
    (h : (Examples.observe l d).status ≠ .ok) :
    ∃ r : Refusal, (Examples.observe l d).refusal = some r := by
  cases hr : (Examples.observe l d).refusal with
  | some r => exact ⟨r, rfl⟩
  | none =>
      exfalso
      apply h
      by_cases h1 : l.maxInput < d.bytes.length
      · rw [Examples.observe_eq_inputTooLong h1] at hr
        simp at hr
      · by_cases h2 : l.maxTokens < d.toks.length
        · rw [Examples.observe_eq_outOfCapacity h1 h2] at hr
          simp at hr
        · by_cases h3 : (Examples.docRun l d).1 = d.toks.length
          · by_cases h4 : (Examples.docRun l d).2 = [.docDone]
            · rw [Examples.observe_eq_ok h1 h2 h3 h4]
            · rw [Examples.observe_eq_invalid_done h1 h2 h3 h4] at hr
              simp at hr
          · by_cases h5 : Examples.driveInf [.docValue] (Examples.tapeKinds d.toks) = some [.docDone]
            · rw [Examples.observe_eq_depthExceeded h1 h2 h3 h5] at hr
              simp at hr
            · rw [Examples.observe_eq_invalid_short h1 h2 h3 h5] at hr
              simp at hr

theorem walkParse_ok_witness (l : Examples.Limits) (hmax : l.maxInput < 2 ^ 30)
    (bs : Bytes) (h : (Walk.walkObservation l bs).status = .ok) :
    ∃ v : Examples.JValue, walkValidDocument bs v := by
  have hb : bs.length ≤ l.maxInput :=
    (Examples.observe_ok_sound l (Walk.walkDoc bs) h).2.2.2.1
  have h30 : bs.length < 2 ^ 30 := by omega
  obtain ⟨toks, v, htok, hvd, -, -⟩ := (Walk.walk_simulation l bs h30).1 h
  exact ⟨v, toks, htok, hvd⟩

/-- The canonical parser: the walk's status, packaged as a reference tape or a
refusal. -/
noncomputable def walkParse (l : Examples.Limits) (hmax : l.maxInput < 2 ^ 30)
    (bs : Bytes) : Except WalkError WalkTape :=
  if h : (Walk.walkObservation l bs).status = .ok then
    .ok ⟨(Classical.choose (walkParse_ok_witness l hmax bs h), Walk.walkDoc bs),
      Classical.choose_spec (walkParse_ok_witness l hmax bs h)⟩
  else
    .error ⟨Walk.walkObservation l bs, h⟩

theorem walkParse_sound (l : Examples.Limits) (hmax : l.maxInput < 2 ^ 30) :
    ∀ (bs : Bytes) (t : WalkTape), walkParse l hmax bs = .ok t →
      ∃ v : Examples.JValue, walkValidDocument bs v ∧ walkDecodeTape t = some v := by
  intro bs t hp
  by_cases hok : (Walk.walkObservation l bs).status = .ok
  · unfold walkParse at hp
    rw [dite_eq_left hok] at hp
    cases hp
    exact ⟨_, Classical.choose_spec (walkParse_ok_witness l hmax bs hok), rfl⟩
  · unfold walkParse at hp
    rw [dite_eq_right hok] at hp
    cases hp

theorem walkParse_complete (l : Examples.Limits) (hmax : l.maxInput < 2 ^ 30) :
    ∀ (bs : Bytes) (v : Examples.JValue), walkValidDocument bs v →
      Examples.withinLimits l bs v → ∃ t : WalkTape, walkParse l hmax bs = .ok t := by
  intro bs v hvd hlim
  obtain ⟨toks, htok, hvd'⟩ := hvd
  have h30 : bs.length < 2 ^ 30 := by
    have hlen : bs.length ≤ l.maxInput := hlim.1
    omega
  have hok : (Walk.walkObservation l bs).status = .ok :=
    (Walk.walk_simulation l bs h30).2.2.2.2.2 toks v hvd' hlim
  exact ⟨⟨(Classical.choose (walkParse_ok_witness l hmax bs hok), Walk.walkDoc bs),
      Classical.choose_spec (walkParse_ok_witness l hmax bs hok)⟩, by
    unfold walkParse
    rw [dite_eq_left hok]⟩

theorem walkParse_invalid (l : Examples.Limits) (hmax : l.maxInput < 2 ^ 30) :
    ∀ (bs : Bytes) (e : WalkError), walkParse l hmax bs = .error e →
      walkStatusOf e = .invalid → ¬ ∃ v : Examples.JValue, walkValidDocument bs v := by
  intro bs e hp hst
  by_cases hok : (Walk.walkObservation l bs).status = .ok
  · unfold walkParse at hp
    rw [dite_eq_left hok] at hp
    cases hp
  · unfold walkParse at hp
    rw [dite_eq_right hok] at hp
    cases hp
    have hstatus : (Walk.walkObservation l bs).status = .invalid := by
      simpa [walkStatusOf] using hst
    have hnot : ¬ l.maxInput < bs.length := by
      intro hlt
      have hlong : (Walk.walkObservation l bs).status = .inputTooLong := by
        show (Examples.observe l (Walk.walkDoc bs)).status = .inputTooLong
        rw [Examples.observe_eq_inputTooLong hlt]
      rw [hstatus] at hlong
      simp at hlong
    have h30 : bs.length < 2 ^ 30 := by omega
    have hno := (Walk.walk_simulation l bs h30).2.1 hstatus
    rintro ⟨v, toks, htok, hvd⟩
    exact hno ⟨toks, v, hvd⟩

/-- The canonical reference: the walk as a `Reference`. This is a construction
of this module, not Lean-LLVM's parser. -/
noncomputable def walkReference (l : Examples.Limits) (hmax : l.maxInput < 2 ^ 30) :
    Reference where
  Value := Examples.JValue
  ValidDocument := walkValidDocument
  Tape := WalkTape
  decodeTape := walkDecodeTape
  tokensOf := walkTokensOf
  MaxInput := l.maxInput
  MaxDepth := l.maxDepth
  MaxTokens := l.maxTokens
  withinLimits := Examples.withinLimits l
  Error := WalkError
  statusOf := walkStatusOf
  errorOf := walkErrorOf
  parse := walkParse l hmax
  sound := walkParse_sound l hmax
  complete := walkParse_complete l hmax
  invalid := walkParse_invalid l hmax
  error_not_ok := fun e => e.2

theorem walkReference_premise (l : Examples.Limits) (hmax : l.maxInput < 2 ^ 30) :
    ReferencePremise l (walkReference l hmax) where
  acceptedBounded := by
    intro bs t hp
    by_cases hok : (Walk.walkObservation l bs).status = .ok
    · have hb : bs.length ≤ l.maxInput :=
        (Examples.observe_ok_sound l (Walk.walkDoc bs) hok).2.2.2.1
      omega
    · change walkParse l hmax bs = .ok t at hp
      unfold walkParse at hp
      rw [dite_eq_right hok] at hp
      cases hp
  acceptedDocument := by
    intro bs t hp
    by_cases hok : (Walk.walkObservation l bs).status = .ok
    · have hb : bs.length ≤ l.maxInput :=
        (Examples.observe_ok_sound l (Walk.walkDoc bs) hok).2.2.2.1
      have h30 : bs.length < 2 ^ 30 := by omega
      obtain ⟨toks, v, htok, hvd, hlim, -⟩ := (Walk.walk_simulation l bs h30).1 hok
      have hwt : Walk.walkTokens bs = toks := Walk.walkTokens_some htok
      refine ⟨v, ?_, hlim⟩
      show Examples.ValidDocument ⟨bs, Walk.walkTokens bs⟩ v
      rw [hwt]
      exact hvd
    · change walkParse l hmax bs = .ok t at hp
      unfold walkParse at hp
      rw [dite_eq_right hok] at hp
      cases hp
  tokensAgree := by
    intro bs t hp
    by_cases hok : (Walk.walkObservation l bs).status = .ok
    · change walkParse l hmax bs = .ok t at hp
      unfold walkParse at hp
      rw [dite_eq_left hok] at hp
      cases hp
      rfl
    · change walkParse l hmax bs = .ok t at hp
      unfold walkParse at hp
      rw [dite_eq_right hok] at hp
      cases hp
  statusAgree := by
    intro bs e hp
    by_cases hok : (Walk.walkObservation l bs).status = .ok
    · change walkParse l hmax bs = .error e at hp
      unfold walkParse at hp
      rw [dite_eq_left hok] at hp
      cases hp
    · change walkParse l hmax bs = .error e at hp
      unfold walkParse at hp
      rw [dite_eq_right hok] at hp
      cases hp
      rfl
  refusalAgree := by
    intro bs e hp
    by_cases hok : (Walk.walkObservation l bs).status = .ok
    · change walkParse l hmax bs = .error e at hp
      unfold walkParse at hp
      rw [dite_eq_left hok] at hp
      cases hp
    · change walkParse l hmax bs = .error e at hp
      unfold walkParse at hp
      rw [dite_eq_right hok] at hp
      cases hp
      obtain ⟨r, hr⟩ := observe_refusal_some l (Walk.walkDoc bs) hok
      have hr' : (Walk.walkObservation l bs).refusal = some r := hr
      change (Walk.walkObservation l bs).refusal =
        some ((Walk.walkObservation l bs).refusal.getD ⟨1, 0, 0, 0⟩)
      rw [hr']
      simp

theorem cProducer_agrees_accept (l : Examples.Limits) (r : Reference)
    (P : ReferencePremise l r) {bs : Bytes} {t : r.Tape}
    (h : r.parse bs = .ok t) :
    (Walk.walkObservation l bs).status = .ok ∧
      (Walk.walkObservation l bs).tokens = r.tokensOf t := by
  have h30 : bs.length < 2 ^ 30 := P.acceptedBounded bs t h
  obtain ⟨w, hvd, hlim⟩ := P.acceptedDocument bs t h
  have hok : (Walk.walkObservation l bs).status = .ok :=
    (Walk.walk_simulation l bs h30).2.2.2.2.2 (Walk.walkTokens bs) w hvd hlim
  obtain ⟨toks, v, htok, -, -, htoks⟩ := (Walk.walk_simulation l bs h30).1 hok
  have hwt : Walk.walkTokens bs = toks := Walk.walkTokens_some htok
  refine ⟨hok, ?_⟩
  rw [htoks, ← hwt]
  exact (P.tokensAgree bs t h).symm

theorem cProducer_agrees_refuse (l : Examples.Limits) (r : Reference)
    (P : ReferencePremise l r) {bs : Bytes} {e : r.Error}
    (h : r.parse bs = .error e) :
    (Walk.walkObservation l bs).status = r.statusOf e ∧
      (Walk.walkObservation l bs).refusal = some (r.errorOf e) :=
  ⟨P.statusAgree bs e h, P.refusalAgree bs e h⟩

theorem cProducer_agrees_of_premise (l : Examples.Limits) (r : Reference)
    (P : ReferencePremise l r) : Agrees r (cProducer l) := by
  intro bs o ho
  subst ho
  cases hp : r.parse bs with
  | ok t =>
      have h := cProducer_agrees_accept l r P hp
      simp [cProducer, h]
  | error e =>
      have h := cProducer_agrees_refuse l r P hp
      simp [cProducer, h]

theorem cProducer_agrees (l : Examples.Limits) (L : LeanLLVM l) :
    Agrees (leanllvmReference L) (cProducer l) :=
  cProducer_agrees_of_premise l L.ref L.premise

theorem walkReference_agrees (l : Examples.Limits) (hmax : l.maxInput < 2 ^ 30) :
    Agrees (walkReference l hmax) (cProducer l) :=
  cProducer_agrees l ⟨walkReference l hmax, walkReference_premise l hmax⟩

theorem cProducer_abi_decode (l : Examples.Limits) (bs : Bytes) (h30 : bs.length < 2 ^ 30)
    (hmax : l.maxInput < 2 ^ 64) :
    Abi.decodeTape
      (Abi.encodeTape (Walk.walkHeader ((cProducer l).run bs))
        ((cProducer l).run bs).tokens) = some ((cProducer l).run bs) :=
  Walk.walk_record_agreement l bs h30 hmax

/-! ## Non-triviality witnesses -/

/-- The `inputTooLong` observation carries a refusal payload. -/
example : (Examples.observe ⟨100, 100, 100⟩ ⟨List.replicate 101 (0x20 : UInt8), []⟩).status ≠ .ok ∧
    ∃ r : Refusal,
      (Examples.observe ⟨100, 100, 100⟩ ⟨List.replicate 101 (0x20 : UInt8), []⟩).refusal = some r := by
  have h1 : (⟨100, 100, 100⟩ : Examples.Limits).maxInput <
      (⟨List.replicate 101 (0x20 : UInt8), ([] : List Token)⟩ : Examples.Doc).bytes.length := by
    decide
  rw [Examples.observe_eq_inputTooLong h1]
  exact ⟨by decide, ⟨_, rfl⟩⟩

/-- The walk's canonical two-number document is walk-valid. -/
example : walkValidDocument Examples.w2Doc.bytes (Examples.JValue.num [0x31, 0x32]) :=
  ⟨Examples.w2Doc.toks, Walk.tokenize_canonical (by decide) Examples.w2_valid,
    Examples.w2_valid⟩

/-- The canonical parser succeeds on the two-number document. -/
example : ∃ t : WalkTape, walkParse ⟨100, 100, 100⟩ (by decide) Examples.w2Doc.bytes = .ok t := by
  have htok : Walk.tokenize Examples.w2Doc.bytes = some Examples.w2Doc.toks :=
    Walk.tokenize_canonical (by decide) Examples.w2_valid
  have hwt : Walk.walkTokens Examples.w2Doc.bytes = Examples.w2Doc.toks :=
    Walk.walkTokens_some htok
  have hdoc : Walk.walkDoc Examples.w2Doc.bytes = Examples.w2Doc := by
    show (⟨Examples.w2Doc.bytes, Walk.walkTokens Examples.w2Doc.bytes⟩ : Examples.Doc) =
      Examples.w2Doc
    rw [hwt]
  have hok : (Walk.walkObservation ⟨100, 100, 100⟩ Examples.w2Doc.bytes).status = .ok := by
    show (Examples.observe ⟨100, 100, 100⟩ (Walk.walkDoc Examples.w2Doc.bytes)).status = .ok
    rw [hdoc]
    exact Examples.w2_observe_ok
  exact ⟨⟨(Classical.choose
        (walkParse_ok_witness ⟨100, 100, 100⟩ (by decide) Examples.w2Doc.bytes hok),
        Walk.walkDoc Examples.w2Doc.bytes),
      Classical.choose_spec
        (walkParse_ok_witness ⟨100, 100, 100⟩ (by decide) Examples.w2Doc.bytes hok)⟩, by
    unfold walkParse
    rw [dite_eq_left hok]⟩

/-- The canonical parser refuses the empty input as invalid. -/
example : ∃ e : WalkError, walkParse ⟨100, 100, 100⟩ (by decide) [] = .error e ∧
    walkStatusOf e = .invalid := by
  have htok0 : Walk.tokenize ([] : Bytes) = some ([] : List Token) := by
    show Walk.tokenizeFrom ([] : Bytes) 0 = some ([] : List Token)
    exact Walk.tokenizeFrom_end [] (by simp)
  have hwt0 : Walk.walkTokens ([] : Bytes) = ([] : List Token) := Walk.walkTokens_some htok0
  have h1 : ¬ (⟨100, 100, 100⟩ : Examples.Limits).maxInput <
      (Walk.walkDoc ([] : Bytes)).bytes.length := by
    simp [Walk.walkDoc, hwt0]
  have h2 : ¬ (⟨100, 100, 100⟩ : Examples.Limits).maxTokens <
      (Walk.walkDoc ([] : Bytes)).toks.length := by
    simp [Walk.walkDoc, hwt0]
  have h3 : (Examples.docRun ⟨100, 100, 100⟩ (Walk.walkDoc ([] : Bytes))).1 =
      (Walk.walkDoc ([] : Bytes)).toks.length := by
    simp [Examples.docRun, Examples.consume, Walk.walkDoc, hwt0]
  have h4 : ¬ (Examples.docRun ⟨100, 100, 100⟩ (Walk.walkDoc ([] : Bytes))).2 =
      [.docDone] := by
    simp [Examples.docRun, Examples.consume, Walk.walkDoc, hwt0]
  have hne : (Walk.walkObservation ⟨100, 100, 100⟩ ([] : Bytes)).status ≠ .ok := by
    show (Examples.observe ⟨100, 100, 100⟩ (Walk.walkDoc ([] : Bytes))).status ≠ .ok
    rw [Examples.observe_eq_invalid_done h1 h2 h3 h4]
    decide
  refine ⟨⟨Walk.walkObservation ⟨100, 100, 100⟩ ([] : Bytes), hne⟩, ?_, ?_⟩
  · unfold walkParse
    rw [dite_eq_right hne]
  · show (Walk.walkObservation ⟨100, 100, 100⟩ ([] : Bytes)).status = .invalid
    show (Examples.observe ⟨100, 100, 100⟩ (Walk.walkDoc ([] : Bytes))).status = .invalid
    rw [Examples.observe_eq_invalid_done h1 h2 h3 h4]

/-- The canonical bundle accepts the two-number document. -/
example : ∃ (_P : ReferencePremise ⟨100, 100, 100⟩ (walkReference ⟨100, 100, 100⟩ (by decide)))
    (t : (walkReference ⟨100, 100, 100⟩ (by decide)).Tape),
    (walkReference ⟨100, 100, 100⟩ (by decide)).parse Examples.w2Doc.bytes = .ok t := by
  refine ⟨walkReference_premise ⟨100, 100, 100⟩ (by decide), ?_⟩
  have htok : Walk.tokenize Examples.w2Doc.bytes = some Examples.w2Doc.toks :=
    Walk.tokenize_canonical (by decide) Examples.w2_valid
  have hwt : Walk.walkTokens Examples.w2Doc.bytes = Examples.w2Doc.toks :=
    Walk.walkTokens_some htok
  have hdoc : Walk.walkDoc Examples.w2Doc.bytes = Examples.w2Doc := by
    show (⟨Examples.w2Doc.bytes, Walk.walkTokens Examples.w2Doc.bytes⟩ : Examples.Doc) =
      Examples.w2Doc
    rw [hwt]
  have hok : (Walk.walkObservation ⟨100, 100, 100⟩ Examples.w2Doc.bytes).status = .ok := by
    show (Examples.observe ⟨100, 100, 100⟩ (Walk.walkDoc Examples.w2Doc.bytes)).status = .ok
    rw [hdoc]
    exact Examples.w2_observe_ok
  exact ⟨⟨(Classical.choose
        (walkParse_ok_witness ⟨100, 100, 100⟩ (by decide) Examples.w2Doc.bytes hok),
        Walk.walkDoc Examples.w2Doc.bytes),
      Classical.choose_spec
        (walkParse_ok_witness ⟨100, 100, 100⟩ (by decide) Examples.w2Doc.bytes hok)⟩, by
    change walkParse ⟨100, 100, 100⟩ (by decide) Examples.w2Doc.bytes =
      .ok ⟨(Classical.choose
          (walkParse_ok_witness ⟨100, 100, 100⟩ (by decide) Examples.w2Doc.bytes hok),
          Walk.walkDoc Examples.w2Doc.bytes),
        Classical.choose_spec
          (walkParse_ok_witness ⟨100, 100, 100⟩ (by decide) Examples.w2Doc.bytes hok)⟩
    unfold walkParse
    rw [dite_eq_left hok]⟩

/-- The canonical bundle refuses the empty input. -/
example : ∃ (_P : ReferencePremise ⟨100, 100, 100⟩ (walkReference ⟨100, 100, 100⟩ (by decide)))
    (e : (walkReference ⟨100, 100, 100⟩ (by decide)).Error),
    (walkReference ⟨100, 100, 100⟩ (by decide)).parse [] = .error e := by
  refine ⟨walkReference_premise ⟨100, 100, 100⟩ (by decide), ?_⟩
  have htok0 : Walk.tokenize ([] : Bytes) = some ([] : List Token) := by
    show Walk.tokenizeFrom ([] : Bytes) 0 = some ([] : List Token)
    exact Walk.tokenizeFrom_end [] (by simp)
  have hwt0 : Walk.walkTokens ([] : Bytes) = ([] : List Token) := Walk.walkTokens_some htok0
  have h1 : ¬ (⟨100, 100, 100⟩ : Examples.Limits).maxInput <
      (Walk.walkDoc ([] : Bytes)).bytes.length := by
    simp [Walk.walkDoc, hwt0]
  have h2 : ¬ (⟨100, 100, 100⟩ : Examples.Limits).maxTokens <
      (Walk.walkDoc ([] : Bytes)).toks.length := by
    simp [Walk.walkDoc, hwt0]
  have h3 : (Examples.docRun ⟨100, 100, 100⟩ (Walk.walkDoc ([] : Bytes))).1 =
      (Walk.walkDoc ([] : Bytes)).toks.length := by
    simp [Examples.docRun, Examples.consume, Walk.walkDoc, hwt0]
  have h4 : ¬ (Examples.docRun ⟨100, 100, 100⟩ (Walk.walkDoc ([] : Bytes))).2 =
      [.docDone] := by
    simp [Examples.docRun, Examples.consume, Walk.walkDoc, hwt0]
  have hne : (Walk.walkObservation ⟨100, 100, 100⟩ ([] : Bytes)).status ≠ .ok := by
    show (Examples.observe ⟨100, 100, 100⟩ (Walk.walkDoc ([] : Bytes))).status ≠ .ok
    rw [Examples.observe_eq_invalid_done h1 h2 h3 h4]
    decide
  exact ⟨⟨Walk.walkObservation ⟨100, 100, 100⟩ ([] : Bytes), hne⟩, by
    change walkParse ⟨100, 100, 100⟩ (by decide) ([] : Bytes) =
      .error ⟨Walk.walkObservation ⟨100, 100, 100⟩ ([] : Bytes), hne⟩
    unfold walkParse
    rw [dite_eq_right hne]⟩

/-- The canonical bundle is inhabited. -/
example : Nonempty (LeanLLVM ⟨100, 100, 100⟩) :=
  ⟨⟨walkReference ⟨100, 100, 100⟩ (by decide), walkReference_premise ⟨100, 100, 100⟩ (by decide)⟩⟩

/-- The explicit-premise agreement holds at the canonical bundle. -/
example : Agrees (walkReference ⟨100, 100, 100⟩ (by decide)) (cProducer ⟨100, 100, 100⟩) :=
  cProducer_agrees_of_premise ⟨100, 100, 100⟩ (walkReference ⟨100, 100, 100⟩ (by decide))
    (walkReference_premise ⟨100, 100, 100⟩ (by decide))

/-- The premise bundle is inhabited at the canonical reference. -/
example : ReferencePremise ⟨100, 100, 100⟩ (walkReference ⟨100, 100, 100⟩ (by decide)) :=
  walkReference_premise ⟨100, 100, 100⟩ (by decide)

/-- The `acceptedDocument` field's content at the two-number document. -/
example : ∃ w : Examples.JValue,
    Examples.ValidDocument ⟨Examples.w2Doc.bytes, Walk.walkTokens Examples.w2Doc.bytes⟩ w ∧
    Examples.withinLimits ⟨100, 100, 100⟩ Examples.w2Doc.bytes w := by
  refine ⟨Examples.JValue.num [0x31, 0x32], ?_, ?_⟩
  · have htok : Walk.tokenize Examples.w2Doc.bytes = some Examples.w2Doc.toks :=
      Walk.tokenize_canonical (by decide) Examples.w2_valid
    have hwt : Walk.walkTokens Examples.w2Doc.bytes = Examples.w2Doc.toks :=
      Walk.walkTokens_some htok
    rw [hwt]
    exact Examples.w2_valid
  · refine ⟨by decide, ?_, ?_⟩
    · rw [← Examples.depth_eq Examples.w2_jv, Examples.w2_depth]
      decide
    · rw [← Examples.tokenCount_eq Examples.w2_jv, Examples.w2_tokenCount]
      decide

/-- The model producer agrees with the canonical reference. -/
example : Agrees (walkReference ⟨100, 100, 100⟩ (by decide)) (cProducer ⟨100, 100, 100⟩) :=
  walkReference_agrees ⟨100, 100, 100⟩ (by decide)

/-- The producer's run on the two-number document is the ok observation. -/
example : ((cProducer ⟨100, 100, 100⟩).run Examples.w2Doc.bytes).status = .ok ∧
    ((cProducer ⟨100, 100, 100⟩).run Examples.w2Doc.bytes).tokens = Examples.w2Doc.toks := by
  have htok : Walk.tokenize Examples.w2Doc.bytes = some Examples.w2Doc.toks :=
    Walk.tokenize_canonical (by decide) Examples.w2_valid
  have hwt : Walk.walkTokens Examples.w2Doc.bytes = Examples.w2Doc.toks :=
    Walk.walkTokens_some htok
  have hdoc : Walk.walkDoc Examples.w2Doc.bytes = Examples.w2Doc := by
    show (⟨Examples.w2Doc.bytes, Walk.walkTokens Examples.w2Doc.bytes⟩ : Examples.Doc) =
      Examples.w2Doc
    rw [hwt]
  constructor
  · show (Examples.observe ⟨100, 100, 100⟩ (Walk.walkDoc Examples.w2Doc.bytes)).status = .ok
    rw [hdoc]
    exact Examples.w2_observe_ok
  · show (Examples.observe ⟨100, 100, 100⟩ (Walk.walkDoc Examples.w2Doc.bytes)).tokens =
      Examples.w2Doc.toks
    rw [hdoc]
    exact Examples.w2_observe_tokens

/-- The producer's packed object decodes to its own observation. -/
example : Abi.decodeTape
      (Abi.encodeTape (Walk.walkHeader ((cProducer ⟨100, 100, 100⟩).run [0x5B, 0x5D]))
        ((cProducer ⟨100, 100, 100⟩).run [0x5B, 0x5D]).tokens) =
      some ((cProducer ⟨100, 100, 100⟩).run [0x5B, 0x5D]) :=
  Walk.walk_worked_example.2.2

#print axioms cProducer_agrees
#print axioms cProducer_agrees_of_premise
#print axioms cProducer_agrees_accept
#print axioms cProducer_agrees_refuse
#print axioms walkReference_premise
#print axioms walkReference_agrees
#print axioms cProducer_abi_decode
#print axioms walkParse_sound
#print axioms walkParse_complete
#print axioms walkParse_invalid
#print axioms walkParse_ok_witness
#print axioms observe_refusal_some
#print axioms walkParse
#print axioms walkReference

end Sealean.Json
