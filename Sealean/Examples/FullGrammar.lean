/-
The full value grammar: the JSON value relation over a staged document, its
agreement with the structural machine, and a total observation at the
reference's limits.

A staged document carries the input bytes and the token tape cut from them;
`ToksSpell` says the tape is a tokenization of the bytes, `JV` says a token
list begins with a value, and `ValidDocument` conjoins them. The module proves
that `JV` is inhabited exactly when the structural relation accepts the tape,
that the capped machine accepts exactly a value within the depth cap, that a
value's `depth` and `tokenCount` are the tape's own measures, and that the
computable `observe` reports the reference's status and refusal offset: `.ok`
exactly for a spelled document with a within-limits value, `.invalid` only when
no value exists, and each limit status exactly when its limit condition holds
with the reference's precedence.

Model boundaries, stated rather than hidden:

- L1: scalar payloads are source bytes. `JValue.num` carries the numeral and
  `JValue.str` the raw inner bytes, and the accepted language is RFC 8259's
  number grammar, string grammar and whitespace set. Mapping these to a decoded
  scalar is D4's, and no theorem here asserts equality with a LeanLLVM value.
- L2: string values are the raw bytes between the quotes; `scanAhead` returns
  an index, not a decoded string, so escapes are not unescaped.
- L3: the refusal payload models the offset only. `reason` is the status code
  in the C entry's order; `found` and `lit` are zero, and no theorem claims
  equality with a producer's full payload.
- L4: no reference instance is built. The statements reproduce the reference
  contract's shape for the tape model; a byte-level parser is a later subject.
-/

import Sealean.Contracts.Contract
import Sealean.Examples.Emit
import Sealean.Examples.String
import Sealean.Examples.Grammar

set_option maxRecDepth 1000000

namespace Sealean.Examples

/-! ## Frozen vocabulary -/

/-- A staged document: the input bytes and the token tape cut from them. -/
structure Doc where
  bytes : Json.Bytes
  toks : List Json.Token
deriving Repr, DecidableEq, Inhabited

/-- The logical JSON value the full grammar assigns. -/
inductive JValue where
  | null
  | bool (b : Bool)
  | num (bytes : Json.Bytes)
  | str (bytes : Json.Bytes)
  | arr (vs : List JValue)
  | obj (ms : List (Json.Bytes × JValue))
deriving Repr, Inhabited

mutual
/-- The canonical token-kind stream of a value. -/
def JValue.kinds : JValue → List Json.Kind
  | .null => [.null]
  | .bool true => [.boolTrue]
  | .bool false => [.boolFalse]
  | .num _ => [.number]
  | .str _ => [.string]
  | .arr vs => [.openBracket] ++ JArrKinds vs ++ [.closeBracket]
  | .obj ms => [.openBrace] ++ JObjKinds ms ++ [.closeBrace]

/-- The canonical kind stream of an array's elements, commas included. -/
def JArrKinds : List JValue → List Json.Kind
  | [] => []
  | [v] => v.kinds
  | v :: w :: vs => v.kinds ++ [.comma] ++ JArrKinds (w :: vs)

/-- The canonical kind stream of an object's members, keys and colons included. -/
def JObjKinds : List (Json.Bytes × JValue) → List Json.Kind
  | [] => []
  | [(_, v)] => [.string, .colon] ++ v.kinds
  | (_, v) :: m :: ms => [.string, .colon] ++ v.kinds ++ [.comma] ++ JObjKinds (m :: ms)
end

/-- A value's depth: the nesting scan of its canonical stream. The body qualifies `depth`
because inside the definition the unqualified name resolves to the declaration under
definition. -/
def JValue.depth (v : JValue) : Nat := Sealean.Examples.depth v.kinds

/-- A value's token count: the length of its canonical stream. -/
def JValue.tokenCount (v : JValue) : Nat := v.kinds.length

/-- The reference's limit triple. -/
structure Limits where
  maxInput : Nat
  maxDepth : Nat
  maxTokens : Nat
deriving Repr, DecidableEq, Inhabited

/-- The §5.1 within-limits predicate (`docs/json-spec.md:133`). -/
def withinLimits (l : Limits) (bs : Json.Bytes) (v : JValue) : Prop :=
  bs.length ≤ l.maxInput ∧ v.depth ≤ l.maxDepth ∧ v.tokenCount ≤ l.maxTokens

/-- The bytes a token's span covers. -/
def tokSpan (bs : Json.Bytes) (tk : Json.Token) : Json.Bytes :=
  (bs.drop tk.start).take (tk.stop - tk.start)

/-- The bytes between a string token's quotes. -/
def tokInner (bs : Json.Bytes) (tk : Json.Token) : Json.Bytes :=
  (bs.drop (tk.start + 1)).take (tk.stop - tk.start - 2)

/-- A decimal digit byte. -/
def isDigitByte (c : UInt8) : Bool := decide (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39)

/-- Split off the head run of decimal digits: the run, then the remainder. -/
def digitRun : Json.Bytes → Json.Bytes × Json.Bytes
  | [] => ([], [])
  | c :: cs =>
      if isDigitByte c then
        let r := digitRun cs
        (c :: r.1, r.2)
      else
        ([], c :: cs)

/-- Drop a leading `-`. -/
def dropSign : Json.Bytes → Json.Bytes
  | 0x2D :: cs => cs
  | other => other

/-- Drop an optional `+` or `-` exponent sign. -/
def dropExpSign : Json.Bytes → Json.Bytes
  | 0x2B :: ds => ds
  | 0x2D :: ds => ds
  | other => other

/-- The integer part: `0`, or a nonzero lead followed by digits; the remainder on success. -/
def intPart? (l : Json.Bytes) : Option Json.Bytes :=
  let r := digitRun l
  if r.1.isEmpty then none
  else if r.1.length = 1 ∨ r.1.head? ≠ some 0x30 then some r.2
  else none

/-- An optional fraction: `.` followed by a nonempty digit run. -/
def fracPart? (l : Json.Bytes) : Option Json.Bytes :=
  match l with
  | 0x2E :: cs =>
      let r := digitRun cs
      if r.1.isEmpty then none else some r.2
  | other => some other

/-- An optional exponent: `e` or `E`, an optional sign, and a nonempty digit run. -/
def expPart? (l : Json.Bytes) : Option Json.Bytes :=
  match l with
  | c :: cs =>
      if c == 0x65 || c == 0x45 then
        let r := digitRun (dropExpSign cs)
        if r.1.isEmpty then none else some r.2
      else some (c :: cs)
  | [] => some []

/-- An RFC 8259 number: `-?(0|[1-9][0-9]*)(\.[0-9]+)?([eE][+-]?[0-9]+)?` over the whole list. -/
def RfcNumber (l : Json.Bytes) : Bool :=
  match (intPart? (dropSign l)).bind fracPart? with
  | none => false
  | some r =>
      match expPart? r with
      | none => false
      | some r' => r'.isEmpty

/-- The token's span spells the given bytes. -/
def LitSpell (bs : Json.Bytes) (tk : Json.Token) (lit : Json.Bytes) : Prop :=
  tk.stop = tk.start + lit.length ∧ tokSpan bs tk = lit

/-- The token's span is an RFC 8259 number. -/
def NumberSpell (bs : Json.Bytes) (tk : Json.Token) : Prop := RfcNumber (tokSpan bs tk) = true

/-- The token opens with a quote and its tail scans to the closing quote. -/
def StringSpell (bs : Json.Bytes) (tk : Json.Token) : Prop :=
  bs.get? tk.start = some 0x22 ∧
    scanAhead (bs.drop (tk.start + 1)) = some (tk.stop - tk.start - 1)

/-- The token spells its own text at its span, inside the 30-bit record fields. -/
def TokSpell (bs : Json.Bytes) (tk : Json.Token) : Prop :=
  tk.start < 2 ^ 30 ∧ tk.stop < 2 ^ 30 ∧ tk.start ≤ tk.stop ∧
  match tk.kind with
  | .openBracket => LitSpell bs tk [0x5B]
  | .closeBracket => LitSpell bs tk [0x5D]
  | .openBrace => LitSpell bs tk [0x7B]
  | .closeBrace => LitSpell bs tk [0x7D]
  | .comma => LitSpell bs tk [0x2C]
  | .colon => LitSpell bs tk [0x3A]
  | .null => LitSpell bs tk [0x6E, 0x75, 0x6C, 0x6C]
  | .boolTrue => LitSpell bs tk [0x74, 0x72, 0x75, 0x65]
  | .boolFalse => LitSpell bs tk [0x66, 0x61, 0x6C, 0x73, 0x65]
  | .number => NumberSpell bs tk
  | .string => StringSpell bs tk

/-- Every token in the list spells at its span. -/
def SpellsAll (bs : Json.Bytes) (toks : List Json.Token) : Prop :=
  ∀ tk ∈ toks, TokSpell bs tk

/-- The token spans are ordered and do not overlap. -/
def SpansOrdered : List Json.Token → Prop
  | [] => True
  | [_] => True
  | t :: u :: rest => t.stop ≤ u.start ∧ SpansOrdered (u :: rest)

/-- The bytes JSON allows between tokens. -/
def Whitespace (c : UInt8) : Prop := c = 0x20 ∨ c = 0x09 ∨ c = 0x0A ∨ c = 0x0D

/-- The byte index lies inside some token's span. -/
def Covered (toks : List Json.Token) (i : Nat) : Prop :=
  ∃ tk ∈ toks, tk.start ≤ i ∧ i < tk.stop

/-- Every byte outside the token spans is whitespace. -/
def GapWhitespace (bs : Json.Bytes) (toks : List Json.Token) : Prop :=
  ∀ (i : Nat) (c : UInt8), bs.get? i = some c → ¬ Covered toks i → Whitespace c

/-- The document is a tokenization of its bytes. -/
def ToksSpell (d : Doc) : Prop :=
  SpellsAll d.bytes d.toks ∧ SpansOrdered d.toks ∧
  GapWhitespace d.bytes d.toks ∧ (∀ tk ∈ d.toks, tk.stop ≤ d.bytes.length)

mutual
/-- `JV bs ks rem v`: `ks` begins with a value's tokens, `v` is that value, `rem` follows it.
It mirrors `V`/`ArrBody`/`Member`/`ObjBody` token for token and suffix for suffix: the first
argument is the whole remaining list (value tokens, then the enclosing container's closing token,
then the outer remainder) and `rem` is the suffix after the value. `TokSpell` appears exactly
where a value's payload is read from the token's bytes — at `.num`, at `.str` and at an object
key — and nowhere else; a delimiter contributes only its kind, and `ToksSpell` already constrains
every delimiter's spelling at the document level. -/
inductive JV (bs : Json.Bytes) : List Json.Token → List Json.Token → JValue → Prop where
  | null {tk rest} (hk : tk.kind = .null) : JV bs (tk :: rest) rest .null
  | boolTrue {tk rest} (hk : tk.kind = .boolTrue) : JV bs (tk :: rest) rest (.bool true)
  | boolFalse {tk rest} (hk : tk.kind = .boolFalse) : JV bs (tk :: rest) rest (.bool false)
  | num {tk rest numbs} (h : TokSpell bs tk) (hk : tk.kind = .number)
      (hn : numbs = tokSpan bs tk) : JV bs (tk :: rest) rest (.num numbs)
  | str {tk rest s} (h : TokSpell bs tk) (hk : tk.kind = .string)
      (hs : s = tokInner bs tk) : JV bs (tk :: rest) rest (.str s)
  | emptyArr {o c rest} (hok : o.kind = .openBracket) (hck : c.kind = .closeBracket) :
      JV bs (o :: c :: rest) rest (.arr [])
  | emptyObj {o c rest} (hok : o.kind = .openBrace) (hck : c.kind = .closeBrace) :
      JV bs (o :: c :: rest) rest (.obj [])
  | arr {o body rest vs} (hok : o.kind = .openBracket)
      (hb : JArrBody bs body vs rest) :
      JV bs (o :: body) rest (.arr vs)
  | obj {o body rest ms} (hok : o.kind = .openBrace)
      (hb : JObjBody bs body ms rest) :
      JV bs (o :: body) rest (.obj ms)

/-- An array body: its element tokens — the first argument being the whole remaining list, so it
carries the closing token and the outer remainder — the values they denote, and the suffix after
the closing token. -/
inductive JArrBody (bs : Json.Bytes) :
    List Json.Token → List JValue → List Json.Token → Prop where
  | last {vToks v c rest} (hck : c.kind = .closeBracket)
      (h : JV bs vToks (c :: rest) v) :
      JArrBody bs vToks [v] rest
  | more {vToks v cm body rest vs} (hck : cm.kind = .comma)
      (h : JV bs vToks (cm :: body) v)
      (hr : JArrBody bs body vs rest) : JArrBody bs vToks (v :: vs) rest

/-- An object member: its key token, colon and value tokens, and the member it denotes. The key
token spells because the key bytes are payload. -/
inductive JMem (bs : Json.Bytes) :
    List Json.Token → List Json.Token → (Json.Bytes × JValue) → Prop where
  | mk {k c vToks rest key val} (hsp : TokSpell bs k) (hk : k.kind = .string)
      (hkey : key = tokInner bs k) (hck : c.kind = .colon)
      (h : JV bs vToks rest val) : JMem bs (k :: c :: vToks) rest (key, val)

/-- An object body: its member tokens (whole remaining list, as for arrays), the members they
denote, and the suffix after the closing token. -/
inductive JObjBody (bs : Json.Bytes) :
    List Json.Token → List (Json.Bytes × JValue) → List Json.Token → Prop where
  | last {mToks m c rest} (hck : c.kind = .closeBrace)
      (h : JMem bs mToks (c :: rest) m) :
      JObjBody bs mToks [m] rest
  | more {mToks m cm body rest ms} (hck : cm.kind = .comma)
      (h : JMem bs mToks (cm :: body) m)
      (hr : JObjBody bs body ms rest) : JObjBody bs mToks (m :: ms) rest
end

/-- The accepted-document relation: a spelled tape whose tokens are a value. -/
def ValidDocument (d : Doc) (v : JValue) : Prop :=
  ToksSpell d ∧ JV d.bytes d.toks [] v

/-- The machine's run over a token list, keeping how many tokens it consumed. -/
def consume (cap : Nat) (stk : List GState) : List Json.Token → Nat → Nat × List GState
  | [], i => (i, stk)
  | tk :: tks, i =>
      match stepStk cap stk tk.kind with
      | some stk' => consume cap stk' tks (i + 1)
      | none => (i, stk)

/-- The document's capped run: the tokens consumed and the stack the machine stops on. -/
def docRun (l : Limits) (d : Doc) : Nat × List GState :=
  consume (l.maxDepth + 1) [.docValue] d.toks 0

/-- The start offset of the token at an index, or `0` when there is none. -/
def tokenStartAt (toks : List Json.Token) (k : Nat) : Nat :=
  match toks.get? k with
  | some tk => tk.start
  | none => 0

/-- The refusal reason a status carries, in the C entry's order (`Sealean/Json/Abi.lean:38`). -/
def refusalCode : Json.Status → Nat
  | .ok => 0
  | .invalid => 1
  | .inputTooLong => 2
  | .depthExceeded => 3
  | .outOfCapacity => 4

/-- The refusal payload the model reports: status-derived reason and byte offset; `found`
and `lit` are not modelled. -/
def refusalOf (st : Json.Status) (offset : Nat) : Json.Refusal :=
  { reason := refusalCode st, found := 0, lit := 0, offset := offset }

/-- The machine's observation of a document at the reference's limits. -/
def observe (l : Limits) (d : Doc) : Json.Observation :=
  if l.maxInput < d.bytes.length then
    { status := .inputTooLong, refusal := some (refusalOf .inputTooLong l.maxInput), tokens := [] }
  else if l.maxTokens < d.toks.length then
    { status := .outOfCapacity,
      refusal := some (refusalOf .outOfCapacity (tokenStartAt d.toks l.maxTokens)), tokens := [] }
  else if (docRun l d).1 = d.toks.length then
    if (docRun l d).2 = [.docDone] then
      { status := .ok, refusal := none, tokens := d.toks }
    else
      { status := .invalid, refusal := some (refusalOf .invalid d.bytes.length), tokens := [] }
  else if driveInf [.docValue] (tapeKinds d.toks) = some [.docDone] then
    { status := .depthExceeded,
      refusal := some (refusalOf .depthExceeded (tokenStartAt d.toks (docRun l d).1)),
      tokens := [] }
  else
    { status := .invalid,
      refusal := some (refusalOf .invalid (tokenStartAt d.toks (docRun l d).1)), tokens := [] }

/-! ## Relation agreement -/

/-- Map inversion for `tapeKinds`: a nonempty kind list splits off its first token. -/
theorem exists_cons_of_tapeKinds_eq {toks : List Json.Token} {k : Json.Kind}
    {ks : List Json.Kind} (h : tapeKinds toks = k :: ks) :
    ∃ tk tks, toks = tk :: tks ∧ tk.kind = k ∧ tapeKinds tks = ks := by
  cases toks with
  | nil => simp [tapeKinds] at h
  | cons tk tks =>
      simp only [tapeKinds, List.map_cons] at h
      cases h
      exact ⟨tk, tks, rfl, rfl, rfl⟩

/-- Spelling weakens from a tape to its tail. -/
theorem SpellsAll.of_cons {bs : Json.Bytes} {tk : Json.Token} {toks : List Json.Token}
    (h : SpellsAll bs (tk :: toks)) : TokSpell bs tk ∧ SpellsAll bs toks := by
  refine ⟨h tk (by simp), ?_⟩
  intro u hu
  exact h u (by simp [hu])

/-- The forward direction, value component: a value derivation's token kinds satisfy `V`. -/
theorem JV_to_V_bodies {bs : Json.Bytes} :
    (∀ (ks rem : List Json.Token) (v : JValue), JV bs ks rem v →
        V (tapeKinds ks) (tapeKinds rem)) ∧
    (∀ (ks : List Json.Token) (vs : List JValue) (rem : List Json.Token),
        JArrBody bs ks vs rem → ArrBody (tapeKinds ks) (tapeKinds rem)) ∧
    (∀ (ks rem : List Json.Token) (m : Json.Bytes × JValue),
        JMem bs ks rem m → Member (tapeKinds ks) (tapeKinds rem)) ∧
    (∀ (ks : List Json.Token) (ms : List (Json.Bytes × JValue)) (rem : List Json.Token),
        JObjBody bs ks ms rem → ObjBody (tapeKinds ks) (tapeKinds rem)) := by
  have hNull : ∀ {tk : Json.Token} {rest : List Json.Token}, tk.kind = .null →
      V (tk.kind :: tapeKinds rest) (tapeKinds rest) := by
    intro tk rest hk
    rw [hk]
    exact V.atom (by decide)
  have hTrue : ∀ {tk : Json.Token} {rest : List Json.Token}, tk.kind = .boolTrue →
      V (tk.kind :: tapeKinds rest) (tapeKinds rest) := by
    intro tk rest hk
    rw [hk]
    exact V.atom (by decide)
  have hFalse : ∀ {tk : Json.Token} {rest : List Json.Token}, tk.kind = .boolFalse →
      V (tk.kind :: tapeKinds rest) (tapeKinds rest) := by
    intro tk rest hk
    rw [hk]
    exact V.atom (by decide)
  have hNum : ∀ {tk : Json.Token} {rest : List Json.Token} {numbs : Json.Bytes},
      TokSpell bs tk → tk.kind = .number → numbs = tokSpan bs tk →
      V (tk.kind :: tapeKinds rest) (tapeKinds rest) := by
    intro tk rest numbs _h hk _hn
    rw [hk]
    exact V.atom (by decide)
  have hStr : ∀ {tk : Json.Token} {rest : List Json.Token} {s : Json.Bytes},
      TokSpell bs tk → tk.kind = .string → s = tokInner bs tk →
      V (tk.kind :: tapeKinds rest) (tapeKinds rest) := by
    intro tk rest s _h hk _hs
    rw [hk]
    exact V.atom (by decide)
  have hEmptyArr : ∀ {o c : Json.Token} {rest : List Json.Token},
      o.kind = .openBracket → c.kind = .closeBracket →
      V (o.kind :: c.kind :: tapeKinds rest) (tapeKinds rest) := by
    intro o c rest hok hck
    rw [hok, hck]
    exact V.emptyArr
  have hEmptyObj : ∀ {o c : Json.Token} {rest : List Json.Token},
      o.kind = .openBrace → c.kind = .closeBrace →
      V (o.kind :: c.kind :: tapeKinds rest) (tapeKinds rest) := by
    intro o c rest hok hck
    rw [hok, hck]
    exact V.emptyObj
  have hArr : ∀ {o : Json.Token} {body rest : List Json.Token} {vs : List JValue},
      o.kind = .openBracket → JArrBody bs body vs rest →
      ArrBody (tapeKinds body) (tapeKinds rest) →
      V (o.kind :: tapeKinds body) (tapeKinds rest) := by
    intro o body rest vs hok _hb ih
    rw [hok]
    exact V.arr ih
  have hObj : ∀ {o : Json.Token} {body rest : List Json.Token}
      {ms : List (Json.Bytes × JValue)},
      o.kind = .openBrace → JObjBody bs body ms rest →
      ObjBody (tapeKinds body) (tapeKinds rest) →
      V (o.kind :: tapeKinds body) (tapeKinds rest) := by
    intro o body rest ms hok _hb ih
    rw [hok]
    exact V.obj ih
  have hArrLast : ∀ {vToks : List Json.Token} {v : JValue} {c : Json.Token}
      {rest : List Json.Token},
      c.kind = .closeBracket → JV bs vToks (c :: rest) v →
      V (tapeKinds vToks) (tapeKinds (c :: rest)) →
      ArrBody (tapeKinds vToks) (tapeKinds rest) := by
    intro vToks v c rest hck _h ih
    simp only [tapeKinds, List.map_cons, hck] at ih
    exact ArrBody.last ih
  have hArrMore : ∀ {vToks : List Json.Token} {v : JValue} {cm : Json.Token}
      {body rest : List Json.Token} {vs : List JValue},
      cm.kind = .comma → JV bs vToks (cm :: body) v → JArrBody bs body vs rest →
      V (tapeKinds vToks) (tapeKinds (cm :: body)) →
      ArrBody (tapeKinds body) (tapeKinds rest) →
      ArrBody (tapeKinds vToks) (tapeKinds rest) := by
    intro vToks v cm body rest vs hck _h _hr ih1 ih2
    simp only [tapeKinds, List.map_cons, hck] at ih1
    exact ArrBody.more ih1 ih2
  have hMem : ∀ {k c : Json.Token} {vToks rest : List Json.Token}
      {key : Json.Bytes} {val : JValue},
      TokSpell bs k → k.kind = .string → key = tokInner bs k → c.kind = .colon →
      JV bs vToks rest val → V (tapeKinds vToks) (tapeKinds rest) →
      Member (k.kind :: c.kind :: tapeKinds vToks) (tapeKinds rest) := by
    intro k c vToks rest key val _hsp hk _hkey hck _h ih
    rw [hk, hck]
    exact Member.mk ih
  have hObjLast : ∀ {mToks rest : List Json.Token} {m : Json.Bytes × JValue}
      {c : Json.Token},
      c.kind = .closeBrace → JMem bs mToks (c :: rest) m →
      Member (tapeKinds mToks) (tapeKinds (c :: rest)) →
      ObjBody (tapeKinds mToks) (tapeKinds rest) := by
    intro mToks rest m c hck _h ih
    simp only [tapeKinds, List.map_cons, hck] at ih
    exact ObjBody.last ih
  have hObjMore : ∀ {mToks rest : List Json.Token} {m : Json.Bytes × JValue}
      {cm : Json.Token} {body : List Json.Token} {ms : List (Json.Bytes × JValue)},
      cm.kind = .comma → JMem bs mToks (cm :: body) m → JObjBody bs body ms rest →
      Member (tapeKinds mToks) (tapeKinds (cm :: body)) →
      ObjBody (tapeKinds body) (tapeKinds rest) →
      ObjBody (tapeKinds mToks) (tapeKinds rest) := by
    intro mToks rest m cm body ms hck _h _hr ih1 ih2
    simp only [tapeKinds, List.map_cons, hck] at ih1
    exact ObjBody.more ih1 ih2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ks rem v h
    exact JV.rec
      (motive_1 := fun ks rem v _ => V (tapeKinds ks) (tapeKinds rem))
      (motive_2 := fun ks vs rem _ => ArrBody (tapeKinds ks) (tapeKinds rem))
      (motive_3 := fun ks rem m _ => Member (tapeKinds ks) (tapeKinds rem))
      (motive_4 := fun ks ms rem _ => ObjBody (tapeKinds ks) (tapeKinds rem))
      hNull hTrue hFalse hNum hStr hEmptyArr hEmptyObj hArr hObj
      hArrLast hArrMore hMem hObjLast hObjMore h
  · intro ks vs rem h
    exact JArrBody.rec
      (motive_1 := fun ks rem v _ => V (tapeKinds ks) (tapeKinds rem))
      (motive_2 := fun ks vs rem _ => ArrBody (tapeKinds ks) (tapeKinds rem))
      (motive_3 := fun ks rem m _ => Member (tapeKinds ks) (tapeKinds rem))
      (motive_4 := fun ks ms rem _ => ObjBody (tapeKinds ks) (tapeKinds rem))
      hNull hTrue hFalse hNum hStr hEmptyArr hEmptyObj hArr hObj
      hArrLast hArrMore hMem hObjLast hObjMore h
  · intro ks rem m h
    exact JMem.rec
      (motive_1 := fun ks rem v _ => V (tapeKinds ks) (tapeKinds rem))
      (motive_2 := fun ks vs rem _ => ArrBody (tapeKinds ks) (tapeKinds rem))
      (motive_3 := fun ks rem m _ => Member (tapeKinds ks) (tapeKinds rem))
      (motive_4 := fun ks ms rem _ => ObjBody (tapeKinds ks) (tapeKinds rem))
      hNull hTrue hFalse hNum hStr hEmptyArr hEmptyObj hArr hObj
      hArrLast hArrMore hMem hObjLast hObjMore h
  · intro ks ms rem h
    exact JObjBody.rec
      (motive_1 := fun ks rem v _ => V (tapeKinds ks) (tapeKinds rem))
      (motive_2 := fun ks vs rem _ => ArrBody (tapeKinds ks) (tapeKinds rem))
      (motive_3 := fun ks rem m _ => Member (tapeKinds ks) (tapeKinds rem))
      (motive_4 := fun ks ms rem _ => ObjBody (tapeKinds ks) (tapeKinds rem))
      hNull hTrue hFalse hNum hStr hEmptyArr hEmptyObj hArr hObj
      hArrLast hArrMore hMem hObjLast hObjMore h

/-- A value derivation's token kinds satisfy `V`. -/
theorem JV_to_V {bs : Json.Bytes} {ks rem : List Json.Token} {v : JValue}
    (h : JV bs ks rem v) : V (tapeKinds ks) (tapeKinds rem) :=
  (JV_to_V_bodies (bs := bs)).1 ks rem v h

/-- An array body's token kinds satisfy `ArrBody`. -/
theorem JArrBody_to_ArrBody {bs : Json.Bytes} {ks : List Json.Token} {vs : List JValue}
    {rem : List Json.Token} (h : JArrBody bs ks vs rem) :
    ArrBody (tapeKinds ks) (tapeKinds rem) :=
  (JV_to_V_bodies (bs := bs)).2.1 ks vs rem h

/-- An object member's token kinds satisfy `Member`. -/
theorem JMem_to_Member {bs : Json.Bytes} {ks rem : List Json.Token}
    {m : Json.Bytes × JValue} (h : JMem bs ks rem m) :
    Member (tapeKinds ks) (tapeKinds rem) :=
  (JV_to_V_bodies (bs := bs)).2.2.1 ks rem m h

/-- An object body's token kinds satisfy `ObjBody`. -/
theorem JObjBody_to_ObjBody {bs : Json.Bytes} {ks : List Json.Token}
    {ms : List (Json.Bytes × JValue)} {rem : List Json.Token}
    (h : JObjBody bs ks ms rem) : ObjBody (tapeKinds ks) (tapeKinds rem) :=
  (JV_to_V_bodies (bs := bs)).2.2.2 ks ms rem h

/-- A tape spelling a value's kind list carries a value derivation, and its suffix after the value
still spells the required kinds. -/
def VToJV (bs : Json.Bytes) (ks rem : List Json.Kind) : Prop :=
  ∀ (toks : List Json.Token), tapeKinds toks = ks → SpellsAll bs toks →
    ∃ (rt : List Json.Token) (v : JValue), JV bs toks rt v ∧ tapeKinds rt = rem ∧ SpellsAll bs rt

/-- A tape spelling an array body's kind list carries a body derivation. -/
def ArrBodyToJV (bs : Json.Bytes) (ks rem : List Json.Kind) : Prop :=
  ∀ (toks : List Json.Token), tapeKinds toks = ks → SpellsAll bs toks →
    ∃ (rt : List Json.Token) (vs : List JValue), JArrBody bs toks vs rt ∧ tapeKinds rt = rem ∧ SpellsAll bs rt

/-- A tape spelling a member's kind list carries a member derivation. -/
def MemberToJV (bs : Json.Bytes) (ks rem : List Json.Kind) : Prop :=
  ∀ (toks : List Json.Token), tapeKinds toks = ks → SpellsAll bs toks →
    ∃ (rt : List Json.Token) (m : Json.Bytes × JValue), JMem bs toks rt m ∧ tapeKinds rt = rem ∧
      SpellsAll bs rt

/-- A tape spelling an object body's kind list carries a body derivation. -/
def ObjBodyToJV (bs : Json.Bytes) (ks rem : List Json.Kind) : Prop :=
  ∀ (toks : List Json.Token), tapeKinds toks = ks → SpellsAll bs toks →
    ∃ (rt : List Json.Token) (ms : List (Json.Bytes × JValue)), JObjBody bs toks ms rt ∧ tapeKinds rt = rem ∧
      SpellsAll bs rt

/-- The backward direction: a structural derivation over a kind list is carried by any spelled
tape with those kinds. -/
theorem V_to_JV_bodies {bs : Json.Bytes} :
    (∀ (ks rem : List Json.Kind), V ks rem → VToJV bs ks rem) ∧
    (∀ (ks rem : List Json.Kind), ArrBody ks rem → ArrBodyToJV bs ks rem) ∧
    (∀ (ks rem : List Json.Kind), Member ks rem → MemberToJV bs ks rem) ∧
    (∀ (ks rem : List Json.Kind), ObjBody ks rem → ObjBodyToJV bs ks rem) := by
  have hAtom : ∀ {k : Json.Kind} {rest : List Json.Kind}, 6 ≤ kindTag k →
      VToJV bs (k :: rest) rest := by
    intro k rest hk toks hks hsp
    rcases exists_cons_of_tapeKinds_eq hks with ⟨tk, tks, rfl, hkind, hrest⟩
    obtain ⟨hspk, hspRest⟩ := SpellsAll.of_cons hsp
    cases k with
    | openBracket => exact absurd hk (by decide)
    | closeBracket => exact absurd hk (by decide)
    | openBrace => exact absurd hk (by decide)
    | closeBrace => exact absurd hk (by decide)
    | comma => exact absurd hk (by decide)
    | colon => exact absurd hk (by decide)
    | null => exact ⟨tks, .null, JV.null hkind, hrest, hspRest⟩
    | boolTrue => exact ⟨tks, .bool true, JV.boolTrue hkind, hrest, hspRest⟩
    | boolFalse => exact ⟨tks, .bool false, JV.boolFalse hkind, hrest, hspRest⟩
    | number =>
        exact ⟨tks, .num (tokSpan bs tk), JV.num hspk hkind rfl, hrest, hspRest⟩
    | string =>
        exact ⟨tks, .str (tokInner bs tk), JV.str hspk hkind rfl, hrest, hspRest⟩
  have hEmptyArr : ∀ {rest : List Json.Kind},
      VToJV bs (.openBracket :: .closeBracket :: rest) rest := by
    intro rest toks hks hsp
    rcases exists_cons_of_tapeKinds_eq hks with ⟨o, t1, rfl, hok, hks1⟩
    rcases exists_cons_of_tapeKinds_eq hks1 with ⟨c, tks, rfl, hck, hrest⟩
    obtain ⟨_, hsp1⟩ := SpellsAll.of_cons hsp
    obtain ⟨_, hspRest⟩ := SpellsAll.of_cons hsp1
    exact ⟨tks, .arr [], JV.emptyArr hok hck, hrest, hspRest⟩
  have hEmptyObj : ∀ {rest : List Json.Kind},
      VToJV bs (.openBrace :: .closeBrace :: rest) rest := by
    intro rest toks hks hsp
    rcases exists_cons_of_tapeKinds_eq hks with ⟨o, t1, rfl, hok, hks1⟩
    rcases exists_cons_of_tapeKinds_eq hks1 with ⟨c, tks, rfl, hck, hrest⟩
    obtain ⟨_, hsp1⟩ := SpellsAll.of_cons hsp
    obtain ⟨_, hspRest⟩ := SpellsAll.of_cons hsp1
    exact ⟨tks, .obj [], JV.emptyObj hok hck, hrest, hspRest⟩
  have hArr : ∀ {body rest : List Json.Kind}, ArrBody body rest →
      ArrBodyToJV bs body rest → VToJV bs (.openBracket :: body) rest := by
    intro body rest _hb hb toks hks hsp
    rcases exists_cons_of_tapeKinds_eq hks with ⟨o, bodyToks, rfl, hok, hksBody⟩
    obtain ⟨_, hspBody⟩ := SpellsAll.of_cons hsp
    rcases hb bodyToks hksBody hspBody with ⟨rt, vs, hjb, hrt, hspRT⟩
    exact ⟨rt, .arr vs, JV.arr hok hjb, hrt, hspRT⟩
  have hObj : ∀ {body rest : List Json.Kind}, ObjBody body rest →
      ObjBodyToJV bs body rest → VToJV bs (.openBrace :: body) rest := by
    intro body rest _hb hb toks hks hsp
    rcases exists_cons_of_tapeKinds_eq hks with ⟨o, bodyToks, rfl, hok, hksBody⟩
    obtain ⟨_, hspBody⟩ := SpellsAll.of_cons hsp
    rcases hb bodyToks hksBody hspBody with ⟨rt, ms, hjb, hrt, hspRT⟩
    exact ⟨rt, .obj ms, JV.obj hok hjb, hrt, hspRT⟩
  have hArrLast : ∀ {v rest : List Json.Kind}, V v (.closeBracket :: rest) →
      VToJV bs v (.closeBracket :: rest) → ArrBodyToJV bs v rest := by
    intro v rest _hv hv toks hks hsp
    rcases hv toks hks hsp with ⟨rt, val, hjv, hrt, hspRT⟩
    rcases exists_cons_of_tapeKinds_eq hrt with ⟨c, restToks, rfl, hck, hrest⟩
    obtain ⟨_, hspRest⟩ := SpellsAll.of_cons hspRT
    exact ⟨restToks, [val], JArrBody.last hck hjv, hrest, hspRest⟩
  have hArrMore : ∀ {v body rest : List Json.Kind}, V v (.comma :: body) →
      ArrBody body rest → VToJV bs v (.comma :: body) → ArrBodyToJV bs body rest →
      ArrBodyToJV bs v rest := by
    intro v body rest _hv _hr hv hr toks hks hsp
    rcases hv toks hks hsp with ⟨rt, val, hjv, hrt, hspRT⟩
    rcases exists_cons_of_tapeKinds_eq hrt with ⟨cm, bodyToks, rfl, hcm, hbody⟩
    obtain ⟨_, hspBody⟩ := SpellsAll.of_cons hspRT
    rcases hr bodyToks hbody hspBody with ⟨rt2, vs, hjb, hrt2, hspRT2⟩
    exact ⟨rt2, val :: vs, JArrBody.more hcm hjv hjb, hrt2, hspRT2⟩
  have hMem : ∀ {v rest : List Json.Kind}, V v rest → VToJV bs v rest →
      MemberToJV bs (.string :: .colon :: v) rest := by
    intro v rest _hv hv toks hks hsp
    rcases exists_cons_of_tapeKinds_eq hks with ⟨k, t1, rfl, hk, hks1⟩
    rcases exists_cons_of_tapeKinds_eq hks1 with ⟨c, vToks, rfl, hck, hvks⟩
    obtain ⟨hspk, hsp1⟩ := SpellsAll.of_cons hsp
    obtain ⟨_, hspV⟩ := SpellsAll.of_cons hsp1
    rcases hv vToks hvks hspV with ⟨rt, val, hjv, hrt, hspRT⟩
    exact ⟨rt, (tokInner bs k, val), JMem.mk hspk hk rfl hck hjv, hrt, hspRT⟩
  have hObjLast : ∀ {m rest : List Json.Kind}, Member m (.closeBrace :: rest) →
      MemberToJV bs m (.closeBrace :: rest) → ObjBodyToJV bs m rest := by
    intro m rest _hm hm toks hks hsp
    rcases hm toks hks hsp with ⟨rt, mem, hjm, hrt, hspRT⟩
    rcases exists_cons_of_tapeKinds_eq hrt with ⟨c, restToks, rfl, hck, hrest⟩
    obtain ⟨_, hspRest⟩ := SpellsAll.of_cons hspRT
    exact ⟨restToks, [mem], JObjBody.last hck hjm, hrest, hspRest⟩
  have hObjMore : ∀ {m body rest : List Json.Kind}, Member m (.comma :: body) →
      ObjBody body rest → MemberToJV bs m (.comma :: body) → ObjBodyToJV bs body rest →
      ObjBodyToJV bs m rest := by
    intro m body rest _hm _hr hm hr toks hks hsp
    rcases hm toks hks hsp with ⟨rt, mem, hjm, hrt, hspRT⟩
    rcases exists_cons_of_tapeKinds_eq hrt with ⟨cm, bodyToks, rfl, hcm, hbody⟩
    obtain ⟨_, hspBody⟩ := SpellsAll.of_cons hspRT
    rcases hr bodyToks hbody hspBody with ⟨rt2, ms, hjb, hrt2, hspRT2⟩
    exact ⟨rt2, mem :: ms, JObjBody.more hcm hjm hjb, hrt2, hspRT2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ks rem hv
    exact V.rec
      (motive_1 := fun ks rem _ => VToJV bs ks rem)
      (motive_2 := fun ks rem _ => ArrBodyToJV bs ks rem)
      (motive_3 := fun ks rem _ => MemberToJV bs ks rem)
      (motive_4 := fun ks rem _ => ObjBodyToJV bs ks rem)
      hAtom hEmptyArr hEmptyObj hArr hObj hArrLast hArrMore hMem hObjLast hObjMore hv
  · intro ks rem ha
    exact ArrBody.rec
      (motive_1 := fun ks rem _ => VToJV bs ks rem)
      (motive_2 := fun ks rem _ => ArrBodyToJV bs ks rem)
      (motive_3 := fun ks rem _ => MemberToJV bs ks rem)
      (motive_4 := fun ks rem _ => ObjBodyToJV bs ks rem)
      hAtom hEmptyArr hEmptyObj hArr hObj hArrLast hArrMore hMem hObjLast hObjMore ha
  · intro ks rem hm
    exact Member.rec
      (motive_1 := fun ks rem _ => VToJV bs ks rem)
      (motive_2 := fun ks rem _ => ArrBodyToJV bs ks rem)
      (motive_3 := fun ks rem _ => MemberToJV bs ks rem)
      (motive_4 := fun ks rem _ => ObjBodyToJV bs ks rem)
      hAtom hEmptyArr hEmptyObj hArr hObj hArrLast hArrMore hMem hObjLast hObjMore hm
  · intro ks rem ho
    exact ObjBody.rec
      (motive_1 := fun ks rem _ => VToJV bs ks rem)
      (motive_2 := fun ks rem _ => ArrBodyToJV bs ks rem)
      (motive_3 := fun ks rem _ => MemberToJV bs ks rem)
      (motive_4 := fun ks rem _ => ObjBodyToJV bs ks rem)
      hAtom hEmptyArr hEmptyObj hArr hObj hArrLast hArrMore hMem hObjLast hObjMore ho

/-! ## F1 — The value relation is the structural relation -/

theorem JV_iff_V (d : Doc) (hsp : ToksSpell d) :
    (∃ v, JV d.bytes d.toks [] v) ↔ StructValid (tapeKinds d.toks) := by
  constructor
  · rintro ⟨v, hv⟩
    exact JV_to_V hv
  · intro hsv
    have hvjv :=
      (V_to_JV_bodies (bs := d.bytes)).1 (tapeKinds d.toks) [] hsv
    simp only [VToJV] at hvjv
    rcases hvjv d.toks rfl hsp.1 with ⟨rt, v, hjv, hrt, _⟩
    have hrtnil : rt = [] := by
      cases rt with
      | nil => rfl
      | cons tk tks => simp [tapeKinds] at hrt
    subst hrtnil
    exact ⟨v, hjv⟩

/-! ## F2 — The capped machine accepts exactly a value within the depth cap -/

theorem drive_accept_iff_full (cap : Nat) (hcap : 1 ≤ cap) (d : Doc) (hsp : ToksSpell d) :
    (drive cap [.docValue] (tapeKinds d.toks) = some [.docDone]) ↔
      (∃ v, JV d.bytes d.toks [] v ∧ depth (tapeKinds d.toks) < cap) := by
  rw [drive_accept_iff cap hcap]
  constructor
  · rintro ⟨hvalid, hdepth⟩
    obtain ⟨v, hjv⟩ := (JV_iff_V d hsp).2 hvalid
    exact ⟨v, hjv, hdepth⟩
  · rintro ⟨v, hjv, hdepth⟩
    exact ⟨(JV_iff_V d hsp).1 ⟨v, hjv⟩, hdepth⟩

/-! ## Canonical spelling -/

/-- The fourteen premises of the four spelling motives, one per constructor of the value block.
Each takes the constructor's arguments and the induction hypotheses of its recursive premises and
returns the corresponding spelling equation. -/
theorem spellPrem_null {tk : Json.Token} {rest : List Json.Token}
    (hk : tk.kind = .null) :
    tapeKinds (tk :: rest) = [.null] ++ tapeKinds rest := by
  simp [tapeKinds, hk]

theorem spellPrem_boolTrue {tk : Json.Token} {rest : List Json.Token}
    (hk : tk.kind = .boolTrue) :
    tapeKinds (tk :: rest) = [.boolTrue] ++ tapeKinds rest := by
  simp [tapeKinds, hk]

theorem spellPrem_boolFalse {tk : Json.Token} {rest : List Json.Token}
    (hk : tk.kind = .boolFalse) :
    tapeKinds (tk :: rest) = [.boolFalse] ++ tapeKinds rest := by
  simp [tapeKinds, hk]

theorem spellPrem_num {bs : Json.Bytes} {tk : Json.Token} {rest : List Json.Token}
    {numbs : Json.Bytes} (_h : TokSpell bs tk) (hk : tk.kind = .number)
    (_hn : numbs = tokSpan bs tk) :
    tapeKinds (tk :: rest) = [.number] ++ tapeKinds rest := by
  simp [tapeKinds, hk]

theorem spellPrem_str {bs : Json.Bytes} {tk : Json.Token} {rest : List Json.Token}
    {s : Json.Bytes} (_h : TokSpell bs tk) (hk : tk.kind = .string)
    (_hs : s = tokInner bs tk) :
    tapeKinds (tk :: rest) = [.string] ++ tapeKinds rest := by
  simp [tapeKinds, hk]

theorem spellPrem_emptyArr {o c : Json.Token} {rest : List Json.Token}
    (hok : o.kind = .openBracket) (hck : c.kind = .closeBracket) :
    tapeKinds (o :: c :: rest) = [.openBracket, .closeBracket] ++ tapeKinds rest := by
  simp [tapeKinds, hok, hck]

theorem spellPrem_emptyObj {o c : Json.Token} {rest : List Json.Token}
    (hok : o.kind = .openBrace) (hck : c.kind = .closeBrace) :
    tapeKinds (o :: c :: rest) = [.openBrace, .closeBrace] ++ tapeKinds rest := by
  simp [tapeKinds, hok, hck]

theorem spellPrem_arr {bs : Json.Bytes} {o : Json.Token} {body rest : List Json.Token}
    {vs : List JValue} (hok : o.kind = .openBracket) (_hb : JArrBody bs body vs rest)
    (ih : tapeKinds body = JArrKinds vs ++ [.closeBracket] ++ tapeKinds rest) :
    tapeKinds (o :: body) =
      [.openBracket] ++ JArrKinds vs ++ [.closeBracket] ++ tapeKinds rest := by
  simp only [tapeKinds] at ih
  simp [tapeKinds, hok, ih]

theorem spellPrem_obj {bs : Json.Bytes} {o : Json.Token} {body rest : List Json.Token}
    {ms : List (Json.Bytes × JValue)} (hok : o.kind = .openBrace)
    (_hb : JObjBody bs body ms rest)
    (ih : tapeKinds body = JObjKinds ms ++ [.closeBrace] ++ tapeKinds rest) :
    tapeKinds (o :: body) =
      [.openBrace] ++ JObjKinds ms ++ [.closeBrace] ++ tapeKinds rest := by
  simp only [tapeKinds] at ih
  simp [tapeKinds, hok, ih]

theorem spellPrem_arrLast {bs : Json.Bytes} {vToks : List Json.Token} {v : JValue}
    {c : Json.Token} {rest : List Json.Token} (hck : c.kind = .closeBracket)
    (_h : JV bs vToks (c :: rest) v)
    (ih : tapeKinds vToks = v.kinds ++ tapeKinds (c :: rest)) :
    tapeKinds vToks = JArrKinds [v] ++ [.closeBracket] ++ tapeKinds rest := by
  simp only [tapeKinds, List.map_cons, hck] at ih
  simp [tapeKinds, ih, JArrKinds]

theorem spellPrem_arrMore {bs : Json.Bytes} {vToks : List Json.Token} {v : JValue}
    {cm : Json.Token} {body : List Json.Token} {rest : List Json.Token} {vs : List JValue}
    (hck : cm.kind = .comma) (_h : JV bs vToks (cm :: body) v)
    (hr : JArrBody bs body vs rest)
    (ih : tapeKinds vToks = v.kinds ++ tapeKinds (cm :: body))
    (ihr : tapeKinds body = JArrKinds vs ++ [.closeBracket] ++ tapeKinds rest) :
    tapeKinds vToks = JArrKinds (v :: vs) ++ [.closeBracket] ++ tapeKinds rest := by
  cases hr <;> simp_all [tapeKinds, JArrKinds]

theorem spellPrem_memMk {bs : Json.Bytes} {k c : Json.Token} {vToks rest : List Json.Token}
    {key : Json.Bytes} {val : JValue} (_hsp : TokSpell bs k) (hk : k.kind = .string)
    (_hkey : key = tokInner bs k) (hck : c.kind = .colon) (_h : JV bs vToks rest val)
    (ih : tapeKinds vToks = val.kinds ++ tapeKinds rest) :
    tapeKinds (k :: c :: vToks) =
      [.string, .colon] ++ (key, val).2.kinds ++ tapeKinds rest := by
  simp only [tapeKinds] at ih
  simp [tapeKinds, hk, hck, ih]

theorem spellPrem_objLast {bs : Json.Bytes} {mToks rest : List Json.Token}
    {m : Json.Bytes × JValue} {c : Json.Token} (hck : c.kind = .closeBrace)
    (_h : JMem bs mToks (c :: rest) m)
    (ih : tapeKinds mToks = [.string, .colon] ++ m.2.kinds ++ tapeKinds (c :: rest)) :
    tapeKinds mToks = JObjKinds [m] ++ [.closeBrace] ++ tapeKinds rest := by
  simp only [tapeKinds, List.map_cons, hck] at ih
  simp [tapeKinds, ih, JObjKinds]

theorem spellPrem_objMore {bs : Json.Bytes} {mToks rest : List Json.Token}
    {m : Json.Bytes × JValue} {cm : Json.Token} {body : List Json.Token}
    {ms : List (Json.Bytes × JValue)} (hck : cm.kind = .comma)
    (_h : JMem bs mToks (cm :: body) m) (hr : JObjBody bs body ms rest)
    (ih : tapeKinds mToks = [.string, .colon] ++ m.2.kinds ++ tapeKinds (cm :: body))
    (ihr : tapeKinds body = JObjKinds ms ++ [.closeBrace] ++ tapeKinds rest) :
    tapeKinds mToks = JObjKinds (m :: ms) ++ [.closeBrace] ++ tapeKinds rest := by
  cases hr <;> simp_all [tapeKinds, JObjKinds]

/-- A value's token list spells its canonical kind stream followed by the suffix after it. -/
theorem JV_spell {bs : Json.Bytes} {ks rem : List Json.Token} {v : JValue}
    (h : JV bs ks rem v) : tapeKinds ks = v.kinds ++ tapeKinds rem :=
  JV.rec
    (motive_1 := fun ks rem v _ => tapeKinds ks = v.kinds ++ tapeKinds rem)
    (motive_2 := fun ks vs rem _ =>
      tapeKinds ks = JArrKinds vs ++ [.closeBracket] ++ tapeKinds rem)
    (motive_3 := fun ks rem m _ =>
      tapeKinds ks = [.string, .colon] ++ m.2.kinds ++ tapeKinds rem)
    (motive_4 := fun ks ms rem _ =>
      tapeKinds ks = JObjKinds ms ++ [.closeBrace] ++ tapeKinds rem)
    spellPrem_null spellPrem_boolTrue spellPrem_boolFalse spellPrem_num spellPrem_str
    spellPrem_emptyArr spellPrem_emptyObj spellPrem_arr spellPrem_obj
    spellPrem_arrLast spellPrem_arrMore spellPrem_memMk spellPrem_objLast spellPrem_objMore
    h

/-- An array body's token list spells the element stream, the closing bracket and the suffix. -/
theorem JArrBody_spell {bs : Json.Bytes} {ks : List Json.Token} {vs : List JValue}
    {rem : List Json.Token} (h : JArrBody bs ks vs rem) :
    tapeKinds ks = JArrKinds vs ++ [.closeBracket] ++ tapeKinds rem :=
  JArrBody.rec
    (motive_1 := fun ks rem v _ => tapeKinds ks = v.kinds ++ tapeKinds rem)
    (motive_2 := fun ks vs rem _ =>
      tapeKinds ks = JArrKinds vs ++ [.closeBracket] ++ tapeKinds rem)
    (motive_3 := fun ks rem m _ =>
      tapeKinds ks = [.string, .colon] ++ m.2.kinds ++ tapeKinds rem)
    (motive_4 := fun ks ms rem _ =>
      tapeKinds ks = JObjKinds ms ++ [.closeBrace] ++ tapeKinds rem)
    spellPrem_null spellPrem_boolTrue spellPrem_boolFalse spellPrem_num spellPrem_str
    spellPrem_emptyArr spellPrem_emptyObj spellPrem_arr spellPrem_obj
    spellPrem_arrLast spellPrem_arrMore spellPrem_memMk spellPrem_objLast spellPrem_objMore
    h

/-- An object member's token list spells the key, the colon, the value and the suffix. -/
theorem JMem_spell {bs : Json.Bytes} {ks rem : List Json.Token} {m : Json.Bytes × JValue}
    (h : JMem bs ks rem m) :
    tapeKinds ks = [.string, .colon] ++ m.2.kinds ++ tapeKinds rem :=
  JMem.rec
    (motive_1 := fun ks rem v _ => tapeKinds ks = v.kinds ++ tapeKinds rem)
    (motive_2 := fun ks vs rem _ =>
      tapeKinds ks = JArrKinds vs ++ [.closeBracket] ++ tapeKinds rem)
    (motive_3 := fun ks rem m _ =>
      tapeKinds ks = [.string, .colon] ++ m.2.kinds ++ tapeKinds rem)
    (motive_4 := fun ks ms rem _ =>
      tapeKinds ks = JObjKinds ms ++ [.closeBrace] ++ tapeKinds rem)
    spellPrem_null spellPrem_boolTrue spellPrem_boolFalse spellPrem_num spellPrem_str
    spellPrem_emptyArr spellPrem_emptyObj spellPrem_arr spellPrem_obj
    spellPrem_arrLast spellPrem_arrMore spellPrem_memMk spellPrem_objLast spellPrem_objMore
    h

/-- An object body's token list spells the member stream, the closing brace and the suffix. -/
theorem JObjBody_spell {bs : Json.Bytes} {ks : List Json.Token}
    {ms : List (Json.Bytes × JValue)} {rem : List Json.Token}
    (h : JObjBody bs ks ms rem) :
    tapeKinds ks = JObjKinds ms ++ [.closeBrace] ++ tapeKinds rem :=
  JObjBody.rec
    (motive_1 := fun ks rem v _ => tapeKinds ks = v.kinds ++ tapeKinds rem)
    (motive_2 := fun ks vs rem _ =>
      tapeKinds ks = JArrKinds vs ++ [.closeBracket] ++ tapeKinds rem)
    (motive_3 := fun ks rem m _ =>
      tapeKinds ks = [.string, .colon] ++ m.2.kinds ++ tapeKinds rem)
    (motive_4 := fun ks ms rem _ =>
      tapeKinds ks = JObjKinds ms ++ [.closeBrace] ++ tapeKinds rem)
    spellPrem_null spellPrem_boolTrue spellPrem_boolFalse spellPrem_num spellPrem_str
    spellPrem_emptyArr spellPrem_emptyObj spellPrem_arr spellPrem_obj
    spellPrem_arrLast spellPrem_arrMore spellPrem_memMk spellPrem_objLast spellPrem_objMore
    h

/-! ## F3 — A value's token count is the tape's token count -/

theorem tokenCount_eq {bs : Json.Bytes} {toks : List Json.Token} {v : JValue}
    (h : JV bs toks [] v) : toks.length = v.tokenCount := by
  have hk : toks.length = (v.kinds ++ tapeKinds ([] : List Json.Token)).length := by
    simpa [tapeKinds, List.length_map] using congrArg List.length (JV_spell h)
  rw [hk]
  simp [JValue.tokenCount, tapeKinds]

/-! ## F4 — A value's depth is the tape's depth -/

theorem depth_eq {bs : Json.Bytes} {toks : List Json.Token} {v : JValue}
    (h : JV bs toks [] v) : depth (tapeKinds toks) = v.depth := by
  rw [JV_spell h]
  simp only [tapeKinds, List.map_nil, List.append_nil]
  rfl

/-! ## The observation's run and branches -/

/-- Cap-free acceptance is exactly structural validity: the uncapped machine accepts a kind
list exactly when the structural relation does. -/
theorem driveInf_accept_iff (ks : List Json.Kind) :
    driveInf [.docValue] ks = some [.docDone] ↔ StructValid ks := by
  constructor
  · intro h
    have hcap : 1 ≤ max 1 (runMaxInf [.docValue] ks) := Nat.le_max_left _ _
    have hmax : runMaxInf [.docValue] ks ≤ max 1 (runMaxInf [.docValue] ks) :=
      Nat.le_max_right _ _
    exact ((drive_accept_iff (max 1 (runMaxInf [.docValue] ks)) hcap ks).1
      (inf_to_drive _ _ _ hmax h)).1
  · intro hsv
    have hcap : 1 ≤ depth ks + 1 := by omega
    exact drive_to_inf _ _ _
      ((drive_accept_iff (depth ks + 1) hcap ks).2 ⟨hsv, Nat.lt_succ_self _⟩)

/-- A complete `consume` run is a successful `drive`: when the instrumented machine consumed
every token, the semantic machine's run returns the stack it stopped on. -/
theorem drive_eq_of_consume (cap : Nat) (stk stk' : List GState) (toks : List Json.Token)
    (i : Nat) (h : consume cap stk toks i = (i + toks.length, stk')) :
    drive cap stk (tapeKinds toks) = some stk' := by
  induction toks generalizing stk i with
  | nil =>
      simp only [consume, List.length_nil, Nat.add_zero, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp [tapeKinds, drive]
  | cons tk tks ih =>
      cases hs : stepStk cap stk tk.kind with
      | none =>
          exfalso
          simp only [consume, hs, Prod.mk.injEq, List.length_cons] at h
          obtain ⟨hi, -⟩ := h
          omega
      | some stk1 =>
          simp only [consume, hs] at h
          have hlen : i + (tk :: tks).length = (i + 1) + tks.length := by
            rw [List.length_cons]; omega
          rw [hlen] at h
          simp [tapeKinds, drive, hs]
          exact ih stk1 (i + 1) h

/-- A successful `drive` is a complete `consume` run. -/
theorem consume_eq_of_drive (cap : Nat) (stk : List GState) (toks : List Json.Token) (i : Nat)
    {stk' : List GState} (h : drive cap stk (tapeKinds toks) = some stk') :
    consume cap stk toks i = (i + toks.length, stk') := by
  induction toks generalizing stk i with
  | nil =>
      have hs : stk = stk' := by simpa [tapeKinds, drive] using h
      subst hs
      simp [consume]
  | cons tk tks ih =>
      cases hs : stepStk cap stk tk.kind with
      | none =>
          simp [tapeKinds, drive, hs] at h
      | some stk1 =>
          have h1 : drive cap stk1 (tapeKinds tks) = some stk' := by
            simpa [tapeKinds, drive, hs] using h
          have ih' := ih stk1 (i + 1) h1
          have hlen : i + (tk :: tks).length = (i + 1) + tks.length := by
            rw [List.length_cons]; omega
          simp only [consume, hs]
          rw [hlen]
          exact ih'

/-- An incomplete `consume` run is a refusing `drive`: when the instrumented machine did not
consume every token, the semantic machine's run refuses. -/
theorem drive_none_of_consume_lt (cap : Nat) (stk : List GState) (toks : List Json.Token)
    (i : Nat) (h : (consume cap stk toks i).1 < i + toks.length) :
    drive cap stk (tapeKinds toks) = none := by
  induction toks generalizing stk i with
  | nil =>
      simp only [consume, List.length_nil, Nat.add_zero] at h
      exact absurd h (Nat.lt_irrefl i)
  | cons tk tks ih =>
      cases hs : stepStk cap stk tk.kind with
      | none => simp [tapeKinds, drive, hs]
      | some stk1 =>
          have h' : (consume cap stk1 tks (i + 1)).1 < (i + 1) + tks.length := by
            simp only [consume, hs] at h
            rw [List.length_cons] at h
            omega
          have ih' := ih stk1 (i + 1) h'
          simp [tapeKinds, drive, hs]
          exact ih'

/-! ### The instrumented run's first failure -/

/-- A capped `consume` run of a token list that stops before the end stops at
the first token whose capped step is `none`, on the stack reached by the
successful prefix. -/
theorem consume_eq_take_of_fail (cap : Nat) (stk : List GState) (toks : List Json.Token) :
    ∀ (k : Nat) (stk' : List GState) (tk : Json.Token),
      toks.get? k = some tk →
      drive cap stk (tapeKinds (toks.take k)) = some stk' →
      stepStk cap stk' tk.kind = none →
      consume cap stk toks 0 = (k, stk') := by
  have key : ∀ (toks : List Json.Token) (stk : List GState) (i : Nat)
      (k : Nat) (stk' : List GState) (tk : Json.Token),
      toks.get? k = some tk →
      drive cap stk (tapeKinds (toks.take k)) = some stk' →
      stepStk cap stk' tk.kind = none →
      consume cap stk toks i = (i + k, stk') := by
    intro toks
    induction toks with
    | nil =>
        intro stk i k stk' tk hget _ _
        simp [List.get?] at hget
    | cons t ts ih =>
        intro stk i k stk' tk hget hdrive hfail
        cases k with
        | zero =>
            have ht : t = tk := by simpa [List.get?] using hget
            subst ht
            simp only [List.take_zero, tapeKinds, List.map_nil, drive] at hdrive
            have hstk : stk = stk' := by injection hdrive
            subst hstk
            simp [consume, hfail]
        | succ k' =>
            have hget' : ts.get? k' = some tk := by
              simpa [List.get?] using hget
            have htake : (t :: ts).take (k' + 1) = t :: ts.take k' := rfl
            have hdrive' : drive cap stk (t.kind :: tapeKinds (ts.take k')) =
                some stk' := by
              simpa [htake, tapeKinds] using hdrive
            cases hs : stepStk cap stk t.kind with
            | none => simp [drive, hs] at hdrive'
            | some stk1 =>
                have hrest : drive cap stk1 (tapeKinds (ts.take k')) = some stk' := by
                  simpa [drive, hs] using hdrive'
                have ih' := ih stk1 (i + 1) k' stk' tk hget' hrest hfail
                simp only [consume, hs]
                simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih'
  intro k stk' tk hget hdrive hfail
  simpa using key toks stk 0 k stk' tk hget hdrive hfail

/-! ### The observation's branches -/

/-- The observation's `inputTooLong` branch. -/
theorem observe_eq_inputTooLong {l : Limits} {d : Doc}
    (h1 : l.maxInput < d.bytes.length) :
    observe l d = ({ status := .inputTooLong, refusal := some (refusalOf .inputTooLong l.maxInput), tokens := [] } : Json.Observation) := by
  simp [observe, h1]

/-- The observation's `outOfCapacity` branch. -/
theorem observe_eq_outOfCapacity {l : Limits} {d : Doc}
    (h1 : ¬ l.maxInput < d.bytes.length) (h2 : l.maxTokens < d.toks.length) :
    observe l d = ({ status := .outOfCapacity, refusal := some (refusalOf .outOfCapacity (tokenStartAt d.toks l.maxTokens)), tokens := [] } : Json.Observation) := by
  simp [observe, h1, h2]

/-- The observation's `.ok` branch: every limit holds and the run stops on `docDone`. -/
theorem observe_eq_ok {l : Limits} {d : Doc}
    (h1 : ¬ l.maxInput < d.bytes.length) (h2 : ¬ l.maxTokens < d.toks.length)
    (h3 : (docRun l d).1 = d.toks.length) (h4 : (docRun l d).2 = [.docDone]) :
    observe l d = ({ status := .ok, refusal := none, tokens := d.toks } : Json.Observation) := by
  simp [observe, h1, h2, h3, h4]

/-- The observation's first `.invalid` branch: every token was consumed but the run does not
stop on `docDone`. -/
theorem observe_eq_invalid_done {l : Limits} {d : Doc}
    (h1 : ¬ l.maxInput < d.bytes.length) (h2 : ¬ l.maxTokens < d.toks.length)
    (h3 : (docRun l d).1 = d.toks.length) (h4 : ¬ (docRun l d).2 = [.docDone]) :
    observe l d = ({ status := .invalid, refusal := some (refusalOf .invalid d.bytes.length), tokens := [] } : Json.Observation) := by
  simp [observe, h1, h2, h3, h4]

/-- The observation's `depthExceeded` branch: the capped run stopped short but the cap-free
machine accepts. -/
theorem observe_eq_depthExceeded {l : Limits} {d : Doc}
    (h1 : ¬ l.maxInput < d.bytes.length) (h2 : ¬ l.maxTokens < d.toks.length)
    (h3 : ¬ (docRun l d).1 = d.toks.length)
    (h5 : driveInf [.docValue] (tapeKinds d.toks) = some [.docDone]) :
    observe l d = ({ status := .depthExceeded, refusal := some (refusalOf .depthExceeded (tokenStartAt d.toks (docRun l d).1)), tokens := [] } : Json.Observation) := by
  simp [observe, h1, h2, h3, h5]

/-- The observation's second `.invalid` branch: the capped run stopped short and the cap-free
machine refuses too. -/
theorem observe_eq_invalid_short {l : Limits} {d : Doc}
    (h1 : ¬ l.maxInput < d.bytes.length) (h2 : ¬ l.maxTokens < d.toks.length)
    (h3 : ¬ (docRun l d).1 = d.toks.length)
    (h5 : ¬ driveInf [.docValue] (tapeKinds d.toks) = some [.docDone]) :
    observe l d = ({ status := .invalid, refusal := some (refusalOf .invalid (tokenStartAt d.toks (docRun l d).1)), tokens := [] } : Json.Observation) := by
  simp [observe, h1, h2, h3, h5]

/-! ## F5 — Acceptance is exactly a spelled, within-limits valid document -/

theorem observe_ok_sound (l : Limits) (d : Doc) :
    (observe l d).status = .ok →
      StructValid (tapeKinds d.toks) ∧ depth (tapeKinds d.toks) ≤ l.maxDepth ∧
      d.toks.length ≤ l.maxTokens ∧ d.bytes.length ≤ l.maxInput ∧
      (observe l d).tokens = d.toks := by
  intro hok
  have h1 : ¬ l.maxInput < d.bytes.length := by
    intro hc
    rw [observe_eq_inputTooLong hc] at hok
    simp at hok
  have h2 : ¬ l.maxTokens < d.toks.length := by
    intro hc
    rw [observe_eq_outOfCapacity h1 hc] at hok
    simp at hok
  have h3 : (docRun l d).1 = d.toks.length := by
    by_cases hne : (docRun l d).1 = d.toks.length
    · exact hne
    · exfalso
      by_cases h5 : driveInf [.docValue] (tapeKinds d.toks) = some [.docDone]
      · rw [observe_eq_depthExceeded h1 h2 hne h5] at hok
        simp at hok
      · rw [observe_eq_invalid_short h1 h2 hne h5] at hok
        simp at hok
  have h4 : (docRun l d).2 = [.docDone] := by
    by_cases hne : (docRun l d).2 = [.docDone]
    · exact hne
    · exfalso
      rw [observe_eq_invalid_done h1 h2 h3 hne] at hok
      simp at hok
  have hdr : consume (l.maxDepth + 1) [.docValue] d.toks 0 =
      (0 + d.toks.length, [.docDone]) := by
    have hp : docRun l d = (d.toks.length, [.docDone]) := by
      rw [Prod.ext_iff]
      exact ⟨h3, h4⟩
    simpa [docRun] using hp
  have hdrive : drive (l.maxDepth + 1) [.docValue] (tapeKinds d.toks) = some [.docDone] :=
    drive_eq_of_consume _ _ _ _ _ hdr
  have hacc := (drive_accept_iff (l.maxDepth + 1) (by omega) (tapeKinds d.toks)).1 hdrive
  refine ⟨hacc.1, by omega, by omega, by omega, ?_⟩
  rw [observe_eq_ok h1 h2 h3 h4]

theorem observe_ok_iff (l : Limits) (d : Doc) (hsp : ToksSpell d) :
    (observe l d).status = .ok ↔
      ∃ v, JV d.bytes d.toks [] v ∧ withinLimits l d.bytes v := by
  constructor
  · intro hok
    obtain ⟨hsv, hdepth, htok, hbytes, -⟩ := observe_ok_sound l d hok
    obtain ⟨v, hjv⟩ := (JV_iff_V d hsp).2 hsv
    refine ⟨v, hjv, hbytes, ?_, ?_⟩
    · rw [← depth_eq hjv]; exact hdepth
    · rw [← tokenCount_eq hjv]; exact htok
  · rintro ⟨v, hjv, hbytes, hdepth, htok⟩
    have h1 : ¬ l.maxInput < d.bytes.length := by omega
    have h2 : ¬ l.maxTokens < d.toks.length := by
      have ht := tokenCount_eq hjv
      omega
    have hcap : 1 ≤ l.maxDepth + 1 := by omega
    have hdcap : depth (tapeKinds d.toks) < l.maxDepth + 1 := by
      have hd := depth_eq hjv
      omega
    have hdrive := (drive_accept_iff_full (l.maxDepth + 1) hcap d hsp).2 ⟨v, hjv, hdcap⟩
    have hcons := consume_eq_of_drive _ _ _ 0 hdrive
    have hp : docRun l d = (0 + d.toks.length, [.docDone]) := by
      simpa [docRun] using hcons
    have h3 : (docRun l d).1 = d.toks.length := by
      simpa using congrArg Prod.fst hp
    have h4 : (docRun l d).2 = [.docDone] := by
      simpa using congrArg Prod.snd hp
    rw [observe_eq_ok h1 h2 h3 h4]

/-! ## F6 — A syntax refusal proves no value -/

theorem observe_invalid_no_value (l : Limits) (d : Doc) :
    (observe l d).status = .invalid → ¬ ∃ v, ValidDocument d v := by
  intro hinv
  have h1 : ¬ l.maxInput < d.bytes.length := by
    intro hc
    rw [observe_eq_inputTooLong hc] at hinv
    simp at hinv
  have h2 : ¬ l.maxTokens < d.toks.length := by
    intro hc
    rw [observe_eq_outOfCapacity h1 hc] at hinv
    simp at hinv
  rintro ⟨v, hsp, hjv⟩
  have hsv : StructValid (tapeKinds d.toks) := JV_to_V hjv
  have hinf : driveInf [.docValue] (tapeKinds d.toks) = some [.docDone] :=
    (driveInf_accept_iff _).2 hsv
  by_cases h3 : (docRun l d).1 = d.toks.length
  · by_cases h4 : (docRun l d).2 = [.docDone]
    · rw [observe_eq_ok h1 h2 h3 h4] at hinv
      simp at hinv
    · have hdr : consume (l.maxDepth + 1) [.docValue] d.toks 0 =
          (0 + d.toks.length, (docRun l d).2) := by
        have hp : docRun l d = (d.toks.length, (docRun l d).2) := by
          rw [Prod.ext_iff]
          exact ⟨h3, rfl⟩
        simpa [docRun] using hp
      have hdrive := drive_eq_of_consume _ _ _ _ _ hdr
      have hinf' : driveInf [.docValue] (tapeKinds d.toks) = some (docRun l d).2 :=
        drive_to_inf _ _ _ hdrive
      rw [hinf] at hinf'
      simp only [Option.some.injEq] at hinf'
      exact h4 hinf'.symm
  · by_cases h5 : driveInf [.docValue] (tapeKinds d.toks) = some [.docDone]
    · rw [observe_eq_depthExceeded h1 h2 h3 h5] at hinv
      simp at hinv
    · exact h5 hinf

/-! ## Limits and offsets -/

/-- A `consume` run never advances its index past the end of the token list. -/
theorem consume_fst_le (cap : Nat) (stk : List GState) (toks : List Json.Token) (i : Nat) :
    (consume cap stk toks i).1 ≤ i + toks.length := by
  induction toks generalizing stk i with
  | nil => simp [consume]
  | cons tk tks ih =>
      cases hs : stepStk cap stk tk.kind with
      | none =>
          simp only [consume, hs]
          simp only [List.length_cons]
          omega
      | some stk1 =>
          simp only [consume, hs]
          have h := ih stk1 (i + 1)
          rw [List.length_cons]
          omega

/-- The offset a refusal carries is the offset its status was given. -/
theorem refusalOf_offset (st : Json.Status) (off : Nat) : (refusalOf st off).offset = off := by
  simp [refusalOf]

/-- The start offset of a token inside the tape lies within the input bytes. -/
theorem tokenStartAt_le_bytes (d : Doc) (hsp : ToksSpell d) {k : Nat}
    (hk : k < d.toks.length) : tokenStartAt d.toks k ≤ d.bytes.length := by
  obtain ⟨tk, hget⟩ : ∃ tk, d.toks.get? k = some tk := by
    refine ⟨d.toks[k]'hk, ?_⟩
    simp only [List.get?]
    exact List.getElem?_eq_some_iff.mpr ⟨hk, rfl⟩
  have hmem : tk ∈ d.toks := List.mem_of_getElem? (by simpa [List.get?] using hget)
  have hspk : TokSpell d.bytes tk := hsp.1 tk hmem
  have hstop : tk.stop ≤ d.bytes.length := hsp.2.2.2 tk hmem
  have hstart : tk.start ≤ tk.stop := hspk.2.2.1
  have hoff : tokenStartAt d.toks k = tk.start := by
    simp [tokenStartAt, hget]
  rw [hoff]
  omega

/-! ## F7 — Each limit status is the reference's own, with its precedence -/

theorem observe_inputTooLong_iff (l : Limits) (d : Doc) :
    (observe l d).status = .inputTooLong ↔ l.maxInput < d.bytes.length := by
  constructor
  · intro h
    by_cases h1 : l.maxInput < d.bytes.length
    · exact h1
    · exfalso
      by_cases h2 : l.maxTokens < d.toks.length
      · rw [observe_eq_outOfCapacity h1 h2] at h
        simp at h
      · by_cases h3 : (docRun l d).1 = d.toks.length
        · by_cases h4 : (docRun l d).2 = [.docDone]
          · rw [observe_eq_ok h1 h2 h3 h4] at h
            simp at h
          · rw [observe_eq_invalid_done h1 h2 h3 h4] at h
            simp at h
        · by_cases h5 : driveInf [.docValue] (tapeKinds d.toks) = some [.docDone]
          · rw [observe_eq_depthExceeded h1 h2 h3 h5] at h
            simp at h
          · rw [observe_eq_invalid_short h1 h2 h3 h5] at h
            simp at h
  · intro h
    rw [observe_eq_inputTooLong h]

theorem observe_outOfCapacity_iff (l : Limits) (d : Doc) :
    (observe l d).status = .outOfCapacity ↔
      d.bytes.length ≤ l.maxInput ∧ l.maxTokens < d.toks.length := by
  constructor
  · intro h
    have h1 : ¬ l.maxInput < d.bytes.length := by
      intro hc
      rw [observe_eq_inputTooLong hc] at h
      simp at h
    refine ⟨by omega, ?_⟩
    by_cases h2 : l.maxTokens < d.toks.length
    · exact h2
    · exfalso
      by_cases h3 : (docRun l d).1 = d.toks.length
      · by_cases h4 : (docRun l d).2 = [.docDone]
        · rw [observe_eq_ok h1 h2 h3 h4] at h
          simp at h
        · rw [observe_eq_invalid_done h1 h2 h3 h4] at h
          simp at h
      · by_cases h5 : driveInf [.docValue] (tapeKinds d.toks) = some [.docDone]
        · rw [observe_eq_depthExceeded h1 h2 h3 h5] at h
          simp at h
        · rw [observe_eq_invalid_short h1 h2 h3 h5] at h
          simp at h
  · rintro ⟨hle, h2⟩
    rw [observe_eq_outOfCapacity (by omega) h2]

theorem observe_depthExceeded_iff (l : Limits) (d : Doc) :
    (observe l d).status = .depthExceeded ↔
      d.bytes.length ≤ l.maxInput ∧ d.toks.length ≤ l.maxTokens ∧
      StructValid (tapeKinds d.toks) ∧ l.maxDepth < depth (tapeKinds d.toks) := by
  constructor
  · intro h
    have h1 : ¬ l.maxInput < d.bytes.length := by
      intro hc
      rw [observe_eq_inputTooLong hc] at h
      simp at h
    have h2 : ¬ l.maxTokens < d.toks.length := by
      intro hc
      rw [observe_eq_outOfCapacity h1 hc] at h
      simp at h
    have h3 : ¬ (docRun l d).1 = d.toks.length := by
      intro h3
      by_cases h4 : (docRun l d).2 = [.docDone]
      · rw [observe_eq_ok h1 h2 h3 h4] at h
        simp at h
      · rw [observe_eq_invalid_done h1 h2 h3 h4] at h
        simp at h
    have h5 : driveInf [.docValue] (tapeKinds d.toks) = some [.docDone] := by
      by_cases h5 : driveInf [.docValue] (tapeKinds d.toks) = some [.docDone]
      · exact h5
      · exfalso
        rw [observe_eq_invalid_short h1 h2 h3 h5] at h
        simp at h
    have hsv : StructValid (tapeKinds d.toks) := (driveInf_accept_iff _).1 h5
    have hconsle : (docRun l d).1 ≤ d.toks.length := by
      have := consume_fst_le (l.maxDepth + 1) [.docValue] d.toks 0
      simpa [docRun] using this
    have hlt : (consume (l.maxDepth + 1) [.docValue] d.toks 0).1 < 0 + d.toks.length := by
      have hne : (consume (l.maxDepth + 1) [.docValue] d.toks 0).1 ≠ d.toks.length := by
        simpa [docRun] using h3
      have hcl : (consume (l.maxDepth + 1) [.docValue] d.toks 0).1 ≤ d.toks.length := by
        simpa [docRun] using hconsle
      omega
    have hdrive : drive (l.maxDepth + 1) [.docValue] (tapeKinds d.toks) = none :=
      drive_none_of_consume_lt (l.maxDepth + 1) [.docValue] d.toks 0 hlt
    have hnd : ¬ (StructValid (tapeKinds d.toks) ∧
        depth (tapeKinds d.toks) < l.maxDepth + 1) :=
      not_valid_of_drive_none (cap := l.maxDepth + 1) (by omega) hdrive
    have hnotlt : ¬ depth (tapeKinds d.toks) < l.maxDepth + 1 :=
      fun hd => hnd ⟨hsv, hd⟩
    exact ⟨by omega, by omega, hsv, by omega⟩
  · rintro ⟨hle, htok, hsv, hdepth⟩
    have h1 : ¬ l.maxInput < d.bytes.length := by omega
    have h2 : ¬ l.maxTokens < d.toks.length := by omega
    have h3 : ¬ (docRun l d).1 = d.toks.length := by
      intro heq
      have hdr : consume (l.maxDepth + 1) [.docValue] d.toks 0 =
          (0 + d.toks.length, (docRun l d).2) := by
        have hp : docRun l d = (d.toks.length, (docRun l d).2) := by
          rw [Prod.ext_iff]
          exact ⟨heq, rfl⟩
        simpa [docRun] using hp
      have hdrive := drive_eq_of_consume _ _ _ _ _ hdr
      have hlt := drive_depth_lt_cap (l.maxDepth + 1) (by omega) (tapeKinds d.toks)
        (docRun l d).2 hdrive
      omega
    have h5 : driveInf [.docValue] (tapeKinds d.toks) = some [.docDone] :=
      (driveInf_accept_iff _).2 hsv
    rw [observe_eq_depthExceeded h1 h2 h3 h5]

theorem observe_depthExceeded_JV (l : Limits) (d : Doc) (hsp : ToksSpell d) :
    (observe l d).status = .depthExceeded ↔
      d.bytes.length ≤ l.maxInput ∧ d.toks.length ≤ l.maxTokens ∧
      (∃ v, JV d.bytes d.toks [] v) ∧ l.maxDepth < depth (tapeKinds d.toks) := by
  rw [observe_depthExceeded_iff]
  constructor
  · rintro ⟨h1, h2, hsv, h3⟩
    exact ⟨h1, h2, (JV_iff_V d hsp).2 hsv, h3⟩
  · rintro ⟨h1, h2, hv, h3⟩
    exact ⟨h1, h2, (JV_iff_V d hsp).1 hv, h3⟩

/-! ## F8 — Refusal offsets -/

theorem observe_offset_bounds (l : Limits) (d : Doc) (hsp : ToksSpell d)
    (h64 : d.bytes.length < 2 ^ 64) :
    ∀ r, (observe l d).refusal = some r → r.offset ≤ d.bytes.length ∧ r.offset < 2 ^ 64 := by
  intro r hr
  have hconsle : (docRun l d).1 ≤ d.toks.length := by
    have := consume_fst_le (l.maxDepth + 1) [.docValue] d.toks 0
    simpa [docRun] using this
  by_cases h1 : l.maxInput < d.bytes.length
  · rw [observe_eq_inputTooLong h1] at hr
    have hrr : r = refusalOf .inputTooLong l.maxInput := by
      simpa using hr.symm
    rw [hrr]
    simp only [refusalOf_offset]
    exact ⟨by omega, by omega⟩
  · by_cases h2 : l.maxTokens < d.toks.length
    · rw [observe_eq_outOfCapacity h1 h2] at hr
      have hrr : r = refusalOf .outOfCapacity (tokenStartAt d.toks l.maxTokens) := by
        simpa using hr.symm
      rw [hrr]
      simp only [refusalOf_offset]
      have hb := tokenStartAt_le_bytes d hsp h2
      exact ⟨hb, by omega⟩
    · by_cases h3 : (docRun l d).1 = d.toks.length
      · by_cases h4 : (docRun l d).2 = [.docDone]
        · rw [observe_eq_ok h1 h2 h3 h4] at hr
          simp at hr
        · rw [observe_eq_invalid_done h1 h2 h3 h4] at hr
          have hrr : r = refusalOf .invalid d.bytes.length := by
            simpa using hr.symm
          rw [hrr]
          simp only [refusalOf_offset]
          exact ⟨Nat.le_refl _, h64⟩
      · by_cases h5 : driveInf [.docValue] (tapeKinds d.toks) = some [.docDone]
        · rw [observe_eq_depthExceeded h1 h2 h3 h5] at hr
          have hrr : r = refusalOf .depthExceeded (tokenStartAt d.toks (docRun l d).1) := by
            simpa using hr.symm
          rw [hrr]
          simp only [refusalOf_offset]
          have hk : (docRun l d).1 < d.toks.length := by omega
          have hb := tokenStartAt_le_bytes d hsp hk
          exact ⟨hb, by omega⟩
        · rw [observe_eq_invalid_short h1 h2 h3 h5] at hr
          have hrr : r = refusalOf .invalid (tokenStartAt d.toks (docRun l d).1) := by
            simpa using hr.symm
          rw [hrr]
          simp only [refusalOf_offset]
          have hk : (docRun l d).1 < d.toks.length := by omega
          have hb := tokenStartAt_le_bytes d hsp hk
          exact ⟨hb, by omega⟩

theorem observe_offset_limit_positions (l : Limits) (d : Doc) :
    ((observe l d).status = .inputTooLong →
        ∃ r, (observe l d).refusal = some r ∧ r.offset = l.maxInput) ∧
    ((observe l d).status = .outOfCapacity →
        ∃ r, (observe l d).refusal = some r ∧ r.offset = tokenStartAt d.toks l.maxTokens) := by
  constructor
  · intro h
    have h1 := (observe_inputTooLong_iff l d).1 h
    refine ⟨refusalOf .inputTooLong l.maxInput, ?_, ?_⟩
    · simp [observe_eq_inputTooLong h1]
    · simp [refusalOf_offset]
  · intro h
    obtain ⟨hle, h2⟩ := (observe_outOfCapacity_iff l d).1 h
    refine ⟨refusalOf .outOfCapacity (tokenStartAt d.toks l.maxTokens), ?_, ?_⟩
    · simp [observe_eq_outOfCapacity (by omega) h2]
    · simp [refusalOf_offset]

theorem observe_offset_first_failure (l : Limits) (d : Doc) {r : Json.Refusal}
    (h : (observe l d).refusal = some r)
    (hst : (observe l d).status = .invalid ∨ (observe l d).status = .depthExceeded)
    (hin : d.bytes.length ≤ l.maxInput) (htok : d.toks.length ≤ l.maxTokens) :
    ((docRun l d).1 = d.toks.length ∧ r.offset = d.bytes.length ∧
        drive (l.maxDepth + 1) [.docValue] (tapeKinds d.toks) ≠ none) ∨
    (∃ k, k < d.toks.length ∧ (docRun l d).1 = k ∧ r.offset = tokenStartAt d.toks k ∧
        drive (l.maxDepth + 1) [.docValue] (tapeKinds d.toks) = none) := by
  have h1 : ¬ l.maxInput < d.bytes.length := by omega
  have h2 : ¬ l.maxTokens < d.toks.length := by omega
  have hconsle : (docRun l d).1 ≤ d.toks.length := by
    have := consume_fst_le (l.maxDepth + 1) [.docValue] d.toks 0
    simpa [docRun] using this
  by_cases h3 : (docRun l d).1 = d.toks.length
  · left
    have h4 : ¬ (docRun l d).2 = [.docDone] := by
      intro h4
      rw [observe_eq_ok h1 h2 h3 h4] at hst
      rcases hst with hs | hs <;> simp at hs
    rw [observe_eq_invalid_done h1 h2 h3 h4] at h
    have hrr : r = refusalOf .invalid d.bytes.length := by
      simpa using h.symm
    have hdr : consume (l.maxDepth + 1) [.docValue] d.toks 0 =
        (0 + d.toks.length, (docRun l d).2) := by
      have hp : docRun l d = (d.toks.length, (docRun l d).2) := by
        rw [Prod.ext_iff]
        exact ⟨h3, rfl⟩
      simpa [docRun] using hp
    have hdrive := drive_eq_of_consume _ _ _ _ _ hdr
    refine ⟨h3, ?_, ?_⟩
    · rw [hrr]
      simp only [refusalOf_offset]
    · rw [hdrive]
      simp
  · right
    have hk : (docRun l d).1 < d.toks.length := by omega
    have hdrive : drive (l.maxDepth + 1) [.docValue] (tapeKinds d.toks) = none :=
      drive_none_of_consume_lt (l.maxDepth + 1) [.docValue] d.toks 0 (by
        have hne : (consume (l.maxDepth + 1) [.docValue] d.toks 0).1 ≠ d.toks.length := by
          simpa [docRun] using h3
        have hcl : (consume (l.maxDepth + 1) [.docValue] d.toks 0).1 ≤ d.toks.length := by
          simpa [docRun] using hconsle
        omega)
    by_cases h5 : driveInf [.docValue] (tapeKinds d.toks) = some [.docDone]
    · rw [observe_eq_depthExceeded h1 h2 h3 h5] at h
      have hrr : r = refusalOf .depthExceeded (tokenStartAt d.toks (docRun l d).1) := by
        simpa using h.symm
      refine ⟨(docRun l d).1, hk, rfl, ?_, hdrive⟩
      rw [hrr]
      simp only [refusalOf_offset]
    · rw [observe_eq_invalid_short h1 h2 h3 h5] at h
      have hrr : r = refusalOf .invalid (tokenStartAt d.toks (docRun l d).1) := by
        simpa using h.symm
      refine ⟨(docRun l d).1, hk, rfl, ?_, hdrive⟩
      rw [hrr]
      simp only [refusalOf_offset]

/-! ## F9 — Total correctness of the observation -/

theorem observe_correct_complete (l : Limits) (d : Doc) (hsp : ToksSpell d) :
    ((observe l d).status = .ok →
        ∃ v, ValidDocument d v ∧ withinLimits l d.bytes v ∧ (observe l d).tokens = d.toks) ∧
    ((observe l d).status = .invalid → ¬ ∃ v, ValidDocument d v) ∧
    ((observe l d).status = .inputTooLong ↔ l.maxInput < d.bytes.length) ∧
    ((observe l d).status = .outOfCapacity ↔
        d.bytes.length ≤ l.maxInput ∧ l.maxTokens < d.toks.length) ∧
    ((observe l d).status = .depthExceeded ↔
        d.bytes.length ≤ l.maxInput ∧ d.toks.length ≤ l.maxTokens ∧
        (∃ v, JV d.bytes d.toks [] v) ∧ l.maxDepth < depth (tapeKinds d.toks)) ∧
    (∀ v, ValidDocument d v → withinLimits l d.bytes v → (observe l d).status = .ok) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hok
    obtain ⟨v, hjv, hlim⟩ := (observe_ok_iff l d hsp).1 hok
    obtain ⟨-, -, -, -, htok⟩ := observe_ok_sound l d hok
    exact ⟨v, ⟨hsp, hjv⟩, hlim, htok⟩
  · exact observe_invalid_no_value l d
  · exact observe_inputTooLong_iff l d
  · exact observe_outOfCapacity_iff l d
  · exact observe_depthExceeded_JV l d hsp
  · intro v hv hlim
    exact (observe_ok_iff l d hsp).2 ⟨v, hv.2, hlim⟩

/-! ## Witnesses -/

/-- W1: the four bytes `null` are one token spanning the whole buffer. -/
def w1Doc : Doc := ⟨[0x6E, 0x75, 0x6C, 0x6C], [{ kind := .null, start := 0, stop := 4 }]⟩

/-- W2: the two bytes `12` are one number token. -/
def w2Doc : Doc := ⟨[0x31, 0x32], [{ kind := .number, start := 0, stop := 2 }]⟩

/-- W3: `"a\n"` is one string token spanning the quotes. -/
def w3Doc : Doc := ⟨[0x22, 0x61, 0x5C, 0x6E, 0x22], [{ kind := .string, start := 0, stop := 5 }]⟩

theorem get?_some_lt_length {α : Type} {l : List α} {i : Nat} {c : α}
    (h : l.get? i = some c) : i < l.length :=
  (List.getElem?_eq_some_iff.mp (by simpa [List.get?] using h)).1

theorem toksSpell_single_at_zero (bs : Json.Bytes) (tk : Json.Token)
    (hsp : TokSpell bs tk) (hstart : tk.start = 0) (hstop : tk.stop = bs.length) :
    ToksSpell ⟨bs, [tk]⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    exact hsp
  · simp [SpansOrdered]
  · intro i c hget hcov
    have hi : i < bs.length := get?_some_lt_length hget
    exact absurd ⟨tk, by simp, by omega, by omega⟩ hcov
  · intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    show u.stop ≤ bs.length
    omega

theorem w1_tokspell : TokSpell w1Doc.bytes ⟨.null, 0, 4⟩ := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  show LitSpell w1Doc.bytes ⟨.null, 0, 4⟩ [0x6E, 0x75, 0x6C, 0x6C]
  constructor <;> decide

theorem w1_toksSpell : ToksSpell w1Doc :=
  toksSpell_single_at_zero w1Doc.bytes ⟨.null, 0, 4⟩ w1_tokspell (by decide) (by decide)

theorem w1_jv : JV w1Doc.bytes w1Doc.toks [] JValue.null :=
  JV.null (tk := ⟨.null, 0, 4⟩) (rest := []) rfl

theorem w1_valid : ValidDocument w1Doc JValue.null := ⟨w1_toksSpell, w1_jv⟩

theorem w1_observe_ok : (observe ⟨100, 100, 100⟩ w1Doc).status = Json.Status.ok := by
  decide

theorem w1_observe_tokens : (observe ⟨100, 100, 100⟩ w1Doc).tokens = w1Doc.toks := by
  decide

theorem w1_tokenCount : w1Doc.toks.length = 1 := by
  rw [tokenCount_eq w1_jv]
  rfl

theorem w1_depth : depth (tapeKinds w1Doc.toks) = 0 := by
  rw [depth_eq w1_jv]
  rfl

theorem w1_inputTooLong : (observe ⟨3, 100, 100⟩ w1Doc).status = Json.Status.inputTooLong := by
  decide

theorem w1_inputTooLong_offset :
    (observe ⟨3, 100, 100⟩ w1Doc).refusal = some (refusalOf .inputTooLong 3) := by
  decide

theorem w2_tokspell : TokSpell w2Doc.bytes ⟨.number, 0, 2⟩ := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  show NumberSpell w2Doc.bytes ⟨.number, 0, 2⟩
  simp [NumberSpell, tokSpan, w2Doc] <;> decide

theorem w2_toksSpell : ToksSpell w2Doc :=
  toksSpell_single_at_zero w2Doc.bytes ⟨.number, 0, 2⟩ w2_tokspell (by decide) (by decide)

theorem w2_jv : JV w2Doc.bytes w2Doc.toks [] (.num [0x31, 0x32]) := by
  refine JV.num w2_tokspell rfl ?_
  decide

theorem w2_valid : ValidDocument w2Doc (.num [0x31, 0x32]) := ⟨w2_toksSpell, w2_jv⟩

theorem w2_observe_ok : (observe ⟨100, 100, 100⟩ w2Doc).status = Json.Status.ok := by
  decide

theorem w2_observe_tokens : (observe ⟨100, 100, 100⟩ w2Doc).tokens = w2Doc.toks := by
  decide

theorem w2_tokenCount : w2Doc.toks.length = 1 := by
  rw [tokenCount_eq w2_jv]
  rfl

theorem w2_depth : depth (tapeKinds w2Doc.toks) = 0 := by
  rw [depth_eq w2_jv]
  rfl

theorem w3_tokspell : TokSpell w3Doc.bytes ⟨.string, 0, 5⟩ := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  show StringSpell w3Doc.bytes ⟨.string, 0, 5⟩
  constructor
  · decide
  · decide

theorem w3_toksSpell : ToksSpell w3Doc :=
  toksSpell_single_at_zero w3Doc.bytes ⟨.string, 0, 5⟩ w3_tokspell (by decide) (by decide)

theorem w3_jv : JV w3Doc.bytes w3Doc.toks [] (.str [0x61, 0x5C, 0x6E]) := by
  refine JV.str w3_tokspell rfl ?_
  decide

theorem w3_valid : ValidDocument w3Doc (.str [0x61, 0x5C, 0x6E]) := ⟨w3_toksSpell, w3_jv⟩

theorem w3_observe_ok : (observe ⟨100, 100, 100⟩ w3Doc).status = Json.Status.ok := by
  decide

theorem w3_observe_tokens : (observe ⟨100, 100, 100⟩ w3Doc).tokens = w3Doc.toks := by
  decide

theorem w3_tokenCount : w3Doc.toks.length = 1 := by
  rw [tokenCount_eq w3_jv]
  rfl

theorem w3_depth : depth (tapeKinds w3Doc.toks) = 0 := by
  rw [depth_eq w3_jv]
  rfl

#guard RfcNumber [0x31, 0x32] = true
#guard RfcNumber [0x30, 0x31] = false
#guard RfcNumber [0x2D, 0x31, 0x2E, 0x35, 0x65, 0x2D, 0x33] = true
#guard (observe ⟨100, 100, 100⟩ w1Doc).status = Json.Status.ok
#guard (observe ⟨3, 100, 100⟩ w1Doc).status = Json.Status.inputTooLong
#guard (observe ⟨100, 100, 100⟩ w2Doc).status = Json.Status.ok
#guard (observe ⟨100, 100, 100⟩ w3Doc).status = Json.Status.ok

/-! ## Container witnesses -/

/-- `GapWhitespace` for a three-token tape: every byte outside the three spans is whitespace.
The per-token coverage split is stated with decidable negations, so a concrete document's
instance is closed by `decide`. -/
theorem gapWhitespace_of_three {bs : Json.Bytes} {t1 t2 t3 : Json.Token}
    (h : ∀ i : Fin bs.length,
      ¬ (t1.start ≤ i.val ∧ i.val < t1.stop) →
      ¬ (t2.start ≤ i.val ∧ i.val < t2.stop) →
      ¬ (t3.start ≤ i.val ∧ i.val < t3.stop) →
      (bs[i.val] = 0x20 ∨ bs[i.val] = 0x09 ∨ bs[i.val] = 0x0A ∨ bs[i.val] = 0x0D)) :
    GapWhitespace bs [t1, t2, t3] := by
  intro i c hget hcov
  obtain ⟨hi, hval⟩ :=
    List.getElem?_eq_some_iff.mp (by simpa [List.get?] using hget)
  rw [← hval]
  show bs[i] = 0x20 ∨ bs[i] = 0x09 ∨ bs[i] = 0x0A ∨ bs[i] = 0x0D
  refine h ⟨i, hi⟩ ?_ ?_ ?_
  · intro h1
    exact hcov ⟨t1, by simp, h1⟩
  · intro h2
    exact hcov ⟨t2, by simp, h2⟩
  · intro h3
    exact hcov ⟨t3, by simp, h3⟩

/-- `GapWhitespace` for a five-token tape, as `gapWhitespace_of_three`. -/
theorem gapWhitespace_of_five {bs : Json.Bytes} {t1 t2 t3 t4 t5 : Json.Token}
    (h : ∀ i : Fin bs.length,
      ¬ (t1.start ≤ i.val ∧ i.val < t1.stop) →
      ¬ (t2.start ≤ i.val ∧ i.val < t2.stop) →
      ¬ (t3.start ≤ i.val ∧ i.val < t3.stop) →
      ¬ (t4.start ≤ i.val ∧ i.val < t4.stop) →
      ¬ (t5.start ≤ i.val ∧ i.val < t5.stop) →
      (bs[i.val] = 0x20 ∨ bs[i.val] = 0x09 ∨ bs[i.val] = 0x0A ∨ bs[i.val] = 0x0D)) :
    GapWhitespace bs [t1, t2, t3, t4, t5] := by
  intro i c hget hcov
  obtain ⟨hi, hval⟩ :=
    List.getElem?_eq_some_iff.mp (by simpa [List.get?] using hget)
  rw [← hval]
  show bs[i] = 0x20 ∨ bs[i] = 0x09 ∨ bs[i] = 0x0A ∨ bs[i] = 0x0D
  refine h ⟨i, hi⟩ ?_ ?_ ?_ ?_ ?_
  · intro h1
    exact hcov ⟨t1, by simp, h1⟩
  · intro h2
    exact hcov ⟨t2, by simp, h2⟩
  · intro h3
    exact hcov ⟨t3, by simp, h3⟩
  · intro h4
    exact hcov ⟨t4, by simp, h4⟩
  · intro h5
    exact hcov ⟨t5, by simp, h5⟩

/-- W4: `[ null ]`, with real whitespace gaps at bytes 1 and 6. -/
def w4Doc : Doc :=
  ⟨[0x5B, 0x20, 0x6E, 0x75, 0x6C, 0x6C, 0x20, 0x5D],
    [{ kind := .openBracket, start := 0, stop := 1 },
     { kind := .null, start := 2, stop := 6 },
     { kind := .closeBracket, start := 7, stop := 8 }]⟩

theorem w4_spellsAll : SpellsAll w4Doc.bytes w4Doc.toks := by
  show SpellsAll w4Doc.bytes [⟨.openBracket, 0, 1⟩, ⟨.null, 2, 6⟩, ⟨.closeBracket, 7, 8⟩]
  intro tk hu
  simp at hu
  rcases hu with rfl | rfl | rfl
  · refine ⟨by decide, by decide, by decide, ?_⟩
    show LitSpell w4Doc.bytes ⟨.openBracket, 0, 1⟩ [0x5B]
    constructor <;> decide
  · refine ⟨by decide, by decide, by decide, ?_⟩
    show LitSpell w4Doc.bytes ⟨.null, 2, 6⟩ [0x6E, 0x75, 0x6C, 0x6C]
    constructor <;> decide
  · refine ⟨by decide, by decide, by decide, ?_⟩
    show LitSpell w4Doc.bytes ⟨.closeBracket, 7, 8⟩ [0x5D]
    constructor <;> decide

theorem w4_toksSpell : ToksSpell w4Doc := by
  refine ⟨w4_spellsAll, ?_, ?_, ?_⟩
  · simp [SpansOrdered, w4Doc] <;> decide
  · show GapWhitespace w4Doc.bytes [⟨.openBracket, 0, 1⟩, ⟨.null, 2, 6⟩, ⟨.closeBracket, 7, 8⟩]
    exact gapWhitespace_of_three (by decide)
  · intro tk hu
    simp [w4Doc] at hu
    rcases hu with rfl | rfl | rfl <;> decide

theorem w4_jv : JV w4Doc.bytes w4Doc.toks [] (.arr [.null]) := by
  show JV w4Doc.bytes [⟨.openBracket, 0, 1⟩, ⟨.null, 2, 6⟩, ⟨.closeBracket, 7, 8⟩] [] (.arr [.null])
  refine JV.arr (o := ⟨.openBracket, 0, 1⟩) (body := [⟨.null, 2, 6⟩, ⟨.closeBracket, 7, 8⟩])
    (rest := []) (vs := [.null]) rfl ?_
  refine JArrBody.last (vToks := [⟨.null, 2, 6⟩, ⟨.closeBracket, 7, 8⟩]) (v := .null)
    (c := ⟨.closeBracket, 7, 8⟩) (rest := []) rfl ?_
  exact JV.null (tk := ⟨.null, 2, 6⟩) (rest := [⟨.closeBracket, 7, 8⟩]) rfl

theorem w4_valid : ValidDocument w4Doc (.arr [.null]) := ⟨w4_toksSpell, w4_jv⟩

theorem w4_observe_ok : (observe ⟨100, 100, 100⟩ w4Doc).status = Json.Status.ok := by
  decide

theorem w4_observe_tokens : (observe ⟨100, 100, 100⟩ w4Doc).tokens = w4Doc.toks := by
  decide

theorem w4_tokenCount : w4Doc.toks.length = 3 := by
  rw [tokenCount_eq w4_jv]
  rfl

theorem w4_depth : depth (tapeKinds w4Doc.toks) = 1 := by
  rw [depth_eq w4_jv]
  rfl

/-- W5: `[null,true]`, an array body with a comma. -/
def w5Doc : Doc :=
  ⟨[0x5B, 0x6E, 0x75, 0x6C, 0x6C, 0x2C, 0x74, 0x72, 0x75, 0x65, 0x5D],
    [{ kind := .openBracket, start := 0, stop := 1 },
     { kind := .null, start := 1, stop := 5 },
     { kind := .comma, start := 5, stop := 6 },
     { kind := .boolTrue, start := 6, stop := 10 },
     { kind := .closeBracket, start := 10, stop := 11 }]⟩

theorem w5_spellsAll : SpellsAll w5Doc.bytes w5Doc.toks := by
  show SpellsAll w5Doc.bytes
    [⟨.openBracket, 0, 1⟩, ⟨.null, 1, 5⟩, ⟨.comma, 5, 6⟩,
      ⟨.boolTrue, 6, 10⟩, ⟨.closeBracket, 10, 11⟩]
  intro tk hu
  simp at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, by decide, by decide, ?_⟩
    show LitSpell w5Doc.bytes ⟨.openBracket, 0, 1⟩ [0x5B]
    constructor <;> decide
  · refine ⟨by decide, by decide, by decide, ?_⟩
    show LitSpell w5Doc.bytes ⟨.null, 1, 5⟩ [0x6E, 0x75, 0x6C, 0x6C]
    constructor <;> decide
  · refine ⟨by decide, by decide, by decide, ?_⟩
    show LitSpell w5Doc.bytes ⟨.comma, 5, 6⟩ [0x2C]
    constructor <;> decide
  · refine ⟨by decide, by decide, by decide, ?_⟩
    show LitSpell w5Doc.bytes ⟨.boolTrue, 6, 10⟩ [0x74, 0x72, 0x75, 0x65]
    constructor <;> decide
  · refine ⟨by decide, by decide, by decide, ?_⟩
    show LitSpell w5Doc.bytes ⟨.closeBracket, 10, 11⟩ [0x5D]
    constructor <;> decide

theorem w5_toksSpell : ToksSpell w5Doc := by
  refine ⟨w5_spellsAll, ?_, ?_, ?_⟩
  · simp [SpansOrdered, w5Doc] <;> decide
  · show GapWhitespace w5Doc.bytes
      [⟨.openBracket, 0, 1⟩, ⟨.null, 1, 5⟩, ⟨.comma, 5, 6⟩,
        ⟨.boolTrue, 6, 10⟩, ⟨.closeBracket, 10, 11⟩]
    exact gapWhitespace_of_five (by decide)
  · intro tk hu
    simp [w5Doc] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> decide

theorem w5_jv : JV w5Doc.bytes w5Doc.toks [] (.arr [.null, .bool true]) := by
  show JV w5Doc.bytes
    [⟨.openBracket, 0, 1⟩, ⟨.null, 1, 5⟩, ⟨.comma, 5, 6⟩,
      ⟨.boolTrue, 6, 10⟩, ⟨.closeBracket, 10, 11⟩] [] (.arr [.null, .bool true])
  refine JV.arr (o := ⟨.openBracket, 0, 1⟩)
    (body := [⟨.null, 1, 5⟩, ⟨.comma, 5, 6⟩, ⟨.boolTrue, 6, 10⟩, ⟨.closeBracket, 10, 11⟩])
    (rest := []) (vs := [.null, .bool true]) rfl ?_
  refine JArrBody.more
    (vToks := [⟨.null, 1, 5⟩, ⟨.comma, 5, 6⟩, ⟨.boolTrue, 6, 10⟩, ⟨.closeBracket, 10, 11⟩])
    (v := .null) (cm := ⟨.comma, 5, 6⟩)
    (body := [⟨.boolTrue, 6, 10⟩, ⟨.closeBracket, 10, 11⟩]) (rest := []) (vs := [.bool true])
    rfl ?_ ?_
  · exact JV.null (tk := ⟨.null, 1, 5⟩)
      (rest := [⟨.comma, 5, 6⟩, ⟨.boolTrue, 6, 10⟩, ⟨.closeBracket, 10, 11⟩]) rfl
  · refine JArrBody.last (vToks := [⟨.boolTrue, 6, 10⟩, ⟨.closeBracket, 10, 11⟩])
      (v := .bool true) (c := ⟨.closeBracket, 10, 11⟩) (rest := []) rfl ?_
    exact JV.boolTrue (tk := ⟨.boolTrue, 6, 10⟩) (rest := [⟨.closeBracket, 10, 11⟩]) rfl

theorem w5_valid : ValidDocument w5Doc (.arr [.null, .bool true]) := ⟨w5_toksSpell, w5_jv⟩

theorem w5_observe_ok : (observe ⟨100, 100, 100⟩ w5Doc).status = Json.Status.ok := by
  decide

theorem w5_observe_tokens : (observe ⟨100, 100, 100⟩ w5Doc).tokens = w5Doc.toks := by
  decide

theorem w5_tokenCount : w5Doc.toks.length = 5 := by
  rw [tokenCount_eq w5_jv]
  rfl

theorem w5_depth : depth (tapeKinds w5Doc.toks) = 1 := by
  rw [depth_eq w5_jv]
  rfl

theorem w5_observe_outOfCapacity :
    (observe ⟨100, 100, 2⟩ w5Doc).status = Json.Status.outOfCapacity := by
  decide

theorem w5_outOfCapacity_offset :
    (observe ⟨100, 100, 2⟩ w5Doc).refusal = some (refusalOf .outOfCapacity 5) := by
  decide

/-- W6: `[[null]]`, nesting and the depth limit. -/
def w6Doc : Doc :=
  ⟨[0x5B, 0x5B, 0x6E, 0x75, 0x6C, 0x6C, 0x5D, 0x5D],
    [{ kind := .openBracket, start := 0, stop := 1 },
     { kind := .openBracket, start := 1, stop := 2 },
     { kind := .null, start := 2, stop := 6 },
     { kind := .closeBracket, start := 6, stop := 7 },
     { kind := .closeBracket, start := 7, stop := 8 }]⟩

theorem w6_spellsAll : SpellsAll w6Doc.bytes w6Doc.toks := by
  show SpellsAll w6Doc.bytes
    [⟨.openBracket, 0, 1⟩, ⟨.openBracket, 1, 2⟩, ⟨.null, 2, 6⟩,
      ⟨.closeBracket, 6, 7⟩, ⟨.closeBracket, 7, 8⟩]
  intro tk hu
  simp at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, by decide, by decide, ?_⟩
    show LitSpell w6Doc.bytes ⟨.openBracket, 0, 1⟩ [0x5B]
    constructor <;> decide
  · refine ⟨by decide, by decide, by decide, ?_⟩
    show LitSpell w6Doc.bytes ⟨.openBracket, 1, 2⟩ [0x5B]
    constructor <;> decide
  · refine ⟨by decide, by decide, by decide, ?_⟩
    show LitSpell w6Doc.bytes ⟨.null, 2, 6⟩ [0x6E, 0x75, 0x6C, 0x6C]
    constructor <;> decide
  · refine ⟨by decide, by decide, by decide, ?_⟩
    show LitSpell w6Doc.bytes ⟨.closeBracket, 6, 7⟩ [0x5D]
    constructor <;> decide
  · refine ⟨by decide, by decide, by decide, ?_⟩
    show LitSpell w6Doc.bytes ⟨.closeBracket, 7, 8⟩ [0x5D]
    constructor <;> decide

theorem w6_toksSpell : ToksSpell w6Doc := by
  refine ⟨w6_spellsAll, ?_, ?_, ?_⟩
  · simp [SpansOrdered, w6Doc] <;> decide
  · show GapWhitespace w6Doc.bytes
      [⟨.openBracket, 0, 1⟩, ⟨.openBracket, 1, 2⟩, ⟨.null, 2, 6⟩,
        ⟨.closeBracket, 6, 7⟩, ⟨.closeBracket, 7, 8⟩]
    exact gapWhitespace_of_five (by decide)
  · intro tk hu
    simp [w6Doc] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> decide

theorem w6_jv : JV w6Doc.bytes w6Doc.toks [] (.arr [.arr [.null]]) := by
  show JV w6Doc.bytes
    [⟨.openBracket, 0, 1⟩, ⟨.openBracket, 1, 2⟩, ⟨.null, 2, 6⟩,
      ⟨.closeBracket, 6, 7⟩, ⟨.closeBracket, 7, 8⟩] [] (.arr [.arr [.null]])
  refine JV.arr (o := ⟨.openBracket, 0, 1⟩)
    (body := [⟨.openBracket, 1, 2⟩, ⟨.null, 2, 6⟩, ⟨.closeBracket, 6, 7⟩,
      ⟨.closeBracket, 7, 8⟩]) (rest := []) (vs := [.arr [.null]]) rfl ?_
  refine JArrBody.last
    (vToks := [⟨.openBracket, 1, 2⟩, ⟨.null, 2, 6⟩, ⟨.closeBracket, 6, 7⟩,
      ⟨.closeBracket, 7, 8⟩]) (v := .arr [.null]) (c := ⟨.closeBracket, 7, 8⟩) (rest := []) rfl ?_
  refine JV.arr (o := ⟨.openBracket, 1, 2⟩)
    (body := [⟨.null, 2, 6⟩, ⟨.closeBracket, 6, 7⟩, ⟨.closeBracket, 7, 8⟩])
    (rest := [⟨.closeBracket, 7, 8⟩]) (vs := [.null]) rfl ?_
  refine JArrBody.last
    (vToks := [⟨.null, 2, 6⟩, ⟨.closeBracket, 6, 7⟩, ⟨.closeBracket, 7, 8⟩])
    (v := .null) (c := ⟨.closeBracket, 6, 7⟩) (rest := [⟨.closeBracket, 7, 8⟩]) rfl ?_
  exact JV.null (tk := ⟨.null, 2, 6⟩)
    (rest := [⟨.closeBracket, 6, 7⟩, ⟨.closeBracket, 7, 8⟩]) rfl

theorem w6_valid : ValidDocument w6Doc (.arr [.arr [.null]]) := ⟨w6_toksSpell, w6_jv⟩

theorem w6_observe_ok : (observe ⟨100, 100, 100⟩ w6Doc).status = Json.Status.ok := by
  decide

theorem w6_observe_tokens : (observe ⟨100, 100, 100⟩ w6Doc).tokens = w6Doc.toks := by
  decide

theorem w6_tokenCount : w6Doc.toks.length = 5 := by
  rw [tokenCount_eq w6_jv]
  rfl

theorem w6_depth : depth (tapeKinds w6Doc.toks) = 2 := by
  rw [depth_eq w6_jv]
  rfl

theorem w6_observe_depthExceeded :
    (observe ⟨100, 1, 100⟩ w6Doc).status = Json.Status.depthExceeded := by
  decide

theorem w6_depthExceeded_offset :
    (observe ⟨100, 1, 100⟩ w6Doc).refusal = some (refusalOf .depthExceeded 1) := by
  decide

theorem w6_drive_cap3 : drive 3 [.docValue] (tapeKinds w6Doc.toks) = some [.docDone] := by
  decide

theorem w6_drive_cap2 : drive 2 [.docValue] (tapeKinds w6Doc.toks) = none := by
  decide

/-- W7: `{"k":false}`, the object case. -/
def w7Doc : Doc :=
  ⟨[0x7B, 0x22, 0x6B, 0x22, 0x3A, 0x66, 0x61, 0x6C, 0x73, 0x65, 0x7D],
    [{ kind := .openBrace, start := 0, stop := 1 },
     { kind := .string, start := 1, stop := 4 },
     { kind := .colon, start := 4, stop := 5 },
     { kind := .boolFalse, start := 5, stop := 10 },
     { kind := .closeBrace, start := 10, stop := 11 }]⟩

theorem w7_tok_string : TokSpell w7Doc.bytes ⟨.string, 1, 4⟩ := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  show StringSpell w7Doc.bytes ⟨.string, 1, 4⟩
  constructor <;> decide

theorem w7_spellsAll : SpellsAll w7Doc.bytes w7Doc.toks := by
  show SpellsAll w7Doc.bytes
    [⟨.openBrace, 0, 1⟩, ⟨.string, 1, 4⟩, ⟨.colon, 4, 5⟩,
      ⟨.boolFalse, 5, 10⟩, ⟨.closeBrace, 10, 11⟩]
  intro tk hu
  simp at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, by decide, by decide, ?_⟩
    show LitSpell w7Doc.bytes ⟨.openBrace, 0, 1⟩ [0x7B]
    constructor <;> decide
  · exact w7_tok_string
  · refine ⟨by decide, by decide, by decide, ?_⟩
    show LitSpell w7Doc.bytes ⟨.colon, 4, 5⟩ [0x3A]
    constructor <;> decide
  · refine ⟨by decide, by decide, by decide, ?_⟩
    show LitSpell w7Doc.bytes ⟨.boolFalse, 5, 10⟩ [0x66, 0x61, 0x6C, 0x73, 0x65]
    constructor <;> decide
  · refine ⟨by decide, by decide, by decide, ?_⟩
    show LitSpell w7Doc.bytes ⟨.closeBrace, 10, 11⟩ [0x7D]
    constructor <;> decide

theorem w7_toksSpell : ToksSpell w7Doc := by
  refine ⟨w7_spellsAll, ?_, ?_, ?_⟩
  · simp [SpansOrdered, w7Doc] <;> decide
  · show GapWhitespace w7Doc.bytes
      [⟨.openBrace, 0, 1⟩, ⟨.string, 1, 4⟩, ⟨.colon, 4, 5⟩,
        ⟨.boolFalse, 5, 10⟩, ⟨.closeBrace, 10, 11⟩]
    exact gapWhitespace_of_five (by decide)
  · intro tk hu
    simp [w7Doc] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> decide

theorem w7_jv : JV w7Doc.bytes w7Doc.toks [] (.obj [([0x6B], .bool false)]) := by
  show JV w7Doc.bytes
    [⟨.openBrace, 0, 1⟩, ⟨.string, 1, 4⟩, ⟨.colon, 4, 5⟩,
      ⟨.boolFalse, 5, 10⟩, ⟨.closeBrace, 10, 11⟩] [] (.obj [([0x6B], .bool false)])
  refine JV.obj (o := ⟨.openBrace, 0, 1⟩)
    (body := [⟨.string, 1, 4⟩, ⟨.colon, 4, 5⟩, ⟨.boolFalse, 5, 10⟩,
      ⟨.closeBrace, 10, 11⟩]) (rest := []) (ms := [([0x6B], .bool false)]) rfl ?_
  refine JObjBody.last
    (mToks := [⟨.string, 1, 4⟩, ⟨.colon, 4, 5⟩, ⟨.boolFalse, 5, 10⟩,
      ⟨.closeBrace, 10, 11⟩]) (m := ([0x6B], .bool false)) (c := ⟨.closeBrace, 10, 11⟩)
    (rest := []) rfl ?_
  refine JMem.mk (k := ⟨.string, 1, 4⟩) (c := ⟨.colon, 4, 5⟩)
    (vToks := [⟨.boolFalse, 5, 10⟩, ⟨.closeBrace, 10, 11⟩])
    (rest := [⟨.closeBrace, 10, 11⟩]) (key := [0x6B]) (val := .bool false)
    w7_tok_string rfl ?_ rfl ?_
  · decide
  · exact JV.boolFalse (tk := ⟨.boolFalse, 5, 10⟩) (rest := [⟨.closeBrace, 10, 11⟩]) rfl

theorem w7_valid : ValidDocument w7Doc (.obj [([0x6B], .bool false)]) :=
  ⟨w7_toksSpell, w7_jv⟩

theorem w7_observe_ok : (observe ⟨100, 100, 100⟩ w7Doc).status = Json.Status.ok := by
  decide

theorem w7_observe_tokens : (observe ⟨100, 100, 100⟩ w7Doc).tokens = w7Doc.toks := by
  decide

theorem w7_tokenCount : w7Doc.toks.length = 5 := by
  rw [tokenCount_eq w7_jv]
  rfl

theorem w7_depth : depth (tapeKinds w7Doc.toks) = 1 := by
  rw [depth_eq w7_jv]
  rfl

#guard (observe ⟨100, 100, 2⟩ w5Doc).status = Json.Status.outOfCapacity
#guard (observe ⟨100, 1, 100⟩ w6Doc).status = Json.Status.depthExceeded

/-! ## Refusal, suffix and contract witnesses -/

/-- W8: `[null,]`, a syntax refusal after the comma. -/
def w8Doc : Doc :=
  ⟨[0x5B, 0x6E, 0x75, 0x6C, 0x6C, 0x2C, 0x5D],
    [{ kind := .openBracket, start := 0, stop := 1 },
     { kind := .null, start := 1, stop := 5 },
     { kind := .comma, start := 5, stop := 6 },
     { kind := .closeBracket, start := 6, stop := 7 }]⟩

theorem w8_spellsAll : SpellsAll w8Doc.bytes w8Doc.toks := by
  show SpellsAll w8Doc.bytes
    [⟨.openBracket, 0, 1⟩, ⟨.null, 1, 5⟩, ⟨.comma, 5, 6⟩, ⟨.closeBracket, 6, 7⟩]
  intro tk hu
  simp at hu
  rcases hu with rfl | rfl | rfl | rfl
  · refine ⟨by decide, by decide, by decide, ?_⟩
    show LitSpell w8Doc.bytes ⟨.openBracket, 0, 1⟩ [0x5B]
    constructor <;> decide
  · refine ⟨by decide, by decide, by decide, ?_⟩
    show LitSpell w8Doc.bytes ⟨.null, 1, 5⟩ [0x6E, 0x75, 0x6C, 0x6C]
    constructor <;> decide
  · refine ⟨by decide, by decide, by decide, ?_⟩
    show LitSpell w8Doc.bytes ⟨.comma, 5, 6⟩ [0x2C]
    constructor <;> decide
  · refine ⟨by decide, by decide, by decide, ?_⟩
    show LitSpell w8Doc.bytes ⟨.closeBracket, 6, 7⟩ [0x5D]
    constructor <;> decide

theorem w8_toksSpell : ToksSpell w8Doc := by
  refine ⟨w8_spellsAll, ?_, ?_, ?_⟩
  · simp [SpansOrdered, w8Doc] <;> decide
  · show GapWhitespace w8Doc.bytes
      [⟨.openBracket, 0, 1⟩, ⟨.null, 1, 5⟩, ⟨.comma, 5, 6⟩, ⟨.closeBracket, 6, 7⟩]
    intro i c hget hcov
    have hi : i < 7 := by
      have h := get?_some_lt_length hget
      simpa [w8Doc] using h
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd ⟨⟨.openBracket, 0, 1⟩, by decide, by decide, by decide⟩ hcov
    · exact absurd ⟨⟨.null, 1, 5⟩, by decide, by decide, by decide⟩ hcov
    · exact absurd ⟨⟨.null, 1, 5⟩, by decide, by decide, by decide⟩ hcov
    · exact absurd ⟨⟨.null, 1, 5⟩, by decide, by decide, by decide⟩ hcov
    · exact absurd ⟨⟨.null, 1, 5⟩, by decide, by decide, by decide⟩ hcov
    · exact absurd ⟨⟨.comma, 5, 6⟩, by decide, by decide, by decide⟩ hcov
    · exact absurd ⟨⟨.closeBracket, 6, 7⟩, by decide, by decide, by decide⟩ hcov
  · intro tk hu
    simp [w8Doc] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> decide

theorem w8_drive_none : drive 2 [.docValue] (tapeKinds w8Doc.toks) = none := by
  decide

theorem w8_no_jv : ¬ ∃ v, JV w8Doc.bytes w8Doc.toks [] v := by
  rintro ⟨v, hv⟩
  have hdepth : depth (tapeKinds w8Doc.toks) < 2 := by decide
  exact (not_valid_of_drive_none (cap := 2) (by decide) (ks := tapeKinds w8Doc.toks)
    w8_drive_none) ⟨JV_to_V hv, hdepth⟩

theorem w8_observe_invalid :
    (observe ⟨100, 100, 100⟩ w8Doc).status = Json.Status.invalid := by
  decide

theorem w8_refusal_offset :
    (observe ⟨100, 100, 100⟩ w8Doc).refusal = some (refusalOf .invalid 6) := by
  rw [observe_eq_invalid_short (by decide) (by decide) (by decide) (by decide)]
  decide

theorem w8_no_valid : ¬ ∃ v, ValidDocument w8Doc v := by
  rintro ⟨v, -, hv⟩
  exact w8_no_jv ⟨v, hv⟩

/-- W9: the value relation is general in its suffix, not only at a document boundary. -/
theorem w9_jv_suffix :
    JV w5Doc.bytes [⟨.null, 1, 5⟩, ⟨.comma, 5, 6⟩] [⟨.comma, 5, 6⟩] JValue.null :=
  JV.null (tk := ⟨.null, 1, 5⟩) (rest := [⟨.comma, 5, 6⟩]) rfl

/-- W10: the value-level witness set is nonempty. -/
theorem w10_nonempty : ∃ d v, ValidDocument d v :=
  ⟨w1Doc, JValue.null, w1_valid⟩

theorem w10_ok :
    ∃ v, ValidDocument w1Doc v ∧ withinLimits ⟨100, 100, 100⟩ w1Doc.bytes v := by
  obtain ⟨v, hjv, hlim⟩ :=
    (observe_ok_iff ⟨100, 100, 100⟩ w1Doc w1_toksSpell).1 w1_observe_ok
  exact ⟨v, ⟨w1_toksSpell, hjv⟩, hlim⟩

theorem w10_invalid :
    (observe ⟨100, 100, 100⟩ w8Doc).status = Json.Status.invalid →
      ¬ ∃ v, ValidDocument w8Doc v :=
  observe_invalid_no_value ⟨100, 100, 100⟩ w8Doc

theorem w10_inputTooLong :
    (observe ⟨3, 100, 100⟩ w1Doc).status = Json.Status.inputTooLong ↔
      3 < w1Doc.bytes.length :=
  observe_inputTooLong_iff ⟨3, 100, 100⟩ w1Doc

theorem w10_outOfCapacity :
    (observe ⟨100, 100, 2⟩ w5Doc).status = Json.Status.outOfCapacity ↔
      w5Doc.bytes.length ≤ 100 ∧ 2 < w5Doc.toks.length :=
  observe_outOfCapacity_iff ⟨100, 100, 2⟩ w5Doc

theorem w10_depthExceeded :
    (observe ⟨100, 1, 100⟩ w6Doc).status = Json.Status.depthExceeded ↔
      w6Doc.bytes.length ≤ 100 ∧ w6Doc.toks.length ≤ 100 ∧
      (∃ v, JV w6Doc.bytes w6Doc.toks [] v) ∧ 1 < depth (tapeKinds w6Doc.toks) :=
  observe_depthExceeded_JV ⟨100, 1, 100⟩ w6Doc w6_toksSpell

theorem w10_complete :
    ∀ v, ValidDocument w1Doc v → withinLimits ⟨100, 100, 100⟩ w1Doc.bytes v →
      (observe ⟨100, 100, 100⟩ w1Doc).status = Json.Status.ok := by
  intro v hv hlim
  exact (observe_ok_iff ⟨100, 100, 100⟩ w1Doc w1_toksSpell).2 ⟨v, hv.2, hlim⟩

/-! ## Axiom report -/

#print axioms JV_spell
#print axioms JArrBody_spell
#print axioms JMem_spell
#print axioms JObjBody_spell
#print axioms JV_to_V
#print axioms JArrBody_to_ArrBody
#print axioms JMem_to_Member
#print axioms JObjBody_to_ObjBody
#print axioms V_to_JV_bodies
#print axioms JV_iff_V
#print axioms drive_accept_iff_full
#print axioms tokenCount_eq
#print axioms depth_eq
#print axioms driveInf_accept_iff
#print axioms drive_eq_of_consume
#print axioms consume_eq_of_drive
#print axioms drive_none_of_consume_lt
#print axioms observe_ok_sound
#print axioms observe_ok_iff
#print axioms observe_invalid_no_value
#print axioms observe_inputTooLong_iff
#print axioms observe_outOfCapacity_iff
#print axioms observe_depthExceeded_iff
#print axioms observe_depthExceeded_JV
#print axioms observe_offset_bounds
#print axioms observe_offset_limit_positions
#print axioms observe_offset_first_failure
#print axioms observe_correct_complete
#print axioms get?_some_lt_length
#print axioms toksSpell_single_at_zero
#print axioms gapWhitespace_of_three
#print axioms gapWhitespace_of_five
#print axioms w1_tokspell
#print axioms w1_toksSpell
#print axioms w1_jv
#print axioms w1_valid
#print axioms w1_observe_ok
#print axioms w1_observe_tokens
#print axioms w1_tokenCount
#print axioms w1_depth
#print axioms w1_inputTooLong
#print axioms w1_inputTooLong_offset
#print axioms w2_tokspell
#print axioms w2_toksSpell
#print axioms w2_jv
#print axioms w2_valid
#print axioms w2_observe_ok
#print axioms w2_observe_tokens
#print axioms w2_tokenCount
#print axioms w2_depth
#print axioms w3_tokspell
#print axioms w3_toksSpell
#print axioms w3_jv
#print axioms w3_valid
#print axioms w3_observe_ok
#print axioms w3_observe_tokens
#print axioms w3_tokenCount
#print axioms w3_depth
#print axioms w4_spellsAll
#print axioms w4_toksSpell
#print axioms w4_jv
#print axioms w4_valid
#print axioms w4_observe_ok
#print axioms w4_observe_tokens
#print axioms w4_tokenCount
#print axioms w4_depth
#print axioms w5_spellsAll
#print axioms w5_toksSpell
#print axioms w5_jv
#print axioms w5_valid
#print axioms w5_observe_ok
#print axioms w5_observe_tokens
#print axioms w5_tokenCount
#print axioms w5_depth
#print axioms w5_observe_outOfCapacity
#print axioms w5_outOfCapacity_offset
#print axioms w6_spellsAll
#print axioms w6_toksSpell
#print axioms w6_jv
#print axioms w6_valid
#print axioms w6_observe_ok
#print axioms w6_observe_tokens
#print axioms w6_tokenCount
#print axioms w6_depth
#print axioms w6_observe_depthExceeded
#print axioms w6_depthExceeded_offset
#print axioms w6_drive_cap3
#print axioms w6_drive_cap2
#print axioms w7_tok_string
#print axioms w7_spellsAll
#print axioms w7_toksSpell
#print axioms w7_jv
#print axioms w7_valid
#print axioms w7_observe_ok
#print axioms w7_observe_tokens
#print axioms w7_tokenCount
#print axioms w7_depth
#print axioms w8_spellsAll
#print axioms w8_toksSpell
#print axioms w8_drive_none
#print axioms w8_no_jv
#print axioms w8_observe_invalid
#print axioms w8_refusal_offset
#print axioms w8_no_valid
#print axioms w9_jv_suffix
#print axioms w10_nonempty
#print axioms w10_ok
#print axioms w10_invalid
#print axioms w10_inputTooLong
#print axioms w10_outOfCapacity
#print axioms w10_depthExceeded
#print axioms w10_complete

end Sealean.Examples
