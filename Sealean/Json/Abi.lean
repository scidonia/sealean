/-
The producer's native tape object as a byte ABI: the header's status and
refusal words, the packed record buffer, and the decoding that returns the
observation the specification names.

The layout is the C-facing object the specification documents
(`docs/json-spec.md` section 5): a 16-byte header carrying the status and the
refusal payload's reason, found byte, literal selector and byte offset, then
one 64-bit record per token in document order, `8 * count` bytes of records
and `16 + 8 * count` bytes in all. This module models the header's first word
as the status octet followed by the payload's three octets, low byte first,
with the offset as the second word; a record is `encodeRecord`'s packed kind
and span word, the 4-bit kind and two 30-bit spans of `docs/json-spec.md`
section 3. Nothing here imports Lean-LLVM or claims equality with it: the
layout is modelled from the documented ABI.
-/

import Sealean.Examples.Emit

namespace Sealean.Json.Abi

open Sealean.Examples

/-! ## Bytes and words -/

/-- The eight little-endian bytes of a word, low byte first. -/
def wordBytes (w : Nat) : Bytes :=
  (List.range 8).map fun i => UInt8.ofNat (w / 256 ^ i % 256)

/-- The word a little-endian byte run denotes, low byte first. -/
def wordOf : Bytes → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * wordOf rest

/-! ## The status octet -/

/-- The status octet the ABI writes, in the C entry's order. -/
def statusCode : Status → Nat
  | .ok => 0
  | .invalid => 1
  | .inputTooLong => 2
  | .depthExceeded => 3
  | .outOfCapacity => 4

/-- The status a status octet denotes, where one does. -/
def statusOfCode? : Nat → Option Status
  | 0 => some .ok
  | 1 => some .invalid
  | 2 => some .inputTooLong
  | 3 => some .depthExceeded
  | 4 => some .outOfCapacity
  | _ => none

/-! ## The header -/

/-- The object's header: the status and, when the status is not `ok`, the
refusal payload whose byte offset is the object's second word. -/
structure Header where
  /-- The status octet's status. -/
  status : Status
  /-- The refusal payload, present exactly when the status is not `ok`. -/
  refusal : Option Refusal
deriving Repr, DecidableEq

/-- A header the ABI can carry: a refusal exactly when the status is not
`ok`, the refusal's fields inside their packed octets, and its offset inside
a word. -/
def HeaderWellFormed (h : Header) : Prop :=
  (h.status = .ok ↔ h.refusal = none) ∧
    ∀ r, h.refusal = some r →
      r.reason < 256 ∧ r.found < 256 ∧ r.lit < 256 ∧ r.offset < 2 ^ 64

/-- The header's status word: the status octet at bit 0, and the refusal's
reason, found byte and literal selector at bits 8, 16 and 24. -/
def statusWord (h : Header) : Nat :=
  statusCode h.status +
    match h.refusal with
    | none => 0
    | some r => r.reason * 256 + r.found * 65536 + r.lit * 16777216

/-- The header's offset word: the refusal's byte offset, or zero on
success. -/
def offsetWord (h : Header) : Nat :=
  match h.refusal with
  | none => 0
  | some r => r.offset

/-- The header two words denote, where the status octet is in the ABI's
vocabulary. -/
def decodeHeader (sw ow : Nat) : Option Header :=
  (statusOfCode? (sw % 256)).map fun s =>
    if s = .ok then { status := s, refusal := none }
    else
      { status := s
        refusal := some
          { reason := sw / 256 % 256
            found := sw / 65536 % 256
            lit := sw / 16777216 % 256
            offset := ow } }

/-! ## The record buffer -/

/-- A token run the ABI can carry: every span inside its thirty bits. -/
def TokensWellFormed (tokens : List Token) : Prop :=
  ∀ t, t ∈ tokens → t.start < 2 ^ 30 ∧ t.stop < 2 ^ 30

/-- One packed record word per token, in document order. -/
def recordBytes (tokens : List Token) : Bytes :=
  tokens.flatMap fun t => wordBytes (encodeRecord t.kind t.start t.stop)

/-- The record words of a byte run: `count` words, eight bytes each. -/
def recordWords : Nat → Bytes → List Nat
  | 0, _ => []
  | n + 1, bs => wordOf (bs.take 8) :: recordWords n (bs.drop 8)

/-- The tokens a record-word list denotes, in document order, or `none` when
a word is off the tag vocabulary. -/
def decodeTokens : List Nat → Option (List Token)
  | [] => some []
  | w :: ws =>
      match decodeRecord w with
      | none => none
      | some t => (decodeTokens ws).map fun ts => t :: ts

/-! ## The packed object -/

/-- The observation a header and its record stream expose. -/
def Header.observation (h : Header) (tokens : List Token) : Observation :=
  { status := h.status, refusal := h.refusal, tokens := tokens }

/-- The ABI's own invariant over a whole object. -/
def WellFormed (h : Header) (tokens : List Token) : Prop :=
  HeaderWellFormed h ∧ TokensWellFormed tokens

/-- The packed object: the status word, the offset word, then the record
buffer. -/
def encodeTape (h : Header) (tokens : List Token) : Bytes :=
  wordBytes (statusWord h) ++ wordBytes (offsetWord h) ++ recordBytes tokens

/-- The observation an object denotes: the two header words and the record
buffer, or `none` when the object is not a whole number of words of at least
the header, when the status octet is outside the vocabulary, or when a record
word is off the tag vocabulary. -/
def decodeTape (bs : Bytes) : Option Observation :=
  if bs.length < 16 ∨ bs.length % 8 ≠ 0 then none
  else
    match decodeHeader (wordOf (bs.take 8)) (wordOf ((bs.drop 8).take 8)) with
    | none => none
    | some h =>
        (decodeTokens (recordWords ((bs.length - 16) / 8) (bs.drop 16))).map
          fun tokens => h.observation tokens

/-! ## The word and status codecs -/

/-- The eight-byte encoding has eight bytes. -/
theorem wordBytes_length (w : Nat) : (wordBytes w).length = 8 := by
  simp [wordBytes]

/-- The general little-endian digit lemma: `n` bytes read back modulo
`256 ^ n`. -/
theorem wordOf_range_map (w n : Nat) :
    wordOf ((List.range n).map fun i => UInt8.ofNat (w / 256 ^ i % 256)) =
      w % 256 ^ n := by
  induction n generalizing w with
  | zero => simp [wordOf, Nat.mod_one]
  | succ n ih =>
      rw [List.range_succ_eq_map, List.map_cons]
      simp only [wordOf]
      have h0 : (UInt8.ofNat (w / 256 ^ 0 % 256)).toNat = w % 256 := by
        rw [Nat.pow_zero, Nat.div_one, UInt8.toNat_ofNat']
        exact Nat.mod_eq_of_lt (Nat.mod_lt w (by decide))
      rw [h0]
      have htail :
          List.map (fun i => UInt8.ofNat (w / 256 ^ i % 256))
              (List.map Nat.succ (List.range n)) =
            List.map (fun i => UInt8.ofNat (w / 256 / 256 ^ i % 256))
              (List.range n) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro i _
        simp only [Function.comp]
        congr 1
        rw [Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm (256 ^ i) 256]
      rw [htail, ih]
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul]

/-- The eight bytes of a word read back modulo a machine word. -/
theorem wordOf_wordBytes_mod (w : Nat) : wordOf (wordBytes w) = w % 2 ^ 64 := by
  have h := wordOf_range_map w 8
  simpa [wordBytes, show (256 : Nat) ^ 8 = 2 ^ 64 by decide] using h

/-- A word below `2 ^ 64` reads back from its eight little-endian bytes. -/
theorem wordOf_wordBytes {w : Nat} (h : w < 2 ^ 64) : wordOf (wordBytes w) = w := by
  rw [wordOf_wordBytes_mod]
  exact Nat.mod_eq_of_lt h

/-- Every status reads back from its status octet. -/
theorem statusOfCode?_statusCode (s : Status) : statusOfCode? (statusCode s) = some s := by
  cases s <;> rfl

/-! ## The header decode -/

/-- Every status octet is inside its byte. -/
theorem statusCode_lt (s : Status) : statusCode s < 256 := by
  cases s <;> decide

/-- The status word's low octet. -/
theorem extract_a (a b c d : Nat) (ha : a < 256) :
    (a + 256 * b + 65536 * c + 16777216 * d) % 256 = a := by
  omega

/-- The status word's second octet. -/
theorem extract_b (a b c d : Nat) (ha : a < 256) (hb : b < 256) :
    (a + 256 * b + 65536 * c + 16777216 * d) / 256 % 256 = b := by
  omega

/-- The status word's third octet. -/
theorem extract_c (a b c d : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    (a + 256 * b + 65536 * c + 16777216 * d) / 65536 % 256 = c := by
  omega

/-- The status word's fourth octet. -/
theorem extract_d (a b c d : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256)
    (hd : d < 256) :
    (a + 256 * b + 65536 * c + 16777216 * d) / 16777216 % 256 = d := by
  omega

/-- A well-formed header's status, refusal payload and offset decode from its
two words. -/
theorem decodeHeader_statusWord (h : Header) (hwf : HeaderWellFormed h) :
    decodeHeader (statusWord h) (offsetWord h) = some h := by
  obtain ⟨status, refusal⟩ := h
  unfold HeaderWellFormed at hwf
  obtain ⟨htie, hb⟩ := hwf
  have hcode : statusCode status < 256 := statusCode_lt status
  cases refusal with
  | none =>
      have hok : status = .ok := htie.mpr rfl
      have hsw : statusWord ⟨status, none⟩ % 256 = statusCode status := by
        show (statusCode status + 0) % 256 = statusCode status
        exact Nat.mod_eq_of_lt hcode
      unfold decodeHeader
      rw [hsw, statusOfCode?_statusCode]
      simp only [Option.map_some]
      rw [ite_eq_left hok]
  | some r =>
      obtain ⟨reason, found, lit, offset⟩ := r
      obtain ⟨hb1, hb2, hb3, _⟩ :=
        hb ⟨reason, found, lit, offset⟩ rfl
      have hne : status ≠ .ok := by
        intro hs
        have h1 := htie.mp hs
        exact Option.some_ne_none _ h1
      have hsw : statusWord ⟨status, some ⟨reason, found, lit, offset⟩⟩ =
          statusCode status + 256 * reason + 65536 * found + 16777216 * lit := by
        show statusCode status + (reason * 256 + found * 65536 + lit * 16777216) =
          statusCode status + 256 * reason + 65536 * found + 16777216 * lit
        omega
      unfold decodeHeader
      rw [hsw]
      rw [extract_a (statusCode status) reason found lit hcode,
        extract_b (statusCode status) reason found lit hcode hb1,
        extract_c (statusCode status) reason found lit hcode hb1 hb2,
        extract_d (statusCode status) reason found lit hcode hb1 hb2 hb3]
      rw [statusOfCode?_statusCode]
      simp only [Option.map_some]
      rw [ite_eq_right hne]
      simp only [offsetWord]

/-! ## The record decode -/

/-- A packed record word decodes to the token it encodes, on the 4/30/30
layout. -/
theorem decodeRecord_encodeRecord_token (t : Token) (hstart : t.start < 2 ^ 30)
    (hstop : t.stop < 2 ^ 30) :
    decodeRecord (encodeRecord t.kind t.start t.stop) = some t := by
  simpa using Sealean.Examples.decodeRecord_encodeRecord t.kind hstart hstop

/-- Taking eight bytes of a word run leaves the first word. -/
theorem take_wordBytes (w : Nat) (rest : Bytes) :
    (wordBytes w ++ rest).take 8 = wordBytes w := by
  have h8 : (wordBytes w).length = 8 := wordBytes_length w
  rw [List.take_append_of_le_length (by simp [h8])]
  rw [← h8, List.take_length]

/-- Dropping eight bytes of a word run leaves the rest. -/
theorem drop_wordBytes (w : Nat) (rest : Bytes) :
    (wordBytes w ++ rest).drop 8 = rest := by
  have h8 : (wordBytes w).length = 8 := wordBytes_length w
  rw [List.drop_append_of_le_length (by simp [h8])]
  rw [← h8, List.drop_length]
  rfl

/-- The record-word run of a successor length. -/
theorem recordWords_succ (n : Nat) (bs : Bytes) :
    recordWords (n + 1) bs = wordOf (bs.take 8) :: recordWords n (bs.drop 8) :=
  rfl

/-- Decoding a record-word run whose head is a known record. -/
theorem decodeTokens_cons_some (w : Nat) (ws : List Nat) (t : Token)
    (hw : decodeRecord w = some t) :
    decodeTokens (w :: ws) = (decodeTokens ws).map (fun ts => t :: ts) := by
  show (match decodeRecord w with
    | none => none
    | some t' => (decodeTokens ws).map (fun ts => t' :: ts)) =
    (decodeTokens ws).map (fun ts => t :: ts)
  rw [hw]

/-- The record buffer decodes to the token list it encodes, in document
order. -/
theorem decodeTokens_recordWords_recordBytes (tokens : List Token)
    (hwf : TokensWellFormed tokens) :
    decodeTokens (recordWords tokens.length (recordBytes tokens)) = some tokens := by
  induction tokens with
  | nil => rfl
  | cons t ts ih =>
      have ht : t.start < 2 ^ 30 ∧ t.stop < 2 ^ 30 := hwf t (by simp)
      have hts : TokensWellFormed ts := fun u hu => hwf u (by simp [hu])
      have hw : wordOf (wordBytes (encodeRecord t.kind t.start t.stop)) =
          encodeRecord t.kind t.start t.stop := by
        rw [wordOf_wordBytes_mod]
        exact Nat.mod_eq_of_lt (encodeRecord_lt t.kind ht.1 ht.2)
      have htake : (recordBytes (t :: ts)).take 8 =
          wordBytes (encodeRecord t.kind t.start t.stop) := by
        show (wordBytes (encodeRecord t.kind t.start t.stop) ++
          recordBytes ts).take 8 = _
        exact take_wordBytes _ _
      have hdrop : (recordBytes (t :: ts)).drop 8 = recordBytes ts := by
        show (wordBytes (encodeRecord t.kind t.start t.stop) ++
          recordBytes ts).drop 8 = _
        exact drop_wordBytes _ _
      show decodeTokens (recordWords (ts.length + 1) (recordBytes (t :: ts))) =
        some (t :: ts)
      rw [recordWords_succ, htake, hdrop, hw]
      rw [decodeTokens_cons_some _ _ t (decodeRecord_encodeRecord_token t ht.1 ht.2)]
      rw [ih hts]
      rfl

/-! ## The extent and count -/

/-- The record buffer is eight bytes per token. -/
theorem recordBytes_length (tokens : List Token) :
    (recordBytes tokens).length = 8 * tokens.length := by
  induction tokens with
  | nil => rfl
  | cons t ts ih =>
      show (wordBytes (encodeRecord t.kind t.start t.stop) ++ recordBytes ts).length =
        8 * (ts.length + 1)
      rw [List.length_append, wordBytes_length, ih]
      omega

/-- An encoded object is `16 + 8 * count` bytes. -/
theorem encodeTape_length (h : Header) (tokens : List Token) :
    (encodeTape h tokens).length = 16 + 8 * tokens.length := by
  simp only [encodeTape, List.length_append, wordBytes_length, recordBytes_length]

/-- The object's word count recovers the token count. -/
theorem encodeTape_count (h : Header) (tokens : List Token) :
    ((encodeTape h tokens).length - 16) / 8 = tokens.length := by
  rw [encodeTape_length h tokens]
  omega

/-! ## The observation decode -/

/-- `2 ^ 64` as a numeral. -/
theorem two_pow_64 : (2 ^ 64 : Nat) = 18446744073709551616 := by
  decide

/-- The status word stays inside a machine word. -/
theorem statusWord_lt (h : Header) (hhwf : HeaderWellFormed h) : statusWord h < 2 ^ 64 := by
  obtain ⟨-, h2⟩ := hhwf
  have hc : statusCode h.status < 256 := statusCode_lt h.status
  cases hrf : h.refusal with
  | none =>
      simp only [statusWord, hrf]
      rw [two_pow_64]
      omega
  | some r =>
      obtain ⟨hr, hf, hl, ho⟩ := h2 r hrf
      simp only [statusWord, hrf]
      rw [two_pow_64]
      omega

/-- The offset word stays inside a machine word. -/
theorem offsetWord_lt (h : Header) (hhwf : HeaderWellFormed h) : offsetWord h < 2 ^ 64 := by
  obtain ⟨-, h2⟩ := hhwf
  cases hrf : h.refusal with
  | none =>
      simp only [offsetWord, hrf]
      decide
  | some r =>
      simpa [offsetWord, hrf] using (h2 r hrf).2.2.2

/-- The object as two header words followed by the record buffer. -/
theorem encodeTape_eq (h : Header) (tokens : List Token) :
    encodeTape h tokens =
      wordBytes (statusWord h) ++ (wordBytes (offsetWord h) ++ recordBytes tokens) := by
  rw [encodeTape, List.append_assoc]

/-- The object's first eight bytes are the status word. -/
theorem encodeTape_take8 (h : Header) (tokens : List Token) :
    (encodeTape h tokens).take 8 = wordBytes (statusWord h) := by
  rw [encodeTape_eq, ← wordBytes_length (statusWord h)]
  exact List.take_left

/-- The object's second word is the offset word. -/
theorem encodeTape_drop8_take8 (h : Header) (tokens : List Token) :
    ((encodeTape h tokens).drop 8).take 8 = wordBytes (offsetWord h) := by
  rw [encodeTape_eq]
  have h1 : (wordBytes (statusWord h) ++
      (wordBytes (offsetWord h) ++ recordBytes tokens)).drop 8
      = wordBytes (offsetWord h) ++ recordBytes tokens := by
    rw [← wordBytes_length (statusWord h)]
    exact List.drop_left
  rw [h1, ← wordBytes_length (offsetWord h)]
  exact List.take_left

/-- The object's bytes after the header are the record buffer. -/
theorem encodeTape_drop16 (h : Header) (tokens : List Token) :
    (encodeTape h tokens).drop 16 = recordBytes tokens := by
  rw [encodeTape_eq]
  have h1 : (wordBytes (statusWord h) ++
      (wordBytes (offsetWord h) ++ recordBytes tokens)).drop 8
      = wordBytes (offsetWord h) ++ recordBytes tokens := by
    rw [← wordBytes_length (statusWord h)]
    exact List.drop_left
  have h2 : (wordBytes (offsetWord h) ++ recordBytes tokens).drop 8
      = recordBytes tokens := by
    rw [← wordBytes_length (offsetWord h)]
    exact List.drop_left
  calc (wordBytes (statusWord h) ++
        (wordBytes (offsetWord h) ++ recordBytes tokens)).drop 16
      = ((wordBytes (statusWord h) ++
          (wordBytes (offsetWord h) ++ recordBytes tokens)).drop 8).drop 8 := by
        rw [List.drop_drop]
    _ = (wordBytes (offsetWord h) ++ recordBytes tokens).drop 8 := by rw [h1]
    _ = recordBytes tokens := h2

/-- A well-formed header and token list decode back to the observation they
expose. -/
theorem decodeTape_encodeTape (h : Header) (tokens : List Token)
    (hwf : WellFormed h tokens) :
    decodeTape (encodeTape h tokens) = some (h.observation tokens) := by
  obtain ⟨hhwf, thwf⟩ := hwf
  have hlen := encodeTape_length h tokens
  have hcount := encodeTape_count h tokens
  have hnot : ¬ ((encodeTape h tokens).length < 16 ∨
      (encodeTape h tokens).length % 8 ≠ 0) := by
    rw [hlen]
    omega
  have hdecode : decodeTape (encodeTape h tokens) =
      (match decodeHeader (wordOf ((encodeTape h tokens).take 8))
          (wordOf (((encodeTape h tokens).drop 8).take 8)) with
        | none => none
        | some hdr =>
            (decodeTokens (recordWords (((encodeTape h tokens).length - 16) / 8)
              ((encodeTape h tokens).drop 16))).map
              fun ts => hdr.observation ts) := by
    unfold decodeTape
    rw [ite_eq_right hnot]
  rw [hdecode, encodeTape_take8, encodeTape_drop8_take8, encodeTape_drop16, hcount]
  rw [wordOf_wordBytes (statusWord_lt h hhwf),
    wordOf_wordBytes (offsetWord_lt h hhwf)]
  rw [decodeHeader_statusWord h hhwf]
  rw [decodeTokens_recordWords_recordBytes tokens thwf]
  rfl

/-- The decoded object projects the header's status and refusal. -/
theorem decodeTape_projections (h : Header) (tokens : List Token)
    (hwf : WellFormed h tokens) :
    (decodeTape (encodeTape h tokens)).map (fun o => o.status) = some h.status ∧
      (decodeTape (encodeTape h tokens)).map (fun o => o.refusal) = some h.refusal := by
  rw [decodeTape_encodeTape h tokens hwf]
  exact ⟨rfl, rfl⟩

/-! ## Non-triviality witnesses -/

example : wordOf (wordBytes 0x0102030405060708) = 0x0102030405060708 := by
  decide

example : statusOfCode? 3 = some .depthExceeded := by
  decide

example : decodeHeader (statusWord ⟨.invalid, some ⟨7, 8, 9, 11⟩⟩)
    (offsetWord ⟨.invalid, some ⟨7, 8, 9, 11⟩⟩) = some ⟨.invalid, some ⟨7, 8, 9, 11⟩⟩ := by
  decide

example : decodeRecord (encodeRecord .number 5 9) = some ⟨.number, 5, 9⟩ := by
  decide

example : decodeTokens (recordWords 1 (recordBytes [⟨.number, 5, 9⟩])) =
    some [⟨.number, 5, 9⟩] := by
  decide

example : (encodeTape ⟨.invalid, some ⟨1, 2, 3, 4⟩⟩ [⟨.number, 5, 9⟩]).length = 24 := by
  decide

example : ((encodeTape ⟨.ok, none⟩ [⟨.string, 1, 2⟩]).length - 16) / 8 = 1 := by
  decide

example : WellFormed ⟨.ok, none⟩ [⟨.number, 5, 9⟩] := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp
  · intro r hr
    simp at hr
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl
    exact ⟨by decide, by decide⟩

example : WellFormed ⟨.invalid, some ⟨1, 2, 3, 4⟩⟩ [] := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp
  · intro r hr
    cases hr
    exact ⟨by decide, by decide, by decide, by decide⟩
  · intro t ht
    simp at ht

example : (decodeTape (encodeTape ⟨.ok, none⟩ [⟨.number, 5, 9⟩])).map
    (fun o => (o.status, o.refusal, o.tokens)) = some (.ok, none, [⟨.number, 5, 9⟩]) := by
  decide

example : (decodeTape (encodeTape ⟨.invalid, some ⟨1, 2, 3, 4⟩⟩ [])).map
    (fun o => (o.status, o.refusal)) = some (.invalid, some ⟨1, 2, 3, 4⟩) := by
  decide

example : (decodeTape (encodeTape ⟨.ok, none⟩ [⟨.number, 5, 9⟩])).map
    (fun o => o.status) = some .ok := by
  decide

/-! ## Axiom reports -/

#print axioms Sealean.Json.Abi.wordOf_wordBytes
#print axioms Sealean.Json.Abi.statusOfCode?_statusCode
#print axioms Sealean.Json.Abi.decodeHeader_statusWord
#print axioms Sealean.Json.Abi.decodeRecord_encodeRecord_token
#print axioms Sealean.Json.Abi.decodeTokens_recordWords_recordBytes
#print axioms Sealean.Json.Abi.encodeTape_length
#print axioms Sealean.Json.Abi.encodeTape_count
#print axioms Sealean.Json.Abi.decodeTape_encodeTape
#print axioms Sealean.Json.Abi.decodeTape_projections

end Sealean.Json.Abi
