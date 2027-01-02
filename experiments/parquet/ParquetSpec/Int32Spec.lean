import ParquetSpec.Decode

namespace ParquetSpec.Int32

open ParquetSpec

def maxCount : Int := 4194304

structure Input where
  count : Int
  data : Bytes
deriving Repr, DecidableEq

def Admissible (input : Input) : Prop :=
  0 ≤ input.count ∧ input.count ≤ maxCount ∧
    4 * input.count.toNat ≤ input.data.length

instance admissibleDecidable (input : Input) : Decidable (Admissible input) := by
  unfold Admissible
  infer_instance

def byteAt (data : Bytes) (i : Nat) : Byte :=
  (listGet? data i).getD 0

def wordBytes (raw : UInt32) : Bytes :=
  [UInt8.ofNat (raw.toNat % 256),
   UInt8.ofNat ((raw.toNat / 256) % 256),
   UInt8.ofNat ((raw.toNat / 65536) % 256),
   UInt8.ofNat ((raw.toNat / 16777216) % 256)]

def u32LEAt (data : Bytes) (off : Nat) : UInt32 :=
  UInt32.ofNat ((byteAt data off).toNat +
    256 * (byteAt data (off + 1)).toNat +
    65536 * (byteAt data (off + 2)).toNat +
    16777216 * (byteAt data (off + 3)).toNat)

inductive OutputTag where
  | int32
deriving Repr, DecidableEq, BEq

structure OutputValue where
  tag : OutputTag
  value : Int
deriving Repr, DecidableEq

structure Observation where
  values : List OutputValue
  consumed : Nat
  rest : Bytes
deriving Repr, DecidableEq

inductive DecodeResult where
  | ok (obs : Observation)
  | reject
deriving Repr, DecidableEq

structure Buffer where
  output : List OutputValue
  consumed : Nat
deriving Repr, DecidableEq

def decodeInt32s (input : Input) : DecodeResult :=
  if input.count < 0 ∨ maxCount < input.count then
    .reject
  else
    let n := input.count.toNat
    let need := 4 * n
    if input.data.length < need then
      .reject
    else
      .ok
        { values := (List.range n).map (fun i =>
            { tag := OutputTag.int32,
              value := signed32 (u32LEAt input.data (4 * i)) }),
          consumed := need,
          rest := input.data.drop need }

def Observes (input : Input) (obs : Observation) : Prop :=
  decodeInt32s input = .ok obs

def Rejects (input : Input) : Prop :=
  decodeInt32s input = .reject

def applyDecode (input : Input) (buffer : Buffer) : Bool × Buffer :=
  match decodeInt32s input with
  | .ok obs => (true, { output := obs.values, consumed := obs.consumed })
  | .reject => (false, buffer)

theorem low32_decomp (r : Nat) (h : r < 2 ^ 32) :
    r % 256 + 256 * ((r / 256) % 256) + 65536 * ((r / 65536) % 256) +
        16777216 * ((r / 16777216) % 256) = r := by
  have hq1 : r / 256 / 256 = r / 65536 := by
    rw [Nat.div_div_eq_div_mul]
  have hq2 : r / 65536 / 256 = r / 16777216 := by
    rw [Nat.div_div_eq_div_mul]
  have hlast : (r / 16777216) % 256 = r / 16777216 := by
    apply Nat.mod_eq_of_lt
    have h32 : (2 : Nat) ^ 32 = 16777216 * 256 := by decide
    rw [h32] at h
    exact Nat.div_lt_of_lt_mul h
  have hm0 := Nat.mod_add_div r 256
  have hm1 := Nat.mod_add_div (r / 256) 256
  have hm2 := Nat.mod_add_div (r / 65536) 256
  rw [hlast]
  omega

theorem listGet?_drop (data : Bytes) (off k : Nat) :
    listGet? (data.drop off) k = listGet? data (off + k) := by
  induction data generalizing off k with
  | nil => simp [listGet?]
  | cons a t ih =>
      cases off with
      | zero => simp [List.drop]
      | succ off =>
          have hsum : off + 1 + k = off + k + 1 := by omega
          rw [hsum]
          simp only [List.drop_succ_cons, listGet?]
          exact ih off k

theorem drop4_eq {l : Bytes} (h : 4 ≤ l.length) :
    l = (listGet? l 0).getD 0 :: (listGet? l 1).getD 0 ::
        (listGet? l 2).getD 0 :: (listGet? l 3).getD 0 :: l.drop 4 := by
  cases l with
  | nil => simp at h
  | cons a t =>
      cases t with
      | nil => simp at h
      | cons b t =>
          cases t with
          | nil => simp at h
          | cons c t =>
              cases t with
              | nil => simp at h
              | cons d t => simp [listGet?, List.drop]

theorem listGet?_append_left (a b : Bytes) (i : Nat) (h : i < a.length) :
    listGet? (a ++ b) i = listGet? a i := by
  induction a generalizing i with
  | nil => simp at h
  | cons x t ih =>
      cases i with
      | zero => simp [listGet?]
      | succ i =>
          simp only [List.cons_append, listGet?]
          have ht : i < t.length := by
            simp only [List.length_cons] at h
            omega
          exact ih i ht

theorem byteAt_append_left (data suffix : Bytes) (i : Nat) (h : i < data.length) :
    byteAt (data ++ suffix) i = byteAt data i := by
  unfold byteAt
  rw [listGet?_append_left data suffix i h]

theorem u32LEAt_append_left (data suffix : Bytes) (off : Nat)
    (h : off + 4 ≤ data.length) :
    u32LEAt (data ++ suffix) off = u32LEAt data off := by
  unfold u32LEAt
  rw [byteAt_append_left data suffix off (by omega),
    byteAt_append_left data suffix (off + 1) (by omega),
    byteAt_append_left data suffix (off + 2) (by omega),
    byteAt_append_left data suffix (off + 3) (by omega)]

theorem drop_append_of_le {a b : Bytes} {n : Nat} (h : n ≤ a.length) :
    (a ++ b).drop n = a.drop n ++ b :=
  List.drop_append_of_le_length h

theorem wordBytes_length (raw : UInt32) : (wordBytes raw).length = 4 := by
  simp [wordBytes]

theorem readU32LE_wordBytes (raw : UInt32) (rest : Bytes) :
    readU32LE (wordBytes raw ++ rest) = some (raw, rest) := by
  have hdec := low32_decomp raw.toNat (UInt32.toNat_lt raw)
  have hmod : ∀ x : Nat, (UInt8.ofNat (x % 256)).toNat = x % 256 := by
    intro x
    rw [UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.mod_lt x (by decide))
  unfold wordBytes
  simp only [List.cons_append, List.nil_append]
  simp only [readU32LE, hmod]
  rw [hdec, UInt32.ofNat_toNat]

theorem u32LEAt_eq_readU32LE {data : Bytes} {off : Nat}
    (h : off + 4 ≤ data.length) :
    readU32LE (data.drop off) =
      some (u32LEAt data off, data.drop (off + 4)) := by
  have hdrop_len : 4 ≤ (data.drop off).length := by
    rw [List.length_drop]
    omega
  rw [drop4_eq hdrop_len]
  simp only [readU32LE]
  have hb : ∀ k : Nat,
      (listGet? (data.drop off) k).getD 0 = byteAt data (off + k) := by
    intro k
    unfold byteAt
    rw [listGet?_drop]
  rw [hb 0, hb 1, hb 2, hb 3, List.drop_drop]
  unfold u32LEAt
  rfl

theorem decode_zero (data : Bytes) :
    decodeInt32s ⟨0, data⟩ =
      .ok { values := [], consumed := 0, rest := data } := by
  unfold decodeInt32s
  dsimp only
  rw [ite_eq_right (by decide : ¬ ((0 : Int) < 0 ∨ maxCount < 0))]
  have hcond : ¬ (data.length < 4 * (0 : Int).toNat) := by
    show ¬ (data.length < 0)
    omega
  rw [ite_eq_right hcond]
  simp

theorem decodeInt32s_of_admissible {input : Input} (h : Admissible input) :
    decodeInt32s input =
      .ok { values := (List.range input.count.toNat).map (fun i =>
              { tag := OutputTag.int32,
                value := signed32 (u32LEAt input.data (4 * i)) }),
            consumed := 4 * input.count.toNat,
            rest := input.data.drop (4 * input.count.toNat) } := by
  obtain ⟨h0, hmax, hlen⟩ := h
  unfold decodeInt32s
  dsimp only
  rw [ite_eq_right (by omega : ¬ (input.count < 0 ∨ maxCount < input.count))]
  rw [ite_eq_right (by omega : ¬ (input.data.length < 4 * input.count.toNat))]

theorem admissible_iff_observes (input : Input) :
    Admissible input ↔ ∃ obs : Observation, Observes input obs := by
  constructor
  · intro h
    exact ⟨_, decodeInt32s_of_admissible h⟩
  · rintro ⟨obs, hobs⟩
    unfold Observes at hobs
    unfold decodeInt32s at hobs
    split at hobs
    · cases hobs
    · rename_i hc
      dsimp only at hobs
      split at hobs
      · cases hobs
      · rename_i hlen
        unfold Admissible
        refine ⟨?_, ?_, ?_⟩
        · have hnot : ¬ (input.count < 0) := fun hlt => hc (Or.inl hlt)
          omega
        · have hnot : ¬ (maxCount < input.count) := fun hgt => hc (Or.inr hgt)
          omega
        · omega

theorem admissible_of_observes {input : Input} {obs : Observation}
    (h : Observes input obs) : Admissible input :=
  (admissible_iff_observes input).mpr ⟨obs, h⟩

theorem decode_total {input : Input} (h : Admissible input) :
    ∃ obs : Observation, Observes input obs :=
  (admissible_iff_observes input).mp h

theorem observes_unique {input : Input} {obs₁ obs₂ : Observation}
    (h₁ : Observes input obs₁) (h₂ : Observes input obs₂) : obs₁ = obs₂ := by
  unfold Observes at h₁ h₂
  rw [h₁] at h₂
  injection h₂

theorem observes_output_exact {input : Input} {obs : Observation}
    (h : Observes input obs) :
    obs.values =
      (List.range input.count.toNat).map (fun i =>
        { tag := OutputTag.int32,
          value := signed32 (u32LEAt input.data (4 * i)) }) := by
  have hc := decodeInt32s_of_admissible (admissible_of_observes h)
  unfold Observes at h
  rw [hc] at h
  injection h with hobs
  rw [← hobs]

theorem observes_tags {input : Input} {obs : Observation}
    (h : Observes input obs) :
    ∀ v ∈ obs.values, v.tag = OutputTag.int32 := by
  rw [observes_output_exact h]
  intro v hv
  simp only [List.mem_map] at hv
  obtain ⟨i, _, rfl⟩ := hv
  rfl

theorem observes_consumed {input : Input} {obs : Observation}
    (h : Observes input obs) :
    obs.consumed = 4 * input.count.toNat := by
  have hc := decodeInt32s_of_admissible (admissible_of_observes h)
  unfold Observes at h
  rw [hc] at h
  injection h with hobs
  rw [← hobs]

theorem observes_suffix {input : Input} {obs : Observation}
    (h : Observes input obs) :
    obs.rest = input.data.drop (4 * input.count.toNat) ∧
    input.data.take obs.consumed ++ obs.rest = input.data := by
  have hcons := observes_consumed h
  have hc := decodeInt32s_of_admissible (admissible_of_observes h)
  unfold Observes at h
  rw [hc] at h
  injection h with hobs
  constructor
  · rw [← hobs]
  · rw [hcons, ← hobs]
    exact List.take_append_drop (4 * input.count.toNat) input.data

theorem decode_trailing_bytes (input : Input) (suffix : Bytes)
    (h : Admissible input) :
    ∃ obs obs' : Observation,
      Observes input obs ∧
      Observes { input with data := input.data ++ suffix } obs' ∧
      obs'.values = obs.values ∧
      obs'.consumed = obs.consumed ∧
      obs'.rest = obs.rest ++ suffix := by
  have hadm : Admissible input := h
  obtain ⟨h0, hmax, hlen⟩ := h
  have h' : Admissible { input with data := input.data ++ suffix } := by
    refine ⟨h0, hmax, ?_⟩
    simp only [List.length_append]
    omega
  refine ⟨
    { values := (List.range input.count.toNat).map (fun i =>
        { tag := OutputTag.int32,
          value := signed32 (u32LEAt input.data (4 * i)) }),
      consumed := 4 * input.count.toNat,
      rest := input.data.drop (4 * input.count.toNat) },
    { values := (List.range input.count.toNat).map (fun i =>
        { tag := OutputTag.int32,
          value := signed32 (u32LEAt (input.data ++ suffix) (4 * i)) }),
      consumed := 4 * input.count.toNat,
      rest := (input.data ++ suffix).drop (4 * input.count.toNat) },
    ?_, ?_, ?_, ?_, ?_⟩
  · exact decodeInt32s_of_admissible hadm
  · exact decodeInt32s_of_admissible h'
  · apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    have h4 : 4 * i + 4 ≤ input.data.length := by
      have hle : i + 1 ≤ input.count.toNat := by omega
      have hmul : 4 * (i + 1) ≤ 4 * input.count.toNat :=
        Nat.mul_le_mul_left 4 hle
      omega
    exact congrArg (fun w => OutputValue.mk OutputTag.int32 (signed32 w))
      (u32LEAt_append_left input.data suffix (4 * i) h4)
  · rfl
  · rw [drop_append_of_le hlen]

theorem decode_min_int32 :
    decodeInt32s ⟨1, [0, 0, 0, 128]⟩ =
      .ok { values := [{ tag := OutputTag.int32, value := -2147483648 }],
            consumed := 4, rest := [] } := by
  decide

theorem decode_max_int32 :
    decodeInt32s ⟨1, [255, 255, 255, 127]⟩ =
      .ok { values := [{ tag := OutputTag.int32, value := 2147483647 }],
            consumed := 4, rest := [] } := by
  decide

theorem reject_negative_count (input : Input) (h : input.count < 0) :
    Rejects input ∧
    ∀ buffer : Buffer, applyDecode input buffer = (false, buffer) := by
  have hrej : Rejects input := by
    unfold Rejects decodeInt32s
    dsimp only
    rw [ite_eq_left (by omega : input.count < 0 ∨ maxCount < input.count)]
  refine ⟨hrej, ?_⟩
  intro buffer
  unfold applyDecode
  rw [show decodeInt32s input = .reject from hrej]

theorem reject_excessive_count (input : Input) (h : maxCount < input.count) :
    Rejects input ∧
    ∀ buffer : Buffer, applyDecode input buffer = (false, buffer) := by
  have hrej : Rejects input := by
    unfold Rejects decodeInt32s
    dsimp only
    rw [ite_eq_left (by omega : input.count < 0 ∨ maxCount < input.count)]
  refine ⟨hrej, ?_⟩
  intro buffer
  unfold applyDecode
  rw [show decodeInt32s input = .reject from hrej]

theorem reject_truncated (input : Input) (h0 : 0 ≤ input.count)
    (hmax : input.count ≤ maxCount)
    (hlen : input.data.length < 4 * input.count.toNat) :
    Rejects input ∧
    ∀ buffer : Buffer, applyDecode input buffer = (false, buffer) := by
  have hrej : Rejects input := by
    unfold Rejects decodeInt32s
    dsimp only
    rw [ite_eq_right (by omega : ¬ (input.count < 0 ∨ maxCount < input.count))]
    rw [ite_eq_left hlen]
  refine ⟨hrej, ?_⟩
  intro buffer
  unfold applyDecode
  rw [show decodeInt32s input = .reject from hrej]

theorem applyDecode_observes {input : Input} {obs : Observation}
    (h : Observes input obs) (buffer : Buffer) :
    applyDecode input buffer =
      (true, { output := obs.values, consumed := obs.consumed }) := by
  unfold Observes at h
  unfold applyDecode
  rw [h]

theorem reachable_success :
    Admissible (⟨1, [1, 0, 0, 0]⟩ : Input) ∧
    Observes ⟨1, [1, 0, 0, 0]⟩
      { values := [{ tag := OutputTag.int32, value := 1 }],
        consumed := 4, rest := [] } := by
  constructor
  · unfold Admissible
    decide
  · unfold Observes
    decide

theorem reachable_rejection : Rejects ⟨-1, []⟩ := by
  unfold Rejects decodeInt32s
  dsimp only
  rw [ite_eq_left (by decide : (-1 : Int) < 0 ∨ maxCount < (-1 : Int))]

theorem admissible_iff_not_rejects (input : Input) :
    Admissible input ↔ ¬ Rejects input := by
  constructor
  · intro h hrej
    obtain ⟨obs, hok⟩ := (admissible_iff_observes input).mp h
    unfold Rejects at hrej
    unfold Observes at hok
    rw [hok] at hrej
    cases hrej
  · intro hn
    unfold Rejects at hn
    cases h : decodeInt32s input with
    | ok obs => exact (admissible_iff_observes input).mpr ⟨obs, h⟩
    | reject => exact absurd h hn

theorem observes_or_rejects (input : Input) :
    (∃ obs : Observation, Observes input obs) ∨ Rejects input := by
  unfold Observes Rejects
  cases h : decodeInt32s input with
  | ok obs => exact Or.inl ⟨obs, rfl⟩
  | reject => exact Or.inr rfl

theorem observes_length {input : Input} {obs : Observation}
    (h : Observes input obs) :
    obs.values.length = input.count.toNat := by
  rw [observes_output_exact h, List.length_map, List.length_range]


end ParquetSpec.Int32
