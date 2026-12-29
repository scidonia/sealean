/-
The bounded Parquet decoding model.

Supported subset: flat schema, required and optional columns, PLAIN and
dictionary value encodings (PLAIN_DICTIONARY/RLE_DICTIONARY), RLE boolean
values, Snappy decompression, and RLE/bit-packed definition levels for optional
columns. Page payloads handed to `FileModel.toRelation` are uncompressed and
normalized to the DATA_PAGE v1 layout; `File.lean` performs Snappy
decompression and v2 level/value separation. `FileModel.toRelation` transposes
decoded columns into the relation defined in `ParquetSpec.Core`.

The Thrift Compact metadata layout and file offsets are checked by the C
reader in this slice; the abstract file model below is the semantic target
for that reader and is the interface the CTT and Iris/ReLoC views will refine.
-/

import ParquetSpec.Core

namespace ParquetSpec

/-- Read eight-bit blocks. -/
def readU8 : Bytes → Option (Byte × Bytes)
  | [] => none
  | b :: rest => some (b, rest)

def readU32LE : Bytes → Option (UInt32 × Bytes)
  | b0 :: b1 :: b2 :: b3 :: rest =>
      some (UInt32.ofNat (b0.toNat + 256 * b1.toNat +
        65536 * b2.toNat + 16777216 * b3.toNat), rest)
  | _ => none

def readU64LE : Bytes → Option (UInt64 × Bytes)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      some (UInt64.ofNat (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat +
        16777216 * b3.toNat + 4294967296 * b4.toNat +
        1099511627776 * b5.toNat + 281474976710656 * b6.toNat +
        72057594037927936 * b7.toNat), rest)
  | _ => none

def signed32 (raw : UInt32) : Int :=
  let n := raw.toNat
  if n < 2^31 then (n : Int) else (n : Int) - 2^32

def signed64 (raw : UInt64) : Int :=
  let n := raw.toNat
  if n < 2^63 then (n : Int) else (n : Int) - 2^64

def decodeBooleans (count : Nat) (data : Bytes) : Option (List Value × Bytes) :=
  let needed := (count + 7) / 8
  if data.length < needed then none
  else
    let values := (List.range count).map (fun i =>
      let byte := (listGet? data (i / 8)).getD 0
      Value.boolean (((byte.toNat / 2^(i % 8)) % 2) == 1))
    some (values, data.drop needed)

def decodeInt32s (count : Nat) (data : Bytes) : Option (List Value × Bytes) :=
  match count with
  | 0 => some ([], data)
  | k + 1 =>
      match readU32LE data with
      | none => none
      | some (raw, rest) =>
          match decodeInt32s k rest with
          | none => none
          | some (values, rest2) => some (Value.int32 (signed32 raw) :: values, rest2)

def decodeInt64s (count : Nat) (data : Bytes) : Option (List Value × Bytes) :=
  match count with
  | 0 => some ([], data)
  | k + 1 =>
      match readU64LE data with
      | none => none
      | some (raw, rest) =>
          match decodeInt64s k rest with
          | none => none
          | some (values, rest2) => some (Value.int64 (signed64 raw) :: values, rest2)

def decodeFloats (count : Nat) (data : Bytes) : Option (List Value × Bytes) :=
  match count with
  | 0 => some ([], data)
  | k + 1 =>
      match readU32LE data with
      | none => none
      | some (bits, rest) =>
          match decodeFloats k rest with
          | none => none
          | some (values, rest2) => some (Value.float32 bits :: values, rest2)

def decodeDoubles (count : Nat) (data : Bytes) : Option (List Value × Bytes) :=
  match count with
  | 0 => some ([], data)
  | k + 1 =>
      match readU64LE data with
      | none => none
      | some (bits, rest) =>
          match decodeDoubles k rest with
          | none => none
          | some (values, rest2) => some (Value.float64 bits :: values, rest2)

def decodeByteArrays (count : Nat) (data : Bytes) : Option (List Value × Bytes) :=
  match count with
  | 0 => some ([], data)
  | k + 1 =>
      match readU32LE data with
      | none => none
      | some (len, rest) =>
          let n := len.toNat
          if rest.length < n then none
          else
            let payload := rest.take n
            let rest2 := rest.drop n
            match decodeByteArrays k rest2 with
            | none => none
            | some (values, rest3) => some (Value.bytes payload :: values, rest3)

def decodeFixedLenBytes (len count : Nat) (data : Bytes) : Option (List Value × Bytes) :=
  match count with
  | 0 => some ([], data)
  | k + 1 =>
      if data.length < len then none
      else
        let payload := data.take len
        let rest := data.drop len
        match decodeFixedLenBytes len k rest with
        | none => none
        | some (values, rest2) => some (Value.bytes payload :: values, rest2)

/-- Decode `count` PLAIN values of a physical type, returning the values and
the unconsumed bytes. -/
def decodePlain (ty : PhysicalType) (data : Bytes) (count : Nat) :
    Option (List Value × Bytes) :=
  match ty with
  | .boolean => decodeBooleans count data
  | .int32 => decodeInt32s count data
  | .int64 => decodeInt64s count data
  | .float => decodeFloats count data
  | .double => decodeDoubles count data
  | .byteArray => decodeByteArrays count data
  | .fixedLenByteArray len => decodeFixedLenBytes len count data

theorem decodeBooleans_length (count : Nat) (data : Bytes) (values : List Value)
    (rest : Bytes) (h : decodeBooleans count data = some (values, rest)) :
    values.length = count := by
  unfold decodeBooleans at h
  dsimp only at h
  by_cases hlt : data.length < (count + 7) / 8
  · rw [ite_eq_left hlt] at h
    simp at h
  · rw [ite_eq_right hlt] at h
    simp at h
    rcases h with ⟨rfl, rfl⟩
    simp

theorem decodeInt32s_length : ∀ (count : Nat) (data : Bytes) (values : List Value)
    (rest : Bytes), decodeInt32s count data = some (values, rest) →
      values.length = count := by
  intro count
  induction count with
  | zero =>
      intro data values rest h
      simp [decodeInt32s] at h
      rcases h with ⟨rfl, rfl⟩
      simp
  | succ k ih =>
      intro data values rest h
      cases hread : readU32LE data with
      | none => simp [decodeInt32s, hread] at h
      | some pair =>
          rcases pair with ⟨raw, restData⟩
          cases hdec : decodeInt32s k restData with
          | none => simp [decodeInt32s, hread, hdec] at h
          | some decoded =>
              rcases decoded with ⟨vals, rest2⟩
              simp [decodeInt32s, hread, hdec] at h
              rcases h with ⟨rfl, rfl⟩
              have hv := ih restData vals rest2 hdec
              simp [hv]

theorem decodeInt64s_length : ∀ (count : Nat) (data : Bytes) (values : List Value)
    (rest : Bytes), decodeInt64s count data = some (values, rest) →
      values.length = count := by
  intro count
  induction count with
  | zero =>
      intro data values rest h
      simp [decodeInt64s] at h
      rcases h with ⟨rfl, rfl⟩
      simp
  | succ k ih =>
      intro data values rest h
      cases hread : readU64LE data with
      | none => simp [decodeInt64s, hread] at h
      | some pair =>
          rcases pair with ⟨raw, restData⟩
          cases hdec : decodeInt64s k restData with
          | none => simp [decodeInt64s, hread, hdec] at h
          | some decoded =>
              rcases decoded with ⟨vals, rest2⟩
              simp [decodeInt64s, hread, hdec] at h
              rcases h with ⟨rfl, rfl⟩
              have hv := ih restData vals rest2 hdec
              simp [hv]

theorem decodeFloats_length : ∀ (count : Nat) (data : Bytes) (values : List Value)
    (rest : Bytes), decodeFloats count data = some (values, rest) →
      values.length = count := by
  intro count
  induction count with
  | zero =>
      intro data values rest h
      simp [decodeFloats] at h
      rcases h with ⟨rfl, rfl⟩
      simp
  | succ k ih =>
      intro data values rest h
      cases hread : readU32LE data with
      | none => simp [decodeFloats, hread] at h
      | some pair =>
          rcases pair with ⟨bits, restData⟩
          cases hdec : decodeFloats k restData with
          | none => simp [decodeFloats, hread, hdec] at h
          | some decoded =>
              rcases decoded with ⟨vals, rest2⟩
              simp [decodeFloats, hread, hdec] at h
              rcases h with ⟨rfl, rfl⟩
              have hv := ih restData vals rest2 hdec
              simp [hv]

theorem decodeDoubles_length : ∀ (count : Nat) (data : Bytes) (values : List Value)
    (rest : Bytes), decodeDoubles count data = some (values, rest) →
      values.length = count := by
  intro count
  induction count with
  | zero =>
      intro data values rest h
      simp [decodeDoubles] at h
      rcases h with ⟨rfl, rfl⟩
      simp
  | succ k ih =>
      intro data values rest h
      cases hread : readU64LE data with
      | none => simp [decodeDoubles, hread] at h
      | some pair =>
          rcases pair with ⟨bits, restData⟩
          cases hdec : decodeDoubles k restData with
          | none => simp [decodeDoubles, hread, hdec] at h
          | some decoded =>
              rcases decoded with ⟨vals, rest2⟩
              simp [decodeDoubles, hread, hdec] at h
              rcases h with ⟨rfl, rfl⟩
              have hv := ih restData vals rest2 hdec
              simp [hv]

theorem decodeByteArrays_length : ∀ (count : Nat) (data : Bytes) (values : List Value)
    (rest : Bytes), decodeByteArrays count data = some (values, rest) →
      values.length = count := by
  intro count
  induction count with
  | zero =>
      intro data values rest h
      simp [decodeByteArrays] at h
      rcases h with ⟨rfl, rfl⟩
      simp
  | succ k ih =>
      intro data values rest h
      cases hread : readU32LE data with
      | none => simp [decodeByteArrays, hread] at h
      | some pair =>
          rcases pair with ⟨len, restData⟩
          by_cases hlen : restData.length < len.toNat
          · simp [decodeByteArrays, hread, hlen] at h
          · cases hdec : decodeByteArrays k (restData.drop len.toNat) with
            | none => simp [decodeByteArrays, hread, hlen, hdec] at h
            | some decoded =>
                rcases decoded with ⟨vals, rest3⟩
                simp [decodeByteArrays, hread, hlen, hdec] at h
                rcases h with ⟨rfl, rfl⟩
                have hv := ih _ vals rest3 hdec
                simp [hv]

theorem decodeFixedLenBytes_length : ∀ (len count : Nat) (data : Bytes)
    (values : List Value) (rest : Bytes),
    decodeFixedLenBytes len count data = some (values, rest) →
      values.length = count := by
  intro len count
  induction count with
  | zero =>
      intro data values rest h
      simp [decodeFixedLenBytes] at h
      rcases h with ⟨rfl, rfl⟩
      simp
  | succ k ih =>
      intro data values rest h
      by_cases hlt : data.length < len
      · simp [decodeFixedLenBytes, hlt] at h
      · cases hdec : decodeFixedLenBytes len k (data.drop len) with
        | none => simp [decodeFixedLenBytes, hlt, hdec] at h
        | some decoded =>
            rcases decoded with ⟨vals, rest2⟩
            simp [decodeFixedLenBytes, hlt, hdec] at h
            rcases h with ⟨rfl, rfl⟩
            have hv := ih _ vals rest2 hdec
            simp [hv]

/-- Every PLAIN decoder returns exactly the requested number of values. -/
theorem decodePlain_length (ty : PhysicalType) (data : Bytes) (count : Nat)
    (values : List Value) (rest : Bytes)
    (h : decodePlain ty data count = some (values, rest)) : values.length = count := by
  cases ty with
  | boolean => exact decodeBooleans_length count data values rest h
  | int32 => exact decodeInt32s_length count data values rest h
  | int64 => exact decodeInt64s_length count data values rest h
  | float => exact decodeFloats_length count data values rest h
  | double => exact decodeDoubles_length count data values rest h
  | byteArray => exact decodeByteArrays_length count data values rest h
  | fixedLenByteArray len => exact decodeFixedLenBytes_length len count data values rest h

/-- A varint with an explicit fuel bound; each byte consumes one unit. -/
def decodeVarintAux (fuel : Nat) (data : Bytes) (shift acc : Nat) :
    Option (Nat × Bytes) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      match data with
      | [] => none
      | b :: rest =>
          let part := b.toNat % 128
          let acc' := acc + part * 2^shift
          if b.toNat < 128 then some (acc', rest)
          else if shift >= 63 then none
          else decodeVarintAux fuel rest (shift + 7) acc'

def decodeVarint (data : Bytes) : Option (Nat × Bytes) :=
  decodeVarintAux (data.length + 1) data 0 0

/-- Read a small little-endian integer from a byte list. -/
def readLEBytesAux (data : Bytes) (need index acc : Nat) :
    Option (Nat × Bytes) :=
  match need with
  | 0 => some (acc, data)
  | k + 1 =>
      match data with
      | [] => none
      | b :: rest =>
          readLEBytesAux rest k (index + 1) (acc + b.toNat * 2^(8 * index))

/-- Read one Snappy length varint from an array at a position. -/
def snappyVarint (input : Array Byte) (start : Nat) : Option (Nat × Nat) :=
  let rec go (fuel pos shift acc : Nat) : Option (Nat × Nat) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
        match input[pos]? with
        | none => none
        | some b =>
            if shift >= 32 then none
            else
              let part := b.toNat % 128
              let acc' := acc + part * 2^shift
              if b.toNat < 128 then some (acc', pos + 1)
              else go fuel (pos + 1) (shift + 7) acc'
  go 10 start 0 0

/-- Read a little-endian integer from an array. -/
def snappyReadLE (input : Array Byte) (pos need : Nat) : Option (Nat × Nat) :=
  let rec go (k i acc : Nat) : Option (Nat × Nat) :=
    match k with
    | 0 => some (acc, pos + i)
    | k + 1 =>
        match input[pos + i]? with
        | none => none
        | some b => go k (i + 1) (acc + b.toNat * 2^(8 * i))
  go need 0 0

/-- Copy `count` bytes from `offset` behind the end of `out`. -/
def snappyCopy (out : Array Byte) (offset : Nat) : Nat → Option (Array Byte)
  | 0 => some out
  | count + 1 =>
      if offset == 0 || offset > out.size then none
      else
        match out[out.size - offset]? with
        | none => none
        | some b =>
            match snappyCopy (out.push b) offset count with
            | none => none
            | some out' => some out'

def snappyAppendBytes (out : Array Byte) : List Byte → Array Byte
  | [] => out
  | b :: rest => snappyAppendBytes (out.push b) rest

/-- Decode one raw Snappy block into bytes. -/
def snappyDecodeLoop (input : Array Byte) (expected : Nat) (out : Array Byte)
    (pos : Nat) : Nat → Option (Array Byte)
  | 0 => none
  | fuel + 1 =>
      if pos >= input.size then
        if out.size == expected then some out else none
      else
        match input[pos]? with
        | none => none
        | some tag =>
            let tagType := tag.toNat % 4
            if tagType == 0 then
              let code := tag.toNat / 4
              let literalLength :=
                if code < 60 then some (code + 1, pos + 1)
                else
                  let extra := code - 59
                  if extra > 4 then none
                  else
                    match snappyReadLE input (pos + 1) extra with
                    | none => none
                    | some (raw, after) => some (raw + 1, after)
              match literalLength with
              | none => none
              | some (length, afterLength) =>
                  if afterLength + length > input.size ||
                     out.size + length > expected then none
                  else
                    let chunk := (input.toList.drop afterLength).take length
                    snappyDecodeLoop input expected
                      (snappyAppendBytes out chunk) (afterLength + length) fuel
            else
              let copyInfo :=
                if tagType == 1 then
                  match input[pos + 1]? with
                  | none => none
                  | some b =>
                      let length := 4 + ((tag.toNat / 4) % 8)
                      let offset := (tag.toNat / 32) * 256 + b.toNat
                      some (length, offset, pos + 2)
                else if tagType == 2 then
                  match snappyReadLE input (pos + 1) 2 with
                  | none => none
                  | some (offset, after) =>
                      some (1 + tag.toNat / 4, offset, after)
                else
                  match snappyReadLE input (pos + 1) 4 with
                  | none => none
                  | some (offset, after) =>
                      some (1 + tag.toNat / 4, offset, after)
              match copyInfo with
              | none => none
              | some (length, offset, after) =>
                  if out.size + length > expected then none
                  else
                    match snappyCopy out offset length with
                    | none => none
                    | some out' =>
                        snappyDecodeLoop input expected out' after fuel

def decompressSnappy (data : Bytes) : Option Bytes :=
  let input := data.toArray
  match snappyVarint input 0 with
  | none => none
  | some (expected, pos) =>
      if expected > 1073741824 then none
      else
        match snappyDecodeLoop input expected (Array.mk ([] : List Byte)) pos (input.size + 1) with
        | none => none
        | some out => some out.toList

def bitAt (data : Bytes) (bitIndex : Nat) : Nat :=
  let byte := (listGet? data (bitIndex / 8)).getD 0
  (byte.toNat / 2^(bitIndex % 8)) % 2

def unpackBitsAux (data : Bytes) (width : Nat) (valueIndex : Nat) :
    Nat → Nat → Nat
  | 0, acc => acc
  | bit + 1, acc =>
      unpackBitsAux data width valueIndex bit
        (acc + bitAt data (valueIndex * width + bit) * 2^bit)

def unpackBits (data : Bytes) (width : Nat) (valueIndex : Nat) : Nat :=
  unpackBitsAux data width valueIndex width 0

/-- RLE/bit-packed hybrid decoder for arbitrary bit widths. -/
def decodeHybridAux (fuel : Nat) (data : Bytes) (width need : Nat)
    (acc : List Nat) : Option (List Nat × Bytes) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      if need == 0 then some (acc, data)
      else
        match decodeVarint data with
        | none => none
        | some (header, rest) =>
            if header % 2 == 0 then
              let run := header / 2
              if run == 0 then none
              else
                let byteWidth := (width + 7) / 8
                match readLEBytesAux rest byteWidth 0 0 with
                | none => none
                | some (raw, rest2) =>
                    let value := if width == 0 then 0 else raw % 2^width
                    let take := min run need
                    decodeHybridAux fuel rest2 width (need - take)
                      (acc ++ List.replicate take value)
            else
              let groups := header / 2
              if groups == 0 then none
              else
                let totalBits := groups * 8 * width
                let totalBytes := (totalBits + 7) / 8
                if rest.length < totalBytes then none
                else
                  let packed := rest.take totalBytes
                  let rest2 := rest.drop totalBytes
                  let take := min (groups * 8) need
                  let values := (List.range take).map (fun i => unpackBits packed width i)
                  decodeHybridAux fuel rest2 width (need - take) (acc ++ values)

def decodeHybrid (data : Bytes) (width need : Nat) :
    Option (List Nat × Bytes) :=
  decodeHybridAux (data.length + need + 1) data width need []

/-- RLE/bit-packed hybrid decoder for definition levels of width one. -/
def decodeHybrid1 (data : Bytes) (need : Nat) : Option (List Bool × Bytes) :=
  match decodeHybrid data 1 need with
  | none => none
  | some (values, rest) => some (values.map (fun n => n != 0), rest)

/-- Decode the definition levels of a DATA_PAGE v1 payload. The page prefix is
a little-endian 32-bit byte count followed by the hybrid level bytes. -/
def decodeDefinitionLevelsV1 (payload : Bytes) (count : Nat) :
    Option (List Bool × Bytes) :=
  match readU32LE payload with
  | none => none
  | some (len, rest) =>
      let n := len.toNat
      if rest.length < n then none
      else
        let levelBytes := rest.take n
        let rest2 := rest.drop n
        match decodeHybrid1 levelBytes count with
        | none => none
        | some (levels, _) => some (levels, rest2)

def countDefined : List Bool → Nat
  | [] => 0
  | true :: rest => countDefined rest + 1
  | false :: rest => countDefined rest

def weaveCells : List Bool → List Value → Option (List Cell)
  | [], [] => some []
  | [], _ :: _ => none
  | false :: levels, values =>
      match weaveCells levels values with
      | none => none
      | some cells => some (none :: cells)
  | true :: _levels, [] => none
  | true :: levels, v :: values =>
      match weaveCells levels values with
      | none => none
      | some cells => some (some v :: cells)

/-- The encoding of a data page in the supported subset. -/
inductive Encoding where
  | plain
  | plainDictionary
  | rle
  | rleDictionary
  | other (code : Nat)
deriving Repr, DecidableEq, BEq

def encodingOfNat : Nat → Encoding
  | 0 => .plain
  | 2 => .plainDictionary
  | 3 => .rle
  | 8 => .rleDictionary
  | code => .other code

def decodeRleBooleans (data : Bytes) (count : Nat) :
    Option (List Value × Bytes) :=
  match readU32LE data with
  | none => none
  | some (len, rest) =>
      let n := len.toNat
      if rest.length < n then none
      else
        let stream := rest.take n
        let rest2 := rest.drop n
        match decodeHybrid stream 1 count with
        | none => none
        | some (values, _) =>
            some (values.map (fun v => Value.boolean (v != 0)), rest2)

def decodeDictionaryValues (dictionary : List Value) (data : Bytes)
    (count : Nat) : Option (List Value) :=
  match data with
  | [] => none
  | widthByte :: rest =>
      let width := widthByte.toNat
      if width > 32 then none
      else
        match decodeHybrid rest width count with
        | none => none
        | some (indices, _) =>
            let rec collect (indices : List Nat) (acc : List Value) :
                Option (List Value) :=
              match indices with
              | [] => some acc
              | index :: more =>
                  match listGet? dictionary index with
                  | none => none
                  | some value => collect more (acc ++ [value])
            collect indices []

def decodeValueStream (col : Column) (dictionary : Option (List Value))
    (encoding : Encoding) (data : Bytes) (count : Nat) :
    Option (List Value × Bytes) :=
  match encoding with
  | .plain => decodePlain col.physicalType data count
  | .plainDictionary =>
      match dictionary with
      | none => none
      | some values =>
          match decodeDictionaryValues values data count with
          | none => none
          | some decoded => some (decoded, [])
  | .rleDictionary =>
      match dictionary with
      | none => none
      | some values =>
          match decodeDictionaryValues values data count with
          | none => none
          | some decoded => some (decoded, [])
  | .rle =>
      match col.physicalType with
      | .boolean => decodeRleBooleans data count
      | _ => none
  | .other _ => none

/-- Decode one page payload into the cell sequence for its column. A required
column has no definition level prefix; an optional column carries the v1
level prefix and definition bits. -/
def decodePageValues (col : Column) (dictionary : Option (List Value))
    (encoding : Encoding) (payload : Bytes) (numValues : Nat) :
    Option (List Cell) :=
  match col.repetition with
  | .required =>
      match decodeValueStream col dictionary encoding payload numValues with
      | some (values, rest) =>
          if rest.isEmpty then some (values.map some) else none
      | none => none
  | .optional =>
      match decodeDefinitionLevelsV1 payload numValues with
      | none => none
      | some (levels, rest) =>
          let defined := countDefined levels
          match decodeValueStream col dictionary encoding rest defined with
          | none => none
          | some (values, rest2) =>
              if rest2.isEmpty then weaveCells levels values else none
  | .repeated => none

/-- Whether a page is a dictionary page or a data page. -/
inductive PageKind where
  | dictionary
  | data
deriving Repr, DecidableEq, BEq

/-- One page: its kind, metadata, and uncompressed payload. -/
structure PageData where
  numValues : Nat
  encoding : Encoding
  payload : Bytes
  kind : PageKind := .data
deriving Repr, DecidableEq

structure ColumnChunk where
  column : Column
  pages : List PageData
deriving Repr, DecidableEq

structure RowGroup where
  columns : List ColumnChunk
  numRows : Nat
deriving Repr, DecidableEq

structure FileModel where
  schema : Schema
  rowGroups : List RowGroup
deriving Repr, DecidableEq

/-- Decode every page of a column chunk into one column's cells, threading the
dictionary page through the data pages that follow it. -/
def decodeColumnChunk (chunk : ColumnChunk) : Option (List Cell) :=
  let rec go (pages : List PageData) (dictionary : Option (List Value))
      (acc : List Cell) : Option (List Cell) :=
    match pages with
    | [] => some acc
    | page :: rest =>
        match page.kind with
        | .dictionary =>
            match decodePlain chunk.column.physicalType page.payload page.numValues with
            | some (values, restBytes) =>
                if restBytes.isEmpty then go rest (some values) acc else none
            | none => none
        | .data =>
            match decodePageValues chunk.column dictionary page.encoding
                page.payload page.numValues with
            | none => none
            | some cells => go rest dictionary (acc ++ cells)
  go chunk.pages none []

/-- Read cell `i` from every decoded column. -/
def rowAt (columns : List (List Cell)) (i : Nat) : Row :=
  columns.map (fun column => (listGet? column i).getD none)

/-- Transpose decoded columns into rows, requiring every column to have the
declared row count. -/
def transposeColumns (columns : List (List Cell)) (numRows : Nat) : Option (List Row) :=
  if columns.all (fun column => column.length == numRows) then
    some ((List.range numRows).map (rowAt columns))
  else
    none

/-- Decode one row group after checking that its chunks match the schema
column order. -/
def decodeRowGroup (schema : Schema) (group : RowGroup) : Option (List Row) :=
  if group.columns.length != schema.columns.length then none
  else
    let rec collect (expected : List Column) (chunks : List ColumnChunk)
        (decoded : List (List Cell)) : Option (List (List Cell)) :=
      match expected, chunks with
      | [], [] => some decoded
      | col :: cols, chunk :: rest =>
          if chunk.column == col then
            match decodeColumnChunk chunk with
            | none => none
            | some cells => collect cols rest (decoded ++ [cells])
          else none
      | _, _ => none
    match collect schema.columns group.columns [] with
    | none => none
    | some columns => transposeColumns columns group.numRows

/-- Decode every row group and flatten them in file order into the relation. -/
def FileModel.toRelation (model : FileModel) : Option Relation :=
  let rec groups (schema : Schema) (gs : List RowGroup) (acc : List Row) :
      Option (List Row) :=
    match gs with
    | [] => some acc
    | group :: rest =>
        match decodeRowGroup schema group with
        | none => none
        | some rows => groups schema rest (acc ++ rows)
  match groups model.schema model.rowGroups [] with
  | none => none
  | some rows =>
      let relation : Relation := { schema := model.schema, rows := rows }
      if relation.WellFormed = true then some relation else none

theorem toRelation_wellFormed {model : FileModel} {relation : Relation}
    (h : model.toRelation = some relation) : relation.WellFormed = true := by
  unfold FileModel.toRelation at h
  split at h
  · simp at h
  · rename_i rows hrows
    dsimp only at h
    by_cases hwf : ({ schema := model.schema, rows := rows } : Relation).WellFormed = true
    · rw [ite_eq_left hwf] at h
      simp at h
      subst h
      exact hwf
    · rw [ite_eq_right hwf] at h
      simp at h

end ParquetSpec
