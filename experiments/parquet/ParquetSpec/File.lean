/-
Executable decoding of the bounded Parquet subset from bytes to a relation.

This module parses the Parquet footer (Thrift Compact), checks the flat schema,
row-group and column-chunk metadata, reads dictionary, DATA_PAGE v1 and
DATA_PAGE v2 pages, applies Snappy decompression where needed, and then uses
the page decoder in `ParquetSpec.Decode`. Unknown non-essential Thrift fields
are skipped; unsupported encodings and codecs are refused.
-/

import ParquetSpec.Decode

namespace ParquetSpec

structure Cursor where
  bytes : Bytes
  pos : Nat
deriving Repr

def Cursor.remaining (c : Cursor) : Nat := c.bytes.length - c.pos

def Cursor.readByte (c : Cursor) : Option (Byte × Cursor) :=
  match listGet? c.bytes c.pos with
  | none => none
  | some b => some (b, { c with pos := c.pos + 1 })

def Cursor.readN (c : Cursor) (n : Nat) : Option (Bytes × Cursor) :=
  if n > c.bytes.length - c.pos then none
  else some ((c.bytes.drop c.pos).take n, { c with pos := c.pos + n })

def Cursor.readVarintAux (fuel : Nat) (shift acc : Nat) (c : Cursor) :
    Option (Nat × Cursor) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      match c.readByte with
      | none => none
      | some (b, c1) =>
          let part := b.toNat % 128
          let acc' := acc + part * 2^shift
          if b.toNat < 128 then some (acc', c1)
          else if shift >= 63 then none
          else Cursor.readVarintAux fuel (shift + 7) acc' c1

def Cursor.readVarint (c : Cursor) : Option (Nat × Cursor) :=
  Cursor.readVarintAux (c.remaining + 1) 0 0 c

def Cursor.readNatZigzag (c : Cursor) : Option (Nat × Cursor) :=
  match c.readVarint with
  | none => none
  | some (raw, c1) =>
      if raw % 2 == 0 then some (raw / 2, c1)
      else
        if raw == 1 then some (0, c1) else none

def Cursor.readU32LE (c : Cursor) : Option (UInt32 × Cursor) :=
  match c.readN 4 with
  | none => none
  | some (bs, c1) =>
      match _root_.ParquetSpec.readU32LE bs with
      | some (v, _) => some (v, c1)
      | none => none

def Cursor.readString (c : Cursor) : Option (String × Cursor) :=
  match c.readVarint with
  | none => none
  | some (n, c1) =>
      match c1.readN n with
      | none => none
      | some (bs, c2) =>
          some (String.ofList (bs.map (fun b => Char.ofNat b.toNat)), c2)

/-- Write a little-endian 32-bit length prefix. -/
def writeU32LE (n : Nat) : Bytes :=
  [UInt8.ofNat (n % 256),
   UInt8.ofNat ((n / 256) % 256),
   UInt8.ofNat ((n / 65536) % 256),
   UInt8.ofNat ((n / 16777216) % 256)]

def Cursor.readListHeader (c : Cursor) : Option (Nat × Nat × Cursor) :=
  match c.readByte with
  | none => none
  | some (b, c1) =>
      let kind := b.toNat % 16
      let short := b.toNat / 16
      if short < 15 then some (kind, short, c1)
      else
        match c1.readVarint with
        | none => none
        | some (n, c2) => some (kind, n, c2)

/-- One Thrift Compact field header or the stop byte. -/
inductive FieldHeader where
  | stop
  | field (id : Nat) (kind : Nat)
deriving Repr

def Cursor.readFieldHeader (lastId : Nat) (c : Cursor) :
    Option (FieldHeader × Nat × Cursor) :=
  match c.readByte with
  | none => none
  | some (b, c1) =>
      if b.toNat == 0 then some (.stop, lastId, c1)
      else
        let kind := b.toNat % 16
        let delta := b.toNat / 16
        if delta == 0 then
          match c1.readNatZigzag with
          | none => none
          | some (fid, c2) => some (.field fid kind, fid, c2)
        else
          let fid := lastId + delta
          some (.field fid kind, fid, c1)

/-- Step over a list of unknown fields using a supplied field skipper. -/
def Cursor.skipListWith (step : Nat → Nat → Bool → Cursor → Option Cursor)
    (fuel elemKind : Nat) : Nat → Cursor → Option Cursor
  | 0, c => some c
  | n + 1, c =>
      match step fuel elemKind true c with
      | none => none
      | some c1 => Cursor.skipListWith step fuel elemKind n c1

/-- Step over a map of unknown fields using a supplied field skipper. -/
def Cursor.skipMapWith (step : Nat → Nat → Bool → Cursor → Option Cursor)
    (fuel keyKind valKind : Nat) : Nat → Cursor → Option Cursor
  | 0, c => some c
  | n + 1, c =>
      match step fuel keyKind true c with
      | none => none
      | some c1 =>
          match step fuel valKind true c1 with
          | none => none
          | some c2 => Cursor.skipMapWith step fuel keyKind valKind n c2

/-- Step over a struct of unknown fields using a supplied field skipper. -/
def Cursor.skipStructWith (step : Nat → Nat → Bool → Cursor → Option Cursor)
    (fuel last : Nat) (c : Cursor) : Option Cursor :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      match c.readFieldHeader last with
      | none => none
      | some (.stop, _, c1) => some c1
      | some (.field _ k, last', c1) =>
          match step fuel k false c1 with
          | none => none
          | some c2 => Cursor.skipStructWith step fuel last' c2

/-- Skip a field whose type is not needed by the bounded reader. -/
partial def Cursor.skipField (fuel : Nat) (kind : Nat) (inCollection : Bool)
    (c : Cursor) : Option Cursor :=
  if kind == 1 || kind == 2 then
    if inCollection then
      match c.readByte with
      | some (_, c1) => some c1
      | none => none
    else some c
  else if kind == 3 then
    match c.readByte with
    | some (_, c1) => some c1
    | none => none
  else if kind == 4 || kind == 5 || kind == 6 then
    match c.readVarint with
    | some (_, c1) => some c1
    | none => none
  else if kind == 7 then
    match c.readN 8 with
    | some (_, c1) => some c1
    | none => none
  else if kind == 8 then
    match c.readVarint with
    | some (n, c1) =>
        match c1.readN n with
        | some (_, c2) => some c2
        | none => none
    | none => none
  else if kind == 9 || kind == 10 then
    match c.readListHeader with
    | none => none
    | some (elemKind, n, c1) =>
        Cursor.skipListWith Cursor.skipField (fuel + n) elemKind n c1
  else if kind == 11 then
    match c.readVarint with
    | none => none
    | some (n, c1) =>
        if n == 0 then some c1
        else
          match c1.readByte with
          | none => none
          | some (kv, c2) =>
              let keyKind := kv.toNat / 16
              let valKind := kv.toNat % 16
              Cursor.skipMapWith Cursor.skipField (fuel + n) keyKind valKind n c2
  else if kind == 12 then
    Cursor.skipStructWith Cursor.skipField fuel 0 c
  else none

def Cursor.skipUnknown (kind : Nat) (c : Cursor) : Option Cursor :=
  c.skipField (c.remaining + 1) kind false

structure RawSchemaElement where
  physicalType? : Option Nat := none
  typeLength? : Option Nat := none
  repetition? : Option Nat := none
  name : String := ""
  numChildren? : Option Nat := none
  converted? : Option Nat := none
deriving Repr

def parseSchemaElement (fuel : Nat) (c : Cursor) : Option (RawSchemaElement × Cursor) :=
  let rec go (fuel : Nat) (last : Nat) (e : RawSchemaElement) (c : Cursor) :
      Option (RawSchemaElement × Cursor) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
        match c.readFieldHeader last with
        | none => none
        | some (.stop, _, c1) => some (e, c1)
        | some (.field id kind, last', c1) =>
            if id == 1 && kind == 5 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { e with physicalType? := some v } c2
              | none => none
            else if id == 2 && kind == 5 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { e with typeLength? := some v } c2
              | none => none
            else if id == 3 && kind == 5 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { e with repetition? := some v } c2
              | none => none
            else if id == 4 && kind == 8 then
              match c1.readString with
              | some (s, c2) => go fuel last' { e with name := s } c2
              | none => none
            else if id == 5 && kind == 5 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { e with numChildren? := some v } c2
              | none => none
            else if id == 6 && kind == 5 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { e with converted? := some v } c2
              | none => none
            else
              match c1.skipUnknown kind with
              | none => none
              | some c2 => go fuel last' e c2
  go fuel 0 {} c

def parseSchemaList (fuel : Nat) : Nat → Cursor → Option (List RawSchemaElement × Cursor)
  | 0, c => some ([], c)
  | n + 1, c =>
      match parseSchemaElement fuel c with
      | none => none
      | some (e, c1) =>
          match parseSchemaList fuel n c1 with
          | none => none
          | some (es, c2) => some (e :: es, c2)

structure RawColumnMeta where
  type? : Option Nat := none
  hasPlain : Bool := false
  pathCount : Nat := 0
  path : String := ""
  codec? : Option Nat := none
  numValues? : Option Nat := none
  dataPageOffset? : Option Nat := none
  dictionaryPageOffset? : Option Nat := none
deriving Repr

def parseEncodingList (fuel : Nat) : Nat → Cursor → Option (Bool × Cursor)
  | 0, c => some (false, c)
  | n + 1, c =>
      match c.readNatZigzag with
      | none => none
      | some (v, c1) =>
          match parseEncodingList fuel n c1 with
          | none => none
          | some (seen, c2) => some (seen || v == 0, c2)

def parsePathList (fuel : Nat) : Nat → Cursor → Option (Nat × String × Cursor)
  | 0, c => some (0, "", c)
  | n + 1, c =>
      match c.readString with
      | none => none
      | some (s, c1) =>
          match parsePathList fuel n c1 with
          | none => none
          | some (count, first, c2) =>
              if count == 0 then some (count + 1, s, c2)
              else some (count + 1, first, c2)

def parseColumnMetadata (fuel : Nat) (c : Cursor) :
    Option (RawColumnMeta × Cursor) :=
  let rec go (fuel : Nat) (last : Nat) (m : RawColumnMeta) (c : Cursor) :
      Option (RawColumnMeta × Cursor) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
        match c.readFieldHeader last with
        | none => none
        | some (.stop, _, c1) => some (m, c1)
        | some (.field id kind, last', c1) =>
            if id == 1 && kind == 5 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { m with type? := some v } c2
              | none => none
            else if id == 2 && kind == 9 then
              match c1.readListHeader with
              | none => none
              | some (elemKind, n, c2) =>
                  if elemKind != 5 then none
                  else
                    match parseEncodingList fuel n c2 with
                    | none => none
                    | some (hasPlain, c3) => go fuel last' { m with hasPlain := hasPlain } c3
            else if id == 3 && kind == 9 then
              match c1.readListHeader with
              | none => none
              | some (elemKind, n, c2) =>
                  if elemKind != 8 then none
                  else
                    match parsePathList fuel n c2 with
                    | none => none
                    | some (count, first, c3) =>
                        go fuel last' { m with pathCount := count, path := first } c3
            else if id == 4 && kind == 5 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { m with codec? := some v } c2
              | none => none
            else if id == 5 && kind == 6 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { m with numValues? := some v } c2
              | none => none
            else if (id == 6 || id == 7) && kind == 6 then
              match c1.readNatZigzag with
              | some (_, c2) => go fuel last' m c2
              | none => none
            else if id == 9 && kind == 6 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { m with dataPageOffset? := some v } c2
              | none => none
            else if id == 11 && kind == 6 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { m with dictionaryPageOffset? := some v } c2
              | none => none
            else
              match c1.skipUnknown kind with
              | none => none
              | some c2 => go fuel last' m c2
  go fuel 0 {} c

structure RawColumnChunk where
  fileOffset? : Option Nat := none
  columnMeta? : Option RawColumnMeta := none
deriving Repr

def parseColumnChunk (fuel : Nat) (c : Cursor) : Option (RawColumnChunk × Cursor) :=
  let rec go (fuel : Nat) (last : Nat) (chunk : RawColumnChunk) (c : Cursor) :
      Option (RawColumnChunk × Cursor) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
        match c.readFieldHeader last with
        | none => none
        | some (.stop, _, c1) => some (chunk, c1)
        | some (.field id kind, last', c1) =>
            if id == 2 && kind == 6 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { chunk with fileOffset? := some v } c2
              | none => none
            else if id == 3 && kind == 12 then
              match parseColumnMetadata fuel c1 with
              | none => none
              | some (cm, c2) => go fuel last' { chunk with columnMeta? := some cm } c2
            else
              match c1.skipUnknown kind with
              | none => none
              | some c2 => go fuel last' chunk c2
  go fuel 0 {} c

def parseColumnChunkList (fuel : Nat) : Nat → Cursor → Option (List RawColumnChunk × Cursor)
  | 0, c => some ([], c)
  | n + 1, c =>
      match parseColumnChunk fuel c with
      | none => none
      | some (chunk, c1) =>
          match parseColumnChunkList fuel n c1 with
          | none => none
          | some (chunks, c2) => some (chunk :: chunks, c2)

structure RawRowGroup where
  columns : List RawColumnChunk := []
  numRows? : Option Nat := none
deriving Repr

def parseRowGroup (fuel : Nat) (c : Cursor) : Option (RawRowGroup × Cursor) :=
  let rec go (fuel : Nat) (last : Nat) (group : RawRowGroup) (c : Cursor) :
      Option (RawRowGroup × Cursor) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
        match c.readFieldHeader last with
        | none => none
        | some (.stop, _, c1) => some (group, c1)
        | some (.field id kind, last', c1) =>
            if id == 1 && kind == 9 then
              match c1.readListHeader with
              | none => none
              | some (elemKind, n, c2) =>
                  if elemKind != 12 then none
                  else
                    match parseColumnChunkList fuel n c2 with
                    | none => none
                    | some (columns, c3) => go fuel last' { group with columns := columns } c3
            else if id == 2 && kind == 6 then
              match c1.readNatZigzag with
              | some (_, c2) => go fuel last' group c2
              | none => none
            else if id == 3 && kind == 6 then
              match c1.readNatZigzag with
              | some (n, c2) => go fuel last' { group with numRows? := some n } c2
              | none => none
            else
              match c1.skipUnknown kind with
              | none => none
              | some c2 => go fuel last' group c2
  go fuel 0 {} c

def parseRowGroupList (fuel : Nat) : Nat → Cursor → Option (List RawRowGroup × Cursor)
  | 0, c => some ([], c)
  | n + 1, c =>
      match parseRowGroup fuel c with
      | none => none
      | some (group, c1) =>
          match parseRowGroupList fuel n c1 with
          | none => none
          | some (groups, c2) => some (group :: groups, c2)

structure RawFileMeta where
  version? : Option Nat := none
  schema : List RawSchemaElement := []
  numRows? : Option Nat := none
  rowGroups : List RawRowGroup := []
deriving Repr

def parseFileMetadata (fuel : Nat) (c : Cursor) : Option (RawFileMeta × Cursor) :=
  let rec go (fuel : Nat) (last : Nat) (fm : RawFileMeta) (c : Cursor) :
      Option (RawFileMeta × Cursor) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
        match c.readFieldHeader last with
        | none => none
        | some (.stop, _, c1) => some (fm, c1)
        | some (.field id kind, last', c1) =>
            if id == 1 && kind == 5 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { fm with version? := some v } c2
              | none => none
            else if id == 2 && kind == 9 then
              match c1.readListHeader with
              | none => none
              | some (elemKind, n, c2) =>
                  if elemKind != 12 then none
                  else
                    match parseSchemaList fuel n c2 with
                    | none => none
                    | some (schema, c3) => go fuel last' { fm with schema := schema } c3
            else if id == 3 && kind == 6 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { fm with numRows? := some v } c2
              | none => none
            else if id == 4 && kind == 9 then
              match c1.readListHeader with
              | none => none
              | some (elemKind, n, c2) =>
                  if elemKind != 12 then none
                  else
                    match parseRowGroupList fuel n c2 with
                    | none => none
                    | some (groups, c3) => go fuel last' { fm with rowGroups := groups } c3
            else
              match c1.skipUnknown kind with
              | none => none
              | some c2 => go fuel last' fm c2
  go fuel 0 {} c

structure RawDataPageHeader where
  numValues? : Option Nat := none
  encoding? : Option Nat := none
  defEncoding? : Option Nat := none
  repEncoding? : Option Nat := none
deriving Repr

def parseDataPageHeader (fuel : Nat) (c : Cursor) :
    Option (RawDataPageHeader × Cursor) :=
  let rec go (fuel : Nat) (last : Nat) (h : RawDataPageHeader) (c : Cursor) :
      Option (RawDataPageHeader × Cursor) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
        match c.readFieldHeader last with
        | none => none
        | some (.stop, _, c1) => some (h, c1)
        | some (.field id kind, last', c1) =>
            if id == 1 && kind == 5 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { h with numValues? := some v } c2
              | none => none
            else if id == 2 && kind == 5 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { h with encoding? := some v } c2
              | none => none
            else if id == 3 && kind == 5 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { h with defEncoding? := some v } c2
              | none => none
            else if id == 4 && kind == 5 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { h with repEncoding? := some v } c2
              | none => none
            else
              match c1.skipUnknown kind with
              | none => none
              | some c2 => go fuel last' h c2
  go fuel 0 {} c

structure RawDictionaryPageHeader where
  numValues? : Option Nat := none
  encoding? : Option Nat := none
deriving Repr

def parseDictionaryPageHeader (fuel : Nat) (c : Cursor) :
    Option (RawDictionaryPageHeader × Cursor) :=
  let rec go (fuel : Nat) (last : Nat) (h : RawDictionaryPageHeader) (c : Cursor) :
      Option (RawDictionaryPageHeader × Cursor) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
        match c.readFieldHeader last with
        | none => none
        | some (.stop, _, c1) => some (h, c1)
        | some (.field id kind, last', c1) =>
            if id == 1 && kind == 5 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { h with numValues? := some v } c2
              | none => none
            else if id == 2 && kind == 5 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { h with encoding? := some v } c2
              | none => none
            else
              match c1.skipUnknown kind with
              | none => none
              | some c2 => go fuel last' h c2
  go fuel 0 {} c

structure RawDataPageV2Header where
  numValues? : Option Nat := none
  numNulls? : Option Nat := none
  numRows? : Option Nat := none
  encoding? : Option Nat := none
  defLength? : Option Nat := none
  repLength? : Option Nat := none
  isCompressed : Bool := true
deriving Repr

def parseDataPageV2Header (fuel : Nat) (c : Cursor) :
    Option (RawDataPageV2Header × Cursor) :=
  let rec go (fuel : Nat) (last : Nat) (h : RawDataPageV2Header) (c : Cursor) :
      Option (RawDataPageV2Header × Cursor) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
        match c.readFieldHeader last with
        | none => none
        | some (.stop, _, c1) => some (h, c1)
        | some (.field id kind, last', c1) =>
            if id == 1 && kind == 5 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { h with numValues? := some v } c2
              | none => none
            else if id == 2 && kind == 5 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { h with numNulls? := some v } c2
              | none => none
            else if id == 3 && kind == 5 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { h with numRows? := some v } c2
              | none => none
            else if id == 4 && kind == 5 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { h with encoding? := some v } c2
              | none => none
            else if id == 5 && kind == 5 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { h with defLength? := some v } c2
              | none => none
            else if id == 6 && kind == 5 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { h with repLength? := some v } c2
              | none => none
            else if id == 7 && (kind == 1 || kind == 2) then
              go fuel last' { h with isCompressed := kind == 1 } c1
            else
              match c1.skipUnknown kind with
              | none => none
              | some c2 => go fuel last' h c2
  go fuel 0 {} c

structure RawPageHeader where
  type? : Option Nat := none
  uncompressed? : Option Nat := none
  compressed? : Option Nat := none
  data? : Option RawDataPageHeader := none
  dictionary? : Option RawDictionaryPageHeader := none
  dataV2? : Option RawDataPageV2Header := none
deriving Repr

def parsePageHeader (fuel : Nat) (c : Cursor) : Option (RawPageHeader × Cursor) :=
  let rec go (fuel : Nat) (last : Nat) (h : RawPageHeader) (c : Cursor) :
      Option (RawPageHeader × Cursor) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
        match c.readFieldHeader last with
        | none => none
        | some (.stop, _, c1) => some (h, c1)
        | some (.field id kind, last', c1) =>
            if id == 1 && kind == 5 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { h with type? := some v } c2
              | none => none
            else if id == 2 && kind == 5 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { h with uncompressed? := some v } c2
              | none => none
            else if id == 3 && kind == 5 then
              match c1.readNatZigzag with
              | some (v, c2) => go fuel last' { h with compressed? := some v } c2
              | none => none
            else if id == 5 && kind == 12 then
              match parseDataPageHeader fuel c1 with
              | none => none
              | some (data, c2) => go fuel last' { h with data? := some data } c2
            else if id == 7 && kind == 12 then
              match parseDictionaryPageHeader fuel c1 with
              | none => none
              | some (dictionary, c2) => go fuel last' { h with dictionary? := some dictionary } c2
            else if id == 8 && kind == 12 then
              match parseDataPageV2Header fuel c1 with
              | none => none
              | some (dataV2, c2) => go fuel last' { h with dataV2? := some dataV2 } c2
            else
              match c1.skipUnknown kind with
              | none => none
              | some c2 => go fuel last' h c2
  go fuel 0 {} c

def physicalTypeOfElement (typeNat : Nat) (typeLength? : Option Nat) :
    Option PhysicalType :=
  match typeNat with
  | 0 => some .boolean
  | 1 => some .int32
  | 2 => some .int64
  | 4 => some .float
  | 5 => some .double
  | 6 => some .byteArray
  | 7 =>
      match typeLength? with
      | some len => if len > 0 then some (.fixedLenByteArray len) else none
      | none => none
  | _ => none

def decompressPage (codec : Nat) (payload : Bytes) (expected : Nat) :
    Option Bytes :=
  match codec with
  | 0 => if payload.length == expected then some payload else none
  | 1 =>
      match decompressSnappy payload with
      | none => none
      | some decoded =>
          if decoded.length == expected then some decoded else none
  | _ => none

def repetitionOfNat : Nat → Option Repetition
  | 0 => some .required
  | 1 => some .optional
  | _ => none

def convertedOfOption : Option Nat → ConvertedType
  | none => .none
  | some 0 => .utf8
  | some code => .other code

def findColumn (schema : Schema) (name : String) : Option Column :=
  schema.columns.find? (fun c => c.name == name)

def parseColumnPages (bytes : Bytes) (dataLimit : Nat) (rowCount : Nat)
    (codec : Nat) (col : Column) (dataPageOffset : Nat)
    (dictionaryPageOffset : Option Nat) : Option (List PageData) :=
  let start :=
    match dictionaryPageOffset with
    | some offset =>
        if offset >= 4 && offset < dataPageOffset then offset else dataPageOffset
    | none => dataPageOffset
  let rec go (fuel : Nat) (pos : Nat) (seen : Nat) (pages : List PageData) :
      Option (List PageData) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
        if seen == rowCount then some pages.reverse
        else if seen > rowCount || pos >= dataLimit then none
        else
          let c : Cursor := { bytes := bytes, pos := pos }
          match parsePageHeader (dataLimit - pos + 1) c with
          | none => none
          | some (h, c1) =>
              match h.type?, h.uncompressed?, h.compressed? with
              | some pageType, some uncomp, some comp =>
                  if comp > dataLimit - c1.pos then none
                  else
                    match c1.readN comp with
                    | none => none
                    | some (rawPayload, c2) =>
                        match pageType with
                        | 0 =>
                            match h.data? with
                            | some data =>
                                match data.numValues?, data.encoding?,
                                    data.defEncoding?, data.repEncoding? with
                                | some n, some encNat, some defEnc, some repEnc =>
                                    if defEnc != 3 || repEnc != 3 then none
                                    else if n == 0 || seen + n > rowCount then none
                                    else
                                      match decompressPage codec rawPayload uncomp with
                                      | none => none
                                      | some payload =>
                                          let page : PageData :=
                                            { numValues := n,
                                              encoding := encodingOfNat encNat,
                                              payload := payload }
                                          go fuel c2.pos (seen + n) (page :: pages)
                                | _, _, _, _ => none
                            | none => none
                        | 1 =>
                            go fuel c2.pos seen pages
                        | 2 =>
                            match h.dictionary? with
                            | some dictionary =>
                                match dictionary.numValues?, dictionary.encoding? with
                                | some n, some encNat =>
                                    if encNat != 0 && encNat != 2 then none
                                    else
                                      match decompressPage codec rawPayload uncomp with
                                      | none => none
                                      | some payload =>
                                          let page : PageData :=
                                            { numValues := n, encoding := .plain,
                                              payload := payload, kind := .dictionary }
                                          go fuel c2.pos seen (page :: pages)
                                | _, _ => none
                            | none => none
                        | 3 =>
                            match h.dataV2? with
                            | some v2 =>
                                match v2.numValues?, v2.encoding?,
                                    v2.defLength?, v2.repLength? with
                                | some n, some encNat, some defLen, some repLen =>
                                    if repLen != 0 || defLen > rawPayload.length then none
                                    else if col.repetition == .required && defLen != 0 then none
                                    else if n == 0 || seen + n > rowCount then none
                                    else if uncomp < defLen then none
                                    else
                                      let expectedValues := uncomp - defLen
                                      let levelBytes := rawPayload.take defLen
                                      let valuePayload := rawPayload.drop defLen
                                      match (if v2.isCompressed then
                                          decompressPage codec valuePayload expectedValues
                                        else if valuePayload.length == expectedValues then
                                          some valuePayload
                                        else none) with
                                      | none => none
                                      | some decompressedValues =>
                                          let payload :=
                                            if col.repetition == .optional then
                                              writeU32LE defLen ++ levelBytes ++ decompressedValues
                                            else decompressedValues
                                          let page : PageData :=
                                            { numValues := n,
                                              encoding := encodingOfNat encNat,
                                              payload := payload }
                                          go fuel c2.pos (seen + n) (page :: pages)
                                | _, _, _, _ => none
                            | none => none
                        | _ => none
              | _, _, _ => none
  go (dataLimit - start + rowCount + 4) start 0 []

def validateAndBuild (bytes : Bytes) (footerStart : Nat)
    (fm : RawFileMeta) : Option Relation :=
  match fm.schema with
  | [] => none
  | root :: leaves =>
      match root.physicalType?, root.numChildren? with
      | none, some children =>
          if children != leaves.length then none
          else
            let rec buildColumns (leaves : List RawSchemaElement) (acc : List Column) :
                Option (Schema × List Column) :=
              match leaves with
              | [] => some ({ columns := acc }, acc)
              | e :: rest =>
                  match e.physicalType?, e.repetition?, e.numChildren? with
                  | some ptNat, some repNat, none =>
                      match physicalTypeOfElement ptNat e.typeLength?, repetitionOfNat repNat with
                      | some pt, some rep =>
                          let col : Column :=
                            { name := e.name, physicalType := pt,
                              repetition := rep, convertedType := convertedOfOption e.converted? }
                          buildColumns rest (acc ++ [col])
                      | _, _ => none
                  | some ptNat, some repNat, some 0 =>
                      match physicalTypeOfElement ptNat e.typeLength?, repetitionOfNat repNat with
                      | some pt, some rep =>
                          let col : Column :=
                            { name := e.name, physicalType := pt,
                              repetition := rep, convertedType := convertedOfOption e.converted? }
                          buildColumns rest (acc ++ [col])
                      | _, _ => none
                  | _, _, _ => none
            match buildColumns leaves [] with
            | none => none
            | some (schema, _) =>
                match fm.numRows? with
                | none => none
                | some totalRows =>
                    let rec buildGroups (groups : List RawRowGroup)
                        (acc : List RowGroup) : Option (List RowGroup) :=
                      match groups with
                      | [] => some acc
                      | group :: rest =>
                          match group.numRows? with
                          | none => none
                          | some groupRows =>
                              if group.columns.length != schema.columns.length then none
                              else
                                let rec buildChunks (columns : List RawColumnChunk)
                                    (accChunks : List ColumnChunk) : Option (List ColumnChunk) :=
                                  match columns with
                                  | [] => some accChunks
                                  | chunk :: more =>
                                      match chunk.columnMeta? with
                                      | none => none
                                      | some m =>
                                          match m.type?, m.codec?, m.numValues?, m.dataPageOffset? with
                                          | some typ, some codec, some numValues, some offset =>
                                              match schema.columns.find? (fun c => c.name == m.path) with
                                              | none => none
                                              | some col =>
                                                  let ptOk :=
                                                    match typ, col.physicalType with
                                                    | 0, .boolean => true
                                                    | 1, .int32 => true
                                                    | 2, .int64 => true
                                                    | 4, .float => true
                                                    | 5, .double => true
                                                    | 6, .byteArray => true
                                                    | 7, .fixedLenByteArray _ => true
                                                    | _, _ => false
                                                  let dictOk :=
                                                    match m.dictionaryPageOffset? with
                                                    | none => true
                                                    | some d => d >= 4 && d < offset
                                                  if !ptOk || (codec != 0 && codec != 1) ||
                                                     !dictOk || m.pathCount != 1 ||
                                                     numValues != groupRows ||
                                                     offset < 4 || offset >= footerStart then none
                                                  else
                                                    match parseColumnPages bytes footerStart groupRows
                                                        codec col offset m.dictionaryPageOffset? with
                                                    | none => none
                                                    | some pages =>
                                                        let built : ColumnChunk :=
                                                          { column := col, pages := pages }
                                                        buildChunks more (accChunks ++ [built])
                                          | _, _, _, _ => none
                                match buildChunks group.columns [] with
                                | none => none
                                | some chunks =>
                                    let rg : RowGroup := { columns := chunks, numRows := groupRows }
                                    buildGroups rest (acc ++ [rg])
                    match buildGroups fm.rowGroups [] with
                    | none => none
                    | some rowGroups =>
                        let model : FileModel := { schema := schema, rowGroups := rowGroups }
                        match model.toRelation with
                        | none => none
                        | some relation =>
                            if relation.height == totalRows then some relation else none
      | _, _ => none

/-- Parse the bounded flat Parquet subset from raw bytes into its relation. -/
def parseFile (bytes : Bytes) : Option Relation :=
  if bytes.length < 12 then none
  else
    match bytes.take 4, (bytes.drop (bytes.length - 4)).take 4 with
    | [80, 65, 82, 49], [80, 65, 82, 49] =>
        let lengthPos := bytes.length - 8
        let lengthBytes := (bytes.drop lengthPos).take 4
        match _root_.ParquetSpec.readU32LE lengthBytes with
        | none => none
        | some (footerLength, _) =>
            let flen := footerLength.toNat
            if flen > bytes.length - 12 then none
            else
              let footerStart := bytes.length - 8 - flen
              let footerBytes := (bytes.drop footerStart).take flen
              let c : Cursor := { bytes := footerBytes, pos := 0 }
              match parseFileMetadata (flen + 1) c with
              | none => none
              | some (fm, _) => validateAndBuild bytes footerStart fm
    | _, _ => none

end ParquetSpec
