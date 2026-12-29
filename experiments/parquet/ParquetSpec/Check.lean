import ParquetSpec.Decode

open ParquetSpec

/-- Little-endian PLAIN decoding for INT64. -/
example : decodePlain .int64 ([1, 0, 0, 0, 0, 0, 0, 0] : Bytes) 1 =
    some ([Value.int64 1], []) := by decide

/-- BOOLEAN PLAIN values are bit-packed LSB first. -/
example : decodeBooleans 3 ([5] : Bytes) =
    some ([Value.boolean true, Value.boolean false, Value.boolean true], []) := by decide

/-- BYTE_ARRAY PLAIN values have a little-endian 32-bit length prefix. -/
example : decodePlain .byteArray ([3, 0, 0, 0, 97, 98, 99] : Bytes) 1 =
    some ([Value.bytes [97, 98, 99]], []) := by decide

/-- A v1 definition level prefix uses RLE/bit-packed hybrid width one. -/
example : decodeDefinitionLevelsV1 ([2, 0, 0, 0, 3, 13] : Bytes) 4 =
    some ([true, false, true, true], []) := by decide

/-- Required page: no definition levels, PLAIN values only. -/
example :
    let col : Column :=
      { name := "id", physicalType := .int64, repetition := .required }
    let payload : Bytes := [1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]
    decodePageValues col none .plain payload 2 =
      some [some (Value.int64 1), some (Value.int64 2)] := by decide

/-- Optional page: definition levels select non-null PLAIN values. -/
example :
    let col : Column :=
      { name := "x", physicalType := .int64, repetition := .optional }
    let payload : Bytes :=
      [2, 0, 0, 0, 3, 13,
       1, 0, 0, 0, 0, 0, 0, 0,
       3, 0, 0, 0, 0, 0, 0, 0,
       4, 0, 0, 0, 0, 0, 0, 0]
    decodePageValues col none .plain payload 4 =
      some [some (Value.int64 1), none, some (Value.int64 3), some (Value.int64 4)] := by decide

/-- A relational check over a one-column file model. -/
example :
    let col : Column :=
      { name := "id", physicalType := .int64, repetition := .required }
    let schema : Schema := { columns := [col] }
    let page : PageData :=
      { numValues := 2, encoding := .plain,
        payload := [1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0] }
    let chunk : ColumnChunk := { column := col, pages := [page] }
    let group : RowGroup := { columns := [chunk], numRows := 2 }
    let model : FileModel := { schema := schema, rowGroups := [group] }
    let expected : Relation :=
      { schema := schema,
        rows := [[some (Value.int64 1)], [some (Value.int64 2)]] }
    model.toRelation = some expected := by decide

/-- Snappy literal and copy blocks decode to the declared output. -/
example : decompressSnappy ([3, 8, 97, 98, 99] : Bytes) = some [97, 98, 99] := by decide

example : decompressSnappy ([12, 8, 97, 98, 99, 34, 3, 0] : Bytes) =
    some [97, 98, 99, 97, 98, 99, 97, 98, 99, 97, 98, 99] := by decide

example : decompressSnappy ([5, 0, 97, 14, 1, 0] : Bytes) =
    some [97, 97, 97, 97, 97] := by decide

/-- Bit-packed hybrid decoding at width two. -/
example : decodeHybrid ([3, 228, 0] : Bytes) 2 4 =
    some ([0, 1, 2, 3], []) := by decide

/-- Dictionary indices map through the dictionary page. -/
example : decodeDictionaryValues [Value.int64 10, Value.int64 20] [1, 3, 1] 2 =
    some [Value.int64 20, Value.int64 10] := by decide

/-- A column chunk carries dictionary pages into the data pages that follow. -/
example :
    let col : Column :=
      { name := "id", physicalType := .int64, repetition := .required }
    let dictionary_page : PageData :=
      { numValues := 2, encoding := .plain,
        payload := [10, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0],
        kind := .dictionary }
    let data_page : PageData :=
      { numValues := 3, encoding := .rleDictionary,
        payload := [1, 3, 2] }
    let chunk : ColumnChunk := { column := col, pages := [dictionary_page, data_page] }
    decodeColumnChunk chunk =
      some [some (Value.int64 10), some (Value.int64 20), some (Value.int64 10)] := by decide

/-- The relation checker rejects a required null cell. -/
example :
    let col : Column :=
      { name := "id", physicalType := .int64, repetition := .required }
    let bad : Relation := { schema := { columns := [col] }, rows := [[none]] }
    bad.WellFormed = false := by decide

/-- A relation projection preserves row count. -/
def sampleRelation : Relation :=
  { schema := { columns := [{ name := "id", physicalType := .int64, repetition := .required }] },
    rows := [[some (Value.int64 1)], [some (Value.int64 2)]] }

example : (sampleRelation.project [0]).height = sampleRelation.height := by
  exact project_preserves_height sampleRelation [0]
