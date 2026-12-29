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
    decodePageValues col .plain payload 2 =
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
    decodePageValues col .plain payload 4 =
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
