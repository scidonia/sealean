import ParquetSpec.File

namespace ParquetSpec

def physicalName : PhysicalType → String
  | .boolean => "BOOLEAN"
  | .int32 => "INT32"
  | .int64 => "INT64"
  | .float => "FLOAT"
  | .double => "DOUBLE"
  | .byteArray => "BYTE_ARRAY"
  | .fixedLenByteArray _ => "FIXED_LEN_BYTE_ARRAY"

def repetitionName : Repetition → String
  | .required => "REQUIRED"
  | .optional => "OPTIONAL"
  | .repeated => "REPEATED"

def convertedName : ConvertedType → String
  | .none => "NONE"
  | .utf8 => "UTF8"
  | .other code => "OTHER" ++ toString code

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def hexPadded (value width : Nat) : String :=
  let rec go (k value : Nat) (acc : List Char) : List Char :=
    match k with
    | 0 => acc
    | k + 1 => go k (value / 16) (hexDigit (value % 16) :: acc)
  String.ofList (go width value [])

def renderValue : Cell → String
  | none => "NULL"
  | some (.boolean b) => "BOOL:" ++ (if b then "1" else "0")
  | some (.int32 n) => "INT32:" ++ toString n
  | some (.int64 n) => "INT64:" ++ toString n
  | some (.float32 bits) => "FLOAT:" ++ hexPadded bits.toNat 8
  | some (.float64 bits) => "DOUBLE:" ++ hexPadded bits.toNat 16
  | some (.bytes data) =>
      "BYTES:" ++ String.ofList (data.flatMap (fun b =>
        let s := hexPadded b.toNat 2
        s.toList))

def renderColumn (col : Column) : String :=
  "COL " ++ col.name ++ " " ++ physicalName col.physicalType ++ " " ++
    repetitionName col.repetition ++ " " ++ convertedName col.convertedType

def renderRelation (relation : Relation) : String :=
  let header := ["COLS " ++ toString relation.width] ++
    relation.schema.columns.map renderColumn ++
    ["ROWS " ++ toString relation.height]
  let rowLines := (List.range relation.height).map (fun i =>
    let row := (listGet? relation.rows i).getD []
    "ROW " ++ toString i ++ " " ++
      String.intercalate " " (row.map renderValue))
  String.intercalate "\n" (header ++ rowLines) ++ "\n"

end ParquetSpec

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
      let bytes ← IO.FS.readBinFile path
      match ParquetSpec.parseFile bytes.toList with
      | none =>
          IO.eprintln "parquet: refused or unsupported file"
          return 1
      | some relation =>
          IO.print (ParquetSpec.renderRelation relation)
          return 0
  | _ =>
      IO.eprintln "usage: parquet_check FILE.parquet"
      return 2
