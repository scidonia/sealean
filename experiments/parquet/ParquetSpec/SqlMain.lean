import ParquetSpec.SqlParser
import ParquetSpec.File

namespace ParquetSpec

structure SqlOptions where
  command : Option String := none
  file : Option String := none
  tables : List (String × String) := []
  format : String := "csv"

def sqlUsage : String :=
  "parquet_sql - SQL queries over flat Parquet files\n\n" ++
  "USAGE:\n" ++
  "    parquet_sql [OPTIONS] [SQL]\n\n" ++
  "OPTIONS:\n" ++
  "    -c, --command <SQL>       Execute SQL\n" ++
  "    -f, --file <PATH>         Execute SQL read from a file\n" ++
  "        --table <NAME=PATH>   Register a Parquet file as a named table\n" ++
  "        --format <FORMAT>     Output format: csv (default) or jsonl/json\n" ++
  "    -h, --help                Print this help\n\n" ++
  "SQL is read from standard input when neither SQL, -c, nor -f is given.\n" ++
  "FROM may name a registered table, a quoted Parquet path, or\n" ++
  "read_parquet('path')."

private def parseTableOption (value : String) : Except String (String × String) :=
  match value.splitOn "=" with
  | [name, path] =>
      if name.isEmpty || path.isEmpty then
        Except.error s!"--table expects NAME=PATH, found '{value}'"
      else Except.ok (name, path)
  | _ => Except.error s!"--table expects NAME=PATH, found '{value}'"

private def parseSqlOptions (args : List String) : Except String SqlOptions :=
  let rec go (opts : SqlOptions) (args : List String) : Except String SqlOptions :=
    match args with
    | [] => Except.ok opts
    | "-h" :: _ => Except.ok { opts with command := some "--help" }
    | "--help" :: _ => Except.ok { opts with command := some "--help" }
    | "-c" :: sql :: rest => go { opts with command := some sql } rest
    | "--command" :: sql :: rest => go { opts with command := some sql } rest
    | "-c" :: [] => Except.error "option -c requires a value"
    | "--command" :: [] => Except.error "option --command requires a value"
    | "-f" :: path :: rest => go { opts with file := some path } rest
    | "--file" :: path :: rest => go { opts with file := some path } rest
    | "-f" :: [] => Except.error "option -f requires a value"
    | "--file" :: [] => Except.error "option --file requires a value"
    | "--table" :: value :: rest =>
        match parseTableOption value with
        | .error e => Except.error e
        | .ok pair => go { opts with tables := opts.tables ++ [pair] } rest
    | "--table" :: [] => Except.error "option --table requires a value"
    | "--format" :: format :: rest =>
        let lowered := format.toLower
        if lowered != "csv" && lowered != "jsonl" && lowered != "json" then
          Except.error s!"unknown format '{format}'; expected csv or jsonl"
        else go { opts with format := lowered } rest
    | "--format" :: [] => Except.error "option --format requires a value"
    | other :: rest =>
        if other.startsWith "-" then
          Except.error s!"unknown option '{other}'"
        else
          match opts.command with
          | some _ => Except.error s!"unexpected extra argument '{other}'"
          | none => go { opts with command := some other } rest
  go {} args

private def collectTablePaths (q : SelectQuery) : List String :=
  let fromPaths :=
    match q.from? with
    | none => []
    | some ref => match ref.source with
      | .path p => [p]
      | .named _ => []
  let joinPaths := q.joins.foldl (fun acc j =>
    acc ++ match j.table.source with
      | .path p => [p]
      | .named _ => []) []
  fromPaths ++ joinPaths

private def loadParquetRelation (path : String) : IO (Except String SqlRelation) := do
  try
    let bytes ← IO.FS.readBinFile path
    match parseFile bytes.toList with
    | none => pure (.error s!"cannot parse Parquet file {path}")
    | some rel => pure (.ok (Relation.toSqlRelation rel))
  catch e =>
    pure (.error s!"cannot read {path}: {e.toString}")

private def addLoaded (catalog : SqlCatalog) (key path : String) : IO (Except String SqlCatalog) := do
  match ← loadParquetRelation path with
  | .error e => pure (.error e)
  | .ok rel => pure (.ok { catalog with tables := catalog.tables ++ [(key, rel)] })

def runSqlCli (args : List String) : IO UInt32 := do
  match parseSqlOptions args with
  | .error e =>
      IO.eprintln s!"parquet_sql: {e}"
      return 2
  | .ok opts =>
      if opts.command == some "--help" then
        IO.println sqlUsage
        return 0
      else
        let sql ←
          match opts.command with
          | some sql => pure (Except.ok sql)
          | none =>
              match opts.file with
              | some path =>
                  try
                    let text ← IO.FS.readFile path
                    pure (Except.ok text)
                  catch e => pure (.error s!"cannot read '{path}': {e.toString}")
              | none =>
                  try
                    let text ← IO.FS.readFile "/dev/stdin"
                    pure (Except.ok text)
                  catch e => pure (.error s!"cannot read standard input: {e.toString}")
        match sql with
        | .error e =>
            IO.eprintln s!"parquet_sql: {e}"
            return 2
        | .ok sqlText =>
            match parseSql sqlText with
            | .error e =>
                IO.eprintln s!"parquet_sql: {e}"
                return 1
            | .ok query =>
                let mut catalog : SqlCatalog := { tables := [] }
                let mut loadError : Option String := none
                for (name, path) in opts.tables do
                  match ← addLoaded catalog name path with
                  | .error e => loadError := some e
                  | .ok c => catalog := c
                if loadError.isSome then
                  IO.eprintln s!"parquet_sql: {loadError.getD "table load failed"}"
                  return 1
                else
                  for path in collectTablePaths query do
                    let key := "@path:" ++ path
                    match ← addLoaded catalog key path with
                    | .error e => loadError := some e
                    | .ok c => catalog := c
                  if loadError.isSome then
                    IO.eprintln s!"parquet_sql: {loadError.getD "table load failed"}"
                    return 1
                  else
                    match executeSelect catalog query with
                    | .error e =>
                        IO.eprintln s!"parquet_sql: {e}"
                        return 1
                    | .ok relation =>
                        if opts.format == "csv" then
                          IO.print (renderCsv relation)
                        else
                          IO.print (renderJsonLines relation)
                        return 0

end ParquetSpec

def main (args : List String) : IO UInt32 :=
  ParquetSpec.runSqlCli args
