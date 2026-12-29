# Parquet as a relation: bounded slice with dictionary, Snappy and SQL

This directory is the concrete example for the CTT and Iris/ReLoC views: a
Parquet file is treated as a relation, specified in Lean, realized by a C
reader, and queried through a SQL model, parser and CLI. The subset is flat but
covers the compression, dictionary, optional, row-group and page-version paths
used by ordinary single-table Parquet files.

The Parquet reader layout and test-writer conventions follow the sibling `sqrl`
implementation (`sqrl/src/parquet` and its `write_parquet_bytes` test writer).

## Supported subset

- Flat schema only: root group plus leaf columns, no nested groups and no
  repeated columns.
- Repetition: `REQUIRED` and `OPTIONAL`; optional columns use definition levels
  in DATA_PAGE v1 or DATA_PAGE v2.
- Physical types: `BOOLEAN`, `INT32`, `INT64`, `FLOAT`, `DOUBLE`, `BYTE_ARRAY`,
  and `FIXED_LEN_BYTE_ARRAY`; `BYTE_ARRAY` carries an optional `UTF8`
  converted-type marker and its payload is kept as bytes.
- Encodings: PLAIN values, PLAIN_DICTIONARY/RLE_DICTIONARY with dictionary
  pages, and RLE boolean values.
- Compression: `UNCOMPRESSED` and `SNAPPY` (raw Snappy blocks).
- Page types: `DATA_PAGE` v1, `DATA_PAGE` v2 with no repetition levels, and
  dictionary pages. Index pages are skipped; unknown Thrift metadata fields
  are skipped.
- Multiple row groups, multiple pages per column chunk, and multiple dictionary
  pages are supported.
- Refused explicitly: nested/repeated schemas, `INT96`, `DECIMAL`, Gzip/Zstd/
  Brotli/LZ4/LZO codecs, DELTA/BYTE_STREAM_SPLIT/deprecated BIT_PACKED
  encodings, repetition levels in `DATA_PAGE` v2, invalid offsets/sizes, and
  truncated payloads.

## Lean specification

- `ParquetSpec/Core.lean` defines `PhysicalType`, `Repetition`, `Column`,
  `Schema`, `Value`, `Cell`, `Row`, `Relation`, the per-column and row
  conformance checker, `Relation.WellFormed`, column extraction and projection,
  and the row-count projection theorem.
- `ParquetSpec/Decode.lean` defines little-endian reads, PLAIN decoders for all
  supported types (with a proof that every decoder produces exactly the
  requested number of values), the RLE/bit-packed definition-level decoder,
  page and column-chunk decoding, row-group transposition and
  `FileModel.toRelation`.
- `ParquetSpec/File.lean` parses the bounded Thrift Compact footer, flat
  schema, row groups, column chunks, page headers and page payloads from bytes
  and returns `Option Relation`. Unknown fields and unsupported encodings are
  refused.
- `ParquetSpec/Check.lean` exercises PLAIN, Snappy, dictionary indices, RLE
  boolean values, page decoding, a file-model relation, the required-null
  rejection and projection height.
- `ParquetSpec/Main.lean` is an executable that prints the same canonical
  relation text as the C driver.

## SQL model, parser and CLI

- `ParquetSpec/Sql.lean` defines the SQL value domain (`null`, Boolean, integer,
  float, text and binary), SQL three-valued logic, the expression language,
  `SELECT` queries, joins, grouping, sorting, limits and formatting. It maps a
  `Relation` to a `SqlRelation` and implements `executeSelect` over a
  `SqlCatalog`.
- `ParquetSpec/SqlParser.lean` defines the token model, lexer and
  recursive-descent parser for the SQL surface, returning `Except String
  SelectQuery`. It rejects malformed SQL and unsupported clause keywords
  instead of panicking.
- `ParquetSpec/SqlMain.lean` is the Lean CLI executable `parquetSql`.
- `ParquetSpec/SqlCheck.lean` contains compile-time `#guard` checks for parser
  refusal, expression evaluation, ordering, grouping and CSV/JSON Lines output.
- `c/sql.h`, `c/sql.c` and `c/sql_main.c` implement the same model in C over
  the C Parquet table. `sql.c` contains the lexer, parser, evaluator, execution
  and CSV/JSON Lines rendering; `sql_main.c` is the CLI driver.

Supported SQL surface:

- `SELECT [DISTINCT]`, wildcard and qualified wildcard (`t.*`), aliases.
- `FROM` a named `--table` registration, a quoted Parquet path, or
  `read_parquet('path')`, with optional aliases.
- `[INNER] JOIN ... ON`, `LEFT [OUTER] JOIN ... ON`, `CROSS JOIN`, and comma
  joins.
- `WHERE`, `GROUP BY`, `HAVING`, `COUNT/SUM/AVG/MIN/MAX` with optional
  `DISTINCT`, and `COUNT(*)`.
- Scalar functions `LOWER`, `UPPER`, `TRIM`, `LENGTH`, `ABS`, `COALESCE`,
  `NULLIF`, `CONCAT`, and `CAST` to Boolean, integer, floating, text or binary.
- Expressions: `+ - * / %`, unary minus/plus, `||`, comparisons, `IS [NOT]
  NULL`, `[NOT] BETWEEN`, `[NOT] IN (...)`, `[NOT] LIKE` with backslash
  escapes, `AND`, `OR`, `NOT`.
- `ORDER BY expr [ASC|DESC] [NULLS FIRST|LAST]`, `LIMIT` and `OFFSET`.
- SQL NULL follows three-valued logic: comparisons with NULL are NULL,
  `IS NULL` is two-valued, aggregates ignore NULL, `COUNT(*)` counts rows, and
  WHERE/ON keep only TRUE.

Not supported: subqueries, CTEs, set operations, window functions, `CASE`,
`RIGHT`/`FULL` joins, `ORDER BY` ordinals, and date/time types.

CSV output has a header row, quotes fields containing comma, quote or newline,
and writes NULL as an empty field. JSON Lines writes one object per row, with
NULL as `null`, text escaped as JSON strings, binary as `X'hex'`, and floats
with six fractional digits trimmed. Duplicate unqualified column names in a
projection are emitted as named; use aliases to disambiguate them.

## C realization

`c/parquet_read.c` and `c/parquet.h` implement the same subset with a dynamic
output table (`parquet_free` releases columns, cells, and retained decompressed
page buffers). The caller supplies file bytes; uncompressed byte-array cells
point into that input buffer while Snappy page buffers are retained by the
table until `parquet_free`. Invalid inputs return a non-zero status and an
error message. `c/parquet_main.c` prints the canonical relation text.

The C metadata parser allows up to 128 columns and 128 row groups, and bounds
a single page or row-group decode at 4M values and a decompressed page at
64 MB. The Lean parser has no fixed row or column bound.

## Running SQL queries

Build and run the C SQL CLI:

```bash
gcc -std=c11 -O2 experiments/parquet/c/parquet_read.c \
  experiments/parquet/c/sql.c experiments/parquet/c/sql_main.c -lm \
  -o /tmp/parquet_sql

/tmp/parquet_sql --table people=/path/to/people.parquet \
  --format csv \
  "SELECT name, department FROM people WHERE active = true ORDER BY name"

/tmp/parquet_sql --table people=/path/to/people.parquet \
  --format jsonl \
  "SELECT department, COUNT(*) AS n, AVG(salary) AS avg_salary
   FROM people GROUP BY department ORDER BY department"
```

The Lean executable has the same options:

```bash
nix develop "path:$PWD" -c bash -c \
  'cd experiments/parquet && lake exe parquetSql \
    --table people=/path/to/people.parquet --format jsonl \
    "SELECT name FROM people WHERE salary IS NOT NULL ORDER BY salary DESC LIMIT 3"'
```

Both CLIs accept SQL from `-c/--command`, from `-f/--file`, as a positional
argument, or from standard input; `--format` is `csv` (default) or
`jsonl`/`json`. `--table NAME=PATH` may be repeated, and a query can also use
`FROM read_parquet('path')` or `FROM 'path'` directly.

## Differential corpus and checks

`scripts/gen_fixture.py` generates three fixtures:

- `fixtures/parquet_core.parquet`: uncompressed PLAIN DATA_PAGE v1, five
  columns, four rows, two row groups, optional nulls.
- `fixtures/parquet_dict_snappy.parquet`: Snappy-compressed DATA_PAGE v1 with
  dictionary pages for `name`, `active` and `note`, plain pages for `id` and
  `score`, multiple row groups, and optional nulls.
- `fixtures/parquet_dict_snappy_v2.parquet`: the same relational data with
  Snappy-compressed DATA_PAGE v2 values and uncompressed definition-level
  bytes.

The dictionary fixtures share the expected relation
`fixtures/parquet_dict_snappy.expected`. If the sibling `sqrl` repository is
present, `scripts/check.sh` also compares C and Lean on
`sqrl/fixtures/people.parquet`, which exercises Snappy, dictionary pages,
seven columns, two row groups, and nullable columns.

Run all checks from the repository root:

```bash
nix develop "path:$PWD" -c bash experiments/parquet/scripts/check.sh
```

The script builds and runs the C reader with both `gcc` and `clang`, compares
all fixtures to their expected relations, refuses empty and truncated files,
and runs the Lean parser executable on the same fixtures and compares it to the
same expected relations. It then builds the Lean development and its executable
checks, compiles the C SQL CLI with both compilers, compares C/Lean answers for
CSV and JSON Lines queries over the fixtures and `people.parquet`, checks
stdin/file input, and verifies invalid SQL and truncated Parquet are refused.

## Position relative to the theory views

The Lean relation and page/file decoders are the semantic specification target.
The C reader is the first realization over the shared source fragment. This
slice does not yet bind the C text into `Sealean.C.Source` or prove the C
implementation refines the Lean specification; that coupling is the next slice
for the CTT and Iris/ReLoC arms. The relation is deliberately independent of
either semantic view, so both arms can import the same `ParquetSpec` target and
be compared on the same C programs.
