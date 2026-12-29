# Parquet as a relation: first bounded slice

This directory is the first concrete example for the CTT and Iris/ReLoC views:
a Parquet file is treated as a relation, specified in Lean, and realized by a C
reader. The subset is deliberately bounded: it is complicated enough to
exercise schemas, optional nulls, row groups, Thrift metadata, page headers,
definition levels and little-endian value decoding, while keeping both the Lean
model and the C implementation reviewable.

The Parquet reader layout and test-writer conventions follow the sibling `sqrl`
implementation (`sqrl/src/parquet` and its `write_parquet_bytes` test writer).
The first slice uses the uncompressed PLAIN path of that layout; it does not
claim to read every file `sqrl` accepts.

## Supported subset

- Flat schema only: root group plus leaf columns, no nested groups and no
  repeated columns.
- Repetition: `REQUIRED` and `OPTIONAL`; optional columns use DATA_PAGE v1
  RLE/bit-packed definition levels of width one.
- Physical types: `BOOLEAN`, `INT32`, `INT64`, `FLOAT`, `DOUBLE`, `BYTE_ARRAY`;
  `BYTE_ARRAY` carries an optional `UTF8` converted-type marker and its payload
  is kept as bytes.
- Encoding: PLAIN values; compression: `UNCOMPRESSED`; page type: `DATA_PAGE`
  v1. Multiple row groups and multiple pages per column chunk are supported.
- Refused explicitly: nested/repeated schemas, dictionary pages and
  dictionary/RLE/Delta encodings, Snappy/Gzip/Zstd and other codecs,
  `DATA_PAGE_V2`, fixed-length byte arrays, invalid offsets/sizes, truncated
  payloads, and unknown Thrift fields.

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
- `ParquetSpec/Check.lean` exercises PLAIN decoding, optional definition levels,
  page decoding, a file-model relation, the required-null rejection and
  projection height.
- `ParquetSpec/Main.lean` is an executable that prints the same canonical
  relation text as the C driver.

## C realization

`c/parquet_read.c` and `c/parquet.h` implement the same bounded subset with a
fixed-capacity output table. The caller supplies file bytes; byte-array cells
point into that input buffer. Invalid inputs return a non-zero status and an
error message. `c/parquet_main.c` prints the canonical relation text.

## Differential corpus and checks

`scripts/gen_fixture.py` generates `fixtures/parquet_core.parquet` and the
expected relation `fixtures/parquet_core.expected`. The fixture has five
columns (`id` INT64 required, `name` BYTE_ARRAY UTF8 required, `active`
BOOLEAN required, `score` DOUBLE optional, `note` BYTE_ARRAY UTF8 optional),
four rows in two row groups, nulls in optional columns, and a mix of required
and optional definition-level paths.

Run all checks from the repository root:

```bash
nix develop "path:$PWD" -c bash experiments/parquet/scripts/check.sh
```

The script builds and runs the C reader with both `gcc` and `clang`, compares
both outputs to the expected relation, refuses empty and truncated files, and
runs the Lean parser executable on the same fixture and compares it to the same
expected relation. It then builds the Lean development and its executable
checks.

## Position relative to the theory views

The Lean relation and page/file decoders are the semantic specification target.
The C reader is the first realization over the shared source fragment. This
slice does not yet bind the C text into `Sealean.C.Source` or prove the C
implementation refines the Lean specification; that coupling is the next slice
for the CTT and Iris/ReLoC arms. The relation is deliberately independent of
either semantic view, so both arms can import the same `ParquetSpec` target and
be compared on the same C programs.
