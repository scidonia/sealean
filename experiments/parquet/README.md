# Parquet as a relation: bounded slice with dictionary and Snappy support

This directory is the concrete example for the CTT and Iris/ReLoC views: a
Parquet file is treated as a relation, specified in Lean, and realized by a C
reader. The subset is flat but covers the compression, dictionary, optional,
row-group and page-version paths used by ordinary single-table Parquet files.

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
checks.

## Position relative to the theory views

The Lean relation and page/file decoders are the semantic specification target.
The C reader is the first realization over the shared source fragment. This
slice does not yet bind the C text into `Sealean.C.Source` or prove the C
implementation refines the Lean specification; that coupling is the next slice
for the CTT and Iris/ReLoC arms. The relation is deliberately independent of
either semantic view, so both arms can import the same `ParquetSpec` target and
be compared on the same C programs.
