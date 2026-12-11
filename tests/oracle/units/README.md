# Differential oracle for the admitted WAL and btree units

`tools/oracle_differential.sh` drives one corpus row through three engines and
compares their parsed observations: the pinned C projection under the Cerberus
driver, the same generated C compiled natively under AddressSanitizer and
UndefinedBehaviorSanitizer, and the SeaLean concrete semantics in
`Sealean/Sqlite/Wal/Spec.lean` and `Sealean/Sqlite/Btree/Safety.lean`. The
corpus has 30 rows: 9 checksum, 8 WAL frame decoder and 13 btree page decoder
rows. Every observed divergence is classified in `triage.tsv`; the harness
fails when an unregistered divergence appears or a registered one stops
occurring. `--negative` widens the cell-size guard in a throwaway copy of the
btree projection and requires the harness to report the resulting divergence,
so the detector is observed finding a divergence while one is present.

## Purpose and non-gate status

The harness is a development check for the admitted units. It is optional: no
Lake target, `lakefile.toml` stanza, package dependency or CI job refers to it, and
no theorem depends on a corpus row. It compares concrete observations on the
pinned x86-64 little-endian host; it does not prove a correspondence and does
not widen the model's claim.

The ordinary run executes 30 corpus cases plus the two projection digests, the
corpus check and the triage check, and prints one `PASS` or `FAIL` row each.
The `--negative` run replaces the triage row with `PASS negative`.

## Prerequisites

- A Cerberus Cabs driver and runtime built from the pinned source slice. The
  build recipe, source identity and five transforms are
  [docs/planning/cerberus-oracle.md](../../../docs/planning/cerberus-oracle.md)
  sections 1-2; `tools/cerberus_oracle/build.sh` is the recipe.
- The pinned GCC wrapper for the native control and for the driver's cpp
  vector. On the pinned worker the literal toolchain locations are:

  ```bash
  export PATH=/nix/store/1pin5ppvqb4k98yms7xw7xpwb88gilwh-gcc-wrapper-15.3.0/bin:$PATH
  export PATH=/home/sa_109093299163291667573/lean-toolchain/leanprover--lean4---v4.35.0/bin:$PATH
  ```

- The pinned Lean 4.35.0 toolchain, so `lake env lean --run` resolves the
  package imports. The generated Lean uses `maxRecDepth 2000000` and
  `maxHeartbeats 4000000`.
- The package elaborated with `lake build` before the harness runs. The
  generated Lean's imports resolve only from the package's elaborated
  `.olean`s under `.lake/build/lib/lean`; on a fresh checkout that step has not
  run and `lake env lean --run` fails with `unknown module prefix 'Sealean'`.
- A temporary work directory, or `--work DIR` to keep the generated C, Lean,
  logs and the negative control's projection copy.

The C projections are pinned by sha256 in the harness before anything runs:
`c/sqlite/wal_pin.c` is
`d88749bc80a3b0f9760b336ee48cfc10fa3b0e6e12951542041d76c2ba2dded1`, and
`c/sqlite-btree/btree_pin.c` is
`212c22468ad34f5ff8e4bdb730073651f42c64c010a2ecdcb7635a1488edd11e` (the
digest recorded in `tests/btree/triage.md`). A mismatch exits 2.

## Corpus formats

Each file is tab-separated with a header row, lowercase even-length hex for
bytes, decimal for numbers, case names matching `[a-z0-9-]+`, and no blank
fields or comment rows. Case names are unique within a file. A malformed
corpus exits 2.

`corpus/wal_checksum.tsv`

```text
case	big	seedA	seedB	len	payload_hex
```

`big` is `0` for the native little-endian order (the C helper's
`nativeCksum = 1`) and `1` for the byte-swapped order (`nativeCksum = 0`).
`len` is the payload length in bytes, 8 through 65536 and a multiple of 8.

`corpus/wal_decoder.tsv`

```text
case	big	pageSize	seedA	seedB	wal_hex	frame_hex	page_hex
```

`wal_hex` is the 24-byte WAL header prefix, `frame_hex` the 24-byte frame
header and `page_hex` the 512-byte page. The WAL header's page-size field must
equal the `pageSize` column, and its magic must select the order the `big`
column names: `0x377f0682` for `0`, `0x377f0683` for `1`. `pageSize` is `512`
except for the zero-page-size row, which keeps a 512-byte page so the candidate
pair stays well defined.

`corpus/btree_decoder.tsv`

```text
case	pageSize	usable	slack	alloc	page_hex
```

All rows use `pageSize = usable = 512`. `alloc` is `pager` with `slack = 144`
for the pcache-shaped allocation or `exact` with `slack = 0` for a page with no
byte after its image; `page_hex` is exactly `pageSize + slack` bytes. The C
context sets `maxLeaf 477`, `minLeaf 39`, `maxLocal 102`, `minLocal 39`,
`max1bytePayload 102`, `pgno 2`, `hdrOffset 0` and `db.flags =
SQLITE_CellSizeCk`; the model derives the same bounds from the usable size.

## Canonical rows and comparison

An engine prints one line per case. The grammar fixes the keys and their
order, and the alphabet is restricted to `[A-Za-z0-9_=:,;. -]`, so the
driver's JSON `stdout` needs only `\n` unescaped. An empty list is `-`.

```text
checksum <case> a=<u32> b=<u32>
frame <case> ok=<0|1> page=<u32|-> dbsize=<u32|-> cks=<u32>,<u32> [ctx=<u32>,<u32>]
decode <case> ok=<0|1> kind=<intKeyLeaf|intKeyInterior|indexLeaf|indexInterior|-> nCell=<u32|-> cells=<off:size;...|-> [reads=<off:len;...>] [attempt=<off:len>] [error=<badFlags|tooManyCells|badCellPointer|oversizeCell|shortRead|varintOverflow>]
<unit> <case> ub=<token>
```

The last form is the canonical encoding for an engine that reports undefined
behaviour, where no defined stdout row exists; the harness does not print such
a row. It folds a UB observation into the case's divergence detail instead —
`oracle=ub=<token>` and `native=ub=<class>` beside the model's row — and the
grammar keeps the form as the encoding those details use. `ctx` is the C
decoder's running checksum after the call and is native evidence, not a
compared field. `reads`, `attempt` and `error` are model-only. The harness
parses each row into `key=value` fields and never satisfies a column by the
presence of tokens in a concatenated line.

| column | checksum | frame | decode | comparison |
| --- | --- | --- | --- | --- |
| `a`, `b` | all three | - | - | exact integers |
| `ok` | - | all three | all three | exact; a UB engine contributes its token instead |
| `page`, `dbsize` | - | all three | - | exact when `ok=1`, `-` otherwise |
| `cks` | - | all three | - | exact integers, including the candidate on a refusal |
| `kind`, `nCell`, `cells` | - | - | all three when `ok=1` | exact strings, integers and element-wise `off:size` lists |
| `ctx` | - | C engines only | - | recorded, not compared |
| `reads` | - | - | model only | model memory evidence |
| `attempt` | - | - | model only on the varint-overflow row | triage evidence |
| `error` | - | - | model only | classification evidence |

The `attempt` extent is reconstructed from the page's first cell pointer, so it
is that cell's attempted varint extent; on the single-cell `lookahead-exact`
row the first cell pointer is the failing cell.

The defined/UB column records the oracle's `Defined`/`Undefined` status and
token and the native process's exit class (`0`, `sanitizer`, `abort`). These
are evidence; a Cerberus UB token and a sanitizer class are not the same
predicate and are not equated.

## Native controls

Each native case is one process, so a sanitizer abort is attributable to that
case. The generated source is compiled with:

```bash
cc -std=c11 -Wall -Wextra -Werror -Wno-unused-function -O1 -g \
  -fsanitize=address,undefined -fno-omit-frame-pointer -DNDEBUG
```

and run with `ASAN_OPTIONS=detect_leaks=0:abort_on_error=0:symbolize=1` and
`UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1`.

The corpus bytes are emitted once as little-endian `unsigned int` constants, so
the checksum and frame inputs are four-byte aligned; a byte array at an
unaligned address makes the oracle report `UB025_misaligned_pointer_conversion`
inside `walChecksumBytes`. The generated C has one documented `#ifdef
__cerb__` branch: under the driver the page object is the static aligned array
(512 bytes for an exact row, 656 for a pager row); natively the process
`malloc`s exactly 512 or 656 bytes and copies the same constants in. Both
engines therefore read the same byte image, with the same addressable length.

The native process for `btree_decoder lookahead-exact` exits nonzero with an
ASan report: `heap-buffer-overflow`, `READ of size 1` at offset 512, at
`cellSizePtrTableLeaf` in `c/sqlite-btree/btree_pin.c`.

## Triage

`triage.tsv` is tab-separated with the header

```text
unit	case	classification	reason	native_control
```

and a closed classification vocabulary:

- `C bug`: the native control agrees with the model and the oracle differs.
- `model/reader gap`: the oracle and the native control observe a defined or
  memory behaviour the model's read set does not admit.
- `oracle bug`: the oracle's defined value differs from both the native row and
  the model.

Rows are sorted under `LC_ALL=C`, `unit` is one of the three corpus units, and
a `unit case` pair is unique. The harness compares the set of observed
divergences with the registry: a divergence without a row fails as
`unregistered divergence`, and a registry row whose divergence no longer
occurs fails the `triage` row. A divergence is never inferred into a
classification; the registry states it.

The corpus has one observed divergence:

```text
btree_decoder	lookahead-exact	model/reader gap	The pin reads offset 512 in cellSizePtrTableLeaf on an exact 512-byte page; the model refuses the varint at 508 (508 + 5 > 512) and records the attempted extent.	ASan heap-buffer-overflow READ of size 1 at a 512-byte region; oracle UB_CERB002a_out_of_bound_load.
```

The ordinary run prints the parsed evidence beside the registered row:

```text
registered btree_decoder lookahead-exact model/reader gap: model ok=0 kind=- nCell=- cells=- attempt=508:5 error=varintOverflow; oracle=ub=UB_CERB002a_out_of_bound_load; native=ub=sanitizer
```

The pager-shaped row of the same image (`btree_decoder lookahead`, slack 144)
agrees on `corrupt`/`oversizeCell` on all three engines and needs no registry
row.

To register a new divergence, add one row naming the unit, the case, the closed
classification, the reason and the native control, then re-run the ordinary
harness. Registering a row without a divergence, or leaving a divergence
unregistered, makes the run fail.

`--negative` copies `c/sqlite-btree/btree_pin.c` under `--work`, requires the
guard text `if( pc+sz>usableSize ){` exactly once, rewrites it to
`if( pc+sz>usableSize+8 ){`, and points both C engines at the copy. The pager
lookahead row then changes verdict on the C side while the model still rejects,
so the harness prints:

```text
DIVERGE btree_decoder lookahead: ok: model=0 oracle=1 native=1
```

and `PASS negative`. The tracked projection is never modified; its digest is
re-checked after the run.

## Excluded rows and limits

Bad magic rows are excluded from the decoder unit. The pinned `walDecodeFrame`
never reads the WAL magic: the caller derives `nativeCksum` from
`Wal.hdr.bigEndCksum`, so a bad-magic row would compare the model's
`orderOfMagic = none` with an arbitrary C selection. That is an
interface/reader boundary, not a decoder divergence. Magic selection stays
covered by the model-only `#guard` witnesses at
`Sealean/Sqlite/Wal/Spec.lean:482` and `:491`.

No 64 KiB checksum row is in the Lean corpus: the model's own `#guard` at
`Sealean/Sqlite/Wal/Spec.lean:396-397` covers 65536 bytes, and the two
512-byte corpus rows already exercise the C helper's 64-byte unrolled branch.

The enormous-payload varint row is excluded because the payload's 32-bit
truncation at `btree_pin.c:386` has not been measured as a cross-engine row;
`tests/btree/triage.md` records it as a bounded item rather than a modelled
behaviour.

The `cell-pointer-unchecked` row is excluded because it deliberately disables
the cell-size check, and the model is the checked configuration. Including it
would manufacture a configuration divergence; the native route keeps its own
`B4` row for it.

The harness is restricted to the pinned x86-64 little-endian host because the
checksum input is an aligned `unsigned int` array and the projections select
their byte-order branches from macros. The pager row's 656-byte object stands
for the pcache line, not for every allocator. The mmap page path is outside the
stated buffer contract and is not exercised.

The harness is not part of lake build.

## Commands and exit statuses

Build the driver and runtime as
[docs/planning/cerberus-oracle.md](../../../docs/planning/cerberus-oracle.md)
sections 1-2 describe, where `PINNED_SOURCE` is the pinned archive or checkout
and `NIXPKGS` the resolved nixpkgs checkout:

```bash
WORK=/tmp/c2-bridge-build
bash tools/cerberus_oracle/build.sh \
  --tarball "$PINNED_SOURCE" --work "$WORK" --nixpkgs "$NIXPKGS"

export PATH=/nix/store/1pin5ppvqb4k98yms7xw7xpwb88gilwh-gcc-wrapper-15.3.0/bin:$PATH
export PATH=/home/sa_109093299163291667573/lean-toolchain/leanprover--lean4---v4.35.0/bin:$PATH

lake build

bash tools/oracle_differential.sh \
  --oracle "$WORK/src/_build/default/backend/driver/main.exe" \
  --runtime "$WORK/src/runtime" \
  --cc gcc --lake lake
```

The ordinary run at this revision printed `34 passed, 0 failed` and exited 0:
the two projection digests, the corpus check, 30 case rows and the `triage`
row. The `--negative` run printed `33 passed, 0 failed` and exited 0: the
`DIVERGE` row above stands in place of the `lookahead` case's `PASS`, and
`PASS negative` replaces `triage`:

```bash
bash tools/oracle_differential.sh --negative \
  --oracle "$WORK/src/_build/default/backend/driver/main.exe" \
  --runtime "$WORK/src/runtime" \
  --cc gcc --lake lake
```

`--help` prints the usage and exits 0. The options are `--oracle PATH`,
`--runtime DIR`, `--cc CMD` (default `cc`), `--lake CMD` (default `lake`),
`--corpus DIR` (default `tests/oracle/units/corpus`), `--work DIR` (default a
temporary directory removed on exit), `--negative` and `--help`. The harness
derives the repository root from its own path and fetches nothing.

Exit status is 0 when every row passed, 1 when a row failed, and 2 on a usage
error, a missing oracle/runtime/compiler/lake command, a malformed corpus, a
pinned-projection digest mismatch, or a missing mutation site in `--negative`.

## Trust boundary

The Cerberus oracle is a development reference, not a kernel component. The
harness makes no claim about a compiled binary, an ABI, a particular allocator,
concurrency, the mmap page path or attacker reachability. It records the
oracle's `Defined`/`Undefined` token and the native sanitizer class as separate
observations under one defined/UB column and does not identify them with each
other. The model's `reads` and `varintReads` are its memory evidence; the
native sanitizer report is the memory observation.

The two pinned projections are checked by digest before use, but the driver
binary's provenance is only the path the caller supplies: the harness cannot
prove the binary was built from the current C2 recipe. A corpus transcription
error appears as a real divergence and is resolved in the corpus, never by
editing the registry to hold an expected output.
