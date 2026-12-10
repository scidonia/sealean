# Cerberus Cabs oracle bridge

This page is the normative record of the offline Cerberus Cabs bridge in
`tools/cerberus_oracle` and `tests/oracle/cabs`. It pins the OCaml Cerberus
frontend slice and its toolchain, records the five deterministic transforms
that let the upstream Lem package regenerate the frontend, fixes the cpp vector
the parser is fed, describes the staging layout that makes the output
path-independent, records the six Cabs JSON fixtures and the manifest that pins
them, follows the schema the Lean `CabsImport` decodes, and states the trust
boundary and the limits of the claim.

The oracle is a development reference, not a kernel component. Nothing in the
bridge is part of `lake build`, no Lean theorem depends on a fixture's bytes,
and no compiler, binary, ABI, exploit or reachability claim is made from this
route. The fixtures are the bridge's contract: a source, toolchain or recipe
change that moves their bytes is a contract change, not a refresh.

Tracked artifacts: `tools/cerberus_oracle/build.sh`, `run.sh`, `check.sh`,
`pins.tsv`, `versions.tsv` and `README.md`, plus `tests/oracle/cabs/` with one
`<unit>.cabs.json` per unit and `manifest.tsv`. No upstream source tree, tarball
or build output is committed; the source input is supplied per build and the
recipe fetches nothing.

## 1. Pinned source and toolchain

The source is the `cerberus-lean` fork at commit
`77229f8463f27c86b9ed1fa8d9cfbd8888b7d070`. `build.sh` accepts exactly one of
`--tarball PATH` (an archive of that commit) and `--source DIR` (a checkout of
it), and never mutates either. The tarball is extracted under `--work` for a
build and into a temporary directory for `--check-only`.

The input is filtered to the OCaml driver's inputs by one rule set, implemented
once and used both to populate `--work/src` and to compute the tree digest, so
the copy and the digest cannot disagree. The filter excludes `.git`, any
directory named `coq` at any depth, `lean_frontend`, `tests`, `docs`, `_build`,
`public`, `generated_tex`, `backend/playground/tests`, `memory/cheri-coq`,
`ocaml_frontend/generated`, `sibylfs/generated` and `docker_entry_point.sh`.
A rule that matches nothing at the pinned commit is inert. The filter refuses a
symbolic link rather than following it: a tree that carries one fails the
`tree` row and exits 2, because the digest never sees linked content.

The filtered, unpatched tree holds **779 files** with sha256
`6a93c45f280a2d419b9310b961972f77ca5aa7c99b060dd84857dbcdadf32f68`. The same
779-file tree and the same digest come from the pinned archive and from a full
`git archive` extraction of the pinned commit. The tree digest is computed as:
the sorted relative paths, one `<sha256>  <path>` line per file, then one final
sha256 over those lines.

`pins.tsv` is tab-separated with the header `kind`, `role`, `path`, `sha256`,
sorted under `LC_ALL=C`, and carries the identity of the input:

- Eight `pinned source` rows, one for each file the input must carry:
  `Makefile`, `dune`, `dune-project`, `backend/lean_export/cabs_json.ml`,
  `frontend/model/cabs.lem`, `parsers/c/c_parser.mly`, `parsers/c/c_lexer.mll`
  and `parsers/c/lexer_feedback.ml`. Each is required, each digest is compared,
  and all eight are covered by the tree digest.
- Two `pinned reference` rows for the fork files the slice excludes by design:
  `lean_frontend/CabsImport.lean` (sha256 `4c4d952aa5a23bb637d8498a6ea8b541fd75ad4853b8a55d530b4204259b8928`)
  and `lean_frontend/SUPPORTED.md` (sha256 `bf0b909334444315e34ad2926b76dddd270617f04e60c7ca2f29abf41bc98d21`).
  They are checked when the supplied input carries them (a full checkout) and
  counted as not carried when it does not (the trimmed archive), with both
  counts printed. Their digests were verified against the full fork checkout at
  the pinned commit, not against the filtered slice.
- One `pinned tree .` row with the 779-file digest above.
- One `pinned recipe tools/cerberus_oracle/run.sh` row with sha256
  `794b42f835a13aad511bb9fd387e4f9b5eac430218d2f0d15dcba58059093c36`, so an
  edited runner makes the fixtures stale and the validator fails closed.

The tree row is recomputed on every run before any transform is applied, over
the same filter that stages the build. A one-byte mutation of a pinned file
fails the `source <path>` row naming that file and exits 2; a change to any
other file in the filtered slice fails the `tree` row. A tree that already
carries the transforms is refused with a reason instead of a digest mismatch.

`versions.tsv` is tab-separated with the header `kind`, `name`, `version` and
names the toolchain the recipe was observed with: **seven tools** — `ocaml`
5.4.1, `dune` 3.21.1, `menhir` 20260203, `lem` 2025-03-13, `gcc` 15.3.0, `ld`
2.46, `make` 4.4.1 — and **22 findlib libraries**, including `lem` 2025-03-13,
`menhirLib` 20260203, `yojson` 3.0.0, `ppxlib` 0.38.0, `ppx_deriving` 6.1.1 and
`zarith` 1.14. `versions.tsv` is authoritative for the library set.

The toolchain's identity is the version strings in `versions.tsv` together with
the nixpkgs source the recorded build used. The same version numbers resolved
from a different nixpkgs checkout are not distinguished; the version comparison
fences the numbers, and the recorded source named on the `versions` row fences
where they came from.

Exactly two toolchain sources are accepted, and neither is the ambient Nix
registry:

- `--nixpkgs DIR`, a resolved nixpkgs checkout. Each attribute is evaluated
  offline with `nix eval --offline --raw "path:DIR#<attr>.outPath"` and
  realised with `nix build --offline --no-link`; the resolved store paths
  contribute `bin` to `PATH` and their `site-lib` directories to `OCAMLPATH`.
- A supplied `PATH`/`OCAMLPATH` that already runs `dune --version`, `ocamlfind
  query` and the rest with the pinned versions.

The recorded build resolved the pinned toolchain from this nixpkgs checkout:

```text
/nix/store/0j3mwnl5n7xfl45ar8nn4z08iq5l34qq-source
```

The scripts fetch nothing anywhere: every resolution is offline, and a clean
worker must already hold the pinned toolchain closure, or supply a
`PATH`/`OCAMLPATH` that does. A store path the machine lacks fails loudly
instead of being fetched. The ambient registry is not a toolchain source at
all, because it would let a machine's channel decide which package contents the
recipe validates. With neither accepted source the `versions` row fails and the
script exits 2, in `--check-only` as well as a full run; the comparison is
never skipped.

## 2. Build recipe and the five transforms

A full run resolves and checks the toolchain, validates `pins.tsv`, extracts the
tarball under `--work/input` (or reads `--source`), filters the input into
`--work/src`, refuses symlinks and an already patched tree, recomputes the
per-file pins and the tree digest, applies the five transforms inside
`--work/src`, runs `make prelude-src`, runs `dune build
backend/driver/main.exe`, and records the resulting binary. The supplied
archive or checkout is never mutated. `--check-only` performs the same
verification without patching or building, extracts to a temporary directory
outside the repository, and writes nothing to the repository itself.

Each step prints one `PASS <row>` or `FAIL <row>: <detail>` line, and the run
ends with `<n> passed, 0 failed`. The row set is `versions`; `pins`; one
`source <path>` row per pinned source; `tree`; `reference`; `recipe`;
`transform-1` through `transform-5`; `prelude-src`; `dune-build`; and `binary`.
With the current `pins.tsv` that is 21 rows for a full build; the build
observed for this record printed 20 rows before the `recipe` row was pinned,
which is the same row set with that one row absent.

The five transforms, each with its observed count. Each fails closed when
nothing matches where a match is expected.

1. Delete every `.lem` line whose first token is `declare {lean}` or `declare
   lean`, because the upstream Lem package has no Lean backend. Observed: 580
   declare lines deleted from 48 of the slice's 101 `.lem` files.
2. Remove `lean` from declaration target sets, including `{ocaml;lean}`,
   `{ocaml; lean}`, `{ocaml; coq; lean}`, `{ocaml; coq; isabelle; tex; lean}`
   and `{ ocaml;coq;lean}`. The edit copies `(* ... *)` comments verbatim, so a
   `{lean}` quoted inside a comment is not a target set. Observed: 47 target-set
   members removed — 41 from `frontend/concurrency/cmm_csem.lem` and 6 from
   `frontend/concurrency/cmm_op.lem` — and 0 remaining outside comments.
3. Replace the top-level `dune` `(dirs ...)` line with the one without `coq`
   and `runtime`. Observed: both entries removed from the one line.
4. Remove `monomorphic` from the `(libraries ...)` line of
   `ocaml_frontend/dune`. Observed: the one entry removed.
5. Create `lean_frontend/handwritten_copy.manifest` containing `Main.lean`. The
   Makefile parses that manifest before any target runs and fails closed
   without it; the OCaml build copies no Lean file. Observed: the stub created
   inside `--work`, never in the repository.

`make prelude-src` regenerates `ocaml_frontend/generated` and
`sibylfs/generated`. The `dune-build` row counts menhir's `was arbitrarily
resolved` conflict warnings and the sample sentence count; the observed build
reported one shift/reduce and three to four reduce/reduce conflicts per grammar
over 1207 sample input sentences, and built the driver successfully.

The `binary` row records the built executable as an observation: 44,157,808
bytes with sha256
`2d5b89fc3d4338cdcbc9a96c3241a76e1b860cdee8d344457f01a60eda0a30bd` at
`--work/src/_build/default/backend/driver/main.exe` on the recorded build. It
is not a byte-reproducibility claim about the OCaml link output; the
reproducibility the bridge promises is the fixture bytes, which the manifest
pins and `--verify` reproduces.

## 3. The cpp boundary

The driver is invoked with `--cabs-json` and an explicit cpp command vector. The
vector is part of the recipe and is pinned in `run.sh` and in this page:

```text
gcc -std=c11 -E -CC -Wno-builtin-macro-redefined -nostdinc -undef -D__cerb__ -D__attribute__(x)=
```

The parser is fed the preprocessor's output, so every fixture is a parse of the
preprocessed unit, not of the source text. Three details of the vector decide
which text is parsed:

- `-undef` leaves `__GNUC__` undefined. In `c/sqlite/wal_pin.c` that selects the
  portable byte-swap fold, not the `__builtin_bswap32` branch.
- `-D__attribute__(x)=` erases GNU attributes. The fork parser refuses
  `__attribute__` by design (`lean_frontend/SUPPORTED.md:75`, commit
  `77229f8`), so an attributed source compiles only after the attribute has
  been removed by the preprocessor.
- `-nostdinc` with `-I .` keeps host headers out of the preprocessed text. The
  driver force-includes the runtime's `builtins.h` from
  `./prefix/lib/cerberus-lib/runtime`, which the stage installs; that is why
  fixture positions name both `./prefix/...` and `repo/...` files.

`gcc` is invoked by name at run time and is the one external tool call in the
recipe that is not a file in the pinned tree. Section 8 states the
prerequisite and the fail-closed refusal.

`btree_native_probe` additionally receives
`-D 'BTREE_PIN_C="repo/c/sqlite-btree/btree_pin.c"'`, a stage-relative path, so
its include of the pinned projection resolves inside the stage.

## 4. Staging and path independence

`run.sh` creates a temporary staging directory and links the two inputs into
it: `repo -> --repo` and `prefix/lib/cerberus-lib/runtime -> --runtime`. It
then runs the driver from the staging directory with
`CERB_INSTALL_PREFIX=prefix` on the unit path `repo/<unit>`. Everything the
exporter records is therefore relative to the stage: paths name `repo/...` or
`prefix/...`, sometimes with one leading `./`, and no absolute path or checkout
location reaches a fixture.

The compact fixture is the driver's stdout with each line's leading whitespace
removed, the remaining lines joined, and exactly one trailing newline. The
driver's own bytes are kept in the stage as `<unit>.pretty.json`, and both
digests are recorded in the manifest: `sha256` over the compact fixture and
`pretty_sha256` over the driver's bytes. The compaction is whitespace-only and
the pretty digest lets it be checked rather than merely asserted.

`--verify` reruns the driver for all six units, recomputes both digests, and
compares them with the manifest without writing to the repository or the
fixture directory. A rerun from the same checkout and a rerun from a second
copy of the repository produce byte-identical fixtures, which is the path
independence the staging layout buys. `--keep-stage` keeps the staging
directory and prints its path; otherwise it is removed on exit.

Every path in the six fixtures is under `repo/` or `prefix/` after at most one
leading `./`. The validator's `paths` row strips that one `./` and rejects any
other prefix.

## 5. Fixtures and the manifest

Six units are produced, each from a tracked SeaLean source file:

| unit | parsed unit | compact bytes |
|---|---|---|
| `wal_pin` | `c/sqlite/wal_pin.c` | 572748 |
| `wal_layout_probe` | `c/sqlite/layout_probe.c` | 1218022 |
| `wal_native_reference` | `tests/wal/native_reference.c` | 2585521 |
| `btree_pin` | `c/sqlite-btree/btree_pin.c` | 2042246 |
| `btree_layout_probe` | `c/sqlite-btree/layout_probe.c` | 3043336 |
| `btree_native_probe` | `tests/btree/native_probe.c` | 3024272 |

`manifest.tsv` has the header `unit`, `fixture`, `bytes`, `sha256`,
`pretty_sha256`, `schema` and six data rows sorted under `LC_ALL=C`. The
fixture column is `<unit>.cabs.json`; `sha256` is the compact digest and
`pretty_sha256` the driver's; the schema token is `cabs-json/tunit/v1`.

Each fixture is one compact line. It opens with the TUnit tokens
`{"tag": "TUnit","decls": [` and closes with the digest tokens
`],"digest": "<32 lowercase hex>"}`; the exporter's spaces after the colons and
commas survive compaction. The digest is the oracle's source digest, which the
Lean importer also requires.

`check.sh` validates the tracked fixtures offline and read-only, with no OCaml,
no driver binary, no toolchain and no network. Its rows, in order, are:

- `manifest`: header, seven lines, six tab-separated fields per row, the six
  units in `LC_ALL=C` order, fixture names, byte counts, both digests' shape,
  the schema token and the presence of exactly six fixtures.
- `digest`: each fixture's byte count and compact sha256 equal to the manifest.
- `shape`: one line, one trailing newline, the TUnit opening tokens and the
  digest closing tokens.
- `positions`: string `file` and `lexing_file`, JSON-number `line`, `col` and
  `lexing_line`, and exactly as many five-field position objects as field sets.
- `paths`: every recorded file name under `repo/` or `prefix/`, after one
  leading `./`.
- `recipe`: the one `pinned recipe` row names `run.sh` and its sha256 equals the
  current file, so an edited runner makes the fixtures stale.
- `negative`: with `--negative`, a copy of the fixtures with one byte appended
  is required to fail the `digest` row in the same run, while the tracked
  fixtures pass it.

Observed on the tracked fixtures: `6 passed, 0 failed` without `--negative` and
`7 passed, 0 failed` with it, exit 0 in both cases; the negative run prints the
mutated copy's `FAIL digest` line before its passing `negative` row. The
validator writes nothing to the repository or the fixture directory.

## 6. The CabsImport consumption path

The reference consumer is the fork's `lean_frontend/CabsImport.lean` at commit
`77229f8`. The exporter and the importer are two sides of one wire shape:

- The exporter writes a position in `backend/lean_export/cabs_json.ml:45-53`
  (`json_of_pos`): `"file"` as a string, `"line"` as a JSON number, `"col"` as
  a JSON number, `"lexing_file"` as a string and `"lexing_line"` as a JSON
  number. The source triple and the lexing position are both present.
- The importer reads it in `lean_frontend/CabsImport.lean:161-167`
  (`jsonToPos`, position shape at `:150`): `getStr` for `file` and
  `lexing_file`, `getNat` for `line`, `col` and `lexing_line`. All five fields
  are required; a document missing `lexing_file` or `lexing_line` is refused
  rather than defaulted. `getNat` (`:116-125`) also accepts a digit string, but
  the exporter writes numbers.
- `labelsOfParsed` (`:887-897`) reads the document's `digest` and requires a
  32-character lowercase-hex string (`:890-893`); a missing field or another
  shape is an error. `parseJson` (`:914-916`) returns the pair
  `(digest, TUnit)`.

The manifest's schema token names the shape the validator asserts: one TUnit
document with the exporter's `decls` list and its `digest` field, positions in
the five-field form with typed fields, and file names under `repo/` or
`prefix/`.

SeaLean at this revision has no Cabs import. `docs/planning/ROADMAP.c-work.md`
item C3 depends on C2 and consumes these same fixtures; it builds
`Sealean/C/Frontend/Cabs.lean`, `Lexer.lean` and `Parser.lean` and the
construct-by-construct differential against them. Not fed through a compiled
importer in this item; C3's differential is where executable consumption lands.

The fork's `CabsImport` is not compiled here: it needs a generated `Cabs`
module from the fork's pinned `lem-lean` backend, which is unavailable offline,
and the roadmap's rule that C3 construct the real Cabs types rather than a
parallel AST refuses a hand-transcribed stub. The bridge establishes the
schema, the bytes and the path, not a Lean-side parse; the importer anchors
above are read from the pinned source, not observed through a build.

## 7. Trust boundary and non-gate status

The bridge is a development reference. It is not part of `lake build`; no Lake
target, package or dependency reads `tools/cerberus_oracle` or
`tests/oracle/cabs`; no Lean theorem depends on the fixtures. The fixtures
constrain the future parser differential, not the kernel, and nothing here
makes a compiler, binary, ABI, exploit or reachability claim.

The boundaries within which the fixtures mean what they say:

- **Generator.** The recipe uses the upstream Lem package at 2025-03-13 rather
  than the fork's pinned `lem-lean` backend, which is unavailable offline. The
  generated OCaml frontend may therefore drift at the generator level. The C
  parser, lexer, feedback and exporter are the fork's own unmodified code and
  are pinned by `pins.tsv`.
- **No Lean code.** `declare lean` lines and `lean` target-set members are
  removed from the `.lem` input, and no Lean code is generated or built on this
  route. The removed material is Lean-only; the Lean-side Cabs types are not
  produced here.
- **Dune scope.** `coq` and `runtime` leave the top-level dune directory list
  and `monomorphic` leaves `ocaml_frontend`, so only the OCaml driver is built.
  Nothing else in the workspace is claimed to build.
- **Manifest stub.** The Makefile fails closed without
  `lean_frontend/handwritten_copy.manifest`; the recipe creates it with
  `Main.lean` inside `--work` so the prelude step parses. No Lean target runs,
  and the file never enters the repository.
- **Attribute erasure and preprocessed parse.** The fixture is the parse of the
  preprocessed unit with GNU attributes erased; it is not a parse of the source
  text. The cpp vector is fixed in section 3 and in `pins.tsv`'s recipe row, so
  a changed vector invalidates the fixtures.
- **Compact form.** The compaction removes line-leading whitespace only and is
  checked by the pretty digest, which `--verify` reproduces from the driver
  before compacting.
- **Schema, not compiled consumption.** The fixtures are checked against the
  field set and strictness read from `CabsImport.lean`, not fed through a
  compiled importer; section 6 states why and where consumption is exercised.
- **Binary observation.** The driver's size and digest are an observation of
  one build, not a reproducibility claim about the link output.
- **Filter and symlinks.** The exclusion set is wider than the first minimal
  list and covers Coq trees, the documentation site, generated tex, playground
  inputs, the cheri-coq memory backend and a container entry script. Every
  excluded path is outside the OCaml driver, and a symlink fails closed rather
  than being followed to content the digest never saw.
- **External cpp.** `gcc` is invoked at run time and is outside the pinned
  tree. A different `gcc` sees different predefined macros and erases
  attributes differently, so it could change the fixtures while every pin
  still matched; the caller supplies the toolchain's `gcc`.

## 8. Commands, expected output and exit statuses

The commands run offline from the root of the SeaLean checkout named by
`REPO` (or a copy of it). `FORK` is a local checkout of the fork, `ARCHIVE` a
path for the source input, and `WORK` a scratch build directory outside the
repository. The source input is created from the pinned commit:

```sh
git -C "$FORK" archive --format=tar 77229f8463f27c86b9ed1fa8d9cfbd8888b7d070 \
    -o "$ARCHIVE"
```

Check the source identity and the toolchain without building. The input is
extracted to a temporary directory outside the repository and the pinned
nixpkgs is named explicitly; nothing is written to the repository:

```sh
bash tools/cerberus_oracle/build.sh --tarball "$ARCHIVE" --check-only \
    --nixpkgs /nix/store/0j3mwnl5n7xfl45ar8nn4z08iq5l34qq-source
```

Expected: `PASS versions 7 tools, 22 libs (source: --nixpkgs ...)`, `PASS pins
8 source, 2 reference, 1 tree, 1 recipe rows`, one `PASS source <path>
<sha256>` per pinned file, `PASS tree
6a93c45f280a2d419b9310b961972f77ca5aa7c99b060dd84857dbcdadf32f68 (779 files)`,
`PASS reference checked=2 not-carried=0` for this archive and one `PASS recipe
tools/cerberus_oracle/run.sh`; then `13 passed, 0 failed` and exit 0. An input
that does not carry `lean_frontend` prints `PASS reference checked=0
not-carried=2` on the same row; both forms are accepted. Without `--nixpkgs`
and without the toolchain on `PATH`, the first row fails and the script exits 2
with a detail naming both accepted sources; the version comparison is never
skipped.

Build the driver from the same input. The build writes only under `WORK`; the
supplied tree is never mutated:

```sh
bash tools/cerberus_oracle/build.sh --tarball "$ARCHIVE" --work "$WORK" \
    --nixpkgs /nix/store/0j3mwnl5n7xfl45ar8nn4z08iq5l34qq-source
```

Expected: the 13 preflight rows above, then the five transform rows with their
counts, `PASS prelude-src ...`, `PASS dune-build built
backend/driver/main.exe ...` and `PASS binary <path> 44157808 bytes sha256
2d5b89fc3d4338cdcbc9a96c3241a76e1b860cdee8d344457f01a60eda0a30bd`; then
`<n> passed, 0 failed` — 21 rows with the current pins — and exit 0. The driver
is at `$WORK/src/_build/default/backend/driver/main.exe`.

Produce the fixtures. The `gcc` of the pinned toolchain must be on `PATH`; the
step supplies it explicitly and the driver then spawns that compiler:

```sh
PATH=/nix/store/1pin5ppvqb4k98yms7xw7xpwb88gilwh-gcc-wrapper-15.3.0/bin:$PATH \
  bash tools/cerberus_oracle/run.sh \
    --binary "$WORK/src/_build/default/backend/driver/main.exe" \
    --runtime "$WORK/src/runtime" --repo "$REPO" --out tests/oracle/cabs
```

Expected: one `PASS <unit> bytes=<n> compact_sha256=<...> pretty_sha256=<...>`
row per unit with the six byte counts of section 5, then `run: 6 passed, 0
failed` and exit 0. The six fixtures and `manifest.tsv` are written under
`--out`.

Verify the same bytes without writing. `--verify` reruns the driver, so it
needs the same `gcc` prefix:

```sh
PATH=/nix/store/1pin5ppvqb4k98yms7xw7xpwb88gilwh-gcc-wrapper-15.3.0/bin:$PATH \
  bash tools/cerberus_oracle/run.sh \
    --binary "$WORK/src/_build/default/backend/driver/main.exe" \
    --runtime "$WORK/src/runtime" --repo "$REPO" --verify
```

Expected: one `PASS verify <unit> ...` row per unit, `run: 6 passed, 0 failed`,
exit 0, and no change in `$REPO` or the fixture directory. Run from a second
copy of the repository, the same six rows and digests are reported.

Without that `PATH` prefix on a host whose shell carries no `gcc`, the same
command exits 2 with the setup error

```text
cerberus_oracle/run.sh: cpp command not found on PATH: gcc (the pinned cpp vector invokes it)
```

which is one setup failure, not six unit failures. The measured prefix is the
wrapper directory alone. A host `gcc` is not a substitute, because a different
`gcc` sees different predefined macros and erases attributes differently, so it
could change the fixtures while every pin still matched.

Validate the tracked fixtures and the recipe with no toolchain at all; the
check is offline and read-only, needs no OCaml and no driver binary, and writes
nothing to the repository or fixture directory:

```sh
bash tools/cerberus_oracle/check.sh --dir tests/oracle/cabs
bash tools/cerberus_oracle/check.sh --dir tests/oracle/cabs --negative
```

Expected: `PASS manifest`, `PASS digest`, `PASS shape`, `PASS positions`, `PASS
paths`, `PASS recipe`, then `6 passed, 0 failed` and exit 0. With `--negative`,
a mutated copy's `FAIL digest` line is printed and the run ends `7 passed, 0
failed`, exit 0.

Exit statuses:

| script | 0 | 1 | 2 |
|---|---|---|---|
| `build.sh` | every row passed | a build step failed | usage error, version mismatch or source-identity mismatch |
| `run.sh` | every unit passed | a unit failed or a digest did not match the manifest | usage or setup error, including a missing `gcc` |
| `check.sh` | every row passed | a row failed | usage error |

## 9. Limits

- Six units only: the WAL and btree units named in section 5. Another unit needs
  its own fixture, manifest row and recipe coverage; the manifest's six rows
  are exhaustive.
- One toolchain: the versions in `versions.tsv` on x86-64 Linux, with one cpp
  vector. A different `gcc` or a different nixpkgs checkout with the same
  version numbers is outside what the pins distinguish.
- Syntax only: the fixtures are Cabs parses of the admitted subset. No typing,
  layout or semantic result is claimed, and no compiler, binary, ABI, exploit
  or reachability property follows from a fixture.
- No preprocessor: the cpp stage is the external `gcc` vector of section 3.
  The bridge parses preprocessed text and does not implement or verify the
  preprocessor.
- Schema conformance, not compiled consumption: the fixtures are checked
  against the field set and strictness read from `CabsImport.lean`; no Lean
  parse of them runs on this route.
- One observed build: the driver's size and digest are observations, not a
  reproducibility claim. The fixture bytes, the manifest and the recipe pin are
  the reproducible surface.
- The oracle is a development reference, not a kernel component. It is never
  part of `lake build`.
