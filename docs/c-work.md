# C work: semantics fidelity, front end and oracle

This page records the C-work programme that followed the safety-law programme
(S1-S7). Items C1-C6 are delivered and merged; C7 is this record. The
programme has two tracks. The first makes the btree decoder model faithful to
the pinned reader and re-proves `DecodeSafetyClaim` over the corrected model.
The second delivered a Lean front end for the admitted C subset — a parser that
builds the real generated Cabs types, an adapter into `Sealean.C.Source`, and
differentials against the pinned Cerberus Cabs oracle and against the concrete
semantics — and expanded the admitted subset as the shipped units require.

The front end is a **tested translation into `Sealean.C.Source`**, not a
proof-producing compiler. The adapter is exercised by checked rows; no theorem
states that it preserves the meaning of arbitrary C. The kernel theorems are
about the emitted `Sealean.C.Source` terms, and they do not flow back through
the front end. Nothing here claims correspondence to a C compiler, a binary, an
ABI, an exploit or attacker reachability, and the source semantics itself is
trusted and tested with no proved correspondence to a C source text.

The component records are [safety.md](safety.md) (C1),
[planning/cerberus-oracle.md](planning/cerberus-oracle.md) (C2),
[planning/lean-c-parser.md](planning/lean-c-parser.md) (C3),
[planning/c-frontend.md](planning/c-frontend.md) (C4),
[../tests/oracle/units/README.md](../tests/oracle/units/README.md) (C5) and
[planning/c-coverage.md](planning/c-coverage.md) (C6).
[planning/ROADMAP.c-work.md](planning/ROADMAP.c-work.md) carries the work
breakdown.

## Item ledger

| Item | Subject | Outcome record | Merge commit |
| --- | --- | --- | --- |
| C1 | Btree model fidelity | [safety.md](safety.md) | `d569b4c04fd5f4b415c84194cd79a860f8fc3d16` |
| C2 | Cerberus Cabs oracle bridge | [cerberus-oracle.md](planning/cerberus-oracle.md) | `d7c0b6e9c97dc0773117253f00bd9acf8f724b3c` |
| C3 | Lean C parser for the admitted subset | [lean-c-parser.md](planning/lean-c-parser.md) | `9f1930f7cca9a2865242f9c5b15f846cd992b8f5` |
| C4 | Cabs-to-source adapter | [c-frontend.md](planning/c-frontend.md) | `f12b7c4693212b22a0a47f95ce39f805c686b8f4` |
| C5 | Differential oracle for the admitted units | [tests/oracle/units/README.md](../tests/oracle/units/README.md) | `999ac2a9a44ff2337ab6bb9350635bd4ae065114` |
| C6 | Admitted-subset coverage expansion | [c-coverage.md](planning/c-coverage.md) | `e5d4e29287395f5f4be82385be6e395998c32a3c` |
| C7 | Programme record | this page | — |

## C1: btree model fidelity

The btree model is aligned with the pinned SQLite 3.55.0 reader. `getVarint` is
the reader's big-endian base-128 walk, the read set records the pointer-array,
cell and varint extents including the pager's lookahead, and `computeCell`
applies the pinned four-byte leaf cell-size clamp. `DecodeSafetyClaim` is
re-proved over the corrected model as `decodeSafetyClaim` in
`Sealean/Sqlite/Btree/SafetyProof.lean`, through the sixteen theorems listed in
[safety.md](safety.md).

The native evidence recorded in [safety.md](safety.md): the btree route totals
10 passed without either flag, 11 with exactly one and 12 with
both; its behaviour contract reports 2 passed, 0 failed; the source pin reports
22 passed, 0 failed. The pager-shaped allocation
(`malloc(512 + 8 + sizeof(MemPage))`, model slack 144) is clean. On the exact
512-byte allocation the probe records an AddressSanitizer `heap-buffer-overflow`
of `READ of size 1` at offset 512 in `cellSizePtrTableLeaf`; the model records
the attempted extent `(508, 5)` and refuses the varint rather than performing
the read.

The boundary is model-level. The reported read is an access-level observation
under two allocation shapes, and it is not a projection of the C bytes; no C bug appears
under the pager-shaped allocation and the mmap page path is outside the stated
buffer contract.

## C2: Cabs oracle bridge

`tools/cerberus_oracle/` builds a reproducible OCaml Cerberus C-to-Cabs-JSON
producer from the fork commit
`77229f8463f27c86b9ed1fa8d9cfbd8888b7d070`, applies five recorded transforms,
and writes six fixtures under `tests/oracle/cabs/` with a manifest. The build
takes a local pinned archive or checkout and a resolved nixpkgs; the toolchain
and per-file pins are recorded in [cerberus-oracle.md](planning/cerberus-oracle.md).

The recorded source check prints 13 passed, 0 failed. The recorded fixture
validator prints 6 passed, 0 failed, and 7 passed, 0 failed with `--negative`,
which mutates a copy and requires the digest row to fail first. The fixtures are
parses of the preprocessed units with GNU attributes erased, not parses of the
source text. The bridge is a development reference: no Lake target, package or
dependency reads it, and it is not part of `lake build`.

## C3: Lean C parser

`Sealean/C/Frontend/Cabs.lean` vendors the fork's generated Cabs types: 48
modules, 18,906 tracked lines, sha256
`f1ca49d4ecb88675b47520452c00a45d6f4cc44e6f910d2fd5be55a318e261cf`.
`Sealean/C/Frontend/Lexer.lean` and `Sealean/C/Frontend/Parser.lean` build the
Lean lexer and parser over those types.

The parser refusal manifest has 42 rows, each with an affirmative twin whose
parse must succeed; a blanket-refusing parser fails the twin and a
blanket-accepting parser fails the refusal. The recorded integrated
differential prints 938 passed, 0 failed. The parser consumes preprocessed text:
the `cpp` vector and the `#line`/position convention are explicit in the
parser's record, and no preprocessor is implemented or verified here.

## C4: Cabs-to-source adapter

`Sealean/C/Frontend/Translate.lean` defines `translateUnit` as a total function
on the decoded Cabs translation unit. Every input returns either a typed
`Sealean.C.Source.Program` or exactly one structured refusal; there is no
partial tree, prefix program or silent skip. The emitted program is checked by
the source layer's own `checkProgram`, and a checker failure is a refusal, not a
returned program.

The delivered adapter refusal manifest has 67 rows: the earlier C6 and
directive-boundary work left 65, and the explicit-layout subset extension added
the two `TSpec_struct` rows `struct-definition` and `anonymous-struct` whose
exact details are asserted by the `--structural` group. The frontend harness has
143 rows: 7 shipped-unit rows, 2 admit rows, 67 refusal rows, 28 subset rows
(19 admitted whole-`Program` rows and 9 refused rows), 12 structural rows, 23
directive rows, 3 mutation controls and 1 docs row. Its pins are
`units/json_parser.c.i` at 11,492 bytes, `units/signature.c.i` at 163 bytes,
`units/admitted.c.i` at 897 bytes with sha256
`89063c6aa4653e63d6aeb80d39b2d29eea0993e83e59592cd03233cd3be0ea98`, and the
oracle fixture `oracle/json_parser.cabs.json` at 1,155,455 bytes. The
admitted-unit pin is carried both by `tests/frontend/README.md` and by the
§8.7 table of `docs/planning/c-frontend.md`.

The explicit-layout subset extension adds null-pointer constants and
assignment/casts/comparisons, void fall-off normalization, value-position
post-increment in unconditionally evaluated contexts, direct return of a call,
string arguments to any call where source typing accepts them, and the existing
allocator extern route; excluded structural forms keep stable named diagnostics
and mechanical normalization rules. The mapping, lowerings, exact diagnostics
and normalization table are [planning/c-frontend.md](planning/c-frontend.md)
§4.3/§4.4/§5.4 and [planning/c-coverage.md](planning/c-coverage.md) §2/§4/§6.
The lowerings use existing `UExpr`/`UStmt` constructors except the source
typing's `CastableExpr` relation and `Exec.castVal`'s zero-to-null branch.

The adapter is tested, not proved: its trust boundary is that the translation
maps the exercised Cabs forms into source terms, and no theorem states
translation preservation. The new source-typing soundness lemma
`castableExpr_sound` is a theorem about the emitted term's typing, not about C
source correspondence.

## C5: differential oracle

`tools/oracle_differential.sh` drives one corpus through the pinned C projection
under the Cerberus driver, the same generated C under
AddressSanitizer/UndefinedBehaviorSanitizer, and the SeaLean concrete semantics.
The corpus has 30 rows: 9 checksum, 8 WAL frame decoder and 13 btree page
decoder rows.

The recorded ordinary run prints 34 passed, 0 failed, and the recorded
`--negative` run prints 33 passed, 0 failed; the negative run widens the btree
cell-size guard and requires the detector to report the resulting divergence.
Divergences are classified in a closed vocabulary (`C bug`, `model/reader gap`,
`oracle bug`), and the corpus has one registered divergence: the exact-512
`btree_decoder lookahead-exact` row is a `model/reader gap` whose native
control is the AddressSanitizer read described under C1, with attempted extent
`508:5`. The harness is a development check, not a gate and not part of
`lake build`.

## C6: coverage expansion

The coverage harness `tests/coverage-c/check.sh` has 74 rows: 20 `--source`
rows, 33 `--admit` rows (18 admitted units and 15 refusals), 9 `--cabs` rows
(six decoded fixtures and three structural shapes), 11 `--controls` rows and 1
`--docs` row. The Cabs differential decodes the six checked-in oracle fixtures
through the vendored `CabsImport` path; the admitted rows translate focused
units and compare the whole emitted `Program`.

The constructs exercised are the layout forms `sizeof`/`alignof`/`offsetof`,
character literals, block scope, local arrays with braced initializers, `for`
(with the decrement update), static assertions, post-increment/post-decrement
in the admitted positions, null-pointer constants/assignment/casts/comparisons
and their runtime conversion, value-position post-increment execution,
void-falloff normalization, direct return of a call, string arguments to a
program call, a registered member address/store and the allocator extern route.
The kernel's part is carried by the named soundness theorems
`checkProgram_sound`, `checkStmt_sound`, `checkExpr_sound`, `constEval_sound`,
`offsetofCheck_sound`, `assignable_sound`, `libAssignable_sound`,
`castableExpr_sound` and `SStep_iff_sStepFun`. The adapter remains tested, not
proved.

## Trust boundaries

- The shared OCaml parser and the Cerberus oracle are a development reference,
  never a kernel component. No Lake target or theorem depends on them.
- The Cabs AST is the fork's real generated type set, vendored and pinned, not a
  hand-transcribed parallel AST.
- The Lean parser is the delivery and consumes preprocessed text; the preprocessor
  and the `cpp` vector are outside it.
- The adapter translation into `Sealean.C.Source` is tested, not proved.
- The source semantics is trusted and tested; no correspondence between a C
  source text and the model is proved.
- No claim is made about a compiler, a binary, an ABI, an exploit or attacker
  reachability.

## Coverage boundary and residuals

The rows exercise the shipped units, the focused parser snippets and the listed
constructs; they do not prove C-source fidelity, and the 42 parser refusal rows
and 67 adapter refusal rows bound what is outside the admitted subset. The
following residuals are stated as part of the record.

- **Pointer `+=` is an open coverage gap.** `p += k` on a pointer variable with
  a literal index is admitted by the source typing at
  `Sealean/C/Source/Typing.lean:2982-3016` (the `.add` pointer arm; `.sub`
  mirrors it there and in `inferStmtWithExtern` at `3167-3201`), translated by
  the adapter at `Sealean/C/Frontend/Translate.lean:1105-1112`, and stated at
  `docs/c-semantics.md:496-501`. Only `-=` is pinned, by `admit-pointer-sub` in
  `tests/coverage-c/CoverageRun.lean:1095`; the `+=` form has no row.
- **C3 parenthetical.** The C3 outcome in
  [planning/ROADMAP.c-work.md](planning/ROADMAP.c-work.md) says "initializers
  and literals". The Lean parser admits initializers, while the adapter refuses
  a `for` declaration initializer (`refuse-for-decl`). C3's operative outcome is
  met; the wording is broader than the adapter.

## Reproduction commands

Every command below is optional and conditional on the inputs it names. None
fetches anything, and none is part of `lake build`. Results are observations
from the caller's environment, not gates this page re-ran.

The parser differential's `--vendor` group needs neither Lean nor a runtime;
`--refusals` needs Lean only. `--verify` also needs the pinned cpp `gcc` and a
C2 runtime tree (the staged layout links `repo/` and
`prefix/lib/cerberus-lib/runtime`); `RUNTIME_DIR` is that build's runtime
directory.

```bash
bash tools/parser_differential.sh --vendor
bash tools/parser_differential.sh --refusals
bash tools/parser_differential.sh --verify --runtime RUNTIME_DIR [--cc gcc]
```

The frontend and coverage harnesses need Lean only. With no argument each runs
every group; the frontend groups are `--admit`, `--unit`, `--refusals`,
`--controls`, `--subset`, `--structural`, `--docs` and `--directives`, and the
coverage groups are `--source`, `--admit`, `--cabs`, `--controls` and `--docs`.

```bash
bash tests/frontend/check.sh
bash tests/coverage-c/check.sh
```

The Cabs bridge build takes a local pinned archive (`--tarball ARCHIVE`) or
checkout (`--source SOURCE_DIR`), a work directory and a resolved nixpkgs
checkout (`NIXPKGS_DIR`); `--check-only` verifies the pins without building.
`run.sh` takes the built driver and its runtime, and `check.sh` validates the
fixtures offline.

```bash
bash tools/cerberus_oracle/build.sh --tarball ARCHIVE --work WORK_DIR --nixpkgs NIXPKGS_DIR
bash tools/cerberus_oracle/build.sh --source SOURCE_DIR --work WORK_DIR --nixpkgs NIXPKGS_DIR
bash tools/cerberus_oracle/build.sh --tarball ARCHIVE --check-only --nixpkgs NIXPKGS_DIR
bash tools/cerberus_oracle/run.sh --binary DRIVER_EXE --runtime RUNTIME_DIR --repo . [--verify]
bash tools/cerberus_oracle/check.sh --dir tests/oracle/cabs [--negative]
```

The oracle differential needs the built driver, its runtime, a C compiler, the
pinned Lean toolchain and a package already elaborated with `lake build`.

```bash
bash tools/oracle_differential.sh --oracle DRIVER_EXE --runtime RUNTIME_DIR \
  [--cc CC] [--lake LAKE] [--negative]
```

The btree native route needs the pinned SQLite source tree for its `--source`
half and a C compiler; its behaviour contract drives the no-source negative run.

```bash
bash tools/btree_native.sh --source SOURCE_DIR [--cc CC] [--negative]
bash tests/btree/native_witness_contract.sh [--cc CC]
```
