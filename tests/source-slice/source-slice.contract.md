# Source-pinned slice behavior contract

Normative description of the rows `tests/source-slice/check.sh` prints for the
pinned-slice reader command/API in `Sealean/C/Source/PinnedSlice.lean` and the
source-pin shell helpers in `tools/source_pin_common.sh`: what each row asserts
and how it is named. It describes the public surfaces' observable outcomes. The
directory is test-only and is not part of `lake build`.

`tests/source-slice/SliceRun.lean` prints `PASS <row>` on stdout or `FAIL
<row>: <detail>` on stderr for each of its eighteen behavior rows
(`ps1-slice-a`, `ps1-slice-b`, `ps1-distinct-programs`, `ps1-api-slice-a`,
`ps1-api-slice-b`, `ps2-missing-function`, `ps3-missing-type`,
`ps4-missing-macro`, `ps5-missing-layout`, `ps6-valid-mutation`,
`ps6-mutation-not-applied`, `ps6-mutation-ambiguous`,
`ps6-mutation-no-change`, `ps7-field-store-programs`,
`ps7-source-map-probe`, `ps7-fixtures-readonly`,
`ps9-macro-noninvocation`, `ps10-prelude-input`), and ends with
`N passed, M failed`.
`tests/source-slice/DeclarationCheck.lean` inspects the generated declarations
in the Lean environment and prints `PASS declaration-contract`, or fails
elaboration with `FAIL declaration-contract: <detail>`.
`tests/source-slice/source_pin_common_check.sh` prints `PASS <row>` or `FAIL
<row>: <detail>` for its thirteen shell rows (`s8-check-map-tracked`,
`s8-check-map-corrupt`, `s8-mutate-valid`, `s8-mutate-missing`,
`s8-mutate-ambiguous`, `s8-mutate-multiline`, `s8-sha256-valid`,
`s8-sha256-failure`, `s8-mutate-read-failure`, `s8-root-success`,
`s8-root-usage`, `s8-root-not-found`, `s8-src-unchanged`), and exits nonzero
when any row failed. `check.sh` also prints `PASS` or `FAIL` lines for the
`SliceFixtures` elaboration, the declaration contract, the seven command
refusal fixtures (including `RefusalMutationAmbiguous`), the shell helper
rows, the sorry scan, the axiom census, the default source pin (`PASS
shipped-pin`), and the targeted shipped-program axiom census (`PASS
shipped-axioms`). The script exits `0` when every check passed, `1` on a row
or check failure, and `2` on a usage or setup error.

The no-argument mode does not read `docs/pinned-slice.md`. Documentation is
checked only by the separate `--docs` mode.

All Lean inputs are explicit: `prelude` is verbatim admitted C text, each
`SliceType {name, underlying}` renders `typedef <underlying> <name>;`, each
`SliceMacro {name, params, body}` is a single-line macro expanded by the
reader, and `layout` is a supplied `LayoutRegistry`. The reader assembles a
`#line 1 "<prelude>"` marker and prelude, a `#line 1 "<types>"` marker and
generated typedef lines, a `#line 1 "<file>"` marker, and the macro-expanded
projection, preserving the projection's own `#line`/`#pragma` markers. Every
request carries a required single-line `SliceMutation {original, replacement}`
applied exactly once to the raw projection; both the original and mutated
projections are assembled, expanded, parsed, translated, checked under the
supplied layout, and required to have the requested entry with the same
signature and unequal emitted `Program` values.

`tests/source-slice/SliceFixtures.lean` defines `sliceLayout` as
`LayoutRegistry.extend shippedRegistry (fun _ => none)`, reads the unchanged
field-store slice with `include_str "../frontend/field-store/slice.c.i"`, and
imports `tests/frontend/field-store/FieldStoreFixture.lean` for
`syncSemRegistry`, `fieldStoreProg`, and `mutatedFieldStoreProg`. It elaborates
three `pinnedSliceProgram` declarations, one namespace, with all eight explicit
inputs in the order `entry`, `sig`, `prelude`, `types`, `macros`, `layout`,
`mutation`, `src`.

### PS1 — Two named slices import under distinct names with kernel verdicts

**Actor.** A Lean module author elaborating `tests/source-slice/SliceFixtures.lean`
and `tests/source-slice/DeclarationCheck.lean`, and a caller of
`readPinnedSlice` in `tests/source-slice/SliceRun.lean`.

**External boundary.** Lean module elaboration of the `pinnedSliceProgram`
command in one environment, plus the public `readPinnedSlice` API return value.

**Inputs.**

| path | role |
| --- | --- |
| `tests/source-slice/fixtures/slice_a.c.i` | `# 1 "source-slice/slice_a.c"` followed by `uint64_t entry(uint64_t n) { return n + 1; }` |
| `tests/source-slice/fixtures/slice_b.c.i` | `# 1 "source-slice/slice_b.c"` followed by `uint64_t entry(uint64_t n) { return TWICE(n) + 1; }` |
| `tests/source-slice/SliceFixtures.lean` | `pinnedSliceProgram SliceA`, `SliceB`, and `FieldStoreSlice` with explicit inputs |
| `tests/source-slice/DeclarationCheck.lean` | environment inspection of all seven generated declarations per name |
| `tests/source-slice/SliceRun.lean` | rows `ps1-slice-a`, `ps1-slice-b`, `ps1-distinct-programs`, `ps1-api-slice-a`, `ps1-api-slice-b` |
| `tests/source-slice/AxiomCheck.lean` | `#print axioms` reports for all fifteen generated theorems |
| `tests/source-slice/ShippedProgramCheck.lean` | targeted `#print axioms` census for the eight shipped program theorems |
| `tests/source-slice/check.sh` | stages `FieldStoreFixture` and `SliceFixtures`, runs the declaration check, rows, refusal fixtures, shell rows, sorry scan, axiom census, the default source pin (`PASS shipped-pin`), and the targeted shipped-program axiom census (`PASS shipped-axioms`) |
| `Sealean/C/Source/PinnedSlice.lean` | the subject under test |

`SliceA` uses `types := [SliceType.mk "uint64_t" "unsigned long"]`,
`macros := []`, `layout := sliceLayout`, and mutation `return n + 1;` ->
`return n + 2;`. `SliceB` uses the same type and layout, macro
`SliceMacro.mk "TWICE" ["x"] "((x) + (x))"`, and mutation
`return TWICE(n) + 1;` -> `return TWICE(n) + 2;`.

**Observable outcome.** Both commands elaborate in one environment. For each
of `SliceA`, `SliceB` and `FieldStoreSlice`, `DeclarationCheck.lean` requires:
`<Name>` and `<Name>_mutant` are `.defnInfo` definitions whose type is
definitionally equal to `Program`, with `hints = .abbrev` and `safety =
.safe`; `<Name>_check` and `<Name>_mutant_check` are `.thmInfo` theorems with
empty `levelParams` whose type is definitionally equal to `@Eq Bool
(checkProgramWith <layout> <term>) true`; `<Name>_typed` and
`<Name>_mutant_typed` are theorems of type `ProgramTypingWith <layout>
<term>`; and `<Name>_mutation` is a theorem with empty `levelParams` of type
`Ne <Name> <Name>_mutant`. `DeclarationCheck.lean` prints `PASS
declaration-contract`.

Row `ps1-slice-a` requires `SliceA` to equal the program with one function
`entry` returning `(.arith .add (.var "n" .u64) (.num 1 .int) .u64)`,
`SliceA_mutant` to equal the same program with literal `2`, both to have
function name list `["entry"]`, both to satisfy `checkProgramWith sliceLayout`,
and `SliceA ≠ SliceA_mutant`. Row `ps1-slice-b` requires `SliceB` to equal the
program returning the expanded `TWICE` addition
`(.arith .add (.arith .add (.var "n" .u64) (.var "n" .u64) .u64) (.num 1
.int) .u64)`, `SliceB_mutant` to equal the same with literal `2`, the function
name list `["entry"]`, both to satisfy `checkProgramWith sliceLayout`, and
`SliceB ≠ SliceB_mutant`. Row `ps1-distinct-programs` requires `SliceA ≠
SliceB` and both to pass `checkProgramWith sliceLayout`. Rows
`ps1-api-slice-a` and `ps1-api-slice-b` call `readPinnedSlice` with the same
explicit inputs and mutations and require `.ok r` with `r.program` equal to
the corresponding generated `<Name>`, `r.mutant` equal to `<Name>_mutant`,
`r.program ≠ r.mutant`, and both programs checking under `sliceLayout`.

`AxiomCheck.lean` prints one `#print axioms` report for each of
`SliceA_check`, `SliceA_typed`, `SliceA_mutant_check`, `SliceA_mutant_typed`,
`SliceA_mutation`, `SliceB_check`, `SliceB_typed`, `SliceB_mutant_check`,
`SliceB_mutant_typed`, `SliceB_mutation`, `FieldStoreSlice_check`,
`FieldStoreSlice_typed`, `FieldStoreSlice_mutant_check`,
`FieldStoreSlice_mutant_typed`, and `FieldStoreSlice_mutation`; every report
uses only `{propext, Classical.choice, Quot.sound}` and no `sorryAx`.

**Focused command** (from the repository root):

```sh
nix develop "path:$PWD" -c bash tests/source-slice/check.sh
```

**Mock shape.** None. Fixtures are local source strings/files read through
`include_str`; no header, network, clock, model, or external service is
involved.

### PS2 — Missing function entry refuses by name

**Actor.** A caller of `readPinnedSlice` in `tests/source-slice/SliceRun.lean`
and a Lean module author elaborating `tests/source-slice/RefusalMissingFunction.lean`.

**External boundary.** The `readPinnedSlice` return value and the
`pinnedSliceProgram` elaboration refusal.

**Inputs.**

| path | role |
| --- | --- |
| `tests/source-slice/fixtures/missing_function.c.i` | `# 1 "source-slice/missing_function.c"` followed by `uint64_t other(uint64_t n) { return n; }` |
| `tests/source-slice/RefusalMissingFunction.lean` | `pinnedSliceProgram RefuseMissingFunction` requesting entry `"entry"` |
| `tests/source-slice/SliceRun.lean` | row `ps2-missing-function` |
| `tests/source-slice/check.sh` | harness |

The request/command uses `entry := "entry"`, `sig := ([.u64], .u64)`,
`prelude := ""`, `types := [SliceType.mk "uint64_t" "unsigned long"]`,
`macros := []`, explicit layout `LayoutRegistry.extend shippedRegistry (fun _
=> none)`, and query mutation `return n;` -> `return n + 1;`.

**Observable outcome.** `readPinnedSlice` returns `.error e` with `e.kind =
.missingFunction`, `e.name = "entry"`, and `e.detail = "missing function
'entry'"`. `RefusalMissingFunction.lean` exits nonzero with output containing
`pinnedSliceProgram RefuseMissingFunction: missing function 'entry'`, and
`check.sh` prints `PASS refusal-missing-function`.

**Focused command:**

```sh
nix develop "path:$PWD" -c bash tests/source-slice/check.sh
```

**Mock shape.** None; local admitted C fixture.

### PS3 — Missing type refuses by name

**Actor.** A caller of `readPinnedSlice` and a Lean module author elaborating
`tests/source-slice/RefusalMissingType.lean`.

**External boundary.** The `readPinnedSlice` return value and the
`pinnedSliceProgram` elaboration refusal.

**Inputs.**

| path | role |
| --- | --- |
| `tests/source-slice/fixtures/missing_type.c.i` | `# 1 "source-slice/missing_type.c"` followed by `__cerbty_uint32_t entry(__cerbty_uint32_t n) { return n; }` |
| `tests/source-slice/RefusalMissingType.lean` | negative command fixture with `types := []` and `prelude := ""` |
| `tests/source-slice/SliceRun.lean` | row `ps3-missing-type` |
| `tests/source-slice/check.sh` | harness |

**Observable outcome.** With `types := []`, `prelude := ""`, explicit layout
`sliceLayout` and mutation `return n;` -> `return n + 1;`,
`readPinnedSlice` returns `.error e` with `e.kind = .missingType`, `e.name =
"__cerbty_uint32_t"`, and `e.detail = "missing type '__cerbty_uint32_t'"`.
`RefusalMissingType.lean` exits nonzero with output containing
`pinnedSliceProgram RefuseMissingType: missing type '__cerbty_uint32_t'`, and
`check.sh` prints `PASS refusal-missing-type`.

**Focused command:**

```sh
nix develop "path:$PWD" -c bash tests/source-slice/check.sh
```

**Mock shape.** None; local admitted C fixture.

### PS4 — Missing macro refuses by name

**Actor.** A caller of `readPinnedSlice` and a Lean module author elaborating
`tests/source-slice/RefusalMissingMacro.lean`.

**External boundary.** The `readPinnedSlice` return value and the
`pinnedSliceProgram` elaboration refusal.

**Inputs.**

| path | role |
| --- | --- |
| `tests/source-slice/fixtures/missing_macro.c.i` | `# 1 "source-slice/missing_macro.c"` followed by `uint64_t entry(uint64_t n) { return SCALE(n); }` |
| `tests/source-slice/RefusalMissingMacro.lean` | negative command fixture with `macros := []` |
| `tests/source-slice/SliceRun.lean` | row `ps4-missing-macro` |
| `tests/source-slice/check.sh` | harness |

The request/command uses `entry := "entry"`, `sig := ([.u64], .u64)`,
`prelude := ""`, `types := [SliceType.mk "uint64_t" "unsigned long"]`,
`macros := []`, explicit layout `sliceLayout`, and mutation `return SCALE(n);`
-> `return SCALE(n) + 1;`.

**Observable outcome.** `readPinnedSlice` returns `.error e` with `e.kind =
.missingMacro`, `e.name = "SCALE"`, and `e.detail = "missing macro 'SCALE'"`.
`RefusalMissingMacro.lean` exits nonzero with output containing
`pinnedSliceProgram RefuseMissingMacro: missing macro 'SCALE'`, and `check.sh`
prints `PASS refusal-missing-macro`.

**Focused command:**

```sh
nix develop "path:$PWD" -c bash tests/source-slice/check.sh
```

**Mock shape.** None; local admitted C fixture.

### PS5 — Missing layout refuses by name

**Actor.** A caller of `readPinnedSlice` and a Lean module author elaborating
`tests/source-slice/RefusalMissingLayout.lean`.

**External boundary.** The `readPinnedSlice` return value and the
`pinnedSliceProgram` elaboration refusal.

**Inputs.**

| path | role |
| --- | --- |
| `tests/source-slice/fixtures/missing_layout.c.i` | `# 1 "source-slice/missing_layout.c"` followed by `uint32_t readLen(struct sync_sem_t *sem, uint32_t n) { return n; }` |
| `tests/source-slice/RefusalMissingLayout.lean` | negative command fixture under a layout registry without `sync_sem_t` |
| `tests/source-slice/SliceRun.lean` | row `ps5-missing-layout` |
| `tests/source-slice/check.sh` | harness |

The request/command uses `entry := "readLen"`, `sig := ([.ptr (.struct
"sync_sem_t" 40 8), .u32], .u32)`, `prelude := ""`, `types := [SliceType.mk
"uint32_t" "unsigned int"]`, `macros := []`, explicit layout `sliceLayout`
(extended over `shippedRegistry` with no `sync_sem_t`), and mutation `*sem` ->
`*s`.

**Observable outcome.** Translation resolves `struct sync_sem_t` against the
supplied registry, which has no entry, so `readPinnedSlice` returns `.error e`
with `e.kind = .missingLayout`, `e.name = "sync_sem_t"`, and `e.detail =
"missing layout for struct 'sync_sem_t'"`.
`RefusalMissingLayout.lean` exits nonzero with output containing
`pinnedSliceProgram RefuseMissingLayout: missing layout for struct
'sync_sem_t'`, and `check.sh` prints `PASS refusal-missing-layout`.

**Focused command:**

```sh
nix develop "path:$PWD" -c bash tests/source-slice/check.sh
```

**Mock shape.** None; local admitted C fixture plus the `sliceLayout` and
`syncSemRegistry` values.

### PS6 — One-line mutation control changes the term and refuses bad mutations

**Actor.** A caller of `readPinnedSlice` in `tests/source-slice/SliceRun.lean`
and module authors elaborating `tests/source-slice/RefusalMutationNotApplied.lean`,
`tests/source-slice/RefusalMutationAmbiguous.lean`, and
`tests/source-slice/RefusalMutationNoChange.lean`.

**External boundary.** The `readPinnedSlice` return/refusal and the
`pinnedSliceProgram` elaboration refusal.

**Inputs.**

| path | role |
| --- | --- |
| `tests/source-slice/fixtures/slice_a.c.i` | admitted slice for the valid, non-applying and whitespace mutations |
| `tests/source-slice/RefusalMutationNotApplied.lean` | negative command fixture with mutation `missing line` -> `missing line` |
| `tests/source-slice/RefusalMutationAmbiguous.lean` | negative command fixture with mutation `uint64_t` -> `unsigned long` (ambiguous because `uint64_t` occurs twice) |
| `tests/source-slice/RefusalMutationNoChange.lean` | negative command fixture with mutation `return n + 1;` -> `return  n + 1;` |
| `tests/source-slice/SliceRun.lean` | rows `ps6-valid-mutation`, `ps6-mutation-not-applied`, `ps6-mutation-ambiguous`, `ps6-mutation-no-change` |
| `tests/source-slice/SliceFixtures.lean` | generated `_mutation` theorems for valid commands |
| `tests/source-slice/check.sh` | harness |

**Observable outcome.** Row `ps6-valid-mutation` reads `slice_a.c.i` with the
explicit type/macro/layout inputs and mutation `return n + 1;` -> `return n +
2;` and requires `.ok r` with `r.program` equal to the slice-A original
program, `r.mutant` equal to its mutant program, `r.program ≠ r.mutant`, and
both programs checking under `sliceLayout`. Row `ps6-mutation-not-applied`
reads the same slice with mutation `missing line` -> `missing line` and
requires `.error e` with `e.kind = .mutationNotApplied` and `e.detail =
"mutation did not apply: 'missing line' not found"`. Row
`ps6-mutation-ambiguous` reads the same slice with mutation `uint64_t` ->
`unsigned long` (the original occurs twice in `slice_a.c.i`) and requires
`.error e` with `e.kind = .mutationAmbiguous` and `e.detail = "mutation is
ambiguous: 'uint64_t' occurs more than once"`. Row `ps6-mutation-no-change`
reads the same slice with mutation `return n + 1;` -> `return  n + 1;` and
requires `.error e` with `e.kind = .mutationNoChange` and `e.detail =
"mutation did not change the emitted program"`.

`RefusalMutationNotApplied.lean` exits nonzero with output containing
`pinnedSliceProgram RefuseMutationNotApplied: mutation did not apply: 'missing
line' not found`, and `check.sh` prints `PASS refusal-mutation-not-applied`.
`RefusalMutationAmbiguous.lean` exits nonzero with output containing
`pinnedSliceProgram RefuseMutationAmbiguous: mutation is ambiguous: 'uint64_t'
occurs more than once`, and `check.sh` prints `PASS refusal-mutation-ambiguous`.
`RefusalMutationNoChange.lean` exits nonzero with output containing
`pinnedSliceProgram RefuseMutationNoChange: mutation did not change the
emitted program`, and `check.sh` prints `PASS refusal-mutation-no-change`. The
generated `<Name>_mutation` theorem for each valid command is kernel-checked
and reported by `AxiomCheck.lean`.

**Focused command:**

```sh
nix develop "path:$PWD" -c bash tests/source-slice/check.sh
```

**Mock shape.** None; local admitted C fixture.

### PS7 — Existing pinned field-store slice keeps source-map and mutation guarantees

**Actor.** A Lean module author/caller expressing the existing pinned slice
through `pinnedSliceProgram FieldStoreSlice` in
`tests/source-slice/SliceFixtures.lean` and `readPinnedSlice` in
`tests/source-slice/SliceRun.lean`.

**External boundary.** The `pinnedSliceProgram` command elaboration, the
`readPinnedSlice` API return, and the refused-mutation error position.

**Inputs.**

| path | role |
| --- | --- |
| `tests/source-slice/SliceFixtures.lean` | `FieldStoreSlice` declaration reading `../frontend/field-store/slice.c.i` with `layout := syncSemRegistry` and mutation `sem->len = n;` -> `sem->len = 0;` |
| `tests/source-slice/SliceRun.lean` | rows `ps7-field-store-programs`, `ps7-source-map-probe`, `ps7-fixtures-readonly` |
| `tests/source-slice/DeclarationCheck.lean` | environment inspection for `FieldStoreSlice` and its generated declarations |
| `tests/frontend/field-store/slice.c.i` | unchanged pinned slice input with `# 1 "field-store/slice.c"` |
| `tests/frontend/field-store/FieldStoreFixture.lean` | staged read-only input defining `syncSemRegistry`, `fieldStoreProg`, and `mutatedFieldStoreProg` |
| `tests/source-slice/check.sh` | harness |

All explicit inputs are given: `entry := "syncSet"`, `sig := ([.ptr (.struct
"sync_sem_t" 40 8), .u32], .void)`, `prelude := ""`, `types := []`, `macros :=
[]`, `layout := syncSemRegistry`, mutation `sem->len = n;` -> `sem->len = 0;`.

**Observable outcome.** `FieldStoreSlice` equals `fieldStoreProg` and
`FieldStoreSlice_mutant` equals `mutatedFieldStoreProg`, both pass
`checkProgramWith syncSemRegistry`, and `FieldStoreSlice ≠
FieldStoreSlice_mutant`. Row `ps7-field-store-programs` requires these
declarations and also calls `readPinnedSlice` on the same slice bytes with the
same inputs and mutation, requiring `.ok r` with `r.program = fieldStoreProg`,
`r.mutant = mutatedFieldStoreProg`, `r.program ≠ r.mutant`, and both checking
under `syncSemRegistry`. Row `ps7-source-map-probe` calls `readPinnedSlice` on
the same slice bytes with the probe mutation `sem->len = n;` -> `sem->missing =
n;` and requires `.error e` with `e.kind = .translateError`, `e.file =
"field-store/slice.c"`, `e.line = 4`, and `e.detail` naming the missing field,
`sync_sem_t`, and the layout registry (`missing`, `sync_sem_t`, `layout
registry`), establishing that the slice's own `# 1 "field-store/slice.c"` line
marker is preserved. Row `ps7-fixtures-readonly` requires the eight
`tests/source-slice/fixtures/*.c.i` files and
`tests/frontend/field-store/slice.c.i` to be byte-identical before and after
the run. `DeclarationCheck.lean` and `AxiomCheck.lean` include
`FieldStoreSlice` and its generated declarations and theorems.

**Focused command:**

```sh
nix develop "path:$PWD" -c bash tests/source-slice/check.sh
nix develop "path:$PWD" -c bash tests/frontend/field-store/check.sh
```

**Mock shape.** None; the unchanged local field-store slice and the
fixture-defined `syncSemRegistry`.

### PS8 — Shared source-pin shell helper validates maps and mutation copies

**Actor.** The shell harness `tests/source-slice/source_pin_common_check.sh`
invoking `source_pin_root`, `source_pin_check_map`, `source_pin_mutate_once`,
and `source_pin_sha256` from `tools/source_pin_common.sh` after sourcing the
library.

**External boundary.** Shell function invocation after sourcing the library.

**Inputs.**

| path | role |
| --- | --- |
| `tools/source_pin_common.sh` | the subject under test |
| `tests/source-slice/source_pin_common_check.sh` | shell rows `s8-check-map-tracked`, `s8-check-map-corrupt`, `s8-mutate-valid`, `s8-mutate-missing`, `s8-mutate-ambiguous`, `s8-mutate-multiline`, `s8-sha256-valid`, `s8-sha256-failure`, `s8-mutate-read-failure`, `s8-root-success`, `s8-root-usage`, `s8-root-not-found`, `s8-src-unchanged` |
| `tests/source-slice/check.sh` | harness |
| `c/sqlite/wal_pin.c` | tracked read-only projection |
| `c/sqlite/source-map.tsv` | tracked read-only five-column source map |
| `tests/frontend/field-store/slice.c.i` | read-only source copied to a temporary directory for mutation rows |

**Observable outcome.** The script exits `2` on a usage or setup error,
including a missing or un-sourceable `tools/source_pin_common.sh` or a missing
required function, and otherwise prints its rows and exits `0` only when every
row passed. Row `s8-check-map-tracked` requires `source_pin_check_map
c/sqlite/wal_pin.c c/sqlite/source-map.tsv` to exit `0`. Row
`s8-check-map-corrupt` copies `c/sqlite/source-map.tsv` to a temporary file,
changes the `out_line` 3 row's `source_line` from `3` to `99`, and requires
`source_pin_check_map` on that copy to exit nonzero with a diagnostic naming
the offending row/out_line (`row`/`out_line` and `3`). Row `s8-mutate-valid`
runs `source_pin_mutate_once` on a temporary copy of
`tests/frontend/field-store/slice.c.i` with `sem->len = n;` -> `sem->len = 0;`
and requires exit `0`, OUT written equal to the exact one-line substitution
and different from SRC, and SRC digest unchanged. Row `s8-mutate-missing`
requires `source_pin_mutate_once` with original `missing line` to exit nonzero,
write no OUT, and name `missing line` in its diagnostic. Row
`s8-mutate-ambiguous` requires original `sem->len` (which occurs more than
once) to exit nonzero, write no OUT, and name `sem->len` in its diagnostic.
Row `s8-mutate-multiline` requires an original fragment containing a newline
to exit nonzero, write no OUT, and name the multiline refusal in its
diagnostic (`multiline`, `multi-line`, `newline`, or `single line`). Row
`s8-sha256-valid` requires `source_pin_sha256` on
`tests/frontend/field-store/slice.c.i` to exit `0` and print the digest equal
to the fixture's sha256 digest. Row `s8-sha256-failure` puts an executable
fake `sha256sum` first on `PATH` that prints `deadbeef` and exits `1`, and
requires `source_pin_sha256` on the fixture to exit nonzero and emit no digest
on stdout. Row `s8-mutate-read-failure` puts an executable fake `cat` first on
`PATH` that writes the partial line `sem->len = n;` and exits `1`, and
requires `source_pin_mutate_once` on the temporary slice copy with
`sem->len = n;` -> `sem->len = 0;` to exit nonzero, write no OUT, and name a
read or cat failure in its diagnostic (`read` or `cat`, case-insensitive).
Row `s8-root-success` requires `source_pin_root` on a script path inside the
repository (`tests/source-slice/check.sh`) to exit `0` and print the repository
root equal to `$(cd "$root" && pwd -P)`. Row `s8-root-usage` requires
`source_pin_root` with no argument to exit nonzero with a diagnostic containing
`usage`. Row `s8-root-not-found` creates a temporary directory outside the
repository and requires `source_pin_root` on a path below it to exit nonzero
with a diagnostic containing `root` (the `cannot locate repository root`
diagnostic). Row `s8-src-unchanged` requires the temporary copy and the three
tracked fixture files to have unchanged digests after every row.

**Focused command:**

```sh
nix develop "path:$PWD" -c bash tests/source-slice/source_pin_common_check.sh
```

**Mock shape.** None; tracked fixtures read-only and `mktemp -d` temporary
copies outside the repository.

### PS9 — Function-like macro name not followed by '(' stays an identifier

**Actor.** A caller of `readPinnedSlice` in `tests/source-slice/SliceRun.lean`.

**External boundary.** The `readPinnedSlice` return value.

**Inputs.**

| path | role |
| --- | --- |
| `tests/source-slice/fixtures/macro_noninvoke.c.i` | `# 1 "source-slice/macro_noninvoke.c"` followed by `typedef unsigned long F;` and `F entry(F x) { return x; }` |
| `tests/source-slice/SliceRun.lean` | row `ps9-macro-noninvocation` |
| `tests/source-slice/check.sh` | harness |

The request uses `entry := "entry"`, `sig := ([.u64], .u64)`, `prelude :=
""`, `types := []`, `macros := [SliceMacro.mk "F" ["a"] "((a) + (a))"]`,
explicit layout `sliceLayout`, mutation `return x;` -> `return x + 1;`, and
`file := "source-slice/macro_noninvoke.c"`.

**Observable outcome.** `readPinnedSlice` returns `.ok r` with `r.program`
equal to the program whose single function `entry` takes parameter `("x",
.u64)`, returns `.u64`, and has body `.ret (some (.var "x" .u64))`, and
`r.mutant` equal to the same function with body `.ret (some (.arith .add
(.var "x" .u64) (.num 1 .int) .u64))`. It requires `r.program ≠ r.mutant` and
both programs to satisfy `checkProgramWith sliceLayout`. The projection keeps
`F` in `typedef unsigned long F;` and in `F entry(F x)` as an identifier
because its name is not followed by `(`, preserving the whitespace gap between
`F` and `entry` and between `F` and `x`; a dropped gap would merge `F` with
`entry` or `x` and fail the row.

**Focused command:**

```sh
nix develop "path:$PWD" -c bash tests/source-slice/check.sh
```

**Mock shape.** None; local admitted C fixture.

### PS10 — Non-empty prelude participates in translation

**Actor.** A caller of `readPinnedSlice` in `tests/source-slice/SliceRun.lean`.

**External boundary.** The `readPinnedSlice` return value.

**Inputs.**

| path | role |
| --- | --- |
| `tests/source-slice/fixtures/prelude_slice.c.i` | `# 1 "source-slice/prelude_slice.c"` followed by `u64p entry(u64p n) { return n + 1; }` |
| `tests/source-slice/SliceRun.lean` | row `ps10-prelude-input` |
| `tests/source-slice/check.sh` | harness |

The fixture has no typedef for `u64p`; only the non-empty prelude supplies
`typedef unsigned long u64p;`. The request uses `entry := "entry"`, `sig :=
([.u64], .u64)`, `prelude := "typedef unsigned long u64p;\n"`, `types := []`,
`macros := []`, explicit layout `sliceLayout`, mutation `return n + 1;` ->
`return n + 2;`, and `file := "source-slice/prelude_slice.c"`.

**Observable outcome.** `readPinnedSlice` returns `.ok r` with `r.program`
equal to the program whose single function `entry` takes parameter `("n",
.u64)`, returns `.u64`, and has body `.ret (some (.arith .add (.var "n" .u64)
(.num 1 .int) .u64))`, and `r.mutant` equal to the same function with literal
`2` in place of `1`. It requires `r.program ≠ r.mutant` and both programs to
satisfy `checkProgramWith sliceLayout`. Because the prelude supplies the only
typedef for `u64p`, a reader that ignores the prelude fails to translate the
fixture.

**Focused command:**

```sh
nix develop "path:$PWD" -c bash tests/source-slice/check.sh
```

**Mock shape.** None; local admitted C fixture.

## Shipped `sourceProgram` preservation

The default no-argument mode of `tests/source-slice/check.sh` runs the default
digest and line pin `bash tools/check_parser_source.sh` (no Lean build) with
`LAKE` exported and requires it to pass, printing `PASS shipped-pin`; this pins
the shipped `sourceProgram` source bytes by digest and canonical lines. It then
elaborates `tests/source-slice/ShippedProgramCheck.lean` and requires exactly
one `#print axioms` report for each of the eight shipped theorem names
(`shippedProgram_wellFormed`, `shippedProgram_entry`,
`shippedProgram_functions`, `shippedProgram_calls`, `shippedProgram_census`,
`shippedProgram_typed_check`, `shippedProgram_typed`, and
`illTyped_not_check`), every reported axiom within
`{propext, Classical.choice, Quot.sound}` and no `sorryAx`, printing `PASS
shipped-axioms`. The full release gate `lake build && bash
tests/checks/axioms.sh && bash tools/check_parser_source.sh --gate` is run
separately, not by this harness.

## Documentation row (`--docs`)

The separate `--docs` mode checks that `docs/pinned-slice.md` states the
recorded tokens:

`pinnedSliceProgram`, `readPinnedSlice`, `PinnedSliceRequest`, `SliceInputs`,
`SliceType`, `SliceMacro`, `SliceMutation`, `SliceErrorKind`, `missingFunction`,
`missingType`, `missingMacro`, `missingLayout`, `mutationNotApplied`,
`mutationAmbiguous`, `mutationNoChange`, `translateError`, `checkProgramWith`,
`emitProgramExpr`, `LayoutRegistry`, `sync_sem_t`, `field-store/slice.c`,
`source_pin_check_map`, `source_pin_mutate_once`,
`tools/source_pin_common.sh`, `tools/check_parser_source.sh`,
`tests/source-slice/check.sh`.

It also checks a token-deletion control: deleting all occurrences of the first
token (`pinnedSliceProgram`) from the same text makes the checker report
exactly that token missing. This mode is independent of the no-argument mode.
