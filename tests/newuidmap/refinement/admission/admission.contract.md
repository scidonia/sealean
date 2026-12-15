# Whole-program admission contract

Normative description of the rows the admission gate prints. It describes the
repository's observable behavior, not how the gate is built. The file is
test-only and is not part of `lake build`.

Every row prints one `PASS <row>` line on stdout, or a `FAIL <row>: <detail>`
line, and the run ends with `N passed, M failed`. The driver exits 0 when every
selected row passed, 1 on a row failure and 2 on a usage or input error.

### A1 — registry coverage, arity and the committed signature table

**Actor.** A developer running the admission registry driver from the
repository root.

**External boundary.** The process boundary of

```sh
lake env lean --run tests/newuidmap/refinement/admission/RegistryRun.lean \
  --signatures tests/newuidmap/refinement/admission/signatures.tsv \
  --source "$HOME/shadow-src"
```

The observables are the command's exit status and its stdout and stderr rows.
The driver imports only `Sealean.C.Source.Typing` and
`Sealean.Semantics.ExternInventory`; it names no signature table of its own, so
the same file runs against a tree where only some signatures are bound.

**Inputs.**

| path | role |
| --- | --- |
| `tests/newuidmap/refinement/admission/RegistryRun.lean` | the driver: coverage, arity, exception, TSV and legacy rows |
| `tests/newuidmap/refinement/admission/signatures.tsv` | the 85 frozen signatures, one row per `Sealean.Extern.rows` symbol, with parameter kinds, result, declared count, variadic flag, prototype anchor and note |
| `Sealean/C/Source/Typing.lean` | `libSig`, the source layer's binding |
| `Sealean/Semantics/ExternInventory.lean` | `rows`, the frozen 85-row inventory |
| `$HOME/shadow-src` | the pinned source root for the `--source` prototype-anchor check |

**Observable outcome.** The command exits 0 and stdout is

```text
PASS registry-coverage
PASS registry-arity
PASS registry-arity-exceptions: getpwnam_r declared 5 = arity.min 4 + 1 (drops struct passwd *), getpwuid_r declared 5 = arity.min 4 + 1 (drops struct passwd *)
PASS registry-tsv
PASS registry-legacy
5 passed, 0 failed
```

The rows assert:

1. **registry-coverage** — every spelling of `Sealean.Extern.rows` resolves
   through `libSig`; a missing entry is named.
2. **registry-arity** — a variadic signature supplies at least the contract's
   fixed count (`arity.min ≥ declared`); a fixed signature matches it, except
   the two passwd lookups (see 3).
3. **registry-arity-exceptions** — the only fixed signatures whose declared
   count differs from `arity.min` are `getpwnam_r` and `getpwuid_r`, each with
   `declared = arity.min + 1` and the dropped `struct passwd *` out-parameter
   printed in the row's detail. A third mismatch, a missing exception or a
   wrong count fails the row.
4. **registry-tsv** — the 85-row table agrees row-for-row with `libSig` on
   symbol, parameter kinds, result type, declared count and variadic flag, and
   has one row per frozen symbol. With `--source DIR`, a prototype anchored in
   a project header must name a file under `DIR`.
5. **registry-legacy** — `memcpy` keeps the earlier `void` result, and
   `jpeg_read_scanlines`, `jpeg_destroy_decompress`, `have_sub_uids` and
   `seprintf` keep their earlier signatures.

A failed row prints `FAIL <row>: <detail>` and the run exits 1; a missing
`--signatures`, an unreadable table or an unparsable row exits 2 before any row.

**Focused command.** The boundary command above, from the repository root. It
needs Lean and the built library; no compiler, clang, network or service is
involved.

**Mock shape.** None. The inputs are one committed text table and the built
library; the only boundaries are `lake env lean --run` and the file read.

**Non-vacuity.** The red is reconstructed in an isolated copy of `562cfdf`
(`git archive 562cfdf | tar -x -C <fresh temporary directory outside the
repository>`); copy `RegistryRun.lean` and `signatures.tsv` into it and run the
same command. The driver imports only `Typing` and `ExternInventory`, so it
builds and reaches its own assertion: `registry-coverage` fails naming the
missing frozen spellings (only `memcpy` is present; the other earlier `libSig`
names are not frozen rows), and the run exits 1. On the delivered tree the same
command prints the five rows and `5 passed, 0 failed`.

Two mutations exercise the same detector in a scratch copy: (a) drop one TSV
row or change one row's `result` or parameter kind; `registry-tsv` must fail
and the run exit 1; (b) change `libSig "open"` to a two-parameter fixed
signature, or make a third fixed signature disagree with its `arity.min`;
`registry-arity` or `registry-arity-exceptions` must fail and the run exit 1.
The unmutated run is the affirmative control.

### A2 — contract-aware extern step and heap projection (revised)

**Revision.** The first version of this section, retained below as the revision
record, observed only the computable pre/post inputs: its
`extern-registered-post` row never called the dispatch, so it stayed green when
the dispatch changed, and its pre-registration red was an elaboration failure,
not an assertion red. This revision adds the computable `externCallExecO`
dispatch with the finite `witnessOracle`, asserts its exact `Except` result, and
moves the four `rfl`/kernel checks that asserted the post-change dispatch out of
the driver (into `ExternStepCheck.lean`, which the driver does not import),
leaving `ExternRun.lean` as rows only. The noncomputable `externCallExecC`
remains the specification; its theorems and axiom census are the formalization
evidence.

**Actor.** A developer running the extern-step driver from the repository root.

**External boundary.** The process boundary of

```sh
lake env lean --run tests/newuidmap/refinement/admission/ExternRun.lean
```

The observables are the command's exit status and its stdout rows. The dispatch
row now executes the computable `externCallExecO` with the driver's finite
`witnessOracle` table on a fixture `strlen` call and asserts the exact `Except`
result; the noncomputable `externCallExecC` remains the specification.

**Inputs.**

| path | role |
| --- | --- |
| `tests/newuidmap/refinement/admission/ExternRun.lean` | the driver, its fixtures (`copyHeap`, `argEnv`, `copyArgs`, `probeArgs`) and the finite `witnessOracle` table |
| `Sealean/C/Source/ExternStep.lean` | the subject: `worldOf`/`memOfWorld`, `contractCall`, `ExternOracle.Faithful`, `rowOf?`, `adaptArgs`, `externCallExecC` (the specification) and `externCallExecO` (the computable execution) |
| `Sealean/C/Source/Typing.lean` | `libSig` |
| `Sealean/C/Source/Exec.lean` | `externCallExec`, `externExec`, `evalLibArgs` |
| `Sealean/Semantics/ExternInventory.lean` | `rows`, the frozen contracts |

**Observable outcome.** The command exits 0 and stdout is

```text
PASS extern-projection
PASS extern-registered-post
PASS extern-unregistered-equivalence
PASS extern-malloc-witness
PASS extern-arg-adapter
PASS extern-oracle-faithful
6 passed, 0 failed
```

The rows assert:

1. **extern-projection** — the heap projection round-trips on the fixture
   heap: `memOfWorld (worldOf copyHeap)` has the same next identity and the
   same cells at both fixture blocks.
2. **extern-registered-post** — `externCallExecO witnessOracle` executes the
   fixture `strlen` call and the row asserts the exact `Except` result: the
   `witnessOracle` entry returns the fixture string's length (`.int 5`) in the
   projected world. A failure prints `FAIL extern-registered-post`; the
   driver's rows have no `: <detail>` suffix. The noncomputable
   `externCallExecC` post remains a kernel theorem outside the driver.
3. **extern-unregistered-equivalence** — the `jpeg_read_scanlines` spelling is
   absent from `rows`; `externCallExecC` reduces to `externCallExec` and both
   fault `undefinedValue` on the fixture term, so the unregistered step keeps
   the old term.
4. **extern-malloc-witness** — the `witnessOracle` answers the `malloc` fixture
   and the row asserts the exact `Except` result through `externCallExecO`.
5. **extern-arg-adapter** — the adapter is computed, not dispatched:
   `open`'s two-argument form supplies mode `0`, the five-argument
   `getpwuid_r` call drops the `struct passwd *` result object at index 1, and
   `sscanf` is unchanged. The unadapted two-argument `open` and five-argument
   `getpwuid_r` calls are refused by the same `pre`.
6. **extern-oracle-faithful** — the finite `witnessOracle` is exercised through
   `externCallExecO` on its fixture entries; each entry answers a pre-satisfying
   call with a pair satisfying the row's post.

A failed row prints `FAIL <row>` and the run exits 1; this slice's driver has no
`: <detail>` suffix (the consolidated gate's `FAIL <row>: <detail>` is a
different format). The driver has no argument parsing; a build or elaboration
failure is the only setup error.

**Focused command.** The boundary command above, from the repository root. It
needs Lean and the built library; no compiler, clang, network or service is
involved.

**Mock shape.** The finite `witnessOracle` table in the driver: one entry per
fixture call, `(spelling, argument values) → (world, value)`; the `strlen` and
`malloc` entries answer their fixtures. It is a test double for the external
contract, not a service, clock, network or filesystem; the `extern-arg-adapter`
row is computed from `adaptArgs` and does not read the table, while
`extern-oracle-faithful` exercises the table through `externCallExecO`.

**Non-vacuity.** The red is reconstructed in an isolated copy of the S1 tree
(`git archive <S1 revision> | tar -x -C <fresh temporary directory outside the
repository>`) with the rows-only driver copied in and
`Sealean/C/Source/ExternStep.lean` reduced to the pre-S2 dispatch:
`externCallExecO` and `externCallExecC` are `externCallExec`, the other
declarations are retained so the driver elaborates. The same command then
prints `FAIL extern-registered-post`, `FAIL extern-malloc-witness` and
`FAIL extern-oracle-faithful` (the three dispatch-executing rows) while
`extern-projection`, `extern-unregistered-equivalence` and
`extern-arg-adapter` pass (the adapter is computed, not dispatched):
`3 passed, 3 failed`, exit 1. On the delivered tree the same command prints the
six rows and `6 passed, 0 failed`.

Mutations in a scratch copy: flip the `witnessOracle` `strlen` row (return a
different result) or remove `strlen` from the table; `extern-registered-post`
fails at its exact assertion and the unregistered row is unaffected. Flip the
oracle row a dispatch fixture uses (`extern-malloc-witness` or
`extern-oracle-faithful` fails), or remove an entry from the table
(`extern-oracle-faithful` fails). Leave the two-argument `open` unchanged or
keep `getpwuid_r`'s index 1 in `adaptArgs` (`extern-arg-adapter` fails, and the
unadapted-`pre` controls still hold); change the registered fixture spelling to
an unregistered one (`extern-registered-post` fails); replace the unregistered
spelling with a registered one (`extern-unregistered-equivalence` fails);
mutate `memOfWorld` or `worldOf` (`extern-projection` fails). The unmutated run
is the affirmative control.

#### Superseded A2 text (revision record)

Superseded heading: `### A2 — contract-aware extern step and heap projection`.
Retained as the revision record: its `extern-registered-post` row observed the
computable pre/post inputs but never called the dispatch, so the pre-S2 red was
an elaboration failure rather than an assertion red. The text below is
unchanged.

**Actor.** A developer running the extern-step driver from the repository root.

**External boundary.** The process boundary of

```sh
lake env lean --run tests/newuidmap/refinement/admission/ExternRun.lean
```

The observables are the command's exit status and its stdout rows. The driver's
rows observe the computable part of the dispatch — the inventory lookup, the
argument evaluation, the row precondition and the argument adapter — while the
noncomputable post pair is checked by the file's kernel-checked theorems.

**Inputs.**

| path | role |
| --- | --- |
| `tests/newuidmap/refinement/admission/ExternRun.lean` | the driver and its fixtures (`copyHeap`, `argEnv`, `copyArgs`, `probeArgs`) |
| `Sealean/C/Source/ExternStep.lean` | the subject: `worldOf`/`memOfWorld`, `contractCall`, `ExternOracle.Faithful`, `rowOf?`, `adaptArgs`, `externCallExecC` |
| `Sealean/C/Source/Typing.lean` | `libSig` |
| `Sealean/C/Source/Exec.lean` | `externCallExec`, `externExec`, `evalLibArgs` |
| `Sealean/Semantics/ExternInventory.lean` | `rows`, the frozen contracts |

**Observable outcome.** The command exits 0 and stdout is

```text
PASS extern-projection
PASS extern-registered-post
PASS extern-unregistered-equivalence
PASS extern-malloc-witness
PASS extern-arg-adapter
5 passed, 0 failed
```

The rows assert:

1. **extern-projection** — the heap projection round-trips on the fixture
   heap: `memOfWorld (worldOf copyHeap)` has the same next identity and the
   same cells at both fixture blocks.
2. **extern-registered-post** — the `memcpy` spelling is in `rows`, its
   arguments evaluate against `libSig`'s parameter kinds, and the row's
   precondition holds on the fixture. The file's `memcpy_registered_post`
   theorem checks that `externCallExecC` returns the contract world projected
   onto the heap with a value satisfying the row's post.
3. **extern-unregistered-equivalence** — the `jpeg_read_scanlines` spelling is
   absent from `rows`; `externCallExecC` reduces to `externCallExec` and both
   fault `undefinedValue` on the fixture term, so the unregistered step keeps
   the old term.
4. **extern-malloc-witness** — `malloc` is in `rows` and its precondition holds
   on the empty heap with argument `4`, so `contractCall` answers with a
   post-satisfying pair.
5. **extern-arg-adapter** — `open`'s two-argument form reaches `openPre` after
   the adapter supplies mode `0`; the five-argument `getpwuid_r` call reaches
   `passwdLookupPre` after the adapter drops the `struct passwd *` result
   object at index 1; `sscanf` is unchanged. The unadapted two-argument `open`
   and five-argument `getpwuid_r` calls are refused by the same `pre`.

A failed row prints `FAIL <row>` and the run exits 1. The driver has no
argument parsing; a build or elaboration failure is the only setup error.

**Focused command.** The boundary command above, from the repository root. It
needs Lean and the built library; no compiler, clang, network or service is
involved.

**Mock shape.** None. The driver's fixtures are concrete heaps and values; the
noncomputable `contractCall` is a specification, and the rows read its
computable pre/post inputs and the kernel-checked post theorem. No clock,
network, service or filesystem is involved.

**Non-vacuity.** The red is reconstructed in an isolated copy of the S1 tree
(`git archive <S1 revision> | tar -x -C <fresh temporary directory outside the
repository>`) with the driver copied in and `Sealean/C/Source/ExternStep.lean`
reduced to the pre-S2 dispatch: `externCallExecC` is `externCallExec`, the other
declarations are retained so the driver elaborates. The same command then
prints `FAIL extern-registered-post` at the registered `memcpy` path (the old
dispatch faults `undefinedValue`), while `extern-unregistered-equivalence`
passes because the fallback is the same term; exit 1. On the delivered tree the
same command prints the five rows and `5 passed, 0 failed`.

Mutations in a scratch copy: leave the two-argument `open` unchanged or keep
`getpwuid_r`'s index 1 in `adaptArgs` (`extern-arg-adapter` fails, and the
unadapted-`pre` controls still hold); change the registered fixture spelling to
an unregistered one (`extern-registered-post` fails); replace the unregistered
spelling with a registered one (`extern-unregistered-equivalence` fails);
mutate `memOfWorld` or `worldOf` (`extern-projection` fails); remove the
`malloc` row from the lookup (`extern-malloc-witness` fails). The unmutated run
is the affirmative control.

### A3 — whole-program type checking over the admitted closure

**Revision.** The first version of this section let the `nss` row pass at
`functions=0 globals=0 expressions=0 statements=0`: `shim-nss.sh` had emitted an
ANSI-colored AST (`\x1b[0;1;32mTranslationUnitDecl` and the like), the
importer's line scanner treated every colored line as a continuation of the
first, and the unit imported as nothing while the row still counted as a pass.
This revision records that observation and closes it: the shim no longer emits
color and fails closed on a dump it cannot read, and the driver fails a unit
that imports no definition, so an empty unit is a failed row rather than a
pass. The delivered `nss` row checks 13 functions.

**Provenance.** The `--witness` invocation shown in A7 is a historical
recording from the admission gate run with the configured build. The D5 final
gate reran `--closure --registry --negative --source DIR` and `--docs`, and did
not rerun `--witness` or `--import`: `shim-nss.sh` requires the configured
build's `config.h`, which is unavailable. The final gate supplied the typed
rows through direct `TypeRun.lean` over the recorded dumps and the NSS root;
that direct run produced the current
`PASS type nss: functions=13 globals=3 expressions=372 statements=194` row
pinned below. In the `--import` invocation shown in A7, every row other than
the current `nss` row is a historical configured-build recording; the `nss`
row pinned below is the current direct `TypeRun.lean` observation.

**Actor.** A developer running the whole-program checker driver from the
repository root on the host that holds the pinned shadow-utils tree and its
configured build.

**External boundary.** The process boundary of

```sh
lake env lean --run tests/newuidmap/refinement/admission/TypeRun.lean \
  --units all \
  --dumps "$HOME/r0-build2/admission" \
  --source "$HOME/shadow-src" \
  --build "$HOME/r0-build2" \
  --system-layouts tests/newuidmap/refinement/admission/system-layouts.tsv \
  --nss <shim-nss.sh output directory>
```

The observables are the command's exit status and its stdout and stderr rows.
`--units all` selects the 18 `kind = tu` rows of
`c/newuidmap/admission/closure.tsv`. The unit `nss` is read from the `--nss`
directory that `shim-nss.sh` writes (`nss.ast.txt`, `nss.layout.txt`), because
its unshimmed dump carries the `__atomic_*` builtins the importer refuses;
`--units all` without `--nss` is a setup error (exit 2), never a silent skip.

The `nss` route is the committed single-threaded atomic scope. `atomic-shim.h`
includes `<stdatomic.h>` and redefines its three macro spellings —
`atomic_load`, `atomic_store` and `atomic_flag_test_and_set` — as byte accesses
to the same storage; `shim-nss.sh` writes an `atomic-scope.h` that rewrites the
two type spellings `atomic_flag` and `atomic_bool` to `unsigned char`, so all
five spellings denote the same one-byte object. The world model has one thread,
so an atomic object is an ordinary object: this is a recorded scope, not a
claim about a concurrent implementation. The script disables clang's color,
strips the escape sequences that remain, and fails closed when a dump is empty
or does not start at a `TranslationUnitDecl`.

**Inputs.**

| path | role |
| --- | --- |
| `tests/newuidmap/refinement/admission/TypeRun.lean` | the driver: unit selection, table agreement, the per-unit rows and the crafted refusal rows |
| `tests/newuidmap/refinement/admission/system-layouts.tsv` | the 36 field rows of the eight system-header records, in declaration order with each field's recorded offset and object-model type |
| `c/newuidmap/admission/closure.tsv` | the closure table whose 18 `kind = tu` rows are the selected units |
| `$HOME/r0-build2/admission/ast`, `$HOME/r0-build2/admission/layout` | the pinned per-unit Clang dumps the driver imports (`<unit>.ast.txt`, `<unit>.layout.txt`); `--ast` overrides the first |
| `shim-nss.sh` output directory | `nss.ast.txt` and `nss.layout.txt` for the `nss` unit |
| `Sealean/C/Source/Admission/Types.lean` | the subject: the nine project records, the eight transcribed system records and the checker's type rules |
| `Sealean/C/Source/Admission/IR.lean`, `Check.lean` | the subject: the importer's IR and the checker, including `systemRecordInfos` |
| `Sealean/C/Frontend/ClangImport.lean` | the subject: the dump importer |
| `$HOME/shadow-src`, `$HOME/r0-build2` | the pinned shadow-utils tree and the configured build the dumps were produced from |

**Observable outcome.** The command exits 0 and stdout is one
`PASS type <unit>: functions=<n> globals=<m> expressions=<e> statements=<s>`
row for each closure unit in table order — `newuidmap`, `get_pid`, `getdef`,
`idmapping`, `fprintf`, `myname`, `pwmem`, `shadowlog`, `seprintf`,
`stprintf`, `subordinateio`, `write_full`, `xgetpwnam`, `xgetpwuid`,
`commonio`, `open`, `nss`, `aprintf` — with the shimmed unit's row pinned at

```text
PASS type nss: functions=13 globals=3 expressions=372 statements=194
```

(the other rows print their own counts). The refusal rows and the total follow:

```text
PASS refuse-pointer-depth-3
PASS refuse-false-static-assert
PASS refuse-unknown-identifier
PASS refuse-opaque-member
PASS refuse-union
PASS refuse-asm
25 passed, 0 failed
```

The historical configured-build run printed the `nss` row with `globals=0`;
D2a's typed-zero tentative-global allocation moved the `nss` file-scope
tentative globals into `typed.globals`, and the current direct `TypeRun.lean`
row is the `globals=3` row displayed above.

The `system-layouts` agreement prints no row of its own, but it is checked
first and contributes one to the counter: a passing run therefore prints 24
`PASS` lines and the total `25 passed, 0 failed`, while a table mismatch prints
`FAIL system-layouts: <detail>` and the total is one larger on the failed side.

The rows assert:

1. **type `<unit>`** — the unit's dump is imported into one whole-program
   symbol table and every function in it is checked; the row prints the
   checker's definition counts and construct census totals. An importer or
   checker refusal prints `FAIL type <unit>: <construct> at
   <file>:<line>:<col> <reason>` and the run exits 1. A missing dump prints
   `FAIL type <unit>: import at <unknown> <detail>` (or `layout`). A unit whose
   typed IR carries neither a function nor an object prints `FAIL type <unit>:
   the unit imports no definition` and the run exits 1: every admitted closure
   unit defines at least one, so an empty unit is a reading defect and not an
   admitted unit.
2. **system-layouts** — the table's data rows equal, row for row and in order,
   the transcribed `systemRecordInfos` of `Types.lean`; a disagreement prints
   the disagreeing row count and the first missing and extra rows, and is
   counted as a failed row.
3. **refuse-`<shape>`** — each of the six crafted terms lies outside the
   admitted surface and must be refused with its expected construct: a
   three-level pointer declarator, a false static assertion, an unknown
   identifier, a member access through a pointer to a record outside both
   record tables, a union type specifier and inline assembly. A term the
   checker admits prints `FAIL refuse-<shape>: admitted` and the run exits 1.

**Focused command.** The boundary command above, from the repository root,
after `shim-nss.sh --source "$HOME/shadow-src" --build "$HOME/r0-build2" --out
<directory>` has written the `nss` dumps. It needs Lean and the built library
(the driver imports `Sealean.C.Source.Admission.Check` and
`Sealean.C.Frontend.ClangImport`), the pinned dumps, and gcc and clang for the
shim; no compiler of the closure, service or network is involved at check time.

**Mock shape.** None. The inputs are the pinned Clang dumps, the committed
tables and the shim's dumps; the only boundaries are `lake env lean --run` and
the file reads.

**Non-vacuity.** The red is reconstructed in an isolated copy of `61178be`
(`git archive 61178be | tar -x -C <fresh temporary directory outside the
repository>`), whose driver has no `--nss` option and whose `--units all`
selects the 17 unshimmed units. The same command without `--nss` then prints
`FAIL type commonio: CabsEmemberof at <shadow-src>/lib/commonio.c:283:14 member
access on non-record type long` and `23 passed, 1 failed`, exit 1: the pre-fix
table typed `struct stat`'s `st_atim`, `st_mtim` and `st_ctim` as `i64`, while
commonio's `st_atime`, `st_mtime` and `st_ctime` macros expand to
`sb.st_atim.tv_sec`, `sb.st_mtim.tv_sec` and `sb.st_ctim.tv_sec`, so the
checker met a member access on a scalar. The correction does not weaken the
checker: the table models `struct timespec` as an eighth system record (size
16, align 8, `tv_sec` at offset 0, `tv_nsec` at 8), types the three `stat`
fields as `record timespec`, and the checker resolves the exact member chain
instead of treating the field as a scalar. On the delivered tree the same
command prints the 24 `PASS` lines and `25 passed, 0 failed`.

Mutations in a scratch copy: change one offset in `system-layouts.tsv`
(`st_size` recorded at 52 instead of 48), and `system-layouts` fails with `36
rows disagree with the transcribed 36: missing [stat 144 8 st_size 48 i64],
extra [stat 144 8 st_size 52 i64]` and the run exits 1; dropping a row or
changing a row's type has the same effect. The opaque-record path is exercised
by `refuse-opaque-member`, a member access through a pointer to a record in
neither table: it is refused with the expected construct
(`CabsEmemberofptr`); if the checker admitted the term the row would print
`FAIL refuse-opaque-member: admitted` and the run would exit 1. Each of the
other five refusal rows fails the same way if its crafted term is admitted.
The unmutated run is the affirmative control.

The first green of this contract, kept in the revision record above, was
vacuous on `nss`: a colorized dump made the importer return an empty unit,
which the row printed as `functions=0 globals=0` and passed. The same defect is
now a failed row: give the driver a dump the importer reads as empty (the
earlier colorized dump was one) and it prints `FAIL type nss: the unit imports
no definition` and exits 1, while the plain shim dump gives the `functions=13`
row pinned above.

### A4 — expression evaluation witnesses

**Provenance.** The `--witness` invocation of the admission gate (EvalRun and
ExecRun over the shim output) is a historical recording from the admission gate
run with the configured build. The D5 final gate reran `--closure --registry
--negative --source DIR` and `--docs`, and did not rerun `--witness` or
`--import`; it supplied the typed rows through direct `TypeRun.lean` over the
recorded dumps and the NSS root. The EvalRun contract and its 53 witness rows
below are the historical configured-build observation.

**Actor.** A developer running the expression-evaluation driver from the
repository root.

**External boundary.** The process boundary of

```sh
lake env lean --run tests/newuidmap/refinement/admission/EvalRun.lean
```

The driver takes no arguments; a non-empty argument list is a usage error and
exits 2. The observables are the command's exit status and its stdout rows.

**Inputs.**

| path | role |
| --- | --- |
| `tests/newuidmap/refinement/admission/EvalRun.lean` | the driver: the hand-built unit `w` with `add`, its enumerator and literal, one fixture state per row and the 53-row table |
| `Sealean/C/Source/Admission/Eval.lean` | the subject: `evalExpr` and the expression rules |
| `Sealean/C/Source/Admission/Exec.lean` | the subject: `openFrame`, `runDef`, `runFunctionWith` and `externStep`; the driver's `evalCtx` and `evalE` wrap them |
| `Sealean/C/Source/Admission/Init.lean` | the module the driver imports; it brings in the executor |
| `Sealean/C/Source/Admission/State.lean` | `WState`, `Mem.alloc`, `loadAt`/`storeAt` and `errnoState`/`errnoCellBlock`, which the fixtures build on |

**Observable outcome.** The command exits 0 and stdout is one
`PASS witness <construct>` row for each of the 53 rows, in table order —
`ident-local`, `ident-global`, `ident-enum`, `intConst`, `intConst-negative`,
`strLit`, `unary-address`, `unary-indirection`, `unary-plus`, `unary-minus`,
`unary-not`, `unary-bnot`, `postIncr`, `postDecr`, `binary-add`, `binary-sub`,
`binary-mul`, `binary-div`, `binary-mod`, `binary-shl`, `binary-shr`,
`binary-band`, `binary-bxor`, `binary-bor`, `binary-lt`, `binary-gt`,
`binary-le`, `binary-ge`, `binary-eq`, `binary-ne`, `binary-and`, `binary-or`,
`assign-plain`, `assign-add`, `assign-shl`, `assign-band`, `cast`,
`sizeofType`, `sizeofExpr`, `cond`, `condGNU`, `comma`, `generic`,
`subscript-array`, `subscript-pointer`, `member`, `memberPtr`, `compound`,
`stmtExpr-value`, `stmtExpr-void`, `call-direct`, `call-indirect`,
`call-foreign` — followed by

```text
53 passed, 0 failed
```

The rows assert:

1. **ident rows** — a local slot, a file-scope object and an enumerator
   constant evaluate to the stored value, the initialiser's value and the
   enumerator's constant.
2. **literal rows** — `intConst` and `intConst-negative` assert the exact
   machine word (the negative literal's canonical word is `2^32 - 7`,
   interpreted `-7`); `strLit` asserts the interned address and the bytes
   behind it.
3. **unary and postfix rows** — address-of a slot, indirection through a
   pointer, unary plus and minus, logical not and bitwise not assert their
   exact word; `postIncr` and `postDecr` assert the old value returned and the
   new value stored.
4. **binary rows** — the ten arithmetic, shift and bitwise rows assert the
   exact word; the six comparison rows assert `0` or `1`; `binary-and` and
   `binary-or` assert short-circuit: the operand that must not be evaluated is
   an unbound identifier, and the control side evaluates it when the left
   operand does not decide the result.
5. **assignment rows** — each returns the stored value and leaves the exact
   bytes in the frame.
6. **cast and sizeof rows** — `cast` converts between the fixture types;
   `sizeofType` and `sizeofExpr` take their result from the operand type, and
   `sizeofExpr` never evaluates its operand.
7. **cond, condGNU, comma, generic** — only the selected arm of a conditional
   runs, `c ?: b` evaluates `c` once, and `generic` is the already-selected
   `_Generic` arm.
8. **aggregate rows** — `subscript-array` and `subscript-pointer` index an
   array object and a pointer value; `member` reads `struct passwd`'s
   `pw_uid` at offset 16 through a pointer and `struct map_range`'s `count`
   through a record object; `memberPtr` reads the member through a pointer;
   `compound` returns a fresh address with its three initialised members.
9. **statement-expression and call rows** — `stmtExpr-value` returns the
   body's last expression value and `stmtExpr-void` returns `undef`;
   `call-direct` evaluates the call through `evalE` and again through
   `runDef`; `call-indirect` calls through a stored function address;
   `call-foreign` calls through a library designator and must fault
   `invalidPointer`.

A failed row prints `FAIL witness <construct>: <detail>` and the run exits 1.

**Focused command.** The boundary command above, from the repository root. It
needs Lean and the built library; no compiler, clang, network or service is
involved.

**Mock shape.** None. Each row builds its state by hand (`baseState`,
`withFrame`, `allocObject`) and an expression oracle with no answer
(`noOracle`) is passed where the executor asks for one; no row dispatches an
extern call. No clock, network, service or filesystem input is read.

**Non-vacuity.** The red is reconstructed in an isolated copy of `e5c79cb`
(`git archive e5c79cb | tar -x -C <fresh temporary directory outside the
repository>`) whose `Sealean/C/Source/Admission/Exec.lean` is replaced by the
`884f578` blob (`git show 884f578:Sealean/C/Source/Admission/Exec.lean`); every
other file stays at `e5c79cb`, and `Eval.lean`'s only later change is the
behaviour-neutral `assignOpOf` → `compoundBinOp` rename, so the executor is the
difference under test. The copy is built with `lake build
Sealean.C.Source.Admission.Check Sealean.C.Source.Admission.Init` and then run
with the boundary command above. The observed result was

```text
FAIL witness call-direct: fault Sealean.Fault.unboundVariable
FAIL witness call-indirect: fault Sealean.Fault.unboundVariable
51 passed, 2 failed
```

exit 1. Both rows reach their own assertion — each prints its own
`FAIL witness …` line — and the cause is the pre-fix callee-frame push in
`runFunctionWith`, so the callee's parameters are read from a frame the pre-fix
executor never pushes. Had that measured set been empty, the red would have
been taken from a copy with a stub `evalExpr` returning a fixed value; the
measured set was not empty, so no stub was used. On the delivered tree the same
command prints the 53 rows and `53 passed, 0 failed`.

Mutations in a scratch copy: change the offset the `member` row passes (16 to
8) so it reads a different cell than the one its expectation names, and
`member` fails at its value assertion; change the enum constant the
`ident-enum` row reads (42 to 41) while the expectation stays, and
`ident-enum` fails. The unmutated run is the affirmative control.

### A5 — statement execution and link-time initialisation

**Actor.** A developer running the statement-and-initialisation driver from the
repository root on the host that holds the pinned shadow-utils tree and its
configured build.

**External boundary.** The process boundary of

```sh
lake env lean --run tests/newuidmap/refinement/admission/ExecRun.lean \
  --dumps "$HOME/r0-build2/admission" \
  --source "$HOME/shadow-src" \
  --build "$HOME/r0-build2" \
  --nss <shim-nss.sh output directory>
```

The observables are the command's exit status and its stdout rows. `--dumps`,
`--source` and `--build` are required (exit 2 when one is missing); `--nss`
names the directory `shim-nss.sh` wrote. The `nss` unit is read from that
directory, because its unshimmed dump carries the `__atomic_*` builtins the
importer refuses; without `--nss` the row is `FAIL init nss: missing dump`,
never a skip.

**Inputs.**

| path | role |
| --- | --- |
| `tests/newuidmap/refinement/admission/ExecRun.lean` | the driver: the hand-built typed statements and program, the 36 witness rows and the initialisation rows |
| `Sealean/C/Source/Admission/Exec.lean` | the subject: `execStmt`, `runDef`, `openFrame`, `runFunctionWith` and `externStep` |
| `Sealean/C/Source/Admission/Init.lean` | the subject: `initializeUnit` and `initializeProgram` |
| `Sealean/C/Source/Admission/Check.lean` | `checkTranslationUnit`, which types each imported unit against the whole-program table |
| `Sealean/C/Frontend/ClangImport.lean` | `importUnit`, the dump importer |
| `c/newuidmap/admission/closure.tsv` | the 18 `tu` rows the initialisation rows cover, in table order |
| `$HOME/r0-build2/admission/ast`, `$HOME/r0-build2/admission/layout` | the pinned per-unit Clang dumps (`<unit>.ast.txt`, `<unit>.layout.txt`) |
| `shim-nss.sh` output directory | `nss.ast.txt` and `nss.layout.txt` for the `nss` unit |
| `$HOME/shadow-src`, `$HOME/r0-build2` | the pinned shadow-utils tree and the configured build the dumps were produced from |

**Observable outcome.** The command exits 0 and stdout is one
`PASS witness <construct>` row for each of the 36 constructs —
`block-decl-scalar`, `block-decl-array`, `block-decl-string`, `expr`, `null`,
`if-then`, `if-then-else`, `if-false-no-else`, `while`, `while-zero`,
`do-while`, `do-while-continue`, `for`, `for-continue`, `for-break`,
`break-continue`, `break-outside-loop`, `continue-outside-loop`,
`switch-case`, `switch-default`, `switch-fallthrough`, `switch-no-match`,
`label-forward`, `label-forward-skips-decl`, `goto-backward`, `goto-out`,
`goto-out-scope-pop`, `return-value`, `return-void`, `return-no-value`,
`fell-off-end`, `return-mismatch`, `extern-errno`, `foreign-pointer`,
`function-pointer`, `variadic-call` — then the program row

```text
PASS init program
```

then one `PASS init <unit>: globals=<n> strings=<m>` row for each of the
closure's 18 units in table order — `newuidmap`, `get_pid`, `getdef`,
`idmapping`, `fprintf`, `myname`, `pwmem`, `shadowlog`, `seprintf`,
`stprintf`, `subordinateio`, `write_full`, `xgetpwnam`, `xgetpwuid`,
`commonio`, `open`, `nss`, `aprintf` — each with its own unit's counts, and
finally `55 passed, 0 failed`.

The rows assert:

1. **block-decl rows** — a declaration initialised from a scalar, an array and
   a string literal writes the exact bytes into the frame block.
2. **expr and null** — an expression statement's flow and a null statement's
   flow are the expected ones.
3. **if rows** — `if-then`, `if-then-else` and `if-false-no-else` assert which
   arm ran and the flow that follows.
4. **loop rows** — `while`, `while-zero`, `do-while`, `do-while-continue`,
   `for`, `for-continue` and `for-break` assert the iteration count and where
   the loop resumes after a `continue` or leaves after a `break`.
5. **switch rows** — `switch-case`, `switch-default`, `switch-fallthrough` and
   `switch-no-match` assert the selected arm, fallthrough, and the flow when
   no case matches.
6. **label and goto rows** — `label-forward` and `label-forward-skips-decl`
   jump over a declaration and read the skipped binding afterwards to show it
   is unbound; `goto-backward`, `goto-out` and `goto-out-scope-pop` run a
   counter loop, jump out of a nested block, and read the popped binding
   afterwards.
7. **break and continue rows** — `break-continue` combines them inside one
   loop; `break-outside-loop` and `continue-outside-loop` are refused with
   their expected flow.
8. **return rows** — `return-value`, `return-void`, `return-no-value`,
   `fell-off-end` and `return-mismatch` assert a call's value, a void return,
   a missing return from a non-void function, a body that falls off its end,
   and a pointer returned where the declaration says integer.
9. **extern-errno** — a `strlen` call dispatched through `externStep` with an
   oracle that answers only when the world's errno is zero and returns the
   world carrying `EACCES`; the row asserts the returned value and that the
   errno cell at `errnoCellBlock` reads `EACCES`'s code.
10. **foreign-pointer** — an indirect call through a library designator, which
    is outside the link table, faults `invalidPointer`.
11. **function-pointer** — an indirect call through an in-closure function's
    address taken from `funcRefsOf`, whose result is stored and read back.
12. **variadic-call** — a variadic project function's extra arguments. The IR
    has no `va_arg` node — the checker refuses `CabsEva_arg` and
    `CabsEva_start` — so a variadic body cannot read them; the row witnesses
    the binding instead, through `Frame.variadic` and the fixed parameter's
    slot.
13. **init program** — the whole closure is imported, typed and initialised
    together, and the program's globals and interned strings are asserted
    against the typed units' definitions and deduplicated literals.
14. **init `<unit>`** — each unit's globals are its file-scope object
    definitions and its strings are its interned literals deduplicated by
    content; the row asserts the counts rather than merely printing them. A
    missing dump prints `FAIL init <unit>: <detail>` and the run exits 1.

A failed row prints `FAIL witness <construct>: <detail>` or `FAIL init
<unit>: <detail>`, and the run exits 1.

**Focused command.** The boundary command above, from the repository root,
after `shim-nss.sh --source "$HOME/shadow-src" --build "$HOME/r0-build2" --out
<directory>` has written the `nss` dumps. It needs Lean and the built library
(the driver imports `Sealean.C.Source.Admission.Check`,
`Sealean.C.Source.Admission.Init` and `Sealean.C.Frontend.ClangImport`), the
pinned dumps, and gcc and clang for the shim; no compiler of the closure,
service or network is involved at check time.

**Mock shape.** One extern oracle that answers only the `extern-errno` fixture
and returns the world carrying `EACCES`; the call rows use a no-answer oracle.
The remaining inputs are hand-built typed statements and pinned dumps. No
clock, network, service or filesystem outside the named tables and dumps is
read.

**Non-vacuity.** The red uses the same isolated copy as A4: `e5c79cb` with
`Sealean/C/Source/Admission/Exec.lean` replaced by the `884f578` blob and every
other file at the base, built with `lake build Sealean.C.Source.Admission.Check
Sealean.C.Source.Admission.Init`. The boundary command above is then run
against the same `--dumps`, `--source`, `--build` and `--nss` shim directory.
The observed result was

```text
FAIL witness for-continue: fault Sealean.Fault.undefinedValue
FAIL witness function-pointer: fault Sealean.Fault.unboundVariable
FAIL witness variadic-call: runDef fault Sealean.Fault.unboundVariable
52 passed, 3 failed
```

exit 1. Each row reaches its own assertion. The continuation-label fix accounts
for `for-continue`; the callee-frame push in `runFunctionWith` accounts for the
two call-path rows. On the delivered tree the same command prints the 55 rows
and `55 passed, 0 failed`.

Mutations in a scratch copy: add the library designator to the link table so
the indirect call is accepted, and `foreign-pointer` fails because the row
requires `invalidPointer`; drop the errno write from the `extern-errno`
fixture's returned world, and the row's errno assertion fails; change one
`init` row's expected globals or strings count, and that row fails at its
`expectEq`. The unmutated run is the affirmative control.

### A6 — the pinned closure, the target agreement and the link errors

**Actor.** A developer running the closure driver from the repository root.

**External boundary.** The process boundary of

```sh
lake env lean --run tests/newuidmap/refinement/admission/ClosureRun.lean \
  --closure c/newuidmap/admission/closure.tsv \
  --target c/newuidmap/admission/target.tsv
```

The observables are the command's exit status and its stdout rows. Both tables
are read with a closed vocabulary: the header must be the expected one, every
data row must carry its fields, a `tu` subject must be non-empty and distinct,
and an unknown kind or disposition is an input error (exit 2). A malformed or
missing row therefore exits 2 with `FAIL input: <detail>` rather than being
skipped.

**Inputs.**

| path | role |
| --- | --- |
| `tests/newuidmap/refinement/admission/ClosureRun.lean` | the driver: table reading, the pinned-closure comparisons and the small link fixtures |
| `Sealean/C/Source/Admission/Link.lean` | the subject: `link` and its error order, `closureUnits`, `targetUnits`, the five pinned-closure theorems, the seven `#guard`s and the five `#print axioms` |
| `c/newuidmap/admission/closure.tsv` | the closure table; its `kind = tu` subjects are the eighteen units |
| `c/newuidmap/admission/target.tsv` | the target table; its `tu`/`admit` subjects are the admitted units |

**Observable outcome.** The command exits 0 and stdout is

```text
PASS closure
PASS closure-distinct
PASS closure-target
PASS link-missing
PASS link-duplicate
PASS link-signature
PASS link-entry
PASS link-extern
PASS link-static
9 passed, 0 failed
```

The rows assert:

1. **closure** — `closureUnits` and the `kind = tu` subjects of `closure.tsv`
   are the same eighteen units, checked in both directions. A disagreement
   prints `missing <unit>` and `unexpected <unit>`; an empty constant prints
   `expected 18 units, got 0`.
2. **closure-distinct** — `closureUnits` is eighteen distinct units after
   `eraseDups`.
3. **closure-target** — the `tu`/`admit` subjects of `target.tsv` are eighteen
   units, agree with both the closure table and the constant, and reveal no
   admitted unit the other side is missing. A unit named by one side and not
   the other prints `missing <unit> from the link table`,
   `link table unit <unit> is not admitted by target.tsv`, `missing <unit>
   from the closure table` or `closure table unit <unit> is not admitted by
   target.tsv`.
4. **link-missing, link-duplicate, link-signature, link-entry, link-extern** —
   the pinned link error for a missing callee, a duplicated definition, a
   mismatched declaration, no entry, and an unregistered extern. `link`
   reports the first failure in link order: a duplicated definition, then a
   declaration that does not link, then a reference that does not resolve,
   then a missing entry.
5. **link-static** — a `static` definition is a different symbol from a
   same-spelling non-`static` definition in another unit, a registered library
   declaration links, and the entry is the non-`static` `main`.

A failed row prints `FAIL <row>: <detail>` and the run exits 1.

**Focused command.** The boundary command above, from the repository root. It
needs Lean and the built library (the driver imports
`Sealean.C.Source.Admission.Link`); no compiler, clang, network or service is
involved.

**Mock shape.** The link rows are exercised on small hand-built unit lists
inside the driver, so the pinned tables are read but never linked; no external
system is involved.

**Non-vacuity.** The red is reconstructed in an isolated copy of `e5c79cb`
(`git archive e5c79cb | tar -x -C <fresh temporary directory outside the
repository>`) whose `Link.lean` sets `closureUnits := []`. The module's own
pinned-closure statements would reject that constant at elaboration, so they
are removed with it: the five theorems `closureUnits_length`,
`closureUnits_nodup`, `closureUnits_eq_pinned`, `targetUnits_subset` and
`closureUnits_subset`, the seven `#guard`s and the five `#print axioms`. They
assert the eighteen-unit shape and belong to the module, not the driver; the
driver itself is unchanged. The same command then prints

```text
FAIL closure: expected 18 units, got 0
FAIL closure-distinct: expected 18 distinct units, got 0
FAIL closure-target: missing aprintf from the link table; missing commonio from the link table; missing fprintf from the link table; missing get_pid from the link table; missing getdef from the link table; missing idmapping from the link table; missing myname from the link table; missing newuidmap from the link table
PASS link-missing
PASS link-duplicate
PASS link-signature
PASS link-entry
PASS link-extern
PASS link-static
6 passed, 3 failed
```

exit 1. The three comparisons reach their own assertions; the six link rows
pass because each is exercised on its own small unit list rather than the
pinned constant. On the delivered tree the same command prints the nine rows
and `9 passed, 0 failed`.

Mutations in a scratch copy: drop `nss` from the constant and `closure` prints
`FAIL closure: missing nss`; replace a name in a copied table and `closure`
prints `FAIL closure: missing <old>; unexpected <new>`. The unmutated run is
the affirmative control.

### A7 — the consolidated deterministic gate

**Actor.** A developer running the consolidated gate from the repository root
on the host that holds the pinned shadow-utils tree and its configured build.

**External boundary.** The three process boundaries of

```sh
bash tests/newuidmap/refinement/admission/run.sh \
  --closure --registry --negative --source "$HOME/shadow-src"
```

```sh
bash tests/newuidmap/refinement/admission/run.sh \
  --witness --dumps "$HOME/r0-build2/admission" \
  --source "$HOME/shadow-src" --build "$HOME/r0-build2"
```

```sh
bash tests/newuidmap/refinement/admission/run.sh \
  --import --dumps "$HOME/r0-build2/admission" \
  --source "$HOME/shadow-src" --build "$HOME/r0-build2"
```

The observables are each command's exit status and its stdout. Every invocation
builds the gate's Lean modules once and runs the axiom census, then runs the
selected modes in selection order; `--dumps`, `--source` and `--build` are
required by `--import` and `--witness` (exit 2 when one is missing), and
`--units` is accepted only with `--import` (exit 2 otherwise). A failure of the
module build prints `FAIL build: lake build failed`, a failure of the extern
step's kernel-check elaboration prints `FAIL build: ExternStepCheck.lean did
not elaborate`, and an unexpected axiom or `sorryAx` in that elaboration prints
`FAIL build: ExternStepCheck.lean reports ...`; each exits 1.

**Inputs.**

| path | role |
| --- | --- |
| `tests/newuidmap/refinement/admission/run.sh` | the front end: module build, the extern step's kernel-check elaboration, the axiom census and one mode function per selection |
| `tests/newuidmap/refinement/admission/AxiomCheck.lean` | the 26 `#print axioms` reports the census reads |
| `tests/newuidmap/refinement/admission/ExternStepCheck.lean` | the extern step's kernel checks, elaborated on every invocation under the census's axiom policy |
| `tests/newuidmap/refinement/admission/AdmitRun.lean` | the scope, negative-control and page rows |
| `tests/newuidmap/refinement/admission/ClosureRun.lean`, `RegistryRun.lean`, `EvalRun.lean`, `ExecRun.lean`, `TypeRun.lean` | the drivers of A1, A3, A4 and A5 |
| `tests/newuidmap/refinement/admission/shim-nss.sh` | writes the `nss` dumps into the invocation's scratch directory |
| `tests/newuidmap/refinement/admission/scope.tsv` | the scope rows |
| `tests/newuidmap/refinement/admission/signatures.tsv` | the frozen signature table |
| `tests/newuidmap/refinement/admission/system-layouts.tsv` | the system-layout rows |
| `c/newuidmap/admission/closure.tsv`, `target.tsv` | the closure and target tables |
| `docs/planning/newuidmap-refinement-admission.md` | the admission page read by `--docs` |
| `$HOME/r0-build2/admission`, `$HOME/shadow-src`, `$HOME/r0-build2` | the recorded dumps, the pinned tree and the configured build |

**Observable outcome.** Each invocation exits 0. There is no combined total:
each driver prints its own `N passed, M failed`, and the front end prints one
`PASS mode <name>` line immediately after that mode's rows.

For the first invocation, in this order: `PASS axioms`; the five scope rows
`PASS scope-units`, `PASS scope-off-profile`, `PASS scope-required`,
`PASS no-missing`, `PASS closure-distinct` and `5 passed, 0 failed`; the nine
ClosureRun rows and `9 passed, 0 failed`, then `PASS mode closure`; the five
registry rows of A1 and `5 passed, 0 failed`, then `PASS mode registry`; the
negative controls' five `REJECT <control>: <detail>` lines, five
`PASS negative-<control>` lines and `5 passed, 0 failed`, then
`PASS mode negative`.

For the second: `PASS axioms`; the 53 witness rows and `53 passed, 0 failed`;
the 36 statement rows, the bare `PASS init program` row and the 18
`PASS init <unit>: globals=<n> strings=<m>` rows, and `55 passed, 0 failed`;
then `PASS mode witness`. The program row asserts its counts; the unit rows
print theirs. The shim the mode needs is written into the invocation's scratch
directory and removed on exit.

For the third: `PASS axioms`; the 24 `PASS` lines of A3 (the 18 unit rows and
the six refusal rows) and `25 passed, 0 failed`; `PASS import-deterministic`;
then `PASS mode import`. The mode runs the same import and type check twice and
compares the two outputs byte for byte; the second run's output is not printed.

The rows assert:

1. **axioms** — exactly one `#print axioms` report per required name, each
   naming only `propext`, `Classical.choice`, `Quot.sound` or no axiom at all,
   with no `sorryAx`. A missing or duplicated report, an unexpected axiom or a
   `sorryAx` prints `FAIL axioms: <detail>` and fails every selected mode.
2. **mode closure** — the scope rows compare `scope.tsv` with the closure and
   target tables: the `unit` rows name exactly the closure table's `tu`
   subjects, the `off-profile` rows name exactly the target table's
   off-profile subjects and repeat its reason, and the required `scope` names
   are each present exactly once with a non-empty detail. The mode then runs
   ClosureRun. A failing step prints `FAIL mode closure`.
3. **mode import** — `shim-nss.sh` writes the `nss` dumps, then TypeRun runs
   twice over the selected units. A byte difference between the two outputs
   prints `FAIL import-deterministic: outputs differ`; a non-zero run or a
   failed shim also fails the mode. A failed mode prints `FAIL mode import`.
4. **mode registry** — RegistryRun over the committed signature table with the
   `--source` prototype-anchor check. A failing row prints `FAIL mode
   registry`.
5. **mode witness** — EvalRun, then ExecRun over the shim output. A failing
   driver prints `FAIL mode witness`.
6. **mode negative** — the five controls below. Each mutates one datum of one
   table's text in memory, re-reads it with the parser the positive rows use,
   and runs the corresponding detector; no scratch file is written. A mutation
   the detector accepts prints `FAIL negative-<control>: accepted`; a rejected
   one prints `REJECT <control>: <detail>` and `PASS negative-<control>`. An
   accepted control prints `FAIL mode negative`.
7. **mode docs** — the page rows of A8; a failure prints `FAIL mode docs`.

**Focused command.** The three boundary commands above, from the repository
root. They need Lean, the built library, bash, gcc and clang for the shim, the
pinned dumps and the pinned tree; no network or service is involved.

**Mock shape.** None. The negative controls mutate table text in memory and
re-read it with the same parser; the witness and import modes read the pinned
dumps and the shim's output.

**Non-vacuity.** The red is reconstructed in an isolated copy of `e5c79cb`
(`git archive e5c79cb | tar -x -C <fresh temporary directory outside the
repository>`) whose `AdmitRun.unitFailures` is replaced by the permissive
detector `fun _ _ => []`. The same front end with only the negative mode

```sh
bash tests/newuidmap/refinement/admission/run.sh --negative \
  --source "$HOME/shadow-src"
```

then observed

```text
PASS axioms
FAIL negative-drop-unit: accepted
FAIL negative-add-unit: accepted
FAIL negative-flip-kind: accepted
REJECT drop-target: targetUnits names aprintf, which target.tsv does not admit
PASS negative-drop-target
REJECT drop-scope: scope nss-atomics has 0 rows, expected exactly one
PASS negative-drop-scope
2 passed, 3 failed
FAIL mode negative
```

exit 1. The decisive row is `FAIL negative-drop-unit: accepted`: the permissive
detector accepts the dropped closure unit, so the control that exists to fail
when the closure comparison is inert fails instead. The other two rows still
reject because they run different detectors (`missingFailures` and
`requiredFailures`), so the permissive detector is confined to the closure-unit
comparison. On the delivered tree the same invocation prints the five
`REJECT` lines, the five `PASS negative-<control>` lines, `5 passed, 0 failed`
and `PASS mode negative`.

Mutations: each of the five controls mutates exactly one datum — drop a `tu`
row from `closure.tsv`, append a synthetic `tu` row, rewrite a `tu` row's kind
to `library`, drop an admitted `tu` row from `target.tsv`, drop the
`nss-atomics` `scope` row. At this revision the five rows are
`PASS negative-drop-unit`, `PASS negative-add-unit`, `PASS negative-flip-kind`,
`PASS negative-drop-target` and `PASS negative-drop-scope`; the two rejection
details recorded here are `REJECT drop-target: targetUnits names aprintf, which
target.tsv does not admit` and `REJECT drop-scope: scope nss-atomics has 0
rows, expected exactly one`, and each other control prints the detail its own
detector reports. The unmutated tables are the affirmative control.

### A8 — the page record

**Actor.** A developer running the page rows from the repository root.

**External boundary.** The process boundary of

```sh
bash tests/newuidmap/refinement/admission/run.sh --docs
```

The observables are the command's exit status and its stdout. The mode builds
the gate's modules, runs the axiom census, then reads the admission page named
by the front end.

**Inputs.**

| path | role |
| --- | --- |
| `docs/planning/newuidmap-refinement-admission.md` | the admission page; its `## 14.` section is the record |
| `tests/newuidmap/refinement/admission/AdmitRun.lean` | the page rows: `sectionIndex`, the section body and `requiredTokens` |
| `tests/newuidmap/refinement/admission/run.sh` | the front end that names the page and prints `PASS mode docs` |

**Observable outcome.** The command exits 0 and stdout is

```text
PASS axioms
PASS docs-page
PASS docs-tokens
2 passed, 0 failed
PASS mode docs
```

The rows assert:

1. **docs-page** — the page has a `## 13.` section, a `## 14.` section, and
   `## 14.` follows `## 13.`. A missing section fails with `the page has no
   "## 13." section` or `the page has no "## 14." section`; the wrong order
   fails with `"## 14." does not follow "## 13."`.
2. **docs-tokens** — the body of `## 14.` (the lines after its heading up to
   the next line starting `## `) contains every token in
   `AdmitRun.requiredTokens`: `R4`, `closure.tsv`, `target.tsv`,
   `system-layouts.tsv`, `shim-nss.sh`, `PASS`, `FAIL`, `--import`, `nss`,
   `off-profile`, `no admitted unit is missing`, `link-time initialization`,
   `PredefinedExpr`, `RecoveryExpr`, `typeof`, `adaptArgs`, `errnoPointer`,
   `invalidPointer` and `R5`. Every missing token is named, so a partially
   written section says which tokens it still lacks.

A failed row prints `FAIL <row>: <detail>` and the run exits 1.

**Focused command.** The boundary command above, from the repository root. It
needs Lean, the built library and bash; the page is the only input read at
check time.

**Mock shape.** None. The page is one committed text file and the rows read it
directly.

**Non-vacuity.** On the tree of `e5c79cb`, whose page has no `## 14.`
section, the same command observed

```text
PASS axioms
FAIL docs-page: the page has no "## 14." section
FAIL docs-tokens: missing token R4; missing token closure.tsv; missing token target.tsv; missing token system-layouts.tsv; missing token shim-nss.sh; missing token PASS; missing token FAIL; missing token --import; missing token nss; missing token off-profile; missing token no admitted unit is missing; missing token link-time initialization; missing token PredefinedExpr; missing token RecoveryExpr; missing token typeof; missing token adaptArgs; missing token errnoPointer; missing token invalidPointer; missing token R5
0 passed, 2 failed
FAIL mode docs
```

exit 1. Both rows reach their own assertion: the section is absent, so
`docs-page` fails, and the empty body makes every required token missing, so
`docs-tokens` names all nineteen.

Mutations: remove one required token from the `## 14.` body and only
`docs-tokens` fails, naming that token; remove the `## 14.` heading and both
rows fail; restore the text and the green above returns. The page with its
`## 14.` section is the affirmative control.
