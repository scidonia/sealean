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
PASS type nss: functions=13 globals=0 expressions=372 statements=194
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
