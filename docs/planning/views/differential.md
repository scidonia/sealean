# Shared compiler differential harness and coverage

This page records the shared compiler differential harness under
`experiments/compare/`, the 31-row shared C corpus it compiles and runs under
pinned gcc and clang, the Lean source-evaluator comparison with the closed
divergence vocabulary, and the kernel-checked coverage map in
`Compare.Shared.Coverage` (interface **SHARED-COVERAGE**).

The harness belongs to the differential harness and coverage item of the
[comparison roadmap](../ROADMAP.md). It consumes the frozen shared foundation
recorded in [the shared statements page](statements.md), runs inside the
isolated Lake package recorded in [the comparison package
record](package.md), and shares the admitted C fragment boundary documented in
[C admitted-subset coverage and boundary](../c-coverage.md) and
[the comparison C fixtures](../../../experiments/compare/c/README.md). The
implemented sources are
[`Coverage.lean`](../../../experiments/compare/Compare/Shared/Coverage.lean),
[`Differential.lean`](../../../experiments/compare/Compare/Shared/Differential.lean),
[`differential.sh`](../../../experiments/compare/scripts/differential.sh),
[`rows.tsv`](../../../experiments/compare/c/differential/rows.tsv),
[`driver.c`](../../../experiments/compare/c/differential/driver.c),
[`runner.lean`](../../../experiments/compare/c/differential/runner.lean), and
the 31 C units under
[`experiments/compare/c/differential/cases/`](../../../experiments/compare/c/differential/cases/).

## 1. Purpose, scope and trust boundaries

### Purpose and compared axes

The harness compiles and executes one finite shared C corpus with pinned gcc
and clang, runs the same C bytes through the Lean source evaluator
(`Sealean.C.Source`) with a runtime translation and fuel-bounded evaluation,
and compares the two observations on three axes:

- **normal returns:** the returned `u32` value and the canonical bytes of every
  manifest-owned block after return;
- **observed owned-memory effects:** the declared manifest blocks in ascending
  id order, including unchanged sentinel blocks, formatted as
  `b<id>=<UPPERCASE HEX BYTES>` joined by `,` or `-` when there are no blocks;
- **fault classes:** the Lean `Fault` constructor against a trapped compiler
  signal class (SIGSEGV at a null address, SIGSEGV at another address, or
  SIGFPE), or a Lean fault against a compiler return, classified by the closed
  vocabulary in `Compare.Shared.Differential`.

The comparison outcomes are one of seven closed divergence tokens; there is no
external or free-form divergence label. A positive control passes with
`31 passed, 0 failed`, and a negative mutation control changes one line in a
throwaway copy of `ret_add.c` and requires `ret-add` to fail with
`return-value-mismatch` on both compilers.

### Scope and trust boundaries

The corpus and coverage are finite and explicit. Nothing here is a compiler,
lowering, ABI, linker, machine or C-source-fidelity theorem. Specifically:

- The frontend (`Sealean.C.Source.Candidate`, `importCandidate`,
  `checkProgram`, `shippedRegistry`) is trusted to parse, translate and check
  each C unit. `Differential.lean` declares one elaboration-time
  `candidateProgram` per row, which emits a reducible `Program` plus
  kernel-checked `<Name>_check` and `<Name>_typed` theorems. `runner.lean`
  translates the repository C bytes again at runtime with `importCandidate`;
  it never references the emitted `Program` constants.
- Compiled execution by external gcc and clang is a separate boundary. The
  harness observes the compiled program's return, declared block bytes and
  trapped signal class on the pinned machine and toolchain; it proves no
  compiler, ABI, lowering or source-fidelity correspondence.
- The closed vocabulary, classifier, row table and coverage maps are
  kernel-checked in `Compare.Shared.Differential` and
  `Compare.Shared.Coverage`. Every theorem prints axioms only within
  `{propext, Classical.choice, Quot.sound}`, with no `sorryAx` and no
  `sorry`/`admit`/`native_decide`/`axiom` in the owned Lean, script, driver,
  runner or corpus files.
- The observed compiler behavior is not uniform C semantics. Normal rows and
  trapped fault rows have deterministic observed observations; some fault rows
  are undefined, unspecified or implementation-defined C behavior. When the
  Lean side faults, `classify` reports `lean-fault-compiler-return` and does
  not compare the compiler's returned value or memory. An unclassified or
  malformed compiler observation yields
  `compiler-observation-unclassified` and a failing row, never a silent pass.
- Limits of the finite corpus: no `malloc`/`free`/`calloc`/`realloc` rows
  (they need `ExternRegistry` and have no computable registry-aware runner);
  no `declCell`, `memcmp` or `bswap32` rows (the frontend never emits them);
  no C headers or preprocessor expansion; only the manifest blocks are
  observed; the compiler signal model distinguishes only three trapped classes
  (`segv-null`, `segv-other`, `sigfpe`); six `Fault` constructors are
  unreachable from admitted C source and carry extension obligations; seven
  source-syntax constructors are uncovered and one (`STy.struct`) is covered
  only through an incomplete tag parameter; the harness defines no CTT or Iris
  arm obligation and no `Compare.Shared` aggregate import change.

### Contrast with existing repository tooling

The repository already has separate differential and coverage scripts with
different boundaries; this harness does not edit them and does not duplicate
their checks:

- `tools/parser_differential.sh` — parser vendor/refusal differential against
  a C2 runtime.
- `tests/newuidmap/conversion/differential.sh` — C-versus-Lean row
  differential against a pinned shadow-utils tree.
- `tools/wal_native.sh` — WAL native/reference source-pin check.
- `tests/checks/abi.sh` — native ABI smoke with a `--negative` mutation of
  `c/json_parser.c`.
- `tools/oracle_differential.sh` — Cerberus/native Sanitizer/SeaLean
  SQLite-btree row differential with `--negative` and a triage registry.
- `tests/coverage-c/check.sh` — frontend/source coverage driver.

None compiles a shared `experiments/compare/c/` corpus with both pinned gcc
and clang and compares each row against the Lean source evaluator under the
closed divergence vocabulary, nor maps the admitted source syntax and `Fault`
constructors with corpus-row links and excluded-form obligations. The existing
Clang/AST admission ladder in `Sealean/C/Source/Admission/Coverage.lean` is a
different interface over `TExpr`/`TStmt` construct kinds and is unchanged;
`Compare.Shared.Coverage` aligns excluded-form vocabulary with
`docs/planning/c-coverage.md` §4 by name and obligation without redefining or
editing the ladder.

## 2. Pinned toolchain, invocations and script behavior

### Pinned versions, machine and flags

The harness checks the toolchain before doing any work and exits 2 on a
missing command, version mismatch, machine mismatch or malformed manifest. The
pinned environment is Lean 4.35.0, Lake 5.0.0, `gcc (GCC) 16.2.0`, `clang
version 21.1.8` on `x86_64-unknown-linux-gnu`.

Both compilers are invoked with the exact flag order:

```text
-std=c11 -O0 -fwrapv -fno-strict-aliasing -fno-builtin -Wno-cpp
```

- `-std=c11`: C11 language mode for the self-contained corpus units.
- `-O0`: no optimization, so every source load, store, shift and division in
  the corpus is executed as written.
- `-fwrapv`: signed integer overflow wraps deterministically, pinning the
  `fault-signedoverflow` row to the observed wrap behavior.
- `-fno-strict-aliasing`: no type-based alias assumptions across the corpus
  pointer casts.
- `-fno-builtin`: prevents builtin substitution, so the `call-memcpy` row
  calls the real libc `memcpy`.
- `-Wno-cpp`: suppresses the unrelated `_FORTIFY_SOURCE` warning emitted by
  the driver's standard headers.
- No sanitizer profile is enabled; the observed traps and returns are the
  plain pinned-flags behavior.

Before the build the script prints these exact record lines:

```text
pinned gcc: gcc (GCC) 16.2.0
pinned gcc machine: x86_64-unknown-linux-gnu
pinned gcc flags: -std=c11 -O0 -fwrapv -fno-strict-aliasing -fno-builtin -Wno-cpp
pinned clang: clang version 21.1.8
pinned clang triple: x86_64-unknown-linux-gnu
pinned clang flags: -std=c11 -O0 -fwrapv -fno-strict-aliasing -fno-builtin -Wno-cpp
```

The checks are exact: the first line of `gcc --version` must contain
`gcc (GCC) 16.2.0`; `gcc -dumpmachine` must equal
`x86_64-unknown-linux-gnu`; the first line of `clang --version` must contain
`clang version 21.1.8`; `clang --print-target-triple` must equal
`x86_64-unknown-linux-gnu`.

### Compiler and Lean invocations

For each of the 31 manifest rows, the script compiles the generic driver and
the row's case file together with both compilers into a temporary directory:

```text
gcc   -std=c11 -O0 -fwrapv -fno-strict-aliasing -fno-builtin -Wno-cpp driver.c <case>.c -o <temp>/gcc/<row>
clang -std=c11 -O0 -fwrapv -fno-strict-aliasing -fno-builtin -Wno-cpp driver.c <case>.c -o <temp>/clang/<row>
```

The script first builds `Compare.Shared.Coverage` and
`Compare.Shared.Differential` from the package directory with `lake build`
(output captured in a temporary log), then compiles and runs each row with
both compilers into temporary per-compiler directories. The runner is invoked
by the script from the package directory with `lake env lean --run
c/differential/runner.lean --corpus-dir DIR --manifest FILE --obs FILE`,
using the repository corpus and manifest and the temporary observation file.
The runner does not reference emitted candidate `Program` constants and never
uses `#eval repr` on one.

A row compile failure is not skipped: it yields `FAIL <row>: gcc build failed`,
`FAIL <row>: clang build failed`, or both details, and counts as a failed row.
A row process whose stdout is missing, malformed or outside the driver schema
is classified `unclassified`, which yields
`compiler-observation-unclassified` and a failing row when compared with the
manifest expectation.

### Script modes, output lines and exit codes

| Mode | Behavior |
| --- | --- |
| no argument (default) or `--run` | Runs the positive control over the repository corpus and manifest: checks pins, builds Lean modules, compiles and runs all 31 rows with gcc and clang, runs the Lean runtime runner, prints the pinned record lines, one `ROW` line per row in manifest order, one `PASS`/`FAIL` line per row, and the summary; exits 0 iff every row passed, 1 if any row failed, 2 on setup/usage/build/manifest/runner error. |
| `--negative` | First runs the positive control and requires exit 0. Then copies the corpus to a throwaway directory, requires exactly one occurrence of `  return a[0] + n;` in the throwaway `ret_add.c`, replaces it with `  return a[0] + n + 1;`, verifies exactly one new line and zero old lines remain, compiles and observes the compiler side from the mutated throwaway copy while `runner.lean` reads the unmutated repository corpus, and requires the mutated run to fail at `ret-add` with `return-value-mismatch` on both compilers. Prints the mutated `ROW`/`PASS`/`FAIL` lines and summary, then the final line, and exits 0 only if all conditions hold (1 if the mutated run did not fail as required, 2 on setup error). The repository `ret_add.c` is never changed. |
| `--help` | Prints the usage summary naming `--run`, `--negative` and `--help` and the pinned-toolchain and exit-code note; exits 0. |

Any unknown argument or extra argument prints usage to stderr and exits 2.
Exit statuses are therefore:

| Exit | Meaning |
| --- | --- |
| 0 | Every row passed (and, with `--negative`, the mutated `ret-add` row failed as required); `--help` also exits 0. |
| 1 | At least one row failed, or `--negative` did not fail at the recorded row with the required observations and summary. |
| 2 | Usage error, missing `gcc`/`clang`/`lake`, version/machine pin mismatch, missing driver/manifest/runner/corpus, malformed manifest, Lean build failure, runner error or malformed runner/row output. |

The exact per-row and summary output lines are:

```text
ROW <id> LEAN=<LeanObservation.token> GCC=<CompilerObservation.token> CLANG=<CompilerObservation.token> VERDICT_GCC=<DivergenceKind.token> VERDICT_CLANG=<DivergenceKind.token>
PASS <id>
FAIL <id>: <detail>
<N> passed, <M> failed
```

`FAIL` details are `gcc=<token> expected=<expected>; clang=<token> expected=<expected>`
for a verdict mismatch, or `gcc build failed`, `clang build failed`, or
`gcc build failed; clang build failed` for compilation failures. The script
also verifies the manifest's row set/order against the runner's emitted
`ROW` lines and rejects malformed or out-of-order runner output with exit 2.

### Positive and negative controls

The positive control on the unmutated repository corpus prints 31 `ROW` lines
in manifest order, 31 `PASS` lines, no `FAIL` lines, the summary
`31 passed, 0 failed`, and exits 0. The 20 normal rows have identical exact
`LEAN`, `GCC` and `CLANG` return/memory tokens; the 11 fault rows cover all 10
`Fault` constructors reachable from admitted C source, with the three trapped
rows `agree` and the eight fault-return rows `lean-fault-compiler-return`.

The negative control mutates exactly this line in the throwaway copy of
`ret_add.c`:

```c
  return a[0] + n;
```

to:

```c
  return a[0] + n + 1;
```

The mutated run produces the `ROW ret-add` line with
`LEAN=ret:7:b1=03000000,b2=05000000`, `GCC=ret:8:b1=03000000,b2=05000000`,
`CLANG=ret:8:b1=03000000,b2=05000000`,
`VERDICT_GCC=return-value-mismatch` and
`VERDICT_CLANG=return-value-mismatch`; the exact failure line
`FAIL ret-add: gcc=return-value-mismatch expected=agree; clang=return-value-mismatch expected=agree`;
the summary `30 passed, 1 failed`; and the final line
`negative control: ret-add failed as expected`. It exits 0, and the
repository `ret_add.c` remains unchanged.

### Writes and temporary state

The script creates one temporary directory with `mktemp -d` under `TMPDIR`
(or the system temporary directory), removes it on exit via an `EXIT` trap,
and writes only within that directory: the Lean build log, per-compiler
temporary binaries/build logs/output/error files, the observation file, and
the throwaway mutated corpus copy. `lake build` writes only gitignored
`experiments/compare/.lake` build artifacts. The script writes no corpus,
manifest, driver, runner, Lean source or documentation file, and performs no
network access.

## 3. Manifest, driver and runner protocol

### Manifest `rows.tsv`

[`experiments/compare/c/differential/rows.tsv`](../../../experiments/compare/c/differential/rows.tsv)
is the single source of row inputs and expected verdicts. It has 31
tab-separated lines in manifest order and no header line, with six columns:

1. `row`: row id, matching `^[a-z0-9-]+$` and unique in the manifest.
2. `file`: case file name under `cases/`, matching `^[a-z0-9_]+\.c$`.
3. `blocks`: `-` for no blocks, or comma-separated block entries in strictly
   ascending id order with grammar `id:size:perm:HEX`.
4. `n`: decimal `u32` argument in `0..4294967295`.
5. `expect_gcc`: expected `DivergenceKind.token` for gcc.
6. `expect_clang`: expected `DivergenceKind.token` for clang.

Block grammar details: `id` and `size` are nonzero decimal integers; `perm` is
`rw` or `ro`; `HEX` is uppercase hexadecimal (`0-9A-F`) of exactly `2 * size`
characters (two characters per byte); ids are strictly ascending. Only one
`ro` block is permitted and it must be exactly `1:4:ro:07000000`, which maps to
the driver's pinned `static const uint32_t ro[1] = {7}`. All row ids, files,
blocks, `n` values and expected tokens in `rows.tsv` must equal
`Compare.rows` exactly; the script validates the syntax and 31-row count, and
`runner.lean` validates full equality with `Compare.rows` (ids, files, blocks,
`n`, `expectGcc`, `expectClang`) and exits 2 on any mismatch or malformed line,
including the error line `manifest does not match Compare.rows`.

### Driver `driver.c`

[`driver.c`](../../../experiments/compare/c/differential/driver.c) is a
generic driver compiled and linked once per row and per compiler with the
row's case file and the prototype:

```c
uint32_t run(uint32_t *a, uint32_t *b, uint32_t n);
```

Its command line is:

```text
driver --row ID --n N --blocks SPEC
```

It parses the block specification (`-` or comma-separated
`id:size:perm:HEX`), allocates every `rw` block with `malloc`, initializes its
bytes from `HEX`, and uses the pinned aligned `static const uint32_t ro[1] =
{7}` for the single `ro` block (requiring `1:4:ro:07000000`, with setup error
otherwise). The driver allows up to 8 blocks (`MAX_BLOCKS`) and block sizes up
to 4096 bytes. Block 1 and block 2 pointers are passed as `a` and `b` to
`run`; an absent block passes `NULL`. `n` is parsed as a `u32`.

Around the call the driver installs `SA_SIGINFO` handlers for `SIGSEGV`,
`SIGFPE`, `SIGBUS` and `SIGILL` using `sigsetjmp`/`siglongjmp`. On a trapped
signal it prints and exits:

```text
ROW <id> KIND=signal SIG=<n> ADDR=0x<hex>
```

with exit status `128 + signal`. On a normal return it prints and exits 0:

```text
ROW <id> KIND=return VALUE=<u32> MEM=<canonical memory>
```

A setup error prints `driver: <message>` to stderr, prints no observation
line and exits 2. Canonical memory is the manifest blocks in ascending id
order as `b<id>=<UPPERCASE HEX BYTES>`, joined by `,`, or `-` when there are no
blocks; `runner.lean` uses the same format.

The script classifies a single driver output line as follows: `KIND=return`
with status 0 and a valid `VALUE` and `MEM` yields `ret:<value>:<mem>`;
`KIND=signal` requires status `128 + SIG` and yields `trapped:segv-null` for
`SIG=11` with `ADDR` below `4096`, `trapped:segv-other` for `SIG=11` with
`ADDR` at or above `4096`, and `trapped:sigfpe` for `SIG=8`. Any other
signal, missing/malformed line, non-zero status mismatch or unknown field
yields `unclassified`.

### Runner `runner.lean`

[`runner.lean`](../../../experiments/compare/c/differential/runner.lean) is
run from the package directory as:

```text
lake env lean --run c/differential/runner.lean --corpus-dir DIR --manifest FILE --obs FILE
```

It imports `Compare.Shared.Differential` for the vocabulary, rows and
`classify`, and `Sealean.C.Source.Candidate`, `Sealean.C.Source.Exec` and
`Sealean.C.Source.SourceRun` for runtime translation and evaluation. It parses
the manifest into `Compare.RowSpec` values and requires exact equality with
`Compare.rows`; any malformed line or mismatch prints an error and exits 2.
It reads the observation file, one tab-separated line per manifest row:

```text
<row>\t<gcc token>\t<clang token>
```

and requires the observation row sequence to equal `rows.map (·.id)` (exit 2
otherwise). Each token is parsed as a `CompilerObservation.token`:
`unclassified`; `trapped:segv-null`, `trapped:segv-other` or `trapped:sigfpe`
(a `trapped:` token whose suffix is exactly one of those three); or
`ret:<nat>:<canonical memory>`, a `ret:` token with a decimal `nat` followed
by `:` and a memory string (a `ret:<nat>` with no further colon takes an
empty memory string, and later colon-separated text stays in the memory
string). Any other spelling parses to `.unclassified`.

For each row in `rows` order the runner reads `<corpus-dir>/<file>`, calls
`importCandidate shippedRegistry "run" ([.ptr .u32, .ptr .u32, .u32], .u32)`
on the C bytes at runtime, requires `checkProgram p = true` and a `run`
lookup, builds the manifest blocks as `Alloc`s (size, bytes as `MemVal.byte`,
writable permission from `rw`/`ro`, `next = maxId + 1`), builds the arguments
`[block1 pointer or null pointer, block2 pointer or null pointer, .int n]`,
and constructs `initState f p args m`. It searches `sRunFun` with fuel
`k + 1` for `k` in `0..4095` (finite bound 4096) and takes the first terminal
outcome (`.ret` or `.fault`). A returned value is observed only when it is a
nonnegative `.int`; memory bytes are observed only when every manifest block
byte is defined within its block size. A terminal `.fault` yields
`.faulted fl`; no terminal outcome within 4096 steps, a non-nat return or an
unreadable/undefined block byte yields `.unclassified`. Candidate refusal,
`checkProgram` failure, missing entry, invalid block specification, manifest
error or observation error is a runner error with exit 2.

The runner emits one line per row:

```text
ROW <id> LEAN=<LeanObservation.token> GCC=<CompilerObservation.token> CLANG=<CompilerObservation.token> VERDICT_GCC=<DivergenceKind.token> VERDICT_CLANG=<DivergenceKind.token>
```

The script prints those lines and compares each verdict token with the
manifest expectation. An all-unclassified observation file still produces 31
`ROW` lines, each with `VERDICT_GCC=compiler-observation-unclassified` and
`VERDICT_CLANG=compiler-observation-unclassified`, and therefore 31 failing
rows in the script rather than a silent pass.

### Corpus rows

All 31 rows use the uniform entry `uint32_t run(uint32_t *a, uint32_t *b, uint32_t n)`
and the Lean signature `([.ptr .u32, .ptr .u32, .u32], .u32)`. The table
records the manifest inputs and observed positive-control observations in
manifest order. `MEM` is the canonical memory string; `-` means no blocks.
For the 20 normal rows, the `LEAN`, `GCC` and `CLANG` observations are
identical; the table records the observed token in all three observation
columns. The observed positive control has `31 passed, 0 failed`.

| # | row | file | blocks | n | LEAN observation | GCC observation | CLANG observation | category | expected GCC / CLANG |
| ---: | --- | --- | --- | ---: | --- | --- | --- | --- | --- |
| 1 | `ret-add` | `ret_add.c` | `1:4:rw:03000000,2:4:rw:05000000` | 4 | `ret:7:b1=03000000,b2=05000000` | `ret:7:b1=03000000,b2=05000000` | `ret:7:b1=03000000,b2=05000000` | normal return + unchanged memory | `agree` / `agree` |
| 2 | `mem-store` | `mem_store.c` | `1:4:rw:0A000000,2:4:rw:05000000` | 5 | `ret:15:b1=0F000000,b2=05000000` | `ret:15:b1=0F000000,b2=05000000` | `ret:15:b1=0F000000,b2=05000000` | normal return + memory effect (`b1` `0A000000` → `0F000000`, sentinel `b2` unchanged) | `agree` / `agree` |
| 3 | `arith-ops` | `arith_ops.c` | `1:4:rw:0A000000,2:4:rw:04000000` | 2 | `ret:2:b1=0A000000,b2=04000000` | `ret:2:b1=0A000000,b2=04000000` | `ret:2:b1=0A000000,b2=04000000` | normal return + unchanged memory | `agree` / `agree` |
| 4 | `arith-shift` | `arith_shift.c` | `-` | 2 | `ret:36:-` | `ret:36:-` | `ret:36:-` | normal return, no blocks | `agree` / `agree` |
| 5 | `cmp-ops` | `cmp_ops.c` | `1:4:rw:04000000` | 4 | `ret:3:b1=04000000` | `ret:3:b1=04000000` | `ret:3:b1=04000000` | normal return + unchanged memory | `agree` / `agree` |
| 6 | `logic-ops` | `logic_ops.c` | `1:4:rw:05000000` | 2 | `ret:1:b1=05000000` | `ret:1:b1=05000000` | `ret:1:b1=05000000` | normal return + unchanged memory | `agree` / `agree` |
| 7 | `cond-expr` | `cond_expr.c` | `1:4:rw:07000000,2:4:rw:09000000` | 2 | `ret:7:b1=07000000,b2=09000000` | `ret:7:b1=07000000,b2=09000000` | `ret:7:b1=07000000,b2=09000000` | normal return + unchanged memory | `agree` / `agree` |
| 8 | `un-ops` | `un_ops.c` | `1:4:rw:05000000` | 0 | `ret:4294967292:b1=05000000` | `ret:4294967292:b1=05000000` | `ret:4294967292:b1=05000000` | normal return + unchanged memory | `agree` / `agree` |
| 9 | `cast-expr` | `cast_expr.c` | `1:4:rw:05000000` | 300 | `ret:49:b1=05000000` | `ret:49:b1=05000000` | `ret:49:b1=05000000` | normal return + unchanged memory | `agree` / `agree` |
| 10 | `hex-expr` | `hex_expr.c` | `-` | 0 | `ret:256:-` | `ret:256:-` | `ret:256:-` | normal return, no blocks | `agree` / `agree` |
| 11 | `long-arith` | `long_arith.c` | `-` | 7 | `ret:21:-` | `ret:21:-` | `ret:21:-` | normal return, no blocks | `agree` / `agree` |
| 12 | `addr-index` | `addr_index.c` | `-` | 0 | `ret:4:-` | `ret:4:-` | `ret:4:-` | normal return, no blocks | `agree` / `agree` |
| 13 | `array-partial` | `array_partial.c` | `-` | 0 | `ret:7:-` | `ret:7:-` | `ret:7:-` | normal return, no blocks | `agree` / `agree` |
| 14 | `stmt-if` | `stmt_if.c` | `-` | 2 | `ret:6:-` | `ret:6:-` | `ret:6:-` | normal return, no blocks | `agree` / `agree` |
| 15 | `stmt-loop` | `stmt_loop.c` | `1:4:rw:02000000` | 3 | `ret:6:b1=02000000` | `ret:6:b1=02000000` | `ret:6:b1=02000000` | normal return + unchanged memory | `agree` / `agree` |
| 16 | `stmt-skip` | `stmt_skip.c` | `-` | 0 | `ret:1:-` | `ret:1:-` | `ret:1:-` | normal return, no blocks | `agree` / `agree` |
| 17 | `call-helper` | `call_helper.c` | `-` | 5 | `ret:6:-` | `ret:6:-` | `ret:6:-` | normal return, no blocks | `agree` / `agree` |
| 18 | `call-memcpy` | `call_memcpy.c` | `1:4:rw:01000000,2:4:rw:09000000` | 4 | `ret:9:b1=09000000,b2=09000000` | `ret:9:b1=09000000,b2=09000000` | `ret:9:b1=09000000,b2=09000000` | normal return + memory effect (`b1` `01000000` → `09000000`, sentinel `b2` unchanged) | `agree` / `agree` |
| 19 | `struct-tag-param` | `struct_tag_param.c` | `-` | 13 | `ret:13:-` | `ret:13:-` | `ret:13:-` | normal return, no blocks | `agree` / `agree` |
| 20 | `expr-sizeof` | `expr_sizeof.c` | `-` | 0 | `ret:16:-` | `ret:16:-` | `ret:16:-` | normal return, no blocks | `agree` / `agree` |
| 21 | `fault-undefined-value` | `fault_undefined_value.c` | `-` | 0 | `fault:Fault.undefinedValue` | `ret:21845:-` | `ret:4156827033:-` | Lean fault vs compiler return; C undefined behavior (uninitialized scalar), observed values not compared | `lean-fault-compiler-return` / `lean-fault-compiler-return` |
| 22 | `fault-ptr-cmp` | `fault_ptr_cmp.c` | `1:4:rw:01000000,2:4:rw:02000000` | 0 | `fault:Fault.undefinedValue` | `ret:1:b1=01000000,b2=02000000` | `ret:1:b1=01000000,b2=02000000` | Lean fault vs compiler return; implementation-defined pointer ordering across disjoint blocks, observed return not compared | `lean-fault-compiler-return` / `lean-fault-compiler-return` |
| 23 | `fault-uninit-read` | `fault_uninit_read.c` | `-` | 0 | `fault:Fault.uninitializedRead` | `ret:0:-` | `ret:0:-` | Lean fault vs compiler return; uninitialized local array read is nondeterministic C behavior, observed return not compared | `lean-fault-compiler-return` / `lean-fault-compiler-return` |
| 24 | `fault-null-deref` | `fault_null_deref.c` | `-` | 0 | `fault:Fault.invalidPointer` | `trapped:segv-null` | `trapped:segv-null` | trapped signal class: SIGSEGV at null address (< 0x1000) | `agree` / `agree` |
| 25 | `fault-readonly` | `fault_readonly.c` | `1:4:ro:07000000` | 7 | `fault:Fault.readOnly` | `trapped:segv-other` | `trapped:segv-other` | trapped signal class: SIGSEGV at nonzero address (write to static const `ro`) | `agree` / `agree` |
| 26 | `fault-divzero` | `fault_divzero.c` | `-` | 3 | `fault:Fault.divisionByZero` | `trapped:sigfpe` | `trapped:sigfpe` | trapped signal class: SIGFPE | `agree` / `agree` |
| 27 | `fault-signedoverflow` | `fault_signedoverflow.c` | `-` | 0 | `fault:Fault.signedOverflow` | `ret:2147483648:-` | `ret:2147483648:-` | Lean fault vs compiler return; signed overflow wraps deterministically under `-fwrapv`, C undefined behavior otherwise, observed return not compared | `lean-fault-compiler-return` / `lean-fault-compiler-return` |
| 28 | `fault-invalidshift` | `fault_invalidshift.c` | `-` | 32 | `fault:Fault.invalidShift` | `ret:8:-` | `ret:8:-` | Lean fault vs compiler return; runtime shift count 32 masked on x86, C undefined behavior, observed return not compared | `lean-fault-compiler-return` / `lean-fault-compiler-return` |
| 29 | `fault-misaligned` | `fault_misaligned.c` | `1:8:rw:0102030405060708` | 0 | `fault:Fault.misaligned` | `ret:84148994:b1=0102030405060708` | `ret:84148994:b1=0102030405060708` | Lean fault vs compiler return; x86 permits the unaligned load, C undefined/architecture-dependent, observed return not compared | `lean-fault-compiler-return` / `lean-fault-compiler-return` |
| 30 | `fault-oob` | `fault_oob.c` | `1:4:rw:01000000` | 0 | `fault:Fault.outOfBounds` | `ret:0:b1=01000000` | `ret:0:b1=01000000` | Lean fault vs compiler return; read past the 4-byte block is nondeterministic, observed return not compared | `lean-fault-compiler-return` / `lean-fault-compiler-return` |
| 31 | `fault-felloff` | `fault_felloff.c` | `-` | 0 | `fault:Fault.fellOffEnd` | `ret:0:-` | `ret:21845:-` | Lean fault vs compiler return; non-void fall-off is C undefined behavior, observed gcc 0 vs clang 21845 not compared | `lean-fault-compiler-return` / `lean-fault-compiler-return` |

The 20 normal rows cover normal returns and observed owned-memory effects,
including the changed-block cases `mem-store` and `call-memcpy` and the
unchanged sentinel checks across every block-bearing normal row. The 11 fault
rows cover all 10 reachable `Fault` constructors: `undefinedValue` (two rows:
`fault-undefined-value`, `fault-ptr-cmp`), `invalidPointer`,
`outOfBounds`, `misaligned`, `uninitializedRead`, `readOnly`,
`divisionByZero`, `signedOverflow`, `invalidShift`, `fellOffEnd`.

## 4. Closed divergence vocabulary and differential API

### Vocabulary types, tokens and classifier

`Compare.Shared.Differential` imports `Compare.Shared.Coverage`,
`Sealean.C.Source.Candidate` and `Sealean.Core.Basic`, sets
`set_option maxRecDepth 4000`, and declares the closed observation and
divergence types under `namespace Compare`, with kernel-checked token
functions:

```lean
inductive SignalKind where
  | segvNull | segvOther | sigfpe

def SignalKind.token : SignalKind → String
  | .segvNull => "segv-null"
  | .segvOther => "segv-other"
  | .sigfpe => "sigfpe"

inductive CompilerObservation where
  | returned (value : Nat) (mem : String)
  | trapped (signal : SignalKind)
  | unclassified

def CompilerObservation.token : CompilerObservation → String
  | .returned value mem => s!"ret:{value}:{mem}"
  | .trapped signal => s!"trapped:{signal.token}"
  | .unclassified => "unclassified"

inductive LeanObservation where
  | returned (value : Nat) (mem : String)
  | faulted (fault : Fault)
  | unclassified

def LeanObservation.token : LeanObservation → String
  | .returned value mem => s!"ret:{value}:{mem}"
  | .faulted fault => s!"fault:{faultName fault}"
  | .unclassified => "unclassified"

inductive DivergenceKind where
  | none | returnValueMismatch | memoryMismatch | faultClassMismatch
  | leanFaultCompilerReturn | leanReturnCompilerTrap | compilerObservationUnclassified

def DivergenceKind.token : DivergenceKind → String
  | .none => "agree"
  | .returnValueMismatch => "return-value-mismatch"
  | .memoryMismatch => "memory-mismatch"
  | .faultClassMismatch => "fault-class-mismatch"
  | .leanFaultCompilerReturn => "lean-fault-compiler-return"
  | .leanReturnCompilerTrap => "lean-return-compiler-trap"
  | .compilerObservationUnclassified => "compiler-observation-unclassified"

def allDivergenceTokens : List String :=
  [ "agree", "return-value-mismatch", "memory-mismatch",
    "fault-class-mismatch", "lean-fault-compiler-return",
    "lean-return-compiler-trap", "compiler-observation-unclassified" ]
```

The seven divergence tokens, in constructor order, are `agree`,
`return-value-mismatch`, `memory-mismatch`, `fault-class-mismatch`,
`lean-fault-compiler-return`, `lean-return-compiler-trap` and
`compiler-observation-unclassified`. The Lean fault token is
`fault:<faultName>` with `faultName` returning the constructor spelling
`Fault.<Ctor>` (for example `fault:Fault.undefinedValue`).

The trapped signal classes map to Lean fault classes through `trappedFault`:

| `SignalKind` | token | `trappedFault` |
| --- | --- | --- |
| `segvNull` | `segv-null` | `Fault.invalidPointer` |
| `segvOther` | `segv-other` | `Fault.readOnly` |
| `sigfpe` | `sigfpe` | `Fault.divisionByZero` |

`classify : LeanObservation → CompilerObservation → DivergenceKind` is total:

```lean
def classify : LeanObservation → CompilerObservation → DivergenceKind
  | .unclassified, _ => .compilerObservationUnclassified
  | _, .unclassified => .compilerObservationUnclassified
  | .returned lv lm, .returned cv cm =>
      if lv ≠ cv then .returnValueMismatch
      else if lm ≠ cm then .memoryMismatch
      else .none
  | .returned _ _, .trapped _ => .leanReturnCompilerTrap
  | .faulted _, .returned _ _ => .leanFaultCompilerReturn
  | .faulted lf, .trapped signal =>
      if lf = trappedFault signal then .none else .faultClassMismatch
```

The nine kernel-reduction `by rfl` examples cover six of the seven divergence outcomes; `.faultClassMismatch` is defined by the classifier's final equality branch:

| Lean observation | compiler observation | `classify` result |
| --- | --- | --- |
| `.returned 7 ""` | `.returned 7 ""` | `.none` |
| `.returned 7 ""` | `.returned 8 ""` | `.returnValueMismatch` |
| `.returned 7 "b1=03000000"` | `.returned 7 "b1=04000000"` | `.memoryMismatch` |
| `.faulted .divisionByZero` | `.trapped .sigfpe` | `.none` |
| `.faulted .invalidPointer` | `.trapped .segvNull` | `.none` |
| `.faulted .readOnly` | `.trapped .segvOther` | `.none` |
| `.faulted .signedOverflow` | `.returned 2147483647 ""` | `.leanFaultCompilerReturn` |
| `.returned 1 ""` | `.trapped .sigfpe` | `.leanReturnCompilerTrap` |
| `.unclassified` | `.returned 1 ""` | `.compilerObservationUnclassified` |

The total/case/nodup theorems are `signalKind_cases : s = .segvNull ∨ s = .segvOther ∨ s = .sigfpe`,
`signalKind_token_nodup : ([.segvNull, .segvOther, .sigfpe].map SignalKind.token).Nodup`,
`compilerObservation_cases : (∃ v m, o = .returned v m) ∨ (∃ s, o = .trapped s) ∨ o = .unclassified`,
`leanObservation_cases : (∃ v m, o = .returned v m) ∨ (∃ f, o = .faulted f) ∨ o = .unclassified`,
`divergenceKind_cases : k = .none ∨ k = .returnValueMismatch ∨ k = .memoryMismatch ∨ k = .faultClassMismatch ∨ k = .leanFaultCompilerReturn ∨ k = .leanReturnCompilerTrap ∨ k = .compilerObservationUnclassified`,
`divergenceKind_token_nodup : allDivergenceTokens.Nodup`, and
`classify_total : ∀ (l : LeanObservation) (c : CompilerObservation), ∃ k : DivergenceKind, classify l c = k`
with proof term `⟨classify l c, rfl⟩`.

### Row structures, manifest matching and admissions

The row vocabulary in `Compare.Shared.Differential` is:

```lean
structure BlockSpec where
  id : Nat
  size : Nat
  writable : Bool
  hex : String
deriving Repr, DecidableEq, BEq

structure RowSpec where
  id : String
  file : String
  blocks : List BlockSpec
  n : Nat
  expectGcc : String
  expectClang : String
deriving Repr, DecidableEq, BEq

def rows : List RowSpec
```

`rows` has 31 entries in manifest order, matching `allCorpusRowIds` exactly.
The kernel-checked row theorems are:

- `rows_match_coverage_row_ids : rows.map (·.id) = allCorpusRowIds`
- `rows_ids_nodup : (rows.map (·.id)).Nodup`
- `rows_expect_tokens_valid : rows.all (fun r => [r.expectGcc, r.expectClang].all (fun t => allDivergenceTokens.contains t)) = true`
- `rowHasDeclaration : String → Bool`, true for the 31 declared row ids
- `rows_all_declared : rows.all (fun r => rowHasDeclaration r.id) = true`

The module also declares one `candidateProgram` per corpus row with entry
`"run"` and uniform signature `([.ptr .u32, .ptr .u32, .u32], .u32)`, reading
`include_str "../../c/differential/cases/<file>"`:

| row id | candidateProgram | case file |
| --- | --- | --- |
| `ret-add` | `RetAdd` | `ret_add.c` |
| `mem-store` | `MemStore` | `mem_store.c` |
| `arith-ops` | `ArithOps` | `arith_ops.c` |
| `arith-shift` | `ArithShift` | `arith_shift.c` |
| `cmp-ops` | `CmpOps` | `cmp_ops.c` |
| `logic-ops` | `LogicOps` | `logic_ops.c` |
| `cond-expr` | `CondExpr` | `cond_expr.c` |
| `un-ops` | `UnOps` | `un_ops.c` |
| `cast-expr` | `CastExpr` | `cast_expr.c` |
| `hex-expr` | `HexExpr` | `hex_expr.c` |
| `long-arith` | `LongArith` | `long_arith.c` |
| `addr-index` | `AddrIndex` | `addr_index.c` |
| `array-partial` | `ArrayPartial` | `array_partial.c` |
| `stmt-if` | `StmtIf` | `stmt_if.c` |
| `stmt-loop` | `StmtLoop` | `stmt_loop.c` |
| `stmt-skip` | `StmtSkip` | `stmt_skip.c` |
| `call-helper` | `CallHelper` | `call_helper.c` |
| `call-memcpy` | `CallMemcpy` | `call_memcpy.c` |
| `struct-tag-param` | `StructTagParam` | `struct_tag_param.c` |
| `expr-sizeof` | `ExprSizeof` | `expr_sizeof.c` |
| `fault-undefined-value` | `FaultUndefinedValue` | `fault_undefined_value.c` |
| `fault-ptr-cmp` | `FaultPtrCmp` | `fault_ptr_cmp.c` |
| `fault-uninit-read` | `FaultUninitRead` | `fault_uninit_read.c` |
| `fault-null-deref` | `FaultNullDeref` | `fault_null_deref.c` |
| `fault-readonly` | `FaultReadonly` | `fault_readonly.c` |
| `fault-divzero` | `FaultDivzero` | `fault_divzero.c` |
| `fault-signedoverflow` | `FaultSignedoverflow` | `fault_signedoverflow.c` |
| `fault-invalidshift` | `FaultInvalidshift` | `fault_invalidshift.c` |
| `fault-misaligned` | `FaultMisaligned` | `fault_misaligned.c` |
| `fault-oob` | `FaultOob` | `fault_oob.c` |
| `fault-felloff` | `FaultFelloff` | `fault_felloff.c` |

Each declaration emits both `<Name>_check : checkProgram <Name> = true` and
`<Name>_typed : ProgramTyping <Name>` (62 generated declarations). The
Differential module has 11 named theorems plus the 62 generated check/typed
theorems, and all 73 `#print axioms` reports lie within `{propext,
Classical.choice, Quot.sound}` with no `sorryAx` and no unlisted axiom. The
module sets `set_option maxRecDepth 4000` and uses no `sorry`, `admit`,
`native_decide` or new `axiom`.

## 5. Coverage map (`Compare.Shared.Coverage`, SHARED-COVERAGE)

### Module surface and `CoverageEntry`

[`Coverage.lean`](../../../experiments/compare/Compare/Shared/Coverage.lean)
declares namespace `Compare`, imports only `Sealean.C.Source.Syntax` and
`Sealean.Core.Basic` (no `Compare.Shared.Differential`, arm, Iris, parser or
admission-ladder import), sets `set_option maxRecDepth 4000`, and exposes:

- `CoverageEntry` with fields `form : String`, `rows : List String`,
  `obligation : String` (deriving `Repr, DecidableEq, BEq`);
- `CoverageEntry.Valid : CoverageEntry → List String → Bool`, true iff either
  the entry has nonempty rows, obligation `"-"` and every row is in the
  supplied row vocabulary, or it has empty rows and a nonempty obligation
  other than `"-"`;
- `allCorpusRowIds : List String` — the 31 row ids in manifest order;
- `faultName : Fault → String`, `allFaults : List Fault`,
  `faultCoverage : Fault → CoverageEntry`;
- `styCoverage : STy → CoverageEntry`, `sUnOpCoverage : SUnOp →
  CoverageEntry`, `sArithOpCoverage : SArithOp → CoverageEntry`,
  `sShiftOpCoverage : SShiftOp → CoverageEntry`, `sCmpOpCoverage : SCmpOp →
  CoverageEntry`, `sExprCoverage : SExpr → CoverageEntry`,
  `sLValueCoverage : SLValue → CoverageEntry`, `sStmtCoverage : SStmt →
  CoverageEntry`;
- `ExcludedForm` (29 constructors), `excludedFormName`,
  `excludedFormConstruct`, `excludedFormObligation`, `excludedForms`;
- `allCoverageEntries : List CoverageEntry`.

The private helpers `covered`, `uncovered` and the constructor sample lists
are not part of the public surface. The public kernel theorems (19) are
`allCorpusRowIds_nodup`, `allFaults_complete`, `allFaults_length`,
`faultNames_nodup`, `faultCoverage_valid`, `styCoverage_valid`,
`sUnOpCoverage_valid`, `sArithOpCoverage_valid`, `sShiftOpCoverage_valid`,
`sCmpOpCoverage_valid`, `sExprCoverage_valid`, `sLValueCoverage_valid`,
`sStmtCoverage_valid`, `excludedForms_complete`, `excludedFormNames_nodup`,
`excludedFormConstructs_nonempty`, `excludedFormObligations_nonempty`,
`allCoverageEntries_valid` and `allCorpusRowIds_covered`. `faultCoverage_valid`
and the operator totality theorems use `cases ... <;> decide`; the
type/expression/lvalue/statement totality theorems use `cases ... <;> rfl`.
All propositions are kernel-checked with `#print axioms` reports within the
allowed set `{propext, Classical.choice, Quot.sound}` and no `sorryAx`; the
module contains no `sorry`, `admit`, `native_decide` or `axiom`.

`allCorpusRowIds` is the exact manifest id list, in manifest order:

```text
ret-add mem-store arith-ops arith-shift cmp-ops logic-ops cond-expr un-ops
cast-expr hex-expr long-arith addr-index array-partial stmt-if stmt-loop
stmt-skip call-helper call-memcpy struct-tag-param expr-sizeof
fault-undefined-value fault-ptr-cmp fault-uninit-read fault-null-deref
fault-readonly fault-divzero fault-signedoverflow fault-invalidshift
fault-misaligned fault-oob fault-felloff
```

### Fault coverage (all 16 constructors)

`allFaults` lists the 16 `Fault` constructors in declaration order;
`allFaults_complete : ∀ f : Fault, f ∈ allFaults`, `allFaults_length :
allFaults.length = 16`, `faultNames_nodup : (allFaults.map faultName).Nodup`,
and `faultCoverage_valid (f) : (faultCoverage f).Valid allCorpusRowIds = true`.
Ten faults are reachable from admitted C source and link corpus rows; six are
unreachable and carry an equivalent-exposure check and extension obligation.
`faultName` renders the constructor spellings `Fault.<Ctor>` used in
`LeanObservation.token`.

| `Fault` constructor | reachability | corpus rows | obligation |
| --- | --- | --- | --- |
| `Fault.undefinedValue` | reachable | `fault-undefined-value`, `fault-ptr-cmp` | `-` |
| `Fault.invalidPointer` | reachable | `fault-null-deref` | `-` |
| `Fault.outOfBounds` | reachable | `fault-oob` | `-` |
| `Fault.misaligned` | reachable | `fault-misaligned` | `-` |
| `Fault.uninitializedRead` | reachable | `fault-uninit-read` | `-` |
| `Fault.readOnly` | reachable | `fault-readonly` | `-` |
| `Fault.divisionByZero` | reachable | `fault-divzero` | `-` |
| `Fault.signedOverflow` | reachable | `fault-signedoverflow` | `-` |
| `Fault.invalidShift` | reachable | `fault-invalidshift` | `-` |
| `Fault.invalidCast` | unreachable from admitted C | `-` | equivalent-exposure check: every castVal and Val.cast caller and every Castable rule supports only integral-to-integral, identical or object-pointer and syntactic null-pointer-constant casts, so no included form builds a nonzero integer-to-pointer conversion; extension: support a checked nonzero integer-to-pointer conversion rule with a compiler observation mapping and a corpus row |
| `Fault.unboundVariable` | unreachable from admitted C | `-` | equivalent-exposure check: checkProgram requires visible locals and defined callees and candidateProgram pins the entry signature, so no included source path leaves a name unbound; extension: support an unresolved-call or partial-bind form and a corpus row |
| `Fault.fellOffEnd` | reachable | `fault-felloff` | `-` |
| `Fault.breakOutsideLoop` | unreachable from admitted C | `-` | equivalent-exposure check: SStmt has no break constructor, the adapter refuses CabsSbreak and no forLoop or doWhile lowering encodes an early exit; extension: add a break statement constructor, adapter lowering, typing and execution rules and corpus rows |
| `Fault.continueOutsideLoop` | unreachable from admitted C | `-` | equivalent-exposure check: SStmt has no continue constructor, the adapter refuses CabsScontinue and no forLoop or doWhile lowering encodes an early exit; extension: add a continue statement constructor, adapter lowering, typing and execution rules and corpus rows |
| `Fault.addressOfLocal` | unreachable from admitted C | `-` | equivalent-exposure check: evalAddr var faults only when a scalar local is addressed, the adapter never emits declCell and addrOfIndex addresses array blocks rather than scalar locals; extension: support a scalar address-of lowering such as declCell promotion with a corpus row |
| `Fault.badChunk` | unreachable from admitted C | `-` | equivalent-exposure check: void pointer indexing is typed by checkExpr but rejected by gcc and clang so it is not a shared compilable row, and aggregate loads and stores are refused by typing; extension: support a shared-compilable chunkless access with a source and compiler observation mapping and a corpus row |

All 16 constructors are in `allFaults`; adding a constructor breaks
`allFaults_complete` and `faultCoverage_valid`.

### Syntax coverage (65 constructors)

The eight total maps cover every constructor of `STy` (9), `SUnOp` (2),
`SArithOp` (8), `SShiftOp` (2), `SCmpOp` (6), `SExpr` (24), `SLValue` (2) and
`SStmt` (12). Each map's `*_valid` theorem checks every entry's disposition
and that every linked row is in `allCorpusRowIds`; adding a constructor breaks
the totality proof. Covered forms link their corpus rows and have obligation
`-`; uncovered forms have empty rows and a concrete extension obligation.
`STy.struct` is covered through the incomplete tag-parameter row
`struct-tag-param`. The seven uncovered source-syntax constructors are
`SExpr.fieldLoad`, `SExpr.addrOfField`, `SExpr.decay`, `SExpr.memcmp`,
`SExpr.bswap32`, `SExpr.offsetofField` and `SStmt.declCell`; the field-access
forms share the layout-registry obligation.

| group | form | rows | obligation |
| --- | --- | --- | --- |
| `STy` | `STy.void` | `cast-expr` | `-` |
| `STy` | `STy.u8` | `cast-expr` | `-` |
| `STy` | `STy.u32` | `ret-add` | `-` |
| `STy` | `STy.u64` | `cast-expr` | `-` |
| `STy` | `STy.int` | `fault-signedoverflow` | `-` |
| `STy` | `STy.long` | `long-arith` | `-` |
| `STy` | `STy.ptr` | `ret-add` | `-` |
| `STy` | `STy.array` | `addr-index`, `array-partial` | `-` |
| `STy` | `STy.struct` | `struct-tag-param` | `-` |
| `SUnOp` | `SUnOp.not` | `un-ops` | `-` |
| `SUnOp` | `SUnOp.neg` | `un-ops` | `-` |
| `SArithOp` | `SArithOp.add` | `arith-ops` | `-` |
| `SArithOp` | `SArithOp.sub` | `arith-ops` | `-` |
| `SArithOp` | `SArithOp.mul` | `arith-ops` | `-` |
| `SArithOp` | `SArithOp.div` | `arith-ops` | `-` |
| `SArithOp` | `SArithOp.mod` | `arith-ops` | `-` |
| `SArithOp` | `SArithOp.band` | `arith-ops` | `-` |
| `SArithOp` | `SArithOp.bor` | `arith-ops` | `-` |
| `SArithOp` | `SArithOp.bxor` | `arith-ops` | `-` |
| `SShiftOp` | `SShiftOp.shl` | `arith-shift` | `-` |
| `SShiftOp` | `SShiftOp.shr` | `arith-shift`, `hex-expr` | `-` |
| `SCmpOp` | `SCmpOp.eq` | `cmp-ops` | `-` |
| `SCmpOp` | `SCmpOp.ne` | `cmp-ops` | `-` |
| `SCmpOp` | `SCmpOp.lt` | `cmp-ops` | `-` |
| `SCmpOp` | `SCmpOp.le` | `cmp-ops` | `-` |
| `SCmpOp` | `SCmpOp.gt` | `cmp-ops` | `-` |
| `SCmpOp` | `SCmpOp.ge` | `cmp-ops` | `-` |
| `SExpr` | `SExpr.num` | `ret-add` | `-` |
| `SExpr` | `SExpr.hexNum` | `hex-expr` | `-` |
| `SExpr` | `SExpr.var` | `ret-add` | `-` |
| `SExpr` | `SExpr.index` | `ret-add`, `mem-store` | `-` |
| `SExpr` | `SExpr.un` | `un-ops` | `-` |
| `SExpr` | `SExpr.arith` | `arith-ops` | `-` |
| `SExpr` | `SExpr.cmp` | `cmp-ops` | `-` |
| `SExpr` | `SExpr.ptrCmp` | `fault-ptr-cmp` | `-` |
| `SExpr` | `SExpr.land` | `logic-ops` | `-` |
| `SExpr` | `SExpr.lor` | `logic-ops` | `-` |
| `SExpr` | `SExpr.cond` | `cond-expr` | `-` |
| `SExpr` | `SExpr.shift` | `arith-shift` | `-` |
| `SExpr` | `SExpr.cast` | `cast-expr`, `fault-null-deref` | `-` |
| `SExpr` | `SExpr.addrOfIndex` | `addr-index` | `-` |
| `SExpr` | `SExpr.fieldLoad` | `-` | shared layout-registry or prelude convention so gcc and clang see the complete struct definition while the adapter consumes the registry (the adapter refuses TSpec_struct field definitions and compilers need complete types), plus a corpus row |
| `SExpr` | `SExpr.addrOfField` | `-` | shared layout-registry or prelude convention so gcc and clang see the complete struct definition while the adapter consumes the registry (the adapter refuses TSpec_struct field definitions and compilers need complete types), plus a corpus row |
| `SExpr` | `SExpr.decay` | `-` | shared layout-registry or prelude convention so gcc and clang see the complete struct definition while the adapter consumes the registry (the adapter refuses TSpec_struct field definitions and compilers need complete types), plus a corpus row |
| `SExpr` | `SExpr.memcmp` | `-` | adapter lowering and shared prototype handling for the library byte comparison with a corpus row; the adapter never emits memcmp |
| `SExpr` | `SExpr.bswap32` | `-` | adapter lowering and shared builtin handling for __builtin_bswap32 with a corpus row; the adapter never emits bswap32 |
| `SExpr` | `SExpr.sizeofType` | `expr-sizeof` | `-` |
| `SExpr` | `SExpr.sizeofExpr` | `expr-sizeof` | `-` |
| `SExpr` | `SExpr.alignofType` | `expr-sizeof` | `-` |
| `SExpr` | `SExpr.offsetofField` | `-` | shared layout-registry or prelude convention so gcc and clang see the complete struct definition while the adapter consumes the registry (the adapter refuses TSpec_struct field definitions and compilers need complete types), plus a corpus row |
| `SExpr` | `SExpr.undef` | `fault-undefined-value` | `-` |
| `SLValue` | `SLValue.var` | `stmt-if`, `stmt-loop` | `-` |
| `SLValue` | `SLValue.index` | `mem-store` | `-` |
| `SStmt` | `SStmt.skip` | `stmt-skip` | `-` |
| `SStmt` | `SStmt.seq` | `stmt-loop`, `stmt-skip` | `-` |
| `SStmt` | `SStmt.decl` | `stmt-if`, `struct-tag-param` | `-` |
| `SStmt` | `SStmt.declCell` | `-` | adapter lowering for scalar address-of promotion to a heap cell with a corpus row; the adapter never emits declCell |
| `SStmt` | `SStmt.declArray` | `addr-index`, `array-partial`, `fault-uninit-read` | `-` |
| `SStmt` | `SStmt.block` | `stmt-if` | `-` |
| `SStmt` | `SStmt.assign` | `mem-store`, `stmt-if`, `stmt-loop` | `-` |
| `SStmt` | `SStmt.ite` | `stmt-if` | `-` |
| `SStmt` | `SStmt.loop` | `stmt-loop` | `-` |
| `SStmt` | `SStmt.ret` | `ret-add` | `-` |
| `SStmt` | `SStmt.call` | `call-helper` | `-` |
| `SStmt` | `SStmt.externCall` | `call-memcpy` | `-` |

`allCoverageEntries` is the concatenation of the per-constructor maps over
the private constructor sample lists and `allFaults`, with length 81 (65
syntax entries plus 16 fault entries). The kernel theorems
`allCoverageEntries_valid : allCoverageEntries.all (fun e => e.Valid allCorpusRowIds) = true`
and `allCorpusRowIds_covered : allCorpusRowIds.all (fun id => allCoverageEntries.any (fun e => e.rows.contains id)) = true`
check that every entry is valid and every corpus row id is referenced by some
syntax or fault entry; `allCorpusRowIds_nodup` checks the 31 ids are distinct.

### Excluded C forms (29 constructors)

`ExcludedForm` is a closed inductive with 29 constructors in the order below,
aligned by name and construct with
[`docs/planning/c-coverage.md`](../c-coverage.md) §4 plus the storage-class
refusals enforced by the frontend adapter. Each form records its documented
name (`excludedFormName`), the exact frontend refusal construct spelling
(`excludedFormConstruct`) and its extension obligation
(`excludedFormObligation`). Construct names may repeat across distinct C forms
because the frontend refusal vocabulary is coarser than the documented form
list; form names are distinct. `excludedForms` lists all 29 constructors in
constructor order, and the four kernel theorems are:

- `excludedForms_complete : ∀ f : ExcludedForm, f ∈ excludedForms`
- `excludedFormNames_nodup : (excludedForms.map excludedFormName).Nodup`
- `excludedFormConstructs_nonempty : excludedForms.all (fun f => !(excludedFormConstruct f).isEmpty) = true`
- `excludedFormObligations_nonempty : excludedForms.all (fun f => !(excludedFormObligation f).isEmpty) = true`

| # | form | frontend construct | extension obligation |
| ---: | --- | --- | --- |
| 1 | `breakLoop` | `CabsSbreak` | support break as an SStmt constructor with loop-exit lowering, typing and execution rules, adapter lowering of CabsSbreak, and a corpus row |
| 2 | `continueLoop` | `CabsScontinue` | support continue as an SStmt constructor with loop-continue lowering, typing and execution rules, adapter lowering of CabsScontinue, and a corpus row |
| 3 | `switchStmt` | `CabsSswitch` | support switch with case labels and fallthrough semantics, statement constructor, typing and execution rules, adapter lowering of CabsSswitch, and corpus rows |
| 4 | `gotoStmt` | `CabsSgoto` | support goto and label statements with control-flow typing and execution rules, adapter lowering of CabsSgoto, and corpus rows |
| 5 | `stringExpr` | `CabsEstring` | support string-typed source expressions and general expression-position string lowering beyond call arguments, with typing and execution rules, adapter lowering of CabsEstring, and a corpus row |
| 6 | `designatorInit` | `Init_list` | support designator initializers in declArray, with adapter lowering of Init_list designators, typing and designated-store execution, and a corpus row |
| 7 | `nestedInit` | `Init_list` | support nested aggregate initializers, with adapter lowering of Init_list nested lists, aggregate typing and execution rules, and a corpus row |
| 8 | `arrayParameter` | `DDecl_array` | support array parameter declarators with pointer-parameter lowering in the adapter, source typing and execution support, and a corpus row |
| 9 | `structDefinition` | `TSpec_struct` | support named and anonymous struct definitions with a shared layout definition visible to both the adapter and the compilers, struct typing and field execution rules, and corpus rows |
| 10 | `fileScopeObject` | `Declaration_base` | support file-scope objects with static storage typing and execution, adapter lowering of Declaration_base, and a corpus row |
| 11 | `dotMemberAccess` | `CabsEmemberof` | support dot member access with adapter lowering of CabsEmemberof to the field forms and a corpus row |
| 12 | `pointerDepthTwo` | `PDecl` | support pointer depth two or more with source type, typing and execution support, adapter lowering of PDecl, and corpus rows |
| 13 | `atomicQualifier` | `Q_Atomic` | model atomic qualifiers and operations (Q_Atomic qualifier and TSpec_Atomic type specifier spellings) with source typing and execution rules, adapter lowering of Q_Atomic or TSpec_Atomic, and a corpus row |
| 14 | `preIncrement` | `CabsEpreincr` | support pre-increment with value and statement lowering, source typing and execution rules, adapter lowering of CabsEpreincr, and a corpus row |
| 15 | `preDecrement` | `CabsEpredecr` | support pre-decrement with value and statement lowering, source typing and execution rules, adapter lowering of CabsEpredecr, and a corpus row |
| 16 | `postIncrementExcludedContext` | `CabsEpostincr` | support post-increment in excluded contexts (loop condition, short-circuit right operand, conditional arm, sizeof operand, nested lvalue, static assertion condition and array size) with evaluation-order semantics, adapter lowering of CabsEpostincr, and corpus rows |
| 17 | `postDecrement` | `CabsEpostdecr` | support value-position and for-clause post-decrement with evaluation-order semantics, source typing and execution rules, adapter lowering of CabsEpostdecr, and corpus rows |
| 18 | `forClauseForm` | `CabsSfor` | support general for-clause initializers, conditions and updates including compound assignments and declarations with exact lowering, adapter support for CabsSfor clause forms, and corpus rows |
| 19 | `callExprPosition` | `CabsEcall` | support call expressions in arbitrary expression positions (including nested call arguments) with source typing and execution rules, adapter lowering of CabsEcall, and corpus rows |
| 20 | `declNotDirectCompound` | `CabsSdecl` | support declarations in non-compound nested statement positions with scoping and typing rules, adapter lowering of CabsSdecl, and a corpus row |
| 21 | `preprocessorDirective` | `#<word>` | support preprocessing directives other than inert #pragma and line markers (macro expansion, #include resolution, conditional compilation, continuation splicing and the standard directive set) in a preprocessing or lexer stage with source typing and compiler parity, and corpus rows |
| 22 | `storageClass` | `SC_<class>` | support storage-class specifiers in block declarations, function definitions beyond static/extern, and typedefs beyond typedef (SC_typedef, SC_extern, SC_static, SC_Thread_local, SC_auto, SC_register) with storage-duration and linkage typing and execution, adapter lowering, and corpus rows |
| 23 | `unknownStructTag` | `TSpec_struct` | resolve struct tag references beyond the shipped layout registry with a shared size, alignment and accessed-field registry or source-visible layout definition agreeing with the compilers, covering unknown tags and registry layout inconsistencies, and a corpus row |
| 24 | `byValueStructObject` | `Declaration_base` | support by-value struct object declarations with layout and copy typing and execution rules, adapter lowering of Declaration_base, and a corpus row |
| 25 | `nonIntegralArrayElement` | `Init_list` | support non-integral array element types in declArray initializers with aggregate typing and execution rules, adapter lowering of Init_list, and corpus rows |
| 26 | `excessInitializer` | `Init_list` | support or diagnose excess array initializers with a source/compiler admission decision, typing and execution rules, adapter lowering of Init_list, and a corpus row |
| 27 | `indirectCall` | `CabsEcall` | support non-identifier (function-pointer or field) callees with function-pointer typing and execution rules, adapter lowering of CabsEcall, and corpus rows |
| 28 | `prototypeCallee` | `CabsEcall` | support prototype-only (declared without definition) callees through signature resolution and the extern route with adapter lowering of CabsEcall and a corpus row; an undefined callee remains a type error |
| 29 | `attributes` | `Attrs` | support non-empty attributes on calls, declarations, declarators, parameters and type names (or a documented shared elision convention) with source typing and execution rules, adapter lowering of Attrs, and corpus rows |

Scope and grouping rationale: the 29 forms are the excluded C forms named in
`docs/planning/c-coverage.md` §4 (including sub-forms named in its bullets)
plus the storage-class refusals enforced by `Sealean/C/Frontend/Translate.lean`.
Lower-level parser/type refusals not named as boundary forms in §4 stay owned
by the frontend diagnostics and admission ladder and are not duplicated here;
`docs/planning/c-coverage.md` is unchanged. Grouped forms are intentional only
where sub-variants share one frontend refusal construct and one extension
mechanism, and the parent obligation names each sub-variant explicitly:
`structDefinition` covers named and anonymous struct definitions;
`atomicQualifier` covers both `Q_Atomic` qualifier and `TSpec_Atomic` type
specifier spellings; `callExprPosition` includes nested call arguments.
Sub-variants with distinct refusal constructs or distinct extension mechanisms
are split: `nonIntegralArrayElement`, `excessInitializer`, `unknownStructTag`,
`byValueStructObject`, `indirectCall`, `prototypeCallee`, `attributes`,
`preprocessorDirective` and `storageClass`. In particular `Init_list` repeats
for `designatorInit`, `nestedInit`, `nonIntegralArrayElement` and
`excessInitializer` with distinct obligations, `TSpec_struct` repeats for
`structDefinition` and `unknownStructTag`, `Declaration_base` repeats for
`fileScopeObject` and `byValueStructObject`, and `CabsEcall` repeats for
`callExprPosition`, `indirectCall` and `prototypeCallee`.

## 6. Verification commands and limits

The pinned verification commands are read from the repository root in the
pinned dev shell (Lean 4.35.0, Lake 5.0.0, gcc 16.2.0, clang 21.1.8,
`x86_64-unknown-linux-gnu`):

```sh
nix develop "path:$PWD" -c bash experiments/compare/scripts/differential.sh
nix develop "path:$PWD" -c bash experiments/compare/scripts/differential.sh --negative
nix develop "path:$PWD" -c bash -c 'cd experiments/compare && lake build Compare.Shared.Coverage Compare.Shared.Differential'
```

- The first command runs the positive control: pinned record lines, lean
  build, all 31 rows compiled with gcc and clang, Lean runtime evaluation, and
  the `31 passed, 0 failed` summary with exit 0.
- The second command runs the positive control and then the throwaway
  `ret_add.c` mutation control, requiring `FAIL ret-add` with
  `return-value-mismatch` on both compilers, `30 passed, 1 failed`, the final
  line `negative control: ret-add failed as expected`, and exit 0.
- The third command builds the two Lean modules
  `Compare.Shared.Coverage` and `Compare.Shared.Differential` from the package
  directory and exits 0.

All inputs named by these commands are tracked repository files; the commands
write only temporary files under the temporary directory and gitignored
`experiments/compare/.lake` build artifacts. No other build, script or runner
route is advertised by this page.

Limits: the harness is a finite-corpus observation comparison, not a theorem
over all C programs, compilers, ABIs or lowerings. It makes no compiler, ABI,
linker or machine correspondence claim and no C-source-fidelity claim. Observed
compiler returns on undefined, unspecified or implementation-defined rows
(`fault-undefined-value`, `fault-ptr-cmp`, `fault-uninit-read`,
`fault-signedoverflow`, `fault-invalidshift`, `fault-misaligned`, `fault-oob`
and `fault-felloff`) are recorded as observations only and are not compared
when the Lean side faults: `fault-undefined-value` observed gcc `21845` vs
clang `4156827033`, `fault-felloff` observed gcc `0` vs clang `21845`, and the
other six listed rows returned the same value on both compilers. Unreachable
`Fault` constructors, uncovered syntax constructors and excluded C forms carry
explicit extension obligations; adding a `Fault`, syntax or excluded-form
constructor breaks the corresponding totality or completeness theorem. The
frontend admission ladder, the `Compare.Shared` aggregate module, the shared
statements, the existing C fixtures and all other repository tooling are
unchanged.
