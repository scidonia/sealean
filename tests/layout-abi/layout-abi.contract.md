# Layout ABI harness behavior contract

Normative description of the scenarios `tests/layout-abi/contract.sh` runs for
the layout ABI harness CLI `tools/layout_abi.sh`, its downstream fixture
`tests/layout-abi/fixture.sh`, the committed table
`tests/layout-abi/sync_sem_t.layout`, and the documentation page
`docs/planning/layout-abi.md`. It describes the observable outcomes at those
surfaces, not how the harness builds its C probe. The directory is test-only
and is not part of `lake build`.

`tests/layout-abi/contract.sh` accepts
`[--root DIR] [--cc CC] [--help] [A1 ... A6]`. `--root` defaults to the
repository root relative to the script, `--cc` to `${CC:-cc}`, no scenario id
runs A1–A6 in order, and listed ids run once each in argument order. It prints
`PASS A<n> <detail>` or `FAIL A<n> <detail>: <problems>` per selected scenario,
then `N passed, M failed`. It exits 0 when every selected scenario passed, 1
when a scenario's assertion failed, and 2 for its own usage or setup errors,
including a route that reports exit 2. An absent route, fixture or page at
`--root` fails its scenario with exit 1, never a skip or a setup error.

Temporary layout tables and record files are created under
`mktemp -d "${TMPDIR:-/tmp}/layout-abi-contract.XXXXXX"` and removed when every
selected scenario passes. The script observes only the route's stdout, stderr,
exit status and the `--record` file it requested; it reads no internal probe or
temporary file, writes nothing in the repository, and reaches no network,
model, clock or Lean toolchain. The expected compiler version line and target
are computed in the same run from `$CC --version | head -n 1` and
`$CC -dumpmachine`.

### A1 — matching layout accepted with compiler/target/flags identity

**Actor.** A developer in the repository invoking the layout ABI harness CLI
`bash tools/layout_abi.sh --layout FILE --cc CC --record FILE`.

**External boundary.** The `tools/layout_abi.sh` command-line interface: its
stdout, stderr, exit status, `--help` usage output, and the caller-requested
`--record` file.

**Inputs.**

| path | role |
| --- | --- |
| `tools/layout_abi.sh` | the subject under test |
| `tests/layout-abi/contract.sh` | scenario driver; creates the temporary table and record path |

The temporary table declares:

```text
struct sync_sem_t 40 8
field sync_sem_t limbs 0 array:u64:4
field sync_sem_t len 32 u32
```

**Observable outcome.** Running
`bash tools/layout_abi.sh --layout <table> --cc <CC> --record <record>` exits
0. Stdout contains the whole identity lines
`layout-abi: layout <table>`,
`layout-abi: compiler <expected version line>`,
`layout-abi: target <expected target line>` and
`layout-abi: flags -std=c11 -O2 -Wall -Wextra -Werror`, where the expected
version line and target are the same-run `$CC --version | head -n 1` and
`$CC -dumpmachine` values. Stdout has exactly four `PASS` rows and no `FAIL`
row, namely `PASS sync_sem_t size 40`, `PASS sync_sem_t align 8`,
`PASS sync_sem_t.limbs offset 0` and `PASS sync_sem_t.len offset 32`, and its
last line is `layout-abi: 4 passed, 0 failed`. The record file exists and is
byte-identical to stdout. Running `bash tools/layout_abi.sh --help` exits 0 and
its usage output names `--layout FILE`. A missing `tools/layout_abi.sh` under
`--root` fails this scenario.

**Focused command** (from the repository root):

```sh
nix develop "path:$PWD" -c bash tests/layout-abi/contract.sh A1
```

**Mock shape.** None. The selected local C compiler (`--cc`/`CC`) is the real
compiler the harness probes; the table and record live in the script's
temporary directory. No network, model, clock or Lean tool is consulted.

### A2 — deliberately wrong size rejected with named mismatch

**Actor.** A developer invoking `bash tools/layout_abi.sh --layout FILE --cc
CC --record FILE` with a table whose claimed struct size is wrong.

**External boundary.** The `tools/layout_abi.sh` command-line interface: its
stdout, stderr, exit status, and the caller-requested `--record` file.

**Inputs.**

| path | role |
| --- | --- |
| `tools/layout_abi.sh` | the subject under test |
| `tests/layout-abi/contract.sh` | scenario driver; creates the temporary table and record path |

The temporary table declares:

```text
struct sync_sem_t 36 8
field sync_sem_t limbs 0 array:u64:4
field sync_sem_t len 32 u32
```

**Observable outcome.** Running
`bash tools/layout_abi.sh --layout <table> --cc <CC> --record <record>` exits
1. Stdout carries the whole identity lines
`layout-abi: layout <table>`,
`layout-abi: compiler <expected version line>`,
`layout-abi: target <expected target line>` and
`layout-abi: flags -std=c11 -O2 -Wall -Wextra -Werror`, where the expected
version line and target are the same-run `$CC --version | head -n 1` and
`$CC -dumpmachine` values. Stdout has exactly one `FAIL` row, the whole line
`FAIL sync_sem_t size: expected 36, got 40`, and no other `FAIL` row. The
remaining three rows are `PASS sync_sem_t align 8`,
`PASS sync_sem_t.limbs offset 0` and `PASS sync_sem_t.len offset 32`, and the
last line is `layout-abi: 3 passed, 1 failed`. The record file exists and is
byte-identical to stdout. A missing `tools/layout_abi.sh` under `--root` fails
this scenario.

**Focused command** (from the repository root):

```sh
nix develop "path:$PWD" -c bash tests/layout-abi/contract.sh A2
```

**Mock shape.** None. The selected local C compiler is the real compiler; the
table and record live in the script's temporary directory. No network, model,
clock or Lean tool is consulted.

### A3 — deliberately wrong offset rejected with named mismatch

**Actor.** A developer invoking `bash tools/layout_abi.sh --layout FILE --cc
CC --record FILE` with a table whose claimed field offset is wrong.

**External boundary.** The `tools/layout_abi.sh` command-line interface: its
stdout, stderr, exit status, and the caller-requested `--record` file.

**Inputs.**

| path | role |
| --- | --- |
| `tools/layout_abi.sh` | the subject under test |
| `tests/layout-abi/contract.sh` | scenario driver; creates the temporary table and record path |

The temporary table declares:

```text
struct sync_sem_t 40 8
field sync_sem_t limbs 0 array:u64:4
field sync_sem_t len 34 u32
```

**Observable outcome.** Running
`bash tools/layout_abi.sh --layout <table> --cc <CC> --record <record>` exits
1. Stdout carries the whole identity lines
`layout-abi: layout <table>`,
`layout-abi: compiler <expected version line>`,
`layout-abi: target <expected target line>` and
`layout-abi: flags -std=c11 -O2 -Wall -Wextra -Werror`, where the expected
version line and target are the same-run `$CC --version | head -n 1` and
`$CC -dumpmachine` values. Stdout has exactly one `FAIL` row, the whole line
`FAIL sync_sem_t.len offset: expected 34, got 32`, and no other `FAIL` row.
The remaining three rows are `PASS sync_sem_t size 40`,
`PASS sync_sem_t align 8` and `PASS sync_sem_t.limbs offset 0`, and the last
line is `layout-abi: 3 passed, 1 failed`. The record file exists and is
byte-identical to stdout. A missing `tools/layout_abi.sh` under `--root` fails
this scenario.

**Focused command** (from the repository root):

```sh
nix develop "path:$PWD" -c bash tests/layout-abi/contract.sh A3
```

**Mock shape.** None. The selected local C compiler is the real compiler; the
table and record live in the script's temporary directory. No network, model,
clock or Lean tool is consulted.

### A4 — sync_sem_t-like fixture checks table and records compiler/target/flags

**Actor.** A developer running the downstream fixture
`bash tests/layout-abi/fixture.sh --root ROOT --cc CC --record FILE`.

**External boundary.** The `tests/layout-abi/fixture.sh` command-line
interface: its stdout, stderr, exit status and the requested record file. The
fixture invokes `tools/layout_abi.sh` on the committed layout table
`tests/layout-abi/sync_sem_t.layout`.

**Inputs.**

| path | role |
| --- | --- |
| `tests/layout-abi/sync_sem_t.layout` | committed fixture table |
| `tests/layout-abi/fixture.sh` | downstream fixture driver under test |
| `tools/layout_abi.sh` | harness invoked by the fixture |
| `tests/layout-abi/contract.sh` | scenario driver; holds the requested record path in its temporary directory |

The committed table's non-comment declarations are:

```text
struct sync_sem_t 40 8
field sync_sem_t limbs 0 array:u64:4
field sync_sem_t len 32 u32
```

**Observable outcome.** Running
`bash tests/layout-abi/fixture.sh --root <root> --cc <CC> --record <record>`
exits 0. Stdout contains the whole identity lines
`layout-abi: layout tests/layout-abi/sync_sem_t.layout`,
`layout-abi: compiler <expected version line>`,
`layout-abi: target <expected target line>` and
`layout-abi: flags -std=c11 -O2 -Wall -Wextra -Werror`, where the expected
version line and target are the same-run `$CC --version | head -n 1` and
`$CC -dumpmachine` values. Stdout has exactly four `PASS` rows and no `FAIL`
row, the four lines `PASS sync_sem_t size 40`, `PASS sync_sem_t align 8`,
`PASS sync_sem_t.limbs offset 0` and `PASS sync_sem_t.len offset 32`, carries
`layout-abi: 4 passed, 0 failed`, and ends with the last line
`layout-abi fixture: PASS sync_sem_t`. The record file exists and is
byte-identical to the harness portion of fixture stdout, namely fixture stdout
with its final `layout-abi fixture: PASS sync_sem_t` line removed (`cmp -s`
equal), so the record carries exactly the four identity lines with compiler and
target matching the same-run expected values, the four `PASS` rows, and the
summary `layout-abi: 4 passed, 0 failed`, with no fixture footer and no `FAIL`
row.

The committed `tests/layout-abi/sync_sem_t.layout` is parsed as directives:
blank lines and lines whose first non-whitespace character is `#` are ignored,
whitespace-separated tokens are normalized, and the resulting `struct` and
`field` declarations must be exactly the four facts `struct sync_sem_t 40 8`,
`field sync_sem_t limbs 0 array:u64:4` and
`field sync_sem_t len 32 u32`. A declaration that exists only inside a comment
does not count, and extra, duplicate or malformed directives fail the
scenario. A missing fixture, layout table or harness under `--root` fails this
scenario.

**Focused command** (from the repository root):

```sh
nix develop "path:$PWD" -c bash tests/layout-abi/contract.sh A4
```

**Mock shape.** None. The selected local C compiler is the real compiler; the
record lives in the script's temporary directory, and no repository file is
written. No network, model, clock or Lean tool is consulted.

### A5 — documentation states the ABI assumption and trusted-input boundary

**Actor.** A reader of the documentation page `docs/planning/layout-abi.md`.

**External boundary.** The content of the file `docs/planning/layout-abi.md`
under `--root`.

**Inputs.**

| path | role |
| --- | --- |
| `docs/planning/layout-abi.md` | documentation page under test |
| `tests/layout-abi/contract.sh` | scenario driver; reads and whitespace-normalizes the page |

**Observable outcome.** The page exists. Its whitespace-normalized text —
whitespace runs, including line wrapping, collapsed to single spaces with
leading and trailing whitespace removed — contains verbatim all three
sentences:

```text
The harness records the compiler, target and flags and checks that the compiler's sizeof, _Alignof and offsetof results for the supplied table match its recorded values; passing it is an ABI assumption about that compiler and target, not a proof of the Lean layout table.
Lean layout tables (LayoutRegistry, shippedRegistry and supplied registries) remain trusted inputs to typing and layoutOK; the harness neither checks nor extends structInfo.
The sync_sem_t fixture table records size 40, alignment 8, limbs (u64[4]) at offset 0 and len (u32) at offset 32, matching the supplied sync_sem_t registry in tests/layout/LayoutFixture.lean; the shipped structInfo table still has no sync_sem_t entry.
```

A missing `docs/planning/layout-abi.md` under `--root` fails this scenario.

**Focused command** (from the repository root):

```sh
nix develop "path:$PWD" -c bash tests/layout-abi/contract.sh A5
```

**Mock shape.** None. The scenario reads the page under `--root` and consults
no network, model, clock or Lean tool.

### A6 — deliberately wrong alignment rejected with named mismatch and record

**Actor.** A developer invoking `bash tools/layout_abi.sh --layout FILE --cc
CC --record FILE` with a table whose claimed struct alignment is wrong.

**External boundary.** The `tools/layout_abi.sh` command-line interface: its
stdout, stderr, exit status, and the caller-requested `--record` file.

**Inputs.**

| path | role |
| --- | --- |
| `tools/layout_abi.sh` | the subject under test |
| `tests/layout-abi/contract.sh` | scenario driver; creates the temporary table and record path |

The temporary table declares:

```text
struct sync_sem_t 40 4
field sync_sem_t limbs 0 array:u64:4
field sync_sem_t len 32 u32
```

**Observable outcome.** Running
`bash tools/layout_abi.sh --layout <table> --cc <CC> --record <record>` exits
1. Stdout carries the whole identity lines
`layout-abi: layout <table>`,
`layout-abi: compiler <expected version line>`,
`layout-abi: target <expected target line>` and
`layout-abi: flags -std=c11 -O2 -Wall -Wextra -Werror`, where the expected
version line and target are the same-run `$CC --version | head -n 1` and
`$CC -dumpmachine` values. Stdout has exactly one `FAIL` row, the whole line
`FAIL sync_sem_t align: expected 4, got 8`, and no other `FAIL` row. The
remaining three rows are `PASS sync_sem_t size 40`,
`PASS sync_sem_t.limbs offset 0` and `PASS sync_sem_t.len offset 32`, and the
last line is `layout-abi: 3 passed, 1 failed`. The record file exists and is
byte-identical to stdout. A missing `tools/layout_abi.sh` under `--root` fails
this scenario.

**Focused command** (from the repository root):

```sh
nix develop "path:$PWD" -c bash tests/layout-abi/contract.sh A6
```

**Mock shape.** None. The selected local C compiler is the real compiler; the
table and record live in the script's temporary directory. No network, model,
clock or Lean tool is consulted.
