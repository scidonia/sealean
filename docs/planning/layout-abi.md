# Compiler-checked ABI layout harness

This page documents `tools/layout_abi.sh`, a shell harness that compiles a
standalone C11 probe for a supplied layout table and compares the compiler's
`sizeof`, `_Alignof` and `offsetof` results against the table. It also
documents the downstream fixture `tests/layout-abi/fixture.sh` and its table
`tests/layout-abi/sync_sem_t.layout`, the behavior contract
`tests/layout-abi/contract.sh` described by
`tests/layout-abi/layout-abi.contract.md`, and the limits and trust boundary of
the check. The harness is a tool outside `lake build`; it changes no Lean
definition and no C or Lean semantics.

The harness is distinct from the fixed compile-time layout probes under
`c/*/layout_probe.c` and the JSON parser ABI smoke route
`tests/checks/abi.sh` with `tests/abi/abi_smoke.c`. Those check their own
pinned programs or sources; `tools/layout_abi.sh` accepts a layout table as
input and generates its probe from that table.

## 1. Usage and exit codes

```text
bash tools/layout_abi.sh --layout FILE [--cc CC] [--record FILE] [--help]
```

Options:

- `--layout FILE`: layout table to check; required.
- `--cc CC`: C compiler to invoke; defaults to `$CC` when set, otherwise `cc`.
- `--record FILE`: write the invocation's stdout lines to `FILE`,
  byte-for-byte.
- `--help`, `-h`: print usage to stdout and exit 0.

Exit status:

| Status | Meaning |
|---|---|
| `0` | The probe compiled and ran, and every checked value matched the table. |
| `1` | The probe failed to compile or run, or at least one checked value mismatched the table. |
| `2` | Usage, setup, or layout-table error. |

Usage errors (unknown argument, missing option value, missing `--layout`) and
setup or table errors print a diagnostic to stderr and exit 2 before any
result rows are printed. Setup errors cover a missing or unreadable layout
file, a compiler not found on `PATH`, an unwritable `--record` path, failure to
create the temporary directory, and a malformed layout table. Compiler
diagnostics for a failed probe compile are printed to stderr; the identity
lines are printed to stdout (and to the record file when requested), and the
exit status is 1. A probe execution failure prints
`layout_abi.sh: generated probe failed` to stderr and exits 1 in the same way.

The harness creates its probe source and executable in a temporary directory
from `mktemp -d` and removes that directory with `rm` on exit. It invokes no
network service, clock, Lean tool or Lake command; the only project toolchain
or external compiler program it invokes is the selected C compiler, while
ordinary shell utilities (`mktemp`, `rm`) manage the temporary directory. It
writes no file under the repository except a caller-selected `--record` path
when the caller chooses one there.

## 2. Layout table grammar

A layout table is plain UTF-8/ASCII text with one directive per line. Blank
lines and lines whose first non-whitespace character is `#` are ignored;
comments are full-line only, not trailing tokens. Tokens on a directive line
are separated by spaces or tabs. Two directives exist:

```text
struct NAME SIZE ALIGN
field STRUCT FIELD OFFSET TYPE
```

- `struct NAME SIZE ALIGN` declares a struct tag with its claimed byte size
  and claimed alignment. `NAME` matches `[A-Za-z_][A-Za-z0-9_]*`; `SIZE` and
  `ALIGN` are non-negative decimal integers. A zero alignment is accepted as a
  claimed value and produces a named mismatch against the compiler's nonzero
  alignment rather than a setup error.
- `field STRUCT FIELD OFFSET TYPE` declares a field of `STRUCT` with its
  claimed byte offset and type token. `STRUCT` and `FIELD` match the same
  identifier pattern; `OFFSET` is a non-negative decimal integer. `STRUCT`
  must be declared by an earlier `struct` line in the table, and the field
  name must be unique within that struct.

Leading zeros in sizes, alignments and offsets are normalized to decimal
values, so output rows and the comparison against the probe use the canonical
decimal form.

The following table conditions are setup errors (exit 2) with a line-numbered
diagnostic for the offending directive:

- an unknown directive or a wrong token count;
- an invalid struct or field name, or a size, alignment or offset that is not
  a non-negative decimal integer;
- a duplicate struct name or a duplicate field name within one struct;
- a `field` directive whose `STRUCT` has no earlier `struct` declaration, or a
  `struct:NAME:SIZE:ALIGN` token that references a struct not declared in the
  table;
- a struct declaration with no fields, or a table with no struct
  declarations;
- an invalid type token, including bare `void` as a field type, `void` as an
  array element, a malformed `struct` component, or an array length that is
  not a positive decimal integer;
- a `struct:NAME:SIZE:ALIGN` token whose claimed size or alignment differs
  from the table's `struct NAME SIZE ALIGN` declaration;
- a by-value `struct:NAME:SIZE:ALIGN` field whose struct is declared at or
  after the containing struct in table order.

A pointer to a struct only needs the struct to be declared somewhere in the
table, because the generated probe forward-declares every table struct.

## 3. Type tokens and C mapping

The `TYPE` column is a single token composed of colon-separated components:

| Token | C type |
|---|---|
| `u8` | `uint8_t` |
| `u32` | `uint32_t` |
| `u64` | `uint64_t` |
| `int` | `int` |
| `long` | `long` |
| `void` | `void` |
| `ptr:T` | pointer to `T` |
| `array:T:n` | array of `n` elements of `T` |
| `struct:NAME:SIZE:ALIGN` | `struct NAME` |

`void` is allowed only as a pointer pointee (`ptr:void` maps to `void *`); a
bare `void` field or a `void` array element is rejected as a setup error.
Nested combinations are supported, such as `ptr:array:u8:16` and
`array:ptr:u8:4`. `n` is a positive decimal integer. For
`struct:NAME:SIZE:ALIGN`, the referenced struct must appear in the same table
with matching size and alignment; by-value struct fields require the
referenced struct declaration to precede the containing struct.

The field declarator is generated from the table's `TYPE` token alone, not
from the claimed offset or size. A wrong claimed offset or size therefore
still compiles and is reported as a named mismatch against the compiler's
result rather than as a probe compile failure.

## 4. Generated probe and compile flags

The generated probe is a standalone C11 translation unit that includes
`<stddef.h>`, `<stdint.h>` and `<stdio.h>`, forward-declares every table
struct, defines every table struct in table order with its declared field
types, and prints in `main` the following values in `%zu` form and table
order: for each struct, `sizeof(struct NAME)` then
`(size_t)_Alignof(struct NAME)`, then `offsetof(struct NAME, FIELD)` for each
of its fields in listed order.

The probe is compiled with the fixed flags:

```text
-std=c11 -O2 -Wall -Wextra -Werror
```

There is no option to override the flags, and the exact flag string is
recorded in the identity lines of every invocation that reaches probe
compilation. The probe source and executable live in a temporary directory
removed on exit.

## 5. Identity lines, result rows and record format

Every invocation that reaches probe compilation prints four identity lines on
stdout before any result row, including when the probe fails to compile or
run, in this order:

```text
layout-abi: layout <FILE as given>
layout-abi: compiler <first line of "$CC" --version, or "unknown">
layout-abi: target <first line of "$CC" -dumpmachine, or "unknown">
layout-abi: flags -std=c11 -O2 -Wall -Wextra -Werror
```

`--help`, usage, setup and layout-table errors exit before any identity or
result line is printed.

When the probe compiles and runs successfully, the harness then prints, for
each struct in table order, its size row, its
alignment row, and one offset row per field in listed order:

- `PASS <struct> size <expected>` or
  `FAIL <struct> size: expected <expected>, got <actual>`;
- `PASS <struct> align <expected>` or
  `FAIL <struct> align: expected <expected>, got <actual>`;
- `PASS <struct>.<field> offset <expected>` or
  `FAIL <struct>.<field> offset: expected <expected>, got <actual>`.

All rows are printed, so every mismatch in the table is reported with the
struct name, field name when applicable, expected value and compiler value.
When the probe compiles and runs successfully, the final stdout line is:

```text
layout-abi: <N> passed, <M> failed
```

`N` and `M` count all checked values (size, alignment and field offsets). The
exit status is 0 when `M` is 0 and 1 when `M` is nonzero; the summary line is
still printed in both cases.

When `--record FILE` is given, `FILE` receives exactly the stdout lines of the
invocation byte-for-byte, including the identity lines, result rows and
summary when present; `cmp` between stdout and the record file is equal. The
record is written for row-mismatch invocations and for compile- or
run-failure invocations (identity lines only) as well as for passing
invocations.

For example, a table claiming size 36 for `sync_sem_t` with the compiler
reporting 40 prints:

```text
FAIL sync_sem_t size: expected 36, got 40
```

with the other three rows passing and final line
`layout-abi: 3 passed, 1 failed`. A table claiming offset 34 for
`sync_sem_t.len` prints `FAIL sync_sem_t.len offset: expected 34, got 32`
with the other three rows passing and the same summary counts.

## 6. sync_sem_t fixture

`tests/layout-abi/sync_sem_t.layout` declares the sync_sem_t-like table:

```text
# sync_sem_t-like layout checked against the target compiler.
struct sync_sem_t 40 8
field sync_sem_t limbs 0 array:u64:4
field sync_sem_t len 32 u32
```

`tests/layout-abi/fixture.sh` runs the harness against that table:

```text
bash tests/layout-abi/fixture.sh [--cc CC] [--root DIR] [--record FILE] [--help]
```

Options:

- `--cc CC`: compiler to pass to the harness; defaults to `$CC`, otherwise
  `cc`.
- `--root DIR`: repository root; defaults to the root derived from the
  script's location (`tests/layout-abi/../..`).
- `--record FILE`: copy the harness stdout lines to `FILE`.
- `--help`, `-h`: print usage to stdout and exit 0.

The fixture invokes `bash "$ROOT/tools/layout_abi.sh" --layout
tests/layout-abi/sync_sem_t.layout --cc "$CC"` from `$ROOT`, so the recorded
layout line reads `layout-abi: layout tests/layout-abi/sync_sem_t.layout`. It
requires the exact lines `PASS sync_sem_t size 40`,
`PASS sync_sem_t align 8`, `PASS sync_sem_t.limbs offset 0`,
`PASS sync_sem_t.len offset 32` and `layout-abi: 4 passed, 0 failed` in the
harness output. On success it prints the harness output followed by the final
line:

```text
layout-abi fixture: PASS sync_sem_t
```

and exits 0. If the harness exits nonzero or a required row is missing, the
fixture prints the harness output and stderr and exits 1 without the final
PASS line. Usage and setup errors print `fixture.sh: <detail>` to stderr and
exit 2. When `--record FILE` is given, `FILE` receives the harness stdout
lines (identity lines, rows and summary; the fixture's own final PASS line is
not written to the record). The fixture writes no file under the repository
except a caller-selected `--record` path when the caller chooses one there;
its temporary files live under `mktemp -d` and are removed with `rm` on exit.

The fixture's record therefore binds the compiler identity, target, fixed
flags and the four sync_sem_t layout facts to one invocation of the harness.

## 7. Behavior contract

`tests/layout-abi/layout-abi.contract.md` is the normative description of the
observable outcomes, and `tests/layout-abi/contract.sh` checks them:

```text
bash tests/layout-abi/contract.sh [--root DIR] [--cc CC] [--help] [A1 ... A6]
```

With no scenario ids it runs A1 through A6 in order; listed ids run once each
in argument order. `--root` defaults to the repository root relative to the
script and `--cc` to `$CC`, otherwise `cc`. Each scenario prints
`PASS A<n> <detail>` or `FAIL A<n> <detail>: <problems>` and the script ends
with `N passed, M failed`, exiting 0 when every selected scenario passed, 1
when a scenario assertion failed, and 2 for its own usage or setup errors,
including a route that reports exit 2. Temporary tables and records live
under `mktemp -d` and no repository file is written. A1 checks a matching
temp table with identity lines, rows, summary and byte-identical `--record`;
A2 checks rejection of a wrong size with the named mismatch, identity lines
and byte-identical `--record`; A3 checks rejection of a wrong offset with the
named mismatch, identity lines and byte-identical `--record`; A4 checks the
`sync_sem_t` fixture, its record and the committed table; A5 checks the three
trust-boundary sentences on this page; A6 checks rejection of a wrong
alignment with the named mismatch, identity lines and byte-identical
`--record`.

## 8. Limits

- One compiler, target and set of flags are checked per invocation. The
  identity lines name the selected compiler's `--version` first line and
  `-dumpmachine` first line (or `unknown` when unavailable), and a passing
  result applies only to that compiler, target and fixed flags. The fixture's
  values (size 40, alignment 8, only offsets 0 and 32) are consistent with an
  LP64 target where `uint64_t` has alignment 8 and `uint32_t` has alignment 4;
  another target's compiler determines its own result.
- The harness does not derive an arbitrary layout from C source or
  declarations. The table is supplied, and only the types written in its
  `struct` and `field` directives are emitted into the probe.
- The harness does not check the width of an individual field type
  independently of the struct layout. It reports only the struct's size and
  alignment and the listed field offsets, not `sizeof` of scalar or composite
  field types.
- Padding and gaps are not enumerated or checked directly. The compiler may
  insert padding between fields and at the end of a struct; a table that lists
  only a subset of a struct's fields checks the listed offsets and the overall
  size and alignment, and says nothing about unlisted fields or gaps. To make a
  layout check meaningful, the table must list the complete ordered field
  sequence, including explicit padding fields where a gap must be covered.
- The harness involves no Lean or Lake command and does not read Lean sources.
  It changes no Lean definition, theorem, registry, checker or C semantics.
- No network, clock or external service beyond the local C compiler is used;
  ordinary shell utilities (`mktemp`, `rm`) manage the temporary directory,
  and the check writes only to that temporary directory and the caller-selected
  record path.

## 9. Trust boundary

The harness records the compiler, target and flags and checks that the compiler's sizeof, _Alignof and offsetof results for the supplied table match its recorded values; passing it is an ABI assumption about that compiler and target, not a proof of the Lean layout table.

Lean layout tables (LayoutRegistry, shippedRegistry and supplied registries) remain trusted inputs to typing and layoutOK; the harness neither checks nor extends structInfo.

The sync_sem_t fixture table records size 40, alignment 8, limbs (u64[4]) at offset 0 and len (u32) at offset 32, matching the supplied sync_sem_t registry in tests/layout/LayoutFixture.lean; the shipped structInfo table still has no sync_sem_t entry.

The supplied `sync_sem_t` registry in `tests/layout/LayoutFixture.lean` and the
other supplied registries remain the Lean frontend's explicit layout inputs;
`shippedRegistry` and `structInfo` are unchanged, and the shipped table still
refuses a `sync_sem_t` layout absent a supplied registry entry. A passing
harness invocation is an assumption about the compiler, target and flags
named in its identity lines, validated only for the supplied table; it adds no
checked Lean layout entry and no compiler-correctness proof. The fixed
compile-time layout probes under `c/*/layout_probe.c` and the JSON parser ABI
smoke `tests/checks/abi.sh` are separate checks with their own fixed inputs and
are not replaced by this harness.
