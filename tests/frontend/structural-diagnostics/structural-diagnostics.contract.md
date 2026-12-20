### F13 — excluded structural diagnostics

Struct definitions, anonymous structs and dot member access stay outside the
admitted source subset, but each refused form carries one stable diagnostic:
the reason the form is excluded, at the refused node's construct and position.
Named field-list struct definitions and anonymous structs are distinguished,
and every dot member route (statement expression, value expression, assignment
lvalue, assignment lvalue to a call destination, statement and operand
address-of, statement and inline post-increment) reports `CabsEmemberof` at
the member `.` position with one detail. Pointer
depth, unknown struct tags, by-value struct objects, malformed layout registries
and `_Atomic` refusals keep their exact diagnostic.

**Actor.** A developer running the harness from the repository root.

**External boundary.** The process boundary of `bash
tests/frontend/structural-diagnostics/check.sh` (no arguments; any argument
exits 2). The observable is the script's exit status (0 every row passed, 1 row
failure, 2 usage or setup error), its `PASS <row>` and `FAIL <row>: <detail>`
lines, and the final `N passed, M failed` line. The script resolves the
repository root, builds `Sealean.C.Frontend.Parser`,
`Sealean.C.Frontend.Translate` and `Sealean.C.Source.Program` through `lake`,
runs `lake env lean --run
tests/frontend/structural-diagnostics/StructuralDiagnosticsRun.lean`, writes
only `.lake`, and exits with the driver's status. The driver reads checked-in
`.c.i` fixtures relative to the repository root and calls only the public
entry points `Parser.parseUnit`, `Translate.translateUnit`,
`Translate.translateUnitWith` and the existing Cabs constructors
`translation_unit`, `FunDef`, `specifiers`, `type_name`, `.TSpec_Atomic` and
`.Q_Atomic`.

**Inputs.**

| path | role |
| --- | --- |
| `tests/frontend/structural-diagnostics/check.sh` | the harness: builds the three modules and runs the driver |
| `tests/frontend/structural-diagnostics/StructuralDiagnosticsRun.lean` | the driver and its eighteen rows |
| `tests/frontend/structural-diagnostics/struct-definition.c.i` | `# 1 "structural-diagnostics/struct-definition.c"`, `void f(void) { struct S { int x; } v; }` |
| `tests/frontend/structural-diagnostics/anonymous-struct.c.i` | `# 1 "structural-diagnostics/anonymous-struct.c"`, `void f(void) { struct { int x; } v; }` |
| `tests/frontend/structural-diagnostics/dot-member-expression.c.i` | `# 1 "structural-diagnostics/dot-member-expression.c"`, `void f(void) { int x; int z; z = x.y; }` |
| `tests/frontend/structural-diagnostics/dot-member-lvalue.c.i` | `# 1 "structural-diagnostics/dot-member-lvalue.c"`, `void f(void) { int x; x.y = 1; }` |
| `tests/frontend/structural-diagnostics/dot-member-address-statement.c.i` | `# 1 "structural-diagnostics/dot-member-address-statement.c"`, `void f(void) { int x; &x.y; }` |
| `tests/frontend/structural-diagnostics/dot-member-address-value.c.i` | `# 1 "structural-diagnostics/dot-member-address-value.c"`, `void f(void) { int x; int *p; p = &x.y; }` |
| `tests/frontend/structural-diagnostics/dot-member-postincr.c.i` | `# 1 "structural-diagnostics/dot-member-postincr.c"`, `void f(void) { int x; x.y++; }` |
| `tests/frontend/structural-diagnostics/dot-member-postincr-value.c.i` | `# 1 "structural-diagnostics/dot-member-postincr-value.c"`, `void f(void) { int x; int z; z = x.y++; }` |
| `tests/frontend/structural-diagnostics/dot-member-call-destination.c.i` | `# 1 "structural-diagnostics/dot-member-call-destination.c"`, `void g(void) { }`, `void f(void) { int x; x.y = g(); }` |
| `tests/frontend/structural-diagnostics/struct-object.c.i` | `# 1 "structural-diagnostics/struct-object.c"`, `void f(void) { struct Wal x; }` |
| `tests/frontend/structural-diagnostics/struct-layout.c.i` | `# 1 "structural-diagnostics/struct-layout.c"`, `void f(void) { struct sync_sem_t *s; }` |
| `tests/frontend/structural-diagnostics/atomic-base.c.i` | `# 1 "structural-diagnostics/atomic-base.c"`, `void f(void) { }` |
| `tests/frontend/refusal/memberof.c.i` | base-existing preservation control: `# 1 "refusal/memberof.c"`, `void f(void) { int x; x.y; }` |
| `tests/frontend/refusal/ptr-depth2.c.i` | base-existing preservation control: `# 1 "refusal/ptr-depth2.c"`, `void f(void) { int **p; }` |
| `tests/frontend/refusal/struct-type.c.i` | base-existing preservation control: `# 1 "refusal/struct-type.c"`, `void f(void) { struct S x; }` |
| `tests/parser/refusal/atomic-qual.c.i` | base-existing preservation control: `# 1 "refusal/atomic-qual.c"`, `_Atomic int x;` |
| `tests/parser/refusal/atomic-type.c.i` | base-existing preservation control: `# 1 "refusal/atomic-type.c"`, `_Atomic(int) x;` |
| `Sealean/C/Frontend/Translate.lean` | the subject under test |
| `Sealean/C/Frontend/Parser.lean` | read-only input; fixes the parsed Cabs forms and their positions |
| `Sealean/C/Source/Typing.lean` | read-only input; fixes the shipped layout registry and `LayoutRegistry.extend` |

**Observable outcome.** The command exits 0, stdout carries one `PASS <row>`
line for each of the eighteen rows below, and the total line is `18 passed,
0 failed`. Every translate row requires parse success, then `translateUnit` or
`translateUnitWith` returning an error; a returned program fails the row with
`snippet translated instead of refusing`. Each translate row asserts the exact
kind `unsupportedConstruct`, construct, file, line, column and exact detail; a
mismatch prints both sides prefixed `kind:`, `construct:`, `position:` or
`detail:`. The two parser rows require a parse error and assert exact kind,
construct, file, line and column (`ParseError` has no detail field). The rows
are:

1. **`struct-definition-detail`** — `parseUnit
   "structural-diagnostics/struct-definition.c"` returns `ok tu`;
   `translateUnit tu` returns an error with kind `.unsupportedConstruct`,
   construct `TSpec_struct`, file `structural-diagnostics/struct-definition.c`,
   line 1, column 16 (the `struct` specifier), and detail `struct definition is
   outside the admitted source subset`.
2. **`anonymous-struct-detail`** — `parseUnit
   "structural-diagnostics/anonymous-struct.c"` returns `ok tu`;
   `translateUnit tu` returns an error with `.unsupportedConstruct`,
   `TSpec_struct`, file `structural-diagnostics/anonymous-struct.c`, line 1,
   column 16, and detail `anonymous struct is outside the admitted source
   subset`.
3. **`dot-member-existing-statement`** — `parseUnit "refusal/memberof.c"`
   returns `ok tu`; `translateUnit tu` returns an error with
   `.unsupportedConstruct`, construct `CabsEmemberof`, file
   `refusal/memberof.c`, line 1, column 24 (the `.` member position), and
   detail `dot member access is outside the admitted source subset`.
4. **`dot-member-expression`** — `parseUnit
   "structural-diagnostics/dot-member-expression.c"` returns `ok tu`;
   `translateUnit tu` returns an error with `.unsupportedConstruct`,
   `CabsEmemberof`, file `structural-diagnostics/dot-member-expression.c`,
   line 1, column 35 (the `.` in `z = x.y`), and detail `dot member access is
   outside the admitted source subset`.
5. **`dot-member-lvalue`** — `parseUnit
   "structural-diagnostics/dot-member-lvalue.c"` returns `ok tu`;
   `translateUnit tu` returns an error with `.unsupportedConstruct`,
   `CabsEmemberof`, file `structural-diagnostics/dot-member-lvalue.c`, line 1,
   column 24, and detail `dot member access is outside the admitted source
   subset`.
6. **`dot-member-address-statement`** — `parseUnit
   "structural-diagnostics/dot-member-address-statement.c"` returns `ok tu`;
   `translateUnit tu` returns an error with `.unsupportedConstruct`,
   `CabsEmemberof`, file
   `structural-diagnostics/dot-member-address-statement.c`, line 1, column 25
   (the member `.` position), and detail `dot member access is outside the
   admitted source subset`.
7. **`dot-member-address-value`** — `parseUnit
   "structural-diagnostics/dot-member-address-value.c"` returns `ok tu`;
   `translateUnit tu` returns an error with `.unsupportedConstruct`,
   `CabsEmemberof`, file
   `structural-diagnostics/dot-member-address-value.c`, line 1, column 37
   (the `.` in `p = &x.y`), and detail `dot member access is outside the
   admitted source subset`.
8. **`dot-member-postincr`** — `parseUnit
   "structural-diagnostics/dot-member-postincr.c"` returns `ok tu`;
   `translateUnit tu` returns an error with `.unsupportedConstruct`,
   `CabsEmemberof`, file `structural-diagnostics/dot-member-postincr.c`, line
   1, column 24, and detail `dot member access is outside the admitted source
   subset`.
9. **`dot-member-postincr-value`** — `parseUnit
   "structural-diagnostics/dot-member-postincr-value.c"` returns `ok tu`;
   `translateUnit tu` returns an error with `.unsupportedConstruct`,
   `CabsEmemberof`, file
   `structural-diagnostics/dot-member-postincr-value.c`, line 1, column 35
   (the `.` in `z = x.y++`), and detail `dot member access is outside the
   admitted source subset`.
10. **`dot-member-call-destination`** — `parseUnit
    "structural-diagnostics/dot-member-call-destination.c"` returns `ok tu`;
    `translateUnit tu` returns an error with `.unsupportedConstruct`,
    `CabsEmemberof`, file
    `structural-diagnostics/dot-member-call-destination.c`, line 2, column 24
    (the `.` in `x.y = g()`), and detail `dot member access is outside the
    admitted source subset`.
11. **`pointer-depth-detail`** — `parseUnit "refusal/ptr-depth2.c"` returns
    `ok tu`; `translateUnit tu` returns an error with `.unsupportedConstruct`,
    `PDecl`, file `refusal/ptr-depth2.c`, line 1, column 21 (the inner
    pointer), and detail `pointer depth two or more`.
12. **`struct-tag-unknown-detail`** — `parseUnit "refusal/struct-type.c"`
    returns `ok tu`; `translateUnit tu` returns an error with
    `.unsupportedConstruct`, `TSpec_struct`, file `refusal/struct-type.c`,
    line 1, column 16, and detail `struct tag S is outside the layout
    registry`.
13. **`struct-object-byvalue`** — `parseUnit
    "structural-diagnostics/struct-object.c"` returns `ok tu`; `translateUnit
    tu` returns an error with `.unsupportedConstruct`, `Declaration_base`,
    file `structural-diagnostics/struct-object.c`, line 1, column 27 (the `x`
    declarator), and detail `a struct-typed object declaration`.
14. **`registry-layout-detail`** — `parseUnit
    "structural-diagnostics/struct-layout.c"` returns `ok tu`; `translateUnitWith
    badSyncRegistry tu` returns an error with `.unsupportedConstruct`,
    `TSpec_struct`, file `structural-diagnostics/struct-layout.c`, line 1,
    column 16, and detail `struct sync_sem_t: field len at offset 34 is not
    aligned to 4`, where `badSyncRegistry` is `LayoutRegistry.extend
    shippedRegistry` with `sync_sem_t` mapped to `(40, 8, [("limbs", 0, .array
    .u64 4), ("len", 34, .u32)])`.
15. **`atomic-qual-parse`** — `parseUnit "refusal/atomic-qual.c"` returns an
    error with kind `.unsupportedConstruct`, construct `Q_Atomic`, file
    `refusal/atomic-qual.c`, line 1, column 1.
16. **`atomic-type-parse`** — `parseUnit "refusal/atomic-type.c"` returns an
    error with `.unsupportedConstruct`, construct `TSpec_Atomic`, file
    `refusal/atomic-type.c`, line 1, column 1.
17. **`atomic-qual-translate`** — `parseUnit
    "structural-diagnostics/atomic-base.c"` returns `ok tu`; appending
    `.Q_Atomic` to the parsed `FunDef`'s `specs.type_qualifiers` and calling
    `translateUnit` returns an error with `.unsupportedConstruct`, construct
    `Q_Atomic`, file `structural-diagnostics/atomic-base.c`, line 1, column 1,
    and detail `Q_Atomic`.
18. **`atomic-type-translate`** — the same parsed unit, with
    `[.TSpec loc (.TSpec_Atomic tn)]` and `tn : type_name := .Type_name
    (.Attrs []) [] [] [] none` appended to the parsed `FunDef`'s
    `specs.type_specifiers` at the function's `loc`, returns through
    `translateUnit` an error with `.unsupportedConstruct`, construct
    `TSpec_Atomic`, file `structural-diagnostics/atomic-base.c`, line 1,
    column 1, and detail `type specifier TSpec_Atomic`.

A failed row prints `FAIL <row>: <detail>` on stderr and the harness exits 1;
an unreadable fixture or build failure exits 2.

**Expected failure before the change.** At revision
`4471d2a7ab992d796ec222a34874b6d7b018029b` the structural forms are refused,
but with the generic per-route detail strings: rows 1 and 2 observe detail
`type specifier TSpec_struct`; row 3 observes `CabsEmemberof` with detail
`expression statement` at `refusal/memberof.c:1:24`; row 4 observes
`CabsEmemberof` with `expression form` at `1:35`; rows 5, 8 and 9 observe
`CabsEmemberof` with `assignment target` at `1:24`, `1:24` and `1:35`; rows 6
and 7 observe construct `CabsAddress` at the `&` position (`1:23` and `1:35`)
with detail `expression statement` and `address-of operand`; row 10 observes
construct `CabsEassign` at
`structural-diagnostics/dot-member-call-destination.c:2:27` with detail `call
destination`. Rows 1-10 fail their own assertions and rows 11-18 pass, so the
total is `8 passed, 10 failed` with exit status 1.

At revision `01738be42ea8f8b6fff817db0b1c0f6148689996` before the
call-destination arm, row 10 alone fails: `translateUnit` returns
`CabsEassign` at `2:27` with detail `call destination` instead of
`CabsEmemberof` at `2:24` with the dot-member detail, and rows 1-9 and 11-18
pass, so the total is `17 passed, 1 failed` with exit status 1. After the
change all eighteen rows pass, so the total is `18 passed, 0 failed` with exit
status 0.

**Focused command** (from the repository root):

```sh
bash tests/frontend/structural-diagnostics/check.sh
```

It needs Lean and the built library only; no gcc, runtime, oracle, network or
model is involved.

**Mock shape.** None. Every input is checked-in `.c.i` fixture bytes, a closed
`LayoutRegistry` value, or a closed Cabs term built with existing constructors
from a parsed empty function. No network, clock, model, service, oracle or
mutable global is consulted. The only boundaries are the harness invoking
`lake` and the driver reading fixtures and calling the public parser and
translator entry points.

**Preservation controls.** Rows 11-14 pin the composed structural diagnostics
that are not being changed: pointer depth two or more (`PDecl`), an unknown
struct tag (`TSpec_struct`), a by-value struct-typed object declaration
(`Declaration_base`), and a malformed `sync_sem_t` layout registry entry
(`TSpec_struct`) with exact details. Rows 15-18 pin that parser `_Atomic`
refusal (`Q_Atomic` and `TSpec_Atomic` at `refusal/atomic-*.c:1:1`) and direct
Cabs `_Atomic` translation refusals keep their exact construct, position and
detail. Existing frontend translation refusals preserve their kind, construct
and position: the manifest rows for `struct-definition`, `anonymous-struct`,
`struct-type`, `ptr-depth2` and `memberof` keep their entries and twins, the
other refusal rows are unchanged, and the parser refusal rows for `atomic-qual`
and `atomic-type` are unchanged. The layout and field-store checks keep their
exact `TSpec_struct`, `offsetof` and malformed-registry detail strings, and no
new constructors or parser change is introduced.

**Scope of this section.** It binds this harness, its eighteen rows and the
fixtures they read. This file is documentation and gates nothing: `check.sh`
never reads it.
