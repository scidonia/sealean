### F10 — expression-position post-increment

A value-position post-increment in an unconditionally evaluated context is
lowered by the translator to a deterministic temporary `@post:<line>:<col>`
holding the pre-increment read, followed by a single increment of the lvalue,
with the surrounding expression continuing on the old value. The admitted
contexts are assignment right-hand sides and declaration initializers
(including a `for`-initializer assignment right-hand side), `if` conditions,
assignment lvalue index/base expressions (including a `for`-initializer
lvalue), direct return expressions, and operands of unconditionally evaluated
arithmetic, comparison, shift, unary, cast and index expressions.
Post-increment in a loop condition
(`while`/`do`/`for`), a short-circuit right operand (`&&`/`||`), a conditional
arm (`?:`), a `sizeof` operand and a nested lvalue subexpression is refused
with `unsupportedConstruct CabsEpostincr` and one stable detail per excluded
context. Statement-level post-increment and `for`-update post-increment keep
their existing lowering, and value-position post-decrement stays refused.

**Actor.** A developer running the scenario harness from the repository root.

**External boundary.** The process boundary of `bash
tests/frontend/post-incr/check.sh` (no arguments; any argument exits 2). The
observable is the script's exit status (0 every row passed, 1 row failure, 2
usage or setup error), its `PASS <row>` and `FAIL <row>: <detail>` lines, and
the final `N passed, M failed` line. The script resolves the repository root,
builds `Sealean.C.Frontend.Parser`, `Sealean.C.Frontend.Translate` and
`Sealean.C.Source.Program` through `lake`, and runs `lake env lean --run
tests/frontend/post-incr/PostIncrRun.lean`; the driver reads checked-in `.c.i`
fixture bytes relative to the repository root and calls only the public
`Parser.parseUnit`, `Translate.translateUnit` and `Source.checkProgram`.

**Inputs.**

| path | role |
| --- | --- |
| `tests/frontend/post-incr/check.sh` | the harness: builds the three modules and runs the driver; no mode flags |
| `tests/frontend/post-incr/PostIncrRun.lean` | the driver and its seventeen rows |
| `tests/frontend/post-incr/assign.c.i` | `# 1 "post-incr/assign.c"`, `void f(void) { int x; int y; x = y++; }` |
| `tests/frontend/post-incr/for-init.c.i` | `# 1 "post-incr/for-init.c"`, `void f(void) { int i; int y; for (i = y++; i < 3; i++) { i = 1; } }` |
| `tests/frontend/post-incr/decl.c.i` | `# 1 "post-incr/decl.c"`, `void f(void) { int y; int x = y++; }` |
| `tests/frontend/post-incr/if.c.i` | `# 1 "post-incr/if.c"`, `void f(int n) { int i; if (i++ < n) { i = 0; } }` |
| `tests/frontend/post-incr/index.c.i` | `# 1 "post-incr/index.c"`, `void f(void) { unsigned char a[2]; int i; int v; a[i++] = v; }` |
| `tests/frontend/post-incr/return.c.i` | `# 1 "post-incr/return.c"`, `int f(void) { int y; return y++; }` |
| `tests/frontend/post-incr/pointer.c.i` | `# 1 "post-incr/pointer.c"`, `unsigned char *f(unsigned char *p) { return p++; }` |
| `tests/frontend/post-incr/field.c.i` | `# 1 "post-incr/field.c"`, `unsigned long f(struct map_range *m) { return m->upper++; }` |
| `tests/frontend/post-incr/loop-cond.c.i` | `# 1 "post-incr/loop-cond.c"`, `void f(void) { int i; while (i++) { } }` |
| `tests/frontend/post-incr/for-cond.c.i` | `# 1 "post-incr/for-cond.c"`, `void f(void) { int i; for (i = 0; i++; i++) { } }` |
| `tests/frontend/post-incr/short-circuit.c.i` | `# 1 "post-incr/short-circuit.c"`, `void f(void) { int x; int y; x = y && y++; }` |
| `tests/frontend/post-incr/conditional-arm.c.i` | `# 1 "post-incr/conditional-arm.c"`, `void f(void) { int x; int c; int y; x = c ? y++ : 0; }` |
| `tests/frontend/post-incr/sizeof.c.i` | `# 1 "post-incr/sizeof.c"`, `void f(void) { int y; unsigned long n; n = sizeof(y++); }` |
| `tests/frontend/post-incr/nested-lvalue.c.i` | `# 1 "post-incr/nested-lvalue.c"`, `void f(void) { int a[2]; int i; int x; x = a[i++]++; }` |
| `tests/frontend/post-incr/stmt-postincr.c.i` | `# 1 "post-incr/stmt-postincr.c"`, `void f(void) { int i; i++; }` |
| `tests/frontend/post-incr/for-postincr.c.i` | `# 1 "post-incr/for-postincr.c"`, `void f(void) { int i; for (i = 0; i < 3; i++) { i = 1; } }` |
| `tests/frontend/post-incr/value-postdecr.c.i` | `# 1 "post-incr/value-postdecr.c"`, `void f(void) { int x; int y; x = y--; }` |
| `Sealean/C/Frontend/Translate.lean` | the subject under test |
| `Sealean/C/Frontend/Parser.lean` | read-only input; fixes the parsed Cabs forms and their positions |

The driver parses each fixture with the input path matching its directive
(`post-incr/assign.c`, `post-incr/decl.c`, …), so translation errors report
`post-incr/<name>.c:1:<col>`. The parser records a postfix `++` at the `++`
token and the parenthesized `sizeof` operand at its `(` token, so
`sizeof(y++)` refuses at `1:50` and the inner `i++` of `a[i++]++` refuses at
`1:47`.

**Observable outcome.** The command exits 0, stdout carries `PASS
post-incr-assign`, `PASS post-incr-decl`, `PASS post-incr-if`, `PASS
post-incr-index`, `PASS post-incr-return`, `PASS post-incr-pointer`, `PASS
post-incr-field`, `PASS post-incr-loop-cond`, `PASS post-incr-for-cond`, `PASS
post-incr-short-circuit`, `PASS post-incr-conditional-arm`, `PASS
post-incr-sizeof`, `PASS post-incr-nested-lvalue`, `PASS post-incr-stmt`,
`PASS post-incr-for-update`, `PASS post-incr-value-postdecr` and `PASS
post-incr-for-init`, and the total line is `17 passed, 0 failed`. Every
positive row requires parse success, translation success, `checkProgram p =
true`, and exact structural equality
with the stated `Program`. Every excluded-context refusal row requires parse
success, translation refusal (`snippet translated instead of refusing`
otherwise), kind `unsupportedConstruct`, construct `CabsEpostincr`, the named
file, line and column, and the exact stated detail string. The preservation
refusal row requires kind `unsupportedConstruct`, construct `CabsEpostdecr`,
the named file, line and column, and a non-empty detail. The driver's
assertions are:

1. **`post-incr-assign`** — `parseUnit "post-incr/assign.c"` returns `ok tu`;
   `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p` equals
   the expected program:
   ```lean
   { funcs :=
     [ { name := "f", ret := .void, params := [],
         body :=
           .seq
             (.seq (.decl "x" .int (.undef .int))
               (.seq (.decl "y" .int (.undef .int))
                 (.block (.seq
                   (.decl "@post:1:35" .int (.var "y" .int))
                   (.seq
                     (.assign (.var "y" .int)
                       (.arith .add (.var "y" .int) (.num 1 .int) .int))
                     (.assign (.var "x" .int)
                       (.var "@post:1:35" .int)))))))
             (.ret none) } ] }
   ```
   The temporary `@post:1:35` is declared from the pre-increment read `y` at
   the `++` position column 35, the increment runs once, and the assignment
   stores the old value from the temporary. The void body's right spine is not
   already `.ret none`, so the adapter wraps it as `.seq body (.ret none)`.
2. **`post-incr-decl`** — `parseUnit "post-incr/decl.c"` returns `ok tu`;
   `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p` equals:
   ```lean
   { funcs :=
     [ { name := "f", ret := .void, params := [],
         body :=
           .seq
             (.seq (.decl "y" .int (.undef .int))
               (.seq
                 (.seq
                   (.decl "@post:1:32" .int (.var "y" .int))
                   (.assign (.var "y" .int)
                     (.arith .add (.var "y" .int) (.num 1 .int) .int)))
                 (.decl "x" .int (.var "@post:1:32" .int))))
             (.ret none) } ] }
   ```
3. **`post-incr-if`** — `parseUnit "post-incr/if.c"` returns `ok tu`;
   `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p` equals:
   ```lean
   { funcs :=
     [ { name := "f", ret := .void, params := [("n", .int)],
         body :=
           .seq
             (.seq (.decl "i" .int (.undef .int))
               (.block (.seq
                 (.decl "@post:1:29" .int (.var "i" .int))
                 (.seq
                   (.assign (.var "i" .int)
                     (.arith .add (.var "i" .int) (.num 1 .int) .int))
                   (.ite
                     (.cmp .lt (.var "@post:1:29" .int) (.var "n" .int))
                     (.assign (.var "i" .int) (.num 0 .int))
                     .skip)))))
             (.ret none) } ] }
   ```
4. **`post-incr-index`** — `parseUnit "post-incr/index.c"` returns `ok tu`;
   `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p` equals:
   ```lean
   { funcs :=
     [ { name := "f", ret := .void, params := [],
         body :=
           .seq
             (.seq (.declArray "a" .u8 2 none)
               (.seq (.decl "i" .int (.undef .int))
                 (.seq (.decl "v" .int (.undef .int))
                   (.block (.seq
                     (.decl "@post:1:53" .int (.var "i" .int))
                     (.seq
                       (.assign (.var "i" .int)
                         (.arith .add (.var "i" .int) (.num 1 .int) .int))
                       (.assign
                         (.index (.var "a" (.array .u8 2))
                           (.var "@post:1:53" .int) .u8)
                         (.var "v" .int))))))))
             (.ret none) } ] }
   ```
5. **`post-incr-return`** — `parseUnit "post-incr/return.c"` returns `ok tu`;
   `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p` equals:
   ```lean
   { funcs :=
     [ { name := "f", ret := .int, params := [],
         body :=
           .seq (.decl "y" .int (.undef .int))
             (.block (.seq
               (.decl "@post:1:30" .int (.var "y" .int))
               (.seq
                 (.assign (.var "y" .int)
                   (.arith .add (.var "y" .int) (.num 1 .int) .int))
                 (.ret (some (.var "@post:1:30" .int)))))) } ] }
   ```
6. **`post-incr-pointer`** — `parseUnit "post-incr/pointer.c"` returns `ok tu`;
   `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p` equals:
   ```lean
   { funcs :=
     [ { name := "f", ret := .ptr .u8, params := [("p", .ptr .u8)],
         body :=
           .block (.seq
             (.decl "@post:1:46" (.ptr .u8) (.var "p" (.ptr .u8)))
             (.seq
               (.assign (.var "p" (.ptr .u8))
                 (.addrOfIndex (.var "p" (.ptr .u8)) (.num 1 .int)
                   (.ptr .u8)))
               (.ret (some (.var "@post:1:46" (.ptr .u8)))))) } ] }
   ```
   Pointer increment lowers through the existing pointer-compound rule to
   `p = &p[1]`, returning the old pointer.
7. **`post-incr-field`** — `parseUnit "post-incr/field.c"` returns `ok tu`;
   `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p` equals
   the expected program under the shipped layout registry, where `struct
   map_range` is `(24, 8)` and `upper` is offset `0 : u64`:
   ```lean
   { funcs :=
     [ { name := "f", ret := .u64,
         params := [("m", .ptr (.struct "map_range" 24 8))],
         body :=
           .block (.seq
             (.decl "@post:1:55" .u64
               (.fieldLoad (.var "m" (.ptr (.struct "map_range" 24 8)))
                 "upper" 0 .u64))
             (.seq
               (.assign
                 (.index
                   (.addrOfField
                     (.var "m" (.ptr (.struct "map_range" 24 8)))
                     "upper" 0 (.ptr .u64))
                   (.num 0 .int) .u64)
                 (.arith .add
                   (.index
                     (.addrOfField
                       (.var "m" (.ptr (.struct "map_range" 24 8)))
                       "upper" 0 (.ptr .u64))
                     (.num 0 .int) .u64)
                   (.num 1 .int) .u64))
               (.ret (some (.var "@post:1:55" .u64))))) } ] }
   ```
8. **`post-incr-loop-cond`** — `parseUnit "post-incr/loop-cond.c"` returns
   `ok tu`; `translateUnit tu` refuses with kind `unsupportedConstruct`,
   construct `CabsEpostincr`, file `post-incr/loop-cond.c`, line 1, column 31,
   and exact detail `post-increment in a loop condition (while/do/for) is
   outside the admitted expression subset`.
9. **`post-incr-for-cond`** — `parseUnit "post-incr/for-cond.c"` returns
   `ok tu`; `translateUnit tu` refuses with kind `unsupportedConstruct`,
   construct `CabsEpostincr`, file `post-incr/for-cond.c`, line 1, column 36,
   and exact detail `post-increment in a loop condition (while/do/for) is
   outside the admitted expression subset`.
10. **`post-incr-short-circuit`** — `parseUnit "post-incr/short-circuit.c"`
    returns `ok tu`; `translateUnit tu` refuses with kind
    `unsupportedConstruct`, construct `CabsEpostincr`, file
    `post-incr/short-circuit.c`, line 1, column 40, and exact detail
    `post-increment in a short-circuit right operand (&&/||) is outside the
    admitted expression subset`.
11. **`post-incr-conditional-arm`** — `parseUnit
    "post-incr/conditional-arm.c"` returns `ok tu`; `translateUnit tu` refuses
    with kind `unsupportedConstruct`, construct `CabsEpostincr`, file
    `post-incr/conditional-arm.c`, line 1, column 46, and exact detail
    `post-increment in a conditional arm (?:) is outside the admitted
    expression subset`.
12. **`post-incr-sizeof`** — `parseUnit "post-incr/sizeof.c"` returns `ok tu`;
    `translateUnit tu` refuses with kind `unsupportedConstruct`, construct
    `CabsEpostincr`, file `post-incr/sizeof.c`, line 1, column 50 (the
    parenthesized operand's location), and exact detail `post-increment in a
    sizeof operand is outside the admitted expression subset`.
13. **`post-incr-nested-lvalue`** — `parseUnit
    "post-incr/nested-lvalue.c"` returns `ok tu`; `translateUnit tu` refuses
    with kind `unsupportedConstruct`, construct `CabsEpostincr`, file
    `post-incr/nested-lvalue.c`, line 1, column 47 (the inner index
    post-increment), and exact detail `post-increment nested in an lvalue
    subexpression is outside the admitted expression subset`.
14. **`post-incr-stmt`** — `parseUnit "post-incr/stmt-postincr.c"` returns
    `ok tu`; `translateUnit tu` returns `ok p`; `checkProgram p` is true; and
    `p` equals:
    ```lean
    { funcs :=
      [ { name := "f", ret := .void, params := [],
          body :=
            .seq
              (.seq (.decl "i" .int (.undef .int))
                (.assign (.var "i" .int)
                  (.arith .add (.var "i" .int) (.num 1 .int) .int)))
              (.ret none) } ] }
    ```
15. **`post-incr-for-update`** — `parseUnit "post-incr/for-postincr.c"`
    returns `ok tu`; `translateUnit tu` returns `ok p`; `checkProgram p` is
    true; and `p` equals:
    ```lean
    { funcs :=
      [ { name := "f", ret := .void, params := [],
          body :=
            .seq
              (.seq (.decl "i" .int (.undef .int))
                (.seq
                  (.assign (.var "i" .int) (.num 0 .int))
                  (.loop (.cmp .lt (.var "i" .int) (.num 3 .int))
                    (.seq
                      (.assign (.var "i" .int) (.num 1 .int))
                      (.assign (.var "i" .int)
                        (.arith .add (.var "i" .int) (.num 1 .int) .int))))))
              (.ret none) } ] }
    ```
16. **`post-incr-value-postdecr`** — `parseUnit
    "post-incr/value-postdecr.c"` returns `ok tu`; `translateUnit tu` refuses
    with kind `unsupportedConstruct`, construct `CabsEpostdecr`, file
    `post-incr/value-postdecr.c`, line 1, column 35, and a non-empty detail.
17. **`post-incr-for-init`** — `parseUnit "post-incr/for-init.c"` returns
    `ok tu`; `translateUnit tu` returns `ok p`; `checkProgram p` is true; and
    `p` equals the expected program, with the initializer's `.block` sequenced
    once before the loop:
    ```lean
    { funcs :=
      [ { name := "f", ret := .void, params := [],
          body :=
            .seq
              (.seq (.decl "i" .int (.undef .int))
                (.seq (.decl "y" .int (.undef .int))
                  (.seq
                    (.block
                      (.seq
                        (.decl "@post:1:40" .int (.var "y" .int))
                        (.seq
                          (.assign (.var "y" .int)
                            (.arith .add (.var "y" .int) (.num 1 .int) .int))
                          (.assign (.var "i" .int)
                            (.var "@post:1:40" .int)))))
                    (.loop
                      (.cmp .lt (.var "i" .int) (.num 3 .int))
                      (.seq
                        (.assign (.var "i" .int) (.num 1 .int))
                        (.assign (.var "i" .int)
                          (.arith .add (.var "i" .int) (.num 1 .int) .int)))))))
              (.ret none) } ] }
    ```
    The temporary `@post:1:40` reads `y` before the single increment, the
    `for`-initializer assignment stores the old value into `i`, and the
    initializer's `.block` runs once before the loop condition, while the
    loop body and `for`-update lowering are unchanged.

A failed row prints `FAIL <row>: <detail>` on stderr and the harness exits 1; a
returned program where a refusal is expected prints `snippet translated instead
of refusing`; a kind, construct or position difference prints both sides with
`kind:`, `construct:` or `position:`; a detail difference prints `detail:
observed <detail>, wanted <detail>`; an empty detail prints `refusal detail is
empty`; a failed checker prints `checkProgram is false`; a mismatched program
prints the translated program; an unreadable fixture or build failure exits 2.

**Expected failure before the change.** At revision
`7ccb9c595073db94f23940898d07d34e4387758e` there is no value-position
post-increment lowering and no void fall-off normalization: translation
refuses every value-position `CabsEpostincr` at the expression's position as
`unsupportedConstruct CabsEpostincr` with the generic detail `expression form`,
and void bodies are emitted without a terminal `.ret none`. Rows 1–7 and 17
fail their positive assertions at `post-incr/<name>.c:1:<col>` (assign 35,
decl 32, if 29, index 53, return 30, pointer 46, field 55, for-init 40);
excluded-context rows 8–13 fail their stable-detail assertions with the
generic detail (loop condition `loop-cond.c:1:31`, `for-cond.c:1:36`; short
circuit `short-circuit.c:1:40`; conditional arm `conditional-arm.c:1:46`;
`sizeof` `sizeof.c:1:50`), except `nested-lvalue` which refuses the outer
post-increment at `1:50` instead of the inner one at `1:47`; rows 14–15 fail
their expected-program assertions because that revision predates the void
fall-off normalization; and row 16 passes, because value-position
post-decrement already refuses as `unsupportedConstruct CabsEpostdecr` at
`1:35`. The harness reaches the rows and exits 1 with `1 passed, 16 failed`.

**Focused command** (from the repository root):

```sh
bash tests/frontend/post-incr/check.sh
```

It needs Lean and the built library only; no gcc, runtime, oracle, network or
model is involved.

**Mock shape.** None. The inputs are checked-in `.c.i` fixture bytes or a
closed term in the built library; the only boundaries are the harness invoking
`lake` and the driver reading the fixtures. There is no clock, network, model,
service or mutable global to fake.

**Preservation controls.** Statement-level post-increment (`void f(void) { int
i; i++; }`) keeps its existing lowering with no new temporary, pinned by row
`post-incr-stmt`; `for`-update post-increment (`for (i = 0; i < 3; i++)`)
keeps its existing lowering, pinned by row `post-incr-for-update`;
value-position post-decrement (`x = y--;`) stays refused as
`unsupportedConstruct CabsEpostdecr` at `post-incr/value-postdecr.c:1:35`,
pinned by row `post-incr-value-postdecr`. Void bodies whose right spine is not
already `.ret none` are normalized by the adapter (`empty/`.skip` -> `.ret
none`; non-empty -> `.seq body (.ret none)`), pinned by the terminal `.ret
none` wrapper in the void expected programs; non-void bodies are unchanged. No
new `Cabs`, `SExpr`, `SStmt`, `UExpr`, `UStmt` or typing-rule constructor is
introduced, and existing parser, translator and checker APIs are unchanged.

**Scope of this section.** It binds the expression-position post-increment
scenario harness, its seventeen rows and the fixtures they read. This file is
documentation and gates nothing: `check.sh` never reads it.
