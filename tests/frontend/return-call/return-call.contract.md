### F9 — return of a call

A direct call in `return` position is lowered: a non-void result is bound by a
scoped temporary `@ret:<callee>:<line>:<col>` at the call's position and
returned; a void result is the call followed by a value-less return with no
temporary; library, extern-registry and program callees are distinguished, and
string-argument hoisting composes with the lowering. An undefined or
prototype-only callee returned directly, and a returned call whose callee is
not an identifier, stay refused.

**Actor.** A developer running the scenario harness from the repository root.

**External boundary.** The process boundary of `bash
tests/frontend/return-call/check.sh` (no arguments; any argument exits 2). The
observable is the script's exit status (0 every row passed, 1 row failure, 2
usage or setup error), its `PASS <row>` and `FAIL <row>: <detail>` lines, and
the final `N passed, M failed` line. The script builds
`Sealean.C.Frontend.Parser`, `Sealean.C.Frontend.Translate` and
`Sealean.C.Source.Program` through `lake` and runs `lake env lean --run
tests/frontend/return-call/ReturnCallRun.lean`; the driver reads checked-in
`.c.i` fixture bytes and calls only the public `Parser.parseUnit`,
`Translate.translateUnit`, `Translate.translateUnitWithExtern`,
`Source.checkProgram` and `Source.checkProgramWithExtern`, with
`shippedRegistry` and `defaultExternRegistry`.

**Inputs.**

| path | role |
| --- | --- |
| `tests/frontend/return-call/check.sh` | the harness: builds the three modules and runs the driver |
| `tests/frontend/return-call/ReturnCallRun.lean` | the driver and its eleven rows |
| `tests/frontend/return-call/program.c.i` | the admitted program return-call fixture: `# 1 "return-call/program.c"`, `int id(int x) { return x; }`, `int f(int x) { return id(x); }` |
| `tests/frontend/return-call/forward.c.i` | the forward reference fixture: `# 1 "return-call/forward.c"`, `int f(int x) { return id(x); }`, `int id(int x) { return x; }` |
| `tests/frontend/return-call/lib.c.i` | the admitted library return-call fixture: `# 1 "return-call/lib.c"`, `_Bool check(unsigned char *p, unsigned long lo, unsigned long count) { return have_sub_uids(p, lo, count); }` |
| `tests/frontend/return-call/malloc.c.i` | the admitted allocator return-call fixture: `# 1 "return-call/malloc.c"`, `unsigned char *alloc(unsigned long n) { return malloc(n); }` |
| `tests/frontend/return-call/registry.c.i` | the admitted registry return-call fixture: `# 1 "return-call/registry.c"`, `unsigned char *resize(unsigned char *p, unsigned long n) { return realloc(p, n); }` |
| `tests/frontend/return-call/void.c.i` | the admitted void return-call fixture: `# 1 "return-call/void.c"`, `void log_msg(unsigned char *msg) { }`, `void notify(unsigned char *msg) { return log_msg(msg); }` |
| `tests/frontend/return-call/string.c.i` | the admitted string-argument return-call fixture: `# 1 "return-call/string.c"`, `void log_msg(unsigned char *msg) { }`, `void notify(void) { return log_msg("hi"); }` |
| `tests/frontend/return-call/undefined.c.i` | the undefined return-callee fixture: `# 1 "return-call/undefined.c"`, `int f(void) { return missing(); }` |
| `tests/frontend/return-call/prototype.c.i` | the prototype-only return-callee fixture: `# 1 "return-call/prototype.c"`, `int g(void);`, `int f(void) { return g(); }` |
| `tests/frontend/return-call/nondirect.c.i` | the non-direct return-callee fixture: `# 1 "return-call/nondirect.c"`, `int f(void) { return f()(); }` |
| `tests/frontend/refusal/call-expr.c.i` | the preservation-control fixture, read in place: `# 1 "refusal/call-expr.c"`, `void f(void) { return g(); }` |
| `Sealean/C/Frontend/Translate.lean` | the subject under test |
| `Sealean/C/Frontend/Parser.lean` | read-only input; fixes the parsed Cabs forms and their positions |

**Observable outcome.** The command exits 0, stdout carries `PASS
return-call-program`, `PASS return-call-forward`, `PASS return-call-lib`,
`PASS return-call-malloc`, `PASS return-call-registry`, `PASS
return-call-void`, `PASS return-call-string`, `PASS return-call-undefined`,
`PASS call-expr-preserved`, `PASS return-call-prototype` and `PASS
return-call-nondirect`, and the total line is `11 passed, 0 failed`. Every
positive row requires parse success, translation success, the source checker's
acceptance and exact structural equality with the stated `Program`; every
refusal row requires the stated kind, construct, file, line and column and a
non-empty detail. The driver's assertions are:

1. **`return-call-program`** — `parseUnit "return-call/program.c"` returns `ok
   tu`; `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p`
   equals the expected program with two functions in order: `id : int →
   [x: int]` with body `.ret (some (.var "x" .int))`; and `f : int → [x: int]`
   with body `.block (.seq (.decl "@ret:id:2:25" .int (.undef .int)) (.seq
   (.call "id" [.var "x" .int] (some ("@ret:id:2:25", .int))) (.ret (some (.var
   "@ret:id:2:25" .int)))))`. The temporary declaration type `.int`, the call
   destination pair and the returned variable all bind to the callee `id` and
   its argument `x`; the temporary name follows `@ret:<callee>:<line>:<col>` at
   the call's position.
2. **`return-call-forward`** — `parseUnit "return-call/forward.c"` returns `ok
   tu`; `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p`
   equals the expected program with `f` first, its body using `@ret:id:1:25`
   and `.call "id"` followed by `.ret (some (.var "@ret:id:1:25" .int))`, and
   `id` second. The prepass resolves the later-defined `id` return type without
   changing declaration order or checker acceptance.
3. **`return-call-lib`** — `parseUnit "return-call/lib.c"` returns `ok tu`;
   `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p` equals
   the expected program with `check : u8 → [p: ptr u8, lo: u64, count: u64]`
   and body `.block (.seq (.decl "@ret:have_sub_uids:1:92" .u8 (.undef .u8))
   (.seq (.externCall "have_sub_uids" [.var "p" (.ptr .u8), .var "lo" .u64,
   .var "count" .u64] (some ("@ret:have_sub_uids:1:92", .u8))) (.ret (some
   (.var "@ret:have_sub_uids:1:92" .u8)))))`. The call is `.externCall` because
   `have_sub_uids` is in the library signature table.
4. **`return-call-malloc`** — `parseUnit "return-call/malloc.c"` returns `ok
   tu`; `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p`
   equals the expected program with `alloc : ptr u8 → [n: u64]` and body
   `.block (.seq (.decl "@ret:malloc:1:54" (.ptr .void) (.undef (.ptr .void)))
   (.seq (.externCall "malloc" [.var "n" .u64] (some ("@ret:malloc:1:54", .ptr
   .void))) (.ret (some (.var "@ret:malloc:1:54" (.ptr .void))))))`. The
   returned `.ptr .void` temporary is assignable to the function's `.ptr .u8`
   return type.
5. **`return-call-registry`** — `parseUnit "return-call/registry.c"` returns
   `ok tu`; `translateUnitWithExtern shippedRegistry defaultExternRegistry tu`
   returns `ok p`; `checkProgramWithExtern shippedRegistry
   defaultExternRegistry p` returns `ok ()`; and `p` equals the expected
   program with `resize : ptr u8 → [p: ptr u8, n: u64]` and body `.block (.seq
   (.decl "@ret:realloc:1:74" (.ptr .void) (.undef (.ptr .void))) (.seq
   (.externCall "realloc" [.var "p" (.ptr .u8), .var "n" .u64] (some
   ("@ret:realloc:1:74", .ptr .void))) (.ret (some (.var "@ret:realloc:1:74"
   (.ptr .void))))))`. `realloc` is outside the frozen library table and
   exercised through the registry-aware route.
6. **`return-call-void`** — `parseUnit "return-call/void.c"` returns `ok tu`;
   `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p` equals
   the expected program with `log_msg : void → [msg: ptr u8]` and body
   `.ret none`, and `notify : void → [msg: ptr u8]` with body `.block (.seq
   (.call "log_msg" [.var "msg" (.ptr .u8)] none) (.ret none))`. No result
   temporary is declared for the void call. A `void` body whose right spine is
   not already `.ret none` is normalized by the adapter (`empty/`.skip` ->
   `.ret none`; non-empty -> `.seq body (.ret none)`), so `log_msg`'s empty
   body is `.ret none` while the explicit-return `notify` body is unchanged.
7. **`return-call-string`** — `parseUnit "return-call/string.c"` returns `ok
   tu`; `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p`
   equals the expected program with `log_msg` as in row 6 (body `.ret none`)
   and `notify : void → []` with body `.block (.seq (.declArray "@str:2:36"
   .u8 3 (some [.num 104
   .int, .num 105 .int, .num 0 .int])) (.seq (.call "log_msg"
   [.addrOfIndex (.var "@str:2:36" (.array .u8 3)) (.num 0 .int) (.ptr .u8)]
   none) (.ret none)))`. The string argument is hoisted through the shared
   call-argument path and the hoisted bytes bind to the call argument.
8. **`return-call-undefined`** — `parseUnit "return-call/undefined.c"` returns
   `ok tu`; `translateUnit tu` returns an error whose kind is
   `.unsupportedConstruct`, construct is `CabsEcall`, file is
   `return-call/undefined.c`, line is 1, column is 29 (the call's position),
   and detail is non-empty. An undefined or prototype-only callee is never
   admitted by return-call lowering.
9. **`call-expr-preserved`** — `parseUnit "refusal/call-expr.c"` returns `ok
   tu`; `translateUnit tu` returns an error whose kind is
   `.unsupportedConstruct`, construct is `CabsEcall`, file is
   `refusal/call-expr.c`, line is 1, column is 24 (the call's position), and
   the detail is non-empty. The existing direct-return undefined-call refusal
   is unchanged.
10. **`return-call-prototype`** — `parseUnit "return-call/prototype.c"` returns
   `ok tu`; `translateUnit tu` returns an error whose kind is
   `.unsupportedConstruct`, construct is `CabsEcall`, file is
   `return-call/prototype.c`, line is 2, column is 23 (the call's position
   after `g`), and detail is non-empty. The prototype `int g(void);` is
   ignored by translation and is not recorded as a function definition, so a
   prototype-only callee is never admitted by return-call lowering.
11. **`return-call-nondirect`** — `parseUnit "return-call/nondirect.c"` returns
   `ok tu`; `translateUnit tu` returns an error whose kind is
   `.unsupportedConstruct`, construct is `CabsEcall`, file is
   `return-call/nondirect.c`, line is 1, column is 25 (the outer call's
   position after the inner `f()`), and detail is non-empty. The outer call's
   callee is the inner call expression rather than an identifier, so the
   direct-return-call lowering refuses it as `CabsEcall`.

A failed row prints `FAIL <row>: <detail>` on stderr and the harness exits 1; a
returned program where a refusal is expected prints `snippet translated instead
of refusing`; a kind, construct or position difference prints both sides as
`<kind> <construct> at <file>:<line>:<col>`, prefixed by `kind:`, `construct:`
or `position:`; an empty detail prints `refusal detail is empty`; a failed
checker prints `checkProgram is false`; a failed registry checker prints
`checkProgramWithExtern failed: <detail>`; a mismatched program prints the
translated program; an unreadable fixture or build failure exits 2.

**Expected failure before the change.** At revision
`0b52d1becd7c90a11ceda7ef864745efa714c05a` there is no return-call lowering:
translation does not admit a call expression in `return` position and refuses
it as `unsupportedConstruct CabsEcall` at the call's position. Rows 1–7 fail
their own assertions with that refusal, including the registry route and the
void and string hoist shapes; rows 8–11 pass as base-green refusal controls at
the same positions (`return-call/undefined.c:1:29`, `refusal/call-expr.c:1:24`,
`return-call/prototype.c:2:23`, `return-call/nondirect.c:1:25`). The harness
reaches the rows and exits 1 with `4 passed, 7 failed`.

**Focused command** (from the repository root):

```sh
bash tests/frontend/return-call/check.sh
```

It needs Lean and the built library only; no gcc, runtime, oracle, network or
model is involved.

**Mock shape.** None. The inputs are checked-in `.c.i` fixture bytes and the
built library; the only boundaries are `check.sh` invoking `lake` and the driver
reading the fixtures. There is no clock, network, model, service or mutable
global to fake.

**Preservation controls.** The base-existing
`tests/frontend/refusal/call-expr.c.i` (`return g();` at `refusal/call-expr.c:1:24`)
stays refused, pinned by row `call-expr-preserved`; the undefined callee
`return missing();` stays refused at `return-call/undefined.c:1:29`, pinned by
row `return-call-undefined`; a prototype-only callee `return g();` stays
refused at `return-call/prototype.c:2:23`, pinned by row
`return-call-prototype`; and a non-direct callee `return f()();` stays refused
at `return-call/nondirect.c:1:25`, pinned by row `return-call-nondirect`.
Existing parser, translator and checker APIs and
the existing `tests/frontend` refusal, unit and oracle fixtures are unchanged;
no new Cabs, expression or statement constructor is introduced, and no
statement or expression lowering outside a return-position call changes its
shape, apart from the void fall-off normalization: a `void` body whose right
spine does not already end in `.ret none` is emitted as `.ret none` when empty
and as `.seq body (.ret none)` otherwise.

**Scope of this section.** It binds the return-call scenario harness, its
eleven rows and the fixtures they read. This file is documentation and gates
nothing: `check.sh` never reads it.
