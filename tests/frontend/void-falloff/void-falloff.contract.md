### F11 — void fall-off normalization

A `void` function body whose right spine does not already end in a value-less
return is normalized by the adapter to end in one: an empty or `.skip` body is
emitted as `.ret none`, and any other body is emitted as `.seq body (.ret none)`.
A body that already ends in `.ret none`, directly or through `.seq` or `.block`,
is left unchanged, and a non-void body receives no implicit return. The
normalized terminal `.ret none` makes execution return cleanly with the
undefined value instead of faulting `fellOffEnd` at the body boundary.

**Actor.** A developer running the scenario harness from the repository root.

**External boundary.** The process boundary of `bash
tests/frontend/void-falloff/check.sh` (no arguments; any argument exits 2). The
observable is the script's exit status (0 every row passed, 1 row failure, 2
usage or setup error), its `PASS <row>` and `FAIL <row>: <detail>` lines, and
the final `N passed, M failed` line. The script resolves the repository root,
builds `Sealean.C.Frontend.Parser`, `Sealean.C.Frontend.Translate`,
`Sealean.C.Source.Program`, `Sealean.C.Source.Exec` and
`Sealean.C.Source.SourceRun` through `lake`, and runs `lake env lean --run
tests/frontend/void-falloff/VoidFalloffRun.lean`; the driver reads checked-in
`.c.i` fixture bytes relative to the repository root and calls only the public
`Parser.parseUnit`, `Translate.translateUnit`, `Source.checkProgram`,
`Source.initState`, `Source.sRunFun` and `Sealean.Mem.empty`.

**Inputs.**

| path | role |
| --- | --- |
| `tests/frontend/void-falloff/check.sh` | the harness: builds the five modules and runs the driver; no mode flags |
| `tests/frontend/void-falloff/VoidFalloffRun.lean` | the driver and its five rows |
| `tests/frontend/void-falloff/empty.c.i` | `# 1 "void-falloff/empty.c"`, `void noop(void) { }` |
| `tests/frontend/void-falloff/body.c.i` | `# 1 "void-falloff/body.c"`, `void step(void) { int x; x = 1; }` |
| `tests/frontend/void-falloff/explicit.c.i` | `# 1 "void-falloff/explicit.c"`, `void early(void) { return; }`, `void after(void) { int x; x = 1; return; }` |
| `tests/frontend/void-falloff/nonvoid.c.i` | `# 1 "void-falloff/nonvoid.c"`, `int answer(void) { return 7; }` |
| `Sealean/C/Frontend/Translate.lean` | the subject under test |
| `Sealean/C/Frontend/Parser.lean` | read-only input; fixes the parsed Cabs forms and their positions |
| `Sealean/Sqlite/Wal/Program.lean` | read-only convention anchor for the right-spine predicate (`endsWithRetNone`: `.ret none` true; `.seq _ b` and `.block body` recurse; other statements false) |

**Observable outcome.** The command exits 0, stdout carries `PASS
void-falloff-empty`, `PASS void-falloff-empty-return`, `PASS
void-falloff-body`, `PASS void-falloff-explicit` and `PASS
void-falloff-nonvoid`, and the total line is `5 passed, 0 failed`. Every
positive row requires parse success, translation success and `checkProgram p =
true`; the program rows require exact structural equality with the stated
`Program`; the execution row requires a bounded `sRunFun` search reaching a
value-less return rather than `fellOffEnd`. The driver's assertions are:

1. **`void-falloff-empty`** — `parseUnit "void-falloff/empty.c"` returns `ok
   tu`; `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p`
   equals:
   ```lean
   { funcs :=
     [ { name := "noop", ret := .void, params := [], body := .ret none } ] }
   ```
   The empty void body binds to `.ret none` (the empty/`skip` normalization),
   not `.skip`.
2. **`void-falloff-empty-return`** — `parseUnit "void-falloff/empty.c"` returns
   `ok tu`; `translateUnit tu` returns `ok p`; `checkProgram p` is true; `noop`
   is located in `p.funcs`; and running `sRunFun (k + 1) (initState noop p []
   Sealean.Mem.empty)` over `k ∈ [0, 64)` reaches some outcome `.ret v m` with
   `v = .undef` and reaches no `.fault .fellOffEnd` outcome at any searched
   fuel. This binds the fall-off source body to the execution outcome, not to
   the emitted syntax alone.
3. **`void-falloff-body`** — `parseUnit "void-falloff/body.c"` returns `ok tu`;
   `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p` equals:
   ```lean
   { funcs :=
     [ { name := "step", ret := .void, params := [],
         body :=
           .seq
             (.seq (.decl "x" .int (.undef .int))
               (.assign (.var "x" .int) (.num 1 .int)))
             (.ret none) } ] }
   ```
   A non-empty void body whose right spine is not already `.ret none` is
   wrapped exactly once as `.seq body (.ret none)`; the inner body retains its
   declaration and assignment in order.
4. **`void-falloff-explicit`** — `parseUnit "void-falloff/explicit.c"` returns
   `ok tu`; `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p`
   equals:
   ```lean
   { funcs :=
     [ { name := "early", ret := .void, params := [],
         body := .ret none },
       { name := "after", ret := .void, params := [],
         body :=
           .seq (.decl "x" .int (.undef .int))
             (.seq (.assign (.var "x" .int) (.num 1 .int))
               (.ret none)) } ] }
   ```
   Both explicit-return bodies end in `.ret none` (possibly through `.seq`), so
   no additional `.ret none` or `.seq ... (.ret none)` wrapper is appended; this
   pins the right-spine check through `.seq` and explicit `return;`
   preservation.
5. **`void-falloff-nonvoid`** — `parseUnit "void-falloff/nonvoid.c"` returns
   `ok tu`; `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p`
   equals:
   ```lean
   { funcs :=
     [ { name := "answer", ret := .int, params := [],
         body := .ret (some (.num 7 .int)) } ] }
   ```
   A non-void function receives no implicit return and keeps its body unchanged.

A failed row prints `FAIL <row>: <detail>` on stderr and the harness exits 1; an
unreadable fixture or build failure exits 2; a mismatched program prints the
translated program; a failed clean-return row prints the observed outcome or
fault (including `fellOffEnd` when the body falls off). When all five rows pass
the total is `5 passed, 0 failed` and the command exits 0.

**Expected failure before the change.** At revision
`bc137c277106348b9424f652f03232e00b6a2d7a` `Sealean/C/Frontend/Translate.lean`
translates a function body via `translateBody` and builds the `UFunc` without
void body normalization; `translateBody` returns `.skip` for an empty statement
list. Therefore `void-falloff-empty` fails its own assertion with the
translated `noop` body `.skip` instead of `.ret none`; `void-falloff-empty-return`
passes `checkProgram` but observes `.fault .fellOffEnd` from `sRunFun` on the
`.skip` body and fails its clean-return assertion; `void-falloff-body` fails its
expected-program assertion because the translated `step` body is `.seq (.decl
"x" .int (.undef .int)) (.assign (.var "x" .int) (.num 1 .int))` without the
terminal `.ret none`; and `void-falloff-explicit` and `void-falloff-nonvoid`
pass. The harness reaches the rows and exits 1 with `2 passed, 3 failed`.

**Focused command** (from the repository root):

```sh
bash tests/frontend/void-falloff/check.sh
```

It needs Lean and the built library only; no gcc, runtime, oracle, network or
model is involved.

**Mock shape.** None. The inputs are checked-in `.c.i` fixture bytes or closed
terms in the built library; `Sealean.Mem.empty` is the empty closed
heap. The only boundaries are the harness invoking `lake` and the driver
reading the fixtures and calling the public parser, translator, checker and
runner entry points. There is no clock, network, model, service or mutable
global to fake.

**Preservation controls.** Explicit `return;` bodies stay unchanged, pinned by
row `void-falloff-explicit`, and the right-spine predicate traverses `.seq` and
`.block` so an existing terminal `.ret none` is not duplicated. Non-void bodies
stay unchanged, pinned by row `void-falloff-nonvoid`, including no implicit
return for non-void fall-off; the shipped `Program` and its census are
unchanged because its functions are non-void, so the frontend `--unit` rows
stay identical. No `Syntax.lean`, `Typing.lean`, `Exec.lean`, `Progress.lean`
or `Sealean/Sqlite/Wal/Program.lean` change is made; the normalization emits
only existing `UStmt` constructors (`.ret none`, `.seq`) and no new
constructor, and execution faults remain unchanged (`fellOffEnd` stays the
body-boundary fault for a body that reaches `stop` without a return).

**Scope of this section.** It binds the void fall-off normalization scenario
harness, its five rows and the fixtures they read. This file is documentation
and gates nothing: `check.sh` never reads it.
