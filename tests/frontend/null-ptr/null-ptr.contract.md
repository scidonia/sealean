### F12 — null-pointer constants and explicit-layout helper

The front end admits the integer constant zero as a null pointer constant in
the positions the C subset exposes: pointer initializers and assignments,
pointer returns, program and library call arguments, explicit `(T *)0` and
`(void *)0` casts, equality and inequality comparisons against a pointer, and
conditional arms. Translation wraps a plain zero in an explicit cast to the
destination pointer type and lowers `p == 0` / `p != 0` to pointer truthiness.
Execution converts integer zero to the null pointer `.ptr 0 0`; nonzero
integer-to-pointer casts, pointer-to-integer casts and relational pointer/null
comparisons remain refused. The same pipeline translates and checks an
explicit-layout helper under a supplied `sync_sem_t` layout registry and the
shipped extern contract registry, covering member address and store, null
checks and returns, the allocator route, void fall-off, string arguments and
return calls.

**Actor.** A developer running the scenario harness from the repository root.

**External boundary.** The process boundary of `bash
tests/frontend/null-ptr/check.sh` (no arguments; any argument exits 2). The
observable is the script's exit status (0 every row passed, 1 row failure, 2
usage or setup error), its `PASS <row>` and `FAIL <row>: <detail>` lines, and
the final `N passed, M failed` line. The script resolves the repository root,
builds `Sealean.C.Frontend.Parser`, `Sealean.C.Frontend.Translate`,
`Sealean.C.Source.Program`, `Sealean.C.Source.Exec` and
`Sealean.C.Source.SourceRun` through `lake`, and runs `lake env lean --run
tests/frontend/null-ptr/NullPtrRun.lean`; the driver reads checked-in `.c.i`
fixture bytes relative to the repository root and calls only the public
`Parser.parseUnit`, `Translate.translateUnit`,
`Translate.translateUnitWithExtern`, `Source.checkProgram`,
`Source.checkProgramWith`, `Source.checkProgramWithExtern`, `Source.evalExpr`,
`Source.evalLibArgs`, `Source.externExecWith`, `Source.initState`,
`Source.sRunFun`, `Sealean.Mem.empty`, `shippedRegistry`,
`defaultExternRegistry` and a driver-local `syncSemRegistry` value.

**Inputs.**

| path | role |
| --- | --- |
| `tests/frontend/null-ptr/check.sh` | the harness: builds the five modules and runs the driver; no mode flags |
| `tests/frontend/null-ptr/NullPtrRun.lean` | the driver and its twelve rows |
| `tests/frontend/null-ptr/ptr-init.c.i` | pointer initializers, explicit casts and assignments from zero |
| `tests/frontend/null-ptr/cmp.c.i` | equality and inequality comparisons between a pointer and zero |
| `tests/frontend/null-ptr/cond.c.i` | conditional arms with a pointer and zero in either position |
| `tests/frontend/null-ptr/arg.c.i` | program-call and `free` arguments from zero |
| `tests/frontend/null-ptr/ret.c.i` | pointer return of zero |
| `tests/frontend/null-ptr/exec.c.i` | assignment, return and comparison execution fixtures |
| `tests/frontend/null-ptr/nonzero-cast.c.i` | nonzero integer-to-pointer cast refusal input |
| `tests/frontend/null-ptr/ptr-to-int.c.i` | pointer-to-integer cast refusal input |
| `tests/frontend/null-ptr/rel-null.c.i` | relational pointer/null comparison refusal input |
| `tests/frontend/null-ptr/helper.c.i` | explicit-layout helper fixture under `syncSemRegistry` and `defaultExternRegistry` |
| `tests/frontend/refusal/cast-int-to-pointer.c.i` | read-only preservation-control input for the existing refusal row |
| `Sealean/C/Source/Typing.lean` | read-only subject for null conversion and inference lowering |
| `Sealean/C/Source/Exec.lean` | read-only subject for `castVal` null conversion and runtime dispatch |
| `Sealean/C/Frontend/Translate.lean` | read-only subject for translation and the helper routes |

The `syncSemRegistry` value extends the shipped registry with
`("sync_sem_t", 40, 8, [("limbs", 0, .array .u64 4), ("len", 32, .u32)])` and
is defined in the driver so the frontend harness does not depend on the
candidate fixture module.

**Observable outcome.** The command exits 0, stdout carries `PASS` for each of
the twelve rows below, and the total line is `12 passed, 0 failed`. Positive
rows require parse success, translation success, `checkProgram` (or
`checkProgramWithExtern` for the helper) acceptance, and the stated exact
`Program` equalities or structural assertions. The execution rows use
`sRunFun` with the bounded search `k + 1` for `k ∈ List.range 64`. Negative
rows require parse success and a refusal (`snippet translated instead of
refusing` otherwise) at the stated kind, construct, file, line and column with
a non-empty detail; a returned program fails the row.

1. **`null-ptr-init-assign-cast`** — `ptr-init.c.i` parses with path
   `null-ptr/ptr-init.c`, translates, passes `checkProgram`, and equals the
   program whose `f : void → []` body is
   ```lean
   .seq
     (.seq
       (.decl "p" (.ptr .u64) (.cast (.num 0 .int) (.ptr .u64)))
       (.seq
         (.decl "q" (.ptr .u8) (.cast (.num 0 .int) (.ptr .u8)))
         (.seq
           (.decl "v" (.ptr .void) (.cast (.num 0 .int) (.ptr .void)))
           (.seq
             (.assign (.var "p" (.ptr .u64)) (.cast (.num 0 .int) (.ptr .u64)))
             (.assign (.var "v" (.ptr .void)) (.cast (.num 0 .int) (.ptr .void)))))))
     (.ret none)
   ```
   The pointer initializers and assignments bind each destination pointer type
   to the cast target; the explicit `(unsigned char *)0` and `(void *)0`
   spellings stay explicit casts and plain zero is wrapped to the declared
   pointer type.
2. **`null-cmp-lowering`** — `cmp.c.i` parses with path `null-ptr/cmp.c`,
   translates, passes `checkProgram`, and equals the program with
   `f : int → [("p", .ptr .u64)]` whose body declares `a : .int` as
   `.un .not (.var "p" (.ptr .u64)) .int`, `b : .int` as
   `.un .not (.un .not (.var "p" (.ptr .u64)) .int) .int`, `c : .int` as
   `.un .not (.var "p" (.ptr .u64)) .int`, and returns
   `.arith .add (.arith .add (.var "a" .int) (.var "b" .int) .int) (.var "c" .int) .int`.
   `p == 0`, `p != (void *)0` and `0 == p` lower to pointer truthiness.
3. **`null-cond-arm`** — `cond.c.i` parses with path `null-ptr/cond.c`,
   translates, passes `checkProgram`, and equals the two-function program:
   `pickA` returns `.cond (.var "c" .int) (.var "p" (.ptr .u8)) (.cast (.num 0 .int) (.ptr .u8)) (.ptr .u8)`;
   `pickB` returns `.cond (.var "c" .int) (.cast (.num 0 .int) (.ptr .u8)) (.var "p" (.ptr .u8)) (.ptr .u8)`.
   Each null arm is cast to the other arm's pointer type.
4. **`null-arg-call-free`** — `arg.c.i` parses with path `null-ptr/arg.c`,
   translates, passes `checkProgram`, and equals the three-function program:
   `id : ptr u64 → [("p", .ptr .u64)]` returns `p`; `call_zero : ptr u64 → []`
   is `.block (.seq (.decl "@ret:id:2:43" (.ptr .u64) (.undef (.ptr .u64))) (.seq (.call "id" [.cast (.num 0 .int) (.ptr .u64)] (some ("@ret:id:2:43", .ptr .u64))) (.ret (some (.var "@ret:id:2:43" (.ptr .u64))))))`;
   `release_zero : void → []` is
   `.seq (.externCall "free" [.cast (.num 0 .int) (.ptr .void)] none) (.ret none)`.
   The program-call argument is cast to the declared parameter pointer type and
   the library object-pointer argument to `.ptr .void`.
5. **`null-return-pointer`** — `ret.c.i` parses with path `null-ptr/ret.c`,
   translates, passes `checkProgram`, and equals
   `{ funcs := [{ name := "empty", ret := .ptr .u8, params := [], body := .ret (some (.cast (.num 0 .int) (.ptr .u8))) }] }`.
6. **`null-execution-semantics`** — `exec.c.i` parses with path
   `null-ptr/exec.c`, translates and passes `checkProgram`; the bounded
   `sRunFun (k + 1) (initState f p [] Sealean.Mem.empty)` search over
   `k ∈ List.range 64` reaches `.ret (.ptr 0 0) _` for `p_value`,
   `.ret (.int 1) _` for `p_is_null`, and `.ret (.int 0) _` for
   `p_not_null`. This observes the assignment and return converting `.int 0`
   to `.ptr 0 0` and the lowered `!p`/`!!p` truthiness.
7. **`null-cast-runtime`** — direct value-layer assertions with
   `env := fun _ => none` and `Sealean.Mem.empty`:
   `evalExpr env Mem.empty (.cast (.num 0 .int) (.ptr .u8))` is `.ok (.ptr 0 0)`;
   `evalExpr env Mem.empty (.un .not (.cast (.num 0 .int) (.ptr .u8)) .int)` is `.ok (.int 1)`;
   `evalExpr env Mem.empty (.un .not (.un .not (.cast (.num 0 .int) (.ptr .u8)) .int) .int)` is `.ok (.int 0)`;
   `evalExpr env Mem.empty (.cast (.num 1 .int) (.ptr .u8))` is `.error .invalidCast`;
   `evalLibArgs env Mem.empty [.cast (.num 0 .int) (.ptr .void)] [.objPtr]` is `.ok [.ptr 0 0]`;
   `externExecWith defaultExternRegistry "free" Mem.empty [.ptr 0 0]` is
   `.error .invalidPointer` (the model's `freePre` rejects null, so no
   successful release of null is claimed).
8. **`nonzero-int-to-pointer-refused`** — `nonzero-cast.c.i` parses, and
   `translateUnit` returns `.error e` with kind `.typeError`, construct
   `inferProgram`, file `null-ptr/nonzero-cast.c`, line 1, column 1, and a
   non-empty detail; a returned program fails.
9. **`pointer-to-int-cast-refused`** — `ptr-to-int.c.i` parses, and
   `translateUnit` returns `.error e` with kind `.typeError`, construct
   `inferProgram`, file `null-ptr/ptr-to-int.c`, line 1, column 1, and a
   non-empty detail; a returned program fails.
10. **`relational-pointer-null-refused`** — `rel-null.c.i` parses, and
    `translateUnit` returns `.error e` with kind `.typeError`, construct
    `inferProgram`, file `null-ptr/rel-null.c`, line 1, column 1, and a
    non-empty detail; a returned program fails.
11. **`cast-int-to-pointer-preserved`** — `refusal/cast-int-to-pointer.c.i`
    parses with path `refusal/cast-int-to-pointer.c`, and `translateUnit`
    returns `.error e` with kind `.typeError`, construct `inferProgram`, file
    `refusal/cast-int-to-pointer.c`, line 1, column 1, and a non-empty detail;
    a returned program fails. Both the base fixture with `(unsigned long *)0`
    and the rewritten fixture with `(unsigned long *)1` refuse at the same
    structured position.
12. **`explicit-layout-helper`** — `helper.c.i` parses with path
    `null-ptr/helper.c`; `translateUnitWithExtern syncSemRegistry
    defaultExternRegistry` returns `.ok p`; `checkProgramWithExtern
    syncSemRegistry defaultExternRegistry p` is `.ok ()`; `checkProgramWith
    syncSemRegistry p` is false and `checkProgram p` is false; and
    `p.funcs.map (·.name)` equals
    `["log_msg", "sync_addr", "sync_set", "alloc_zero", "grow", "release", "notify", "sync_release"]`.
    Structural assertions bind every registry field and temporary:
    `sync_addr` contains
    `.addrOfField (.var "s" (.ptr (.struct "sync_sem_t" 40 8))) "len" 32 (.ptr .u32)`,
    `.un .not (.var "s" (.ptr (.struct "sync_sem_t" 40 8))) .int`, and
    `.ret (some (.cast (.num 0 .int) (.ptr .u32)))`;
    `sync_set` contains the member store
    `.assign (.index (.addrOfField (.var "s" (.ptr (.struct "sync_sem_t" 40 8))) "len" 32 (.ptr .u32)) (.num 0 .int) .u32) (.var "n" .u32)`,
    the field load return
    `.ret (some (.fieldLoad (.var "s" (.ptr (.struct "sync_sem_t" 40 8))) "len" 32 .u32))`,
    and the integral return `.ret (some (.num 0 .int))` with no pointer cast;
    `alloc_zero` has the exact return-call body with temporary
    `@ret:malloc:23:45 : .ptr .void` shared across declaration, `.externCall
    "malloc" [.var "n" .u64]` destination and return; `grow` has the same shape
    with `@ret:realloc:25:49`, `.externCall "realloc" [.var "p" (.ptr .void), .var "n" .u64]`
    and return of the same temporary; `release` equals
    `.seq (.externCall "free" [.var "p" (.ptr .void)] none) (.ret none)`;
    `log_msg` equals `.ret none`; `notify` equals
    ```lean
    .seq
      (.block (.seq
        (.declArray "@str:29:29" .u8 3
          (some [.num 104 .int, .num 105 .int, .num 0 .int]))
        (.call "log_msg"
          [.addrOfIndex (.var "@str:29:29" (.array .u8 3))
            (.num 0 .int) (.ptr .u8)] none)))
      (.ret none)
    ```
    with the hoisted string bytes bound to the address argument and the
    normalized void fall-off; and `sync_release` contains the member store
    `s->len = 0` through the same offset-32 field address and keeps its
    explicit returns, ending in `.ret none`.

A failed row prints `FAIL <row>: <detail>` on stderr and the harness exits 1; an
unreadable fixture or build failure exits 2; a mismatched program prints the
translated program; an `sRunFun` row prints the observed outcome or fault; a
refusal mismatch prints kind, construct, position or detail; `checkProgram is
false` and `checkProgramWithExtern failed: ...` are separate failure details.
When all twelve rows pass the total is `12 passed, 0 failed` and the command
exits 0.

**Expected failure before the change.** At revision
`fc23c19e651cd501638e16329c50ddb0aa891ebd` source typing has no null-pointer
conversion path and `Exec.castVal` sends an integer through `Val.cast` to a
pointer destination, faulting `invalidCast`. Therefore `null-ptr-init-assign-cast`
fails its expected-program assertion with `.error typeError inferProgram` at
`null-ptr/ptr-init.c:1:1` (`initializer of p is not assignable to its declared
type`); `null-cmp-lowering` fails with `comparison operands have no common type`
at `null-ptr/cmp.c:1:1`; `null-cond-arm` fails with `conditional arms have no
common type` at `null-ptr/cond.c:1:1`; `null-arg-call-free` fails with `call
argument is not assignable to its parameter type` at `null-ptr/arg.c:2:1`;
`null-return-pointer` fails with `returned value is not assignable to the
return type` at `null-ptr/ret.c:1:1`; `null-execution-semantics` fails with
`assigned value is not assignable to the target` at `null-ptr/exec.c:1:1`;
`null-cast-runtime` fails its first runtime assertion because the cast of zero
faults `.invalidCast`; and `explicit-layout-helper` fails with `comparison
operands have no common type` at `null-ptr/helper.c:8:1`. The refusal rows
8–11 pass as base-green controls. The harness reaches the rows and exits 1
with `4 passed, 8 failed`.

**Focused command** (from the repository root):

```sh
bash tests/frontend/null-ptr/check.sh
```

It needs Lean and the built library only; no gcc, runtime, oracle, network or
model is involved.

**Mock shape.** None. Every input is checked-in `.c.i` fixture bytes, a closed
`SExpr`/value term, the empty closed heap `Sealean.Mem.empty`, or the built
library's shipped registry values. `syncSemRegistry` is a closed driver-local
`LayoutRegistry` value extending `shippedRegistry` with `sync_sem_t` `(40, 8,
[("limbs", 0, .array .u64 4), ("len", 32, .u32)])`. No network, clock, model,
service or mutable global is consulted. The only boundaries are the harness
invoking `lake` and the driver reading fixtures and calling the public parser,
translator, checker, evaluator and runner entry points.

**Preservation controls.** The nonzero integer-to-pointer cast, pointer-to-int
cast and relational pointer/null comparison stay refused, pinned by rows 8–10;
the existing `refusal/cast-int-to-pointer.c.i` row stays refused at the same
structured position with its nonzero literal, pinned by row 11. The pinned
frontend refusal rows (`tests/frontend/check.sh --refusals`), the frontend
subset, unit, controls, docs and directive rows, the parser refusal rows, the
field-store, coverage, candidate and grammar checks, and the shipped
`Program`/census remain unchanged. No new `UExpr`, `UStmt`, `ExprTypingWith` or
`StmtTypingWith` constructor is added; `Assignable`, `Castable` and
`LibAssignable` keep their constructors; the allocator route
(`malloc`/`calloc`/`free`/`memcpy` through `libSig`, `realloc` through
`defaultExternRegistry`) keeps its existing transitions and no new allocator
API is claimed.

**Scope of this section.** It binds the null-pointer constant and
explicit-layout helper scenario harness, its twelve rows and the fixtures they
read. This file is documentation and gates nothing: `check.sh` never reads it.
