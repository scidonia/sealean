# C frontend translation contract

Normative description of the rows `tests/frontend/check.sh` prints for the
Cabs-to-source translation: what each row asserts and how it is named. It
describes the adapter's observable outcomes, not how the adapter is built. The
file is test-only and is not part of `lake build`.

Every row prints one `PASS <row>` line on stdout, or a `FAIL <row>: <detail>`
line on stderr, and the run ends with `N passed, M failed`. The harness exits
`0` when every selected row passed, `1` on a row failure and `2` on a usage or
setup error.

### F1 — `admit-signature`

The adapter's first row: one admitted unit's declared functions
translate with the names,
return types and parameter types of their C declarators, and the source checker
accepts the emitted program.

**Actor.** A developer running the frontend harness from the repository root.

**External boundary.** The process boundary of `bash tests/frontend/check.sh
--admit` (the default mode). The observable is the command's exit status, its
stdout rows and its stderr failure lines. The harness builds
`Sealean.C.Frontend.Parser` and `Sealean.C.Frontend.Translate` and runs
`lake env lean --run tests/frontend/TranslateRun.lean --admit`; the driver reads
the checked-in preprocessed snippet, calls `Parser.parseUnit` and
`Translate.translateUnit`, and prints the row. The row is never phrased as a
call to `pointerType`, `declaratorBinding`, `paramsOf` or any other internal
function.

**Inputs.**

| path | role |
| --- | --- |
| `tests/frontend/units/signature.c.i` | the checked-in preprocessed input (7 lines: one `# 1 "admitted/signature.c"` marker, the two typedefs, `void f(void) { }`, `uint64_t g(uint8_t *p, uint64_t n) { return n; }`) |
| `tests/frontend/TranslateRun.lean` | the row: `expectedSignatures` and `checkSignatures` |
| `tests/frontend/check.sh` | the harness: builds the two modules, then runs the driver |
| `Sealean/C/Frontend/Translate.lean` | the subject under test (public `TranslateErrorKind`, `TranslateError`, `translateUnit`; everything else private) |

**Observable outcome.** The command exits 0, stdout contains `PASS
admit-signature`, and the total line on stdout is `1 passed, 0 failed`. The
driver's assertions, in order, are:

1. `parseUnit "admitted/signature.c"` returns `ok`;
2. `translateUnit` returns `ok p`;
3. `p.funcs` has exactly two entries;
4. the function names are `f`, `g`, in that order;
5. the return types are `.void`, `.u64`;
6. the parameter lists are `[]` and `[("p", .ptr .u8), ("n", .u64)]`;
7. `checkProgram p = true`.

The expected signatures are derived from the fixture, not from the
implementation: `void f(void) { }` gives `f : void → []`;
`uint64_t g(uint8_t *p, uint64_t n) { return n; }` gives
`g : u64 → [(p, ptr u8), (n, u64)]`, with `uint8_t` resolved by the unit's own
`typedef unsigned char` and `uint64_t` by `typedef unsigned long long`.

A row failure prints `FAIL admit-signature: <detail>` on stderr and the total
`0 passed, 1 failed` on stdout, and the harness exits 1. The details are the
driver's own: a parse or translation failure prints the parser or translator error, and a signature mismatch prints the differing list, e.g.
`parameter lists differ: ...`. An unreadable fixture or a build failure exits 2
without running the row.

**Focused command** (from the repository root; identical for the passing run and
the cut copy below):

```sh
bash tests/frontend/check.sh --admit
```

It needs only Lean and the two built modules; no gcc, runtime, oracle, network
or model is involved.

**Mock shape.** None. Nothing external is consulted: the input is a checked-in
preprocessed text file, the typing authority is the built library, and the only
boundaries are `check.sh` invoking `lake` and the driver reading the fixture.
There is no clock, network, model, service or mutable global to fake.

**The copy used for the pre-change observation.** The scenario cannot run
at base revision `9f1930f7cca9a2865242f9c5b15f846cd992b8f5`, which has no
`Sealean/C/Frontend/Translate.lean` and no `tests/frontend/`, so the
pre-change observation is made on a filesystem copy of the working tree that adds
the adapter module and the frontend harness to that base — the tracked files at
the base plus the adapter and harness files — into a temporary directory
outside the repository, excluding `.git` and `.lake` so the copy
cannot share or pollute build state. The copy is built and run with the same
toolchain and the same command as the real tree, and only one localized edit is
applied to the copy's `Sealean/C/Frontend/Translate.lean`: in `pointerType`,
the single-`PDecl`, no-inner-pointer branch returns `pure base` instead of
`pure (.ptr base)`, removing the one-level pointer mapping and nothing else.
`tests/frontend/TranslateRun.lean`, `tests/frontend/check.sh`,
`tests/frontend/units/signature.c.i` and every other file are byte-identical in
the two runs.

Under that cut the command exits 1, stdout has no `PASS admit-signature` and the
total is `0 passed, 1 failed`, and stderr carries
`FAIL admit-signature: parameter lists differ: …` naming the observed parameter list with `p` at `.u8` and `n` at `.u64`, against the expected list with `p` at `.ptr .u8` and `n` at `.u64`. That is the row's own sixth assertion firing; the earlier
assertions (parse, translate, length, names, return types) still pass, so the
failure is specifically the pointer-typed parameter. The cut has a caller on
the boundary path (`pointerType` ← `declaratorBinding` ← `paramsOf` ←
`functionShape` ← `translateUnit` ← the driver ← `check.sh`), changes no other row's outcome, and is deterministic: no clock, thread, network or
scheduler is involved.

This file is test-only documentation. It gates nothing: `--admit` does not read
it, and it records the row's contract and the pre-change failure
rather than executing either.
