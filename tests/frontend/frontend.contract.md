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
admit-signature`, and the run's failed count is 0. With the current two-row
selection (`admit-signature`, `admit-admitted`) the total line on stdout is
`2 passed, 0 failed`; the passed count belongs to the selected row set and is
not part of this row's assertion. The driver's assertions, in order, are:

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

A failed `admit-signature` prints `FAIL admit-signature: <detail>` on stderr,
the run's total reports the row as failed, and the harness exits 1. The details
are the driver's own: a parse or translation failure prints the parser or translator error, and a signature mismatch prints the differing list, e.g.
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
total is `0 passed, 2 failed`, and stderr carries two failures.
`FAIL admit-signature: parameter lists differ: …` names the observed parameter
list with `p` at `.u8` and `n` at `.u64`, against the expected list with `p` at
`.ptr .u8` and `n` at `.u64`: the row's own sixth assertion firing, while its
earlier assertions (parse, translate, length, names, return types) still pass,
so that failure is specifically the pointer-typed parameter. `FAIL
admit-admitted: translate … typeError construct=inferProgram …` reports
`address-of indexing applies to a pointer` at `f`'s definition, because the cut
also turns the fixture's `uint64_t *a` into `.u64`, after which `&a[1]` has no
pointer to index. The cut has a caller on the boundary path (`pointerType` ←
`declaratorBinding` ← `paramsOf` ← `functionShape` ← `translateUnit` ← the
driver ← `check.sh`), fires F1's own assertion deterministically, and
`admit-admitted` is the selection's other row, not F1's assertion. No clock,
thread, network or scheduler is involved.

### F2 — S2 unit rows (`--unit`)

The shipped unit: a checked-in preprocessed C file, its decoded oracle Cabs,
and the compiled copy of `shippedProgram`. The rows compare the parser's Cabs
with the oracle Cabs, translate both to source `Program`s and compare them,
compare the translated program with the compiled copy, check it, pin its
signatures and its constructor census, and verify that the fixture bytes did
not change while the rows ran.

**Actor.** A developer running the frontend harness from the repository root.

**External boundary.** The process boundary of `bash tests/frontend/check.sh
--unit`. The observable is the command's exit status, its stdout rows and its
stderr failure lines. The harness builds `Sealean.C.Frontend.Parser`,
`Sealean.C.Frontend.Translate` and `Sealean.C.Source.Program`, stages the
read-only `tests/parser/CabsDiff.lean` olean, and runs `lake env lean --run
tests/frontend/TranslateRun.lean --unit`; the driver reads the checked-in unit,
the oracle fixture and `c/json_parser.c`, parses, decodes, translates, compares
and prints the rows. The rows are never phrased as a call to a translator or
comparator function.

**Inputs.**

| path | role |
| --- | --- |
| `tests/frontend/units/json_parser.c.i` | the pinned preprocessed unit, 11,492 bytes, sha256 `117f842af233faaf0cc3008e10240db28504ec40fc58ea5a2909063ff8631913` |
| `tests/frontend/oracle/json_parser.cabs.json` | the decoded oracle Cabs, 1,155,455 bytes, sha256 `0a471777631d7a204cfd78f6a43e0101b5ee54c3b8b8c4fc95dd9f33cb3864ee` |
| `c/json_parser.c` | the pinned C source the signature row cross-checks |
| `tests/frontend/TranslateRun.lean` | the seven rows, `pinnedUnitSignatures`, `pinnedUnitCensus`, and the compiled copy `Sealean.C.Frontend.Check.shippedProgramValue` |
| `tests/frontend/check.sh` | the harness: builds three modules and stages the decoder, then runs the driver |
| `tests/parser/CabsDiff.lean` | read-only staged decoder and `compareTranslationUnit` |
| `Sealean/C/Frontend/Translate.lean` | the subject under test |
| `Sealean/C/Source/Program.lean` | `shippedProgram`, whose `.defnInfo.value` the driver compiles |
| `tests/frontend/units/manifest.tsv`, `tests/frontend/oracle/manifest.tsv` | the recorded pins (not read by the rows) |

**Observable outcome.** The command exits 0, all seven rows print `PASS`, and
the total is `7 passed, 0 failed`.

1. `unit-cabs` — `compareTranslationUnit (parseUnit "repo/c/json_parser.c" src)
   (CabsImport.parseJson oracle)` returns `ok`; the parser's Cabs and the decoded
   oracle Cabs are structurally equal (the precondition for the translation
   comparisons).
2. `unit-translate` — `translateUnit` of the parser's Cabs and of the decoded
   oracle Cabs both return `ok`, and the two `Program`s are equal.
3. `unit-shipped` — the parser-side translated `Program` equals
   `Sealean.C.Frontend.Check.shippedProgramValue`, the compiled copy of
   `shippedProgram`'s unchanged `.defnInfo.value`.
4. `unit-check` — `checkProgram` is true for that `Program`.
5. `unit-signatures` — the translated signatures equal the pinned list, in
   definition order:
   `scan_string : u64 → [(p, ptr u8), (start, u64), (n, u64)]`,
   `literal : u64 → [(p, ptr u8), (i, u64), (n, u64)]`,
   `scan_number : u64 → [(data, ptr u8), (n, u64), (i, u64)]`,
   `rfc_number : u64 → [(data, ptr u8), (i, u64), (n, u64)]`,
   `scan_token : u64 → [(p, ptr u8), (i, u64), (n, u64)]`,
   `grammar_step : u64 → [(st, u64), (tag, u64)]`,
   `json_lex : u64 → [(data, ptr u8), (n, u64), (tape, ptr u64), (cap, u64)]`,
   `json_machine : u64 → [(tape, ptr u64), (count, u64)]`,
   `json_parse : u64 → [(data, ptr u8), (n, u64), (tape, ptr u64), (cap, u64)]`;
   each pinned signature has a matching line in `c/json_parser.c` under the
   row's own spelling rule (a leading `static ` stripped, the return spelling
   and name at the line's start, every parameter's spelling and name contained
   on that line), which is the independent check against the C source.
6. `unit-census` — the `SExpr`/`SStmt` constructor histogram of the translated
   program equals the pinned list, in first-appearance order:
   `seq 72, decl 17, arith 206, var 554, num 450, loop 5, land 90, cmp 218,
   ite 82, index 134, assign 80, lor 38, ret 23, skip 33, un 3, call 10,
   cond 1`.
7. `fixtures-readonly` — the checked-in unit and fixture bytes read at run time
   equal the bytes embedded in the driver at build time before the rows run, and
   re-reading them after the rows shows no change.

The census is a change detector pinned to the first passing run; the program's
equality with the compiled copy of `shippedProgram` is its independent
guarantee, not the histogram itself.

**Focused command** (from the repository root; identical for the passing run and
the cut copy below):

```sh
bash tests/frontend/check.sh --unit
```

It needs Lean and the staged decoder only; no gcc, runtime, oracle, network or
model is involved.

**Mock shape.** None. The inputs are checked-in text and the built library; the
only boundaries are `check.sh` invoking `lake` and the driver reading the
fixtures. There is no clock, network, model, service or mutable global to fake.

**The copy used for the pre-change observation.** The scenario cannot run at the
committed revision `cfd54ce`, which has no `--unit` mode, no unit rows and no
unit fixtures, so a run there would fail at usage or setup rather than at a row.
The pre-change observation is made on a filesystem copy of the S2 tree — the
committed revision `cfd54ce` plus the S2 changes, patch sha256
`2b5cb15340ca58814b9052367798f6cbe5774ecaf052ee2837e383d1aa6ae2c2` — into a
temporary directory outside the repository, excluding `.git` and `.lake` so the
copy cannot share or pollute build state. The copy is built and run with the
same toolchain and the same command as the real tree, and only one localized
edit is applied to the copy's `Sealean/C/Frontend/Translate.lean`: `baseTypeOf`
refuses a `Q_const` in a translated declaration's type qualifiers with
`unsupported loc "const qualifier"` instead of dropping it; `Q_restrict` and
`Q_volatile` are still dropped. Every other file — driver, harness, fixtures,
manifests and this contract file — is byte-identical in the two runs.

`const` is the isolating construct: it appears in the unit's own definitions
from the first definition on and in neither F1 fixture. The cut's caller chain
is `baseTypeOf` ← `paramsOf`/`functionShape`/`declaratorBinding` ←
`translateUnit` ← the driver ← `check.sh`, and it is deterministic: no clock,
thread, network or scheduler is involved.

Under that cut the command exits 1 with `2 passed, 5 failed`:

- `unit-cabs` PASS — it parses and compares, and does not translate;
- `unit-translate` FAIL — `translate(parser)` returns the generic refusal
  (`unsupportedConstruct`, `construct = "unsupported"`) with detail
  `const qualifier` at the first function definition's `Loc`, which the row
  reports before any equality comparison;
- `unit-shipped`, `unit-check`, `unit-signatures`, `unit-census` FAIL — each
  needs the translated program, which the same refusal prevents;
- `fixtures-readonly` PASS — the bytes are unchanged, so the control rows stay
  passing and show the failure is not a fixture or build problem.

The fired assertion is `unit-translate`'s `translate(parser)` step; the four
dependent failures are the same refusal seen by rows that need the program.
`unit-cabs` and `fixtures-readonly` are the affirmative controls that keep
passing.

Running `bash tests/frontend/check.sh --admit` in the same cut copy exits 0
with `PASS admit-signature`, `PASS admit-admitted` and `2 passed, 0 failed`,
showing that the cut leaves the F1 row's outcome unchanged while the unit rows
fail.

This file is test-only documentation. It gates nothing: neither `--admit` nor
`--unit` reads it, and it records the rows' contracts and the pre-change
failures rather than executing either.
