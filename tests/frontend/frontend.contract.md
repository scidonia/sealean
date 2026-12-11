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

### F3 — S3 refusal rows (`--refusals`)

The refusal rows: one checked-in preprocessed snippet per construct the adapter
refuses, each translated to an error of the pinned kind, constructor and
position, paired with a twin fixture that shows the construct's neighbouring
declaration and statement shape still translates. The manifest is the table of
rows.

**Actor.** A developer running the frontend harness from the repository root.

**External boundary.** The process boundary of `bash tests/frontend/check.sh
--refusals`. The observable is the command's exit status, its stdout rows and
its stderr failure lines. The harness builds `Sealean.C.Frontend.Parser`,
`Sealean.C.Frontend.Translate` and `Sealean.C.Source.Program`, stages the
read-only `tests/parser/CabsDiff.lean` olean, and runs `lake env lean --run
tests/frontend/TranslateRun.lean --refusals`; the driver reads the checked-in
manifest, each snippet and each twin, parses, translates and compares, and
prints the rows. The rows are never phrased as a call to `translateUnit`,
`constructName` or any other internal function.

**Inputs.**

| path | role |
| --- | --- |
| `tests/frontend/refusal/manifest.tsv` | the row table: a header line plus one tab-separated data row per refusal, columns `row kind construct file line col twin twin_tag`; 56 data rows |
| `tests/frontend/refusal/*.c.i` | one preprocessed snippet per row; the driver reads `tests/frontend/<file>.i` and parses it with `<file>` as the parser's file name, so each snippet's first line is `# 1 "<file>"` and the row's `file` is written without `.i` |
| `tests/frontend/refusal/twin/*.c.i` | six twin fixtures (`arith`, `assign`, `call`, `decl`, `index`, `loop`); each parses, translates, passes `checkProgram` and defines the function named by `twin_tag` |
| `tests/frontend/TranslateRun.lean` | `runRefusals`, `checkRefusal`, `checkTwin`, the manifest parser and the row formats |
| `tests/frontend/check.sh` | the harness: builds the three modules and stages the decoder, then runs the driver |
| `Sealean/C/Frontend/Translate.lean` | the subject under test (the error taxonomy and every refusal site) |
| `Sealean/C/Frontend/Parser.lean` | read-only input; fixes which constructs can reach `translateUnit` at all |

**Manifest semantics.** `row` is the row name, printed as `PASS refuse <row>`;
`kind` is the error kind's constructor name (`unsupportedConstruct`,
`typeError`); `construct` is the exact refused Cabs constructor or the named
resolver (`inferProgram`, `TSpec_name`); `file`/`line`/`col` are the parser file
name and the 1-based position the adapter must report; `twin` names the twin
file stem and `twin_tag` the function that twin must define. The driver drops
the header line, ignores blank lines, and treats every remaining line as one
row; a malformed line prints `FAIL refuse manifest: <detail>` and fails the
run.

**Observable outcome.** The command exits 0, every manifest data row prints
`PASS refuse <row>` on stdout, and the total line is `56 passed, 0 failed`.
The manifest is the table: the total counts its data rows, 45 originally pinned
plus the eleven added below. With no mode argument the harness runs every group
the driver knows; the refusal rows contribute the 56 rows above. The driver's
assertions for each row, in order:

1. the snippet is readable and `parseUnit <file>` returns `ok`;
2. `translateUnit` returns an error — a returned program fails the row;
3. the error kind equals `kind`;
4. the error construct equals `construct`;
5. the error file, line and column equal the row's;
6. the error detail is non-empty;
7. the twin `refusal/twin/<twin>.c.i` parses, translates, `checkProgram` is
   true, and its program defines the function named `twin_tag`.

A failing row prints `FAIL refuse <row>: <detail>` on stderr, the run's total
reports it failed, and the harness exits 1. A returned program prints `snippet
translated instead of refusing`; a kind, construct or position difference prints
both sides as `<kind> <construct> at <file>:<line>:<col>`, prefixed by `kind:`,
`construct:` or `position:`; an empty detail prints `refusal detail is empty`;
a twin failure names the twin and what it failed. An unreadable manifest or a
build/staging failure exits 2 without running a row, and the harness exits 0
only when every selected row passed.

**The eleven parser-reachable construct rows.** The 45-row table did not cover
every construct the parser can produce: five whole construct families, three
further constructs and three block-scope storage classes had no row. These are
added; their positions are the ones the parser records and the run pins.

| row | kind | construct | snippet | twin |
| --- | --- | --- | --- | --- |
| `char-type` | `unsupportedConstruct` | `TSpec_char` | `void f(void) { char c; }` | `decl` |
| `sc-auto` | `unsupportedConstruct` | `SC_auto` | `void f(void) { auto int x; }` | `decl` |
| `sc-register` | `unsupportedConstruct` | `SC_register` | `void f(void) { register int x; }` | `decl` |
| `sc-thread-local` | `unsupportedConstruct` | `SC_Thread_local` | `void f(void) { _Thread_local int x; }` | `decl` |
| `fs-inline` | `unsupportedConstruct` | `FS_inline` | `inline void f(void) { }` | `decl` |
| `fs-noreturn` | `unsupportedConstruct` | `FS_Noreturn` | `_Noreturn void f(void) { }` | `decl` |
| `init-list` | `unsupportedConstruct` | `Init_list` | `void f(void) { int x = {1}; }` | `decl` |
| `assert-expr` | `unsupportedConstruct` | `CabsEassert` | `void f(void) { assert(1); }` | `arith` |
| `block-typedef` | `unsupportedConstruct` | `SC_typedef` | `void f(void) { typedef int t; }` | `decl` |
| `block-extern` | `unsupportedConstruct` | `SC_extern` | `void f(void) { extern int x; }` | `decl` |
| `block-static` | `unsupportedConstruct` | `SC_static` | `void f(void) { static int x; }` | `decl` |

The storage-class and function-specifier rows use the manifest's own `sc-` and
`fs-` prefixes; the row names are the manifest's, and the kind, construct and
snippet shape are the pinned decision.

**The twin rule.** Every data row names a twin stem and a tag, and the twin must
parse, translate, pass `checkProgram` and define that tag. The six twins are
shared across the table: `decl` for the type, storage-class, function-specifier
and initializer rows, and `arith`, `assign`, `call`, `index` and `loop` for the
expression and statement rows whose surrounding shape they exercise. A row
therefore pairs its refusal with a program that translates, so the row set does
not pass by refusing everything.

**Constructs without a row.** The constructor-name functions (`exprConstruct`,
`stmtConstruct`, `declConstruct`, `typeSpecConstruct`, `directDeclConstruct`,
`storageConstruct`, `funcSpecConstruct`, `alignConstruct`, `qualConstruct`,
`initConstruct`, `unaryConstruct`, `constantConstruct`, `designatorConstruct`,
`externalConstruct`) are total matches with no catch-all over every Cabs
family, so every constructor is named at compilation; `refusedExprConstruct`
names a unary node by its operator and a constant by its payload, which is why
the rows pin `CabsAddress`, `CabsBnot` and `CabsCharacter_const` rather than a
wrapper. Constructors the parser refuses before `translateUnit` cannot reach the
adapter and have no row: `switch`, `goto`, labels, `case`, `default`, `asm`,
floating constants, attribute declarations, `enum`, `_Bool`, `_Complex`,
`_Atomic`, `Q_Atomic`, `typeof`, `_Generic`, compound literals, `va_*`,
`__cerb_printtype`, `__BMC_ASSUME` and the GNU builtins. C7 binds every refused
construct that the C3 parser can produce; a constructor the parser refuses
before the adapter is outside the refusal boundary and is covered by the
exhaustive constructor naming rather than by a row.

**Shape refinements covered by existing rows.** A bare expression statement
other than a call or assignment, an assignment operator other than `=`/`+=`, a
non-identifier call callee, a non-identifier call destination and a non-empty
call attribute list are refused under constructs that rows already pin
(`CabsEbinary` and its family, `CabsEassign`, `CabsEcall`, `Attrs`). They are
limits of the row set, not separate rows.

**The copy used for the pre-change observation.** The rows cannot run at base
revision `9f1930f7cca9a2865242f9c5b15f846cd992b8f5`, which has no
`Sealean/C/Frontend/Translate.lean` and no `tests/frontend/`. The pre-change
observation is made on a filesystem copy of the S3 tree at commit `debc568` —
the S3 commit `2102e9a` plus the three block-scope refusal rows — in a temporary
directory outside the repository, carrying a duplicated non-shared `.lake`, with
exactly one file replaced. Its
`Sealean/C/Frontend/Translate.lean` takes the S2 blob committed at `31dc7fa`,
sha256 `1594cb0ab0796e63f0876fbc58e4803a37abd3048cb6615beb2e05feb15df68f`; the
S3 module it replaces has sha256
`40609474ea4b10fde85b9d35fdd455f8cac3b1482a8aee17c1bfabdadd14ddcc`. Every
other file is byte-identical in the two trees: the sha256 set over the driver,
the harness, the contract file as committed at the cut revision, the unit and
oracle fixtures, the manifest, every snippet and every twin (72 paths) is
identical, and `diff -rq --exclude=.lake` over the two trees reports exactly
that one differing file. The copy's `.lake` is a duplicate, not shared; Lake
rebuilt the replaced module, and the driver was compiled and run against that
build.

Under that cut the command exits 1 with `2 passed, 54 failed`. The only passing
rows are `PASS refuse cast-int-to-pointer` and `PASS refuse
assign-pointer-to-int`, the two pre-existing inference controls: S2 already
reported `typeError` with `construct = inferProgram` at those positions. Every
other row fails at its own comparison. Fifty-two rows fail the construct
comparison, e.g. `FAIL refuse for: construct: observed unsupportedConstruct
unsupported at refusal/for.c:1:16, wanted unsupportedConstruct CabsSfor at
refusal/for.c:1:16`; `unknown-typedef` and `opaque-typedef` fail the kind
comparison with `observed unsupportedConstruct unsupported … wanted typeError
TSpec_name …`; and `ptr-depth2` also reports the cut's column `1:20` against the
pinned `1:21`. The three block-scope rows report the cut's generic
`unsupportedConstruct unsupported` against the pinned `SC_typedef`, `SC_extern`
and `SC_static` at `1:16`. No row reports `snippet translated instead of
refusing`. The cut has a caller on the boundary path the selection drives
(`translateUnit` ← the driver ← `check.sh`), and the two passing rows are
controls, not S3's outcome.

**Invariance of the other selections.** In the same cut copy, `bash
tests/frontend/check.sh --admit` exits 0 with `PASS admit-signature`, `PASS
admit-admitted` and `2 passed, 0 failed`, and `bash
tests/frontend/check.sh --unit` exits 0 with `7 passed, 0 failed`; the cut
changes no existing contract's outcome.

**Focused command** (from the repository root; identical for the passing run and
the cut copy above):

```sh
bash tests/frontend/check.sh --refusals
```

It needs Lean and the staged decoder only; no gcc, runtime, oracle, network or
model is involved.

**Mock shape.** None. The inputs are checked-in text and the built library; the
only boundaries are `check.sh` invoking `lake` and the driver reading the
manifest, the snippets and the twins. There is no clock, network, model, service
or mutable global to fake.

**Scope of this section.** It binds the `--refusals` selection and the manifest,
snippets and twins that selection reads. The `--admit` rows are F1's and the
`--unit` rows are F2's; both keep their own contracts and are unchanged by this
section. This section is documentation and gates nothing: `--refusals` never
reads this file.

### F4 — mutation controls (`--controls`)

Three mutation controls over the decoded oracle: a perturbed decimal literal
must translate to a different program the checker still accepts, a term whose
literal annotation disagrees with its value must be refused, and the structural
comparator must reject the perturbed unit. The rows show that the differential
fixture and the checker's verdict are sensitive to a change that should matter,
rather than a translation and comparison that agree by construction.

**Actor.** A developer running the frontend harness from the repository root.

**External boundary.** The process boundary of `bash tests/frontend/check.sh
--controls`. The observable is the command's exit status, its stdout rows and
its stderr failure lines. The harness builds `Sealean.C.Frontend.Parser`,
`Sealean.C.Frontend.Translate` and `Sealean.C.Source.Program`, stages the
read-only `tests/parser/CabsDiff.lean` olean, and runs `lake env lean --run
tests/frontend/TranslateRun.lean --controls`; the driver decodes the oracle,
perturbs it, translates, checks and compares, and prints the rows. The rows are
never phrased as a call to the perturbator, `checkProgram` or
`compareTranslationUnit`.

**Inputs.**

| path | role |
| --- | --- |
| `tests/frontend/oracle/json_parser.cabs.json` | the decoded oracle Cabs the controls perturb, 1,155,455 bytes, sha256 `0a471777631d7a204cfd78f6a43e0101b5ee54c3b8b8c4fc95dd9f33cb3864ee` |
| `tests/frontend/TranslateRun.lean` | `perturbFirstDecimal`, `bumpLastDigit`, the three control rows and `runControls` |
| `tests/frontend/check.sh` | the harness: builds the three modules and stages the decoder, then runs the driver |
| `tests/parser/CabsDiff.lean` | read-only staged decoder and `compareTranslationUnit` |
| `Sealean/C/Frontend/Translate.lean` | the subject under test (`translateUnit`) |
| `Sealean/C/Source/Program.lean` | `shippedProgram`, whose compiled copy `Sealean.C.Frontend.Check.shippedProgramValue` the literal row compares against |

**Observable outcome.** The command exits 0, stdout carries `PASS
negative-literal`, `PASS negative-annotation` and `PASS negative-comparator`,
and the total line is `3 passed, 0 failed`. The rows assert, in order:

1. **`negative-literal`** — the decoded oracle's first decimal integer literal
   is rewritten (the observed run rewrites `1` to `2`; the row requires the
   text to change, so any bump is acceptable), `translateUnit` of the perturbed
   unit returns `ok`, `checkProgram` is true for that program, and the program
   is *not* equal to `Sealean.C.Frontend.Check.shippedProgramValue`. A failure
   names which of those four facts broke: an unchanged literal (`the
   perturbation left the literal unchanged: <original>`), a translation error,
   a checker failure, or equality with the compiled copy.
2. **`negative-annotation`** — the driver-built program `f : long → []` whose
   body is `ret (num 0 .long)` is refused by `checkProgram`: a literal 0
   annotated `.long` is not `numTy 0 = .int`, so the checker must accept no
   term carrying that annotation. A failure means `checkProgram` accepted it.
3. **`negative-comparator`** — the perturbed unit differs from the decoded
   oracle, and `compareTranslationUnit` of (perturbed, original) returns
   `.error` with a non-empty detail. A failure means the comparator returned
   `ok` for two structurally different units; an empty detail is also a
   failure.

A failing row prints `FAIL <row>: <detail>` on stderr, the run's total reports
it failed, and the harness exits 1. An unreadable oracle or a build or staging
failure exits 2 without running a row.

**Passing-selection totals.** On the S4 tree, `--controls` is `3 passed, 0
failed`; the other selections are `--admit` `2 passed, 0 failed`, `--unit`
`7 passed, 0 failed` and `--refusals` `56 passed, 0 failed`, and the
no-argument run of all four groups is `68 passed, 0 failed` (2 + 7 + 56 + 3).
Every run exits 0.

**The copies used for the pre-change observations.** The controls are already
sensitive, so the pre-change observation neutralizes each row's *stimulus* in a
throwaway copy, one row per copy, so the row fails at its own guard while the
other two rows pass. Three filesystem copies of the S4 tree — whose driver has
sha256 `5928e370be9c7c00cdc602234e55c48a5a71005aa74a0d114e47b7cd7bb1f2c7`
and whose harness has sha256
`50ea89b0b26bd8cffad836462030a55206d336ecb9569a49b3e0cd5ffada9777` — are made
outside the repository, each with its own warm `.lake`, each with exactly one
localized edit in `tests/frontend/TranslateRun.lean`
(`diff -rq --exclude=.lake` against the tree reports only that file, and the
sha256 set over the other 491 files is identical). Every other file is
byte-identical to the tree.

- **Copy A — literal stimulus cut.** The body of `bumpLastDigit` returns its
  argument unchanged, so `perturbFirstDecimal` produces a unit equal to the
  decoded oracle and reports the unchanged text: the perturbation is a no-op.
  The command exits 1 with `1 passed, 2 failed`: `PASS negative-annotation`;
  `FAIL negative-literal: the perturbation left the literal unchanged: 1`;
  `FAIL negative-comparator: the comparator accepted the perturbed unit (1 ->
  1)`. The comparator's acceptance of two equal units is the expected behavior
  for an unchanged stimulus; the literal row's own guard and the comparator
  row's own guard are the two failures.
- **Copy B — annotation stimulus cut.** In `negativeAnnotationRow` the body's
  `.num 0 .long` becomes `.num 0 .int`, the annotation `numTy 0` actually gives.
  The command exits 1 with `2 passed, 1 failed`: `PASS negative-literal`,
  `PASS negative-comparator`, and `FAIL negative-annotation: checkProgram
  accepted a literal 0 annotated long, though numTy 0 is int`.
- **Copy C — comparator stimulus cut.** In `negativeComparatorRow` the
  comparator is given the perturbed unit twice (`compareTranslationUnit p.unit
  p.unit`) instead of the perturbed unit and the originally decoded one. The
  command exits 1 with `2 passed, 1 failed`: `PASS negative-literal`,
  `PASS negative-annotation`, and `FAIL negative-comparator: the comparator
  accepted the perturbed unit (1 -> 2)`.

Each copy re-runs the earlier contracts for invariance: `--admit` `2 passed, 0
failed`, `--unit` `7 passed, 0 failed`, `--refusals` `56 passed, 0 failed`.
Every one of those runs exits 0, so the cuts change no existing contract's
outcome.

Each cut's behavior has a caller on the boundary path the selection drives
(`perturbFirstDecimal`/`negativeAnnotationRow`/`negativeComparatorRow` ←
`runControls` ← `main` ← `check.sh`); the cuts touch only control-row code; no
clock, thread, network or scheduler is involved, so each is deterministic; and
only the driver differs between each copy and the tree, so the row's assertion
is identical in both. The cuts are stimulus cuts rather than adapter cuts
because the two source modules the rows exercise — the checker and the
comparator — are read-only: copy B makes the checker's input correct, copy C
makes the comparator's operands equal, and copy A removes the perturbation, so
each demonstrates that the row's own verdict depends on the stimulus.

**Focused command** (from the repository root; identical for the passing run and
each copy):

```sh
bash tests/frontend/check.sh --controls
```

Invariance runs in each copy:

```sh
bash tests/frontend/check.sh --admit
bash tests/frontend/check.sh --unit
bash tests/frontend/check.sh --refusals
```

They need Lean and the staged decoder only; no gcc, runtime, network, oracle
model or service is involved.

**Mock shape.** None. The inputs are the checked-in oracle JSON and the built
library; the only boundaries are `check.sh` invoking `lake` and the driver
reading the oracle. There is no clock, network, model, service or mutable
global to fake; the controls deliberately perturb data rather than mock a
boundary.

**Scope of this section.** It binds the `--controls` selection and the oracle,
driver and control rows that selection reads. F1's `--admit` rows, F2's
`--unit` rows and F3's `--refusals` rows keep their own contracts and are
unchanged by this section. This section is documentation and gates nothing:
`--controls` never reads this file.

This file is test-only documentation. It gates nothing: neither `--admit`,
`--unit`, `--refusals` nor `--controls` reads it, and it records the rows'
contracts and the pre-change failures rather than executing them.
