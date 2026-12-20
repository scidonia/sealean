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
| `Sealean/C/Frontend/Translate.lean` | the subject under test (public `TranslateErrorKind`, `TranslateError`, `translateUnit`, `translateUnitWith` with an explicit layout registry, and `translateUnitWithExtern` with explicit layout and extern registries; everything else private) |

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

**Focused command** (from the repository root):

```sh
bash tests/frontend/check.sh --admit
```

It needs only Lean and the two built modules; no gcc, runtime, oracle, network
or model is involved.

**Mock shape.** None. Nothing external is consulted: the input is a checked-in
preprocessed text file, the typing authority is the built library, and the only
boundaries are `check.sh` invoking `lake` and the driver reading the fixture.
There is no clock, network, model, service or mutable global to fake.

### F2 — unit rows (`--unit`)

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

**Focused command** (from the repository root):

```sh
bash tests/frontend/check.sh --unit
```

It needs Lean and the staged decoder only; no gcc, runtime, oracle, network or
model is involved.

**Mock shape.** None. The inputs are checked-in text and the built library; the
only boundaries are `check.sh` invoking `lake` and the driver reading the
fixtures. There is no clock, network, model, service or mutable global to fake.

### F3 — refusal rows (`--refusals`)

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
| `tests/frontend/refusal/manifest.tsv` | the row table: a header line plus one tab-separated data row per refusal, columns `row kind construct file line col twin twin_tag`; 67 data rows |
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
`PASS refuse <row>` on stdout, and the total line is `67 passed, 0 failed`.
The manifest is the table: the total counts its data rows, 67. The row set grew
by the nine further rows in this revision: `memberofptr`, `nested-decl` and
`sizeof-expr` were removed (a block declaration and `sizeof` of an expression
are admitted), `static-assert-nonconst` and `shadow-block` were added,
`preincr-stmt`, `preincr-for`, `postdecr-for`, `predecr-stmt` and
`predecr-for` pin the refused statement and `for`-clause update positions, and
`for-update-assign`, `for-update-add`, `for-update-sub`, `for-init-compound`
and `for-decl` pin the refused `for`-clause forms. The `postincr` row's
snippet has a value-position post-increment in the right operand of `&&`, an
excluded context, so the refusal remains `CabsEpostincr` at the post-increment
node.
`static-assert` is a false constant assertion and `static-assert-nonconst` a
non-constant one, `array-decl` is an array parameter, the four pre-form inc/dec
rows pin the statement and `for`-clause positions, `sizeof-type`, `alignof` and
`char-const` are refused operands, and `init-list` is a two-element scalar
list. The two further rows `struct-definition` and `anonymous-struct` pin the
field-list struct definition `struct S { int x; } v;` and the anonymous struct
`struct { int x; } v;`, both refused as `TSpec_struct` at the `struct`
specifier; their exact detail strings are asserted by the structural group in
F7b. With no mode argument the harness runs every group the driver knows: the
two admit rows, the seven unit rows, the 67 refusal rows above, the three
controls, the 28 subset rows in F7, the 12 structural rows in F7b and the docs
row, plus the 23 directive rows in F6.
The driver's assertions for each row, in order:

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

**The eleven parser-reachable construct rows.** An earlier 45-row table did not
cover every construct the parser can produce: five whole construct families,
three further constructs and three block-scope storage classes had no row. The
rows below were added for them, and they remain in the 67-row set; their
positions are the ones the parser records and the run pins.

| row | kind | construct | snippet | twin |
| --- | --- | --- | --- | --- |
| `char-type` | `unsupportedConstruct` | `TSpec_char` | `void f(void) { char c; }` | `decl` |
| `sc-auto` | `unsupportedConstruct` | `SC_auto` | `void f(void) { auto int x; }` | `decl` |
| `sc-register` | `unsupportedConstruct` | `SC_register` | `void f(void) { register int x; }` | `decl` |
| `sc-thread-local` | `unsupportedConstruct` | `SC_Thread_local` | `void f(void) { _Thread_local int x; }` | `decl` |
| `fs-inline` | `unsupportedConstruct` | `FS_inline` | `inline void f(void) { }` | `decl` |
| `fs-noreturn` | `unsupportedConstruct` | `FS_Noreturn` | `_Noreturn void f(void) { }` | `decl` |
| `init-list` | `unsupportedConstruct` | `Init_list` | `void f(void) { int x = {1, 2}; }` | `decl` |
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
floating constants, attribute declarations, `enum`, `_Complex`,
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

**Focused command** (from the repository root):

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

**Focused command** (from the repository root):

```sh
bash tests/frontend/check.sh --controls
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

### F5 — docs page row (`--docs`)

The normative page: it states the Cabs-to-source mapping, the admitted and
refused boundary, the position and error convention, the trust boundary, the
rows and the limits, and it carries every refused construct and admitted
spelling the adapter's boundary covers. The row checks the page's text against
the manifest and the adapter's own token lists.

**Actor.** A developer running the frontend harness from the repository root.

**External boundary.** The process boundary of `bash tests/frontend/check.sh
--docs`. The observable is the command's exit status, its stdout rows and its
stderr failure lines. The harness builds `Sealean.C.Frontend.Parser`,
`Sealean.C.Frontend.Translate` and `Sealean.C.Source.Program`, stages the
read-only `tests/parser/CabsDiff.lean` olean, and runs `lake env lean --run
tests/frontend/TranslateRun.lean --docs`; the driver reads the checked-in
refusal manifest and the page and checks the page's text. The row is never
phrased as a call to `requiredDocsTokens`, `missingTokens` or any other
internal function.

**Inputs.**

| path | role |
| --- | --- |
| `tests/frontend/refusal/manifest.tsv` | the row table the construct tokens are derived from: one column header and 67 data rows, carrying 48 distinct `construct` values in row order |
| `docs/planning/c-frontend.md` | the normative page under test: 1,181 lines, 66,924 bytes, sha256 `6c30c3a07d46dfdae16a4536bd7314c7cbc232593a33c8ceca01776f5b8d7650` |
| `tests/frontend/TranslateRun.lean` | the row: `docsPagePath`, `admittedCSpellings`, `styNames`, `manifestConstructs`, `requiredDocsTokens`, `missingTokens`, `removeFirstSubstring`, `docsPageRow`, `runDocs` (sha256 `079df11388280209a9ba73880a5fe8d63587d428a340adb0c64ca889b1008014`) |
| `tests/frontend/check.sh` | the harness: builds the three modules, stages the decoder, then runs the driver (sha256 `6e134818ce7b054c1d3bae9bf41744d7c6e521f4e26d55966ba86d62d39ab052`) |
| `Sealean/C/Frontend/Translate.lean` | the adapter whose page the row documents (read-only here) |
| `Sealean/C/Frontend/Parser.lean` | read-only; fixes which constructs can reach the adapter |

**The token model.** The row derives 84 required tokens, in this order:

1. the manifest's distinct `construct` values in row order — 48 values from the
   67 rows, because `Declaration_base`, `Params`, `CabsEconst`, `TSpec_name`,
   `Declaration_static_assert`, `CabsEpredecr` and `CabsEpreincr` each occur
   twice, `TSpec_struct` and `inferProgram` three times, and `CabsSfor` nine
   times — 7 + 2 + 2 + 8 = 19 duplicate rows, and 67 − 19 = 48. The first
   token is `CabsSfor`, the manifest's first data row;
2. the 27 C spellings the page's reference lists carry: the 19 accepted
   specifier spellings — `void`,
   `unsigned char`, `int`, `signed`, `signed int`, `unsigned`,
   `unsigned int`, `long`, `long int`, `signed long`, `signed long int`,
   `long long`, `long long int`, `signed long long`,
   `signed long long int`, `unsigned long`, `unsigned long int`,
   `unsigned long long`, `unsigned long long int` — and the eight fixed-width
   typedef names `uint8_t`, `uint32_t`, `uint64_t`, `int32_t`, `int64_t`,
   `int8_t`, `int16_t`, `uint16_t` (the last three recorded opaque and refused
   on use);
3. the nine `STy` constructor names `.void`, `.u8`, `.u32`, `.u64`, `.int`,
   `.long`, `.ptr`, `.array`, `.struct`.

Every token must occur **literally** in the page: the test is substring
containment of the token's bytes, not a semantic reading of the page. A token
that occurs anywhere in the page — a table cell, a code block or running prose
— satisfies the row.

**Observable outcome.** The command exits 0, stdout contains `PASS docs-page`,
and the run's total line is `1 passed, 0 failed`. The driver's assertions, in
order, are:

1. the manifest and the page are readable; otherwise the harness exits 2 with a
   setup error before running the row;
2. every required token occurs literally in the page; otherwise the row fails
   with `page lacks <n> required tokens: <list of the missing ones>`;
3. the control: the page contains `CabsSfor` (otherwise `control: "CabsSfor"
   does not occur in the page`); the page's first occurrence of that token is
   deleted **in memory**, leaving every later occurrence in place; and the same
   check must then report exactly `["CabsSfor"]`, otherwise `control: deleting
   "CabsSfor" made the check report <list>`.

A failed `docs-page` prints `FAIL docs-page: <detail>` on stderr, the run's
total reports the row as failed, and the harness exits 1.

**Focused command** (from the repository root):

```sh
bash tests/frontend/check.sh --docs
```

They need Lean and the staged decoder only; no gcc, runtime, oracle, network or
model is involved.

**Mock shape.** None. The inputs are two checked-in text files and the built
library, and the only boundaries are `check.sh` invoking `lake` and the driver
reading the page and the manifest. There is no clock, network, model, service
or mutable global to fake; the control mutates a copy of the page text in
memory, not the file.

**Scope of this section.** It binds the `--docs` selection and the page and
manifest that selection reads. F1's `--admit` rows, F2's `--unit` rows, F3's
`--refusals` rows and F4's `--controls` rows keep their own contracts and are
unchanged by this section. The row does not compare the page's refusal-row
count or its table membership, so those counts are maintained by review rather
than asserted by the row. This section is documentation and gates nothing:
`--docs` never reads this file.

### F6 — directive rows (`--directives`)

The directive rows: the accepted inert `#pragma` and line-marker forms reach
the next admitted or refused construct, marker provenance positions a
refused construct at its mapped file, line and column, and refused directive
spellings report their lexical refusal and mapped position.

**Actor.** A developer running the frontend harness from the repository root.

**External boundary.** The process boundary of `bash tests/frontend/check.sh
--directives`. The observable is the command's exit status, its stdout rows
and its stderr failure lines. The harness builds
`Sealean.C.Frontend.Parser`, `Sealean.C.Frontend.Translate` and
`Sealean.C.Source.Program`, stages the read-only `tests/parser/CabsDiff.lean`
olean, and runs `lake env lean --run tests/frontend/TranslateRun.lean
--directives`; the driver reads the checked-in directive fixtures and
manifest, calls `Parser.parseUnit` and `Translate.translateUnit`, and prints
the rows. The rows are never phrased as a call to the lexer's directive
scanner or any other internal function.

**Inputs.**

| path | role |
| --- | --- |
| `tests/frontend/directive/positive.c.i` | the accepted inert pragma and line-marker fixture: `# 1 "directive/positive.c"`, `#pragma once`, `# pragma GCC diagnostic ignored "-Wunused"`, `#line 20 "directive/renamed.c"`, `#line 30`, `# line 31 "directive/renamed2.c"`, `void f(void) { }`, `int g(int x) { return x; }` |
| `tests/frontend/directive/provenance.c.i`, `tests/frontend/directive/provenance-no-file.c.i` | the two provenance fixtures: accepted preamble and line markers followed by `void b(void) { break; }` and `void c(void) { break; }` |
| `tests/frontend/directive/refusal/*.c.i` | the twenty refused-directive fixtures, each with the accepted preamble `# 1 "directive/refusal/<row>.c"`, `#pragma once`, `#line 9 "directive/refusal/<row>-mapped.c"` and the refused form at column 1 of mapped line 9 |
| `tests/frontend/directive/refusals.tsv` | the refusal table: a header line plus 20 tab-separated data rows, columns `row fixture input_path kind construct file line col` |
| `tests/frontend/TranslateRun.lean` | `runDirectives`, `directivePositiveRow`, `directiveProvenanceRow`, `parseDirectiveRefusalRow`, `checkDirectiveRefusal`, and the 23 directive rows |
| `tests/frontend/check.sh` | the harness: builds the three modules, stages the decoder, passes `--directives` to the driver |
| `tests/frontend/directive.contract.md` | the normative description of the directive rows D1–D5 |
| `Sealean/C/Frontend/Lexer.lean` | the subject under test for directive acceptance and refusal |
| `Sealean/C/Frontend/Parser.lean` | the `parseUnit` boundary the rows drive; read-only here |
| `Sealean/C/Frontend/Translate.lean` | the `translateUnit` boundary for the positive and provenance rows |

**Observable outcome.** The command exits 0, stdout carries 23 `PASS` rows,
and the total line is `23 passed, 0 failed`. The rows are:

1. `directive-positive` — `parseUnit "directive/positive.c"` returns `ok tu`,
   `translateUnit tu` returns `ok p`, `checkProgram p = true`, and `p.funcs`
   binds in order to names `["f", "g"]`, return types `[.void, .int]` and
   parameter lists `[[], [("x", .int)]]` (D1);
2. `directive-provenance` — parse succeeds and `translateUnit` returns an
   error with kind `.unsupportedConstruct`, construct `CabsSbreak`, file
   `directive/moved.c`, line 51 and column 16 (D2);
3. `directive-provenance-no-file` — parse succeeds and `translateUnit`
   returns an error with kind `.unsupportedConstruct`, construct `CabsSbreak`,
   file `directive/base.c`, line 8 and column 16 (D2);
4. the twenty manifest rows `directive-refuse-<row>` — `parseUnit` returns an
   error with kind `.lexical`, the row's exact construct, and mapped file
   `directive/refusal/<row>-mapped.c`, line 9 and column 1 (D3–D5).

A failed row prints `FAIL <row>: <detail>` on stderr, the run's total reports
the row as failed, and the harness exits 1; an unreadable fixture, unreadable
manifest or build failure exits 2. The group totals are `--admit` 2, `--unit`
7, `--refusals` 67, `--controls` 3, `--subset` 28, `--structural` 12,
`--docs` 1 and `--directives` 23. With no mode argument the harness runs every
group the driver knows, including the subset, structural and directive groups,
and the total is `143 passed, 0 failed`.

**Focused command** (from the repository root):

```sh
bash tests/frontend/check.sh --directives
```

It needs Lean and the staged decoder only; no gcc, runtime, oracle, network or
model is involved.

**Mock shape.** None. The inputs are checked-in preprocessed text files, the
manifest and the built library; the only boundaries are `check.sh` invoking
`lake` and the driver reading the fixtures and manifest. There is no clock,
network, model, service or mutable global to fake.

**Scope of this section.** It binds the `--directives` selection, the
manifest and fixtures it reads, and the 23 directive rows. F1's `--admit`
rows, F2's `--unit` rows, F3's `--refusals` rows, F4's `--controls` rows and
F5's `--docs` row keep their own contracts and are unchanged by this section.
The directive rows are described in detail in `tests/frontend/directive.contract.md`
under D1–D5. This section is documentation and gates nothing: `--directives`
never reads this file.

### F7 — subset rows (`--subset`)

The subset fixtures: admitted forms translate to their expected `Program` and
pass the source checker, and typing-enforced refusals parse but translate to a
`typeError` at the caller's definition. The mode pairs the positive form with
its unsound counterpart and an undefined callee, so the string-argument path
proves both acceptance and refusal rather than refusing everything; the
return-call rows pin the direct call, external call, allocator, void-return and
string-argument forms of `return f(args);`, and an undefined callee returned
directly. The post-increment rows pin the admitted unconditionally evaluated
expression positions (`x = y++`, a declaration initializer, `a[i++] = v`, an
`if` condition, a direct return and pointer/field operands) and the excluded
contexts refused as `unsupportedConstruct CabsEpostincr` (loop conditions,
short-circuit right operands, conditional arms, `sizeof` operands and nested
lvalue post-increment subexpressions). Adapter-refused calls remain
`unsupportedConstruct` at the call's position. The null-pointer rows pin the
pointer initializer, assignment, explicit `(T *)0`/`(void *)0` casts, `==`/`!=`
comparisons with zero lowered to pointer truthiness, conditional null arms,
pointer call arguments, a null `free` argument and a pointer `return 0`; the
helper row pins a null check and return, a registered-field store and address
and the `malloc`/`free` calls as a whole `Program`.

**Actor.** A developer running the frontend harness from the repository root.

**External boundary.** The process boundary of `bash tests/frontend/check.sh
--subset`. The observable is the command's exit status, its stdout rows and its
stderr failure lines. The harness builds `Sealean.C.Frontend.Parser`,
`Sealean.C.Frontend.Translate` and `Sealean.C.Source.Program`, stages the
read-only `tests/parser/CabsDiff.lean` olean, and runs `lake env lean --run
tests/frontend/TranslateRun.lean --subset`; the driver reads the manifest and
each fixture, parses, translates, checks or compares and prints the rows. The
rows are never phrased as a call to `translateCallArgs`, `translateReturnExpr`
or any other internal function.

**Inputs.**

| path | role |
| --- | --- |
| `tests/frontend/subset/manifest.tsv` | the row table: a header line plus 28 tab-separated data rows, columns `row fixture expect kind construct file line col` |
| `tests/frontend/subset/string-arg.c.i` | the admitted fixture: `void log_msg(unsigned char *msg) { }` and `void notify(void) { log_msg("hi"); }` |
| `tests/frontend/subset/string-arg-unsound.c.i` | the unsound-parameter fixture: `void takes(unsigned long n) { }` and `void notify(void) { takes("hi"); }` |
| `tests/frontend/subset/string-arg-undefined.c.i` | the undefined-callee fixture: `void notify(void) { missing("hi"); }` |
| `tests/frontend/subset/return-call.c.i` | the admitted program return-call fixture: `int id(int x) { return x; }` and `int f(int x) { return id(x); }` |
| `tests/frontend/subset/return-call-extern.c.i` | the admitted library return-call fixture: `_Bool check(unsigned char *p, unsigned long lo, unsigned long count) { return have_sub_uids(p, lo, count); }` |
| `tests/frontend/subset/return-call-malloc.c.i` | the admitted allocator return-call fixture: `unsigned char *alloc(unsigned long n) { return malloc(n); }` |
| `tests/frontend/subset/return-call-void.c.i` | the admitted void return-call fixture: `void log_msg(unsigned char *msg) { }` and `void notify(unsigned char *msg) { return log_msg(msg); }` |
| `tests/frontend/subset/return-call-string.c.i` | the admitted string-argument return-call fixture: `void log_msg(unsigned char *msg) { }` and `void notify(void) { return log_msg("hi"); }` |
| `tests/frontend/subset/return-call-undefined.c.i` | the undefined return-callee fixture: `int f(void) { return missing(); }` |
| `tests/frontend/subset/postincr-assign.c.i` | the admitted assignment-RHS fixture: `void f(void) { int x; int y; x = y++; }` |
| `tests/frontend/subset/postincr-decl.c.i` | the admitted declaration-initializer fixture: `void f(void) { int y; int x = y++; }` |
| `tests/frontend/subset/postincr-if.c.i` | the admitted `if`-condition fixture: `void f(int n) { int i; if (i++ < n) { i = 0; } }` |
| `tests/frontend/subset/postincr-index.c.i` | the admitted assignment-lvalue index fixture: `void f(void) { unsigned char a[2]; int i; int v; a[i++] = v; }` |
| `tests/frontend/subset/postincr-return.c.i` | the admitted direct-return fixture: `int f(void) { int y; return y++; }` |
| `tests/frontend/subset/postincr-pointer.c.i` | the admitted pointer-operand fixture: `unsigned char *f(unsigned char *p) { return p++; }` |
| `tests/frontend/subset/postincr-field.c.i` | the admitted field-operand fixture: `unsigned long f(struct map_range *m) { return m->upper++; }` |
| `tests/frontend/subset/postincr-loop-cond.c.i` | the loop-condition refusal fixture: `void f(void) { int i; while (i++) { } }` |
| `tests/frontend/subset/postincr-for-cond.c.i` | the `for`-condition refusal fixture: `void f(void) { int i; for (i = 0; i++; i++) { } }` |
| `tests/frontend/subset/postincr-short-circuit.c.i` | the short-circuit-right refusal fixture: `void f(void) { int x; int y; x = y && y++; }` |
| `tests/frontend/subset/postincr-conditional-arm.c.i` | the conditional-arm refusal fixture: `void f(void) { int x; int c; int y; x = c ? y++ : 0; }` |
| `tests/frontend/subset/postincr-sizeof.c.i` | the `sizeof`-operand refusal fixture: `void f(void) { int y; unsigned long n; n = sizeof(y++); }` |
| `tests/frontend/subset/postincr-nested-lvalue.c.i` | the nested-lvalue refusal fixture: `void f(void) { int a[2]; int i; int x; x = a[i++]++; }` |
| `tests/frontend/subset/null-ptr.c.i` | the admitted null-pointer initializer, assignment and explicit-cast fixture: `void f(void) { unsigned long *p = 0; unsigned char *q = (unsigned char *)0; void *v = (void *)0; p = 0; v = 0; }` |
| `tests/frontend/subset/null-cmp.c.i` | the admitted null-comparison fixture: `int f(unsigned long *p) { int a = p == 0; int b = p != (void *)0; int c = 0 == p; return a + b + c; }` |
| `tests/frontend/subset/null-cond.c.i` | the admitted conditional null-arm fixture: `unsigned char *pickA(int c, unsigned char *p) { return c ? p : 0; }` and `unsigned char *pickB(int c, unsigned char *p) { return c ? 0 : p; }` |
| `tests/frontend/subset/null-arg.c.i` | the admitted null call-argument fixture: `unsigned long *id(unsigned long *p) { return p; }`, `unsigned long *call_zero(void) { return id(0); }` and `void release_zero(void) { free(0); }` |
| `tests/frontend/subset/null-return.c.i` | the admitted pointer null-return fixture: `unsigned char *empty(void) { return 0; }` |
| `tests/frontend/subset/helper.c.i` | the admitted helper-pattern fixture: `unsigned long *store_upper(struct map_range *m, unsigned long n)` with a null check, `return 0`, `m->upper = n` and `return &m->upper`, `unsigned long *alloc_range(unsigned long n) { return malloc(n * 24); }` and `void release(unsigned long *p) { free(p); }` |
| `tests/frontend/TranslateRun.lean` | `parseSubsetRow`, `expectedSubsetProgram`, `subsetAdmitRow`, `subsetRefuseRow`, `checkSubsetRow`, `runSubset` and the 28 rows |
| `tests/frontend/check.sh` | the harness: builds the three modules, stages the decoder, passes `--subset` to the driver |
| `Sealean/C/Frontend/Translate.lean` | the subject under test (expression and lvalue hoist lowering, `@post` post-increment lowering, `translateCallArgs` string lowering, `translateReturnExpr` return-call lowering and `translateUnit`) |
| `Sealean/C/Frontend/Parser.lean` | read-only input; fixes which constructs can reach `translateUnit` at all |

**Manifest semantics.** `row` is the row name, printed as `PASS subset-<row>`;
`fixture` is the path stem read as `tests/frontend/<fixture>.i` and passed to
`parseUnit`; `expect` is `admit` or `refuse`. An `admit` row carries `-` in
every refusal column; a `refuse` row carries `kind` (`typeError` or
`unsupportedConstruct`), `construct` (`inferProgram`, `CabsEcall` or
`CabsEpostincr`) and the exact `file`, `line` and `col` the translation error
must report. The driver drops the header line, ignores blank lines, and treats
every remaining line as one row; a malformed line prints `FAIL subset manifest:
<detail>` and fails the run.

**Observable outcome.** The command exits 0, stdout carries `PASS
subset-string-arg`, `PASS subset-string-arg-unsound`, `PASS
subset-string-arg-undefined`, `PASS subset-return-call`, `PASS
subset-return-call-extern`, `PASS subset-return-call-malloc`, `PASS
subset-return-call-void`, `PASS subset-return-call-string`, `PASS
subset-return-call-undefined`, `PASS subset-postincr-assign`, `PASS
subset-postincr-decl`, `PASS subset-postincr-if`, `PASS
subset-postincr-index`, `PASS subset-postincr-return`, `PASS
subset-postincr-pointer`, `PASS subset-postincr-field`, `PASS
subset-postincr-loop-cond`, `PASS subset-postincr-for-cond`, `PASS
subset-postincr-short-circuit`, `PASS subset-postincr-conditional-arm`, `PASS
subset-postincr-sizeof` and `PASS subset-postincr-nested-lvalue`, `PASS
subset-null-ptr`, `PASS subset-null-cmp`, `PASS subset-null-cond`, `PASS
subset-null-arg`, `PASS subset-null-return` and `PASS subset-helper`, and the
total line is `28 passed, 0 failed`. The driver's assertions are:

1. **`subset-string-arg`** — `parseUnit "subset/string-arg.c"` returns `ok tu`;
   `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p` equals
   the expected program:
   - `log_msg : void → [(msg, .ptr .u8)]` with body `.ret none`;
   - `notify : void → []` with body
     `.seq (.block (.seq (.declArray "@str:2:29" .u8 3 (some [.num 104 .int,
     .num 105 .int, .num 0 .int])) (.call "log_msg" [.addrOfIndex
     (.var "@str:2:29" (.array .u8 3)) (.num 0 .int) (.ptr .u8)] none)))
     (.ret none)`.
   Void function bodies whose right spine does not already end in `.ret none`
   are normalized by the adapter: an empty body becomes `.ret none` and a
   non-empty body is wrapped as `.seq body (.ret none)`. The hoisted byte array
   is the character bytes of `"hi"` plus the terminating NUL, and the argument
   is the address of its first element; the callee's pointer parameter accepts
   it and `checkProgram` confirms the emitted term.
2. **`subset-string-arg-unsound`** — `parseUnit "subset/string-arg-unsound.c"`
   returns `ok tu`; `translateUnit tu` returns an error whose kind is
   `.typeError`, construct is `inferProgram`, file is
   `subset/string-arg-unsound.c`, line is 2, column is 1 (the `notify`
   definition), and detail is non-empty. The fixture's callee takes an integer
   parameter, which the hoisted `&name[0]` pointer argument cannot satisfy, so
   source typing refuses it.
3. **`subset-string-arg-undefined`** — `parseUnit
   "subset/string-arg-undefined.c"` returns `ok tu`; `translateUnit tu` returns
   an error whose kind is `.typeError`, construct is `inferProgram`, file is
   `subset/string-arg-undefined.c`, line is 1, column is 1 (the `notify`
   definition), and detail is non-empty. A string argument does not admit an
   undefined callee: the call name must still resolve to a program function.
4. **`subset-return-call`** — `parseUnit "subset/return-call.c"` returns `ok
   tu`; `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p`
   equals the expected program with two functions in order: `id` returning its
   parameter and `f` whose body is `.block (.seq (.decl "@ret:id:2:25" .int
   (.undef .int)) (.seq (.call "id" [.var "x" .int] (some ("@ret:id:2:25",
   .int))) (.ret (some (.var "@ret:id:2:25" .int)))))`. The deterministic
   temporary `@ret:<callee>:<line>:<col>` is scoped to the return's block and
   bound by a `decl` before the call and returned by value.
5. **`subset-return-call-extern`** — `parseUnit
   "subset/return-call-extern.c"` returns `ok tu`; `translateUnit tu` returns
   `ok p`; `checkProgram p` is true; and `p` equals the expected program whose
   `check` body binds `@ret:have_sub_uids:1:92` of type `.u8`, makes the
   `.externCall "have_sub_uids"` with `(p, lo, count)`, and returns the
   temporary. The callee is the frozen `libSig` entry, not a program function.
6. **`subset-return-call-malloc`** — `parseUnit
   "subset/return-call-malloc.c"` returns `ok tu`; `translateUnit tu` returns
   `ok p`; `checkProgram p` is true; and `p` equals the expected program whose
   `alloc` body binds `@ret:malloc:1:54` of type `.ptr .void`, calls
   `.externCall "malloc"` with `.var "n" .u64`, and returns the temporary; the
   `void *` result is assignable to the declared `unsigned char *` return.
7. **`subset-return-call-void`** — `parseUnit "subset/return-call-void.c"`
   returns `ok tu`; `translateUnit tu` returns `ok p`; `checkProgram p` is
   true; and `p` equals the expected program whose `log_msg` body is `.ret
   none` (empty void body normalized by fall-off) and whose `notify` body is
   `.block (.seq (.call "log_msg" [.var "msg" (.ptr .u8)] none) (.ret none))`:
   a void result is discarded and followed by a value-less return, with no
   temporary.
8. **`subset-return-call-string`** — `parseUnit
   "subset/return-call-string.c"` returns `ok tu`; `translateUnit tu` returns
   `ok p`; `checkProgram p` is true; and `p` equals the expected program whose
   `log_msg` body is `.ret none` (empty void body normalized by fall-off) and
   whose `notify` body is `.block (.seq (.declArray "@str:2:36" .u8 3 (some
   [.num 104 .int, .num 105 .int, .num 0 .int])) (.seq (.call "log_msg"
   [.addrOfIndex (.var "@str:2:36" (.array .u8 3)) (.num 0 .int) (.ptr .u8)]
   none) (.ret none)))`. The string argument is hoisted through the shared
   call-argument path and the return-call lowering discards the void result.
9. **`subset-return-call-undefined`** — `parseUnit
   "subset/return-call-undefined.c"` returns `ok tu`; `translateUnit tu`
   returns an error whose kind is `.unsupportedConstruct`, construct is
   `CabsEcall`, file is `subset/return-call-undefined.c`, line is 1, column is
   29 (the call's position), and detail is non-empty. A returned call to an
   undefined or prototype-only program function remains an adapter refusal.
10. **`subset-postincr-assign`** — `parseUnit
    "subset/postincr-assign.c"` returns `ok tu`; `translateUnit tu` returns
    `ok p`; `checkProgram p` is true; and `p` equals the expected program whose
    `f` body is `.seq (existing body) (.ret none)` where the existing body
    declares `x` and `y` and then has `.block (.seq (.decl "@post:1:35" .int
    (.var "y" .int)) (.seq (.assign (.var "y" .int) (.arith .add (.var "y"
    .int) (.num 1 .int) .int)) (.assign (.var "x" .int) (.var "@post:1:35"
    .int))))`: the temporary holds the old value, the operand is incremented
    before the assignment, and the void fall-off normalization appends the
    terminal `.ret none`.
11. **`subset-postincr-decl`** — `parseUnit "subset/postincr-decl.c"` returns
    `ok tu`; `translateUnit tu` returns `ok p`; `checkProgram p` is true; and
    `p` equals the expected program whose `f` body is `.seq (existing body)
    (.ret none)` where the existing body declares `y`, then `.seq (.seq
    (.decl "@post:1:32" .int (.var "y" .int)) (.assign (.var "y" .int)
    (.arith .add (.var "y" .int) (.num 1 .int) .int))) (.decl "x" .int (.var
    "@post:1:32" .int))`: the prelude is sequenced before the outward
    declaration, which stays visible in the enclosing block, and the void
    fall-off normalization appends the terminal `.ret none`.
12. **`subset-postincr-if`** — `parseUnit "subset/postincr-if.c"` returns `ok
    tu`; `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p`
    equals the expected program whose `f` body is `.seq (existing body)
    (.ret none)` where the existing body declares `i` and then has `.block
    (.seq (.decl "@post:1:29" .int (.var "i" .int)) (.seq (.assign (.var "i"
    .int) (.arith .add (.var "i" .int) (.num 1 .int) .int)) (.ite (.cmp .lt
    (.var "@post:1:29" .int) (.var "n" .int)) (.assign (.var "i" .int) (.num
    0 .int)) .skip)))`: the `if` condition reads the old value from the
    hoisted temporary, and the void fall-off normalization appends the
    terminal `.ret none`.
13. **`subset-postincr-index`** — `parseUnit "subset/postincr-index.c"`
    returns `ok tu`; `translateUnit tu` returns `ok p`; `checkProgram p` is
    true; and `p` equals the expected program whose `f` body is `.seq
    (existing body) (.ret none)` where the existing body declares the array
    `a`, `i` and `v`, then has `.block (.seq (.decl "@post:1:53" .int (.var
    "i" .int)) (.seq (.assign (.var "i" .int) (.arith .add (.var "i" .int)
    (.num 1 .int) .int)) (.assign (.index (.var "a" (.array .u8 2)) (.var
    "@post:1:53" .int) .u8) (.var "v" .int))))`: the assignment target's index
    expression hoists left-to-right before the store, and the void fall-off
    normalization appends the terminal `.ret none`.
14. **`subset-postincr-return`** — `parseUnit "subset/postincr-return.c"`
    returns `ok tu`; `translateUnit tu` returns `ok p`; `checkProgram p` is
    true; and `p` equals the expected program whose `f` body declares `y` and
    then has `.block (.seq (.decl "@post:1:30" .int (.var "y" .int)) (.seq
    (.assign (.var "y" .int) (.arith .add (.var "y" .int) (.num 1 .int)
    .int)) (.ret (some (.var "@post:1:30" .int)))))`: the direct return returns
    the old value.
15. **`subset-postincr-pointer`** — `parseUnit "subset/postincr-pointer.c"`
    returns `ok tu`; `translateUnit tu` returns `ok p`; `checkProgram p` is
    true; and `p` equals the expected program whose `f` body is `.block (.seq
    (.decl "@post:1:46" (.ptr .u8) (.var "p" (.ptr .u8))) (.seq (.assign
    (.var "p" (.ptr .u8)) (.addrOfIndex (.var "p" (.ptr .u8)) (.num 1 .int)
    (.ptr .u8))) (.ret (some (.var "@post:1:46" (.ptr .u8))))))`: a pointer
    operand increments through the existing pointer compound-assignment rule.
16. **`subset-postincr-field`** — `parseUnit "subset/postincr-field.c"`
    returns `ok tu`; `translateUnit tu` returns `ok p`; `checkProgram p` is
    true; and `p` equals the expected program whose `f` body is `.block (.seq
    (.decl "@post:1:55" .u64 (.fieldLoad (.var "m" (.ptr (.struct "map_range"
    24 8))) "upper" 0 .u64)) (.seq (.assign (.index (.addrOfField (.var "m"
    (.ptr (.struct "map_range" 24 8))) "upper" 0 (.ptr .u64)) (.num 0 .int)
    .u64) (.arith .add (.index (.addrOfField (.var "m" (.ptr (.struct
    "map_range" 24 8))) "upper" 0 (.ptr .u64)) (.num 0 .int) .u64) (.num 1
    .int) .u64)) (.ret (some (.var "@post:1:55" .u64)))))`: the field read uses
    `fieldLoad` and the field lvalue lowers through the registry.
17. **`subset-postincr-loop-cond`** — `parseUnit
    "subset/postincr-loop-cond.c"` returns `ok tu`; `translateUnit tu` returns
    an error whose kind is `.unsupportedConstruct`, construct is
    `CabsEpostincr`, file is `subset/postincr-loop-cond.c`, line is 1, column
    is 31, and detail is non-empty (the loop condition is an excluded context).
18. **`subset-postincr-for-cond`** — `parseUnit
    "subset/postincr-for-cond.c"` returns `ok tu`; `translateUnit tu` returns
    an error whose kind is `.unsupportedConstruct`, construct is
    `CabsEpostincr`, file is `subset/postincr-for-cond.c`, line is 1, column
    is 36, and detail is non-empty (the `for` condition is an excluded
    context).
19. **`subset-postincr-short-circuit`** — `parseUnit
    "subset/postincr-short-circuit.c"` returns `ok tu`; `translateUnit tu`
    returns an error whose kind is `.unsupportedConstruct`, construct is
    `CabsEpostincr`, file is `subset/postincr-short-circuit.c`, line is 1,
    column is 40, and detail is non-empty (the right operand of `&&` is an
    excluded context).
20. **`subset-postincr-conditional-arm`** — `parseUnit
    "subset/postincr-conditional-arm.c"` returns `ok tu`; `translateUnit tu`
    returns an error whose kind is `.unsupportedConstruct`, construct is
    `CabsEpostincr`, file is `subset/postincr-conditional-arm.c`, line is 1,
    column is 46, and detail is non-empty (a conditional arm is an excluded
    context).
21. **`subset-postincr-sizeof`** — `parseUnit "subset/postincr-sizeof.c"`
    returns `ok tu`; `translateUnit tu` returns an error whose kind is
    `.unsupportedConstruct`, construct is `CabsEpostincr`, file is
    `subset/postincr-sizeof.c`, line is 1, column is 50, and detail is
    non-empty (a `sizeof` operand is an excluded context).
22. **`subset-postincr-nested-lvalue`** — `parseUnit
    "subset/postincr-nested-lvalue.c"` returns `ok tu`; `translateUnit tu`
    returns an error whose kind is `.unsupportedConstruct`, construct is
    `CabsEpostincr`, file is `subset/postincr-nested-lvalue.c`, line is 1,
    column is 47, and detail is non-empty (a post-increment nested in the
    operand lvalue is an excluded context).
23. **`subset-null-ptr`** — `parseUnit "subset/null-ptr.c"` returns `ok tu`;
    `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p` equals
    the expected program whose `f` body declares `p : .ptr .u64` and
    `q : .ptr .u8` and `v : .ptr .void` with explicit `.cast (.num 0 .int)`
    initializers to their pointer types, then assigns the same casts to `p`
    and `v`, ending in `.ret none`. The two explicit `(T *)0` spellings and
    `(void *)0` stay explicit casts; the plain `0` initializer and assignment
    are wrapped by inference in casts to the declared pointer type.
24. **`subset-null-cmp`** — `parseUnit "subset/null-cmp.c"` returns `ok tu`;
    `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p` equals
    the expected program whose `a`, `b` and `c` declarations are respectively
    `.un .not (.var "p" (.ptr .u64)) .int`, `.un .not (.un .not (.var "p"
    (.ptr .u64)) .int) .int` and `.un .not (.var "p" (.ptr .u64)) .int`,
    followed by the sum return. `p == 0`, `p != (void *)0` and `0 == p` are
    lowered to pointer truthiness; other pointer comparisons and nonzero
    integer comparisons stay refused.
25. **`subset-null-cond`** — `parseUnit "subset/null-cond.c"` returns `ok tu`;
    `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p` equals
    the expected two-function program whose `pickA` returns `.cond (.var "c"
    .int) (.var "p" (.ptr .u8)) (.cast (.num 0 .int) (.ptr .u8)) (.ptr .u8)`
    and whose `pickB` returns the same conditional with the null arm cast on
    the left. Each null arm is cast to the other arm's pointer type.
26. **`subset-null-arg`** — `parseUnit "subset/null-arg.c"` returns `ok tu`;
    `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p` equals
    the expected program: `id` returns its parameter; `call_zero` is `.block
    (.seq (.decl "@ret:id:2:43" (.ptr .u64) (.undef (.ptr .u64))) (.seq
    (.call "id" [.cast (.num 0 .int) (.ptr .u64)] (some ("@ret:id:2:43", .ptr
    .u64))) (.ret (some (.var "@ret:id:2:43" (.ptr .u64))))))`; and
    `release_zero` is `.seq (.externCall "free" [.cast (.num 0 .int) (.ptr
    .void)] none) (.ret none)`. The program-call argument is cast to the
    parameter pointer type and the library object-pointer argument to
    `.ptr .void`.
27. **`subset-null-return`** — `parseUnit "subset/null-return.c"` returns
    `ok tu`; `translateUnit tu` returns `ok p`; `checkProgram p` is true; and
    `p` equals the expected program whose `empty` body is `.ret (some (.cast
    (.num 0 .int) (.ptr .u8)))`: returning zero from a pointer function casts
    the null constant to the return type.
28. **`subset-helper`** — `parseUnit "subset/helper.c"` returns `ok tu`;
    `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p` equals
    the expected helper program: `store_upper` checks `m == 0` as `.un .not
    (.var "m" (.ptr (.struct "map_range" 24 8))) .int`, returns `.cast (.num 0
    .int) (.ptr .u64)` in that branch, stores `n` through the index-0 lvalue
    over `.addrOfField (.var "m" ...) "upper" 0 (.ptr .u64)`, and returns that
    field address; `alloc_range` lowers `return malloc(n * 24)` to `.block
    (.seq (.decl "@ret:malloc:8:60" (.ptr .void) (.undef (.ptr .void))) (.seq
    (.externCall "malloc" [.arith .mul (.var "n" .u64) (.num 24 .int) .u64]
    (some ("@ret:malloc:8:60", .ptr .void))) (.ret (some (.var
    "@ret:malloc:8:60" (.ptr .void))))))`; and `release` is `.seq (.externCall
    "free" [.var "p" (.ptr .u64)] none) (.ret none)`.

A failed row prints `FAIL subset-<row>: <detail>` on stderr, the run's total
reports the row as failed, and the harness exits 1. A returned program where a
refusal is expected prints `snippet translated instead of refusing`; a kind,
construct or position difference prints both sides as `<kind> <construct> at
<file>:<line>:<col>`, prefixed by `kind:`, `construct:` or `position:`; an empty
detail prints `refusal detail is empty`; an admit row with no expected program
prints `no expected program defined for subset row <row>`. An unreadable
fixture, unreadable manifest or build failure exits 2.

**Focused command** (from the repository root):

```sh
bash tests/frontend/check.sh --subset
```

It needs Lean and the staged decoder only; no gcc, runtime, oracle, network or
model is involved.

**Mock shape.** None. The inputs are checked-in text files and the built
library; the only boundaries are `check.sh` invoking `lake` and the driver
reading the fixtures and manifest. There is no clock, network, model, service
or mutable global to fake.

**Scope of this section.** It binds the `--subset` selection, the manifest and
fixtures it reads, and the 28 subset rows. F1's `--admit` rows, F2's
`--unit` rows, F3's `--refusals` rows, F4's `--controls` rows, F5's `--docs`
row and F6's `--directives` rows keep their own contracts. This section is
documentation and gates nothing: `--subset` never reads this file.

### F7b — structural rows (`--structural`)

The structural rows pin the stable named diagnostics of the excluded
structural forms through the process boundary of `bash tests/frontend/check.sh
--structural`. The mode reads the fixture bytes, calls `Parser.parseUnit` and
`Translate.translateUnit`, and asserts the full error: kind, construct, file,
line, column and the exact detail string. It covers the struct-definition and
anonymous-struct `TSpec_struct` details, the dot-member `CabsEmemberof`
detail on an expression statement, an address-of member and a statement
post-increment lvalue, the `PDecl` pointer-depth detail, the preserved
unknown-tag and by-value struct details, the parser's `_Atomic` qualifier and
type refusals, and the direct-construction `Q_Atomic`/`TSpec_Atomic`
translation refusals.

**Actor.** A developer running the frontend harness from the repository root.

**External boundary.** The process boundary of `bash tests/frontend/check.sh
--structural`. The observable is the command's exit status, its stdout rows and
its stderr failure lines. The harness builds `Sealean.C.Frontend.Parser`,
`Sealean.C.Frontend.Translate` and `Sealean.C.Source.Program`, stages the
read-only `tests/parser/CabsDiff.lean` olean, and runs `lake env lean --run
tests/frontend/TranslateRun.lean --structural`. The rows are never phrased as a
call to `setBad`, `dotMemberDetail` or any other internal function.

**Inputs.**

| path | role |
| --- | --- |
| `tests/frontend/refusal/struct-definition.c.i` | field-list definition fixture: `void f(void) { struct S { int x; } v; }` |
| `tests/frontend/refusal/anonymous-struct.c.i` | anonymous struct fixture: `void f(void) { struct { int x; } v; }` |
| `tests/frontend/refusal/memberof.c.i` | dot-member expression-statement fixture: `void f(void) { int x; x.y; }` |
| `tests/frontend/structural/dot-member-address.c.i` | address-of dot-member fixture: `void f(void) { int x; &x.y; }` |
| `tests/frontend/structural/dot-member-postincr.c.i` | statement post-increment dot-member fixture: `void f(void) { int x; x.y++; }` |
| `tests/frontend/refusal/ptr-depth2.c.i` | pointer-depth-two fixture: `void f(void) { int **p; }` |
| `tests/frontend/refusal/struct-type.c.i` | unknown-tag fixture: `void f(void) { struct S x; }` |
| `tests/frontend/structural/struct-object.c.i` | by-value registered-struct fixture: `void f(void) { struct Wal x; }` |
| `tests/parser/refusal/atomic-qual.c.i` | parser `_Atomic` qualifier fixture: `_Atomic int x;` |
| `tests/parser/refusal/atomic-type.c.i` | parser `_Atomic(T)` type fixture: `_Atomic(int) x;` |
| `tests/frontend/structural/atomic-base.c.i` | empty-function base whose parsed specifiers receive the injected `_Atomic` qualifier or specifier: `void f(void) { }` |
| `tests/frontend/TranslateRun.lean` | `structuralRows`, `injectAtomic`, `checkStructuralRow`, `runStructural` and the twelve rows |
| `tests/frontend/check.sh` | the harness: builds the three modules, stages the decoder, passes `--structural` to the driver |
| `Sealean/C/Frontend/Translate.lean` | the subject under test (structural refusal sites) |
| `Sealean/C/Frontend/Parser.lean` | read-only input; fixes the parser's `_Atomic` refusal names and positions |

**Observable outcome.** The command exits 0, stdout carries the twelve rows
below, and the total line is `12 passed, 0 failed`. Every translate row
requires a parse success, a translation error, and the exact kind, construct,
file, line, column and detail; both direct-construction `_Atomic` translate
rows require a non-empty detail. The rows are:

1. **`structural-struct-definition`** — `translateUnit` refuses
   `refusal/struct-definition.c` with kind `unsupportedConstruct`, construct
   `TSpec_struct`, line 1, column 16 and detail `struct definition is outside
   the admitted source subset`.
2. **`structural-anonymous-struct`** — `translateUnit` refuses
   `refusal/anonymous-struct.c` with kind `unsupportedConstruct`, construct
   `TSpec_struct`, line 1, column 16 and detail `anonymous struct is outside
   the admitted source subset`.
3. **`structural-memberof-statement`** — `translateUnit` refuses
   `refusal/memberof.c` with kind `unsupportedConstruct`, construct
   `CabsEmemberof`, line 1, column 24 and detail `dot member access is outside
   the admitted source subset`.
4. **`structural-memberof-address`** — `translateUnit` refuses
   `structural/dot-member-address.c` with kind `unsupportedConstruct`,
   construct `CabsEmemberof`, line 1, column 25 (the member expression's `.`
   position) and the dot-member detail.
5. **`structural-memberof-postincr`** — `translateUnit` refuses
   `structural/dot-member-postincr.c` with kind `unsupportedConstruct`,
   construct `CabsEmemberof`, line 1, column 24 and the dot-member detail.
6. **`structural-pointer-depth`** — `translateUnit` refuses
   `refusal/ptr-depth2.c` with kind `unsupportedConstruct`, construct `PDecl`,
   line 1, column 21 and detail `pointer depth two or more`.
7. **`structural-struct-tag-unknown`** — `translateUnit` refuses
   `refusal/struct-type.c` with kind `unsupportedConstruct`, construct
   `TSpec_struct`, line 1, column 16 and detail `struct tag S is outside the
   layout registry`.
8. **`structural-struct-object`** — `translateUnit` refuses
   `structural/struct-object.c` with kind `unsupportedConstruct`, construct
   `Declaration_base`, line 1, column 27 and detail `a struct-typed object
   declaration`.
9. **`structural-atomic-qual-parse`** — `parseUnit` refuses
   `refusal/atomic-qual.c` with kind `unsupportedConstruct`, construct
   `Q_Atomic`, line 1 and column 1.
10. **`structural-atomic-type-parse`** — `parseUnit` refuses
    `refusal/atomic-type.c` with kind `unsupportedConstruct`, construct
    `TSpec_Atomic`, line 1 and column 1.
11. **`structural-atomic-qual-translate`** — the parsed empty function of
    `structural/atomic-base.c` with a `Q_Atomic` qualifier appended to its
    specifiers is refused by `translateUnit` with kind `unsupportedConstruct`,
    construct `Q_Atomic`, line 1, column 1 and a non-empty detail.
12. **`structural-atomic-type-translate`** — the same parsed function with a
    `TSpec_Atomic` specifier appended is refused by `translateUnit` with kind
    `unsupportedConstruct`, construct `TSpec_Atomic`, line 1, column 1 and a
    non-empty detail.

A failed row prints `FAIL structural-<row>: <detail>` on stderr, the run's
total reports the row as failed, and the harness exits 1; an unreadable fixture
or build failure exits 2.

**Focused command** (from the repository root):

```sh
bash tests/frontend/check.sh --structural
```

It needs only Lean and the built modules; no gcc, runtime, oracle, network or
model is involved.

**Mock shape.** None. The inputs are checked-in text files and the built
library; the only boundaries are `check.sh` invoking `lake` and the driver
reading the fixtures. There is no clock, network, model, service or mutable
global to fake.

**Scope of this section.** It binds the `--structural` selection, its fixtures
and its 12 rows. F1–F7 keep their own contracts; this section is documentation
and gates nothing: `--structural` never reads this file.

This file is test-only documentation. It gates nothing: neither `--admit`,
`--unit`, `--refusals`, `--controls`, `--subset`, `--structural`, `--docs` nor
`--directives` reads it. It records the rows' contracts, including the behavior
each row rules out, rather than executing them.
