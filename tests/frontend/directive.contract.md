# C frontend directive contract

Normative description of the rows `bash tests/frontend/check.sh --directives`
prints for preprocessor directives: which pragma and line-marker forms reach
the next admitted or refused construct, how marker provenance positions a
refusal, and which directive spellings are refused. It describes the parser
and translator outcomes the driver observes, not how the lexer is built. The
file is test-only and is not part of `lake build`.

Every row prints one `PASS <row>` line on stdout, or a `FAIL <row>: <detail>`
line on stderr, and the run ends with `N passed, M failed`. The harness exits
`0` when every selected row passed, `1` on a row failure and `2` on a usage or
setup error.

### D1 — inert `#pragma` and line markers

The accepted inert directives do not disturb the admitted constructs that
follow them: a unit carrying pragma and line-marker forms translates to the
functions its declarations spell.

**Actor.** A developer running the frontend harness from the repository root.

**External boundary.** The process boundary of `bash tests/frontend/check.sh
--directives`. The observable is the command's exit status, its stdout rows
and its stderr failure lines. The harness builds
`Sealean.C.Frontend.Parser`, `Sealean.C.Frontend.Translate` and
`Sealean.C.Source.Program`, stages the read-only `tests/parser/CabsDiff.lean`
olean, and runs `lake env lean --run tests/frontend/TranslateRun.lean
--directives`; the driver reads the checked-in fixture, calls
`Parser.parseUnit` and `Translate.translateUnit`, and prints the row. The row
is never phrased as a call to the lexer's directive scanner or any other
internal function.

**Given inputs.** `tests/frontend/directive/positive.c.i` carries, in order:
`# 1 "directive/positive.c"`, `#pragma once`, `# pragma GCC diagnostic
ignored "-Wunused"`, `#line 20 "directive/renamed.c"`, `#line 30` (no
filename), `# line 31 "directive/renamed2.c"`, `void f(void) { }` and
`int g(int x) { return x; }`. The driver parses it with the parser file name
`directive/positive.c`.

**Input paths.** `tests/frontend/directive/positive.c.i`, the driver's
`directivePositiveRow` in `tests/frontend/TranslateRun.lean`, and the harness
`tests/frontend/check.sh`. The subject boundaries are `parseUnit` in
`Sealean/C/Frontend/Parser.lean` and `translateUnit` in
`Sealean/C/Frontend/Translate.lean`.

**Observable outcome.** The row is named `directive-positive`. Its assertions,
in order, are:

1. `parseUnit "directive/positive.c"` returns `ok tu`;
2. `translateUnit tu` returns `ok p`;
3. `checkProgram p = true`;
4. `p.funcs` binds in declaration order to the names `["f", "g"]`;
5. their return types are `[.void, .int]`;
6. their parameter lists are `[[], [("x", .int)]]`.

The relation binds each translated function field to its C declaration —
`void f(void) { }` gives name `f`, return `.void` and no parameters;
`int g(int x) { return x; }` gives name `g`, return `.int` and parameter
`("x", .int)` — rather than checking tokens in emitted text. A failed row
prints `FAIL directive-positive: <detail>` on stderr, the run's total reports
the row as failed, and the harness exits 1. A parse or translation failure
prints the parser or translator error; a signature mismatch prints the
differing list. An unreadable fixture or a build failure exits 2 without
running the row.

**Focused command** (from the repository root):

```sh
bash tests/frontend/check.sh --directives
```

**Mock shape.** None. The input is a checked-in preprocessed text file and the
typing authority is the built library; the only boundaries are `check.sh`
invoking `lake` and the driver reading the fixture. There is no clock,
network, model, service or mutable global to fake.

**Scope of this section.** It binds the `directive-positive` row and the
fixture it reads. D2's provenance rows and D3–D5's refusal rows keep their own
descriptions below. The directives harness never reads this file.

### D2 — provenance through markers and pragma

Accepted pragma and line markers map the position of a later refused
construct, and a `#line` without a filename or with line `0` follows the
marker rules.

**Actor.** A developer running the frontend harness from the repository root.

**External boundary.** The process boundary of `bash tests/frontend/check.sh
--directives`, as in D1: the harness builds the three modules, stages the
decoder and runs `lake env lean --run tests/frontend/TranslateRun.lean
--directives`; the driver reads each checked-in fixture, calls
`Parser.parseUnit` and `Translate.translateUnit`, and prints the row.

**Given inputs.** `tests/frontend/directive/provenance.c.i` carries, in order:
`# 1 "directive/provenance.c"`, `#pragma once`, `#line 12`, `void a(void) {
}`, `#line 50 "directive/moved.c"`, `#pragma once`, `void b(void) { break;
}`. `tests/frontend/directive/provenance-no-file.c.i` carries: `# 1
"directive/base.c"`, `#pragma once`, `#line 7`, `#line 0
"directive/ignored.c"`, `void c(void) { break; }`.

**Input paths.** `tests/frontend/directive/provenance.c.i`,
`tests/frontend/directive/provenance-no-file.c.i`, the driver's
`directiveProvenanceRow` in `tests/frontend/TranslateRun.lean`, and
`tests/frontend/check.sh`. The subject boundaries are `parseUnit` and
`translateUnit`.

**Observable outcome.** There are two rows:

1. `directive-provenance` parses `provenance.c.i` with the parser file name
   `directive/provenance.c`; `parseUnit` returns `ok tu`, and `translateUnit
   tu` returns `.error e` with `e.kind = .unsupportedConstruct`, `e.construct
   = "CabsSbreak"`, `e.file = "directive/moved.c"`, `e.line = 51` and
   `e.col = 16`. The `#pragma once` occupies mapped line 50 in the mapped
   file, so the `break` in the next physical line is at mapped line 51,
   column 16.
2. `directive-provenance-no-file` parses `provenance-no-file.c.i` with the
   parser file name `directive/provenance-no-file.c`; `parseUnit` returns
   `ok tu`, and `translateUnit tu` returns `.error e` with `e.kind =
   .unsupportedConstruct`, `e.construct = "CabsSbreak"`, `e.file =
   "directive/base.c"`, `e.line = 8` and `e.col = 16`. The filename-less
   `#line 7` keeps `directive/base.c`, and `#line 0` does not remap the
   position, so the refused construct stays at line 8 column 16 in
   `directive/base.c`.

Each row asserts the parsed structure and the structured error fields rather
than tokens in generated text. A parse failure prints `parse <kind>
construct=<construct> at <file>:<line>:<col>`; a returned program prints
`unit translated instead of refusing`; a kind, construct or position
difference prints both sides as `<kind> <construct> at
<file>:<line>:<col>`, prefixed by `kind:`, `construct:` or `position:`. An
unreadable fixture exits 2 without running the rows.

**Focused command** (from the repository root):

```sh
bash tests/frontend/check.sh --directives
```

**Mock shape.** None. The inputs are checked-in preprocessed text files and
the built library; the only boundaries are `check.sh` invoking `lake` and the
driver reading the fixtures. There is no clock, network, model, service or
mutable global to fake.

**Scope of this section.** It binds the `directive-provenance` and
`directive-provenance-no-file` rows and the fixtures they read. D1's positive
row and D3–D5's refusal rows keep their own descriptions.

### D3 — unknown directive refused with spelling and location

An unknown directive is refused as a lexical error naming the directive
spelling and its mapped position, including after horizontal whitespace.

**Actor.** A developer running the frontend harness from the repository root.

**External boundary.** The process boundary of `bash tests/frontend/check.sh
--directives`, as in D1: the harness builds the three modules, stages the
decoder and runs `lake env lean --run tests/frontend/TranslateRun.lean
--directives`; the driver reads the manifest and each fixture, calls
`Parser.parseUnit`, and prints the row.

**Given inputs.** Each fixture carries the accepted preamble `# 1
"directive/refusal/<row>.c"`, `#pragma once`, `#line 9
"directive/refusal/<row>-mapped.c"`, followed by the refused directive at
column 1 of mapped line 9 in the mapped file:

| row | fixture | refused directive | construct |
| --- | --- | --- | --- |
| `unknown` | `refusal/unknown.c.i` | `#frobnicate 1` | `#frobnicate` |
| `define-spaced` | `refusal/define-spaced.c.i` | `# define X 1` | `#define` |

**Input paths.** `tests/frontend/directive/refusals.tsv`,
`tests/frontend/directive/refusal/unknown.c.i`,
`tests/frontend/directive/refusal/define-spaced.c.i`, the driver's
`parseDirectiveRefusalRow` and `checkDirectiveRefusal` in
`tests/frontend/TranslateRun.lean`, and `tests/frontend/check.sh`.

**Manifest semantics.** `tests/frontend/directive/refusals.tsv` has a header
line and one tab-separated data row per refusal, columns `row`, `fixture`,
`input_path`, `kind`, `construct`, `file`, `line`, `col`. `row` is the
fixture stem; `fixture` is the fixture path under `tests/frontend/directive/`;
`input_path` is passed to `parseUnit` as its file argument; `kind` is the
error kind name (`lexical`); `construct` is the exact refused spelling;
`file`, `line` and `col` are the mapped position the parser must report. The
driver drops the header line, ignores blank lines, and treats every remaining
line as one row; a malformed line prints `FAIL directive manifest: <detail>`
and fails the run.

**Observable outcome.** The rows are named `directive-refuse-<row>` and each
asserts:

1. `parseUnit row.input_path src` returns `.error e` — a returned unit fails
   the row with `fixture parsed instead of refusing`;
2. the error kind name equals `lexical`;
3. the error construct equals the row's `construct` (`#frobnicate` or
   `#define`);
4. the error file, line and column equal the mapped file
   `directive/refusal/<row>-mapped.c`, line 9, column 1.

`define-spaced` pins that whitespace between `#` and the directive word does
not change the refused spelling. A failed row prints `FAIL
directive-refuse-<row>: <detail>` on stderr and the harness exits 1; kind,
construct and position differences print observed and wanted as described in
D2. An unreadable manifest or a build failure exits 2.

**Focused command** (from the repository root):

```sh
bash tests/frontend/check.sh --directives
```

**Mock shape.** None. The inputs are checked-in preprocessed text files, the
manifest and the built library; the only boundaries are `check.sh` invoking
`lake` and the driver reading the manifest and fixtures. There is no clock,
network, model, service or mutable global to fake.

**Scope of this section.** It binds the `directive-refuse-unknown` and
`directive-refuse-define-spaced` rows and the manifest and fixtures they
read. D4 and D5 bind the remaining manifest rows.

### D4 — semantically significant directives refused with spelling and location

Directives that would define macros, include files, or select conditional
compilation are refused at their own spelling and mapped position; no macro
expansion or conditional skipping occurs.

**Actor.** A developer running the frontend harness from the repository root.

**External boundary.** The process boundary of `bash tests/frontend/check.sh
--directives`, as in D1 and D3: the harness builds the three modules, stages
the decoder and runs `lake env lean --run tests/frontend/TranslateRun.lean
--directives`; the driver reads the manifest and each fixture, calls
`Parser.parseUnit`, and prints the row.

**Given inputs.** One fixture per row under
`tests/frontend/directive/refusal/`, each with the preamble `# 1
"directive/refusal/<row>.c"`, `#pragma once`, `#line 9
"directive/refusal/<row>-mapped.c"`, followed by one refused directive at
column 1 of mapped line 9 in the mapped file:

| row | fixture | refused directive | construct |
| --- | --- | --- | --- |
| `define` | `refusal/define.c.i` | `#define X 1` | `#define` |
| `undef` | `refusal/undef.c.i` | `#undef X` | `#undef` |
| `include` | `refusal/include.c.i` | `#include "x.h"` | `#include` |
| `if` | `refusal/if.c.i` | `#if 0` | `#if` |
| `ifdef` | `refusal/ifdef.c.i` | `#ifdef X` | `#ifdef` |
| `ifndef` | `refusal/ifndef.c.i` | `#ifndef X` | `#ifndef` |
| `elif` | `refusal/elif.c.i` | `#elif 1` | `#elif` |
| `else` | `refusal/else.c.i` | `#else` | `#else` |
| `endif` | `refusal/endif.c.i` | `#endif` | `#endif` |
| `error` | `refusal/error.c.i` | `#error stop` | `#error` |
| `warning` | `refusal/warning.c.i` | `#warning w` | `#warning` |
| `ident` | `refusal/ident.c.i` | `#ident "x"` | `#ident` |
| `sccs` | `refusal/sccs.c.i` | `#sccs x` | `#sccs` |

**Input paths.** `tests/frontend/directive/refusals.tsv`, the thirteen
fixtures `tests/frontend/directive/refusal/<row>.c.i`, the driver's
`parseDirectiveRefusalRow` and `checkDirectiveRefusal` in
`tests/frontend/TranslateRun.lean`, and `tests/frontend/check.sh`.

**Observable outcome.** The thirteen rows are named
`directive-refuse-<row>`. Each row asserts `parseUnit row.input_path src`
returns `.error e` with kind `.lexical`, the exact `construct` in the table
above, mapped file `directive/refusal/<row>-mapped.c`, line 9 and column 1,
with non-empty `construct` and `file` and positive `line` and `col`. A
`#define` or `#if` fixture's following source, if any, is not macro-expanded
or conditionally skipped because the directive itself is refused at the `#`.
Failure output and exit status follow D3.

**Focused command** (from the repository root):

```sh
bash tests/frontend/check.sh --directives
```

**Mock shape.** None. The inputs are checked-in preprocessed text files, the
manifest and the built library; the only boundaries are `check.sh` invoking
`lake` and the driver reading them. There is no clock, network, model,
service or mutable global to fake.

**Scope of this section.** It binds the thirteen `directive-refuse-<row>`
rows listed above and the fixtures they read. D1–D3 and D5 keep their own
descriptions.

### D5 — malformed `#line`, bare `#` and malformed numeric marker refused

Malformed line directives, a bare `#` and a malformed numeric line marker are
refused with their own spelling and mapped position.

**Actor.** A developer running the frontend harness from the repository root.

**External boundary.** The process boundary of `bash tests/frontend/check.sh
--directives`, as in D1 and D3: the harness builds the three modules, stages
the decoder and runs `lake env lean --run tests/frontend/TranslateRun.lean
--directives`; the driver reads the manifest and each fixture, calls
`Parser.parseUnit`, and prints the row.

**Given inputs.** One fixture per row under
`tests/frontend/directive/refusal/`, each with the preamble `# 1
"directive/refusal/<row>.c"`, `#pragma once`, `#line 9
"directive/refusal/<row>-mapped.c"`, followed by the refused form at column 1
of mapped line 9 in the mapped file:

| row | fixture | refused form | construct |
| --- | --- | --- | --- |
| `line-no-number` | `refusal/line-no-number.c.i` | `#line` | `#line` |
| `line-trailing` | `refusal/line-trailing.c.i` | `#line 7 extra` | `#line` |
| `line-unterminated` | `refusal/line-unterminated.c.i` | `#line 7 "unterminated` | `#line` |
| `bare-hash` | `refusal/bare-hash.c.i` | `#` | `#` |
| `numeric-malformed` | `refusal/numeric-malformed.c.i` | `# 1` | `#1` |

**Input paths.** `tests/frontend/directive/refusals.tsv`, the five fixtures
`tests/frontend/directive/refusal/<row>.c.i`, the driver's
`parseDirectiveRefusalRow` and `checkDirectiveRefusal` in
`tests/frontend/TranslateRun.lean`, and `tests/frontend/check.sh`.

**Observable outcome.** The five rows are named
`directive-refuse-<row>`. Each row asserts `parseUnit row.input_path src`
returns `.error e` with kind `.lexical`, the exact `construct` in the table
above, mapped file `directive/refusal/<row>-mapped.c`, line 9 and column 1.
The `#line` forms without a number, with trailing text after a number, or
with an unterminated quote report `#line`; the numeric marker without a
filename reports `#1`; the bare `#` reports `#`. Failure output and exit
status follow D3.

**Focused command** (from the repository root):

```sh
bash tests/frontend/check.sh --directives
```

**Mock shape.** None. The inputs are checked-in preprocessed text files, the
manifest and the built library; the only boundaries are `check.sh` invoking
`lake` and the driver reading them. There is no clock, network, model,
service or mutable global to fake.

**Scope of this section.** It binds the five `directive-refuse-<row>` rows
listed above and the fixtures they read. D1–D4 keep their own descriptions.
The `--directives` group contains 23 rows in total: D1's one positive row,
D2's two provenance rows, and D3–D5's twenty refusal rows. This file is
test-only documentation and gates nothing: `--directives` never reads it.
