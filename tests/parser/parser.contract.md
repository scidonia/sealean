# Parser differential contract

Normative description of the rows `tools/parser_differential.sh` prints for the
Lean C frontend: the differential against the six Cabs fixtures, the focused
rows, and the refusal rows. It describes what a row asserts and how it is
named; it does not describe how the parser is built. The file is test-only and
is not part of `lake build`.

## Construct strings

A refusal is one `ParseError` value (`kind`, `construct`, `file`, `line`,
`col`) returned as `Except.error`; no prefix AST, no fallback, no partial
result.

- **Lexical refusals** (`kind = lexical`, produced by the lexer):
  - a `#` directive that is not a `# <line> "<file>" [tail]` marker:
    `construct` is `"#"` followed by the directive word exactly as written
    (`"#pragma"`, `"#ident"`, `"#line"`), or `"#"` for a bare `#`; trailing
    text after the quoted filename is accepted and ignored; it need not be
    numeric flags.
  - a Cerberus magic comment opener `/*@` or `/*$`: `"magic-comment"`;
  - the existing names `"comment"`, `"string"`, `"character"`, `"symbol"`.

  Plain `/* … */` and `// …` comments remain consumed trivia and are not
  refusals.
- **Parser refusals** (`kind = unsupportedConstruct`, produced by the parser):
  `construct` is the exact Lean constructor name of the outermost Cabs node of
  the refused grammar alternative, as spelled in `Sealean/C/Frontend/Cabs.lean`
  (`CabsSswitch`, `TSpec_enum`, `AbsDecl_direct`, `CabsEcompound`,
  `CabsFloating_const`, `attribute0`, …). A child constructor necessarily
  wrapped by a refused outer constructor is not reported separately. A refused
  keyword is refused at its first occurrence, before any partial node is built.
  `__volatile__` has no admitted Cabs node and is refused under the spelling
  `"__volatile__"`.

The string is exact: no prefix, no prose, no `"unsupported"` wrapper.

## Output and exit status

Every row is one line on stdout. Failures are `FAIL <row>: <detail>` on stderr
and a nonzero exit. The script exits `0` iff every selected row passed, `1` when
a row failed, and `2` on a usage or setup error (missing runtime, missing
fixture, unreadable manifest).

Every row name and field is fixed by the following forms:

```text
unit <name> decls=<n> constructs=<n> origin_unit=<n> origin_prelude=<n> status=pass
construct <tag> fixture=<n> parser=<n> status=pass
position <unit> <index> file=<f> line=<n> lexingLine=<n> status=pass
refuse <construct> file=<f> line=<n> status=pass
PASS negative-comparator
PASS fixtures-readonly
PASS admitted-set
```

- `unit` — one per fixture and one per focused snippet. `<name>` is the fixture
  stem, or `focused-<stem>` for a focused snippet. `decls = origin_unit +
  origin_prelude`. The row fails if either side's origin split differs.
- `constructs` is the total number of Cabs AST constructor nodes counted by the
  same non-location histogram that prints the `construct` rows (the sum of all
  per-tag counts, not the number of distinct tags); `decls` remains the top-level
  `external_declaration` count with `decls = origin_unit + origin_prelude`; for a
  differential row both sides' sums must agree; for a focused snippet `decls` is
  the parsed top-level count, `origin_unit = decls`, `origin_prelude = 0`, and
  `constructs` is the parsed histogram sum equal to the sum of the expected
  `fixture=` counts.
- `construct` — one per tag in the union of the row's fixture or expected
  histogram and its parsed histogram. For differential rows `fixture=` is the
  oracle count and `parser=` the parsed count, and they must be equal. For
  focused rows `fixture=` is the count in the expected term written in
  `tests/parser/CabsRun.lean` (`0` when the tag is not in the term) and
  `parser=` the observed count; they must be equal.
- `position` — one per unit-originated top-level declaration, comparing the
  fixture at `<index>` with the parser's declaration at the same index after
  stripping at most one leading `./` from `file` on each side. `col` and
  nested-node positions are not compared.
- `refuse` — one per manifest row (below), asserting the exact `kind` and
  `construct` and the position `file=refusal/<row>.c`, `line=1`; `col` is not
  asserted. The row's twin result is folded into the same row: a twin failure
  prints `FAIL refuse-<row>`.
- `PASS negative-comparator` — printed only under `--negative`. The comparator
  is given a perturbed parsed node and must report a mismatch. The
  perturbation is in a non-loc scalar field: an integer literal's text, an
  identifier name, or an operator enum; never a location.
- `PASS fixtures-readonly` — printed after every `--verify` run when the six
  fixture sha256 values before and after the run still match the fixture
  manifest `tests/oracle/cabs/manifest.tsv`.
- `PASS admitted-set` — printed after a run that selected differential or focused
  rows when the rule below held over the run's row tags and the same-run control
  reported all three violation classes on injected tags. A refusal-only run prints
  no such row.

## Admitted-set rule

- The tag universe is the **Cabs AST constructor vocabulary**, compared by Lean
  constructor name, not by JSON tag spelling. Excluded from the universe:
  `CerbLocation.Loc` (`Loc_region`, `Loc_point`), position and cursor values
  (`Pos`, `NoCursor`, `PointCursor`), and the location payload of
  `Symbol.identifier`. Nullary constructors are counted from the decoded Lean
  value; their JSON encoding as bare strings is irrelevant to the counter.
- Every tag observed in a fixture, or occurring in a focused row's expected or
  parsed term, must be in the admitted set. A tag outside it is a failed run, not a
  warning.
- Every tag in the focused set must occur in at least one focused row's expected or
  parsed term. The focused set is exactly `CabsScontinue`, `CabsEpredecr`,
  `AS_type`, `FC_decl`, `SC_auto`, `SC_register`, `SC_Thread_local`, `FS_inline`;
  a listed tag with no focused evidence is a failed run.
- Every admitted tag must be observed in a fixture, exercised by a focused row, or
  be a member of an exempt enum family. The exempt set is exactly the admitted
  constructors of the nine enum families `cabs_unary_operator`,
  `cabs_binary_operator`, `cabs_assignment_operator`, `cabs_integer_suffix`,
  `cabs_character_prefix`, `cabs_encoding_prefix`, `storage_class_specifier`,
  `cabs_type_qualifier` and `function_specifier`, as recorded in `enumFamilyTags`
  (58 names). `Q_Atomic` is refused and is not in the exempt set.
- `CabsEpostdecr` and `TSpec_float` are fixture-evidenced and are not focused-only.

## Origin split

For each side independently, classify each top-level `external_declaration` by
its declaration location's `begin.file`, stripping at most one leading `./`:
`origin_unit` iff the stripped file equals the stripped unit input path
(`repo/<unit>.c`), otherwise `origin_prelude`. The counts must agree between the
two sides; the `unit` row prints the shared counts and fails if either side's
split differs.

## Refusal rows

`tests/parser/refusal/manifest.tsv` is tab-separated, one header line, `#`
comment lines allowed, rows sorted by `row` under `LC_ALL=C`:

```text
row	snippet	kind	construct	twin	twin_tag
```

- `row`: stable `[a-z0-9-]+` id.
- `snippet`, `twin`: paths relative to `tests/parser/refusal/`
  (`<row>.c.i`, `twin/<row>.c.i`).
- `kind`: `lexer` or `parser`; it selects the expected `ParseErrorKind`
  (`lexical` or `unsupportedConstruct`).
- `construct`: the exact string above.
- `twin_tag`: one Cabs constructor name that must occur in the twin's parsed
  AST.

Snippets and twins are checked-in preprocessed text. Each begins with exactly
one marker line, `# 1 "refusal/<row>.c"` for the snippet and
`# 1 "refusal/<row>.twin.c"` for the twin, and the body is on the next physical
line. The expected error position is therefore `file=refusal/<row>.c`,
`line=1`. `--refusals` feeds the text to `parseUnit` directly and does not
invoke cpp.

A `refuse` row passes only when **both**:

1. the snippet returns `Except.error` with exactly the manifest's `kind` and
   `construct` at `refusal/<row>.c:1`; and
2. the twin parses without error and its AST contains `twin_tag`.

A blanket "refuse everything" parser fails (2); a blanket-accept parser fails
(1). When two manifest rows share a `construct`, the pass row text is identical;
the twin failure form `FAIL refuse-<row>` is row-scoped.

## Focused rows

Fixtures are `tests/parser/focused/<stem>.c.i`, preprocessed text with one
marker line `# 1 "focused/<stem>.c"` and the construct on the next line. No cpp
invocation and no `--runtime` are involved. Each row parses, compares against an
expected term in `tests/parser/CabsRun.lean` with the same structural-agreement
function the differential uses, and asserts non-loc fields exactly. Locations
are normalised (`Loc.point`) and only the first node's `file`/`line` are checked
separately. The row output uses `unit focused-<stem>` and
`construct <tag> fixture=<expected> parser=<observed>`.

## Flags

- `--vendor`: vendor rows only; no `--runtime`.
- `--verify`: differential and focused rows; requires `--runtime <DIR>`.
- `--refusals`: manifest rows and their twins; no `--runtime` (snippets are
  `.c.i`).
- `--negative`: a modifier; requires at least one of `--verify` or
  `--refusals`. With `--verify` it runs the perturbed-comparator control and
  prints `PASS negative-comparator`; with `--refusals` the affirmative twins are
  already the selective control.
- `--verify` and `--refusals` combine; the integrated gate uses
  `--verify --refusals --negative`. Exactly one of `--vendor` or a
  `--verify`/`--refusals` selection is allowed; `--vendor` combines with
  nothing.
- The script resolves the repository root from its own path; its only writes are
  its staging directory and the toolchain's build output under the repository's
  `.lake`; it writes no tracked file and never opens a fixture for writing.

## cpp and `#line` staging

`--verify` preprocesses each unit with the oracle's pinned vector and staging
layout, cwd the stage:

```sh
gcc -std=c11 -E -CC -Wno-builtin-macro-redefined -nostdinc -undef -D__cerb__ \
    '-D__attribute__(x)=' -DCERB_WITH_LIB \
    -I prefix/lib/cerberus-lib/runtime/libc/include \
    -I prefix/lib/cerberus-lib/runtime/libc/include/posix \
    -I . \
    -include prefix/lib/cerberus-lib/runtime/libc/include/builtins.h \
    repo/<unit source>
```

with the unit's extra macro for `btree_native_probe`
(`-D 'BTREE_PIN_C="repo/c/sqlite-btree/btree_pin.c"'`). The staging layout is
the oracle's (`prefix/lib/cerberus-lib/runtime -> <runtime>`, `repo -> <repo>`),
so no absolute path reaches a fixture or a comparison. `-undef` removes the
compiler's predefined macros, so the preprocessed text does not depend on the
caller's gcc defaults beyond the pinned vector; the same `gcc` the fixtures were
produced with is a prerequisite. The runtime tree comes from the recorded C2
recipe; the script fails closed with a setup error when `gcc` or the runtime is
missing, and never silently skips.

Lexer position convention for the compared declarations: `file`/`line` from the
last marker (a marker's number applies to the next line), `col` 1-based in the
preprocessed line, `lexingFile` the constant input path, `lexingLine` the
1-based physical line of the preprocessed stream.

## Fixture read-only rule

The harness opens `tests/oracle/cabs/*.cabs.json` only for reading. The script
resolves the repository root from its own path; its only writes are its staging
directory and the toolchain's build output under the repository's `.lake`; it
writes no tracked file and never opens a fixture for writing; the
`PASS fixtures-readonly` row compares the six fixture sha256 values before and
after a `--verify` run with `tests/oracle/cabs/manifest.tsv`.

## Pre-change state and non-vacuity

At base revision `d7c0b6e9c97dc0773117253f00bd9acf8f724b3c`, none of
`Sealean/C/Frontend/Parser.lean`, `tests/parser/CabsDiff.lean`,
`tests/parser/CabsRun.lean`, `tests/parser/parser.contract.md`,
`tests/parser/refusal/`, `tests/parser/focused/` exists, and the script has no
`--verify`/`--refusals` implementation. A run there fails at build/import or at
usage, before any row's own assertion; that is a prerequisite gap, not a row
failure. At the lexer commit `fc09ca8`, the `#pragma`, `#ident`, `#line` and
bare-`#` rows already refuse (regression rows), while the two magic-comment rows
fail because the lexer consumes `/*@` and `/*$` as ordinary block comments; that
is the assertion-level pre-change failure the magic-comment detection turns
green.

The checks are not vacuous:

- each refusal row has an affirmative twin, which a blanket-refusing parser
  fails;
- `PASS negative-comparator` under `--negative` fails for a comparator that
  ignores the perturbed field;
- the differential's per-tag `fixture`/`parser` equality, the origin split, the
  position rows and `PASS fixtures-readonly` fail for a parser that emits a
  parallel or partial AST, or that writes the fixtures;
- `PASS admitted-set`: the control is the same-run affirmative evidence that each
  of the three checks can fail; without it a `PASS admitted-set` row would be
  vacuous.
- the focused expected-term comparisons fail for a parser that does not build
  those eight constructs.

## Scope

This contract states only what the rows above exercise. It makes no claim about
any construct outside the admitted set, about end-position or cursor fidelity
(locations are normalised), about column values, about the preprocessor's
implementation, or about compiler or ABI behaviour.
