# Candidate-importer behavior contract

Normative description of the rows `tests/candidate/check.sh` prints for the
named candidate program importer: what each row asserts and how it is named. It
describes the importer's observable outcomes, not how the importer is built.
The file is test-only and is not part of `lake build`.

`tests/candidate/CandidateRun.lean` prints `PASS <row>` on stdout or `FAIL
<row>: <detail>` on stderr for each of its seven behavior rows
(`s1-two-named-candidates`, `s2-pinned-line-edit`, `s3-missing-entry`,
`s4-wrong-signature`, `s6-supplied-layout`, `s7-parse-refusal`,
`s8-translate-refusal`), and ends with `N passed, M failed`.
`tests/candidate/DeclarationCheck.lean` inspects the generated declarations in
the Lean environment and prints `PASS declaration-contract`, or fails
elaboration with `FAIL declaration-contract: <detail>`. `check.sh` also prints
`PASS` or `FAIL` lines for the candidate fixture elaboration, the four command
refusal fixtures, the sorry scan, the axiom census, and the shipped source gate
and negative checks. The script exits `0` when every check passed, `1` on a row
or check failure, and `2` on a usage or setup error.

The no-argument mode does not read `docs/candidate-importer.md`. Documentation
is checked only by the separate `--docs` mode.

## Shared base observation

All behavior rows are new at base revision
`7b1906b3b8482efa55dded78bbe978c524012fa7`: the candidate importer's intended
boundary is absent under any name at that revision.

- Absence evidence: `git grep -n 'candidateProgram'
  7b1906b3b8482efa55dded78bbe978c524012fa7 -- Sealean tests docs` and the
  same search for `importCandidate` have no matches; in an isolated `git
  archive` copy of the revision, `Sealean/C/Source/Candidate.lean`,
  `tests/candidate/`, and `docs/candidate-importer.md` do not exist.
- Detector-validity control on the same search: `git grep -n 'sourceProgram'
  7b1906b3b8482efa55dded78bbe978c524012fa7 -- Sealean tests docs` finds
  `Sealean/C/Source/Program.lean:1008`, and that file exists in the archive.
- Equivalent exposure: the base reader commands `sourceProgram`
  (`Sealean/C/Source/Program.lean:1008`), `c_source_gate`
  (`Sealean/C/Frontend.lean:1142`), `c_source_func`
  (`Sealean/C/String.lean:43`), `pinnedProgram`
  (`Sealean/C/Source/Admission/Pinned.lean:989`), `walChecksumProgram`
  (`Sealean/Sqlite/Wal/Program.lean:659`), `walDecoderProgram`
  (`Sealean/Sqlite/Wal/Decoder.lean:797`), and `jpegGuardProgram`
  (`Sealean/Pillow/Jpeg/GuardProof.lean:574`) each emit one fixed unit and do
  not accept a caller entry and signature. `emitProgram`
  (`Sealean/C/Source/Program.lean:748`) calls the private reader that pins
  `entrySymbol := "json_parse"` (`Sealean/C/Source/Syntax.lean:531`), and the
  `sourceProgram` command (`Sealean/C/Source/Program.lean:1008-1051`) reads
  pinned source bytes and runs comment-only and mutation controls.
  `translateUnitWith` (`Sealean/C/Frontend/Translate.lean:1364`) translates and
  checks a unit but emits no named `Program` definition or verdict theorem.

None of the scenarios is red against `sourceProgram`; the candidate surface is
absent rather than a changed behavior of the shipped command.

### S1 — Two named candidates import in one environment without name collision

**Actor.** A Lean module author elaborating `tests/candidate/CandidateFixtures.lean`,
invoking `candidateProgram` twice with distinct names (`CandidateA`,
`CandidateB`) for two admitted translation units that both define a function
named `entry`.

**External boundary.** Lean module elaboration of the `candidateProgram`
command in one environment; the observable result is the module elaborating
with both named `Program` definitions and their kernel-checked verdict and
typing theorems present and distinct.

**Inputs.**

| path | role |
| --- | --- |
| `tests/candidate/fixtures/candidate_a.c.i` | admitted unit defining `uint64_t entry(uint64_t n) { return n + 1; }` |
| `tests/candidate/fixtures/candidate_b.c.i` | admitted unit defining `uint64_t entry(uint64_t n) { return n + 2; }` |
| `tests/candidate/CandidateFixtures.lean` | the two `candidateProgram` declarations `CandidateA` and `CandidateB` |
| `tests/candidate/DeclarationCheck.lean` | environment inspection of the generated `CandidateA`/`CandidateB`/`PinnedOriginal`/`PinnedEdited` definitions and verdict/typing theorems |
| `tests/candidate/CandidateRun.lean` | row `s1-two-named-candidates` and the compiled copies of the emitted definitions |
| `tests/candidate/AxiomCheck.lean` | axiom reports for `CandidateA_check`, `CandidateB_check`, `CandidateA_typed`, `CandidateB_typed` |
| `tests/candidate/check.sh` | builds the modules, stages `CandidateFixtures`, runs the row, refusal fixtures, sorry scan, axiom census, and shipped preservation checks |
| `Sealean/C/Source/Candidate.lean` | the subject under test |

**Observable outcome.** `CandidateFixtures.lean` elaborates, so `CandidateA`
and `CandidateB` coexist in one environment without name collision and carry
kernel-checked `CandidateA_check : checkProgram CandidateA = true`,
`CandidateB_check : checkProgram CandidateB = true`, and their `ProgramTyping`
theorems. Row `s1-two-named-candidates` passes only when both programs have
function name list `["entry"]`, both satisfy `checkProgram`, the programs are
not equal, `CandidateA`'s `entry` returns a literal addition of `1` and
`CandidateB`'s returns one of `2`. `AxiomCheck.lean` prints one axiom report for
each of the four theorems within `{propext, Classical.choice, Quot.sound}` with
no `sorryAx`.

`DeclarationCheck.lean` inspects the Lean environment for every generated
default-form name (`CandidateA`, `CandidateB`, `PinnedOriginal`,
`PinnedEdited`) and requires each `<Name>` to be a `.defnInfo` definition whose
type is definitionally equal to `Program` with `hints = .abbrev` and `safety =
.safe`; each `<Name>_check` to be a `.thmInfo` theorem with empty
`levelParams` whose type is definitionally equal to `@Eq Bool (checkProgram
<Name>) true`; and each `<Name>_typed` to be a `.thmInfo` theorem whose type is
definitionally equal to `ProgramTyping <Name>`. It prints `PASS
declaration-contract` on success or fails elaboration with `FAIL
declaration-contract: <detail>`.

**Focused command** (from the repository root):

```sh
nix develop "path:$PWD" -c bash tests/candidate/check.sh
```

**Mock shape.** None. The fixtures are local preprocessed C files read through
`include_str`; no header, `json_parse` prototype, network, clock, model, or
service is involved.

### S2 — Candidate editing the formerly pinned line imports and passes checkProgram

**Actor.** A Lean module author elaborating `candidateProgram` on
`pinned_line_original.c.i` and `pinned_line_edited.c.i`, identical admitted
functions except for the formerly pinned store line
(`tape[1] = s == 0 ? r / 16 : 0;` versus `tape[1] = 0;`).

**External boundary.** Lean module elaboration of the `candidateProgram`
command; the observable result is both candidates elaborating with
kernel-checked `checkProgram` verdicts and distinct emitted programs.

**Inputs.**

| path | role |
| --- | --- |
| `tests/candidate/fixtures/pinned_line_original.c.i` | admitted `pinned` function with the conditional index store |
| `tests/candidate/fixtures/pinned_line_edited.c.i` | same function with the unconditional store |
| `tests/candidate/CandidateFixtures.lean` | `candidateProgram` declarations `PinnedOriginal` and `PinnedEdited` with entry `"pinned"` and signature `([.ptr .u64, .u64, .u64], .u64)` |
| `tests/candidate/CandidateRun.lean` | row `s2-pinned-line-edit` |
| `tests/candidate/AxiomCheck.lean` | axiom reports for `PinnedOriginal_check`, `PinnedEdited_check`, `PinnedOriginal_typed`, `PinnedEdited_typed` |
| `tests/candidate/check.sh` | harness |

**Observable outcome.** `PinnedOriginal` and `PinnedEdited` both import without
refusal and pass `checkProgram`; their generated `checkProgram` theorems
kernel-check; the programs are unequal; row `s2-pinned-line-edit` requires
`hasCondIndexStore "tape" 1 (bodyOf PinnedOriginal "pinned") = true` and the
same predicate on `PinnedEdited` to be `false`, and pins the entry signature.
No comment-only or mutation control runs or refuses the edit.

**Focused command:**

```sh
nix develop "path:$PWD" -c bash tests/candidate/check.sh
```

**Mock shape.** None; the two local fixtures differ only at the store line.

### S3 — Missing entry fixture is refused by name

**Actor.** A caller invoking `importCandidate` in `CandidateRun.lean`, and a
module author elaborating `candidateProgram RefuseMissing` on
`missing_entry.c.i`, which defines `other` rather than the requested entry
`entry`.

**External boundary.** The public `importCandidate` API return value and the
command elaboration outcome of `candidateProgram RefuseMissing ...`.

**Inputs.**

| path | role |
| --- | --- |
| `tests/candidate/fixtures/missing_entry.c.i` | admitted unit defining `uint64_t other(uint64_t n)` |
| `tests/candidate/RefusalMissingEntry.lean` | negative command fixture expecting elaboration failure |
| `tests/candidate/CandidateRun.lean` | row `s3-missing-entry` and the positive API control on `candidate_a.c.i` |
| `tests/candidate/CandidateFixtures.lean` | affirmative control: elaboration succeeds |
| `tests/candidate/check.sh` | harness |

**Observable outcome.** `importCandidate shippedRegistry "entry" ([.u64], .u64)`
on `missing_entry.c.i` returns `.error e` with `e.kind = .missingEntry`,
`e.entry = "entry"`, and `e.detail = "missing entry 'entry'"`.
`RefusalMissingEntry.lean` exits nonzero with output containing
`candidateProgram RefuseMissing: missing entry 'entry'`. The positive control
requires `candidate_a.c.i` with entry `"entry"` to elaborate in
`CandidateFixtures.lean` and to import through `importCandidate` to the same
program as `CandidateA`.

**Focused command:**

```sh
nix develop "path:$PWD" -c bash tests/candidate/check.sh
```

**Mock shape.** None; local admitted C fixture.

### S4 — Wrong-signature entry fixture is refused by name

**Actor.** A caller invoking `importCandidate` and a module author elaborating
`candidateProgram RefuseWrongSig` on `wrong_signature.c.i`, which defines
`uint64_t entry(uint64_t a, uint64_t b)` against expected signature
`([.u64], .u64)`.

**External boundary.** The public `importCandidate` API return value and the
command elaboration outcome of `candidateProgram RefuseWrongSig ...`.

**Inputs.**

| path | role |
| --- | --- |
| `tests/candidate/fixtures/wrong_signature.c.i` | admitted unit defining the two-parameter `entry` |
| `tests/candidate/RefusalWrongSignature.lean` | negative command fixture expecting elaboration failure |
| `tests/candidate/CandidateRun.lean` | row `s4-wrong-signature` |
| `tests/candidate/check.sh` | harness |

**Observable outcome.** `importCandidate shippedRegistry "entry" ([.u64], .u64)`
on `wrong_signature.c.i` returns `.error e` with `e.kind = .wrongSignature`,
`e.entry = "entry"`, and `e.detail = "wrong signature for entry 'entry': got
([u64, u64], u64), expected ([u64], u64)"`; the detail binds the entry name and
both the actual and expected parameter/return spellings.
`RefusalWrongSignature.lean` exits nonzero with output containing
`candidateProgram RefuseWrongSig: wrong signature for entry 'entry': got ([u64,
u64], u64), expected ([u64], u64)`.

**Focused command:**

```sh
nix develop "path:$PWD" -c bash tests/candidate/check.sh
```

**Mock shape.** None; local admitted C fixture.

### S6 — Supplied layout registry candidate imports and checks under it

**Actor.** A Lean module author elaborating `candidateProgram SyncRead` with
`layout := syncSemRegistry`, a fixture-defined `LayoutRegistry` extending
`shippedRegistry` with `sync_sem_t` of size 40 and alignment 8, `limbs` at
offset 0 and `len` at offset 32, on `layout_candidate.c.i` reading `sem->len`.

**External boundary.** Lean module elaboration of the explicit-layout
`candidateProgram` command and the `importCandidate` API under the supplied
registry; the observable result is the named `SyncRead` definition, its
`checkProgramWith syncSemRegistry` verdict theorem, and the shipped registry's
rejection of the same program.

**Inputs.**

| path | role |
| --- | --- |
| `tests/candidate/fixtures/layout_candidate.c.i` | admitted unit defining `uint64_t readLen(struct sync_sem_t *sem, uint64_t k) { return sem->len + k; }` |
| `tests/candidate/CandidateFixtures.lean` | `syncSemRegistry` and the `candidateProgram SyncRead` declaration with `layout := syncSemRegistry` |
| `tests/candidate/DeclarationCheck.lean` | environment inspection of the generated `SyncRead` definition and verdict/typing theorems under `syncSemRegistry` |
| `tests/candidate/CandidateRun.lean` | row `s6-supplied-layout` |
| `tests/candidate/AxiomCheck.lean` | axiom reports for `SyncRead_check` and `SyncRead_typed` |
| `tests/candidate/check.sh` | harness |

**Observable outcome.** `SyncRead` is emitted with signature
`([.ptr (.struct "sync_sem_t" 40 8), .u64], .u64)`;
`SyncRead_check : checkProgramWith syncSemRegistry SyncRead = true`
kernel-checks; `checkProgram SyncRead = false` under the shipped registry; row
`s6-supplied-layout` requires `importCandidate syncSemRegistry "readLen"
([.ptr (.struct "sync_sem_t" 40 8), .u64], .u64)` on the fixture to return the
same program as `SyncRead`, requires `checkProgramWith syncSemRegistry SyncRead
= true`, `checkProgram SyncRead = false`, the entry signature above, the single
function name `readLen`, the exact `readLen` parameter list
`[("sem", .ptr (.struct "sync_sem_t" 40 8)), ("k", .u64)]`, and a `fieldLoad`
of `len` at offset 32 with type `.u32` in `readLen`'s body whose base is
exactly `.var "sem" (.ptr (.struct "sync_sem_t" 40 8))`. The explicit-layout
command and API exercise the supplied `LAYOUT` through `translateUnitWith`.

`DeclarationCheck.lean` also inspects the explicit-layout form: `SyncRead` is a
`.defnInfo` definition with type definitionally equal to `Program`, `hints =
.abbrev` and `safety = .safe`; `SyncRead_check` is a `.thmInfo` theorem with
empty `levelParams` and type definitionally equal to `@Eq Bool (checkProgramWith
syncSemRegistry SyncRead) true`; `SyncRead_typed` is a `.thmInfo` theorem whose
type is definitionally equal to `ProgramTypingWith syncSemRegistry SyncRead`.

**Focused command:**

```sh
nix develop "path:$PWD" -c bash tests/candidate/check.sh
```

**Mock shape.** None; a local admitted C fixture plus the fixture-defined
`LayoutRegistry` value in `CandidateFixtures.lean`.

### S7 — Parse refusal exposes structured `.parseError` and named command failure

**Actor.** A caller invoking `importCandidate` in `CandidateRun.lean`, and a
module author elaborating `candidateProgram RefuseParse` on
`parse_refusal.c.i` (source `#pragma once` with no line marker, so the lexer's
directive refusal is at `<candidate>` line 1 column 1).

**External boundary.** The public `importCandidate` API return value
(`.parseError` fields) and the command elaboration failure of `candidateProgram
RefuseParse`.

**Inputs.**

| path | role |
| --- | --- |
| `tests/candidate/fixtures/parse_refusal.c.i` | preprocessed source containing only `#pragma once` and no line marker |
| `tests/candidate/RefusalParse.lean` | negative command fixture expecting elaboration failure |
| `tests/candidate/CandidateRun.lean` | row `s7-parse-refusal` |
| `tests/candidate/CandidateFixtures.lean` | positive control: elaboration succeeds in the same run |
| `tests/candidate/check.sh` | harness |

**Observable outcome.** `importCandidate shippedRegistry "entry" ([.u64],
.u64)` on `parse_refusal.c.i` returns `.error e` with `e.kind = .parseError`,
`e.entry = "entry"`, `e.construct = "#pragma"`, `e.file = "<candidate>"`,
`e.line = 1`, `e.col = 1`, and `e.detail = "#pragma at <candidate>:1:1"` (the
detail equals `<construct> at <file>:<line>:<col>`).
`RefusalParse.lean` exits nonzero with output containing `candidateProgram
RefuseParse: parse error: #pragma at <candidate>:1:1`. This row is `new
surface` under the shared base observation above; no cut is staged.

**Focused command:**

```sh
nix develop "path:$PWD" -c bash tests/candidate/check.sh
```

**Mock shape.** None; local admitted-source fixture (parse refusal input).

### S8 — Translation refusal exposes structured `.translateError` and named command failure

**Actor.** A caller invoking `importCandidate` in `CandidateRun.lean`, and a
module author elaborating `candidateProgram RefuseTranslate` on
`translate_refusal.c.i` (a unit with line marker `# 1
"candidate/translate_refusal.c"` and body
`__cerbty_uint64_t entry(__cerbty_uint64_t n) { return n; }`, where
`__cerbty_uint64_t` is a parser-known builtin typedef name that is not declared
in the translation unit, so parsing succeeds and translation refuses the
unknown typedef `__cerbty_uint64_t` at `TSpec_name`).

**External boundary.** The public `importCandidate` API return value
(`.translateError` fields) and the command elaboration failure of
`candidateProgram RefuseTranslate`.

**Inputs.**

| path | role |
| --- | --- |
| `tests/candidate/fixtures/translate_refusal.c.i` | line-marked unit whose entry declares the parser-known builtin typedef name `__cerbty_uint64_t` without a typedef declaration |
| `tests/candidate/RefusalTranslate.lean` | negative command fixture expecting elaboration failure |
| `tests/candidate/CandidateRun.lean` | row `s8-translate-refusal` |
| `tests/candidate/CandidateFixtures.lean` | positive control: elaboration succeeds in the same run |
| `tests/candidate/check.sh` | harness |

**Observable outcome.** The fixture content is `# 1 "candidate/translate_refusal.c"`
followed by `__cerbty_uint64_t entry(__cerbty_uint64_t n) { return n; }`.
`importCandidate shippedRegistry "entry" ([.u64], .u64)` on
`translate_refusal.c.i` returns `.error e` with `e.kind = .translateError`,
`e.entry = "entry"`, `e.construct = "TSpec_name"`, `e.file =
"candidate/translate_refusal.c"`, `e.line = 1`, `e.col = 1`, and `e.detail =
"unknown typedef __cerbty_uint64_t"` (the front-end detail preserved with
construct and position). `RefusalTranslate.lean` exits nonzero with output
containing
`candidateProgram RefuseTranslate: translate error: unknown typedef __cerbty_uint64_t`.
This row is `new surface` under the shared base observation above; no cut is
staged.

**Focused command:**

```sh
nix develop "path:$PWD" -c bash tests/candidate/check.sh
```

**Mock shape.** None; local admitted-source fixture (translation refusal
input).

## S5 — Shipped sourceProgram command, gate, and negative tests preserved (no scenario; focused alternative)

No scenario is selected for this preservation outcome: no new pre-fix behavior
exists for it, and a behavior scenario at base
`7b1906b3b8482efa55dded78bbe978c524012fa7` would pass vacuously without adding
discrimination. The focused checks at that revision are:

```sh
nix develop "path:$PWD" -c bash tools/check_parser_source.sh --gate
nix develop "path:$PWD" -c bash tools/check_parser_source.sh --negative
nix develop "path:$PWD" -c bash tests/checks/axioms.sh
```

The default no-argument mode of `tests/candidate/check.sh` invokes
`bash tools/check_parser_source.sh --gate` and `bash
tools/check_parser_source.sh --negative` with `LAKE` exported and requires both
to pass, pinning the shipped `sourceProgram` command, its controls, its gate,
and its negative fixtures on the final bytes. `tests/checks/axioms.sh` remains
the shipped axiom gate and may be run separately.

## Documentation row (`--docs`)

The separate `--docs` mode checks that `docs/candidate-importer.md` states the
recorded tokens:

`candidateProgram`, `importCandidate`, `candidateEntrySig`, `candidateSigText`,
`LayoutRegistry`, `shippedRegistry`, `parseError`, `translateError`,
`missingEntry`, `wrongSignature`, `checkProgramWith`, `emitProgramExpr`,
`json_parse`, `sourceProgram`, `tools/check_parser_source.sh`.

It also checks a token-deletion control: deleting all occurrences of the first
token (`candidateProgram`) from the same text makes the checker report exactly
that token missing. This mode is independent of the no-argument mode.
