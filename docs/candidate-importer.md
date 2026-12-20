# The named candidate program importer

`Sealean/C/Source/Candidate.lean` provides a general importer for a single
admitted C translation unit: a caller supplies preprocessed admitted C source,
an entry function name, its expected `(paramTypes, returnType)` signature, and
a `LayoutRegistry`. The importer parses, translates and type-checks the unit
through the existing admitted-C front end, requires the named entry to exist
with the expected signature, and offers both a Lean API (`importCandidate`) and
an elaborator command (`candidateProgram`) that emits a named `Program`
definition with kernel-checked verdict and typing theorems. An additive
registry-aware form (`importCandidateWithExtern`,
`candidateProgramWithExtern`) also accepts an explicit `ExternRegistry`,
translates calls to declared opaque names to `.externCall`, and emits
registry-aware verdict and typing theorems.

The importer is not the shipped `sourceProgram` reader and shares none of that
reader's pinned inputs: it has no `json_parse` prototype or header requirement,
no comment-only control, and no one-line mutation control. It also adds no
compiler, lowering, or C-source correspondence claim; the trust boundary and
non-claims are stated in sections 5 and 6.

All public declarations are in namespace `Sealean.C.Source`, in module
`Sealean/C/Source/Candidate.lean`. A consumer imports
`Sealean.C.Source.Candidate` and opens `Sealean.C.Source`.

## 1. The `candidateProgram` command

Two command forms are accepted:

```lean
candidateProgram <Name> (entry := <entry>) (sig := <sig>) (src := <src>)
candidateProgram <Name> (entry := <entry>) (sig := <sig>)
    (layout := <layout>) (src := <src>)
```

- `<Name>` is an identifier. `<entry>` and `<src>` are string terms (a string
  literal, an `include_str` expression, or any term reducing to a string
  literal). `<sig>` is a term of type `List STy × STy`, whose meaning is
  `(paramTypes, returnType)`. `<layout>` is a term of type `LayoutRegistry`.
- The first form uses `shippedRegistry` as the layout registry. The second
  form elaborates and evaluates the supplied `layout` term with
  `Lean.Meta.evalExpr` and checks the unit under that registry.
- `<src>` is expected to be preprocessed admitted C, as accepted by the
  existing front end (`Sealean/C/Frontend/Parser.lean`); preprocessing and
  line markers are the caller's responsibility.
- The argument keys `entry`, `sig`, `layout` and `src` are identifier positions
  checked against the expected names by an internal key-check helper
  (`checkCandidateKeys`), not literal keyword atoms; a wrong key or ordering is
  reported as `candidateProgram <Name>: expected input '<want>', got '<k>'`.
  The canonical accepted forms above, the emitted declarations and the success
  behavior are unchanged, and importing `Sealean.C.Source.Candidate` therefore
  does not reserve those words as identifiers.

The command evaluates the terms at elaboration time and calls the same importer
as `importCandidate` (section 2). On success it emits three declarations in the
**current namespace**:

| declaration | kind | meaning |
| --- | --- | --- |
| `<Name>` | reducible `Program` definition (`hints := .abbrev`, `safety := .safe`) | the program term `emitProgramExpr p`, where `p` is the imported `Program` |
| `<Name>_check` | kernel-checked theorem | `checkProgram <Name> = true` in the default form, or `checkProgramWith <layout> <Name> = true` in the explicit-layout form |
| `<Name>_typed` | kernel-checked theorem | `ProgramTyping <Name>` in the default form, or `ProgramTypingWith <layout> <Name>` in the explicit-layout form |

The verdict theorem is checked by the kernel by reducing the closed verdict to
`true` (no `native_decide`). The typing theorem is derived by applying
`checkProgram_sound` (default form) or `checkProgramWith_sound` (explicit layout
form) to the verdict theorem. Each emitted theorem is in the allowed axiom set
`{propext, Classical.choice, Quot.sound}` with no `sorryAx`.

Because `<Name>` is a caller-chosen identifier and every emitted declaration is
placed in the current namespace, two named candidates coexist in one Lean
environment without collision even when both translation units define a function
with the same name, such as `entry`. No other declarations, macro sets, or
controls are emitted.

### The `candidateProgramWithExtern` command

The registry-aware command form is:

```lean
candidateProgramWithExtern <Name> (entry := <entry>) (sig := <sig>)
    (layout := <layout>) (extern := <extern>) (src := <src>)
```

All five inputs are required and explicit, in that canonical order; there is no
default layout form, so a caller writes `layout := shippedRegistry` when the
shipped registry is wanted. The argument keys are identifier positions checked
by the same key check (`candidateProgramWithExtern <Name>: expected input
'<want>', got '<k>'` on a wrong key). The command evaluates the terms and calls
`importCandidateWithExtern`. On success it emits three declarations in the
**current namespace**:

| declaration | kind | meaning |
| --- | --- | --- |
| `<Name>` | reducible `Program` definition (`hints := .abbrev`, `safety := .safe`) | the program term `emitProgramExpr p` for the imported `Program` |
| `<Name>_check` | kernel-checked theorem | `checkProgramWithExtern <layout> <extern> <Name> = .ok ()` |
| `<Name>_typed` | kernel-checked theorem | `ProgramTypingWithExtern <layout> <extern> <Name>` |

The verdict theorem is checked by the kernel by reducing to `.ok ()` with
equality reflexivity (no `native_decide`), and the typing theorem applies
`checkProgramWithExtern_sound` to the verdict theorem. Each emitted theorem is
in the allowed axiom set `{propext, Classical.choice, Quot.sound}` with no
`sorryAx`. Refusals use the prefix `candidateProgramWithExtern <Name>: ` and the
same refusal kinds and texts as `candidateProgram`.

## 2. The `importCandidate` API

The module exposes the importer and its diagnostic types:

```lean
inductive CandidateErrorKind where
  | parseError
  | translateError
  | missingEntry
  | wrongSignature
deriving Repr, BEq

structure CandidateError where
  kind : CandidateErrorKind
  entry : String
  construct : String := ""
  file : String := ""
  line : Nat := 0
  col : Nat := 0
  detail : String
deriving Repr, BEq

def STy.render : STy → String

def candidateSigText (sig : List STy × STy) : String

def candidateEntrySig (p : Program) (entry : String) :
    Option (List STy × STy)

def importCandidate (L : LayoutRegistry) (entry : String)
    (sig : List STy × STy) (src : String) :
    Except CandidateError Program

def importCandidateWithExtern (L : LayoutRegistry) (R : ExternRegistry)
    (entry : String) (sig : List STy × STy) (src : String) :
    Except CandidateError Program
```

- `STy.render` is the deterministic type spelling used in diagnostics:
  `void`, `u8`, `u32`, `u64`, `int`, `long`, `ptr(t)`, `array(t,n)`, and
  `struct(name,size,align)`.
- `candidateSigText` renders a `(paramTypes, returnType)` pair as
  `([params], ret)` with `, ` separating parameter types, for example
  `([u64, u64], u64)`.
- `candidateEntrySig p entry` returns the parameter types and return type of the
  named function in `p` (`p.lookup entry`), or `none` when the function is not
  defined.
- `importCandidate L entry sig src` runs the importer in this order:
  1. `Sealean.C.Frontend.Parser.parseUnit "<candidate>" src` parses the source
     with the existing front end; a parse failure becomes `.parseError`.
  2. `Sealean.C.Frontend.Translate.translateUnitWith L tu` translates,
     type-checks and checks the unit under `L`; a failure becomes
     `.translateError`. The returned `Program` has already passed
     `checkProgramWith L` inside `translateUnitWith`.
  3. The returned program is searched for `entry`: an absent function becomes
     `.missingEntry`; a present function whose
     `(params.map (·.2), ret)` differs from `sig` becomes `.wrongSignature`;
     otherwise the program is returned as `.ok p`.

`importCandidateWithExtern L R entry sig src` performs the same parse, entry
and signature checks in the same order, but translates the unit with
`Sealean.C.Frontend.Translate.translateUnitWithExtern L R tu`. Calls to names
declared by `R` lower to `.externCall`, defined-function calls remain `.call`,
and the translated program is checked by `checkProgramWithExtern`. Its refusals
keep the same `CandidateErrorKind` values (`parseError`, `translateError`,
`missingEntry`, `wrongSignature`) and deterministic detail texts.
`importCandidate` remains the legacy `translateUnitWith`/`checkProgramWith`
route and is behaviorally unchanged. `Sealean.External` exposes
`importCandidateWithExtern` downstream as `importExternalCandidate`.

`LayoutRegistry` is the plain value type from `Sealean/C/Source/Typing.lean`:
`String → Option (Nat × Nat × List (String × Nat × STy))`, mapping struct names
to `(size, align, fields)`. `shippedRegistry` is the shipped table; a caller may
pass `shippedRegistry` directly or `LayoutRegistry.extend shippedRegistry extra`
to layer additional struct layouts over it without editing the shipped table.
The explicit-layout command form and `importCandidate` both pass the supplied
registry through `translateUnitWith`; under the shipped registry alone, a unit
that reads a struct absent from the table (for example `sync_sem_t`) is refused
by the checker, while the same unit under a registry that supplies that layout
is checked and accepted.

## 3. Refusals and exact diagnostic text

`CandidateError` carries the refusal `kind`, the requested `entry`, the
front-end `construct` (when one exists), `file`, `line`, `col`, and a `detail`
string. The exact details are:

- `.missingEntry`: `detail` is exactly
  `missing entry '<entry>'`, with `entry` set to the requested name.
- `.wrongSignature`: `detail` is exactly
  `wrong signature for entry '<entry>': got <got>, expected <expected>`,
  where `<got>` and `<expected>` are `candidateSigText` spellings of the actual
  and expected `(paramTypes, returnType)` pairs. For example, a two-parameter
  `entry` refused against a one-parameter expectation yields
  `wrong signature for entry 'entry': got ([u64, u64], u64), expected ([u64], u64)`.
- `.parseError`: `construct`, `file`, `line` and `col` are copied from the
  parser's `ParseError`, and `detail` is
  `<construct> at <file>:<line>:<col>`.
- `.translateError`: `construct`, `file`, `line`, `col` and `detail` are copied
  from the front end's structured `TranslateError` (including its named
  refusals and malformed-unit errors). The translation error kind is not
  retained as a separate field.

The `candidateProgram` command reports a refusal as an elaboration error with
the prefix `candidateProgram <Name>: `. Thus a missing entry reports
`candidateProgram <Name>: missing entry '<entry>'`, a wrong signature reports
`candidateProgram <Name>: wrong signature for entry '<entry>': got <got>, expected <expected>`,
a parse failure reports `candidateProgram <Name>: parse error: <detail>`, and a
translation failure reports `candidateProgram <Name>: translate error: <detail>`.
Failure to elaborate or evaluate the supplied `sig`, `layout`, or string terms
is reported with the same `candidateProgram <Name>: ` prefix as a setup error,
not as a candidate refusal. The registry-aware `candidateProgramWithExtern`
command reports the same refusal texts with the prefix
`candidateProgramWithExtern <Name>: `; a wrong argument key is reported as
`expected input '<want>', got '<k>'` under either command prefix.

A successful import is the positive control: when the named entry exists with
the expected signature and the unit checks under the supplied layout, the API
returns `.ok p` and the command elaborates its three declarations. A candidate
whose source differs at a previously pinned store line imports without any
comment-only or mutation control refusing or rewriting the edit.

## 4. Importer scope and controls

The importer accepts preprocessed admitted C through the existing Cabs front
end (`Sealean/C/Frontend/Parser.lean` and `Sealean/C/Frontend/Translate.lean`),
the admitted subset `docs/planning/c-frontend.md` records and
`docs/c-semantics.md` describes. It does not add a header model, does not
require a `json_parse` prototype in the source, does not preprocess, does not
expand macros or directives beyond what the existing front end already
accepts, and does not run the shipped reader's comment-only control, one-line
mutation control, or pinned source/header checks. The input string is handed
to `Parser.parseUnit` as supplied; any front-end refusal is preserved with its
construct and position.

## 5. Trust boundary

The importer's reader and emitter are trusted components:

- `Sealean.C.Frontend.Parser.parseUnit` parses the source string;
- `Sealean.C.Frontend.Translate.translateUnitWith` translates, type-checks and
  checks the unit under the supplied registry;
- `Sealean.C.Frontend.Translate.translateUnitWithExtern` translates,
  type-checks and checks the unit under the supplied layout and extern
  registries for the registry-aware route;
- `emitProgramExpr` (`Sealean/C/Source/Program.lean`) builds the `Program` term
  from the translated unit;
- `checkProgramWith` / `checkProgram` (and `checkProgramWith_sound` /
  `checkProgram_sound`) from `Sealean/C/Source/Typing.lean` supply the checker
  and its soundness theorem;
- `checkProgramWithExtern` / `checkProgramWithExtern_sound`
  (`Sealean/C/Source/Typing.lean`) supply the registry-aware checker and its
  soundness theorem.

The kernel checks the emitted term's verdict `checkProgramWith L <Name> = true`
(or `checkProgram <Name> = true` under `shippedRegistry`, or
`checkProgramWithExtern L R <Name> = .ok ()` for the registry-aware route) and
its typing theorem `ProgramTypingWith L <Name>` (or `ProgramTyping <Name>`, or
`ProgramTypingWithExtern L R <Name>`). It does not check any correspondence
between the emitted term and the C source text, a C compiler, or a machine, and
does not attach source spans or adjacent Lean contracts to the emitted
definitions. The type spelling in a refusal is a deterministic function of the
recorded `STy` values, not a re-parse of the C source.

## 6. Non-claims

- No compiler, code generation, LLVM, or lowering claim is made; the importer
  emits a Lean `Program` term, and the kernel checks only its verdict and typing
  theorem.
- No correspondence to a C compiler, ISO C, or machine instructions is claimed;
  the model and its front-end subset remain those of `docs/c-semantics.md`.
- No arbitrary struct layout is derived from C declarations; a caller supplies
  the complete `LayoutRegistry` it wants used (or extends `shippedRegistry`).
  A struct absent from the supplied registry is refused by the checker.
- No source-span-carrying elaboration or adjacent Lean contract attachment is
  provided.
- No macro expansion, preprocessing, or directive handling beyond the existing
  front end is provided.

## 7. Preservation of the shipped reader and checks

The candidate importer is additive and leaves the shipped reader and its
evidence unchanged:

- `Sealean/C/Source/Program.lean` still defines the shipped `sourceProgram`
  command, `shippedProgram` and `shippedMacros`, the comment-only and mutation
  controls, `emitProgramExpr`, and the shipped typing theorems including
  `checkProgram shippedProgram = true`.
- `tools/check_parser_source.sh` remains unchanged; its `--gate` and
  `--negative` modes stay green, and they are invoked unchanged by the candidate
  check script.
- `tests/checks/axioms.sh` remains the shipped axiom gate; every theorem may
  depend only on `{propext, Classical.choice, Quot.sound}`, and `sorryAx` is not
  allowed.
- The candidate importer does not call `wellFormed` or `entrySymbol` and
  imposes no `json_parse` entry requirement; its entry and signature are
  parameters of the command or API call.
- The legacy `candidateProgram` command keeps its canonical accepted forms and
  emitted declarations; its argument keys are parsed as checked identifier
  positions and wrong-key diagnostics name the expected input, without
  reserving `entry`, `sig`, `layout` or `src` as identifiers for importing
  modules.

## 8. Verification

The candidate importer check is run from the repository root through the
flake:

```sh
nix develop "path:$PWD" -c bash tests/candidate/check.sh
```

It builds the importer and front-end modules, elaborates candidate fixtures
with two named candidates in one environment, an edited formerly pinned line
and a supplied-layout candidate, checks the generated definitions and
verdict/typing theorem types in the environment, runs the behavior rows and the
missing-entry, wrong-signature, parse-refusal and translation-refusal command
fixtures, scans the candidate Lean files for `sorry`, requires one axiom report
per generated verdict and typing theorem within
`{propext, Classical.choice, Quot.sound}` with no `sorryAx`, and runs
`tools/check_parser_source.sh --gate` and `--negative`. The separate
documentation check requires the recorded documentation tokens and includes a
token-deletion control:

```sh
nix develop "path:$PWD" -c bash tests/candidate/check.sh --docs
```
