# The source-pinned slice reader

`Sealean/C/Source/PinnedSlice.lean` provides a reusable reader for one pinned
C projection with explicit inputs and a mandatory one-line mutation control.
It offers a Lean API (`readPinnedSlice`), an elaborator command
(`pinnedSliceProgram`) that emits named original and mutant `Program`
definitions with kernel-checked verdicts and typing theorems, additive
registry-aware forms (`readPinnedSliceWithExtern`,
`pinnedSliceProgramWithExtern`) that accept an explicit `ExternRegistry`, and
the shared shell helpers in `tools/source_pin_common.sh`. It reuses the
existing C frontend, checking, and emission surfaces and adds the
registry-aware translation and checking entry points
(`translateUnitWithExtern`, `checkProgramWithExtern`) while legacy behavior is
unchanged. It makes no compiler or source-correspondence claim; the trust
boundary and non-claims are stated below.

All public Lean declarations are in module
`Sealean/C/Source/PinnedSlice.lean` and namespace `Sealean.C.Source`. A
consumer imports `Sealean.C.Source.PinnedSlice`.

The module does not import `Sealean.C.Source.Candidate`; its signature
diagnostics reproduce the candidate spelling locally. Candidate's command
arguments are identifier positions checked against the expected key names
rather than literal keyword atoms, so importing `Sealean.C.Source.Candidate`
alongside this module does not reserve `entry`, `sig`, `src`, `layout` or
`extern` as identifiers; `Sealean.External.Inputs` imports both modules
together.

## 1. Public Lean surface

```lean
structure SliceType where
  name : String
  underlying : String
deriving Repr, BEq

structure SliceMacro where
  name : String
  params : List String := []
  body : String
deriving Repr, BEq

structure SliceMutation where
  original : String
  replacement : String
deriving Repr, BEq

structure SliceInputs where
  prelude : String := ""
  types : List SliceType := []
  macros : List SliceMacro := []
  layout : LayoutRegistry

structure PinnedSliceRequest where
  entry : String
  sig : List STy × STy
  inputs : SliceInputs
  mutation : SliceMutation
  file : String := "<slice>"
  src : String

structure PinnedSliceResult where
  program : Program
  mutant : Program
deriving Repr, DecidableEq

inductive SliceErrorKind where
  | missingFunction
  | missingType
  | missingMacro
  | missingLayout
  | wrongSignature
  | macroArity
  | macroRecursive
  | malformedInput
  | mutationNotApplied
  | mutationAmbiguous
  | mutationNoChange
  | parseError
  | translateError
deriving Repr, BEq

structure SliceError where
  kind : SliceErrorKind
  name : String := ""
  construct : String := ""
  file : String := ""
  line : Nat := 0
  col : Nat := 0
  detail : String
deriving Repr, BEq

def readPinnedSlice (req : PinnedSliceRequest) :
    Except SliceError PinnedSliceResult

def readPinnedSliceWithExtern (R : ExternRegistry) (req : PinnedSliceRequest) :
    Except SliceError PinnedSliceResult
```

`readPinnedSlice` uses the existing `Sealean.C.Frontend.Parser.parseUnit` and
`Sealean.C.Frontend.Translate.translateUnitWith` under the request's supplied
`LayoutRegistry`. It returns a `PinnedSliceResult` only after both the original
and mutated programs pass the frontend's checker under that registry and differ
from each other.

`readPinnedSliceWithExtern` takes an explicit `ExternRegistry` and reads the
same request through `Sealean.C.Frontend.Translate.translateUnitWithExtern`.
With a supplied registry, a call to a name declared by `libSig` or the registry
lowers to `.externCall` (defined-function calls remain `.call`), and the
translated unit is checked by `checkProgramWithExtern`; callers write no manual
`.externCall` AST. Both original and mutant share the same assembly, macro
expansion, mutation, signature and refusal pipeline as `readPinnedSlice`.
`readPinnedSlice` and `pinnedSliceProgram` remain unchanged and use
`translateUnitWith`.

### The `pinnedSliceProgram` command

All eight inputs are required and explicit, in this canonical order:

```lean
pinnedSliceProgram <Name>
  (entry := <String>)
  (sig := <List STy × STy>)
  (prelude := <String>)
  (types := <List SliceType>)
  (macros := <List SliceMacro>)
  (layout := <LayoutRegistry>)
  (mutation := <SliceMutation>)
  (src := <String>)
```

There is no optional default layout form at the command boundary: the caller
writes `prelude := ""`, `types := []`, `macros := []`, or `layout :=
shippedRegistry` when those inputs are empty or shipped. The terms are
elaborated and evaluated at elaboration time and passed to `readPinnedSlice`
with the default file name `"<slice>"`.

On success the command adds, in the current namespace:

| declaration | kind | meaning |
| --- | --- | --- |
| `<Name>` | reducible safe `.abbrev` definition of type `Program` | `emitProgramExpr result.program` |
| `<Name>_check` | kernel theorem | `checkProgramWith <layout> <Name> = true` |
| `<Name>_typed` | kernel theorem | `ProgramTypingWith <layout> <Name>` |
| `<Name>_mutant` | reducible safe `.abbrev` definition of type `Program` | `emitProgramExpr result.mutant` |
| `<Name>_mutant_check` | kernel theorem | `checkProgramWith <layout> <Name>_mutant = true` |
| `<Name>_mutant_typed` | kernel theorem | `ProgramTypingWith <layout> <Name>_mutant` |
| `<Name>_mutation` | kernel theorem | `<Name> ≠ <Name>_mutant` |

The verdict theorems are kernel-checked by reducing `checkProgramWith` to
`true` (no `native_decide`). Each typing theorem applies
`checkProgramWith_sound` to the corresponding verdict theorem, and the
mutation theorem is the kernel-checked inequality of the two emitted terms.
Because every declaration is placed in the current namespace under the
caller-chosen `<Name>`, two slices defining the same C function name such as
`entry` coexist under distinct `<Name>`s without collision.

A refusal is reported as an elaboration error prefixed
`pinnedSliceProgram <Name>: `, with the exact text in `SliceError.detail`
described in section 3. An input term that fails elaboration, or an input slot
outside the canonical names and order above, is reported with the same prefix as
a setup error.

### The `pinnedSliceProgramWithExtern` command

The registry-aware command has all nine inputs required and explicit, in this
canonical order:

```lean
pinnedSliceProgramWithExtern <Name>
  (entry := <String>)
  (sig := <List STy × STy>)
  (prelude := <String>)
  (types := <List SliceType>)
  (macros := <List SliceMacro>)
  (layout := <LayoutRegistry>)
  (extern := <ExternRegistry>)
  (mutation := <SliceMutation>)
  (src := <String>)
```

Each argument key is an identifier position whose name is checked against the
canonical key; a wrong key or ordering is reported as
`pinnedSliceProgramWithExtern <Name>: expected input '<want>', got '<k>'`. The
terms are evaluated at elaboration time and passed to
`readPinnedSliceWithExtern` with the default file name `"<slice>"`.

On success the command adds, in the current namespace:

| declaration | kind | meaning |
| --- | --- | --- |
| `<Name>` | reducible safe `.abbrev` definition of type `Program` | `emitProgramExpr result.program` |
| `<Name>_check` | kernel theorem | `checkProgramWithExtern <layout> <extern> <Name> = .ok ()` |
| `<Name>_typed` | kernel theorem | `ProgramTypingWithExtern <layout> <extern> <Name>` |
| `<Name>_mutant` | reducible safe `.abbrev` definition of type `Program` | `emitProgramExpr result.mutant` |
| `<Name>_mutant_check` | kernel theorem | `checkProgramWithExtern <layout> <extern> <Name>_mutant = .ok ()` |
| `<Name>_mutant_typed` | kernel theorem | `ProgramTypingWithExtern <layout> <extern> <Name>_mutant` |
| `<Name>_mutation` | kernel theorem | `<Name> ≠ <Name>_mutant` |

The verdict theorems are kernel-checked by reducing `checkProgramWithExtern`
to `.ok ()` with equality reflexivity (no `native_decide`). Each typing theorem
applies `checkProgramWithExtern_sound` to the corresponding verdict theorem,
and the mutation theorem is the kernel-checked inequality of the two emitted
terms. A refusal is reported as an elaboration error prefixed
`pinnedSliceProgramWithExtern <Name>: ` with the same `SliceError.detail` text
described in section 3; an input term that fails elaboration is reported with
the same prefix as a setup error.

## 2. Explicit inputs and source assembly

- `prelude` is verbatim admitted C text (typedefs, prototypes, static
  assertions, `#pragma`/`#line`). It is macro-expanded by the reader and then
  emitted after a `#line 1 "<prelude>"` marker.
- Each `SliceType {name, underlying}` is validated as a C identifier with a
  non-empty single-line underlying spelling and renders one generated line
  `typedef <underlying> <name>;`, after a `#line 1 "<types>"` marker.
- Each `SliceMacro {name, params, body}` is a single-line macro definition
  with a valid identifier name and parameter names. Object-like macros
  (`params = []`) and simple parameterized macros are expanded by the reader
  itself, never by the frontend. Expansion is token-aware: it skips comments,
  string and character literals, and preprocessor directive lines; substitutes
  parameters textually; forbids multi-line bodies; and refuses wrong argument
  counts (`macroArity`) and recursive expansion (`macroRecursive`) by macro
  name. A function-like macro expands only when its name is followed by `(`;
  otherwise its identifier and the following whitespace are preserved. The
  frontend still refuses `#define` and other directives; the reader's explicit
  macro table is the only macro handling.
- `layout` is the supplied `LayoutRegistry` passed unchanged to
  `translateUnitWith`, or to `translateUnitWithExtern` with the supplied
  `ExternRegistry` for the registry-aware route. No layout is computed from C
  declarations; an explicit registry (possibly `LayoutRegistry.extend
  shippedRegistry extra`) is always supplied.
- The source assembly order is a `#line 1 "<prelude>"` marker, the expanded
  prelude, a `#line 1 "<types>"` marker, the generated typedef lines, a
  `#line 1 "<file>"` marker (using the request's `file`, default `"<slice>"`),
  and the macro-expanded projection. The projection's own `#line`/`#pragma`
  markers are preserved verbatim, so a projection beginning
  `# 1 "field-store/slice.c"` keeps exactly that file and line mapping.
- Both the original raw projection and the mutated projection go through the
  same assembly, macro expansion, parsing, translation, signature, and
  checking pipeline. Macro bodies and mutation fragments are single-line, so
  source line numbers are not shifted.

## 3. Refusals and exact diagnostic text

`SliceError` carries the `kind`, the named item (when the refusal names one),
the front-end `construct`/`file`/`line`/`col` when one exists, and a `detail`
string. The stable texts are:

| Situation | `SliceErrorKind` | `detail` (command suffix after `pinnedSliceProgram <Name>: ` or `pinnedSliceProgramWithExtern <Name>: `) |
| --- | --- | --- |
| requested entry absent from the translated program, or a call-like name not matching the uppercase convention and not known to the supplied registry | `missingFunction` | `missing function '<name>'` |
| type/typedef name unknown to the frontend after explicit types and prelude | `missingType` | `missing type '<name>'` |
| call-like identifier not supplied as a macro and not a defined, library or supplied-registry function (uppercase spelling: at least one `A-Z`, no lowercase) | `missingMacro` | `missing macro '<name>'` |
| struct tag needing a layout entry absent from the supplied registry | `missingLayout` | `missing layout for struct '<name>'` |
| entry exists with a different `(params, return)` signature | `wrongSignature` | `wrong signature for entry '<entry>': got <got>, expected <expected>` in the module's local signature spelling (the same format as `candidateSigText`) |
| supplied macro called with the wrong argument count | `macroArity` | `macro '<name>' expects <n> arguments, got <m>` |
| supplied macro expansion cycles or recurses | `macroRecursive` | `macro '<name>' expands recursively` |
| invalid entry/type/macro names or macro parameters, empty or multiline type spelling, multiline macro body, unterminated macro call, or empty/multiline mutation fragment | `malformedInput` | `malformed input: <detail>` |
| mutation original absent from the raw projection | `mutationNotApplied` | `mutation did not apply: '<original>' not found` |
| mutation original occurs more than once in the raw projection | `mutationAmbiguous` | `mutation is ambiguous: '<original>' occurs more than once` |
| mutation applies and both programs check, but the emitted programs are equal | `mutationNoChange` | `mutation did not change the emitted program` |
| parser refusal | `parseError` | `parse error: <construct> at <file>:<line>:<col>` with fields copied |
| other frontend translation refusal | `translateError` | `translate error: <detail>` with fields copied |

Under `readPinnedSliceWithExtern` and `pinnedSliceProgramWithExtern`, a name
known to the supplied `ExternRegistry` (`R.lookup name` is `some`) is
classified as known alongside `libSig` and defined functions: a typing or
inference failure on it remains `translateError` with the frontend's structured
position and detail, never `missingFunction` or `missingMacro`. Names unknown
to `libSig`, the unit and the registry keep the macro/function classification
above; the legacy API and command classify exactly as before.

For an undefined call-like name, the reader uses `missingMacro` when the
spelling follows the uppercase C macro convention (at least one `A-Z`, only
`A-Z`, `0-9`, `_`, and no lowercase letter) and `missingFunction` otherwise.
Front-end `TSpec_name` unknown-typedef refusals become `missingType`;
`TSpec_struct` struct-tag refusals and inference refusals naming a struct
outside the registry become `missingLayout`; an undefined call-like name
classified from translation inference or `CabsEcall` becomes `missingMacro` or
`missingFunction` as above. Other translation refusals keep their structured
position and detail as `translateError`, and parser refusals as `parseError`.
Field-level layout refusals produced during inference, such as a missing field
in an existing struct layout, remain `translateError` with the frontend's detail
and mapped source position.

## 4. The mutation control

Every request carries a required `SliceMutation {original, replacement}`. Both
fragments must be non-empty single-line strings (no newline or carriage return).
`original` must occur exactly once in the raw projection before macro
expansion:

- absent original → `mutationNotApplied`;
- more than one occurrence → `mutationAmbiguous`;
- exactly one occurrence → the mutated raw projection is produced by replacing
  that occurrence with `replacement` and running the same pipeline as the
  original;
- if both translations succeed and check but the emitted `Program` values are
  equal → `mutationNoChange`.

A successful read therefore always pairs the original with a mutant carrying a
different `Program`; the command's `<Name>_mutation` theorem makes that
inequality kernel-checked for the emitted terms. The reader cannot pass without
a mutation control that changes the term.

## 5. Demonstration on the existing field-store slice

The existing pinned slice `tests/frontend/field-store/slice.c.i` is unchanged
and is expressed through `readPinnedSlice` and `pinnedSliceProgram` with
explicit inputs:

- `entry := "syncSet"`,
- `sig := ([.ptr (.struct "sync_sem_t" 40 8), .u32], .void)`,
- `prelude := ""`, `types := []`, `macros := []`,
- `layout := syncSemRegistry` (the explicit `sync_sem_t` registry from
  `tests/frontend/field-store/FieldStoreFixture.lean`),
- `mutation := SliceMutation.mk "sem->len = n;" "sem->len = 0;"`.

The resulting `FieldStoreSlice` and `FieldStoreSlice_mutant` equal the existing
`fieldStoreProg` and `mutatedFieldStoreProg` terms, both pass
`checkProgramWith syncSemRegistry`, and the mutation inequality holds. A probe
mutation changing the first store to `sem->missing = n;` is refused by the
frontend as a field outside the layout registry, and the error keeps the
slice's own `# 1 "field-store/slice.c"` provenance: `file = "field-store/slice.c"`
and the mapped line of the function definition (line 4). The slice bytes are
read-only during the check and remain byte-identical, and the existing
field-store harness remains green.

## 6. Shared shell helpers

`tools/source_pin_common.sh` is a sourceable bash library of shared
primitives for source-pin tooling. It performs no fetching, compiles nothing,
and leaves the repository untouched:

- `source_pin_root SCRIPT_PATH` — resolve the repository root from a script
  path (or directory) by walking up to the directory holding `lakefile.toml`
  or `.git`.
- `source_pin_sha256 FILE` — print the sha256 hex digest.
- `source_pin_check_map PROJECTION MAP` — validate the five-column source map
  (`out_line`, `file`, `span_start`, `span_end`, `source_line`): exact header,
  dense ascending `out_line` from 1, one contiguous block per span in table
  order with `source_line = span_start + row offset`, and a projection with
  exactly one line per map row. A failure exits nonzero with a diagnostic
  naming the offending file, row, or `out_line`.
- `source_pin_mutate_once SRC OLD NEW OUT` — apply an exactly-once single-line
  textual replacement from `SRC` to a new `OUT` path without modifying `SRC`.
  It refuses empty or multiline fragments, zero occurrences, more than one
  occurrence, and an `OUT` equal to `SRC`; failures exit nonzero with a
  diagnostic, and `OUT` is created only after validation succeeds.

`tests/source-slice/source_pin_common_check.sh` exercises these helpers on the
tracked `c/sqlite/wal_pin.c` + `c/sqlite/source-map.tsv` pair and a temporary
copy of the field-store slice, including corrupted-map, missing-fragment,
ambiguous-fragment, multiline, and source-digest rows.

## 7. Trust boundary and non-claims

The trusted components are:

- `Sealean.C.Frontend.Parser.parseUnit` parses the assembled source;
- `Sealean.C.Frontend.Translate.translateUnitWith` translates, type-checks, and
  checks the unit under the supplied `LayoutRegistry`;
- `Sealean.C.Frontend.Translate.translateUnitWithExtern` translates,
  type-checks, and checks the unit under the supplied `LayoutRegistry` and
  `ExternRegistry` for the registry-aware route;
- `emitProgramExpr` (`Sealean/C/Source/Program.lean`) builds each emitted
  `Program` term from the translated program;
- `checkProgramWith` / `checkProgramWith_sound` (`Sealean/C/Source/Typing.lean`)
  supply the checker and its soundness theorem;
- `checkProgramWithExtern` / `checkProgramWithExtern_sound`
  (`Sealean/C/Source/Typing.lean`) supply the registry-aware checker and its
  soundness theorem.

The slice reader additionally trusts its own source assembly (prelude, typedef
markers, file marker, and projection order), its macro expansion, its
single-line mutation application, and its refusal classification. The kernel
checks the emitted original and mutant terms, their `checkProgramWith` (or
`checkProgramWithExtern`) verdicts, their `ProgramTypingWith` (or
`ProgramTypingWithExtern`) theorems, and their inequality. It does not verify
the C-to-term translation, macro semantics, source-map equivalence to a C
compiler, or any compiler, preprocessing, ABI, or machine correspondence.

Non-claims:

- No compiler, code generation, LLVM, or lowering claim is made.
- No correspondence to a C compiler, ISO C, or machine instructions is
  claimed; the model and front-end subset remain those of `docs/c-semantics.md`.
- No `#define`, `#if`, `#include`, or other preprocessing is added to the C
  frontend; only the reader's explicit macro table is expanded by the reader.
- No struct layout is computed from C declarations; the caller supplies the
  complete `LayoutRegistry`.
- No source-span attachment to emitted Lean terms or adjacent Lean contract
  attachment is provided.
- No `json_parse` prototype, header model, or comment-only control is involved.

## 8. Preservation of existing surfaces

The reader is additive and leaves the existing source interfaces unchanged:

- `Sealean/C/Source/Program.lean` still defines the shipped `sourceProgram`
  command, `shippedProgram`, `shippedMacros`, `emitProgramExpr`, the shipped
  controls and theorems, and `checkProgram shippedProgram = true`.
- `Sealean/C/Source/Candidate.lean` and the frontend parser/lexer/translator
  carry only the additive registry-aware entry points
  (`importCandidateWithExtern`, `candidateProgramWithExtern`,
  `translateUnitWithExtern`) and the candidate argument-key normalization;
  legacy signatures and behavior are unchanged. The typing module,
  `Sealean/Sqlite/Wal/Program.lean`, the existing pin scripts, and the tracked
  `c/*` projections and source maps are not modified.
- `tools/check_parser_source.sh` remains unchanged; its default digest and line
  pin passes, and its `--gate`/`--negative` modes remain the shipped gate.
- The existing `tests/frontend/field-store/`, `tests/layout/`, and
  `tests/candidate/` fixtures and harnesses are unchanged; the field-store
  harness, which carries the demonstration slice, remains green.

## 9. Verification

The Lean module and the targeted slice checks are run from the repository
root through the flake:

```sh
nix develop "path:$PWD" -c lake build Sealean.C.Source.PinnedSlice
nix develop "path:$PWD" -c bash tests/source-slice/check.sh
nix develop "path:$PWD" -c bash tests/source-slice/check.sh --docs
nix develop "path:$PWD" -c bash tests/frontend/field-store/check.sh
nix develop "path:$PWD" -c bash -n tools/source_pin_common.sh
nix develop "path:$PWD" -c bash -n tests/source-slice/check.sh
nix develop "path:$PWD" -c bash -n tests/source-slice/source_pin_common_check.sh
```

`tests/source-slice/check.sh` builds `Sealean.C.Source.PinnedSlice`, stages
`tests/source-slice/SliceFixtures.lean` and
`tests/frontend/field-store/FieldStoreFixture.lean`, runs the generated
declaration-contract inspection, the `SliceRun.lean` API and refusal rows, the
seven command-refusal modules, the shell helper rows, the sorry scan, the axiom
census for all fifteen generated theorems, the default
`bash tools/check_parser_source.sh` digest and line pin, and the targeted
`tests/source-slice/ShippedProgramCheck.lean` axiom census for the eight
shipped program theorems. It does not run `tools/check_parser_source.sh
--gate` or `--negative`, `tests/checks/axioms.sh`, or `Sealean.Checks`; the full
release gate runs over the whole repository separately. The separate `--docs`
mode requires `docs/pinned-slice.md` to contain the documented surface tokens
and includes a token-deletion control for `pinnedSliceProgram`.
