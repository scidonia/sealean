# Clang printed-AST import contract

Normative description of the rows `tests/frontend/clang-import/check.sh`
prints: what each row asserts and how it is named. It describes the reader's
observable outcomes, not how the reader is built. The file is test-only and is
not part of `lake build`.

Every row prints one `PASS <row>` line on stdout, or a `FAIL <row>: <detail>`
line on stderr, and the run ends with `N passed, M failed`. The harness exits
`0` when every selected row passed, `1` on a row failure and `2` on a usage,
setup or build error.

The harness has seven modes. `--read` runs the five reader rows on four
committed excerpts (`open-decls`, `typedef-decl`, `nested-project`,
`association`); `--decls` runs the eight declaration rows on the S2 fixtures;
`--exprs` runs the seven expression rows on six committed excerpts
(`open-body`, `getnum-generic`, `expr-members`, `gnu-cond`, `predefined-value`,
`for-multi-decl`); `--refusals` runs the six refusal-and-twin rows; `--corpus`
runs fifty-six rows over the eighteen pinned units; `--equivalence` runs the
three equivalence rows over the committed dumps; `--docs` runs the one page row
over the page and the census table. The modes may be given together, and the
total line counts the union — `--read --decls --exprs --refusals` totals
twenty-six, and the full union is eighty-six. With no argument it runs
`--read`; `--help` prints the usage and exits 0; any other argument prints the
usage on stderr and exits 2 without building or running a row. Each mode
pre-reads every input it needs, so an unreadable one is a `setup:` line and
exit 2 before any row.

## Scope of this section

The sections below bind slices S1 to S6. S1 binds the reader
(`Sealean/C/Frontend/ClangAst.lean`), the harness (`check.sh`), the driver
(`ImportRun.lean`) and its excerpts plus their manifest, and states the input
grammar as built, by exercising it. S2 binds the type environment and the
declaration mapping (`Sealean/C/Frontend/ClangImport.lean`) and its fixtures.
S3 binds the expression and statement mapping and the refusal corpus
(`ClangImport.lean` continued) and its six expression excerpts plus the
refusal excerpts. S4 binds the eighteen-unit corpus, the census cross-check and
the signature rows. S5 binds the equivalence rows, the committed equivalence
dumps and the importer's `(void)` fix. S6 binds the page, its token row and the
item gate.

CL2 and CL3 are S1's; CL4, CL5 and CL13 are S2's; CL6 and CL7 are S3's; CL8,
CL9 and CL10 are S4's; CL11 is S5's; CL1, CL12 and CL14 are S6's.
**CL1** — the input and trusted-frontend boundary as a stated claim — is pinned
with the page at slice S6, because the slices ship no normative document beyond
the module comments; the rows here fix the grammar those words will describe,
and CL1's statement must not contradict them. Later slices append their own
`### CL<n>` sections to this file, so the sections stand in the order they were
pinned — CL2, CL3, CL4, CL5, CL13, CL6, CL7 — and the ids are the ledger's, not a
reading sequence. S4's three sections are appended after them, S5's section
after those, and S6's three after S5's.

One revision is recorded rather than silently absorbed. The S1 sections carry
the filter's **containment clause** — a loc-less node whose nearest located
ancestor is project is project — and its `read-association` row. They were added
after S2 found that the original rule dropped every `GenericSelectionExpr`'s
association blocks, which are printed as loc-less lowercase `case` lines, in
eight of the eighteen units. The clause is a subject fix: the reader's behavior
changed and this record changed with it, and the S1 rows and cuts were re-run on
the changed bytes.

### CL2 — project census and resolved locations

The reader's project filter and its location resolution are exercised by one
committed excerpt, and both rows read the same parse.

**Actor.** A developer running the frontend harness from the repository root.

**External boundary.** The process boundary of `bash
tests/frontend/clang-import/check.sh --read`. The observable is the command's
exit status, its stdout rows and its stderr failure lines. The harness builds
`Sealean.C.Frontend.ClangAst` and runs `lake env lean --run
tests/frontend/clang-import/ImportRun.lean --read`; the driver reads the
committed excerpt, calls `parseDump`, `projectNodes "/src" "/build"` and
`census`, and prints the rows. The rows are never phrased as a call to
`parseEndpoint`, `scanOwn`, `filterChildren` or any other internal function.

**Inputs.**

| path | role |
| --- | --- |
| `tests/frontend/clang-import/fixtures/open-decls.ast.txt` | the checked-in excerpt: `open.ast.txt` lines 1-19, the translation unit's five implicit `<invalid sloc>` typedefs with their type children, and the `samedev_openat` declaration with its three parameters; the recording host's source and build roots rewritten to `/src` and `/build` |
| `tests/frontend/clang-import/fixtures/typedef-decl.ast.txt` | a real excerpt of `lib/prototypes.h:66`'s `TypedefDecl cleanup_function` and its `PointerType`/`ParenType`/`FunctionProtoType` children: one project-located node and three kept loc-less capitalised children, the shape that exercises the located-census rule. The dump prints that line's location as the relative `<line:66:1, col:45>`, inheriting its file from preceding lines, so the extractor rewrites the first endpoint to the absolute `/src/lib/prototypes.h:66:1` the document-order context establishes; a fixture whose location stayed relative would have no file, would be filtered out, and the row would see an empty forest |
| `tests/frontend/clang-import/fixtures/manifest.tsv` | both excerpts' provenance: unit, selector, line range, the substitution and the project-node count (`open-decls` 4, `typedef-decl` 1) |
| `tests/frontend/clang-import/extract-excerpts.sh` | the only producer of both extracted excerpts; it selects the named declaration, stops at the next line at the same or a shallower depth, rewrites `$HOME/shadow-src` and `$HOME/r0-build2` to `/src` and `/build`, and absolutizes a relative `line:`/`col:` first endpoint against the dump's document-order context |
| `tests/frontend/clang-import/ImportRun.lean` | the rows: `expectedCensus`, `readCensusRow`, `readLocationRow`, `onlyFunction`, `checkPositions` |
| `tests/frontend/clang-import/check.sh` | the harness: builds the reader, then runs the driver |
| `Sealean/C/Frontend/ClangAst.lean` | the subject under test (public `Pos`, `Node`, `Dump`, `ParseError`, `parseDump`, `census`, `projectNodes`, `Projection`, `DropViolation`, `subtree`) |

**Observable outcome.** The command exits 0, stdout contains `PASS read-census`
and `PASS read-location`, and the run's total line on stdout is
`5 passed, 0 failed`. The two rows this section binds assert, in order:

1. **`read-census`** — two assertions, one per excerpt. First, `census` of
   `open-decls.ast.txt`'s filtered forest equals
   `[("FunctionDecl", 1), ("ParmVarDecl", 3)]`, in that order: the excerpt
   prints five implicit `TypedefDecl`s, their `BuiltinType`/`RecordType`/
   `Record`/`PointerType`/`ConstantArrayType` children, one `FunctionDecl` and
   three `ParmVarDecl`s, and exactly four of those nodes carry a location under
   `/src`, which is also the `project_nodes` column of the manifest. Second,
   `census` of `typedef-decl.ast.txt`'s filtered forest equals
   `[("TypedefDecl", 1)]` alone: the containment clause keeps the typedef's
   loc-less `PointerType`/`ParenType`/`FunctionProtoType` children, and the
   located rule excludes every one of them from the count. That assertion
   carries its own guard — the typedef is project-located and has exactly one
   `PointerType` child — so a fixture whose child had been dropped fails
   `expected one type child, found 0` rather than passing on an empty count. The
   row therefore
   asserts the filter (the five implicit typedef subtrees are excluded), the
   kind rule, the located-node rule, and the `TranslationUnitDecl` exclusion in
   two relations. A failure prints `census differs: expected …, got …` with both
   lists, and names the excerpt.
2. **`read-location`** — the single project `FunctionDecl` is `samedev_openat`,
   and the row asserts, each against its own field and its own printed form:
   the span begins at `/src/lib/fs/open/open.h:13:1` and ends at
   `/src/lib/fs/open/open.h:13:65`; the node's own position is `:13:12`; and
   the three `ParmVarDecl` children's own positions are `:13:31`, `:13:50` and
   `:13:60`. The three parameters print only `col:` forms, so their file and
   line come from the document-order state the excerpt establishes at the
   `FunctionDecl` line — the row fails if that inheritance is dropped, which is
   what makes it an assertion about resolution rather than about one line's
   text. A failure prints the step, the expected position and the observed one
   (`samedev_openat parameter /src/lib/fs/open/open.h:13:31: expected …, got …`),
   and a count mismatch names both counts. A `FunctionDecl` count other than one
   fails with `expected one project FunctionDecl, found N`.

A failed row prints `FAIL <row>: <detail>` on stderr, the run's total reports it
failed, and the harness exits 1. An unreadable fixture, an unparsable dump or a
build failure exits 2 with a `setup:` line and runs no row.

**Focused command** (from the repository root):

```sh
bash tests/frontend/clang-import/check.sh --read
```

It needs Lean and the built reader only; no gcc, clang, network, model or
service is involved. On this repository's remote-only rule it is run on the
Cloud worker, from the copied worktree, after `~/.elan/bin/lake build`.

**Mock shape.** None. The inputs are two checked-in text files and the built
library; the only boundaries are `check.sh` invoking `lake` and the driver
reading the fixtures. There is no clock, network, model, service or mutable
global to fake.

**Non-vacuity.** Each row has its own cut, and each cut is one line of the
subject, reachable from the harness's own action and deterministic. A cut that
is named below is run in an isolated copy of the worktree served outside the
repository; the row named beside it is the one that must fail at its own
assertion, and the rows listed as controls must keep passing. Line numbers are
as of the approved S1 bytes; after the containment fix they shift, so locate a
cut by its quoted text.

| cut | edit | row that must fail | controls that must pass |
| --- | --- | --- | --- |
| A | `ClangAst.lean`, `census`: remove the located-node requirement, so every capitalised node in the kept forest is counted | `read-census` at its `typedef-decl.ast.txt` assertion (`census differs: expected [("TypedefDecl", 1)], got [("FunctionProtoType", 1), ("ParenType", 1), ("PointerType", 1), ("TypedefDecl", 1)]` — the observed run, all three kept loc-less type children) | `read-location`, `read-boundary`, `read-invariant`, `read-association` |
| B | `ClangAst.lean` line 473: change `droppedRest + 1` to `droppedRest` in `filterChildren` | `read-boundary` (`no non-project subtree in the excerpt: the filter was not exercised`) | `read-census`, `read-location`, `read-invariant`, `read-association` |
| C | `ClangAst.lean` line 469: change `collectProject …` to `[]` in `filterChildren`'s dropped branch | `read-invariant` (`expected one dropped subtree with a project descendant, got 0`) | `read-census`, `read-location`, `read-boundary`, `read-association` |
| D | neutralize the containment clause: a loc-less node stays non-project (the project test becomes `loc.isSome` alone) | `read-association` (`… case drops IntegerLiteral …`) **and** `read-census` (its typedef guard: `expected one type child, found 0`) | `read-location`, `read-invariant`, `read-boundary` |

Neutralizing the project test itself (`isProjectNode` returning `true`) is the
coarse form of cut B: it makes `read-boundary` fail at the same assertion and
also makes `read-census` fail, so it is a red for both rows rather than an
isolating cut, and it is not the cut used to establish either row on its own.

### CL3 — the filter's boundary and the drop invariant

The reader drops a non-project node with its subtree and reports every drop that
would have lost a project-located node. Three rows pin the boundaries: the
ordinary case must show the filter was exercised and lost nothing, the crafted
negative case must show the report firing, and the crafted positive case must
show a loc-less association block kept with its project parent rather than
reported.

**Actor.** A developer running the harness from the repository root.

**External boundary.** The same process boundary, the same command and the same
driver as CL2. The observables are the same five rows; this section binds the
three rows above that read `Projection.droppedSubtrees` and
`Projection.violations`.

**Inputs.**

| path | role |
| --- | --- |
| `tests/frontend/clang-import/fixtures/open-decls.ast.txt` | as in CL2: five implicit typedef subtrees outside both roots, four project nodes, and no project node beneath a dropped one |
| `tests/frontend/clang-import/fixtures/nested-project.ast.txt` | crafted, not extracted: a `TranslationUnitDecl`, a `TypedefDecl` at `/usr/include/types.h:31:1` with a `FunctionDecl` child at `/src/lib/nested/nested.c:5:1` (own position `col:5`), so exactly one project node sits beneath a non-project node |
| `tests/frontend/clang-import/fixtures/association.ast.txt` | crafted, not extracted: a project `GenericSelectionExpr` whose association block is a loc-less lowercase `case` line holding a project `DeclRefExpr`, so the containment clause has a shape the pinned dumps do contain but only inside a projection |
| `tests/frontend/clang-import/fixtures/manifest.tsv` | labels the second excerpt `crafted`, so a reader can always tell a recorded instance from an invented one |
| `Sealean/C/Frontend/ClangAst.lean` | `projectNodes`, `Projection`, `DropViolation` |
| `tests/frontend/clang-import/ImportRun.lean` | `readBoundaryRow`, `readInvariantRow`, `violationText` |

**Observable outcome.** All three rows pass, and the run's total is `5 passed, 0
failed`. The assertions:

1. **`read-boundary`** — on the committed excerpt, `droppedSubtrees` is not zero
   and `violations` is empty. The first half is the row's own non-vacuity guard:
   a filter that dropped nothing would satisfy "no violations" for the wrong
   reason, so the row refuses that state with `no non-project subtree in the
   excerpt: the filter was not exercised`. The second half is the invariant: no
   dropped subtree contained a project-located descendant. A failure lists each
   offending drop as `<droppedKind> drops <kind> at <position>`.
2. **`read-invariant`** — on the crafted excerpt, exactly one violation, whose
   dropped node is a `TypedefDecl`, whose project descendants are exactly one
   node, that node is a `FunctionDecl`, and its resolved position is
   `/src/lib/nested/nested.c:5:5`. A wrong dropped kind, a wrong survivor kind, a
   count other than one, or a position mismatch each fails with its own detail
   (`expected the dropped node to be a TypedefDecl, got …`, `expected the
   survivor to be a FunctionDecl, got …`, `expected one project descendant under
   the dropped node, got N`, and the position comparison). The row therefore
   asserts both that the report fires and what it reports, which is the difference
   between a detector and a detector that names the right node.
3. **`read-association`** — on the crafted association excerpt, the selection's
   `case` child survives the filter with the selection's project membership
   (the same resolved file, and a line inherited from its parent, since it
   prints no location of its own), its `DeclRefExpr` branch is reachable as a
   child of that block, and `violations` is empty. The row fails with the
   dropped `case` block named if the containment clause is absent, so it is the
   positive counterpart of `read-invariant`: one asserts that a located survivor
   under a system node is *reported*, the other that a loc-less structural child
   under a project node is *kept*.

**Focused command.** `bash tests/frontend/clang-import/check.sh --read`.

**Mock shape.** None, as in CL2.

**Non-vacuity.** Cuts B, C and D in CL2's table are this section's: cut B makes
`read-boundary` fail at its own guard; cut C makes `read-invariant` fail at its
own expectation; and cut D — the containment clause neutralized — makes
`read-association` fail with the dropped `case` block and its `IntegerLiteral`
named, and `read-census` fail at its own typedef guard (`expected one type
child, found 0`), while `read-boundary` stays green because `open-decls` has no
loc-less node above a project descendant. `read-location` and `read-invariant`
pass under D. The two crafted excerpts are what make
the two rows falsifiable at all: on the committed excerpt the correct report is
empty, which no assertion of presence could distinguish from a detector that
never fires, and a `case` block that was never printed could not show the clause
working.

### CL4 — printed type strings and the typedef environment

Three rows pin the type layer: a system typedef expands through the dump's
`TypedefDecl` environment, a project typedef stays a name, and a type form
outside the grammar is refused with its string and position.

**Actor.** A developer running `bash tests/frontend/clang-import/check.sh
--decls` from the repository root.

**External boundary.** The process boundary of that command. The harness builds
`Sealean.C.Frontend.ClangAst` and `Sealean.C.Frontend.ClangImport` and runs
`lake env lean --run tests/frontend/clang-import/ImportRun.lean --decls`; the
driver imports each fixture with `importUnit roots astText layoutText` and reads
the imported `translation_unit`'s declarations. The rows are never phrased as a
call to `parseTypeString`, `lookupTypedef` or any other internal function.

**Inputs.**

| path | role |
| --- | --- |
| `tests/frontend/clang-import/fixtures/mallocarray.ast.txt` | `commonio`'s `mallocarray` prototype: two `size_t` parameters, 6 project nodes |
| `tests/frontend/clang-import/fixtures/prototypes-typedef.ast.txt` | `commonio`'s `TypedefDecl cleanup_function` through `FunctionDecl del_cleanup`: the closure's only project typedef, 6 project nodes |
| `tests/frontend/clang-import/fixtures/system-typedef.ast.txt` | crafted: a chained system typedef in a larger type and an opaque `FILE *`, 2 project nodes |
| `tests/frontend/clang-import/fixtures/system-typedef-project.ast.txt` | crafted twin: the same shape carrying `cleanup_function`, 2 project nodes |
| `tests/frontend/clang-import/fixtures/field-anonymous.ast.txt` | crafted: a record whose field type is an anonymous struct (refusal), 2 project nodes |
| `tests/frontend/clang-import/fixtures/field-named.ast.txt` | crafted twin: the same record with a named struct field, 2 project nodes |
| `tests/frontend/clang-import/fixtures/manifest.tsv` | each excerpt's unit, selector, line range, substitution and project-node count; the crafted ones labelled `crafted` |
| `Sealean/C/Frontend/ClangImport.lean` | the subject: `parseTypeString`, the environment, `importUnit` |
| `tests/frontend/clang-import/ImportRun.lean` | `typeExpansionRow`, `systemTypedefRow`, `typeGrammarRefusalRow`, `expectedRefusal` |

**Observable outcome.** The run exits 0 and stdout carries `PASS type-expansion`,
`PASS type-system-typedef` and `PASS type-grammar-refusal`; the total line
belongs to the whole `--decls` set (see CL5 and CL13). The assertions:

1. **`type-expansion`** — `mallocarray.ast.txt` imports, `mallocarray`'s
   declarator has exactly two parameters, and each parameter's specifier list is
   exactly `[TSpec_unsigned, TSpec_long]`: the whole-type `size_t` resolved. Then
   `prototypes-typedef.ast.txt` imports and `add_cleanup`'s first parameter's
   specifier list is exactly `[TSpec_name "cleanup_function"]`. A failure names
   the declaration, the parameter and both sides
   (`expected both parameters to expand to [unsigned long]`,
   `expected the first parameter's specifier to be TSpec_name cleanup_function`).
2. **`type-system-typedef`** — `system-typedef.ast.txt` imports; `data`'s
   specifier list is exactly `[TSpec_struct "__user_cap_data_struct" none]` at
   pointer depth 2 (a system typedef name resolved through a chain, inside a
   larger type), and `fp`'s is exactly `[TSpec_struct "_IO_FILE" none]` at depth
   1 (an opaque struct: a tag and no field list). Then
   `system-typedef-project.ast.txt` imports and `cleanup`'s is exactly
   `[TSpec_name "cleanup_function"]`. Failures name the declaration and the
   observed depth or specifiers.
3. **`type-grammar-refusal`** — `field-anonymous.ast.txt` is refused with kind
   `unresolvedType`, construct
   `struct (unnamed struct at /src/lib/prototypes.h:21:9)` and position
   `/src/lib/prototypes.h:21:36`; the twin `field-named.ast.txt` imports and
   `anon_holder`'s single field has specifier list
   `[TSpec_struct "anon_inner" none]`. A returned program prints `expected a
   unresolvedType refusal, the import succeeded`; a mismatched kind, construct or
   position prints both sides.

A fixture read failure is a setup error: `setup: …` on stderr and exit 2 before
any row runs. A failed row prints `FAIL <row>: <detail>` and the harness exits 1.

**Focused command.** `bash tests/frontend/clang-import/check.sh --decls`, run on
the worker after `~/.elan/bin/lake build`.

**Mock shape.** None. The inputs are checked-in text files and the built
library; there is no clock, network, model, service or mutable global.

**Non-vacuity.** Three cuts, each one line of `ClangImport.lean`, each in an
isolated copy outside the repository:

| cut | edit | row that must fail | controls that must pass |
| --- | --- | --- | --- |
| E | the environment lookup returns `TSpec_name n` for a system entry (D9's rejected option A) | `type-system-typedef` at `data`/`fp`; `type-expansion` stays green because `mallocarray`'s parameter prints the whole-type canonical spelling and never consults the environment | `type-expansion`, `type-grammar-refusal`, `typeof-operand`, `typeof-operand-refusal`, `decls-enums`, `decls-tu` |
| F | the environment marks every entry system, so a project typedef is expanded too | `type-system-typedef` at `cleanup`, and `type-expansion` at `add_cleanup` | `type-grammar-refusal`, `typeof-operand`, `typeof-operand-refusal`, `decls-enums`, `decls-tu` |
| G | `parseTypeString` accepts an anonymous struct as `TSpec_struct none none` | `type-grammar-refusal` (`the import succeeded`) | the other six |

Cut F reds two rows because two fixtures pin one mechanism from opposite sides —
the system expansion and the project name — and each row still fails at its own
assertion. Cut E reds only `type-system-typedef`: a whole-type `size_t` parameter
carries its canonical spelling, so the name-expansion path is not on that row's
path at all, and it is cut F that reds `type-expansion`'s project half. The
environment's cycle guard carries no criterion: Clang rejects a `typedef` cycle,
so no dump can contain one.

### CL5 — declaration mapping and the layout-dump bitfield

Three rows pin the declaration layer end to end: the imported
`translation_unit` of a record, compared structurally, of the generated subid
enums, and of the function-pointer typedef with its two prototypes.

**Actor, boundary and mock shape.** As CL4.

**Inputs.**

| path | role |
| --- | --- |
| `tests/frontend/clang-import/fixtures/commonio-entry.ast.txt` | `commonio`'s `struct commonio_entry` definition, 8 project nodes |
| `tests/frontend/clang-import/fixtures/commonio-entry.layout.txt` | the matching record-layout block: `line`, `eptr`, `prev`, `next`, and `changed` at `32:0-0`, so the width is 1 |
| `tests/frontend/clang-import/fixtures/prototypes-typedef.ast.txt` | `commonio`'s `TypedefDecl cleanup_function` through `FunctionDecl del_cleanup`: the function-pointer typedef and the two prototypes, 6 project nodes |
| `tests/frontend/clang-import/fixtures/subid-enums.ast.txt` | `subordinateio`'s two generated `EnumDecl`s, 20 project nodes |
| `tests/frontend/clang-import/ImportRun.lean` | `compareTU`, `expectedCommonioEntry`, `expectedSubidEnums`, `expectedPrototypesTypedef`, `declsTuRow`, `declsEnumsRow`, `declsTypedefTuRow` |
| `Sealean/C/Frontend/ClangImport.lean` | the subject: the declaration mapping and the layout reader |
| `Sealean/C/Frontend/Cabs.lean` | read-only: the constructors compared |

**Observable outcome.** `PASS decls-tu`, `PASS decls-enums` and `PASS
decls-typedef-tu`; the assertions:

1. **`decls-tu`** — `commonio-entry.ast.txt` with its layout excerpt imports to
   a `translation_unit` that `compareTU` finds equal to exactly one record
   declaration: `struct commonio_entry` with `line` (`char *`), `eptr`
   (`void *`), `prev` and `next` (`struct commonio_entry *`) as `SDecl_simple`,
   and `changed` as `SDecl_bitfield` whose width expression is the integer `1`,
   taken from the layout excerpt. A difference is reported at its path
   (`decls[0].decl…`), naming the first constructor or field where the two sides
   diverge.
2. **`decls-enums`** — `subid-enums.ast.txt` imports to exactly two enum
   declarations: `subid_type` = `ID_TYPE_UID 1`, `ID_TYPE_GID 2`;
   `subid_status` = `SUBID_STATUS_SUCCESS 0`, `SUBID_STATUS_UNKNOWN_USER 1`,
   `SUBID_STATUS_ERROR_CONN 2`, `SUBID_STATUS_ERROR 3`, each enumerator's value
   bound to its own initializer.
3. **`decls-typedef-tu`** — `prototypes-typedef.ast.txt` imports to a
   `translation_unit` that `compareTU` finds equal to a hand-built expected
   translation unit carrying the function-pointer typedef
   `cleanup_function 'void (*)(void *)'` with `SC_typedef` storage, plus the
   `add_cleanup` and `del_cleanup` prototypes, whose `cleanup_function`
   parameters stay the project name rather than an expanded pointer type. A
   difference is reported at its path (`decls[0].decl…`), naming the first
   constructor or field where the two sides diverge.

**Comparator.** `compareTU` is the driver's own structural comparator, not
`tests/parser/CabsDiff.lean`'s `compareTranslationUnit`, because that read-only
module has no constructors for `SDecl_bitfield`, `AbsDecl_direct`,
`CabsEgeneric` or `CabsEcompound`. It is fail-closed: a constructor it does not
compare, a designator list, or a mismatched external form throws with the path,
so a construct outside its set is a row failure rather than a silent pass.
`CabsDiff.lean` is untouched.

**Focused command.** `bash tests/frontend/clang-import/check.sh --decls`.

**Non-vacuity.** Cut I: enumerator initializers emitted as `none` →
`decls-enums` reds at the first differing enumerator; controls the other seven.
Cut J: `SDecl_bitfield` emitted as `SDecl_simple` → `decls-tu` reds at the
`changed` field; controls the other seven. Each isolates its row.

The `decls-typedef-tu` row's red is the pre-fix mapping, taken in a throwaway
copy of the worktree outside the repository whose only difference is
`mapTypedefDecl` replaced by an empty mapping. The typedef declaration is then
absent, so `decls[0]` is `add_cleanup` and the expected `SC_typedef` storage has
no counterpart: the row fails at its own assertion, `FAIL decls-typedef-tu:
decls[0].decl.specifiers.storage: expected more elements at index 0`, while the
other seven `--decls` rows pass and the run totals `7 passed, 1 failed` with
exit 1. On the fixed bytes the run totals `8 passed, 0 failed`.

### CL13 — the printed-expression operand grammar

Two rows pin the operand layer: the structure of a mapped `typeof(<expr>)` and
the refusal of a shape outside the grammar.

**Actor, boundary and mock shape.** As CL4.

**Inputs.**

| path | role |
| --- | --- |
| `tests/frontend/clang-import/fixtures/getnum-typeof.ast.txt` | crafted: a file-scope `VarDecl` carrying the dump's `typeof (_Generic(gidstr, …))` spelling, 1 project node |
| `tests/frontend/clang-import/fixtures/getnum-plain.ast.txt` | crafted twin: the same declaration with an `int` type, 1 project node |
| `tests/frontend/clang-import/fixtures/getnum-operand-refusal.ast.txt` | crafted: the same declaration whose `typeof` operand is a `sizeof` form — a keyword-led operand the grammar refuses rather than reading as a call |
| `tests/frontend/clang-import/fixtures/getnum-operand-twin.ast.txt` | crafted twin: the same declaration whose operand is the plain identifier `gidstr`, in the grammar |
| `tests/frontend/clang-import/ImportRun.lean` | `typeofOperandRow`, `checkAssocType`, `checkCompound`, `expectedRefusal` |
| `Sealean/C/Frontend/ClangImport.lean` | the subject: `parsePrintedExpr`, `parseTypeString` |

**Observable outcome.** `PASS typeof-operand` and `PASS typeof-operand-refusal`;
the assertions:

1. **`typeof-operand`** — `getnum-typeof.ast.txt` imports; `endp_` is a
   two-level pointer whose specifier is `TSpec_typeof_expr e`, and `e` is
   `CabsEgeneric` with controlling `CabsEident "gidstr"` and exactly **four**
   `GA_type` associations, each binding its own type and its own expression:
   `const char *` ↔ `(const char){0}`, `const void *` ↔ `(const char){0}`,
   `char *` ↔ `(char){0}`, `void *` ↔ `(char){0}`. Every association type is one
   pointer to an optionally-`const` `char` or `void`, and every association
   expression is a one-entry compound literal holding the integer `0`. The twin
   `getnum-plain.ast.txt` has specifier list `[TSpec_int]`.
2. **`typeof-operand-refusal`** — `getnum-operand-refusal.ast.txt` is refused
   with kind `unresolvedType`, the operand string as construct and the
   declaration's position. The operand is a `sizeof` form: the grammar's
   keyword check runs on a primary operand before the identifier branch, so
   `sizeof (int)` can never read as a call of `sizeof` — the refusal is the
   rule, not an incidental parse failure, and the row fails with `expected a
   unresolvedType refusal, the import succeeded` if that check is dropped. The
   twin `getnum-operand-twin.ast.txt` — the same declaration whose operand is
   the plain identifier `gidstr` — imports as `endp_ 'typeof (gidstr) **'`, a
   two-level pointer whose specifier is `TSpec_typeof_expr` of
   `CabsEident "gidstr"`, so the refusal is the grammar's boundary rather than
   the construct's absence, and the twin also shows the pointer levels applied
   around the resolved operand.

**Focused command.** `bash tests/frontend/clang-import/check.sh --decls`.

**Non-vacuity.** Cut H: the `_Generic` branch of `parsePrintedExpr` emits only
the controlling expression → `typeof-operand` reds with `the typeof operand is
not a _Generic selection`; controls the other six. Cut H2: `parsePrintedExpr`
grows a catch-all that accepts any parenthesised text as `CabsEident` →
`typeof-operand-refusal` reds with `expected a unresolvedType refusal, the
import succeeded`; controls the other six.

### CL6 — the expression and statement mapping

Seven rows pin the mapping over six committed excerpts: five exercise the
mapped expressions and statements, a sixth pins the coverage relation that
makes the criterion checkable at all, and a seventh pins a multi-declarator
`for`-initializer.

**Actor.** A developer running `bash tests/frontend/clang-import/check.sh
--exprs` from the repository root.

**External boundary.** The process boundary of that command. The harness builds
`Sealean.C.Frontend.ClangAst` and `Sealean.C.Frontend.ClangImport` and runs
`lake env lean --run tests/frontend/clang-import/ImportRun.lean --exprs`; the
driver imports each excerpt with `importUnit roots astText layoutText` and
inspects the imported `translation_unit`. The rows are never phrased as a call
to `mapExpr`, `mapStmt`, the selection desugar or any other internal function.

**Inputs.**

| path | role |
| --- | --- |
| `fixtures/open-body.ast.txt` | the pinned `lib/fs/open/open.c` `samedev_openat` definition (source 31-41): a `DeclStmt` with an `InitListExpr`, and a `ReturnStmt` calling `my_openat2__` |
| `fixtures/getnum-generic.ast.txt` | `subordinateio`'s `append_range` definition: the real `lib/atoi/getnum.h` expansion, with a statement expression, a `_Generic` selection and a compound literal |
| `fixtures/expr-members.ast.txt` | `getdef`'s `getdef_bool`, the smallest pinned function carrying a member access, a C-style cast, a string literal and an `if` |
| `fixtures/gnu-cond.ast.txt` | `subordinateio`'s `reallocarrayf`: the `lib/alloc/reallocf.h` `BinaryConditionalOperator` |
| `fixtures/predefined-value.ast.txt` | the `commonio` `__PRETTY_FUNCTION__` node with its `StringLiteral` child |
| `fixtures/for-multi-decl.ast.txt` | crafted: a `/src/lib/xtest.c:5` `for (int i = 0, j = 1; i < 2; i++)`, whose `DeclStmt` initializer holds two `VarDecl`s (`i` with `IntegerLiteral` `0`, `j` with `IntegerLiteral` `1`), the shape that makes the multi-declarator mapping observable |
| `fixtures/manifest.tsv` | every excerpt's unit, selector, line range, substitution and project-node count; crafted ones labelled `crafted` |
| `extract-excerpts.sh` | regenerates every excerpt from a dump, rewriting roots and absolutizing a relative endpoint |
| `ImportRun.lean`, `ClangImport.lean` | the rows and the subject |

**Observable outcome.** `PASS` on all seven rows; the assertions:

1. **`exprs-tu`** — `open-body.ast.txt` imports to a `translation_unit` equal to
   the expected one under the comparator: the body's two statements, the
   `DeclStmt`'s `InitListExpr` with its implicit zero entry and its bitwise-or
   entries, and the `ReturnStmt`'s call whose arguments are the bare operands of
   their `ImplicitCastExpr`s plus a unary address-of and a `sizeof` **type**
   form. It also checks every string literal's decoded byte count against its
   printed array bound. A mismatch reports its path and the first differing
   constructor or index (the observed cut message is
   `decls[0].func.body.statements: expected more elements at index 1`).
2. **`exprs-generic`** — `getnum-generic.ast.txt`'s declaration carries a
   `CabsEgcc_statement`; its block's last statement is the value; the `_Generic`
   is the **selected association only** (no `CabsEgeneric` remains), and the
   compound literal is a `CabsEcompound` whose one entry is the zero constant.
3. **`exprs-members`** — `expr-members.ast.txt`: the `if`'s condition is the
   expected `CabsEbinary`, the member access is `CabsEmemberofptr` and never
   `CabsEmemberof`, the cast's destination is the expected `type_name`, and the
   string literal's bytes are the source text with `#bytes + 1` equal to its
   printed bound.
4. **`exprs-gnu-cond`** — `gnu-cond.ast.txt`: the `?:` is `CabsEcondGNU` of the
   control and the false operand, and neither `OpaqueValueExpr` child is
   emitted as an operand.
5. **`exprs-coverage`** — the ten-construct table below; each entry names the
   row that exercises it, and the row fails naming the construct when a row
   failed or when an entry names a row this run did not pass.
6. **`predefined-value`** — the emitted `CabsEstring`'s bytes equal the node's
   `StringLiteral` child's text and `#bytes + 1` equals the bound in the node's
   own `'const char[N]'`.
7. **`exprs-for-init`** — `for-multi-decl.ast.txt` imports to a `CabsSfor`
   whose initializer is one `FC_decl` holding a `Declaration_base` with exactly
   two `InitDecl`s, the first named `i` with integer initializer `0` and the
   second named `j` with integer initializer `1`. The row fails at its own
   assertion when the pre-fix mapping keeps only the first declarator:
   `expected two InitDecl entries, found 1: [i]`.

By inspection, the mapper refuses a declaration child of a for-initializer that
is not a `VarDecl` (ignoring type and attribute nodes) with `errUnsupported` —
`unsupportedNode`, with that child's kind and its own position — rather than
skipping it; no committed fixture exercises that refusal.

**The ten-construct coverage table.** This is the criterion's force; it is a
table in the driver, not prose.

| # | Construct | Row |
|---:|---|---|
| 1 | call with implicit-cast-prefixed arguments | `exprs-tu` |
| 2 | member access through `->` | `exprs-members` |
| 3 | C-style cast | `exprs-members` |
| 4 | string literal | `exprs-members` |
| 5 | `sizeof` type form | `exprs-tu` |
| 6 | initializer list | `exprs-tu` |
| 7 | GNU statement expression | `exprs-generic` |
| 8 | `_Generic` selection, desugared | `exprs-generic` |
| 9 | GNU `?:` | `exprs-gnu-cond` |
| 10 | `if` | `exprs-members` |

The compound literal is exercised by `exprs-generic` and is not a coverage entry,
because C6's list does not name it.

**Non-vacuity.** The `exprs-for-init` row's red is the pre-fix mapping, taken
in a throwaway copy of the worktree outside the repository: only
`Sealean/C/Frontend/ClangImport.lean` is reverted to `fa85b55`, while
`ImportRun.lean`, the fixture and every other path keep the current bytes. The
row then fails at its own assertion, `FAIL exprs-for-init: expected two InitDecl
entries, found 1: [i]`, because the pre-fix for-initializer mapping keeps only
the first declarator. No other `--exprs` fixture carries a multi-declarator
for-initializer, so the other six expression rows are the controls.

**Focused command.** `bash tests/frontend/clang-import/check.sh --exprs`, run on
the worker after `~/.elan/bin/lake build`.

**Mock shape.** None: checked-in text and the built library, no clock, network,
model, service or mutable global.

### CL7 — the refusal corpus and the closed table

Three refusals and their twins pin the default rule, which is what makes the
mapping table closed.

**Actor, boundary and mock shape.** As CL6, with mode `--refusals`.

**Inputs.**

| path | role |
| --- | --- |
| `fixtures/refusal-recovery.ast.txt` | the `nss.c` `RecoveryExpr` site; its twin is the same excerpt minus that subtree |
| `fixtures/refusal-atomic.ast.txt` | the `nss.c` `AtomicExpr` site; twin likewise |
| `fixtures/refusal-unknown.ast.txt` | a crafted node kind outside the table inside an otherwise valid function; twin likewise |
| `fixtures/manifest.tsv` | records which excerpts are crafted |
| `ImportRun.lean`, `ClangImport.lean` | the rows and the subject |

**Observable outcome.** `PASS` on all six rows. Each `refuse-*` row asserts
kind `unsupportedNode`, the printed kind as construct, and the node's own
position; each `twin-*` row asserts the same excerpt without that subtree
imports, so a refusal cannot pass by refusing everything. A row that returns a
program prints `expected a unsupportedNode refusal, the import succeeded`.

**Non-vacuity, cuts K–T.**

| cut | edit | must red | controls |
| --- | --- | --- | --- |
| K *(observed)* | `CabsSblock` from only a block's first statement | `exprs-tu` (`expected more elements at index 1`), and `exprs-members`, `exprs-gnu-cond`, `exprs-coverage` (naming `call`) | the refusal rows and every S1/S2 row |
| L *(observed)* | `ImplicitCastExpr` mapped to `CabsEcast` whose `type_name` is the **fabricated** `TSpec_int` with no abstract declarator, instead of dropped — never the node's printed type, which would send the cut through the type parser and import-refuse on `size_t` or `<dependent type>` before the comparator is reached | `exprs-tu` at its comparator (`decls[0].func.body.statements[1].expr.callee: expression constructors differ`, never an `unresolvedType`), and `exprs-generic` (no `CabsEgcc_statement` with the expected last statement), `exprs-members` (the `!def_loaded` `if` is missing), `exprs-gnu-cond` (its operands are casts), `exprs-coverage` (naming `call`) | the five read rows, the eight decls rows, `predefined-value`, and all six refusal/twin rows — observed 19 passed, 5 failed, exit 1 |
| M | the selected association emitted as `CabsEgeneric` with every association | `exprs-generic`, and `exprs-coverage` (naming `_Generic`) | the other expr rows |
| N | a `->` member access emitted as `CabsEmemberof` | `exprs-members`, and `exprs-coverage` (naming its four constructs) | the other expr rows |
| O | `BinaryConditionalOperator` emitted as `CabsEcond` of the control and the first opaque child | `exprs-gnu-cond`, and `exprs-coverage` (naming `?:`) | the other expr rows |
| P | one coverage entry deleted from the table | `exprs-coverage`, naming the unclaimed construct | every expr row |
| Q | `RecoveryExpr` mapped to its first child instead of refused | `refuse-recovery` | `twin-recovery`, the other rows |
| R | `AtomicExpr` mapped instead of refused | `refuse-atomic` | `twin-atomic`, the other rows |
| S | the crafted unknown kind added to the table | `refuse-unknown` | `twin-unknown`, the other rows |
| T | `PredefinedExpr` emits the enclosing function's name instead of the child's text | `predefined-value` | the other expr rows |

K and L are observed reds on the current bytes; M, N, O, P, Q, R, S and T are the
cut set. Each cut is one line or one table entry in `ClangImport.lean`, and
each reaches the row from the harness's own action.

A cut that reds `exprs-coverage` in addition reds it because the coverage table
reports the failed row: the second red is the coverage relation working, not a
spill.

L's three extra reds are information about the rows' **breadth**, not a spill.
`exprs-generic`, `exprs-members` and `exprs-gnu-cond` each red at their own
assertion because the fabricated cast lands in their operands too, and each
reports its own failure — the generic's missing statement expression, the
members row's missing `if`, the `?:`'s cast operands. A row that had passed
there would have been insensitive to the wrapper drop in its own excerpt, which
is the property these rows exist to have; the four assertion-level reds are
therefore accepted as the control set, and the refusal rows and every S1/S2 row
stay green as the affirmative controls.

The subject's byte identity for this run: `ClangImport.lean` baseline
`0b21e6cd…`, cut `fff092fb…`, `ImportRun.lean` unchanged.

### CL8 — the corpus outcome and the derived expectation

Nineteen rows over the eighteen pinned units: one per unit and one that derives
what the per-unit rows must say.

**Actor.** A developer running `bash tests/frontend/clang-import/check.sh
--corpus --dumps DIR --source DIR --build DIR` on the Cloud worker.

**External boundary.** The process boundary of that command. The harness builds
both frontend modules, runs `lake env lean --run …/ImportRun.lean --corpus
…`, and the driver imports each unit from the dump directory. The rows are never
phrased as a call to `importUnit` or to the derivation helper.

**Inputs.**

| path | role |
| --- | --- |
| `<dumps>/ast/<unit>.ast.txt` | the eighteen text-AST dumps R0's pipeline produced |
| `<dumps>/layout/<unit>.layout.txt` | the matching record-layout dumps (bit widths) |
| `<dumps>/pp/<unit>.i` | the preprocessed text the dumps were made from; CL10's second word source |
| `c/Newuidmap/admission/closure.tsv` (read-only) | the unit list: `kind = tu`, eighteen rows |
| `tests/frontend/clang-import/census.tsv` | the pinned project census, 990 data rows, that the derivation reads |
| `ImportRun.lean`, `ClangImport.lean` | the rows and the subject |

**Observable outcome.** `PASS` on all nineteen rows, and `--corpus` alone totals
`56 passed, 0 failed`.

1. **`corpus-<unit>`** — one row per unit in `closure.tsv`. A unit that imports
   prints `ok`; a refused unit prints
   `<kind> <construct> <file>:<line>:<col>`. The observed run is **17 `ok` and 1
   refused**: `corpus-nss` prints
   `unsupportedNode RecoveryExpr …/lib/nss.c:41:71`. This row **reports and does
   not assert**: it carries no expectation to fail against, so a cut changes its
   printed text rather than failing it, and that change is evidence without being
   a red. The single expectation comparison in this group is `corpus-derived`
   (item 2), which also carries the coverage clause, so a unit absent from the
   report reds there rather than passing here.
2. **`corpus-derived`** — the derivation, from `census.tsv` and the refused-kind
   table, of what every `corpus-<unit>` row must say: a unit is expected to
   import exactly when no refused kind appears in its census row, and otherwise
   to be refused at the **first refused-kind node in document order of the
   projected forest**, whose construct and position the driver finds by parsing
   the dump itself rather than by asking the importer. The row asserts kind,
   construct and position equality for the refused units and `ok` for the rest,
   and prints the distribution (`17 ok, 1 refused`). A refused *type string* is
   not derivable from a kind census, so such a unit reds this row as
   `derived imports, observed unresolvedType …` — the grammar-gap signal, which
   the run reports; after the S4 fallback no corpus unit fires it, and the row's
   report says the signal is unexercised rather than that the grammar is
   complete.

**Focused command.** `bash tests/frontend/clang-import/check.sh --corpus
--dumps "$HOME/r0-build2/admission" --source "$HOME/shadow-src" --build
"$HOME/r0-build2"`, with `PYTHON` set to the worker's interpreter.

**Mock shape.** None: committed tables, generated dumps and the built library.
There is no clock, network, service or model.

**Non-vacuity.** No `corpus-<unit>` row carries an expectation, so none can fail
on these bytes: each prints the observed detail, and a cut changes that text as
evidence of the changed behavior. The group's only assertion is
`corpus-derived`, so every cut below reds that row or a `sig-<unit>` row — never
a per-unit reporting row.

| cut | edit | must red | controls |
| --- | --- | --- | --- |
| U | `RecoveryExpr` mapped to its first child instead of refused — the mapper accepts what the derivation says it may not. `nss` does **not** then import: it runs on and refuses at its next refused kind, `AtomicExpr` `…/lib/nss.c:61:5` | `corpus-derived` at its construct comparison (`nss: derived RecoveryExpr …41:71, observed unsupportedNode AtomicExpr …61:5`) and S3's `refuse-recovery` | every per-unit `corpus-<unit>` reporting row — `corpus-nss` *prints* that `AtomicExpr` refusal, a change of reported text and not a red, because that row carries no expectation — and every `census-*` row |
| U2 | the derivation's refused-kind set omits `RecoveryExpr`, so it still expects a refusal — at the next refused kind, `AtomicExpr` `…/nss.c:61:5` | `corpus-derived` only, at its construct comparison (`derived AtomicExpr …61:5, observed unsupportedNode RecoveryExpr …41:71`) | `corpus-nss`, which still prints the correct observed refusal, and every other row. Deriving `ok` would require omitting *both* refused kinds, which would no longer isolate `RecoveryExpr` |

### CL9 — the census cross-check

Nineteen rows: eighteen per-unit census rows and one that checks the independent
instrument against the pin.

**Actor, boundary and mock shape.** As CL8.

**Inputs.** `census.tsv` (990 data rows: 18 units × 55 kinds, 28,725 project
nodes, ASCII/LF); `ast-census.py` and its `--tsv` mode; the dumps; the reader's
`census` and `projectNodes`.

**Observable outcome.** `PASS` on all nineteen rows.

1. **`census-<unit>`** — the reader's per-unit, per-kind project census equals the
   unit's rows in `census.tsv`, and the unit's total equals the pin's. The
   reader's census counts only project-located nodes, so a kept loc-less type or
   association node is excluded (the rule CL2 binds).
2. **`census-reference`** — a fresh `ast-census.py --tsv` run over the same dumps
   equals `census.tsv`, reporting `18 units x 55 kinds, 28725 project nodes` and
   no differing unit or kind. The run **never rewrites** the pin, so the
   instrument's own change is visible as a red instead of being absorbed. Three
   relations stand: reader ↔ pin, script ↔ pin, therefore reader ↔ script.

**Independence of the two sides.** The instrument gained a `--tsv` output mode so
that one script can produce the pin and be re-read densely; its **default report
is unchanged** (563 lines, four sections), so the shape the 55-kind figure was
read from still exists. The comparison reads the *script's* output and never the
importer's, so neither side can confirm itself: `census-<unit>` is the reader
against a frozen table, `census-reference` is a second implementation against the
same frozen table.

**Focused command.** As CL8, with `PYTHON` set; a missing interpreter or a
missing dump is a `setup:` line and exit 2 before any row.

**Non-vacuity.**

| cut | edit | must red | controls |
| --- | --- | --- | --- |
| V | the reader's `census` counts every node, dropping the located rule | **seventeen** of the eighteen `census-<unit>` rows | `census-reference` (the script and the pin are both unchanged, so this row is the control that shows the two halves are independent), and `census-shadowlog`, whose kept forest holds no loc-less node of a counted kind: its whole-forest histogram therefore equals its located histogram and its pin still matches (62 project nodes, 13 kinds). A green row is the only outcome available to a unit without such a node, which is what makes the cut's coverage 17/18 rather than 18/18 — stated rather than assumed |
| X | `ast-census.py --tsv` counts a kind it should exclude (for example `TranslationUnitDecl`) | `census-reference` | the eighteen `census-<unit>` rows |

### CL10 — the signature rows

Eighteen rows, one per unit: what each unit imports must agree with the source
the dump was made from.

**Actor, boundary and mock shape.** As CL8.

**Inputs.** The dumps; `<dumps>/pp/<unit>.i`; `--source`; `ImportRun.lean`.

**Observable outcome.** `PASS` on all eighteen rows. The rows are the eighteen
`closure.tsv` units; the corpus has no `signature` or `admitted` unit, those
being the equivalence fixtures of CL11. A unit that imports first requires **at
least one** imported function definition, so an importing unit whose mapping
produces none fails rather than passing vacuously (`expected at least one
definition, found 0`). A unit the importer refuses — `nss` on this closure —
passes instead as `the unit is refused; it imports no definition`, so the row
states the refusal outcome rather than demanding a definition the unit cannot
have. Then, for each imported function definition whose presumed location is a
project file, the row asserts that the name occurs as an identifier word **in
the presumed file or in the unit's preprocessed text**, and reports which source
matched and how many definitions it checked (`sig-open`: 2 definitions, both
literal on their presumed lines; `sig-xgetpwnam`/`sig-xgetpwuid`: 5 definitions,
1 matched only in the preprocessed text, because `XFUNCTION_NAME` generates
those names). `open` is additionally checked on its presumed line: each imported
definition's name must occur on the line its presumed location names, not merely
somewhere in the file.

**Focused command.** As CL8. A missing `pp/<unit>.i` is a `setup:` line and exit
2, never a silent fall back to the file-only check.

**Non-vacuity.**

| cut | edit | must red | controls |
| --- | --- | --- | --- |
| Y | `importUnit` returns an empty `TUnit []` instead of the mapped declarations | every `sig-<unit>` (each at the at-least-one-definition guard) and `corpus-derived` | the seventeen `corpus-*` rows for units derived `ok`, `corpus-nss` (which prints `ok` without asserting), and every `census-*` row — the census does not depend on the mapper |
| W | the signature check reads only the presumed file (the preprocessed-text source removed) | `sig-xgetpwnam`, `sig-xgetpwuid` — 5 definitions, none matched in the file | the other sixteen `sig-<unit>` rows |
| W2 | the `open` row's presumed line is changed to a line that does not carry the name, leaving the file and preprocessed sources alone | `sig-open` at its on-the-presumed-line assertion — one `FAIL` line, `the definition samedev_openat is not on …/open.c:32`, because the check returns at the first failing definition and a single run cannot report a second | the other seventeen `sig-<unit>` rows, which do not take the stricter check |

### CL11 — equivalence with the hand parser

Three rows, one per committed equivalence fixture. Each runs the importer's
route and the repository's hand parser over the same input and compares what
`Translate` emits: the two `Program`s when both routes accept, or the two
refusals' kind, construct, file, line and column when both refuse.

**Actor.** A developer running `bash tests/frontend/clang-import/check.sh
--equivalence --dumps tests/frontend/clang-import/fixtures` on the Cloud worker
from the copied worktree root.

**External boundary.** The process boundary of

```sh
bash tests/frontend/clang-import/check.sh --equivalence \
  --dumps tests/frontend/clang-import/fixtures
```

The harness builds `Sealean.C.Frontend.ClangImport` and runs `lake env lean
--run tests/frontend/clang-import/ImportRun.lean --equivalence --dumps DIR`;
the driver imports `Parser`, `Translate` and `Program`, and reads each
fixture's committed `.i` text and committed dump. The rows are never phrased as
a call to `importUnit`, `parseUnit`, `translateUnit` or any other internal
function, and no row edits a fixture.

**Inputs.**

| path | role |
| --- | --- |
| `fixtures/eq-signature.ast.txt` | the dump of `tests/frontend/units/signature.c.i`, 28 lines, addresses normalized to `0x0`, presumed paths under `/src` |
| `fixtures/eq-admitted.ast.txt` | the dump of `fixtures/eq-admitted.c.i`, 311 lines; that fixture is `tests/frontend/units/admitted.c.i` with `0xFF` written `255` |
| `fixtures/eq-refused.ast.txt` | the dump of `fixtures/eq-refused.c.i`, 16 lines; that fixture is `# 1 "/src/eq-refused.c"` followed by `char c;` |
| `fixtures/eq-admitted.c.i`, `fixtures/eq-refused.c.i` | the parser route's text for those two rows; the signature row parses the inherited `tests/frontend/units/signature.c.i` |
| `fixtures/equivalence.manifest.tsv` | the dumps' own record: fixture, `.i` input, presumed name, the `clang -x c -std=gnu2x -fsyntax-only -Xclang -ast-dump` command, the marker and address normalization, and the line count; separate from `fixtures/manifest.tsv`, which `extract-excerpts.sh` rebuilds wholesale |
| `gen-dumps.sh` | the only producer of the three dumps: it rewrites the first cpp marker to the driver's presumed name, normalizes every space-prefixed heap address to `0x0`, writes the manifest atomically, and fails on an empty or machine-local dump |
| `ImportRun.lean` | the rows: `equivalenceFixtures`, `equivalenceRow`, `compareTranslateErrors`, `runEquivalence` |
| `Sealean/C/Frontend/ClangImport.lean` | the subject: `importUnit`, `functionShape`, `parseParams`, `varDeclarationOf` |
| `Sealean/C/Frontend/Parser.lean`, `Sealean/C/Frontend/Translate.lean` | read-only: the reference route and the translation comparison |

**Observable outcome.** The command exits 0, stdout carries `PASS
equivalence-signature`, `PASS equivalence-admitted` and `PASS
equivalence-refused`, and the run's total is `3 passed, 0 failed`. The
assertions, per row:

1. **Both accepted** (`signature`, `admitted`) — both routes import or parse and
   both `translateUnit` calls return a `Program`, and the two `Program`s are
   equal. The structure has `DecidableEq` and carries no locations, so this is
   exact program equality, not an isomorphism or a modulo-literal comparison. A
   difference prints `the two routes produced different programs`, with
   `, first differing function: <name>` when the function-name lists differ.
2. **Both refused** (`refused`) — both routes import or parse and both
   `translateUnit` calls refuse with the same kind, construct, file, line and
   column. The observed shared refusal is `unsupportedConstruct`,
   `Declaration_base`, `/src/eq-refused.c:1:6`, detail
   `file-scope object definition`. The parser route's error is the expected
   side, and a difference prints `kind: expected …, got …`,
   `construct: expected …, got …` or `position: expected …, got …`.
3. **Branch** — a branch mismatch is a row failure: an import or parse refusal
   where acceptance is expected (`<stem>: the import route refused …`,
   `<stem>: the parser route refused …`), both routes accepting a fixture that
   must refuse, or both refusing one that must accept. A parse-level refusal of
   `refused` cannot satisfy the row, because the comparison is between the two
   `translateUnit` refusals.

**The `(void)` fix this row pinned.** The first run on the committed bytes
failed `equivalence-signature`: `void f(void)` imported to `Params [] false`,
an unprototyped list, which `Translate` refuses (`unsupportedConstruct Params at
/src/signature.c:5:6`), while the hand parser emits the lone abstract-`void`
parameter that `paramsOf` accepts. `functionShape` now emits the printed
lone-`void` parameter list when the `ParmVarDecl` children are empty (`()`
still emits `Params []`, and non-empty children still supply the named
parameters), and `parseParams` keeps the lone `void` entry for the
printed-type/function-pointer path; `isVoidOnly` is the shared test. The four
shapes the two sites cover, checked against the built mapping, are
`void f(void) {}` and `void g(void);` → `Params [abs void]`, `void h();` →
`Params []`, and `typedef void (*p)(void);` keeping the parameter. The pre-fix
failure is this row's red, and the S1–S4 rows re-ran green on the fixed bytes
(`24 passed, 0 failed`).

**The recorded limit.** The text AST prints an integer literal's value and type
and no radix (`IntegerLiteral … 'int' 255`), so the importer emits the decimal
spelling and cannot reproduce the hand parser's `hexNum`. The admitted
equivalence input is therefore the committed decimal-only copy, and exact
`Program` equality is asserted on it. This is a representational limit of the
dump, not a mapping claim; the page states it.

**Focused command.** The command above, after `~/.elan/bin/lake build`. The
dumps and the `.i` texts are committed, so no clang, network, model, service or
`PYTHON` is involved.

**Mock shape.** None: committed text and the built library; no clock, network,
model, service or mutable global.

**Non-vacuity.**

| cut | edit | must red | controls |
| --- | --- | --- | --- |
| Z | in `varDeclarationOf`, the init-declarator's location becomes `CerbLocation.Loc.unknown` instead of `locOf n.loc` (`[InitDecl (locOf n.loc) decl init]` → `[InitDecl CerbLocation.Loc.unknown decl init]`) | `equivalence-refused` at its position comparison: `position: expected /src/eq-refused.c:1:6, got :0:0` | `equivalence-signature`, `equivalence-admitted` (a `Program` carries no locations, so their equality is unaffected), the S1–S4 union (`--read --decls --exprs --refusals`, green at `24 passed, 0 failed` on the S5 bytes), and every `--corpus` row — the test comparators ignore `InitDecl`/`TSpec` locations, the refusal rows assert import-level refusals, and the corpus only imports |

The cut is one line of `ClangImport.lean` (as of the S5 commit), reachable from
the row's own action (`varDeclarationOf` ← `mapVarDecl` ← `mapDecl` ←
`importUnit` ← the row ← `check.sh`) and deterministic: no clock, thread,
network or scheduler is involved. The pre-fix `(void)` failure is `equivalence-signature`'s own red on
the committed bytes and is the evidence for the importer fix; cut Z is the
evidence for `equivalence-refused`. Cut Z is run on a throwaway copy of the S5
commit with a distinct worktree basename, outside the repository.

### CL1 — the input and the trusted-frontend boundary

The importer's input is the Clang **text** AST of the gcc-preprocessed text,
paired with the record-layout dump, and Clang is trusted for exactly four
items. No row asserts these sentences directly: the page states them, the
`docs-page` row (CL12) checks that the page carries their vocabulary, and the
rows named below exercise the grammar each sentence describes. This section
states the claim the page makes and binds each part of it to that sentence and
those rows; it does not restate CL2–CL13 and must not contradict them.

**The input.** The page's §1 says the importer "turns the Clang text AST of the
pinned closure into the repository's vendored Cabs syntax", and its §3 dumps
"the gcc-preprocessed text of each linked unit" with `clang -x c -std=gnu2x
-fsyntax-only -Xclang -ast-dump`, paired with `-Xclang
-fdump-record-layouts-complete` for the record-layout dump. The reader's grammar
for the printed lines is fixed by CL2's `read-census` and
`read-location` and by CL3's three rows; the layout dump is consumed only where
a bitfield width is needed (`decls-tu`, CL5). The JSON route is refused: the
page's §2 says "The JSON dump is not used: its main-file nodes omit `file` and
`line`, and the text dump carries the presumed locations the mapping needs",
and every mode's inputs are text dumps and `.i` texts — no mode accepts, reads
or produces a JSON dump.

**The four trusted items.** The page's §2 trusts Clang for exactly four things,
each bound here to the row that fixes the grammar it names:

| trusted item | page sentence (§2) | rows |
| --- | --- | --- |
| the printed syntactic shape, one node per line, with each node's presumed file, line and column | "the printed syntactic shape of the tree it emits, one node per line, including each node's presumed file, line and column" | `read-census`, `read-location` (CL2); `read-boundary`, `read-invariant`, `read-association` (CL3) |
| the canonical type spelling used where a system typedef, `typeof` or `_Generic` is desugared | "the canonical type spelling printed beside a type string, used only where a system typedef, `typeof` or `_Generic` is desugared" | `type-system-typedef` (CL4); `typeof-operand` (CL13); `exprs-generic` (CL6) |
| the selected association of a `GenericSelectionExpr` | "the selected association of a `GenericSelectionExpr`, which Clang's type computation fixes" | `exprs-generic` (CL6), where only the selected association remains |
| the bit width of a bitfield member | "the bit width of a bitfield member, which only the record-layout dump prints" | `decls-tu` (CL5), whose `SDecl_bitfield` width comes from the layout excerpt |

**The re-derived list.** The page's §2 re-derives everything else, and the rows
show each item is mapped rather than imported:

| re-derived item | page sentence (§2) | rows |
| --- | --- | --- |
| every conversion; all 5,697 `ImplicitCastExpr` nodes are dropped, never imported as casts | "every conversion (all **5,697** `ImplicitCastExpr` nodes are dropped, never imported as casts)" | `exprs-tu` (CL6): its operands are the bare operands of their casts, and cut L shows that a fabricated cast reds the row; `census-*` count the kind's nodes without importing them (CL9) |
| array and function decay | "array and function decay" | the expression rows compare the operands as the source wrote them (CL6); no decay node appears in a compared tree |
| typing and `STy` | "typing and `STy`" | every row compares Cabs syntax and none consults a type or `STy` judgment (CL5, CL6) |
| constant folding | "constant folding" | `ConstantExpr` is a drop in the construct table, not a value source (CL7) |
| record layout beyond the bit width | "record layout beyond the bit width" | `decls-tu` reads the bit width and nothing else from the layout excerpt (CL5) |
| every fault rule | "every fault rule" | no mode or module computes a fault rule; the compared output is syntax (CL5, CL6) |
| no diagnostic, layout value beyond the bit width or folded constant imported as a fact | "No Clang diagnostic, layout value beyond the bit width, or folded constant is imported as a fact" | the refusal rows carry every unmapped form as an explicit refusal and never import a diagnostic (CL7) |

**What the claim is not.** It is not a claim that Clang's printed values are
true of the source beyond those four items, and it is not an admission or a
typing claim: the page's §10 says R1 admits nothing. Where the page and a row
in this file appear to disagree, the row's observable outcome is the one that
runs, and the disagreement is a defect in the page.

### CL12 — the page's required tokens

One row pins that the item page states the vocabulary the importer, the census
and the refusal list are described in. The row decides presence; the content
census at the end of this section is the checklist a reading judges placement
against.

**Actor.** A developer running `bash tests/frontend/clang-import/check.sh --docs`
from the repository root, or on the Cloud worker from the copied worktree root.

**External boundary.** The process boundary of

```sh
bash tests/frontend/clang-import/check.sh --docs
```

The harness builds the driver and runs `lake env lean --run
tests/frontend/clang-import/ImportRun.lean --docs`; the driver reads the two
text files, derives the token list and prints the row. The row is never phrased
as a call to `censusKinds`, `firstMissingToken` or any other internal function.

**Inputs.**

| path | role |
| --- | --- |
| `docs/planning/newuidmap-refinement-importer.md` | the page under test; its ten sections are the content census below |
| `tests/frontend/clang-import/census.tsv` | the frozen census: 990 data rows under its header; the row reads the distinct `kind` column in first-occurrence order and refuses any other header, or a line that is not three tab-separated fields, as a `setup:` line and exit 2 |
| `tests/frontend/clang-import/ImportRun.lean` | `runDocs`, `censusKinds`, `docsFixedTokens`, `containsToken`, `missingTokens` |
| `tests/frontend/clang-import/check.sh` | the `--docs` mode: no other inputs, no dumps, no `PYTHON` |

**The token list.** The row builds one de-duplicated list, the census kinds
first and the driver's fixed vocabulary after. From `census.tsv` it reads all
55 distinct kinds — `AllocSizeAttr` through `WhileStmt` — so a kind added to
the census becomes a required page token without a driver edit. From the
driver it takes the seven mode flags (`--read`, `--decls`, `--exprs`,
`--refusals`, `--corpus`, `--equivalence`, `--docs`); the import error kinds
`unresolvedType`, `unsupportedNode` and `malformedDump`; the refused and absent
node kinds `RecoveryExpr`, `AtomicExpr`, `OffsetOfExpr`, `GCCAsmStmt` and
`DesignatedInitExpr`; the disposition words `drop` and `refuse`; the R4
literals `CabsEgeneric`, `TSpec_typeof_expr`, `TSpec_typeof_type` and `R2/R4`;
the anchors `Sealean/C/Frontend/Translate.lean:392` and
`Sealean/C/Frontend/Translate.lean:944`; and the figure phrases `55 project
kinds`, `92 kinds`, `990`, `28,725 project nodes`, `18 units`, `17 ok` and
`1 refused`. Every token must occur as a substring of the page text.

**Observable outcome.** The command exits 0, stdout carries `PASS docs-page:
<n> tokens present` where `n` is the de-duplicated count (the row does not
assert a total), and the run's total is `1 passed, 0 failed`. A missing token
fails at the first absent one in list order: `FAIL docs-page: missing page
token: <token>` on stderr, total `0 passed, 1 failed`, exit 1. An unreadable
file, a `census.tsv` with the wrong header or a malformed row is `setup:` on
stderr and exit 2 before any row.

**The in-memory control.** After the presence check passes, the driver deletes
every occurrence of `TSpec_typeof_expr` from its in-memory copy of the page and
re-runs the same missing-token check on the mutated text. Exactly
`["TSpec_typeof_expr"]` must be reported, because presence is substring-based
and one deletion would leave another occurrence; anything else fails with `FAIL
docs-page: the in-memory deletion of TSpec_typeof_expr was not reported
missing`. The page on disk is never written. The control is the row's
non-vacuity: the detector that passed must find the token when it is removed
from the text it just passed on.

**Focused command.** `bash tests/frontend/clang-import/check.sh --docs`, after
`~/.elan/bin/lake build`. It needs Lean and the built driver only; no clang,
gcc, network, model, service or `PYTHON` is involved.

**Mock shape.** None: two checked-in text files and the built driver; no clock,
network, model, service or mutable global.

**Non-vacuity.**

| cut | edit | must red | controls |
| --- | --- | --- | --- |
| AA | in a throwaway copy of the worktree with a distinct basename, remove every occurrence of `RecoveryExpr` from the page | `docs-page` at its own missing-token assertion: `FAIL docs-page: missing page token: RecoveryExpr` | every other row of every mode, and the copy's page still carries every other token |

Cut AA reaches the row from the harness's own action (`check.sh` reads the
mutated page) and is deterministic: a text file, no clock, thread, network or
scheduler. It is run outside the repository, on a copy, so the committed page
is never edited by the cut.

**The content census.** The row establishes presence, nothing more. The page is
read against these ten sections, each for the claim it must carry:

1. **Scope and position** — R1, base `b3a4fc8`, the text AST of the
   gcc-preprocessed text, R0 §9, no admission and no typing.
2. **The trusted-frontend boundary** — the four trusted items, the re-derived
   list with 5,697 `ImplicitCastExpr` nodes dropped, the no-imported-fact
   sentence, and the refusal of the JSON route.
3. **The input and the dump grammar** — both Clang commands, 137,639 lines /
   10,852,430 bytes, largest and smallest units, `.fixed` skipped by name, one
   node per line, the prefix/kind/location/type grammar, the non-location angle
   tokens, capitalised kinds against the loc-less lowercase `case`, quote-aware
   type strings.
4. **The project/system filter** — both roots, the containment clause, the
   whole-subtree drop with its violation report, zero corpus violations,
   `generated/`, and 8 of 18 units printing a loc-less `case` block.
5. **The type convention** — the case table, one environment read before the
   filter, `cleanup_function`'s 12 occurrences, the `atomic_flag` fallback, the
   printed-expression operand grammar, `_Generic` as a node against `_Generic`
   in operand text, and 30 spellings across 9 units.
6. **The construct table** — all 55 project kinds with counts and dispositions,
   `ast-census.py` and the 92 whole-dump kinds, the five node-kind refusals,
   the five attribute drops, the five wrapper drops, `VAArgExpr` mapped but
   unexercised, the two R4 admission decisions fixed at the syntax layer
   (`PredefinedExpr` emitted as `CabsEstring` from its `StringLiteral` child and
   bound-checked, `RecoveryExpr` refused rather than mapped), and one
   printed-type convention: `(void)` is one abstract `void` parameter against
   `()` as an unprototyped list. Separately, a `union` definition maps to
   `TSpec_union` and is refused downstream at `Translate.lean:390`, unexercised
   because no pinned unit has a union definition.
7. **The refusal list and the interfaces** — `RecoveryExpr` 4 nodes and
   `AtomicExpr` 1 node, both only in `nss`, the type refusals, `malformedDump`,
   the interface table with its `Translate` anchors (including the stable
   struct-definition/anonymous-struct details, the pointer-depth detail, and
   the R4 admission of direct return calls and string call arguments), both R4
   interface statements, and the 17 ok / 1 refused distribution stated as not
   an importability claim.
8. **Tests** — the seven modes and their rows, the fixtures, the 56-row corpus,
   the derived expectation, the three independent instruments, the frozen
   `census.tsv`, and the 86-row union.
9. **Reproduction** — each committed input, each mode's command, the
   two-invocation gate, `gen-dumps.sh` and `extract-excerpts.sh`.
10. **Limits** — no admission or typing claim, one Clang version (21.1.8), one
    profile (`gnu2x`), one recording host, the reviewed equivalence snapshots,
    the decimal-spelling limit, that `--docs` checks presence only, and the
    note that the R1→R2 interface table tracks current `Translate` sites and
    names the R4 direct-return-call and string-call-argument admissions.

A token in the wrong section passes the row and fails this reading; that is why
the row is not offered as evidence of placement.

### CL14 — the item gate and the full union

The item gate is one remote invocation: the build, the axiom check, the parser
source gate and two harness invocations. The first invocation selects six modes
because one `--dumps` directory cannot name both the R0 corpus and the
committed fixtures; the second selects `--equivalence` over the fixtures.

**Command** (from the copied worktree root on the worker):

```sh
/home/gavin/.omp/run/sealean-newuidmap/remote-run3.sh n-r1c /tmp/wt-refinement-r1 500% 28G '
  ~/.elan/bin/lake build && bash tests/checks/axioms.sh && \
  bash tools/check_parser_source.sh --gate && \
  PYTHON=/nix/store/9qkpw9669q6w9nl6bmh2k35nq76i52nf-python3-3.13.18/bin/python3 \
    bash tests/frontend/clang-import/check.sh --read --decls --exprs --refusals \
      --corpus --docs --dumps "$HOME/r0-build2/admission" \
      --source "$HOME/shadow-src" --build "$HOME/r0-build2" && \
  bash tests/frontend/clang-import/check.sh --equivalence \
    --dumps tests/frontend/clang-import/fixtures
'
```

**Expected totals.** The first harness invocation prints `83 passed, 0 failed`
(26 read/decls/exprs/refusals + 56 corpus + 1 docs); the second prints `3
passed, 0 failed`; together they are the 86-row union (83 + 3). The gate
commands (`lake build`, `tests/checks/axioms.sh`,
`tools/check_parser_source.sh --gate`) exit 0, and the remote command as a whole
exits 0 exactly when every chained command does.

**Observed.** The documented command ran in one remote invocation on lane n-r1c
over the final worktree bytes and exited 0. `lake build` printed `Build
completed successfully (89 jobs).`; `bash tests/checks/axioms.sh` exited 0;
`bash tools/check_parser_source.sh --gate` printed `source gate OK` with C
revision `ca08baf444f2ae191521589d4be899881e9fdd440988ac7685944d6a9daa7b37`, and
its report carried `16 axiom reports within {propext, Classical.choice,
Quot.sound}`. The first harness invocation printed `83 passed, 0 failed`,
including `PASS docs-page: 83 tokens present`; the `--equivalence` invocation
printed `3 passed, 0 failed`; together they are the 86-row union (83 + 3). The
byte-identity `git diff --stat` command below, which now also names
`Sealean/C/Frontend/Translate.lean`, `Sealean/C/Frontend/Parser.lean` and
`Sealean/C/Frontend/Cabs.lean`, printed nothing when run locally.

**Byte identity.** On the worker or locally, read-only, this must print
nothing:

```sh
git diff --stat b3a4fc8 -- c/newuidmap/admission \
  docs/planning/newuidmap-refinement-admission.md \
  tests/frontend/check.sh tests/frontend/TranslateRun.lean \
  tests/frontend/frontend.contract.md tests/frontend/units \
  tests/frontend/refusal \
  Sealean/C/Frontend/Translate.lean Sealean/C/Frontend/Parser.lean \
  Sealean/C/Frontend/Cabs.lean
```

It shows that R0's page and tables and the existing frontend harness are
byte-identical to the base revision; only the owned paths move.

This file is test-only documentation. It gates nothing: `check.sh` does not read
it. It records the rows' contracts, including the behavior each row rules out,
rather than executing them.
