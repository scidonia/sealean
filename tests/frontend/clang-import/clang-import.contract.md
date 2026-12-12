# Clang printed-AST import contract

Normative description of the rows `tests/frontend/clang-import/check.sh`
prints: what each row asserts and how it is named. It describes the reader's
observable outcomes, not how the reader is built. The file is test-only and is
not part of `lake build`.

Every row prints one `PASS <row>` line on stdout, or a `FAIL <row>: <detail>`
line on stderr, and the run ends with `N passed, M failed`. The harness exits
`0` when every selected row passed, `1` on a row failure and `2` on a usage,
setup or build error.

The harness has one mode. `--read` reads the two committed excerpts and runs the
four rows below; with no argument it runs `--read`; `--help` prints the usage and
exits 0; any other argument, or more than one argument after a mode, prints the
usage on stderr and exits 2 without building or running a row.

## Scope of this section

This section binds slice S1: the reader (`Sealean/C/Frontend/ClangAst.lean`), the
harness (`check.sh`), the driver (`ImportRun.lean`) and the two excerpts plus
their manifest. It states the input grammar as built, by exercising it.

CL2 and CL3 are pinned here. **CL1** — the input and trusted-frontend boundary as
a stated claim — is pinned with the page at slice S6, because S1 ships no
normative document beyond the reader's module comment; the rows here fix the
input grammar those words will describe, and CL1's statement must not contradict
them. Later slices append their own `### CL<n>` sections to this file.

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
| `tests/frontend/clang-import/fixtures/manifest.tsv` | the excerpt's provenance: unit `open`, selector `FunctionDecl samedev_openat`, line range, the substitution, and the excerpt's project-node count (4) |
| `tests/frontend/clang-import/extract-excerpts.sh` | the only producer of that excerpt; it selects the first top-level `samedev_openat` declaration, stops at the next line at the same or a shallower depth, and rewrites `$HOME/shadow-src` and `$HOME/r0-build2` to `/src` and `/build` |
| `tests/frontend/clang-import/ImportRun.lean` | the rows: `expectedCensus`, `readCensusRow`, `readLocationRow`, `onlyFunction`, `checkPositions` |
| `tests/frontend/clang-import/check.sh` | the harness: builds the reader, then runs the driver |
| `Sealean/C/Frontend/ClangAst.lean` | the subject under test (public `Pos`, `Node`, `Dump`, `ParseError`, `parseDump`, `census`, `projectNodes`, `Projection`, `DropViolation`, `subtree`) |

**Observable outcome.** The command exits 0, stdout contains `PASS read-census`
and `PASS read-location`, and the run's total line on stdout is
`4 passed, 0 failed`. The two rows' assertions, in order:

1. **`read-census`** — `census` of the filtered forest equals
   `[("FunctionDecl", 1), ("ParmVarDecl", 3)]`, in that order. The expected
   histogram is derived from the excerpt, not from the reader: the excerpt
   prints five implicit `TypedefDecl`s, their `BuiltinType`/`RecordType`/
   `Record`/`PointerType`/`ConstantArrayType` children, one `FunctionDecl` and
   three `ParmVarDecl`s, and exactly four of those nodes carry a location under
   `/src`, which is also the `project_nodes` column of the manifest. The row
   therefore asserts the filter (the five typedef subtrees are excluded), the
   kind rule (a kind is the capitalised word Clang prints) and the
   `TranslationUnitDecl` exclusion in one relation. A failure prints
   `census differs: expected …, got …` with both lists.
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
assertion, and the rows listed as controls must keep passing.

| cut | edit | row that must fail | controls that must pass |
| --- | --- | --- | --- |
| A | `ClangAst.lean` line 419: delete `&& k != "TranslationUnitDecl"` from `census`'s kind filter | `read-census` (`census differs: …` with `("TranslationUnitDecl", 1)` appended) | `read-location`, `read-boundary`, `read-invariant` |
| B | `ClangAst.lean` line 473: change `droppedRest + 1` to `droppedRest` in `filterChildren` | `read-boundary` (`no non-project subtree in the excerpt: the filter was not exercised`) | `read-census`, `read-location`, `read-invariant` |
| C | `ClangAst.lean` line 469: change `collectProject …` to `[]` in `filterChildren`'s dropped branch | `read-invariant` (`expected one dropped subtree with a project descendant, got 0`) | `read-census`, `read-location`, `read-boundary` |

Neutralizing the project test itself (`isProjectNode` returning `true`) is the
coarse form of cut B: it makes `read-boundary` fail at the same assertion and
also makes `read-census` fail, so it is a red for both rows rather than an
isolating cut, and it is not the cut used to establish either row on its own.

### CL3 — the filter's boundary and the drop invariant

The reader drops a non-project node with its subtree and reports every drop that
would have lost a project node. Two rows pin the two halves: the ordinary case
must show the filter was exercised and lost nothing, and the crafted case must
show the report firing.

**Actor.** A developer running the harness from the repository root.

**External boundary.** The same process boundary, the same command and the same
driver as CL2. The observables are the same four rows; this section binds the
two rows above that read `Projection.droppedSubtrees` and `Projection.violations`.

**Inputs.**

| path | role |
| --- | --- |
| `tests/frontend/clang-import/fixtures/open-decls.ast.txt` | as in CL2: five implicit typedef subtrees outside both roots, four project nodes, and no project node beneath a dropped one |
| `tests/frontend/clang-import/fixtures/nested-project.ast.txt` | crafted, not extracted: a `TranslationUnitDecl`, a `TypedefDecl` at `/usr/include/types.h:31:1` with a `FunctionDecl` child at `/src/lib/nested/nested.c:5:1` (own position `col:5`), so exactly one project node sits beneath a non-project node |
| `tests/frontend/clang-import/fixtures/manifest.tsv` | labels the second excerpt `crafted`, so a reader can always tell a recorded instance from an invented one |
| `Sealean/C/Frontend/ClangAst.lean` | `projectNodes`, `Projection`, `DropViolation` |
| `tests/frontend/clang-import/ImportRun.lean` | `readBoundaryRow`, `readInvariantRow`, `violationText` |

**Observable outcome.** Both rows pass, and the run's total is `4 passed, 0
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

**Focused command.** `bash tests/frontend/clang-import/check.sh --read`.

**Mock shape.** None, as in CL2.

**Non-vacuity.** Cuts B and C in CL2's table are this section's: cut B makes
`read-boundary` fail at its own guard, cut C makes `read-invariant` fail at its
own expectation, and each leaves the other's row passing, together with
`read-census` and `read-location`. The crafted excerpt is what makes
`read-invariant` falsifiable at all: on the committed excerpt the correct report
is empty, which no assertion of presence could distinguish from a detector that
never fires.

This file is test-only documentation. It gates nothing: `check.sh` does not read
it. It records the rows' contracts, including the behavior each row rules out,
rather than executing them.
