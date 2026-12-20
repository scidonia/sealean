# newuidmap C-semantics bridge: execution of the admitted closure

This page records S1 of [ROADMAP.newuidmap-semantics.md](ROADMAP.newuidmap-semantics.md):
the route that gives the whole admitted link closure an execution on the
toolkit's C side, the coverage ladder that dispositions every construct the
closure uses, the executor's reconciliation with the frozen extern rows, the
executor-refinement predicate and its inhabitation, and the deterministic gate
that reproduces the whole-closure execution. S0's reference decision is
[newuidmap-semantics.md](newuidmap-semantics.md); the admission of the closure
is [newuidmap-refinement-admission.md](newuidmap-refinement-admission.md) §14;
the delivered refinement is [newuidmap.md](../newuidmap.md) §13–§19.

The item's outcome is stated in two branches: the source frontend and semantics
cover the admitted constructs, **or** the admission executor is proved a
refinement of the semantics. S1 takes the second branch and stops at a named
ladder rather than claiming the whole-closure simulation. §1 states the route,
§2 what executes, §3 the coverage ladder, §4 the extern reconciliation, §5 the
refinement predicate, §6 the gate, §7 the unsupported and off-profile surface,
§8 the limits and residuals, and §9 the checks and kernel receipt.

## 1. Route: the executor-refinement branch, IR retained

The reference execution is the C source relation: `SStep`, `SRunN`, `SHaltsTo`,
`SDiverges` and `initState` over `SExpr`/`SStmt`/`SFunc`/`Program`
(`Sealean/C/Source/Exec.lean:814`, :1076, :1089, :1099, :1106), as S0 fixed it.
The admission executor `runProgram` (`Sealean/C/Source/Admission/Exec.lean:684`)
over the admitted typed IR is the executable. The IR is **retained**: not
retired, not unified, and not proved equivalent by a translation.

The mechanisms are visible in the tree. The IR carries `TExpr.generic`
(`Admission/IR.lean:69`) and `TExpr.stmtExpr` (`:105`) with checker rules
(`Admission/Check.lean:702-707`, :844), while `SExpr`/`SStmt` have neither
constructor. The source language can *encode* several missing forms through
`SStmt.declCell` (`Syntax.lean:402`), `SLValue.index` (`:363`) and hoisting, so
the asymmetry is in the frontend, not in raw expressiveness. `runProgram` is a
`WState`/compiled-instruction/fuel evaluator with an `ExternOracle`
(`Admission/Exec.lean:437-700`); `Exec.lean` is relation-only and defines no
step function. Unifying the two would mean re-deriving the source frontend for
the closure *and* retiring the fuel evaluator, with no coverage the refinement
branch does not already give.

The cost is named. The source frontend still cannot emit the closure, so S2–S5
state their bridges against the executor's IR execution (or the source
sub-surface the frontend does emit). The source relation still has no errno
channel (`SState` at `Exec.lean:791`; `memOfWorld` at `ExternStep.lean:33`), so
an observable that needs `errno` cannot be stated over `SStep` until the
`SState` shape changes. The decision reopens if `SState` gains an errno channel
or another world-preserving projection, or if S2–S5 find an observable the
executor's `(WState × Val)` cannot carry.

## 2. What executes

The admission executor executes the whole admitted link closure's terms. Over
the recorded dumps, every one of the eighteen units of
`c/newuidmap/admission/closure.tsv` is imported from its Clang AST, typed by
`Admission/Check.lean`, composed into the executor's link-time tables from the
typed units (`ExecCtx.ofUnits`; the pinned list is `closureUnits`,
`Admission/Link.lean:350`, with `closureUnits_length = 18`), and initialised by
`Admission/Init.lean` (`initializeProgram`, `:139`). The initialisation reserves
the errno cell, interns the strings, allocates the globals and runs the static
initialisers. The gate's replay pins the closure's import, typing, link-time
tables and initialisation (it does not invoke the admission gate's `--closure`
link rows), and the admission gate's construct
witnesses exercise the executor's rules on *hand-built* admitted terms; the
witnesses are not the closure's own function bodies. Executing each unit's body
on inputs is the flow item's workload (S6); this item establishes the executor
over the closure's terms and its initialisation, not a `main` run (see §8).

The execution of a typed function is `runProgram`/`runUnit`/`runDef`
(`Admission/Exec.lean:684`, :691, :676); a statement is `execStmt` (`:660`)
over the compiled instruction machine (`compileStmt` :106, `machineAt` :641).
The executor's construct surface is cited by the ladder: every admitted
`TExpr`/`TStmt` constructor (`Admission/IR.lean:61-131`) has a rule in
`Admission/Eval.lean` or `Admission/Exec.lean`; the closure's typed units carry
per-constructor counts (`TypedUnit.exprCounts`/`stmtCounts`,
`Admission/IR.lean:190-196`) that the admission gate prints. The ladder's
per-kind checks use the committed C-level census; the per-constructor
kind-to-typed-spelling cross-check is a recorded residual (§8).

## 3. The coverage ladder

`tests/frontend/semantics-coverage/ladder.tsv` has one row for each of the 27
distinct `kind` values of the committed construct census
`c/newuidmap/admission/constructs.tsv`, in the census's kind order. A row's
`units` and `occurrences` are the sums of the census's `units` and `count`
columns over that kind; the gate re-derives them from the committed table and
requires the byte rendering of `Sealean.C.Source.Admission.Coverage.ladder`
(`Sealean/C/Source/Admission/Coverage.lean`) to equal the committed file.

The disposition vocabulary is fixed:

| disposition | meaning |
| --- | --- |
| `executed` | the closure's typed units contain the kind and the executor rule handles it (a kind resolved before typing, such as a qualifier or an attribute, is `executed` with a reason and no executor node) |
| `witnessed` | an executor rule exists and a driver row exercises it even when the closure's own units do not reach it |
| `frontend-gap` | the source term language has the rule or an encoding, but the source frontend never emits it; not an S1 obligation on this branch |
| `off-profile` | the declared profile excludes it; the reason is the admission scope row |
| `residual` | named, with the item that closes it; never silent |

The committed dispositions are 11 `executed`, 15 `frontend-gap` and one
`residual` (`atomic-expr`, closed by the extern-contract item and the nss atomic
shim). The ladder's kernel checks (`Coverage.lean`) are `ladder_length`,
`ladder_nodup`, `ladder_covers`, `ladder_no_orphan`, `ladder_reasoned` and
`ladder_no_unowned_residual`; the gate adds the file comparison and the two
census sums (`--ladder`).

The fifteen `frontend-gap` kinds are the source layer's measured boundary, not
an omission: `bitfield`, `break`, `compound-literal`, `continue`, `enum`,
`enum-constant`, `function-pointer`, `generic-selection`, `goto`, `label`,
`member-dot`, `stmt-expr`, `struct-def`, `switch` and `varargs-fn`. Each row's
`reason` names the source constructor that is absent and the anchor of the
refusal or encoding. They are the input to a frontend item or to a reopening of
§1's decision; this item does not silently drop them.

## 4. The executor extern reconciliation

S0 measured the source transition's disagreement with the frozen rows: the
`SStep` extern rule dispatches to `externExec` (`Exec.lean:141`), whose only
entry is `memcpy`, returning `.undef` where the row's post names the
destination pointer, and whose projection drops errno. The executor does not
use that dispatch for a registered spelling: `Admission.Exec.externStep`
(`Admission/Exec.lean:404`) reads the reserved errno cell, dispatches the
frozen row through the oracle, and writes the world's errno back into the cell.
`Sealean/C/Source/Admission/Reconcile.lean` proves the reconciliation at that
layer.

`externStep_post` states: for a registered spelling (`rowOf? name = some r`),
with the signature resolved, the C argument list adapted, the errno cell
readable, the row's precondition holding at the executor's projected world
(`{ st.world with mem := st.obj.mem, errno := e0 }`), and a **row-faithful
oracle** (a pair satisfying the row's post for every call whose precondition
holds), a successful step yields a world and value for which the row's post
holds, installs exactly that world's process fields into the state, and leaves
the errno cell reading the world's errno:

```lean
∃ w', o w0 name (adaptArgs name vs') = some (w', v) ∧
  r.contract.post w0 (adaptArgs name vs') w' v ∧
  st'.world = { w' with mem := st'.obj.mem } ∧
  readErrno st'.obj.mem = .ok w'.errno
```

The post is stated at the oracle's world, not at `st'.world`: `writeErrno`
rewrites the reserved cell, so the installed state's heap differs from `w'.mem`
at that cell. The theorem therefore does not claim a transfer that would be
false for a row whose post inspected block `2 ^ 20`; it claims exactly what the
executor preserves — the row post at the world the oracle returned, the state's
process fields equal to it, and the cell carrying its errno.

The errno half is the helper `readErrno_writeErrno`: a successful `writeErrno`
is followed by `readErrno obj'.mem = .ok e`, via the object-model
`storeScalar_load_canonical` (`Sealean/Core/ObjMem.lean:735`) and
`errnoOfCode_errnoCodeOf` (the 24 codes have distinct numbers,
`Sealean/Semantics/ExternWorld.lean:196-231`). The concrete instance is
`externStep_malloc_reconciled`: the `malloc` row
(`Sealean/Semantics/ExternFd.lean:2205`), signature `.size → .ptr .void`
(`Typing.lean:422`), and a hand-built oracle answering the allocation at the
initialised heap, whose post is `allocPost_mallocMem` (`Reconcile.lean`). The
literal `malloc_witness` pair is at `Mem.empty` with next identity 1 and cannot
satisfy `allocPost` at the errno-state heap (next identity `2 ^ 20 + 1`).

The source layer's own gap is unchanged and explicit: `externExec` is not
claimed to refine the row, `memOfWorld_errno_blind` (S0) stays true, and the
`SStep` dispatch keeps its measured gap. The reconciliation is where the code
actually reconciles.

## 5. The refinement predicate and its inhabitation

`Sealean/C/Source/Admission/Refinement.lean` fixes the proposition the item's
second branch means at this layer:

```lean
def ExecutorRefines (ctx : ExecCtx) (o : ExternOracle) (entry : String)
    (fuel : Nat) (st : WState) (p : Program) (args : List Val) : Prop :=
  ∀ st' v, runProgram ctx o entry fuel st args = .ok (st', v) →
    ∃ r : SourceResult,
      CReturns p entry args st.obj.mem r ∧
        AllMaximalSourceRunsReturn p entry args st.obj.mem r ∧
          r.v = v
```

The predicate uses S0's source contract: `CReturns` together with
`AllMaximalSourceRunsReturn` (`Sealean/C/Source/SourceRun.lean:27`, :40), so the
source half carries existence, terminal uniqueness, fault freedom and no
divergence. A successful executor run is matched by a source run that returns
the same value; a fault or a divergence is an observable difference, not an
alternative run. Fuel exhaustion is an explicit non-result: `runProgram =
.error …` is never mapped to an equality, and no fuel-sufficient premise enters
the statement.

**The observable is the returned value; the final heap is not equated.** The
executor's heap is a distinct block space (frame blocks, the reserved errno
cell at `2 ^ 20`, interned string blocks, function-address blocks at `2 ^ 21`),
and no block-mapping relation between `WState.obj.mem` and the source `Mem`
exists or is claimed here. The heap-level observable is the flow bridge's
(S6), whose observable is the model's `write_full` `Step`; it is recorded as a
residual in §8.

`executorRefines_witness` inhabits the predicate with a concrete admitted term,
`uint64_t seven(void) { return 7; }`: the executor run returns `.int 7` and the
source run of the same program returns `.int 7`, so the predicate is not
vacuous. The executor half is a kernel-reduced computation at a small fuel; the
source half is the one-step `SHaltsTo` composition and the specialised
`seven_step_ret_outcome` / `seven_halts_ret_outcome` helpers
(`Refinement.lean:143-181`), which restate the terminal-uniqueness and
no-divergence consequences for this witness state.

## 6. The deterministic gate

The gate is `tests/frontend/semantics-coverage/run.sh`. Its modes:

- `--ladder` (no dumps, no pinned tree): builds `Coverage.lean`, runs
  `CoverageRun.lean` over the committed census and ladder, and requires the six
  checks and the final `PASS census residuals=1`; `--negative` adds the render
  and census-sums mutation controls.
- `--replay --dumps DIR --source DIR --build DIR`: runs the admission gate's
  import, typing, link-time tables, initialisation and hand-built construct
  witnesses twice over the recorded dumps and requires byte-identical output,
  the eighteen `PASS type`
  and `PASS init` rows, and the deterministic-import row. The typed import rows
  and the initialisation rows are the closure's; the construct witnesses are
  the admission gate's own terms, not the closure's bodies.
- `--docs`: requires this page's route, mode, residual-count, reconciliation
  and heap-limit wording; the axiom table is the `--axioms` mode's.
- `--axioms`: the kernel census over the new theorems.

The determinism criterion is not "the report looks right": the gate compares
two invocations byte for byte and fails on any difference. Absent dumps are a
`FAIL`, never a skip. The base revision has no gate directory, so the
pre-item-state run is a prerequisite-absence (the script is absent), not an
assertion-level red; the negative controls supply the discrimination evidence.
The GC1–GC3 scenarios are `coverage.contract.md`.

The observed rows on the recording worker (`$HOME/r0-build3` for the dumps and
the configured build, `$HOME/shadow-src` for the pinned tree), all exit 0:

```text
$ bash tests/frontend/semantics-coverage/run.sh --ladder --negative
PASS ladder-kinds
PASS ladder-sums
PASS ladder-render
PASS ladder-nodup
PASS ladder-reason
PASS ladder-closes
REJECT negative-atomic-expr
PASS negative-render
REJECT negative-sums atomic-expr
PASS negative-sums
PASS census residuals=1
PASS mode ladder

$ bash tests/frontend/semantics-coverage/run.sh --replay \
    --dumps "$HOME/r0-build3/admission" --source "$HOME/shadow-src" \
    --build "$HOME/r0-build3"
PASS replay-deterministic
PASS replay-closure
PASS replay-init
PASS mode replay

$ bash tests/frontend/semantics-coverage/run.sh --docs
PASS docs-not equated
PASS docs-externStep_post
PASS docs-executorRefines_witness
PASS mode docs

$ bash tests/frontend/semantics-coverage/run.sh --axioms
PASS axioms
PASS mode axioms
```

The replay row's own inputs are the admission gate's `--import --witness` runs:
eighteen `PASS type` rows, nineteen `PASS init` rows (the eighteen units and the
program), `PASS import-deterministic`, and the two `PASS mode` rows, captured
twice and compared. `--docs` prints one row per required token; the three shown
are the lines whose tokens are unique to this record's new claims (the mode,
route, count and heap tokens also pass). `--replay --negative` deletes one AST
dump from a copy and observes `REJECT negative-replay` / `PASS negative-replay`.

## 7. Unsupported and off-profile

The construct surface is §3's ladder: eleven kinds execute, fifteen are the
source frontend's measured gap, one is a residual with a closing owner. The
extern surface is the admission study's `c/newuidmap/admission/unsupported.tsv`
and `scope.tsv`: the off-profile units and the extern rows the profile excludes
keep their R4 reasons; the closure's external calls are the frozen inventory's
rows, reconciled at the executor by §4. The empty-list branch is not claimed;
the list is explicit.

## 8. Limits and residuals

| residual | why | owner |
| --- | --- | --- |
| whole-closure executor→`SStep` simulation | `SState` has no world/errno and no block-mapping relation exists between the two heaps; stating it would be a fabricated claim | the successor of this item |
| heap-level refinement observable | needs the block-mapping story | S6 |
| source-layer errno (`strtou`'s `ERANGE` read) | adding errno to `SState` breaks the helper closure; the executor's cell is the observed channel | the item that reopens §1 |
| source frontend lowerings (the fifteen `frontend-gap` kinds) | not needed on this branch: the closure is imported, not translated | a frontend item, or the unification branch |
| `strtoumax`/`strtoimax` at base 0 | the pinned call is base 0 while the frozen row is base 10 | the extern-contract item |
| executing the closure's own function bodies | the replay pins import, typing, link-time tables and initialisation and the admission gate's hand-built construct witnesses; the units' bodies are not invoked | S6 |
| per-constructor kind→typed-spelling census cross-check | the ladder's dispositions rest on the committed C-level census and the admission gate's typed import rows; the mapping check is not implemented | a coverage follow-up |
| `main` with argv and `/etc/subuid` | R6's pilot flow (admission page §14.11) | S6 |
| IR retirement/unification | rejected by §1 | — |

Nothing in this page claims a compiler, binary, ABI, linker or machine-code
correspondence, a kernel application of a mapping, the NSS plugin, live
`commonio` equality, or the numeric-login-name correspondence.

## 9. Checks and kernel receipt

The ladder gate is `bash tests/frontend/semantics-coverage/run.sh --ladder`
(and `--ladder --negative`); the replay is
`bash tests/frontend/semantics-coverage/run.sh --replay --dumps DIR --source
DIR --build DIR`; the record is `--docs`; the axiom census is `--axioms`. The
repository gate is the standard one:

```sh
~/.elan/bin/lake build && bash tests/checks/axioms.sh && \
  bash tools/check_parser_source.sh --gate
```

The new theorem modules and their axiom reports:

| declaration | axioms |
| --- | --- |
| `ladder_length` | none |
| `ladder_nodup` | none |
| `ladder_covers` | `propext` |
| `ladder_no_orphan` | `propext` |
| `ladder_reasoned` | `propext` |
| `ladder_no_unowned_residual` | none |
| `errnoOfCode_errnoCodeOf` | none |
| `readErrno_writeErrno` | `propext`, `Classical.choice`, `Quot.sound` |
| `externStep_post` | `propext`, `Classical.choice`, `Quot.sound` |
| `externStep_malloc_reconciled` | `propext`, `Classical.choice`, `Quot.sound` |
| `executorRefines_witness` | `propext`, `Classical.choice`, `Quot.sound` |

`ExecutorRefines` is a definition; its `#print axioms` report names the same
allowed set through the executor's well-founded machine definition, and the
axiom census deliberately lists `executorRefines_witness` rather than the
definition. Every report is inside the repository's allowed set
(`propext`, `Classical.choice`, `Quot.sound`), and no module carries `sorryAx`,
`sorry`, an `axiom` declaration, or `native_decide`.

The receipts are produced on the worker from a fresh whole-module build:
`lake build --verbose` writes the log, the module's `.trace` is copied as
`module.olean.trace`, `lake env lean <module>` writes the assumption report, and
the run's proof-receipt tool (`omp-proof receipt` with the absolute module file
and the evidence directory) binds the source digest, target, toolchain, import
closure and the assumption rows; the tool's `axioms` operation replays the
census and reports an empty `excess` list for every row. All three receipts are
`provenance.kind = fresh`, `status = completed`:

| module | source sha256 | receipt | trace sha256 | build log sha256 | jobs |
| --- | --- | --- | --- | --- | --- |
| `Coverage.lean` | `339f6674…` | `evidence-s1/coverage2/coverage/proof-receipt.json` (`3c6eb004…`) | `ea4652b2…` | `7ddcd051…` | 14 |
| `Reconcile.lean` | `3e96430d…` | `evidence-s1/reconcile/reconcile/proof-receipt.json` (`51cc1411…`) | `b7c9b575…` | `6fc61aa6…` | 34 |
| `Refinement.lean` | `06244f3c…` | `evidence-s1/refinement/refinement/proof-receipt.json` (`b5932102…`) | `4415abc2…` | `f5aa0fa3…` | 64 |

The source digests are the committed module bytes. The evidence root is the
run's external `evidence-s1` directory (`run/sealean-newuidmap/evidence-s1`
under the session's run root); a rebuild after any edit invalidates the receipt
it belongs to.
