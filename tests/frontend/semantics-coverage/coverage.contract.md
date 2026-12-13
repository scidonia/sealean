# Semantics-coverage gate behaviour contract

The gate is `tests/frontend/semantics-coverage/run.sh`. This file states the
scenarios the gate's modes are held to: GC1 the dump-based replay, GC2 the
committed census, GC3 the record and axiom check. The modes are independent and
may be selected together; each selected mode reports its own `PASS mode <name>`
or `FAIL mode <name>` line.

### GC1 — the replay reproduces byte-identically

- **Actor.** A release engineer running the repository's gate from the
  repository root on the recording host.
- **Boundary.** The process boundary of `bash
  tests/frontend/semantics-coverage/run.sh --replay --dumps DIR --source DIR
  --build DIR`, with the recorded dumps as inputs. No Lean evaluation is
  stubbed: the gate builds `Sealean.C.Frontend.ClangImport` first and then
  invokes the admission gate
  (`tests/newuidmap/refinement/admission/run.sh`) twice with `--import
  --witness` over the same inputs.
- **Observable outcome.** Exit status 0 and a report carrying, in order,
  `PASS replay-deterministic`, `PASS replay-closure`, `PASS replay-init` and
  `PASS mode replay`. The determinism row requires both admission runs to exit
  0, requires their captured stdout to be `cmp`-equal, and requires the
  admission run's own `PASS import-deterministic` row. The closure row requires
  exactly 18 `PASS type ` rows; the init row requires exactly 19 `PASS init `
  rows; the mode row is reported only when the admission run also printed
  `PASS mode import` and `PASS mode witness`. An absent dumps, source or build
  directory is a `FAIL`, never a skip.
- **Expected failure (pre-item state).** At the base revision there is no
  `tests/frontend/semantics-coverage`, so on a fresh `git archive 408ed4a`
  extraction the same command fails at the shell with `bash:
  tests/frontend/semantics-coverage/run.sh: No such file or directory` and exit
  127. Classification: prerequisite-absence — the subject implementation is
  absent at the nominated revision — which `rule://scidonia-bdd-guide`
  classifies as prerequisite-blocked rather than a valid red or a scaffolding
  defect. The gate's discrimination is therefore evidenced by its own deletion
  control below, not by that exit code.
- **Deletion control.** `--replay --negative` copies the dump tree to a scratch
  directory, deletes one unit's AST dump (`commonio.ast.txt`, or the first
  `*.ast.txt` when it is absent) — the deletion is the perturbation — and runs
  the same replay against the copy. A nonzero result or a report differing from
  the passing run prints `REJECT negative-replay` followed by `PASS
  negative-replay`; a copy that reproduces the passing report prints `FAIL
  negative-replay: ...` and fails the mode.
- **Fixtures / scenario paths.**
  `tests/frontend/semantics-coverage/coverage.contract.md` (GC1);
  `tests/frontend/semantics-coverage/run.sh`; the recorded dumps under the
  `--dumps` root, the pinned `--source` tree and the configured `--build`
  directory.
- **Focused command (remote, from the repository root).**

```sh
bash tests/frontend/semantics-coverage/run.sh --replay \
  --dumps "$HOME/r0-build3/admission" --source "$HOME/shadow-src" \
  --build "$HOME/r0-build3"
```

  and `bash tests/frontend/semantics-coverage/run.sh --replay --negative
  --dumps "$HOME/r0-build3/admission" --source "$HOME/shadow-src" --build
  "$HOME/r0-build3"` for the deletion control.

### GC2 — the census has no silent residual

- **Actor.** A release engineer running the repository's gate from the
  repository root on a clean checkout.
- **Boundary.** `bash tests/frontend/semantics-coverage/run.sh --ladder`, with
  **no** `--dumps`, `--source` or `--build`: this mode reads only the committed
  inputs and is runnable on a fresh checkout. The ladder is checked against the
  committed C-level census and its own committed rendering; the replay's typed
  import rows are the admission gate's own `PASS type` rows, and the
  per-constructor kind-to-typed-spelling cross-check is not implemented in this
  item — it is recorded as a residual in the page's limits — so this scenario
  claims only the C-level census.
- **Observable outcome.** The ladder is compared with the committed census and
  with its own committed rendering, reported as one row per comparison:

  - `ladder-kinds` — the ladder's `kind` column and the census's distinct
    `kind` values are the same list, in the census's kind order, in both
    directions (no orphan, no omission);
  - `ladder-sums` — every ladder row's `units` and `occurrences` equal the sums
    of the census's `units` and `count` columns over that kind's rows;
  - `ladder-render` — the committed bytes of `ladder.tsv` equal the rendering of
    `Sealean.C.Source.Admission.ladder`, so the table and the Lean data cannot
    drift apart and an unknown disposition is a failure;
  - `ladder-nodup` — no kind appears twice;
  - `ladder-reason` — every row whose disposition is not `executed` carries a
    non-empty reason naming where the kind is resolved, dropped or refused;
  - `ladder-closes` — every `residual` row names the item that closes it.

  A passing row prints `PASS ladder-<row>`; a failing row prints
  `FAIL ladder-<row>: <detail>`, and a kind-specific failure names the kind.
  The last line is `PASS census residuals=<n>`, with the ladder's residual
  count, or `FAIL census residuals=<n>` when a row failed — never a bare pass.
- **Expected failure.** At the base revision the gate does not exist, so the
  same command fails at the shell with `bash:
  tests/frontend/semantics-coverage/run.sh: No such file or directory` and exit
  127. That is prerequisite-absence, not an assertion-level red; the
  comparisons' discrimination is the mutation controls below.
- **Mutation controls.** `--negative` runs two affirmative controls in the same
  invocation as the passing rows, so a comparison that never matched anything
  cannot pass.
  - The render control copies the committed ladder, flips one disposition on a
    row whose census count is nonzero (a row with a zero count when no nonzero
    row exists), and requires the committed-bytes comparison to reject the
    copy. It prints `REJECT negative-<kind>` and then `PASS negative-render`; a
    copy that still matched the rendering prints `FAIL negative-<kind>`.
  - The sums control copies `c/newuidmap/admission/constructs.tsv`, adds one to
    one kind's `count`, re-parses the copy through the gate's own census
    parser, and requires the sums comparison to return a detail naming that
    kind. It prints `REJECT negative-sums <kind>` and then `PASS negative-sums`;
    a comparison that returns nothing, or a detail naming another kind, prints
    `FAIL negative-sums: <detail>`.
- **Fixtures / scenario paths.** `tests/frontend/semantics-coverage/coverage.contract.md`
  (GC2); `tests/frontend/semantics-coverage/ladder.tsv`;
  `c/newuidmap/admission/constructs.tsv` (read-only).
- **Focused command.** `bash tests/frontend/semantics-coverage/run.sh --ladder`,
  and `bash tests/frontend/semantics-coverage/run.sh --ladder --negative` for
  the mutation control.

### GC3 — the record matches the delivered state

- **Actor.** The same engineer.
- **Boundary.** `bash tests/frontend/semantics-coverage/run.sh --docs`, a
  Lean-free check over the committed page, runnable without a build.
- **Observable outcome.** `docs/planning/newuidmap-semantics-coverage.md`
  exists and contains each required token, reported one row per token as
  `PASS docs-<token>`, followed by `PASS mode docs`. The page's prose is
  line-wrapped and a token may begin a sentence, so the check folds line breaks
  to spaces and matches each token as a fixed string, case-insensitively. A
  missing page prints `FAIL mode docs: page not found: ...`; a missing token
  prints `FAIL docs-<token>: token missing from ...` and fails the mode. The
  tokens:

  | token | what it fixes |
  | --- | --- |
  | `executor-refinement branch` | the route decision |
  | `IR is **retained**` | the IR is kept, not unified |
  | `--ladder`, `--replay`, `--docs`, `--axioms` | the four modes |
  | `PASS census residuals=1` | the ladder's residual count |
  | `row-faithful oracle` | the reconciliation's oracle premise |
  | `the observable is the returned value` | the refinement's observable |
  | `not equated` | the final heap is not claimed equal |
  | `externStep_post` | the reconciliation theorem |
  | `executorRefines_witness` | the predicate's inhabitation |

- **Axiom table.** The same mode pair's `--axioms` half builds `Coverage`,
  `Reconcile` and `Refinement` and elaborates
  `tests/frontend/semantics-coverage/AxiomCheck.lean`. It requires exactly one
  `#print axioms` report per declaration below, no axiom outside
  `{propext, Classical.choice, Quot.sound}`, and no `sorryAx`:

  | declaration |
  | --- |
  | `ladder_length` |
  | `ladder_nodup` |
  | `ladder_covers` |
  | `ladder_no_orphan` |
  | `ladder_reasoned` |
  | `ladder_no_unowned_residual` |
  | `errnoOfCode_errnoCodeOf` |
  | `readErrno_writeErrno` |
  | `externStep_post` |
  | `externStep_malloc_reconciled` |
  | `executorRefines_witness` |

  `ExecutorRefines` is a definition, not a theorem, and is not censused.
- **Expected failure.** At the base revision neither the page nor the gate
  exists, so the mode cannot run; that is prerequisite-absence, not an
  assertion-level red. Once the page lands, an omitted token is the mode's own
  failure row.
- **Fixtures / scenario paths.**
  `tests/frontend/semantics-coverage/coverage.contract.md` (GC3);
  `docs/planning/newuidmap-semantics-coverage.md`;
  `tests/frontend/semantics-coverage/AxiomCheck.lean`; the three theorem
  modules.
- **Focused command.**
  `bash tests/frontend/semantics-coverage/run.sh --docs`, and
  `bash tests/frontend/semantics-coverage/run.sh --axioms` for the census.
