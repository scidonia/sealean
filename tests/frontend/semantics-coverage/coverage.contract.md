# Semantics-coverage gate behaviour contract

The gate is `tests/frontend/semantics-coverage/run.sh`. This file states the
scenario the ladder mode is held to. GC1 (the dump-based replay) and GC3 (the
page check) are the gate's other modes and are delivered with those modes; the
ladder mode below does not depend on them, and `run.sh` refuses `--replay` and
`--docs` until they exist.

### GC2 — the census has no silent residual

- **Actor.** A release engineer running the repository's gate from the
  repository root on a clean checkout.
- **Boundary.** `bash tests/frontend/semantics-coverage/run.sh --ladder`, with
  **no** `--dumps`, `--source` or `--build`: this mode reads only the committed
  inputs and is runnable on a fresh checkout. The typed-census cross-check is
  not here; it is the replay mode's second comparison.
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
