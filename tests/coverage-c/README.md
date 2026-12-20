# Coverage harness

`check.sh` builds the source and frontend modules, stages
`tests/parser/CabsDiff.lean`, and runs `CoverageRun.lean` in one of five row
groups. It writes only a temporary stage directory and `.lake`.

```sh
bash tests/coverage-c/check.sh            # every group
bash tests/coverage-c/check.sh --source
bash tests/coverage-c/check.sh --admit
bash tests/coverage-c/check.sh --cabs
bash tests/coverage-c/check.sh --controls
bash tests/coverage-c/check.sh --docs
```

Each row prints `PASS <row>` or `FAIL <row>: <detail>`; the run ends with
`N passed, M failed`. Exit status is 0 when every selected row passed, 1 on a
row failure and 2 on a usage or setup error.

## Groups and inputs

| group | input | what a row asserts |
| --- | --- | --- |
| `--source` | constructed `SExpr`/`SStmt` terms, one untyped `UFunc` for the `.assignOp` typing row, and the translated `units/admit-post-inc-value.c.i` and `units/admit-null-pointer-run.c.i` fixtures | typing through `checkExpr`/`checkProgram`/`inferProgram`, execution through `evalExpr`/`sRunFun`, and the named fault |
| `--admit` | `units/*.c.i` | `parseUnit` then `translateUnit`; the admit rows compare the whole `Program` to a literal (including null-pointer forms and the registered-field helper), the refusal rows pin the error kind and construct |
| `--cabs` | `tests/oracle/cabs/*.cabs.json` | `CabsDiff.parseJson` then `CabsDiff.tagCounts`, compared with the pinned histogram; three rows inspect decoded structure |
| `--controls` | constructed terms and the decoded fixture | the accepting and rejecting arms of a rule, plus one perturbed count |
| `--docs` | `docs/planning/c-coverage.md` | every recorded rule name and boundary word, with an in-memory deletion control |

`units/` holds one focused `.c.i` per admit and refusal row. A unit is
preprocessed text; the adapter and the harness read no `#include` and expand
no macro.

## Adding a row

1. Add the fixture under `units/` (adapter rows) or construct the term in
   `CoverageRun.lean` (source and control rows).
2. Add the row to the matching group in `CoverageRun.lean`, with a detail that
   names what disagreed.
3. Record the row, its observable and the mutation that must fail it in
   `coverage.contract.md` before treating it as a guard.
4. For a new fixture histogram, decode it with the coverage harness and pin the
   decoded counts, not a literal count over the JSON text.
5. Re-run the whole harness and update the measured total.

A row that cannot be made to fail under its named rule is vacuous; it is
reported as an unresolved boundary rather than dropped or weakened.

## Recipes

- Decode a fixture and print its histogram: build with
  `lake build Sealean.C.Frontend.Parser Sealean.C.Frontend.Translate`, stage
  `tests/parser/CabsDiff.lean` the way `check.sh` does, then run any Lean driver
  importing `CabsDiff` and call `CabsDiff.tagCounts` on the decoded unit.
- Re-pin the docs page: after editing `docs/planning/c-coverage.md`, re-run
  `wc -l -c` and `sha256sum` and update the COV5 pin in
  `coverage.contract.md`.
- The coverage rows are computed facts in the driver, not theorems over every
  input; the kernel's evidence is the named soundness and graph theorems
  checked by `tests/checks/axioms.sh`.
