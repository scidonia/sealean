# Evaluation: replay harness, freeze baseline and controlled comparison pilot

`docs/planning/views/evaluation.md` is the G5 evaluation record for the frozen
comparison package under `experiments/compare/`. It reports the outputs of the
replay harness ([`replay.sh`](../../../experiments/compare/scripts/replay.sh)),
the controlled-trial harness
([`trial.sh`](../../../experiments/compare/scripts/trial.sh)) and the committed
environment and pilot records under `experiments/compare/results/`. It consumes
the shared foundation and differential harness of S1–S3
([the shared statements page](statements.md),
[the differential harness page](differential.md),
[the comparison package page](package.md)), the CTT arm CT1–CT5, the Iris/ReLoC
arm IR1–IR7 ([the theory contract](iris-reloc-contract.md)), and the
correspondence, counterexample and type-check layer X1
([the correspondence page](correspondence.md)). The item is EV1 of the
[comparison roadmap](../ROADMAP.md), and the page follows the
[handoff review](../views-handoff-review.md), including its correction that
equal cost is not a success condition.

## 1. Purpose, scope and trust boundaries

- **Verification only.** The harness verifies the frozen package, re-elaborates
  its shared C bindings, audits imports, theorem types and axioms, and validates
  the controlled-trial records. It adds no Lean module, C fixture, shared
  statement or edit to the arms, the X1 modules, the existing comparison
  scripts, the fixtures, or the root and package build files. The freeze check
  and baseline hashes read committed bytes; replay elaboration refreshes
  build artifacts under `experiments/compare/.lake`, normal modes otherwise
  write only temporary files, and `replay.sh --record-baseline DIR` writes
  `freeze-manifest.tsv` and `theorem-types.tsv` only into the caller-supplied
  `DIR`.
- **No compiler, lowering, LLVM, ABI, runtime or performance claim.** Compiled
  execution by external `gcc` and `clang` is a separate boundary, as on
  [the differential harness page](differential.md) and
  [the shared statements page](statements.md). The harness consumes the frozen
  source semantics, statements and kernel-checked theorems unchanged.
- **Cost equality is an observed finding and never a required outcome.** A cost
  difference is a valid result. No winner is announced: the retrospective pilot
  has zero protocol-conformant pairs (section 5).
- **Trust boundaries.** Normal script modes print one JSON object with
  `schema: 1`; toolchain and package pins are checked before verification work;
  git metadata is optional for the replay verdict, and its commit-order check
  reports `skipped` with reason `git metadata absent` when metadata is absent.
  The trial harness does not invoke models: it validates committed rows,
  protocol fixtures and allowed-file policies over temporary copies.

## 2. Replay harness (`replay.sh`)

The replay harness is
[`experiments/compare/scripts/replay.sh`](../../../experiments/compare/scripts/replay.sh).
Its modes are `--run` (default), `--negative`, `--record-baseline DIR` and
`--help`. Normal modes print exactly one JSON object on stdout with
`schema: 1`, `script: "replay"`, `mode`, `verdict` (`pass` or `fail`), the
seven sections `versions`, `freeze`, `c_bindings`, `import_audit`,
`theorem_types`, `controls` and `axiom_audit`, and a `checks` map with one entry
per section. The script exits 0 when the verdict is `pass`, 1 on any failed
check, and 2 on a usage or setup error. `--help` exits 0 with usage text.

### Versions and package pins

The `versions` section checks both the package and root toolchain declarations
against `leanprover/lean4:v4.35.0` and records the observed toolchain lines
`Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit
eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)` and
`Lake version 5.0.0-src+eb6cafb (Lean version 4.35.0)`. It verifies the package
pins against the committed manifest and materialized checkouts: `iris`
`9a4ae0df7ea421267d6cbed9496a3845dd14e1e1` (tag `v4.35.0`, subdirectory
`Iris`), `Qq` `dce0ad79c486cb1fb504af04f953c3466b0c6db8` and `batteries`
`66e469188fe07963e5cf666c7d4433f45b8131c5`. The package manifest sha256 is
`7b9152767949da1def576c5bab7cf5c438e0eead18e032402cf874fd4ca48135`; the root
manifest sha256 is `ef8c11aea8bcc8d8ebaa2c21a37eff892d0846635d5e816efe5470c58d3c13c6`,
with `root_manifest_packages: 0` and `root_lakefile_requires: 0`. A pin or
toolchain mismatch fails the verdict; absent package materialization is an
exit-2 setup error naming the probe build command.

### Clean C-binding re-elaboration

The `c_bindings` section removes the compiled artifacts of the four shared
source-binding modules (`Compare.Shared.SourceBinding`,
`Compare.Shared.Workloads`, `Compare.Shared.Coverage`,
`Compare.Shared.Differential`) and re-elaborates them on the pinned toolchain.
The observed run removed 32 stale artifacts and performed 13 rebuild jobs for
those four modules. Both W2 concatenation checks are true (`w2_shift.c` is
`shift_impl.c` followed by `client.c`; `w2_ring.c` is `ring_impl.c` followed by
`client.c`), and the seven frozen fixture digests (`w0.c`, `w1.c`,
`shift_impl.c`, `ring_impl.c`, `client.c`, `w2_shift.c`, `w2_ring.c`) match the
`shift-baseline.json` fixture records; the five `w2` fixtures also match their
`freeze-manifest.tsv` digests, while `w0.c` and `w1.c` are absent from
`freeze-manifest.tsv` (`manifest_sha256: null`) and are recorded only in
`shift-baseline.json`.

### Freeze manifest, G3 hashes and Shift baseline

The `freeze` section evaluates
[`experiments/compare/results/environment/freeze-manifest.tsv`](../../../experiments/compare/results/environment/freeze-manifest.tsv)
row by row. The observed counts are `required: 44`, `optional: 1`, `passed: 44`,
`failed: 0`, `skipped: 1`. Every required row is `passed` with reason
`digest_matches`; a changed or missing required file fails the verdict. The
optional path `experiments/compare/Compare/CTT/IrisBridge.lean` (expected digest
`-`) is absent in the current tree and is reported `skipped` with reason
`absent_optional`, never as `passed`.

The replay reproduces the G3 manifest hashes from the committed client modules
and checks them against the recorded baseline:

- CTT: self digest
  `230215b48e9150d2136d6076dc7bfa5479abeab3199bb66c454455b227c65e1f`, 28-entry
  manifest digest
  `856db0b6f5b86258a553724bca0aefcbc9587b571fb1f3a02b17bbde8cb39d64`, and
  29-row combined hash
  `ed73d19a91bc1ac807dbcce6b0bbb2e4606fd92e2f48d7ccfd123cd369c5a849`.
- Iris: self digest
  `32cb5bb38064274f7feb41dddf15aea86e5e76dbdc4076e36c77414e0c2504c4`, 40-entry
  manifest digest
  `09d5821a072c3c0b487a1240930e2db0d83ae214808c157dff657671aef27f38`, and
  41-row combined hash
  `b0a9d1309074df0312fb612c0e9f7afb00851717779ff4d9a8bfa8086458e74c`.

The Shift-before-Ring baseline records the two per-arm commit-order relations:
CT4 `e0974e35cd80fbc0619618215bb8441d5d3f9a5b` before CT5
`583a3f9f207ceab44760734cd507442c20ec2314`, and IR6
`1cbcae175ab8585d53eee1f2332c1bc6bdb8f160` before IR7
`73564975bdeef4d8145042753e77afff26afcf49`. No cross-arm relation is recorded
or checked (IR6 is not an ancestor of CT5). When git metadata is present the
harness verifies both relations; without it the section reports
`order_check: skipped` with reason `git metadata absent` and the core checks are
unaffected, with `recorded_status: passed`.

### Import audit and arm independence

The `import_audit` section invokes the pinned
[`import_audit.sh`](../../../experiments/compare/scripts/import_audit.sh) over
the six Iris roots `Iris.ProgramLogic.Adequacy`, `Iris.ProgramLogic.Atomic`,
`Iris.ProgramLogic.Language`, `Iris.ProgramLogic.TotalAdequacy`,
`Iris.ProgramLogic.TotalWeakestPre` and `Iris.ProgramLogic.WeakestPre`. The
observed closure has 264 modules: `iris` 188, `batteries` 19, `Qq` 14 and
`lean4` 43. `unresolved` and `forbidden_imports` are both empty, the package
pins match the versions section, and all seven `arm_independence` booleans are
false: no CTT module imports Iris, Results or Checks; no Iris module imports
CTT, Results or Checks; and no shared module imports an arm.

### Theorem types

The `theorem_types` section elaborates a temporary check file and compares all
135 rows of
[`experiments/compare/results/environment/theorem-types.tsv`](../../../experiments/compare/results/environment/theorem-types.tsv)
against the raw normalized `#check @` output; every row passes. The eight
paired ascriptions split by frozen-statement identity:

- The five same-frozen-statement pairs — `check_ctt`/`check_iris` pairs for
  `twoStmt_verified`, `w0_verified`, `w1_one_verified`, `w1_two_verified` and
  `w1_replacement` — have identical expected and observed types.
- The three arm-local W2 control pairs — `ring_wrong_tail_mutation`,
  `ring_full_push_control` and `ring_empty_pop_control` — have genuinely
  distinct expected and observed raw types in the two arm namespaces
  (`Compare.CTT.*` versus `Compare.Iris.*`), and are recorded as arm-specific
  rather than canonicalized.

### Positive and negative controls

The positive differential control ends `31 passed, 0 failed`. The `controls`
section also runs ten negative controls, each passing only when its detector
fires on a temporary mutation or fixture copy:

| Control | Observed result |
| --- | --- |
| `freeze_changed_file` | mutated required file rejected: `digest_mismatch`, row status `failed` |
| `freeze_unchanged_required` | unchanged required file accepted: `passed`, reason `digest_matches` |
| `freeze_optional_skip` | absent optional item `skipped`, reason `absent_optional`, distinct from passed |
| `freeze_optional_present_matching` | present optional item with matching digest `passed`, reason `digest_matches_optional` |
| `freeze_optional_present_mismatch` | present optional item with wrong digest `failed`, reason `digest_mismatch` |
| `freeze_optional_unexpected_present` | unexpected optional presence `failed`, reason `unexpected_optional_present` |
| `theorem_type_mismatch` | mutated expected type rejected: `type_mismatch`, row status `failed` |
| `axiom_unpermitted` | temporary unpermitted axiom rejected: `negativeControlAxiom` reported |
| `axiom_sorry` | temporary `sorry` gives `sorryAx` rejected |
| `differential_mutation` | mutated `ret_add.c` row `ret-add` fails with `return-value-mismatch` on both `gcc` and `clang`, `30 passed, 1 failed`, final line `negative control: ret-add failed as expected` |

`--negative` runs the full replay verdict in negative mode, with the same seven
checks passing and all ten controls reporting the expected observed outcomes.

### Axiom audit and baseline record

The `axiom_audit` section re-elaborates `Compare/Checks.lean` and compares the
reports against the source directives: `report_count`, `directive_count` and
`expected_report_count` are all 98, in the same name order. Every report is
within the allowed set `{propext, Classical.choice, Quot.sound}` with no
`sorryAx`. The combination breakdown is 6 with no axioms, 4 with `propext`, 2
with `propext, Quot.sound`, and 86 with the full set; by axiom the counts are
`propext` 92, `Quot.sound` 88 and `Classical.choice` 86. The forbidden-construct
scan over `Compare/**` reports 0 `sorry`, 0 `admit`, 0 `native_decide` and 0
`axiom`.

`--record-baseline DIR` writes `freeze-manifest.tsv` and `theorem-types.tsv`
from the current tree only into the caller-supplied `DIR`; on the current tree
both files reproduce the committed tables byte-for-byte, and the tracked
worktree is left unchanged.

## 3. Freeze baseline and environment records

Six committed files under `experiments/compare/results/environment/` carry the
baseline inputs and protocol:

- [`freeze-manifest.tsv`](../../../experiments/compare/results/environment/freeze-manifest.tsv)
  is a headerless TSV `requirement<TAB>path<TAB>sha256` with 45 rows: 44
  required and one optional. Its rows 1–40 follow the canonical G3 order, row 41
  is the Iris `Compare/Iris/Fifo/Client.lean` self digest, rows 42–44 are the X1
  modules `Compare/Results/Correspondence.lean`,
  `Compare/Results/Counterexamples.lean` and `Compare/Checks.lean`, and the
  final row is the optional `Compare/CTT/IrisBridge.lean` with digest `-`.
- [`shift-baseline.json`](../../../experiments/compare/results/environment/shift-baseline.json)
  records the G3 manifest digests, combined hashes and self digests, the seven
  fixture digests and byte counts, the two W2 assembly rules with their
  concatenation flags, the four commit ids and the two per-arm Shift-before-Ring
  relations, and the source files.
- [`theorem-types.tsv`](../../../experiments/compare/results/environment/theorem-types.tsv)
  is a headerless `name<TAB>expected_type` table of 135 raw normalized
  `#check @name` rows for the required shared statements, results, pair
  ascriptions, checks and W2 controls.
- [`trial-protocol.json`](../../../experiments/compare/results/environment/trial-protocol.json)
  is protocol version `1.0.0`: required row fields, control fields, equality
  rules, pair and alternating-order rules, cost formulas and tolerance, closed
  status/reason/outcome/failure/stage/intervention/deviation/violation
  vocabularies, the allowed-file policy record, claim rules and data-source
  definitions.
- [`attempt-file-policy.tsv`](../../../experiments/compare/results/environment/attempt-file-policy.tsv)
  is a headerless `pattern<TAB>class<TAB>decision` table evaluated in file
  order with first-match semantics; deny rows cover all 44 required freeze paths
  plus the optional path, and six allow rows cover the permitted non-frozen
  files.
- [`data-provenance.json`](../../../experiments/compare/results/environment/data-provenance.json)
  records per-field derivations, source anchors (source path and line,
  evidence directory, commit and start/end lines), availability and setup
  unavailability reasons, and the CT5 token anchors under `tokens`.

There is no separate G4 freeze manifest file. The G3 manifests are embedded in
[`Compare/CTT/Fifo/Client.lean`](../../../experiments/compare/Compare/CTT/Fifo/Client.lean)
and
[`Compare/Iris/Fifo/Client.lean`](../../../experiments/compare/Compare/Iris/Fifo/Client.lean)
and documented in [the W2 Shift CTT page](w2-shift-ctt.md) and
[the W2 Shift Iris page](w2-shift-iris.md); this evaluation reproduces their
digests rather than modifying them.

## 4. Trial harness (`trial.sh`) and protocol

The trial harness is
[`experiments/compare/scripts/trial.sh`](../../../experiments/compare/scripts/trial.sh).
Its modes are `--run` (default), `--validate-only`, `--negative`,
`--audit-attempt DIR --item ID` and `--help`. Normal modes print one JSON object
with `schema: 1`, `script: "trial"`, `mode`, `verdict`, `versions`, an optional
embedded `replay` object in `--run` mode, and a `trial` validation object
carrying `status`, `attempt_ids`, `rows`, `pairs`, `counts`,
`protocol_conformant_pairs`, `protocol_conformant_pair_ids`,
`min_protocol_conformant_pairs`, `violations`, `violation_details` and
`summary`. The exits are 0 for pass, 1 for a failed validation or control, and 2
for a usage or setup error.

In `--run` mode the harness runs `replay.sh` first and then validates the
committed records; the observed run passed with the embedded replay verdict
`pass`, all seven replay checks passed, and the `trial` status `passed` over 8
rows, 4 pairs, 50 failures, 45 interventions, 7 measured and 1 unavailable usage
row, 0 protocol-conformant pairs and no violations. `--validate-only` validates
the protocol, policy, rows and summary without invoking Lean, `lake`, `clang`
or a C compiler; `--negative` exercises negative controls and positive fixtures
on temporary copies. Both modes run with a restricted local PATH of the shape
`<python3-dir>:<coreutils-dir>:/usr/bin:/bin`, under which `/usr/bin/gcc` and
`/usr/bin/cc` may still resolve; the harness itself invokes only `python3` and
coreutils and no Lean, `lake`, `clang` or C compiler. `--help`
exits 0 with usage text; an unknown argument and `--audit-attempt` without
`--item` exit 2 with empty stdout and non-empty stderr.

`--audit-attempt DIR --item ID` audits a directory's change set against the
policy, using git status/diff when git metadata is present and a manifest or
file listing otherwise. A six-allowed-path fixture exits 0 with all six paths
allowed and no disallowed path; a nine-path denied fixture exits 1 with one
`disallowed_file:<path>` per path, covering frozen Shift, Shared, docs, root,
script, fixture, results, test and the unmatched
`experiments/compare/Compare/Unknown/Unlisted.lean` (recorded with matched class
`unknown` and decision `deny`, and empty `allowed`).

### Row schema, closed vocabularies and pair rules

Every attempt row carries the required top-level fields `schema`, `attempt_id`,
`pair_id`, `arm`, `order_index`, `started_at`, `ended_at`, `control`, `outcome`,
`costs`, `tokens`, `build`, `edits`, `interventions`, `protocol_conformant`,
`protocol_deviations` and `source`, with the required subfields for control,
outcome, costs, tokens, build, edits, interventions, failure entries,
intervention entries, source entries and structured scalar entries. A structured
scalar carries `status` in `{measured, derived, unavailable}`: `measured` and
`derived` require a non-null value and null reason, while `unavailable` requires
a null value and a reason from the closed vocabulary
`shared-setup-has-no-usage-block`, `setup_cost_unavailable`,
`usage_unavailable: collector-refusal`, `no_checked_successes`,
`build-seconds-unmeasured`, `model-unrecorded`, `budget-unmeasured` and
`warm-cache-policy-unmeasured`. Outcome status is one of `completed`, `partial`
or `failed`; failure kinds are `friction`, `surprise`, `reversal`, `tool-gap`,
`contract-mismatch`, `stall`, `escalation` and `doc-gap`; stages, intervention
kinds and deviation values are likewise closed vocabularies (deviations are
`concurrent_pair`, `non_alternating_order`, `budget_unmeasured`,
`warm_cache_unmeasured` and `disallowed_file:<path>`), and violations are
reported from a closed violation vocabulary.

Each failure entry requires a stage, a failure kind, a non-empty summary, a
non-empty source anchor of the form `<path>:<line>` or `<path>` (anchored to
the run journals and evidence rather than the repository tree) and a boolean
`recovered`. Each intervention entry requires a kind, a non-empty summary and a
source anchor of the same form; `interventions.count` must equal the number of
entries.

A pair has two rows with opposite arms (`ctt` and `iris`) and order indices 1
and 2, and the order-1 row must start no later than the order-2 row. Both rows
must carry equal structured control entries for all five control fields `model`,
`harness`, `budget`, `warm_cache` and `statement_guidance`; equality compares
status, value and reason, so two `unavailable` entries with the same reason are
equal. If the order-1 row ends after the order-2 row starts the pair is
concurrent. Among protocol-conformant pairs in canonical pair order, odd-numbered
conformant pairs must run CTT first and even-numbered conformant pairs must run
Iris first; otherwise the pair is rejected as `order_not_alternating`. The
protocol sets `min_protocol_conformant_pairs: 3`. When a claim names a winner,
fewer than three protocol-conformant pairs is rejected as
`winner_below_pair_threshold`, the metric must be in the metric vocabulary, and
the basis must equal the protocol-conformant pair ids or the claim is rejected
as `claim_basis_mismatch`; with `winner: null` the metric must be null, the
basis empty, the conclusion `pilot-no-winner` and the reason non-empty.

### Allowed-file policy

[`attempt-file-policy.tsv`](../../../experiments/compare/results/environment/attempt-file-policy.tsv)
is matched as POSIX path globs with `fnmatchcase` semantics against the
repository-relative POSIX path, in file order, with the first match winning and
unmatched paths denied as `unknown`/`deny`. All 44 required freeze-manifest
paths, the optional `Compare/CTT/IrisBridge.lean` path and the shared, frozen,
arm-frozen, fixture, script, root, test and docs classes are denied before any
allow row. Exactly six non-frozen paths are allowed:

- `experiments/compare/Compare/CTT/Fifo/Ring.lean` (`new_implementation`),
  `experiments/compare/Compare/CTT/Fifo/Replace.lean` (`local_proof`) and
  `experiments/compare/Compare/CTT/Checks.lean` (`mechanical_linking`);
- `experiments/compare/Compare/Iris/Fifo/Ring.lean` (`new_implementation`),
  `experiments/compare/Compare/Iris/Fifo/Replace.lean` (`local_proof`) and
  `experiments/compare/Compare/Iris/Checks.lean` (`mechanical_linking`).

Every historical edit path rejected by the policy is listed in the row's
`protocol_deviations` as `disallowed_file:<path>`, and a row or audited change
set with any disallowed or unmatched path is rejected with one
`disallowed_file:<path>` per path. `trial-protocol.json` records
`file_policy.freeze_manifest` and the `frozen_rule`.

### Cost arithmetic

The protocol defines `marginal_cost_usd = total_cost_usd - setup_cost_usd`,
`marginal_cost_per_checked_success_usd = marginal_cost_usd /
checked_successes`, and `total_cost_per_checked_success_usd = total_cost_usd /
checked_successes`, checked within a tolerance of `1e-9`. When total cost is
measured and setup cost is unavailable, the marginal and marginal unit cost must
be unavailable with reason `setup_cost_unavailable`, with no fabricated setup
allocation. When total cost is unavailable, marginal, marginal unit and total
unit cost are unavailable with the same reason. Zero checked successes requires
unit costs to be null with reason `no_checked_successes`. When all five token
entries are measured, `tokens.total` must equal the sum of `input`, `output`,
`cache_read` and `cache_write` within `1e-9`; an unavailable usage block marks
all five unavailable with the same reason.

### Negative controls and positive fixtures

`--negative` runs 21 negative controls and two positive fixtures on temporary
copies; all pass. The negative controls are
`missing_required_field_build`, the five `control_mismatch` controls for
`model`, `harness`, `budget`, `warm_cache` and `statement_guidance`,
`invalid_order_same_index`, `invalid_order_same_arm`, `invalid_order_start_time`,
`invalid_status_scalar`, `invalid_reason_scalar`, `order_not_alternating`,
`invalid_failure_entry`, `cost_arithmetic_mismatch`,
`marginal_unit_cost_mismatch`, `unit_cost_without_checked_success`,
`disallowed_file`, `disallowed_file_frozen_baseline`,
`disallowed_file_unmatched`, `winner_below_pair_threshold` and
`claim_basis_mismatch`. Four rejection paths are exercised explicitly:
`invalid_status_scalar` produces `invalid_status`, `invalid_reason_scalar`
produces `invalid_reason`, `disallowed_file_unmatched` produces
`disallowed_file:experiments/compare/Compare/Unknown/Unlisted.lean`, and
`invalid_order_start_time` (order index 1 starting after order index 2) produces
`invalid_order`. The two positive fixtures are `valid_three_pair_alternating`,
accepted with three protocol-conformant pairs and no winner, and
`valid_winner_at_three_pairs`, accepted only with a metric and a basis equal to
the three pair ids.

## 5. Raw pilot rows and limits

The committed pilot data consists of eight per-attempt rows under
`experiments/compare/results/raw/attempts/` and
[`experiments/compare/results/raw/pilot-summary.json`](../../../experiments/compare/results/raw/pilot-summary.json).
The rows form four observational pairs: W0 (`ct2`/`ir3`), W1 (`ct3`/`ir4`),
W2-Shift (`ct4`/`ir6`) and W2-Ring (`ct5`/`ir7`). The summary records 8 rows, 4
pairs, `protocol_conformant_pairs: 0`, `min_protocol_conformant_pairs: 3`,
`winner: null`, `metric: null`, `basis_pairs: []` and
`conclusion: "pilot-no-winner"`. The claim reason states that no live model
sessions or fresh worktrees were available, so no fresh controlled attempt could
be run, and lists the retrospective limits below.

The eight rows in attempt order `ct2`, `ct3`, `ct4`, `ct5`, `ir3`, `ir4`, `ir6`
and `ir7` have checked-success counts 27/19/20/93/31/23/133/156, 50 anchored
failure entries and 45 anchored intervention entries. The observed values are:

| Attempt | Pair | Arm | Order | Checked successes | Total cost USD | Token total | Total cost per checked success USD | Build jobs | Insertions / deletions | Failures / interventions |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| [`ct2`](../../../experiments/compare/results/raw/attempts/ct2.json) | W0 | ctt | 1 | 27 | 2.547229062 | 182011023 | 0.094341817111 | 72 | 2942 / 0 | 4 / 4 |
| [`ct3`](../../../experiments/compare/results/raw/attempts/ct3.json) | W1 | ctt | 1 | 19 | 2.389392576 | 139676186 | 0.125757504 | 72 | 4962 / 0 | 3 / 3 |
| [`ct4`](../../../experiments/compare/results/raw/attempts/ct4.json) | W2-Shift | ctt | 1 | 20 | 2.547258918 | 281414022 | 0.1273629459 | 74 | 9949 / 0 | 5 / 5 |
| [`ct5`](../../../experiments/compare/results/raw/attempts/ct5.json) | W2-Ring | ctt | 1 | 93 | unavailable (`usage_unavailable: collector-refusal`) | unavailable (`usage_unavailable: collector-refusal`) | unavailable (`usage_unavailable: collector-refusal`) | 77 | 7451 / 0 | 4 / 4 |
| [`ir3`](../../../experiments/compare/results/raw/attempts/ir3.json) | W0 | iris | 2 | 31 | 2.443755612 | 217469335 | 0.078830826194 | 264 | 4661 / 0 | 14 / 12 |
| [`ir4`](../../../experiments/compare/results/raw/attempts/ir4.json) | W1 | iris | 2 | 23 | 1.621900932 | 183727019 | 0.070517431826 | 312 | 7719 / 0 | 8 / 7 |
| [`ir6`](../../../experiments/compare/results/raw/attempts/ir6.json) | W2-Shift | iris | 2 | 133 | 1.693592304 | 224403798 | 0.012733776722 | 320 | 10589 / 0 | 4 / 3 |
| [`ir7`](../../../experiments/compare/results/raw/attempts/ir7.json) | W2-Ring | iris | 2 | 156 | 1.4668263 | 126292376 | 0.009402732692 | 326 | 7725 / 0 | 8 / 7 |

Seven rows have measured total cost and token totals; CT5 is unavailable with
reason `usage_unavailable: collector-refusal` for total cost, marginal cost,
marginal unit cost, total unit cost and all token fields. Setup cost is
unavailable for every row with reason `shared-setup-has-no-usage-block`; only on
the seven measured-total rows are marginal cost and marginal cost per checked
success unavailable with reason `setup_cost_unavailable`, since CT5 carries
`usage_unavailable: collector-refusal` for its total, marginal and both unit
cost fields and tokens.
The derived total cost per checked success is `total_cost_usd /
checked_successes` on the seven measured rows (shown above) and unavailable on
CT5; the validator checks the formulas within `1e-9` and rejects inconsistent
numbers. Token totals equal the sum of the four token components within `1e-9`.
Build jobs are 72/72/74/77/264/312/320/326 and build seconds are unavailable on
every row with reason `build-seconds-unmeasured`. Edits match `git diff
--numstat` for each attempt commit: insertions are
2942/4962/9949/7451/4661/7719/10589/7725 with 0 deletions, and every historical
docs path and frozen-baseline Lean path outside the policy is recorded as a
`disallowed_file:<path>` deviation.

The five controls are equal between the rows of each pair (`controls_equal:
true`), but the model, budget and warm-cache controls are unavailable:
`model-unrecorded`, `budget-unmeasured` and `warm-cache-policy-unmeasured`. The
harness control is measured as `omp/19.8.16;
pack-revision:c4c4f7157057ad3c86df97ac83a43395e83f933f`, and statement guidance
is measured as the frozen shared statements digest
`a6d7714efd807dca547d49379d461f9a5273e11a38351d0598b9267c3fd748f5` with the
committed freeze manifest and freeze commit
`4a0672dacf21d87c0ff314e76b888d80a730e2e4`. All four pairs are
`protocol_conformant: false`: W0 is concurrent and records `concurrent_pair`,
all four pairs ran CTT first and record `non_alternating_order`, all record
`budget_unmeasured` and `warm_cache_unmeasured`, and each records
`disallowed_file:<path>` for its historical docs and frozen-baseline edits.

Because there are 0 protocol-conformant pairs, below the minimum of 3, no
winner is claimed. Cost equality is an observed finding and not a required
outcome; the raw totals and derived per-success figures differ across arms and
rows and are reported as observed. Historical pilot rows are not
protocol-conformant and are not a controlled comparison result.

## 6. Commands and evidence routes

From the repository root, the pinned dev shell runs the harnesses:

```sh
nix develop "path:$PWD" -c bash experiments/compare/scripts/replay.sh
nix develop "path:$PWD" -c bash experiments/compare/scripts/replay.sh --negative
nix develop "path:$PWD" -c bash experiments/compare/scripts/trial.sh
nix develop "path:$PWD" -c bash experiments/compare/scripts/trial.sh --validate-only
nix develop "path:$PWD" -c bash experiments/compare/scripts/trial.sh --negative
```

Full replay verification and the default `trial.sh --run` mode require `lake`,
pinned `gcc` 16.2.0, pinned `clang` 21.1.8 and `python3` on PATH, all provided
by the dev shell; `trial.sh --validate-only` and `trial.sh --negative` need
only `python3` and coreutils and invoke no Lean, `lake` or C compiler. When
Lean 4.35.0's bundled `clang` is present, the pinned `clang` 21.1.8 must
resolve first. Where flake evaluation is unavailable, run from
`experiments/compare` with the same pinned tools on PATH instead of the dev
shell for full verification (for example `bash scripts/replay.sh` and
`bash scripts/trial.sh`). The root shell hook prints one leading `sealean: `
banner line, as on [the comparison package page](package.md); the scripts
themselves write only their JSON object to stdout.

Inline modes and options complete the route set. `replay.sh --record-baseline
DIR` writes `freeze-manifest.tsv` and `theorem-types.tsv` into the caller's
directory and reports whether both match the committed files;
`replay.sh --help` and `trial.sh --help` print usage. `trial.sh --audit-attempt
DIR --item ID` audits the named directory's change set against
`attempt-file-policy.tsv` and exits 1 on any disallowed or unknown path.

The committed records are
[`freeze-manifest.tsv`](../../../experiments/compare/results/environment/freeze-manifest.tsv),
[`shift-baseline.json`](../../../experiments/compare/results/environment/shift-baseline.json),
[`theorem-types.tsv`](../../../experiments/compare/results/environment/theorem-types.tsv),
[`trial-protocol.json`](../../../experiments/compare/results/environment/trial-protocol.json),
[`attempt-file-policy.tsv`](../../../experiments/compare/results/environment/attempt-file-policy.tsv),
[`data-provenance.json`](../../../experiments/compare/results/environment/data-provenance.json),
[`pilot-summary.json`](../../../experiments/compare/results/raw/pilot-summary.json)
and the eight attempt rows linked in section 5. Context pages are
[the comparison package page](package.md),
[the shared statements page](statements.md),
[the differential harness page](differential.md),
[the correspondence page](correspondence.md),
[the theory contract](iris-reloc-contract.md),
[the W2 Shift CTT page](w2-shift-ctt.md),
[the W2 Shift Iris page](w2-shift-iris.md),
[the comparison roadmap](../ROADMAP.md) and
[the handoff review](../views-handoff-review.md).

## 7. Limits and non-claims

- **Bounded retrospective pilot only.** The eight rows are historical
  observational attempts, not paired controlled attempts. No live model
  sessions or fresh worktrees were available, W0 started concurrently, all pairs
  ran CTT first and are non-alternating, the model, budget and warm-cache
  controls are unmeasured, and setup cost is unavailable. All four pairs are
  protocol-non-conformant (0 of the required minimum 3), so `winner` is null,
  the conclusion is `pilot-no-winner`, no winner is announced, and the
  historical rows are not a controlled comparison result.
- **Cost accounting limits.** Setup cost is unavailable for every row
  (`shared-setup-has-no-usage-block`), so on the seven measured-total rows
  marginal and marginal unit cost are unavailable (`setup_cost_unavailable`),
  while CT5 carries `usage_unavailable: collector-refusal` for total cost,
  marginal cost, marginal unit cost, total unit cost and tokens. Build
  wall-clock seconds are unavailable on every row (`build-seconds-unmeasured`).
  No setup allocation is fabricated;
  only derived total cost per checked success is reported where total cost is
  measured. Cost equality is never a required outcome, and cost differences are
  valid findings.
- **Verification limits.** No compiler, lowering, LLVM, ABI, runtime or
  performance claim is made; compiled C execution is a separate boundary from
  the Lean source semantics. The replay commit-order check is skipped when git
  metadata is absent, and the optional `CTT/IrisBridge.lean` path is absent and
  recorded as skipped rather than passed. The axiom audit allows only
  `{propext, Classical.choice, Quot.sound}` with no `sorryAx`, and the compare
  tree has no `sorry`, `admit`, `native_decide` or new `axiom`. No shared,
  arm, fixture, root, build or X1 source is changed by the evaluation harness.
- **Trial harness boundary.** `trial.sh` does not invoke models; it validates
  committed rows, protocol rules, cost arithmetic, allowed-file policy and
  fixtures. The protocol's winner gate requires at least three
  protocol-conformant pairs, and the committed pilot has zero.
