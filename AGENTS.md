# Repository instructions

Pins: Lean `4.35.0` (`lean-toolchain`). There are no Lake dependencies. The
flake builds that exact official release and provides it in the dev shell.

## Build and checks

- Run every command that needs the toolchain through the flake, never an activated
  shell: prefix each command below with `nix develop "path:$PWD" -c`, for example
  `nix develop "path:$PWD" -c lake build` and
  `nix develop "path:$PWD" -c bash tests/checks/axioms.sh`. The shell provides the
  pinned Lean release, a C compiler, `clang`, `cmake`, GNU make, `pkg-config`, and a
  Python with `setuptools` and `pybind11` for the Pillow native check. `path:$PWD`
  names the flake source explicitly, so an uncommitted tree is exercised. Where the
  flake cannot be built, run the same commands with the toolchain `lean-toolchain`
  names and say which of the two ran.
- Build: `nix develop "path:$PWD" -c lake build SealeanCore` builds the core
  library target and no parser/JSON, pilot, example or check module.
  `nix develop "path:$PWD" -c lake build SealeanAll` builds the full tree:
  the semantics, the parser/JSON proof layer, the Newuidmap, SQLite and Pillow
  pilots, the worked contracts, and the executable checks in `Sealean/Checks.lean`.
  Bare `lake build` is the default and builds `SealeanAll`. The component
  targets are `SealeanCore`, `SealeanParserJson`, `SealeanNewuidmap`,
  `SealeanSqlite`, `SealeanPillow`, `SealeanExamples` and `SealeanChecks`, with
  `SealeanAll` as the aggregate. `nix flake check` checks the flake's outputs; it
  builds no library and proves no behavior. `nix fmt` runs the configured
  formatters.
- Axiom and executable checks: `nix develop "path:$PWD" -c bash tests/checks/axioms.sh`.
  It re-elaborates `Sealean/Checks.lean`, runs the `#guard` facts, and requires every
  `#print axioms` report to name only the allowed set. `LAKE=/path/to/lake` may be
  set when the pinned `lake` is not on `PATH`.
- ABI harness: `bash tests/checks/abi.sh`. It compiles the pinned parser with a
  stock C compiler and runs the ten smoke cases from `tests/abi/abi_smoke.c`;
  `CC` selects the compiler and defaults to `cc`, and the harness needs a C
  compiler on `PATH`. `--negative` rebuilds a temporary copy whose count store
  is `tape[1] = 0;` and requires the harness to reject it.
- WAL source, pin-contract and native checks (conditional): they need a pinned
  SQLite 3.55.0 source tree, and the pin contract also needs a configured build
  directory. When a tree is supplied, run
  `bash tools/wal_source_pin.sh --check --source DIR [--build DIR]`,
  `bash c/sqlite/pin_contract.sh --source DIR --build DIR`, and
  `bash tools/wal_native.sh --source DIR [--tarball PATH] [--cc CC] [--negative]`.
  The native check compiles `tests/wal/native_reference.c` against the tracked
  projection after checking its byte-identical regeneration; `--negative` mutates
  the swapped-loop accumulator line in a temporary copy and requires the
  harness to fail at `cksum-be-56-wrap-b`. `wal_source_pin.sh --check` without
  `--build` skips the four generated-header digests and reports them as skipped,
  never as passed.
  The scripts never fetch the tree, and none of these checks is part of
  `lake build`.
- Pillow native check (conditional): it needs the pinned Pillow 12.3.0 and
  13.0.0 and libjpeg-turbo 3.1.4 source trees named by
  `docs/planning/pillow-source-pin.md` sections 1-2, plus cmake, a C compiler,
  GNU make, `pkg-config`, and a Python whose headers, `setuptools` and
  `pybind11` are importable. When the trees are supplied, run
  `bash tools/pillow_native.sh --check --pillow-12 DIR --pillow-13 DIR --libjpeg DIR [--work DIR]`;
  it checks the five pinned identity groups before building, builds
  libjpeg-turbo and both Pillow trees under AddressSanitizer, prints one
  `PASS`/`FAIL` line per check and ends with `13 passed, 0 failed`, and
  `bash tests/pillow/native_witness_contract.sh --pillow-12 DIR --pillow-13 DIR --libjpeg DIR`
  asserts its eight outcomes A1-A8. Neither script fetches a tree, and neither
  check is part of `lake build`.
- Btree decoder native check (conditional): it needs the pinned SQLite 3.55.0
  source tree named by `docs/planning/btree-source-pin.md` section 1 for its
  `--source` half. When a tree is supplied, run
  `bash tools/btree_native.sh --source DIR [--cc CC] [--negative]`; it compiles
  the tracked projection under AddressSanitizer and UndefinedBehaviorSanitizer.
  Its pass total is 10 without either flag, 11 with exactly one, and 12 with
  both; the behavior contract drives the no-source `--negative` run and pins
  `11 passed, 0 failed`. Its contract is
  `bash tests/btree/native_witness_contract.sh [--cc CC]`, which asserts the
  route's rows H1-H2 and ends with `2 passed, 0 failed`. The script never
  fetches the tree, and the check is not part of `lake build`.
- C front-end checks (conditional): the parser vendor group runs
  `bash tools/parser_differential.sh --vendor` with neither Lean nor a runtime,
  and the refusal group runs `bash tools/parser_differential.sh --refusals`
  with Lean only; `bash tools/parser_differential.sh --verify --runtime DIR
  [--cc gcc]` also needs the pinned cpp `gcc` and the C2 runtime tree. The
  frontend harness
  `bash tests/frontend/check.sh [--admit|--unit|--refusals|--controls|--docs|--directives]`
  and the coverage harness
  `bash tests/coverage-c/check.sh [--source|--admit|--cabs|--controls|--docs]`
  need Lean only. The Cabs bridge is built with
  `bash tools/cerberus_oracle/build.sh --tarball ARCHIVE --work WORK [--nixpkgs PATH]`
  or
  `bash tools/cerberus_oracle/build.sh --source DIR --work WORK [--nixpkgs PATH]`;
  `--check-only` verifies the pins without a build. Run it with
  `bash tools/cerberus_oracle/run.sh --binary EXE --runtime DIR --repo . [--verify]`,
  and validate the fixtures with
  `bash tools/cerberus_oracle/check.sh --dir tests/oracle/cabs [--negative]`;
  the build takes a local archive or checkout plus a resolved nixpkgs, the cpp
  vector needs the pinned `gcc`, and the validator is offline. The oracle
  differential
  `bash tools/oracle_differential.sh --oracle EXE --runtime DIR [--cc CMD] [--lake CMD] [--negative]`
  needs the built driver, the runtime, a C compiler, the pinned Lean and an
  elaborated package. None of these fetches anything, and none is part of
  `lake build`.
- newuidmap theory checks (conditional): none is part of `lake build`. The per-item
  censuses need Lean only:
  `bash tests/newuidmap/policy/run.sh`, `.../conversion/run.sh`, `.../alloc/run.sh`,
  `.../serialize/run.sh`, `.../file/run.sh`, `.../verify/run.sh`, `.../write/run.sh`,
  `.../pilot/run.sh`, `.../env/run.sh`. Each builds its module, elaborates the item's
  `Check.lean`, requires exactly one `#print axioms` report per listed name within
  `{propext, Classical.choice, Quot.sound}`, rejects `sorryAx`, and exits 0; the
  conversion and environment scripts also print `run.sh: guard rows 37 match Check.lean`
  and `run.sh: guard rows 23 match Check.lean`. The source pin needs a pinned
  shadow-utils tree: `bash tools/newuidmap_source_pin.sh --check --source DIR` ends
  `67 passed, 0 failed, 2 skipped`, and `bash c/newuidmap/pin_contract.sh --source DIR`
  ends `15 passed, 0 failed`. The conversion differential also needs that tree:
  `bash tests/newuidmap/conversion/differential.sh --source DIR` ends
  `41 rows compared, 0 mismatches`. The byte-boundary harness is
  `bash tools/newuidmap_differential.sh --e2e-fixtures` (`7 passed, 0 failed, 0 skipped`),
  `--e2e --source DIR` (`22 passed, 0 failed, 1 skipped`), and
  `--e2e --source DIR --trace tests/newuidmap/differential/trace/live.sh`
  (`23 passed, 0 failed, 0 skipped`); `bash tests/newuidmap/differential/trace/run.sh --check`
  prints `trace/run.sh: matches tests/newuidmap/differential/e2e.trace.tsv`. The harness's
  other source-facing modes are `--fixtures` (`12 passed, 0 failed, 0 skipped`),
  `--source DIR` (`41 passed, 0 failed, 2 skipped`), `--rows` (`25 passed, 0 failed, 2
  skipped`), `--controls` (`3 passed, 0 failed, 0 skipped`) and `--docs` (`1 passed, 0
  failed, 0 skipped`); the nine scenario scripts under
  `tests/newuidmap/differential/scenarios/` pin these modes. The `--source`,
  `--controls`, `--e2e` and `--e2e --trace` modes, and `--rows` when it builds the
  adapter from `--source`, need a C compiler and the pinned tree; `--fixtures`,
  `--e2e-fixtures`, `--docs` and `--rows --reference EXE` need neither. The trace
  check needs Lean.

- newuidmap refinement checks (conditional): none is part of `lake build`. The
  admission gate reads the committed admission tables and, with the pinned tree,
  re-derives them: `bash tests/newuidmap/refinement/admission/run.sh --closure
  --registry --negative --source DIR`; `--witness` and `--import` also need the
  recorded dumps and configured build (`--dumps DIR/admission --source DIR
  --build DIR`); `--docs` checks the admission page. The three item gates build
  their module, scan for `sorry`, and require exactly one `#print axioms` report
  per census name within `{propext, Classical.choice, Quot.sound}`:
  `bash tests/newuidmap/refinement/units/run.sh --group all --transcript --docs`,
  `.../pilot/run.sh --transcript --docs` (it re-runs the units transcript) and
  `.../env/run.sh --transcript --docs`, each with `--dumps`, `--source` and
  `--build`. The modules are `Sealean/Newuidmap/Refinement.lean`,
  `RefinementPilot.lean` and `RefinementEnv.lean`; the record is
  `docs/newuidmap.md` §13–§19; the observed gate rows are on the item pages (the
  admission page §14.10 for the admission gate). The admission inputs are built
  by the admission page §12 from the pinned shadow-utils checkout the newuidmap
  checks above use.

- newuidmap C-semantics bridge checks (conditional): none is part of `lake build`.
  Each of the ten bridge harnesses builds or checks its module and requires one
  `#print axioms` report per census declaration (or its declared census rows)
  within `{propext, Classical.choice, Quot.sound}`, with no `sorryAx`. They are
  `bash tests/newuidmap/bridge/conversion/run.sh` (default census/containment:
  `Conversion.lean` and `Interface.lean` must be present in
  `Sealean/Newuidmap/Bridge`, siblings are permitted, and `--only` narrows the
  axiom checks), `.../authorization/run.sh --axioms --nosorry --negative` (default
  `--axioms`), `.../authorization/run.sh --bodies --negative --dumps
  DIR/admission --source DIR --build DIR [--nss DIR]`,
  `.../authorization/run.sh --docs` (with `--only` narrowing the axiom checks),
  `.../serialization/run.sh` (default build/Check/Fixtures/body-SKIP/digest),
  `.../serialization/run.sh --negative`, `.../serialization/run.sh --dumps
  DIR/admission --source DIR --build DIR`, `.../write/run.sh --all` (modes
  `--axioms --fixtures --digest --gaps --docs --negative`),
  `.../writereq/run.sh --all` (modes `--axioms --fixtures --digest --docs
  --negative`), `.../environment/run.sh` (default base rows; modes `--census
  --docs --negative --only`), `.../backend/run.sh` (default base rows; `--all`
  selects `--docs --negative`, with `--only`), `.../pilot/run.sh --all` (modes
  `--axioms --fixtures --digest --docs --negative`), and
  `.../pinned/run.sh --axioms --nosorry --pin --docs --negative`,
  `.../pinned/run.sh --witness-axioms --witness --witness-negative`, and
  `.../pinned/run.sh --regenerate --dumps DIR --nss DIR --source-checkout DIR
  --source-root PATH --build-root PATH` (`--pin` defaults to the recorded
  worker input roots when those inputs are omitted), and `.../totality/run.sh
  --all` (modes `--axioms --fixtures --digest --docs --negative`). A receipt built from one of
  these modules takes its trace from `.lake/build/lib/lean/<path>/<Module>.trace` (no
  `.olean.` infix), copied as `module.olean.trace`, and a build helper that caps
  CPU takes a systemd `CPUQuota` percentage (`1600%` for 16 cores), not a core
  count. The modules are the bridge modules under `Sealean/Newuidmap/Bridge/`,
  including the published boundary module `Sealean/Newuidmap/Bridge/Publication.lean`;
  the record is `docs/newuidmap.md` §13–§19 plus
  `docs/planning/newuidmap-semantics-final.md`, and the observed rows are on the
  item pages. The semantics-coverage gate is `bash
  tests/frontend/semantics-coverage/run.sh --ladder --negative`,
  `... --replay --dumps DIR/admission --source DIR --build DIR`, `... --docs`
  and `... --axioms`; the `--bodies`, `--dumps` and `--replay` modes need the
  recorded admission dumps, the pinned shadow-utils tree and the configured
  build.

## Allowed axioms

Every theorem may depend only on `propext`, `Classical.choice` and `Quot.sound`.
`sorryAx` is not allowed. Any further axiom must be recorded here before it is
used, and every theorem that a contract rests on gets `#print axioms` evidence
in `Sealean/Checks.lean`.

## Checks as contracts

`Sealean/Checks.lean`, `Sealean/Examples/StoreByte.lean` and
`tests/checks/axioms.sh` are contracts: an implementation does not edit a check
to make it pass. A change to the semantics updates the prose in
`docs/c-semantics.md` and the consumer together, with the prose normative.

## Scope

This repository models C semantics and the contract language over it. It does
not generate code, lower to LLVM, or claim correspondence to a C compiler or a
machine. A change that adds a compiler/lowering claim does not belong here
without an explicit scope decision recorded in `docs/planning/ROADMAP.md`.
