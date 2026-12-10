# Repository instructions

Pins: Lean `4.35.0` (`lean-toolchain`). There are no Lake dependencies and no
nix dev shell; `lake build` is the whole build.

## Build and checks

- Build: `lake build`. With an elan install, invoke `~/.elan/bin/lake` or put
  `~/.elan/bin` on `PATH` so `lean-toolchain` selects 4.35.0.
- Axiom and executable checks: `bash tests/checks/axioms.sh`. It re-elaborates
  `Sealean/Checks.lean`, runs the `#guard` facts, and requires every
  `#print axioms` report to name only the allowed set. `LAKE=/path/to/lake` may
  be set when the pinned `lake` is not on `PATH`.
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
