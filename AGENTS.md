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
