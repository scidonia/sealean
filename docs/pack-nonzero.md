# Pack-nonzero source kernel

`Sealean/C/Source/PackNonzero.lean` binds the pinned preprocessed C translation
unit `c/pack_nonzero.c` to an emitted source term and proves its
total-correctness contract over the independent source semantics
(`Sealean.C.Source.Exec.SStep` / `SRunN`).

## Pinned source and emitted term

- `c/pack_nonzero.c` is the preprocessed translation unit with the line marker
  `# 1 "c/pack_nonzero.c"`, the explicit typedefs
  `typedef unsigned char uint8_t;` and `typedef unsigned long uint64_t;`, and
  `pack_nonzero(uint8_t *src, uint64_t n, uint8_t *dst, uint64_t cap)` as the
  nonzero-byte pack routine. Its SHA-256 is
  `ed7792fd2a849c17a67ee59b8d25c239291417abbdd1f5fc4f7d585f5f598444`.
- `candidateProgram cPackProgram` reads the file through
  `include_str "../../../c/pack_nonzero.c"` with entry `"pack_nonzero"` and
  signature `([.ptr .u8, .u64, .ptr .u8, .u64], .u64)`. It emits the literal
  program term, the kernel-checked verdict `cPackProgram_check :
  checkProgram cPackProgram = true`, and the typing theorem
  `cPackProgram_typed : ProgramTyping cPackProgram` through
  `checkProgram_sound`.

## Contract vocabulary

- `packByte? m b o` is the concrete byte at `(b, o)`, or `none`.
- `packBytes? m b o n` reads `n` consecutive bytes as a `List UInt8`.
- `retainedBytes x` is `x.filter (fun b => b != 0)`.
- `cPackPre sb db so doff n cap args m` pins the four argument values, live
  distinct source and destination blocks, `n ≤ cap`, `cap < 2^64`, initialized
  source and destination ranges, and writable destination bytes.
- `cPackPost sb db so doff n cap args m v m'` states the returned count, the
  retained destination prefix, and source preservation.
- `cPackContract sb db so doff n cap` packages the pre/post conditions with the
  fixed footprint `Sealean.Contracts.Footprint.range db doff cap`, no permitted
  faults, and no assumptions.

## Theorems

- `Sealean.C.Source.cPack_satisfies` proves
  `SequentialContract.Satisfies (cPackContract sb db so doff n cap)
  defaultExternRegistry cPackProgram "pack_nonzero"` for every block, offset,
  length and capacity: from the precondition there is a returning run, the
  retained postcondition holds, the heap agrees outside the destination range
  in the `SequentialContract` footprint, no source fault halts, and the empty
  assumption list is vacuously visible in the default registry's trust
  boundary.
- `Sealean.C.Source.cPack_result` is the retained post, frame and all-maximal
  run corollary: from `cPackPre`, some `SourceResult` is returned by every
  maximal source run, satisfies `cPackPost`, and the start and final heaps agree
  outside `Footprint.range db doff cap`.

The source-level statement and loop rules used by the proof live in
`Sealean/C/Source/Rules.lean`. That module also relocates the generic helpers
`sRunN_append` (from `CallPath.lean`) and `plugK`, `SResume_not_ret`,
`SResume_plug_step`, `SResumeRet_plug_step`, `SStep_plug_step` and
`SRunN_plug_step` (from `Compose.lean`) without changing their full names;
`CallPath.lean` and `Compose.lean` import `Rules.lean` and no longer define
copies. The generic rules cover sequence, block, conditional, declaration,
local assignment, heap store, return, and a counted-loop invariant/variant
rule built on `SRunN`. They reuse the frame lemmas in
`Sealean.Contracts.Frame` and the determinism facts in
`Sealean.C.Source.SourceRun`.

## Trust boundary

The theorem is about the term emitted by `candidateProgram` from the pinned
bytes of `c/pack_nonzero.c`. The parser, translator, `emitProgramExpr` and
`checkProgram_sound` are the trusted front end; the kernel checks the emitted
term's verdict and typing, not correspondence to Clang, ISO C or machine code.
Changing `c/pack_nonzero.c` changes the emitted term and invalidates the proof.
`tests/pack/check.sh` pins the fixture SHA-256, scans the owned Lean files for
`sorry`, compiles the fixture and an LP64 width/signedness probe with Clang as
a diagnostic (recording the Clang version and flags), and requires every
`#print axioms` report for the emitted theorems, contract theorems and exported
source rules to name only `propext`, `Classical.choice` and `Quot.sound` with
no `sorryAx`. Clang acceptance is a diagnostic, not a theorem.

## Checks

Run on a machine with the Lean toolchain and `lake`:

```bash
lake build Sealean.C.Source.Rules Sealean.C.Source.PackNonzero
bash tests/pack/check.sh
bash tests/checks/axioms.sh
```

`tests/pack/check.sh` builds both modules, scans for `sorry`, checks the fixture
digest and marker, runs the Clang diagnostic, and checks the `tests/pack` axiom
census. `tests/checks/axioms.sh` covers the same declarations through
`Sealean/Checks.lean`. `bash tests/public-contract/check.sh` is the regression
check that the relocated `CallPath` and `Compose` helpers still build and
elaborate their callers.
