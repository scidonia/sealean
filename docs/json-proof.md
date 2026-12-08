# JSON producer proof report

This page is the final report for the JSON producer proof. It names the theorem
that is proved, the axioms the proof may use, the evidence behind each roadmap
item, the source and artifact identity at each boundary, and the limits of the
claim. It is a status record: the theorem is a statement about a Lean model, and
it is not a statement about a compiled program.

**Verdict.** The model-side proof is complete at the benchmark's configuration.
`Sealean.Json.benchmark_specCorrect` proves `SpecCorrect` of the model producer
`cProducer benchmarkLimits` against the canonical walk reference at exactly the
limits the measured harness passes. The general reference premise is a
hypothesis, not a theorem about Lean-LLVM's parser. **The compiled C producer and
the benchmarked binary are not verified**; the open boundary is section 5.

## 1. The theorem

```lean
theorem Sealean.Json.benchmark_specCorrect :
    SpecCorrect (walkReference benchmarkLimits benchmarkLimits_maxInput_lt_two_pow_30)
      (cProducer benchmarkLimits)
```

`Sealean/Json/Artifact.lean:63`. Read against `Sealean/Json/Contract.lean`:

- `cProducer l` is the model producer, `run := Walk.walkObservation l`
  (`Sealean/Json/Correct.lean:10`, `Sealean/Json/Walk.lean:587`). It is Lean
  code, not the compiled C entry.
- `walkReference l hmax` is the canonical reference constructed in
  `Sealean/Json/Correct.lean` from the walk's status, tapes and refusals; it is
  not Lean-LLVM's parser.
- `benchmarkLimits` is `⟨1048576, 128, 1048576⟩`
  (`Sealean/Json/Artifact.lean:31`), transcribed from the harness call
  `1u<<20, 128, 1u<<20` in `experiments/json-bench/bench_flat.c` and from
  `MAX_DEPTH = 128`, `MAX_TOKENS = 1048576` in the corpus generator. The limits
  are not extracted from the C.

### Composition chain

The theorem is the last link of one chain. In construction order:

1. `specCorrect_of_agrees` (`Sealean/Json/Contract.lean:204`) turns the
   implementation obligation `Agrees r p` into `SpecCorrect r p`. It is
   `correct_of_agrees` (`:144`) together with `complete_of_agrees` (`:193`);
   both consume only the reference's own proved `sound`, `complete`, `invalid`
   and `error_not_ok`.
2. `cProducer_agrees_of_premise` (`Sealean/Json/Correct.lean:279`) supplies
   `Agrees r (cProducer l)` from the five-field `ReferencePremise l r`
   (`Sealean/Json/Correct.lean:16`) through the acceptance branch
   `cProducer_agrees_accept` and the refusal branch `cProducer_agrees_refuse`.
3. `specCorrect_of_premise` (`Sealean/Json/Main.lean:29`) applies step 1 to
   step 2.
4. `specCorrect_walkReference` (`Sealean/Json/Main.lean:41`) discharges the
   premise with `walkReference_premise`, leaving only the 30-bit input bound
   `l.maxInput < 2 ^ 30`.
5. `benchmark_specCorrect` (`Sealean/Json/Artifact.lean:63`) instantiates step 4
   at `benchmarkLimits` and discharges the bound with
   `benchmarkLimits_maxInput_lt_two_pow_30`.

The chain written as identifiers is
`benchmark_specCorrect` ← `specCorrect_walkReference` ← `specCorrect_of_premise`
← `specCorrect_of_agrees` ← (`correct_of_agrees`, `complete_of_agrees`), with
agreement supplied by `cProducer_agrees_of_premise`.

### Conditional and canonical forms

- `specCorrect_of_premise (l) (r) (P : ReferencePremise l r)` is conditional on
  the five fields `acceptedBounded`, `acceptedDocument`, `tokensAgree`,
  `statusAgree` and `refusalAgree`. None of them is proved of Lean-LLVM's
  reference here.
- `specCorrect_leanllvm (l) (L : LeanLLVM l)` is conditional on the whole
  bundle: a `Reference` together with a `ReferencePremise`
  (`Sealean/Json/Correct.lean:36`). The bundle is a hypothesis of the theorem;
  nothing in this repository constructs Lean-LLVM's parser or proves its
  premise.
- `specCorrect_walkReference (l) (hmax : l.maxInput < 2 ^ 30)` is the
  unconditional canonical form: `walkReference_premise` proves the five fields
  for `walkReference`, so the reference premise is no longer a hypothesis. The
  bound `hmax` is the only remaining hypothesis.
- `benchmark_specCorrect` is that form at the benchmark limits, with `hmax`
  discharged, so it carries no hypothesis.

## 2. Allowed axioms

Under the gate, every theorem reported in `Sealean/Checks.lean` depends only on
`propext`, `Classical.choice` and `Quot.sound`; `sorryAx` does not appear in any
report. This is the set `AGENTS.md` declares; an axiom outside it in a reported
theorem would be a scope change, not a report choice.

The evidence command is:

```bash
bash tests/checks/axioms.sh
```

It re-elaborates `Sealean/Checks.lean`, runs its `#guard` facts, and rejects any
report naming an axiom outside the allowed set or any `sorryAx`. The gate covers
the theorems printed there and nothing else; a theorem absent from the file,
such as `while_rule` or `call_fixture`, is outside its scope. The final-theorem
and artifact reports are printed at `Sealean/Checks.lean:194-202`:
`Json.specCorrect_of_premise`, `Json.specCorrect_leanllvm`,
`Json.specCorrect_walkReference`, `Json.benchmarkLimits_maxInput_lt_two_pow_30`,
`Json.withinLimits_length_lt_two_pow_30`, `Json.benchmarkLimits_capacity`,
`Json.statusCode_ok` and `Json.benchmark_specCorrect`. The composition theorems
`specCorrect_of_agrees`, `correct_of_agrees` and `complete_of_agrees` report no
axioms at all.

## 3. Evidence for every roadmap item

Status is `proved`, `conditional` or `open` for a theorem; `delivered` marks the
report artifact itself.

| Item | Claim | Evidence | Status |
| --- | --- | --- | --- |
| W0 | Relational step is computable; the fuel runner is sound; `skip` is total correct | `Step_stepFun`, `run_sound` (`Sealean/Semantics/Run.lean`), `Examples.skip_totalCorrect` (`Sealean/Examples/Skip.lean:231`) | proved |
| S0 | Reference/producer interface and its composition | `specCorrect_of_agrees`, `correct_of_agrees`, `complete_of_agrees`; `toyReference_correct` (`Sealean/Json/Contract.lean`); field map in `docs/json-spec.md` section 5 | proved |
| W1 | Generic while rule from an invariant and a decreasing variant | `while_rule` (`Sealean/Proofs/While.lean:45`), applied by the whitespace, number, string, grammar and walk loops | proved |
| M1 | Calls, returns, struct fields and array elements in the semantics | call/return step rules; `Step_stepFun` covers call states; `call_fixture`, `fieldLv` and `indexLv` fixtures (`Sealean/Semantics/Call.lean`) | proved |
| M3 | Allocation and release as extern call contracts | `allocKernel_satisfies`, `freeKernel_satisfies`, `allocPost_fresh`, `allocPost_extent`, `freePost_release`, `allocFree_run` (`Sealean/Semantics/Alloc.lean`) | proved |
| M4 | Extern kernel calls governed by named pre/post contracts | `extern_step_contract` (`Sealean/Semantics/Extern.lean:84`), `stage1Compose_totalCorrect` (`Sealean/Contracts/Extern.lean:56`) | proved |
| B1 | Whitespace scanner total correct at its contract | `Examples.skipWs_totalCorrect` (`Sealean/Examples/Whitespace.lean:528`) | proved |
| B2 | Number scanner: maximal digit run and value bound | `Examples.number_totalCorrect`, `number_value_bound`, `number_maximal` (`Sealean/Examples/Number.lean`) | proved |
| B3 | Literal scanner for `null`, `true`, `false` | `Examples.literal_totalCorrect` (`Sealean/Examples/Literal.lean:1017`) | proved |
| B4 | String scanner: raw, escape and UTF-8 arms, refusals | `Examples.scanString_totalCorrect` (`Sealean/Examples/String.lean:2361`) | proved |
| B5 | Packed record store and its decode | `Examples.emitRecord_totalCorrect` (`Sealean/Examples/Emit.lean:317`), `Json.Abi.decodeRecord_encodeRecord_token` (`Sealean/Json/Abi.lean:274`) | proved |
| C1 | Structural grammar accepts exactly the structural relation | `Examples.grammar_totalCorrect`, `grammar_agreement`, `drive_accept_iff` (`Sealean/Examples/Grammar.lean`) | proved |
| C2 | Full value grammar: relation agreement, limits, refusal offsets | `Examples.observe_correct_complete`, `observe_ok_iff`, `observe_invalid_no_value` (`Sealean/Examples/FullGrammar.lean`) | proved |
| D1 | Four stage-1 units as named extern contracts, bundled with their Lean-LLVM revision pin | `Json.Stage1.masksKernel_satisfies`, `entryKernel_satisfies`, `escapeKernel_satisfies`, `utf8Kernel_satisfies` and their `*Verified` bundles; `stage1`; `leanllvmProvedRevision` (`Sealean/Json/Stage1.lean`) | proved at the contracts; equality to the Lean-LLVM functions is not proved |
| D2 | Tape walk: simulation, record agreement, total emission | `Json.Walk.walk_simulation`, `walk_totalCorrect`, `walk_record_agreement` (`Sealean/Json/Walk.lean`) | model walk proved; the staged-array C traversal is open (limits 1 and 2) |
| D3 | Header, status, refusal payload and record buffer decode to the observation | `Json.Abi.decodeTape_encodeTape`, `decodeTape_projections`, `encodeTape_count` (`Sealean/Json/Abi.lean`) | proved; equality with `decodeNativeOut` is not claimed (limit 3) |
| D4 | Producer agreement on every input | `Json.cProducer_agrees_of_premise`; `cProducer_agrees` (bundle-conditional); `walkReference_agrees` (canonical) | conditional on `ReferencePremise`; proved at the canonical walk reference |
| D5 | `SpecCorrect` from agreement, at the limits | `Json.specCorrect_of_premise` (conditional); `specCorrect_leanllvm` (bundle-conditional); `specCorrect_walkReference` (canonical, unconditional) | conditional in general; proved at the canonical reference |
| D6 | Model configuration aligned with the recorded artifact | `Json.benchmarkLimits_maxInput_lt_two_pow_30`, `withinLimits_length_lt_two_pow_30`, `benchmarkLimits_capacity`, `statusCode_ok`, `benchmark_specCorrect`; identity record and `check-artifact.sh` | model instantiation proved; identity recorded; the measured binary is unhashed (limit 4) |
| D7 | This report: theorem, axioms, boundary record | this page; `bash tests/checks/axioms.sh`; the four limits in section 5 | delivered |

## 4. Sources and artifact identity

Each boundary is identified by the record in
`experiments/json-bench/artifact-identity.tsv`. A row classed `recorded` is
recorded, not verified; `check-artifact.sh` never treats it as verified.

### Lean model sources

| Module | sha256 (`model.file.*`) |
| --- | --- |
| `Sealean/Json/Walk.lean` | `168655dc86acddfc8f56a46ec0e3f828672aa9c5b778d52839588d508aad04f2` |
| `Sealean/Json/Correct.lean` | `4808a96c6f72a7d099bd2aee9bc8528cd29f3eeb7b85e9284552599bcfcd319d` |
| `Sealean/Json/Main.lean` | `cb5012bc39b392180bcfa7b15ec3eafdd3b6dec9ff4d4033c31b98351cc2350b` |
| `Sealean/Json/Artifact.lean` | `e8ff011c1c7252d55404c90156fc03c6a736b33a5d242594e96a14fa9d53de5e` |
| `Sealean/Json/Abi.lean` | `6555d045f13417257a32fd47b1c28a7ab1886a5de71cd11787ccc27bb6a3a80c` |
| `Sealean/Examples/FullGrammar.lean` | `2d35f07dafb1f349898ed260fe6e60a6405910314a67d378d6c710ab99d4d7dc` |

`Sealean/Json/Contract.lean` and `Sealean/Json/Stage1.lean` are tracked sources
of this repository; the identity record carries no `model.file.*` row for them,
so no hash is claimed here. They are identified by the repository revision that
contains them.

### C producer at lean-llvm `649ec5b`

Revision `649ec5b3c1e7a2072c5c17715ed41ffda6a07e2a`, tree
`1421e461e1aec609c4e16b6398f5048a8da6282a`, `kernel/json` tree
`ec3d5a8b26933580902fb0c4b9bd2613f52d800f`.

| Translation unit | sha256 (`producer.file.*`) |
| --- | --- |
| `kernel/json/s1_block.c` | `892775bd5ddd5695ad34396968487da1347ba30c03519323a3908c9c42c3ef88` |
| `kernel/json/entry.c` | `91cf17437c104a52d310067afd62ffa71a28848cb2370be304e6cded6af6e2d0` |
| `kernel/json/escape.c` | `3dda2c9f5b926681a93ca135c11b3f7f584c52a9ad69dd37b41b7793a4820834` |
| `kernel/json/utf8.c` | `382a933422f19c36e54f24f260af6ce9a347cea8763639d95e99d75b15221793` |
| `kernel/json/tape_native.c` | `b27ca8229b437ad85569f39312b993c85b789efd55264a42b1cdd9318083cb8a` |
| `kernel/json/tape_flat.c` | `e3d0e37a14511dedad8ac199a0db5dba671d657401b2fe6cf720ff5d99bd7155` |
| `kernel/json/tape_flat_walk.c` | `93bb66f320c71406f7cadc133c3c4fe6e5417555d931560b67ef914bd4160b72` |
| `kernel/json/tape_flat_walk_empty.c` | `ac5a5041be896b26391027f1c7002cc64815245c5426bb63b3f6ee98304635ad` |

The ten reachable headers (`s1_block.h`, `s1_block_impl.h`, `entry.h`,
`escape.h`, `utf8.h`, `tape_native.h`, `tape_bodyscan.h`, `tape_sink.h`,
`tape_flat.h`, `stage2.h`), the two conditional headers (`tape_pos.h` inside
`TAPE_WALK_STREAM`, which the build does not define, and `tape_deliver.h` inside
`FLAT_DELIVER`, default 0) and the two textually included sources
(`tape_walk.c` included by `tape_native.c`, `stage2.c` included by the walk
units) are recorded under `producer.header.*` and
`producer.included-source.*`.

The build is `clang version 21.1.8` with the flags recorded under
`build.cflags.*`. The nine linked objects are the six base objects
(`s1_block.o`, `entry.o`, `escape.o`, `utf8.o`, `tape_native.o`, `tape_flat.o`)
and the three walk variants (`walk_nopol.o`, `walk_pol.o`, `walk_empty.o`), as
`build.link.objects` records.

### Corpus and generator

- Generator `probes/bench/flat/corpus/gen.py`, sha256
  `d5aa5885e9e4039975ef0d218790a254a2de8097cce96bc2d876596e66fb8c7f`, with
  `MAX_DEPTH = 128` and `MAX_TOKENS = 1048576`.
- Manifest `probes/bench/flat/corpus/manifest.tsv`, sha256
  `890bda80e88f40e3b916591b31191e68978c7be3f804360042b406668163c3a2`; maximum
  tags column `1040387`.
- Ten documents, sha256 under `corpus.document.*`:

| Document | sha256 |
| --- | --- |
| `api-64k.json` | `db981bf152d5614ef1e915ebe18459852d92653d54562ef01339004f8bdcfeb7` |
| `config-16k.json` | `91bda9527eac9f07f02df032b92eeaaeb107a1a62d084ede830edf09e79a6dfe` |
| `dense-1m.json` | `12d2e86112941982c03b53d23912822578a97ecb3c2975d3d04ad9c269288d65` |
| `escaped-1m.json` | `818b98acc80a14c2453502c3fde40a680a05873c8cea6e22a2ccf45fde13317f` |
| `escaped-32k.json` | `db178e7697c2cf13003e964b69d48c7ca4c328441ff62529e07b48c038f10008` |
| `geo-64k.json` | `ef26f961e3b47f7676da6a4536a9bda38caa449f9808a14fa80663ebdea549f1` |
| `log-64k.json` | `3f3a996334787ebfa28204ed14e19dd3eadbd4a3ada87b33d05d68a2777c5f2e` |
| `nested-1m.json` | `c0100892efc7a717f47c17c7d39d84ba793f3f88084b08385d59b13b4838ca4b` |
| `numeric-1m.json` | `1f5e881d4a6b87d7fca20eea79b1ef159d7aec84e6d941bbc5d645181045c4ca` |
| `unicode-32k.json` | `7b2350e885d57349e7c0969ae33883451583e13880781dad590f0889b178c1fb` |

The corpus tags and digests use their own vocabularies: the generator's
structural ASCII tag bytes and its FNV-1a-64 fold are distinct from
`Sealean.Json.Abi.Kind` and from the harness's fold over 64-bit record words.

### Harness

Repository files, sha256 under `harness.file.*`:

| File | sha256 |
| --- | --- |
| `experiments/json-bench/bench_flat.c` | `d8b29db030e2a6e62ce92523eb17dd3daac215f8d43e62eae700cec1b414379f` |
| `experiments/json-bench/build.sh` | `f2041e9f74a05282ff76fdc76524d73f717dc9bccf5e25b12423879dfa97303f` |
| `experiments/json-bench/run.sh` | `4ef9c35c060d2c2efd0c84776c5bd8a732ddc443a11c663ac87d883eac328c4e` |
| `experiments/json-bench/summary.py` | `7f1e383cb2f3e672f5849252ba366c4447f20ad439430a13b53270a88c79f10b` |
| `experiments/json-bench/reproduce-flat.sh` | `1886e35dad0be78a18ef62316484ae92765c3b9f2ca032970d053d9abdf9e67a` |
| `experiments/json-bench/results/matrix-cpu.tsv` | `6d3319be94579986de0d6592f64c54d45e59ba38873e20926866c7183be17bfa` |
| `experiments/json-bench/bench_simdjson.cc` | `7f6fb2f650a7bb4c8d9a9566ae2e7582445ef9242b7b5e3fccb0755350afd1b2` |
| `experiments/json-bench/bench_simdjson_od.cc` | `3ca59fb638de7d9e185b2171d220fa3adc2011a5d228a050cf3104a9edebcfed` |
| `experiments/json-bench/bench_yyjson.c` | `3daaecdc6b941e4ca9d8ab66f6d57f01e802735a051002b20ff03388de2b62f0` |

### Binaries

- Reproduced by `reproduce-flat.sh` under `nixpkgs#clang` 21.1.8:
  `f51dd082f847e75ac26e0c63e6f491827fcef7f82f0c3d8403076f964bf5dfcb`
  (`binary.bench_flat.sha256.reproduced`, class `runtime`).
- Host-override link (same rerun rows):
  `ec41080684b640e185f1de7430c2cc3f80af32b4f765ad31b1c25d1bc959a141`
  (`recorded`).
- Default `build.sh` recipe (not executable on this host):
  `8f85be091ca4497bfa1f43b1810a0ee472f8a850444bc94b167771099dacc086`
  (`recorded`).
- Original measured binary: `unrecorded` (`binary.original.sha256`). It was
  never hashed and no longer exists; `results/matrix-cpu.tsv` carries timings
  only.

## 5. The trust boundary

The theorem is a model theorem at the benchmark limits. Four limits bound it,
and no theorem closes any of them.

1. **The compiled staged-array walk is not linked to the model.** No theorem
   relates `kernel/json/tape_flat.c` or `kernel/json/tape_flat_walk.c` at
   lean-llvm `649ec5b` to `Walk.walkObservation`. The identity record's
   `model.c_walk_link` row says `open`; the module header of
   `Sealean/Json/Walk.lean` and `docs/json-correctness.md` record the same gap.
2. **No lemma ties the stage-1 arrays to token boundaries.**
   `Stage1.entryPositions` and `Stage1.stagedEscapes` are not proved to delimit
   the tokens the walk emits; the correspondence from entry/escape positions to
   token starts and ends is an explicit open gap (`Sealean/Json/Walk.lean`
   header, `Sealean/Json/Stage1.lean`).
3. **Lean-LLVM's native decoder equality is not claimed.** The ABI decoding in
   `Sealean/Json/Abi.lean` models the documented layout; it is not proved equal
   to `decodeNativeOut` (`Sealean/Json/Abi.lean` header,
   `docs/json-correctness.md`).
4. **The measured binary was never hashed.** The recorded run's binary no longer
   exists and no hash was recorded. The reproduced
   `f51dd082f847e75ac26e0c63e6f491827fcef7f82f0c3d8403076f964bf5dfcb` is a
   reproduction, not the measured binary; its matching per-document
   status/count/digest is an identity observation, not a performance result
   (`binary.original.sha256` = `unrecorded`,
   `binary.bench_flat.sha256.reproduced`).

**The compiled producer and the benchmarked binary are not verified.** The
proved object is the Lean producer model `cProducer`, not the C function
`leanllvm_json_tape_flat`; the benchmark measured a binary that is not tied to
the proof. The `ReferencePremise` is not proved of Lean-LLVM, so
`specCorrect_leanllvm` remains conditional. In keeping with `AGENTS.md`'s scope,
this report claims no compiler, lowering or machine correspondence: Sealean
models C semantics, it does not lower to LLVM, and the artifact record is an
identity record rather than a refinement proof.

For the shipped scalar `json_parse` entry the ABI contract is proved at the
source-semantics boundary (`docs/c-json-parser.md`); the open rows above concern
the benchmarked producer `tape_flat.c`, which that theorem does not cover.

## 6. Reproduction

Build and axiom evidence:

```bash
lake build
bash tests/checks/axioms.sh
```

The record checks:

```bash
bash experiments/json-bench/check-artifact.sh --repo-only
bash experiments/json-bench/check-artifact.sh --lean-llvm /path/to/lean-llvm
bash experiments/json-bench/check-artifact.sh --corpus /path/to/corpus \
  --binary /path/to/bench_flat
bash experiments/json-bench/check-artifact.sh --rerun experiments/json-bench/results/flat-repro.tsv
```

`--repo-only` checks the tracked hashes, the `bench_flat.c` limit literal, the
matrix header and its 90 rows, the key set, and the `unrecorded`/`open` rows.
`--lean-llvm` reads the producer and corpus from git objects at `649ec5b`;
`--corpus` and `--binary` need an extracted corpus and a built binary; `--rerun`
compares a rerun TSV while ignoring `ns`. Exit 0 means every selected row
matched, 1 names the mismatching rows, and 2 means a malformed record or
unusable input.

Reproduce the flat arm under the recorded toolchain (requires a sibling
lean-llvm checkout containing `649ec5b`):

```bash
LEAN_LLVM=/path/to/lean-llvm nix shell nixpkgs#clang --command \
  bash experiments/json-bench/reproduce-flat.sh
```

The script reads `git archive 649ec5b kernel/json` from the lean-llvm checkout,
never its worktree, and the corpus from the same revision; it builds the flat
objects, runs the ten documents once each, prints the binary path and sha256, and
writes `results/flat-repro.tsv`. Its per-document status, count and digest are
the recorded identity observation; `ns` is host-dependent and not compared.

The benchmark result is in `experiments/json-bench/README.md`; the complete
specification and its instantiation are in `docs/json-spec.md`; the proof status
without the per-item detail is in `docs/json-correctness.md`.
