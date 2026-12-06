# JSON benchmark: the lean-llvm flat producer against simdjson and yyjson

This is the measurement half of the JSON experiment. It compares lean-llvm's
flat validate-only C producer (`kernel/json/tape_flat.c` and the four stage-1
units) with simdjson's DOM parse and yyjson's parse, each doing a full recursive
digest of the document.

The producer is taken from lean-llvm revision `649ec5b`, the last revision that
carries the measured flat lane; the current lean-llvm tree removed
`tape_flat.c`. Nothing in the sibling checkout is modified: `build.sh` reads it
with `git archive`.

## Work performed

| Arm | What is timed |
| --- | --- |
| `flat` | `leanllvm_json_tape_flat` over the document, then an FNV-1a fold over the emitted 64-bit records |
| `simdjson` | one simdjson 5.1.1 DOM parse, then a recursive traversal hashing every key, string, number and boolean |
| `yyjson` | one yyjson 0.13.0 parse, then the same recursive traversal |

All three read the whole document and traverse every value; none is allowed to
elide the work. They are not byte-identical workloads: the producer emits
tokens with source spans while the two libraries traverse a DOM, so the digest
functions differ. The ratios are therefore a comparison of parse-plus-digest
cost, not of an identical instruction sequence.

The simdjson on-demand arm is also built (`bench_simdjson_od.cc`). In this
harness it was not faster than the DOM arm (`api-64k`: about 400 µs on-demand
against 266 µs DOM), so it is not used for the table. That is a property of this
traversal, not a claim about simdjson: the repository's tuned comparator uses
on-demand, and the recorded results in
`lean-llvm/docs/json-competitor-remeasure.md` are mixed (held-out six:
ours/simdjson 0.910, ours/yyjson 0.895; frozen remeasure six: 1.162 and 1.079).

## Clock

The recorded host was heavily loaded (load average about 31 on an 8-core
machine), and wall-clock timings were dominated by descheduling. The arms use
`CLOCK_PROCESS_CPUTIME_ID`, which removes descheduling but still includes
frequency scaling and cache contention. Ratios are same-session; absolute times
are not portable.

## Recorded result

`results/matrix-cpu.tsv` is the raw run: 10 documents × 3 rounds × 3 arms,
11 timed repetitions per call, `taskset -c 0`, process CPU time. Medians:

| document | flat µs | simdjson µs | yyjson µs | flat/simdjson | flat/yyjson |
|---|---:|---:|---:|---:|---:|
| api-64k | 157.4 | 265.6 | 409.4 | 0.593 | 0.384 |
| config-16k | 48.1 | 68.8 | 76.1 | 0.699 | 0.633 |
| dense-1m | 3,880.8 | 3,999.1 | 4,126.4 | 0.970 | 0.940 |
| escaped-1m | 2,985.9 | 4,621.1 | 5,643.9 | 0.646 | 0.529 |
| escaped-32k | 72.5 | 117.3 | 155.4 | 0.618 | 0.466 |
| geo-64k | 300.5 | 502.4 | 502.5 | 0.598 | 0.598 |
| log-64k | 119.0 | 238.1 | 305.9 | 0.500 | 0.389 |
| nested-1m | 7,197.8 | 11,947.2 | 8,066.3 | 0.602 | 0.892 |
| numeric-1m | 4,223.2 | 7,904.8 | 7,564.8 | 0.534 | 0.558 |
| unicode-32k | 81.9 | 108.2 | 123.5 | 0.756 | 0.663 |

Geometric mean: **0.641** against simdjson DOM and **0.580** against yyjson;
worst document 0.970 and 0.940. Under this instrument the producer is faster on
every document of this corpus. It is not a universal claim: the comparator is
the DOM arm, the corpus is the flat corpus, and the repository's frozen scoring
record is mixed.

## Reproduction

```bash
# clang/clang++ and a nix store for simdjson; a sibling lean-llvm checkout.
CC=clang CXX=clang++ LEAN_LLVM=../lean-llvm bash build.sh
CORPUS=../lean-llvm/probes/bench/flat/corpus bash run.sh > measure.tsv
python3 summary.py measure.tsv
```

`build.sh` realises `nixpkgs#simdjson` and `nixpkgs#simdjson.dev` when
`SIMDJSON_DEV`/`SIMDJSON_LIB` are unset, and fetches yyjson 0.13.0, checking the
tarball's sha256 (`34e0f62a…`). The producer's sources are the tracked files at
lean-llvm `649ec5b`; the corpus is the sibling checkout's
`probes/bench/flat/corpus` (the generated files are not tracked).

The recorded run used clang 21.1.8, simdjson 5.1.1, yyjson 0.13.0, and the
ten documents of that corpus. The raw TSV is the evidence; this file is the
summary.

## Artifact identity

`artifact-identity.tsv` records the identity of the measured configuration: the
lean-llvm revision `649ec5b` (commit and tree ids), the eight producer
translation units, the ten reachable headers, the two conditional headers, the
two quoted-included sources, the corpus generator, manifest and ten documents,
the Sealean harness and model sources, the build flags and compiler version, the
nix-reproduced binary, and the per-document rerun status/count/digest. Every row
is classed `repo`, `git`, `runtime` or `recorded`; `check-artifact.sh`
recomputes the first three and never treats `recorded` as verified.

The limits the harness passes are transcribed, not extracted: `bench_flat.c`
calls the producer with `1u<<20, 128, 1u<<20`, and `gen.py` uses
`MAX_DEPTH = 128` and `MAX_TOKENS = 1048576`. `Sealean/Json/Artifact.lean`
defines `benchmarkLimits` as that triple, proves the D5 composition at exactly
those limits, and checks a success witness there. **No theorem relates
`kernel/json/tape_flat.c` to `Walk.walkObservation`**; the compiled producer
remains the open premise, and the record's `model.c_walk_link` row says so.
Nothing here verifies the compiled producer.

Reproduce the flat arm under the recorded toolchain:

```bash
LEAN_LLVM=/path/to/lean-llvm nix shell nixpkgs#clang --command \
  bash experiments/json-bench/reproduce-flat.sh
```

The script reads `git archive 649ec5b kernel/json` from the lean-llvm checkout
(never its worktree) and the corpus from the same revision, builds only the flat
objects with the flags in `build.sh`, runs the ten documents once each, prints
the binary path and sha256, and writes `results/flat-repro.tsv`
(`doc/status/count/digest/ns`; `ns` is host-dependent). The nix-reproduced
binary recorded here is `f51dd082…`, the output this recipe produces under
clang 21.1.8. Two other builds of the same sources are recorded with the same
rerun rows: a host-override link (`ec4108…`) and the default `build.sh` recipe
(`8f85be…`, not executable on this host).

**The original measured binary was never hashed and no longer exists.**
`matrix-cpu.tsv` carries timings only, so the recorded run cannot be tied
bit-for-bit to any binary. The rebuilt `f51dd082…` binary is a reproduction, not
the measured binary; its per-document status/count/digest match, which is an
identity observation, not a performance result. The corpus documents live at
lean-llvm `649ec5b`, not in this repository.

Check the record with:

```bash
bash experiments/json-bench/check-artifact.sh --repo-only
bash experiments/json-bench/check-artifact.sh --lean-llvm /path/to/lean-llvm
bash experiments/json-bench/check-artifact.sh --rerun experiments/json-bench/results/flat-repro.tsv
bash experiments/json-bench/check-artifact.sh --corpus /path/to/corpus --binary /path/to/bench_flat
```

`--repo-only` checks the tracked hashes, the `bench_flat.c` limit literal, the
matrix header and its 90 rows (10 documents × 3 rounds × 3 arms), the key set,
and the `unrecorded`/`open` rows. `--lean-llvm` reads the producer and corpus
from git objects at `649ec5b`; `--corpus` reads an extracted corpus; `--binary`
hashes and runs the reproduced binary; `--rerun` compares the TSV, ignoring
`ns`. Exit 0 means every selected row matched, 1 names the mismatching rows, and
2 means a malformed record or unusable input.
