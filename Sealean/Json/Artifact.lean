/-
The proved model producer at the benchmark's configuration.

`benchmarkLimits` transcribes the limits the measured harness passes:
`experiments/json-bench/bench_flat.c` calls the producer with
`1u<<20, 128, 1u<<20` for max input, depth and tokens, and the corpus generator
`probes/bench/flat/corpus/gen.py` (lean-llvm `649ec5b`) uses `MAX_DEPTH = 128`
and `MAX_TOKENS = 1048576`. The identity record
`experiments/json-bench/artifact-identity.tsv` pins both files and the literal.

What is claimed: the D5 theorem `specCorrect_walkReference` instantiated at
exactly those limits, its 30-bit side condition discharged, and the supporting
facts the harness's call shape uses. What is not claimed: no theorem here
relates `kernel/json/tape_flat.c` to `Walk.walkObservation`, equates the
compiled walk with the model, or constructs Lean-LLVM's parser. The limits are
transcribed from the harness and generator, not extracted from the C; the
compiled producer remains the open premise recorded in
`docs/json-correctness.md`.
-/

import Sealean.Json.Main
import Sealean.Json.Abi

set_option maxRecDepth 1000000

namespace Sealean.Json

/-- The benchmark's limit triple: max input `1u<<20`, max depth `128`, max
tokens `1u<<20`, transcribed from `bench_flat.c`'s producer call and `gen.py`'s
`MAX_DEPTH`/`MAX_TOKENS`. -/
def benchmarkLimits : Examples.Limits := ⟨1048576, 128, 1048576⟩

/-- The 30-bit input bound the walk simulation needs, discharged at the
benchmark limits. -/
theorem benchmarkLimits_maxInput_lt_two_pow_30 :
    benchmarkLimits.maxInput < 2 ^ 30 := by
  decide

/-- Every document the benchmark limits accept is short enough for the walk's
record fields and its simulation theorem. -/
theorem withinLimits_length_lt_two_pow_30 {bs : Bytes} {v : Examples.JValue}
    (h : Examples.withinLimits benchmarkLimits bs v) : bs.length < 2 ^ 30 := by
  have hb : bs.length ≤ benchmarkLimits.maxInput := h.1
  simp [benchmarkLimits] at hb ⊢
  omega

/-- The harness's call passes `cap = n` and the documented precondition
`max_tokens ≥ n`; at the benchmark limits this holds for every input the
producer accepts. -/
theorem benchmarkLimits_capacity {n : Nat} (h : n ≤ benchmarkLimits.maxInput) :
    n ≤ benchmarkLimits.maxTokens := by
  simp [benchmarkLimits] at h ⊢
  omega

/-- The model's status octet for success, matching the recorded C constant
`TAPE_STATUS_OK 0` (`kernel/json/tape_native.h`). -/
theorem statusCode_ok : Abi.statusCode .ok = 0 := rfl

/-- **The proved producer at the benchmark's configuration.** The D5
composition instantiated at exactly the limits the measured harness passes.
This aligns the model's configuration with the benchmark; it says nothing about
the compiled C walk. -/
theorem benchmark_specCorrect :
    SpecCorrect (walkReference benchmarkLimits benchmarkLimits_maxInput_lt_two_pow_30)
      (cProducer benchmarkLimits) :=
  specCorrect_walkReference benchmarkLimits benchmarkLimits_maxInput_lt_two_pow_30

/-! ## Non-triviality witness at the benchmark limits -/

/-- The composed contract's completeness half at the benchmark limits: the
producer's status on the canonical two-byte number document is success. -/
example : ((cProducer benchmarkLimits).run Examples.w2Doc.bytes).status = .ok :=
  (specCorrect_walkReference benchmarkLimits benchmarkLimits_maxInput_lt_two_pow_30).2
    Examples.w2Doc.bytes
    (Examples.JValue.num [0x31, 0x32])
    ⟨Examples.w2Doc.toks, Walk.tokenize_canonical (by decide) Examples.w2_valid,
      Examples.w2_valid⟩
    ⟨by decide,
      by rw [← Examples.depth_eq Examples.w2_jv, Examples.w2_depth]; decide,
      by rw [← Examples.tokenCount_eq Examples.w2_jv, Examples.w2_tokenCount]; decide⟩

#print axioms benchmarkLimits_maxInput_lt_two_pow_30
#print axioms withinLimits_length_lt_two_pow_30
#print axioms benchmarkLimits_capacity
#print axioms statusCode_ok
#print axioms benchmark_specCorrect

end Sealean.Json
