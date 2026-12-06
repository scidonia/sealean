# SeaLean handoff: a totally correct JSON parser written in C

**Baseline:** 6 December 2026, `scidonia/sealean` `main` at [`09d80ca`](https://github.com/scidonia/sealean/commit/09d80ca9ed3a046d98eca9abc97862ea1ff2290a).

## Deliverable

Ship a complete scalar JSON parser written in C, with a Lean theorem about execution of the exact shipped C entry point. For every byte sequence admitted by its C buffer contract, the call terminates, is fault-free, respects the caller’s memory, and produces the specified result. On success it returns a source-backed tape whose decoded value and ordered token spans agree with the Lean-LLVM reference. Syntax refusal and limit outcomes follow the chosen reference policy.

Use caller-provided tape and nesting storage for the first implementation. Pin one limit configuration initially and state it in the theorem. Document the input lifetime required by a source-backed tape. Keep the existing SIMD benchmark as a separate artifact with its own proof obligation.

## Starting point

| Component | Evidence at the baseline |
| --- | --- |
| Operational semantics | `stepFun` is executable. `Step_stepFun` and `run_sound` turn successful interpreter runs into relational derivations. [Interpreter](https://github.com/scidonia/sealean/blob/09d80ca9ed3a046d98eca9abc97862ea1ff2290a/Sealean/Semantics/Run.lean) |
| Scanner | `skip_totalCorrect` gives a finite execution returning `n` with the original heap, under `i ≤ n < 2^64`. A separately kernel-checked derivation shows `skip(0, 1)` can also fault with `addressOfLocal`. The heap-store fault constructor accepts local lvalues. The repository build and axiom checks passed in the prior review. [Scanner theorem](https://github.com/scidonia/sealean/blob/09d80ca9ed3a046d98eca9abc97862ea1ff2290a/Sealean/Examples/Skip.lean#L219-L237) · [Assignment rules](https://github.com/scidonia/sealean/blob/09d80ca9ed3a046d98eca9abc97862ea1ff2290a/Sealean/Semantics/Step.lean#L79-L91) |
| JSON agreement | `specCorrect_of_agrees` is axiom-free. The Lean-LLVM reference supplies grammar correctness. The SeaLean document maps the reference fields and names the outstanding implementation proof. [JSON proof status](https://github.com/scidonia/sealean/blob/09d80ca9ed3a046d98eca9abc97862ea1ff2290a/docs/json-spec.md#L141-L209) |
| C artifact | The benchmark builds `leanllvm_json_tape_flat` from Lean-LLVM `649ec5b`. This body needs calls, structs, allocation, and vector operations beyond the current SeaLean subset. The separate Lean-LLVM pinned-IR effort also has an open entry-to-return proof. [C benchmark](https://github.com/scidonia/sealean/blob/09d80ca9ed3a046d98eca9abc97862ea1ff2290a/experiments/json-bench/README.md) · [Pinned-IR status](https://github.com/scidonia/lean-llvm/commit/8ccd7dbd7c049f9f1b18481a62da32253ed9a847) |

## Implementation order

1. **Close the semantics gap.** Restrict all heap-assignment rules to nonlocal lvalues. Prove `Step s o ↔ stepFun s = o`, including continuation unwinding, then lift determinism to terminal outcomes. Package the implication from `SatisfiesTotal` to `Verified` under that determinism result. Upgrade the scanner example and add a regression asserting that `skip(0, 1)` cannot reach `addressOfLocal`.
2. **Connect real C to the proof on the first slice.** Check in the parser’s C translation unit and a reproducible elaboration or translation-validation step for the supported subset. Bind the proof to the generated or checked body, with function identity, parameter types, widths, layout, and any trusted frontend assumptions explicit. Prove an entry-to-return slice for whitespace followed by `null`, including end-of-input, writing a tape record, and checking the output extent. State the slice’s restricted input domain explicitly. Include an invalid-input return and one resource-limit return to exercise the API. Require the proof or source check to fail when the C body changes in a way that invalidates the claimed behavior.
3. **Prove the full scalar parser.** Reuse the reference grammar, limit configuration, decoder and policy theorems. Use a bounded explicit nesting stack and prove invariants for the input cursor, grammar state, stack, committed output count and writable ranges. Cover strings and escapes, UTF-8 and Unicode policy, numbers, literals, arrays, objects and trailing input. Prove a decreasing measure or a step bound that also accounts for transitions that do not advance the cursor. Add only C features the parser needs.
4. **Compose at the C call boundary.** Instantiate the real Lean-LLVM `Reference` in code. Decode the status and initialized records from the final C heap, prove `Agrees` from the execution theorem, and apply `specCorrect_of_agrees`. Reuse the existing token representation or prove a decoder correspondence. If exact refusal payloads are exposed, derive their equality, including error precedence when multiple limits or syntax conditions apply.

## Acceptance criteria

- The final theorem names the shipped C entry and starts from its actual arguments and initial heap. Every admissible call has a finite returning execution, all admitted executions return consistently, and none faults. The proof covers invalid JSON as well as valid JSON. The precondition may constrain memory, buffer sizes and representability. JSON validity belongs in the postcondition.
- Agree on the public resource policy before proving the walk. If capacity and depth are exposed as runtime limits, prove their outcomes. If storage is sized to rule out an outcome, state the bound in the ABI. If an over-length input returns a limit error, the public contract must admit such calls without requiring the payload to be read.
- On success, the record count is within capacity, the reported prefix is initialized and decodable, and the decoded tape agrees with the reference. On refusal, the status and any public error fields satisfy the reference contract. Writes stay within the output and scratch regions, with input and unrelated caller memory preserved.
- A clean build reproduces the checked source-to-model link and proof. Publish the exact theorem, transitive axiom report, source revision, target data model, and trusted compiler and runtime assumptions for any native-binary claim. The premises may state external contracts and correspondence assumptions. The result of parsing must follow from executing the body.

**First merge:** repair assignment determinism and prove the scanner fault-free. **Next integration merge:** prove the first source-linked C slice from entry to returned observation.
