# SeaLean handoff for a totally correct C JSON parser

**Baseline.** SeaLean’s published parser branch is [`dag/c-json-unbounded` at `f901ec9`](https://github.com/scidonia/sealean/commit/f901ec9705b00738f2b3780b8db618b70553dbe0). The additional source checks are in local commit `09494ff` on `review/c-source-proof`. Make that commit available to the implementation checkout before splitting the work. The baseline C entry is `json_parse` in [`c/json_parser.c`](https://github.com/scidonia/sealean/blob/f901ec9705b00738f2b3780b8db618b70553dbe0/c/json_parser.c).

## What we are shipping

A complete scalar JSON parser written in C, with a theorem starting from the actual C translation unit and a caller’s arguments and initial memory. For every admitted byte sequence and output capacity, the call terminates, has defined behavior, preserves the input and unrelated caller memory, and exposes the specified result. On success a caller can recover the exact record count and decode the returned tape to the document’s value and ordered token spans. On refusal the return obeys the documented syntax and resource policy.

Retain the scalar parser, the 30-bit span format and the eight-level nesting limit for the first release. The input bound is `n < 2^30` bytes. State it as a caller precondition, or add and prove a public over-length guard if the API admits larger lengths. Decide which at the start. State the minimum and alignment for caller-provided tape memory. Freeze the status precedence for inputs that hit more than one condition. These decisions define what the correctness theorem must cover.

## What already exists

- `Step_iff_stepFun`, `HaltsTo_deterministic` and `skip_verified` close the scanner fault-freedom issue. Reuse the deterministic execution and loop machinery. [Execution semantics](https://github.com/scidonia/sealean/blob/f901ec9705b00738f2b3780b8db618b70553dbe0/Sealean/Semantics/Run.lean#L413)
- `jsonFull_verified`, `jsonParse_entry_correct_cReference` and `cReference_specCorrect` cover the modeled scalar parser. The call-boundary theorem establishes a unique fault-free return and decoded tape agreement. Its reference is SeaLean’s canonical reference. The Lean-LLVM reference instance still needs an agreement proof if that is the advertised compatibility target. [Entry theorem](https://github.com/scidonia/sealean/blob/f901ec9705b00738f2b3780b8db618b70553dbe0/Sealean/Json/CBoundary.lean#L251) · [Reference proof](https://github.com/scidonia/sealean/blob/f901ec9705b00738f2b3780b8db618b70553dbe0/Sealean/Json/CReference.lean#L384)
- The local frontend reads the actual translation unit at Lean elaboration. The kernel checks equality of the resulting terms for `json_parse`, `json_lex`, `json_machine`, `grammar_step` and `scan_number` with their proved models. The lexer and machine run lemmas connect successful summaries to those parsed model bodies. The frontend and its interpretation of C are trusted at this checkpoint. The build, axiom checks and source gate passed. A changed status store in a temporary C copy failed the entry equality proof.

## Work to close

| Work item | Deliverable and merge test | Dependency |
| --- | --- | --- |
| **A. Set the theorem and ABI** | Add the final contract and its theorem type early. Make the entire tape region disjoint from the input, including both header words. Expose the committed record count on success, for example in the second header word under a documented ABI revision. Prove the decoder consumes that returned count and exactly the initialized prefix. Keep the header read and status rules precise on refusal. | Start immediately. The call-graph proofs can proceed while the ABI change is reviewed. |
| **B. Prove the leaf bodies** | Give `scan_string` and `literal` a source-body theorem against the existing contracts. Reuse the checked `scan_number` and `grammar_step` terms, and prove that their modeled call transitions are realized by the checked C bodies on the admitted domains. Each lemma starts from actual argument values and memory and gives termination, the exact result and frame. | Independent proofs for string, literal, digit scanner and grammar table. |
| **C. Prove the lexical calls** | Prove `rfc_number` against its end-index contract using the checked digit scanner. Then prove `scan_token` against the lexical contract using `scan_string`, `literal` and `rfc_number`. Connect the resulting run to every accepted use of `scanTokenKernel` in the checked lexer. Include invalid strings, malformed numbers, and end-of-input. | C starts on the digit scanner and finishes after B. |
| **D. Establish the source semantics connection** | Define the admitted C subset semantics or use an independently defined C semantics such as Clight via an explicit frontend boundary. Prove or check translation into the core against it, including calls, widths, promotions, short-circuit evaluation, indexing, layout and return behavior. Tie the certificate to the full translation unit, the included header, the target data model and every reachable definition. | Can begin with the five checked definitions immediately. Must cover any changed ABI and every helper for final closure. |
| **E. Compose at the public entry** | Replace each reachable summary step with a corresponding call and return in the source semantics. Compose finite paths and preserve caller memory. Connect the returned status, count and bytes to the chosen independent reference and decoder. Produce the final theorem with all helper obligations discharged. | A–D. |

### How to handle existing source/model differences

Start by elaborating each remaining C body and comparing it structurally with its proof model. Where equality fails, record the smallest differing fragment. For instance, the C literal scanner uses an `else if` chain and the model uses sequential tests. The string scanner groups bounds and byte checks differently, and the number scanner’s callers express some guards with negation. Preserve evaluation order and early returns when proving these equivalences. A short-circuit regrouping is only valid if it retains the same order and the same fault behavior.

Use the existing model contract as the interface. Prove a local equivalence for a real semantic difference, or deliberately change the C body to the proved form and rerun the source, compiler and ABI checks. Keep any proof-driven C change reviewable on its own. If the proposed equivalence is false, record a concrete counterexample and fix the source, model or stated policy before proceeding. A new premise asserting the desired helper answer leaves the task open.

### Close the source trust boundary explicitly

The current elaborator is a practical way to produce a candidate core term. A kernel-checked equality of that term with the model certifies the equality, while the meaning assigned to the C text still depends on the frontend. The final source-level claim needs a source semantics and a checked argument that elaboration preserves it for this translation unit. Work item D should cover these obligations in particular:

- Fix the C target, header expansion, exact-width typedefs, literal types, integer promotions and unsigned conversions. Prove the concrete bounds that justify any simplification of mixed-width expressions.
- Model source pointers and array accesses with their object extents and alignment. Justify the evaluation order of read-only arguments and short-circuit tests wherever a later read relies on an earlier guard.
- Resolve static calls to the selected source bodies. Produce a progress and outcome lemma for each edge. If a checked summary makes a complete modeled call atomic, justify the source call’s finite refinement, including its memory effect.
- Recheck from source in the proof gate. A changed executed expression or callee must invalidate the certificate unless the amended source still checks against the proof. Hashes, textual guards and differential tests are supporting evidence.

Stock compilation of the verified C can remain a separately stated trust assumption. A claim about a particular compiled binary additionally needs an explicit compiler, flags, target, link identity and correspondence argument at that boundary.

## The closure theorem

Agree on the exact Lean type in the first merge. The following is a signature sketch. Its names describe required objects and do not denote existing declarations.

```lean
theorem json_parse_c_total_correct :
    ∀ args initialHeap bytes,
      AdmittedCall shippedTranslationUnit args initialHeap bytes →
      ∃ (final : CReturn),
        CExec shippedTranslationUnit "json_parse" args initialHeap final ∧
        AllMaximalExecutionsReturn shippedTranslationUnit "json_parse"
          args initialHeap final ∧
        InputAndCallerFramePreserved args initialHeap final.heap ∧
        DecodePublicResult args final = ReferenceResult bytes (outputCapacity args)
```

Here `shippedTranslationUnit` comes from the actual source and header through the checked path. `DecodePublicResult` reads only observable outputs and receives no ghost token count. The universal execution clause excludes fault, stuck and divergent executions. It can follow from a deterministic source semantics and a proof of a finite execution, when those premises are established.

For the reference, reuse the existing Lean grammar theorems and publish the exact byte-level validity and Unicode policy being certified. Prove acceptance soundness and completeness against that relation, including lexing and value decoding. If the release promises Lean-LLVM compatibility, prove the needed reference correspondence on the admitted domain or document and resolve the policy differences before making that claim. JSON validity must appear in the result theorem, never as a precondition on the input bytes.

## Definition of done

1. A clean checkout builds the C parser and reproduces the checked translation and Lean proof. The public theorem names the concrete C entry and includes termination, defined behavior, frame, returned count and reference agreement. The proof covers all admitted inputs, including malformed ones.
2. The axiom report and theorem hypotheses are audited together. The call graph has a source theorem at every reachable helper, with no premise that supplies the answer of the parser or a helper. Any allowed compiler or runtime trust is stated separately and precisely.
3. Build and run the actual C API against success, invalid input, exact capacity, insufficient capacity, depth-limit and boundary-offset cases. Include an ABI regression for input/header overlap and a regression that changes a real C branch or store and requires the source proof gate to fail. The current API has a reproducible overlap witness: parsing `null` with the tape header aliasing the input succeeds and overwrites the bytes the token spans refer to.
4. Publish one reproducible record with source and header revisions, theorem name and type, reference and limits, proof checks and compiler assumptions. The old SIMD benchmark concerns a different implementation and has its own proof obligation.

**First integration merge.** Add the final theorem type and ABI decision, then prove a source-linked call through the actual `scan_string` or `literal` definition. Review the evidence for that one edge before extending the method across the remaining calls.
