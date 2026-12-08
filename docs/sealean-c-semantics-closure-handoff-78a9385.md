# SeaLean handoff for closing the C semantics proof

**Baseline:** 8 December 2026, [`dag/c-source-correctness` at `78a9385`](https://github.com/scidonia/sealean/commit/78a938535c86eb79de8599952a549341f89b773f). Continue from this branch. It supersedes the older handoff’s local frontend baseline.

## Objective

Prove that the shipped scalar `json_parse` from `c/json_parser.c` and `c/json_parser.h` terminates with defined behavior and returns the specified public observation for every admitted call. The theorem must start from execution of the concrete C translation unit in an independently specified C semantics. The parser’s public contract is ABI revision 2 and SeaLean’s canonical reference, including its syntax and resource policy.

Retain the current domain for this proof: input length below `2^30` bytes, nesting limit eight, aligned caller-owned tape with capacity of at least two words, and disjoint input and tape regions. Capacity counts both header words. Success returns a status and a count with exactly that many initialized records in the committed prefix. Preserve the input and the caller frame. On refusal, apply the documented policy and allow the writes that the existing frame contract specifies. [ABI and policy](https://github.com/scidonia/sealean/blob/78a938535c86eb79de8599952a549341f89b773f/docs/c-json-parser.md#L40)

## Reuse the proofs already present

| Evidence | What it supplies |
| --- | --- |
| `json_parse_c_total_correct` | Universal termination, unique fault-free return, frame, and public decode in the elaborated, summary-backed semantics. It is the proof to transport to the source entry. [Theorem](https://github.com/scidonia/sealean/blob/78a938535c86eb79de8599952a549341f89b773f/Sealean/Json/CBoundary.lean#L1292) |
| `sourceReachableSteps` and `sourceSummarySteps_holds` | The summary transitions and corresponding runs of the elaborated helpers. Reuse these facts for all eight reachable sites, including the lexer’s calls to `scan_token` and the machine’s calls to `grammar_step`. [Helper runs](https://github.com/scidonia/sealean/blob/78a938535c86eb79de8599952a549341f89b773f/Sealean/Json/CBoundary.lean#L1116) · [Entry call sites](https://github.com/scidonia/sealean/blob/78a938535c86eb79de8599952a549341f89b773f/Sealean/Json/CBoundary.lean#L1182) |
| `elaboration_certificate` and the source gate | Checked equality of emitted terms and proof models for the covered bodies. The frontend’s reading and lowering of C remain trusted. [Trust boundary](https://github.com/scidonia/sealean/blob/78a938535c86eb79de8599952a549341f89b773f/Sealean/C/SourceSemantics.lean#L97) |

## Work plan

1. **Fix the source judgment and theorem type.** Choose the independent source semantics before adding body lemmas. Clight is the first option to evaluate because SeaLean’s block-and-offset model is already shaped for it. If using a restricted C semantics instead, define its syntax, typing, and execution independently of `Frontend.lowerFunc`. Pin target data model, source and header, preprocessing options, selected entry symbol, and global function environment. Name the artifact that the theorem executes. If source-to-AST parsing remains trusted, identify the parser and the precise trust boundary in the release claim.
2. **Prove one real call-and-return path first.** Start at `json_parse` in the pinned source program. Follow a case with a successful lexer run into the grammar machine, through both header stores, and back to the caller. Use a symbolic admitted class where feasible, for example leading whitespace followed by `null` with adequate capacity. Check the real argument bindings, return values, caller memory, and public decode. Record the source-to-core state relation and how calls and returns preserve it. This is the first integration milestone.
3. **Prove and validate the semantics of the reachable fragment.** Check the target types and promotions, literal interpretation, unsigned arithmetic, short-circuit order, pointer indexing and alignment, and the frame through local calls. Prove the obligations for this translation unit. Existing arithmetic and indexing facts can discharge individual obligations. Require coverage of every reachable source expression and statement form, including early exits. For a failed obligation, capture a specific source expression, state or input that explains the failure and repair the C, model, or advertised contract.
4. **Compose the eight helper transitions into the source execution.** For each call, derive a finite source run from the established precondition, with matching return and related memory, including any nested calls. Replace the summary step with that run in the full execution argument. Prove that the caller resumes at the matching continuation. Derive the admitted source program’s termination and absence of undefined, stuck, and divergent executions. If using determinism to get the universal result, prove it for the admitted source semantics and dispositions of external calls. If the source semantics allows multiple behaviors, cover all admitted maximal behaviors.
5. **Transport the public ABI theorem.** Apply `json_parse_c_total_correct` through the execution and final-memory relation. The public decoder must get capacity, status and count through caller-visible arguments and final memory. Show agreement with `cReference` for success and the documented syntax or resource refusals, including the chosen precedence. Retain the distinction between the tape observation and the JSON value it denotes. Use the existing grammar correctness results when stating value-level agreement.

Work on the reference-facing contract and ABI regressions can proceed with step 1. Once the source state relation and call rule are fixed, the lexer and grammar-machine paths can be proved separately. The entry theorem consumes both. Fix or remove the unused public `JSON_MAX_TOKENS` macro in a small separate change. Its fixed value of eight disagrees with the caller-defined record budget of `cap - 2`. [Header mismatch](https://github.com/scidonia/sealean/blob/78a938535c86eb79de8599952a549341f89b773f/docs/c-json-parser.md#L568-L576)

## Final theorem shape

Use a distinct declaration name until the stronger theorem exists. This signature is schematic. The source program, execution relation, and caller contract must be concrete definitions in the repository.

```lean
theorem shipped_json_parse_c_correct :
    ∀ args initialMem bs cap,
      SourceAdmittedCall shippedProgram args initialMem bs cap →
      ∃ result,
        CReturns shippedProgram "json_parse" args initialMem result ∧
        AllMaximalSourceRunsReturn shippedProgram "json_parse"
          args initialMem result ∧
        InputAndCallerFramePreserved args initialMem result.mem ∧
        DecodePublicResult args result = ReferenceResult bs cap
```

The theorem’s hypotheses may state memory validity, representation and ABI conditions. Parser behavior, matching helper outcomes, and the equivalence of the source and model are conclusions to establish. The final declaration must use the checked source program or clearly name any trusted source-to-AST boundary.

## Release gate

- Check the exact source and header from a clean checkout. Report the source semantics used, the theorem type and transitive axiom set, and every remaining trusted parser, runtime or compiler assumption. Audit the theorem’s premises alongside its axiom report.
- Require the public theorem and the complete call graph to compile. Mutate a reachable source branch, callee or store and check that re-elaboration or semantic validation fails. Keep the existing negative source gate and add a mutation under the new semantics bridge.
- Run the C API on success, malformed input, depth limit, exact and insufficient capacity, and boundary offsets. Check what the caller sees in the count and tape, and verify input preservation for disjoint buffers. Keep the overlap witness as a rejection of the old precondition in Lean.
- Rerun `lake build`, `bash tests/checks/axioms.sh`, `bash tools/check_parser_source.sh --gate`, and `bash tools/check_parser_source.sh --negative`. The branch records these passing at `c0c0ce5`. This handoff is based on source review and that record. [Reproduction record](https://github.com/scidonia/sealean/blob/78a938535c86eb79de8599952a549341f89b773f/docs/c-json-parser.md#L578)
- Publish the exact reference and limits. Lean-LLVM agreement and verified compilation to a particular binary each require a separate claim and evidence if they become release requirements.
