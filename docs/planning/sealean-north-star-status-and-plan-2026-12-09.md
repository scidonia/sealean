# SeaLean north-star status and closure plan

> **Status at 9 December 2026.** This review was written against
> `dag/c-source-correctness` at `78a9385`. Its closure plan was executed on
> `dag/c-semantics-closure` (S4b `0b49b50`, S5 `110d90a`, record `e17b3a2`).
> Its step-5 residuals are closed by V1 (the gate re-elaborates the reader,
> `643556d`) and V2 (the tracked ABI harness, `e6217f0`). The negative gate
> mutates the entry's store and a reachable callee branch (`if (w % 4 == 1)`
> inside `json_machine`), and adds a reader control; the ABI `--negative`
> mutates the count store. No distinct helper-body fixture beyond that branch
> was added. The header digest in its verification record,
> `75c947ff982260f11553338e5bcb222336d09ea14b33edccacee4425820b81f4`,
> predates S6's `JSON_MAX_TOKENS` removal; the current header is
> `00fe41c0dc9c2c8d81d8777331f78c1979a25428e980994643492b29ea9cdf47` and the
> source `ca08baf444f2ae191521589d4be899881e9fdd440988ac7685944d6a9daa7b37`.
> Its statement that the Lean checks were not independently rerun no longer
> holds: they ran on the worker under Lean 4.35.0. The trusted reader and
> lowering remain the named boundary, and no compiled correspondence is
> claimed.

9 December 2026 · Reviewed `dag/c-source-correctness` at `78a9385`

**Verdict.** SeaLean has a universal total-correctness theorem for the reified scalar JSON parser, with a working ABI and proved helper-body links. The north star in the 8 December handoff remains open. It requires execution of the pinned C translation unit in an independently specified C semantics, with concrete local calls and the same public ABI theorem. The 8 December proof branch still points to `78a9385`. It is 83 commits ahead of `main`, which is at `09d80ca`. Use the proof branch as the closure baseline. [Branch comparison](https://github.com/scidonia/sealean/compare/main...dag/c-source-correctness) · [Proof revision](https://github.com/scidonia/sealean/commit/78a938535c86eb79de8599952a549341f89b773f)

## What is proved

| Layer | Evidence at `78a9385` | Status |
| --- | --- | --- |
| Parser and ABI | `json_parse_c_total_correct` quantifies over every `sourceAdmittedCall`. It proves a terminating and unique fault-free result in the reified semantics, reference status and public decode, and frame and input preservation. The decoder reads caller-visible headers and the committed tape prefix. | Proved in the reified semantics. |
| Source binding | The frontend reifies the pinned C and header. Lean checks the resulting entry and helper terms against proved models. The source gate re-elaborates the files and has branch and store mutation checks. | Checked equalities, with frontend parsing, typing and lowering trusted. |
| Complete call execution | `sourceReachableSteps` gives the eight helper-body links. `sourceSummarySteps` supplies the two entry-call witnesses alongside the entry run. `Frontend.lowerAssign` lowers these calls to `.extern` kernel summaries. | Helper evidence is available. The final execution still needs concrete call-and-return composition. |
| Native delivery | The source pins passed in this review. A stock C compiler built the parser and ten ABI smoke cases passed. | Reproduction evidence for the C artifact. Verified compiler correspondence is a separate scope decision. |

[Public theorem](https://github.com/scidonia/sealean/blob/78a9385/Sealean/Json/CBoundary.lean#L1292) · [Helper links](https://github.com/scidonia/sealean/blob/78a9385/Sealean/Json/CBoundary.lean#L1116) · [Call lowering](https://github.com/scidonia/sealean/blob/78a9385/Sealean/C/Frontend.lean#L894) · [Frontend trust ledger](https://github.com/scidonia/sealean/blob/78a9385/Sealean/C/SourceSemantics.lean)

The present milestone covers arbitrary byte arrays within its admission conditions. Keep the existing length bound `n < 2^30`, nesting limit of eight, and aligned, disjoint tape with `cap ≥ 2` and `cap - 2` record slots. On success the ABI returns a status and count with exactly that many committed records. On refusal the documented policy determines the status and the offset word is zero. The lexer can have written records before refusal. Use the existing frame contract when comparing final heaps. [ABI and policy](https://github.com/scidonia/sealean/blob/78a9385/docs/c-json-parser.md)

## Closure plan

| Order | Work | Acceptance evidence |
| --- | --- | --- |
| 1 | Pin the executable source program and its judgment. Define an independently specified semantics for the fragment exercised by this translation unit, with typed expressions, memory and a global environment of real function bodies. Pin the C, header, LP64 target and preprocessing assumptions. If the source-to-AST parser remains trusted, identify its precise role. | A theorem statement quantifies over calls to `json_parse` in the pinned source program. Its caller hypotheses cover admission and platform representation. Parser behavior and source-to-model simulation are obligations. |
| 2 | Prove a single integrated path for leading JSON whitespace followed by `null`, with adequate capacity. Connect source argument binding, nested lexer calls, the grammar call, both header stores and return to the existing model. Reuse SeaLean's existing `.call` and return continuations on the model side. | A symbolic source trace proves return, committed count, tape contents and frame for the admitted class. It executes bodies through the source function environment. |
| 3 | Extend that simulation to every reachable path. At each call, derive the helper precondition from the caller invariant, run the source body and resume with the related result and memory. Reuse the eight helper links to discharge the model-side facts. Check exact-width integer typing and promotions, short-circuit evaluation, array accesses and alignment, and every early exit for this translation unit. | Checked source-to-model execution coverage closes lexing, grammar execution and entry stores. A coverage check detects any reachable local call implemented solely by a kernel summary. |
| 4 | Transport `json_parse_c_total_correct` through the new execution and final-memory relation. Prove progress and determinism for the admitted fragment to lift the exhibited result to every maximal run, or cover all admitted maximal behaviors directly if the chosen source relation allows several. | One kernel-checked theorem derives a defined return for every admitted call, the ABI observation against `cReference`, and preservation of the input and caller frame. The final type has no premise granting helper correctness or semantic correspondence. |
| 5 | Verify the assembled revision and publish its evidence. Connect the source gate to changes in the C and header so cached Lean builds cannot accept stale source evidence. Exercise a reachable helper or callee mutation in addition to the existing store and branch mutations. Resolve the misleading unused `JSON_MAX_TOKENS` header macro alongside the ABI documentation. | Clean build, axiom report, positive and negative source gates, and ABI regressions at one revision. Record the pinned source hashes, theorem type, transitive axiom set and remaining trusted interfaces. |

Use the translation-unit-specific simulation as the first target. The integration milestone should expose whether the current typed source representation retains enough C semantics for the proof, before committing to a general C frontend project. If an obligation fails, record the source expression or call, an admitted state that reaches it and the exact missing premise. [Existing continuation rule](https://github.com/scidonia/sealean/blob/78a9385/Sealean/Semantics/Step.lean#L145) · [Current call-site witnesses](https://github.com/scidonia/sealean/blob/78a9385/Sealean/Json/CBoundary.lean#L1182)

## Verification record

- I checked the three published branch refs and reviewed the proof branch in a detached checkout. The default source check passed for C SHA-256 `ca08baf444f2ae191521589d4be899881e9fdd440988ac7685944d6a9daa7b37` and header SHA-256 `75c947ff982260f11553338e5bcb222336d09ea14b33edccacee4425820b81f4`.
- GCC compiled the C translation unit as C11 at `-O2` with `-Wall -Wextra -Werror`. Ten smoke cases passed for valid input, malformed input, invalid UTF-8, empty input, exact and insufficient capacity, and nesting at and beyond the depth limit. The checks compared the return status, both header words, committed-prefix initialization on success, input preservation and sentinels outside the tape.
- The pinned Lean 4.35.0 toolchain was unavailable here. The repository records `lake build`, `bash tests/checks/axioms.sh`, `bash tools/check_parser_source.sh --gate` and `bash tools/check_parser_source.sh --negative` passing at `c0c0ce5`. These Lean checks were not independently rerun. [Repository reproduction record](https://github.com/scidonia/sealean/blob/78a9385/docs/c-json-parser.md#L578)
