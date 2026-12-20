# JSON correctness: what is proved, and what is not

This page records the correctness target for the JSON producer benchmarked in
`experiments/json-bench/`, the proof that exists in Lean-LLVM, and the gap that
prevents a total-correctness claim about the C program at this revision. It is
a status record, not a proof.

**Verdict.** The benchmarked C artifact is not proved totally correct at the
revisions inspected. The reference parser and the producer *model* are proved;
the C walk's implementation of that model is the open premise.

## The target

The reference semantics is Lean-LLVM's, not a new one:

- `LeanLLVM/JSON/Spec.lean` defines the JSON value and `ValidDocument`, the
  RFC 8259 relation between a byte string and a value.
- `LeanLLVM/JSON/Parse.lean` defines `parseBytes`; `LeanLLVM/JSON/Correct.lean`
  proves soundness and completeness, restated for every input at
  `LeanLLVM/JSON/Public.lean`:
  - success yields a tape over the same bytes whose decode is a value the
    relation assigns to the input;
  - a syntax refusal proves that no value does;
  - a valid document within the input, depth and token limits parses to a tape
    that decodes to it.
- The native entry's contract is `parseBytesNative_sound` /
  `parseBytesNative_complete` in `LeanLLVM/JSON/PublicNative.lean`, with the
  packed-tape decoder in `LeanLLVM/JSON/ParseNative.lean`.

A total-correctness theorem for the C producer therefore has the shape:
**for every input, the C call either emits the reference's tape or returns the
reference's refusal, within the declared limits.** Progress, no fault, and the
record contents are all part of that claim.

## What is proved

- The reference parser is proved sound and complete against the grammar
  (`Correct.lean`, `Public.lean`).
- The stage-1 units have their own C/IR refinement proofs under
  `LeanLLVM/JSON/Refinement/` (classification, entry, escape, UTF-8), including
  the validate-only body check.
- Sealean models the tape ABI in `Sealean/Json/Abi.lean`: the packed header,
  status, refusal payload and record buffer decode to the specification's
  `Observation`, with the `16 + 8*count` extent; equality with Lean-LLVM's
  `decodeNativeOut` is not claimed.
- At work item A the tape ABI revision 2 makes the success count observable:
  `c/json_parser.c` stores the status octet in word 0 and the committed record
  count in word 1 on success (zero on refusal), and requires the whole tape,
  both header words included, to be disjoint from the input. The header's ABI
  comment states the input bound `n < 2^30`, the depth limit 8
  (`JSON_MAX_DEPTH`), that `cap` counts 64-bit tape words with the
  two-header-word minimum, and caller ownership of the tape; the unused
  `JSON_MAX_TOKENS` macro is removed, and `JSON_MAX_INPUT` remains absent. The
  public Lean path is `decodePublicResult`/`heapRecordWordsOpt` in
  `Sealean/Json/CBoundary.lean`: it derives the count from word 1, reads
  exactly that many initialized record words, and refuses a missing word inside
  the count. `Sealean/Examples/ParserFull.lean`'s `jsonFullPost`, `tapeWords`
  and `tapeCountWord` model the same two words. `jsonParse_source_entry` is the
  model-level rev-2 entry contract; `jsonParse_entry_correct_cReference` remains
  the revision-1 ghost-count form. The revision-1 `decodeHeapWords` is not the
  public decoder.
- Sealean models the same four units as named extern kernels in
  `Sealean/Json/Stage1.lean`: block masks, entry positions, escape positions
  and the UTF-8 verdict are `VerifiedKernel` values with pre/post contracts and
  soundness proofs, joined by `Stage1`. The units are pinned to the Lean-LLVM
  revision, but equality to the Lean-LLVM functions is not proved: that needs
  the Lean-LLVM dependency and is outside this no-dependency library.
- `experiments/json-bench` records the measured source, build, corpus and
  reproduction identity, and `Sealean/Json/Artifact.lean` instantiates the
  theorem at the harness limits. The original measured binary was never hashed,
  and no theorem ties `tape_flat.c` to `Walk.walkObservation`; both gaps are
  recorded, not claimed closed.
- `Sealean/Json/Main.lean` composes the final `SpecCorrect` theorem
  conditionally on the same five-field reference premise, with the canonical
  model instance as non-vacuity; it does not claim the compiled producer.
- `Sealean/Json/CBoundary.lean` proves `jsonParse_entry_correct_cReference`,
  the revision-1 ghost-count entry theorem specialized to `cReference` with
  `CReferencePremise` discharged: starting from the entry's actual arguments and
  initial heap it covers every admitted input length and states the `ok`,
  `invalid`, capacity and depth policy under the shipped `json_parse` name. At
  revision 2, `jsonParse_source_entry` is the observable-count entry contract
  over `sourceAdmittedCall` and `decodePublicResult`; `jsonParse_entry_correct`
  remains its general-premise rev-1 form. The source admission requires the
  tape's two-word minimum, `2 ≤ cap`, and 8-byte alignment; a smaller capacity
  is not admitted. The entry-level witnesses
  `jsonParse_entry_invalid`, `jsonParse_entry_capacity`,
  `jsonParse_entry_depth` and `jsonParse_entry_longNumber` instantiate the rev-1
  form. It is unconditional only with respect to the constructed canonical
  reference.
- `Sealean/Json/Correct.lean` proves `cProducer = walkObservation`, both
  agreement branches from an explicit five-field `ReferencePremise`, and an
  unconditional canonical-model `Agrees`. The premise is not proved of
  Lean-LLVM, and the compiled C walk remains open.
- Sealean proves a model-side walk in `Sealean/Json/Walk.lean`: a canonical
  tokenizer over `Sealean/Json/Stage1.lean`'s byte-class predicates, the C2
  model's `observe` observation at the limits, ABI record agreement, and total
  correctness of an emission `Func` over caller-provided buffers. It does not
  traverse the staged entry/escape arrays, and no lemma ties
  `Stage1.entryPositions`/`stagedEscapes` to token boundaries; the C walk is
  still the open premise below.
- The walk model has a universal simulation theorem,
  `LeanLLVM/JSON/Refinement/JsonTapeValueResumeUniversal.lean` `simFamily`:
  every reference call at a reachable cursor has a walk counterpart, for every
  byte list satisfying the stage facts (`ep = entryPositions bs`,
  `xp = stagedEscapes bs`, `hi = anyHi bs`, `Utf8Chars bs`).
- Lean-LLVM's recorded state at `649ec5b` proves `producerSound :
  ProducerSound Limits.default` (`NativeEntry.lean:1570`), which closes
  reference acceptance against walk acceptance and record agreement at the
  default limits. `nativeParserCorrect_of_sound` (`NativeEntry.lean:1578`) then
  takes `NativeRunRefines Limits.default` as its only premise.
- `Sealean.C.Source.PublicContract (p : Program)`
  (`Sealean/C/Source/Theorem.lean`) is the independent source-level contract
  for an arbitrary program `p`, with
  `Sealean.C.Source.ShippedJsonParseCCorrect := PublicContract shippedProgram`.
  `Sealean.C.Source.publicContract_of_helper_runs` (`Sealean/C/Source/Public.lean`)
  proves `PublicContract p` from the fixed entry and helper signature shape
  `EntryCompositionShape p` — which fixes the entry body `jsonParseBody` and
  the lexer and machine signatures — and the eight universal helper body runs
  `SourceHelperRuns p`. It is a `Prop` over `SourceAdmittedCall p` — the
  four-argument ABI signature plus `sourceAdmittedCall` — concluding existence
  and terminal uniqueness of a return, fault freedom, absence of divergence,
  tape-region and input preservation with the source-to-model relation being
  the identity on `(Val, Mem)`, the returned status code, and the model's
  public decoder reading the final heap back to `cEntryObservation bs cap`.
  The generic theorem does not bind `p` to the pinned source. The shipped
  instance `Sealean.C.Source.shipped_json_parse_c_correct :
  ShippedJsonParseCCorrect` (`Sealean/C/Source/Public.lean`) is the corollary
  at `shippedProgram`: it supplies both `entryCompositionShape_shipped`
  (`Sealean/C/Source/Compose.lean`) and `sourceHelperRuns_shipped`
  (`Sealean/C/Source/HelperRuns.lean`), where `sourceHelperRuns_shipped`
  proves `SourceHelperRuns shippedProgram` — one universal finite body run for
  each of the eight reachable helper targets (`json_lex`, `json_machine`,
  `scan_token`, `scan_string`, `literal`, `rfc_number`, `scan_number`,
  `grammar_step`) — and `sourceSummarySteps_holds p` with
  `sourceSummarySteps_CReturns p` (`Sealean/C/Source/Compose.lean`),
  parameterized over `p`, compose those runs into the generic entry summary
  and its execution; `sourceEntry_halts_of_helper_runs` is parameterized over
  `p` with `EntryCompositionShape p` and `SourceHelperRuns p`, so at
  `shippedProgram` it is unconditional. The candidate fixture
  `tests/public-contract/CandidateProgram.lean` changes only the `literal`
  helper body and reaches `PublicContract candidateProgram` conditionally on
  `SourceHelperRuns candidateProgram` through the same generic theorem.
  `shipped_json_parse_c_public_decode` exposes the
  caller-visible tape — the two public header words, the committed record
  prefix, and the decoded observation — and
  `shipped_json_parse_c_reference_agreement` states, for every admitted call,
  the policy's `ok` and refusal content of the decoded observation.
  `shipped_json_parse_c_witness` instantiates the theorem at
  the admitted two-space-then-`null` call at capacity three (returned status
  `0`) and at the admitted capacity-refusing call at capacity two (returned
  status `4`). Its hypothesis class is inhabited (`admitted_call_inhabited`)
  and its decode half is a concrete observation (`reference_result_null`);
  `sourceEntry_witness` (`Sealean/C/Source/Compose.lean`) is the witness-level
  entry run. The same module pair checks, as kernel facts, that `shippedProgram`
  is well formed, has the entry signature
  `([.ptr .u8, .u64, .ptr .u64, .u64], .u64)`, has the nine functions and eight
  call targets the source call graph names, carries the census's load-bearing
  forms, and satisfies the source typing judgment (`ProgramTyping
  shippedProgram`, through `checkProgram_sound` and a decided checker verdict).
  A one-statement program whose assignment is an integer/pointer conversion is
  rejected by the same checker (`illTyped_not_check`).
- `Sealean.Json.json_parse_c_total_correct` is the source-semantics entry
  theorem, in `Sealean/Json/CBoundary.lean`. For every call admitted by
  `sourceAdmittedCall` — the four-argument shape, `2 ≤ cap`, the 8-byte-aligned
  tape, and full input/tape disjointness including both header words — the
  reified shipped `json_parse` body `sourceJsonParse` starting from
  `initState sourceJsonParse args m` terminates, every other halting return is
  the same value and heap, no run faults, the returned word is the `refStatus`
  status code, the run writes only the framed tape region of length
  `16 + 8 * refLexCount bs cap` while leaving the input bytes and every other
  block's cells unchanged, and the final heap decodes through
  `decodePublicResult` to `cEntryObservation bs cap`. The `cReference` policy is
  stated on the `ok` and on the refusal branch. Its reachable-step evidence is
  `sourceReachableSteps`, the eight-link bundle of kernel-to-source facts
  (`json_lex`, `json_machine`, `scan_token`, `scan_string`, `literal`,
  `rfc_number`, `scan_number`, and `grammar_step` on its table domain
  `st < 10 ∧ tag < 11`); the model-level `Json.sourceSummarySteps` records the
  entry's own two steps, while the independent source relation
  `SourceSummarySteps p` is parameterized over `p` with
  `sourceSummarySteps_holds p` and `sourceSummarySteps_CReturns p`.
  The statement is about the C source semantics, not about a compiled binary.

## What is not proved

- The benchmarked C program's own execution is not connected to that model at
  this revision. Two things are now separate.
  `Sealean.Json.json_parse_c_total_correct` is the proved theorem about the
  reified body, and
  `Sealean/C/Frontend.lean` reads `c/json_parser.c` and `c/json_parser.h` into
  that term; the kernel checks only the equality of the emitted term with the
  proved model, and the digest and canonical-line binding of
  `docs/c-json-parser.md` section 8 is the textual half of that trust.
  Independently, `Sealean.C.Source.PublicContract p` states the same contract
  over the translation unit's own source semantics for an arbitrary
  `Program p`, and `Sealean.C.Source.publicContract_of_helper_runs` proves it
  from `EntryCompositionShape p` and `SourceHelperRuns p`;
  `Sealean.C.Source.ShippedJsonParseCCorrect` is the alias
  `PublicContract shippedProgram`, and
  `Sealean.C.Source.shipped_json_parse_c_correct`
  (`Sealean/C/Source/Public.lean`) proves it at `shippedProgram` for every
  admitted call from `entryCompositionShape_shipped` and
  `sourceHelperRuns_shipped`: the source `json_parse` returns on every
  admitted call, every maximal run returns the same value and heap, no run
  faults, and no run diverges. What remains unproved is the compiled-artifact
  correspondence and any Lean-LLVM equality; the shipped theorem is about the
  independent source semantics over `shippedProgram`, not about a compiled
  binary, and the generic theorem makes no claim about an arbitrary program
  beyond its `EntryCompositionShape p` and `SourceHelperRuns p` hypotheses.
  The kernel also checks that
  the emitted program is well formed, has the four-argument entry signature,
  carries the census's load-bearing forms, and satisfies the source typing
  judgment (`ProgramTyping shippedProgram`). The reader that produces the term
  is trusted; the digest pin and its elaboration-time controls exercise that
  trust.
- The call boundary is `Sealean/Json/CBoundary.lean`:
  `jsonParse_entry_correct_cReference` is the unconditional form at
  `cReference`, and `jsonParse_entry_correct` remains the general-premise form
  whose five fields `cReference` inhabits. Neither closes the C walk premise or
  constructs Lean-LLVM's parser. No Lean-LLVM equality is an axiom.
- The shipped scalar parser `json_parse` is proved in
  `Sealean/Examples/ParserFull.lean`: every call admitted by its buffer contract
  terminates, does not fault, writes only the tape prefix its record count
  bounds, leaves every other block and the rest of the tape block unchanged, and
  returns the reference status, with the reference token list written on `ok`.
  The reference there is the tokenizer of `Sealean/Json/Walk.lean` and the
  structural machine of `Sealean/Examples/Grammar.lean`, not Lean-LLVM's parser.
  The refusal payload's agreement with the reference is proved at the call
  boundary under the five-field `CReferencePremise` (the canonical `cReference`
  discharges it); without that premise the entry's own observation is claimed,
  but not its agreement with the reference.
- That result is at the entry's own limits: every byte string shorter than
  `2 ^ 30`, the bound the record word's 30-bit token offsets impose, with no
  length refusal inside that domain; an eight-level explicit nesting stack,
  whose ninth push returns `depthExceeded` as a limit outcome carrying no
  validity claim; a record budget of `cap - 2` from the caller's `cap`; and a
  lexer return word packing the record count in the high bits and the status
  code in the low nibble. Arbitrary-length numerals are accepted: a
  twenty-one-digit integer is `ok` with one record, and a nine-deep valid array
  is `depthExceeded` (`jsonFullWitness_longNumber`, `jsonFullWitness_tooDeep`).
  The reference status and the document observation agree on every tokenized,
  structurally valid input below `2 ^ 30`
  (`refStatus_refObservation_general`); they diverge on a tape whose first
  failure is a refused push followed by a trailing syntax error
  (`refStatus_depthExceeded_no_document`). It claims no Lean-LLVM agreement.
- `Sealean/Examples/ParserSlice.lean` and `Sealean/Examples/ParserScalars.lean`
  retain the earlier, narrower bodies (whitespace plus `null`; the scalar
  values). Those bodies are no longer the shipped entry's text.

- The public native entry is assembled from premises. `nativeParserCorrect_of_trust`
  (`JsonTapeNativeRun.lean:303`) takes `compiledWalk : CompiledWalkImplementsModel l emit`
  and `artifact : FlatValidateBodyArtifact emit`. `CompiledWalkImplementsModel`
  (`JsonTapeNativeRun.lean:212`) is itself defined as the chain
  `FlatValidateBodyArtifact emit → flatValidateBody_refines → NativeCRefines l`;
  the module records that a walk model is still needed to make it a proved
  statement rather than an assumed one. The premise is algorithmic: a
  semantics-preserving compiler can faithfully compile a walk that emits the
  wrong token, so compilation correctness alone does not discharge it.
- `ParseNative.lean` states the refusal replay is sound only under "the producer
  accepts exactly the documents the reference accepts"; the module says no
  theorem states that.
- In this checkout (`1e41630`) `LeanLLVM/JSON/Refinement/NativeEntry.lean` is
  absent, while the untracked
  `JsonTapeValueResumeUniversal.lean` imports it. The model-side proof is
  therefore prerequisite-blocked here: it cannot be elaborated without the
  missing module. The recorded `649ec5b` result is the evidence that the model
  proof existed; it is not re-established in this tree.

## Why the proof is not in Sealean

Sealean's admitted C subset is a first-order fragment: first-order calls over
`Func` terms with no global environment and no recursion, and struct field and
array element lvalues; no arrays of unknown layout, no SIMD intrinsics, no
allocation, and no integer/pointer casts in the core `Func` term layer (the
admitted C source subset adds only the zero null-pointer constant cast). The
producer also uses the forms the
subset lacks:

- `s1_block.c`, `entry.c`, `escape.c` and `utf8.c` are AVX2/PCLMUL kernels;
- `tape_flat.c` stages the document with `malloc`, builds entry, escape and
  position arrays, and dispatches between a policy-free and a policy walk;
- `tape_flat_walk.c` is a state machine over packed structures, so it needs
  packed loads;
- the producer's contract is stated over the Lean adapter's ABI, not over a
  scalar return.

A white-box proof would first need allocation, packed load/store, 64-bit vector
operations and the intrinsic semantics. That is a larger surface than the
semantics currently admits.

## Routes to total correctness

1. **Extend Sealean to the producer's subset and prove the walk.** Add globals,
   allocation, packed loads and the vector operations the benchmark selects,
   then prove the flat walk against the tape contract. The performance artifact
   and the proof would then share one source. This is the largest route.
2. **Use Lean-LLVM's LLVM semantics for the compiled body.** Prove the emitted
   body refines the walk model (`CompiledWalkImplementsModel`) and keep the
   model-side `simFamily` proof. Sealean contributes the C-level ABI contract:
   the call's arguments, allocation and the returned object's layout. This is
   the route aimed at the existing artifact, and it keeps the proof where the
   stage units already are.
3. **Prove a smaller admitted C producer.** Write a scalar validator in the
   admitted subset, prove it against the reference relation, and benchmark it.
   It will not be competitive with the SIMD producer, so it answers a different
   question than the benchmark.

No route is claimed complete here. `experiments/json-bench/` measures the
artifact; it does not certify it.

## Evidence map

| Claim | Evidence |
| --- | --- |
| Reference parser sound and complete | `LeanLLVM/JSON/Correct.lean`, `Public.lean` |
| Stage-1 unit refinements | `LeanLLVM/JSON/Refinement/Json*Steps.lean`, `Json*IR.lean` |
| Walk simulates the reference at the stage facts | `JsonTapeValueResumeUniversal.lean` `simFamily` |
| Producer model sound at defaults | recorded `ProducerSound Limits.default` at `649ec5b`; not buildable in this checkout |
| C walk implements the model | **open** |
| C compliance with the ABI contract | **open** for the benchmarked producer; proved at the source-semantics boundary for the shipped scalar `json_parse` (`docs/c-json-parser.md`) |

The benchmark result is in `experiments/json-bench/README.md`; the complete
specification and its instantiation are in `docs/json-spec.md`.

The final proof reports, with the theorem, axioms and trust boundary, are in `docs/json-proof.md` and `docs/c-json-parser.md`.
