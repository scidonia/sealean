# Roadmap

The scope is a C semantics and the contract language over it. The compiler,
lowering, target correspondence and machine-code claims are explicitly out of
scope; item 7 records what a future scope decision would need to add.

## Landed

- **S0 — semantic core.** `Core/{Basic,Ty,Val,Mem,Expr,Stmt}.lean`:
  canonical C values, chunked byte memory with pointer fragments and
  permissions, `load`/`store`/`alloc`/`free`, typed expressions and statements.
- **S0 — operational semantics.** `Semantics/{Eval,Step}.lean`: pure expression
  and lvalue evaluation, continuation-based statement steps, `Outcome` and
  `HaltsTo`, named faults.
- **S0 — contract surface.** `Contracts/{Footprint,Assertion,Contract}.lean`:
  byte footprints and separation, points-to/initialized/writable/bytes
  assertions, pre/post contracts, `SatisfiesTotal`, `SatisfiesPartial`,
  `FaultFree`, `Verified`.
- **S0 — worked contracts.** `Examples/StoreByte.lean`, `Skip.lean`,
  `Whitespace.lean`, `Number.lean`, `Literal.lean`, `String.lean` and
  `Emit.lean`: kernel-checked contracts with store/load, straight-line,
  loop-invariant, digit-run, literal, string and record-emission proofs; axiom
  reports clean.
- **S0 — checks.** `Sealean/Checks.lean` and `tests/checks/axioms.sh` pin the
  executable arithmetic, encoding and fault facts and the allowed axiom set.
- **M4 — extern kernel contracts.** `Semantics/Extern.lean` and
  `Contracts/Extern.lean`: an `extern` statement runs a verified kernel's
  pre/post-governed transition; one verified fixture kernel and a two-call
  composition are proved total correct.
- **M3 — allocation contract.** `Semantics/Alloc.lean`: `alloc` and `free` are
  extern kernels with freshness, extent and release contracts; a program
  allocates through the kernel boundary without a new statement.
- **D1 — stage-1 kernel contracts.** `Json/Stage1.lean`: block masks, entry
  positions, escape positions and the UTF-8 verdict as verified extern kernels,
  joined by `Stage1`; Lean-LLVM equality is pinned but not proved.
- **D2 — tape walk.** `Json/Walk.lean`: a canonical tokenizer over Stage1's byte-class predicates, the C2 `observe` observation at the limits, ABI record agreement, and total correctness of an emission `Func` over caller buffers; the literal staged-array C walk remains open.
- **D4 — producer agreement.** `Json/Correct.lean`: the model producer equals the walk observation and agrees with a named five-field reference premise; the compiled-C walk and Lean-LLVM equality remain open.
- **D3 — tape ABI.** `Json/Abi.lean`: the packed header, status, refusal and
  record buffer decode to `Observation`, with the `16 + 8*count` extent.
- **C1 — structural grammar.** `Examples/Grammar.lean`: the bracket, comma and
  colon state machine is total correct and agrees with the structural relation.
- **C2 — full value grammar.** `Examples/FullGrammar.lean`: the full value
  relation, measures, limit precedence and refusal offsets are proved over C1.

## Next

- **S1 — determinism and totality of `Step`.** Landed: proved, by mutual induction over
  `Resume`/`ResumeBreak`/`ResumeContinue`/`Step` (or a size measure over the
  derivation), that a state has at most one outcome and that every state has a
  step. Then `SatisfiesTotal` and `FaultFree` compose into `Verified` without a
  separate obligation, and `HaltsTo` can have a uniqueness theorem.
- **S2 — statement proof rules.** Assignment, sequence, conditional, and a
  `while` rule with an invariant and a decreasing variant, each sound against
  `Step`. Use the rule for a compaction kernel over `uint8_t *` and
  `size_t`, with the invariant and variant written where the loop is.
- **S3 — calls and globals.** A global environment, function call and return
  continuations, and contract composition across a call. The callee's contract
  is the caller's only access to its effects.
- **S4 — structs and arrays.** Field offsets from a front-end layout, array
  indexing over the computed element type, and the corresponding points-to
  assertions. The abstract memory already supports the byte ranges; the missing
  part is the layout term and its typing.
- **S5 — C front end.** Parse and elaborate the admitted C surface into the
  core term, carrying source spans, and attach adjacent Lean contract
  declarations to the function they name. A fixture comparison against a C
  compiler is admissible only for inputs whose modelled execution is defined,
  and is a compatibility check of the admitted surface, not a compiler proof.
- **S6 — frame and access confinement.** A postcondition that states exactly
  the written footprint, plus a trace or effect projection proving no
  out-of-footprint read or write. The `agreesOutside` predicate is the starting
  vocabulary; the rule and the projection are the work.
- **S7 — optional correspondence.** If a compiler claim is ever wanted, add
  translation validation to CompCert's Clight — the core term is already shaped
  for it — rather than a new lowering. This is a scope decision that would add
  a target semantics and a simulation relation; it is not implied by S0–S6.

## Known limits of the current state

- Contracts are stated over core `Func` values, not C text (S5).
- Calls are first order over `Func` terms, with no global environment and no
  recursion; struct fields and array elements are lvalues. There are no floats,
  `switch`/`goto`, or integer/pointer casts.
- `Step` determinism is proved (S1): `Step_iff_stepFun` and
  `HaltsTo_deterministic`; `FaultFree` remains a separate conjunct and
  `satisfiesTotal_verified` composes it.
- The generic loop rule (S2) is available, so loop contracts can be proved by
  rule; the remaining statement rules are open.
- No correspondence to a C compiler or machine code (S7).
