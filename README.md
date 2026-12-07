# Sealean

A Lean model of a C subset's semantics, and the contract language stated over
it. There is no compiler, no lowering and no target correspondence here: the
deliverable is the semantic surface a C contract is written and proved against.

The semantic core is taken from the C target of verified compilation — CompCert's
Clight and memory model, which is what [CertiRocq](https://zoep.github.io/blog/2026/12/04/certirocq-verified-compiler/)
emits C in. Concretely:

- pointers are `(block, offset)` values, never machine addresses;
- memory is a partial map from block identity to an allocation, with byte cells
  that are a concrete byte, a fragment of a stored pointer, or undefined;
- expressions are pure and evaluated left to right, as in Clight; all effects
  are statements;
- `load` and `store` are partial: bounds, alignment, initialization and write
  permission are checks that fail with a named fault.

`docs/c-semantics.md` states the model, what is borrowed, what differs, and how
to write a contract. The modules under `Sealean/Examples/` are worked,
kernel-checked contracts: `StoreByte`, `Skip`, `Whitespace`, `Number`,
`Literal`, `String` and `Emit`.

## Build

```bash
lake build          # Lean 4.35.0 via lean-toolchain
bash tests/checks/axioms.sh
```

`lake build` compiles the semantics, the executable checks in
`Sealean/Checks.lean`, and the worked contracts. The axiom check re-elaborates
`Sealean/Checks.lean` and requires every `#print axioms` report to name only
`propext`, `Classical.choice` and `Quot.sound`.

## Layout

| Path | Contents |
| --- | --- |
| `Sealean/Core/Basic.lean` | blocks, offsets, the fault vocabulary |
| `Sealean/Core/Ty.lean` | C types and layout facts |
| `Sealean/Core/Val.lean` | values, arithmetic, comparisons, conversions, environments |
| `Sealean/Core/Mem.lean` | memory cells, chunks, encoding/decoding, load/store/alloc/free |
| `Sealean/Core/Expr.lean` | typed expressions and lvalues |
| `Sealean/Core/Stmt.lean` | statements and functions |
| `Sealean/Semantics/Eval.lean` | expression and lvalue evaluation |
| `Sealean/Semantics/Step.lean` | small-step statement semantics and outcomes |
| `Sealean/Semantics/Extern.lean` | verified external kernel fixtures and the extern step contract |
| `Sealean/Semantics/Alloc.lean` | allocation and release kernels with freshness, extent and release |
| `Sealean/Contracts/Footprint.lean` | finite byte footprints and separation |
| `Sealean/Contracts/Assertion.lean` | byte-range, points-to, initialization and permission assertions |
| `Sealean/Contracts/Contract.lean` | pre/post contracts and satisfaction predicates |
| `Sealean/Contracts/Extern.lean` | kernel contract view and a two-call composed contract |
| `Sealean/Examples/StoreByte.lean` | worked contract `void store_byte(uint8_t *p) { *p = 42; }` |
| `Sealean/Examples/Skip.lean` | total-correctness fixture for `skip` |
| `Sealean/Examples/Whitespace.lean` | whitespace scanner with a loop invariant |
| `Sealean/Examples/Number.lean` | unsigned-decimal scanner with the maximal digit run and the value bound on its returned scalar |
| `Sealean/Examples/Literal.lean` | exact `null`/`true`/`false` scanner |
| `Sealean/Examples/Emit.lean` | packed 64-bit record store and decoder |
| `Sealean/Examples/ParserSlice.lean` | source-bound whitespace + null slice of the shipped scalar parser |
| `Sealean/Examples/ParserScalars.lean` | source-bound scalar-value slice: strings, escapes, UTF-8, numbers, literals |
| `Sealean/Examples/ParserFull.lean` | full scalar parser over the shipped `json_parse` entry: total correctness, fault freedom, reference status and tape |
| `Sealean/Examples/String.lean` | quoted-string scanner with escapes and strict UTF-8 |
| `Sealean/Examples/Grammar.lean` | structural grammar state machine and accept/refuse agreement |
| `Sealean/Examples/FullGrammar.lean` | full value grammar proof module over the structural machine |
| `Sealean/Checks.lean` | executable semantic checks and the axiom report |
| `docs/c-semantics.md` | the normative description of the model |
| `docs/json-correctness.md` | the JSON producer proof target, what is proved, and the open C-implementation premise |
| `docs/json-proof.md` | the final JSON producer proof report: theorem, axioms, artifact identity and trust boundary |
| `docs/c-json-parser.md` | the final C JSON parser report: theorem, axioms, source identity and trust boundary |
| `docs/json-spec.md` | the complete JSON correctness specification and its instantiation |
| `experiments/json-bench/` | the flat C producer against simdjson and yyjson, with raw results |
| `Sealean/Json/Contract.lean` | the reference/producer interface and its composition theorem |
| `Sealean/Json/Stage1.lean` | four stage-1 units as verified extern kernels, with Lean-LLVM pins |
| `Sealean/Json/Abi.lean` | tape header, status, refusal and record decode with the 16 + 8*count extent |
| `Sealean/Json/CReference.lean` | the entry observation and producer, the five-field reference premise, and the canonical reference that discharges it |
| `Sealean/Json/CBoundary.lean` | `jsonParse_entry_correct_cReference`, the unconditional call-boundary theorem: termination, fault freedom, decoded tape and reference agreement |
| `Sealean/Json/Walk.lean` | model-side tape walk: canonical tokenizer, C2 observation, ABI record agreement, emission `Func` |
| `Sealean/Json/Correct.lean` | conditional producer agreement over a named reference premise |
| `Sealean/Json/Main.lean` | conditional `SpecCorrect` theorems for the model producer |
| `Sealean/Json/Artifact.lean` | benchmark limits and artifact-identity record |

## Example

```lean
def storeByteContract : Contract where
  pre := storeBytePre
  post := storeBytePost

theorem storeByte_totalCorrect : SatisfiesTotal storeByteFunc storeByteContract := …
```

The precondition names a live, writable byte; the postcondition says the byte
loads back as `42`, every other block is unchanged, and the written block's
other cells are unchanged. The proof constructs the finite run from `Step` and
uses the kernel-checked load-after-store and frame lemmas in `Core/Mem.lean`.

## Limits

Contracts are stated over the core `Func` term. The benchmarked SIMD producer is
not yet connected to it. The shipped scalar entry `json_parse` in
`c/json_parser.c` is proved total and fault-free in
`Sealean/Examples/ParserFull.lean`, whose canonical-line guards and source
digest bind it to that exact C text: every admitted call terminates, writes only
the tape prefix its record count bounds, leaves the rest of memory unchanged,
and returns the reference status, with the reference token list on `ok`. Its
reference is the tokenizer in `Sealean/Json/Walk.lean` and the machine in
`Sealean/Examples/Grammar.lean`, not Lean-LLVM's parser; its limits are an input
bound `bs.length < 2 ^ 30`, the representability bound the record word's 30-bit
token offsets impose, and an eight-level nesting stack, with a record budget of
`cap - 2` from the caller's `cap`. `Sealean.Json.jsonParse_entry_correct_cReference`
in `Sealean/Json/CBoundary.lean` is the unconditional call-boundary theorem: it
starts from that entry's actual arguments and initial heap, proves termination,
terminal uniqueness and fault freedom, identifies the returned status word with
the reference status and the decoded final heap with the entry's observation,
and states the reference's `ok`, `invalid`, capacity and depth policy under the
shipped `json_parse` name, discharging the five-field `CReferencePremise` at the
constructed canonical `cReference`.
`Sealean.Json.jsonParse_entry_correct` remains the general-premise form taking
`(P : CReferencePremise cap r)`; `docs/c-json-parser.md` states the theorem and
its trust boundary. `ParserSlice.lean` and
`ParserScalars.lean` keep the earlier narrower bodies. Calls are first order
over `Func` terms, with no global environment and no recursion;
struct fields and array elements are lvalues over the caller's memory. There
are no floats, no `switch`/`goto`, and no integer/pointer casts. Nothing here
claims correspondence to a C compiler or to machine code. `ROADMAP.md` records
these as explicit items rather than silent gaps.
