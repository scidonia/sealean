# JSON producer specification

## 1. Status

This is the complete specification of the JSON producer experiment and its
correctness statement against Lean-LLVM's JSON semantics. The specification is
machine-checked as an interface and its composition theorem is proved:
`Sealean/Json/Contract.lean`, `specCorrect_of_agrees`. The open item is the C
implementation's agreement with the reference entry (`Agrees`); no theorem
claims that item is proved. The evidence map in section 8 separates the two.

The benchmarked artifact and the measurement are in
`experiments/json-bench/`; the proof status without the specification detail is
in `docs/json-correctness.md`.

## 2. The specification at a glance

| Part | Value |
| --- | --- |
| Kind | `interface` |
| Statement | `specCorrect_of_agrees {r : Reference} {p : Producer} (h : Agrees r p) : SpecCorrect r p`, with `Agrees`, `Correct`, `Complete`, `SpecCorrect` as defined in `Sealean/Json/Contract.lean` |
| Why | A producer that returns the reference parser's tape, tokens and refusals on every input is correct against the JSON document relation. |
| Implementation obligation | the C producer of section 7 (open): its `SatisfiesTotal` run must yield an `Observation` satisfying `Agrees` at the LeanLLVM instance |
| Witness | `toyReference_correct : SpecCorrect toyReference toyProducer` (inhabited interface); the LeanLLVM instantiation is the evidence that the interface's fields are the real definitions, section 5 |
| Allowed axioms | `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`. The composition theorems report no axioms at all (section 9). |
| Source | Lean-LLVM `LeanLLVM/JSON/{Spec,Parse,Tape,Public,PublicNative}.lean` and the C producer at lean-llvm `649ec5b` |
| Module | `Sealean/Json/Contract.lean` |
| Imports | none |
| Depends on | the LeanLLVM instantiation by mapping (section 5); the C implementation proof (section 7) |

## 3. The specification's carriers

```lean
abbrev Bytes := List UInt8

inductive Status | ok | invalid | inputTooLong | depthExceeded | outOfCapacity

structure Refusal where reason found lit offset : Nat
inductive Kind | openBracket | closeBracket | openBrace | closeBrace | comma | colon
              | null | boolTrue | boolFalse | number | string
structure Token where kind : Kind; start stop : Nat

structure Observation where
  status : Status
  refusal : Option Refusal
  tokens : List Token
```

`Observation` is everything a call exposes: the status word, the refusal payload
that accompanies a non-`ok` status, and the ordered record stream. `Token`
fixes the 4-bit kind and the two 30-bit source offsets of the packed record, so
the token stream is the tape's own token vocabulary, not a re-encoding.

## 4. The reference interface

`Reference` is the JSON semantics and the proved reference parser, with no
implementation of either:

```lean
structure Reference where
  Value : Type
  ValidDocument : Bytes → Value → Prop
  Tape : Type
  decodeTape : Tape → Option Value
  tokensOf : Tape → List Token
  MaxInput MaxDepth MaxTokens : Nat
  withinLimits : Bytes → Value → Prop
  Error : Type
  statusOf : Error → Status
  errorOf : Error → Refusal
  parse : Bytes → Except Error Tape
  sound : ∀ bs t, parse bs = .ok t →
    ∃ v, ValidDocument bs v ∧ decodeTape t = some v
  complete : ∀ bs v, ValidDocument bs v → withinLimits bs v →
    ∃ t, parse bs = .ok t
  invalid : ∀ bs e, parse bs = .error e → statusOf e = .invalid →
    ¬ ∃ v, ValidDocument bs v
  error_not_ok : ∀ e, statusOf e ≠ .ok
```

The producer contract is stated over two predicates:

```lean
def Agrees (r : Reference) (p : Producer) : Prop :=
  ∀ bs o, p.run bs = o →
    match r.parse bs with
    | .ok t => o.status = .ok ∧ o.tokens = r.tokensOf t
    | .error e => o.status = r.statusOf e ∧ o.refusal = some (r.errorOf e)

def Correct (r : Reference) (p : Producer) : Prop :=
  ∀ bs,
    (∀ o, p.run bs = o → o.status = .ok →
      ∃ t v, r.parse bs = .ok t ∧ r.decodeTape t = some v ∧
        r.ValidDocument bs v ∧ o.tokens = r.tokensOf t) ∧
    (∀ o, p.run bs = o → o.status = .invalid →
      ¬ ∃ v, r.ValidDocument bs v) ∧
    (∀ o, p.run bs = o →
      (o.status = .inputTooLong ∨ o.status = .depthExceeded ∨
        o.status = .outOfCapacity) →
      ∃ e, r.parse bs = .error e ∧ r.statusOf e = o.status ∧
        o.refusal = some (r.errorOf e))

def Complete (r : Reference) (p : Producer) : Prop :=
  ∀ bs v, r.ValidDocument bs v → r.withinLimits bs v →
    (p.run bs).status = .ok

def SpecCorrect (r : Reference) (p : Producer) : Prop :=
  Correct r p ∧ Complete r p
```

`Agrees` is the one implementation obligation. `Correct` is the JSON
soundness, refusal and limit-status contract; `Complete` is the acceptance
direction. A limit outcome is not a syntax verdict: the third conjunct requires
it to be the reference's own limit error, and makes no validity claim about the
input.

## 5. Instantiation with Lean-LLVM's JSON semantics

| `Reference` field | Lean-LLVM definition or theorem |
| --- | --- |
| `Bytes` | `ByteString.Bytes` (`List UInt8`) |
| `Value` | `LeanLLVM.JSON.Value` (`Spec.lean`) |
| `ValidDocument` | `LeanLLVM.JSON.ValidDocument` (`Spec.lean:486`), `RfcText ∧ Policy` |
| `Tape` | `LeanLLVM.JSON.Tape` (`Tape.lean:60`) |
| `decodeTape` | `LeanLLVM.JSON.decodeTape` (`Tape.lean:326`) |
| `tokensOf` | `Tape.tokens` |
| `Token` / `Kind` | `LeanLLVM.JSON.Token` and `Token.tag` (`Tape.lean:49`) |
| `Error` | `LeanLLVM.JSON.ParseError` |
| `statusOf` | `ParseError`'s order: `invalid = 1`, `inputTooLong = 2`, `depthExceeded = 3`, `outOfCapacity = 4`; `ok = 0` |
| `errorOf` | the `Reject` payload: reason, found byte, literal selector, offset |
| `parse` | `LeanLLVM.JSON.parseBytes Limits.default` |
| `MaxInput`, `MaxDepth`, `MaxTokens` | `Limits.default` fields |
| `withinLimits` | `bs.length ≤ MaxInput ∧ v.depth ≤ MaxDepth ∧ v.tokenCount ≤ MaxTokens` |
| `sound` | the success conjunct of `parseBytes_default_sound` |
| `complete` | `parseBytes_default_complete` |
| `invalid` | the refusal conjunct of `parseBytes_default_sound` |
| `error_not_ok` | the status order above |

The C ABI's observation is the decoded object:

- `parseBytesNativeTape l input` is one `@[extern "leanllvm_json_tape_native"]`
  call followed by `decodeNativeOut` (`LeanLLVM/JSON/ParseNative.lean`).
- `decodeNativeOut` reads the 16-byte header (`status`, `reason`, `found`,
  `lit`, `offset`) and the `8 * count` records, and returns
  `Except ParseError NativeTape`.
- `Observation.tokens` is `NativeTape.tokens`, i.e. `recordToken` over each
  record; `Observation.status` and `Observation.refusal` are the header's
  status and payload.
- `Agrees` at this instance is: for every input, the decoded C object is the
  reference's success tape with the same tokens, or the reference's error with
  the same status and payload.

## 6. The end-to-end theorem

Lean-LLVM proves the two halves:

```lean
-- NativeEntry.lean:1570, at Limits.default
theorem producerSound : ProducerSound Limits.default

-- JsonTapeNativeRun.lean:303, the trust bundle
theorem nativeParserCorrect_of_trust {emit : Function}
    (h : NativeRunTrust Limits.default emit) : NativeParserCorrect
```

`NativeRunTrust` has three fields: `abi : NativeABI l`,
`compiledWalk : CompiledWalkImplementsModel l emit`, and
`artifact : FlatValidateBodyArtifact emit`. `CompiledWalkImplementsModel`
(`JsonTapeNativeRun.lean:212`) is the single algorithmic premise; the module
records that no theorem proves it.

The specification's composition is `specCorrect_of_agrees` (proved, axiom-free):
once the decoded C observation satisfies `Agrees`, the JSON contract
`SpecCorrect` follows from the reference's proved `sound`, `complete`, `invalid`
and `error_not_ok`. The C implementation item is exactly:

```lean
-- to be proved about the C program, not assumed here
theorem cProducer_agrees : Agrees leanllvmReference cProducer
```

and `specCorrect_of_agrees cProducer_agrees` is then the JSON-spec theorem. In
Lean-LLVM's vocabulary this is the `NativeCRefines` link together with the ABI
packing; `nativeParserCorrect_of_sound` already composes those into
`NativeParserCorrect`.

## 7. The C-facing obligation in Sealean's semantics

The producer is a C function with this observable boundary:

```c
uint64_t leanllvm_json_tape_flat(
    const uint8_t *data, uint64_t n,
    uint64_t max_input, uint64_t max_depth, uint64_t max_tokens,
    uint64_t *rec, uint64_t cap, tape_outcome *out);
```

Its Sealean contract is a `Contract` at the current C semantics:

- **Pre**: `data` names `n` readable initialized bytes; `rec` names `cap`
  writable 8-byte records; `out` names a writable 6-word outcome; the limits are
  the configured ones; `cap ≥ n`, `max_tokens ≥ n`, `n ≤ max_input`.
- **Post**: the frame is the caller's heap except `rec[0..count)` and the six
  `out` words; `out.status`, `out.reason`, `out.found`, `out.lit`,
  `out.offset`, `out.count` are the reference's outcome; `rec[0..count)` decodes
  to `Observation.tokens`; the `Observation` satisfies `Agrees` at the
  LeanLLVM instance.
- **Termination**: `SatisfiesTotal` at every admitted call, with the input's own
  limits in `pre`.

That contract cannot yet be written as a Sealean `Func`: the producer uses
`malloc`, packed 64-bit loads and AVX2/PCLMUL intrinsics, none of which the
admitted subset has; first-order calls and struct field access are in the
subset (see `docs/json-correctness.md`). The specification is nevertheless
complete: the obligation above is the implementation proof, and the
composition theorem is the same one.

## 8. Evidence map

| Claim | Evidence | Status |
| --- | --- | --- |
| The reference parser is sound and complete | `LeanLLVM/JSON/Correct.lean`, `Public.lean` | proved |
| The producer model is sound at defaults | `producerSound`, `NativeEntry.lean:1570` (649ec5b) | proved at 649ec5b; module absent at 1e41630 |
| Agreement implies the JSON contract | `specCorrect_of_agrees` | proved, no axioms |
| The interface is inhabited | `toyReference_correct` | proved |
| The C producer agrees with the reference | `CompiledWalkImplementsModel` / `NativeCRefines` | **open** |
| The adapter packs and decodes the object | `NativeABI`, `decodeNativeOut` | named premise; decoder has `#guard` witnesses |
| The Sealean tape ABI decodes the packed object | `Sealean/Json/Abi.lean`: `decodeTape_encodeTape`, `decodeTape_projections`, `encodeTape_length` | proved; equality with `decodeNativeOut` is not claimed |
| The body check refines the pinned body | `flatValidateBody_refines_proof` | proved |

## 9. Checks

- `lake build`: the interface, the composition theorem and the witness compile.
- `bash tests/checks/axioms.sh`: `specCorrect_of_agrees`, `correct_of_agrees`
  and `complete_of_agrees` report no axioms; `toyReference_correct` reports
  `propext`; no `sorryAx`.
- The benchmark's `Observation` mapping is exercised by the 188-document
  differential and the `decodeNativeOut` `#guard` witnesses in Lean-LLVM.

## 10. What a completed implementation proof must add

1. A Sealean `Func` for `leanllvm_json_tape_flat` (after the subset gains the
   allocation, packed loads and vector operations the producer uses), or an
   LLVM-level refinement of the same body.
2. `SatisfiesTotal` for that `Func` at the pre/post of section 7.
3. `Agrees leanllvmReference cProducer`, with the `Observation` decoded from the
   written `out` words and records.
4. The composition `specCorrect_of_agrees` applied to that agreement.

Until item 3 is closed, the honest claim is: **the specification is complete and
its composition is proved; the C producer is not proved to satisfy it.**

The final proof report, with the theorem, axioms and trust boundary, is in `docs/json-proof.md`.
