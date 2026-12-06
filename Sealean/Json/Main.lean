/-
The JSON specification theorem at the producer boundary.

`specCorrect_of_agrees` (`Sealean/Json/Contract.lean`) composes agreement into
the specification; `cProducer_agrees_of_premise` (`Sealean/Json/Correct.lean`)
supplies agreement from an explicit reference premise. This module applies the
two in order and instantiates them at the canonical walk reference.

What is claimed: the model producer satisfies `SpecCorrect` under the
reference premise, and at the canonical reference without it (its 30-bit
input bound aside). What is not claimed: no theorem here constructs
Lean-LLVM's parser, proves the premise at the Lean-LLVM instrumentation,
relates the compiled C walk to the model, or equates the Sealean tape with
`decodeNativeOut`. The trust boundary is recorded in `docs/json-correctness.md`.
-/

import Sealean.Json.Contract
import Sealean.Json.Correct

set_option maxRecDepth 1000000

namespace Sealean.Json

/-- **The model producer satisfies the JSON-spec contract under the reference
premise.** `Correct` carries the success, syntax-refusal and limit-status
directions; `Complete` carries acceptance of every valid document within the
limits. Both come from the reference parser's own theorems, reached through the
walk's agreement with it; the premise is a hypothesis, not an axiom. -/
theorem specCorrect_of_premise (l : Examples.Limits) (r : Reference)
    (P : ReferencePremise l r) : SpecCorrect r (cProducer l) :=
  specCorrect_of_agrees r (cProducer l) (cProducer_agrees_of_premise l r P)

/-- The Lean-LLVM bundle instance. The bundle is a hypothesis of this theorem:
nothing here constructs Lean-LLVM's parser or proves its premise. -/
theorem specCorrect_leanllvm (l : Examples.Limits) (L : LeanLLVM l) :
    SpecCorrect (leanllvmReference L) (cProducer l) :=
  specCorrect_of_premise l L.ref L.premise

/-- The canonical walk reference realizes the premise, so the JSON-spec contract
holds of it with no hypothesis beyond the 30-bit input bound the walk needs. -/
theorem specCorrect_walkReference (l : Examples.Limits) (hmax : l.maxInput < 2 ^ 30) :
    SpecCorrect (walkReference l hmax) (cProducer l) :=
  specCorrect_of_premise l (walkReference l hmax) (walkReference_premise l hmax)

/-! ## Non-triviality witnesses -/

/-- The canonical reference satisfies the premise at the witness limits. -/
example : ReferencePremise ⟨100, 100, 100⟩ (walkReference ⟨100, 100, 100⟩ (by decide)) :=
  walkReference_premise ⟨100, 100, 100⟩ (by decide)

/-- The bundle that `specCorrect_leanllvm` takes as a hypothesis is inhabited at
the canonical reference. -/
example : Nonempty (LeanLLVM ⟨100, 100, 100⟩) :=
  ⟨⟨walkReference ⟨100, 100, 100⟩ (by decide),
      walkReference_premise ⟨100, 100, 100⟩ (by decide)⟩⟩

/-- The composed contract's completeness half at the canonical two-byte number
document: the producer's status there is the reference's success. -/
example : ((cProducer ⟨100, 100, 100⟩).run Examples.w2Doc.bytes).status = .ok :=
  (specCorrect_walkReference ⟨100, 100, 100⟩ (by decide)).2 Examples.w2Doc.bytes
    (Examples.JValue.num [0x31, 0x32])
    ⟨Examples.w2Doc.toks, Walk.tokenize_canonical (by decide) Examples.w2_valid,
      Examples.w2_valid⟩
    ⟨by decide,
      by rw [← Examples.depth_eq Examples.w2_jv, Examples.w2_depth]; decide,
      by rw [← Examples.tokenCount_eq Examples.w2_jv, Examples.w2_tokenCount]; decide⟩

#print axioms specCorrect_of_premise
#print axioms specCorrect_leanllvm
#print axioms specCorrect_walkReference

end Sealean.Json
