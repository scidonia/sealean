/-
Diagnostic fixtures for the all-input totality and fault-freedom formalization.

These `#guard` rows are diagnostics, not kernel evidence: the statements
themselves are the kernel theorems in `Sealean.Newuidmap.Bridge.Totality`, and
the census in `Check.lean` is their receipt. The rows below cover the explicit
fuel bounds at one and two ranges, the three terminal outcome predicates on
concrete values, the argument-string fixture, the verify-ranges pointer-shape
admission at nonpositive ranges, the witness map-file block separation, and
non-tautology sanity checks between distinct fuels, exit codes and outcome
shapes.
-/
import Sealean.Newuidmap.Bridge.Totality

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Sealean Sealean.Newuidmap Sealean.C.Obj Sealean.C.Source
open Sealean.C.Source.Admission Sealean.Extern

namespace Sealean.Newuidmap.Bridge

/-- Mirror of `GetMapRangesOutcome` as a boolean. The predicate is the
existential form `∃ b o, v = .ptr b o`, which has no evaluable `Decidable`
instance over `Nat`, so the diagnostics evaluate the equivalent constructor
test `Val.isPtr`. -/
private def fixtureGetMapRangesOutcomeB (v : Val) : Bool := Val.isPtr v

private def fixtureVerifyRangesOutcomeB (v : Val) : Bool :=
  decide (v = .undef) || decide (v = exitBoundaryVal 1)

private theorem fixtureVerifyRangesOutcome_iff (v : Val) :
    VerifyRangesOutcome v ↔ fixtureVerifyRangesOutcomeB v = true := by
  simp [VerifyRangesOutcome, fixtureVerifyRangesOutcomeB]

private def fixtureWriteMappingOutcomeB (v : Val) : Bool :=
  decide (v = .undef) || decide (v = exitBoundaryVal 1) ||
    decide (v = exitBoundaryVal 13)

private theorem fixtureWriteMappingOutcome_iff (v : Val) :
    WriteMappingOutcome v ↔ fixtureWriteMappingOutcomeB v = true := by
  simp [WriteMappingOutcome, fixtureWriteMappingOutcomeB, or_assoc]

private theorem fixtureGetMapRangesOutcome_iff (v : Val) :
    GetMapRangesOutcome v ↔ Val.isPtr v = true := by
  cases v with
  | undef =>
      constructor
      · intro h
        unfold GetMapRangesOutcome at h
        rcases h with ⟨b, o, h⟩
        cases h
      · intro h
        cases h
  | int x =>
      constructor
      · intro h
        unfold GetMapRangesOutcome at h
        rcases h with ⟨b, o, h⟩
        cases h
      · intro h
        cases h
  | ptr b o =>
      exact ⟨fun _ => rfl, fun _ => ⟨b, o, rfl⟩⟩

/-- Boolean mirror of the unconditional pointer-shape conjunct of
`VerifyRangesAdmission`: a non-errno pointer is accepted, and every non-pointer
value is rejected. The equivalence below ties the mirror to the admission
existential. -/
private def fixtureVerifyRangesPwShapeB (pw : Val) : Bool :=
  match pw with
  | .ptr b _ => decide (b ≠ Sealean.Extern.errnoBlock)
  | _ => false

private theorem fixtureVerifyRangesPwShape_iff (pw : Val) :
    (∃ (b : Block) (o : Offset), pw = .ptr b o ∧
      b ≠ Sealean.Extern.errnoBlock) ↔
      fixtureVerifyRangesPwShapeB pw = true := by
  cases pw with
  | undef => simp [fixtureVerifyRangesPwShapeB]
  | int x => simp [fixtureVerifyRangesPwShapeB]
  | ptr b o =>
      constructor
      · rintro ⟨b', o', heq, hb⟩
        cases heq
        simp [fixtureVerifyRangesPwShapeB, hb]
      · intro h
        refine ⟨b, o, rfl, ?_⟩
        simpa [fixtureVerifyRangesPwShapeB] using h

/-- Nonpositive-range verify admission still binds `pw` before the loop branch,
so the pointer-shape conjunct applies there as well. -/
private def fixtureNonpositiveVerifyPwB (rangesArg : Int) (pw : Val) : Bool :=
  decide (rangesArg ≤ 0) && fixtureVerifyRangesPwShapeB pw

/-- Boolean mirror of the witness map-file pointer/literal separation: the
witness map-file block is distinct from 0, the errno block and the exit-boundary
block, and its NUL-terminated literal is present in the witness state. -/
private def fixtureWitnessMapFileB : Bool :=
  decide (witnessMapPathBlock ≠ 0) &&
  decide (witnessMapPathBlock ≠ Sealean.Extern.errnoBlock) &&
  decide (witnessMapPathBlock ≠ exitBoundaryBlock) &&
  CStringAtB witnessState.obj.mem witnessMapPathBlock 0 witnessMapPathBytes

#guard decide (pinnedProfileFuel 1 = 1024)
#guard decide (getMapRangesFuel 1 = 2048)
#guard decide (verifyRangesFuel 1 = 2048)
#guard decide (writeMappingFuel 1 = 2048)
#guard decide (pinnedProfileFuel 2 = 1536 ∧ getMapRangesFuel 2 = 3072 ∧
  verifyRangesFuel 2 = 3072 ∧ writeMappingFuel 2 = 3072)
#guard fixtureVerifyRangesOutcomeB .undef
#guard fixtureVerifyRangesOutcomeB (exitBoundaryVal 1)
#guard (!fixtureVerifyRangesOutcomeB (exitBoundaryVal 13) &&
  !fixtureVerifyRangesOutcomeB (.int 0))
#guard fixtureWriteMappingOutcomeB .undef
#guard fixtureWriteMappingOutcomeB (exitBoundaryVal 1)
#guard fixtureWriteMappingOutcomeB (exitBoundaryVal 13)
#guard (!fixtureWriteMappingOutcomeB (exitBoundaryVal 2) &&
  !fixtureWriteMappingOutcomeB (.ptr 5 0))
#guard fixtureGetMapRangesOutcomeB (.ptr 5 0) &&
  fixtureGetMapRangesOutcomeB (.ptr 0 0) &&
  !fixtureGetMapRangesOutcomeB .undef &&
  !fixtureGetMapRangesOutcomeB (.int 0)
#guard decide (totalityArgStrings =
  [[49, 48, 48, 48], [49, 48, 48, 48, 48, 48], [49]])
#guard decide (totalityArgStrings.length = 3 ∧
  totalityArgStrings.map List.length = [4, 6, 1])
#guard decide (pinnedProfileFuel 1 ≠ getMapRangesFuel 1 ∧
  verifyRangesFuel 1 ≠ writeMappingFuel 1 + 1 ∧
  exitBoundaryVal 1 ≠ exitBoundaryVal 13)
#guard (pinnedTrivialTotalOracle witnessState.world "strcmp"
  [.ptr 1 0, .ptr 2 0]).isSome
#guard (pinnedTrivialTotalOracle witnessState.world "calloc"
  [.int 1, .int 3]).isSome
#guard (pinnedTrivialTotalOracle witnessState.world "unknown" []).isNone
#guard (fixtureVerifyRangesPwShapeB (.ptr 5 0) &&
  !fixtureVerifyRangesPwShapeB (.int 5) &&
  !fixtureVerifyRangesPwShapeB .undef &&
  !fixtureVerifyRangesPwShapeB (.ptr Sealean.Extern.errnoBlock 0) &&
  fixtureNonpositiveVerifyPwB (-1) (.ptr 5 0) &&
  !fixtureNonpositiveVerifyPwB (-1) (.int 5) &&
  fixtureNonpositiveVerifyPwB 0 (.ptr 5 0) &&
  !fixtureNonpositiveVerifyPwB 0 (.int 5))
#guard (fixtureWitnessMapFileB &&
  decide (witnessMapPathBlock ≠ 0 ∧
    witnessMapPathBlock ≠ Sealean.Extern.errnoBlock ∧
    witnessMapPathBlock ≠ exitBoundaryBlock) &&
  CStringAtB witnessState.obj.mem witnessMapPathBlock 0 witnessMapPathBytes)

end Sealean.Newuidmap.Bridge
