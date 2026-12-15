/-
Diagnostic fixtures for the all-input totality and fault-freedom formalization.

These `#guard` rows are diagnostics, not kernel evidence: the statements
themselves are the kernel theorems in `Sealean.Newuidmap.Bridge.Totality`, and
the census in `Check.lean` is their receipt. The rows below cover the explicit
fuel bounds at one and two ranges, the three terminal outcome predicates on
concrete values, the argument-string fixture, and non-tautology sanity checks
between distinct fuels, exit codes and outcome shapes.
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

#guard decide (pinnedProfileFuel 1 = 1024)
#guard decide (getMapRangesFuel 1 = 2048)
#guard decide (verifyRangesFuel 1 = 2048)
#guard decide (writeMappingFuel 1 = 2048)
#guard decide (pinnedProfileFuel 2 = 1536 ∧ getMapRangesFuel 2 = 3072 ∧
  verifyRangesFuel 2 = 3072 ∧ writeMappingFuel 2 = 3072)
#guard decide (VerifyRangesOutcome .undef)
#guard decide (VerifyRangesOutcome (exitBoundaryVal 1))
#guard decide (¬ VerifyRangesOutcome (exitBoundaryVal 13) ∧
  ¬ VerifyRangesOutcome (.int 0))
#guard decide (WriteMappingOutcome .undef)
#guard decide (WriteMappingOutcome (exitBoundaryVal 1))
#guard decide (WriteMappingOutcome (exitBoundaryVal 13))
#guard decide (¬ WriteMappingOutcome (exitBoundaryVal 2) ∧
  ¬ WriteMappingOutcome (.ptr 5 0))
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

end Sealean.Newuidmap.Bridge
