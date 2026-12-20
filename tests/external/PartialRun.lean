/-
  Row driver for the external partial and non-returning contract interface.

  Imports `Sealean.External` and the external-only `PartialFixture`, then runs
  the E8 behavior rows. Rows print `PASS <row>` or `FAIL <row>: <detail>`; the
  run ends with `N passed, M failed`. Exit status: 0 every row passed, 1 a row
  failure, 2 a usage or setup error.
-/
import Sealean.External
import PartialFixture

open Sealean
open Sealean.External
open Sealean.C.Source

namespace PartialRun

/-! ## Row bookkeeping -/

private structure Tally where
  passed : Nat := 0
  failed : Nat := 0

private def passRow (t : Tally) (row : String) : IO Tally := do
  IO.println s!"PASS {row}"
  pure { t with passed := t.passed + 1 }

private def failRow (t : Tally) (row detail : String) : IO Tally := do
  IO.eprintln s!"FAIL {row}: {detail}"
  pure { t with failed := t.failed + 1 }

private def pureRow (t : Tally) (row : String) (r : Except String Unit) :
    IO Tally :=
  match r with
  | .ok () => passRow t row
  | .error detail => failRow t row detail

private def expectTrue (what : String) (cond : Bool) : Except String Unit :=
  if cond then .ok () else .error what

private def optIsNone {α : Type} : Option α → Bool
  | none => true
  | some _ => false

/-! ## E8 rows -/

private def e8PanicDeclarationRow : Except String Unit := do
  let _ : partialPanicEntry.contract.NonReturning := partialPanic_nonReturning
  let _ : ¬ partialPanicEntry.contract.Realized := partialPanic_not_realized
  let _ : partialRegistry.assumptions =
      [("external_panic", "external.assumption.external_panic")] :=
    partialRegistry_assumptions_eq
  let _ : partialPanicEntry.exec? = none :=
    (declareNonReturning_shape externalPanic).1
  let _ : partialPanicEntry.assumptionId? =
      some "external.assumption.external_panic" :=
    (declareNonReturning_shape externalPanic).2.1
  let _ : partialPanicEntry.toKernel = none :=
    (declareNonReturning_shape externalPanic).2.2
  let _ : partialPanicAssumption.contract.PartialRealized :=
    partialPanicAssumption.partialRealized
  let _ : partialPanicAssumption.contract.trust =
      .assumed partialPanicAssumption.id :=
    partialPanicAssumption.trust
  expectTrue "panic entry has a transition" (optIsNone partialPanicEntry.exec?)
  expectTrue "panic entry has a verified kernel" (optIsNone partialPanicEntry.toKernel)
  expectTrue "panic entry assumption id differs"
    (decide (partialPanicEntry.assumptionId? =
      some "external.assumption.external_panic"))
  expectTrue "panic entry trust label differs"
    (decide (partialPanicEntry.contract.trust =
      .assumed "external.assumption.external_panic"))
  expectTrue "partial registry assumption list differs"
    (decide (partialRegistry.assumptions =
      [("external_panic", "external.assumption.external_panic")]))
  expectTrue "trust boundary lacks the panic assumption"
    (decide (("external_panic", "external.assumption.external_panic") ∈
      (trustBoundary partialRegistry).assumptions))
  let _ : ¬ partialPanicEntry.contract.Realized := by
    intro h
    exact partialPanic_not_realized h

private def e8GuardUnreachableRow : Except String Unit := do
  let _ : checkProgramWithExtern partialLayout partialRegistry
      PartialPanicHelper = .ok () := PartialPanicHelper_check
  let _ : ProgramTypingWithExtern partialLayout partialRegistry
      PartialPanicHelper := PartialPanicHelper_typed
  let _ : checkProgramWithExtern partialLayout partialRegistry
      PartialPanicHelper_mutant = .ok () := PartialPanicHelper_mutant_check
  let _ : ProgramTypingWithExtern partialLayout partialRegistry
      PartialPanicHelper_mutant := PartialPanicHelper_mutant_typed
  let _ : Not (PartialPanicHelper = PartialPanicHelper_mutant) :=
    PartialPanicHelper_mutation
  let _ : ∀ args m, partialGuardAdmits args m →
      ¬ AbortsWith partialRegistry PartialPanicHelper "guard" args m :=
    PartialPanicHelper_guard_unreachable
  let _ : SingleThreadTheoremWith partialRegistry PartialPanicHelper "guard"
      partialGuardAdmits := PartialPanicHelper_guarded_returns
  let _ : partialGuardAdmits [.int 1] Mem.empty := rfl
  let _ : ¬ partialGuardAdmits [] Mem.empty := by
    intro h
    cases h
  expectTrue "guard helper function names differ"
    (PartialPanicHelper.funcs.map (·.name) == ["guard"])
  let _ : ¬ partialGuardAdmits [.int 2] Mem.empty := by
    intro h
    cases h
  expectTrue "guard helper mutation equality is not inert"
    (decide (PartialPanicHelper ≠ PartialPanicHelper_mutant))

private def e8PartialOutcomeRow : Except String Unit := do
  let _ : partialHelperSequential.SatisfiesWith partialRegistry
      PartialPanicHelper "guard" := PartialPanicHelper_partial_satisfies
  let _ : PartialSingleThreadTheoremWith partialRegistry PartialPanicHelper
      "guard" partialHelperSequential.pre partialHelperSequential.post :=
    PartialPanicHelper_partial_outcome
  let _ : PartialSingleThreadTheoremWith partialRegistry PartialPanicHelper
      "guard" partialHelperSequential.pre partialHelperSequential.post :=
    partialHelperSequential.toPartialSingleThreadTheoremWith
      PartialPanicHelper_partial_satisfies
  let _ : partialHelperSequential.pre [.int 0] Mem.empty := ⟨0, rfl⟩
  let _ : partialHelperSequential.pre [.int 1] Mem.empty := ⟨1, rfl⟩
  let _ : ¬ partialHelperSequential.pre [] Mem.empty := by
    intro h
    obtain ⟨k, hk⟩ := h
    cases hk
  let _ : partialHelperSequential.faults = [] := rfl
  let _ : partialHelperSequential.footprint =
      Sealean.Contracts.Footprint.empty := rfl
  let _ : ("external_panic", "external.assumption.external_panic") ∈
      partialHelperSequential.assumptions := by
    change ("external_panic", "external.assumption.external_panic") ∈
      [("external_panic", "external.assumption.external_panic")]
    exact List.mem_cons_self ..
  let _ : ("external_panic", "external.assumption.external_panic") ∈
      (trustBoundary partialRegistry).assumptions := by
    rw [trustBoundary_assumptions, partialRegistry_assumptions_eq]
    exact List.mem_cons_self ..
  expectTrue "partial helper permitted fault list is nonempty"
    (decide (partialHelperSequential.faults = []))
  expectTrue "partial helper footprint is nonempty"
    (decide (partialHelperSequential.footprint =
      Sealean.Contracts.Footprint.empty))
  expectTrue "partial helper assumptions list is empty"
    (decide (partialHelperSequential.assumptions ≠ []))
  expectTrue "partial helper assumption pair differs"
    (decide (partialHelperSequential.assumptions =
      [("external_panic", "external.assumption.external_panic")]))

private def e8ModeledPartialRow : Except String Unit := do
  let _ : partialModeledEntry.contract.PartialRealized :=
    PartialModeledEntry_partialRealized
  let _ : ¬ partialModeledEntry.contract.Realized :=
    PartialModeledEntry_not_realized
  let _ : externExecWith [partialModeledEntry] "external_partial_modeled"
      Mem.empty [] = .ok (Mem.empty, .undef) ∧
        ¬ partialModeledEntry.contract.aborts [] Mem.empty ∧
        partialModeledEntry.contract.post [] Mem.empty .undef Mem.empty :=
    PartialModeledEntry_returns_ok
  let _ : partialModeledEntry.exec? = none := rfl
  let _ : partialModeledEntry.toKernel = none := rfl
  let _ : partialModeledEntry.assumptionId? = none :=
    modeled_entry_no_assumption partialModeledEntry rfl
  expectTrue "modeled partial entry has a returning transition"
    (optIsNone partialModeledEntry.exec?)
  expectTrue "modeled partial entry has a verified kernel"
    (optIsNone partialModeledEntry.toKernel)
  expectTrue "modeled partial entry carries an assumption id"
    (optIsNone partialModeledEntry.assumptionId?)
  expectTrue "modeled partial entry trust label differs"
    (decide (partialModeledEntry.contract.trust = .modeled))
  expectTrue "modeled partial entry name missing from modeled boundary"
    (decide (partialModeledEntry.contract.name ∈
      (trustBoundary [partialModeledEntry]).modeled))
  expectTrue "modeled partial entry carries a boundary assumption"
    (decide ((trustBoundary [partialModeledEntry]).assumptions = []))

private def e8OpaquePartialRow : Except String Unit := do
  let _ : partialOpaqueEntry.contract.PartialRealized :=
    partialOpaqueEntry_partialRealized
  let _ : ¬ partialOpaqueEntry.contract.Realized :=
    partialOpaqueEntry_not_realized
  let _ : partialOpaqueEntry.exec? = none ∧
      partialOpaqueEntry.assumptionId? =
        some "external.assumption.external_partial_opaque" ∧
      partialOpaqueEntry.toKernel = none :=
    partialOpaqueEntry_shape
  let _ : partialOpaqueRegistry.assumptions =
      [("external_partial_opaque", "external.assumption.external_partial_opaque"),
       ("external_panic", "external.assumption.external_panic")] :=
    partialOpaqueRegistry_assumptions_eq
  let _ : ("external_partial_opaque", "external.assumption.external_partial_opaque") ∈
      (trustBoundary partialOpaqueRegistry).assumptions :=
    partialOpaqueEntry_assumption_visible
  let _ : partialOpaqueAssumption.contract.PartialRealized :=
    partialOpaqueAssumption.partialRealized
  let _ : ¬ partialOpaqueAssumption.contract.aborts [] Mem.empty ∧
      ∃ v m', partialOpaqueAssumption.contract.post [] Mem.empty v m' :=
    partialOpaqueAssumption_returning_input
  let _ : partialOpaqueAssumption.contract.aborts [.int 0] Mem.empty ∧
      ¬ ∃ v m', partialOpaqueAssumption.contract.post [.int 0] Mem.empty v m' :=
    partialOpaqueAssumption_abort_input
  let _ : ¬ partialOpaqueAssumption.contract.aborts [] Mem.empty :=
    partialOpaqueAssumption_returning_input.1
  let _ : partialOpaqueAssumption.contract.aborts [.int 0] Mem.empty :=
    partialOpaqueAssumption_abort_input.1
  let _ : partialOpaqueEntry.exec? = none := partialOpaqueEntry_shape.1
  let _ : partialOpaqueEntry.assumptionId? =
      some "external.assumption.external_partial_opaque" :=
    partialOpaqueEntry_shape.2.1
  let _ : partialOpaqueEntry.toKernel = none := partialOpaqueEntry_shape.2.2
  expectTrue "opaque partial entry has a returning transition"
    (optIsNone partialOpaqueEntry.exec?)
  expectTrue "opaque partial entry has a verified kernel"
    (optIsNone partialOpaqueEntry.toKernel)
  expectTrue "opaque partial entry assumption id differs"
    (decide (partialOpaqueEntry.assumptionId? =
      some "external.assumption.external_partial_opaque"))
  expectTrue "opaque partial registry assumptions differ"
    (decide (partialOpaqueRegistry.assumptions =
      [("external_partial_opaque", "external.assumption.external_partial_opaque"),
       ("external_panic", "external.assumption.external_panic")]))
  expectTrue "opaque partial boundary lacks the assumption pair"
    (decide (("external_partial_opaque",
        "external.assumption.external_partial_opaque") ∈
      (trustBoundary partialOpaqueRegistry).assumptions))
  expectTrue "opaque partial assumption name differs"
    (decide (partialOpaqueAssumption.name = "external_partial_opaque"))
  expectTrue "opaque partial assumption id differs"
    (decide (partialOpaqueAssumption.id =
      "external.assumption.external_partial_opaque"))

private def e8TrustBoundaryRow : Except String Unit := do
  let _ : partialComposedResult.boundary.assumptions =
      partialRegistry.assumptions := partialComposed_boundary_assumptions
  let _ : (partialPanicAssumption.name, partialPanicAssumption.id) ∈
      partialComposedResult.boundary.assumptions :=
    partialComposed_assumption_visible
  let _ : (¬ partialPanicAssumption.contract.aborts [] Mem.empty ∧
      ∃ v m', partialPanicAssumption.contract.post [] Mem.empty v m') ∨
      (partialPanicAssumption.contract.aborts [] Mem.empty ∧
        ¬ ∃ v m', partialPanicAssumption.contract.post [] Mem.empty v m') :=
    partialComposed_assumption_outcome
  let _ : PartialSingleThreadTheoremWith partialRegistry PartialPanicHelper
      "guard" partialHelperSequential.pre partialHelperSequential.post :=
    composedPartialWith_single_thread partialComposedResult
  let _ : partialComposedResult.single_thread =
      PartialPanicHelper_partial_outcome := rfl
  let _ : partialComposedResult.registry = partialRegistry := rfl
  let _ : partialComposedResult.boundary =
      trustBoundary partialRegistry := rfl
  let _ : partialComposedResult.assumptions = [partialPanicAssumption] := rfl
  expectTrue "composed boundary assumptions differ from registry"
    (decide (partialComposedResult.boundary.assumptions =
      partialRegistry.assumptions))
  expectTrue "composed boundary lacks panic assumption pair"
    (decide (("external_panic", "external.assumption.external_panic") ∈
      partialComposedResult.boundary.assumptions))
  expectTrue "composed result carries a different registry"
    (decide (partialComposedResult.registry.assumptions =
      partialRegistry.assumptions))
  expectTrue "composed result assumption list length differs"
    (decide (partialComposedResult.assumptions.length = 1))

/-! ## Entry point -/

private def usage : String := "usage: PartialRun.lean [--help]"

private def runAll : IO UInt32 := do
  let mut t : Tally := {}
  t ← pureRow t "e8-panic-declaration" e8PanicDeclarationRow
  t ← pureRow t "e8-guard-unreachable" e8GuardUnreachableRow
  t ← pureRow t "e8-partial-outcome" e8PartialOutcomeRow
  t ← pureRow t "e8-modeled-partial" e8ModeledPartialRow
  t ← pureRow t "e8-opaque-partial" e8OpaquePartialRow
  t ← pureRow t "e8-trust-boundary" e8TrustBoundaryRow
  IO.println s!"{t.passed} passed, {t.failed} failed"
  return if t.failed = 0 then 0 else 1

end PartialRun

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => PartialRun.runAll
  | ["--help"] =>
      IO.println PartialRun.usage
      return 0
  | _ =>
      IO.eprintln PartialRun.usage
      return 2
