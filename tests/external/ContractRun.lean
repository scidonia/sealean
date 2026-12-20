/-
  Row driver for the external sequential-contract interface.

  Imports `Sealean.External` and the external-only `ContractFixture`, then runs
  the E6 behavior rows. Rows print `PASS <row>` or `FAIL <row>: <detail>`; the
  run ends with `N passed, M failed`. Exit status: 0 every row passed, 1 a row
  failure, 2 a usage or setup error.
-/
import Sealean.External
import ContractFixture

open Sealean
open Sealean.External
open Sealean.C.Source

namespace ContractRun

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

/-! ## E6 rows -/

private def e6ContractClausesRow : Except String Unit := do
  let _ : SingleThreadTheorem ContractBody "entry"
      contractBodySequential.pre := contractBodySingleThread
  let _ : SingleThreadTheoremWith contractOpaqueRegistry ContractOpaqueHelper
      "helper" contractHelperSequential.pre := contractHelperSingleThreadWith
  let _ : contractBodySequential.Satisfies contractOpaqueRegistry
      ContractBody "entry" := contractBodySatisfies
  let _ : contractHelperSequential.SatisfiesWith contractOpaqueRegistry
      ContractOpaqueHelper "helper" := contractHelperSatisfiesWith
  let _ := contractBodyAssumptions_nonempty
  let _ := contractHelperAssumptions_nonempty
  let _ := contractBodyAssumptions_pair
  let _ := contractHelperAssumptions_pair
  expectTrue "legacy contract permitted faults are not empty"
    (decide (contractBodySequential.faults = []))
  expectTrue "registry-aware contract permitted faults are not empty"
    (decide (contractHelperSequential.faults = []))
  expectTrue "legacy contract footprint is not empty"
    (decide (contractBodySequential.footprint = Sealean.Contracts.Footprint.empty))
  expectTrue "registry-aware contract footprint is not empty"
    (decide (contractHelperSequential.footprint =
      Sealean.Contracts.Footprint.empty))
  expectTrue "legacy contract assumption pair differs"
    (decide (contractBodySequential.assumptions =
      [("external_opaque_add", "external.assumption.opaque_add")]))
  expectTrue "registry-aware contract assumption pair differs"
    (decide (contractHelperSequential.assumptions =
      [("external_opaque_add", "external.assumption.opaque_add")]))
  expectTrue "legacy contract assumption list is empty"
    (decide (contractBodySequential.assumptions ≠ []))
  expectTrue "registry-aware contract assumption list is empty"
    (decide (contractHelperSequential.assumptions ≠ []))
  expectTrue "effective trust boundary lacks the assumption pair"
    (decide (("external_opaque_add", "external.assumption.opaque_add") ∈
      (trustBoundary contractOpaqueRegistry).assumptions))
  expectTrue "effective registry assumptions differ"
    (decide (contractOpaqueRegistry.assumptions =
      [("external_opaque_add", "external.assumption.opaque_add")]))
  expectTrue "effective trust boundary assumptions differ from registry"
    (decide ((trustBoundary contractOpaqueRegistry).assumptions =
      contractOpaqueRegistry.assumptions))

private def e6F1LegacyNormalizationRow : Except String Unit := do
  let _ : checkProgramWith contractLayout ContractBody = true :=
    ContractBody_check
  let _ : ProgramTypingWith contractLayout ContractBody :=
    ContractBody_typed
  let _ : Not (ContractBody = ContractBody_mutant) :=
    ContractBody_mutation
  let _ : SingleThreadTheorem ContractBody "entry"
      contractBodySequential.pre := contractBodySingleThread
  let _ : contractBodySequential.Satisfies contractOpaqueRegistry
      ContractBody "entry" := contractBodySatisfies
  let _ : ∀ args m, contractBodySequential.pre args m →
      ∃ r : SourceResult,
        CReturns ContractBody "entry" args m r ∧
        contractBodySequential.post args m r.v r.mem ∧
        r.v = .undef ∧ r.mem = m := ContractBody_returns_undef_heap
  let _ : ∀ args m fl, ¬ CFaults ContractBody "entry" args m fl :=
    ContractBody_no_faults
  let _ : ∀ args m, contractBodySequential.pre args m →
      Sealean.Contracts.agreesOutside m m contractBodySequential.footprint :=
    ContractBody_frame
  let _ : contractBodySequential.faults = [] := contractBodyFaults_empty
  let _ : ∀ pair, pair ∈ contractBodySequential.assumptions →
      pair ∈ (trustBoundary contractOpaqueRegistry).assumptions :=
    contractBodyAssumptions_visible
  let _ : contractBodySequential.pre [] Mem.empty := trivial
  let _ : contractBodySequential.post [] Mem.empty .undef Mem.empty :=
    ⟨rfl, rfl⟩
  expectTrue "legacy body function names differ"
    (ContractBody.funcs.map (·.name) == ["entry"])
  expectTrue "legacy body entry lookup differs"
    (match ContractBody.lookup "entry" with
     | none => false
     | some f => f.name == "entry")
  let _ : ¬ contractBodySequential.post [] Mem.empty (.int 0) Mem.empty := by
    intro h
    cases h.1

private def e6F2RegistryNormalizationRow : Except String Unit := do
  let _ : checkProgramWithExtern contractHelperLayout contractOpaqueRegistry
      ContractOpaqueHelper = .ok () := ContractOpaqueHelper_check
  let _ : ProgramTypingWithExtern contractHelperLayout contractOpaqueRegistry
      ContractOpaqueHelper := ContractOpaqueHelper_typed
  let _ : Not (ContractOpaqueHelper = ContractOpaqueHelper_mutant) :=
    ContractOpaqueHelper_mutation
  let _ : SingleThreadTheoremWith contractOpaqueRegistry ContractOpaqueHelper
      "helper" contractHelperSequential.pre :=
    contractHelperSingleThreadWith
  let _ : contractHelperSequential.SatisfiesWith contractOpaqueRegistry
      ContractOpaqueHelper "helper" := contractHelperSatisfiesWith
  let _ : ∀ args m, contractHelperSequential.pre args m →
      ∃ r : SourceResult,
        AllMaximalSourceRunsReturnWith contractOpaqueRegistry
            ContractOpaqueHelper "helper" args m r ∧
          contractHelperSequential.post args m r.v r.mem ∧
          r.v = .undef ∧ r.mem = m :=
    ContractOpaqueHelper_returns_undef_heap
  let _ : ∀ args m fl, contractHelperSequential.pre args m →
      ¬ CFaultsWith contractOpaqueRegistry ContractOpaqueHelper
          "helper" args m fl := ContractOpaqueHelper_no_faults
  let _ : ∀ args m, contractHelperSequential.pre args m →
      Sealean.Contracts.agreesOutside m m contractHelperSequential.footprint :=
    ContractOpaqueHelper_frame
  let _ : contractHelperSequential.faults = [] := contractHelperFaults_empty
  let _ : ∀ pair, pair ∈ contractHelperSequential.assumptions →
      pair ∈ (trustBoundary contractOpaqueRegistry).assumptions :=
    contractHelperAssumptions_visible
  let _ : contractHelperSequential.pre [.int 5] Mem.empty := ⟨5, rfl⟩
  let _ : ¬ contractHelperSequential.pre [] Mem.empty := by
    intro h
    obtain ⟨k, hk⟩ := h
    cases hk
  let _ : contractHelperSequential.post [] Mem.empty .undef Mem.empty :=
    ⟨rfl, rfl⟩
  expectTrue "registry-aware helper function names differ"
    (ContractOpaqueHelper.funcs.map (·.name) == ["helper"])
  expectTrue "registry-aware helper entry lookup differs"
    (match ContractOpaqueHelper.lookup "helper" with
     | none => false
     | some f => f.name == "helper")
  match contractOpaqueRegistry.lookup "external_opaque_add" with
  | none => throw "external_opaque_add missing from registry"
  | some e =>
      expectTrue "opaque entry assumption id differs"
        (decide (e.assumptionId? = some "external.assumption.opaque_add"))
      expectTrue "opaque entry trust label differs"
        (decide (e.contract.trust = .assumed "external.assumption.opaque_add"))
      expectTrue "opaque entry has a transition" (optIsNone e.exec?)
      expectTrue "opaque entry has a verified kernel" (optIsNone e.toKernel)
  expectTrue "registry-aware contract matches helper assumption pair"
    (decide (("external_opaque_add", "external.assumption.opaque_add") ∈
      contractHelperSequential.assumptions))

/-! ## Entry point -/

private def usage : String := "usage: ContractRun.lean [--help]"

private def runAll : IO UInt32 := do
  let mut t : Tally := {}
  t ← pureRow t "e6-contract-clauses" e6ContractClausesRow
  t ← pureRow t "e6-f1-legacy-normalization" e6F1LegacyNormalizationRow
  t ← pureRow t "e6-f2-registry-normalization" e6F2RegistryNormalizationRow
  IO.println s!"{t.passed} passed, {t.failed} failed"
  return if t.failed = 0 then 0 else 1

end ContractRun

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => ContractRun.runAll
  | ["--help"] =>
      IO.println ContractRun.usage
      return 0
  | _ =>
      IO.eprintln ContractRun.usage
      return 2
