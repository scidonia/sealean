/-
  Row driver for the external sequential-contract composition metadata.

  Imports `Sealean.External` and the external-only `ContractFixture`, then runs
  the E7 behavior rows. Rows print `PASS <row>` or `FAIL <row>: <detail>`; the
  run ends with `N passed, M failed`. Exit status: 0 every row passed, 1 a row
  failure, 2 a usage or setup error.
-/
import Sealean.External
import ContractFixture

open Sealean
open Sealean.External
open Sealean.C.Source

namespace RetentionRun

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

/-! ## E7 rows -/

private def e7LegacyRetentionRow : Except String Unit := do
  let _ : contractLegacyComposedSupplied.contract = some contractBodySequential ∧
      composed_contract? contractLegacyComposedSupplied =
        some contractBodySequential ∧
      composed_contract_post? contractLegacyComposedSupplied =
        some contractBodySequential.post ∧
      composed_contract_footprint? contractLegacyComposedSupplied =
        some contractBodySequential.footprint :=
    contractLegacySupplied_retention
  expectTrue "legacy composed result lost its contract"
    (composed_contract? contractLegacyComposedSupplied).isSome
  expectTrue "legacy composed result lost its postcondition"
    (composed_contract_post? contractLegacyComposedSupplied).isSome
  expectTrue "legacy composed result lost its footprint"
    (composed_contract_footprint? contractLegacyComposedSupplied).isSome
  match composed_contract? contractLegacyComposedSupplied with
  | none => throw "legacy composed result contract is none"
  | some c =>
      expectTrue "legacy composed contract faults differ"
        (decide (c.faults = contractBodySequential.faults))
      expectTrue "legacy composed contract assumptions differ"
        (decide (c.assumptions = contractBodySequential.assumptions))

private def e7RegistryRetentionRow : Except String Unit := do
  let _ : contractRegistryComposedSupplied.contract = some contractHelperSequential ∧
      composedWith_contract? contractRegistryComposedSupplied =
        some contractHelperSequential ∧
      composedWith_contract_post? contractRegistryComposedSupplied =
        some contractHelperSequential.post ∧
      composedWith_contract_footprint? contractRegistryComposedSupplied =
        some contractHelperSequential.footprint :=
    contractRegistrySupplied_retention
  expectTrue "registry composed result lost its contract"
    (composedWith_contract? contractRegistryComposedSupplied).isSome
  expectTrue "registry composed result lost its postcondition"
    (composedWith_contract_post? contractRegistryComposedSupplied).isSome
  expectTrue "registry composed result lost its footprint"
    (composedWith_contract_footprint? contractRegistryComposedSupplied).isSome
  match composedWith_contract? contractRegistryComposedSupplied with
  | none => throw "registry composed result contract is none"
  | some c =>
      expectTrue "registry composed contract faults differ"
        (decide (c.faults = contractHelperSequential.faults))
      expectTrue "registry composed contract assumptions differ"
        (decide (c.assumptions = contractHelperSequential.assumptions))

private def e7DefaultCompatibilityRow : Except String Unit := do
  let _ : contractLegacyComposedDefault.contract = none ∧
      composed_contract? contractLegacyComposedDefault = none ∧
      composed_contract_post? contractLegacyComposedDefault = none ∧
      composed_contract_footprint? contractLegacyComposedDefault = none ∧
      composed_single_thread contractLegacyComposedDefault =
        contractBodySingleThread ∧
      contractLegacyComposedDefault.inputs = contractBodyInputs ∧
      contractLegacyComposedDefault.registry = contractOpaqueRegistry ∧
      contractLegacyComposedDefault.boundary =
        trustBoundary contractOpaqueRegistry ∧
      contractLegacyComposedDefault.assumptions =
        [contractNamedAssumption] ∧
      (contractNamedAssumption.name, contractNamedAssumption.id) ∈
        contractLegacyComposedDefault.boundary.assumptions :=
    contractLegacyDefault_compatibility
  let _ : contractRegistryComposedDefault.contract = none ∧
      composedWith_contract? contractRegistryComposedDefault = none ∧
      composedWith_contract_post? contractRegistryComposedDefault = none ∧
      composedWith_contract_footprint? contractRegistryComposedDefault = none ∧
      composedWith_single_thread contractRegistryComposedDefault =
        contractHelperSingleThreadWith ∧
      contractRegistryComposedDefault.inputs = contractHelperInputs ∧
      contractRegistryComposedDefault.registry = contractOpaqueRegistry ∧
      contractRegistryComposedDefault.boundary =
        trustBoundary contractOpaqueRegistry ∧
      contractRegistryComposedDefault.assumptions =
        [contractNamedAssumption] ∧
      (contractNamedAssumption.name, contractNamedAssumption.id) ∈
        contractRegistryComposedDefault.boundary.assumptions :=
    contractRegistryDefault_compatibility
  expectTrue "legacy default contract is not none"
    (optIsNone contractLegacyComposedDefault.contract)
  expectTrue "legacy default contract accessor is not none"
    (optIsNone (composed_contract? contractLegacyComposedDefault))
  expectTrue "legacy default post accessor is not none"
    (optIsNone (composed_contract_post? contractLegacyComposedDefault))
  expectTrue "legacy default footprint accessor is not none"
    (optIsNone (composed_contract_footprint? contractLegacyComposedDefault))
  expectTrue "registry default contract is not none"
    (optIsNone contractRegistryComposedDefault.contract)
  expectTrue "registry default contract accessor is not none"
    (optIsNone (composedWith_contract? contractRegistryComposedDefault))
  expectTrue "registry default post accessor is not none"
    (optIsNone (composedWith_contract_post? contractRegistryComposedDefault))
  expectTrue "registry default footprint accessor is not none"
    (optIsNone (composedWith_contract_footprint? contractRegistryComposedDefault))
  expectTrue "legacy default inputs prelude changed"
    (decide (contractLegacyComposedDefault.inputs.prelude =
      contractBodyInputs.prelude))
  expectTrue "registry default inputs prelude changed"
    (decide (contractRegistryComposedDefault.inputs.prelude =
      contractHelperInputs.prelude))
  expectTrue "legacy default registry changed"
    (decide (contractLegacyComposedDefault.registry.assumptions =
      contractOpaqueRegistry.assumptions))
  expectTrue "registry default registry changed"
    (decide (contractRegistryComposedDefault.registry.assumptions =
      contractOpaqueRegistry.assumptions))

/-! ## Entry point -/

private def usage : String := "usage: RetentionRun.lean [--help]"

private def runAll : IO UInt32 := do
  let mut t : Tally := {}
  t ← pureRow t "e7-legacy-retention" e7LegacyRetentionRow
  t ← pureRow t "e7-registry-retention" e7RegistryRetentionRow
  t ← pureRow t "e7-default-compatibility" e7DefaultCompatibilityRow
  IO.println s!"{t.passed} passed, {t.failed} failed"
  return if t.failed = 0 then 0 else 1

end RetentionRun

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => RetentionRun.runAll
  | ["--help"] =>
      IO.println RetentionRun.usage
      return 0
  | _ =>
      IO.eprintln RetentionRun.usage
      return 2
