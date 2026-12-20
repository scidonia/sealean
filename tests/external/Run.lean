/-
  Driver for the external contract interface behavior rows.

  Reads the staged fixture source and the declarations exported by
  `Fixture.lean`, then runs the E1 and E2 rows. Rows print `PASS <row>` or
  `FAIL <row>: <detail>`; the run ends with `N passed, M failed`. Exit status:
  0 every row passed, 1 a row failure, 2 a usage or setup error.
-/
import Sealean.External
import Fixture
import OpaqueFixture

open Sealean
open Sealean.External
open Sealean.C.Source

namespace ExternalRun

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

private def readFileOr (path : String) : IO (Except String String) := do
  try
    pure (.ok (← IO.FS.readFile path))
  catch e =>
    pure (.error s!"cannot read {path}: {e}")

private def optIsNone {α : Type} : Option α → Bool
  | none => true
  | some _ => false

private def optIsSome {α : Type} : Option α → Bool
  | some _ => true
  | none => false

/-! ## Shared fixture values -/

private def fixturePath : String := "tests/external/fixtures/body.c.i"

private def externalBodySig : List STy × STy :=
  ([.ptr (.struct "sync_sem_t" 40 8), .u32, .u64], .void)

private def externalBodyMutation : SliceMutation :=
  SliceMutation.mk "return;" "return; return;"

private def requestOf (entry : String) (sig : List STy × STy)
    (inputs : SliceInputs) (mutation : SliceMutation) (file : String)
    (src : String) : PinnedSliceRequest :=
  { entry := entry, sig := sig, inputs := inputs, mutation := mutation,
    file := file, src := src }

private def modeledNames (r : ExternRegistry) : List String :=
  r.filterMap fun e =>
    match e.contract.trust with
    | .modeled => some e.contract.name
    | .assumed _ => none

private def assumptionPairs (r : ExternRegistry) : List (String × AssumptionId) :=
  r.filterMap fun e =>
    match e.contract.trust with
    | .modeled => none
    | .assumed id => some (e.contract.name, id)

/-! ## E1 rows -/

private def e1ExternalInputsRow (src : String) : Except String Unit := do
  let sliceInputs := externalInputs.toSliceInputs
  expectTrue "supplied prelude is empty" (!externalInputs.prelude.isEmpty)
  expectTrue "supplied types are empty" (!externalInputs.types.isEmpty)
  expectTrue "supplied macros are empty" (!externalInputs.macros.isEmpty)
  expectTrue "toSliceInputs prelude differs"
    (decide (sliceInputs.prelude = externalInputs.prelude))
  expectTrue "toSliceInputs types differ"
    (sliceInputs.types == externalInputs.types)
  expectTrue "toSliceInputs macros differ"
    (sliceInputs.macros == externalInputs.macros)
  expectTrue "toSliceInputs layout differs"
    (decide (sliceInputs.layout "sync_sem_t" = externalInputs.layout "sync_sem_t"))
  expectTrue "supplied sync_sem_t layout differs"
    (decide (externalInputs.layout "sync_sem_t" =
      some (40, 8, externalSyncSemFields)))
  expectTrue "layout does not preserve shipped entries"
    (decide (externalInputs.layout "passwd" = shippedRegistry "passwd"))
  let req := requestOf "entry" externalBodySig sliceInputs
    externalBodyMutation "external/body.c" src
  match readPinnedSlice req with
  | .error e => throw s!"readPinnedSlice refused: {e.detail}"
  | .ok r =>
      expectTrue "api program differs from ExternalBody"
        (r.program == ExternalBody)
      expectTrue "api mutant differs from ExternalBody_mutant"
        (r.mutant == ExternalBody_mutant)
      expectTrue "program equals mutant"
        (decide (r.program ≠ r.mutant))
      expectTrue "program check false"
        (checkProgramWith externalInputs.layout r.program)
      expectTrue "mutant check false"
        (checkProgramWith externalInputs.layout r.mutant)
      expectTrue "function names differ"
        (r.program.funcs.map (fun f => f.name) == ["entry"])
      expectTrue "fixture program check false"
        (checkProgramWith externalInputs.layout ExternalBody)
      expectTrue "fixture mutant check false"
        (checkProgramWith externalInputs.layout ExternalBody_mutant)

private def e1ExplicitInputRequirementsRow (src : String) :
    Except String Unit := do
  let base := externalInputs.toSliceInputs
  let noLayout : SliceInputs := { base with layout := shippedRegistry }
  match readPinnedSlice (requestOf "entry" externalBodySig noLayout
      externalBodyMutation "external/body.c" src) with
  | .ok _ => throw "layout was not required by the body import"
  | .error e =>
      expectTrue "missing layout kind"
        (e.kind == .missingLayout)
      expectTrue "missing layout name"
        (decide (e.name = "sync_sem_t"))
  let noPrelude : SliceInputs := { base with prelude := "" }
  match readPinnedSlice (requestOf "entry" externalBodySig noPrelude
      externalBodyMutation "external/body.c" src) with
  | .ok _ => throw "prelude was not required by the body import"
  | .error _ => pure ()
  let noMacros : SliceInputs := { base with macros := [] }
  match readPinnedSlice (requestOf "entry" externalBodySig noMacros
      externalBodyMutation "external/body.c" src) with
  | .ok _ => throw "macro was not required by the body import"
  | .error _ => pure ()

private def e1OpaqueDeclarationRow : Except String Unit := do
  let e := externalOpaqueAddEntry
  expectTrue "declareOpaque has a transition" (optIsNone e.exec?)
  expectTrue "declareOpaque assumption id"
    (decide (e.assumptionId? = some "external.assumption.opaque_add"))
  expectTrue "declareOpaque has a kernel" (optIsNone e.toKernel)
  expectTrue "declareOpaque contract name"
    (decide (e.contract.name = "external_opaque_add"))
  expectTrue "declareOpaque params"
    (decide (e.contract.params = [.size, .size]))
  expectTrue "declareOpaque result"
    (decide (e.contract.result = .u64))
  expectTrue "declareOpaque trust"
    (decide (e.contract.trust = .assumed "external.assumption.opaque_add"))
  match externalRegistry.lookup "external_opaque_add" with
  | none => throw "external_opaque_add not found in registry"
  | some found =>
      expectTrue "registry entry assumption id"
        (decide (found.assumptionId? = some "external.assumption.opaque_add"))
      expectTrue "registry entry has a transition" (optIsNone found.exec?)
      expectTrue "registry entry has a kernel" (optIsNone found.toKernel)
      expectTrue "registry entry name"
        (decide (found.contract.name = "external_opaque_add"))
  expectTrue "registry assumptions differ"
    (decide (externalRegistry.assumptions =
      [("external_opaque_add", "external.assumption.opaque_add")]))

private def e1ComposeResultRow : Except String Unit := do
  let r := externalComposedResult
  let _ : r.single_thread = ExternalBody_single_thread :=
    externalComposed_single_thread_eq
  let _ : r.inputs = externalInputs := externalComposed_inputs_eq
  let _ : r.registry = externalRegistry := externalComposed_registry_eq
  let _ : r.boundary = trustBoundary externalRegistry :=
    externalComposed_boundary_eq
  let _ : r.assumptions = [externalNamedAssumption] :=
    externalComposed_assumptions_eq
  expectTrue "composed inputs prelude differs"
    (decide (r.inputs.prelude = externalInputs.prelude))
  expectTrue "composed inputs types differ"
    (r.inputs.types == externalInputs.types)
  expectTrue "composed inputs macros differ"
    (r.inputs.macros == externalInputs.macros)
  expectTrue "composed inputs layout differs"
    (decide (r.inputs.layout "sync_sem_t" = some (40, 8, externalSyncSemFields)))
  expectTrue "composed registry assumptions differ"
    (decide (r.registry.assumptions =
      [("external_opaque_add", "external.assumption.opaque_add")]))
  expectTrue "composed boundary modeled differs"
    (decide (r.boundary.modeled =
      ["malloc", "calloc", "free", "realloc", "memcpy"]))
  expectTrue "composed boundary assumptions differ"
    (decide (r.boundary.assumptions =
      [("external_opaque_add", "external.assumption.opaque_add")]))
  expectTrue "composed boundary differs from registry assumptions"
    (decide (r.boundary.assumptions = r.registry.assumptions))
  match r.assumptions with
  | [a] =>
      expectTrue "named assumption name"
        (decide (a.name = "external_opaque_add"))
      expectTrue "named assumption id"
        (decide (a.id = "external.assumption.opaque_add"))
      expectTrue "named assumption contract name"
        (decide (a.contract.name = a.name))
      expectTrue "named assumption trust label"
        (decide (a.contract.trust = .assumed a.id))
      expectTrue "named assumption not visible"
        (decide ((a.name, a.id) ∈ r.boundary.assumptions))
  | _ => throw s!"expected one named assumption, got {r.assumptions.length}"

/-! ## E2 rows -/

private def e2BoundaryRow : Except String Unit := do
  let r := externalComposedResult
  let reg := r.registry
  expectTrue "boundary modeled differs from registry modeled names"
    (decide (r.boundary.modeled = modeledNames reg))
  expectTrue "boundary modeled names differ"
    (decide (r.boundary.modeled =
      ["malloc", "calloc", "free", "realloc", "memcpy"]))
  expectTrue "boundary assumptions differ from registry opaque pairs"
    (decide (r.boundary.assumptions = assumptionPairs reg))
  expectTrue "boundary assumptions differ from registry assumptions"
    (decide (r.boundary.assumptions = reg.assumptions))
  expectTrue "boundary opaque pair differs"
    (decide (r.boundary.assumptions =
      [("external_opaque_add", "external.assumption.opaque_add")]))

private def entryShapeOk (e : ExternEntry) : Bool :=
  match e.contract.trust with
  | .modeled =>
      optIsNone e.assumptionId? && optIsSome e.exec? && optIsSome e.toKernel
  | .assumed id =>
      decide (e.assumptionId? = some id) && optIsNone e.exec? &&
        optIsNone e.toKernel

private def e2EntryDistinctionRow : Except String Unit := do
  let reg := externalComposedResult.registry
  expectTrue "registry contains an entry of the wrong shape"
    (reg.all (fun e => entryShapeOk e))
  expectTrue "default registry contains an entry of the wrong shape"
    (defaultExternRegistry.all (fun e => entryShapeOk e))
  match reg.lookup "external_opaque_add" with
  | none => throw "opaque entry missing from composed registry"
  | some e =>
      expectTrue "opaque entry assumption id"
        (decide (e.assumptionId? = some "external.assumption.opaque_add"))
      expectTrue "opaque entry has a transition" (optIsNone e.exec?)
      expectTrue "opaque entry has a kernel" (optIsNone e.toKernel)
      expectTrue "opaque entry trust"
        (decide (e.contract.trust = .assumed "external.assumption.opaque_add"))
  match reg.lookup "malloc" with
  | none => throw "modeled malloc missing from composed registry"
  | some e =>
      expectTrue "modeled entry assumption id" (optIsNone e.assumptionId?)
      expectTrue "modeled entry has no transition" (optIsSome e.exec?)
      expectTrue "modeled entry has no kernel" (optIsSome e.toKernel)
      expectTrue "modeled entry trust" (decide (e.contract.trust = .modeled))
  let d := declareOpaque externalOpaqueAdd
  expectTrue "declareOpaque entry has a transition" (optIsNone d.exec?)
  expectTrue "declareOpaque entry assumption id"
    (decide (d.assumptionId? = some "external.assumption.opaque_add"))
  expectTrue "declareOpaque entry has a kernel" (optIsNone d.toKernel)

private def e2PrecedenceRow : Except String Unit := do
  expectTrue "two-assumption order differs"
    (decide (externalRegistryTwo.assumptions =
      [("external_opaque_scale", "external.assumption.opaque_scale"),
       ("external_opaque_add", "external.assumption.opaque_add")]))
  expectTrue "single-assumption order differs"
    (decide (externalRegistry.assumptions =
      [("external_opaque_add", "external.assumption.opaque_add")]))
  match externalRegistryTwo.lookup "external_opaque_scale" with
  | none => throw "second opaque entry missing"
  | some e =>
      expectTrue "second opaque entry id"
        (decide (e.assumptionId? = some "external.assumption.opaque_scale"))
  match externalRegistryTwo.lookup "external_opaque_add" with
  | none => throw "first opaque entry lost after extension"
  | some e =>
      expectTrue "first opaque entry id"
        (decide (e.assumptionId? = some "external.assumption.opaque_add"))
  match externalShadowRegistry.lookup "malloc" with
  | none => throw "shadowing opaque entry missing"
  | some e =>
      expectTrue "shadowing entry trust"
        (decide (e.contract.trust = .assumed "external.assumption.malloc_shadow"))
      expectTrue "shadowing entry assumption id"
        (decide (e.assumptionId? = some "external.assumption.malloc_shadow"))
      expectTrue "shadowing entry has a transition" (optIsNone e.exec?)
      expectTrue "shadowing entry has a kernel" (optIsNone e.toKernel)
  expectTrue "shadow registry assumptions differ"
    (decide (externalShadowRegistry.assumptions =
      [("malloc", "external.assumption.malloc_shadow")]))

private def e2NamedAssumptionRow : Except String Unit := do
  let a := externalNamedAssumption
  let _ := externalNamedAssumptionFacts
  let _ := externalNamedAssumptionPost
  let _ := externalComposedPostWitness
  expectTrue "named assumption name"
    (decide (a.name = "external_opaque_add"))
  expectTrue "named assumption id"
    (decide (a.id = "external.assumption.opaque_add"))
  expectTrue "named assumption contract name"
    (decide (a.contract.name = a.name))
  expectTrue "named assumption contract trust"
    (decide (a.contract.trust = .assumed a.id))
  expectTrue "named assumption contract assumption id"
    (decide (a.contract.assumptionId? = some a.id))
  expectTrue "named assumption precondition"
    (a.contract.pre [.int 1, .int 2] Mem.empty)
  expectTrue "named assumption precondition is too wide"
    (!(a.contract.pre [] Mem.empty))
  match externalComposedResult.assumptions with
  | [carried] =>
      expectTrue "carried assumption name"
        (decide (carried.name = a.name))
      expectTrue "carried assumption id"
        (decide (carried.id = a.id))
  | _ => throw "composed result does not carry one named assumption"

private def e2ComposedAccessorsRow : Except String Unit := do
  let r := externalComposedResult
  let a := externalNamedAssumption
  let _ := externalAccessorFacts
  let _ := externalComposedBoundaryAssumptions
  expectTrue "named assumption not visible in boundary"
    (decide ((a.name, a.id) ∈ r.boundary.assumptions))
  expectTrue "named assumption not visible in registry"
    (decide ((a.name, a.id) ∈ r.registry.assumptions))
  expectTrue "boundary differs from trustBoundary modeled"
    (decide (r.boundary.modeled = (trustBoundary r.registry).modeled))
  expectTrue "boundary differs from trustBoundary assumptions"
    (decide (r.boundary.assumptions = (trustBoundary r.registry).assumptions))
  match r.assumptions with
  | [carried] =>
      expectTrue "carried assumption not visible in boundary"
        (decide ((carried.name, carried.id) ∈ r.boundary.assumptions))
  | _ => throw "composed result does not carry one named assumption"
  match r.registry.lookup "external_opaque_add" with
  | none => throw "composed registry lost the opaque entry"
  | some e =>
      expectTrue "composed opaque entry has a transition" (optIsNone e.exec?)
      expectTrue "composed opaque entry has a kernel" (optIsNone e.toKernel)
  match r.registry.lookup "memcpy" with
  | none => throw "composed registry lost the modeled memcpy entry"
  | some e =>
      expectTrue "composed modeled entry assumption id" (optIsNone e.assumptionId?)
      expectTrue "composed modeled entry has no transition" (optIsSome e.exec?)
      expectTrue "composed modeled entry has no kernel" (optIsSome e.toKernel)

/-! ## E4 rows -/

private def externCallsOfStmt :
    SStmt → List (String × List SExpr × Option (String × STy))
  | .externCall name args dest => [(name, args, dest)]
  | .seq a b => externCallsOfStmt a ++ externCallsOfStmt b
  | .block body => externCallsOfStmt body
  | .ite _ t e => externCallsOfStmt t ++ externCallsOfStmt e
  | .loop _ body => externCallsOfStmt body
  | _ => []

private def hasExternCall (name : String) (argCount : Nat) (body : SStmt) : Bool :=
  (externCallsOfStmt body).any fun (n, args, _) =>
    n == name && args.length == argCount

private def hasCallTo (name : String) (body : SStmt) : Bool :=
  (body.callSites.map (·.1)).contains name

private def bodyOf? (p : Program) (fn : String) : Option SStmt :=
  (p.lookup fn).map (·.body)

private def externCallIn (p : Program) (fn name : String) (argCount : Nat) : Bool :=
  match bodyOf? p fn with
  | none => false
  | some body => hasExternCall name argCount body

private def noSourceCallIn (p : Program) (fn name : String) : Bool :=
  match bodyOf? p fn with
  | none => false
  | some body => !hasCallTo name body

private def e4OpaqueBodyRouteRow : Except String Unit := do
  let _ : Not (ExternalOpaqueBody = ExternalOpaqueBody_mutant) :=
    ExternalOpaqueBody_mutation
  let _ : checkProgramWithExtern opaqueLayout opaqueRegistry ExternalOpaqueBody =
      .ok () := ExternalOpaqueBody_check
  let _ : ProgramTypingWithExtern opaqueLayout opaqueRegistry ExternalOpaqueBody :=
    ExternalOpaqueBody_typed
  let _ : checkProgramWithExtern opaqueLayout opaqueRegistry ExternalOpaqueBody_mutant =
      .ok () := ExternalOpaqueBody_mutant_check
  let _ : ProgramTypingWithExtern opaqueLayout opaqueRegistry ExternalOpaqueBody_mutant :=
    ExternalOpaqueBody_mutant_typed
  expectTrue "opaque helper function names differ"
    (ExternalOpaqueBody.funcs.map (·.name) == ["helper"])
  expectTrue "opaque helper body lacks external_opaque_add extern call with two args"
    (externCallIn ExternalOpaqueBody "helper" "external_opaque_add" 2)
  expectTrue "opaque helper body contains a source call to external_opaque_add"
    (noSourceCallIn ExternalOpaqueBody "helper" "external_opaque_add")
  expectTrue "opaque helper mutant function names differ"
    (ExternalOpaqueBody_mutant.funcs.map (·.name) == ["helper"])
  expectTrue "opaque helper mutant body lacks external_opaque_add extern call with two args"
    (externCallIn ExternalOpaqueBody_mutant "helper" "external_opaque_add" 2)
  expectTrue "opaque helper mutant body contains a source call to external_opaque_add"
    (noSourceCallIn ExternalOpaqueBody_mutant "helper" "external_opaque_add")
  expectTrue "opaque helper mutant equals program"
    (decide (ExternalOpaqueBody ≠ ExternalOpaqueBody_mutant))

private def e4SingleThreadRow : Except String Unit := do
  let _ : opaqueAdmits [.int 5] Mem.empty := ⟨5, rfl⟩
  let _ := ExternalOpaqueBody_returns_undef_heap
  let _ := ExternalOpaqueBody_single_thread
  let _ := opaqueComposed_single_thread_claim
  expectTrue "opaque helper lookup differs"
    (match ExternalOpaqueBody.lookup "helper" with
     | none => false
     | some f => f.name == "helper")
  match opaqueRegistry.lookup "external_opaque_add" with
  | none => throw "external_opaque_add missing from opaque registry"
  | some e =>
      expectTrue "opaque entry assumption id differs"
        (decide (e.assumptionId? = some "external.assumption.opaque_add"))
      expectTrue "opaque entry has an executable transition" (optIsNone e.exec?)
      expectTrue "opaque entry has a verified kernel" (optIsNone e.toKernel)

private def e4TrustBoundaryRow : Except String Unit := do
  let r := opaqueComposedResult
  let _ := opaqueComposed_boundary_eq
  let _ := opaqueComposed_assumptions_eq
  let _ := opaqueComposed_assumption_visible
  let _ := opaqueComposed_named_assumption_in_boundary
  let _ := opaqueComposed_boundary_assumptions
  expectTrue "composed boundary assumptions differ from trustBoundary"
    (decide (r.boundary.assumptions = (trustBoundary opaqueRegistry).assumptions))
  expectTrue "composed boundary assumptions differ from registry assumptions"
    (decide (r.boundary.assumptions = opaqueRegistry.assumptions))
  expectTrue "composed boundary assumptions differ from expected pair list"
    (decide (r.boundary.assumptions =
      [("external_opaque_add", "external.assumption.opaque_add")]))
  expectTrue "composed boundary lacks the named opaque pair"
    (decide (("external_opaque_add", "external.assumption.opaque_add") ∈
      r.boundary.assumptions))
  expectTrue "composed boundary modeled differs from trustBoundary"
    (decide (r.boundary.modeled = (trustBoundary opaqueRegistry).modeled))

private def modeledNoAssumptionOk (e : ExternEntry) : Bool :=
  match e.contract.trust with
  | .modeled => optIsNone e.assumptionId?
  | .assumed _ => true

private def e4ComposedAccessorsRow : Except String Unit := do
  let r := opaqueComposedResult
  let _ : SingleThreadTheoremWith opaqueRegistry ExternalOpaqueBody "helper"
      opaqueAdmits := opaqueComposed_single_thread_claim
  let _ : (opaqueNamedAssumption.name, opaqueNamedAssumption.id) ∈
      r.boundary.assumptions := opaqueComposed_assumption_visible
  let _ : ∃ v m',
      opaqueNamedAssumption.contract.post [.int 3, .int 4] Mem.empty v m' ∧
        v = .int 7 ∧ m' = Mem.empty := opaqueComposed_assumption_post
  let _ : ∀ e ∈ opaqueRegistry, e.contract.trust = .modeled →
      e.assumptionId? = none := opaqueComposed_modeled_no_assumption
  let _ : ∀ e ∈ opaqueRegistry, ∀ id, e.contract.trust = .assumed id →
      e.exec? = none ∧ e.toKernel = none := opaqueComposed_opaque_no_transition
  let _ : r.boundary.assumptions = opaqueRegistry.assumptions :=
    opaqueComposed_boundary_assumptions
  expectTrue "modeled entry in composed registry carries an assumption id"
    (r.registry.all modeledNoAssumptionOk)
  match r.assumptions with
  | [a] =>
      expectTrue "carried assumption name differs"
        (decide (a.name = "external_opaque_add"))
      expectTrue "carried assumption id differs"
        (decide (a.id = "external.assumption.opaque_add"))
      expectTrue "carried assumption contract name differs"
        (decide (a.contract.name = a.name))
      expectTrue "carried assumption trust differs"
        (decide (a.contract.trust = .assumed a.id))
  | _ => throw s!"expected one carried named assumption, got {r.assumptions.length}"
  let _ : ∃ v m',
      opaqueNamedAssumption.contract.post [.int 3, .int 4] Mem.empty v m' ∧
        v = .int 7 ∧ m' = Mem.empty := opaqueComposed_assumption_post
  expectTrue "named assumption precondition false"
    (opaqueNamedAssumption.contract.pre [.int 3, .int 4] Mem.empty)
  match r.registry.lookup "external_opaque_add" with
  | none => throw "composed registry lost the opaque entry"
  | some e =>
      expectTrue "composed opaque entry has a transition" (optIsNone e.exec?)
      expectTrue "composed opaque entry has a kernel" (optIsNone e.toKernel)

/-! ## Entry point -/

private def usage : String := "usage: Run.lean [--help]"

private def runAll : IO UInt32 := do
  let src ← match ← readFileOr fixturePath with
    | .ok s => pure s
    | .error e =>
        IO.eprintln s!"setup: {e}"
        return 2
  let mut t : Tally := {}
  t ← pureRow t "e1-external-inputs" (e1ExternalInputsRow src)
  t ← pureRow t "e1-explicit-input-requirements"
    (e1ExplicitInputRequirementsRow src)
  t ← pureRow t "e1-opaque-declaration" e1OpaqueDeclarationRow
  t ← pureRow t "e1-compose-result" e1ComposeResultRow
  t ← pureRow t "e2-boundary-modeled-and-assumptions" e2BoundaryRow
  t ← pureRow t "e2-entry-distinction" e2EntryDistinctionRow
  t ← pureRow t "e2-addOpaque-precedence" e2PrecedenceRow
  t ← pureRow t "e2-named-assumption-and-post" e2NamedAssumptionRow
  t ← pureRow t "e2-composed-accessors" e2ComposedAccessorsRow
  t ← pureRow t "e4-opaque-body-route" e4OpaqueBodyRouteRow
  t ← pureRow t "e4-single-thread-theorem" e4SingleThreadRow
  t ← pureRow t "e4-trust-boundary-visibility" e4TrustBoundaryRow
  t ← pureRow t "e4-composed-accessors" e4ComposedAccessorsRow
  IO.println s!"{t.passed} passed, {t.failed} failed"
  return if t.failed = 0 then 0 else 1

end ExternalRun

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => ExternalRun.runAll
  | ["--help"] =>
      IO.println ExternalRun.usage
      return 0
  | _ =>
      IO.eprintln ExternalRun.usage
      return 2
