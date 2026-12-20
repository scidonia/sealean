/-
  Driver for the E3 opaque C-text route behavior rows.

  Reads the declarations exported by `OpaqueRouteFixture.lean`, then runs the
  E3 rows. Rows print `PASS <row>` or `FAIL <row>: <detail>`; the run ends with
  `N passed, M failed`. Exit status: 0 every row passed, 1 a row failure, 2 a
  usage or setup error.
-/
import Sealean.External
import OpaqueRouteFixture

open Sealean
open Sealean.External
open Sealean.C.Source

/-! ## Compiled copies of the candidate command-emitted definitions

The `candidateProgramWithExtern` command adds each named `Program` definition
with `addDecl` and no compiler IR, so executable rows cannot call it directly.
This command copies the definition's kernel value verbatim into a compiled
definition that the rows can evaluate. -/

open Lean Elab Command in
elab "compileOpaqueRouteCopy " srcName:ident dstName:ident : command => do
  let env ← getEnv
  match env.find? srcName.getId with
  | some (.defnInfo d) =>
      liftCoreM <| Lean.addAndCompile (.defnDecl
        { name := dstName.getId,
          levelParams := [],
          type := mkConst ``Sealean.C.Source.Program,
          value := d.value,
          hints := .abbrev,
          safety := .safe })
  | _ => throwError "compileOpaqueRouteCopy: missing definition {srcName.getId}"

compileOpaqueRouteCopy RouteCandidateHelper RouteCandidateHelperValue
compileOpaqueRouteCopy RouteCandidateBound RouteCandidateBoundValue

namespace OpaqueRouteRun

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

private def checkAll (checks : List (String × Bool)) : Except String Unit :=
  match checks.find? (fun c => !c.2) with
  | none => .ok ()
  | some (what, _) => .error what

private def expectTrue (what : String) (cond : Bool) : Except String Unit :=
  if cond then .ok () else .error what

private def optIsNone {α : Type} : Option α → Bool
  | none => true
  | some _ => false

/-! ## Statement inspection -/

private def externCallsOfStmt :
    SStmt → List (String × List SExpr × Option (String × STy))
  | .externCall name args dest => [(name, args, dest)]
  | .seq a b => externCallsOfStmt a ++ externCallsOfStmt b
  | .block body => externCallsOfStmt body
  | .ite _ t e => externCallsOfStmt t ++ externCallsOfStmt e
  | .loop _ body => externCallsOfStmt body
  | _ => []

private def destName? : Option (String × STy) → Option String
  | none => none
  | some (x, _) => some x

private def hasExternCall (name : String) (argCount : Nat) (body : SStmt) : Bool :=
  (externCallsOfStmt body).any fun (n, args, _) =>
    n == name && args.length == argCount

private def hasExternCallDest (name dest : String) (body : SStmt) : Bool :=
  (externCallsOfStmt body).any fun (n, _, d) =>
    n == name && destName? d == some dest

private def hasCallTo (name : String) (body : SStmt) : Bool :=
  (body.callSites.map (·.1)).contains name

private def bodyOf? (p : Program) (fn : String) : Option SStmt :=
  (p.lookup fn).map (·.body)

private def externCallIn (p : Program) (fn name : String) (argCount : Nat) : Bool :=
  match bodyOf? p fn with
  | none => false
  | some body => hasExternCall name argCount body

private def externCallDestIn (p : Program) (fn name dest : String) : Bool :=
  match bodyOf? p fn with
  | none => false
  | some body => hasExternCallDest name dest body

private def noSourceCallIn (p : Program) (fn name : String) : Bool :=
  match bodyOf? p fn with
  | none => false
  | some body => !hasCallTo name body

/-! ## E3 rows -/

private def e3PinnedRouteRow : Except String Unit := do
  let _ : Not (RoutePinnedHelper = RoutePinnedHelper_mutant) :=
    RoutePinnedHelper_mutation
  expectTrue "pinned function names differ"
    (RoutePinnedHelper.funcs.map (·.name) == ["helper"])
  expectTrue "pinned body lacks external_opaque_add extern call with two args"
    (externCallIn RoutePinnedHelper "helper" "external_opaque_add" 2)
  expectTrue "pinned body contains a source call to external_opaque_add"
    (noSourceCallIn RoutePinnedHelper "helper" "external_opaque_add")
  expectTrue "pinned mutant function names differ"
    (RoutePinnedHelper_mutant.funcs.map (·.name) == ["helper"])
  expectTrue "pinned mutant body lacks external_opaque_add extern call with two args"
    (externCallIn RoutePinnedHelper_mutant "helper" "external_opaque_add" 2)
  expectTrue "pinned mutant body contains a source call to external_opaque_add"
    (noSourceCallIn RoutePinnedHelper_mutant "helper" "external_opaque_add")
  expectTrue "pinned mutant equals program"
    (decide (RoutePinnedHelper ≠ RoutePinnedHelper_mutant))

private def candidateHelperNamesOk : Bool :=
  RouteCandidateHelperValue.funcs.map (·.name) == ["helper", "bound"]

private def candidateHelperExternOk : Bool :=
  externCallIn RouteCandidateHelperValue "helper" "external_opaque_add" 2

private def candidateHelperNoSourceCallOk : Bool :=
  noSourceCallIn RouteCandidateHelperValue "helper" "external_opaque_add"

private def candidateBoundNamesOk : Bool :=
  RouteCandidateBoundValue.funcs.map (·.name) == ["helper", "bound"]

private def candidateBoundExternOk : Bool :=
  externCallIn RouteCandidateBoundValue "bound" "external_opaque_add" 2

private def candidateBoundExternDestOk : Bool :=
  externCallDestIn RouteCandidateBoundValue "bound" "external_opaque_add" "y"

private def candidateBoundNoSourceCallOk : Bool :=
  noSourceCallIn RouteCandidateBoundValue "bound" "external_opaque_add"

private def e3CandidateRouteRow : Except String Unit :=
  checkAll
    [("candidate helper function names differ", candidateHelperNamesOk),
     ("candidate helper body lacks external_opaque_add extern call with two args",
      candidateHelperExternOk),
     ("candidate helper body contains a source call to external_opaque_add",
      candidateHelperNoSourceCallOk),
     ("candidate bound function names differ", candidateBoundNamesOk),
     ("candidate bound body lacks external_opaque_add extern call with two args",
      candidateBoundExternOk),
     ("candidate bound extern call lacks destination y", candidateBoundExternDestOk),
     ("candidate bound body contains a source call to external_opaque_add",
      candidateBoundNoSourceCallOk)]

private def pinnedReadProgramOk : Bool :=
  match routePinnedRead with
  | .error _ => false
  | .ok r => decide (r.program = RoutePinnedHelper)

private def pinnedReadMutantOk : Bool :=
  match routePinnedRead with
  | .error _ => false
  | .ok r => decide (r.mutant = RoutePinnedHelper_mutant)

private def candidateImportEqualOk (imp : Except CandidateError Program)
    (expected : Program) : Bool :=
  match imp with
  | .error _ => false
  | .ok p => decide (p = expected)

private def candidateImportCallOk (imp : Except CandidateError Program)
    (fn : String) : Bool :=
  match imp with
  | .error _ => false
  | .ok p => externCallIn p fn "external_opaque_add" 2

private def opaqueEntryLookup : Option ExternEntry :=
  routeRegistry.lookup "external_opaque_add"

private def opaqueEntryAssumptionOk : Bool :=
  match opaqueEntryLookup with
  | none => false
  | some e => decide (e.assumptionId? = some "external.assumption.opaque_add")

private def opaqueEntryNoExecOk : Bool :=
  match opaqueEntryLookup with
  | none => false
  | some e => optIsNone e.exec?

private def opaqueEntryNoKernelOk : Bool :=
  match opaqueEntryLookup with
  | none => false
  | some e => optIsNone e.toKernel

private def candidateHelperImportEqualOk : Bool :=
  candidateImportEqualOk routeCandidateImport RouteCandidateHelperValue

private def candidateHelperImportCallOk : Bool :=
  candidateImportCallOk routeCandidateImport "helper"

private def candidateBoundImportEqualOk : Bool :=
  candidateImportEqualOk routeCandidateBoundImport RouteCandidateBoundValue

private def candidateBoundImportCallOk : Bool :=
  candidateImportCallOk routeCandidateBoundImport "bound"

private def e3ApiWrappersRow : Except String Unit :=
  checkAll
    [("opaque entry assumption id differs", opaqueEntryAssumptionOk),
     ("opaque entry has an executable transition", opaqueEntryNoExecOk),
     ("opaque entry has a verified kernel", opaqueEntryNoKernelOk),
     ("readExternalPinnedSlice program differs from RoutePinnedHelper",
      pinnedReadProgramOk),
     ("readExternalPinnedSlice mutant differs from RoutePinnedHelper_mutant",
      pinnedReadMutantOk),
     ("importExternalCandidate helper program differs from RouteCandidateHelper",
      candidateHelperImportEqualOk),
     ("imported candidate helper body lacks external_opaque_add extern call",
      candidateHelperImportCallOk),
     ("importExternalCandidate bound program differs from RouteCandidateBound",
      candidateBoundImportEqualOk),
     ("imported candidate bound body lacks external_opaque_add extern call",
      candidateBoundImportCallOk)]

/-! ## Entry point -/

private def usage : String := "usage: OpaqueRouteRun.lean [--help]"

private def runAll : IO UInt32 := do
  let mut t : Tally := {}
  t ← pureRow t "e3-pinned-route" e3PinnedRouteRow
  t ← pureRow t "e3-candidate-route" e3CandidateRouteRow
  t ← pureRow t "e3-api-wrappers" e3ApiWrappersRow
  IO.println s!"{t.passed} passed, {t.failed} failed"
  return if t.failed = 0 then 0 else 1

end OpaqueRouteRun

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => OpaqueRouteRun.runAll
  | ["--help"] =>
      IO.println OpaqueRouteRun.usage
      return 0
  | _ =>
      IO.eprintln OpaqueRouteRun.usage
      return 2
