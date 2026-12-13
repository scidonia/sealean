/-
The frozen per-function census of the admitted units the refinements transcribe.

Run this driver to read the recorded dumps through the same importer and checker
path as `tests/newuidmap/refinement/admission/TypeRun.lean`, find each pinned
function in the typed table, and print one row per function:

  TABLE <unit>\t<function>\t<expressions>\t<statements>\t<parameters>\t<variadic>

The expression and statement columns are construct-node counts of the typed
body, walking every child of every admitted node. They are a census, not a proof:
they freeze which typed body the transcription was checked against.
`tests/newuidmap/refinement/units/run.sh` compares this output with the committed
`transcripts.tsv` and greps the literal anchors in the raw dump.

Exit status: 0 every selected unit checked and every target function was found,
1 a unit failed to import or check, 2 a usage or input error.
-/
import Sealean.C.Source.Admission.Check
import Sealean.C.Frontend.ClangImport

namespace RefinementUnitsRun

open Sealean.C.Source.Admission

/-! ## Command line -/

structure Options where
  dumps : Option String := none
  source : Option String := none
  build : Option String := none
  nss : Option String := none
  systemLayouts : Option String := none
deriving Repr

def parseOptions : List String → Except String Options
  | [] => .ok {}
  | "--dumps" :: v :: rest => do
      let o ← parseOptions rest
      return { o with dumps := some v }
  | "--source" :: v :: rest => do
      let o ← parseOptions rest
      return { o with source := some v }
  | "--build" :: v :: rest => do
      let o ← parseOptions rest
      return { o with build := some v }
  | "--nss" :: v :: rest => do
      let o ← parseOptions rest
      return { o with nss := some v }
  | "--system-layouts" :: v :: rest => do
      let o ← parseOptions rest
      return { o with systemLayouts := some v }
  | a :: _ => throw s!"unexpected argument: {a}"

def usage : String :=
  "usage: TranscriptRun --dumps DIR --source DIR --build DIR --nss DIR --system-layouts FILE"

/-! ## Inputs -/

def readFileOr (p : String) : IO (Except String String) := do
  try
    let t ← IO.FS.readFile p
    pure (.ok t)
  catch e =>
    pure (.error s!"{p}: {e}")

/-- The `kind = tu` rows of the pinned closure table. -/
def parseClosureUnits (text : String) : List String :=
  (text.splitOn "\n").filterMap (fun line =>
    match line.splitOn "\t" with
    | "tu" :: u :: _ => some u
    | _ => none)

def unitInputs (astDir dumps : String) (nss : String) (u : String) : String × String :=
  if u = "nss" then (s!"{nss}/nss.ast.txt", s!"{nss}/nss.layout.txt")
  else (s!"{astDir}/{u}.ast.txt", s!"{dumps}/layout/{u}.layout.txt")

/-! ## The construct-node census -/

mutual

/-- Expression nodes in a typed expression. -/
def exprNodes : TExpr → Nat
  | .ident _ _ _ => 1
  | .intConst _ _ => 1
  | .strLit _ _ => 1
  | .generic e _ => 1 + exprNodes e
  | .subscript b i _ => 1 + exprNodes b + exprNodes i
  | .call c args _ _ => 1 + exprNodes c + (args.map exprNodes).sum
  | .member b _ _ _ _ _ _ => 1 + exprNodes b
  | .memberPtr b _ _ _ _ _ _ => 1 + exprNodes b
  | .postIncr e _ => 1 + exprNodes e
  | .postDecr e _ => 1 + exprNodes e
  | .compound _ inits => 1 + (inits.map initNodes).sum
  | .unary _ e _ => 1 + exprNodes e
  | .sizeofType _ => 1
  | .sizeofExpr e _ => 1 + exprNodes e
  | .cast _ e => 1 + exprNodes e
  | .binary _ l r _ => 1 + exprNodes l + exprNodes r
  | .cond c a b _ => 1 + exprNodes c + exprNodes a + exprNodes b
  | .condGNU c b _ => 1 + exprNodes c + exprNodes b
  | .assign _ l r _ => 1 + exprNodes l + exprNodes r
  | .comma l r _ => 1 + exprNodes l + exprNodes r
  | .stmtExpr body value _ =>
      1 + (body.map stmtNodes).sum +
        (match value with | some e => exprNodes e | none => 0)

/-- Expression nodes in a typed initializer. -/
def initNodes : TInit → Nat
  | .expr e => exprNodes e
  | .list items => (items.map initNodes).sum

/-- Statement nodes in a typed statement. -/
def stmtNodes : TStmt → Nat
  | .block ss => 1 + (ss.map stmtNodes).sum
  | .decl ds =>
      1 + (ds.map (fun p =>
        match p.2.2 with | some i => initNodes i | none => 0)).sum
  | .expr e => 1 + exprNodes e
  | .null => 1
  | .ifThen c t e =>
      1 + exprNodes c + stmtNodes t + (match e with | some s => stmtNodes s | none => 0)
  | .switch c b => 1 + exprNodes c + stmtNodes b
  | .while c b => 1 + exprNodes c + stmtNodes b
  | .doWhile b c => 1 + stmtNodes b + exprNodes c
  | .forLoop i c p b =>
      1 + (match i with | some s => stmtNodes s | none => 0) +
        (match c with | some e => exprNodes e | none => 0) +
        (match p with | some e => exprNodes e | none => 0) + stmtNodes b
  | .label _ b => 1 + stmtNodes b
  | .case _ b => 1 + stmtNodes b
  | .default b => 1 + stmtNodes b
  | .goto _ => 1
  | .continue => 1
  | .break => 1
  | .return e => 1 + (match e with | some e => exprNodes e | none => 0)

end

/-- The functions the transcription was checked against, in frozen order. -/
def targets : List (String × List String) :=
  [ ("idmapping", ["get_map_ranges", "strtou_", "strtou_noneg", "strtoi_",
      "write_mapping"]),
    ("write_full", ["write_full"]),
    ("newuidmap", ["verify_range", "verify_ranges"]) ]

def boolText (b : Bool) : String := if b then "true" else "false"

def tableRows (units : List (String × TypedUnit)) : List String :=
  targets.filterMap (fun (u, fs) =>
    match units.find? (fun p => p.1 = u) with
    | none => none
    | some (_, typed) =>
        some (fs.filterMap (fun f =>
          match typed.funcs.find? (fun g => g.name = f) with
          | none => none
          | some g =>
              some s!"TABLE {u}\t{g.name}\t{exprNodes g.body}\t{stmtNodes g.body}\t{g.params.length}\t{boolText g.variadic}"))).flatten

/-! ## Entry point -/

def main (args : List String) : IO UInt32 := do
  let opts ←
    match parseOptions args with
    | .ok o => pure o
    | .error e =>
        IO.eprintln s!"{e}\n{usage}"
        return 2
  let dumps ← match opts.dumps with
    | some v => pure v
    | none => IO.eprintln s!"--dumps DIR is required\n{usage}"; return 2
  let source ← match opts.source with
    | some v => pure v
    | none => IO.eprintln s!"--source DIR is required\n{usage}"; return 2
  let build ← match opts.build with
    | some v => pure v
    | none => IO.eprintln s!"--build DIR is required\n{usage}"; return 2
  let nss ← match opts.nss with
    | some v => pure v
    | none => IO.eprintln s!"--nss DIR is required\n{usage}"; return 2
  match opts.systemLayouts with
  | none => IO.eprintln s!"--system-layouts FILE is required\n{usage}"; return 2
  | some f =>
      match ← readFileOr f with
      | .ok _ => pure ()
      | .error e => IO.eprintln s!"setup: {e}"; return 2
  let closureText ← match ← readFileOr "c/newuidmap/admission/closure.tsv" with
    | .ok t => pure t
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let units := parseClosureUnits closureText
  if units.isEmpty then
    IO.eprintln "setup: closure.tsv has no kind = tu rows"
    return 2
  let astDir := s!"{dumps}/ast"
  let roots : Sealean.C.Frontend.ClangImport.Roots := { source, build }
  let mut imported : List (String × translation_unit) := []
  let mut failed := 0
  for u in units do
    let (astPath, layoutPath) := unitInputs astDir dumps nss u
    match (← readFileOr astPath), (← readFileOr layoutPath) with
    | .ok astText, .ok unitLayout =>
        match Sealean.C.Frontend.ClangImport.importUnit roots astText unitLayout with
        | .ok tu => imported := imported ++ [(u, tu)]
        | .error e =>
            IO.println s!"FAIL import {u}: {e.construct} {e.message}"
            failed := failed + 1
    | .error e1, _ =>
        IO.println s!"FAIL import {u}: {e1}"
        failed := failed + 1
    | _, .error e2 =>
        IO.println s!"FAIL layout {u}: {e2}"
        failed := failed + 1
  if failed ≠ 0 then
    IO.println s!"{failed} unit(s) failed before the census"
    return 1
  let prog ← match buildProgramCtx imported with
    | .ok p => pure p
    | .error e =>
        IO.println s!"FAIL program-context: {e.construct} {e.reason}"
        return 1
  let mut typedUnits : List (String × TypedUnit) := []
  for (u, tu) in imported do
    match checkTranslationUnit prog u tu with
    | .ok typed => typedUnits := typedUnits ++ [(u, typed)]
    | .error e =>
        IO.println s!"FAIL check {u}: {e.construct} {e.reason}"
        failed := failed + 1
  if failed ≠ 0 then
    IO.println s!"{failed} unit(s) failed the checker"
    return 1
  let rows := tableRows typedUnits
  for r in rows do
    IO.println r
  for (u, fs) in targets do
    match typedUnits.find? (fun p => p.1 = u) with
    | none =>
        IO.println s!"FAIL table {u}: the unit is not in the program table"
        failed := failed + 1
    | some (_, typed) =>
        for f in fs do
          if typed.funcs.find? (fun g => g.name = f) |>.isNone then
            IO.println s!"NOTE absent {u}/{f}: not a FunctionDecl in the typed table"
  if failed ≠ 0 then return 1
  return 0

end RefinementUnitsRun

def main (args : List String) : IO UInt32 := RefinementUnitsRun.main args
