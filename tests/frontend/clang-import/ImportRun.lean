/-
  Driver for the Clang printed-text-AST importer harness.

  usage: ImportRun.lean [--read | --help]

  `--read` reads the committed excerpt `fixtures/open-decls.ast.txt` and the
  crafted `fixtures/nested-project.ast.txt` and checks four rows:

  - `read-census`     the project-node kind histogram of the excerpt;
  - `read-location`   the `samedev_openat` declaration's span begin, own
                      position, and each parameter's own position and
                      inherited file;
  - `read-boundary`   no dropped non-project subtree contains a project node;
  - `read-invariant`  the crafted excerpt's one project node under a system
                      node is reported, with the dropped kind and the
                      survivor's location.

  With no argument `--read` runs. Rows are `PASS <row>` or `FAIL <row>:
  <detail>`; the run ends with `N passed, M failed`. Exit status: 0 when every
  row passed, 1 on a row failure, 2 on a usage or setup error.
-/
import Sealean.C.Frontend.ClangAst

open Sealean.C.Frontend.ClangAst

namespace ImportRun

private def openDeclsPath : String :=
  "tests/frontend/clang-import/fixtures/open-decls.ast.txt"

private def nestedProjectPath : String :=
  "tests/frontend/clang-import/fixtures/nested-project.ast.txt"

private def sourceRoot : String := "/src"

private def buildRoot : String := "/build"

private def openHeader : String := "/src/lib/fs/open/open.h"

private def nestedFile : String := "/src/lib/nested/nested.c"

/-! ## Command line -/

private inductive Mode where
  | read

private inductive Request where
  | help
  | run (modes : List Mode)

private def usage : String :=
  "usage: ImportRun.lean [--read | --help]"

private def parseArgs : List String → Except String Request
  | [] => .ok (.run [.read])
  | ["--read"] => .ok (.run [.read])
  | ["--help"] => .ok .help
  | _ => .error usage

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

private def readFileOr (path : String) : IO (Except String String) := do
  try
    pure (.ok (← IO.FS.readFile path))
  catch e =>
    pure (.error s!"cannot read {path}: {e}")

/-! ## Small helpers -/

private partial def collect (p : Node → Bool) : List Node → List Node
  | [] => []
  | n :: rest =>
    (if p n then [n] else []) ++ collect p n.children ++ collect p rest

private def joinWith (sep : String) : List String → String
  | [] => ""
  | [s] => s
  | s :: rest => s ++ sep ++ joinWith sep rest

private def showPos (p : Pos) : String :=
  s!"{p.file}:{p.line}:{p.col}"

private def expectPos (step : String) (actual : Option Pos) (expected : Pos) :
    Except String Unit :=
  match actual with
  | none => throw s!"{step}: expected {showPos expected}, no location printed"
  | some p =>
    if p == expected then pure ()
    else throw s!"{step}: expected {showPos expected}, got {showPos p}"

private def onlyFunction (path : String) (proj : Projection) : Except String Node := do
  let fns := collect (fun n => n.kind = "FunctionDecl") proj.nodes
  match fns with
  | [fn] => pure fn
  | [] => throw s!"{path}: no project FunctionDecl"
  | _ => throw s!"{path}: expected one project FunctionDecl, found {fns.length}"

/-! ## read-census -/

private def expectedCensus : List (String × Nat) :=
  [("FunctionDecl", 1), ("ParmVarDecl", 3)]

private def readCensusRow (d : Dump) : Except String Unit := do
  let proj := projectNodes sourceRoot buildRoot d
  let got := census proj.nodes
  if got != expectedCensus then
    throw s!"census differs: expected {repr expectedCensus}, got {repr got}"

/-! ## read-location -/

private def checkPos (step : String) (actual expected : Pos) : Except String Unit :=
  if actual == expected then pure ()
  else throw s!"{step}: expected {showPos expected}, got {showPos actual}"

private def checkPositions (step : String) (actuals : List (Option Pos))
    (expected : List Pos) : Except String Unit :=
  match actuals, expected with
  | [], [] => pure ()
  | a :: as, e :: es => do
    expectPos s!"{step} {showPos e}" a e
    checkPositions step as es
  | _ :: _, [] => throw s!"{step}: more positions than expected"
  | [], _ :: _ => throw s!"{step}: fewer positions than expected"

private def readLocationRow (d : Dump) : Except String Unit := do
  let proj := projectNodes sourceRoot buildRoot d
  let fn ← onlyFunction openDeclsPath proj
  match fn.span with
  | none => throw "samedev_openat: no location span printed"
  | some (beginPos, endPos) => do
    let beginExpected : Pos := { file := openHeader, line := 13, col := 1 }
    let endExpected : Pos := { file := openHeader, line := 13, col := 65 }
    checkPos "samedev_openat span begin" beginPos beginExpected
    checkPos "samedev_openat span end" endPos endExpected
  let ownExpected : Pos := { file := openHeader, line := 13, col := 12 }
  expectPos "samedev_openat own position" fn.loc ownExpected
  let params := fn.children.filter (fun n => n.kind = "ParmVarDecl")
  let expectedParams : List Pos :=
    [{ file := openHeader, line := 13, col := 31 },
     { file := openHeader, line := 13, col := 50 },
     { file := openHeader, line := 13, col := 60 }]
  if params.length != expectedParams.length then
    throw s!"samedev_openat: expected {expectedParams.length} parameters, found {params.length}"
  checkPositions "samedev_openat parameter" (params.map (fun n => n.loc)) expectedParams

/-! ## read-boundary -/

private def violationText (v : DropViolation) : String :=
  match v.projectDescendants with
  | [] => v.droppedKind
  | d :: _ =>
    let locText := match d.loc with
      | some p => showPos p
      | none => "<no location>"
    s!"{v.droppedKind} drops {d.kind} at {locText}"

private def readBoundaryRow (d : Dump) : Except String Unit := do
  let proj := projectNodes sourceRoot buildRoot d
  if proj.droppedSubtrees = 0 then
    throw "no non-project subtree in the excerpt: the filter was not exercised"
  if !proj.violations.isEmpty then
    throw s!"{proj.violations.length} dropped subtree(s) contain project nodes: {joinWith "; " (proj.violations.map violationText)}"

/-! ## read-invariant -/

private def readInvariantRow (d : Dump) : Except String Unit := do
  let proj := projectNodes sourceRoot buildRoot d
  match proj.violations with
  | [v] =>
    if v.droppedKind != "TypedefDecl" then
      throw s!"expected the dropped node to be a TypedefDecl, got {v.droppedKind}"
    let expected : Pos := { file := nestedFile, line := 5, col := 5 }
    match v.projectDescendants with
    | [survivor] =>
      if survivor.kind != "FunctionDecl" then
        throw s!"expected the survivor to be a FunctionDecl, got {survivor.kind}"
      expectPos "nested-project survivor" survivor.loc expected
    | ds =>
      throw s!"expected one project descendant under the dropped node, got {ds.length}"
  | vs =>
    throw s!"expected one dropped subtree with a project descendant, got {vs.length}"

/-! ## Rows -/

private def runRead (t0 : Tally) : IO (Except UInt32 Tally) := do
  match (← readFileOr openDeclsPath) with
  | .error e =>
    IO.eprintln s!"setup: {e}"
    pure (.error 2)
  | .ok openText =>
    match (← readFileOr nestedProjectPath) with
    | .error e =>
      IO.eprintln s!"setup: {e}"
      pure (.error 2)
    | .ok nestedText =>
      match parseDump openText with
      | .error e =>
        IO.eprintln s!"setup: {openDeclsPath}:{e.line}: {e.message}"
        pure (.error 2)
      | .ok openDump =>
        match parseDump nestedText with
        | .error e =>
          IO.eprintln s!"setup: {nestedProjectPath}:{e.line}: {e.message}"
          pure (.error 2)
        | .ok nestedDump =>
          let t ← pureRow t0 "read-census" (readCensusRow openDump)
          let t ← pureRow t "read-location" (readLocationRow openDump)
          let t ← pureRow t "read-boundary" (readBoundaryRow openDump)
          let t ← pureRow t "read-invariant" (readInvariantRow nestedDump)
          pure (.ok t)

end ImportRun

def main (args : List String) : IO UInt32 := do
  match ImportRun.parseArgs args with
  | .error msg =>
    IO.eprintln msg
    return 2
  | .ok .help =>
    IO.println ImportRun.usage
    return 0
  | .ok (.run modes) =>
    let mut t : ImportRun.Tally := {}
    for mode in modes do
      match mode with
      | .read =>
        match (← ImportRun.runRead t) with
        | .ok t' => t := t'
        | .error code => return code
    IO.println s!"{t.passed} passed, {t.failed} failed"
    return if t.failed = 0 then 0 else 1
