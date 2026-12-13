/-
The frozen per-function census of the environment layer's functions.

This driver repeats the structural census of
`tests/newuidmap/refinement/units/TranscriptRun.lean` over the environment
refinement's target list: the `/etc/subuid` parse, the load's NIS test, the
owner resolution and the file backend's lookup and covering loop. It reads the
recorded dumps through the same importer and checker path as
`tests/newuidmap/refinement/admission/TypeRun.lean`, finds each target function in
the typed table, and prints one row per function:

  TABLE <unit>\t<function>\t<expressions>\t<statements>\t<parameters>\t<variadic>\t<calls>\t<globals>\t<indirect>

The expression and statement columns are construct-node counts of the typed
body, walking every child of every admitted node. The last three columns are the
body's behavior-bearing operations: the direct-call designators as a sorted
`<name>:<func|lib>:<count>` multiset, the referenced globals as a sorted
`<name>:<count>` multiset (`none` when empty), and the count of indirect calls.
Together this is a census, not a proof: it freezes which typed body the
transcription was checked against.
`tests/newuidmap/refinement/pilot/run.sh` compares this output with the committed
`transcripts.tsv` and greps the literal anchors in the raw dump.

Exit status: 0 every selected unit checked and every target function was found,
1 a unit failed to import or check, 2 a usage or input error.
-/
import Sealean.C.Source.Admission.Check
import Sealean.C.Frontend.ClangImport

namespace RefinementEnvRun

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
  "usage: TranscriptRunEnv --dumps DIR --source DIR --build DIR --nss DIR --system-layouts FILE"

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

/-- One node of the typed tree, for the census walk. -/
inductive Node where
  | expr (e : TExpr)
  | init (i : TInit)
  | stmt (s : TStmt)

/-- Sum two-component counts. -/
private def sumPairs (l : List (Nat × Nat)) : Nat × Nat :=
  l.foldl (fun acc p => (acc.1 + p.1, acc.2 + p.2)) (0, 0)

/-- Expression and statement nodes reachable from one typed node. The walk is a
test-time census, not a proof device, so it is a `partial` function. -/
partial def nodeCounts : Node → Nat × Nat
  | .expr (.ident _ _ _) => (1, 0)
  | .expr (.intConst _ _) => (1, 0)
  | .expr (.strLit _ _) => (1, 0)
  | .expr (.generic e _) =>
      let p := nodeCounts (.expr e); (1 + p.1, p.2)
  | .expr (.subscript b i _) =>
      let p := nodeCounts (.expr b); let q := nodeCounts (.expr i)
      (1 + p.1 + q.1, p.2 + q.2)
  | .expr (.call c args _ _) =>
      let p := nodeCounts (.expr c)
      let q := sumPairs (args.map (fun a => nodeCounts (.expr a)))
      (1 + p.1 + q.1, p.2 + q.2)
  | .expr (.member b _ _ _ _ _ _) =>
      let p := nodeCounts (.expr b); (1 + p.1, p.2)
  | .expr (.memberPtr b _ _ _ _ _ _) =>
      let p := nodeCounts (.expr b); (1 + p.1, p.2)
  | .expr (.postIncr e _) =>
      let p := nodeCounts (.expr e); (1 + p.1, p.2)
  | .expr (.postDecr e _) =>
      let p := nodeCounts (.expr e); (1 + p.1, p.2)
  | .expr (.compound _ inits) =>
      let p := sumPairs (inits.map (fun i => nodeCounts (.init i)))
      (1 + p.1, p.2)
  | .expr (.unary _ e _) =>
      let p := nodeCounts (.expr e); (1 + p.1, p.2)
  | .expr (.sizeofType _) => (1, 0)
  | .expr (.sizeofExpr e _) =>
      let p := nodeCounts (.expr e); (1 + p.1, p.2)
  | .expr (.cast _ e) =>
      let p := nodeCounts (.expr e); (1 + p.1, p.2)
  | .expr (.binary _ l r _) =>
      let p := nodeCounts (.expr l); let q := nodeCounts (.expr r)
      (1 + p.1 + q.1, p.2 + q.2)
  | .expr (.cond c a b _) =>
      let p := nodeCounts (.expr c); let q := nodeCounts (.expr a)
      let r := nodeCounts (.expr b)
      (1 + p.1 + q.1 + r.1, p.2 + q.2 + r.2)
  | .expr (.condGNU c b _) =>
      let p := nodeCounts (.expr c); let q := nodeCounts (.expr b)
      (1 + p.1 + q.1, p.2 + q.2)
  | .expr (.assign _ l r _) =>
      let p := nodeCounts (.expr l); let q := nodeCounts (.expr r)
      (1 + p.1 + q.1, p.2 + q.2)
  | .expr (.comma l r _) =>
      let p := nodeCounts (.expr l); let q := nodeCounts (.expr r)
      (1 + p.1 + q.1, p.2 + q.2)
  | .expr (.stmtExpr body value _) =>
      let p := sumPairs (body.map (fun s => nodeCounts (.stmt s)))
      let q := match value with | some e => nodeCounts (.expr e) | none => (0, 0)
      (1 + p.1 + q.1, p.2 + q.2)
  | .init (.expr e) => nodeCounts (.expr e)
  | .init (.list items) => sumPairs (items.map (fun i => nodeCounts (.init i)))
  | .stmt (.block ss) =>
      let p := sumPairs (ss.map (fun s => nodeCounts (.stmt s)))
      (p.1, 1 + p.2)
  | .stmt (.decl ds) =>
      let p := sumPairs (ds.map (fun d =>
        match d.2.2 with | some i => nodeCounts (.init i) | none => (0, 0)))
      (p.1, 1 + p.2)
  | .stmt (.expr e) =>
      let p := nodeCounts (.expr e); (p.1, 1 + p.2)
  | .stmt .null => (0, 1)
  | .stmt (.ifThen c t e) =>
      let p := nodeCounts (.expr c); let q := nodeCounts (.stmt t)
      let r := match e with | some s => nodeCounts (.stmt s) | none => (0, 0)
      (p.1 + q.1 + r.1, 1 + p.2 + q.2 + r.2)
  | .stmt (.switch c b) =>
      let p := nodeCounts (.expr c); let q := nodeCounts (.stmt b)
      (p.1 + q.1, 1 + p.2 + q.2)
  | .stmt (.while c b) =>
      let p := nodeCounts (.expr c); let q := nodeCounts (.stmt b)
      (p.1 + q.1, 1 + p.2 + q.2)
  | .stmt (.doWhile b c) =>
      let p := nodeCounts (.stmt b); let q := nodeCounts (.expr c)
      (p.1 + q.1, 1 + p.2 + q.2)
  | .stmt (.forLoop i c p b) =>
      let pi := match i with | some s => nodeCounts (.stmt s) | none => (0, 0)
      let pc := match c with | some e => nodeCounts (.expr e) | none => (0, 0)
      let pp := match p with | some e => nodeCounts (.expr e) | none => (0, 0)
      let pb := nodeCounts (.stmt b)
      (pi.1 + pc.1 + pp.1 + pb.1, 1 + pi.2 + pc.2 + pp.2 + pb.2)
  | .stmt (.label _ b) =>
      let p := nodeCounts (.stmt b); (p.1, 1 + p.2)
  | .stmt (.case _ b) =>
      let p := nodeCounts (.stmt b); (p.1, 1 + p.2)
  | .stmt (.default b) =>
      let p := nodeCounts (.stmt b); (p.1, 1 + p.2)
  | .stmt (.goto _) => (0, 1)
  | .stmt .continue => (0, 1)
  | .stmt .break => (0, 1)
  | .stmt (.return e) =>
      let p := match e with | some e => nodeCounts (.expr e) | none => (0, 0)
      (p.1, 1 + p.2)

/-- Expression nodes in a typed expression. -/
def exprNodes (e : TExpr) : Nat := (nodeCounts (.expr e)).1

/-- Expression nodes in a typed statement's body. -/
def bodyExprCount (s : TStmt) : Nat := (nodeCounts (.stmt s)).1

/-- Statement nodes in a typed statement's body. -/
def bodyStmtCount (s : TStmt) : Nat := (nodeCounts (.stmt s)).2

/-! ## The behavior-bearing call signature -/

/-- A body's direct-call designators, referenced globals and indirect-call
count. The lists are association lists, one entry per distinct name. -/
structure CallSig where
  calls : List (String × Nat) := []
  globals : List (String × Nat) := []
  indirect : Nat := 0

/-- Add one occurrence of `name` to an association list. -/
private def bump (name : String) (acc : List (String × Nat)) : List (String × Nat) :=
  match acc.find? (fun p => p.1 = name) with
  | some _ => acc.map (fun p => if p.1 = name then (p.1, p.2 + 1) else p)
  | none => (name, 1) :: acc

/-- Accumulate the behavior-bearing operations reachable from one typed node:
a direct call is a `.call` node whose callee is a `.ident` function or library
designator, a global is any `.ident _ .global _` reference, and an indirect call
is a `.call` node of `CallKind.indirect`. -/
partial def sigWalk : Node → CallSig → CallSig
  | .expr (.ident n k _), acc =>
      match k with
      | .global => { acc with globals := bump n acc.globals }
      | _ => acc
  | .expr (.call callee args kind _), acc =>
      let acc :=
        match kind, callee with
        | .direct, .ident n .func _ => { acc with calls := bump s!"{n}:func" acc.calls }
        | .direct, .ident n .libFunc _ => { acc with calls := bump s!"{n}:lib" acc.calls }
        | .indirect, _ => { acc with indirect := acc.indirect + 1 }
        | _, _ => acc
      let acc := sigWalk (.expr callee) acc
      args.foldl (fun a e => sigWalk (.expr e) a) acc
  | .expr (.intConst _ _), acc => acc
  | .expr (.strLit _ _), acc => acc
  | .expr (.generic e _), acc => sigWalk (.expr e) acc
  | .expr (.subscript b i _), acc => sigWalk (.expr i) (sigWalk (.expr b) acc)
  | .expr (.member b _ _ _ _ _ _), acc => sigWalk (.expr b) acc
  | .expr (.memberPtr b _ _ _ _ _ _), acc => sigWalk (.expr b) acc
  | .expr (.postIncr e _), acc => sigWalk (.expr e) acc
  | .expr (.postDecr e _), acc => sigWalk (.expr e) acc
  | .expr (.compound _ inits), acc => inits.foldl (fun a i => sigWalk (.init i) a) acc
  | .expr (.unary _ e _), acc => sigWalk (.expr e) acc
  | .expr (.sizeofType _), acc => acc
  | .expr (.sizeofExpr e _), acc => sigWalk (.expr e) acc
  | .expr (.cast _ e), acc => sigWalk (.expr e) acc
  | .expr (.binary _ l r _), acc => sigWalk (.expr r) (sigWalk (.expr l) acc)
  | .expr (.cond c a b _), acc =>
      sigWalk (.expr b) (sigWalk (.expr a) (sigWalk (.expr c) acc))
  | .expr (.condGNU c b _), acc => sigWalk (.expr b) (sigWalk (.expr c) acc)
  | .expr (.assign _ l r _), acc => sigWalk (.expr r) (sigWalk (.expr l) acc)
  | .expr (.comma l r _), acc => sigWalk (.expr r) (sigWalk (.expr l) acc)
  | .expr (.stmtExpr body value _), acc =>
      let acc := body.foldl (fun a s => sigWalk (.stmt s) a) acc
      match value with | some e => sigWalk (.expr e) acc | none => acc
  | .init (.expr e), acc => sigWalk (.expr e) acc
  | .init (.list items), acc => items.foldl (fun a i => sigWalk (.init i) a) acc
  | .stmt (.block ss), acc => ss.foldl (fun a s => sigWalk (.stmt s) a) acc
  | .stmt (.decl ds), acc =>
      ds.foldl (fun a d =>
        match d.2.2 with | some i => sigWalk (.init i) a | none => a) acc
  | .stmt (.expr e), acc => sigWalk (.expr e) acc
  | .stmt .null, acc => acc
  | .stmt (.ifThen c t e), acc =>
      let acc := sigWalk (.stmt t) (sigWalk (.expr c) acc)
      match e with | some s => sigWalk (.stmt s) acc | none => acc
  | .stmt (.switch c b), acc => sigWalk (.stmt b) (sigWalk (.expr c) acc)
  | .stmt (.while c b), acc => sigWalk (.stmt b) (sigWalk (.expr c) acc)
  | .stmt (.doWhile b c), acc => sigWalk (.expr c) (sigWalk (.stmt b) acc)
  | .stmt (.forLoop i c p b), acc =>
      let acc := match i with | some s => sigWalk (.stmt s) acc | none => acc
      let acc := match c with | some e => sigWalk (.expr e) acc | none => acc
      let acc := match p with | some e => sigWalk (.expr e) acc | none => acc
      sigWalk (.stmt b) acc
  | .stmt (.label _ b), acc => sigWalk (.stmt b) acc
  | .stmt (.case _ b), acc => sigWalk (.stmt b) acc
  | .stmt (.default b), acc => sigWalk (.stmt b) acc
  | .stmt (.goto _), acc => acc
  | .stmt .continue, acc => acc
  | .stmt .break, acc => acc
  | .stmt (.return e), acc =>
      match e with | some e => sigWalk (.expr e) acc | none => acc

/-- The accumulated signature of a typed statement tree. -/
def bodySig (s : TStmt) : CallSig := sigWalk (.stmt s) {}

/-- Sort the entries by name. -/
private def sortedPairs (ps : List (String × Nat)) : List (String × Nat) :=
  ps.mergeSort (fun a b =>
    match compare a.1 b.1 with
    | .gt => false
    | _ => true)

/-- Render a name count multiset as one table cell. -/
private def renderPairs (ps : List (String × Nat)) : String :=
  match ps with
  | [] => "none"
  | _ => String.intercalate " " ((sortedPairs ps).map (fun p => s!"{p.1}:{p.2}"))

/-- The functions the transcription was checked against, in frozen order. -/
def targets : List (String × List String) :=
  [ ("subordinateio", ["subordinate_parse", "find_range", "is_same_user",
      "have_range", "strsep2arr"]),
    ("commonio", ["name_is_nis", "commonio_next"]),
    ("xgetpwnam", ["getpw_uid_or_nam", "get_uid"]),
    ("xgetpwuid", ["getpw_uid_or_nam", "get_uid"]) ]

def boolText (b : Bool) : String := if b then "true" else "false"

/-- The frozen census rows, one per target function present in the typed table. -/
def tableRows (units : List (String × TypedUnit)) : List String :=
  List.flatten (units.map (fun (u, typed) =>
    match targets.find? (fun p => p.1 = u) with
    | none => []
    | some (_, fs) =>
        fs.filterMap (fun f =>
          match typed.funcs.find? (fun g => g.name = f) with
          | none => none
          | some g =>
              let sig := bodySig g.body
              some s!"TABLE {u}\t{g.name}\t{bodyExprCount g.body}\t{bodyStmtCount g.body}\t{g.params.length}\t{boolText g.variadic}\t{renderPairs sig.calls}\t{renderPairs sig.globals}\t{sig.indirect}")))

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

end RefinementEnvRun

def main (args : List String) : IO UInt32 := RefinementEnvRun.main args
