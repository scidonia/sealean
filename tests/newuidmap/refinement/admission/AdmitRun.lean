/-
The consolidated admission gate's rows-only driver: the scope tables, the
negative controls, and the admission page's section and tokens.

Rows:

- `PASS scope-units` — the `unit` rows of `scope.tsv` name exactly the
  `kind = tu` subjects of `closure.tsv`, in both directions, each with a
  non-empty detail that names its admission route.
- `PASS scope-off-profile` — the `off-profile` rows of `scope.tsv` name exactly
  the `off-profile` rows of `target.tsv`, in both directions, each with the
  target row's reason as its detail.
- `PASS scope-required` — each required scope name is present exactly once and
  carries a non-empty detail.
- `PASS no-missing` — the Lean constants `closureUnits` and `targetUnits` equal
  the table-derived admitted sets, in both directions; a missing or extra unit
  is named.
- `PASS closure-distinct` — neither table repeats a unit.
- `PASS negative-<control>` — a mutated copy of a committed table's text is
  re-read with the same parser and rejected by the same detector the
  corresponding positive row uses; the rejection prints `REJECT <control>:
  <detail>`. An accepted mutation prints `FAIL negative-<control>: accepted`.
  The five controls mutate the table text, not the derived lists: one `tu` row
  is removed, one synthetic `tu` row is appended, one `tu` row's kind is
  rewritten to `library`, one `tu`/`admit` target row is removed, and the
  `nss-atomics` scope row is removed.
- `PASS docs-page` — the admission page has a `## 14.` section after `## 13.`.
- `PASS docs-tokens` — that section contains every required R4 token; a missing
  token is named in the failure detail.

The three tables are read with a closed vocabulary: the header must be the
expected one, every data row must carry its fields, and an unknown kind or
disposition is an input error. A malformed or missing table is exit 2 before any
row. The run ends with `N passed, M failed`. Exit status: 0 every row passed,
1 a row failed, 2 a usage or input error.

Run from the repository root:

  lake env lean --run tests/newuidmap/refinement/admission/AdmitRun.lean \
    --scope --closure c/newuidmap/admission/closure.tsv \
    --target c/newuidmap/admission/target.tsv \
    --scope-file tests/newuidmap/refinement/admission/scope.tsv

  lake env lean --run tests/newuidmap/refinement/admission/AdmitRun.lean \
    --negative --closure c/newuidmap/admission/closure.tsv \
    --target c/newuidmap/admission/target.tsv

  lake env lean --run tests/newuidmap/refinement/admission/AdmitRun.lean \
    --docs --page docs/planning/newuidmap-refinement-admission.md

The modes combine; repeated flags are one selection.
-/
import Sealean.C.Source.Admission.Link

namespace RefinementAdmitRun

open Sealean.C.Source.Admission

/-! ## Command line -/

structure Options where
  /-- Run the scope rows. -/
  scope : Bool := false
  /-- Run the five negative controls. -/
  negative : Bool := false
  /-- Run the page's section and token rows. -/
  docs : Bool := false
  closure : Option String := none
  target : Option String := none
  scopeFile : Option String := none
  page : Option String := none
deriving Repr

def usage : String :=
  "usage: AdmitRun --scope --closure FILE --target FILE --scope-file FILE\n" ++
  "       AdmitRun --negative --closure FILE --target FILE [--scope-file FILE]\n" ++
  "       AdmitRun --docs --page FILE"

def parseOptions : List String → Except String Options
  | [] => .ok {}
  | "--scope" :: rest => do
      let o ← parseOptions rest
      return { o with scope := true }
  | "--negative" :: rest => do
      let o ← parseOptions rest
      return { o with negative := true }
  | "--docs" :: rest => do
      let o ← parseOptions rest
      return { o with docs := true }
  | "--closure" :: v :: rest => do
      let o ← parseOptions rest
      return { o with closure := some v }
  | "--target" :: v :: rest => do
      let o ← parseOptions rest
      return { o with target := some v }
  | "--scope-file" :: v :: rest => do
      let o ← parseOptions rest
      return { o with scopeFile := some v }
  | "--page" :: v :: rest => do
      let o ← parseOptions rest
      return { o with page := some v }
  | [flag] => throw s!"missing value for {flag}"
  | a :: _ => throw s!"unexpected argument: {a}"

/-! ## Reading the committed tables -/

/-- The data rows of a table: the header is required verbatim, blank lines and
`#` comments are dropped, and a line whose field count is outside `widths` is an
input error naming the file and line. -/
def tableRows (file text header : String)
    (widths : List Nat) : Except String (List (List String)) := do
  let lines := (text.splitOn "\n").map (fun l => l.trimAscii.toString)
  let mut out : List (List String) := []
  let mut headerSeen := false
  let mut index := 0
  for line in lines do
    index := index + 1
    if line.isEmpty || line.startsWith "#" then
      pure ()
    else if !headerSeen then
      if line ≠ header then
        throw s!"{file}:{index}: expected header {header}, got {line}"
      else
        headerSeen := true
    else
      let fields := line.splitOn "\t"
      if widths.contains fields.length then
        out := out ++ [fields]
      else
        throw s!"{file}:{index}: malformed row with {fields.length} fields: {line}"
  if !headerSeen then throw s!"{file}: no header row {header}"
  return out

/-- The `kind = tu` subjects of `closure.tsv`, in row order. A repeated subject
is kept: `closure-distinct` reports it. -/
def closureTable (file text : String) : Except String (List String) := do
  let rows ← tableRows file text "kind\tsubject\tpath\torigin\tnote" [4, 5]
  let mut units : List String := []
  for f in rows do
    match f with
    | kind :: subject :: path :: origin :: _ =>
        if subject.isEmpty || path.isEmpty then
          throw s!"{file}: incomplete row {kind} {subject}"
        else if kind = "tu" then
          if origin.isEmpty then
            throw s!"{file}: tu row for {subject} has no origin"
          else
            units := units ++ [subject]
        else if kind = "library" || kind = "unit" then
          pure ()
        else
          throw s!"{file}: unknown kind {kind} for {subject}"
    | _ => throw s!"{file}: short row"
  return units

/-- The admitted units and off-profile rows of `target.tsv`. -/
structure TargetTable where
  /-- The `tu`/`admit` subjects, in row order. -/
  units : List String
  /-- The `off-profile` rows: subject and reason. -/
  offProfile : List (String × String)
deriving Repr

def targetTable (file text : String) : Except String TargetTable := do
  let rows ← tableRows file text "kind\tsubject\tpath\tdisposition\treason" [5]
  let mut units : List String := []
  let mut off : List (String × String) := []
  for f in rows do
    match f with
    | kind :: subject :: _path :: disposition :: reason :: _ =>
        if subject.isEmpty then
          throw s!"{file}: empty subject"
        else if !(["extern", "library", "tu", "unit"].contains kind) then
          throw s!"{file}: unknown kind {kind} for {subject}"
        else if !(["admit", "off-profile"].contains disposition) then
          throw s!"{file}: unknown disposition {disposition} for {subject}"
        else if kind = "tu" && disposition = "admit" then
          units := units ++ [subject]
        else if disposition = "off-profile" then
          off := off ++ [(subject, reason)]
        else
          pure ()
    | _ => throw s!"{file}: short row"
  return { units := units, offProfile := off }

/-- One row of `scope.tsv`. -/
structure ScopeRow where
  kind : String
  subject : String
  detail : String
deriving Repr

def scopeTable (file text : String) : Except String (List ScopeRow) := do
  let rows ← tableRows file text "kind\tsubject\tdetail" [3]
  let mut out : List ScopeRow := []
  for f in rows do
    match f with
    | kind :: subject :: detail :: _ =>
        if subject.isEmpty then
          throw s!"{file}: empty subject"
        else if !(["unit", "off-profile", "scope"].contains kind) then
          throw s!"{file}: unknown kind {kind} for {subject}"
        else
          out := out ++ [{ kind := kind, subject := subject, detail := detail }]
    | _ => throw s!"{file}: short row"
  return out

/-- The three tables as read: the text each was read from and its parsed form,
so a control can mutate one table's text and re-read it. -/
structure Inputs where
  closureText : String
  closure : List String
  targetText : String
  target : TargetTable
  scopeText : String
  scope : List ScopeRow
deriving Repr

/-! ## Comparisons shared by the positive rows and the controls -/

def joinWith (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ sep ++ joinWith sep xs

/-- The elements of `xs` that `ys` does not contain, in `xs` order. -/
def missingFrom (xs ys : List String) : List String :=
  xs.filter (fun x => !ys.contains x)

/-- The elements of `xs` that occur more than once. -/
def duplicates (xs : List String) : List String :=
  xs.eraseDups.filter (fun x => (xs.filter (fun y => y = x)).length > 1)

/-- The scope `unit` rows against the closure table's `tu` rows, both ways. -/
def unitFailures (scope : List ScopeRow) (closureUnits' : List String) : List String :=
  let su := (scope.filter (fun r => r.kind = "unit")).map (fun r => r.subject)
  (missingFrom closureUnits' su).map (fun u => s!"closure.tsv unit {u} has no scope row") ++
    (missingFrom su closureUnits').map
      (fun u => s!"scope unit {u} is not a closure.tsv tu row") ++
    (duplicates su).map (fun u => s!"scope repeats its unit row for {u}") ++
    (scope.filter (fun r => r.kind = "unit" && r.detail.isEmpty)).map
      (fun r => s!"scope unit {r.subject} has an empty detail")

/-- The scope `off-profile` rows against the target table's off-profile rows,
both ways, with each detail carrying the target row's reason. -/
def offProfileFailures (scope : List ScopeRow) (target : TargetTable) : List String :=
  let so := (scope.filter (fun r => r.kind = "off-profile")).map (fun r => r.subject)
  let to := target.offProfile.map (fun e => e.1)
  (missingFrom to so).map (fun u => s!"target.tsv off-profile row {u} has no scope row") ++
    (missingFrom so to).map
      (fun u => s!"scope off-profile {u} is not a target.tsv off-profile row") ++
    (duplicates so).map (fun u => s!"scope repeats its off-profile row for {u}") ++
    (scope.filter (fun r => r.kind = "off-profile" && r.detail.isEmpty)).map
      (fun r => s!"scope off-profile {r.subject} has an empty detail") ++
    (scope.filter (fun r => r.kind = "off-profile" && !r.detail.isEmpty)).filterMap
      (fun r =>
        match target.offProfile.find? (fun e => e.1 = r.subject) with
        | some e => if e.2 = r.detail then none
                    else some s!"scope off-profile {r.subject} reason differs from target.tsv"
        | none => none)

/-- The required scope names. -/
def requiredScopeNames : List String :=
  ["nss-atomics", "foreign-indirect", "numeric-name", "system-records",
   "open", "sscanf", "syscall", "passwd-lookups", "__builtin_c23_va_start"]

/-- Each required scope row is present exactly once with a non-empty detail. -/
def requiredFailures (scope : List ScopeRow) : List String :=
  requiredScopeNames.filterMap (fun n =>
    let rows := scope.filter (fun r => r.kind = "scope" && r.subject = n)
    match rows with
    | [r] =>
        if r.detail.isEmpty then some s!"scope {n} has an empty detail" else none
    | _ => some s!"scope {n} has {rows.length} rows, expected exactly one")

/-- The Lean closure constants against the admitted sets of the two tables. -/
def missingFailures (closureUnits' targetUnits' : List String) : List String :=
  let c := closureUnits
  let t := targetUnits
  (missingFrom c closureUnits').map
      (fun u => s!"closureUnits names {u}, which closure.tsv does not admit") ++
    (missingFrom closureUnits' c).map
      (fun u => s!"closure.tsv admits {u}, which closureUnits does not name") ++
    (missingFrom t targetUnits').map
      (fun u => s!"targetUnits names {u}, which target.tsv does not admit") ++
    (missingFrom targetUnits' t).map
      (fun u => s!"target.tsv admits {u}, which targetUnits does not name") ++
    (if c.length = 18 then []
     else [s!"closureUnits carries {c.length} units, expected 18"]) ++
    (if t.length = 18 then []
     else [s!"targetUnits carries {t.length} units, expected 18"])

/-- Neither table repeats a unit. -/
def distinctFailures (closureUnits' targetUnits' : List String) : List String :=
  (duplicates closureUnits').map (fun u => s!"closure.tsv repeats the tu row {u}") ++
    (duplicates targetUnits').map (fun u => s!"target.tsv repeats the admitted unit {u}")

/-! ## Negative controls

Each control rewrites one table's text, re-reads it with the parser the positive
rows use, and runs the corresponding detector on the result. A mutation the
detector accepts is a control that cannot fail, and is reported. -/

/-- Drop the first line whose text matches. -/
def dropFirstRow (p : String → Bool) (text : String) : String :=
  let rec go : List String → List String
    | [] => []
    | l :: ls => if p l then ls else l :: go ls
  String.intercalate "\n" (go (text.splitOn "\n"))

/-- Replace the first line whose text matches, leaving the rest unchanged. -/
def replaceFirstRow (p : String → Bool) (f : String → String) (text : String) : String :=
  let rec go : List String → List String
    | [] => []
    | l :: ls => if p l then f l :: ls else l :: go ls
  String.intercalate "\n" (go (text.splitOn "\n"))

/-- Whether a line is a `tu` row of the closure table. -/
def isTuRow (line : String) : Bool :=
  match line.splitOn "\t" with
  | "tu" :: _ => true
  | _ => false

/-- Whether a line is a `tu`/`admit` row of the target table. -/
def isAdmittedTargetRow (line : String) : Bool :=
  match line.splitOn "\t" with
  | "tu" :: _ :: _ :: "admit" :: _ => true
  | _ => false

/-- Whether a line is the `nss-atomics` scope row. -/
def isNssAtomicsRow (line : String) : Bool :=
  match line.splitOn "\t" with
  | "scope" :: "nss-atomics" :: _ => true
  | _ => false

/-- Rewrite a `tu` row's kind to `library`: the unit leaves the admitted set. -/
def flipKindToLibrary (line : String) : String :=
  match line.splitOn "\t" with
  | _ :: rest => String.intercalate "\t" ("library" :: rest)
  | [] => line

/-- The synthetic row `add-unit` appends. -/
def syntheticUnitRow : String :=
  "tu\tsynthetic-unit\tsynthetic.c\tlibshadow.a\tappended by the negative control"

/-- A control's name and the result of re-reading its mutated table: the
detector's failures, or the parse error that stopped the control. -/
structure Control where
  name : String
  result : Except String (List String)
deriving Repr

/-- One text mutation per control, each re-read and checked by the detector the
corresponding positive row uses. -/
def controls (inputs : Inputs) : List Control :=
  let droppedClosure := dropFirstRow isTuRow inputs.closureText
  let addedClosure := inputs.closureText ++ "\n" ++ syntheticUnitRow ++ "\n"
  let flippedClosure := replaceFirstRow isTuRow flipKindToLibrary inputs.closureText
  let droppedTarget := dropFirstRow isAdmittedTargetRow inputs.targetText
  let droppedScope := dropFirstRow isNssAtomicsRow inputs.scopeText
  [ { name := "drop-unit",
      result := (closureTable "<closure.tsv:drop-unit>" droppedClosure).map
        (fun units => unitFailures inputs.scope units) },
    { name := "add-unit",
      result := (closureTable "<closure.tsv:add-unit>" addedClosure).map
        (fun units => unitFailures inputs.scope units) },
    { name := "flip-kind",
      result := (closureTable "<closure.tsv:flip-kind>" flippedClosure).map
        (fun units => unitFailures inputs.scope units) },
    { name := "drop-target",
      result := (targetTable "<target.tsv:drop-target>" droppedTarget).map
        (fun target => missingFailures inputs.closure target.units) },
    { name := "drop-scope",
      result := (scopeTable "<scope.tsv:drop-scope>" droppedScope).map
        (fun scope => requiredFailures scope) } ]

/-! ## The page -/

/-- The tokens the R4 section must carry. -/
def requiredTokens : List String :=
  ["R4", "closure.tsv", "target.tsv", "system-layouts.tsv", "shim-nss.sh",
   "PASS", "FAIL", "--import", "nss", "off-profile",
   "no admitted unit is missing", "link-time initialization", "PredefinedExpr",
   "RecoveryExpr", "typeof", "adaptArgs", "errnoPointer", "invalidPointer", "R5"]

/-- The index of the first line starting with `heading`. -/
def sectionIndex (heading : String) : List String → Option Nat
  | [] => none
  | l :: ls =>
      if l.startsWith heading then some 0
      else (sectionIndex heading ls).map (fun n => n + 1)

/-! ## Output -/

def report (name : String) (failures : List String) : IO Bool := do
  if failures.isEmpty then
    IO.println s!"PASS {name}"
    return true
  else
    IO.println s!"FAIL {name}: {joinWith "; " (failures.take 8)}"
    return false

def readOrExit (p : String) : IO String := do
  try
    IO.FS.readFile p
  catch e =>
    IO.eprintln s!"setup: cannot read {p}: {e}"
    IO.Process.exit 2

def requireOpt (flag : String) : Option String → IO String
  | some v => pure v
  | none => do
      IO.eprintln s!"missing {flag}\n{usage}"
      IO.Process.exit 2

/-- The scope file: named by `--scope-file`, or the committed path. -/
def scopeFileOr (opts : Options) : String :=
  opts.scopeFile.getD "tests/newuidmap/refinement/admission/scope.tsv"

/-- Read and parse the three tables; a malformed or missing one is exit 2. -/
def readTables (opts : Options) : IO Inputs := do
  let closureFile ← requireOpt "--closure" opts.closure
  let targetFile ← requireOpt "--target" opts.target
  let scopeFile := scopeFileOr opts
  let closureText ← readOrExit closureFile
  let targetText ← readOrExit targetFile
  let scopeText ← readOrExit scopeFile
  let closure ←
    match closureTable closureFile closureText with
    | .ok us => pure us
    | .error e => IO.eprintln s!"setup: {e}"; IO.Process.exit 2
  let target ←
    match targetTable targetFile targetText with
    | .ok t => pure t
    | .error e => IO.eprintln s!"setup: {e}"; IO.Process.exit 2
  let scope ←
    match scopeTable scopeFile scopeText with
    | .ok s => pure s
    | .error e => IO.eprintln s!"setup: {e}"; IO.Process.exit 2
  return { closureText := closureText, closure := closure,
           targetText := targetText, target := target,
           scopeText := scopeText, scope := scope }

/-- The scope rows. -/
def runScope (opts : Options) : IO (Nat × Nat) := do
  let inputs ← readTables opts
  let mut passed := 0
  let mut failed := 0
  if ← report "scope-units" (unitFailures inputs.scope inputs.closure) then
    passed := passed + 1 else failed := failed + 1
  if ← report "scope-off-profile" (offProfileFailures inputs.scope inputs.target) then
    passed := passed + 1 else failed := failed + 1
  if ← report "scope-required" (requiredFailures inputs.scope) then
    passed := passed + 1 else failed := failed + 1
  if ← report "no-missing" (missingFailures inputs.closure inputs.target.units) then
    passed := passed + 1 else failed := failed + 1
  if ← report "closure-distinct" (distinctFailures inputs.closure inputs.target.units) then
    passed := passed + 1 else failed := failed + 1
  return (passed, failed)

/-- The five negative controls. -/
def runNegative (opts : Options) : IO (Nat × Nat) := do
  let inputs ← readTables opts
  let mut passed := 0
  let mut failed := 0
  for c in controls inputs do
    match c.result with
    | .error e =>
        IO.println s!"FAIL negative-{c.name}: re-read failed: {e}"
        failed := failed + 1
    | .ok [] =>
        IO.println s!"FAIL negative-{c.name}: accepted"
        failed := failed + 1
    | .ok fs =>
        IO.println s!"REJECT {c.name}: {joinWith "; " (fs.take 3)}"
        IO.println s!"PASS negative-{c.name}"
        passed := passed + 1
  return (passed, failed)

/-- The page's section and token rows. -/
def runDocs (opts : Options) : IO (Nat × Nat) := do
  let pageFile ← requireOpt "--page" opts.page
  let text ← readOrExit pageFile
  let lines := text.splitOn "\n"
  let i13 := sectionIndex "## 13." lines
  let i14 := sectionIndex "## 14." lines
  let pageFailures : List String :=
    (if i13.isNone then ["the page has no \"## 13.\" section"] else []) ++
      (if i14.isNone then ["the page has no \"## 14.\" section"] else []) ++
      (match i13, i14 with
       | some a, some b =>
           if a < b then [] else ["\"## 14.\" does not follow \"## 13.\""]
       | _, _ => [])
  let body : List String :=
    match i14 with
    | some i => (lines.drop (i + 1)).takeWhile (fun l => !l.startsWith "## ")
    | none => []
  let bodyText := String.intercalate "\n" body
  let missing := requiredTokens.filter (fun t => !bodyText.contains t)
  let mut passed := 0
  let mut failed := 0
  if ← report "docs-page" pageFailures then passed := passed + 1 else failed := failed + 1
  -- Every missing token is named, so a partially written section says which
  -- tokens it still lacks rather than only the first few.
  if missing.isEmpty then
    IO.println "PASS docs-tokens"
    passed := passed + 1
  else
    IO.println s!"FAIL docs-tokens: {joinWith "; " (missing.map (fun t => s!"missing token {t}"))}"
    failed := failed + 1
  return (passed, failed)

end RefinementAdmitRun

open RefinementAdmitRun in
def main (args : List String) : IO UInt32 := do
  let opts ←
    match parseOptions args with
    | .ok o => pure o
    | .error e =>
        IO.eprintln s!"{e}\n{usage}"
        IO.Process.exit 2
  if !(opts.scope || opts.negative || opts.docs) then
    IO.eprintln s!"no mode selected\n{usage}"
    IO.Process.exit 2
  let mut passed := 0
  let mut failed := 0
  if opts.scope then
    let (p, f) ← runScope opts
    passed := passed + p
    failed := failed + f
  if opts.negative then
    let (p, f) ← runNegative opts
    passed := passed + p
    failed := failed + f
  if opts.docs then
    let (p, f) ← runDocs opts
    passed := passed + p
    failed := failed + f
  IO.println s!"{passed} passed, {failed} failed"
  return if failed = 0 then 0 else 1
