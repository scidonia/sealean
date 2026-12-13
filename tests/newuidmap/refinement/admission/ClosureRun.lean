/-
The closure driver: the pinned link closure against the committed tables, and
the link's error rules on small unit lists.

Rows:

- `closure`: the `closureUnits` constant and the `kind=tu` subjects of
  `closure.tsv` are the same eighteen units, checked in both directions.
- `closure-distinct`: the constant carries eighteen distinct units.
- `closure-target`: the admitted-unit set of `target.tsv` (its `tu` rows with
  disposition `admit`) agrees with both the closure table and the constant.
- `link-missing`, `link-duplicate`, `link-signature`, `link-entry`,
  `link-extern`: the pinned link error for a missing callee, a duplicated
  definition, a mismatched declaration, no entry, and an unregistered extern.
- `link-static`: a `static` definition is a different symbol from a
  same-spelling non-`static` definition in another unit, a registered library
  declaration links, and the entry is the non-`static` `main`.

The tables are read with a closed vocabulary: the header must be the expected
one, every data row must carry its fields, a `tu` subject must be non-empty and
distinct, and an unknown kind or disposition is an input error. A malformed or
missing row therefore fails the run rather than being skipped.

Run from the repository root:

  lake env lean --run tests/newuidmap/refinement/admission/ClosureRun.lean \
    --closure c/newuidmap/admission/closure.tsv \
    --target c/newuidmap/admission/target.tsv

Exit 0 when every row passes, 1 when a row fails, 2 on a usage or input error.
-/
import Sealean.C.Source.Admission.Link

namespace RefinementClosureRun

open Sealean.C.Source.Admission

/-! ## Reading the committed tables -/

/-- The data rows of a table: the header is required verbatim, blank lines and
`#` comments are dropped, and a line whose field count is outside `widths` is an
input error naming the file and line. -/
def dataRows (file text : String) (header : String)
    (widths : List Nat) : Except String (List (List String)) := do
  let lines := ((text.splitOn "\n").map (fun l => l.trimAscii.toString)).filter
    (fun l => !l.isEmpty)
  match lines with
  | [] => throw s!"{file}: empty table"
  | first :: rest =>
      if first != header then
        throw s!"{file}: expected header {header}, got {first}"
      else
        let mut out : List (List String) := []
        let mut index := 1
        for line in rest do
          index := index + 1
          if line.startsWith "#" then
            pure ()
          else
            let fields := line.splitOn "\t"
            if widths.contains fields.length then
              out := out ++ [fields]
            else
              throw s!"{file}:{index}: malformed row with {fields.length} fields: {line}"
        return out

/-- The `kind=tu` subjects of `closure.tsv`, in row order. -/
def closureTable (file text : String) : Except String (List String) := do
  let rows ← dataRows file text "kind\tsubject\tpath\torigin\tnote" [4, 5]
  let mut units : List String := []
  for f in rows do
    match f with
    | kind :: subject :: path :: origin :: _ =>
        if subject.isEmpty || path.isEmpty then
          throw s!"{file}: incomplete row {kind} {subject}"
        else if kind = "tu" then
          if origin.isEmpty then
            throw s!"{file}: tu row for {subject} has no origin"
          else if units.contains subject then
            throw s!"{file}: duplicate tu row for {subject}"
          else
            units := units ++ [subject]
        else if kind = "library" || kind = "unit" then
          pure ()
        else
          throw s!"{file}: unknown kind {kind} for {subject}"
    | _ => throw s!"{file}: short row"
  return units

/-- The `tu`/`admit` subjects of `target.tsv`, in row order. -/
def targetTable (file text : String) : Except String (List String) := do
  let rows ← dataRows file text "kind\tsubject\tpath\tdisposition\treason" [5]
  let mut units : List String := []
  for f in rows do
    match f with
    | kind :: subject :: _path :: disposition :: _ =>
        if subject.isEmpty then
          throw s!"{file}: empty subject"
        else if !(["extern", "library", "tu", "unit"].contains kind) then
          throw s!"{file}: unknown kind {kind} for {subject}"
        else if !(["admit", "off-profile"].contains disposition) then
          throw s!"{file}: unknown disposition {disposition} for {subject}"
        else if kind = "tu" && disposition = "admit" then
          if units.contains subject then
            throw s!"{file}: duplicate admitted unit {subject}"
          else
            units := units ++ [subject]
        else
          pure ()
    | _ => throw s!"{file}: short row"
  return units

/-! ## The rows -/

def joinWith (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ sep ++ joinWith sep xs

/-- The elements of `xs` that `ys` does not contain, in `xs` order. -/
def missingFrom (xs ys : List String) : List String :=
  xs.filter (fun x => !ys.contains x)

/-- The closure comparison: the constant against the table's `tu` rows, both
ways, with both counts pinned at eighteen.

A named unit difference is reported on its own, so a unit dropped from either
side is `missing <unit>` or `unexpected <unit>`; the count is reported when the
two sides name the same units but one side is short, and the empty constant is
reported by its count alone. -/
def closureFailures (fileUnits : List String) : List String :=
  let diffs :=
    (missingFrom fileUnits closureUnits).map (fun u => s!"missing {u}") ++
      (missingFrom closureUnits fileUnits).map (fun u => s!"unexpected {u}")
  if closureUnits.isEmpty then [s!"expected 18 units, got 0"]
  else if !diffs.isEmpty then diffs
  else
    (if closureUnits.length = 18 then []
     else [s!"expected 18 units, got {closureUnits.length}"]) ++
      (if fileUnits.length = 18 then []
       else [s!"expected 18 table units, got {fileUnits.length}"])

/-- The distinctness of the closure constant. -/
def distinctFailures : List String :=
  if closureUnits.eraseDups.length = 18 then []
  else [s!"expected 18 distinct units, got {closureUnits.eraseDups.length}"]

/-- The target comparison: the table's admitted units against the closure table
and the constant, both ways. -/
def targetFailures (fileUnits targetFileUnits : List String) : List String :=
  (if targetFileUnits.length = 18 then []
   else [s!"expected 18 admitted target units, got {targetFileUnits.length}"]) ++
    (missingFrom targetFileUnits closureUnits).map
      (fun u => s!"missing {u} from the link table") ++
    (missingFrom closureUnits targetFileUnits).map
      (fun u => s!"link table unit {u} is not admitted by target.tsv") ++
    (missingFrom targetFileUnits fileUnits).map
      (fun u => s!"missing {u} from the closure table") ++
    (missingFrom fileUnits targetFileUnits).map
      (fun u => s!"closure table unit {u} is not admitted by target.tsv")

def report (name : String) (failures : List String) : IO Bool := do
  if failures.isEmpty then
    IO.println s!"PASS {name}"
    return true
  else
    IO.println s!"FAIL {name}: {joinWith "; " (failures.take 8)}"
    return false

/-! ## The link fixtures -/

/-- The link's unit type, named so the prelude's `Unit` stays out of the way. -/
abbrev LinkUnit := Sealean.C.Source.Admission.Unit

/-- A function definition with no parameters. -/
def defFunc (name : String) (ret : CTy) (static : Bool)
    (body : TStmt := .null) : TFunc :=
  { name := name, ret := ret, params := [], variadic := false, body := body,
    static := static }

/-- An object definition with no initialiser. -/
def defGlobal (name : String) (ty : CTy) (static : Bool) : TGlobal :=
  { name := name, ty := ty, init := none, static := static }

/-- A direct call to `name` as a statement. -/
def callTo (name : String) (ret : CTy) : TStmt :=
  .expr (.call (.ident name .func (.func ret [] false)) [] .direct ret)

/-- A unit whose symbol tables are exactly the ones given. -/
def mkUnit (name : String) (funcs : List TFunc) (globals : List TGlobal)
    (decls : List TDecl) : LinkUnit :=
  { name := name, path := "", origin := ""
    typed := { unit := name, funcs := funcs, globals := globals, decls := decls
               typedefs := [], records := [], enums := [], strings := []
               exprCounts := [], stmtCounts := [] } }

/-- `main` calls `helper`, which no unit defines and no unit declares. -/
def missingFixture : List LinkUnit :=
  [mkUnit "a" [defFunc "main" .i32 false (callTo "helper" .void)] [] []]

/-- Two units define `shared` with external linkage. -/
def duplicateFixture : List LinkUnit :=
  [mkUnit "a" [defFunc "main" .i32 false, defFunc "shared" .void false] [] [],
   mkUnit "b" [defFunc "shared" .void false] [] []]

/-- `a` declares `helper` returning `void`; `b` defines it returning `i32`. -/
def signatureFixture : List LinkUnit :=
  [mkUnit "a" [defFunc "main" .i32 false] []
     [.func "helper" (.func .void [] false)],
   mkUnit "b" [defFunc "helper" .i32 false] [] []]

/-- No unit defines `main`. -/
def entryFixture : List LinkUnit :=
  [mkUnit "a" [defFunc "foo" .void false] [] []]

/-- `a` declares an extern whose spelling is absent from the registered
inventory. -/
def externFixture : List LinkUnit :=
  [mkUnit "a" [defFunc "main" .i32 false] []
     [.func "closure_unregistered_symbol" (.func .void [] false)]]

/-- `a` defines a `static` `helper` and a `static` `counter`; `b` defines a
non-`static` `helper` and `counter` of the same spellings. `a` also declares the
registered library symbol `malloc`. -/
def staticFixture : List LinkUnit :=
  [mkUnit "a"
     [defFunc "main" .i32 false, defFunc "helper" .void true]
     [defGlobal "counter" .i32 true]
     [.func "malloc" (.func (.ptr .void) [.u64] false)],
   mkUnit "b" [defFunc "helper" .void false] [defGlobal "counter" .i32 false] []]

/-- The observations the linked static fixture must satisfy. -/
def staticFailures (p : WholeProgram) : List String :=
  (if p.funcs.length = 3 then []
   else [s!"function count {p.funcs.length} ≠ 3"]) ++
    (if p.globals.length = 2 then []
     else [s!"object count {p.globals.length} ≠ 2"]) ++
    (if (p.funcOf? "a" "helper").map (fun d => d.unit) == some "a" then []
     else ["static helper does not resolve to a's definition"]) ++
    (if (p.funcOf? "a" "helper").map (fun d => d.func.static) == some true then []
     else ["a's helper is not static"]) ++
    (if (p.funcOf? "b" "helper").map (fun d => d.unit) == some "b" then []
     else ["b's helper does not resolve to b"]) ++
    (if (p.funcOf? "b" "helper").map (fun d => d.func.static) == some false then []
     else ["b's helper is static"]) ++
    (if (p.globalOf? "a" "counter").map (fun d => d.unit) == some "a" then []
     else ["static counter does not resolve to a"]) ++
    (if (p.globalOf? "b" "counter").map (fun d => d.unit) == some "b" then []
     else ["counter does not resolve to b"]) ++
    (if p.main.unit = "a" then [] else ["the entry is not a's main"])

/-- Expect exactly the named link error. -/
def expectError (name : String) (got : Except LinkError WholeProgram)
    (want : LinkError) : IO Bool := do
  match got with
  | .error e =>
      if e = want then
        IO.println s!"PASS {name}"
        return true
      else
        IO.println s!"FAIL {name}: got {e.render}, expected {want.render}"
        return false
  | .ok _ =>
      IO.println s!"FAIL {name}: the link accepted the units"
      return false

/-- The static-distinctness row: the fixture links and resolves as recorded. -/
def staticRow : IO Bool := do
  match link staticFixture with
  | .ok p => report "link-static" (staticFailures p)
  | .error e =>
      IO.println s!"FAIL link-static: {e.render}"
      return false

/-! ## Arguments and entry point -/

structure Options where
  closure : Option String := none
  target : Option String := none
deriving Repr

def parseOptions : List String → Except String Options
  | [] => .ok {}
  | "--closure" :: v :: rest => do
      let o ← parseOptions rest
      return { o with closure := some v }
  | "--target" :: v :: rest => do
      let o ← parseOptions rest
      return { o with target := some v }
  | a :: _ => throw s!"unexpected argument: {a}"

def usage : String :=
  "usage: ClosureRun --closure FILE --target FILE"

end RefinementClosureRun

open RefinementClosureRun Sealean.C.Source.Admission in
def main (args : List String) : IO UInt32 := do
  let opts ←
    match parseOptions args with
    | .ok o => pure o
    | .error e =>
        IO.eprintln s!"{e}\n{usage}"
        IO.Process.exit 2
  let closureFile ←
    match opts.closure with
    | some f => pure f
    | none =>
        IO.eprintln s!"missing --closure\n{usage}"
        IO.Process.exit 2
  let targetFile ←
    match opts.target with
    | some f => pure f
    | none =>
        IO.eprintln s!"missing --target\n{usage}"
        IO.Process.exit 2
  let closureText ←
    try
      IO.FS.readFile closureFile
    catch e =>
      IO.println s!"FAIL input: cannot read {closureFile}: {e}"
      IO.Process.exit 2
  let targetText ←
    try
      IO.FS.readFile targetFile
    catch e =>
      IO.println s!"FAIL input: cannot read {targetFile}: {e}"
      IO.Process.exit 2
  let fileUnits ←
    match closureTable closureFile closureText with
    | .ok us => pure us
    | .error e =>
        IO.println s!"FAIL input: {e}"
        IO.Process.exit 2
  let targetFileUnits ←
    match targetTable targetFile targetText with
    | .ok us => pure us
    | .error e =>
        IO.println s!"FAIL input: {e}"
        IO.Process.exit 2
  let mut passed := 0
  let mut failed := 0
  if ← report "closure" (closureFailures fileUnits) then
    passed := passed + 1 else failed := failed + 1
  if ← report "closure-distinct" distinctFailures then
    passed := passed + 1 else failed := failed + 1
  if ← report "closure-target" (targetFailures fileUnits targetFileUnits) then
    passed := passed + 1 else failed := failed + 1
  if ← expectError "link-missing" (link missingFixture)
      (.missingSymbol "helper" "a") then
    passed := passed + 1 else failed := failed + 1
  if ← expectError "link-duplicate" (link duplicateFixture)
      (.duplicateDefinition "shared" "a" "b") then
    passed := passed + 1 else failed := failed + 1
  if ← expectError "link-signature" (link signatureFixture)
      (.signatureMismatch "helper" "a" "b") then
    passed := passed + 1 else failed := failed + 1
  if ← expectError "link-entry" (link entryFixture) .noEntry then
    passed := passed + 1 else failed := failed + 1
  if ← expectError "link-extern" (link externFixture)
      (.missingSymbol "closure_unregistered_symbol" "a") then
    passed := passed + 1 else failed := failed + 1
  if ← staticRow then
    passed := passed + 1 else failed := failed + 1
  IO.println s!"{passed} passed, {failed} failed"
  return if failed = 0 then 0 else 1
