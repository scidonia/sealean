/-
The coverage ladder driver: the committed construct census, the Lean ladder, and
the committed rendering of that ladder.

It reads two committed files from the repository root —

- `c/newuidmap/admission/constructs.tsv`, the C-level construct census, one row
  per occurrence site with the kind, the declaring unit count and the
  occurrence count; and
- `tests/frontend/semantics-coverage/ladder.tsv`, the committed ladder, one row
  per construct kind with the sums of those two columns and the disposition.

— recomputes the per-kind sums from the census, and checks:

- `ladder-kinds`: the ladder's kinds and the census's kinds are the same list,
  in the census's kind order, in both directions (no omission, no orphan);
- `ladder-sums`: every ladder row's `units` and `occurrences` equal the sums of
  the census's `units` and `count` columns over that kind;
- `ladder-render`: the committed bytes of `ladder.tsv` equal the rendering of
  `Sealean.C.Source.Admission.ladder`, so the table and the Lean data cannot
  drift apart, and a disposition outside the vocabulary differs from the
  rendering;
- `ladder-nodup`: no kind appears twice;
- `ladder-reason`: every row whose disposition is not `executed` carries a
  non-empty reason naming where the kind is resolved, dropped or refused;
- `ladder-closes`: every `residual` row names the item that closes it.

The last line is `PASS census residuals=<n>` when every check passed, with the
ladder's residual count, and `FAIL census residuals=<n>` otherwise.

`--negative` runs two affirmative controls in the same invocation, so a
comparison that never matched anything cannot pass:

- the render control copies `ladder.tsv`, flips one disposition on a row with a
  nonzero census count (or, if every count were zero, on a zero-count row), and
  requires the committed-bytes comparison to reject the perturbed copy; it
  prints `REJECT negative-<kind>` and then `PASS negative-render`;
- the sums control copies `constructs.tsv`, adds one to one kind's `count`,
  re-parses the copy through the gate's own census parser, and requires the
  sums comparison to return a detail naming that kind; it prints
  `REJECT negative-sums <kind>` and then `PASS negative-sums`.

Run from the repository root:

  lake env lean --run tests/frontend/semantics-coverage/CoverageRun.lean
  lake env lean --run tests/frontend/semantics-coverage/CoverageRun.lean --negative

Options: `--negative`, `--ladder-file FILE`, `--constructs-file FILE`,
`--help`. The file options default to the two committed paths above.

Exit 0 when every check passes, 1 when a check fails, 2 on a usage or input
error.
-/
import Std
import Sealean.C.Source.Admission.Coverage

namespace CoverageRun

open Sealean.C.Source.Admission

/-! ## Rendering the Lean ladder -/

/-- The comma-joined entries of a constructor list, or `-` when it is empty. -/
def orDash (xs : List String) : String :=
  if xs.isEmpty then "-" else String.intercalate "," xs

/-- The ladder's spelling of a disposition. -/
def dispositionText : CoverageDisposition → String
  | .executed => "executed"
  | .witnessed => "witnessed"
  | .frontendGap => "frontend-gap"
  | .offProfile => "off-profile"
  | .residual => "residual"

/-- The header line both the committed table and the rendering carry. -/
def header : String :=
  "kind\tunits\toccurrences\texecutor\tsource\tdisposition\treason\tcloses"

/-- One ladder row as one tab-separated line. -/
def renderRow (r : LadderRow) : String :=
  String.intercalate "\t"
    [r.kind, toString r.units, toString r.occurrences, orDash r.executor,
     orDash r.source, dispositionText r.disposition, r.reason, r.closes]

/-- The committed rendering of the ladder: the header, one line per row in
ladder order, and a trailing newline. -/
def renderLadder (rows : List LadderRow) : String :=
  String.intercalate "\n" (header :: rows.map renderRow) ++ "\n"

/-! ## Reading the committed tables -/

/-- The header line of the construct census. -/
def censusHeader : String := "kind\tsubject\tdetail\tunits\tanchor\tcount"

/-- A kind's totals over the census rows that carry it. -/
structure CensusRow where
  kind : String
  units : Nat
  occurrences : Nat
deriving Repr

/-- One ladder row as read back from the committed table. -/
structure LadderFileRow where
  kind : String
  units : Nat
  occurrences : Nat
  executor : String
  source : String
  disposition : String
  reason : String
  closes : String
deriving Repr

private def trim (s : String) : String := s.trimAscii.toString

/-- Add one census data row to the running per-kind totals. A row with a
non-natural count is an input error, not a skipped row. -/
def addCensusRow (where_ : String) (acc : List CensusRow) (line : String) :
    Except String (List CensusRow) := do
  match line.splitOn "\t" with
  | [kind, _, _, unitsText, _, countText] =>
      if kind.isEmpty then
        throw s!"{where_}: empty kind in row: {line}"
      let units ←
        match unitsText.toNat? with
        | some n => pure n
        | none => throw s!"{where_}: units is not a natural: {line}"
      let count ←
        match countText.toNat? with
        | some n => pure n
        | none => throw s!"{where_}: count is not a natural: {line}"
      match acc.find? (fun c => c.kind == kind) with
      | some _ =>
          pure (acc.map (fun c =>
            if c.kind == kind
            then { c with units := c.units + units,
                          occurrences := c.occurrences + count }
            else c))
      | none => pure (acc ++ [{ kind := kind, units := units, occurrences := count }])
  | fields => throw s!"{where_}: expected 6 fields, got {fields.length}: {line}"

/-- The per-kind totals of the census, in the order the kinds first appear. -/
def parseCensus (file text : String) : Except String (List CensusRow) := do
  let lines := text.splitOn "\n"
  match lines with
  | [] => throw s!"{file}: empty table"
  | first :: rest =>
      if trim first != censusHeader then
        throw s!"{file}: expected header {censusHeader}, got {trim first}"
      else
        let rec go (index : Nat) (acc : List CensusRow) : List String → Except String (List CensusRow)
          | [] => pure acc
          | line :: more =>
              if (trim line).isEmpty || line.startsWith "#" then
                go (index + 1) acc more
              else do
                let acc' ← addCensusRow s!"{file}:{index}" acc line
                go (index + 1) acc' more
        go 2 [] rest

/-- Add one committed ladder row. -/
def addLadderRow (where_ : String) (acc : List LadderFileRow) (line : String) :
    Except String (List LadderFileRow) := do
  match line.splitOn "\t" with
  | [kind, unitsText, occurrencesText, executor, source, disposition, reason, closes] =>
      if kind.isEmpty then
        throw s!"{where_}: empty kind in row: {line}"
      let units ←
        match unitsText.toNat? with
        | some n => pure n
        | none => throw s!"{where_}: units is not a natural: {line}"
      let occurrences ←
        match occurrencesText.toNat? with
        | some n => pure n
        | none => throw s!"{where_}: occurrences is not a natural: {line}"
      pure (acc ++ [{ kind := kind, units := units, occurrences := occurrences,
                      executor := executor, source := source,
                      disposition := disposition, reason := reason,
                      closes := closes }])
  | fields => throw s!"{where_}: expected 8 fields, got {fields.length}: {line}"

/-- The committed ladder's rows. -/
def parseLadder (file text : String) : Except String (List LadderFileRow) := do
  let lines := text.splitOn "\n"
  match lines with
  | [] => throw s!"{file}: empty table"
  | first :: rest =>
      if trim first != header then
        throw s!"{file}: expected header {header}, got {trim first}"
      else
        let rec go (index : Nat) (acc : List LadderFileRow) : List String → Except String (List LadderFileRow)
          | [] => pure acc
          | line :: more =>
              if (trim line).isEmpty || line.startsWith "#" then
                go (index + 1) acc more
              else do
                let acc' ← addLadderRow s!"{file}:{index}" acc line
                go (index + 1) acc' more
        go 2 [] rest

/-! ## The comparisons -/

/-- The first line on which two renderings differ, or `none` when they are
byte-identical. -/
def firstDiff (expected actual : String) : Option String :=
  let rec go (lineNo : Nat) : List String → List String → Option String
    | [], [] => none
    | x :: xs, y :: ys =>
        if x == y then go (lineNo + 1) xs ys
        else some s!"line {lineNo}: expected {repr x}, got {repr y}"
    | _, _ => some s!"line {lineNo}: line count differs"
  go 1 (expected.splitOn "\n") (actual.splitOn "\n")

/-- Check (a): the two kind lists agree in both directions and in order. -/
def kindsDetail (census : List CensusRow) (rows : List LadderFileRow) : Option String :=
  let censusKinds := census.map (·.kind)
  let ladderKinds := rows.map (·.kind)
  let missing := censusKinds.filter (fun k => !ladderKinds.contains k)
  let orphan := ladderKinds.filter (fun k => !censusKinds.contains k)
  if !missing.isEmpty then
    some s!"census kinds absent from ladder.tsv: {String.intercalate "," missing}"
  else if !orphan.isEmpty then
    some s!"ladder.tsv kinds absent from the census: {String.intercalate "," orphan}"
  else if censusKinds != ladderKinds then
    some s!"kind order differs from the census: {String.intercalate "," ladderKinds}"
  else none

/-- Check (b): every ladder row's totals equal the recomputed census sums. -/
def sumsDetail (census : List CensusRow) (rows : List LadderFileRow) : Option String :=
  let failures := rows.filterMap (fun r =>
    match census.find? (fun c => c.kind == r.kind) with
    | none => some s!"{r.kind}: no census row"
    | some c =>
        if r.units != c.units then
          some s!"{r.kind}: units {r.units}, census {c.units}"
        else if r.occurrences != c.occurrences then
          some s!"{r.kind}: occurrences {r.occurrences}, census {c.occurrences}"
        else none)
  if failures.isEmpty then none else some (String.intercalate "; " failures)

/-- Check (d), first rule: no kind appears twice. -/
def duplicateKinds (rows : List LadderFileRow) : List String :=
  (rows.map (·.kind)).eraseDups.filter
    (fun k => (rows.filter (fun r => r.kind == k)).length > 1)

/-- Check (d), second rule: every non-`executed` row carries a reason. -/
def reasonDetail (rows : List LadderFileRow) : Option String :=
  let bad := rows.filter (fun r => r.disposition != "executed" && r.reason.isEmpty)
  if bad.isEmpty then none
  else some s!"empty reason on: {String.intercalate "," (bad.map (·.kind))}"

/-- Check (d), third rule: every residual row names its closing item. -/
def closesDetail (rows : List LadderFileRow) : Option String :=
  let bad := rows.filter
    (fun r => r.disposition == "residual" && (r.closes == "-" || r.closes.isEmpty))
  if bad.isEmpty then none
  else some s!"residual without a closing owner: {String.intercalate "," (bad.map (·.kind))}"

/-! ## The mutation control -/

/-- Copy `text`, replacing the disposition field of the row whose kind is
`kind` with `newDisposition`. -/
def perturbDisposition (text kind newDisposition : String) : Option String :=
  let rec go (acc : List String) : List String → Option (List String)
    | [] => none
    | line :: rest =>
        match line.splitOn "\t" with
        | [k, units, occurrences, executor, source, _, reason, closes] =>
            if k == kind then
              some (acc.reverse ++
                (String.intercalate "\t"
                  [k, units, occurrences, executor, source, newDisposition, reason, closes] :: rest))
            else go (line :: acc) rest
        | _ => go (line :: acc) rest
  match go [] (text.splitOn "\n") with
  | none => none
  | some lines => some (String.intercalate "\n" lines)

/-- The render control: perturb a copy of the committed ladder and require the
committed-bytes comparison to reject it. -/
def negativeRenderControl (committed : String) (rows : List LadderFileRow) : IO Bool := do
  let target :=
    match rows.find? (fun r => r.units != 0) with
    | some r => some r
    | none => rows.find? (fun r => r.units == 0)
  match target with
  | none =>
      IO.println "FAIL negative: no ladder row to perturb"
      pure false
  | some r =>
      let newDisposition :=
        if r.disposition == "executed" then "witnessed" else "executed"
      match perturbDisposition committed r.kind newDisposition with
      | none =>
          IO.println s!"FAIL negative-{r.kind}: row not found in the committed ladder"
          pure false
      | some perturbed =>
          if perturbed == committed then
            IO.println s!"FAIL negative-{r.kind}: the perturbation changed no byte"
            pure false
          else
            IO.FS.withTempFile fun _ path => do
              IO.FS.writeFile path perturbed
              let copy ← IO.FS.readFile path
              match firstDiff (renderLadder ladder) copy with
              | some _ =>
                  IO.println s!"REJECT negative-{r.kind}"
                  IO.println "PASS negative-render"
                  pure true
              | none =>
                  IO.println s!"FAIL negative-{r.kind}: the perturbed copy still matches the rendering"
                  pure false

/-- Copy the census text, adding one to the `count` column of the first row
whose kind is `kind`. -/
def perturbCensusCount (text kind : String) : Option String :=
  let rec go (acc : List String) : List String → Option (List String)
    | [] => none
    | line :: rest =>
        match line.splitOn "\t" with
        | [k, subject, detail, units, anchor, count] =>
            if k == kind then
              match count.toNat? with
              | some n =>
                  some (acc.reverse ++
                    (String.intercalate "\t"
                      [k, subject, detail, units, anchor, toString (n + 1)] :: rest))
              | none => none
            else go (line :: acc) rest
        | _ => go (line :: acc) rest
  match go [] (text.splitOn "\n") with
  | none => none
  | some lines => some (String.intercalate "\n" lines)

/-- The sums control: raise one kind's census count on a copy of the census,
re-parse it through the gate's own parser, and require the sums comparison to
return a detail naming that kind. -/
def negativeSumsControl (censusText : String) (census : List CensusRow)
    (rows : List LadderFileRow) : IO Bool := do
  match census with
  | [] =>
      IO.println "FAIL negative-sums: the committed census has no rows"
      pure false
  | first :: _ =>
      match perturbCensusCount censusText first.kind with
      | none =>
          IO.println s!"FAIL negative-sums: no census row for {first.kind}"
          pure false
      | some perturbed =>
          match parseCensus "perturbed constructs.tsv" perturbed with
          | .error e =>
              IO.println s!"FAIL negative-sums: re-parse failed: {e}"
              pure false
          | .ok census' =>
              match sumsDetail census' rows with
              | none =>
                  IO.println s!"FAIL negative-sums: the perturbed census still matches the ladder"
                  pure false
              | some detail =>
                  if detail.contains first.kind then
                    IO.println s!"REJECT negative-sums {first.kind}"
                    IO.println "PASS negative-sums"
                    pure true
                  else
                    IO.println s!"FAIL negative-sums: {detail} does not name {first.kind}"
                    pure false

/-! ## The driver -/

/-- The driver's options. -/
structure Options where
  negative : Bool := false
  help : Bool := false
  ladderFile : String := "tests/frontend/semantics-coverage/ladder.tsv"
  constructsFile : String := "c/newuidmap/admission/constructs.tsv"

def usage : String :=
  "usage: CoverageRun.lean [--negative] [--ladder-file FILE] [--constructs-file FILE] [--help]"

def parseArgs : List String → Except String Options
  | [] => pure {}
  | arg :: rest =>
      match arg with
      | "--negative" => do
          pure { (← parseArgs rest) with negative := true }
      | "--help" | "-h" => do
          pure { (← parseArgs rest) with help := true }
      | "--ladder-file" =>
          match rest with
          | file :: more => do
              pure { (← parseArgs more) with ladderFile := file }
          | [] => throw "--ladder-file needs a value"
      | "--constructs-file" =>
          match rest with
          | file :: more => do
              pure { (← parseArgs more) with constructsFile := file }
          | [] => throw "--constructs-file needs a value"
      | other => throw s!"unknown argument: {other}"

def readOrExit (file : String) : IO String := do
  try
    IO.FS.readFile file
  catch e =>
    IO.eprintln s!"cannot read {file}: {e}"
    IO.Process.exit 2

def report (name : String) (detail : Option String) : IO Bool := do
  match detail with
  | none =>
      IO.println s!"PASS {name}"
      pure true
  | some d =>
      IO.println s!"FAIL {name}: {d}"
      pure false

end CoverageRun

open CoverageRun
open Sealean.C.Source.Admission

def main (args : List String) : IO UInt32 := do
  let opts ←
    match parseArgs args with
    | .ok o => pure o
    | .error e =>
        IO.eprintln s!"{e}\n{usage}"
        IO.Process.exit 2
  if opts.help then
    IO.println usage
    return 0
  let constructsText ← readOrExit opts.constructsFile
  let ladderText ← readOrExit opts.ladderFile
  let census ←
    match parseCensus opts.constructsFile constructsText with
    | .ok c => pure c
    | .error e =>
        IO.println s!"FAIL input: {e}"
        IO.Process.exit 2
  let rows ←
    match parseLadder opts.ladderFile ladderText with
    | .ok r => pure r
    | .error e =>
        IO.println s!"FAIL input: {e}"
        IO.Process.exit 2
  let mut ok := true
  if !(← report "ladder-kinds" (kindsDetail census rows)) then ok := false
  if !(← report "ladder-sums" (sumsDetail census rows)) then ok := false
  if !(← report "ladder-render" (firstDiff (renderLadder ladder) ladderText)) then ok := false
  let dups := duplicateKinds rows
  let dupDetail :=
    if dups.isEmpty then none
    else some s!"duplicate kind: {String.intercalate "," dups}"
  if !(← report "ladder-nodup" dupDetail) then ok := false
  if !(← report "ladder-reason" (reasonDetail rows)) then ok := false
  if !(← report "ladder-closes" (closesDetail rows)) then ok := false
  if opts.negative then
    if !(← negativeRenderControl ladderText rows) then ok := false
    if !(← negativeSumsControl constructsText census rows) then ok := false
  let residuals := (ladder.filter (fun r => r.disposition == .residual)).length
  if ok then
    IO.println s!"PASS census residuals={residuals}"
    return 0
  else
    IO.println s!"FAIL census residuals={residuals}"
    return 1
