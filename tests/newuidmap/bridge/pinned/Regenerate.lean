/-
Regenerate the pinned typed-program artifact from the recorded Clang dumps.

The driver imports the eighteen units in the committed closure order, checks
each against the whole-program table, encodes the resulting typed units with
`Sealean.C.Source.Admission.encodeUnits`, and either writes the bytes
(`--out FILE`), compares them byte-for-byte with a committed artifact
(`--compare FILE`), or both. `--source-checkout` establishes upstream commit
identity; the separate `--source-root` and `--build-root` are the AST-embedded
prefix filters passed to `ClangImport.Roots`.

Generation-only invocation (replace each placeholder with the matching
recorded input supplied to the harness):

  lake env lean --run tests/newuidmap/bridge/pinned/Regenerate.lean \
    --dumps DUMPS --nss NSS --source-checkout SOURCE_CHECKOUT \
    --source-root RECORDED_SOURCE_ROOT --build-root RECORDED_BUILD_ROOT \
    --out OUTPUT

Final comparison is run through `tests/newuidmap/bridge/pinned/run.sh
--regenerate`, which checks the complete pin manifest before this driver runs.
Generation-only `--out` is not pin or regeneration gate evidence. Exit 0 on
success, 1 on a source/import/check/comparison failure, 2 on usage or setup
error.
-/
import Lean
import Sealean.C.Frontend.ClangImport
import Sealean.C.Source.Admission.Check
import Sealean.C.Source.Admission.Link
import Sealean.C.Source.Admission.Pinned

namespace PinnedRegenerate

open Sealean.C.Source Sealean.C.Source.Admission

structure Options where
  dumps : Option String := none
  nss : Option String := none
  sourceCheckout : Option String := none
  sourceRoot : Option String := none
  buildRoot : Option String := none
  out : Option String := none
  compare : Option String := none
deriving Repr

def parseOptions : List String → Except String Options
  | [] => .ok {}
  | "--dumps" :: v :: rest => do
      let o ← parseOptions rest
      return { o with dumps := some v }
  | "--nss" :: v :: rest => do
      let o ← parseOptions rest
      return { o with nss := some v }
  | "--source-checkout" :: v :: rest => do
      let o ← parseOptions rest
      return { o with sourceCheckout := some v }
  | "--source-root" :: v :: rest => do
      let o ← parseOptions rest
      return { o with sourceRoot := some v }
  | "--build-root" :: v :: rest => do
      let o ← parseOptions rest
      return { o with buildRoot := some v }
  | "--out" :: v :: rest => do
      let o ← parseOptions rest
      return { o with out := some v }
  | "--compare" :: v :: rest => do
      let o ← parseOptions rest
      return { o with compare := some v }
  | a :: _ => throw s!"unexpected argument: {a}"

def usage : String :=
  "usage: Regenerate --dumps DIR --nss DIR --source-checkout DIR --source-root PATH --build-root PATH (--out FILE | --compare FILE)"

def readFileOr (p : String) : IO (Except String String) := do
  try
    let t ← IO.FS.readFile p
    pure (.ok t)
  catch e =>
    pure (.error s!"{p}: {e}")

def parseClosureUnits (text : String) : List String :=
  (text.splitOn "\n").filterMap fun line =>
    match line.splitOn "\t" with
    | "tu" :: subject :: _ => if subject = "" then none else some subject
    | _ => none

def dumpPaths (dumps nss unit : String) : String × String :=
  if unit = "nss" then
    (s!"{nss}/nss.ast.txt", s!"{nss}/nss.layout.txt")
  else
    (s!"{dumps}/ast/{unit}.ast.txt", s!"{dumps}/layout/{unit}.layout.txt")

def configFingerprints (text : String) : List String :=
  (text.splitOn "\n").filterMap fun line =>
    match line.splitOn "\t" with
    | "digest" :: "config.h" :: digest :: _ => some digest
    | _ => none

end PinnedRegenerate

open PinnedRegenerate Sealean.C.Source Sealean.C.Source.Admission in
def main (args : List String) : IO UInt32 := do
  let opts ←
    match parseOptions args with
    | .ok o => pure o
    | .error e => IO.eprintln s!"{e}\n{usage}"; IO.Process.exit 2
  let dumps ← match opts.dumps with
    | some v => pure v
    | none => IO.eprintln s!"missing --dumps\n{usage}"; IO.Process.exit 2
  let nss ← match opts.nss with
    | some v => pure v
    | none => IO.eprintln s!"missing --nss\n{usage}"; IO.Process.exit 2
  let sourceCheckout ← match opts.sourceCheckout with
    | some v => pure v
    | none => IO.eprintln s!"missing --source-checkout\n{usage}"; IO.Process.exit 2
  let sourceRoot ← match opts.sourceRoot with
    | some v => pure v
    | none => IO.eprintln s!"missing --source-root\n{usage}"; IO.Process.exit 2
  let buildRoot ← match opts.buildRoot with
    | some v => pure v
    | none => IO.eprintln s!"missing --build-root\n{usage}"; IO.Process.exit 2
  if opts.out.isNone && opts.compare.isNone then
    IO.eprintln s!"expected --out or --compare\n{usage}"
    return 2

  let profileText ← match ← readFileOr "c/newuidmap/admission/profile.tsv" with
    | .ok t => pure t
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  if configFingerprints profileText != [pinnedConfigDigest] then
    IO.eprintln "FAIL profile: recorded config.h fingerprint differs from Pinned.lean"
    return 1
  let sourceHead ← IO.Process.output
    { cmd := "git", args := #["-C", sourceCheckout, "rev-parse", "HEAD"] }
  if sourceHead.exitCode != 0 then
    IO.eprintln s!"FAIL source: git rev-parse failed for {sourceCheckout}: {sourceHead.stderr}"
    return 1
  let head := (sourceHead.stdout.splitOn "\n").head!
  if head != pinnedSourceCommit then
    IO.eprintln s!"FAIL source: expected {pinnedSourceCommit}, got {head}"
    return 1
  IO.println s!"PASS source {head}"
  IO.println s!"PASS profile fingerprint {pinnedConfigDigest}"

  let closureText ← match ← readFileOr "c/newuidmap/admission/closure.tsv" with
    | .ok t => pure t
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let units := parseClosureUnits closureText
  if units ≠ closureUnits then
    IO.eprintln "setup: closure.tsv units disagree with the pinned closure table"
    return 1
  let roots : Sealean.C.Frontend.ClangImport.Roots :=
    { source := sourceRoot, build := buildRoot }
  let mut imported : List (String × translation_unit) := []
  for u in units do
    let paths := dumpPaths dumps nss u
    match (← readFileOr paths.1), (← readFileOr paths.2) with
    | .ok astText, .ok layoutText =>
        match Sealean.C.Frontend.ClangImport.importUnit roots astText layoutText with
        | .ok tu => imported := imported ++ [(u, tu)]
        | .error e =>
            IO.eprintln s!"FAIL import {u}: {e.construct} at {e.position.file}:{e.position.line}: {e.message}"
            return 1
    | .error e, _ => IO.eprintln s!"FAIL import {u}: {e}"; return 1
    | _, .error e => IO.eprintln s!"FAIL import {u}: {e}"; return 1
  let prog ← match buildProgramCtx imported with
    | .ok p => pure p
    | .error e =>
        IO.eprintln s!"FAIL link: {e.construct} at {e.reason}"
        return 1
  let mut typed : List TypedUnit := []
  for (u, tu) in imported do
    match checkTranslationUnit prog u tu with
    | .ok t => typed := typed ++ [t]
    | .error e =>
        IO.eprintln s!"FAIL check {u}: {e.construct} at {e.reason}"
        return 1
  if typed.map (·.unit) != closureUnits then
    IO.eprintln "FAIL import: typed units do not match closure order"
    return 1
  let text := encodeUnits typed
  match opts.out with
  | some p =>
      IO.FS.writeFile p text
      IO.println s!"PASS encode {p} ({text.length} characters)"
  | none => pure ()
  match opts.compare with
  | some p =>
      match ← readFileOr p with
      | .error e =>
          IO.eprintln s!"FAIL regenerate: {e}"
          return 1
      | .ok committed =>
          if committed = text then
            IO.println "PASS regenerate"
            return 0
          else
            IO.println s!"FAIL regenerate: encoded {text.length} characters, committed {committed.length} characters"
            return 1
  | none => return 0
