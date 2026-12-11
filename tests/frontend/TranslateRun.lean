/-
  Driver for the Cabs-to-source translation.

  usage: TranslateRun.lean [--admit]

  `--admit` parses `units/signature.c.i`, translates it, and checks that the
  emitted functions have the expected names, return types and parameter types
  and that the source checker accepts the program. The default mode is
  `--admit`. Rows are `PASS <row>` or `FAIL <row>: <detail>`; the run ends with
  `N passed, M failed`. Exit status: 0 when every row passed, 1 on a row
  failure, 2 on a usage or setup error.
-/
import Sealean.C.Frontend.Parser
import Sealean.C.Frontend.Translate

open Sealean.C.Source
open Sealean.C.Frontend.Parser
open Sealean.C.Frontend.Translate

namespace TranslateRun

/-- A selected row group. Each later mode adds its constructor here. -/
private inductive Mode where
  | admit

/-- The command line invocation. -/
private inductive Request where
  | help
  | run (mode : Mode)

private def usage : String :=
  "usage: TranslateRun.lean [--admit]"

private def parseArgs : List String → Except String Request
  | [] => .ok (.run .admit)
  | ["--admit"] => .ok (.run .admit)
  | ["--help"] => .ok .help
  | _ => .error usage

/-- The expected signature of `units/signature.c.i`, in declaration order. -/
private def expectedSignatures : List (String × STy × List (String × STy)) :=
  [ ("f", .void, []),
    ("g", .u64, [("p", .ptr .u8), ("n", .u64)]) ]

/-- Check the translated signatures and the source checker over the program. -/
private def checkSignatures (p : Program) : Except String Unit := do
  if p.funcs.length != expectedSignatures.length then
    throw s!"expected {expectedSignatures.length} functions, found {p.funcs.length}"
  if p.funcs.map (fun f => f.name) != expectedSignatures.map (fun e => e.1) then
    throw s!"function names differ: {repr (p.funcs.map (fun f => f.name))}"
  if p.funcs.map (fun f => f.ret) != expectedSignatures.map (fun e => e.2.1) then
    throw s!"return types differ: {repr (p.funcs.map (fun f => f.ret))}"
  if p.funcs.map (fun f => f.params) != expectedSignatures.map (fun e => e.2.2) then
    throw s!"parameter lists differ: {repr (p.funcs.map (fun f => f.params))}"
  if !checkProgram p then
    throw "checkProgram is false"

/-- Print the total and turn the failure count into the exit status. -/
private def finish (passed failed : Nat) : IO UInt32 := do
  IO.println s!"{passed} passed, {failed} failed"
  return if failed = 0 then 0 else 1

private def failRow (row detail : String) : IO UInt32 := do
  IO.eprintln s!"FAIL {row}: {detail}"
  finish 0 1

private def runAdmit : IO UInt32 := do
  let src? ←
    try
      let src ← IO.FS.readFile "tests/frontend/units/signature.c.i"
      pure (some src)
    catch e =>
      IO.eprintln s!"setup: cannot read tests/frontend/units/signature.c.i: {e}"
      pure none
  match src? with
  | none => return 2
  | some src =>
    match parseUnit "admitted/signature.c" src with
    | .error e =>
      failRow "admit-signature"
        s!"parse {repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}"
    | .ok tu =>
      match translateUnit tu with
      | .error e =>
        failRow "admit-signature"
          s!"translate {repr e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col} {e.detail}"
      | .ok p =>
        match checkSignatures p with
        | .error detail => failRow "admit-signature" detail
        | .ok () =>
          IO.println "PASS admit-signature"
          finish 1 0

end TranslateRun

def main (args : List String) : IO UInt32 := do
  match TranslateRun.parseArgs args with
  | .error msg =>
    IO.eprintln msg
    return 2
  | .ok .help =>
    IO.println TranslateRun.usage
    return 0
  | .ok (.run .admit) =>
    TranslateRun.runAdmit
