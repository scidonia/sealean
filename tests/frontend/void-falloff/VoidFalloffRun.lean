/-
  Driver for the void fall-off normalization rows of the frontend
  translation and source execution.

  usage: VoidFalloffRun.lean

  `void-falloff-empty` and `void-falloff-body` parse their fixtures, translate
  them, require the source checker to accept the emitted program, and compare
  the program with the expected normalized value: a `void` body whose right
  spine is not already `.ret none` is emitted as `.ret none` when empty and as
  `.seq body (.ret none)` otherwise. `void-falloff-empty-return` runs the
  translated empty-body function through the bounded source runner and requires
  a clean value-less return rather than `.fault .fellOffEnd`.
  `void-falloff-explicit` and `void-falloff-nonvoid` require explicit-return
  and non-void bodies to stay unchanged.

  Rows are `PASS <row>` or `FAIL <row>: <detail>`; the run ends with
  `N passed, M failed`. Exit status: 0 when every row passed, 1 on a row
  failure, 2 on a setup error.
-/
import Sealean.C.Frontend.Parser
import Sealean.C.Frontend.Translate
import Sealean.C.Source.Program
import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun

open Sealean.C.Source
open Sealean.C.Frontend.Parser
open Sealean.C.Frontend.Lexer
open Sealean.C.Frontend.Translate

namespace VoidFalloffRun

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

/-! ## Kind names -/

private def errorKindName : TranslateErrorKind → String
  | .unsupportedConstruct => "unsupportedConstruct"
  | .typeError => "typeError"
  | .malformedUnit => "malformedUnit"

private def parseKindName : ParseErrorKind → String
  | .lexical => "lexical"
  | .unsupportedConstruct => "unsupportedConstruct"

/-! ## Expected programs -/

/-- The expected program of `void-falloff/empty.c.i`. -/
private def expectedEmpty : Program :=
  { funcs :=
    [ { name := "noop", ret := .void, params := [], body := .ret none } ] }

/-- The expected program of `void-falloff/body.c.i`. -/
private def expectedBody : Program :=
  { funcs :=
    [ { name := "step", ret := .void, params := [],
        body :=
          .seq
            (.seq (.decl "x" .int (.undef .int))
              (.assign (.var "x" .int) (.num 1 .int)))
            (.ret none) } ] }

/-- The expected program of `void-falloff/explicit.c.i`. -/
private def expectedExplicit : Program :=
  { funcs :=
    [ { name := "early", ret := .void, params := [],
        body := .ret none },
      { name := "after", ret := .void, params := [],
        body :=
          .seq (.decl "x" .int (.undef .int))
            (.seq (.assign (.var "x" .int) (.num 1 .int))
              (.ret none)) } ] }

/-- The expected program of `void-falloff/nonvoid.c.i`. -/
private def expectedNonVoid : Program :=
  { funcs :=
    [ { name := "answer", ret := .int, params := [],
        body := .ret (some (.num 7 .int)) } ] }

/-! ## Rows -/

private def translateProgram (inputPath src : String) : Except String Program := do
  let tu ←
    match parseUnit inputPath src with
    | .ok tu => pure tu
    | .error e =>
      throw s!"parse {parseKindName e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}"
  match translateUnit tu with
  | .ok p => pure p
  | .error e =>
    throw s!"translate {errorKindName e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col} {e.detail}"

private def admitRow (inputPath src : String) (expected : Program) :
    Except String Unit := do
  let p ← translateProgram inputPath src
  if !checkProgram p then
    throw "checkProgram is false"
  if p = expected then
    pure ()
  else
    throw s!"translated program differs from the expected program: {repr p}"

/-- Fuel for the bounded source run: the empty body reaches its terminal
outcome at the first step and no execution here runs long. -/
private def runFuel : Nat := 64

private def isFellOffEnd : SOutcome → Bool
  | .fault .fellOffEnd => true
  | _ => false

private def isCleanVoidReturn : SOutcome → Bool
  | .ret v _ => v = .undef
  | _ => false

private def outcomeDesc : SOutcome → String
  | .step _ => "step"
  | .ret .undef _ => "ret .undef"
  | .ret (.int n) _ => s!"ret .int {n}"
  | .ret (.ptr b o) _ => s!"ret .ptr {b} {o}"
  | .fault .fellOffEnd => "fault .fellOffEnd"
  | .fault _ => "fault"

private def renderOutcomes (outcomes : List SOutcome) : String :=
  ", ".intercalate (outcomes.map outcomeDesc)

private def cleanVoidReturnRow (inputPath src : String) :
    Except String Unit := do
  let p ← translateProgram inputPath src
  if !checkProgram p then
    throw "checkProgram is false"
  match p.funcs.find? (fun f => f.name = "noop") with
  | none => throw "translated program has no `noop` function"
  | some noop =>
    let outcomes := (List.range runFuel).filterMap fun k =>
      sRunFun (k + 1) (initState noop p [] Sealean.Mem.empty)
    if outcomes.any isFellOffEnd then
      throw s!"execution reached .fault .fellOffEnd instead of a clean value-less return: {renderOutcomes outcomes}"
    else if outcomes.any isCleanVoidReturn then
      pure ()
    else
      throw s!"expected a clean .ret .undef, observed {renderOutcomes outcomes}"

end VoidFalloffRun

def main : IO UInt32 := do
  let empty ←
    match (← VoidFalloffRun.readFileOr
        "tests/frontend/void-falloff/empty.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let body ←
    match (← VoidFalloffRun.readFileOr
        "tests/frontend/void-falloff/body.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let explicit ←
    match (← VoidFalloffRun.readFileOr
        "tests/frontend/void-falloff/explicit.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let nonvoid ←
    match (← VoidFalloffRun.readFileOr
        "tests/frontend/void-falloff/nonvoid.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let mut t : VoidFalloffRun.Tally := {}
  t ← VoidFalloffRun.pureRow t "void-falloff-empty"
    (VoidFalloffRun.admitRow "void-falloff/empty.c" empty
      VoidFalloffRun.expectedEmpty)
  t ← VoidFalloffRun.pureRow t "void-falloff-empty-return"
    (VoidFalloffRun.cleanVoidReturnRow "void-falloff/empty.c" empty)
  t ← VoidFalloffRun.pureRow t "void-falloff-body"
    (VoidFalloffRun.admitRow "void-falloff/body.c" body
      VoidFalloffRun.expectedBody)
  t ← VoidFalloffRun.pureRow t "void-falloff-explicit"
    (VoidFalloffRun.admitRow "void-falloff/explicit.c" explicit
      VoidFalloffRun.expectedExplicit)
  t ← VoidFalloffRun.pureRow t "void-falloff-nonvoid"
    (VoidFalloffRun.admitRow "void-falloff/nonvoid.c" nonvoid
      VoidFalloffRun.expectedNonVoid)
  IO.println s!"{t.passed} passed, {t.failed} failed"
  return if t.failed = 0 then 0 else 1
