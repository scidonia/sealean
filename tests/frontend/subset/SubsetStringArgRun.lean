/-
  Driver for the string-argument rows of the frontend translation.

  usage: SubsetStringArgRun.lean

  `subset-string-arg` parses `subset/string-arg.c.i`, translates it, requires
  the source checker to accept the emitted program, and compares the program
  with its expected value: `log_msg(unsigned char *msg)` and `notify` calling
  it with the hoisted byte array `"hi\0"`. `subset-string-arg-unsound` and
  `subset-string-arg-undefined` parse their fixtures and require translation
  to refuse with `typeError inferProgram` at the caller's definition.
  `string-literal-nonarg` requires a string literal outside call-argument
  position to stay refused as `unsupportedConstruct CabsEstring`.

  Rows are `PASS <row>` or `FAIL <row>: <detail>`; the run ends with
  `N passed, M failed`. Exit status: 0 when every row passed, 1 on a row
  failure, 2 on a setup error.
-/
import Sealean.C.Frontend.Parser
import Sealean.C.Frontend.Translate
import Sealean.C.Source.Program

open Sealean.C.Source
open Sealean.C.Frontend.Parser
open Sealean.C.Frontend.Lexer
open Sealean.C.Frontend.Translate

namespace SubsetStringArgRun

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

/-! ## Rows -/

/-- The expected program of `subset/string-arg.c.i`. -/
private def expectedProgram : Program :=
  { funcs :=
    [ { name := "log_msg", ret := .void,
        params := [("msg", .ptr .u8)],
        body := .ret none },
      { name := "notify", ret := .void, params := [],
        body := .seq (.block (.seq
          (.declArray "@str:2:29" .u8 3
            (some [.num 104 .int, .num 105 .int, .num 0 .int]))
          (.call "log_msg"
            [.addrOfIndex (.var "@str:2:29" (.array .u8 3))
              (.num 0 .int) (.ptr .u8)]
            none))) (.ret none) } ] }

private def admitRow (inputPath : String) (src : String) :
    Except String Unit := do
  let tu ←
    match parseUnit inputPath src with
    | .ok tu => pure tu
    | .error e =>
      throw s!"parse {parseKindName e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}"
  let p ←
    match translateUnit tu with
    | .ok p => pure p
    | .error e =>
      throw s!"translate {errorKindName e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col} {e.detail}"
  if !checkProgram p then
    throw "checkProgram is false"
  if p = expectedProgram then
    pure ()
  else
    throw s!"translated program differs from the expected program: {repr p}"

private def refuseRow (inputPath wantKind wantConstruct wantFile : String)
    (wantLine wantCol : Nat) (src : String) : Except String Unit := do
  let tu ←
    match parseUnit inputPath src with
    | .ok tu => pure tu
    | .error e =>
      throw s!"parse {parseKindName e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}"
  match translateUnit tu with
  | .ok _ => throw "snippet translated instead of refusing"
  | .error e =>
    let observed :=
      s!"{errorKindName e.kind} {e.construct} at {e.file}:{e.line}:{e.col}"
    let wanted :=
      s!"{wantKind} {wantConstruct} at {wantFile}:{wantLine}:{wantCol}"
    if errorKindName e.kind != wantKind then
      throw s!"kind: observed {observed}, wanted {wanted}"
    else if e.construct != wantConstruct then
      throw s!"construct: observed {observed}, wanted {wanted}"
    else if e.file != wantFile || e.line != wantLine || e.col != wantCol then
      throw s!"position: observed {observed}, wanted {wanted}"
    else if e.detail.isEmpty then
      throw "refusal detail is empty"
    else pure ()

end SubsetStringArgRun

def main : IO UInt32 := do
  let stringArg ←
    match (← SubsetStringArgRun.readFileOr
        "tests/frontend/subset/string-arg.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let unsound ←
    match (← SubsetStringArgRun.readFileOr
        "tests/frontend/subset/string-arg-unsound.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let undefined ←
    match (← SubsetStringArgRun.readFileOr
        "tests/frontend/subset/string-arg-undefined.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let literal ←
    match (← SubsetStringArgRun.readFileOr
        "tests/frontend/refusal/string-literal.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let mut t : SubsetStringArgRun.Tally := {}
  t ← SubsetStringArgRun.pureRow t "subset-string-arg"
    (SubsetStringArgRun.admitRow "subset/string-arg.c" stringArg)
  t ← SubsetStringArgRun.pureRow t "subset-string-arg-unsound"
    (SubsetStringArgRun.refuseRow "subset/string-arg-unsound.c"
      "typeError" "inferProgram" "subset/string-arg-unsound.c" 2 1 unsound)
  t ← SubsetStringArgRun.pureRow t "subset-string-arg-undefined"
    (SubsetStringArgRun.refuseRow "subset/string-arg-undefined.c"
      "typeError" "inferProgram" "subset/string-arg-undefined.c" 1 1 undefined)
  t ← SubsetStringArgRun.pureRow t "string-literal-nonarg"
    (SubsetStringArgRun.refuseRow "refusal/string-literal.c"
      "unsupportedConstruct" "CabsEstring" "refusal/string-literal.c" 1 16 literal)
  IO.println s!"{t.passed} passed, {t.failed} failed"
  return if t.failed = 0 then 0 else 1
