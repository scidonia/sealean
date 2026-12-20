/-
  Driver for the return-call rows of the frontend translation.

  usage: ReturnCallRun.lean

  Each positive row parses its fixture under `return-call/`, translates it,
  requires the source checker to accept the emitted program, and compares the
  program with its expected value: a returned call assigns its result through a
  deterministic temporary `@ret:<callee>:<line>:<col>`, lowers library and
  registry calls as `.externCall`, discards a void result with no temporary,
  and composes with string-argument hoisting. `return-call-forward` requires
  the later-defined callee's return type to resolve without changing
  declaration order. The refusal rows require translation to refuse with
  `unsupportedConstruct CabsEcall` at the call position and a non-empty detail:
  an undefined callee in return position, the existing direct-return
  undefined-call fixture, a prototype-only callee, and a non-direct callee.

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

namespace ReturnCallRun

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

/-- The expected program of `return-call/program.c.i`. -/
private def expectedProgram : Program :=
  { funcs :=
    [ { name := "id", ret := .int, params := [("x", .int)],
        body := .ret (some (.var "x" .int)) },
      { name := "f", ret := .int, params := [("x", .int)],
        body := .block (.seq
          (.decl "@ret:id:2:25" .int (.undef .int))
          (.seq
            (.call "id" [.var "x" .int] (some ("@ret:id:2:25", .int)))
            (.ret (some (.var "@ret:id:2:25" .int))))) } ] }

/-- The expected program of `return-call/forward.c.i`. -/
private def expectedForward : Program :=
  { funcs :=
    [ { name := "f", ret := .int, params := [("x", .int)],
        body := .block (.seq
          (.decl "@ret:id:1:25" .int (.undef .int))
          (.seq
            (.call "id" [.var "x" .int] (some ("@ret:id:1:25", .int)))
            (.ret (some (.var "@ret:id:1:25" .int))))) },
      { name := "id", ret := .int, params := [("x", .int)],
        body := .ret (some (.var "x" .int)) } ] }

/-- The expected program of `return-call/lib.c.i`. -/
private def expectedLib : Program :=
  { funcs :=
    [ { name := "check", ret := .u8,
        params := [("p", .ptr .u8), ("lo", .u64), ("count", .u64)],
        body := .block (.seq
          (.decl "@ret:have_sub_uids:1:92" .u8 (.undef .u8))
          (.seq
            (.externCall "have_sub_uids"
              [.var "p" (.ptr .u8), .var "lo" .u64, .var "count" .u64]
              (some ("@ret:have_sub_uids:1:92", .u8)))
            (.ret (some (.var "@ret:have_sub_uids:1:92" .u8))))) } ] }

/-- The expected program of `return-call/malloc.c.i`. -/
private def expectedMalloc : Program :=
  { funcs :=
    [ { name := "alloc", ret := .ptr .u8, params := [("n", .u64)],
        body := .block (.seq
          (.decl "@ret:malloc:1:54" (.ptr .void) (.undef (.ptr .void)))
          (.seq
            (.externCall "malloc" [.var "n" .u64]
              (some ("@ret:malloc:1:54", .ptr .void)))
            (.ret (some (.var "@ret:malloc:1:54" (.ptr .void)))))) } ] }

/-- The expected program of `return-call/registry.c.i`. -/
private def expectedRegistry : Program :=
  { funcs :=
    [ { name := "resize", ret := .ptr .u8,
        params := [("p", .ptr .u8), ("n", .u64)],
        body := .block (.seq
          (.decl "@ret:realloc:1:74" (.ptr .void) (.undef (.ptr .void)))
          (.seq
            (.externCall "realloc"
              [.var "p" (.ptr .u8), .var "n" .u64]
              (some ("@ret:realloc:1:74", .ptr .void)))
            (.ret (some (.var "@ret:realloc:1:74" (.ptr .void)))))) } ] }

/-- The expected program of `return-call/void.c.i`. -/
private def expectedVoid : Program :=
  { funcs :=
    [ { name := "log_msg", ret := .void, params := [("msg", .ptr .u8)],
        body := .ret none },
      { name := "notify", ret := .void, params := [("msg", .ptr .u8)],
        body := .block (.seq
          (.call "log_msg" [.var "msg" (.ptr .u8)] none)
          (.ret none)) } ] }

/-- The expected program of `return-call/string.c.i`. -/
private def expectedString : Program :=
  { funcs :=
    [ { name := "log_msg", ret := .void, params := [("msg", .ptr .u8)],
        body := .ret none },
      { name := "notify", ret := .void, params := [],
        body := .block (.seq
          (.declArray "@str:2:36" .u8 3
            (some [.num 104 .int, .num 105 .int, .num 0 .int]))
          (.seq
            (.call "log_msg"
              [.addrOfIndex (.var "@str:2:36" (.array .u8 3))
                (.num 0 .int) (.ptr .u8)]
              none)
            (.ret none))) } ] }

/-! ## Rows -/

private def admitRow (inputPath : String) (src : String)
    (expected : Program) : Except String Unit := do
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
  if p = expected then
    pure ()
  else
    throw s!"translated program differs from the expected program: {repr p}"

private def admitExternRow (inputPath : String) (src : String)
    (expected : Program) : Except String Unit := do
  let tu ←
    match parseUnit inputPath src with
    | .ok tu => pure tu
    | .error e =>
      throw s!"parse {parseKindName e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col}"
  let p ←
    match translateUnitWithExtern shippedRegistry defaultExternRegistry tu with
    | .ok p => pure p
    | .error e =>
      throw s!"translate {errorKindName e.kind} construct={e.construct} at {e.file}:{e.line}:{e.col} {e.detail}"
  match checkProgramWithExtern shippedRegistry defaultExternRegistry p with
  | .ok () => pure ()
  | .error detail => throw s!"checkProgramWithExtern failed: {detail}"
  if p = expected then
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

end ReturnCallRun

def main : IO UInt32 := do
  let program ←
    match (← ReturnCallRun.readFileOr
        "tests/frontend/return-call/program.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let forward ←
    match (← ReturnCallRun.readFileOr
        "tests/frontend/return-call/forward.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let lib ←
    match (← ReturnCallRun.readFileOr
        "tests/frontend/return-call/lib.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let malloc ←
    match (← ReturnCallRun.readFileOr
        "tests/frontend/return-call/malloc.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let registry ←
    match (← ReturnCallRun.readFileOr
        "tests/frontend/return-call/registry.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let void ←
    match (← ReturnCallRun.readFileOr
        "tests/frontend/return-call/void.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let string ←
    match (← ReturnCallRun.readFileOr
        "tests/frontend/return-call/string.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let undefined ←
    match (← ReturnCallRun.readFileOr
        "tests/frontend/return-call/undefined.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let callExpr ←
    match (← ReturnCallRun.readFileOr
        "tests/frontend/refusal/call-expr.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let prototype ←
    match (← ReturnCallRun.readFileOr
        "tests/frontend/return-call/prototype.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let nondirect ←
    match (← ReturnCallRun.readFileOr
        "tests/frontend/return-call/nondirect.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let mut t : ReturnCallRun.Tally := {}
  t ← ReturnCallRun.pureRow t "return-call-program"
    (ReturnCallRun.admitRow "return-call/program.c" program
      ReturnCallRun.expectedProgram)
  t ← ReturnCallRun.pureRow t "return-call-forward"
    (ReturnCallRun.admitRow "return-call/forward.c" forward
      ReturnCallRun.expectedForward)
  t ← ReturnCallRun.pureRow t "return-call-lib"
    (ReturnCallRun.admitRow "return-call/lib.c" lib
      ReturnCallRun.expectedLib)
  t ← ReturnCallRun.pureRow t "return-call-malloc"
    (ReturnCallRun.admitRow "return-call/malloc.c" malloc
      ReturnCallRun.expectedMalloc)
  t ← ReturnCallRun.pureRow t "return-call-registry"
    (ReturnCallRun.admitExternRow "return-call/registry.c" registry
      ReturnCallRun.expectedRegistry)
  t ← ReturnCallRun.pureRow t "return-call-void"
    (ReturnCallRun.admitRow "return-call/void.c" void
      ReturnCallRun.expectedVoid)
  t ← ReturnCallRun.pureRow t "return-call-string"
    (ReturnCallRun.admitRow "return-call/string.c" string
      ReturnCallRun.expectedString)
  t ← ReturnCallRun.pureRow t "return-call-undefined"
    (ReturnCallRun.refuseRow "return-call/undefined.c"
      "unsupportedConstruct" "CabsEcall" "return-call/undefined.c" 1 29
      undefined)
  t ← ReturnCallRun.pureRow t "call-expr-preserved"
    (ReturnCallRun.refuseRow "refusal/call-expr.c"
      "unsupportedConstruct" "CabsEcall" "refusal/call-expr.c" 1 24
      callExpr)
  t ← ReturnCallRun.pureRow t "return-call-prototype"
    (ReturnCallRun.refuseRow "return-call/prototype.c"
      "unsupportedConstruct" "CabsEcall" "return-call/prototype.c" 2 23
      prototype)
  t ← ReturnCallRun.pureRow t "return-call-nondirect"
    (ReturnCallRun.refuseRow "return-call/nondirect.c"
      "unsupportedConstruct" "CabsEcall" "return-call/nondirect.c" 1 25
      nondirect)
  IO.println s!"{t.passed} passed, {t.failed} failed"
  return if t.failed = 0 then 0 else 1
