/-
  Driver for the expression-position post-increment rows of the frontend
  translation.

  usage: PostIncrRun.lean

  Each positive row parses its fixture under `post-incr/`, translates it,
  requires the source checker to accept the emitted program, and compares the
  program with its expected value: a value-position post-increment binds a
  deterministic temporary `@post:<line>:<col>` to the pre-increment read,
  increments the lvalue once, and continues with the old value. The
  excluded-context refusal rows require translation to refuse value-position
  post-increment with `unsupportedConstruct CabsEpostincr` at the named
  position and the exact stable detail for the context. The preservation rows
  require statement and `for`-update post-increment to keep their existing
  lowering and value-position post-decrement to stay refused as
  `unsupportedConstruct CabsEpostdecr` at its position.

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

namespace PostIncrRun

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

/-- The expected program of `post-incr/assign.c.i`. -/
private def expectedAssign : Program :=
  { funcs :=
    [ { name := "f", ret := .void, params := [],
        body :=
          .seq
            (.seq (.decl "x" .int (.undef .int))
              (.seq (.decl "y" .int (.undef .int))
                (.block (.seq
                  (.decl "@post:1:35" .int (.var "y" .int))
                  (.seq
                    (.assign (.var "y" .int)
                      (.arith .add (.var "y" .int) (.num 1 .int) .int))
                    (.assign (.var "x" .int)
                      (.var "@post:1:35" .int)))))))
            (.ret none) } ] }

/-- The expected program of `post-incr/decl.c.i`. -/
private def expectedDecl : Program :=
  { funcs :=
    [ { name := "f", ret := .void, params := [],
        body :=
          .seq
            (.seq (.decl "y" .int (.undef .int))
              (.seq
                (.seq
                  (.decl "@post:1:32" .int (.var "y" .int))
                  (.assign (.var "y" .int)
                    (.arith .add (.var "y" .int) (.num 1 .int) .int)))
                (.decl "x" .int (.var "@post:1:32" .int))))
            (.ret none) } ] }

/-- The expected program of `post-incr/if.c.i`. -/
private def expectedIf : Program :=
  { funcs :=
    [ { name := "f", ret := .void, params := [("n", .int)],
        body :=
          .seq
            (.seq (.decl "i" .int (.undef .int))
              (.block (.seq
                (.decl "@post:1:29" .int (.var "i" .int))
                (.seq
                  (.assign (.var "i" .int)
                    (.arith .add (.var "i" .int) (.num 1 .int) .int))
                  (.ite
                    (.cmp .lt (.var "@post:1:29" .int) (.var "n" .int))
                    (.assign (.var "i" .int) (.num 0 .int))
                    .skip)))))
            (.ret none) } ] }

/-- The expected program of `post-incr/index.c.i`. -/
private def expectedIndex : Program :=
  { funcs :=
    [ { name := "f", ret := .void, params := [],
        body :=
          .seq
            (.seq (.declArray "a" .u8 2 none)
              (.seq (.decl "i" .int (.undef .int))
                (.seq (.decl "v" .int (.undef .int))
                  (.block (.seq
                    (.decl "@post:1:53" .int (.var "i" .int))
                    (.seq
                      (.assign (.var "i" .int)
                        (.arith .add (.var "i" .int) (.num 1 .int) .int))
                      (.assign
                        (.index (.var "a" (.array .u8 2))
                          (.var "@post:1:53" .int) .u8)
                        (.var "v" .int))))))))
            (.ret none) } ] }

/-- The expected program of `post-incr/return.c.i`. -/
private def expectedReturn : Program :=
  { funcs :=
    [ { name := "f", ret := .int, params := [],
        body :=
          .seq (.decl "y" .int (.undef .int))
            (.block (.seq
              (.decl "@post:1:30" .int (.var "y" .int))
              (.seq
                (.assign (.var "y" .int)
                  (.arith .add (.var "y" .int) (.num 1 .int) .int))
                (.ret (some (.var "@post:1:30" .int)))))) } ] }

/-- The expected program of `post-incr/pointer.c.i`. -/
private def expectedPointer : Program :=
  { funcs :=
    [ { name := "f", ret := .ptr .u8, params := [("p", .ptr .u8)],
        body :=
          .block (.seq
            (.decl "@post:1:46" (.ptr .u8) (.var "p" (.ptr .u8)))
            (.seq
              (.assign (.var "p" (.ptr .u8))
                (.addrOfIndex (.var "p" (.ptr .u8)) (.num 1 .int)
                  (.ptr .u8)))
              (.ret (some (.var "@post:1:46" (.ptr .u8)))))) } ] }

/-- The expected program of `post-incr/field.c.i`. -/
private def expectedField : Program :=
  { funcs :=
    [ { name := "f", ret := .u64,
        params := [("m", .ptr (.struct "map_range" 24 8))],
        body :=
          .block (.seq
            (.decl "@post:1:55" .u64
              (.fieldLoad (.var "m" (.ptr (.struct "map_range" 24 8)))
                "upper" 0 .u64))
            (.seq
              (.assign
                (.index
                  (.addrOfField
                    (.var "m" (.ptr (.struct "map_range" 24 8)))
                    "upper" 0 (.ptr .u64))
                  (.num 0 .int) .u64)
                (.arith .add
                  (.index
                    (.addrOfField
                      (.var "m" (.ptr (.struct "map_range" 24 8)))
                      "upper" 0 (.ptr .u64))
                    (.num 0 .int) .u64)
                  (.num 1 .int) .u64))
              (.ret (some (.var "@post:1:55" .u64))))) } ] }

/-- The expected program of `post-incr/stmt-postincr.c.i`. -/
private def expectedStmt : Program :=
  { funcs :=
    [ { name := "f", ret := .void, params := [],
        body :=
          .seq
            (.seq (.decl "i" .int (.undef .int))
              (.assign (.var "i" .int)
                (.arith .add (.var "i" .int) (.num 1 .int) .int)))
            (.ret none) } ] }

/-- The expected program of `post-incr/for-postincr.c.i`. -/
private def expectedForUpdate : Program :=
  { funcs :=
    [ { name := "f", ret := .void, params := [],
        body :=
          .seq
            (.seq (.decl "i" .int (.undef .int))
              (.seq
                (.assign (.var "i" .int) (.num 0 .int))
                (.loop (.cmp .lt (.var "i" .int) (.num 3 .int))
                  (.seq
                    (.assign (.var "i" .int) (.num 1 .int))
                    (.assign (.var "i" .int)
                      (.arith .add (.var "i" .int) (.num 1 .int) .int))))))
            (.ret none) } ] }

/-- The expected program of `post-incr/for-init.c.i`. -/
private def expectedForInit : Program :=
  { funcs :=
    [ { name := "f", ret := .void, params := [],
        body :=
          .seq
            (.seq (.decl "i" .int (.undef .int))
              (.seq (.decl "y" .int (.undef .int))
                (.seq
                  (.block
                    (.seq
                      (.decl "@post:1:40" .int (.var "y" .int))
                      (.seq
                        (.assign (.var "y" .int)
                          (.arith .add (.var "y" .int) (.num 1 .int) .int))
                        (.assign (.var "i" .int)
                          (.var "@post:1:40" .int)))))
                  (.loop
                    (.cmp .lt (.var "i" .int) (.num 3 .int))
                    (.seq
                      (.assign (.var "i" .int) (.num 1 .int))
                      (.assign (.var "i" .int)
                        (.arith .add (.var "i" .int) (.num 1 .int) .int)))))))
            (.ret none) } ] }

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

private def refuseDetailRow (inputPath wantKind wantConstruct wantFile : String)
    (wantLine wantCol : Nat) (wantDetail src : String) : Except String Unit := do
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
    else if e.detail != wantDetail then
      throw s!"detail: observed {e.detail}, wanted {wantDetail}"
    else pure ()

end PostIncrRun

def main : IO UInt32 := do
  let assign ←
    match (← PostIncrRun.readFileOr
        "tests/frontend/post-incr/assign.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let decl ←
    match (← PostIncrRun.readFileOr
        "tests/frontend/post-incr/decl.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let ifSrc ←
    match (← PostIncrRun.readFileOr
        "tests/frontend/post-incr/if.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let index ←
    match (← PostIncrRun.readFileOr
        "tests/frontend/post-incr/index.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let ret ←
    match (← PostIncrRun.readFileOr
        "tests/frontend/post-incr/return.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let pointer ←
    match (← PostIncrRun.readFileOr
        "tests/frontend/post-incr/pointer.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let field ←
    match (← PostIncrRun.readFileOr
        "tests/frontend/post-incr/field.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let loopCond ←
    match (← PostIncrRun.readFileOr
        "tests/frontend/post-incr/loop-cond.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let forCond ←
    match (← PostIncrRun.readFileOr
        "tests/frontend/post-incr/for-cond.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let shortCircuit ←
    match (← PostIncrRun.readFileOr
        "tests/frontend/post-incr/short-circuit.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let conditionalArm ←
    match (← PostIncrRun.readFileOr
        "tests/frontend/post-incr/conditional-arm.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let sizeofSrc ←
    match (← PostIncrRun.readFileOr
        "tests/frontend/post-incr/sizeof.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let nestedLValue ←
    match (← PostIncrRun.readFileOr
        "tests/frontend/post-incr/nested-lvalue.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let stmtPostincr ←
    match (← PostIncrRun.readFileOr
        "tests/frontend/post-incr/stmt-postincr.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let forPostincr ←
    match (← PostIncrRun.readFileOr
        "tests/frontend/post-incr/for-postincr.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let valuePostdecr ←
    match (← PostIncrRun.readFileOr
        "tests/frontend/post-incr/value-postdecr.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let forInit ←
    match (← PostIncrRun.readFileOr
        "tests/frontend/post-incr/for-init.c.i") with
    | .ok src => pure src
    | .error e => IO.eprintln s!"setup: {e}"; return 2
  let mut t : PostIncrRun.Tally := {}
  t ← PostIncrRun.pureRow t "post-incr-assign"
    (PostIncrRun.admitRow "post-incr/assign.c" assign
      PostIncrRun.expectedAssign)
  t ← PostIncrRun.pureRow t "post-incr-decl"
    (PostIncrRun.admitRow "post-incr/decl.c" decl
      PostIncrRun.expectedDecl)
  t ← PostIncrRun.pureRow t "post-incr-if"
    (PostIncrRun.admitRow "post-incr/if.c" ifSrc
      PostIncrRun.expectedIf)
  t ← PostIncrRun.pureRow t "post-incr-index"
    (PostIncrRun.admitRow "post-incr/index.c" index
      PostIncrRun.expectedIndex)
  t ← PostIncrRun.pureRow t "post-incr-return"
    (PostIncrRun.admitRow "post-incr/return.c" ret
      PostIncrRun.expectedReturn)
  t ← PostIncrRun.pureRow t "post-incr-pointer"
    (PostIncrRun.admitRow "post-incr/pointer.c" pointer
      PostIncrRun.expectedPointer)
  t ← PostIncrRun.pureRow t "post-incr-field"
    (PostIncrRun.admitRow "post-incr/field.c" field
      PostIncrRun.expectedField)
  t ← PostIncrRun.pureRow t "post-incr-loop-cond"
    (PostIncrRun.refuseDetailRow "post-incr/loop-cond.c"
      "unsupportedConstruct" "CabsEpostincr" "post-incr/loop-cond.c" 1 31
      "post-increment in a loop condition (while/do/for) is outside the admitted expression subset"
      loopCond)
  t ← PostIncrRun.pureRow t "post-incr-for-cond"
    (PostIncrRun.refuseDetailRow "post-incr/for-cond.c"
      "unsupportedConstruct" "CabsEpostincr" "post-incr/for-cond.c" 1 36
      "post-increment in a loop condition (while/do/for) is outside the admitted expression subset"
      forCond)
  t ← PostIncrRun.pureRow t "post-incr-short-circuit"
    (PostIncrRun.refuseDetailRow "post-incr/short-circuit.c"
      "unsupportedConstruct" "CabsEpostincr" "post-incr/short-circuit.c" 1 40
      "post-increment in a short-circuit right operand (&&/||) is outside the admitted expression subset"
      shortCircuit)
  t ← PostIncrRun.pureRow t "post-incr-conditional-arm"
    (PostIncrRun.refuseDetailRow "post-incr/conditional-arm.c"
      "unsupportedConstruct" "CabsEpostincr" "post-incr/conditional-arm.c" 1 46
      "post-increment in a conditional arm (?:) is outside the admitted expression subset"
      conditionalArm)
  t ← PostIncrRun.pureRow t "post-incr-sizeof"
    (PostIncrRun.refuseDetailRow "post-incr/sizeof.c"
      "unsupportedConstruct" "CabsEpostincr" "post-incr/sizeof.c" 1 50
      "post-increment in a sizeof operand is outside the admitted expression subset"
      sizeofSrc)
  t ← PostIncrRun.pureRow t "post-incr-nested-lvalue"
    (PostIncrRun.refuseDetailRow "post-incr/nested-lvalue.c"
      "unsupportedConstruct" "CabsEpostincr" "post-incr/nested-lvalue.c" 1 47
      "post-increment nested in an lvalue subexpression is outside the admitted expression subset"
      nestedLValue)
  t ← PostIncrRun.pureRow t "post-incr-stmt"
    (PostIncrRun.admitRow "post-incr/stmt-postincr.c" stmtPostincr
      PostIncrRun.expectedStmt)
  t ← PostIncrRun.pureRow t "post-incr-for-update"
    (PostIncrRun.admitRow "post-incr/for-postincr.c" forPostincr
      PostIncrRun.expectedForUpdate)
  t ← PostIncrRun.pureRow t "post-incr-value-postdecr"
    (PostIncrRun.refuseRow "post-incr/value-postdecr.c"
      "unsupportedConstruct" "CabsEpostdecr" "post-incr/value-postdecr.c" 1 35
      valuePostdecr)
  t ← PostIncrRun.pureRow t "post-incr-for-init"
    (PostIncrRun.admitRow "post-incr/for-init.c" forInit
      PostIncrRun.expectedForInit)
  IO.println s!"{t.passed} passed, {t.failed} failed"
  return if t.failed = 0 then 0 else 1
