/-
Statement-execution, extern, function-pointer and link-time-initialisation
witnesses for the whole-program executor.

The statement rows are hand-built typed statements run through `execStmt` on a
state carrying one caller frame, so a declaration has a frame block to bind
into. Each row asserts the exact flow and, where the statement stores
something, the exact bytes it left in the frame. The call rows use `runDef`
and `openFrame` on the same hand-built program. The initialisation rows import
the pinned closure's dumps, type every unit, build the program context and
initialise it.

Statement rows:

- `block-decl-scalar`, `block-decl-array`, `block-decl-string`: declarations
  with a scalar, an array and a string literal initialiser, and the bytes each
  one writes.
- `expr`, `null`.
- `if-then`, `if-then-else`, `if-false-no-else`.
- `while`, `while-zero`, `do-while`, `do-while-continue`.
- `for`, `for-continue`, `for-break`.
- `switch-case`, `switch-default`, `switch-fallthrough`, `switch-no-match`.
- `label-forward`, `label-forward-skips-decl`: a forward `goto` over a
  declaration, with the skipped binding read afterwards to show it is unbound.
- `goto-backward`, `goto-out`, `goto-out-scope-pop`: a counter loop, a jump out
  of a nested block, and the popped binding read afterwards.
- `break-continue`, `break-outside-loop`, `continue-outside-loop`.
- `return-value`, `return-void`, `return-no-value`, `fell-off-end`,
  `return-mismatch`: a call's value, a void return, a missing return from a
  non-void function, a body that falls off its end, and a pointer returned
  where an integer is declared.

Special rows:

- `extern-errno`: a `strlen` call dispatched through `externStep` with an
  oracle that answers only when the world's errno is zero and returns the world
  carrying `EACCES`; the row asserts the returned value and that the errno cell
  at `errnoCellBlock` reads `EACCES`'s code.
- `foreign-pointer`: an indirect call through a library designator, which is
  outside the link table, faults `invalidPointer`.
- `function-pointer`: an indirect call through an in-closure function's address
  taken from `funcRefsOf`, whose result is stored and read back.
- `variadic-call`: a variadic project function's extra arguments. The IR has no
  `va_arg` node — the checker refuses `CabsEva_arg` and `CabsEva_start` — so a
  variadic body cannot read them; the row witnesses the binding instead
  (`Frame.variadic` and the fixed parameter's slot).

Initialisation rows: `init <unit>: globals=<n> strings=<m>` for each of the
closure's eighteen units, plus the program-level counts. A unit's counts are
asserted, not merely printed: its globals are its file-scope object
definitions, and its strings are its interned literals deduplicated by
content. `nss` is imported from a `shim-nss.sh` output directory (`--nss`);
without it the row is `FAIL init nss: missing dump`, never skipped.

Run from the repository root:

  lake env lean --run tests/newuidmap/refinement/admission/ExecRun.lean \
    --dumps DIR --source DIR --build DIR [--nss DIR]

Every row prints `PASS witness <construct>` / `FAIL witness <construct>:
<detail>`, then `PASS init <unit>: globals=<n> strings=<m>` / `FAIL init
<unit>: <detail>`. The run ends `N passed, M failed` and exits 0 when every
row passed, 1 when a row failed, 2 on a usage or setup error.
-/
import Sealean.C.Source.Admission.Check
import Sealean.C.Source.Admission.Init
import Sealean.C.Frontend.ClangImport

namespace RefinementExecRun

open Sealean Sealean.C.Obj Sealean.C.Source.Admission

/-! ## The hand-built program -/

/-- The unit spelling the hand-built fixtures use. -/
def execUnit : String := "w"

/-- `int add(int a, int b) { return a + b; }`. -/
def addFunc : TFunc :=
  { name := "add", ret := .i32, params := [("a", .i32), ("b", .i32)]
    variadic := false
    body := .return (some (.binary .add (.ident "a" .local .i32)
      (.ident "b" .local .i32) .i32))
    static := false }

/-- `int vf(int a, ...) { return a; }`. -/
def vfFunc : TFunc :=
  { name := "vf", ret := .i32, params := [("a", .i32)], variadic := true
    body := .return (some (.ident "a" .local .i32)), static := false }

/-- The hand-built unit: `add`, `vf`, and the literal `"hi"` at index 0. -/
def unitW : TypedUnit :=
  { unit := execUnit
    funcs := [addFunc, vfFunc]
    globals := []
    decls := []
    typedefs := []
    records := []
    enums := []
    strings := [[104, 105]]
    exprCounts := []
    stmtCounts := [] }

/-- The hand-built program. -/
def execCtx : ExecCtx := ExecCtx.ofUnits [unitW]

/-- An oracle with no answer: the statement rows dispatch no extern call. -/
def noOracle (_w : Sealean.Extern.World) (_name : String) (_vs : List Val) :
    Option (Sealean.Extern.World × Val) :=
  none

/-- The statement fuel: far above any fixture's instruction and node count. -/
def stmtFuel : Nat := 1000

/-! ## Fixture state -/

/-- The bytes a scratch frame block reserves. -/
def frameBytes : Nat := 512

/-- The empty state with the errno cell reserved, running as `w`. -/
def baseState : Except String WState :=
  match errnoState with
  | .ok st => .ok { st with unit := some execUnit }
  | .error f => .error s!"errnoState: {repr f}"

/-- Push a fresh frame block holding the given locals. -/
def withFrame (st : WState) (locals : List (String × LocalVal)) : WState × Block :=
  let r := Mem.alloc st.obj.mem frameBytes
  let st1 := st.setObj { st.obj with mem := r.1 }
  ({ st1 with
      frames :=
        [{ func := "main", unit := execUnit, block := r.2, retSlot := 0, retTy := .i32
           locals, variadic := [], scopes := [], cursor := 0 }] }, r.2)

/-- The object type of a 32-bit store. -/
def otyI32 : OTy := .i32

/-- The object type of a pointer store. -/
def otyPtr : OTy := .ptr .void

/-- Store a value at a reference of the fixture's object type. -/
def storeAt (st : WState) (b : Block) (o : Offset) (t : OTy) (v : Val) :
    Except String WState :=
  match storeScalar st.obj { block := b, off := o } t v with
  | .ok obj => .ok (st.setObj obj)
  | .error f => .error s!"store at ({b},{o}): {repr f}"

/-- Load a value at a reference of the given object type. -/
def loadAt (st : WState) (b : Block) (o : Offset) (t : OTy) : Except String Val :=
  match loadScalar st.obj { block := b, off := o } t with
  | .ok v => .ok v
  | .error f => .error s!"load at ({b},{o}): {repr f}"

/-- The concrete byte at a cell. -/
def byteAt (st : WState) (b : Block) (o : Offset) : Except String Nat :=
  match st.obj.mem.cell? b o with
  | some (.byte x) => .ok x.toNat
  | some _ => .error s!"cell ({b},{o}) is not a concrete byte"
  | none => .error s!"no cell ({b},{o})"

/-- Assert an observed value. -/
def expectEq [BEq α] [Repr α] (label : String) (got want : α) : Except String Unit :=
  if got == want then .ok () else .error s!"{label}: got {repr got}, expected {repr want}"

/-- Assert a fault. -/
def expectFault (label : String) (got : Except Fault α) (want : Fault) :
    Except String Unit :=
  match got with
  | .error f => expectEq label f want
  | .ok _ => .error s!"{label}: no fault, expected {repr want}"

/-- Assert a normal flow. -/
def expectNormal (label : String) (fl : Flow) : Except String Unit :=
  match fl with
  | .normal => .ok ()
  | .ret v => .error s!"{label}: flow return {repr v}, expected normal"

/-- Execute a statement as its own program: compile it, run it, and report its
final flow. -/
def execOne (s : TStmt) (st : WState) : Except Fault (WState × Flow) :=
  match execStmt execCtx noOracle stmtFuel s st with
  | .error f => .error f
  | .ok (st', fl, _) => .ok (st', fl)

/-- Run a statement on a fresh frame and check the resulting state. -/
def stmtRow (s : TStmt) (locals : List (String × LocalVal))
    (check : WState → Block → Except String Unit) : Except String Unit := do
  let st ← baseState
  let (st0, fb) := withFrame st locals
  match execOne s st0 with
  | .error f => throw s!"fault {repr f}"
  | .ok (st1, fl) => do
      expectNormal "flow" fl
      check st1 fb

/-- Run a statement on a fresh frame with no locals and no further check. -/
def flowRow (s : TStmt) : Except String Unit := stmtRow s [] (fun _ _ => .ok ())

/-! ## Statement constructors -/

/-- An `int` literal. -/
def i32c (n : Int) : TExpr := .intConst n .i32

/-- A local variable's value. -/
def locE (n : String) (t : CTy := .i32) : TExpr := .ident n .local t

/-- An `int`-typed binary operation. -/
def binE (op : TBOp) (a b : TExpr) : TExpr := .binary op a b .i32

/-- `name op rhs;`. -/
def asg (n : String) (op : TAssignOp) (rhs : TExpr) : TStmt :=
  .expr (.assign op (.ident n .local .i32) rhs .i32)

/-- `int name = v;`. -/
def dI32 (n : String) (v : Int) : TStmt :=
  .decl [(n, .i32, some (.expr (i32c v)))]

/-- A labelled case body. -/
def swCase (v : Int) (body : List TStmt) : TStmt := .case v (.block body)

/-- The switch's default body. -/
def swDefault (body : List TStmt) : TStmt := .default (.block body)

/-! ## Rows: declarations and expression statements -/

def rowBlockDeclScalar : Except String Unit :=
  stmtRow (.block [dI32 "x" 5]) []
    (fun st fb => do expectEq "x" (← loadAt st fb 0 otyI32) (.int 5))

def rowBlockDeclArray : Except String Unit :=
  stmtRow (.block
      [.decl [("a", .array .i32 3,
        some (.list [.expr (i32c 10), .expr (i32c 20), .expr (i32c 30)]))]]) []
    (fun st fb => do
      expectEq "a[0]" (← loadAt st fb 0 otyI32) (.int 10)
      expectEq "a[1]" (← loadAt st fb 4 otyI32) (.int 20)
      expectEq "a[2]" (← loadAt st fb 8 otyI32) (.int 30))

def rowBlockDeclString : Except String Unit :=
  stmtRow (.block
      [.decl [("s", .array .i8 0,
        some (.expr (.strLit 0 (.array .i8 0))))]]) []
    (fun st fb => do
      expectEq "s[0]" (← byteAt st fb 0) 104
      expectEq "s[1]" (← byteAt st fb 1) 105
      expectEq "terminator" (← byteAt st fb 2) 0)

def rowExpr : Except String Unit := flowRow (.expr (i32c 5))

def rowNull : Except String Unit := flowRow .null

/-! ## Rows: conditional statements -/

def rowIfThen : Except String Unit :=
  stmtRow (.block [dI32 "x" 5,
      .ifThen (binE .gt (locE "x") (i32c 0))
        (asg "x" .assign (i32c 7))
        (some (asg "x" .assign (i32c 9)))]) []
    (fun st fb => do expectEq "x" (← loadAt st fb 0 otyI32) (.int 7))

def rowIfThenElse : Except String Unit :=
  stmtRow (.block [dI32 "x" 0,
      .ifThen (binE .gt (locE "x") (i32c 0))
        (asg "x" .assign (i32c 7))
        (some (asg "x" .assign (i32c 9)))]) []
    (fun st fb => do expectEq "x" (← loadAt st fb 0 otyI32) (.int 9))

def rowIfFalseNoElse : Except String Unit :=
  stmtRow (.block [dI32 "x" 0,
      .ifThen (binE .gt (locE "x") (i32c 0))
        (asg "x" .assign (i32c 7)) none]) []
    (fun st fb => do expectEq "x" (← loadAt st fb 0 otyI32) (.int 0))

/-! ## Rows: loops -/

def rowWhile : Except String Unit :=
  stmtRow (.block [dI32 "i" 0,
      .while (binE .lt (locE "i") (i32c 3))
        (.block [asg "i" .add (i32c 1)])]) []
    (fun st fb => do expectEq "i" (← loadAt st fb 0 otyI32) (.int 3))

def rowWhileZero : Except String Unit :=
  stmtRow (.block [dI32 "i" 0,
      .while (i32c 0) (.block [asg "i" .assign (i32c 5)])]) []
    (fun st fb => do expectEq "i" (← loadAt st fb 0 otyI32) (.int 0))

def rowDoWhile : Except String Unit :=
  stmtRow (.block [dI32 "i" 0,
      .doWhile (.block [asg "i" .add (i32c 1)])
        (binE .lt (locE "i") (i32c 3))]) []
    (fun st fb => do expectEq "i" (← loadAt st fb 0 otyI32) (.int 3))

/-- `continue` in a `do`-`while` runs the condition, so the loop terminates. -/
def rowDoWhileContinue : Except String Unit :=
  stmtRow (.block [dI32 "i" 0, dI32 "s" 0,
      .doWhile (.block [asg "i" .add (i32c 1),
                        .ifThen (binE .eq (locE "i") (i32c 2)) .continue none,
                        asg "s" .add (locE "i")])
        (binE .lt (locE "i") (i32c 4))]) []
    (fun st fb => do
      expectEq "i" (← loadAt st fb 0 otyI32) (.int 4)
      expectEq "s" (← loadAt st fb 4 otyI32) (.int 8))

def rowFor : Except String Unit :=
  stmtRow (.block [dI32 "s" 0,
      .forLoop (some (dI32 "i" 0))
        (some (binE .lt (locE "i") (i32c 5)))
        (some (.assign .add (locE "i") (i32c 1) .i32))
        (.block [asg "s" .add (locE "i")])]) []
    (fun st fb => do expectEq "s" (← loadAt st fb 0 otyI32) (.int 10))

def rowForContinue : Except String Unit :=
  stmtRow (.block [dI32 "s" 0,
      .forLoop (some (dI32 "i" 0))
        (some (binE .lt (locE "i") (i32c 5)))
        (some (.assign .add (locE "i") (i32c 1) .i32))
        (.block [.ifThen (binE .eq (locE "i") (i32c 2)) .continue none,
                 asg "s" .add (locE "i")])]) []
    (fun st fb => do expectEq "s" (← loadAt st fb 0 otyI32) (.int 8))

def rowForBreak : Except String Unit :=
  stmtRow (.block [dI32 "s" 0,
      .forLoop (some (dI32 "i" 0))
        (some (binE .lt (locE "i") (i32c 10)))
        (some (.assign .add (locE "i") (i32c 1) .i32))
        (.block [.ifThen (binE .eq (locE "i") (i32c 3)) .break none,
                 asg "s" .add (locE "i")])]) []
    (fun st fb => do expectEq "s" (← loadAt st fb 0 otyI32) (.int 3))

def rowBreakContinue : Except String Unit :=
  stmtRow (.block [dI32 "i" 0, dI32 "s" 0,
      .while (binE .lt (locE "i") (i32c 5))
        (.block [asg "i" .add (i32c 1),
                 .ifThen (binE .eq (locE "i") (i32c 2)) .continue none,
                 .ifThen (binE .eq (locE "i") (i32c 4)) .break none,
                 asg "s" .add (locE "i")])]) []
    (fun st fb => do
      expectEq "i" (← loadAt st fb 0 otyI32) (.int 4)
      expectEq "s" (← loadAt st fb 4 otyI32) (.int 4))

/-- `break` outside a loop is refused by the compiler. -/
def rowBreakOutside : Except String Unit := do
  let st ← baseState
  let (st0, _) := withFrame st []
  expectFault "break" (execOne .break st0) .breakOutsideLoop

/-- `continue` outside a loop is refused by the compiler. -/
def rowContinueOutside : Except String Unit := do
  let st ← baseState
  let (st0, _) := withFrame st []
  expectFault "continue" (execOne .continue st0) .continueOutsideLoop

/-! ## Rows: switch -/

def rowSwitchCase : Except String Unit :=
  stmtRow (.block [dI32 "x" 1, dI32 "y" 0,
      .switch (locE "x") (.block
        [ swCase 1 [asg "y" .assign (i32c 10), .break]
        , swCase 2 [asg "y" .assign (i32c 20), .break]
        , swDefault [asg "y" .assign (i32c 30)] ])]) []
    (fun st fb => do expectEq "y" (← loadAt st fb 4 otyI32) (.int 10))

def rowSwitchDefault : Except String Unit :=
  stmtRow (.block [dI32 "x" 9, dI32 "y" 0,
      .switch (locE "x") (.block
        [ swCase 1 [asg "y" .assign (i32c 10), .break]
        , swCase 2 [asg "y" .assign (i32c 20), .break]
        , swDefault [asg "y" .assign (i32c 30)] ])]) []
    (fun st fb => do expectEq "y" (← loadAt st fb 4 otyI32) (.int 30))

def rowSwitchFallthrough : Except String Unit :=
  stmtRow (.block [dI32 "x" 1, dI32 "y" 0,
      .switch (locE "x") (.block
        [ swCase 1 [asg "y" .assign (i32c 10)]
        , swCase 2 [asg "y" .add (i32c 1), .break] ])]) []
    (fun st fb => do expectEq "y" (← loadAt st fb 4 otyI32) (.int 11))

def rowSwitchNoMatch : Except String Unit :=
  stmtRow (.block [dI32 "x" 9, dI32 "y" 0,
      .switch (locE "x") (.block
        [ swCase 1 [asg "y" .assign (i32c 10), .break]
        , swCase 2 [asg "y" .assign (i32c 20), .break] ])]) []
    (fun st fb => do expectEq "y" (← loadAt st fb 4 otyI32) (.int 0))

/-! ## Rows: labels and goto -/

def forwardGotoStmt (labelBody : TStmt) : TStmt :=
  .block [dI32 "y" 0, .goto "skip", dI32 "x" 5, .label "skip" labelBody]

def rowLabelForward : Except String Unit :=
  stmtRow (forwardGotoStmt (asg "y" .assign (i32c 1))) []
    (fun st fb => do expectEq "y" (← loadAt st fb 0 otyI32) (.int 1))

/-- The declaration a forward `goto` jumps over is never bound. -/
def rowLabelForwardSkipsDecl : Except String Unit := do
  let st ← baseState
  let (st0, _) := withFrame st []
  expectFault "x"
    (execOne (forwardGotoStmt (.expr (locE "x"))) st0) .unboundVariable

def rowGotoBackward : Except String Unit :=
  stmtRow (.block [dI32 "i" 0,
      .label "loop" (.block
        [ asg "i" .add (i32c 1)
        , .ifThen (binE .lt (locE "i") (i32c 3)) (.goto "loop") none ])]) []
    (fun st fb => do expectEq "i" (← loadAt st fb 0 otyI32) (.int 3))

/-- A jump out of a nested block, followed by `tail`. -/
def gotoOutStmt (tail : List TStmt) : TStmt :=
  .block ([dI32 "x" 0,
    .block [dI32 "y" 5, .goto "out"],
    .label "out" (asg "x" .assign (i32c 1))] ++ tail)

def rowGotoOut : Except String Unit :=
  stmtRow (gotoOutStmt []) []
    (fun st fb => do expectEq "x" (← loadAt st fb 0 otyI32) (.int 1))

/-- Jumping out of the nested block pops its binding, so `y` is unbound at the
label. -/
def rowGotoOutScopePop : Except String Unit := do
  let st ← baseState
  let (st0, _) := withFrame st []
  expectFault "y"
    (execOne (gotoOutStmt [.expr (locE "y")]) st0) .unboundVariable

/-! ## Rows: return -/

/-- A function with no parameters, with a link-table address. -/
def retFunc (name : String) (ret : CTy) (body : TStmt) : FuncRef :=
  { name, unit := execUnit, ret, params := [], variadic := false, body
    static := false, addr := .ptr funcBlockBase 0 }

/-- Run a definition with no arguments and assert its value. -/
def returnRow (ret : CTy) (body : TStmt) (want : Val) : Except String Unit := do
  let st ← baseState
  let f := retFunc "f" ret body
  match runDef execCtx noOracle 800 f [] st with
  | .error f => throw s!"fault {repr f}"
  | .ok (_, v) => expectEq "value" v want

def rowReturnValue : Except String Unit :=
  returnRow .i32 (.return (some (i32c 42))) (.int 42)

def rowReturnVoid : Except String Unit :=
  returnRow .void (.return none) .undef

/-- A non-void function reached by `return;` fell off its end. -/
def rowReturnNoValue : Except String Unit := do
  let st ← baseState
  let f := retFunc "f" .i32 (.return none)
  expectFault "return"
    (runDef execCtx noOracle 800 f [] st) .fellOffEnd

/-- A non-void function whose body ends without a return fell off its end. -/
def rowFellOffEnd : Except String Unit := do
  let st ← baseState
  let f := retFunc "f" .i32 .null
  expectFault "body"
    (runDef execCtx noOracle 800 f [] st) .fellOffEnd

/-- A pointer returned where the function declares an integer is refused by the
return conversion. -/
def rowReturnMismatch : Except String Unit := do
  let st ← baseState
  let (st0, fb) := withFrame st []
  let st1 ← storeAt st0 fb 0 otyI32 (.int 1)
  let st2 := { st1 with
    globals := [{ name := "g", unit := execUnit, ty := .i32, static := false
                  block := fb, off := 0 }] }
  let f := retFunc "f" .i32
    (.return (some (.unary .address (.ident "g" .global .i32) (.ptr .i32))))
  expectFault "value"
    (runDef execCtx noOracle 800 f [] st2) .invalidCast

/-! ## Special rows -/

/-- The extern row's oracle: it answers `strlen` only when the world it is
given carries no errno, and returns the world carrying `EACCES`. -/
def errnoOracle (w : Sealean.Extern.World) (name : String) (_vs : List Val) :
    Option (Sealean.Extern.World × Val) :=
  if name = "strlen" && w.errno = none then
    some ({ w with errno := some .eacces }, .int 5)
  else none

def rowExternErrno : Except String Unit := do
  let st ← baseState
  match externStep errnoOracle st "strlen" [.ptr errnoCellBlock 0] with
  | .error f => throw s!"fault {repr f}"
  | .ok (st', v) => do
      -- The value is the oracle's, and the errno cell reads the code of the
      -- errno the oracle's world carried.
      expectEq "value" v (.int 5)
      match readErrno st'.obj.mem with
      | .error f => throw s!"readErrno: {repr f}"
      | .ok e => expectEq "errno" e (some .eacces)
      expectEq "cell" (← loadAt st' errnoCellBlock 0 otyI32)
        (.int (Sealean.Extern.Errno.number .eacces))

/-- `int (void)` — the library designator's type in the foreign-pointer row. -/
def voidFnTy : CTy := .func .i32 [] false

def rowForeignPointer : Except String Unit := do
  let st ← baseState
  let (st0, fb) := withFrame st [("fp", { off := 0, ty := .ptr voidFnTy })]
  let st1 ← storeAt st0 fb 0 otyPtr (.ptr libFuncBlockBase 0)
  expectFault "callee"
    (execOne (.expr (.call (.ident "fp" .local (.ptr voidFnTy)) [] .indirect .i32))
      st1)
    .invalidPointer

/-- `add`'s function type. -/
def addTy : CTy := .func .i32 [.i32, .i32] false

def rowFunctionPointer : Except String Unit := do
  let st ← baseState
  let (st0, fb) := withFrame st
    [("fp", { off := 0, ty := .ptr addTy }), ("r", { off := 8, ty := .i32 })]
  -- The address is the one the link tables build from the unit.
  match (funcRefsOf [unitW]).find? (fun f => f.name = "add") with
  | none => throw "add is not in the function address table"
  | some f => do
      let st1 ← storeAt st0 fb 0 otyPtr f.addr
      match execOne (.expr (.assign .assign (locE "r")
          (.call (.ident "fp" .local (.ptr addTy)) [i32c 40, i32c 2] .indirect .i32)
          .i32)) st1 with
      | .error fl => throw s!"fault {repr fl}"
      | .ok (st2, fl) => do
          expectNormal "flow" fl
          expectEq "result" (← loadAt st2 fb 8 otyI32) (.int 42)

/-- A variadic project function receives its extra arguments in
`Frame.variadic`; its fixed parameter is bound in the frame block. A variadic
body cannot read the extra arguments: the IR has no `va_arg` node. -/
def rowVariadicCall : Except String Unit := do
  let st ← baseState
  let (st0, _) := withFrame st []
  match execCtx.funcTable.find? (fun f => f.name = "vf") with
  | none => throw "vf is not in the link table"
  | some f => do
      match runDef execCtx noOracle 800 f [.int 5, .int 7] st0 with
      | .error fl => throw s!"runDef fault {repr fl}"
      | .ok (_, v) => expectEq "fixed parameter" v (.int 5)
      match openFrame execCtx f [.int 5, .int 7] st0 with
      | .error fl => throw s!"openFrame fault {repr fl}"
      | .ok (st1, frame) => do
          expectEq "variadic" frame.variadic [.int 7]
          -- `retReserve .i32` is eight bytes, so `a`'s slot is at offset 8.
          expectEq "a" (← loadAt st1 frame.block 8 otyI32) (.int 5)

/-! ## Command line -/

structure Options where
  dumps : Option String := none
  source : Option String := none
  build : Option String := none
  nss : Option String := none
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
  | a :: _ => throw s!"unexpected argument: {a}"

def usage : String :=
  "usage: ExecRun --dumps DIR --source DIR --build DIR [--nss DIR]"

/-- The printed position of an importer refusal. -/
def importPos (p : Sealean.C.Frontend.ClangAst.Pos) : String :=
  s!"{p.file}:{p.line}:{p.col}"

/-- The printed position of a checker refusal. -/
def reportLoc (l : CerbLocation.Loc) : String := fmtLoc l

def readFileOr (p : String) : IO (Except String String) := do
  try
    let t ← IO.FS.readFile p
    pure (.ok t)
  catch e =>
    pure (.error s!"{p}: {e}")

/-- The `kind = tu` subjects of the pinned closure table. -/
def parseClosureUnits (text : String) : List String :=
  (text.splitOn "\n").filterMap (fun line =>
    match line.splitOn "\t" with
    | "tu" :: subject :: _ => if subject = "" then none else some subject
    | _ => none)

/-- A unit's AST and record-layout dump paths. `nss` comes from the shim's
output directory, because the unshimmed preprocessing lowers its atomic
operations to builtins the importer refuses. -/
def dumpPaths (dumps : String) (nss : Option String) (u : String) :
    Except String (String × String) :=
  match u with
  | "nss" =>
      match nss with
      | none => .error "missing dump"
      | some d => .ok (s!"{d}/nss.ast.txt", s!"{d}/nss.layout.txt")
  | _ => .ok (s!"{dumps}/ast/{u}.ast.txt", s!"{dumps}/layout/{u}.layout.txt")

/-! ## The run -/

/-- One named row. -/
structure Row where
  name : String
  run : Except String Unit

def witnessRows : List Row :=
  [ ⟨"block-decl-scalar", rowBlockDeclScalar⟩
  , ⟨"block-decl-array", rowBlockDeclArray⟩
  , ⟨"block-decl-string", rowBlockDeclString⟩
  , ⟨"expr", rowExpr⟩
  , ⟨"null", rowNull⟩
  , ⟨"if-then", rowIfThen⟩
  , ⟨"if-then-else", rowIfThenElse⟩
  , ⟨"if-false-no-else", rowIfFalseNoElse⟩
  , ⟨"while", rowWhile⟩
  , ⟨"while-zero", rowWhileZero⟩
  , ⟨"do-while", rowDoWhile⟩
  , ⟨"do-while-continue", rowDoWhileContinue⟩
  , ⟨"for", rowFor⟩
  , ⟨"for-continue", rowForContinue⟩
  , ⟨"for-break", rowForBreak⟩
  , ⟨"break-continue", rowBreakContinue⟩
  , ⟨"break-outside-loop", rowBreakOutside⟩
  , ⟨"continue-outside-loop", rowContinueOutside⟩
  , ⟨"switch-case", rowSwitchCase⟩
  , ⟨"switch-default", rowSwitchDefault⟩
  , ⟨"switch-fallthrough", rowSwitchFallthrough⟩
  , ⟨"switch-no-match", rowSwitchNoMatch⟩
  , ⟨"label-forward", rowLabelForward⟩
  , ⟨"label-forward-skips-decl", rowLabelForwardSkipsDecl⟩
  , ⟨"goto-backward", rowGotoBackward⟩
  , ⟨"goto-out", rowGotoOut⟩
  , ⟨"goto-out-scope-pop", rowGotoOutScopePop⟩
  , ⟨"return-value", rowReturnValue⟩
  , ⟨"return-void", rowReturnVoid⟩
  , ⟨"return-no-value", rowReturnNoValue⟩
  , ⟨"fell-off-end", rowFellOffEnd⟩
  , ⟨"return-mismatch", rowReturnMismatch⟩
  , ⟨"extern-errno", rowExternErrno⟩
  , ⟨"foreign-pointer", rowForeignPointer⟩
  , ⟨"function-pointer", rowFunctionPointer⟩
  , ⟨"variadic-call", rowVariadicCall⟩ ]

/-- Report one row and count it. -/
def report (kind : String) (name : String) (r : Except String Unit) :
    IO Bool := do
  match r with
  | .ok () =>
      IO.println s!"PASS {kind} {name}"
      pure true
  | .error detail =>
      IO.println s!"FAIL {kind} {name}: {detail}"
      pure false

end RefinementExecRun

open RefinementExecRun Sealean Sealean.C.Obj Sealean.C.Source.Admission in
def main (args : List String) : IO UInt32 := do
  let opts ←
    match parseOptions args with
    | .ok o => pure o
    | .error e =>
        IO.eprintln s!"{e}\n{usage}"
        IO.Process.exit 2
  let dumps ←
    match opts.dumps with
    | some v => pure v
    | none => IO.eprintln s!"missing --dumps\n{usage}"; IO.Process.exit 2
  let source ←
    match opts.source with
    | some v => pure v
    | none => IO.eprintln s!"missing --source\n{usage}"; IO.Process.exit 2
  let build ←
    match opts.build with
    | some v => pure v
    | none => IO.eprintln s!"missing --build\n{usage}"; IO.Process.exit 2
  let mut passed := 0
  let mut failed := 0
  for row in witnessRows do
    if ← report "witness" row.name row.run then passed := passed + 1
    else failed := failed + 1
  -- The pinned closure's units.
  let closureText ← match (← readFileOr "c/newuidmap/admission/closure.tsv") with
    | .ok t => pure t
    | .error e => IO.eprintln s!"setup: {e}"; IO.Process.exit 2
  let units := parseClosureUnits closureText
  if units.length ≠ 18 then
    IO.eprintln s!"setup: c/newuidmap/admission/closure.tsv has {units.length} tu rows, expected 18"
    IO.Process.exit 2
  let roots : Sealean.C.Frontend.ClangImport.Roots := { source, build }
  -- Import every unit first, so the program table covers the whole closure.
  let mut imported : List (String × translation_unit) := []
  let mut unitErrors : List (String × String) := []
  for u in units do
    match dumpPaths dumps opts.nss u with
    | .error msg => unitErrors := unitErrors ++ [(u, msg)]
    | .ok (astPath, layoutPath) =>
        match (← readFileOr astPath), (← readFileOr layoutPath) with
        | .ok astText, .ok unitLayout =>
            match Sealean.C.Frontend.ClangImport.importUnit roots astText unitLayout with
            | .ok tu => imported := imported ++ [(u, tu)]
            | .error e =>
                unitErrors := unitErrors ++
                  [(u, s!"{e.construct} at {importPos e.position}: {e.message}")]
        | .error e1, _ => unitErrors := unitErrors ++ [(u, e1)]
        | _, .error e2 => unitErrors := unitErrors ++ [(u, e2)]
  match buildProgramCtx imported with
  | .error e =>
      if ← report "init" "program"
          (.error s!"{e.construct} at {reportLoc e.loc}: {e.reason}") then
        passed := passed + 1 else failed := failed + 1
      for u in units do
        let detail := match unitErrors.find? (fun p => p.1 = u) with
          | some p => p.2
          | none => "no program context"
        if ← report "init" u (.error detail) then passed := passed + 1
        else failed := failed + 1
  | .ok prog =>
      -- Type every imported unit against the whole-program table.
      let mut typed : List TypedUnit := []
      for (u, tu) in imported do
        match checkTranslationUnit prog u tu with
        | .ok t => typed := typed ++ [t]
        | .error e =>
            unitErrors := unitErrors ++
              [(u, s!"{e.construct} at {reportLoc e.loc}: {e.reason}")]
      let ctx := ExecCtx.ofUnits typed
      -- The program-level initialisation, with its counts checked against the
      -- definitions and the interned literals the units carry.
      let wantGlobals := ctx.globalDecls.length
      let wantStrings := ((typed.flatMap (fun t => t.strings)).eraseDups).length
      let programRow : Except String Unit :=
        match initializeProgram ctx with
        | .error f => .error s!"fault {repr f}"
        | .ok res => do
            expectEq "globals" res.globals wantGlobals
            expectEq "strings" res.strings wantStrings
      if ← report "init" "program" programRow then passed := passed + 1
      else failed := failed + 1
      -- Each unit's own initialisation, with its counts checked against the
      -- definitions and interned literals the unit carries.
      for u in units do
        let row : Except String (Nat × Nat) := do
          match unitErrors.find? (fun p => p.1 = u) with
          | some p => throw p.2
          | none =>
              match typed.find? (fun t => t.unit = u) with
              | none => throw "no typed unit"
              | some t =>
                  match initializeUnit ctx u with
                  | .error f => throw s!"fault {repr f}"
                  | .ok res => do
                      expectEq "globals" res.globals t.globals.length
                      expectEq "strings" res.strings t.strings.eraseDups.length
                      pure (res.globals, res.strings)
        match row with
        | .ok (g, s) =>
            IO.println s!"PASS init {u}: globals={g} strings={s}"
            passed := passed + 1
        | .error detail =>
            IO.println s!"FAIL init {u}: {detail}"
            failed := failed + 1
  IO.println s!"{passed} passed, {failed} failed"
  return if failed = 0 then 0 else 1
