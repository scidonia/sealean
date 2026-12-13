/-
Expression-evaluation witnesses for the whole-program executor.

Each row builds a small state by hand — the errno cell from `errnoState`, a
frame block of locals, one allocated object per pointer-bearing row — and
evaluates one typed expression against it. The row asserts the exact value and,
where the expression has an effect, the exact bytes the effect left behind; a
row that only reported "no fault" would not distinguish a wrong rule from a
right one.

Rows:

- `ident-local`, `ident-global`, `ident-enum`: a local slot, a file-scope
  object and an enumerator constant.
- `intConst`, `intConst-negative`, `strLit`: a literal, a unary minus over one
  (whose canonical word is `2^32 - 7` and whose interpretation is `-7`), and a
  string literal's interned address with its bytes.
- `unary-address`, `unary-indirection`, `unary-plus`, `unary-minus`,
  `unary-not`, `unary-bnot`.
- `postIncr`, `postDecr`: the old value returned and the new value stored.
- `binary-add` … `binary-bor`: arithmetic, shifts and bitwise operators.
- `binary-lt` … `binary-ne`: comparisons.
- `binary-and`, `binary-or`: short-circuit, with the operand that must not be
  evaluated an unbound identifier, and the control that it is reached when the
  left operand does not decide the result.
- `assign-plain`, `assign-add`, `assign-shl`, `assign-band`: the returned value
  and the stored result.
- `cast`, `sizeofType`, `sizeofExpr`: `sizeof` evaluates its result from the
  operand type; `sizeofExpr`'s operand expression is never evaluated.
- `cond`, `condGNU`, `comma`: only the selected arm runs, and `c ?: b`
  evaluates `c` once.
- `generic`: the already-selected `_Generic` arm.
- `subscript-array`, `subscript-pointer`: indexing an array object and a
  pointer value.
- `member`, `memberPtr`: a system record's `pw_uid` at the pinned offset, and a
  project record's member through a record object and through a pointer.
- `compound`: a compound literal's fresh address and its initialised members.
- `stmtExpr-value`, `stmtExpr-void`: a GNU statement expression's last
  expression-statement value, and a body that falls off its end.
- `call-direct`, `call-indirect`, `call-foreign`: a call through the executor's
  hooks and `runDef`, a function-pointer call inside the link table, and an
  indirect call through a library designator, which must fault
  `invalidPointer`.

Run from the repository root:

  lake env lean --run tests/newuidmap/refinement/admission/EvalRun.lean

Every row prints `PASS witness <construct>`, or `FAIL witness <construct>:
<detail>`. The run ends `N passed, M failed` and exits 0 when every row passed,
1 when a row failed, 2 on a usage error.
-/
import Sealean.C.Source.Admission.Init

namespace RefinementEvalRun

open Sealean Sealean.C.Obj Sealean.C.Source.Admission

/-! ## The hand-built program -/

/-- The unit spelling the hand-built fixtures use. -/
def evalUnit : String := "w"

/-- `int add(int a, int b) { return a + b; }`. -/
def addFunc : TFunc :=
  { name := "add", ret := .i32, params := [("a", .i32), ("b", .i32)]
    variadic := false
    body := .return (some (.binary .add (.ident "a" .local .i32)
      (.ident "b" .local .i32) .i32))
    static := false }

/-- The hand-built program: one unit with `add`, one enumerator and the
literal `"hi"` at index 0. -/
def evalCtx : ExecCtx :=
  ExecCtx.ofUnits
    [ { unit := evalUnit
        funcs := [addFunc]
        globals := []
        decls := []
        typedefs := []
        records := []
        enums := [{ tag := "answer", base := .i32, constants := [("ANSWER", 42)] }]
        strings := [[104, 105]]
        exprCounts := []
        stmtCounts := [] } ]

/-- An expression oracle with no answer: no row here dispatches an extern
call. -/
def noOracle (_w : Sealean.Extern.World) (_name : String) (_vs : List Val) :
    Option (Sealean.Extern.World × Val) :=
  none

/-- The expression fuel: far above any fixture's node count. -/
def evalFuel : Nat := 500

/-! ## Fixture state -/

/-- The bytes a scratch frame block reserves. -/
def frameBytes : Nat := 512

/-- The empty state with the errno cell reserved, running as `w`. -/
def baseState : Except String WState :=
  match errnoState with
  | .ok st => .ok { st with unit := some evalUnit }
  | .error f => .error s!"errnoState: {repr f}"

/-- Push a fresh frame block holding the given locals. -/
def withFrame (st : WState) (locals : List (String × LocalVal)) : WState × Block :=
  let r := Mem.alloc st.obj.mem frameBytes
  let st1 := st.setObj { st.obj with mem := r.1 }
  ({ st1 with
      frames :=
        [{ func := "w", unit := evalUnit, block := r.2, retSlot := 0, retTy := .i32
           locals, variadic := [], scopes := [], cursor := 0 }] }, r.2)

/-- The object type of a 32-bit store. -/
def otyI32 : OTy := .i32

/-- The object type of a 32-bit unsigned store. -/
def otyU32 : OTy := .u32

/-- The object type of a 64-bit unsigned store. -/
def otyU64 : OTy := .u64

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

/-- Evaluate an expression, requiring a normal flow and a value. -/
def evalE (e : TExpr) (st : WState) : Except Fault (WState × Val) :=
  match evalExpr evalCtx (machineHooks (machineAt evalCtx noOracle evalFuel))
      evalFuel e st with
  | .ok (st', .normal, some v) => .ok (st', v)
  | .ok (_, _, _) => .error .undefinedValue
  | .error f => .error f

/-- Evaluate a value-producing expression and assert its value. -/
def valueRow (e : TExpr) (st : WState) (want : Val) : Except String Unit := do
  match evalE e st with
  | .error f => throw s!"fault {repr f}"
  | .ok (_, v) => expectEq "value" v want

/-- The type of `add`. -/
def addTy : CTy := .func .i32 [.i32, .i32] false

/-- The pointer type of a local holding `&add`. -/
def addPtrTy : CTy := .ptr addTy

/-! ## Rows: identifiers and literals -/

def rowIdentLocal : Except String Unit := do
  let st ← baseState
  let (st0, fb) := withFrame st [("x", { off := 0, ty := .i32 })]
  let st1 ← storeAt st0 fb 0 otyI32 (.int 42)
  valueRow (.ident "x" .local .i32) st1 (.int 42)

def rowIdentGlobal : Except String Unit := do
  let st ← baseState
  let (st0, fb) := withFrame st []
  let st1 ← storeAt st0 fb 0 otyI32 (.int 7)
  let st2 := { st1 with
    globals := [{ name := "g", unit := evalUnit, ty := .i32, static := false
                  block := fb, off := 0 }] }
  valueRow (.ident "g" .global .i32) st2 (.int 7)

def rowIdentEnum : Except String Unit := do
  let st ← baseState
  let (st0, _) := withFrame st []
  valueRow (.ident "ANSWER" .enumConst .i32) st0 (.int 42)

def rowIntConst : Except String Unit := do
  let st ← baseState
  let (st0, _) := withFrame st []
  valueRow (.intConst 5 .i32) st0 (.int 5)

def rowIntConstNegative : Except String Unit := do
  let st ← baseState
  let (st0, _) := withFrame st []
  match evalE (.unary .minus (.intConst 7 .i32) .i32) st0 with
  | .error f => throw s!"fault {repr f}"
  | .ok (_, v) => do
      expectEq "value" v (.int 4294967289)
      expectEq "interpretation" (CTy.interpret .i32 4294967289) (-7)

def rowStrLit : Except String Unit := do
  let st ← baseState
  let (st0, _) := withFrame st []
  let (st1, sb) ←
    match internString st0 [104, 105] with
    | .ok p => pure p
    | .error f => throw s!"intern: {repr f}"
  match evalE (.strLit 0 (.array .i8 3)) st1 with
  | .error f => throw s!"fault {repr f}"
  | .ok (st2, v) => do
      expectEq "address" v (.ptr sb 0)
      expectEq "byte 0" (← byteAt st2 sb 0) 104
      expectEq "byte 1" (← byteAt st2 sb 1) 105
      expectEq "terminator" (← byteAt st2 sb 2) 0

/-! ## Rows: unary operators -/

def rowUnaryAddress : Except String Unit := do
  let st ← baseState
  let (st0, fb) := withFrame st [("x", { off := 0, ty := .i32 })]
  valueRow (.unary .address (.ident "x" .local .i32) (.ptr .i32)) st0 (.ptr fb 0)

def rowUnaryIndirection : Except String Unit := do
  let st ← baseState
  let (st0, fb) := withFrame st [("x", { off := 0, ty := .i32 })]
  let st1 ← storeAt st0 fb 0 otyI32 (.int 7)
  valueRow (.unary .indirection
    (.unary .address (.ident "x" .local .i32) (.ptr .i32)) .i32) st1 (.int 7)

def rowUnaryPlus : Except String Unit := do
  let st ← baseState
  let (st0, _) := withFrame st []
  valueRow (.unary .plus (.intConst 9 .i32) .i64) st0 (.int 9)

def rowUnaryMinus : Except String Unit := do
  let st ← baseState
  let (st0, _) := withFrame st []
  valueRow (.unary .minus (.intConst 7 .i32) .i32) st0 (.int 4294967289)

def rowUnaryNot : Except String Unit := do
  let st ← baseState
  let (st0, _) := withFrame st []
  valueRow (.unary .not (.intConst 5 .i32) .i32) st0 (.int 0)
  valueRow (.unary .not (.intConst 0 .i32) .i32) st0 (.int 1)

def rowUnaryBnot : Except String Unit := do
  let st ← baseState
  let (st0, _) := withFrame st []
  valueRow (.unary .bnot (.intConst 5 .u32) .u32) st0 (.int 4294967290)

/-! ## Rows: post-increment and post-decrement -/

def rowPostIncr : Except String Unit := do
  let st ← baseState
  let (st0, fb) := withFrame st [("x", { off := 0, ty := .i32 })]
  let st1 ← storeAt st0 fb 0 otyI32 (.int 41)
  match evalE (.postIncr (.ident "x" .local .i32) .i32) st1 with
  | .error f => throw s!"fault {repr f}"
  | .ok (st2, v) => do
      expectEq "value" v (.int 41)
      expectEq "stored" (← loadAt st2 fb 0 otyI32) (.int 42)

def rowPostDecr : Except String Unit := do
  let st ← baseState
  let (st0, fb) := withFrame st [("x", { off := 0, ty := .i32 })]
  let st1 ← storeAt st0 fb 0 otyI32 (.int 41)
  match evalE (.postDecr (.ident "x" .local .i32) .i32) st1 with
  | .error f => throw s!"fault {repr f}"
  | .ok (st2, v) => do
      expectEq "value" v (.int 41)
      expectEq "stored" (← loadAt st2 fb 0 otyI32) (.int 40)

/-! ## Rows: binary operators -/

/-- Evaluate one binary operator over two integer constants and assert the
result. -/
def binaryRow (op : TBOp) (a b want : Int) : Except String Unit := do
  let st ← baseState
  let (st0, _) := withFrame st []
  valueRow (.binary op (.intConst a .i32) (.intConst b .i32) .i32) st0 (.int want)

def rowBinaryAdd : Except String Unit := binaryRow .add 40 2 42
def rowBinarySub : Except String Unit := binaryRow .sub 50 8 42
def rowBinaryMul : Except String Unit := binaryRow .mul 6 7 42
def rowBinaryDiv : Except String Unit := binaryRow .div 84 2 42
def rowBinaryMod : Except String Unit := binaryRow .mod 100 58 42
def rowBinaryShl : Except String Unit := binaryRow .shl 21 1 42
def rowBinaryShr : Except String Unit := binaryRow .shr 84 1 42
def rowBinaryBand : Except String Unit := binaryRow .band 46 43 42
def rowBinaryBxor : Except String Unit := binaryRow .bxor 47 5 42
def rowBinaryBor : Except String Unit := binaryRow .bor 40 2 42

def rowBinaryLt : Except String Unit := binaryRow .lt 1 2 1
def rowBinaryGt : Except String Unit := binaryRow .gt 2 1 1
def rowBinaryLe : Except String Unit := binaryRow .le 2 2 1
def rowBinaryGe : Except String Unit := binaryRow .ge 1 2 0
def rowBinaryEq : Except String Unit := binaryRow .eq 42 42 1
def rowBinaryNe : Except String Unit := binaryRow .ne 42 43 1

def rowBinaryAnd : Except String Unit := do
  let st ← baseState
  let (st0, _) := withFrame st []
  -- A false left operand decides the result; the right operand is never reached.
  valueRow (.binary .and (.intConst 0 .i32) (.ident "missing" .local .i32) .i32)
    st0 (.int 0)
  valueRow (.binary .and (.intConst 1 .i32) (.intConst 1 .i32) .i32) st0 (.int 1)
  -- The control: a true left operand reaches the unbound identifier.
  expectFault "right operand"
    (evalE (.binary .and (.intConst 1 .i32) (.ident "missing" .local .i32) .i32) st0)
    .unboundVariable

def rowBinaryOr : Except String Unit := do
  let st ← baseState
  let (st0, _) := withFrame st []
  valueRow (.binary .or (.intConst 1 .i32) (.ident "missing" .local .i32) .i32)
    st0 (.int 1)
  valueRow (.binary .or (.intConst 0 .i32) (.intConst 0 .i32) .i32) st0 (.int 0)
  expectFault "right operand"
    (evalE (.binary .or (.intConst 0 .i32) (.ident "missing" .local .i32) .i32) st0)
    .unboundVariable

/-! ## Rows: assignment -/

def rowAssignPlain : Except String Unit := do
  let st ← baseState
  let (st0, fb) := withFrame st [("x", { off := 0, ty := .i32 })]
  let st1 ← storeAt st0 fb 0 otyI32 (.int 3)
  match evalE (.assign .assign (.ident "x" .local .i32) (.intConst 7 .i32) .i32) st1 with
  | .error f => throw s!"fault {repr f}"
  | .ok (st2, v) => do
      expectEq "value" v (.int 7)
      expectEq "stored" (← loadAt st2 fb 0 otyI32) (.int 7)

def rowAssignAdd : Except String Unit := do
  let st ← baseState
  let (st0, fb) := withFrame st [("x", { off := 0, ty := .i32 })]
  let st1 ← storeAt st0 fb 0 otyI32 (.int 3)
  match evalE (.assign .add (.ident "x" .local .i32) (.intConst 5 .i32) .i32) st1 with
  | .error f => throw s!"fault {repr f}"
  | .ok (st2, v) => do
      expectEq "value" v (.int 8)
      expectEq "stored" (← loadAt st2 fb 0 otyI32) (.int 8)

def rowAssignShl : Except String Unit := do
  let st ← baseState
  let (st0, fb) := withFrame st [("x", { off := 0, ty := .i32 })]
  let st1 ← storeAt st0 fb 0 otyI32 (.int 3)
  match evalE (.assign .shl (.ident "x" .local .i32) (.intConst 2 .i32) .i32) st1 with
  | .error f => throw s!"fault {repr f}"
  | .ok (st2, v) => do
      expectEq "value" v (.int 12)
      expectEq "stored" (← loadAt st2 fb 0 otyI32) (.int 12)

def rowAssignBand : Except String Unit := do
  let st ← baseState
  let (st0, fb) := withFrame st [("x", { off := 0, ty := .i32 })]
  let st1 ← storeAt st0 fb 0 otyI32 (.int 11)
  match evalE (.assign .band (.ident "x" .local .i32) (.intConst 14 .i32) .i32) st1 with
  | .error f => throw s!"fault {repr f}"
  | .ok (st2, v) => do
      expectEq "value" v (.int 10)
      expectEq "stored" (← loadAt st2 fb 0 otyI32) (.int 10)

/-! ## Rows: conversions, `sizeof`, conditionals and statements -/

def rowCast : Except String Unit := do
  let st ← baseState
  let (st0, _) := withFrame st []
  valueRow (.cast .u8 (.intConst 300 .i32)) st0 (.int 44)

def rowSizeofType : Except String Unit := do
  let st ← baseState
  let (st0, _) := withFrame st []
  valueRow (.sizeofType (.array .u32 3)) st0 (.int 12)

def rowSizeofExpr : Except String Unit := do
  let st ← baseState
  let (st0, fb) := withFrame st [("x", { off := 0, ty := .i32 })]
  let st1 ← storeAt st0 fb 0 otyI32 (.int 5)
  -- The unbound operand would fault; `sizeof` never evaluates it.
  valueRow (.sizeofExpr (.ident "missing" .local .i32) (.array .i32 5)) st1 (.int 20)
  -- A side-effecting operand leaves no trace either.
  match evalE (.sizeofExpr (.postIncr (.ident "x" .local .i32) .i32) .i32) st1 with
  | .error f => throw s!"fault {repr f}"
  | .ok (st2, v) => do
      expectEq "value" v (.int 4)
      expectEq "stored" (← loadAt st2 fb 0 otyI32) (.int 5)

def rowCond : Except String Unit := do
  let st ← baseState
  let (st0, _) := withFrame st []
  valueRow (.cond (.intConst 1 .i32) (.intConst 7 .i32)
    (.ident "missing" .local .i32) .i32) st0 (.int 7)
  valueRow (.cond (.intConst 0 .i32) (.ident "missing" .local .i32)
    (.intConst 9 .i32) .i32) st0 (.int 9)

def rowCondGNU : Except String Unit := do
  let st ← baseState
  let (st0, fb) := withFrame st [("x", { off := 0, ty := .i32 })]
  let st1 ← storeAt st0 fb 0 otyI32 (.int 5)
  match evalE (.condGNU (.postIncr (.ident "x" .local .i32) .i32)
      (.intConst 99 .i32) .i32) st1 with
  | .error f => throw s!"fault {repr f}"
  | .ok (st2, v) => do
      expectEq "value" v (.int 5)
      -- One increment, not two: the condition is evaluated once.
      expectEq "stored" (← loadAt st2 fb 0 otyI32) (.int 6)

def rowComma : Except String Unit := do
  let st ← baseState
  let (st0, fb) := withFrame st [("x", { off := 0, ty := .i32 })]
  let st1 ← storeAt st0 fb 0 otyI32 (.int 0)
  match evalE (.comma (.assign .assign (.ident "x" .local .i32)
      (.intConst 5 .i32) .i32) (.intConst 42 .i32) .i32) st1 with
  | .error f => throw s!"fault {repr f}"
  | .ok (st2, v) => do
      expectEq "value" v (.int 42)
      expectEq "stored" (← loadAt st2 fb 0 otyI32) (.int 5)

def rowGeneric : Except String Unit := do
  let st ← baseState
  let (st0, _) := withFrame st []
  valueRow (.generic (.intConst 42 .i32) .i32) st0 (.int 42)

def rowStmtExprValue : Except String Unit := do
  let st ← baseState
  let (st0, _) := withFrame st []
  let body : List TStmt :=
    [ .decl [("t", .i32, some (.expr (.intConst 5 .i32)))]
    , .expr (.ident "t" .local .i32) ]
  valueRow (.stmtExpr body (some (.ident "t" .local .i32)) .i32) st0 (.int 5)

def rowStmtExprVoid : Except String Unit := do
  let st ← baseState
  let (st0, _) := withFrame st []
  let body : List TStmt := [.decl [("t", .i32, some (.expr (.intConst 5 .i32)))]]
  valueRow (.stmtExpr body none .i32) st0 .undef

/-! ## Rows: aggregate access -/

def rowSubscriptArray : Except String Unit := do
  let st ← baseState
  let (st0, fb) := withFrame st [("a", { off := 0, ty := .array .i32 4 })]
  let mut st1 := st0
  for (i, x) in [(0, 10), (1, 20), (2, 30), (3, 40)] do
    st1 ← storeAt st1 fb (i * 4) otyI32 (.int x)
  valueRow (.subscript (.ident "a" .local (.array .i32 4))
    (.intConst 2 .i32) .i32) st1 (.int 30)

def rowSubscriptPointer : Except String Unit := do
  let st ← baseState
  let (st0, fb) := withFrame st [("p", { off := 0, ty := .ptr .i32 }),
                                 ("a", { off := 8, ty := .array .i32 4 })]
  let st1 ← storeAt st0 fb 0 otyPtr (.ptr fb 8)
  let mut st2 := st1
  for (i, x) in [(0, 10), (1, 20), (2, 30), (3, 40)] do
    st2 ← storeAt st2 fb (8 + i * 4) otyI32 (.int x)
  valueRow (.subscript (.ident "p" .local (.ptr .i32)) (.intConst 1 .i32)
    .i32) st2 (.int 20)

/-- `struct passwd`'s type, as the pinned system table records it. -/
def passwdTy : CTy := .record "passwd" 48 8

/-- `struct map_range`'s type, as the pinned project table records it. -/
def mapRangeTy : CTy := .record "map_range" 24 8

/-- Allocate an object of `size` bytes and return the state and its block. -/
def allocObject (st : WState) (size : Nat) : WState × Block :=
  let r := Mem.alloc st.obj.mem size
  (st.setObj { st.obj with mem := r.1 }, r.2)

def rowMember : Except String Unit := do
  let st ← baseState
  let (st0, fb) := withFrame st
    [("pw", { off := 0, ty := .ptr passwdTy }),
     ("r", { off := 8, ty := mapRangeTy })]
  -- A 48-byte `struct passwd` and the frame's 24-byte `struct map_range`.
  let (st1, pwblk) := allocObject st0 48
  let st2 ← storeAt st1 fb 0 otyPtr (.ptr pwblk 0)
  let st3 ← storeAt st2 pwblk 16 otyU32 (.int 1000)
  let st4 ← storeAt st3 fb 24 otyU64 (.int 42)
  valueRow (.member (.ident "pw" .local (.ptr passwdTy)) "passwd" "pw_uid"
    16 none none .u32) st4 (.int 1000)
  -- The project record through the record object: its lvalue is its address.
  valueRow (.member (.ident "r" .local mapRangeTy) "map_range" "count"
    16 none none .u64) st4 (.int 42)

def rowMemberPtr : Except String Unit := do
  let st ← baseState
  let (st0, fb) := withFrame st [("p", { off := 0, ty := .ptr mapRangeTy })]
  let (st1, blk) := allocObject st0 24
  let st2 ← storeAt st1 fb 0 otyPtr (.ptr blk 0)
  let st3 ← storeAt st2 blk 16 otyU64 (.int 42)
  valueRow (.memberPtr (.ident "p" .local (.ptr mapRangeTy)) "map_range" "count"
    16 none none .u64) st3 (.int 42)

def rowCompound : Except String Unit := do
  let st ← baseState
  let (st0, _) := withFrame st []
  let fresh := st0.obj.mem.next
  let e := .compound mapRangeTy
    [ .expr (.intConst 1 .u64), .expr (.intConst 2 .u64), .expr (.intConst 3 .u64) ]
  match evalE e st0 with
  | .error f => throw s!"fault {repr f}"
  | .ok (st1, v) => do
      expectEq "address" v (.ptr fresh 0)
      expectEq "upper" (← loadAt st1 fresh 0 otyU64) (.int 1)
      expectEq "lower" (← loadAt st1 fresh 8 otyU64) (.int 2)
      expectEq "count" (← loadAt st1 fresh 16 otyU64) (.int 3)

/-! ## Rows: calls -/

def rowCallDirect : Except String Unit := do
  let st ← baseState
  let (st0, _) := withFrame st []
  let e := .call (.ident "add" .func addTy)
    [.intConst 40 .i32, .intConst 2 .i32] .direct .i32
  valueRow e st0 (.int 42)
  -- The same call through `runDef`.
  match evalCtx.funcTable.find? (fun f => f.name = "add") with
  | none => throw "add is not in the link table"
  | some f =>
      match runDef evalCtx noOracle evalFuel f [.int 40, .int 2] st0 with
      | .ok (_, v) => expectEq "runDef value" v (.int 42)
      | .error fl => throw s!"runDef fault {repr fl}"

def rowCallIndirect : Except String Unit := do
  let st ← baseState
  let (st0, fb) := withFrame st [("fp", { off := 0, ty := addPtrTy })]
  let st1 ← storeAt st0 fb 0 otyPtr (.ptr funcBlockBase 0)
  valueRow (.call (.ident "fp" .local addPtrTy)
    [.intConst 40 .i32, .intConst 2 .i32] .indirect .i32) st1 (.int 42)

def rowCallForeign : Except String Unit := do
  let st ← baseState
  let (st0, _) := withFrame st []
  expectFault "callee"
    (evalE (.call (.ident "libc" .libFunc addPtrTy) [] .indirect .i32) st0)
    .invalidPointer

/-! ## The run -/

/-- One named row. -/
structure Row where
  name : String
  run : Except String Unit

def rows : List Row :=
  [ ⟨"ident-local", rowIdentLocal⟩
  , ⟨"ident-global", rowIdentGlobal⟩
  , ⟨"ident-enum", rowIdentEnum⟩
  , ⟨"intConst", rowIntConst⟩
  , ⟨"intConst-negative", rowIntConstNegative⟩
  , ⟨"strLit", rowStrLit⟩
  , ⟨"unary-address", rowUnaryAddress⟩
  , ⟨"unary-indirection", rowUnaryIndirection⟩
  , ⟨"unary-plus", rowUnaryPlus⟩
  , ⟨"unary-minus", rowUnaryMinus⟩
  , ⟨"unary-not", rowUnaryNot⟩
  , ⟨"unary-bnot", rowUnaryBnot⟩
  , ⟨"postIncr", rowPostIncr⟩
  , ⟨"postDecr", rowPostDecr⟩
  , ⟨"binary-add", rowBinaryAdd⟩
  , ⟨"binary-sub", rowBinarySub⟩
  , ⟨"binary-mul", rowBinaryMul⟩
  , ⟨"binary-div", rowBinaryDiv⟩
  , ⟨"binary-mod", rowBinaryMod⟩
  , ⟨"binary-shl", rowBinaryShl⟩
  , ⟨"binary-shr", rowBinaryShr⟩
  , ⟨"binary-band", rowBinaryBand⟩
  , ⟨"binary-bxor", rowBinaryBxor⟩
  , ⟨"binary-bor", rowBinaryBor⟩
  , ⟨"binary-lt", rowBinaryLt⟩
  , ⟨"binary-gt", rowBinaryGt⟩
  , ⟨"binary-le", rowBinaryLe⟩
  , ⟨"binary-ge", rowBinaryGe⟩
  , ⟨"binary-eq", rowBinaryEq⟩
  , ⟨"binary-ne", rowBinaryNe⟩
  , ⟨"binary-and", rowBinaryAnd⟩
  , ⟨"binary-or", rowBinaryOr⟩
  , ⟨"assign-plain", rowAssignPlain⟩
  , ⟨"assign-add", rowAssignAdd⟩
  , ⟨"assign-shl", rowAssignShl⟩
  , ⟨"assign-band", rowAssignBand⟩
  , ⟨"cast", rowCast⟩
  , ⟨"sizeofType", rowSizeofType⟩
  , ⟨"sizeofExpr", rowSizeofExpr⟩
  , ⟨"cond", rowCond⟩
  , ⟨"condGNU", rowCondGNU⟩
  , ⟨"comma", rowComma⟩
  , ⟨"generic", rowGeneric⟩
  , ⟨"subscript-array", rowSubscriptArray⟩
  , ⟨"subscript-pointer", rowSubscriptPointer⟩
  , ⟨"member", rowMember⟩
  , ⟨"memberPtr", rowMemberPtr⟩
  , ⟨"compound", rowCompound⟩
  , ⟨"stmtExpr-value", rowStmtExprValue⟩
  , ⟨"stmtExpr-void", rowStmtExprVoid⟩
  , ⟨"call-direct", rowCallDirect⟩
  , ⟨"call-indirect", rowCallIndirect⟩
  , ⟨"call-foreign", rowCallForeign⟩ ]

/-- The usage line. -/
def usage : String :=
  "usage: EvalRun (no arguments)"

end RefinementEvalRun

open RefinementEvalRun in
def main (args : List String) : IO UInt32 := do
  if !args.isEmpty then
    IO.eprintln s!"unexpected argument: {args.head!}\n{usage}"
    IO.Process.exit 2
  let mut passed := 0
  let mut failed := 0
  for row in rows do
    match row.run with
    | .ok () =>
        IO.println s!"PASS witness {row.name}"
        passed := passed + 1
    | .error detail =>
        IO.println s!"FAIL witness {row.name}: {detail}"
        failed := failed + 1
  IO.println s!"{passed} passed, {failed} failed"
  return if failed = 0 then 0 else 1
