/-
Calls, struct field lvalues and array element addressing: the step rules live in
`Sealean.Semantics.Step` and `Sealean.Semantics.Run`, and this module pins their
observable behaviour with executable checks.

The call fixture is a `u64` callee returning `x + 1`, called from a function
with no parameters that stores the result in `y` and returns `y`. The run is a
closed arithmetic term, so it reduces by `simp` and by the kernel, which is why
it needs no `native_decide`.
-/

import Sealean.Semantics.Run
import Sealean.Contracts.Contract

namespace Sealean

open Sealean.Contracts

/-! ## Observers

`Except` has no `DecidableEq` instance and `Outcome` has none either, so the
checks compare the parts a fixture is about rather than whole results. -/

/-- Whether an evaluated expression is the expected value. -/
private def okIs (r : Except Fault Val) (v : Val) : Bool :=
  match r with
  | .ok w => w == v
  | .error _ => false

/-- Whether an evaluated expression faults as expected. -/
private def errIs (r : Except Fault Val) (f : Fault) : Bool :=
  match r with
  | .ok _ => false
  | .error g => g == f

/-- Whether an lvalue names the expected block and byte offset. -/
private def addrIs (r : Except Fault (Block × Offset)) (b : Block) (o : Offset) : Bool :=
  match r with
  | .ok p => p.1 == b && p.2 == o
  | .error _ => false

/-- Whether an lvalue address computation faults as expected. -/
private def addrFaultIs (r : Except Fault (Block × Offset)) (f : Fault) : Bool :=
  match r with
  | .ok _ => false
  | .error g => g == f

/-- Whether an outcome is a fault of the expected kind. -/
private def faultIs (o : Outcome) (f : Fault) : Bool :=
  match o with
  | .fault g => g == f
  | _ => false

/-- Whether an outcome is a return of the expected value. -/
private def retValueIs (o : Outcome) (v : Val) : Bool :=
  match o with
  | .ret w _ => w == v
  | _ => false

/-- Whether an outcome continues with a state whose local `x` holds `v`. -/
private def stepEnvIs (o : Outcome) (x : VarName) (v : Option Val) : Bool :=
  match o with
  | .step s => s.env x == v
  | _ => false

/-- Whether a finished run returns the expected value. -/
private def runRetIs (r : Option Outcome) (v : Val) : Bool :=
  match r with
  | some (.ret w _) => w == v
  | _ => false

/-- Whether an evaluated argument list is the expected value list, in order. -/
private def valsAre (r : Except Fault (List Val)) (vs : List Val) : Bool :=
  match r with
  | .ok ws => ws == vs
  | .error _ => false

/-- Whether an evaluated argument list faults as expected. -/
private def valsFaultIs (r : Except Fault (List Val)) (f : Fault) : Bool :=
  match r with
  | .ok _ => false
  | .error g => g == f

/-! ## Argument lists -/

/-- An environment binding `a` to 1 and `b` to 2. -/
def argEnv : Env := fun x => if x = "a" then some (.int 1) else
  if x = "b" then some (.int 2) else none

-- An argument list evaluates left to right and keeps that order.
#guard valsAre (evalExprs argEnv Mem.empty [.var "a" .u64, .var "b" .u64])
  [.int 1, .int 2]

-- A faulting first argument faults the whole list at that argument.
#guard valsFaultIs (evalExprs argEnv Mem.empty [.var "missing" .u64, .var "b" .u64])
  .unboundVariable

/-! ## Field and element addressing -/

/-- A 16-byte struct object at `(1, 0)`, reached through a pointer. -/
def structPtr : Expr := .const (.ptr 1 0) (.ptr (.struct "S" 16 8))

/-- The nested struct at offset 8. -/
def innerLv : LValue := .field (.deref structPtr (.struct "S" 16 8)) 8 (.struct "T" 8 4)

/-- The `u32` at offset 4 of the nested struct: the address is `(1, 12)`. -/
def fieldLv : LValue := .field innerLv 4 .u32

/-- An element of a `u32` array: index 2 of `a` at `(1, 0)` is `(1, 8)`. -/
def indexLv : LValue := .index (.const (.ptr 1 0) (.ptr .u32)) (.const (.int 2) .u32) .u32

/-- A 16-byte, wholly writable block 1 for the field and element stores. -/
def heap16 : Mem := (Mem.alloc Mem.empty 16).1

-- A field address is the base object's address plus the field offsets.
#guard addrIs (evalAddr (fun _ => none) heap16 fieldLv) 1 12

-- A field whose base is a register-local has no address.
#guard addrFaultIs
  (evalAddr (fun x => if x = "s" then some (.int 1) else none) Mem.empty
    (.field (.local "s") 4 .u32))
  .addressOfLocal

-- An element address is the base plus the index scaled by the element size.
#guard addrIs (evalAddr (fun _ => none) heap16 indexLv) 1 8

-- A typed store through a struct field loads back through the same lvalue.
#guard okIs
  (match storeLValue (fun _ => none) heap16 fieldLv (.int 7) with
   | .ok m' => evalExpr (fun _ => none) m' (.deref (.addrOf fieldLv) .u32)
   | .error f => .error f)
  (.int 7)

-- A typed store through an array element loads back through the same lvalue.
#guard okIs
  (match storeLValue (fun _ => none) heap16 indexLv (.int 9) with
   | .ok m' => evalExpr (fun _ => none) m' (.deref (.addrOf indexLv) .u32)
   | .error f => .error f)
  (.int 9)

/-! ## Frames and returns -/

/-- A caller's locals: `r` holds 1, `s` holds 2, every other name is unbound.
`r` and `s` are bound so that a frame's effect on the caller's environment is
observable at names other than the call's destination. -/
def callerEnv : Env := fun x =>
  if x = "r" then some (.int 1) else
  if x = "s" then some (.int 2) else none

/-- The caller's next statement after a call: `z = 0`. -/
def afterCall : Stmt := .assign (.local "z") (.const (.int 0) .u64)

/-- The ambient locals a return is evaluated in: `r` holds 99, which is not the
caller's value, and `y` holds 5. Passing this as `finishRet`'s environment makes
the frame fixtures distinguish the frame's saved caller environment from the
environment the return was evaluated in. -/
def calleeEnv : Env := fun x =>
  if x = "r" then some (.int 99) else
  if x = "y" then some (.int 5) else none

-- At the function-body boundary a return is the execution's result.
#guard retValueIs (finishRet calleeEnv Mem.empty .stop (.int 42)) (.int 42)

-- A return discards the pending statements inside the callee.
#guard retValueIs
  (finishRet calleeEnv Mem.empty (.seq afterCall .stop) (.int 42)) (.int 42)

-- A return discards the callee's enclosing loop as well.
#guard retValueIs
  (finishRet calleeEnv Mem.empty
    (.loop (.const (.int 1) .bool) .skip .stop) (.int 42)) (.int 42)

-- At a call frame the result is bound into the caller's destination and the
-- caller's continuation resumes.
#guard stepEnvIs
  (finishRet calleeEnv Mem.empty (.frame callerEnv (some "d") (.seq afterCall .stop))
    (.int 42))
  "d" (some (.int 42))

-- The frame restores the caller's own locals: a local bound before the call
-- still holds its value after it.
#guard stepEnvIs
  (finishRet calleeEnv Mem.empty (.frame callerEnv (some "d") (.seq afterCall .stop))
    (.int 42))
  "r" (some (.int 1))

-- And a second caller local is preserved as well.
#guard stepEnvIs
  (finishRet calleeEnv Mem.empty (.frame callerEnv (some "d") (.seq afterCall .stop))
    (.int 42))
  "s" (some (.int 2))

-- A call with no destination leaves the caller's locals unchanged.
#guard stepEnvIs
  (finishRet calleeEnv Mem.empty (.frame callerEnv none (.seq afterCall .stop))
    (.int 42))
  "s" (some (.int 2))

-- Falling off the end of a body inside a frame faults rather than returning
-- into the caller.
#guard faultIs (finish callerEnv Mem.empty (.frame callerEnv (some "d") .stop))
  .fellOffEnd

-- `break` never crosses a call frame.
#guard faultIs (finishBreak callerEnv Mem.empty (.frame callerEnv none .stop))
  .breakOutsideLoop

-- `continue` never crosses a call frame.
#guard faultIs (finishContinue callerEnv Mem.empty (.frame callerEnv none .stop))
  .continueOutsideLoop

/-! ## A call -/

/-- `uint64_t inc(uint64_t x) { return x + 1; }` -/
def incFunc : Func where
  name := "inc"
  params := [{ name := "x", ty := .u64 }]
  ret := .u64
  body := .ret (some (.arith .add (.var "x" .u64) (.const (.int 1) .u64) .u64))

/-- `uint64_t caller(void) { uint64_t y = inc(5); return y; }` -/
def callFunc : Func where
  name := "caller"
  params := []
  ret := .u64
  body :=
    .seq (.call incFunc [.const (.int 5) .u64] (some "y"))
      (.ret (some (.var "y" .u64)))

/-- One call: the callee's `5 + 1` is bound into the caller's `y` and returned. -/
theorem call_fixture :
    run 5 (initState callFunc [] Mem.empty) = some (.ret (.int 6) Mem.empty) := by
  simp [run, stepFun, finish, initState, callFunc, incFunc, bindParams, bindArgs,
    evalExprs, evalExpr, Env.update, Val.arith, Val.ofSigned, Ty.isSigned,
    Ty.bitWidth, Ty.interpret, Val.normalize]

-- The same run, observed as a returning run of the callee's value.
#guard runRetIs (run 5 (initState callFunc [] Mem.empty)) (.int 6)

/-- A call state steps into the callee body under a frame holding the caller's
locals, destination and continuation. -/
example :
    stepFun ⟨callerEnv, Mem.empty, .call incFunc [.const (.int 5) .u64] (some "y"),
        .stop⟩ =
      .step ⟨bindParams incFunc.params [.int 5], Mem.empty, incFunc.body,
        .frame callerEnv (some "y") .stop⟩ := rfl

/-- A call state whose argument list faults faults with that argument's fault
and never enters the callee. -/
example :
    stepFun ⟨callerEnv, Mem.empty, .call incFunc [.var "missing" .u64] none, .stop⟩ =
      .fault .unboundVariable := rfl

/-! ## The call binder agrees with the contract layer's binder -/

/-- The call rule binds parameters exactly as the contract layer's `initState`
does, so a modelled call and a contract about it agree on the locals. -/
theorem bindParams_eq_bindArgs (ps : List Param) (vs : List Val) :
    bindParams ps vs = Contracts.bindArgs ps vs := by
  induction ps generalizing vs with
  | nil => cases vs <;> rfl
  | cons p ps ih =>
      cases vs with
      | nil => rfl
      | cons v vs =>
          simp only [bindParams, Contracts.bindArgs]
          funext x
          by_cases hx : x = p.name
          · simp [hx]
          · simp [hx, ih vs]

-- One parameter and one argument bind the same name to the same value in both
-- binders.
#guard bindParams [{ name := "x", ty := .u64 }] [.int 5] "x" ==
  Contracts.bindArgs [{ name := "x", ty := .u64 }] [.int 5] "x"

-- Both binders leave an unbound name unbound.
#guard bindParams [{ name := "x", ty := .u64 }] [.int 5] "y" ==
  Contracts.bindArgs [{ name := "x", ty := .u64 }] [.int 5] "y"

/-! ## Axiom report -/

#print axioms evalExprs_append_singleton
#print axioms evalAddr_field_field
#print axioms evalAddr_index_scale
#print axioms ResumeRet_finishRet
#print axioms Step.retNone
#print axioms Step.retSome
#print axioms Step_stepFun
#print axioms run_sound
#print axioms bindParams_eq_bindArgs
#print axioms call_fixture

end Sealean
