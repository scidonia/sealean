/-
External kernel calls: the fixture stage-1 SIMD units, their satisfaction
theorems, and the contract-governed call rule.

A kernel is an abstract observable transition with a named precondition and
postcondition; its instruction stream is never modelled. The `extern` step
evaluates the arguments, requires the computable precondition, runs the
transition, and binds its result into the call's destination before the
caller's continuation resumes. `extern_step_contract` states that the result
satisfies the kernel's named postcondition.
-/

import Sealean.Semantics.Run

namespace Sealean

/-- Stage-1 low-byte mask unit: one integer argument, observable result `52`,
heap unchanged. The transition is a summary, not an instruction model. -/
def stage1LowByte : Kernel where
  name := "stage1_low_byte"
  pre := fun args _ =>
    match args with
    | [.int _] => true
    | _ => false
  exec := fun args m =>
    match args with
    | [.int _] => .ok (.int 52) m
    | _ => .fault .undefinedValue
  post := fun _ m v m' => v = .int 52 ∧ m' = m

/-- Stage-1 increment unit: one integer argument `w`, observable result
`w + 1`, heap unchanged. -/
def stage1AddOne : Kernel where
  name := "stage1_add_one"
  pre := fun args _ =>
    match args with
    | [.int _] => true
    | _ => false
  exec := fun args m =>
    match args with
    | [.int w] => .ok (.int (w + 1)) m
    | _ => .fault .undefinedValue
  post := fun args m v m' =>
    match args with
    | [.int w] => v = .int (w + 1) ∧ m' = m
    | _ => False

/-- The low-byte unit meets its contract for every integer argument. -/
theorem stage1LowByte_satisfies : Kernel.Satisfies stage1LowByte := by
  intro args m hpre
  match args with
  | [] => simp [stage1LowByte] at hpre
  | [a] =>
      cases a with
      | undef => simp [stage1LowByte] at hpre
      | ptr b o => simp [stage1LowByte] at hpre
      | int x => exact ⟨.int 52, m, rfl, rfl, rfl⟩
  | _ :: _ :: _ => simp [stage1LowByte] at hpre

/-- The increment unit meets its contract for every integer argument. -/
theorem stage1AddOne_satisfies : Kernel.Satisfies stage1AddOne := by
  intro args m hpre
  match args with
  | [] => simp [stage1AddOne] at hpre
  | [a] =>
      cases a with
      | undef => simp [stage1AddOne] at hpre
      | ptr b o => simp [stage1AddOne] at hpre
      | int x => exact ⟨.int (x + 1), m, rfl, rfl, rfl⟩
  | _ :: _ :: _ => simp [stage1AddOne] at hpre

/-- The low-byte unit as a call target; its contract travels with it. -/
def stage1LowByteVerified : VerifiedKernel :=
  ⟨stage1LowByte, stage1LowByte_satisfies⟩

/-- The increment unit as a call target; its contract travels with it. -/
def stage1AddOneVerified : VerifiedKernel :=
  ⟨stage1AddOne, stage1AddOne_satisfies⟩

/-- An extern call governed by its kernel's contract: when the arguments
evaluate and meet the named precondition, the kernel's transition returns a
value and heap satisfying the named postcondition, the result is bound into
the destination, and the caller's continuation resumes from that outcome. -/
theorem extern_step_contract {kd : VerifiedKernel} {env : Env} {m : Mem}
    {args : List Expr} {dest : Option VarName} {k : Cont} {vs : List Val}
    (hargs : evalExprs env m args = .ok vs)
    (hpre : kd.kernel.pre vs m = true) :
    ∃ v m', kd.kernel.exec vs m = .ok v m' ∧
      kd.kernel.post vs m v m' ∧
      Step ⟨env, m, .extern kd args dest, k⟩ (finish (bindDest env dest v) m' k) := by
  obtain ⟨v, m', hexec, hpost⟩ := kd.sound vs m hpre
  exact ⟨v, m', hexec, hpost,
    Step.extern hargs hpre hexec (Resume_finish (bindDest env dest v) m' k)⟩

/-- The witness call: `stage1LowByte` at `0` returns `52`, binds it to `mask`,
and steps into the caller's continuation. -/
example :
    ∃ v m', stage1LowByte.exec [.int 0] Mem.empty = .ok v m' ∧
      stage1LowByte.post [.int 0] Mem.empty v m' ∧
      Step ⟨(fun _ => none), Mem.empty,
        .extern stage1LowByteVerified [.const (.int 0) .u64] (some "mask"), .stop⟩
        (finish (bindDest (fun _ => none) (some "mask") v) m' .stop) :=
  extern_step_contract (kd := stage1LowByteVerified) rfl rfl

/-- The pre-false extern instance: an empty argument list fails
`stage1LowByte`'s precondition and its transition faults, so the
out-of-contract rule covers the state and the case split is complete. -/
example :
    Step ⟨(fun _ => none), Mem.empty,
      .extern stage1LowByteVerified [] (none : Option VarName), .stop⟩
      (.fault .undefinedValue) :=
  Step.externOutOfContractFault (kd := stage1LowByteVerified) (args := [])
    (dest := none) (k := .stop) rfl rfl rfl

/-- A concrete extern run: the call binds `52` to `mask` and the caller's next
statement returns `mask`. -/
theorem stage1LowByte_run :
    run 2 ⟨fun _ => none, Mem.empty,
        .extern stage1LowByteVerified [.const (.int 0) .u64] (some "mask"),
        .seq (.ret (some (.var "mask" .u64))) .stop⟩
      = some (.ret (.int 52) Mem.empty) := by
  simp [run, stepFun, finish, finishRet, bindDest, stage1LowByte,
    stage1LowByteVerified, evalExprs, evalExpr, Env.update]

/-! ## Axiom report -/

#print axioms extern_step_contract
#print axioms stage1LowByte_satisfies
#print axioms stage1AddOne_satisfies
#print axioms stage1LowByte_run

end Sealean
