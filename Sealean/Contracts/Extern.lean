/-
The contract-layer view of an external kernel, and a composed two-call function
whose total-correctness contract follows from the kernels' contracts and the
interpreter's run.

`Kernel.asContract` exposes a kernel's computable precondition as a `Prop` and
its postcondition unchanged, so a kernel composes with function contracts.
-/

import Sealean.Semantics.Extern
import Sealean.Contracts.Contract

namespace Sealean

open Sealean.Contracts

/-- The contract view of a kernel: the computable precondition as a proposition,
and the named postcondition. -/
def Kernel.asContract (kd : Kernel) : Contract where
  pre := fun args m => kd.pre args m = true
  post := kd.post

/-- Two stage-1 units composed: mask the low byte, then increment it. The value
the first call binds is the second call's argument. -/
def stage1ComposeFunc : Func where
  name := "stage1_compose"
  params := []
  ret := .u64
  body :=
    .seq (.extern stage1LowByteVerified [.const (.int 52) .u64] (some "mask"))
      (.seq (.extern stage1AddOneVerified [.var "mask" .u64] (some "next"))
        (.ret (some (.var "next" .u64))))

/-- The composed call maps the empty argument list to `53` and leaves the heap
unchanged. -/
def stage1ComposeContract : Contract where
  pre := fun args _ => args = []
  post := fun args m v m' => args = [] ∧ v = .int 53 ∧ m' = m

/-- The composed run returns `53` and leaves the initial heap unchanged. -/
private theorem stage1Compose_run_general (m : Mem) :
    run 6 (initState stage1ComposeFunc [] m) = some (.ret (.int 53) m) := by
  simp [run, stepFun, finish, finishRet, bindDest, initState, stage1ComposeFunc,
    stage1LowByteVerified, stage1AddOneVerified, stage1LowByte, stage1AddOne,
    bindArgs, evalExprs, evalExpr, Env.update]

/-- The composed run on the empty heap. -/
theorem stage1Compose_run :
    run 6 (initState stage1ComposeFunc [] Mem.empty) =
      some (.ret (.int 53) Mem.empty) :=
  stage1Compose_run_general Mem.empty

/-- Two kernel contracts compose into the function's total-correctness
contract; the proof turns the computed run into a `HaltsTo` derivation with
`run_sound`. -/
theorem stage1Compose_totalCorrect :
    SatisfiesTotal stage1ComposeFunc stage1ComposeContract := by
  intro args m hpre
  have hargs : args = [] := hpre
  subst hargs
  refine ⟨.int 53, m, ?_, ?_⟩
  · exact run_sound (stage1Compose_run_general m)
  · exact ⟨rfl, rfl, rfl⟩

/-! ## Axiom report -/

#print axioms stage1Compose_run_general
#print axioms stage1Compose_run
#print axioms stage1Compose_totalCorrect

end Sealean
