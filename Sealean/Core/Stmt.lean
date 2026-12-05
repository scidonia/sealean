/-
Typed core statements and functions: the Clight-shaped form the semantics
interprets and contracts are stated over.
-/

import Sealean.Core.Expr
import Sealean.Core.Ty
import Sealean.Core.Mem

namespace Sealean

/-- The observable outcome of an external kernel's transition: a value and the
heap it leaves, or a fault. -/
inductive KernelOutcome where
  | ok (v : Val) (m : Mem)
  | fault (f : Fault)

/-- An external kernel: a name, its abstract transition, and the named
precondition and postcondition a call is governed by. The transition is an
observable summary, not an instruction model. -/
structure Kernel where
  name : String
  exec : List Val → Mem → KernelOutcome
  pre : List Val → Mem → Bool
  post : List Val → Mem → Val → Mem → Prop

/-- A kernel satisfies its contract: every call meeting the precondition has a
successful transition whose result meets the postcondition. -/
def Kernel.Satisfies (kd : Kernel) : Prop :=
  ∀ args m, kd.pre args m = true →
    ∃ v m', kd.exec args m = .ok v m' ∧ kd.post args m v m'

/-- A kernel packaged with the proof that it satisfies its contract. An extern
statement cannot name a kernel without that witness. -/
structure VerifiedKernel where
  kernel : Kernel
  sound : Kernel.Satisfies kernel

/-- A kernel descriptor prints as its name; its transition and conditions are
functions and a proposition, which have no structural representation. -/
instance : Repr Kernel :=
  ⟨fun kd _ => Std.Format.text ("Kernel." ++ kd.name)⟩

/-- A verified kernel prints as the kernel it packages. -/
instance : Repr VerifiedKernel :=
  ⟨fun kd _ => Std.Format.text ("Kernel." ++ kd.kernel.name)⟩

/-- A function parameter. -/
structure Param where
  name : String
  ty : Ty
deriving Repr, DecidableEq

mutual

/-- A statement. `while` is structured (unlike Clight's `Sloop`), with `break`
and `continue` defined against it. `block` scopes a nested statement. `call`
evaluates its arguments left to right, runs the callee, and binds the result
into `dest` when it names one. `extern` evaluates its arguments left to right,
runs a verified external kernel's abstract transition under the kernel's named
precondition, and binds the result into `dest` when it names one. -/
inductive Stmt where
  | skip
  | seq (a b : Stmt)
  | assign (lv : LValue) (rhs : Expr)
  | ite (c : Expr) (then_ else_ : Stmt)
  | while (c : Expr) (body : Stmt)
  | block (s : Stmt)
  | ret (e : Option Expr)
  | break
  | continue
  | call (f : Func) (args : List Expr) (dest : Option VarName)
  | extern (kd : VerifiedKernel) (args : List Expr) (dest : Option VarName)
deriving Repr

/-- A function: name, parameters, result type, and body. Parameters are bound
in the local environment at entry; their addresses are not available. -/
structure Func where
  name : String
  params : List Param
  ret : Ty
  body : Stmt
deriving Repr

end

end Sealean
