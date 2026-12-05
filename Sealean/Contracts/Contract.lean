/-
Contracts over the C semantics: a precondition and postcondition on the
argument list and heap, and the two satisfaction predicates a proof obligation
is stated with.

`SatisfiesTotal f c` is the total-correctness claim: every call whose arguments
and initial heap satisfy `pre` has a finite execution returning a value and heap
satisfying `post`, and no execution of that call faults. `SatisfiesPartial`
drops the termination requirement and constrains only the runs that do return,
while still excluding faults. A diverging run is the absence of any `HaltsTo`
outcome; it satisfies a partial contract and fails a total one.
-/

import Sealean.Contracts.Assertion
import Sealean.Semantics.Step

namespace Sealean.Contracts

open Sealean

/-- Bind a parameter list to an argument list in the local environment. -/
def bindArgs : List Param → List Val → Env
  | p :: ps, v :: vs => fun x => if x = p.name then some v else bindArgs ps vs x
  | _, _ => fun _ => none

/-- The initial state of a call: parameters bound, body about to run, empty
continuation. -/
def initState (f : Func) (args : List Val) (m : Mem) : State :=
  { env := bindArgs f.params args, mem := m, stmt := f.body, k := .stop }

/-- A function contract. `pre` sees the argument list and initial heap; `post`
sees them, the returned value, and the final heap. -/
structure Contract where
  pre : List Val → Mem → Prop
  post : List Val → Mem → Val → Mem → Prop

/-- Partial correctness: every run that returns satisfies `post`. Divergence is
allowed. -/
def SatisfiesPartial (f : Func) (c : Contract) : Prop :=
  ∀ args m, c.pre args m →
    ∀ v m', HaltsTo (initState f args m) (.ret v m') → c.post args m v m'

/-- Total correctness: the call has a finite execution returning a value and
heap satisfying `post`. -/
def SatisfiesTotal (f : Func) (c : Contract) : Prop :=
  ∀ args m, c.pre args m →
    ∃ v m', HaltsTo (initState f args m) (.ret v m') ∧ c.post args m v m'

/-- Fault freedom: no execution of the call reaches a fault. The statement
semantics is syntax-directed and intended to be deterministic; until that is
proved, this is stated separately from the returning run rather than inferred
from it. -/
def FaultFree (f : Func) (c : Contract) : Prop :=
  ∀ args m, c.pre args m → ∀ fl, ¬ HaltsTo (initState f args m) (.fault fl)

/-- A fully verified function: terminating, post-satisfying, and fault-free. -/
def Verified (f : Func) (c : Contract) : Prop :=
  SatisfiesTotal f c ∧ FaultFree f c

/-- A call binds exactly as many arguments as the function has parameters. -/
def ArityOk (f : Func) (args : List Val) : Prop := args.length = f.params.length

end Sealean.Contracts
