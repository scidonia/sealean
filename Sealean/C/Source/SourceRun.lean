/-
The JSON-free source-run contract shared by the shipped JSON theorem and the
external single-thread composition: a source run's result and the relational
run predicates over it.

The source semantics and the model share their value and memory layer
(`Sealean.Val`, `Sealean.Mem`), so a `SourceResult` is the model's value and
heap.
-/

import Sealean.C.Source.Program
import Sealean.C.Source.Exec

namespace Sealean.C.Source

/-- A source run's result: the returned value and the final heap. The source
semantics and the model share both layers, so this is also the model's
`(value, heap)` pair. -/
structure SourceResult where
  v : Val
  mem : Mem

/-- Some run of the named entry returns `r`. -/
def CReturns (p : Program) (entry : String) (args : List Val) (m : Mem)
    (r : SourceResult) : Prop :=
  ∃ f, Program.lookup p entry = some f ∧
    SHaltsTo (initState f p args m) (.ret r.v r.mem)

/-- Every maximal run of the named entry returns `r`: existence, terminal
uniqueness, fault freedom, and no divergence. -/
def AllMaximalSourceRunsReturn (p : Program) (entry : String) (args : List Val)
    (m : Mem) (r : SourceResult) : Prop :=
  ∃ f, Program.lookup p entry = some f ∧
    SHaltsTo (initState f p args m) (.ret r.v r.mem) ∧
      (∀ v' m', SHaltsTo (initState f p args m) (.ret v' m') →
        v' = r.v ∧ m' = r.mem) ∧
      (∀ fl, ¬ SHaltsTo (initState f p args m) (.fault fl)) ∧
      ¬ SDiverges (initState f p args m)

end Sealean.C.Source
