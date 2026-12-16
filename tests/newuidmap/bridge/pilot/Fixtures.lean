/-
The evaluator-level fixture rows of the pilot flow bridge.

`run.sh` elaborates this file and requires every row to hold. The rows exercise
the entry parse, the row-array allocation refusal, the write loop's failing
trace, the emitted program's absent flow units, the unrouted externs, the
measured frame arithmetic, and the gapped store's refusal. The flow-outcome
equalities live in the module's theorems and `Check.lean`; the compiled `#guard`
form of `cPilotFlow` overflows, so the guards stay at its inputs and boundary.
-/
import Sealean.Newuidmap.Bridge.Pilot

namespace Sealean.Newuidmap.Bridge

open Sealean Sealean.Newuidmap Sealean.C.Source Sealean.C.Source.Admission

/-- A mapping argument that is not a decimal field: the parser refuses it. -/
def badInput : RowInputs := ⟨['x'], ['1'], ['1']⟩

#guard decide (parseRows ([] : List RowInputs) = some [])
#guard decide (parseRows [badInput] = none)
#guard decide (cGetMapRanges 0 0 ([] : List RowInputs) false = none)
#guard decide (cGetMapRanges 0 0 ([] : List RowInputs) true = some [])
#guard decide (Mem.nextFresh Mem.empty = true)
#guard decide (Mem.nextFresh occupiedHeap = false)
#guard decide (cWriteFull 6 [.failed] = ((-1 : Int), 0))
#guard decide (pilotGapped.nss = none)
#guard decide (rowOf? "have_sub_uids" = none)
#guard decide (rowOf? "seprintf" = none)
#guard decide (32 + (8 + 1 + 4) < alignTo 41 4 + 4)
#guard decide (requestBytes ([] : List ParsedRow) = [])
#guard decide (gappedRows.length = 2 && aliceRow 300 1 ∈ gappedRows)

end Sealean.Newuidmap.Bridge
