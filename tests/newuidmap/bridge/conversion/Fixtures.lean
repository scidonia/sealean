/-
Evaluator-level fixtures for the bridge's census values.

These `#guard` rows are diagnostics, not kernel evidence: the emitted program's
function list and conversion-entry absence are the kernel theorems
`shippedProgram_functions` and `shippedProgram_no_conversion`, because the
evaluator overflows on the emitted term. The rows below cover the small
control, the registered signature, the base-10 contract control and the
address-of-local fault.
-/
import Sealean.Newuidmap.Bridge.Interface
import Sealean.Newuidmap.Bridge.Conversion

open Sealean.Newuidmap.Bridge

#guard (Sealean.C.Source.programLookup
  { funcs := [Sealean.C.Source.twoStmtFunc] } "twoStmt").isSome
#guard (Sealean.C.Source.libSig "strtoumax").isSome
#guard Sealean.Extern.strtoPre (Sealean.Extern.World.heapOnly Sealean.Mem.empty)
  [Sealean.Val.ptr 1 0, Sealean.Val.ptr 2 0, Sealean.Val.int 0] = false
#guard Sealean.Extern.strtoPre
  (Sealean.Extern.strPtrWorld [49, 48, 48, 48] (Sealean.Val.ptr 1 4))
  [Sealean.Val.ptr 1 0, Sealean.Val.ptr 2 0, Sealean.Val.int 10] = true
#guard
  match Sealean.C.Source.evalAddr (fun _ => none) Sealean.Mem.empty
      (Sealean.C.Source.SLValue.var "x" Sealean.C.Source.STy.u64) with
  | .error .addressOfLocal => true
  | _ => false
