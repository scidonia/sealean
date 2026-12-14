/-
Evaluator-level fixtures for the pinned write-request formalization.

These `#guard` rows are diagnostics, not kernel evidence: the statements
themselves are the kernel theorems in `Sealean.Newuidmap.Bridge.WriteRequest`
and `Sealean.Newuidmap.Bridge.Write`, and the census in `Check.lean` is their
receipt. The rows below cover the witness row's distinct fields, its exact
unique-id-map bytes and request encoding, the grant and refusal parser rows,
the self-map entry lengths, the pinned witness fuel, and the concrete call
state's initialized prefix, oracle step and target-handle relation.
-/
import Sealean.Newuidmap.Bridge.WriteRequest
import Sealean.Newuidmap.Bridge.Write

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open Sealean Sealean.Newuidmap Sealean.C.Obj Sealean.C.Source
open Sealean.C.Source.Admission Sealean.Extern

namespace Sealean.Newuidmap.Bridge

private def fixtureCallBuf : Block := 20

private def fixtureCallMem : Mem :=
  { witnessState.obj.mem with
    blocks := fun b =>
      if b = fixtureCallBuf then
        some { size := 16,
               data := fun i => MemVal.byte (witnessRowBytes.getD i 0),
               writable := fun _ => true }
      else witnessState.obj.mem.blocks b }

private def fixtureCallState : WState :=
  { witnessState with
    obj := { witnessState.obj with mem := fixtureCallMem },
    world := { witnessState.world with mem := fixtureCallMem } }

#guard decide (witnessRowUpper ≠ witnessRowLower ∧
  witnessRowUpper ≠ witnessRowCount ∧ witnessRowLower ≠ witnessRowCount)
#guard decide (witnessRowBytes =
  [49, 48, 48, 48, 32, 49, 48, 48, 48, 48, 48, 32, 49, 10])
#guard decide (parseRows [witnessGrantInputs] = some [witnessBridgeParsedRow])
#guard decide (RowsToC [witnessBridgeParsedRow] = [witnessBridgeRow])
#guard decide (requestBytes [witnessBridgeParsedRow] = witnessRowBytes ∧
  (requestBytes [witnessBridgeParsedRow]).length = 14)
#guard decide (decode (requestBytes [witnessBridgeParsedRow]) =
  some (RowsToC [witnessBridgeParsedRow]))
#guard decide (parseRows refusalInputs = some [⟨0, 1000, 2⟩])
#guard decide (selfMapInputs.upper.length = 4 ∧
  selfMapInputs.lower.length = 4 ∧ selfMapInputs.count.length = 1)
#guard witnessFuel = 1024
#guard (List.range witnessRowBytes.length).all (fun i =>
  match fixtureCallState.obj.mem.cell? fixtureCallBuf (0 + i) with
  | some (.byte u) => u == witnessRowBytes.getD i 0
  | _ => false)
#guard decide (Sealean.Newuidmap.Bridge.bytesAt fixtureCallState.obj.mem
  fixtureCallBuf 0 witnessRowBytes.length = witnessRowBytes)
#guard (witnessOracle fixtureCallState.world "write"
  [.int 0, .ptr fixtureCallBuf 0, .int (witnessRowBytes.length : Int)]).isSome
#guard (List.range witnessMapPathBytes.length).all (fun i =>
  match fixtureCallState.obj.mem.cell? witnessMapPathBlock i with
  | some (.byte u) => u == witnessMapPathBytes.getD i 0
  | _ => false) &&
  (fixtureCallState.world.fds.lookup 0).isSome &&
  match fixtureCallState.world.fds.lookup 0 with
  | some e => e.path == witnessMapPathBytes
  | none => false

private def fixtureLogOracle (w : Sealean.Extern.World) (_name : String)
    (_args : List Val) : Option (Sealean.Extern.World × Val) :=
  some ({ w with log := [[9, 9]] }, .int 42)

#guard decide (writeProbeMarker = [87, 82, 73, 84, 69]) &&
  (let w : Sealean.Extern.World :=
      { fixtureCallState.world with log := [[1, 2, 3]] }
   let len := witnessRowBytes.length
   match writeProbeOracle witnessOracle 0 fixtureCallBuf 0 len w "write"
       [.int 0, .ptr fixtureCallBuf 0, .int (len : Int)],
     writeProbeOracle witnessOracle 0 fixtureCallBuf 0 len w "geteuid" [],
     writeProbeOracle fixtureLogOracle 0 fixtureCallBuf 0 len w "write"
       [.int 1, .ptr fixtureCallBuf 0, .int (len : Int)] with
   | some (wTarget, vTarget), some (wDeleg, vDeleg), some (wNoisy, vNoisy) =>
       decide (wTarget.log = writeProbeMarker :: w.log ∧
         vTarget = .int (len : Int) ∧
         wDeleg.log = w.log ∧
         vDeleg = .int (witnessState.world.creds.euid : Int) ∧
         wNoisy.log = w.log ∧
         vNoisy = .int 42)
   | _, _, _ => false)

end Sealean.Newuidmap.Bridge
