/-
Evaluator-level fixtures for the pinned write-request formalization.

These `#guard` rows are diagnostics, not kernel evidence: the statements
themselves are the kernel theorems in `Sealean.Newuidmap.Bridge.WriteRequest`
and `Sealean.Newuidmap.Bridge.Write`, and the census in `Check.lean` is their
receipt. The rows below cover the witness row's distinct fields, its exact
unique-id-map bytes and request encoding, the grant and refusal parser rows,
the self-map entry lengths, the pinned witness fuel, the concrete call state's
initialized prefix, oracle step and target-handle relation, the call-time
capture record and nine-row encoding, the outcome gate, the capture oracle's
target delegation and non-target preservation with failure-tail stubs, and
the concrete success and allocation-failure oracle facts.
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

private def fixtureCapture : CapturedWriteCall :=
  observedCapture fixtureCallState.world 0 fixtureCallBuf 0 witnessRowBytes.length
    (.ptr witnessMapPathBlock 0) witnessMapPathBytes
    { fixtureCallState.world with errno := some .eio }
    (.int (witnessRowBytes.length : Int))

private def fixtureCaptureAlt : CapturedWriteCall :=
  { fixtureCapture with
    pre := { fixtureCapture.pre with
      callErrno := some Sealean.Extern.Errno.enoent } }

private def fixtureLogOracle (w : Sealean.Extern.World) (_name : String)
    (_args : List Val) : Option (Sealean.Extern.World × Val) :=
  some ({ w with log := [[9, 9]] }, .int 42)

private def fixtureBadOracle (w : Sealean.Extern.World) (_name : String)
    (_args : List Val) : Option (Sealean.Extern.World × Val) :=
  some (w, .int 99)

private def fixtureStubOk (oracle : ExternOracle) (w : Sealean.Extern.World)
    (name : String) (args : List Val) (v : Val) : Bool :=
  match oracle w name args with
  | some (w', v') => decide (v' = v) && decide (w'.log = w.log)
  | none => false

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
#guard decide (fixtureCapture.fd = 0 ∧ fixtureCapture.buf = fixtureCallBuf ∧
  fixtureCapture.off = 0 ∧ fixtureCapture.len = witnessRowBytes.length ∧
  fixtureCapture.mapFile = .ptr witnessMapPathBlock 0 ∧
  fixtureCapture.mapFilePath = witnessMapPathBytes ∧
  fixtureCapture.pre.bufferInitialized = true ∧
  fixtureCapture.pre.bufferBytes = witnessRowBytes ∧
  fixtureCapture.pre.bufBlockPresent = true ∧
  fixtureCapture.pre.bufExtentFit = true ∧
  fixtureCapture.pre.fdPresent = true ∧
  fixtureCapture.pre.fdPath = witnessMapPathBytes ∧
  fixtureCapture.pre.mapFileCString = true ∧
  fixtureCapture.pre.callErrno = none ∧
  fixtureCapture.outcome.result = .int (witnessRowBytes.length : Int) ∧
  fixtureCapture.outcome.errnoAfter = some .eio)
#guard decide ((writeCallCaptureEntries fixtureCapture).length = 9 ∧
  (writeCallCaptureEntries fixtureCaptureAlt).length = 9 ∧
  writeCallCaptureEntries fixtureCapture ≠
    writeCallCaptureEntries fixtureCaptureAlt)
#guard decide (
  writeProbeMarker = [87, 82, 73, 84, 69] ∧
  (writeCallCaptureEntries fixtureCapture).length = 9 ∧
  (writeCallCaptureEntries fixtureCapture).getD 0 [] = writeProbeMarker ∧
  (writeCallCaptureEntries fixtureCapture).getD 1 [] = [1] ++ witnessRowBytes ∧
  (writeCallCaptureEntries fixtureCapture).getD 2 [] = [1] ∧
  (writeCallCaptureEntries fixtureCapture).getD 3 [] = [1] ∧
  (writeCallCaptureEntries fixtureCapture).getD 4 [] =
    [1] ++ witnessMapPathBytes ∧
  (writeCallCaptureEntries fixtureCapture).getD 5 [] = [1] ∧
  (writeCallCaptureEntries fixtureCapture).getD 6 [] =
    [1, 0] ++ [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ++ [0] ∧
  (writeCallCaptureEntries fixtureCapture).getD 7 [] = [4] ∧
  (writeCallCaptureEntries fixtureCapture).getD 8 [] = [0])
#guard decide (
  writeCallOutcomeValidB witnessRowBytes.length
      (.int (witnessRowBytes.length : Int)) none = true ∧
  writeCallOutcomeValidB witnessRowBytes.length
      (.int (-1)) (some .eio) = true ∧
  writeCallOutcomeValidB witnessRowBytes.length
      (.int (-1)) none = false ∧
  writeCallOutcomeValidB witnessRowBytes.length
      (.int (-1)) (some .enoent) = false ∧
  writeCallOutcomeValidB witnessRowBytes.length
      (.int 0) (some .eio) = false ∧
  writeCallOutcomeValidB witnessRowBytes.length .undef none = false ∧
  writeCallOutcomeValidB witnessRowBytes.length (.ptr 0 0) none = false)
#guard (
  let w := { fixtureCallState.world with log := [[1, 2, 3]] }
  let cap := writeCallCaptureOracle witnessOracle 0 fixtureCallBuf 0
    witnessRowBytes.length (.ptr witnessMapPathBlock 0) witnessMapPathBytes
  match cap w "write"
      [.int 0, .ptr fixtureCallBuf 0, .int (witnessRowBytes.length : Int)] with
  | some (w', v) =>
      decide (v = .int (witnessRowBytes.length : Int)) &&
      (match witnessOracle w "write"
          [.int 0, .ptr fixtureCallBuf 0,
           .int (witnessRowBytes.length : Int)] with
       | some (wOut, vOut) =>
           decide (w'.log = writeCallCaptureEntries
             (observedCapture w 0 fixtureCallBuf 0 witnessRowBytes.length
               (.ptr witnessMapPathBlock 0) witnessMapPathBytes wOut vOut) ++
                 w.log)
       | none => false)
  | none => false)
#guard (
  let cap := writeCallCaptureOracle fixtureBadOracle 0 fixtureCallBuf 0
    witnessRowBytes.length (.ptr witnessMapPathBlock 0) witnessMapPathBytes
  match cap fixtureCallState.world "write"
      [.int 0, .ptr fixtureCallBuf 0, .int (witnessRowBytes.length : Int)] with
  | some _ => false
  | none => true)
#guard (
  let w := { fixtureCallState.world with log := [[1, 2, 3]] }
  let cap := writeCallCaptureOracle fixtureLogOracle 0 fixtureCallBuf 0
    witnessRowBytes.length (.ptr witnessMapPathBlock 0) witnessMapPathBytes
  match cap w "geteuid" [] with
  | some (w', v) =>
      decide (v = .int 42) && decide (w'.log = w.log) &&
      fixtureStubOk cap w "close" [.int 0] (.int 0) &&
      fixtureStubOk cap w "free" [.ptr fixtureCallBuf 0] .undef &&
      fixtureStubOk cap w "__errno_location" [] Sealean.Extern.errnoPointer &&
      fixtureStubOk cap w "__builtin_c23_va_start" [] .undef &&
      fixtureStubOk cap w "__builtin_va_end" [] .undef &&
      fixtureStubOk cap w "vfprintf" [] (.int 0) &&
      fixtureStubOk cap w "fprintf" [] (.int 0) &&
      fixtureStubOk cap w "strerror" [] (.ptr 0 0) &&
      fixtureStubOk cap w "exit" [] .undef
  | none => false)
#guard (
  let w := fixtureCallState.world
  match witnessOracle w "write"
      [.int 0, .ptr fixtureCallBuf 0, .int (witnessRowBytes.length : Int)] with
  | some (wOut, v) =>
      decide (v = .int (witnessRowBytes.length : Int)) &&
      decide (wOut.files witnessMapPathBytes = witnessRowBytes) &&
      decide (wOut.log = w.log) &&
      decide (wOut.errno = w.errno) &&
      (match writeAllocFailOracle witnessOracle w "calloc" [.int 1, .int 3] with
       | some (wC, vC) => decide (vC = .ptr 0 0) && decide (wC.log = w.log)
       | none => false) &&
      (match writeAllocFailOracle witnessOracle w "reallocarray"
          [.ptr 0 0, .int 1, .int 3] with
       | some (wR, vR) => decide (vR = .ptr 0 0) && decide (wR.log = w.log)
       | none => false) &&
      (match writeCallFaultOracle witnessOracle 0 fixtureCallBuf 0
          witnessRowBytes.length w "write"
          [.int 0, .ptr fixtureCallBuf 0,
           .int (witnessRowBytes.length : Int)] with
       | some (_, vF) => decide (vF = .ptr 0 0)
       | none => false) &&
      decide (Sealean.Fault.undefinedValue ≠ Sealean.Fault.invalidCast)
  | none => false)

end Sealean.Newuidmap.Bridge
