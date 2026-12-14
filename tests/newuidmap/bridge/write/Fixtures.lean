/-
Evaluator-level fixtures for the write-request bridge's census values.

These `#guard` rows are diagnostics, not kernel evidence: the statements
themselves are the kernel theorems in `Sealean.Newuidmap.Bridge.Write`, and the
census in `Check.lean` is their receipt. The rows below cover the loop's
whole-count success, its failure after a one-byte prefix, the `EINTR` step's
absence from the frozen row, the row's precondition at each witness world, the
allocator refusal the caller's `xmalloc` reads, and the two observable shapes
the transcription produces.
-/
import Sealean.Newuidmap.Bridge.Write

open Sealean Sealean.Newuidmap

namespace Sealean.Newuidmap.Bridge

#guard decide (cWriteFull 2 [.failed] = ((-1, 0) : Int × Nat))
#guard decide (cWriteFull 2 [.wrote 2] = ((0, 2) : Int × Nat))
#guard decide (cWriteFull 2 [.wrote 1, .failed] = ((-1, 1) : Int × Nat))
#guard decide (Sealean.Extern.Errno.eintr ≠ Sealean.Extern.Errno.eio)
#guard decide (Sealean.Extern.writePre writeW0 [.int 3, .ptr 1 0, .int 3] = true)
#guard decide (Sealean.Extern.writePre
  { writeStepState.world with errno := some Sealean.Extern.Errno.eio }
  [.int 3, .ptr 1 0, .int 3] = true)
#guard decide (Mem.nextFresh occupiedHeap = false)
#guard decide (writeTranscribe
    { v := twoRowVerifier, is := [row100, row102], m := Mem.empty, fd := 1,
      steps := [.wrote (requestBytes [parsedRow100, parsedRow102]).length] } =
  .wrote 0 (requestBytes [parsedRow100, parsedRow102]))
#guard decide (writeTranscribe
    { v := twoRowVerifier, is := [row100, row102], m := Mem.empty, fd := 1,
      steps := [.wrote 1, .failed] } =
  .wrote (-1) [49])

end Sealean.Newuidmap.Bridge
