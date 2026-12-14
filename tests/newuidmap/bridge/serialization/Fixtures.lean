/-
Evaluator-level fixtures for the serialization bridge's census values.

These `#guard` rows are diagnostics, not kernel evidence: the kernel theorems
in `Sealean.Newuidmap.Bridge.Serialization` are the evidence, and `Check.lean`
is the axiom census. The rows cover the total byte projection, the empty text
and its buffer size, one zero row's bytes and length, the per-row success and
refusal boundary, and the frozen inventory's two controls: the detector finds
`vsnprintf` and does not find `seprintf`.
-/
import Sealean.Newuidmap.Bridge.Serialization

open Sealean.Newuidmap.Bridge
open Sealean.Newuidmap (encodeRow encode bufsize seprintfStep)

#guard bytesAt Sealean.Mem.empty 0 0 3 = [0, 0, 0]
#guard (bytesAt Sealean.Mem.empty 0 0 3).length = 3
#guard encode [] = []
#guard bufsize 0 = 1
#guard encodeRow ⟨0, 0, 0⟩ = [48, 32, 48, 32, 48, 10]
#guard (encodeRow ⟨0, 0, 0⟩).length = 6
#guard seprintfStep 0 7 ⟨0, 0, 0⟩ = some 6
#guard seprintfStep 0 6 ⟨0, 0, 0⟩ = none
#guard Sealean.Extern.rows.any (fun r => r.sym.toString == "vsnprintf") = true
#guard Sealean.Extern.rows.any (fun r => r.sym.toString == "seprintf") = false
#guard formatRowBytes.length = 12
#guard formatRowBytes = [37, 108, 117, 32, 37, 108, 117, 32, 37, 108, 117, 10]
#guard formatRowBytes = Sealean.Newuidmap.Bridge.witnessFormatBytes
#guard (encodeRow ⟨1000, 100000, 1⟩).length = 14
#guard 14 < Sealean.Newuidmap.Bridge.witnessBufsize
#guard Sealean.Newuidmap.decode (encodeRow ⟨1000, 100000, 1⟩) = some [⟨1000, 100000, 1⟩]
#guard Sealean.Newuidmap.Bridge.witnessRowBytes = encodeRow Sealean.Newuidmap.Bridge.witnessBridgeRow
#guard Sealean.Newuidmap.decode Sealean.Newuidmap.Bridge.witnessRowBytes = some [Sealean.Newuidmap.Bridge.witnessBridgeRow]
