/-
The evaluator-level fixture rows of the environment bridge.

`tests/newuidmap/bridge/environment/run.sh` elaborates this file and requires
every row to hold. The rows exercise the transcription's parse, load and owner
resolution and the admitted closure membership; the covering decision is a
well-founded recursion and is left to the theorems and `Check.lean`'s
`example`s, as `tests/newuidmap/refinement/env` records.
-/
import Sealean.Newuidmap.Bridge.Environment

namespace Sealean.Newuidmap.Bridge

open Sealean.C.Source Sealean.C.Source.Admission

def aliceDb : List PwEntry := [⟨"alice", 1000⟩]

def line (s : String) : List Char := s.toList

#guard decide (cLoadRows [line "alice:100:2"] = [⟨"alice", 100, 2⟩])
#guard decide (cLoadRows [line "+nis:100:2"] = [])
#guard decide (cEnvRows aliceDb [line "alice:100:2"] = [⟨⟨1000, "alice"⟩, 100, 2⟩])
#guard decide (cEnvOwner aliceDb "alice" = some ⟨1000, "alice"⟩)
#guard decide (cEnvRows aliceDb [] = [])
#guard decide (cEnvRows aliceDb [line "carol:100:2"] = [])
#guard decide (cEnvRows numericDb [numericLineOwner] = [])
#guard closureUnits.contains "subordinateio"
#guard decide (rowsOf aliceDb [line "alice:100:2"] = [⟨⟨1000, "alice"⟩, 100, 2⟩])
#guard decide ("alice" ∈ (snapOf aliceDb 1000).names)
#guard closureUnits.contains "nss"

end Sealean.Newuidmap.Bridge
