/-
The axiom census and executable fixtures for the newuidmap verifier composition.

Every theorem this module states is reported here. `run.sh` elaborates this
file and requires each report to name only the repository's allowed axioms, with
no `sorryAx`. The `#guard` rows evaluate the executable check on the literal
request fields; they are evaluator-level checks, not kernel evidence, and the
kernel witnesses live in `Sealean/Newuidmap/Verify.lean`.
-/
import Sealean.Newuidmap.Verify

open Sealean.Newuidmap

/-! ## Axiom census -/

#print axioms Sealean.Newuidmap.verifyRange_true_iff
#print axioms Sealean.Newuidmap.verifyRange_eq_false_iff
#print axioms Sealean.Newuidmap.verifyRange_sound
#print axioms Sealean.Newuidmap.verifyRows_some_iff
#print axioms Sealean.Newuidmap.verifyRows_none_iff
#print axioms Sealean.Newuidmap.verifyInputs_some_iff
#print axioms Sealean.Newuidmap.verifyInputs_none_iff
#print axioms Sealean.Newuidmap.verifyInputs_authorized
#print axioms Sealean.Newuidmap.verifyInputs_endpointRepresentable
#print axioms Sealean.Newuidmap.verify_of_nameBytes_at_caller
#print axioms Sealean.Newuidmap.authorized_of_nameBytes_at_caller
#print axioms Sealean.Newuidmap.twoRowFile_sound
#print axioms Sealean.Newuidmap.emptyFile_sound
#print axioms Sealean.Newuidmap.gappedFile_not_sound
#print axioms Sealean.Newuidmap.alicePlugin_sound
#print axioms Sealean.Newuidmap.alicePlugin_tie
#print axioms Sealean.Newuidmap.nameAt_nameMem
#print axioms Sealean.Newuidmap.twoRowKernelPost
#print axioms Sealean.Newuidmap.Verifier.ofFile
#print axioms Sealean.Newuidmap.Verifier.ofNss

/-! ## Executable fixtures -/

#guard decide (verifyInputs twoRowVerifier [row100, row102] =
  some [parsedRow100, parsedRow102])
#guard decide (verifyRows twoRowVerifier [parsedRow100, parsedRow102] =
  some [parsedRow100, parsedRow102])
#guard decide (verifyRange twoRowVerifier (rangeAt 300 3) = false)
#guard decide (verifyRange twoRowVerifier (rangeAt 100 0) = false)
#guard decide (verifyInputs emptyVerifier
  [⟨['1','0','0','0'], ['1','0','0','0'], ['1']⟩] = some [⟨1000, 1000, 1⟩])
#guard decide (verifyInputs twoRowVerifier [row100, row105] = none)
#guard decide (verifyInputs twoRowVerifier [row105, row100] = none)
#guard decide (verifyInputs nssVerifier [row100] = some [parsedRow100])
#guard decide (parseRows [row100, row102] = some [parsedRow100, parsedRow102])
#guard decide (verifyRows twoRowVerifier [parsedRow100] = some [parsedRow100])
