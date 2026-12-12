/-
The axiom census for the newuidmap pilot composition.

Every definition and theorem the pilot page rests on is reported here. `run.sh`
elaborates this file and requires each report to name only the repository's
allowed axioms, with no `sorryAx`.
-/
import Sealean.Newuidmap.Pilot

open Sealean.Newuidmap

#print axioms Sealean.Newuidmap.pilotVerifier
#print axioms Sealean.Newuidmap.pilotTwoRow
#print axioms Sealean.Newuidmap.pilotGapped
#print axioms Sealean.Newuidmap.selfMapInputs
#print axioms Sealean.Newuidmap.gapInputs
#print axioms Sealean.Newuidmap.pilotVerifier_fields
#print axioms Sealean.Newuidmap.pilot_coverRows_coherent
#print axioms Sealean.Newuidmap.pilot_gapped_coherent
#print axioms Sealean.Newuidmap.pilot_scan_selfmap
#print axioms Sealean.Newuidmap.pilot_scan_gapped
#print axioms Sealean.Newuidmap.pilot_coverRows_grant
#print axioms Sealean.Newuidmap.pilot_file_authorized
#print axioms Sealean.Newuidmap.pilot_inputs_of_scan
#print axioms Sealean.Newuidmap.pilot_accepted_request
#print axioms Sealean.Newuidmap.pilot_compose
#print axioms Sealean.Newuidmap.pilot_rejected
#print axioms Sealean.Newuidmap.pilot_write_witness
#print axioms Sealean.Newuidmap.pilot_selfmap_request
#print axioms Sealean.Newuidmap.pilot_reject_gapped

/-! ## Executable fixtures -/

#guard decide (parseRows [row100, row102] = some [parsedRow100, parsedRow102])
#guard decide (parseRows [gapInputs] = some [⟨300, 300, 3⟩])
#guard decide (parseRows [selfMapInputs] = some [⟨1000, 1000, 1⟩])
#guard decide (RowsToC [parsedRow100, parsedRow102] = [⟨1000, 100, 2⟩, ⟨1001, 102, 2⟩])
#guard decide (decode (requestBytes [parsedRow100, parsedRow102]) = some (RowsToC [parsedRow100, parsedRow102]))
#guard decide (decode (requestBytes [⟨1000, 1000, 1⟩]) = some (RowsToC [⟨1000, 1000, 1⟩]))
#guard decide (requestBytes [⟨1000, 1000, 1⟩] = [49, 48, 48, 48, 32, 49, 48, 48, 48, 32, 49, 10])
