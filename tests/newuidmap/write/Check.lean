/-
The axiom census for the newuidmap write request.

Every theorem the write-request page and the `write_full` boundary rest on is
reported here. `run.sh` elaborates this file and requires each report to name
only the repository's allowed axioms, with no `sorryAx`.
-/
import Sealean.Newuidmap.Write

open Sealean.Newuidmap

#print axioms Sealean.Newuidmap.mem_alloc_block
#print axioms Sealean.Newuidmap.mem_alloc_blocks_self
#print axioms Sealean.Newuidmap.mem_writeBytes_spec
#print axioms Sealean.Newuidmap.alloc_writeBytes_data
#print axioms Sealean.Newuidmap.mem_writeBytes_fresh
#print axioms Sealean.Newuidmap.loopEncode_rows
#print axioms Sealean.Newuidmap.RowsToC_length
#print axioms Sealean.Newuidmap.rowsBounded_toC_of_parseRows
#print axioms Sealean.Newuidmap.bufsize_eq_bufSize
#print axioms Sealean.Newuidmap.requestBytes_length_lt_bufSize
#print axioms Sealean.Newuidmap.loopEncode_request
#print axioms Sealean.Newuidmap.loopEncode_request_emits
#print axioms Sealean.Newuidmap.bytesAt_writeBytes
#print axioms Sealean.Newuidmap.writeMapping_exists_of_bounded
#print axioms Sealean.Newuidmap.writeMapping_spec
#print axioms Sealean.Newuidmap.writeMapping_none_iff
#print axioms Sealean.Newuidmap.xmallocExit_of_writeMapping_none
#print axioms Sealean.Newuidmap.newuidmapWrite_rejected
#print axioms Sealean.Newuidmap.newuidmapWrite_allocFailure
#print axioms Sealean.Newuidmap.newuidmapWrite_requested
#print axioms Sealean.Newuidmap.newuidmapWrite_request_verify
#print axioms Sealean.Newuidmap.newuidmapWrite_request_writeMapping
#print axioms Sealean.Newuidmap.writeRequest_authorized
#print axioms Sealean.Newuidmap.writeRequest_post
#print axioms Sealean.Newuidmap.writeRequest_step
#print axioms Sealean.Newuidmap.writeRequest_rejected
#print axioms Sealean.Newuidmap.writeRequest_allocFailure
#print axioms Sealean.Newuidmap.writeFullVerified

/-! ## Executable fixtures -/

#guard decide (decode (requestBytes [parsedRow100, parsedRow102]) =
  some (RowsToC [parsedRow100, parsedRow102]))
#guard decide ((requestBytes [parsedRow100, parsedRow102]).length = 22)
#guard decide (requestBytes [⟨1000, 1000, 1⟩] =
  [49, 48, 48, 48, 32, 49, 48, 48, 48, 32, 49, 10])
#guard decide (verifyInputs twoRowVerifier [row100, row102] =
  some [parsedRow100, parsedRow102])
#guard decide (verifyInputs twoRowVerifier [row105] = none)
#guard decide (bufsize 2 = bufSize 2)
#guard decide (bufSize 1 = 67)
