/-
The axiom census for the newuidmap serializer.

Every theorem the serializer page and the write-request boundary rest on is
reported here. `run.sh` elaborates this file and requires each report to name
only the repository's allowed axioms, with no `sorryAx`.
-/
import Sealean.Newuidmap.Serialize

#print axioms Sealean.Newuidmap.ulongDigits_eq
#print axioms Sealean.Newuidmap.bufsize_eq
#print axioms Sealean.Newuidmap.digitByte_toNat
#print axioms Sealean.Newuidmap.isDigitByte_digitByte
#print axioms Sealean.Newuidmap.digitValue_digitByte
#print axioms Sealean.Newuidmap.digitBytes_all_digits
#print axioms Sealean.Newuidmap.digitCount_pos
#print axioms Sealean.Newuidmap.two_pow_64_le_ten_pow_20
#print axioms Sealean.Newuidmap.digitCount_le_twenty
#print axioms Sealean.Newuidmap.digitCount_le_ulongDigits
#print axioms Sealean.Newuidmap.encodeRow_length
#print axioms Sealean.Newuidmap.encodeRow_length_pos
#print axioms Sealean.Newuidmap.encode_length
#print axioms Sealean.Newuidmap.encodeRow_length_le
#print axioms Sealean.Newuidmap.encode_length_le
#print axioms Sealean.Newuidmap.encode_length_add_one_le_bufsize
#print axioms Sealean.Newuidmap.encode_length_lt_bufsize
#print axioms Sealean.Newuidmap.bytesValue_map_digitByte
#print axioms Sealean.Newuidmap.bytesValue_digitBytes
#print axioms Sealean.Newuidmap.digitsRun_digits
#print axioms Sealean.Newuidmap.digitsRun_append_sep
#print axioms Sealean.Newuidmap.digitsRun_digitBytes
#print axioms Sealean.Newuidmap.parseField_digitBytes
#print axioms Sealean.Newuidmap.parseRow_encodeRow
#print axioms Sealean.Newuidmap.decodeRowsAux_encode
#print axioms Sealean.Newuidmap.decode_encode
#print axioms Sealean.Newuidmap.encode_injective
#print axioms Sealean.Newuidmap.eq_of_map_swap_eq_self
#print axioms Sealean.Newuidmap.encode_swap_ne
#print axioms Sealean.Newuidmap.seprintfStep_fit
#print axioms Sealean.Newuidmap.seprintfStep_advance
#print axioms Sealean.Newuidmap.loopEncode_fit
#print axioms Sealean.Newuidmap.loopEncode_from_zero
#print axioms Sealean.Newuidmap.decode_nil
#print axioms Sealean.Newuidmap.decode_rejects_blank_row
#print axioms Sealean.Newuidmap.decode_rejects_missing_newline
#print axioms Sealean.Newuidmap.decode_rejects_missing_field
#print axioms Sealean.Newuidmap.decode_rejects_non_digit
#print axioms Sealean.Newuidmap.encode_sampleRows
#print axioms Sealean.Newuidmap.decode_sampleBytes
#print axioms Sealean.Newuidmap.encode_sampleRows_swap_ne
#print axioms Sealean.Newuidmap.loopEncode_emits

-- executable observations only; the theorems above are the contract
#guard decide (Sealean.Newuidmap.decode (Sealean.Newuidmap.encode Sealean.Newuidmap.sampleRows)
                = some Sealean.Newuidmap.sampleRows)
#guard decide (Sealean.Newuidmap.encode Sealean.Newuidmap.sampleRows
                = Sealean.Newuidmap.sampleBytes)
#guard decide (Sealean.Newuidmap.loopEncode 0 (Sealean.Newuidmap.bufsize 2)
                 Sealean.Newuidmap.sampleRows
               = some (47, Sealean.Newuidmap.encode Sealean.Newuidmap.sampleRows))
#guard (Sealean.Newuidmap.sampleBytes.length == 47)
#guard (Sealean.Newuidmap.bufsize 2 == 133)
