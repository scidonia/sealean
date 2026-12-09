/-
The public source-level ABI theorem of the shipped JSON parser: the concrete
source entry satisfies the contract fixed in `Sealean/C/Source/Theorem.lean`,
with the caller-visible header, committed tape prefix, decoded observation and
reference-policy content exposed as their own statements.
-/

import Sealean.C.Source.HelperRuns

set_option maxRecDepth 1000000

namespace Sealean.C.Source

open Sealean (Val Mem Block Offset)
open Sealean.Json
open Sealean.Examples

private theorem public_decode_of_summary {m : Mem} {tb : Block} {to' : Offset}
    {bs : Bytes} {cap : Nat}
    (h30 : bs.length < 2 ^ 30)
    (h0 : m.load .u64 tb to' =
      .ok (.int (Json.Abi.statusCode (refStatus bs cap) : Int)))
    (h1 : m.load .u64 tb (to' + 8) = .ok (.int (publicCount bs cap : Int)))
    (hrec : tapeRecords m tb (to' + 16)
      ((refLex bs).take (refLexCount bs cap))) :
    publicWords m tb to' bs cap ∧
      decodePublicResult m tb to' = some (cEntryObservation bs cap) := by
  sorry

example :
    publicWords finalMem 2 0 wsNull 3 ∧
      decodePublicResult finalMem 2 0 = some (cEntryObservation wsNull 3) := by
  sorry

private theorem source_entry_public_data (cap : Nat) (bs : Bytes)
    (args : List Val) (m : Mem) (hcall : sourceAdmittedCall cap bs args m) :
    ∃ r : SourceResult,
      CReturns shippedProgram "json_parse" args m r ∧
      r.v = .int (Json.Abi.statusCode (refStatus bs cap) : Int) ∧
      AllMaximalSourceRunsReturn shippedProgram "json_parse" args m r ∧
      (∃ (db tb : Block) (do' to' : Offset) (n : Nat),
        args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
        n = bs.length ∧
        jsonFrame m r.mem tb to' (8 * cap) ∧
        (∀ i, i < n → r.mem.cell? db (do' + i) = m.cell? db (do' + i)) ∧
        publicWords r.mem tb to' bs cap ∧
        tapeRecords r.mem tb (to' + 16)
          ((refLex bs).take (refLexCount bs cap)) ∧
        DecodePublicResult args r = ReferenceResult bs cap) := by
  sorry

theorem shipped_json_parse_c_correct : ShippedJsonParseCCorrect := by
  sorry

theorem shipped_json_parse_c_public_decode (cap : Nat) (bs : Bytes)
    (args : List Val) (m : Mem)
    (hcall : SourceAdmittedCall shippedProgram args m bs cap) :
    ∃ r : SourceResult, ∃ (db tb : Block) (do' to' : Offset) (n : Nat),
      CReturns shippedProgram "json_parse" args m r ∧
      args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
      n = bs.length ∧
      publicWords r.mem tb to' bs cap ∧
      tapeRecords r.mem tb (to' + 16)
        ((refLex bs).take (refLexCount bs cap)) ∧
      DecodePublicResult args r = ReferenceResult bs cap := by
  sorry

theorem shipped_json_parse_c_reference_agreement (cap : Nat) (bs : Bytes)
    (args : List Val) (m : Mem)
    (hcall : SourceAdmittedCall shippedProgram args m bs cap) :
    ∃ r : SourceResult,
      DecodePublicResult args r = ReferenceResult bs cap ∧
      (refStatus bs cap = .ok →
        (cEntryObservation bs cap).status = .ok ∧
          (cEntryObservation bs cap).tokens = refLex bs ∧
          ∃ w : JValue, walkValidDocument bs w ∧
            withinLimits ⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩ bs w) ∧
      (refStatus bs cap ≠ .ok →
        (cEntryObservation bs cap).status = refStatus bs cap ∧
          (cEntryObservation bs cap).refusal = some ⟨0, 0, 0, 0⟩) := by
  sorry

theorem shipped_json_parse_c_witness :
    (∃ r : SourceResult,
      CReturns shippedProgram "json_parse" callArgs callInit r ∧
      r.v = .int 0 ∧
      DecodePublicResult callArgs r = ReferenceResult wsNull 3) ∧
    (∃ r : SourceResult,
      CReturns shippedProgram "json_parse"
        [.ptr 1 0, .int 6, .ptr 2 0, .int 2]
        (fullWitnessMem wsNull 2) r ∧
      r.v = .int 4 ∧
      DecodePublicResult [.ptr 1 0, .int 6, .ptr 2 0, .int 2] r =
        ReferenceResult wsNull 2) := by
  sorry

/-! ## Axiom census -/

#print axioms Sealean.C.Source.shipped_json_parse_c_correct
#print axioms Sealean.C.Source.shipped_json_parse_c_public_decode
#print axioms Sealean.C.Source.shipped_json_parse_c_reference_agreement
#print axioms Sealean.C.Source.shipped_json_parse_c_witness

end Sealean.C.Source
