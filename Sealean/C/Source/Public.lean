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
  have hwords : publicWords m tb to' bs cap := by
    refine ⟨?_, h1⟩
    simpa [Json.statusWord_publicHeader] using h0
  refine ⟨hwords, ?_⟩
  by_cases hst : refStatus bs cap = .ok
  · have hcnt : publicCount bs cap = refLexCount bs cap := by
      unfold publicCount Examples.tapeCountWord
      rw [if_pos hst]
    have hrecP : tapeRecords m tb (to' + 16)
        ((refLex bs).take (publicCount bs cap)) := by
      simpa [hcnt] using hrec
    exact Json.decodePublicResult_public h30 hwords hrecP
  · have hcnt : publicCount bs cap = 0 := by
      unfold publicCount Examples.tapeCountWord
      rw [if_neg hst]
    have hrecP : tapeRecords m tb (to' + 16)
        ((refLex bs).take (publicCount bs cap)) := by
      rw [hcnt]
      intro k tk hk
      simp [List.get?] at hk
    exact Json.decodePublicResult_public h30 hwords hrecP

example :
    publicWords finalMem 2 0 wsNull 3 ∧
      decodePublicResult finalMem 2 0 = some (cEntryObservation wsNull 3) := by
  obtain ⟨-, hw0, hw1, -, hdec, -⟩ := json_parse_first_call
  have hcnt : publicCount wsNull 3 = 1 := by
    unfold publicCount Examples.tapeCountWord
    rw [if_pos wsNull_reference.1]
    unfold Sealean.Examples.refLexCount
    rw [wsNull_reference.2.1]
    decide
  constructor
  · refine ⟨?_, ?_⟩
    · rw [Json.statusWord_publicHeader, wsNull_reference.1]
      have hs : Json.Abi.statusCode (.ok : Json.Status) = 0 := rfl
      rw [hs]
      simpa using hw0
    · rw [hcnt]
      simpa using hw1
  · simpa [DecodePublicResult, callArgs] using hdec

private theorem source_entry_public_data (p : Program)
    (hentry : EntryCompositionShape p) (hhelp : SourceHelperRuns p)
    (cap : Nat) (bs : Bytes) (args : List Val) (m : Mem)
    (hcall : sourceAdmittedCall cap bs args m) :
    ∃ r : SourceResult,
      CReturns p "json_parse" args m r ∧
      r.v = .int (Json.Abi.statusCode (refStatus bs cap) : Int) ∧
      AllMaximalSourceRunsReturn p "json_parse" args m r ∧
      (∃ (db tb : Block) (do' to' : Offset) (n : Nat),
        args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
        n = bs.length ∧
        jsonFrame m r.mem tb to' (8 * cap) ∧
        (∀ i, i < n → r.mem.cell? db (do' + i) = m.cell? db (do' + i)) ∧
        publicWords r.mem tb to' bs cap ∧
        tapeRecords r.mem tb (to' + 16)
          ((refLex bs).take (refLexCount bs cap)) ∧
        DecodePublicResult args r = ReferenceResult bs cap) := by
  have hcallKeep := hcall
  obtain ⟨_, _, _, _, n0, _, hn0, h2, _, _, _, hinp, _, _⟩ := hcallKeep
  obtain ⟨h30₀, -, -⟩ := hinp
  have h30 : bs.length < 2 ^ 30 := hn0 ▸ h30₀
  have hsum : SourceSummarySteps p cap bs args m :=
    Sealean.C.Source.sourceSummarySteps_holds p cap bs args m hhelp hcall
  obtain ⟨r, hCR, hv, hAll, db, tb, do', to', n, hargs, hn, hframe16, hin, hother,
    hload0, hload1, htape⟩ :=
    sourceSummarySteps_CReturns p cap bs args m hentry hcall hsum
  have hpub : publicWords r.mem tb to' bs cap ∧
      decodePublicResult r.mem tb to' = some (cEntryObservation bs cap) :=
    public_decode_of_summary h30 hload0 hload1 htape
  refine ⟨r, hCR, hv, hAll, db, tb, do', to', n, hargs, hn, ?_, hin, hpub.1, htape, ?_⟩
  · exact jsonFrame_mono hframe16 (Json.frame_length_le_cap bs h2)
  · rw [hargs]
    simpa [DecodePublicResult, ReferenceResult] using hpub.2

theorem publicContract_of_helper_runs (p : Program)
    (hentry : EntryCompositionShape p) (hhelp : SourceHelperRuns p) :
    PublicContract p := by
  unfold PublicContract
  intro args m bs cap hcall
  obtain ⟨r, hCR, hv, hAll, db, tb, do', to', n, hargs, hn, hframe, hin, hwords,
    htape, hdec⟩ :=
    source_entry_public_data p hentry hhelp cap bs args m hcall.2
  exact ⟨r, hCR, hAll, ⟨db, tb, do', to', n, cap, hargs, hframe, hin⟩, hv, hdec⟩

theorem shipped_json_parse_c_correct : ShippedJsonParseCCorrect :=
  publicContract_of_helper_runs shippedProgram entryCompositionShape_shipped
    sourceHelperRuns_shipped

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
  obtain ⟨r, hCR, -, -, db, tb, do', to', n, hargs, hn, -, -, hwords, htape, hdec⟩ :=
    source_entry_public_data shippedProgram entryCompositionShape_shipped
      sourceHelperRuns_shipped cap bs args m hcall.2
  exact ⟨r, db, tb, do', to', n, hCR, hargs, hn, hwords, htape, hdec⟩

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
  obtain ⟨r, -, -, -, hblock⟩ :=
    source_entry_public_data shippedProgram entryCompositionShape_shipped
      sourceHelperRuns_shipped cap bs args m hcall.2
  obtain ⟨db, tb, do', to', n, hargs, hn, hframe, hin, hwords, htape, hdec⟩ := hblock
  refine ⟨r, hdec, ?_, ?_⟩
  · intro hst
    exact ⟨by simp [Json.cEntryObservation, hst],
      by simp [Json.cEntryObservation, hst], Json.refStatus_ok_witness hst⟩
  · intro hne
    exact ⟨by simp [Json.cEntryObservation, hne],
      by simp [Json.cEntryObservation, hne]⟩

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
  constructor
  · obtain ⟨r, hCR, -, -, hv, hdec⟩ :=
      shipped_json_parse_c_correct callArgs callInit wsNull 3 call_admitted
    refine ⟨r, hCR, ?_, hdec⟩
    have hv' : r.v = .int (Json.Abi.statusCode (refStatus wsNull 3) : Int) := hv
    rw [wsNull_reference.1] at hv'
    have hs : Json.Abi.statusCode (.ok : Json.Status) = 0 := rfl
    rw [hs] at hv'
    simpa using hv'
  · obtain ⟨r, hCR, -, -, hv, hdec⟩ :=
      shipped_json_parse_c_correct [.ptr 1 0, .int 6, .ptr 2 0, .int 2]
        (fullWitnessMem wsNull 2) wsNull 2
        ⟨shippedProgram_entry,
          by simpa [wsNull] using
            fullWitnessSourceCall wsNull 2 (by decide) (by decide) (by decide)⟩
    refine ⟨r, hCR, ?_, hdec⟩
    have hv' : r.v = .int (Json.Abi.statusCode (refStatus wsNull 2) : Int) := hv
    rw [wsNull_reference.2.2.2.1] at hv'
    have hs : Json.Abi.statusCode (.outOfCapacity : Json.Status) = 4 := rfl
    rw [hs] at hv'
    simpa using hv'

/-! ## Axiom census -/

#print axioms Sealean.C.Source.publicContract_of_helper_runs
#print axioms source_entry_public_data
#print axioms Sealean.C.Source.shipped_json_parse_c_correct
#print axioms Sealean.C.Source.shipped_json_parse_c_public_decode
#print axioms Sealean.C.Source.shipped_json_parse_c_reference_agreement
#print axioms Sealean.C.Source.shipped_json_parse_c_witness

end Sealean.C.Source
