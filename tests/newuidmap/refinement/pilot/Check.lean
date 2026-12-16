/-
The kernel census and the checked witnesses of the pilot flow refinement.

`tests/newuidmap/refinement/pilot/run.sh` requires exactly one `#print axioms`
report per name below, each naming only `propext`, `Classical.choice`,
`Quot.sound` or no axiom at all, and no `sorryAx` anywhere. The `#guard` rows
inhabit `get_my_pwent`'s four fallback branches and `cRangeCount`'s residues; the
`example`s apply the entry, refusal and failure statements at the model's
checked fixtures and state the three flow witnesses. This file defines nothing;
it is elaborated with `lake env lean`.
-/
import Sealean.Newuidmap.RefinementPilot

namespace Sealean.Newuidmap

/-! ## The census -/

#print axioms callerSnapshot_uid
#print axioms callerSnapshot_name
#print axioms cGetMyPwent_none_iff
#print axioms cGetMyPwent_uid
#print axioms cGetMyPwent_caller
#print axioms cRangeCount_eq
#print axioms cRangeCount_shape
#print axioms cRangeCount_reject
#print axioms cRangeCount_of_shape
#print axioms cGetMapRanges_entry_reject
#print axioms cEntry_readShape
#print axioms cLoopEncode_rows
#print axioms cPilotFlow_delivered_of_verify
#print axioms cPilotFlow_delivered
#print axioms cPilotFlow_parseReject
#print axioms cPilotFlow_verifyReject
#print axioms cPilotFlow_scanReject
#print axioms cPilotFlow_mapAllocReject
#print axioms cPilotFlow_allocFailure
#print axioms cPilotFlow_writeFailure
#print axioms pilotFlow_write_witness
#print axioms pilotFlow_selfmap_request
#print axioms pilotFlow_reject_gapped

/-! ## L2/L3: `get_my_pwent`'s fallback branches -/

#guard decide (cGetMyPwent none (fun _ => none)
  (fun u => some ⟨"alice", u⟩) 1000 = some ⟨"alice", 1000⟩)
#guard decide (cGetMyPwent (some "") (fun _ => none)
  (fun u => some ⟨"alice", u⟩) 1000 = some ⟨"alice", 1000⟩)
#guard decide (cGetMyPwent (some "alice") (fun _ => some ⟨"alice", 1000⟩)
  (fun _ => none) 1000 = some ⟨"alice", 1000⟩)
#guard decide (cGetMyPwent (some "bob") (fun _ => some ⟨"eve", 1001⟩)
  (fun u => some ⟨"alice", u⟩) 1000 = some ⟨"alice", 1000⟩)

#guard decide (cGetMyPwent (some "bob") (fun _ => some ⟨"eve", 1001⟩)
  (fun _ => none) 1000 = none)

/-! ## L4/L5: the caller's snapshot -/

example : (cGetMyPwent (some "alice") (fun _ => some ⟨"alice", 1000⟩)
    (fun u => some ⟨"alice", u⟩) 1000).map (fun pw => pw.uid) = some 1000 := by
  decide

example : (cGetMyPwent (some "alice") (fun _ => some ⟨"alice", 1000⟩)
    (fun u => some ⟨"alice", u⟩) 1000).map (fun pw => pw.name) = some "alice" := by
  decide

example : (callerSnapshot ⟨"alice", 1000⟩).uid = 1000 ∧
    ("alice" : String) ∈ (callerSnapshot ⟨"alice", 1000⟩).names :=
  ⟨callerSnapshot_uid _, callerSnapshot_name _⟩

/-! ## L6/L7/L8: the entry's range count -/

#guard decide (cRangeCount 4 = 1)
#guard decide (cRangeCount 5 = 1)
#guard decide (cRangeCount 8 = 2)

example : cRangeCount 8 * 3 = 8 - 2 ∧ 0 ≤ cRangeCount 8 :=
  cRangeCount_shape (by decide) (by decide)

example : cRangeCount 4 * 3 ≠ 4 - 2 :=
  cRangeCount_reject (argc := 4) (by decide)

/-! ## L9: the read shape and the entry refusal -/

example : cRangeCount (8 : Int) = (2 : Int) :=
  (cRangeCount_of_shape (argc := 8) (n := 2) (by decide)).1

example : 0 ≤ cRangeCount (8 : Int) ∧
    ([row100, row102].length = (cRangeCount (8 : Int)).toNat) ∧
    cRangeCount (8 : Int) * 3 = (8 : Int) - 2 :=
  cEntry_readShape (argcC := 8) (argv := [row100, row102]) (by decide)

example : cGetMapRanges (cRangeCount (4 : Int)) (4 - 2) [row100] true = none :=
  cGetMapRanges_entry_reject [row100] true (Or.inr (by decide))

example : cGetMapRanges (cRangeCount (1 : Int)) (1 - 2) [] true = none :=
  cGetMapRanges_entry_reject [] true (Or.inl (by decide))

/-! ## L11: the serializer's product -/

#guard decide (cLoopEncode 0 (cBufsize 2) (RowsToC [parsedRow100, parsedRow102]) =
  some ((requestBytes [parsedRow100, parsedRow102]).length,
    requestBytes [parsedRow100, parsedRow102]))

/-! ## L14: the refused parse -/

example : cPilotFlow pilotTwoRow 1 3
    [⟨['4','2','9','4','9','6','7','2','9','5'], ['0'], ['1']⟩]
    true Mem.empty [] = .noRequest :=
  (cPilotFlow_parseReject (v := pilotTwoRow)
    (is := [⟨['4','2','9','4','9','6','7','2','9','5'], ['0'], ['1']⟩])
    (ranges := 1) (argc := 3) (hlo := by decide) (hlen := by decide)
    (hargc := by decide) (hM := by decide) (m := Mem.empty) (steps := [])).1

/-! ## L15/L16: the verify and scan refusals -/

example : cPilotFlow pilotGapped 1 3 [gapInputs] true Mem.empty [] = .noRequest := by
  have hparse : parseRows [gapInputs] = some [⟨300, 300, 3⟩] := by decide
  have hrow : cVerifyRange pilotGapped (⟨300, 300, 3⟩ : ParsedRow).toC = false := by
    rw [verifyRange_refines]
    refine (verifyRange_eq_false_iff _ _).mpr (Or.inr ⟨?_, ?_⟩)
    · rw [show pilotGapped.nss = none from rfl,
          show pilotGapped.file = FileBackend.scan alice gappedRows from rfl,
          show pilotGapped.owner = "alice" from rfl,
          haveSubUids_file]
      exact pilot_scan_gapped
    · intro h
      exact absurd h.1 (by decide)
  have hcheck : cVerifyRanges pilotGapped (RowsToC [⟨300, 300, 3⟩]) = false := by
    simp [cVerifyRanges, RowsToC, hrow]
  exact (cPilotFlow_verifyReject (v := pilotGapped) (is := [gapInputs])
    (rs := [⟨300, 300, 3⟩]) hparse hcheck
    (ranges := 1) (argc := 3) (hlo := by decide) (hlen := by decide)
    (hargc := by decide) (m := Mem.empty) (steps := [])).1

example : cPilotFlow pilotGapped 1 3 [gapInputs] true Mem.empty [] = .noRequest ∧
    newuidmapWrite pilotGapped [gapInputs] Mem.empty = .rejected ∧
    ¬ WriteResult.IsRequest (newuidmapWrite pilotGapped [gapInputs] Mem.empty) := by
  have h := cPilotFlow_scanReject (snap := alice) (rows := gappedRows)
    (owner := "alice") (hcoh := pilot_gapped_coherent) (howner := by decide)
    (is := [gapInputs]) (rs := [⟨300, 300, 3⟩]) (hparse := by decide)
    (hmiss := ⟨⟨300, 300, 3⟩, by simp, pilot_scan_gapped, by decide⟩)
    (ranges := 1) (argc := 3) (hlo := by decide) (hlen := by decide)
    (hargc := by decide) (m := Mem.empty) (steps := [])
  simpa only [pilotGapped] using h

/-! ## L17: the row-array allocation -/

#guard decide (cPilotFlow pilotTwoRow 2 6 [row100, row102] false Mem.empty [] =
  .noRequest)

/-! ## L18: the buffer allocation -/

example : cPilotFlow pilotTwoRow 2 6 [row100, row102] true occupiedHeap [.wrote 6] =
    .allocFailure := by
  have h := (cPilotFlow_allocFailure (snap := alice) (rows := coverRows)
    (owner := "alice") (hcoh := pilot_coverRows_coherent) (howner := by decide)
    (is := [row100, row102]) (rs := [parsedRow100, parsedRow102])
    (hparse := by decide) (hgrant := pilot_coverRows_grant)
    (ranges := 2) (argc := 6) (hlo := by decide) (hlen := by decide)
    (hargc := by decide) (m := occupiedHeap) (hm := by decide)
    (steps := [.wrote 6])).1
  simpa only [pilotTwoRow] using h

/-! ## L19: the write failure -/

example : cPilotFlow pilotTwoRow 2 6 [row100, row102] true Mem.empty [.failed] =
    .writeFailure (RowsToC [parsedRow100, parsedRow102])
      (requestBytes [parsedRow100, parsedRow102]) (-1) := by
  have h := (cPilotFlow_writeFailure (snap := alice) (rows := coverRows)
    (owner := "alice") (hcoh := pilot_coverRows_coherent) (howner := by decide)
    (is := [row100, row102]) (rs := [parsedRow100, parsedRow102])
    (hparse := by decide) (hgrant := pilot_coverRows_grant)
    (ranges := 2) (argc := 6) (hlo := by decide) (hlen := by decide)
    (hargc := by decide) (m := Mem.empty) (hm := by decide)
    (steps := [.failed]) (written := 0)
    (hfail := by decide) (fd := 1) (env := fun _ => none) (dest := none) (k := .stop)).1
  simpa only [pilotTwoRow] using h

/-! ## L20–L22: the three flow witnesses -/

example : cPilotFlow pilotTwoRow 2 6 [row100, row102] true Mem.empty
    [.wrote (requestBytes [parsedRow100, parsedRow102]).length] =
    .delivered (RowsToC [parsedRow100, parsedRow102])
      (requestBytes [parsedRow100, parsedRow102]) :=
  pilotFlow_write_witness.1

example : cPilotFlow pilotTwoRow 1 3 [selfMapInputs] true Mem.empty
    [.wrote (requestBytes [⟨1000, 1000, 1⟩]).length] =
    .delivered (RowsToC [⟨1000, 1000, 1⟩]) (requestBytes [⟨1000, 1000, 1⟩]) :=
  pilotFlow_selfmap_request.1

example : cPilotFlow pilotGapped 1 3 [gapInputs] true Mem.empty [] = .noRequest ∧
    newuidmapWrite pilotGapped [gapInputs] Mem.empty = .rejected :=
  ⟨pilotFlow_reject_gapped.1, pilotFlow_reject_gapped.2.1⟩

end Sealean.Newuidmap
