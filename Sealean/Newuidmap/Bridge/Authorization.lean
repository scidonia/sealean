/-
The authorization bridge: the decision `verify_range` and `verify_ranges`
compute once the `have_sub_uids` call is abstracted to its total answer, the
policy decision it refines to, the rejection cases, and the executor facts that
keep a non-empty request from reaching a decision.

The backend call is an interface, not a step: `have_sub_uids` reaches the NSS
plugin through an indirect call and the file backend through the store, and
neither layer is modelled here. `BackendAnswers` names the total function the
call obtains, and `BackendAgrees` says it is the transcription's answer. Under
that premise the C branch order and the model's `verifyRange` agree for every
`CMapRange`, so acceptance implies `Authorized`, and a positive answer covers
the interval by the verifier's snapshot-owned rows.

The executor facts are stated rather than assumed away. The frame-layout
repair sizes a frame by the cursor-alignment rule the `.decl` instruction uses:
`have_sub_uids`'s frame reserves 48 bytes for its return/parameter area and the
aligned placements `h` at 32, `found` at 40 and `status` at `alignTo 41 4 = 44`
through 48. The regression theorem `haveSubUids_frame_fits` pins that extent,
Behind the frame are the interface obstruction facts: the name has a
registered signature and no frozen extern row, the uninterpreted transition
faults on it, and an indirect call through a designator outside the function
table faults `invalidPointer`. Both layers are recorded; neither is attributed
to the other.
-/
import Sealean.Newuidmap.Refinement
import Sealean.C.Source.Admission.Exec
import Sealean.C.Source.ExternStep
import Sealean.C.Source.Typing

namespace Sealean.Newuidmap.Bridge

open Sealean Sealean.C.Source Sealean.C.Source.Admission
open Sealean.Newuidmap

/-! ## The interface -/

/-- The total answer function the `have_sub_uids` call obtains: the interval's
start and count, and whether the caller may map it. -/
abbrev BackendAnswers : Type := Nat → Nat → Bool

/-- The backend agreement premise: the answer the C call obtains is the
transcription's `haveSubUids` answer at every interval. Totality is part of the
interface — the executor does not return an answer for a non-empty request, it
faults — so the premise is what a faithful call would supply. -/
def BackendAgrees (v : Verifier) (ans : BackendAnswers) : Prop :=
  ∀ start count, ans start count = haveSubUids v.nss v.file v.owner start count

/-- `verify_range`'s branch order with the backend call abstracted to its
answer: an empty request is refused, a positive answer authorizes, the singleton
self-map authorizes, and everything else is refused. -/
def cVerifyRangeWith (ans : BackendAnswers) (uid : Nat) (r : CMapRange) : Bool :=
  if r.count = 0 then false
  else if ans r.lower r.count = true then true
  else if r.count = 1 ∧ uid = r.lower then true
  else false

/-- `verify_ranges`' all-pass traversal with the backend call abstracted. -/
def cVerifyRangesWith (ans : BackendAnswers) (uid : Nat) (rs : List CMapRange) : Bool :=
  match rs with
  | [] => true
  | r :: rs => cVerifyRangeWith ans uid r && cVerifyRangesWith ans uid rs

/-! ## The decision -/

/-- The conditioned decision equals the C transcription's. -/
theorem cVerifyRangeWith_eq (v : Verifier) (ans : BackendAnswers)
    (hans : BackendAgrees v ans) (r : CMapRange) :
    cVerifyRangeWith ans v.snap.uid r = cVerifyRange v r := by
  unfold cVerifyRangeWith cVerifyRange
  rw [hans r.lower r.count]

/-- The conditioned decision equals the model decision at the policy
boundary. -/
theorem cVerifyRangeWith_refines (v : Verifier) (ans : BackendAnswers)
    (hans : BackendAgrees v ans) (r : CMapRange) :
    cVerifyRangeWith ans v.snap.uid r = verifyRange v (MapRange.ofC r) := by
  rw [cVerifyRangeWith_eq v ans hans r, verifyRange_refines]

/-- Acceptance implies `Authorized`. -/
theorem cVerifyRangeWith_accept_authorized {v : Verifier} {ans : BackendAnswers}
    (hans : BackendAgrees v ans) {r : CMapRange}
    (h : cVerifyRangeWith ans v.snap.uid r = true) :
    Authorized v.rows v.snap (MapRange.ofC r) := by
  have h' := h
  rw [cVerifyRangeWith_refines v ans hans r] at h'
  exact verifyRange_sound h'

/-- A positive backend answer covers the interval by snapshot-owned rows. -/
theorem cVerifyRangeWith_backend_covers {v : Verifier} {ans : BackendAnswers}
    (hans : BackendAgrees v ans) {r : CMapRange}
    (h : ans r.lower r.count = true) :
    Covers v.rows v.snap ⟨0, r.lower, r.count⟩ := by
  have h' := h
  rw [hans r.lower r.count] at h'
  exact v.sound r.lower r.count h'

/-! ## Rejections -/

/-- The empty request is refused, whatever the backend says. -/
theorem cVerifyRangeWith_zero (ans : BackendAnswers) (uid : Nat) (r : CMapRange)
    (h : r.count = 0) : cVerifyRangeWith ans uid r = false := by
  simp [cVerifyRangeWith, h]

/-- The model refuses the empty request too. -/
theorem verifyRange_zero (v : Verifier) (r : CMapRange) (h : r.count = 0) :
    verifyRange v (MapRange.ofC r) = false := by
  simp [verifyRange, MapRange.ofC, h]

/-- The count-zero guard is load-bearing: the NSS answer has no zero rule, so an
empty interval can be answered positively. -/
theorem zeroCount_backend_positive :
    ∃ (hh : NssHandle) (file : FileBackend) (owner : String),
      haveSubUids (some hh) file owner 7 0 = true := by
  refine ⟨⟨fun _ _ _ _ => (.success, true), fun _ _ => True⟩,
    ⟨fun _ _ _ => false, []⟩, "o", ?_⟩
  simp [haveSubUids, NssHandle.hasRangeUid]

/-- A negative backend answer rejects a non-empty non-self-map row. -/
theorem cVerifyRangeWith_reject_negative (ans : BackendAnswers) (uid : Nat)
    (r : CMapRange) (hne : r.count ≠ 0) (hfalse : ans r.lower r.count = false)
    (hnot : ¬ (r.count = 1 ∧ uid = r.lower)) :
    cVerifyRangeWith ans uid r = false := by
  unfold cVerifyRangeWith
  by_cases h0 : r.count = 0
  · exact absurd h0 hne
  · by_cases hb : ans r.lower r.count = true
    · rw [hfalse] at hb
      cases hb
    · by_cases hc : r.count = 1 ∧ uid = r.lower
      · exact absurd hc hnot
      · simp [h0, hb, hc]

/-- The model rejects the same negative answer. -/
theorem verifyRange_reject_negative {v : Verifier} {ans : BackendAnswers}
    (hans : BackendAgrees v ans) {r : CMapRange}
    (hfalse : ans r.lower r.count = false)
    (hnot : ¬ (r.count = 1 ∧ r.lower = v.snap.uid)) :
    verifyRange v (MapRange.ofC r) = false := by
  have hfalse' : haveSubUids v.nss v.file v.owner r.lower r.count = false := by
    rw [← hans r.lower r.count]
    exact hfalse
  rw [verifyRange_eq_false_iff]
  refine Or.inr ⟨?_, ?_⟩
  · simpa [MapRange.ofC] using hfalse'
  · simpa [MapRange.ofC] using hnot

/-- A singleton non-self-map row with a negative answer is rejected. -/
theorem cVerifyRangeWith_reject_singleton_other (ans : BackendAnswers) (uid : Nat)
    (r : CMapRange) (hcount : r.count = 1) (hne : uid ≠ r.lower)
    (hfalse : ans r.lower r.count = false) :
    cVerifyRangeWith ans uid r = false := by
  exact cVerifyRangeWith_reject_negative ans uid r (by omega) hfalse
    (fun h => hne h.2)

/-- The singleton self-map is accepted regardless of the backend. -/
theorem cVerifyRangeWith_singleton_selfmap (ans : BackendAnswers) (uid : Nat)
    (r : CMapRange) (hcount : r.count = 1) (huid : uid = r.lower) :
    cVerifyRangeWith ans uid r = true := by
  simp [cVerifyRangeWith, hcount, huid]

/-- On a non-empty non-self-map row the decision is the backend answer, so the
agreement premise is load-bearing. -/
theorem cVerifyRangeWith_is_answer (ans : BackendAnswers) (uid : Nat)
    (r : CMapRange) (hne : r.count ≠ 0)
    (hnot : ¬ (r.count = 1 ∧ uid = r.lower)) :
    cVerifyRangeWith ans uid r = ans r.lower r.count := by
  unfold cVerifyRangeWith
  by_cases h0 : r.count = 0
  · exact absurd h0 hne
  · by_cases hb : ans r.lower r.count = true
    · simp [h0, hb]
    · by_cases hc : r.count = 1 ∧ uid = r.lower
      · exact absurd hc hnot
      · have hfalse : ans r.lower r.count = false := by
          cases h : ans r.lower r.count <;> simp_all
        simp [h0, hc, hfalse]

/-! ## Traversal -/

/-- The conditioned traversal equals the C traversal. -/
theorem cVerifyRangesWith_eq (v : Verifier) (ans : BackendAnswers)
    (hans : BackendAgrees v ans) (rs : List CMapRange) :
    cVerifyRangesWith ans v.snap.uid rs = cVerifyRanges v rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simp only [cVerifyRangesWith, cVerifyRanges]
      rw [cVerifyRangeWith_eq v ans hans r, ih]

/-- A rejected traversal issues no request. -/
theorem cVerifyRangesWith_reject_failstop {v : Verifier} {ans : BackendAnswers}
    (hans : BackendAgrees v ans) {is : List RowInputs} {rs : List ParsedRow}
    (hparse : parseRows is = some rs)
    (hrej : cVerifyRangesWith ans v.snap.uid (RowsToC rs) = false) (m : Mem) :
    newuidmapWrite v is m = .rejected ∧
      ¬ WriteResult.IsRequest (newuidmapWrite v is m) := by
  have hf : cVerifyRanges v (RowsToC rs) = false := by
    rw [← cVerifyRangesWith_eq v ans hans (RowsToC rs)]
    exact hrej
  exact verifyRanges_rejected hparse hf m

/-! ## The executor obstruction -/

/-- `have_sub_uids` is a registered signature. -/
theorem haveSubUids_libSig :
    libSig "have_sub_uids" = some ([.objPtr, .size, .size], .u8) := by
  decide

/-- The frozen inventory carries no row spelled `have_sub_uids`: the Boolean
census over the table's spellings. -/
theorem rows_exclude_haveSubUids :
    Sealean.Extern.rows.all
      (fun r => decide (r.sym.toString ≠ "have_sub_uids")) = true := by
  decide

/-- `have_sub_uids` has no frozen extern row. -/
theorem haveSubUids_no_row : rowOf? "have_sub_uids" = none := by
  unfold rowOf?
  rw [List.find?_eq_none]
  intro r hr hdec
  have hall : decide (r.sym.toString ≠ "have_sub_uids") = true :=
    (List.all_eq_true.mp rows_exclude_haveSubUids) r hr
  exact (of_decide_eq_true hall) (of_decide_eq_true hdec)

/-- The uninterpreted transition faults on the name. -/
theorem externExec_haveSubUids (m : Mem) (vs : List Val) :
    externExec "have_sub_uids" m vs = .error .undefinedValue := by
  unfold externExec
  split
  · rename_i hmem
    exact absurd hmem (by decide)
  · rfl

/-- The extern dispatch faults for an unregistered signature: signature
resolved, no row, fallback fault. -/
theorem externStep_unregistered_faults {o : ExternOracle} {st : WState}
    {name : String} {ps : List LibParam} {res : STy} {vs vs' : List Val}
    (hsig : libSig name = some (ps, res)) (hrow : rowOf? name = none)
    (hadapt : adaptLibVals vs ps = .ok vs')
    (hexec : externExec name st.obj.mem vs' = .error .undefinedValue) :
    externStep o st name vs = .error .undefinedValue := by
  unfold externStep
  rw [hsig]
  cases h : adaptLibVals vs ps with
  | error e =>
      rw [h] at hadapt
      cases hadapt
  | ok v =>
      rw [h] at hadapt
      cases hadapt
      simp [h, hrow, hexec]

/-- The executor cannot answer `have_sub_uids` through the extern layer. -/
theorem externStep_haveSubUids_faults (o : ExternOracle) (st : WState)
    (vs vs' : List Val)
    (hadapt : adaptLibVals vs [.objPtr, .size, .size] = .ok vs') :
    externStep o st "have_sub_uids" vs = .error .undefinedValue := by
  exact externStep_unregistered_faults haveSubUids_libSig haveSubUids_no_row
    hadapt (externExec_haveSubUids st.obj.mem vs')

/-- A library designator is not in the function table. -/
theorem funcAt?_libFuncBlock (c : ExecCtx) (h : c.funcTable.length ≤ 2 ^ 21) :
    c.funcAt? (.ptr libFuncBlockBase 0) = none := by
  unfold ExecCtx.funcAt?
  simp only [libFuncBlockBase, funcBlockBase]
  rw [ite_eq_left (by decide)]
  rw [show 2 ^ 22 - 2 ^ 21 = 2 ^ 21 from by decide]
  rw [List.getElem?_eq_none]
  exact h

/-- An indirect call through an unknown value faults `invalidPointer`, in every
state. -/
theorem callWith_indirect_faults (ctx : ExecCtx) (o : ExternOracle) (m : Machine)
    (fuel : Nat) (v : Val) (vs : List Val) (ty : CTy)
    (h : ctx.funcAt? v = none) (st : WState) :
    callWith ctx o m (fuel + 1) (.indirect v) vs ty st = .error .invalidPointer := by
  simp only [callWith, h]
  rfl

/-! ## Frame sizing -/

/-- The declaration prefix of the imported `have_sub_uids` body: `h` a pointer,
`found` a byte and `status` the four-byte enum, as three separate `.decl`
statements in one block. -/
def haveSubUidsDeclPrefix : TStmt :=
  .block [
    (.decl [("h", .ptr .void, none)]),
    (.decl [("found", .u8, none)]),
    (.decl [("status", .enum "subid_status" .i32, none)])]

/-- The cursor-aligned frame sizing covers the failing authorization case: the
three declarations end at 48, exactly the frame size, not the 45 bytes of the
packed sum. -/
theorem haveSubUids_frame_fits :
    frameSizeWith (fun ty _ => ty.sizeOf) 32 haveSubUidsDeclPrefix = 48 := by
  decide

/-- The plugin's indirect call faults `invalidPointer` in every state. -/
theorem callWith_indirect_libFunc_faults (ctx : ExecCtx) (o : ExternOracle)
    (m : Machine) (fuel : Nat) (vs : List Val) (ty : CTy)
    (h : ctx.funcTable.length ≤ 2 ^ 21) (st : WState) :
    callWith ctx o m (fuel + 1) (.indirect (.ptr libFuncBlockBase 0)) vs ty st
      = .error .invalidPointer := by
  exact callWith_indirect_faults ctx o m fuel (.ptr libFuncBlockBase 0) vs ty
    (funcAt?_libFuncBlock ctx h) st

end Sealean.Newuidmap.Bridge
