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

The allocation and backend-agreement section adds contracts over valid initial
heaps (`HeapValid`, `WorldValid`, the selected `calloc_T`/`xmalloc_T` kernels
and the ExternFd allocation outcomes) and derives backend agreement, verifier
soundness and authorization from the stable snapshot's file backend and the
external `have_sub_uids` kernel post.
-/
import Sealean.Newuidmap.Refinement
import Sealean.Newuidmap.Alloc
import Sealean.Newuidmap.File
import Sealean.Newuidmap.Verify
import Sealean.Newuidmap.Bridge.Environment
import Sealean.Semantics.ExternFd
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

/-! ## Allocation over valid initial heaps -/

/-- A valid heap: the null block is dead, the next identity is positive, and no
live block sits at or above the next identity. -/
def HeapValid (m : Mem) : Prop :=
  m.blocks 0 = none ∧ 0 < m.next ∧ ∀ b : Block, m.next ≤ b → m.blocks b = none

/-- A valid process world: its well-formedness invariant holds and its heap is
valid. -/
def WorldValid (w : Sealean.Extern.World) : Prop :=
  w.wellFormedB = true ∧ HeapValid w.mem

private theorem heapValid_allocZeroed {m : Mem} (h : HeapValid m) (size : Nat) :
    HeapValid (Mem.allocZeroed m size).1 := by
  obtain ⟨h0, hpos, hnone⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simp [Mem.allocZeroed, Nat.ne_of_lt hpos, h0]
  · show 0 < m.next + 1
    exact Nat.lt_trans hpos (Nat.lt_succ_self m.next)
  · intro b hb
    have hb' : m.next + 1 ≤ b := by simpa [Mem.allocZeroed] using hb
    have hbne : b ≠ m.next := by
      intro heq
      rw [heq] at hb'
      exact Nat.not_succ_le_self m.next hb'
    simp [Mem.allocZeroed, hbne]
    exact hnone b (Nat.le_trans (Nat.le_succ m.next) hb')

private theorem heapValid_alloc {m : Mem} (h : HeapValid m) (n : Nat) :
    HeapValid (Mem.alloc m n).1 := by
  obtain ⟨h0, hpos, hnone⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simp [Mem.alloc, Nat.ne_of_lt hpos, h0]
  · show 0 < m.next + 1
    exact Nat.lt_trans hpos (Nat.lt_succ_self m.next)
  · intro b hb
    have hb' : m.next + 1 ≤ b := by simpa [Mem.alloc] using hb
    have hbne : b ≠ m.next := by
      intro heq
      rw [heq] at hb'
      exact Nat.not_succ_le_self m.next hb'
    simp [Mem.alloc, hbne]
    exact hnone b (Nat.le_trans (Nat.le_succ m.next) hb')

private theorem worldValid_allocZeroed {w : Sealean.Extern.World} (hw : WorldValid w)
    (size : Nat) :
    WorldValid { w with mem := (Mem.allocZeroed w.mem size).1 } := by
  obtain ⟨hwf, hh⟩ := hw
  refine ⟨?_, heapValid_allocZeroed hh size⟩
  unfold Sealean.Extern.World.wellFormedB at hwf ⊢
  simp only [Bool.and_eq_true, and_assoc] at hwf ⊢
  rcases hwf with ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9⟩
  refine ⟨hf1, hf2, hf3, ?_, ?_, hf6, hf7, hf8, hf9⟩
  · simp [Mem.allocZeroed]
  · obtain ⟨h0, hpos, hnone⟩ := hh
    have hdead : w.mem.blocks (w.mem.next + 1) = none :=
      hnone (w.mem.next + 1) (Nat.le_succ _)
    simp [Mem.allocZeroed, hdead]

private theorem worldValid_alloc {w : Sealean.Extern.World} (hw : WorldValid w)
    (n : Nat) :
    WorldValid { w with mem := (Mem.alloc w.mem n).1 } := by
  obtain ⟨hwf, hh⟩ := hw
  refine ⟨?_, heapValid_alloc hh n⟩
  unfold Sealean.Extern.World.wellFormedB at hwf ⊢
  simp only [Bool.and_eq_true, and_assoc] at hwf ⊢
  rcases hwf with ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9⟩
  refine ⟨hf1, hf2, hf3, ?_, ?_, hf6, hf7, hf8, hf9⟩
  · simp [Mem.alloc]
  · obtain ⟨h0, hpos, hnone⟩ := hh
    have hdead : w.mem.blocks (w.mem.next + 1) = none :=
      hnone (w.mem.next + 1) (Nat.le_succ _)
    simp [Mem.alloc, hdead]

private theorem worldValid_setErrno {w : Sealean.Extern.World} (hw : WorldValid w)
    (e : Sealean.Extern.Errno) :
    WorldValid { w with errno := some e } := by
  obtain ⟨hwf, hh⟩ := hw
  refine ⟨?_, by simpa using hh⟩
  simpa [Sealean.Extern.World.wellFormedB] using hwf

private theorem failedFrom_setErrno (w : Sealean.Extern.World) (e : Sealean.Extern.Errno) :
    Sealean.Extern.failedFrom w e { w with errno := some e } := by
  unfold Sealean.Extern.failedFrom
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A valid heap has an allocatable next identity. -/
theorem heapValid_nextFresh {m : Mem} (h : HeapValid m) : Mem.nextFresh m = true := by
  obtain ⟨h0, hpos, hnone⟩ := h
  unfold Mem.nextFresh
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true hpos, Option.isNone_iff_eq_none.mpr (hnone m.next (Nat.le_refl _))⟩

/-- `calloc_T` succeeds over a valid initial heap and preserves heap validity. -/
theorem calloc_validHeap_success {args : List Val} {m : Mem} (hvalid : HeapValid m)
    (hpre : callocPre args m = true) :
    ∃ size : Nat, callocSizeOf args = some size ∧
      callocKernel.exec args m = .ok (.ptr m.next 0) (Mem.allocZeroed m size).1 ∧
      callocPost args m (.ptr m.next 0) (Mem.allocZeroed m size).1 ∧
      HeapValid (Mem.allocZeroed m size).1 := by
  have hsome : (callocSizeOf args).isSome = true := hpre
  obtain ⟨size, hsize⟩ := Option.isSome_iff_exists.mp hsome
  have hfresh : Mem.nextFresh m = true := heapValid_nextFresh hvalid
  obtain ⟨v, m', hexec, hpost⟩ := callocKernel_satisfies args m hpre
  have hexec' : callocKernel.exec args m =
      .ok (.ptr m.next 0) (Mem.allocZeroed m size).1 := by
    simp [callocKernel, hsize, hfresh]
  rw [hexec'] at hexec
  injection hexec with hv hm
  subst hv
  subst hm
  exact ⟨size, hsize, hexec', hpost, heapValid_allocZeroed hvalid size⟩

/-- `xmalloc_T` normal return succeeds over a valid initial heap and preserves
heap validity. -/
theorem xmalloc_validHeap_success {args : List Val} {m : Mem} (hvalid : HeapValid m)
    (hpre : allocPre args m = true) :
    ∃ n : Nat, allocSizeOf args = some n ∧
      xmallocKernel.exec args m = .ok (.ptr m.next 0) (Mem.alloc m n).1 ∧
      allocPost args m (.ptr m.next 0) (Mem.alloc m n).1 ∧
      HeapValid (Mem.alloc m n).1 := by
  have hsome : (allocSizeOf args).isSome = true := by
    have h := hpre
    unfold allocPre at h
    rw [Bool.and_eq_true] at h
    exact h.1
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨v, m', hexec, hpost⟩ := xmallocKernel_satisfies args m hpre
  have hexec' : xmallocKernel.exec args m =
      .ok (.ptr m.next 0) (Mem.alloc m n).1 := by
    simp [xmallocKernel, hpre, allocKernel, hn]
  rw [hexec'] at hexec
  injection hexec with hv hm
  subst hv
  subst hm
  exact ⟨n, hn, hexec', hpost, heapValid_alloc hvalid n⟩

/-- ExternFd `calloc` outcomes over a valid world/heap: success with validity
preserved and resource failure with `ENOMEM` and the heap unchanged. -/
theorem calloc_validWorld_outcomes (w : Sealean.Extern.World) (hw : WorldValid w)
    (n s : Nat) :
    Sealean.Extern.callocPre w [.int (n : Int), .int (s : Int)] = true ∧
      (∃ w', Sealean.Extern.callocPost w [.int (n : Int), .int (s : Int)] w'
          (.ptr w.mem.next 0) ∧ WorldValid w') ∧
      (∃ w', Sealean.Extern.callocPost w [.int (n : Int), .int (s : Int)] w'
          (.ptr 0 0) ∧ w'.mem = w.mem ∧
          Sealean.Extern.failedFrom w .enomem w' ∧ WorldValid w') := by
  have hwf : w.wellFormedB = true := hw.1
  have hh : HeapValid w.mem := hw.2
  obtain ⟨h0, hpos, hnone⟩ := hh
  have hpre : Sealean.Extern.callocPre w [.int (n : Int), .int (s : Int)] = true := by
    unfold Sealean.Extern.callocPre
    rw [Bool.and_eq_true]
    refine ⟨hwf, ?_⟩
    simp [Int.natCast_nonneg n, Int.natCast_nonneg s]
  refine ⟨hpre, ?_, ?_⟩
  · refine ⟨{ w with mem := (Mem.allocZeroed w.mem (n * s)).1 }, ?_,
      worldValid_allocZeroed hw (n * s)⟩
    unfold Sealean.Extern.callocPost
    refine Or.inl ⟨n, s, w.mem.next, Alloc.zeroed (n * s), rfl, rfl,
      Nat.pos_iff_ne_zero.mp hpos, hnone w.mem.next (Nat.le_refl _), rfl, ?_, ?_,
      rfl, ?_, ?_, rfl, rfl, rfl⟩
    · simp [Mem.allocZeroed]
    · simp [Mem.allocZeroed]
    · intro o ho
      simp [Mem.allocZeroed, Mem.cell?, Alloc.zeroed, ho]
    · intro x hx
      simp [Mem.allocZeroed, hx]
  · refine ⟨{ w with errno := some .enomem }, ?_, rfl, ?_,
      worldValid_setErrno hw .enomem⟩
    · unfold Sealean.Extern.callocPost
      exact Or.inr ⟨n, s, rfl, rfl, rfl, rfl⟩
    · exact failedFrom_setErrno w .enomem

/-- ExternFd `malloc` outcomes over a valid world/heap: success with validity
preserved and resource failure with `ENOMEM` and the heap unchanged. -/
theorem malloc_validWorld_outcomes (w : Sealean.Extern.World) (hw : WorldValid w)
    (n : Nat) :
    Sealean.Extern.mallocPre w [.int (n : Int)] = true ∧
      (∃ w', Sealean.Extern.mallocPost w [.int (n : Int)] w'
          (.ptr w.mem.next 0) ∧ WorldValid w') ∧
      (∃ w', Sealean.Extern.mallocPost w [.int (n : Int)] w'
          (.ptr 0 0) ∧ w'.mem = w.mem ∧
          Sealean.Extern.failedFrom w .enomem w' ∧ WorldValid w') := by
  have hwf : w.wellFormedB = true := hw.1
  have hh : HeapValid w.mem := hw.2
  have hnn : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg n
  have hsize : allocSizeOf [.int (n : Int)] = some n := by
    simp [allocSizeOf, hnn]
  have hpreAlloc : allocPre [.int (n : Int)] w.mem = true := by
    unfold allocPre
    rw [Bool.and_eq_true]
    exact ⟨by simp [hsize], heapValid_nextFresh hh⟩
  have hpre : Sealean.Extern.mallocPre w [.int (n : Int)] = true := by
    unfold Sealean.Extern.mallocPre
    rw [Bool.and_eq_true]
    exact ⟨hwf, hpreAlloc⟩
  obtain ⟨v, m', hexec, hpost⟩ := allocKernel_satisfies [.int (n : Int)] w.mem hpreAlloc
  have hexec' : allocKernel.exec [.int (n : Int)] w.mem =
      .ok (.ptr w.mem.next 0) (Mem.alloc w.mem n).1 := by
    simp [allocKernel, hsize]
  rw [hexec'] at hexec
  injection hexec with hv hm
  subst hv
  subst hm
  refine ⟨hpre, ?_, ?_⟩
  · refine ⟨{ w with mem := (Mem.alloc w.mem n).1 }, ?_, worldValid_alloc hw n⟩
    unfold Sealean.Extern.mallocPost
    exact Or.inl ⟨n, rfl, hpost, rfl, rfl, rfl⟩
  · refine ⟨{ w with errno := some .enomem }, ?_, rfl, ?_,
      worldValid_setErrno hw .enomem⟩
    · unfold Sealean.Extern.mallocPost
      exact Or.inr ⟨n, rfl, rfl, rfl, rfl⟩
    · exact failedFrom_setErrno w .enomem

/-- ExternFd `reallocarray` resource failure from a valid world/heap. -/
theorem realloc_validWorld_resourceFailure (w : Sealean.Extern.World) (hw : WorldValid w)
    {b : Block} {n s : Nat}
    (hpre : Sealean.Extern.reallocPre w [.ptr b 0, .int (n : Int), .int (s : Int)] = true) :
    ∃ w', Sealean.Extern.reallocPost w [.ptr b 0, .int (n : Int), .int (s : Int)] w'
        (.ptr 0 0) ∧ w'.mem = w.mem ∧
        Sealean.Extern.failedFrom w .enomem w' ∧ WorldValid w' := by
  have _ := hpre
  refine ⟨{ w with errno := some .enomem }, ?_, rfl, ?_, worldValid_setErrno hw .enomem⟩
  · unfold Sealean.Extern.reallocPost
    exact Or.inr ⟨b, n, s, rfl, rfl, rfl, rfl⟩
  · exact failedFrom_setErrno w .enomem

/-! ## Derived backend agreement -/

/-- The external `have_sub_uids` wrapper's total answer function. -/
def haveSubUidsAnswer (nss : Option NssHandle) (file : FileBackend) (owner : String) :
    BackendAnswers :=
  fun start count => haveSubUids nss file owner start count

/-- The named external-wrapper answer agrees with the verifier's backend call. -/
theorem haveSubUidsAnswer_agrees (v : Verifier) :
    BackendAgrees v (haveSubUidsAnswer v.nss v.file v.owner) := by
  intro start count
  rfl

/-- The stable snapshot's file-backend answer function. -/
def stableSnapshotAnswer (s : StableDelegationSnapshot) : BackendAnswers :=
  fun start count => s.backend.hasRange s.owner start count

/-- The verifier built from the stable snapshot's file backend and derived
soundness. -/
def stableVerifier (s : StableDelegationSnapshot) : Verifier :=
  Verifier.ofFile s.snap s.owner s.backend (scanBackend_sound (stableSnapshot_coherent s))
    s.ownerMem

/-- The stable-snapshot verifier agrees with its file-backend answer. -/
theorem stableVerifier_backendAgrees (s : StableDelegationSnapshot) :
    BackendAgrees (stableVerifier s) (stableSnapshotAnswer s) := by
  intro start count
  simp [stableSnapshotAnswer, stableVerifier, Verifier.ofFile, haveSubUids]

/-- `Verifier.sound` for the stable-snapshot verifier. -/
theorem stableVerifier_sound (s : StableDelegationSnapshot) :
    ∀ (start count : Nat),
      haveSubUids (stableVerifier s).nss (stableVerifier s).file (stableVerifier s).owner
        start count = true →
      Covers (stableVerifier s).rows (stableVerifier s).snap ⟨0, start, count⟩ := by
  intro start count h
  exact (stableVerifier s).sound start count h

/-- Acceptance at the derived backend agreement implies `Authorized`. -/
theorem stableVerifier_accept_authorized (s : StableDelegationSnapshot) {r : CMapRange}
    (h : cVerifyRangeWith (stableSnapshotAnswer s) (stableVerifier s).snap.uid r = true) :
    Authorized (stableVerifier s).rows (stableVerifier s).snap (MapRange.ofC r) := by
  exact cVerifyRangeWith_accept_authorized (v := stableVerifier s)
    (ans := stableSnapshotAnswer s) (stableVerifier_backendAgrees s) h

/-- The external `have_sub_uids` kernel post derives coverage over the stable
snapshot. -/
theorem stableVerifier_kernel_post_covers (s : StableDelegationSnapshot)
    {b : Block} {o : Offset} {m : Mem} {start count : Nat}
    (hpost : (haveSubUidsKernel s.owner (nameBytes s.owner) none s.backend).post
      [.ptr b o, .int (start : Int), .int (count : Int)] m (.int 1) m) :
    Covers s.rows s.snap ⟨0, start, count⟩ := by
  have hpos : s.backend.hasRange s.owner start count = true := by
    have h := haveSubUidsKernel_true hpost
    simpa [haveSubUids] using h
  exact stableSnapshot_haveRange_sound s hpos

/-- The external `have_sub_uids` kernel post derives parsed-row authorization. -/
theorem stableVerifier_kernel_post_authorized (s : StableDelegationSnapshot)
    {b : Block} {o : Offset} {m : Mem} {r : ParsedRow}
    (hpost : (haveSubUidsKernel s.owner (nameBytes s.owner) none s.backend).post
      [.ptr b o, .int (r.lower : Int), .int (r.count : Int)] m (.int 1) m)
    (hcount : 0 < r.count) :
    Authorized s.rows s.snap r.toMap := by
  have hcov : Covers s.rows s.snap ⟨0, r.lower, r.count⟩ :=
    stableVerifier_kernel_post_covers s hpost
  refine Authorized.of_covers ?_ ?_
  · simpa [ParsedRow.toMap] using hcount
  · simpa [ParsedRow.toMap, Covers, MapRange.Mem] using hcov

end Sealean.Newuidmap.Bridge
