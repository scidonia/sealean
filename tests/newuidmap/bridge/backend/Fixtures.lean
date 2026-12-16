/-
The evaluator-level fixtures and witnesses of the allocation and backend
agreement bridge.

`tests/newuidmap/bridge/backend/run.sh` elaborates this file, requires its
eight `#guard` rows and the examples below: allocation success and resource
failure over a valid initial heap, the invalid-heap control, the stable
snapshot's file lookup, backend agreement, the C decision path and the external
kernel post. `HeapValid` and `WorldValid` are the validity predicates;
`emptyValid` and `emptyValidWorld` inhabit them; `stableAlice` is the concrete
stable delegation snapshot. This file defines no bridge function; it is
elaborated with `lake env lean`.
-/
import Sealean.Newuidmap.Bridge.Authorization

namespace Sealean.Newuidmap.Bridge

open Sealean Sealean.Newuidmap Sealean.C.Source Sealean.C.Source.Admission

/-! ## Concrete values -/

def aliceDb : List PwEntry := [⟨"alice", 1000⟩]

/-- A gapped two-row `alice` store: rows at `100` and `500`, each count `1`. -/
def gappedRows : List Delegation :=
  [⟨⟨1000, "alice"⟩, 100, 1⟩, ⟨⟨1000, "alice"⟩, 500, 1⟩]

def line (s : String) : List Char := s.toList

/-- The empty heap is valid: the null block is dead, the next identity `1` is
positive, and no block at or above `1` is live. -/
theorem emptyValid : HeapValid Mem.empty := by
  refine ⟨rfl, by decide, ?_⟩
  intro b _
  rfl

/-- The heap-only world over the empty heap is a valid process world. -/
theorem emptyValidWorld : WorldValid (Sealean.Extern.World.heapOnly Mem.empty) := by
  refine ⟨?_, emptyValid⟩
  decide

/-- One fresh allocation from the empty heap stays valid. -/
private theorem heapValid_oneAlloc : HeapValid (Mem.alloc Mem.empty 2).1 := by
  have hnext : (Mem.alloc Mem.empty 2).1.next = 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · show (if (0 : Nat) = 1 then some (Alloc.fresh 2) else none) = none
    rfl
  · rw [hnext]
    decide
  · intro b hb
    rw [hnext] at hb
    have hbne : b ≠ 1 := by
      intro he
      rw [he] at hb
      exact absurd hb (by decide)
    show (if b = 1 then some (Alloc.fresh 2) else none) = none
    rw [ite_eq_right hbne]

/-- The concrete stable delegation snapshot: `alice` with the loaded
`alice:100:2` row, querying at uid 1000. -/
def stableAlice : StableDelegationSnapshot where
  loadDb := aliceDb
  queryDb := aliceDb
  lines := [line "alice:100:2"]
  uid := 1000
  owner := "alice"
  stable := rfl
  unique := by
    intro e1 h1 e2 h2 hname
    simp only [aliceDb, List.mem_cons, List.mem_nil_iff, or_false] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all
  ownerMem := by decide

private theorem splitColon_of_three {f0 f1 f2 : List Char} {l : List Char}
    (hl : l = f0 ++ ':' :: (f1 ++ ':' :: f2))
    (h0 : ColonFree f0) (h1 : ColonFree f1) (h2 : ColonFree f2) :
    splitColon l = [f0, f1, f2] :=
  splitColon_complete hl h0 h1 h2

private theorem colonFree_alice : ColonFree "alice".toList := by
  intro c hc hcol
  subst hcol
  simp at hc

private theorem colonFree_100 : ColonFree "100".toList := by
  intro c hc hcol
  subst hcol
  simp at hc

private theorem colonFree_2 : ColonFree "2".toList := by
  intro c hc hcol
  subst hcol
  simp at hc

private theorem splitColon_alice1002 :
    splitColon (line "alice:100:2") = ["alice".toList, "100".toList, "2".toList] :=
  splitColon_of_three (by rfl) colonFree_alice colonFree_100 colonFree_2

private theorem accepts_digits_100 : Accepts "100".toList 0 idMax 100 := by
  refine ⟨⟨[], Sign.none, "100".toList, by simp [Sign.toChars], rfl, trivial, ?_⟩, ?_, ?_⟩
  · exact DenotesBody.dec (c := '1') (cs := "00".toList) (by decide) (by decide) rfl
  · decide
  · unfold idMax convU32Max; decide

private theorem accepts_digits_2 :
    Accepts "2".toList 0 (Nat.min (idMax + 1 - 100) idMax) 2 := by
  refine ⟨⟨[], Sign.none, "2".toList, by simp [Sign.toChars], rfl, trivial, ?_⟩, by decide, ?_⟩
  · exact DenotesBody.dec (c := '2') (cs := []) (by decide) (by decide) rfl
  · unfold idMax convU32Max; decide

private theorem parseLine_alice1002 :
    parseLine (line "alice:100:2") = some ⟨"alice", 100, 2⟩ := by
  refine parseLine_complete (f0 := "alice".toList) (f1 := "100".toList) (f2 := "2".toList)
    (st := 100) (ct := 2) splitColon_alice1002 (by simp) (by simp) (by simp) ?_
    accepts_digits_100 accepts_digits_2
  simp [line]

private theorem loadRows_alice :
    loadRows [line "alice:100:2"] = [⟨"alice", 100, 2⟩] := by
  unfold loadRows
  have hf : List.filter (fun l => !nisLine l) [line "alice:100:2"] =
      [line "alice:100:2"] := by
    simp [line, nisLine]
  rw [hf]
  simp [parseLine_alice1002]

private theorem rowsOf_alice1002 :
    rowsOf aliceDb [line "alice:100:2"] = [⟨⟨1000, "alice"⟩, 100, 2⟩] := by
  unfold rowsOf
  rw [loadRows_alice]
  simp [aliceDb, resolveName, numField, stripSign, isSpace, isDig, decVal, pwByName, principal]

private theorem stableAlice_rows :
    stableAlice.rows = [⟨⟨1000, "alice"⟩, 100, 2⟩] := by
  unfold StableDelegationSnapshot.rows
  simpa [stableAlice] using rowsOf_alice1002

private theorem stableAlice_mem :
    (⟨⟨1000, "alice"⟩, 100, 2⟩ : Delegation) ∈ stableAlice.rows := by
  rw [stableAlice_rows]
  simp

/-- The concrete stable snapshot covers its stored `alice` row at 100, count 2. -/
theorem stableAlice_covers :
    Covers stableAlice.rows stableAlice.snap ⟨0, 100, 2⟩ := by
  intro u hu
  refine ⟨⟨⟨1000, "alice"⟩, 100, 2⟩, stableAlice_mem, by decide, hu⟩

/-- The stable snapshot's file backend answers the covered interval. -/
theorem stableAlice_hasRange :
    stableAlice.backend.hasRange "alice" 100 2 = true :=
  stableSnapshot_haveRange_complete stableAlice (by decide) stableAlice_covers

/-- The stable snapshot's answer function is positive at `100, 2`. -/
theorem stableAlice_answer :
    stableSnapshotAnswer stableAlice 100 2 = true := by
  simpa [stableSnapshotAnswer, stableAlice] using stableAlice_hasRange

/-- The static kernel post at the owner name `alice` on the stable snapshot. -/
theorem stableAlice_kernelPost :
    (haveSubUidsKernel "alice" (nameBytes "alice") none stableAlice.backend).post
      [.ptr 5 0, .int (100 : Int), .int (2 : Int)]
      (nameMem 5 (nameBytes "alice")) (.int 1) (nameMem 5 (nameBytes "alice")) := by
  refine ⟨5, 0, 100, 2, rfl, nameAt_nameMem 5 (nameBytes "alice"), ?_, rfl⟩
  have hanswer : haveSubUids none stableAlice.backend "alice" 100 2 = true := by
    simpa [stableSnapshotAnswer, stableAlice, haveSubUids] using stableAlice_answer
  simp [hanswer]

/-- The concrete parsed row corresponding to the stable snapshot's row. -/
def parsedAliceRow : ParsedRow := ⟨1000, 100, 2⟩

/-! ## Guard rows -/

#guard decide (Mem.nextFresh Mem.empty = true)
#guard decide (Mem.nextFresh occupiedHeap = false)
#guard decide (Sealean.Newuidmap.callocPre [.int 2] Mem.empty = true)
#guard decide (Sealean.Extern.mallocPre (Sealean.Extern.World.heapOnly Mem.empty)
  [.int 4] = true)
#guard decide (Sealean.Extern.reallocPre
  (Sealean.Extern.World.heapOnly ((Mem.alloc Mem.empty 2).1))
  [.ptr 1 0, .int 2, .int 24] = true)
#guard decide (rowsOf aliceDb [line "alice:100:2"] = [⟨⟨1000, "alice"⟩, 100, 2⟩])
#guard decide ("alice" ∈ (snapOf aliceDb 1000).names)
#guard decide ("bob" ∉ (snapOf aliceDb 1000).names)

/-! ## Examples -/

example : HeapValid Mem.empty := emptyValid

example : WorldValid (Sealean.Extern.World.heapOnly Mem.empty) := emptyValidWorld

example : Mem.nextFresh occupiedHeap = false := by decide

example : HeapValid Mem.empty ∧ ¬ HeapValid occupiedHeap := by
  refine ⟨emptyValid, ?_⟩
  intro h
  have hnone : occupiedHeap.blocks 1 = none := h.2.2 1 (by decide)
  simp [occupiedHeap] at hnone

example : ∃ size : Nat, callocSizeOf [.int 2] = some size ∧
    callocKernel.exec [.int 2] Mem.empty = .ok (.ptr Mem.empty.next 0)
      (Mem.allocZeroed Mem.empty size).1 ∧
    callocPost [.int 2] Mem.empty (.ptr Mem.empty.next 0)
      (Mem.allocZeroed Mem.empty size).1 ∧
    HeapValid (Mem.allocZeroed Mem.empty size).1 :=
  calloc_validHeap_success (args := [.int 2]) (m := Mem.empty) emptyValid (by decide)

example : ∃ n : Nat, allocSizeOf [.int 4] = some n ∧
    xmallocKernel.exec [.int 4] Mem.empty = .ok (.ptr Mem.empty.next 0)
      (Mem.alloc Mem.empty n).1 ∧
    allocPost [.int 4] Mem.empty (.ptr Mem.empty.next 0)
      (Mem.alloc Mem.empty n).1 ∧
    HeapValid (Mem.alloc Mem.empty n).1 :=
  xmalloc_validHeap_success (args := [.int 4]) (m := Mem.empty) emptyValid (by decide)

example : ∃ w', Sealean.Extern.callocPost (Sealean.Extern.World.heapOnly Mem.empty)
    [.int (2 : Int), .int (24 : Int)] w' (.ptr 0 0) ∧ w'.mem = Mem.empty ∧
    Sealean.Extern.failedFrom (Sealean.Extern.World.heapOnly Mem.empty) .enomem w' ∧
    WorldValid w' :=
  (calloc_validWorld_outcomes (Sealean.Extern.World.heapOnly Mem.empty)
    emptyValidWorld 2 24).2.2

example : ∃ w', Sealean.Extern.mallocPost (Sealean.Extern.World.heapOnly Mem.empty)
    [.int (4 : Int)] w' (.ptr 0 0) ∧ w'.mem = Mem.empty ∧
    Sealean.Extern.failedFrom (Sealean.Extern.World.heapOnly Mem.empty) .enomem w' ∧
    WorldValid w' :=
  (malloc_validWorld_outcomes (Sealean.Extern.World.heapOnly Mem.empty)
    emptyValidWorld 4).2.2

example : ∃ w', Sealean.Extern.callocPost (Sealean.Extern.World.heapOnly Mem.empty)
    [.int (2 : Int), .int (24 : Int)] w' (.ptr Mem.empty.next 0) ∧
    WorldValid w' :=
  (calloc_validWorld_outcomes (Sealean.Extern.World.heapOnly Mem.empty)
    emptyValidWorld 2 24).2.1

example : ∃ w', Sealean.Extern.mallocPost (Sealean.Extern.World.heapOnly Mem.empty)
    [.int (4 : Int)] w' (.ptr Mem.empty.next 0) ∧
    WorldValid w' :=
  (malloc_validWorld_outcomes (Sealean.Extern.World.heapOnly Mem.empty)
    emptyValidWorld 4).2.1

example : ∃ w', Sealean.Extern.reallocPost
    (Sealean.Extern.World.heapOnly ((Mem.alloc Mem.empty 2).1))
    [.ptr 1 0, .int (2 : Int), .int (24 : Int)] w' (.ptr 0 0) ∧
    w'.mem = (Mem.alloc Mem.empty 2).1 ∧
    Sealean.Extern.failedFrom
      (Sealean.Extern.World.heapOnly ((Mem.alloc Mem.empty 2).1)) .enomem w' ∧
    WorldValid w' := by
  refine realloc_validWorld_resourceFailure
    (Sealean.Extern.World.heapOnly ((Mem.alloc Mem.empty 2).1))
    ⟨?_, heapValid_oneAlloc⟩ (by decide)
  decide

example : SnapshotCoherent stableAlice.rows stableAlice.snap :=
  stableSnapshot_coherent stableAlice

example : stableAlice.backend.hasRange "alice" 100 2 = true :=
  stableSnapshot_haveRange_complete stableAlice (by decide) stableAlice_covers

example : BackendAgrees (stableVerifier stableAlice)
    (stableSnapshotAnswer stableAlice) :=
  stableVerifier_backendAgrees stableAlice

example : BackendAgrees (stableVerifier stableAlice)
    (haveSubUidsAnswer (stableVerifier stableAlice).nss (stableVerifier stableAlice).file
      (stableVerifier stableAlice).owner) :=
  haveSubUidsAnswer_agrees (stableVerifier stableAlice)

example : cVerifyRangeWith (stableSnapshotAnswer stableAlice)
    (stableVerifier stableAlice).snap.uid ⟨1000, 100, 2⟩ = true := by
  have hanswer : stableSnapshotAnswer stableAlice 100 2 = true := stableAlice_answer
  simp [cVerifyRangeWith, hanswer]

example : Authorized (stableVerifier stableAlice).rows (stableVerifier stableAlice).snap
    (MapRange.ofC ⟨1000, 100, 2⟩) :=
  stableVerifier_accept_authorized stableAlice
    (r := ⟨1000, 100, 2⟩)
    (by
      have hanswer : stableSnapshotAnswer stableAlice 100 2 = true := stableAlice_answer
      simp [cVerifyRangeWith, hanswer])

example : Covers stableAlice.rows stableAlice.snap ⟨0, 100, 2⟩ :=
  stableVerifier_kernel_post_covers stableAlice stableAlice_kernelPost

example : Authorized stableAlice.rows stableAlice.snap parsedAliceRow.toMap :=
  stableVerifier_kernel_post_authorized stableAlice stableAlice_kernelPost (by decide)

example : ¬ Covers stableAlice.rows stableAlice.snap ⟨0, 100, 3⟩ := by
  intro h
  obtain ⟨d, hd, _, hin⟩ := h 102 ⟨by decide, by decide⟩
  rw [stableAlice_rows] at hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  subst hd
  exact absurd hin (by decide)

private theorem gappedRows_lookup_none :
    findRange (snapOf aliceDb 1000) gappedRows "alice" 101 = none := by
  have hnone : firstRow 101 (NameHit "alice" 101) (fun _ h => h.2) gappedRows = none := by
    simp [firstRow, NameHit, InRange, gappedRows]
  have hnone2 :
      firstRow 101 (UidHit (snapOf aliceDb 1000) 101) (fun _ h => h.2) gappedRows = none := by
    simp [firstRow, UidHit, InRange, gappedRows]
  simp only [findRange, hnone]
  rw [ite_eq_left (show "alice" ∈ (snapOf aliceDb 1000).names by
    simp [snapOf, namesOfUid, aliceDb]), hnone2]

example : (FileBackend.scan (snapOf aliceDb 1000) gappedRows).hasRange
    "alice" 100 2 = false := by
  show haveRange (findRange (snapOf aliceDb 1000) gappedRows) "alice" 100 2 = false
  rw [haveRange_pos _ _ _ _ (by decide)]
  have hfind : findRange (snapOf aliceDb 1000) gappedRows "alice" 100 =
      some ⟨⟨⟨1000, "alice"⟩, 100, 1⟩, by decide⟩ := by
    simp [findRange, firstRow, NameHit, InRange, gappedRows]
  rw [scan_advance _ "alice" 100 (100 + 2 - 1) (by decide)
    ⟨⟨⟨1000, "alice"⟩, 100, 1⟩, by decide⟩ hfind (by decide)]
  change scan (findRange (snapOf aliceDb 1000) gappedRows) "alice" 101 101 = false
  exact scan_none _ "alice" 101 101 (by decide) gappedRows_lookup_none

end Sealean.Newuidmap.Bridge
