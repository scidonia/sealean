/-
The kernel census and the checked witnesses of the allocation and backend
agreement bridge.

`tests/newuidmap/bridge/backend/run.sh` requires exactly one `#print axioms`
report per declaration below, each naming only `propext`, `Classical.choice`
and `Quot.sound`, and no `sorryAx` anywhere. The `example`s instantiate the
kernel allocation success statements, both ExternFd outcome disjuncts (success
and resource failure) for `calloc` and `malloc`, stable-snapshot coherence and
the positive `haveRange` answer, backend agreement, and derived authorization
at the non-self-map row `⟨1000, 100, 2⟩`. The kernel-post witnesses are
instantiated in `Fixtures.lean`; lookup soundness and completeness,
scan/haveRange soundness and completeness, the C transcription and the gap
negatives are instantiated in `tests/newuidmap/bridge/environment/Check.lean`.
This file defines no bridge function; it is elaborated with `lake env lean`.
-/
import Sealean.Newuidmap.Bridge.Authorization

namespace Sealean.Newuidmap.Bridge

open Sealean Sealean.Newuidmap Sealean.C.Source Sealean.C.Source.Admission

/-! ## The census -/

#print axioms HeapValid
#print axioms WorldValid
#print axioms heapValid_nextFresh
#print axioms calloc_validHeap_success
#print axioms xmalloc_validHeap_success
#print axioms calloc_validWorld_outcomes
#print axioms malloc_validWorld_outcomes
#print axioms realloc_validWorld_resourceFailure
#print axioms haveSubUidsAnswer
#print axioms haveSubUidsAnswer_agrees
#print axioms stableSnapshotAnswer
#print axioms stableVerifier
#print axioms stableVerifier_backendAgrees
#print axioms stableVerifier_sound
#print axioms stableVerifier_accept_authorized
#print axioms stableVerifier_kernel_post_covers
#print axioms stableVerifier_kernel_post_authorized

/-! ## Concrete values -/

def aliceDb : List PwEntry := [⟨"alice", 1000⟩]

def line (s : String) : List Char := s.toList

theorem emptyValid : HeapValid Mem.empty := by
  refine ⟨rfl, by decide, ?_⟩
  intro b _
  rfl

theorem emptyValidWorld : WorldValid (Sealean.Extern.World.heapOnly Mem.empty) := by
  refine ⟨?_, emptyValid⟩
  decide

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

theorem stableAlice_covers :
    Covers stableAlice.rows stableAlice.snap ⟨0, 100, 2⟩ := by
  intro u hu
  refine ⟨⟨⟨1000, "alice"⟩, 100, 2⟩, stableAlice_mem, by decide, hu⟩

theorem stableAlice_answer : stableSnapshotAnswer stableAlice 100 2 = true := by
  have h := stableSnapshot_haveRange_complete stableAlice (by decide) stableAlice_covers
  simpa [stableSnapshotAnswer, stableAlice, StableDelegationSnapshot.backend] using h

/-! ## Witnesses -/

example : Mem.nextFresh Mem.empty = true :=
  heapValid_nextFresh (m := Mem.empty) ⟨rfl, by decide, fun _ _ => rfl⟩

example : ∃ size : Nat, callocSizeOf [.int 2] = some size ∧
    callocKernel.exec [.int 2] Mem.empty = .ok (.ptr Mem.empty.next 0)
      (Mem.allocZeroed Mem.empty size).1 ∧
    callocPost [.int 2] Mem.empty (.ptr Mem.empty.next 0)
      (Mem.allocZeroed Mem.empty size).1 ∧
    HeapValid (Mem.allocZeroed Mem.empty size).1 :=
  calloc_validHeap_success (args := [.int 2]) (m := Mem.empty)
    ⟨rfl, by decide, fun _ _ => rfl⟩ (by decide)

example : ∃ n : Nat, allocSizeOf [.int 4] = some n ∧
    xmallocKernel.exec [.int 4] Mem.empty = .ok (.ptr Mem.empty.next 0)
      (Mem.alloc Mem.empty n).1 ∧
    allocPost [.int 4] Mem.empty (.ptr Mem.empty.next 0)
      (Mem.alloc Mem.empty n).1 ∧
    HeapValid (Mem.alloc Mem.empty n).1 :=
  xmalloc_validHeap_success (args := [.int 4]) (m := Mem.empty)
    ⟨rfl, by decide, fun _ _ => rfl⟩ (by decide)

example : ∃ w', Sealean.Extern.callocPost (Sealean.Extern.World.heapOnly Mem.empty)
    [.int (2 : Int), .int (24 : Int)] w' (.ptr 0 0) ∧ w'.mem = Mem.empty ∧
    Sealean.Extern.failedFrom (Sealean.Extern.World.heapOnly Mem.empty) .enomem w' ∧
    WorldValid w' :=
  (calloc_validWorld_outcomes (Sealean.Extern.World.heapOnly Mem.empty)
    emptyValidWorld 2 24).2.2

example : ∃ w', Sealean.Extern.callocPost (Sealean.Extern.World.heapOnly Mem.empty)
    [.int (2 : Int), .int (24 : Int)] w' (.ptr Mem.empty.next 0) ∧
    WorldValid w' :=
  (calloc_validWorld_outcomes (Sealean.Extern.World.heapOnly Mem.empty)
    emptyValidWorld 2 24).2.1

example : SnapshotCoherent stableAlice.rows stableAlice.snap :=
  stableSnapshot_coherent stableAlice

example : stableAlice.backend.hasRange "alice" 100 2 = true :=
  stableSnapshot_haveRange_complete stableAlice (by decide) stableAlice_covers

example : BackendAgrees (stableVerifier stableAlice)
    (stableSnapshotAnswer stableAlice) :=
  stableVerifier_backendAgrees stableAlice

example : Authorized (stableVerifier stableAlice).rows (stableVerifier stableAlice).snap
    (MapRange.ofC ⟨1000, 100, 2⟩) :=
  stableVerifier_accept_authorized stableAlice
    (r := ⟨1000, 100, 2⟩)
    (by
      have hanswer : stableSnapshotAnswer stableAlice 100 2 = true := stableAlice_answer
      simp [cVerifyRangeWith, hanswer])

example : ∃ w', Sealean.Extern.mallocPost (Sealean.Extern.World.heapOnly Mem.empty)
    [.int (4 : Int)] w' (.ptr 0 0) ∧ w'.mem = Mem.empty ∧
    Sealean.Extern.failedFrom (Sealean.Extern.World.heapOnly Mem.empty) .enomem w' ∧
    WorldValid w' :=
  (malloc_validWorld_outcomes (Sealean.Extern.World.heapOnly Mem.empty)
    emptyValidWorld 4).2.2

example : ∃ w', Sealean.Extern.mallocPost (Sealean.Extern.World.heapOnly Mem.empty)
    [.int (4 : Int)] w' (.ptr Mem.empty.next 0) ∧
    WorldValid w' :=
  (malloc_validWorld_outcomes (Sealean.Extern.World.heapOnly Mem.empty)
    emptyValidWorld 4).2.1

end Sealean.Newuidmap.Bridge
