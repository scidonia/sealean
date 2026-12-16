/-
The kernel census and the checked witnesses of the environment bridge.

`tests/newuidmap/bridge/environment/run.sh` requires exactly one
`#print axioms` report per theorem below, each naming only `propext`,
`Classical.choice` and `Quot.sound`, and no `sorryAx` anywhere. The `example`s
instantiate each statement at a concrete input, including the executor-side
composition over the shared witness program. This file defines no bridge
function; it is elaborated with `lake env lean`.
-/
import Sealean.Newuidmap.Bridge.Environment

namespace Sealean.Newuidmap.Bridge

open Sealean.C.Source Sealean.C.Source.Admission

/-! ## The census -/

#print axioms envRows_eq
#print axioms envObs_eq
#print axioms executor_env_bridge
#print axioms envObs_numeric_two_sided
#print axioms envObs_no_uniform_correspondence
#print axioms shippedProgram_no_env
#print axioms extern_layer_env
#print axioms closure_env_units
#print axioms stableSnapshot_coherent
#print axioms stableSnapshot_lookupSound
#print axioms stableSnapshot_lookupCovers
#print axioms stableSnapshot_scan_sound
#print axioms stableSnapshot_scan_complete
#print axioms stableSnapshot_haveRange_sound
#print axioms stableSnapshot_haveRange_complete
#print axioms stableSnapshot_cHaveRange_covers

/-! ## Fixture values -/

def aliceDb : List PwEntry := [⟨"alice", 1000⟩]

/-- A gapped two-row `alice` store: rows at `100` and `500`, each count `1`. -/
def gappedRows : List Delegation :=
  [⟨⟨1000, "alice"⟩, 100, 1⟩, ⟨⟨1000, "alice"⟩, 500, 1⟩]

def line (s : String) : List Char := s.toList

/-- The concrete stable delegation snapshot: `alice` with one loaded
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

private theorem stableAlice_covers :
    Covers stableAlice.rows stableAlice.snap ⟨0, 100, 2⟩ := by
  intro u hu
  refine ⟨⟨⟨1000, "alice"⟩, 100, 2⟩, stableAlice_mem, by decide, hu⟩

private theorem stableAlice_nonNumericNames : NonNumericNames aliceDb := by
  intro e he
  simp only [aliceDb, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst he
  decide

private theorem stableAlice_nonNumericOwners :
    NonNumericOwners aliceDb [line "alice:100:2"] := by
  intro r hr
  rw [loadRows_alice] at hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  subst hr
  decide

private theorem stableAlice_cHaveRange :
    cHaveRange aliceDb [line "alice:100:2"] "alice" 100 2 = true := by
  have howner : "alice" ∈ (snapOf aliceDb 1000).names := by decide
  have heq := cHaveRange_eq (db := aliceDb) (ls := [line "alice:100:2"]) (u := 1000)
    stableAlice.unique stableAlice_nonNumericNames stableAlice_nonNumericOwners
    howner 100 2
  rw [heq]
  have h := stableSnapshot_haveRange_complete stableAlice (by decide) stableAlice_covers
  simpa [stableAlice, StableDelegationSnapshot.backend, StableDelegationSnapshot.snap,
    StableDelegationSnapshot.rows] using h

/-! ## The witnesses -/

example :
    cEnvRows aliceDb [line "alice:100:2"] =
      rowsOf aliceDb [line "alice:100:2"] :=
  envRows_eq aliceDb [line "alice:100:2"]

example :
    cEnvObs aliceDb [] "alice" "alice" 100 2 =
      theoryEnvObs aliceDb [] 1000 "alice" "alice" 100 2 :=
  envObs_eq (db := aliceDb) (ls := []) (u := 1000) (owner := "alice")
    (field := "alice") (start := 100) (count := 2)
    (by
      intro e1 h1 e2 h2 hname
      simp only [aliceDb, List.mem_cons, List.mem_nil_iff, or_false] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all)
    (by
      intro e he
      simp only [aliceDb, List.mem_cons, List.mem_nil_iff, or_false] at he
      subst he
      decide)
    (by
      intro r hr
      simp [loadRows] at hr)
    (by decide)

example :
    SourceEnvRealizes sevenProg "seven" [] sevenState.obj.mem
      (fun _ => some (⟨[], none, false⟩ : EnvObs)) ⟨[], none, false⟩ := by
  have hrunmatch := executorRefines_witness.2
  cases h : runProgram sevenCtx noExternOracle "seven" sevenFuel sevenState [] with
  | error e =>
      rw [h] at hrunmatch
      cases hrunmatch
  | ok p =>
      obtain ⟨st', v⟩ := p
      exact executor_env_bridge _ ⟨[], [], "", "", 0, 0⟩
        ⟨st', v, h, rfl, by intro r _ _ _; rfl⟩
        executorRefines_witness.1

example : (cEnvObs numericDb [numericLineOwner] "1000" "1000" 100 2).covers = true :=
  envObs_numeric_two_sided.1.1

example : (theoryEnvObs numericDb [numericLineUid] 7 "1000" "1000" 100 2).covers = true :=
  envObs_numeric_two_sided.2.2

example : ¬ (∀ (db : List PwEntry) (ls : List (List Char)) (u : Nat)
    (field owner : String) (start count : Nat), PwNamesUnique db →
      owner ∈ (snapOf db u).names →
      (cEnvObs db ls field owner start count).covers =
        (theoryEnvObs db ls u field owner start count).covers) :=
  envObs_no_uniform_correspondence

example : programLookup shippedProgram "json_parse" ≠ none := by decide

example : externExec "getpwnam" Mem.empty [] = .error .undefinedValue :=
  (extern_layer_env.1 Mem.empty [])

example : closureUnits.contains "subordinateio" = true := by decide

example : SnapshotCoherent stableAlice.rows stableAlice.snap :=
  stableSnapshot_coherent stableAlice

example : LookupSound (findRange stableAlice.snap stableAlice.rows)
    stableAlice.rows stableAlice.snap :=
  stableSnapshot_lookupSound stableAlice

example : LookupCovers (findRange stableAlice.snap stableAlice.rows)
    stableAlice.rows stableAlice.snap :=
  stableSnapshot_lookupCovers stableAlice

example : ∀ start stop,
    scan (findRange stableAlice.snap stableAlice.rows) stableAlice.owner start stop = true →
      ∀ u, start ≤ u → u ≤ stop →
        ∃ d ∈ stableAlice.rows, OwnerResolves stableAlice.snap d ∧
          InRange d.start d.count u :=
  stableSnapshot_scan_sound stableAlice

example : ∀ start stop, start ≤ stop →
    (∀ u, start ≤ u → u ≤ stop →
      ∃ d ∈ stableAlice.rows, OwnerResolves stableAlice.snap d ∧
        InRange d.start d.count u) →
    scan (findRange stableAlice.snap stableAlice.rows) stableAlice.owner start stop = true :=
  stableSnapshot_scan_complete stableAlice

example : stableAlice.backend.hasRange "alice" 100 2 = true :=
  stableSnapshot_haveRange_complete stableAlice (by decide) stableAlice_covers

example : Covers stableAlice.rows stableAlice.snap ⟨0, 100, 2⟩ :=
  stableSnapshot_haveRange_sound stableAlice
    (stableSnapshot_haveRange_complete stableAlice (by decide) stableAlice_covers)

example : Covers stableAlice.rows stableAlice.snap ⟨0, 100, 2⟩ :=
  stableSnapshot_cHaveRange_covers stableAlice stableAlice_nonNumericNames
    stableAlice_nonNumericOwners stableAlice_cHaveRange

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
