/-
The kernel census and the checked fixtures of the environment refinement.

`tests/newuidmap/refinement/env/run.sh` requires exactly one `#print axioms`
report per name below, each naming only `propext`, `Classical.choice` and
`Quot.sound`, and no `sorryAx` anywhere. The `#guard` rows exercise the
transcribed structural functions; the `example`s instantiate the conditional
and numeric statements. This file defines nothing; it is elaborated with
`lake env lean`.
-/
import Sealean.Newuidmap.RefinementEnv

namespace Sealean.Newuidmap

/-! ## The census -/

#print axioms cSplitColon_eq
#print axioms cParseLine_eq
#print axioms cLoadRows_eq
#print axioms cGetUid_eq
#print axioms cResolveName_eq
#print axioms cFindRange_corresponds
#print axioms cScan_eq
#print axioms cHaveRange_eq
#print axioms cHaveRange_covers
#print axioms cHaveRange_iff_covers
#print axioms cEnv_authorized
#print axioms numericName_cGrants_modelDenies
#print axioms numericName_cRefuses_modelGrants
#print axioms numericName_two_sided
#print axioms numericName_no_uniform_correspondence
#print axioms NonNumericNames
#print axioms NonNumericOwners

/-! ## Fixture values -/

def aliceDb : List PwEntry := [⟨"alice", 1000⟩]

def line (s : String) : List Char := s.toList

/-! ## The model counterparts -/

#guard decide (splitColon (line "alice:100:2") =
  [line "alice", line "100", line "2"])
#guard decide (parseLine (line "alice:100:2") = some ⟨"alice", 100, 2⟩)
#guard decide (loadRows [line "alice:100:2"] = [⟨"alice", 100, 2⟩])
#guard decide (numField (line "1000") = some 1000)
#guard decide (resolveName aliceDb "1000" = some ⟨1000, "alice"⟩)

/-! ## The split transcription -/

#guard decide (cSplitColon (line "alice:100:2") =
  [line "alice", line "100", line "2"])
#guard decide (cSplitColon (line "a:b:c:") =
  [line "a", line "b", line "c", line ""])
#guard decide (cSplitColon (line "") = [[]])

/-! ## The parse transcription -/

#guard decide (cParseLine (line "alice:100:2") = some ⟨"alice", 100, 2⟩)
#guard decide (cParseLine (line "alice:100:2:3") = none)
#guard decide (cParseLine (line "alice:0x64:010") = some ⟨"alice", 100, 8⟩)
#guard decide (cParseLine (line "") = none)

/-! ## The load transcription -/

#guard decide (cLoadRows [line "+nis:100:2", line "alice:100:2"] =
  [⟨"alice", 100, 2⟩])
#guard decide (cLoadRows [line "-x:1:1"] = [])

/-! ## The numeric field -/

#guard decide (cGetUid (line "1000") = some 1000)
#guard decide (cGetUid (line "010") = some 10)
#guard decide (cGetUid (line "-1") = none)
#guard decide (cGetUid (line "0x10") = none)
#guard decide (cGetUid (line "4294967296") = none)
#guard decide (cGetUid (line "  +0") = some 0)

/-! ## Owner resolution -/

#guard decide (cResolveName aliceDb "1000" = some ⟨1000, "alice"⟩)
#guard decide (cResolveName aliceDb "alice" = some ⟨1000, "alice"⟩)
#guard decide (cResolveName aliceDb "carol" = none)
#guard decide (cResolveName aliceDb "-1" = none)

/-! ## The lookup and the loop -/

#guard decide ((cFindRange numericDb [numericLineOwner] "1000" 100).map
  (fun r => (r.row.start, r.row.count)) = some (100, 2))
#guard decide ((cFindRange numericDb [numericLineUid] "1000" 100).map
  (fun r => (r.row.start, r.row.count)) = none)

/-! ## The numeric disposition -/

example : ¬ (∀ (db : List PwEntry) (ls : List (List Char)) (u : Nat)
    (owner : String) (start count : Nat), PwNamesUnique db →
      owner ∈ (snapOf db u).names →
      cHaveRange db ls owner start count =
        (FileBackend.scan (snapOf db u) (rowsOf db ls)).hasRange owner start count) :=
  numericName_no_uniform_correspondence

example : cHaveRange numericDb [numericLineOwner] "1000" 100 2 = true :=
  numericName_cGrants_modelDenies.2.2.1

example : (FileBackend.scan (snapOf numericDb 7)
    (rowsOf numericDb [numericLineUid])).hasRange "1000" 100 2 = true :=
  numericName_cRefuses_modelGrants.2.2.2

/-! ## The conditional statements at the empty text -/

example : NonNumericNames aliceDb := by
  intro e he
  simp only [aliceDb, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst he
  decide

example : NonNumericOwners aliceDb [] := by
  intro r hr
  simp [loadRows] at hr

example : PwNamesUnique aliceDb := by
  intro e1 h1 e2 h2 hname
  simp only [aliceDb, List.mem_cons, List.mem_nil_iff, or_false] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all

example : cHaveRange aliceDb [] "alice" 100 2 =
    (FileBackend.scan (snapOf aliceDb 1000) (rowsOf aliceDb [])).hasRange
      "alice" 100 2 :=
  cHaveRange_eq (db := aliceDb) (ls := []) (u := 1000) (owner := "alice")
    (start := 100) (count := 2)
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

end Sealean.Newuidmap
