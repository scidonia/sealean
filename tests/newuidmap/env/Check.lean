/-
The axiom census and non-triviality fixtures for `newuidmap`'s environment layer.

Every public theorem of the module is reported here with the axioms it depends on, and
the fixture set below exercises the line format (fields, refusals, the length
bound, the NIS skip), the numeric field's accepted language, owner resolution's
two branches with their canonical names, the store's provenance and bounds, the
snapshot's coherence and the two environment theorems. `run.sh` elaborates this
file, runs the `#guard` facts, and requires each report to name only the
repository's allowed axioms, with no `sorryAx`.
-/
import Sealean.Newuidmap.Env

namespace Sealean.Newuidmap

/-! ## Axiom census -/

#print axioms Sealean.Newuidmap.splitColon_spec
#print axioms Sealean.Newuidmap.splitColon_complete
#print axioms Sealean.Newuidmap.parseLine_sound
#print axioms Sealean.Newuidmap.parseLine_complete
#print axioms Sealean.Newuidmap.loadRows_sound
#print axioms Sealean.Newuidmap.numField_sound
#print axioms Sealean.Newuidmap.numField_complete
#print axioms Sealean.Newuidmap.resolveName_spec
#print axioms Sealean.Newuidmap.rowsOf_sound
#print axioms Sealean.Newuidmap.rowsOf_complete
#print axioms Sealean.Newuidmap.rowsOf_bounds
#print axioms Sealean.Newuidmap.snapshotCoherent_rowsOf
#print axioms Sealean.Newuidmap.env_scan_covers
#print axioms Sealean.Newuidmap.env_authorized
#print axioms Sealean.Newuidmap.PwNamesUnique
#print axioms Sealean.Newuidmap.NumField

/-! ## Fixture values -/

def pwAlice : PwEntry := ⟨"alice", 1000⟩

def pwBob : PwEntry := ⟨"bob", 1001⟩

def pwA2 : PwEntry := ⟨"a2", 1000⟩

def pwdb : List PwEntry := [pwAlice, pwBob]

def aliasdb : List PwEntry := [pwAlice, pwA2]

def dupnamedb : List PwEntry := [⟨"alice", 1001⟩, pwAlice]

def line (s : String) : List Char := s.toList

theorem pwdb_unique : PwNamesUnique pwdb := by
  intro e1 h1 e2 h2 hname
  simp only [pwdb, List.mem_cons, List.mem_nil_iff, or_false] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all [pwAlice, pwBob]

theorem aliasdb_unique : PwNamesUnique aliasdb := by
  intro e1 h1 e2 h2 hname
  simp only [aliasdb, List.mem_cons, List.mem_nil_iff, or_false] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all [pwAlice, pwA2]

theorem dupnamedb_not_unique : ¬ PwNamesUnique dupnamedb := by
  intro h
  have hbad := h ⟨"alice", 1001⟩ (by simp [dupnamedb]) pwAlice (by simp [dupnamedb]) rfl
  simp [pwAlice] at hbad

/-! ## The line format -/

-- F1: three fields
#guard decide (parseLine (line "alice:100:2") = some ⟨"alice", 100, 2⟩)

-- F2: base-0 reuse — hexadecimal start, octal count
#guard decide (parseLine (line "alice:0x64:010") = some ⟨"alice", 100, 8⟩)

-- F3: refusals — too few fields, a trailing empty field, too many fields,
-- an empty owner, and an empty line
#guard decide (parseLine (line "alice:100") = none)
#guard decide (parseLine (line "alice:100:") = none)
#guard decide (parseLine (line "alice:100:2:3") = none)
#guard decide (parseLine (line ":100:2") = none)
#guard decide (parseLine (line "") = none)

-- F4: the 1024 bound, and a refused line not affecting the load
#guard decide (parseLine (List.replicate 1024 'a') = none)
#guard decide (loadRows [List.replicate 1024 'a', line "alice:100:2"] = [⟨"alice", 100, 2⟩])

-- F5: bounds — the largest start, a wider start, a wider count
#guard decide (parseLine (line "alice:4294967295:1") = some ⟨"alice", 4294967295, 1⟩)
#guard decide (parseLine (line "alice:4294967296:1") = none)
#guard decide (parseLine (line "alice:0:4294967296") = none)

-- F6: NIS lines carry no row
#guard decide (loadRows [line "+nis:100:2"] = [])
#guard decide (loadRows [line "-x:1:1", line "alice:100:2"] = [⟨"alice", 100, 2⟩])

-- F7: owner resolution's two branches, and a name absent from the snapshot
#guard decide (resolveName pwdb "1000" = some ⟨1000, "alice"⟩)
#guard decide (resolveName pwdb "alice" = some ⟨1000, "alice"⟩)
#guard decide (resolveName pwdb "carol" = none)

-- F8: the numeric field is base 10, and rejects a sign and a prefix
#guard decide (numField (line "1000") = some 1000)
#guard decide (numField (line "010") = some 10)
#guard decide (numField (line "-1") = none)
#guard decide (numField (line "0x10") = none)

-- F9: a numeric field resolves to the entry's canonical name
#guard decide (rowsOf pwdb [line "1000:100:2"] = [⟨⟨1000, "alice"⟩, 100, 2⟩])

-- F10: an unresolvable owner contributes no row
#guard decide (rowsOf pwdb [line "carol:100:2"] = [])

example : ¬ Covers [] (snapOf pwdb 1000) ⟨0, 100, 2⟩ :=
  not_covers_nil (by decide)

/-! ## The parsed store -/

/-- The stored row a parsed alice line yields. -/
private def envAliceRow : Delegation := ⟨⟨1000, "alice"⟩, 100, 2⟩

/-- The stored row a parsed a2 line yields. -/
private def envA2Row : Delegation := ⟨⟨1000, "a2"⟩, 98, 5⟩

private theorem envAliceRow_nameHit : NameHit "alice" 100 envAliceRow := by
  refine ⟨rfl, ?_⟩
  show InRange 100 2 100
  unfold InRange
  omega

private theorem envAliceRow_mem : envAliceRow ∈ [envAliceRow] := by simp

private theorem envA2Row_mem : envA2Row ∈ [envA2Row] := by simp

/-- The split of a three-field line. -/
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

private theorem colonFree_a2 : ColonFree "a2".toList := by
  intro c hc hcol
  subst hcol
  simp at hc

private theorem colonFree_98 : ColonFree "98".toList := by
  intro c hc hcol
  subst hcol
  simp at hc

private theorem colonFree_5 : ColonFree "5".toList := by
  intro c hc hcol
  subst hcol
  simp at hc

private theorem colonFree_max : ColonFree "4294967295".toList := by
  intro c hc hcol
  subst hcol
  simp at hc

private theorem colonFree_1 : ColonFree "1".toList := by
  intro c hc hcol
  subst hcol
  simp at hc

private theorem splitColon_alice1002 :
    splitColon (line "alice:100:2") = ["alice".toList, "100".toList, "2".toList] :=
  splitColon_of_three (by rfl) colonFree_alice colonFree_100 colonFree_2

private theorem splitColon_a2985 :
    splitColon (line "a2:98:5") = ["a2".toList, "98".toList, "5".toList] :=
  splitColon_of_three (by rfl) colonFree_a2 colonFree_98 colonFree_5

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

private theorem accepts_digits_98 : Accepts "98".toList 0 idMax 98 := by
  refine ⟨⟨[], Sign.none, "98".toList, by simp [Sign.toChars], rfl, trivial, ?_⟩, ?_, ?_⟩
  · exact DenotesBody.dec (c := '9') (cs := "8".toList) (by decide) (by decide) rfl
  · decide
  · unfold idMax convU32Max; decide

private theorem accepts_digits_5 :
    Accepts "5".toList 0 (Nat.min (idMax + 1 - 98) idMax) 5 := by
  refine ⟨⟨[], Sign.none, "5".toList, by simp [Sign.toChars], rfl, trivial, ?_⟩, by decide, ?_⟩
  · exact DenotesBody.dec (c := '5') (cs := []) (by decide) (by decide) rfl
  · unfold idMax convU32Max; decide

private theorem parseLine_alice1002 :
    parseLine (line "alice:100:2") = some ⟨"alice", 100, 2⟩ := by
  refine parseLine_complete (f0 := "alice".toList) (f1 := "100".toList) (f2 := "2".toList)
    (st := 100) (ct := 2) splitColon_alice1002 (by simp) (by simp) (by simp) ?_
    accepts_digits_100 accepts_digits_2
  simp [line]

private theorem parseLine_a2985 : parseLine (line "a2:98:5") = some ⟨"a2", 98, 5⟩ := by
  refine parseLine_complete (f0 := "a2".toList) (f1 := "98".toList) (f2 := "5".toList)
    (st := 98) (ct := 5) splitColon_a2985 (by simp) (by simp) (by simp) ?_
    accepts_digits_98 accepts_digits_5
  simp [line]

private theorem resolveName_alice : resolveName pwdb "alice" = some ⟨1000, "alice"⟩ := by
  rfl

private theorem resolveName_a2 : resolveName aliasdb "a2" = some ⟨1000, "a2"⟩ := by
  rfl

private theorem resolveName_dupname : resolveName dupnamedb "alice" = some ⟨1001, "alice"⟩ := by
  rfl

private theorem loadRows_alice :
    loadRows [line "alice:100:2"] = [⟨"alice", 100, 2⟩] := by
  unfold loadRows
  have hf : List.filter (fun l => !nisLine l) [line "alice:100:2"] = [line "alice:100:2"] := by
    simp [line, nisLine]
  rw [hf]
  simp [parseLine_alice1002]

private theorem loadRows_a2 : loadRows [line "a2:98:5"] = [⟨"a2", 98, 5⟩] := by
  unfold loadRows
  have hf : List.filter (fun l => !nisLine l) [line "a2:98:5"] = [line "a2:98:5"] := by
    simp [line, nisLine]
  rw [hf]
  simp [parseLine_a2985]

private theorem rows_alice : rowsOf pwdb [line "alice:100:2"] = [envAliceRow] := by
  unfold rowsOf envAliceRow
  rw [loadRows_alice]
  simp [resolveName_alice]

private theorem rows_a2 : rowsOf aliasdb [line "a2:98:5"] = [envA2Row] := by
  unfold rowsOf envA2Row
  rw [loadRows_a2]
  simp [resolveName_a2]

private theorem rows_dupname :
    rowsOf dupnamedb [line "alice:100:2"] = [⟨⟨1001, "alice"⟩, 100, 2⟩] := by
  unfold rowsOf
  rw [loadRows_alice]
  simp [resolveName_dupname]

private theorem splitColon_max1 : splitColon (line "alice:4294967295:1") =
    ["alice".toList, "4294967295".toList, "1".toList] :=
  splitColon_of_three (by rfl) colonFree_alice colonFree_max colonFree_1

private theorem splitColon_max2 : splitColon (line "alice:4294967295:2") =
    ["alice".toList, "4294967295".toList, "2".toList] :=
  splitColon_of_three (by rfl) colonFree_alice colonFree_max colonFree_2

private theorem parseLine_max1 : parseLine (line "alice:4294967295:1") =
    some ⟨"alice", 4294967295, 1⟩ := by
  simp only [parseLine]
  rw [splitColon_max1]
  simp [line, idMax, convU32Max, convU64Max, parseRef, scanSignedNum, okValue, stripSign,
    scanBody, isDig, isSpace, decVal, valOf, digVal]

private theorem parseLine_max2 : parseLine (line "alice:4294967295:2") = none := by
  simp only [parseLine]
  rw [splitColon_max2]
  simp [line, idMax, convU32Max, convU64Max, parseRef, scanSignedNum, okValue, stripSign,
    scanBody, isDig, isSpace, decVal, valOf, digVal]

private theorem loadRows_max1 : loadRows [line "alice:4294967295:1"] =
    [⟨"alice", 4294967295, 1⟩] := by
  unfold loadRows
  have hf : List.filter (fun l => !nisLine l) [line "alice:4294967295:1"] =
      [line "alice:4294967295:1"] := by
    simp [line, nisLine]
  rw [hf]
  simp [parseLine_max1]

private theorem loadRows_max2 : loadRows [line "alice:4294967295:2"] = [] := by
  unfold loadRows
  have hf : List.filter (fun l => !nisLine l) [line "alice:4294967295:2"] =
      [line "alice:4294967295:2"] := by
    simp [line, nisLine]
  rw [hf]
  simp [parseLine_max2]

private theorem rows_max1 : rowsOf pwdb [line "alice:4294967295:1"] =
    [⟨⟨1000, "alice"⟩, 4294967295, 1⟩] := by
  unfold rowsOf
  rw [loadRows_max1]
  simp [resolveName_alice]

private theorem rows_max2 : rowsOf pwdb [line "alice:4294967295:2"] = [] := by
  unfold rowsOf
  rw [loadRows_max2]
  simp

/-! ## The store's provenance and bounds -/

example : ∃ l ∈ [line "alice:100:2"], nisLine l = false ∧ parseLine l = some ⟨"alice", 100, 2⟩ :=
  loadRows_sound (by rw [loadRows_alice]; simp)

example : (⟨⟨1000, "alice"⟩, 100, 2⟩ : Delegation) ∈ rowsOf pwdb [line "alice:100:2"] :=
  rowsOf_complete (l := line "alice:100:2") (r := ⟨"alice", 100, 2⟩) (p := ⟨1000, "alice"⟩)
    (by simp) (by simp [line, nisLine]) parseLine_alice1002 resolveName_alice

example : ∀ d ∈ rowsOf pwdb [line "alice:4294967295:1"],
    d.start ≤ idMax ∧ d.count ≤ idMax ∧ d.count ≤ idMax + 1 - d.start :=
  fun _ hd => rowsOf_bounds hd

example : (⟨⟨1000, "alice"⟩, 4294967295, 1⟩ : Delegation) ∈
    rowsOf pwdb [line "alice:4294967295:1"] := by
  rw [rows_max1]
  simp

example : rowsOf pwdb [line "alice:4294967295:2"] = [] := rows_max2

/-! ## The environment theorem -/

/-- The stored row's range does not reach a third uid. -/
private theorem not_inRange_102 : ¬ InRange 100 2 102 := by
  unfold InRange
  omega

/-- F11: a positive scan over the parsed store covers the request. -/
example : Covers (rowsOf pwdb [line "alice:100:2"]) (snapOf pwdb 1000) ⟨0, 100, 2⟩ := by
  have hcov : Covers (rowsOf pwdb [line "alice:100:2"]) (snapOf pwdb 1000) ⟨0, 100, 2⟩ := by
    rw [rows_alice]
    intro u hu
    exact ⟨envAliceRow, envAliceRow_mem,
      ⟨rfl, by
        show "alice" ∈ (snapOf pwdb 1000).names
        simp [snapOf, namesOfUid, pwdb, pwAlice, pwBob]⟩, hu⟩
  exact env_scan_covers (db := pwdb) (ls := [line "alice:100:2"]) (u := 1000)
    (owner := "alice") (start := 100) (count := 2) pwdb_unique
    (by simp [snapOf, namesOfUid, pwdb, pwAlice, pwBob])
    (scanBackend_complete (rows := rowsOf pwdb [line "alice:100:2"]) (snap := snapOf pwdb 1000)
      (owner := "alice") (start := 100) (count := 2)
      (by simp [snapOf, namesOfUid, pwdb, pwAlice, pwBob]) (by decide) hcov)

/-- F12: the same store refuses the third uid, so a positive answer is not automatic. -/
private theorem firstRow_none {u : Nat} {p : Delegation → Prop} [DecidablePred p]
    {hp : ∀ d, p d → InRange d.start d.count u} {rows : List Delegation}
    (h : ∀ d ∈ rows, ¬ p d) : firstRow u p hp rows = none := by
  induction rows with
  | nil => rfl
  | cons d ds ih =>
    simp only [firstRow]
    rw [dite_eq_right (h d (by simp))]
    exact ih (fun x hx => h x (by simp [hx]))

example : (FileBackend.scan (snapOf pwdb 1000) (rowsOf pwdb [line "alice:100:2"])).hasRange
    "alice" 100 3 = false := by
  rw [rows_alice]
  show haveRange (findRange (snapOf pwdb 1000) [envAliceRow]) "alice" 100 3 = false
  rw [haveRange_pos _ _ _ _ (by decide)]
  obtain ⟨r0, hr0⟩ := firstRow_complete (hp := fun _ h => h.2) (u := 100)
    (p := NameHit "alice" 100) (rows := [envAliceRow]) envAliceRow_mem envAliceRow_nameHit
  have hfind : findRange (snapOf pwdb 1000) [envAliceRow] "alice" 100 = some r0 := by
    simp only [findRange]
    rw [hr0]
  have hrow : r0.row = envAliceRow := by
    have hm := firstRow_mem hr0
    simpa using hm
  have hstep : scan (findRange (snapOf pwdb 1000) [envAliceRow]) "alice" 100 102 =
      scan (findRange (snapOf pwdb 1000) [envAliceRow]) "alice" 102 102 := by
    rw [scan_advance _ _ 100 102 (by omega) r0 hfind (by rw [hrow]; simp [envAliceRow])]
    rw [hrow]
    rfl
  rw [hstep]
  apply scan_none _ _ 102 102 (by omega)
  simp only [findRange]
  rw [firstRow_none (u := 102) (p := NameHit "alice" 102) (hp := fun _ h => h.2)
    (rows := [envAliceRow]) (by
      intro d hd
      simp only [List.mem_singleton] at hd
      subst hd
      intro h
      exact not_inRange_102 h.2)]
  rw [ite_eq_left (by simp [snapOf, namesOfUid, pwdb, pwAlice, pwBob])]
  exact firstRow_none (u := 102) (p := UidHit (snapOf pwdb 1000) 102) (hp := fun _ h => h.2)
    (rows := [envAliceRow]) (by
      intro d hd
      simp only [List.mem_singleton] at hd
      subst hd
      intro h
      exact not_inRange_102 h.2)

/-- F13: the alias answers through the uid pass. -/
example : Covers (rowsOf aliasdb [line "a2:98:5"]) (snapOf aliasdb 1000) ⟨0, 100, 3⟩ := by
  have hcov : Covers (rowsOf aliasdb [line "a2:98:5"]) (snapOf aliasdb 1000) ⟨0, 100, 3⟩ := by
    rw [rows_a2]
    intro u hu
    refine ⟨envA2Row, envA2Row_mem,
      ⟨rfl, by
        show "a2" ∈ (snapOf aliasdb 1000).names
        simp [snapOf, namesOfUid, aliasdb, pwAlice, pwA2]⟩, ?_⟩
    have hu' : InRange 100 3 u := hu
    unfold InRange at hu'
    show InRange 98 5 u
    unfold InRange
    omega
  exact env_scan_covers (db := aliasdb) (ls := [line "a2:98:5"]) (u := 1000)
    (owner := "alice") (start := 100) (count := 3) aliasdb_unique
    (by simp [snapOf, namesOfUid, aliasdb, pwAlice, pwA2])
    (scanBackend_complete (rows := rowsOf aliasdb [line "a2:98:5"]) (snap := snapOf aliasdb 1000)
      (owner := "alice") (start := 100) (count := 3)
      (by simp [snapOf, namesOfUid, aliasdb, pwAlice, pwA2]) (by decide) hcov)

example : (FileBackend.scan (snapOf aliasdb 1000) (rowsOf aliasdb [line "a2:98:5"])).hasRange
    "alice" 100 3 = true := by
  have hcov : Covers (rowsOf aliasdb [line "a2:98:5"]) (snapOf aliasdb 1000) ⟨0, 100, 3⟩ := by
    rw [rows_a2]
    intro u hu
    refine ⟨envA2Row, envA2Row_mem,
      ⟨rfl, by
        show "a2" ∈ (snapOf aliasdb 1000).names
        simp [snapOf, namesOfUid, aliasdb, pwAlice, pwA2]⟩, ?_⟩
    have hu' : InRange 100 3 u := hu
    unfold InRange at hu'
    show InRange 98 5 u
    unfold InRange
    omega
  exact scanBackend_complete (rows := rowsOf aliasdb [line "a2:98:5"]) (snap := snapOf aliasdb 1000)
    (owner := "alice") (start := 100) (count := 3)
    (by simp [snapOf, namesOfUid, aliasdb, pwAlice, pwA2]) (by decide) hcov

/-- F14: a duplicate name refutes the coherence of the store it builds. -/
example : ¬ SnapshotCoherent (rowsOf dupnamedb [line "alice:100:2"]) (snapOf dupnamedb 1000) := by
  intro hcoh
  have hmem : (⟨⟨1001, "alice"⟩, 100, 2⟩ : Delegation) ∈
      rowsOf dupnamedb [line "alice:100:2"] := by
    rw [rows_dupname]
    simp
  have h := hcoh _ hmem
  have hname : (⟨⟨1001, "alice"⟩, 100, 2⟩ : Delegation).owner.name ∈
      (snapOf dupnamedb 1000).names := by
    simp [snapOf, namesOfUid, dupnamedb, pwAlice]
  have huid := h.mp hname
  exact absurd huid (by decide)

/-! ## F16: a numeric login name -/

/-- A passwd entry whose login name is the decimal string `"1000"`. -/
def envDb1000 : List PwEntry := [⟨"1000", 7⟩]

private theorem colonFree_7 : ColonFree "7".toList := by
  intro c hc hcol
  subst hcol
  simp at hc

private theorem colonFree_1000 : ColonFree "1000".toList := by
  intro c hc hcol
  subst hcol
  simp at hc

private theorem envDb1000_unique : PwNamesUnique envDb1000 := by
  intro e1 h1 e2 h2 _
  simp only [envDb1000, List.mem_cons, List.mem_nil_iff, or_false] at h1 h2
  rw [h1, h2]

private theorem splitColon_numeric : splitColon (line "7:100:2") =
    ["7".toList, "100".toList, "2".toList] :=
  splitColon_of_three (by rfl) colonFree_7 colonFree_100 colonFree_2

private theorem splitColon_numericField : splitColon (line "1000:100:2") =
    ["1000".toList, "100".toList, "2".toList] :=
  splitColon_of_three (by rfl) colonFree_1000 colonFree_100 colonFree_2

private theorem parseLine_numeric : parseLine (line "7:100:2") = some ⟨"7", 100, 2⟩ := by
  refine parseLine_complete (f0 := "7".toList) (f1 := "100".toList) (f2 := "2".toList)
    (st := 100) (ct := 2) splitColon_numeric (by simp) (by simp) (by simp) ?_
    accepts_digits_100 accepts_digits_2
  simp [line]

private theorem parseLine_numericField :
    parseLine (line "1000:100:2") = some ⟨"1000", 100, 2⟩ := by
  refine parseLine_complete (f0 := "1000".toList) (f1 := "100".toList) (f2 := "2".toList)
    (st := 100) (ct := 2) splitColon_numericField (by simp) (by simp) (by simp) ?_
    accepts_digits_100 accepts_digits_2
  simp [line]

private theorem resolveName_numeric : resolveName envDb1000 "7" = some ⟨7, "1000"⟩ := rfl

private theorem resolveName_numericField : resolveName envDb1000 "1000" = none := rfl

private theorem loadRows_numeric : loadRows [line "7:100:2"] = [⟨"7", 100, 2⟩] := by
  unfold loadRows
  have hf : List.filter (fun l => !nisLine l) [line "7:100:2"] = [line "7:100:2"] := by
    simp [line, nisLine]
  rw [hf]
  simp [parseLine_numeric]

private theorem loadRows_numericField : loadRows [line "1000:100:2"] = [⟨"1000", 100, 2⟩] := by
  unfold loadRows
  have hf : List.filter (fun l => !nisLine l) [line "1000:100:2"] = [line "1000:100:2"] := by
    simp [line, nisLine]
  rw [hf]
  simp [parseLine_numericField]

private theorem rows_numeric : rowsOf envDb1000 [line "7:100:2"] = [⟨⟨7, "1000"⟩, 100, 2⟩] := by
  unfold rowsOf
  rw [loadRows_numeric]
  simp [resolveName_numeric]

private theorem rows_numericField : rowsOf envDb1000 [line "1000:100:2"] = [] := by
  unfold rowsOf
  rw [loadRows_numericField]
  simp [resolveName_numericField]

/-- F16a: the owner field `"7"` is a decimal numeral, so `get_uid` reads it as
uid 7, `pwByUid` answers the entry `⟨"1000", 7⟩`, and the row is snapshot-owned
by the caller `7` under its canonical name `"1000"`. -/
example : Covers (rowsOf envDb1000 [line "7:100:2"]) (snapOf envDb1000 7) ⟨0, 100, 2⟩ := by
  have hcov : Covers (rowsOf envDb1000 [line "7:100:2"]) (snapOf envDb1000 7) ⟨0, 100, 2⟩ := by
    rw [rows_numeric]
    intro u hu
    exact ⟨⟨⟨7, "1000"⟩, 100, 2⟩, by simp,
      ⟨rfl, by
        show "1000" ∈ (snapOf envDb1000 7).names
        simp [snapOf, namesOfUid, envDb1000]⟩, hu⟩
  exact env_scan_covers (db := envDb1000) (ls := [line "7:100:2"]) (u := 7)
    (owner := "1000") (start := 100) (count := 2) envDb1000_unique
    (by simp [snapOf, namesOfUid, envDb1000])
    (scanBackend_complete (rows := rowsOf envDb1000 [line "7:100:2"])
      (snap := snapOf envDb1000 7) (owner := "1000") (start := 100) (count := 2)
      (by simp [snapOf, namesOfUid, envDb1000]) (by decide) hcov)

/-- F16b: the owner field `"1000"` is also a decimal numeral, so `get_uid` reads
it as uid 1000; `pwByUid` holds no such uid, so `resolveName` answers `none` and
the row contributes nothing — the field is never compared with a login name. -/
example : rowsOf envDb1000 [line "1000:100:2"] = [] := rows_numericField


end Sealean.Newuidmap
