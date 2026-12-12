/-
The axiom census and non-triviality fixtures for `newuidmap`'s file backend.

Every theorem of the module is reported here with the axioms it depends on, and
the fixture set below exercises the scan's four cases, both `find_range` passes,
the coherent-snapshot premise and the two conditions under which the scan's
positive answer is refuted. `run.sh` elaborates this file, runs the `#guard`
facts, and requires each report to name only the repository's allowed axioms,
with no `sorryAx`.

The shared fixture values (`alice`, `aliceRow`, `bobRow`, `adjacentRows`,
`threeRowRows`) are the policy page's; the definitions below add the stores the
scan fixtures need.
-/
import Sealean.Newuidmap.File

namespace Sealean.Newuidmap

/-! ## Axiom census -/

#print axioms Sealean.Newuidmap.scan_exhausted
#print axioms Sealean.Newuidmap.scan_none
#print axioms Sealean.Newuidmap.scan_final
#print axioms Sealean.Newuidmap.scan_advance
#print axioms Sealean.Newuidmap.haveRange_pos
#print axioms Sealean.Newuidmap.haveRange_zero
#print axioms Sealean.Newuidmap.LookupSound
#print axioms Sealean.Newuidmap.LookupCovers
#print axioms Sealean.Newuidmap.scan_step
#print axioms Sealean.Newuidmap.scan_measure
#print axioms Sealean.Newuidmap.scan_sound
#print axioms Sealean.Newuidmap.haveRange_covers
#print axioms Sealean.Newuidmap.scan_complete
#print axioms Sealean.Newuidmap.haveRange_complete
#print axioms Sealean.Newuidmap.ofLookup_sound
#print axioms Sealean.Newuidmap.ofLookup_zero
#print axioms Sealean.Newuidmap.firstRow_mem
#print axioms Sealean.Newuidmap.firstRow_spec
#print axioms Sealean.Newuidmap.firstRow_complete
#print axioms Sealean.Newuidmap.findRange_lookupSound
#print axioms Sealean.Newuidmap.findRange_lookupCovers
#print axioms Sealean.Newuidmap.findRange_realizes
#print axioms Sealean.Newuidmap.scanBackend_sound
#print axioms Sealean.Newuidmap.scanBackend_zero
#print axioms Sealean.Newuidmap.scanBackend_covers
#print axioms Sealean.Newuidmap.scanBackend_complete

/-! ## Fixture values -/

def aliceAlias : IdentitySnapshot := ⟨1000, ["alice", "a2"]⟩

def aliasRow (start count : Nat) : Delegation := ⟨⟨1000, "a2"⟩, start, count⟩

def overlapRows : List Delegation := [aliceRow 100 3, aliceRow 102 3]

def prefixRows : List Delegation := [aliceRow 98 5]

def gapRows : List Delegation := [aliceRow 300 1, aliceRow 302 1]

def foreignRows : List Delegation := [bobRow 100 2]

def mixedForeignRows : List Delegation := [bobRow 100 1, aliceRow 101 1]

/-- A stored row whose owner name is the caller's but whose uid is not. -/
def nameOnlyRow : Delegation := ⟨⟨1001, "alice"⟩, 100, 2⟩

/-- A stored row whose owner carries the caller's uid but not its name. -/
def uidOnlyRow : Delegation := ⟨⟨1000, "mallory"⟩, 100, 2⟩

def aliasRows : List Delegation := [aliasRow 98 5]

/-! ## Coherent snapshots -/

theorem adjacentRows_coherent : SnapshotCoherent adjacentRows alice := by
  intro d hd
  simp only [adjacentRows, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl <;> simp [alice, aliceRow]

theorem threeRowRows_coherent : SnapshotCoherent threeRowRows alice := by
  intro d hd
  simp only [threeRowRows, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> simp [alice, aliceRow]

theorem overlapRows_coherent : SnapshotCoherent overlapRows alice := by
  intro d hd
  simp only [overlapRows, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl <;> simp [alice, aliceRow]

theorem prefixRows_coherent : SnapshotCoherent prefixRows alice := by
  intro d hd
  simp only [prefixRows, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl
  simp [alice, aliceRow]

theorem aliasRows_coherent : SnapshotCoherent aliasRows aliceAlias := by
  intro d hd
  simp only [aliasRows, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl
  simp [aliceAlias, aliasRow]

/-! ## Covered requests -/

theorem adjacentRows_covers : Covers adjacentRows alice ⟨0, 100, 2⟩ := by
  intro u hu
  have h1 : 100 ≤ u := hu.1
  have h2 : u - 100 < 2 := hu.2
  have hu' : u = 100 ∨ u = 101 := by omega
  rcases hu' with rfl | rfl
  · exact ⟨aliceRow 100 1, by simp [adjacentRows],
      by simp [OwnerResolves, aliceRow, alice], by decide⟩
  · exact ⟨aliceRow 101 1, by simp [adjacentRows],
      by simp [OwnerResolves, aliceRow, alice], by decide⟩

theorem threeRowRows_covers : Covers threeRowRows alice ⟨0, 200, 3⟩ := by
  intro u hu
  have h1 : 200 ≤ u := hu.1
  have h2 : u - 200 < 3 := hu.2
  have hu' : u = 200 ∨ u = 201 ∨ u = 202 := by omega
  rcases hu' with rfl | rfl | rfl
  · exact ⟨aliceRow 200 1, by simp [threeRowRows],
      by simp [OwnerResolves, aliceRow, alice], by decide⟩
  · exact ⟨aliceRow 201 1, by simp [threeRowRows],
      by simp [OwnerResolves, aliceRow, alice], by decide⟩
  · exact ⟨aliceRow 202 1, by simp [threeRowRows],
      by simp [OwnerResolves, aliceRow, alice], by decide⟩

theorem overlapRows_covers : Covers overlapRows alice ⟨0, 100, 5⟩ := by
  intro u hu
  have h1 : 100 ≤ u := hu.1
  have h2 : u - 100 < 5 := hu.2
  have hu' : u = 100 ∨ u = 101 ∨ u = 102 ∨ u = 103 ∨ u = 104 := by omega
  rcases hu' with rfl | rfl | rfl | rfl | rfl
  · exact ⟨aliceRow 100 3, by simp [overlapRows],
      by simp [OwnerResolves, aliceRow, alice], by decide⟩
  · exact ⟨aliceRow 100 3, by simp [overlapRows],
      by simp [OwnerResolves, aliceRow, alice], by decide⟩
  · exact ⟨aliceRow 100 3, by simp [overlapRows],
      by simp [OwnerResolves, aliceRow, alice], by decide⟩
  · exact ⟨aliceRow 102 3, by simp [overlapRows],
      by simp [OwnerResolves, aliceRow, alice], by decide⟩
  · exact ⟨aliceRow 102 3, by simp [overlapRows],
      by simp [OwnerResolves, aliceRow, alice], by decide⟩

theorem prefixRows_covers : Covers prefixRows alice ⟨0, 100, 3⟩ := by
  intro u hu
  have h1 : 100 ≤ u := hu.1
  have h2 : u - 100 < 3 := hu.2
  refine ⟨aliceRow 98 5, by simp [prefixRows],
    by simp [OwnerResolves, aliceRow, alice], ?_⟩
  exact show InRange 98 5 u from ⟨by omega, by omega⟩

theorem aliasRows_covers : Covers aliasRows aliceAlias ⟨0, 100, 3⟩ := by
  intro u hu
  have h1 : 100 ≤ u := hu.1
  have h2 : u - 100 < 3 := hu.2
  refine ⟨aliasRow 98 5, by simp [aliasRows],
    by simp [OwnerResolves, aliasRow, aliceAlias], ?_⟩
  exact show InRange 98 5 u from ⟨by omega, by omega⟩

/-! ## Refuted coverage -/

theorem gapRows_not_covers : ¬ Covers gapRows alice ⟨0, 300, 3⟩ := by
  intro hcov
  have hmem := hcov 301 (show InRange 300 3 301 from by decide)
  have hpc : pointCovered gapRows alice 301 = true := pointCovered_iff.mpr hmem
  have hfalse : pointCovered gapRows alice 301 = false := by decide
  rw [hfalse] at hpc
  exact absurd hpc (by simp)

theorem foreignRows_not_covers : ¬ Covers foreignRows alice ⟨0, 100, 2⟩ := by
  intro hcov
  have hmem := hcov 100 (show InRange 100 2 100 from by decide)
  have hpc : pointCovered foreignRows alice 100 = true := pointCovered_iff.mpr hmem
  have hfalse : pointCovered foreignRows alice 100 = false := by decide
  rw [hfalse] at hpc
  exact absurd hpc (by simp)

theorem mixedForeignRows_not_covers : ¬ Covers mixedForeignRows alice ⟨0, 100, 2⟩ := by
  intro hcov
  have hmem := hcov 100 (show InRange 100 2 100 from by decide)
  have hpc : pointCovered mixedForeignRows alice 100 = true := pointCovered_iff.mpr hmem
  have hfalse : pointCovered mixedForeignRows alice 100 = false := by decide
  rw [hfalse] at hpc
  exact absurd hpc (by simp)

theorem uidOnly_not_resolves : ¬ OwnerResolves alice uidOnlyRow := by
  intro h
  have h' : uidOnlyRow.owner.uid = alice.uid ∧ uidOnlyRow.owner.name ∈ alice.names := h
  have hname : uidOnlyRow.owner.name ∈ alice.names := h'.2
  simp [uidOnlyRow, alice] at hname

theorem uidOnly_not_covers : ¬ Covers [uidOnlyRow] alice ⟨0, 100, 2⟩ := by
  intro hcov
  have hmem := hcov 100 (show InRange 100 2 100 from by decide)
  have hpc : pointCovered [uidOnlyRow] alice 100 = true := pointCovered_iff.mpr hmem
  have hfalse : pointCovered [uidOnlyRow] alice 100 = false := by decide
  rw [hfalse] at hpc
  exact absurd hpc (by simp)

theorem uidOnly_not_coherent : ¬ SnapshotCoherent [uidOnlyRow] alice := by
  intro hcoh
  have hi := hcoh uidOnlyRow (by simp)
  have huid : uidOnlyRow.owner.uid = alice.uid := rfl
  have hname : uidOnlyRow.owner.name ∈ alice.names := hi.mpr huid
  simp [uidOnlyRow, alice] at hname

theorem uidOnly_not_sound : ¬ LookupSound (findRange alice [uidOnlyRow]) [uidOnlyRow] alice := by
  intro hS
  have htest : UidHit alice 100 uidOnlyRow := ⟨rfl, by decide⟩
  obtain ⟨r, hr⟩ := firstRow_complete (p := UidHit alice 100)
    (hp := fun _ h => h.2) (rows := [uidOnlyRow]) (d := uidOnlyRow) (by simp) htest
  have hnone : firstRow 100 (NameHit "alice" 100) (fun _ h => h.2) [uidOnlyRow] = none := by
    simp [firstRow, NameHit, InRange, uidOnlyRow]
  have hL : findRange alice [uidOnlyRow] "alice" 100 = some r := by
    simp only [findRange, hnone]
    rw [if_pos (show "alice" ∈ alice.names by simp [alice])]
    exact hr
  have hrow : r.row = uidOnlyRow := by simpa using firstRow_mem hr
  obtain ⟨-, hres⟩ := hS "alice" 100 (by simp [alice]) hL
  rw [hrow] at hres
  exact uidOnly_not_resolves hres

theorem nameOnly_not_resolves : ¬ OwnerResolves alice nameOnlyRow := by
  intro h
  have h' : nameOnlyRow.owner.uid = alice.uid ∧ nameOnlyRow.owner.name ∈ alice.names := h
  have huid : nameOnlyRow.owner.uid = alice.uid := h'.1
  simp [nameOnlyRow, alice] at huid

theorem nameOnly_not_covers : ¬ Covers [nameOnlyRow] alice ⟨0, 100, 2⟩ := by
  intro hcov
  have hmem := hcov 100 (show InRange 100 2 100 from by decide)
  have hpc : pointCovered [nameOnlyRow] alice 100 = true := pointCovered_iff.mpr hmem
  have hfalse : pointCovered [nameOnlyRow] alice 100 = false := by decide
  rw [hfalse] at hpc
  exact absurd hpc (by simp)

theorem nameOnly_not_coherent : ¬ SnapshotCoherent [nameOnlyRow] alice := by
  intro hcoh
  have hi := hcoh nameOnlyRow (by simp)
  have hname : nameOnlyRow.owner.name ∈ alice.names := by simp [nameOnlyRow, alice]
  have huid : nameOnlyRow.owner.uid = alice.uid := hi.mp hname
  simp [nameOnlyRow, alice] at huid

theorem nameOnly_not_sound : ¬ LookupSound (findRange alice [nameOnlyRow]) [nameOnlyRow] alice := by
  intro hS
  have htest : NameHit "alice" 100 nameOnlyRow := ⟨rfl, by decide⟩
  obtain ⟨r, hr⟩ := firstRow_complete (p := NameHit "alice" 100)
    (hp := fun _ h => h.2) (rows := [nameOnlyRow]) (d := nameOnlyRow) (by simp) htest
  have hL : findRange alice [nameOnlyRow] "alice" 100 = some r := by
    simp only [findRange, hr]
  have hrow : r.row = nameOnlyRow := by simpa using firstRow_mem hr
  obtain ⟨-, hres⟩ := hS "alice" 100 (by simp [alice]) hL
  rw [hrow] at hres
  exact nameOnly_not_resolves hres

/-! ## The stored-row lookup does not answer at the gaps -/

theorem gapRows_lookup_none : findRange alice gapRows "alice" 301 = none := by
  have hnone : firstRow 301 (NameHit "alice" 301) (fun _ h => h.2) gapRows = none := by
    simp [firstRow, NameHit, InRange, gapRows, aliceRow]
  have hnone2 : firstRow 301 (UidHit alice 301) (fun _ h => h.2) gapRows = none := by
    simp [firstRow, UidHit, InRange, gapRows, aliceRow]
  simp only [findRange, hnone]
  rw [if_pos (show "alice" ∈ alice.names by simp [alice]), hnone2]

theorem bob_lookup_none : findRange alice adjacentRows "bob" 100 = none := by
  have hnone : firstRow 100 (NameHit "bob" 100) (fun _ h => h.2) adjacentRows = none := by
    simp [firstRow, NameHit, InRange, adjacentRows, aliceRow]
  simp only [findRange, hnone]
  rw [if_neg (by simp [alice])]

/-! ## The loop's four cases -/

/-- An exhausted interval: the frontier is already past `stop`. -/
example : scan (findRange alice adjacentRows) "alice" 101 100 = false :=
  scan_exhausted (findRange alice adjacentRows) "alice" 101 100 (by omega)

/-- The absent-lookup exit at the gap uid `301`. -/
example : scan (findRange alice gapRows) "alice" 301 302 = false :=
  scan_none (findRange alice gapRows) "alice" 301 302 (by omega) gapRows_lookup_none

/-- The accepting step at the adjacent pair's second row. -/
example : scan (findRange alice adjacentRows) "alice" 101 101 = true :=
  scan_final (findRange alice adjacentRows) "alice" 101 101 (by omega)
    ⟨aliceRow 101 1, by decide⟩ (by rfl) (by decide)

/-- The advancing step: the frontier moves from `100` past the first row. -/
example : scan (findRange alice adjacentRows) "alice" 100 101 =
    scan (findRange alice adjacentRows) "alice" 101 101 :=
  scan_advance (findRange alice adjacentRows) "alice" 100 101 (by omega)
    ⟨aliceRow 100 1, by decide⟩ (by rfl) (by decide)

/-- The advancing step jumps over the whole first overlapping row. -/
example : scan (findRange alice overlapRows) "alice" 100 104 =
    scan (findRange alice overlapRows) "alice" 103 104 :=
  scan_advance (findRange alice overlapRows) "alice" 100 104 (by omega)
    ⟨aliceRow 100 3, by decide⟩ (by rfl) (by decide)

/-- The request entry at a positive count, and the zero-count rule. -/
example : haveRange (findRange alice adjacentRows) "alice" 100 2 =
    scan (findRange alice adjacentRows) "alice" 100 101 :=
  haveRange_pos (findRange alice adjacentRows) "alice" 100 2 (by decide)

example : haveRange (findRange alice adjacentRows) "alice" 100 0 = false :=
  haveRange_zero (findRange alice adjacentRows) "alice" 100

/-! ## The frontier and the measure -/

/-- The overlapping row strictly advances the frontier and stays inside the
request. -/
example : 100 < (aliceRow 100 3).start + (aliceRow 100 3).count ∧
    (aliceRow 100 3).start + (aliceRow 100 3).count ≤ 104 :=
  scan_step (start := 100) (stop := 104) (r := ⟨aliceRow 100 3, by decide⟩)
    (by omega) (by decide)

/-- The measure strictly decreases across that step. -/
example : 104 - ((aliceRow 100 3).start + (aliceRow 100 3).count) < 104 - 100 :=
  scan_measure (start := 100) (stop := 104) (r := ⟨aliceRow 100 3, by decide⟩)
    (by omega) (by decide)

/-! ## The lookup answers stored rows only -/

example : ∃ r : RowAt 101, firstRow 101 (NameHit "alice" 101) (fun _ h => h.2)
    adjacentRows = some r ∧ r.row ∈ adjacentRows := by
  obtain ⟨r, hr⟩ := firstRow_complete (p := NameHit "alice" 101)
    (hp := fun _ h => h.2) (rows := adjacentRows) (d := aliceRow 101 1)
    (by simp [adjacentRows]) ⟨rfl, by decide⟩
  exact ⟨r, hr, firstRow_mem hr⟩

/-- The answered row satisfies the pass's test but need not be snapshot-owned. -/
example : UidHit alice 100 uidOnlyRow := ⟨rfl, by decide⟩

example : NameHit "alice" 100 nameOnlyRow := ⟨rfl, by decide⟩

/-- No row of the gapped store satisfies the test at the gap uid. -/
example : (firstRow 301 (NameHit "alice" 301) (fun _ h => h.2) gapRows).isSome = false := by
  have h : firstRow 301 (NameHit "alice" 301) (fun _ h => h.2) gapRows = none := by
    simp [firstRow, NameHit, InRange, gapRows, aliceRow]
  rw [h]
  rfl

/-- The answered row's test is the pass's test, for a hypothesis-driven row. -/
example : ∀ r : RowAt 101, firstRow 101 (NameHit "alice" 101) (fun _ h => h.2)
    adjacentRows = some r → NameHit "alice" 101 r.row :=
  fun _ hr => firstRow_spec hr

/-! ## Soundness and completeness at the fixtures -/

/-- A positive scan covers the whole frontier interval. -/
theorem adjacent_scan_true : scan (findRange alice adjacentRows) "alice" 100 101 = true :=
  scan_complete (findRange_lookupCovers adjacentRows alice) (by simp [alice]) 100 101
    (by omega) (fun u h1 h2 => adjacentRows_covers u (show InRange 100 2 u from ⟨h1, by omega⟩))

example : ∀ u, 100 ≤ u → u ≤ 101 →
    ∃ d ∈ adjacentRows, OwnerResolves alice d ∧ InRange d.start d.count u :=
  scan_sound (findRange_lookupSound adjacentRows_coherent) (by simp [alice]) 100 101
    adjacent_scan_true

/-- The headline: the concrete two-row scan's positive answer is `Covers`. -/
example : Covers adjacentRows alice ⟨0, 100, 2⟩ :=
  scanBackend_covers adjacentRows_coherent (by simp [alice])
    (scanBackend_complete (rows := adjacentRows) (snap := alice) (owner := "alice")
      (start := 100) (count := 2) (by simp [alice]) (by decide) adjacentRows_covers)

/-- The three-row request is authorized by its coverage. -/
example : Authorized threeRowRows alice ⟨0, 200, 3⟩ :=
  authorized_of_positive (by decide) threeRowRows_covers

/-- The three-row cover: three advancing steps still accept. -/
example : Covers threeRowRows alice ⟨0, 200, 3⟩ :=
  scanBackend_covers threeRowRows_coherent (by simp [alice])
    (scanBackend_complete (rows := threeRowRows) (snap := alice) (owner := "alice")
      (start := 200) (count := 3) (by simp [alice]) (by decide) threeRowRows_covers)

/-- The overlapping rows: the frontier jumps from `100` to `103`. -/
example : Covers overlapRows alice ⟨0, 100, 5⟩ :=
  scanBackend_covers overlapRows_coherent (by simp [alice])
    (scanBackend_complete (rows := overlapRows) (snap := alice) (owner := "alice")
      (start := 100) (count := 5) (by simp [alice]) (by decide) overlapRows_covers)

/-- A row starting before the request start still covers it. -/
example : Covers prefixRows alice ⟨0, 100, 3⟩ :=
  scanBackend_covers prefixRows_coherent (by simp [alice])
    (scanBackend_complete (rows := prefixRows) (snap := alice) (owner := "alice")
      (start := 100) (count := 3) (by simp [alice]) (by decide) prefixRows_covers)

/-- The uid pass answers a row whose owner carries the snapshot's uid. -/
example : OwnerResolves aliceAlias (aliasRow 98 5) := by
  simp [OwnerResolves, aliasRow, aliceAlias]

example : Covers aliasRows aliceAlias ⟨0, 100, 3⟩ :=
  scanBackend_covers aliasRows_coherent (by simp [aliceAlias])
    (scanBackend_complete (rows := aliasRows) (snap := aliceAlias) (owner := "alice")
      (start := 100) (count := 3) (by simp [aliceAlias]) (by decide) aliasRows_covers)

/-- The concrete backend satisfies N5's two interface propositions. -/
example : (FileBackend.scan alice adjacentRows).Sound alice :=
  scanBackend_sound adjacentRows_coherent

example : (FileBackend.scan alice adjacentRows).Zero :=
  scanBackend_zero alice adjacentRows

/-- The interface is inhabited: one lookup is both sound and complete. -/
example : ∃ L : Lookup, LookupSound L adjacentRows alice ∧ LookupCovers L adjacentRows alice :=
  findRange_realizes adjacentRows_coherent

/-! ## The caller absent from the snapshot -/

/-- A caller whose name does not resolve skips the uid pass and is not covered. -/
example : haveRange (findRange alice adjacentRows) "bob" 100 2 = false := by
  rw [haveRange_pos (findRange alice adjacentRows) "bob" 100 2 (by decide)]
  exact scan_none (findRange alice adjacentRows) "bob" 100 101 (by omega) bob_lookup_none

/-! ## The zero-count rule through N5 -/

example : FileBackend.Zero (FileBackend.scan alice adjacentRows) :=
  scanBackend_zero alice adjacentRows

example : haveSubUids none (FileBackend.scan alice adjacentRows) "alice" 100 0 = false :=
  haveSubUids_zero (scanBackend_zero alice adjacentRows)

/-! ## The evaluator's readings -/

#guard haveRange (findRange alice adjacentRows) "alice" 100 2
#guard haveRange (findRange alice threeRowRows) "alice" 200 3
#guard haveRange (findRange alice overlapRows) "alice" 100 5
#guard haveRange (findRange alice prefixRows) "alice" 100 3
#guard !haveRange (findRange alice gapRows) "alice" 300 3
#guard !haveRange (findRange alice foreignRows) "alice" 100 2
#guard !haveRange (findRange alice mixedForeignRows) "alice" 100 2
#guard haveRange (findRange alice [uidOnlyRow]) "alice" 100 2
#guard haveRange (findRange alice [nameOnlyRow]) "alice" 100 2
#guard haveRange (findRange aliceAlias aliasRows) "alice" 100 3
#guard !haveRange (findRange alice adjacentRows) "bob" 100 2
#guard !haveRange (findRange alice adjacentRows) "alice" 100 0
#guard !scan (findRange alice adjacentRows) "alice" 101 100
#guard !pointCovered gapRows alice 301
#guard !pointCovered foreignRows alice 100

end Sealean.Newuidmap
