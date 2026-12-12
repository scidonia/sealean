/-
The file backend's `have_range` scan.

`newuidmap`'s `have_range` authorizes one request from several delegation rows:
it looks a stored row up at the current frontier uid, accepts when that row
reaches the request's last uid, and otherwise advances the frontier past that
row. This module states that loop over an abstract row lookup — a lookup answer
carries the proof that the row contains the queried uid, which is what makes the
loop terminate — proves a positive answer implies `Covers` over an identity
snapshot, proves the converse under a stated lookup-completeness assumption, and
realizes the lookup by a concrete scan of the row list.

The NSS plugin's `NssHandle.Sound` is a separate interface proposition; this
module neither states nor consumes it.
-/
import Sealean.Newuidmap.Extern

namespace Sealean.Newuidmap

/-! ## The lookup, the loop and the request entry -/

/-- A stored delegation row that contains the queried uid. `find_range`
guarantees containment of the queried subuid; the lookup's codomain records it,
so the scan's progress and its frontier bound are properties of the value rather
than hypotheses of a theorem. -/
structure RowAt (u : Nat) where
  /-- the row -/
  row : Delegation
  /-- the row contains `u` -/
  mem : InRange row.start row.count u

/-- A row lookup: the row a store answers for an owner name and a uid. -/
abbrev Lookup : Type := (owner : String) → (u : Nat) → Option (RowAt u)

/-- The `have_range` loop. `stop` is the request's fixed last uid, `start` the
current frontier: an answered row that reaches `stop` accepts, otherwise the
frontier moves to the row's exclusive end. `stop - start` is the measure; it
decreases at every step because the answered row contains the frontier. -/
def scan (L : Lookup) (owner : String) (start stop : Nat) : Bool :=
  if h : stop < start then false
  else
    match L owner start with
    | none => false
    | some r =>
        if stop ≤ r.row.start + r.row.count - 1 then true
        else scan L owner (r.row.start + r.row.count) stop
termination_by stop - start
decreasing_by
  obtain ⟨hle, hmem⟩ := r.mem
  omega

/-- `have_range`: the zero-count negative, else the loop over `start … start+count-1`. -/
def haveRange (L : Lookup) (owner : String) (start count : Nat) : Bool :=
  if count = 0 then false else scan L owner start (start + count - 1)

/-- A backend over an abstract lookup and the row store it answers from. -/
def FileBackend.ofLookup (L : Lookup) (rows : List Delegation) : FileBackend where
  hasRange := fun owner start count => haveRange L owner start count
  rows := rows

/-! ## Unfolding the loop -/

theorem scan_exhausted (L : Lookup) (owner : String) (start stop : Nat) (h : stop < start) : scan L owner start stop = false := by
  rw [scan.eq_def]
  simp only [dif_pos h]

theorem scan_none (L : Lookup) (owner : String) (start stop : Nat) (hr : ¬ stop < start) (hL : L owner start = none) : scan L owner start stop = false := by
  rw [scan.eq_def]
  simp only [dif_neg hr, hL]

theorem scan_final (L : Lookup) (owner : String) (start stop : Nat) (hr : ¬ stop < start) (r : RowAt start) (hL : L owner start = some r) (hfin : stop ≤ r.row.start + r.row.count - 1) : scan L owner start stop = true := by
  rw [scan.eq_def]
  simp only [dif_neg hr, hL, if_pos hfin]

theorem scan_advance (L : Lookup) (owner : String) (start stop : Nat) (hr : ¬ stop < start) (r : RowAt start) (hL : L owner start = some r) (hlt : ¬ stop ≤ r.row.start + r.row.count - 1) : scan L owner start stop = scan L owner (r.row.start + r.row.count) stop := by
  rw [scan.eq_def]
  simp only [dif_neg hr, hL, if_neg hlt]

theorem haveRange_pos (L : Lookup) (owner : String) (start count : Nat) (h : count ≠ 0) : haveRange L owner start count = scan L owner start (start + count - 1) := by
  unfold haveRange
  simp only [if_neg h]

theorem haveRange_zero (L : Lookup) (owner : String) (start : Nat) : haveRange L owner start 0 = false := by
  unfold haveRange
  simp

/-! ## The lookup interface -/

/-- Every row the lookup answers for an owner that resolves into the snapshot is
a stored, snapshot-owned row. The answered value carries its own containment, so
this proposition is about provenance only. -/
def LookupSound (L : Lookup) (rows : List Delegation) (snap : IdentitySnapshot) : Prop :=
  ∀ (owner : String) (u : Nat) {r : RowAt u}, owner ∈ snap.names →
    L owner u = some r → r.row ∈ rows ∧ OwnerResolves snap r.row

/-- The lookup answers whenever the store holds a snapshot-owned row containing
the queried uid and the queried name resolves into the snapshot. -/
def LookupCovers (L : Lookup) (rows : List Delegation) (snap : IdentitySnapshot) : Prop :=
  ∀ (owner : String) (u : Nat), owner ∈ snap.names →
    (∃ d ∈ rows, OwnerResolves snap d ∧ InRange d.start d.count u) →
      ∃ r : RowAt u, L owner u = some r

/-- The admitted snapshot is coherent with the store: a stored row's owner name
resolves into the snapshot exactly when it carries the snapshot's uid. -/
def SnapshotCoherent (rows : List Delegation) (snap : IdentitySnapshot) : Prop :=
  ∀ d ∈ rows, (d.owner.name ∈ snap.names ↔ d.owner.uid = snap.uid)

/-! ## The frontier and the measure -/

theorem scan_step {start stop : Nat} {r : RowAt start} (hr : ¬ stop < start) (hlt : ¬ stop ≤ r.row.start + r.row.count - 1) : start < r.row.start + r.row.count ∧ r.row.start + r.row.count ≤ stop := by
  obtain ⟨hle, hmem⟩ := r.mem
  omega

theorem scan_measure {start stop : Nat} {r : RowAt start} (hr : ¬ stop < start) (hlt : ¬ stop ≤ r.row.start + r.row.count - 1) : stop - (r.row.start + r.row.count) < stop - start := by
  obtain ⟨h1, h2⟩ := scan_step hr hlt
  omega

/-! ## Soundness -/

theorem scan_sound {L : Lookup} {rows : List Delegation} {snap : IdentitySnapshot} (hS : LookupSound L rows snap) {owner : String} (howner : owner ∈ snap.names) : ∀ start stop, scan L owner start stop = true → ∀ u, start ≤ u → u ≤ stop → ∃ d ∈ rows, OwnerResolves snap d ∧ InRange d.start d.count u := by
  intro start stop
  refine scan.induct L owner stop
    (motive := fun x => scan L owner x stop = true → ∀ u, x ≤ u → u ≤ stop →
      ∃ d ∈ rows, OwnerResolves snap d ∧ InRange d.start d.count u) ?_ ?_ ?_ ?_ start
  · intro x hx htrue
    rw [scan_exhausted L owner x stop hx] at htrue
    exact absurd htrue (by simp)
  · intro x hx hL htrue
    rw [scan_none L owner x stop hx hL] at htrue
    exact absurd htrue (by simp)
  · intro x hx r hL hfin htrue u h1 h2
    obtain ⟨hmem, hres⟩ := hS owner x howner hL
    obtain ⟨hle, hmemr⟩ := r.mem
    exact ⟨r.row, hmem, hres, by omega, by omega⟩
  · intro x hx r hL hlt ih htrue u h1 h2
    rw [scan_advance L owner x stop hx r hL hlt] at htrue
    by_cases hu : r.row.start + r.row.count ≤ u
    · exact ih htrue u hu h2
    · obtain ⟨hmem, hres⟩ := hS owner x howner hL
      obtain ⟨hle, hmemr⟩ := r.mem
      exact ⟨r.row, hmem, hres, by omega, by omega⟩

theorem haveRange_covers {L : Lookup} {rows : List Delegation} {snap : IdentitySnapshot} (hS : LookupSound L rows snap) {owner : String} (howner : owner ∈ snap.names) {start count : Nat} (hpos : haveRange L owner start count = true) : Covers rows snap ⟨0, start, count⟩ := by
  intro u hu
  have hcount : count ≠ 0 := by
    rintro rfl
    rw [haveRange_zero] at hpos
    exact absurd hpos (by simp)
  rw [haveRange_pos L owner start count hcount] at hpos
  have hu' : InRange start count u := hu
  exact scan_sound hS howner start (start + count - 1) hpos u hu'.1 (by omega)

/-! ## Completeness -/

theorem scan_complete {L : Lookup} {rows : List Delegation} {snap : IdentitySnapshot} (hC : LookupCovers L rows snap) {owner : String} (howner : owner ∈ snap.names) : ∀ start stop, start ≤ stop → (∀ u, start ≤ u → u ≤ stop → ∃ d ∈ rows, OwnerResolves snap d ∧ InRange d.start d.count u) → scan L owner start stop = true := by
  intro start stop
  refine scan.induct L owner stop
    (motive := fun x => x ≤ stop →
      (∀ u, x ≤ u → u ≤ stop → ∃ d ∈ rows, OwnerResolves snap d ∧ InRange d.start d.count u) →
      scan L owner x stop = true) ?_ ?_ ?_ ?_ start
  · intro x hx hle hcov
    exact absurd hle (by omega)
  · intro x hx hL hle hcov
    obtain ⟨r, hr⟩ := hC owner x howner (hcov x (Nat.le_refl x) hle)
    rw [hL] at hr
    exact absurd hr (by simp)
  · intro x hx r hL hfin hle hcov
    exact scan_final L owner x stop hx r hL hfin
  · intro x hx r hL hlt ih hle hcov
    rw [scan_advance L owner x stop hx r hL hlt]
    obtain ⟨hstep1, hstep2⟩ := scan_step hx hlt
    exact ih hstep2 (fun u hu1 hu2 => hcov u (by omega) hu2)

theorem haveRange_complete {L : Lookup} {rows : List Delegation} {snap : IdentitySnapshot} (hC : LookupCovers L rows snap) {owner : String} (howner : owner ∈ snap.names) {start count : Nat} (hpos : 0 < count) (hcov : Covers rows snap ⟨0, start, count⟩) : haveRange L owner start count = true := by
  have hne : count ≠ 0 := by omega
  rw [haveRange_pos L owner start count hne]
  refine scan_complete hC howner start (start + count - 1) ?_ ?_
  · omega
  · intro u h1 h2
    have hu : InRange start count u := ⟨h1, by omega⟩
    exact hcov u hu

/-! ## The backend over a lookup -/

theorem ofLookup_sound {L : Lookup} {rows : List Delegation} {snap : IdentitySnapshot} (hS : LookupSound L rows snap) : (FileBackend.ofLookup L rows).Sound snap := by
  intro owner start count howner hpos u hu
  exact haveRange_covers hS howner hpos u hu

theorem ofLookup_zero (L : Lookup) (rows : List Delegation) : (FileBackend.ofLookup L rows).Zero := by
  intro owner start
  exact haveRange_zero L owner start

/-! ## The stored-row lookup -/

/-- The first row of a store that satisfies a decidable test, carrying the
containment proof the test ensures. -/
def firstRow (u : Nat) (p : Delegation → Prop) [DecidablePred p]
    (hp : ∀ d, p d → InRange d.start d.count u) :
    List Delegation → Option (RowAt u)
  | [] => none
  | d :: ds => if h : p d then some ⟨d, hp d h⟩ else firstRow u p hp ds

theorem firstRow_mem {u : Nat} {p : Delegation → Prop} [DecidablePred p] {hp : ∀ d, p d → InRange d.start d.count u} {rows : List Delegation} {r : RowAt u} (h : firstRow u p hp rows = some r) : r.row ∈ rows := by
  revert h
  induction rows with
  | nil =>
      intro h
      simp [firstRow] at h
  | cons d ds ih =>
      intro h
      simp only [firstRow] at h
      split at h
      · rename_i hp'
        have hr : r = ⟨d, hp d hp'⟩ := by simpa using h.symm
        rw [hr]
        simp
      · exact List.mem_cons_of_mem d (ih h)

theorem firstRow_spec {u : Nat} {p : Delegation → Prop} [DecidablePred p] {hp : ∀ d, p d → InRange d.start d.count u} {rows : List Delegation} {r : RowAt u} (h : firstRow u p hp rows = some r) : p r.row := by
  revert h
  induction rows with
  | nil =>
      intro h
      simp [firstRow] at h
  | cons d ds ih =>
      intro h
      simp only [firstRow] at h
      split at h
      · rename_i hp'
        have hr : r = ⟨d, hp d hp'⟩ := by simpa using h.symm
        rw [hr]
        exact hp'
      · exact ih h

theorem firstRow_complete {u : Nat} {p : Delegation → Prop} [DecidablePred p] {hp : ∀ d, p d → InRange d.start d.count u} {rows : List Delegation} {d : Delegation} (hd : d ∈ rows) (hp' : p d) : ∃ r : RowAt u, firstRow u p hp rows = some r := by
  revert hd
  induction rows with
  | nil =>
      intro hd
      simp at hd
  | cons e es ih =>
      intro hd
      simp only [firstRow]
      by_cases hpe : p e
      · rw [dif_pos hpe]
        exact ⟨_, rfl⟩
      · rw [dif_neg hpe]
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact absurd hp' hpe
        · exact ih hd'

/-- The exact-name test of `find_range`'s first pass. -/
def NameHit (owner : String) (u : Nat) (d : Delegation) : Prop :=
  d.owner.name = owner ∧ InRange d.start d.count u
attribute [reducible] NameHit

/-- The same-identity test of `find_range`'s second pass. -/
def UidHit (snap : IdentitySnapshot) (u : Nat) (d : Delegation) : Prop :=
  d.owner.uid = snap.uid ∧ InRange d.start d.count u
attribute [reducible] UidHit

/-- The stored-row lookup of `find_range`: the exact-name pass first, then — only
for a name that resolves into the snapshot — the pass that matches a stored row
whose owner carries the snapshot's uid. -/
def findRange (snap : IdentitySnapshot) (rows : List Delegation) : Lookup :=
  fun owner u =>
    match firstRow u (NameHit owner u) (fun _ h => h.2) rows with
    | some r => some r
    | none =>
        if owner ∈ snap.names then
          firstRow u (UidHit snap u) (fun _ h => h.2) rows
        else none

/-- The concrete file backend: `have_range` over the stored-row lookup and the
store it answers from. -/
def FileBackend.scan (snap : IdentitySnapshot) (rows : List Delegation) : FileBackend :=
  FileBackend.ofLookup (findRange snap rows) rows

/-! ## The concrete lookup and backend -/

theorem findRange_lookupSound {rows : List Delegation} {snap : IdentitySnapshot} (hcoh : SnapshotCoherent rows snap) : LookupSound (findRange snap rows) rows snap := by
  intro owner u r howner hL
  cases hfr : firstRow u (NameHit owner u) (fun _ h => h.2) rows with
  | none =>
      have hL' : (if owner ∈ snap.names then
          firstRow u (UidHit snap u) (fun _ h => h.2) rows else none) = some r := by
        simpa only [findRange, hfr] using hL
      rw [if_pos howner] at hL'
      have hmem : r.row ∈ rows := firstRow_mem hL'
      have hspec : UidHit snap u r.row := firstRow_spec hL'
      have hname : r.row.owner.name ∈ snap.names := (hcoh r.row hmem).mpr hspec.1
      exact ⟨hmem, hspec.1, hname⟩
  | some r0 =>
      have hL' : some r0 = some r := by
        simpa only [findRange, hfr] using hL
      have hr : r = r0 := by simpa using hL'.symm
      have hmem : r0.row ∈ rows := firstRow_mem hfr
      have hspec : NameHit owner u r0.row := firstRow_spec hfr
      have hname : r0.row.owner.name ∈ snap.names := by rw [hspec.1]; exact howner
      have huid : r0.row.owner.uid = snap.uid := (hcoh r0.row hmem).mp hname
      rw [hr]
      exact ⟨hmem, huid, hname⟩

theorem findRange_lookupCovers (rows : List Delegation) (snap : IdentitySnapshot) : LookupCovers (findRange snap rows) rows snap := by
  intro owner u howner hcov
  simp only [findRange]
  split
  · exact ⟨_, rfl⟩
  · rw [if_pos howner]
    obtain ⟨d, hd, hres, hin⟩ := hcov
    exact firstRow_complete (p := UidHit snap u) (hp := fun _ h => h.2) (rows := rows) (d := d)
      hd ⟨hres.1, hin⟩

theorem findRange_realizes {rows : List Delegation} {snap : IdentitySnapshot} (hcoh : SnapshotCoherent rows snap) : ∃ L : Lookup, LookupSound L rows snap ∧ LookupCovers L rows snap := by
  exact ⟨findRange snap rows, findRange_lookupSound hcoh, findRange_lookupCovers rows snap⟩

theorem scanBackend_sound {rows : List Delegation} {snap : IdentitySnapshot} (hcoh : SnapshotCoherent rows snap) : (FileBackend.scan snap rows).Sound snap := by
  unfold FileBackend.scan
  exact ofLookup_sound (findRange_lookupSound hcoh)

theorem scanBackend_zero (snap : IdentitySnapshot) (rows : List Delegation) : (FileBackend.scan snap rows).Zero := by
  unfold FileBackend.scan
  exact ofLookup_zero (findRange snap rows) rows

theorem scanBackend_covers {rows : List Delegation} {snap : IdentitySnapshot} (hcoh : SnapshotCoherent rows snap) {owner : String} (howner : owner ∈ snap.names) {start count : Nat} (hpos : (FileBackend.scan snap rows).hasRange owner start count = true) : Covers rows snap ⟨0, start, count⟩ := by
  unfold FileBackend.scan at hpos
  exact haveRange_covers (findRange_lookupSound hcoh) howner hpos

theorem scanBackend_complete {rows : List Delegation} {snap : IdentitySnapshot} {owner : String} (howner : owner ∈ snap.names) {start count : Nat} (hpos : 0 < count) (hcov : Covers rows snap ⟨0, start, count⟩) : (FileBackend.scan snap rows).hasRange owner start count = true := by
  unfold FileBackend.scan
  exact haveRange_complete (findRange_lookupCovers rows snap) howner hpos hcov

end Sealean.Newuidmap
