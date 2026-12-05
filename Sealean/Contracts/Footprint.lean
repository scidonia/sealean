/-
Finite byte footprints over the logical address space: the set of `(block,
offset)` locations a contract talks about, independent of the heap. This is the
frame vocabulary a C contract uses to say which bytes it may read or write.
-/

import Sealean.Core.Basic

namespace Sealean.Contracts

open Sealean

/-- A logical byte location: an allocation identity and an offset within it. -/
structure Loc where
  block : Block
  off : Offset
deriving DecidableEq, Repr

/-- A finite footprint: its locations, enumerated by a list. -/
structure Footprint where
  locs : List Loc
deriving DecidableEq, Repr

namespace Footprint

/-- Membership of a logical byte location in a footprint. -/
def Mem (fp : Footprint) (l : Loc) : Prop := l ∈ fp.locs

instance : Membership Loc Footprint := ⟨Footprint.Mem⟩

/-- Two footprints denote the same set of locations. -/
def Same (fp fq : Footprint) : Prop := ∀ l, l ∈ fp ↔ l ∈ fq

/-- The enumeration is duplicate-free: the footprint denotes a finite set. -/
def Closed (fp : Footprint) : Prop := fp.locs.Nodup

/-- Separation: no location belongs to both footprints. -/
def Disjoint (fp fq : Footprint) : Prop := ∀ l, l ∈ fp → l ∉ fq

/-- The union of two footprints. -/
def union (fp fq : Footprint) : Footprint := ⟨fp.locs ++ fq.locs⟩

/-- The number of enumerated locations. -/
def extent (fp : Footprint) : Nat := fp.locs.length

/-- The empty footprint. -/
def empty : Footprint := ⟨[]⟩

/-- The contiguous range of `len` locations starting at offset `off` in block `b`. -/
def range (b : Block) (off len : Nat) : Footprint :=
  ⟨(List.range len).map (fun k => Loc.mk b (off + k))⟩

/-- Computable separation test. -/
def disjointB (fp fq : Footprint) : Bool :=
  fp.locs.all (fun l => decide (l ∉ fq.locs))

/-- A single location. -/
def singleton (l : Loc) : Footprint := ⟨[l]⟩

theorem mem_def (fp : Footprint) (l : Loc) : l ∈ fp ↔ l ∈ fp.locs := Iff.rfl

theorem mem_empty (l : Loc) : l ∉ Footprint.empty := by
  simp [Footprint.mem_def, Footprint.empty]

theorem same_refl (fp : Footprint) : Footprint.Same fp fp := fun _ => Iff.rfl

theorem mem_union (fp fq : Footprint) (l : Loc) :
    l ∈ fp.union fq ↔ l ∈ fp ∨ l ∈ fq := by
  simp [Footprint.mem_def, Footprint.union, List.mem_append]

theorem same_union_comm (fp fq : Footprint) :
    Footprint.Same (fp.union fq) (fq.union fp) := by
  intro l
  rw [Footprint.mem_union, Footprint.mem_union]
  exact or_comm

theorem disjoint_comm (fp fq : Footprint) :
    fp.Disjoint fq ↔ fq.Disjoint fp := by
  constructor
  · intro h l hl hfl
    exact h l hfl hl
  · intro h l hl hfl
    exact h l hfl hl

theorem disjointB_eq_true {fp fq : Footprint} :
    fp.disjointB fq = true ↔ fp.Disjoint fq := by
  simp only [Footprint.disjointB, Footprint.Disjoint, Footprint.mem_def,
    List.all_eq_true, decide_eq_true_eq]

instance instDecidableDisjoint (fp fq : Footprint) : Decidable (fp.Disjoint fq) :=
  decidable_of_iff (fp.disjointB fq = true) Footprint.disjointB_eq_true

theorem closed_empty : Footprint.empty.Closed := by
  simp [Footprint.Closed, Footprint.empty]

theorem Closed.union {fp fq : Footprint} (hp : fp.Closed) (hq : fq.Closed)
    (hd : fp.Disjoint fq) : (fp.union fq).Closed := by
  rw [Footprint.Closed, Footprint.union, List.nodup_append]
  refine ⟨hp, hq, ?_⟩
  intro a ha b hb hab
  subst hab
  exact hd a ((Footprint.mem_def fp a).mpr ha) ((Footprint.mem_def fq a).mpr hb)

theorem mem_range_iff {b : Block} {off len : Nat} {l : Loc} :
    l ∈ Footprint.range b off len ↔ l.block = b ∧ off ≤ l.off ∧ l.off < off + len := by
  rw [Footprint.mem_def, Footprint.range]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨rfl, Nat.le_add_right off k, Nat.add_lt_add_left hk off⟩
  · rintro ⟨hblock, hle, hlt⟩
    refine ⟨l.off - off, ?_, ?_⟩
    · exact Nat.sub_lt_right_of_lt_add hle
        (Nat.lt_of_lt_of_le hlt (Nat.le_of_eq (Nat.add_comm off len)))
    · cases l with
      | mk block off' =>
        simp only at hblock
        subst hblock
        simp [Nat.add_sub_of_le hle]

theorem range_closed (b : Block) (off len : Nat) :
    (Footprint.range b off len).Closed := by
  rw [Footprint.Closed, Footprint.range]
  refine List.Pairwise.map (f := fun k => Loc.mk b (off + k))
    (S := fun x1 x2 : Loc => x1 ≠ x2) ?_ List.nodup_range
  intro a b hab hfab
  have h : off + a = off + b := by simpa using congrArg Loc.off hfab
  exact hab (Nat.add_left_cancel h)

theorem extent_empty : Footprint.empty.extent = 0 := rfl

theorem range_extent (b : Block) (off len : Nat) :
    (Footprint.range b off len).extent = len := by
  simp [Footprint.extent, Footprint.range]

theorem extent_union (fp fq : Footprint) :
    (fp.union fq).extent = fp.extent + fq.extent := by
  simp [Footprint.extent, Footprint.union]

theorem mem_singleton {l l' : Loc} : l ∈ singleton l' ↔ l = l' := by
  simp [Footprint.mem_def, Footprint.singleton]

end Footprint

end Sealean.Contracts
