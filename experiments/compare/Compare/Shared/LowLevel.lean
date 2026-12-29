import Sealean.C.Source.Exec
import Sealean.Contracts.Footprint
import Sealean.Contracts.Assertion

namespace Compare

open Sealean Sealean.C.Source Sealean.Contracts

structure Region where
  block : Block
  off : Offset
  len : Nat
deriving Repr, DecidableEq

namespace Region
def footprint (r : Region) : Footprint := Footprint.range r.block r.off r.len
def Disjoint (r s : Region) : Prop :=
  ∀ l, l ∈ r.footprint → l ∉ s.footprint
def Contains (r : Region) (b : Block) (o : Offset) (n : Nat) : Prop :=
  r.block = b ∧ r.off ≤ o ∧ o + n ≤ r.off + r.len
def Aligned (r : Region) (w : Nat) : Prop := r.off % w = 0
end Region

def RegionsDisjoint : List Region → Prop
  | [] => True
  | r :: rs => (∀ s ∈ rs, r.Disjoint s) ∧ RegionsDisjoint rs

def regionsFootprint (rs : List Region) : Footprint :=
  ⟨rs.flatMap (fun r => r.footprint.locs)⟩

def FootprintSubset (fp fq : Footprint) : Prop := ∀ l, l ∈ fp → l ∈ fq

structure Placement where
  writable : List Region
  readable : List Region
  scratch : List Region
deriving Repr, DecidableEq

namespace Placement
def empty : Placement := { writable := [], readable := [], scratch := [] }
def allRegions (D : Placement) : List Region :=
  D.writable ++ D.readable ++ D.scratch
def writeFootprint (D : Placement) : Footprint :=
  regionsFootprint (D.writable ++ D.scratch)
def readFootprint (D : Placement) : Footprint :=
  regionsFootprint D.allRegions
def WellFormed (D : Placement) : Prop := RegionsDisjoint D.allRegions
def Valid (D : Placement) (m : Mem) : Prop :=
  D.WellFormed ∧
  (∀ r ∈ D.writable,
    m.inBounds r.block r.off r.len = true ∧ m.writable r.block r.off r.len = true) ∧
  (∀ r ∈ D.scratch,
    m.inBounds r.block r.off r.len = true ∧ m.writable r.block r.off r.len = true) ∧
  (∀ r ∈ D.readable, m.inBounds r.block r.off r.len = true)
end Placement

def HeapAgreesOutside (m m' : Mem) (fp : Footprint) : Prop :=
  Sealean.Contracts.agreesOutside m m' fp ∧
  m'.next = m.next ∧
  ∀ b, match m.block? b, m'.block? b with
    | none, none => True
    | some blk, some blk' =>
        blk.size = blk'.size ∧ ∀ o, blk.writable o = blk'.writable o
    | _, _ => False

def WithinFootprint (m m' : Mem) (fp : Footprint) : Prop :=
  HeapAgreesOutside m m' fp ∧
  ∀ b o, m.cell? b o ≠ m'.cell? b o → Loc.mk b o ∈ fp

def word32 (x : Int) : Nat := (Val.normalize 32 x).toNat
def word32Val (x : Int) : Val := .int (Val.normalize 32 x)
def wordAt (m : Mem) (r : Region) : Option Nat :=
  match m.load .u32 r.block r.off with
  | .ok (.int x) => some x.toNat
  | _ => none

def OutcomeWithin (fp : Footprint) (s : SState) : SOutcome → Prop
  | .step s' => WithinFootprint s.mem s'.mem fp
  | .ret _ m' => WithinFootprint s.mem m' fp
  | .fault _ => True

theorem mem_regionsFootprint {rs : List Region} {l : Loc} :
    l ∈ regionsFootprint rs ↔ ∃ r ∈ rs, l ∈ r.footprint := by
  simp only [regionsFootprint, Footprint.mem_def, List.mem_flatMap]

theorem FootprintSubset.refl (fp : Footprint) : FootprintSubset fp fp :=
  fun _ h => h

theorem FootprintSubset.trans {fp fq fr : Footprint}
    (h₁ : FootprintSubset fp fq) (h₂ : FootprintSubset fq fr) : FootprintSubset fp fr :=
  fun l hl => h₂ l (h₁ l hl)

theorem FootprintSubset.empty (fp : Footprint) : FootprintSubset Footprint.empty fp :=
  fun l hl => absurd hl (Footprint.mem_empty l)

theorem FootprintSubset.union_left (fp fq : Footprint) : FootprintSubset fp (fp.union fq) :=
  fun l hl => (Footprint.mem_union fp fq l).mpr (Or.inl hl)

theorem FootprintSubset.union_right (fp fq : Footprint) : FootprintSubset fq (fp.union fq) :=
  fun l hl => (Footprint.mem_union fp fq l).mpr (Or.inr hl)

private def BlocksAgree (a b : Option Alloc) : Prop :=
  match a, b with
  | none, none => True
  | some blk, some blk' =>
      blk.size = blk'.size ∧ ∀ o, blk.writable o = blk'.writable o
  | _, _ => False

private theorem block_agree_trans {o₁ o₂ o₃ : Option Alloc}
    (h : BlocksAgree o₁ o₂) (h' : BlocksAgree o₂ o₃) : BlocksAgree o₁ o₃ := by
  unfold BlocksAgree at h h' ⊢
  cases o₁ with
  | none =>
      cases o₂ with
      | none =>
          cases o₃ with
          | none => trivial
          | some _ => exact False.elim h'
      | some _ => exact False.elim h
  | some a =>
      cases o₂ with
      | none => exact False.elim h
      | some b =>
          obtain ⟨hs₁, hw₁⟩ := h
          cases o₃ with
          | none => exact False.elim h'
          | some c =>
              obtain ⟨hs₂, hw₂⟩ := h'
              exact ⟨hs₁.trans hs₂, fun o => (hw₁ o).trans (hw₂ o)⟩

theorem HeapAgreesOutside.refl (m : Mem) (fp : Footprint) : HeapAgreesOutside m m fp := by
  refine ⟨fun _ _ _ => rfl, rfl, ?_⟩
  intro b
  cases m.block? b with
  | none => trivial
  | some blk => exact ⟨rfl, fun _ => rfl⟩

theorem HeapAgreesOutside.trans {m₁ m₂ m₃ : Mem} {fp : Footprint}
    (h₁ : HeapAgreesOutside m₁ m₂ fp) (h₂ : HeapAgreesOutside m₂ m₃ fp) :
    HeapAgreesOutside m₁ m₃ fp := by
  obtain ⟨ha₁, hn₁, hb₁⟩ := h₁
  obtain ⟨ha₂, hn₂, hb₂⟩ := h₂
  refine ⟨fun b o hnot => (ha₁ b o hnot).trans (ha₂ b o hnot),
    hn₂.trans hn₁, ?_⟩
  intro b
  exact block_agree_trans (hb₁ b) (hb₂ b)

theorem HeapAgreesOutside.mono {m m' : Mem} {fp fq : Footprint}
    (h : HeapAgreesOutside m m' fp) (hsub : FootprintSubset fp fq) :
    HeapAgreesOutside m m' fq := by
  obtain ⟨ha, hn, hb⟩ := h
  exact ⟨fun b o hnot => ha b o (fun hmem => hnot (hsub _ hmem)), hn, hb⟩

theorem WithinFootprint.refl (m : Mem) (fp : Footprint) : WithinFootprint m m fp :=
  ⟨HeapAgreesOutside.refl m fp, fun _ _ hne => absurd rfl hne⟩

theorem WithinFootprint.trans {m₁ m₂ m₃ : Mem} {fp : Footprint}
    (h₁ : WithinFootprint m₁ m₂ fp) (h₂ : WithinFootprint m₂ m₃ fp) :
    WithinFootprint m₁ m₃ fp := by
  refine ⟨HeapAgreesOutside.trans h₁.1 h₂.1, ?_⟩
  intro b o hne
  by_cases h : m₁.cell? b o = m₂.cell? b o
  · apply h₂.2 b o
    intro h23
    exact hne (h.trans h23)
  · exact h₁.2 b o h

theorem WithinFootprint.mono {m m' : Mem} {fp fq : Footprint}
    (h : WithinFootprint m m' fp) (hsub : FootprintSubset fp fq) :
    WithinFootprint m m' fq :=
  ⟨HeapAgreesOutside.mono h.1 hsub, fun b o hne => hsub _ (h.2 b o hne)⟩

private def storeHeap (m : Mem) (c : Chunk) (blk : Alloc) (b : Block)
    (o : Offset) (v : Val) : Mem :=
  { m with
    blocks := fun x =>
      if x = b then some (blk.writeRange o (Chunk.encode c v)) else m.blocks x }

private theorem encode_length (c : Chunk) (v : Val) :
    (Chunk.encode c v).length = c.size := by
  cases c <;> cases v <;> simp [Chunk.encode, Chunk.encodeInt, Chunk.size]

private theorem store_exists {m m' : Mem} {c : Chunk} {b : Block} {o : Offset}
    {v : Val} (h : m.store c b o v = .ok m') :
    ∃ blk, m.blocks b = some blk ∧ m' = storeHeap m c blk b o v := by
  unfold Mem.store at h
  cases hm : m.blocks b with
  | none =>
      simp only [hm] at h
      cases h
  | some blk =>
      simp only [hm] at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h
            exact ⟨blk, rfl, rfl⟩

theorem mem_store_next {m m' : Mem} {c : Chunk} {b : Block} {o : Offset} {v : Val}
    (h : m.store c b o v = .ok m') : m'.next = m.next := by
  obtain ⟨blk, _, hm'⟩ := store_exists h
  subst m'
  rfl

private theorem storeHeap_cell_other {m : Mem} {c : Chunk} {blk : Alloc}
    {b b' : Block} {o o' : Offset} {v : Val} (hne : b' ≠ b) :
    (storeHeap m c blk b o v).cell? b' o' = m.cell? b' o' := by
  simp [Mem.cell?, storeHeap, hne]

private theorem storeHeap_cell_same_out {m : Mem} {c : Chunk} {blk : Alloc}
    {b : Block} {o o' : Offset} {v : Val}
    (hblk : m.blocks b = some blk) (hout : ¬ (o ≤ o' ∧ o' < o + c.size)) :
    (storeHeap m c blk b o v).cell? b o' = m.cell? b o' := by
  have hlen : (Chunk.encode c v).length = c.size := encode_length c v
  have hsb : (storeHeap m c blk b o v).blocks b =
      some (blk.writeRange o (Chunk.encode c v)) := by
    simp [storeHeap]
  have hL : (storeHeap m c blk b o v).cell? b o' =
      if o' < (blk.writeRange o (Chunk.encode c v)).size then
        some ((blk.writeRange o (Chunk.encode c v)).data o')
      else none := by
    simp only [Mem.cell?, hsb]
  have hR : m.cell? b o' =
      if o' < blk.size then some (blk.data o') else none := by
    simp only [Mem.cell?, hblk]
  rw [hL, hR]
  by_cases hlt : o' < blk.size
  · have hlt' : o' < (blk.writeRange o (Chunk.encode c v)).size := by
      rw [Alloc.writeRange_size]
      exact hlt
    rw [if_pos hlt', if_pos hlt]
    congr 1
    exact Alloc.writeRange_out blk o (Chunk.encode c v)
      (by
        rintro ⟨hle, hlt''⟩
        exact hout ⟨hle, by simpa [hlen] using hlt''⟩)
  · have hlt' : ¬ o' < (blk.writeRange o (Chunk.encode c v)).size := by
      rw [Alloc.writeRange_size]
      exact hlt
    rw [if_neg hlt', if_neg hlt]

private theorem storeHeap_blocks_agree {m : Mem} {c : Chunk} {blk : Alloc}
    {b : Block} {o : Offset} {v : Val} (hblk : m.blocks b = some blk) :
    ∀ x, match m.block? x, (storeHeap m c blk b o v).block? x with
      | none, none => True
      | some blk, some blk' =>
          blk.size = blk'.size ∧ ∀ o, blk.writable o = blk'.writable o
      | _, _ => False := by
  intro x
  by_cases hx : x = b
  · subst x
    have h₁ : m.block? b = some blk := hblk
    have h₂ : (storeHeap m c blk b o v).block? b =
        some (blk.writeRange o (Chunk.encode c v)) := by
      simp [Mem.block?, storeHeap]
    rw [h₁, h₂]
    exact ⟨rfl, fun _ => rfl⟩
  · have h₂ : (storeHeap m c blk b o v).block? x = m.block? x := by
      simp only [Mem.block?, storeHeap]
      rw [if_neg hx]
    rw [h₂]
    cases m.block? x with
    | none => trivial
    | some blk' => exact ⟨rfl, fun _ => rfl⟩

private theorem storeHeap_agreesOutside {m : Mem} {c : Chunk} {blk : Alloc}
    {b : Block} {o : Offset} {v : Val} (hblk : m.blocks b = some blk) :
    Sealean.Contracts.agreesOutside m (storeHeap m c blk b o v)
      (Footprint.range b o c.size) := by
  intro b' o' hnot
  by_cases hb : b' = b
  · subst b'
    exact (storeHeap_cell_same_out hblk
      (by
        intro ⟨hle, hlt⟩
        exact hnot (Footprint.mem_range_iff.mpr ⟨rfl, hle, hlt⟩))).symm
  · exact (storeHeap_cell_other (m := m) (c := c) (blk := blk) (b := b)
      (o := o) (v := v) (b' := b') (o' := o') hb).symm

theorem mem_store_withinFootprint {m m' : Mem} {c : Chunk} {b : Block}
    {o : Offset} {v : Val} (h : m.store c b o v = .ok m') :
    WithinFootprint m m' (Footprint.range b o c.size) := by
  obtain ⟨blk, hblk, hm'⟩ := store_exists h
  subst m'
  have hagree : Sealean.Contracts.agreesOutside m (storeHeap m c blk b o v)
      (Footprint.range b o c.size) :=
    storeHeap_agreesOutside (c := c) (v := v) hblk
  refine ⟨⟨hagree, rfl, storeHeap_blocks_agree hblk⟩, ?_⟩
  intro b' o' hne
  by_cases hmem : Loc.mk b' o' ∈ Footprint.range b o c.size
  · exact hmem
  · exact absurd (hagree b' o' hmem) hne

theorem mem_alloc_next (m : Mem) (n : Nat) : (m.alloc n).1.next = m.next + 1 :=
  rfl

theorem mem_alloc_block (m : Mem) (n : Nat) : (m.alloc n).2 = m.next :=
  rfl

theorem word32_lt (x : Int) : word32 x < 2 ^ 32 := by
  unfold word32 Val.normalize
  have hpow : ((2 : Int) ^ 32) = ((2 ^ 32 : Nat) : Int) := by decide
  have hnonneg : 0 ≤ x % ((2 : Int) ^ 32) :=
    Int.emod_nonneg x (by decide)
  rw [Int.toNat_lt hnonneg]
  have hlt := Int.emod_lt_of_pos x (show (0 : Int) < (2 : Int) ^ 32 by decide)
  simpa [hpow] using hlt

theorem word32_ofNat (n : Nat) (hn : n < 2 ^ 32) : word32 (Int.ofNat n) = n := by
  unfold word32 Val.normalize
  have hpow : ((2 : Int) ^ 32) = ((2 ^ 32 : Nat) : Int) := by decide
  have hlt : Int.ofNat n < ((2 : Int) ^ 32) := by
    rw [hpow]
    exact Int.ofNat_lt.mpr hn
  have hnonneg : (0 : Int) ≤ Int.ofNat n :=
    Int.ofNat_le.mpr (Nat.zero_le n)
  have hmod : Int.ofNat n % ((2 : Int) ^ 32) = Int.ofNat n :=
    Int.emod_eq_of_lt hnonneg hlt
  rw [hmod]
  rfl

theorem nat_mod_add (a b n : Nat) : (a + b) % n = ((a % n) + (b % n)) % n :=
  Nat.add_mod a b n

theorem nat_mod_lt (a n : Nat) (hn : 0 < n) : a % n < n :=
  Nat.mod_lt a hn

theorem ring_index_lt (head count cap : Nat) (hcap : 0 < cap) :
    (head + count) % cap < cap :=
  Nat.mod_lt (head + count) hcap

theorem ring_next_lt (head cap : Nat) (hcap : 0 < cap) : (head + 1) % cap < cap :=
  Nat.mod_lt (head + 1) hcap

end Compare
