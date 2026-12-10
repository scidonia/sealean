/-
Generic safety laws over the C contract layer: a guarded write-extent law, the
loop/prefix induction over a sequence of byte writes, disjoint-frame
composition, overflow-checked length arithmetic, the `Verified` no-fault link,
and the `memcpy` and Pillow `ScanlineRead` instances.

These are model-level statements under the admissions and trust boundaries of
`docs/c-semantics.md` section 9: the heap is the abstract block/byte model, and
nothing here claims compilation, a binary ABI, or attacker reachability.
-/

import Init.Data.Nat.Lemmas
import Init.Data.UInt.Lemmas
import Sealean.Contracts.Assertion
import Sealean.Contracts.Contract
import Sealean.Contracts.Extern
import Sealean.Contracts.Frame
import Sealean.C.Source.Exec
import Sealean.Proofs.Hoare
import Sealean.Semantics.Alloc
import Sealean.Pillow.Jpeg.Contract

namespace Sealean.Contracts

open Sealean

/-! ## The write-extent record and the guard -/

/-- A byte write at `off` in `block`, of `written` bytes, into a buffer of
`capacity` bytes. -/
structure WriteExtent where
  block : Block
  off : Offset
  written : Nat
  capacity : Nat

namespace WriteExtent

/-- The written extent fits the buffer capacity. -/
def Within (w : WriteExtent) : Prop := w.written ≤ w.capacity

/-- The footprint of the bytes the write actually touches. -/
def footprint (w : WriteExtent) : Footprint := Footprint.range w.block w.off w.written

/-- The footprint of the whole buffer capacity. -/
def capacityFootprint (w : WriteExtent) : Footprint :=
  Footprint.range w.block w.off w.capacity

end WriteExtent

/-- The extern wrote exactly the range `[o, o + written)` and left every other
byte unchanged. -/
def ExactExtent (b : Block) (o written : Nat) (m m' : Mem) : Prop :=
  agreesOutside m m' (Footprint.range b o written)

/-- The computable capacity guard. -/
def writeAdmitted (written capacity : Nat) : Bool := decide (written ≤ capacity)

/-- Run the extern only when the capacity guard admits the write; a failing
guard returns `outOfBounds` before the extern is invoked. -/
def guardedWrite (w : WriteExtent) (exec : Mem → Except Fault (Mem × Val)) (m : Mem) :
    Except Fault (Mem × Val) :=
  if writeAdmitted w.written w.capacity then exec m else .error .outOfBounds

/-- Every write of the sequence lies in block `b`, starts at or after `base`,
and ends by `base + capacity`. -/
def WritesWithin (b : Block) (base capacity : Nat) (ws : List WriteExtent) : Prop :=
  ∀ w ∈ ws, w.block = b ∧ base ≤ w.off ∧ w.off + w.written ≤ base + capacity

/-- A heap predicate is framed by a footprint when two heaps that agree outside
it cannot disagree on it. -/
def Framed (P : Mem → Prop) (fp : Footprint) : Prop :=
  ∀ m m', agreesOutside m m' fp → (P m ↔ P m')

/-- The row-buffer shape `ceil(bits * width / 8)`. -/
def byteLength (bits width : Nat) : Nat := (bits * width + 7) / 8

/-- The checked 64-bit product: `none` when the mathematical product does not
fit. -/
def sizeTMulChecked (a b : Nat) : Option Nat :=
  if a * b < 2 ^ 64 then some (a * b) else none

/-- A one-byte store of `42` in the `Except` form of the guard: a store fault is
returned as the fault, a success as the new heap and `undef`. -/
def safetyStoreExec (m : Mem) : Except Fault (Mem × Val) :=
  match m.store (Chunk.u8) 1 4 (.int 42) with
  | .ok m' => .ok (m', .undef)
  | .error f => .error f

/-- The small concrete heap of the safety examples: block `1` is eight fresh
writable bytes, block `2` holds one initialized byte `42` at offset `0`, and
block `0` is empty. -/
def safetyMem : Mem :=
  { blocks := fun b =>
      if b = 1 then some (Alloc.fresh 8)
      else if b = 2 then some ((Alloc.fresh 8).writeRange 0 (Chunk.encode .u8 (.int 42)))
      else none
    next := 3 }

/-! ## No byte outside the capacity -/

theorem exactExtent_capacity {b : Block} {o written capacity : Nat} {m m' : Mem}
    (h : ExactExtent b o written m m') (hcap : written ≤ capacity) :
    agreesOutside m m' (Footprint.range b o capacity) := by
  intro blk j hj
  refine h blk j ?_
  intro hmem
  obtain ⟨hb, hle, hlt⟩ := (Footprint.mem_range_iff).mp hmem
  exact hj ((Footprint.mem_range_iff).mpr
    ⟨hb, hle, Nat.lt_of_lt_of_le hlt (Nat.add_le_add_left hcap o)⟩)

theorem WriteExtent.frame {w : WriteExtent} {m m' : Mem}
    (h : ExactExtent w.block w.off w.written m m') (hcap : w.Within) :
    agreesOutside m m' w.capacityFootprint := by
  have hcap' : w.written ≤ w.capacity := hcap
  unfold WriteExtent.capacityFootprint
  exact exactExtent_capacity h hcap'

/-! ## The guard's two outcomes -/

theorem writeAdmitted_iff {written capacity : Nat} :
    writeAdmitted written capacity = true ↔ written ≤ capacity := by
  unfold writeAdmitted
  exact decide_eq_true_iff

theorem guardedWrite_admits {w : WriteExtent}
    {exec : Mem → Except Fault (Mem × Val)} {m : Mem}
    (h : w.written ≤ w.capacity) :
    guardedWrite w exec m = exec m := by
  unfold guardedWrite
  rw [if_pos ((writeAdmitted_iff).mpr h)]

theorem guardedWrite_refuses {w : WriteExtent}
    {exec : Mem → Except Fault (Mem × Val)} {m : Mem}
    (h : ¬ w.written ≤ w.capacity) :
    guardedWrite w exec m = .error .outOfBounds := by
  unfold guardedWrite
  rw [if_neg (fun hadm => h ((writeAdmitted_iff).mp hadm))]

theorem guardedWrite_refuses_not_ok {w : WriteExtent}
    {exec : Mem → Except Fault (Mem × Val)} {m m' : Mem} {v : Val}
    (h : ¬ w.written ≤ w.capacity) :
    guardedWrite w exec m ≠ .ok (m', v) := by
  rw [guardedWrite_refuses h]
  intro he
  cases he

theorem guardedWrite_within {w : WriteExtent}
    {exec : Mem → Except Fault (Mem × Val)} {m m' : Mem} {v : Val}
    (hframe : ExactExtent w.block w.off w.written m m')
    (h : guardedWrite w exec m = .ok (m', v)) :
    agreesOutside m m' w.capacityFootprint := by
  have hw : w.written ≤ w.capacity := by
    by_cases hle : w.written ≤ w.capacity
    · exact hle
    · exact absurd h (guardedWrite_refuses_not_ok hle)
  exact WriteExtent.frame hframe hw

/-! ## Loop and prefix induction -/

theorem range_succ_same (b : Block) (o n : Nat) :
    Footprint.Same (Footprint.range b o (n + 1))
      (Footprint.union (Footprint.range b o 1) (Footprint.range b (o + 1) n)) := by
  intro l
  simp only [Footprint.mem_range_iff, Footprint.mem_union]
  constructor
  · rintro ⟨hb, hle, hlt⟩
    by_cases h1 : l.off < o + 1
    · exact Or.inl ⟨hb, hle, h1⟩
    · refine Or.inr ⟨hb, Nat.le_of_not_lt h1, ?_⟩
      exact Nat.lt_of_lt_of_eq hlt (by omega)
  · rintro (⟨hb, hle, hlt⟩ | ⟨hb, hle, hlt⟩)
    · exact ⟨hb, hle, Nat.lt_of_lt_of_le hlt (by omega)⟩
    · exact ⟨hb, Nat.le_trans (Nat.le_succ o) hle,
        Nat.lt_of_lt_of_eq hlt (by omega)⟩

theorem writes_within_capacity {b : Block} {base capacity : Nat}
    {ws : List WriteExtent} (h : WritesWithin b base capacity ws) :
    ∀ w ∈ ws, ∀ l : Loc, l ∈ w.footprint → l ∈ Footprint.range b base capacity := by
  intro w hw l hl
  obtain ⟨hb, hbase, hend⟩ := h w hw
  simp only [WriteExtent.footprint, Footprint.mem_range_iff] at hl
  rw [Footprint.mem_range_iff]
  exact ⟨hl.1.trans hb, Nat.le_trans hbase hl.2.1,
    Nat.lt_of_lt_of_le hl.2.2 hend⟩

theorem writes_within_capacity_witness :
    WritesWithin 1 4 4 [⟨1, 4, 1, 4⟩, ⟨1, 5, 3, 4⟩] ∧
      (∀ l : Loc, l ∈ (⟨1, 4, 1, 4⟩ : WriteExtent).footprint →
        l ∈ Footprint.range 1 4 4) ∧
      (∀ l : Loc, l ∈ (⟨1, 5, 3, 4⟩ : WriteExtent).footprint →
        l ∈ Footprint.range 1 4 4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl <;> decide
  · intro l hl
    simp only [WriteExtent.footprint, Footprint.mem_range_iff] at hl ⊢
    exact ⟨hl.1, hl.2.1, Nat.lt_of_lt_of_le hl.2.2 (by decide)⟩
  · intro l hl
    simp only [WriteExtent.footprint, Footprint.mem_range_iff] at hl ⊢
    exact ⟨hl.1, Nat.le_trans (by decide : (4 : Nat) ≤ 5) hl.2.1,
      Nat.lt_of_lt_of_le hl.2.2 (by decide)⟩

theorem agreesOutside_same {m m' : Mem} {fp fq : Footprint}
    (h : Footprint.Same fp fq) :
    agreesOutside m m' fp ↔ agreesOutside m m' fq := by
  constructor
  · intro ha b o ho
    exact ha b o (fun hm => ho ((h ⟨b, o⟩).mp hm))
  · intro ha b o ho
    exact ha b o (fun hm => ho ((h ⟨b, o⟩).mpr hm))

theorem agreesOutside_trans {m₀ m₁ m₂ : Mem} {fp : Footprint}
    (h₁ : agreesOutside m₀ m₁ fp) (h₂ : agreesOutside m₁ m₂ fp) :
    agreesOutside m₀ m₂ fp := by
  intro b o ho
  rw [h₁ b o ho, h₂ b o ho]

theorem agreesOutside_union {m₀ m₁ m₂ : Mem} {fp fq : Footprint}
    (h₁ : agreesOutside m₀ m₁ fp) (h₂ : agreesOutside m₁ m₂ fq) :
    agreesOutside m₀ m₂ (Footprint.union fp fq) := by
  intro b o ho
  have hofp : (⟨b, o⟩ : Loc) ∉ fp := by
    intro hm
    exact ho ((Footprint.mem_union fp fq ⟨b, o⟩).mpr (Or.inl hm))
  have hofq : (⟨b, o⟩ : Loc) ∉ fq := by
    intro hm
    exact ho ((Footprint.mem_union fp fq ⟨b, o⟩).mpr (Or.inr hm))
  rw [h₁ b o hofp, h₂ b o hofq]

theorem agreesOutside_mono {m m' : Mem} {fp fq : Footprint}
    (hsub : ∀ l : Loc, l ∈ fp → l ∈ fq) (h : agreesOutside m m' fp) :
    agreesOutside m m' fq := by
  intro b o ho
  exact h b o (fun hm => ho (hsub ⟨b, o⟩ hm))

theorem copyBytes_frame {m m' : Mem} {src dst : Block × Offset} {n : Nat}
    (h : Sealean.C.Source.copyBytes m src dst n = .ok m') :
    agreesOutside m m' (Footprint.range dst.1 dst.2 n) := by
  induction n generalizing m src dst with
  | zero =>
      simp only [Sealean.C.Source.copyBytes] at h
      cases h
      intro b o _
      rfl
  | succ k ih =>
      simp only [Sealean.C.Source.copyBytes] at h
      split at h
      · cases h
      · rename_i v hv
        split at h
        · cases h
        · rename_i m'' hs
          have hstore : agreesOutside m m'' (Footprint.range dst.1 dst.2 1) := by
            simpa using Sealean.Proofs.mem_store_cells_outside hs
          have hunion : agreesOutside m m'
              (Footprint.union (Footprint.range dst.1 dst.2 1)
                (Footprint.range dst.1 (dst.2 + 1) k)) :=
            agreesOutside_union hstore (ih h)
          exact (agreesOutside_same (range_succ_same dst.1 dst.2 k)).mpr hunion

theorem copyBytes_within_capacity {m m' : Mem} {src dst : Block × Offset}
    {n capacity : Nat}
    (h : Sealean.C.Source.copyBytes m src dst n = .ok m') (hcap : n ≤ capacity) :
    agreesOutside m m' (Footprint.range dst.1 dst.2 capacity) :=
  exactExtent_capacity (copyBytes_frame h) hcap

/-! ## Disjoint-frame composition -/

theorem Framed.preserved {P : Mem → Prop} {fp : Footprint} {m m' : Mem}
    (hP : Framed P fp) (h : agreesOutside m m' fp) (hm : P m) : P m' :=
  (hP m m' h).mp hm

theorem Framed.mono {P : Mem → Prop} {fp r : Footprint}
    (hP : Framed P fp) (hsub : ∀ l : Loc, l ∈ r → l ∈ fp) :
    Framed P r := by
  intro m m' h
  apply hP m m'
  intro b o ho
  apply h b o
  intro hm
  exact ho (hsub ⟨b, o⟩ hm)

theorem framed_and {P Q : Mem → Prop} {fp fq r : Footprint}
    (hsubp : ∀ l : Loc, l ∈ r → l ∈ fp)
    (hsubq : ∀ l : Loc, l ∈ r → l ∈ fq)
    (hP : Framed P fp) (hQ : Framed Q fq) :
    Framed (fun m => P m ∧ Q m) r := by
  intro m m' h
  have hp := Framed.mono hP hsubp m m' h
  have hq := Framed.mono hQ hsubq m m' h
  constructor
  · rintro ⟨hpm, hqm⟩
    exact ⟨hp.mp hpm, hq.mp hqm⟩
  · rintro ⟨hpm, hqm⟩
    exact ⟨hp.mpr hpm, hq.mpr hqm⟩

theorem frame_cells_preserved {m m' : Mem} {fp fq : Footprint}
    (hd : fp.Disjoint fq) (h : agreesOutside m m' fq)
    (b : Block) (o : Offset) (hmem : (⟨b, o⟩ : Loc) ∈ fp) :
    m'.cell? b o = m.cell? b o :=
  (h b o (hd ⟨b, o⟩ hmem)).symm

theorem framed_and_witness :
    Framed (fun m => m.cell? 2 0 = some (MemVal.byte 42)) (Footprint.range 1 0 2) ∧
      Framed (fun m => m.cell? 3 0 = some (MemVal.byte 42)) (Footprint.range 1 1 1) ∧
      Framed (fun m => m.cell? 2 0 = some (MemVal.byte 42) ∧
          m.cell? 3 0 = some (MemVal.byte 42)) (Footprint.range 1 1 1) := by
  have hcell : ∀ (b : Block) (fp : Footprint), (⟨b, 0⟩ : Loc) ∉ fp →
      Framed (fun m => m.cell? b 0 = some (MemVal.byte 42)) fp := by
    intro b fp hmem m m' h
    constructor
    · intro hm
      exact ((h b 0 hmem).symm).trans hm
    · intro hm
      exact (h b 0 hmem).trans hm
  have h20 : (⟨2, 0⟩ : Loc) ∉ Footprint.range 1 0 2 := by
    simp [Footprint.mem_range_iff]
  have h30 : (⟨3, 0⟩ : Loc) ∉ Footprint.range 1 1 1 := by
    simp [Footprint.mem_range_iff]
  have hsubp : ∀ l : Loc, l ∈ Footprint.range 1 1 1 → l ∈ Footprint.range 1 0 2 := by
    intro l hl
    simp only [Footprint.mem_range_iff] at hl ⊢
    exact ⟨hl.1, Nat.zero_le _, hl.2.2⟩
  have hsubq : ∀ l : Loc, l ∈ Footprint.range 1 1 1 → l ∈ Footprint.range 1 1 1 :=
    fun _ hl => hl
  exact ⟨hcell 2 (Footprint.range 1 0 2) h20,
    hcell 3 (Footprint.range 1 1 1) h30,
    framed_and hsubp hsubq (hcell 2 (Footprint.range 1 0 2) h20)
      (hcell 3 (Footprint.range 1 1 1) h30)⟩

/-! ## Overflow-checked length arithmetic -/

theorem byteLength_le_iff (bits width capacity : Nat) :
    byteLength bits width ≤ capacity ↔ bits * width ≤ 8 * capacity := by
  have hsub : capacity * 8 + 8 - 1 = capacity * 8 + 7 := by omega
  unfold byteLength
  rw [Nat.div_le_iff_le_mul (by decide : 0 < 8), hsub]
  omega

theorem mul_le_of_le_div {a b max : Nat} (hb : 0 < b) (h : a ≤ max / b) :
    a * b ≤ max :=
  (Nat.le_div_iff_mul_le hb).mp h

theorem u64_mul_le_of_le_div {a b max : Nat} (hb : 0 < b) (h : a ≤ max / b)
    (hmax : max < 2 ^ 64) :
    (UInt64.ofNat a * UInt64.ofNat b).toNat ≤ max := by
  have hab : a * b ≤ max := mul_le_of_le_div hb h
  by_cases ha0 : a = 0
  · subst ha0
    simp
  · have hapos : 0 < a := Nat.pos_of_ne_zero ha0
    have ha_lt : a < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans h (Nat.div_le_self max b)) hmax
    have hb_le : b ≤ a * b := by
      have h1 : 1 * b ≤ a * b :=
        Nat.mul_le_mul (Nat.succ_le_of_lt hapos) (Nat.le_refl b)
      simpa using h1
    have hb_lt : b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans hb_le hab) hmax
    rw [UInt64.toNat_mul, UInt64.toNat_ofNat_of_lt' ha_lt,
      UInt64.toNat_ofNat_of_lt' hb_lt,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hab hmax)]
    exact hab

theorem sizeTMulChecked_some {a b : Nat} (h : a * b < 2 ^ 64) :
    sizeTMulChecked a b = some (a * b) := by
  unfold sizeTMulChecked
  rw [if_pos h]

theorem sizeTMulChecked_none {a b : Nat} (h : 2 ^ 64 ≤ a * b) :
    sizeTMulChecked a b = none := by
  unfold sizeTMulChecked
  rw [if_neg (Nat.not_lt.mpr h)]

theorem sizeTMulChecked_sound {a b c : Nat} (h : sizeTMulChecked a b = some c) :
    c = a * b ∧ a * b < 2 ^ 64 := by
  unfold sizeTMulChecked at h
  split at h
  · rename_i hlt
    injection h with hc
    exact ⟨hc.symm, hlt⟩
  · cases h

theorem sizeT_mul_toNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hp : a * b < 2 ^ 64) :
    (UInt64.ofNat a * UInt64.ofNat b).toNat = a * b := by
  rw [UInt64.toNat_mul, UInt64.toNat_ofNat_of_lt' ha,
    UInt64.toNat_ofNat_of_lt' hb, Nat.mod_eq_of_lt hp]

theorem alloc_extent_le {args : List Val} {m : Mem} {v : Val} {m' : Mem}
    {n capacity : Nat} (h : allocPost args m v m')
    (hn : allocSizeOf args = some n) (hcap : n ≤ capacity) :
    ∃ blk : Alloc, m'.blocks m.next = some blk ∧ blk.size ≤ capacity := by
  obtain ⟨n', blk, hn', hblk, hsize, -⟩ := allocPost_extent h
  have hn_eq : n' = n := by
    rw [hn'] at hn
    exact Option.some.inj hn
  exact ⟨blk, hblk, by rw [hsize, hn_eq]; exact hcap⟩

/-! ## The `Verified` no-fault link -/

theorem satisfiesTotal_faultFree {f : Func} {c : Contract}
    (h : SatisfiesTotal f c) : FaultFree f c :=
  (satisfiesTotal_verified h).2

theorem verified_safety {f : Func} {c : Contract}
    {Safe : List Val → Mem → Val → Mem → Prop}
    (h : SatisfiesTotal f c)
    (hpost : ∀ (args : List Val) (m : Mem) (v : Val) (m' : Mem),
      c.post args m v m' → Safe args m v m') :
    (∀ (args : List Val) (m : Mem), c.pre args m →
      ∃ v m', HaltsTo (initState f args m) (.ret v m') ∧ Safe args m v m') ∧
      FaultFree f c := by
  refine ⟨?_, satisfiesTotal_faultFree h⟩
  intro args m hpre
  obtain ⟨v, m', hrun, hpostc⟩ := h args m hpre
  exact ⟨v, m', hrun, hpost args m v m' hpostc⟩

theorem stage1Compose_safety :
    (∀ args m, stage1ComposeContract.pre args m →
      ∃ v m', HaltsTo (initState stage1ComposeFunc args m) (.ret v m') ∧
        v = .int 53) ∧
      FaultFree stage1ComposeFunc stage1ComposeContract :=
  verified_safety stage1Compose_totalCorrect (fun _ _ _ _ hv => hv.2.1)

/-! ## The Pillow `ScanlineRead` instance -/

theorem scanline_guard_admits (xsize bytes : Nat) (outputWidth : UInt32)
    (components : Nat) (hc : components ≤ Sealean.Pillow.Jpeg.intMax)
    (hg : ¬ Sealean.Pillow.Jpeg.guardFires xsize bytes outputWidth components) :
    writeAdmitted
      (Sealean.Pillow.Jpeg.ScanlineRead.success outputWidth.toNat components).written
      bytes = true :=
  (writeAdmitted_iff).mpr
    (Sealean.Pillow.Jpeg.guard_pass_scanline_fits xsize bytes outputWidth components hc hg)

theorem scanline_guarded_no_write_outside
    (xsize bytes : Nat) (outputWidth : UInt32) (components : Nat)
    (block : Block) (off : Offset)
    (hc : components ≤ Sealean.Pillow.Jpeg.intMax)
    (hg : ¬ Sealean.Pillow.Jpeg.guardFires xsize bytes outputWidth components)
    {exec : Mem → Except Fault (Mem × Val)} {m m' : Mem} {v : Val}
    (hexact : ∀ (m₀ m₁ : Mem) (v₁ : Val), exec m₀ = .ok (m₁, v₁) →
      ExactExtent block off
        (Sealean.Pillow.Jpeg.ScanlineRead.success outputWidth.toNat components).written
        m₀ m₁)
    (h : guardedWrite
      ⟨block, off,
        (Sealean.Pillow.Jpeg.ScanlineRead.success outputWidth.toNat components).written,
        bytes⟩ exec m = .ok (m', v)) :
    agreesOutside m m' (Footprint.range block off bytes) := by
  have hw : (Sealean.Pillow.Jpeg.ScanlineRead.success outputWidth.toNat components).written
      ≤ bytes :=
    Sealean.Pillow.Jpeg.guard_pass_scanline_fits xsize bytes outputWidth components hc hg
  have hexec : exec m = .ok (m', v) := by
    rw [guardedWrite_admits (w := ⟨block, off,
      (Sealean.Pillow.Jpeg.ScanlineRead.success outputWidth.toNat components).written,
      bytes⟩) hw] at h
    exact h
  exact guardedWrite_within (w := ⟨block, off,
    (Sealean.Pillow.Jpeg.ScanlineRead.success outputWidth.toNat components).written,
    bytes⟩) (hexact m m' v hexec) h

theorem scanline_pass_witness :
    agreesOutside Mem.empty Mem.empty (Footprint.range 1 0 600) := by
  refine scanline_guarded_no_write_outside
    (xsize := 600) (bytes := 600)
    (outputWidth := Sealean.Pillow.Jpeg.passOutputWidth) (components := 1)
    (block := 1) (off := 0)
    (exec := fun m => .ok (m, .undef))
    (m := Mem.empty) (m' := Mem.empty) (v := .undef)
    (by decide) Sealean.Pillow.Jpeg.pass_guard_passes ?_ ?_
  · intro m₀ m₁ v₁ hexec
    cases hexec
    intro b o _
    rfl
  · rw [guardedWrite_admits (w := ⟨1, 0,
      (Sealean.Pillow.Jpeg.ScanlineRead.success Sealean.Pillow.Jpeg.passOutputWidth.toNat 1).written,
      600⟩) (by decide : (Sealean.Pillow.Jpeg.ScanlineRead.success
        Sealean.Pillow.Jpeg.passOutputWidth.toNat 1).written ≤ 600)]

theorem sof3_scanline_rejected :
    writeAdmitted
      (Sealean.Pillow.Jpeg.ScanlineRead.success Sealean.Pillow.Jpeg.sof3OutputWidth.toNat
        Sealean.Pillow.Jpeg.sof3Components).written Sealean.Pillow.Jpeg.sof3Bytes = false := by
  unfold writeAdmitted
  rw [decide_eq_false_iff_not]
  decide

/-! ## The source `memcpy` instance -/

theorem externExec_memcpy_frame {m m' : Mem} {db : Block} {doff : Offset}
    {sb : Block} {soff : Offset} {n : Int}
    (h : Sealean.C.Source.externExec "memcpy" m
      [.ptr db doff, .ptr sb soff, .int n] = .ok (m', .undef)) :
    agreesOutside m m' (Footprint.range db doff n.toNat) := by
  simp only [Sealean.C.Source.externExec] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i m'' hcpy
      cases h
      simpa using copyBytes_frame hcpy

theorem memcpy_within_capacity {m m' : Mem} {db : Block} {doff : Offset}
    {sb : Block} {soff : Offset} {n : Int} {capacity : Nat}
    (h : Sealean.C.Source.externExec "memcpy" m
      [.ptr db doff, .ptr sb soff, .int n] = .ok (m', .undef))
    (hcap : n.toNat ≤ capacity) :
    agreesOutside m m' (Footprint.range db doff capacity) :=
  exactExtent_capacity (externExec_memcpy_frame h) hcap

theorem memcpy_guarded_no_write_outside {m m' : Mem} {v : Val}
    {db : Block} {doff : Offset} {sb : Block} {soff : Offset}
    {n : Int} {capacity : Nat}
    (hcap : n.toNat ≤ capacity)
    (h : guardedWrite ⟨db, doff, n.toNat, capacity⟩
      (fun m => Sealean.C.Source.externExec "memcpy" m
        [.ptr db doff, .ptr sb soff, .int (n.toNat : Int)]) m = .ok (m', v)) :
    agreesOutside m m' (Footprint.range db doff capacity) := by
  have hexec : (fun m => Sealean.C.Source.externExec "memcpy" m
      [.ptr db doff, .ptr sb soff, .int (n.toNat : Int)]) m = .ok (m', v) := by
    have h' := h
    rw [guardedWrite_admits (w := ⟨db, doff, n.toNat, capacity⟩) hcap] at h'
    exact h'
  change Sealean.C.Source.externExec "memcpy" m
    [.ptr db doff, .ptr sb soff, .int (n.toNat : Int)] = .ok (m', v) at hexec
  have hframe : ExactExtent db doff n.toNat m m' := by
    simp only [Sealean.C.Source.externExec] at hexec
    split at hexec
    · cases hexec
    · split at hexec
      · cases hexec
      · rename_i m'' hcpy
        cases hexec
        have hnat : (max n 0).toNat = n.toNat := by
          rw [← Int.ofNat_toNat n, Int.toNat_natCast]
        simpa [ExactExtent, hnat] using copyBytes_frame hcpy
  exact exactExtent_capacity hframe hcap

/-! ## Concrete witnesses -/

private theorem safety_store_eq :
    safetyMem.store (Chunk.u8) 1 4 (.int 42) =
      .ok (Mem.stored safetyMem (Alloc.fresh 8) 1 4) :=
  Mem.store_eq_stored (by simp [safetyMem]) (by decide) (by decide)

private theorem safetyMem_source_load :
    safetyMem.load (Chunk.u8) 2 0 = .ok (.int 42) := by
  simp [safetyMem, Mem.load, Alloc.writeRange_size, Alloc.writeRange_zero,
    Chunk.encode, Chunk.encodeInt, Chunk.decode, Chunk.decodeBytes,
    Chunk.interpret, Val.normalize, UInt8.toNat_ofNat, Nat.mod_eq_of_lt]
  simp [Alloc.fresh]

theorem safety_store_within :
    guardedWrite ⟨1, 4, 1, 4⟩ safetyStoreExec safetyMem =
        .ok (Mem.stored safetyMem (Alloc.fresh 8) 1 4, .undef) ∧
      agreesOutside safetyMem (Mem.stored safetyMem (Alloc.fresh 8) 1 4)
        (Footprint.range 1 4 4) := by
  have hgw : guardedWrite ⟨1, 4, 1, 4⟩ safetyStoreExec safetyMem =
      .ok (Mem.stored safetyMem (Alloc.fresh 8) 1 4, .undef) := by
    rw [guardedWrite_admits (w := ⟨1, 4, 1, 4⟩) (by decide : (1 : Nat) ≤ 4)]
    simp [safetyStoreExec, safety_store_eq]
  refine ⟨hgw, ?_⟩
  have hframe : ExactExtent 1 4 1 safetyMem
      (Mem.stored safetyMem (Alloc.fresh 8) 1 4) := by
    simpa [ExactExtent] using Sealean.Proofs.mem_store_cells_outside safety_store_eq
  exact exactExtent_capacity hframe (by decide)

theorem copyBytes_frame_witness :
    Sealean.C.Source.copyBytes safetyMem (2, 0) (1, 4) 1 =
      .ok (Mem.stored safetyMem (Alloc.fresh 8) 1 4) := by
  simp only [Sealean.C.Source.copyBytes, safetyMem_source_load, safety_store_eq]

theorem externExec_memcpy_example :
    Sealean.C.Source.externExec "memcpy" safetyMem [.ptr 1 4, .ptr 2 0, .int 1] =
      .ok (Mem.stored safetyMem (Alloc.fresh 8) 1 4, .undef) := by
  simp only [Sealean.C.Source.externExec]
  rw [if_neg (by decide : ¬ (1 : Int) < 0)]
  have hnat : Int.toNat 1 = 1 := rfl
  rw [hnat, copyBytes_frame_witness]

theorem memcpy_example :
    guardedWrite ⟨1, 4, 1, 4⟩
      (fun m => Sealean.C.Source.externExec "memcpy" m
        [.ptr 1 4, .ptr 2 0, .int 1]) safetyMem =
        .ok (Mem.stored safetyMem (Alloc.fresh 8) 1 4, .undef) ∧
      agreesOutside safetyMem (Mem.stored safetyMem (Alloc.fresh 8) 1 4)
        (Footprint.range 1 4 4) := by
  have hcall : guardedWrite ⟨1, 4, 1, 4⟩
      (fun m => Sealean.C.Source.externExec "memcpy" m
        [.ptr 1 4, .ptr 2 0, .int 1]) safetyMem =
        .ok (Mem.stored safetyMem (Alloc.fresh 8) 1 4, .undef) := by
    rw [guardedWrite_admits (w := ⟨1, 4, 1, 4⟩) (by decide : (1 : Nat) ≤ 4)]
    exact externExec_memcpy_example
  refine ⟨hcall, ?_⟩
  have hframe : ExactExtent 1 4 1 safetyMem
      (Mem.stored safetyMem (Alloc.fresh 8) 1 4) := by
    simpa [ExactExtent] using Sealean.Proofs.mem_store_cells_outside safety_store_eq
  exact exactExtent_capacity hframe (by decide)

theorem safety_guard_rejects :
    guardedWrite ⟨1, 4, 1200, 600⟩ safetyStoreExec safetyMem = .error .outOfBounds :=
  guardedWrite_refuses (by decide : ¬ (1200 : Nat) ≤ 600)

theorem safety_guard_rejects_no_ok {m' : Mem} {v : Val} :
    guardedWrite ⟨1, 4, 1200, 600⟩ safetyStoreExec safetyMem ≠ .ok (m', v) :=
  guardedWrite_refuses_not_ok (by decide : ¬ (1200 : Nat) ≤ 600)

theorem sizeT_overflow_rejected :
    sizeTMulChecked (2 ^ 32) (2 ^ 32) = none :=
  sizeTMulChecked_none (by decide : 2 ^ 64 ≤ 2 ^ 32 * 2 ^ 32)

end Sealean.Contracts
