/-
The Pillow `ScanlineRead` safety instance: the guard admits the row-buffer write,
a guarded write stays inside the output buffer capacity, and the scanline and
SOF3 concrete cases witness those laws. Built over the generic contract safety
laws and the `Sealean.Pillow.Jpeg.Contract` model.
-/

import Sealean.Contracts.Safety
import Sealean.Pillow.Jpeg.Contract

namespace Sealean.Pillow.Jpeg

open Sealean
open Sealean.Contracts

/-! ## The `ScanlineRead` safety instance -/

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

end Sealean.Pillow.Jpeg
