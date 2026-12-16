import Init.Data.UInt.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.Int.Lemmas

namespace Sealean.Pillow.Jpeg

/-- The C `INT_MAX` of the pinned x86-64 LP64 target. -/
def intMax : Nat := 2147483647

/-- The per-row allocation `(state->bits * state->xsize + 7) / 8`
(`c/pillow/decode_setimage_13.c:49`). -/
def rowBytes (bits xsize : Nat) : Nat := (bits * xsize + 7) / 8

/-- The row-buffer relation of the non-planar `_setimage` branch: a positive
sample width, `state->bytes` set to the allocation expression, and
`state->buffer = calloc(1, state->bytes)` (`c/pillow/decode_setimage_13.c:53`). -/
def RowBuffer (bits xsize bytes : Nat) : Prop :=
  0 < bits ∧ bytes = rowBytes bits xsize

/-- The allocation overflow test `state->xsize > (INT_MAX / state->bits) - 7`
(`c/pillow/decode_setimage_13.c:46-47`), with nonnegative operands. -/
def allocOverflow (bits xsize : Nat) : Prop :=
  intMax / bits < xsize + 7

/-- `(size_t)state->output_components * state->output_width` in the pinned
64-bit `size_t`. -/
def sizeTProduct (components : Nat) (outputWidth : UInt32) : Nat :=
  (UInt64.ofNat components * outputWidth.toUInt64).toNat

/-- The 13.0.0 geometry guard (`c/pillow/jpegdecode_13.c:208-210`). -/
def guardFires (xsize bytes : Nat) (outputWidth : UInt32) (components : Nat) : Prop :=
  outputWidth.toNat > xsize ∨ sizeTProduct components outputWidth > bytes

instance instDecidableGuardFires (xsize bytes : Nat) (outputWidth : UInt32)
    (components : Nat) : Decidable (guardFires xsize bytes outputWidth components) := by
  unfold guardFires
  infer_instance

/-- A successful `jpeg_read_scanlines(&cinfo, &state->buffer, 1)` call
(`c/pillow/jpegdecode_13.c:224`): it returns 1, and writes
`width * components` bytes at `state->buffer` for the reported output
geometry. This is the named trust boundary of
`docs/planning/pillow-source-pin.md` §9 item 2: the pin records the write
extent as assumed libjpeg behaviour and does not prove it. -/
structure ScanlineRead where
  width : Nat
  components : Nat
  returned : Nat
  written : Nat
  returned_eq : returned = 1
  written_eq : written = width * components

/-- The successful read at a reported geometry. -/
def ScanlineRead.success (width components : Nat) : ScanlineRead where
  width := width
  components := components
  returned := 1
  written := width * components
  returned_eq := rfl
  written_eq := rfl

/-- The outcome of the guarded decode step. The `.broken` row is the error
path of `c/pillow/jpegdecode_13.c:211-213`:
`jpeg_destroy_decompress(&context->cinfo)`, then
`state->errcode = IMAGING_CODEC_BROKEN` and `return -1`. The code's numeric
value is not a pinned fact, so the row is modelled only as `.broken` with
return `-1`. -/
inductive GuardedRead where
  | broken
  | scanline (read : ScanlineRead)

/-- The function return of a guarded step: `-1` on the error row, `1` on a
successful scanline. -/
def GuardedRead.ret : GuardedRead → Int
  | .broken => -1
  | .scanline _ => 1

/-- The modelled decode step: a firing guard takes the error row before any
read; a passing guard performs one successful scanline read. -/
def readRow (xsize bytes : Nat) (outputWidth : UInt32) (components : Nat) :
    GuardedRead :=
  if guardFires xsize bytes outputWidth components then
    .broken
  else
    .scanline (ScanlineRead.success outputWidth.toNat components)

theorem rowBytes_le_iff (bits xsize n : Nat) :
    rowBytes bits xsize ≤ n ↔ bits * xsize ≤ 8 * n := by
  have hsub : n * 8 + 8 - 1 = n * 8 + 7 := by omega
  unfold rowBytes
  rw [Nat.div_le_iff_le_mul (by decide : 0 < 8), hsub]
  omega

theorem allocOverflow_iff_int (bits xsize : Nat) :
    allocOverflow bits xsize ↔
      (xsize : Int) > ((intMax : Int) / (bits : Int)) - 7 := by
  unfold allocOverflow
  rw [← Int.natCast_ediv]
  omega

theorem rowBytes_mul_le_intMax (bits xsize : Nat) (hbits : 0 < bits)
    (halloc : ¬ allocOverflow bits xsize) :
    bits * xsize + 7 ≤ intMax := by
  have h1 : xsize + 7 ≤ intMax / bits := Nat.le_of_not_lt halloc
  have h2 : (xsize + 7) * bits ≤ intMax := (Nat.le_div_iff_mul_le hbits).mp h1
  have h3 : xsize * bits + 7 ≤ (xsize + 7) * bits := by
    rw [Nat.add_mul]
    omega
  rw [Nat.mul_comm bits xsize]
  omega

/-- With the allocation check passing, the computed `state->bytes` is a valid
nonnegative `int`, so `state->buffer = calloc(1, state->bytes)`
(`c/pillow/decode_setimage_13.c:53`) takes it exactly. -/
theorem rowBytes_le_intMax (bits xsize : Nat) (hbits : 0 < bits)
    (halloc : ¬ allocOverflow bits xsize) :
    rowBytes bits xsize ≤ intMax := by
  unfold rowBytes
  exact Nat.le_trans (Nat.div_le_self (bits * xsize + 7) 8)
    (rowBytes_mul_le_intMax bits xsize hbits halloc)

theorem sizeTProduct_eq (components : Nat) (outputWidth : UInt32)
    (hc : components ≤ intMax) :
    sizeTProduct components outputWidth = components * outputWidth.toNat := by
  have hcomp : components < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hc (by decide : intMax < 2 ^ 64)
  have hprod : components * outputWidth.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt
      (Nat.mul_le_mul hc (Nat.le_of_lt outputWidth.toNat_lt_size))
      (by decide : intMax * 2 ^ 32 < 2 ^ 64)
  unfold sizeTProduct
  rw [UInt64.toNat_mul, UInt64.toNat_ofNat_of_lt' hcomp]
  simp only [UInt32.toNat_toUInt64]
  rw [Nat.mod_eq_of_lt hprod]

theorem sizeTProduct_lt_two_pow_64 (components : Nat) (outputWidth : UInt32)
    (hc : components ≤ intMax) :
    sizeTProduct components outputWidth < 2 ^ 64 := by
  rw [sizeTProduct_eq components outputWidth hc]
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul hc (Nat.le_of_lt outputWidth.toNat_lt_size))
    (by decide : intMax * 2 ^ 32 < 2 ^ 64)

/-- On the C domain the `(JDIMENSION)state->xsize` cast and the value-preserving
`int → size_t` conversions of `state->output_components` and `state->bytes`
are identities, so this is the exact
`c/pillow/jpegdecode_13.c:208-210` disjunction; `sizeTProduct_eq` supplies the
right disjunct. -/
theorem guardFires_iff_nat (xsize bytes components : Nat) (outputWidth : UInt32)
    (hx : xsize ≤ intMax) (hb : bytes ≤ intMax) (hc : components ≤ intMax) :
    guardFires xsize bytes outputWidth components ↔
      outputWidth.toNat > xsize ∨ components * outputWidth.toNat > bytes := by
  unfold guardFires
  rw [sizeTProduct_eq components outputWidth hc]

theorem guard_pass_width_le (xsize bytes : Nat) (outputWidth : UInt32)
    (components : Nat) (hg : ¬ guardFires xsize bytes outputWidth components) :
    outputWidth.toNat ≤ xsize := by
  exact Nat.le_of_not_lt (fun h => hg (Or.inl h))

theorem guard_pass_write_fits (xsize bytes : Nat) (outputWidth : UInt32)
    (components : Nat) (hc : components ≤ intMax)
    (hg : ¬ guardFires xsize bytes outputWidth components) :
    components * outputWidth.toNat ≤ bytes := by
  have hle : sizeTProduct components outputWidth ≤ bytes :=
    Nat.le_of_not_lt (fun h => hg (Or.inr h))
  rw [sizeTProduct_eq components outputWidth hc] at hle
  exact hle

theorem guard_pass_fits (bits xsize bytes : Nat) (outputWidth : UInt32)
    (components : Nat) (hbuf : RowBuffer bits xsize bytes)
    (hc : components ≤ intMax)
    (hg : ¬ guardFires xsize bytes outputWidth components) :
    outputWidth.toNat ≤ xsize ∧
      components * outputWidth.toNat ≤ rowBytes bits xsize := by
  obtain ⟨_, hbytes⟩ := hbuf
  constructor
  · exact guard_pass_width_le xsize bytes outputWidth components hg
  · rw [← hbytes]
    exact guard_pass_write_fits xsize bytes outputWidth components hc hg

theorem scanline_writes_extent (outputWidth : UInt32) (components : Nat) :
    (ScanlineRead.success outputWidth.toNat components).written =
      outputWidth.toNat * components := by
  rfl

theorem guard_pass_scanline_fits (xsize bytes : Nat) (outputWidth : UInt32)
    (components : Nat) (hc : components ≤ intMax)
    (hg : ¬ guardFires xsize bytes outputWidth components) :
    (ScanlineRead.success outputWidth.toNat components).written ≤ bytes := by
  rw [scanline_writes_extent outputWidth components,
    Nat.mul_comm outputWidth.toNat components]
  exact guard_pass_write_fits xsize bytes outputWidth components hc hg

theorem guard_fires_error (xsize bytes : Nat) (outputWidth : UInt32)
    (components : Nat) (hg : guardFires xsize bytes outputWidth components) :
    readRow xsize bytes outputWidth components = .broken ∧
      (readRow xsize bytes outputWidth components).ret = -1 := by
  have h : readRow xsize bytes outputWidth components = .broken := by
    unfold readRow
    exact ite_eq_left hg
  constructor
  · exact h
  · rw [h]
    rfl

theorem readRow_scanline (xsize bytes : Nat) (outputWidth : UInt32)
    (components : Nat) (hg : ¬ guardFires xsize bytes outputWidth components) :
    readRow xsize bytes outputWidth components =
      .scanline (ScanlineRead.success outputWidth.toNat components) := by
  unfold readRow
  exact ite_eq_right hg

/-- The `draft()`-scaled SOF3 geometry: 8 bits per sample, 600 pixels wide,
600 bytes allocated, libjpeg reporting 1200 pixels and one component. The
measured instance is `docs/planning/pillow-source-pin.md` §10. -/
def sof3Bits : Nat := 8
def sof3Xsize : Nat := 600
def sof3Bytes : Nat := 600
def sof3OutputWidth : UInt32 := 1200
def sof3Components : Nat := 1

theorem sof3_rowBytes : rowBytes sof3Bits sof3Xsize = sof3Bytes := by
  decide

theorem sof3_rowBuffer : RowBuffer sof3Bits sof3Xsize sof3Bytes :=
  ⟨by decide, sof3_rowBytes.symm⟩

theorem sof3_alloc_ok : ¬ allocOverflow sof3Bits sof3Xsize := by
  unfold allocOverflow
  decide

theorem sof3_guard_fires :
    guardFires sof3Xsize sof3Bytes sof3OutputWidth sof3Components := by
  unfold guardFires
  exact Or.inl (by decide)

theorem sof3_write_extent : sizeTProduct sof3Components sof3OutputWidth = 1200 := by
  rw [sizeTProduct_eq sof3Components sof3OutputWidth (by decide)]
  decide

theorem sof3_write_exceeds_buffer :
    sof3Bytes < sizeTProduct sof3Components sof3OutputWidth := by
  rw [sof3_write_extent]
  decide

theorem sof3_write_does_not_fit :
    ¬ (sizeTProduct sof3Components sof3OutputWidth ≤ sof3Bytes) := by
  rw [sof3_write_extent]
  decide

theorem sof3_overrun_bytes :
    sizeTProduct sof3Components sof3OutputWidth - sof3Bytes = 600 := by
  rw [sof3_write_extent]
  decide

theorem sof3_read_error :
    readRow sof3Xsize sof3Bytes sof3OutputWidth sof3Components = .broken := by
  unfold readRow
  exact ite_eq_left sof3_guard_fires

/-- The passing geometry witness: a 600-pixel-wide row at 8 bits, 600 bytes
allocated, with libjpeg reporting the same 600 pixels and one component. -/
def passOutputWidth : UInt32 := 600

theorem pass_rowBuffer : RowBuffer 8 600 600 :=
  ⟨by decide, by decide⟩

theorem pass_guard_passes : ¬ guardFires 600 600 passOutputWidth 1 := by
  unfold guardFires
  rw [sizeTProduct_eq 1 passOutputWidth (by decide)]
  decide

theorem pass_write_fits : 1 * passOutputWidth.toNat ≤ 600 := by
  decide

end Sealean.Pillow.Jpeg
