/-
The universal decode-safety theorem for the adversarial btree page domain.

This module proves `Sealean.Sqlite.Btree.DecodeSafetyClaim`: every page in the
model's admitted domain decodes read-safely and admission-safely. The admission
half is the `checkCells` admission lemma, the cell-count guard against `mxCell`,
and `Page.hminUse` for the two page-header extents; the read half follows from
the admission half and those header extents. The module also pins the verdicts
of the pages the native check drives, and the varint reading those verdicts use.

The claim is a statement about the model's decoder. The model's `getVarint` is
little-endian base-128, while the pinned C reader is big-endian base-128, so
the statement does not assert value or cell-size correspondence with C for
multi-byte varints. `tools/btree_native.sh` records that divergence on a
compiled projection of the pinned reader. Nothing here is a claim about a
compiler, a binary, or an allocator.
-/

import Sealean.Sqlite.Btree.Safety

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace Sealean.Sqlite.Btree

open Sealean.Contracts

/-! ## The admission half -/

theorem decode_cells_fit {p : Page} {d : Decoded} (h : decode p = .ok d) :
    ∀ c ∈ d.state.cells, ReadFits c.off c.size p.usable := by
  unfold decode at h
  cases h0 : readByte p 0 with
  | none => simp [h0] at h
  | some flagByte =>
    simp only [h0] at h
    cases hf : decodeFlags flagByte.toNat with
    | none => simp [hf] at h
    | some kind =>
      simp only [hf] at h
      cases h3 : get2byte p 3 with
      | none => simp [h3] at h
      | some nCell =>
        simp only [h3] at h
        by_cases hbig : nCell > mxCell p.pageSize
        · rw [if_pos hbig] at h
          cases h
        · rw [if_neg hbig] at h
          cases he : headerEnd (8 + kindChildPtrSize kind) nCell p.usable with
          | none => simp [he] at h
          | some e =>
            simp only [he] at h
            cases hc : checkCells p kind (8 + kindChildPtrSize kind) nCell with
            | error err => simp [hc] at h
            | ok cells =>
              simp only [hc] at h
              cases h
              exact checkCells_admission hc

theorem decode_nCell_le_mxCell {p : Page} {d : Decoded} (h : decode p = .ok d) :
    d.state.nCell ≤ mxCell p.pageSize := by
  unfold decode at h
  cases h0 : readByte p 0 with
  | none => simp [h0] at h
  | some flagByte =>
    simp only [h0] at h
    cases hf : decodeFlags flagByte.toNat with
    | none => simp [hf] at h
    | some kind =>
      simp only [hf] at h
      cases h3 : get2byte p 3 with
      | none => simp [h3] at h
      | some nCell =>
        simp only [h3] at h
        by_cases hbig : nCell > mxCell p.pageSize
        · rw [if_pos hbig] at h
          cases h
        · rw [if_neg hbig] at h
          cases he : headerEnd (8 + kindChildPtrSize kind) nCell p.usable with
          | none => simp [he] at h
          | some e =>
            simp only [he] at h
            cases hc : checkCells p kind (8 + kindChildPtrSize kind) nCell with
            | error err => simp [hc] at h
            | ok cells =>
              simp only [hc] at h
              cases h
              exact Nat.le_of_not_lt hbig

theorem admissionSafe (p : Page) : AdmissionSafe p := by
  intro d hd
  unfold decode at hd
  cases h0 : readByte p 0 with
  | none => simp [h0] at hd
  | some flagByte =>
    simp only [h0] at hd
    cases hf : decodeFlags flagByte.toNat with
    | none => simp [hf] at hd
    | some kind =>
      simp only [hf] at hd
      cases h3 : get2byte p 3 with
      | none => simp [h3] at hd
      | some nCell =>
        simp only [h3] at hd
        by_cases hbig : nCell > mxCell p.pageSize
        · rw [if_pos hbig] at hd
          cases hd
        · rw [if_neg hbig] at hd
          cases he : headerEnd (8 + kindChildPtrSize kind) nCell p.usable with
          | none => simp [he] at hd
          | some e =>
            simp only [he] at hd
            cases hc : checkCells p kind (8 + kindChildPtrSize kind) nCell with
            | error err => simp [hc] at hd
            | ok cells =>
              simp only [hc] at hd
              cases hd
              exact ⟨checkCells_admission hc, Nat.le_of_not_lt hbig⟩

/-! ## The read-safety half -/

theorem decode_extents_fit {p : Page} {d : Decoded} (h : decode p = .ok d) :
    ∀ r ∈ d.reads, ReadFits r.1 r.2 p.usable := by
  unfold decode at h
  cases h0 : readByte p 0 with
  | none => simp [h0] at h
  | some flagByte =>
    simp only [h0] at h
    cases hf : decodeFlags flagByte.toNat with
    | none => simp [hf] at h
    | some kind =>
      simp only [hf] at h
      cases h3 : get2byte p 3 with
      | none => simp [h3] at h
      | some nCell =>
        simp only [h3] at h
        by_cases hbig : nCell > mxCell p.pageSize
        · rw [if_pos hbig] at h
          cases h
        · rw [if_neg hbig] at h
          cases he : headerEnd (8 + kindChildPtrSize kind) nCell p.usable with
          | none => simp [he] at h
          | some e =>
            simp only [he] at h
            cases hc : checkCells p kind (8 + kindChildPtrSize kind) nCell with
            | error err => simp [hc] at h
            | ok cells =>
              simp only [hc] at h
              cases h
              intro r hr
              simp only [List.mem_cons, List.mem_map] at hr
              rcases hr with rfl | rfl | ⟨c, hc', rfl⟩
              · have hm := p.hminUse
                simp only [ReadFits]
                omega
              · have hm := p.hminUse
                simp only [ReadFits]
                omega
              · exact checkCells_admission hc c hc'

theorem decode_readSafe (p : Page) : DecodeReadSafe p := by
  intro d h r hr
  exact decode_extents_fit h r hr

/-! ## The universal claim -/

theorem decodeSafetyClaim : DecodeSafetyClaim :=
  fun p => ⟨decode_readSafe p, admissionSafe p⟩

/-! ## The non-triviality instantiation -/

theorem decodeSafetyClaim_goodPage :
    DecodeReadSafe goodPage ∧ AdmissionSafe goodPage :=
  decodeSafetyClaim goodPage

/-! ## The native table's model column -/

/-- A 512-byte leaf-table page with one cell pointer at 508 and bytes 508..511 all
`0x80`: the payload varint's nine-byte lookahead reaches `readByte p 512`. -/
def lookaheadPage : Page :=
  mkPage512 [(0, 13), (4, 1), (8, 1), (9, 252),
             (508, 128), (509, 128), (510, 128), (511, 128)]

/-- A 512-byte leaf-table page with one cell at 400 whose payload varint is
`0x81 0x00` and whose key byte at 402 is `0x00`. -/
def page8100 : Page :=
  mkPage512 [(0, 13), (4, 1), (8, 1), (9, 144), (400, 129), (401, 0), (402, 0)]

/-- The same page with payload varint bytes `0x80 0x01`. -/
def page8001 : Page :=
  mkPage512 [(0, 13), (4, 1), (8, 1), (9, 144), (400, 128), (401, 1), (402, 0)]

/-- A 512-byte leaf-table page with one cell at 504 whose payload and key bytes are
`0x00`: the model size is 2, below the pinned reader's four-byte floor. -/
def floorPage : Page :=
  mkPage512 [(0, 13), (4, 1), (8, 1), (9, 248), (504, 0), (505, 0)]

theorem lookaheadPage_rejected :
    decode lookaheadPage = .error .varintOverflow := rfl

theorem page8100_admitted :
    decode page8100 =
      .ok { state := { kind := .intKeyLeaf, cellOffset := 8, nCell := 1,
                       cells := [⟨400, 4⟩] },
            reads := [(0, 1), (3, 2), (400, 4)] } := rfl

theorem page8001_oversize :
    decode page8001 = .error .oversizeCell := rfl

theorem floorPage_admitted :
    decode floorPage =
      .ok { state := { kind := .intKeyLeaf, cellOffset := 8, nCell := 1,
                       cells := [⟨504, 2⟩] },
            reads := [(0, 1), (3, 2), (504, 2)] } := rfl

theorem varint_little_endian_witness :
    getVarint page8100 400 = some (1, 2) ∧
      getVarint page8001 400 = some (128, 2) := by
  constructor <;> rfl

end Sealean.Sqlite.Btree
