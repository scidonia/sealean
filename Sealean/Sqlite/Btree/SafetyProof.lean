/-
The universal decode-safety theorem for the adversarial btree page domain.

This module proves `Sealean.Sqlite.Btree.DecodeSafetyClaim`: every page in the
model's admitted domain decodes read-safely and admission-safely. The admission
half is the `checkCells` admission lemma, the cell-count guard against `mxCell`,
and `Page.hminUse` for the page-header and pointer-array extents; the read half
adds each admitted cell's varint extents, each bounded by the allocation. The
module also pins the verdicts of the pages the native check drives, and the
varint reading those verdicts use.

The model's `getVarint` is big-endian base-128 with a lazy lookahead of at most
nine bytes, matching the pinned reader's `sqlite3GetVarint`, and the two leaf
kinds apply the pinned four-byte cell-size floor. The fixtures below pin the
byte order, the recorded read extents (including the pager's overrun byte and
the exact-allocation refusal), the nine-byte read, and the two lookahead pages.
Nothing here is a claim about a compiler, a binary, or an allocator.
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
    ∀ r ∈ d.reads, ReadFitsAlloc p r.1 r.2 := by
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
              rcases List.mem_cons.mp hr with rfl | hr
              · simp only [ReadFitsAlloc]
                have h1 := p.hlen
                have h2 := p.hmin
                omega
              · rcases List.mem_cons.mp hr with rfl | hr
                · simp only [ReadFitsAlloc]
                  have h1 := p.hlen
                  have h2 := p.hmin
                  omega
                · rcases List.mem_cons.mp hr with rfl | hr
                  · simp only [ReadFitsAlloc]
                    obtain ⟨he1, he2⟩ := headerEnd_some he
                    have h1 := p.huse
                    have h2 := p.hlen
                    omega
                  · obtain ⟨c, hcmem, hr⟩ := List.mem_flatMap.mp hr
                    rcases List.mem_cons.mp hr with rfl | hr
                    · simp only [ReadFitsAlloc]
                      have hadm := checkCells_admission hc c hcmem
                      simp only [ReadFits] at hadm
                      have h1 := p.huse
                      have h2 := p.hlen
                      omega
                    · exact checkCells_varints_fit hc c hcmem r hr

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

/-! ## The fixture pages -/

/-- An exact 512-byte allocation whose cell at 508 is four `0x80` bytes: the
lookahead's fifth position falls outside `bytes`. -/
def lookaheadPage : Page :=
  mkPage512 [(0, 13), (4, 1), (8, 1), (9, 252),
             (508, 128), (509, 128), (510, 128), (511, 128)]

/-- The pager shape: a 512-byte page image inside a `512 + 144`-byte buffer, so
the lookahead's fifth position reads the first overrun byte (`0x00`). -/
def pagerLookaheadPage : Page :=
  mkPage512Slack 144 [(0, 13), (4, 1), (8, 1), (9, 252),
                      (508, 128), (509, 128), (510, 128), (511, 128)]

/-- A leaf-table page with one cell at 400 whose payload varint is
`0x81 0x00` (128) and whose key byte at 402 is `0x00`. -/
def page8100 : Page :=
  mkPage512 [(0, 13), (4, 1), (8, 1), (9, 144), (400, 129), (401, 0), (402, 0)]

/-- The same page with payload varint bytes `0x80 0x01` (1). -/
def page8001 : Page :=
  mkPage512 [(0, 13), (4, 1), (8, 1), (9, 144), (400, 128), (401, 1), (402, 0)]

/-- A leaf-table page with one cell at 504 whose payload and key bytes are
`0x00`: the parse sum is 2 and the four-byte floor raises the size to 4. -/
def floorPage : Page :=
  mkPage512 [(0, 13), (4, 1), (8, 1), (9, 248), (504, 0), (505, 0)]

/-- A leaf-table page with one cell at 200 whose payload varint is eight `0x80`
bytes followed by `0x00`: the value is 0 in nine bytes. -/
def nineBytePage : Page :=
  mkPage512 [(0, 13), (4, 1), (9, 200),
             (200, 128), (201, 128), (202, 128), (203, 128),
             (204, 128), (205, 128), (206, 128), (207, 128)]

/-- An interior-table page with one cell at 504 whose key varint at 508 is
`0x00`, so the cell is five bytes: the native `interior-child` shape. -/
def interiorPage : Page :=
  mkPage512 [(0, 5), (4, 1), (12, 1), (13, 248), (508, 0)]

/-! ## FC-1 — big-endian varint on the two-byte flip pages -/

theorem getVarint_page8100_page8001 :
    getVarint page8100 400 = some (128, 2) ∧
      getVarint page8001 400 = some (1, 2) := by
  constructor <;> rfl

/-! ## FC-2 — the size guard and the four-byte clamp -/

theorem page8100_oversize :
    decode page8100 = .error .oversizeCell := by
  rfl

theorem page8001_admitted :
    decode page8001 =
      .ok { state :=
              { kind := .intKeyLeaf, cellOffset := 8, nCell := 1,
                cells := [{ off := 400, size := 4,
                            varintReads := [(400, 2), (402, 1)] }] },
            reads := [(0, 1), (3, 2), (8, 2), (400, 4), (400, 2), (402, 1)] } := by
  rfl

theorem floorPage_admitted :
    decode floorPage =
      .ok { state :=
              { kind := .intKeyLeaf, cellOffset := 8, nCell := 1,
                cells := [{ off := 504, size := 4,
                            varintReads := [(504, 1), (505, 1)] }] },
            reads := [(0, 1), (3, 2), (8, 2), (504, 4), (504, 1), (505, 1)] } := by
  rfl

/-! ## FC-3 — a nine-byte varint whose read extent is recorded -/

theorem nineBytePage_admitted :
    decode nineBytePage =
      .ok { state :=
              { kind := .intKeyLeaf, cellOffset := 8, nCell := 1,
                cells := [{ off := 200, size := 10,
                            varintReads := [(200, 9), (209, 1)] }] },
            reads := [(0, 1), (3, 2), (8, 2), (200, 10), (200, 9), (209, 1)] } := by
  rfl

/-! ## FC-4 — the pager-shaped lookahead page -/

theorem pagerLookahead_rejected :
    getVarint pagerLookaheadPage 508 = some (0, 5) ∧
      decode pagerLookaheadPage = .error .oversizeCell ∧
      varintReadExtent pagerLookaheadPage 508 = (508, 5) ∧
      508 + 5 ≤ pagerLookaheadPage.bytes.length ∧
      pagerLookaheadPage.pageSize < 508 + 5 := by
  refine ⟨rfl, rfl, rfl, by decide, by decide⟩

/-! ## FC-5 — the exact-512 lookahead page -/

theorem lookaheadPage_rejected :
    getVarint lookaheadPage 508 = none ∧
      decode lookaheadPage = .error .varintOverflow ∧
      varintReadExtent lookaheadPage 508 = (508, 5) ∧
      lookaheadPage.bytes.length < 508 + 5 := by
  refine ⟨rfl, rfl, rfl, by decide⟩

/-! ## FC-7 — the interior pointer bound -/

theorem interiorCell_nSize_ge_five {p : Page} {kind : PageKind}
    {cell maxLocal minLocal : Nat} {info : CellInfo}
    (hkind : kind = .intKeyInterior ∨ kind = .indexInterior)
    (h : computeCell p kind cell maxLocal minLocal = .ok info) :
    5 ≤ info.nSize := by
  rcases hkind with hk | hk
  · cases hk
    simp only [computeCell] at h
    cases h1 : getVarint p (cell + 4) with
    | none =>
        simp only [h1] at h
        cases h
    | some pv =>
        obtain ⟨nKey, n1⟩ := pv
        simp only [h1] at h
        cases h
        dsimp only
        have hb := (getVarint_fits h1).2.1
        omega
  · cases hk
    simp only [computeCell] at h
    cases h1 : getVarint p (cell + 4) with
    | none =>
        simp only [h1] at h
        cases h
    | some pv =>
        obtain ⟨nPayload, n1⟩ := pv
        simp only [h1] at h
        cases h
        dsimp only
        have hb := (getVarint_fits h1).2.1
        omega

theorem interiorPage_admitted :
    decode interiorPage =
      .ok { state :=
              { kind := .intKeyInterior, cellOffset := 12, nCell := 1,
                cells := [{ off := 504, size := 5,
                            varintReads := [(508, 1)] }] },
            reads := [(0, 1), (3, 2), (12, 2), (504, 5), (508, 1)] } := by
  rfl

end Sealean.Sqlite.Btree
