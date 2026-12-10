/-
The adversarial input domain and the decode-safety statement for SQLite
3.55.0's btree page and record decoding.

`docs/planning/btree-source-pin.md` pins the page header, cell pointer,
cell-size, payload and record serial-type spans this module describes. The
page bytes are the adversary's bytes: the caller supplies a page buffer of an
admitted size and every field below is decoded from it. The universal statement
`DecodeSafetyClaim` is proved in `Sealean/Sqlite/Btree/SafetyProof.lean` as
`decodeSafetyClaim`; this module defines the domain, the checked primitives and
the property, and proves the guard/limit lemmas and a few concrete instances.

The model is a level statement about the pinned C decoder after its checks.
It makes no claim about a compiled binary or ABI, a particular allocator,
concurrency, btree operations outside the pinned spans, or attacker
reachability.

Trust boundary. The pager is trusted to have supplied a buffer holding the page
image plus `slack` overrun bytes (`Page.hlen`: `pageSize + slack ≤
bytes.length`) and the recorded `pageSize`/`usableSize` (the `Page` fields carry
both admissions). `maxLocal`, `minLocal`, `maxLeaf` and `minLeaf` are derived
from `usableSize` by the pinned formulas. The two VDBE declarations that the
projected record path calls, `sqlite3VdbeSerialGet` and
`sqlite3VdbeMemSetNull`, are declared rather than projected, so the byte reads
inside them are outside this statement. The checked configuration is the one
with `SQLITE_ENABLE_OVERSIZE_CELL_CHECK`; the unchecked configuration where
`btreeCellSizeCheck` never runs is outside the claim.

The varint is big-endian base-128 with a lazy lookahead of at most nine bytes,
as `sqlite3GetVarint` reads it; a refused walk performs no read past
`bytes.length`, and its attempted width is computable with `varintReadWidth`.
`Decoded.reads` records the two page-header extents, the pointer array, every
admitted cell's extent and every admitted cell's successful varint extents;
`DecodeReadSafe` bounds each of them by the allocation `bytes.length`. A page
the check rejects records nothing: its attempted extent is stated by the
concrete witnesses in `Sealean/Sqlite/Btree/SafetyProof.lean`. The cell-size
arithmetic applies the pinned parse functions' four-byte floor
(`if( pInfo->nSize<4 ) pInfo->nSize = 4;`, `src/btree.c:1368,1407`) on the two
leaf kinds, where the pinned functions clamp; an interior cell's size is at
least five.
-/

import Init.Data.List.Lemmas
import Init.Data.Nat.Lemmas
import Sealean.Contracts.Safety

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace Sealean.Sqlite.Btree

open Sealean.Contracts

/-! ## Bytes, the page buffer and the checked reads -/

abbrev Bytes := List UInt8

/-- One page buffer: the bytes the pager handed over, the page size, the
usable size, and the overrun allocation after the page image. `hlen` is the
caller's allocation obligation; `slack` records the bytes the pager allocates
after the page image (`pcache1.c:818-819`), `0` for an exact allocation. The
other fields are the loader's admitted domain (`src/btree.c:3449` rejects
`usable < 480`). -/
structure Page where
  bytes : Bytes
  pageSize : Nat
  usable : Nat
  slack : Nat
  hmin : 512 ≤ pageSize
  hmax : pageSize ≤ 65536
  hminUse : 480 ≤ usable
  huse : usable ≤ pageSize
  hlen : pageSize + slack ≤ bytes.length

/-- An extent `(off, len)` lies inside the usable area of the page. -/
def ReadFits (off len usable : Nat) : Prop := off + len ≤ usable

/-- An extent `(off, len)` lies inside the allocated buffer. -/
def ReadFitsAlloc (p : Page) (off len : Nat) : Prop := off + len ≤ p.bytes.length

/-- The raw byte carrier of the reference model. The callers' admitted-extent
guards are what keep a decoded read in bounds. -/
def byteNat (p : Page) (off : Nat) : Nat :=
  match p.bytes[off]? with
  | some b => b.toNat
  | none => 0

/-- A checked byte read over the allocated buffer: `none` exactly when `off` is
outside `bytes`. A pager-shaped page may read into its recorded overrun area. -/
def readByte (p : Page) (off : Nat) : Option UInt8 :=
  if off < p.bytes.length then p.bytes[off]? else none

theorem byteNat_lt (p : Page) (off : Nat) : byteNat p off < 256 := by
  unfold byteNat
  cases h : p.bytes[off]? with
  | none => decide
  | some b => exact b.toNat_lt

/-- A checked big-endian two-byte read with an explicit extent guard. -/
def get2byte (p : Page) (off : Nat) : Option Nat :=
  if off + 2 ≤ p.usable then
    some (byteNat p off * 256 + byteNat p (off + 1))
  else none

/-- A checked big-endian four-byte read with an explicit extent guard. -/
def get4byte (p : Page) (off : Nat) : Option Nat :=
  if off + 4 ≤ p.usable then
    some (byteNat p off * 16777216 + byteNat p (off + 1) * 65536 +
          byteNat p (off + 2) * 256 + byteNat p (off + 3))
  else none

/-! ## Varints -/

/-- The lazy big-endian base-128 walk: the first byte is most significant, each
continuation contributes seven bits, the ninth byte contributes all eight. At
most nine positions are read; a missing byte refuses the varint. -/
def getVarintGo (p : Page) (off : Nat) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | fuel + 1, i, acc =>
      if i = 8 then
        match readByte p (off + 8) with
        | some b => some (acc * 256 + b.toNat, 9)
        | none => none
      else
        match readByte p (off + i) with
        | some b =>
            if b.toNat < 128 then some (acc * 128 + b.toNat, i + 1)
            else getVarintGo p off fuel (i + 1) (acc * 128 + (b.toNat % 128))
        | none => none

/-- A checked varint read. The walk reads at most nine bytes through `readByte`;
the success guard restates the walk's own presence checks against the
allocation, so each returned extent is directly an allocation-bounded extent. -/
def getVarint (p : Page) (off : Nat) : Option (Nat × Nat) :=
  match getVarintGo p off 9 0 0 with
  | some (v, n) => if off + n ≤ p.bytes.length then some (v, n) else none
  | none => none

/-- The attempted lookahead width: the number of positions the walk reads,
counting the missing byte that stops it. Total, even when `getVarint` refuses. -/
def varintWidthGo (p : Page) (off : Nat) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
      if i = 8 then 9
      else
        match readByte p (off + i) with
        | some b => if b.toNat < 128 then i + 1 else varintWidthGo p off fuel (i + 1)
        | none => i + 1

/-- The attempted lookahead width of a varint read at `off`. -/
def varintReadWidth (p : Page) (off : Nat) : Nat := varintWidthGo p off 9 0

/-- The attempted lookahead extent of a varint read at `off`. -/
def varintReadExtent (p : Page) (off : Nat) : Nat × Nat := (off, varintReadWidth p off)

/-- A checked 32-bit varint read. A value that does not fit 32 bits is
reported as `0xffffffff`, as `sqlite3GetVarint32` does. -/
def getVarint32 (p : Page) (off : Nat) : Option (Nat × Nat) :=
  match getVarint p off with
  | some (v, n) => some ((if v < 4294967296 then v else 4294967295), n)
  | none => none

/-! ## Page kinds, cells, corruption -/

/-- The four page types `decodeFlags` admits. -/
inductive PageKind where
  | intKeyLeaf
  | intKeyInterior
  | indexLeaf
  | indexInterior
  deriving DecidableEq, Repr

/-- The flags byte the pinned `decodeFlags` maps to a page type. Anything else
is corruption and is rejected before any pointer array byte is read. -/
def decodeFlags (flagByte : Nat) : Option PageKind :=
  if flagByte = 2 then some .indexInterior
  else if flagByte = 5 then some .intKeyInterior
  else if flagByte = 10 then some .indexLeaf
  else if flagByte = 13 then some .intKeyLeaf
  else none

/-- A decoded cell: the key, the first payload byte, the full and local
payload lengths, the cell's extent on the page, and the extents of the varints
the parse read. -/
structure CellInfo where
  nKey : Nat
  payloadOff : Nat
  nPayload : Nat
  nLocal : Nat
  nSize : Nat
  varintReads : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- The reasons the decoder rejects a page or a cell. -/
inductive Corrupt where
  | badFlags
  | tooManyCells
  | badCellPointer
  | oversizeCell
  | shortRead
  | varintOverflow
  deriving DecidableEq, Repr

/-- One admitted cell's extent on the page and its varint read extents. -/
structure CellExtent where
  off : Nat
  size : Nat
  varintReads : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- The admitted page state. -/
structure PageState where
  kind : PageKind
  cellOffset : Nat
  nCell : Nat
  cells : List CellExtent
  deriving DecidableEq, Repr

/-- A successful decode: the page state and the recorded extents — the two
page-header reads, the pointer array, every admitted cell and each admitted
cell's varint extents. -/
structure Decoded where
  state : PageState
  reads : List (Nat × Nat)
  deriving DecidableEq, Repr

/-! ## Header arithmetic -/

/-- The largest cell count a page of `pageSize` bytes can hold (`MX_CELL`,
minimum cell 6 bytes including its two-byte pointer). -/
def mxCell (pageSize : Nat) : Nat := (pageSize - 8) / 6

/-- The end of the cell pointer array, with the pointer-array product taken
from the shared checked-product law. -/
def headerEnd (cellOffset nCell usable : Nat) : Option Nat :=
  match sizeTMulChecked 2 nCell with
  | some k => if cellOffset + k ≤ usable then some (cellOffset + k) else none
  | none => none

/-- The child-pointer width the page kind selects. -/
def kindChildPtrSize : PageKind → Nat
  | .intKeyInterior => 4
  | .indexInterior => 4
  | .intKeyLeaf => 0
  | .indexLeaf => 0

/-! ## Payload bounds and one cell -/

/-- `maxLocal` from the usable size (`src/btree.c:3474`). -/
def maxLocalOf (usable : Nat) : Nat := (usable - 12) * 64 / 255 - 23

/-- `minLocal` from the usable size. -/
def minLocalOf (usable : Nat) : Nat := (usable - 12) * 32 / 255 - 23

/-- `maxLeaf` from the usable size. -/
def maxLeafOf (usable : Nat) : Nat := usable - 35

/-- `minLeaf` from the usable size. -/
def minLeafOf (usable : Nat) : Nat := (usable - 12) * 32 / 255 - 23

/-- The payload bound the page kind selects. -/
def kindMaxLocal (usable : Nat) : PageKind → Nat
  | .intKeyLeaf => maxLeafOf usable
  | .intKeyInterior => maxLeafOf usable
  | .indexLeaf => maxLocalOf usable
  | .indexInterior => maxLocalOf usable

/-- The minimum local payload the page kind selects. -/
def kindMinLocal (usable : Nat) : PageKind → Nat
  | .intKeyLeaf => minLeafOf usable
  | .intKeyInterior => minLeafOf usable
  | .indexLeaf => minLocalOf usable
  | .indexInterior => minLocalOf usable

/-- How many payload bytes a cell stores locally: the whole payload when it
fits, otherwise the pinned overflow split. -/
def localPayload (nPayload minLocal maxLocal usable : Nat) : Nat :=
  if usable ≤ 4 then minLocal
  else if nPayload ≤ maxLocal then nPayload
  else
    let surplus := minLocal + (nPayload - minLocal) % (usable - 4)
    if surplus ≤ maxLocal then surplus else minLocal

/-- The local payload never exceeds the payload, for any `minLocal ≤ maxLocal`
and a usable size above four. -/
theorem localPayload_le {nPayload minLocal maxLocal usable : Nat}
    (hmm : minLocal ≤ maxLocal) (huse : 4 < usable) :
    localPayload nPayload minLocal maxLocal usable ≤ nPayload := by
  unfold localPayload
  split
  · omega
  · split
    · omega
    · dsimp only
      split
      · have hmod :
            (nPayload - minLocal) % (usable - 4) ≤ nPayload - minLocal :=
          Nat.mod_le _ _
        have hle : minLocal ≤ nPayload := by omega
        have hsum : minLocal + (nPayload - minLocal) = nPayload :=
          Nat.add_sub_of_le hle
        omega
      · omega

/-- The varint part of a cell: the key or payload varints, the cell's computed
size, and the varint extents it read. This is the unchecked arithmetic;
`validateCell` is the only route to an admitted `CellInfo`. The four-byte floor
is applied to the two leaf kinds, where the pinned parse functions clamp
(`src/btree.c:1368,1407`); an interior cell's size already exceeds four. -/
def computeCell (p : Page) (kind : PageKind) (cell maxLocal minLocal : Nat) :
    Except Corrupt CellInfo :=
  match kind with
  | .intKeyInterior =>
      match getVarint p (cell + 4) with
      | none => .error .varintOverflow
      | some (nKey, n1) =>
          .ok { nKey := nKey, payloadOff := cell + 4, nPayload := 0,
                nLocal := 0, nSize := 4 + n1,
                varintReads := [(cell + 4, n1)] }
  | .intKeyLeaf =>
      match getVarint p cell with
      | none => .error .varintOverflow
      | some (nPayload, n1) =>
          match getVarint p (cell + n1) with
          | none => .error .varintOverflow
          | some (nKey, n2) =>
              let nLocal := localPayload nPayload minLocal maxLocal p.usable
              let nSize0 := n1 + n2 + nLocal + (if nPayload ≤ maxLocal then 0 else 4)
              .ok { nKey := nKey, payloadOff := cell + n1, nPayload := nPayload,
                    nLocal := nLocal, nSize := if nSize0 < 4 then 4 else nSize0,
                    varintReads := [(cell, n1), (cell + n1, n2)] }
  | .indexLeaf =>
      match getVarint p cell with
      | none => .error .varintOverflow
      | some (nPayload, n1) =>
          let nLocal := localPayload nPayload minLocal maxLocal p.usable
          let nSize0 := n1 + nLocal + (if nPayload ≤ maxLocal then 0 else 4)
          .ok { nKey := nPayload, payloadOff := cell + n1, nPayload := nPayload,
                nLocal := nLocal, nSize := if nSize0 < 4 then 4 else nSize0,
                varintReads := [(cell, n1)] }
  | .indexInterior =>
      match getVarint p (cell + 4) with
      | none => .error .varintOverflow
      | some (nPayload, n1) =>
          let nLocal := localPayload nPayload minLocal maxLocal p.usable
          let nSize0 := 4 + n1 + nLocal + (if nPayload ≤ maxLocal then 0 else 4)
          .ok { nKey := nPayload, payloadOff := cell + 4 + n1, nPayload := nPayload,
                nLocal := nLocal, nSize := nSize0,
                varintReads := [(cell + 4, n1)] }

/-- The cell-size guard: below 65536, and ends by the usable size. The pinned
`btreeCellSizeCheck` tests only the pointer bounds and `pc+sz>usableSize`
(`src/btree.c:2228,2234`); it has no lower bound on the size. -/
def validateCell (p : Page) (cell : Nat) (info : CellInfo) : Except Corrupt CellInfo :=
  if info.nSize < 65536 then
    if cell + info.nSize ≤ p.usable then .ok info else .error .oversizeCell
  else .error .oversizeCell

/-- Parse one cell by pointer, rejecting before any admitted `CellInfo`. -/
def parseCell (p : Page) (kind : PageKind) (cell maxLocal minLocal : Nat) :
    Except Corrupt CellInfo :=
  match computeCell p kind cell maxLocal minLocal with
  | .error e => .error e
  | .ok info => validateCell p cell info

/-! ## Cell pointers and the cell walk -/

/-- Read `k` cell pointers in page order, starting at index `i`; `none` when
any pointer-array read leaves the page image. -/
def cellPointersFrom (p : Page) (cellOffset : Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some []
  | k + 1, i =>
      match get2byte p (cellOffset + 2 * i) with
      | none => none
      | some ptr =>
          match cellPointersFrom p cellOffset k (i + 1) with
          | none => none
          | some rest => some (ptr :: rest)

/-- The cell pointer array of `nCell` entries. -/
def cellPointers (p : Page) (cellOffset nCell : Nat) : Option (List Nat) :=
  cellPointersFrom p cellOffset nCell 0

/-- Walk the pointer list: every pointer must lie between the end of the
pointer array and `usable - 4` before its cell size is computed. -/
def buildCells (p : Page) (kind : PageKind) (cellOffset nCell maxLocal minLocal : Nat) :
    List Nat → Except Corrupt (List CellExtent)
  | [] => .ok []
  | ptr :: rest =>
      if ptr < cellOffset + 2 * nCell then .error .badCellPointer
      else if p.usable < ptr + 4 then .error .badCellPointer
      else
        match parseCell p kind ptr maxLocal minLocal with
        | .error e => .error e
        | .ok c =>
            match buildCells p kind cellOffset nCell maxLocal minLocal rest with
            | .error e => .error e
            | .ok cs =>
                .ok (CellExtent.mk ptr c.nSize c.varintReads :: cs)

/-- The cell-size check of `btreeCellSizeCheck`: read the pointer array, then
check every pointer's bounds and every cell's size. -/
def checkCells (p : Page) (kind : PageKind) (cellOffset nCell : Nat) :
    Except Corrupt (List CellExtent) :=
  match cellPointers p cellOffset nCell with
  | none => .error .shortRead
  | some ptrs =>
      buildCells p kind cellOffset nCell (kindMaxLocal p.usable kind)
        (kindMinLocal p.usable kind) ptrs

/-! ## The decode pipeline -/

/-- Decode a page: flags, cell count, the pointer-array end, then the cell
walk. `reads` records the two page-header extents, the pointer array, every
admitted cell's extent and each admitted cell's varint extents. -/
def decode (p : Page) : Except Corrupt Decoded :=
  match readByte p 0 with
  | none => .error .shortRead
  | some flagByte =>
      match decodeFlags flagByte.toNat with
      | none => .error .badFlags
      | some kind =>
          match get2byte p 3 with
          | none => .error .shortRead
          | some nCell =>
              if nCell > mxCell p.pageSize then .error .tooManyCells
              else
                let childPtrSize := kindChildPtrSize kind
                let cellOffset := 8 + childPtrSize
                match headerEnd cellOffset nCell p.usable with
                | none => .error .oversizeCell
                | some _ =>
                    match checkCells p kind cellOffset nCell with
                    | .error e => .error e
                    | .ok cells =>
                        .ok { state := { kind := kind, cellOffset := cellOffset,
                                         nCell := nCell, cells := cells },
                              reads := (0, 1) :: (3, 2) ::
                                (cellOffset, 2 * nCell) ::
                                cells.flatMap
                                  (fun c => (c.off, c.size) :: c.varintReads) }

/-! ## The safety property -/

/-- Every extent the admitted decode records — the two page-header reads, the
pointer array, each admitted cell and each admitted cell's varint extents —
lies inside the allocated buffer. -/
def DecodeReadSafe (p : Page) : Prop :=
  ∀ d, decode p = .ok d → ∀ r ∈ d.reads, ReadFitsAlloc p r.1 r.2

/-- Every admitted cell's extent fits the usable area, and the admitted cell
count does not exceed `MX_CELL`. The four-byte floor keeps a leaf cell at least
four bytes, and an admitted interior cell is at least five (FC-7). -/
def AdmissionSafe (p : Page) : Prop :=
  ∀ d, decode p = .ok d →
    (∀ c ∈ d.state.cells, ReadFits c.off c.size p.usable) ∧
    d.state.nCell ≤ mxCell p.pageSize

/-- The universal claim, proved in `Sealean/Sqlite/Btree/SafetyProof.lean` as
`decodeSafetyClaim`: every admitted page is read-safe and admission-safe. The
read half covers the two header extents, the pointer array, each admitted cell
and each admitted cell's varint extents, each against the allocation
`bytes.length`; the admission half stays against `usable`. -/
def DecodeSafetyClaim : Prop := ∀ p : Page, DecodeReadSafe p ∧ AdmissionSafe p

/-! ## Guard and limit lemmas -/

theorem get2byte_fits {p : Page} {off v : Nat}
    (h : get2byte p off = some v) : ReadFits off 2 p.usable := by
  unfold get2byte at h
  by_cases hfit : off + 2 ≤ p.usable
  · exact hfit
  · rw [if_neg hfit] at h
    cases h

theorem get2byte_lt {p : Page} {off v : Nat}
    (h : get2byte p off = some v) : v < 65536 := by
  unfold get2byte at h
  by_cases hfit : off + 2 ≤ p.usable
  · rw [if_pos hfit] at h
    cases h
    have h1 := byteNat_lt p off
    have h2 := byteNat_lt p (off + 1)
    omega
  · rw [if_neg hfit] at h
    cases h

theorem get4byte_fits {p : Page} {off v : Nat}
    (h : get4byte p off = some v) : ReadFits off 4 p.usable := by
  unfold get4byte at h
  by_cases hfit : off + 4 ≤ p.usable
  · exact hfit
  · rw [if_neg hfit] at h
    cases h

theorem get4byte_lt {p : Page} {off v : Nat}
    (h : get4byte p off = some v) : v < 4294967296 := by
  unfold get4byte at h
  by_cases hfit : off + 4 ≤ p.usable
  · rw [if_pos hfit] at h
    cases h
    have h1 := byteNat_lt p off
    have h2 := byteNat_lt p (off + 1)
    have h3 := byteNat_lt p (off + 2)
    have h4 := byteNat_lt p (off + 3)
    omega
  · rw [if_neg hfit] at h
    cases h

theorem getVarintGo_bounds (p : Page) (off : Nat) :
    ∀ (fuel i acc v n : Nat), i ≤ 8 →
      getVarintGo p off fuel i acc = some (v, n) → 1 ≤ n ∧ n ≤ 9 := by
  intro fuel
  induction fuel with
  | zero =>
      intro i acc v n hi h
      simp only [getVarintGo] at h
      cases h
  | succ fuel ih =>
      intro i acc v n hi h
      simp only [getVarintGo] at h
      by_cases hi8 : i = 8
      · rw [if_pos hi8] at h
        cases hr : readByte p (off + 8) with
        | none =>
            simp only [hr] at h
            cases h
        | some b =>
            simp only [hr] at h
            cases h
            omega
      · rw [if_neg hi8] at h
        cases hr : readByte p (off + i) with
        | none =>
            simp only [hr] at h
            cases h
        | some b =>
            simp only [hr] at h
            by_cases hlt : b.toNat < 128
            · rw [if_pos hlt] at h
              cases h
              omega
            · rw [if_neg hlt] at h
              exact ih (i + 1) (acc * 128 + (b.toNat % 128)) v n (by omega) h

theorem getVarint_fits {p : Page} {off v n : Nat}
    (h : getVarint p off = some (v, n)) :
    off + n ≤ p.bytes.length ∧ 1 ≤ n ∧ n ≤ 9 := by
  unfold getVarint at h
  cases hg : getVarintGo p off 9 0 0 with
  | none =>
      simp only [hg] at h
      cases h
  | some pv =>
      obtain ⟨v0, n0⟩ := pv
      simp only [hg] at h
      have hb := getVarintGo_bounds p off 9 0 0 v0 n0 (by decide) hg
      by_cases hfit : off + n0 ≤ p.bytes.length
      · rw [if_pos hfit] at h
        cases h
        exact ⟨hfit, hb⟩
      · rw [if_neg hfit] at h
        cases h

theorem getVarint32_fits {p : Page} {off v n : Nat}
    (h : getVarint32 p off = some (v, n)) :
    off + n ≤ p.bytes.length ∧ 1 ≤ n ∧ n ≤ 9 ∧ v < 4294967296 := by
  unfold getVarint32 at h
  cases hg : getVarint p off with
  | none =>
      simp only [hg] at h
      cases h
  | some pv =>
      obtain ⟨v0, n0⟩ := pv
      simp only [hg] at h
      have hb := getVarint_fits hg
      cases h
      refine ⟨hb.1, hb.2.1, hb.2.2, ?_⟩
      have hlt : ∀ a : Nat, (if a < 4294967296 then a else 4294967295) < 4294967296 := by
        intro a
        by_cases ha : a < 4294967296
        · simp [ha]
        · simp [ha]
      exact hlt _

theorem decodeFlags_some_iff (b : Nat) :
    (∃ k, decodeFlags b = some k) ↔ b = 2 ∨ b = 5 ∨ b = 10 ∨ b = 13 := by
  unfold decodeFlags
  constructor
  · intro h
    by_cases h2 : b = 2
    · exact Or.inl h2
    · rw [if_neg h2] at h
      by_cases h5 : b = 5
      · exact Or.inr (Or.inl h5)
      · rw [if_neg h5] at h
        by_cases h10 : b = 10
        · exact Or.inr (Or.inr (Or.inl h10))
        · rw [if_neg h10] at h
          by_cases h13 : b = 13
          · exact Or.inr (Or.inr (Or.inr h13))
          · rw [if_neg h13] at h
            rcases h with ⟨k, hk⟩
            cases hk
  · intro h
    rcases h with h2 | h5 | h10 | h13
    · subst h2
      exact ⟨.indexInterior, by simp⟩
    · subst h5
      exact ⟨.intKeyInterior, by simp⟩
    · subst h10
      exact ⟨.indexLeaf, by simp⟩
    · subst h13
      exact ⟨.intKeyLeaf, by simp⟩

theorem headerEnd_some {cellOffset nCell usable e : Nat}
    (h : headerEnd cellOffset nCell usable = some e) :
    e = cellOffset + 2 * nCell ∧ e ≤ usable := by
  unfold headerEnd at h
  cases hk : sizeTMulChecked 2 nCell with
  | none =>
      simp only [hk] at h
      cases h
  | some k =>
      simp only [hk] at h
      by_cases hfit : cellOffset + k ≤ usable
      · rw [if_pos hfit] at h
        cases h
        have hk' : k = 2 * nCell := (sizeTMulChecked_sound hk).1
        constructor <;> omega
      · rw [if_neg hfit] at h
        cases h

theorem two_nCell_checked {pageSize nCell : Nat} (hpage : pageSize ≤ 65536)
    (h : nCell ≤ mxCell pageSize) :
    sizeTMulChecked 2 nCell = some (2 * nCell) := by
  apply sizeTMulChecked_some
  unfold mxCell at h
  have h6 : nCell * 6 ≤ pageSize - 8 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mp h
  omega

theorem validateCell_ok {p : Page} {cell : Nat} {info c : CellInfo}
    (h : validateCell p cell info = .ok c) :
    c = info ∧ info.nSize < 65536 ∧ cell + info.nSize ≤ p.usable := by
  unfold validateCell at h
  by_cases hbig : info.nSize < 65536
  · rw [if_pos hbig] at h
    by_cases hfit : cell + info.nSize ≤ p.usable
    · rw [if_pos hfit] at h
      cases h
      exact ⟨rfl, hbig, hfit⟩
    · rw [if_neg hfit] at h
      cases h
  · rw [if_neg hbig] at h
    cases h

theorem parseCell_ok {p : Page} {kind : PageKind} {cell maxLocal minLocal : Nat}
    {c : CellInfo} (h : parseCell p kind cell maxLocal minLocal = .ok c) :
    ∃ info, computeCell p kind cell maxLocal minLocal = .ok info ∧
      validateCell p cell info = .ok c := by
  unfold parseCell at h
  cases hc : computeCell p kind cell maxLocal minLocal with
  | error e =>
      simp only [hc] at h
      cases h
  | ok info =>
      simp only [hc] at h
      exact ⟨info, rfl, h⟩

theorem parseCell_nSize_lt {p : Page} {kind : PageKind} {cell maxLocal minLocal : Nat}
    {c : CellInfo} (h : parseCell p kind cell maxLocal minLocal = .ok c) :
    c.nSize < 65536 := by
  obtain ⟨info, _, hv⟩ := parseCell_ok h
  obtain ⟨hceq, hlt, _⟩ := validateCell_ok hv
  rw [hceq]
  exact hlt

theorem parseCell_admission {p : Page} {kind : PageKind} {cell maxLocal minLocal : Nat}
    {c : CellInfo} (h : parseCell p kind cell maxLocal minLocal = .ok c) :
    ReadFits cell c.nSize p.usable := by
  obtain ⟨info, _, hv⟩ := parseCell_ok h
  obtain ⟨hceq, _, hfit⟩ := validateCell_ok hv
  rw [hceq]
  exact hfit

/-- A parsed cell's local payload never exceeds its payload. -/
theorem parseCell_local_le_payload {p : Page} {kind : PageKind}
    {cell maxLocal minLocal : Nat} {c : CellInfo}
    (hminmax : minLocal ≤ maxLocal)
    (h : parseCell p kind cell maxLocal minLocal = .ok c) :
    c.nLocal ≤ c.nPayload := by
  obtain ⟨info, hcomp, hv⟩ := parseCell_ok h
  obtain ⟨hceq, _, _⟩ := validateCell_ok hv
  rw [hceq]
  have huse : 4 < p.usable := by
    have h := p.hminUse
    omega
  cases kind
  · simp only [computeCell] at hcomp
    cases h1 : getVarint p cell with
    | none =>
        simp only [h1] at hcomp
        cases hcomp
    | some pv =>
        obtain ⟨nPayload, n1⟩ := pv
        simp only [h1] at hcomp
        cases h2 : getVarint p (cell + n1) with
        | none =>
            simp only [h2] at hcomp
            cases hcomp
        | some pv2 =>
            obtain ⟨nKey, n2⟩ := pv2
            simp only [h2] at hcomp
            cases hcomp
            exact localPayload_le hminmax huse
  · simp only [computeCell] at hcomp
    cases h1 : getVarint p (cell + 4) with
    | none =>
        simp only [h1] at hcomp
        cases hcomp
    | some pv =>
        obtain ⟨nKey, n1⟩ := pv
        simp only [h1] at hcomp
        cases hcomp
        exact Nat.zero_le _
  · simp only [computeCell] at hcomp
    cases h1 : getVarint p cell with
    | none =>
        simp only [h1] at hcomp
        cases hcomp
    | some pv =>
        obtain ⟨nPayload, n1⟩ := pv
        simp only [h1] at hcomp
        cases hcomp
        exact localPayload_le hminmax huse
  · simp only [computeCell] at hcomp
    cases h1 : getVarint p (cell + 4) with
    | none =>
        simp only [h1] at hcomp
        cases hcomp
    | some pv =>
        obtain ⟨nPayload, n1⟩ := pv
        simp only [h1] at hcomp
        cases hcomp
        exact localPayload_le hminmax huse

theorem buildCells_admission_aux (p : Page) (kind : PageKind)
    (cellOffset nCell maxLocal minLocal : Nat) :
    ∀ (ptrs : List Nat) (cells : List CellExtent),
      buildCells p kind cellOffset nCell maxLocal minLocal ptrs = .ok cells →
      ∀ c ∈ cells, ReadFits c.off c.size p.usable := by
  intro ptrs
  induction ptrs with
  | nil =>
      intro cells h c hc
      simp only [buildCells] at h
      cases h
      cases hc
  | cons ptr rest ih =>
      intro cells h c hc
      simp only [buildCells] at h
      by_cases hlo : ptr < cellOffset + 2 * nCell
      · rw [if_pos hlo] at h
        cases h
      · rw [if_neg hlo] at h
        by_cases hhi : p.usable < ptr + 4
        · rw [if_pos hhi] at h
          cases h
        · rw [if_neg hhi] at h
          cases hp : parseCell p kind ptr maxLocal minLocal with
          | error e =>
              simp only [hp] at h
              cases h
          | ok info =>
              simp only [hp] at h
              cases hb : buildCells p kind cellOffset nCell maxLocal minLocal rest with
              | error e =>
                  simp only [hb] at h
                  cases h
              | ok cs =>
                  simp only [hb] at h
                  cases h
                  rcases List.mem_cons.mp hc with rfl | hmem
                  · exact parseCell_admission hp
                  · exact ih cs hb c hmem

theorem buildCells_admission {p : Page} {kind : PageKind}
    {cellOffset nCell maxLocal minLocal : Nat} {ptrs : List Nat} {cells : List CellExtent}
    (h : buildCells p kind cellOffset nCell maxLocal minLocal ptrs = .ok cells) :
    ∀ c ∈ cells, ReadFits c.off c.size p.usable :=
  buildCells_admission_aux p kind cellOffset nCell maxLocal minLocal ptrs cells h

theorem checkCells_admission {p : Page} {kind : PageKind} {cellOffset nCell : Nat}
    {cells : List CellExtent} (h : checkCells p kind cellOffset nCell = .ok cells) :
    ∀ c ∈ cells, ReadFits c.off c.size p.usable := by
  unfold checkCells at h
  cases hp : cellPointers p cellOffset nCell with
  | none =>
      simp only [hp] at h
      cases h
  | some ptrs =>
      simp only [hp] at h
      exact buildCells_admission h

/-- Every varint extent `computeCell` records lies inside the allocation. -/
theorem computeCell_varints_fit {p : Page} {kind : PageKind}
    {cell maxLocal minLocal : Nat} {info : CellInfo}
    (h : computeCell p kind cell maxLocal minLocal = .ok info) :
    ∀ r ∈ info.varintReads, ReadFitsAlloc p r.1 r.2 := by
  intro r hr
  cases kind
  · simp only [computeCell] at h
    cases h1 : getVarint p cell with
    | none =>
        simp only [h1] at h
        cases h
    | some pv =>
        obtain ⟨nPayload, n1⟩ := pv
        simp only [h1] at h
        cases h2 : getVarint p (cell + n1) with
        | none =>
            simp only [h2] at h
            cases h
        | some pv2 =>
            obtain ⟨nKey, n2⟩ := pv2
            simp only [h2] at h
            cases h
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
            rcases hr with rfl | rfl
            · exact (getVarint_fits h1).1
            · exact (getVarint_fits h2).1
  · simp only [computeCell] at h
    cases h1 : getVarint p (cell + 4) with
    | none =>
        simp only [h1] at h
        cases h
    | some pv =>
        obtain ⟨nKey, n1⟩ := pv
        simp only [h1] at h
        cases h
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl
        exact (getVarint_fits h1).1
  · simp only [computeCell] at h
    cases h1 : getVarint p cell with
    | none =>
        simp only [h1] at h
        cases h
    | some pv =>
        obtain ⟨nPayload, n1⟩ := pv
        simp only [h1] at h
        cases h
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl
        exact (getVarint_fits h1).1
  · simp only [computeCell] at h
    cases h1 : getVarint p (cell + 4) with
    | none =>
        simp only [h1] at h
        cases h
    | some pv =>
        obtain ⟨nPayload, n1⟩ := pv
        simp only [h1] at h
        cases h
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl
        exact (getVarint_fits h1).1

/-- Every varint extent an admitted cell parse records lies inside the
allocation. -/
theorem parseCell_varints_fit {p : Page} {kind : PageKind}
    {cell maxLocal minLocal : Nat} {c : CellInfo}
    (h : parseCell p kind cell maxLocal minLocal = .ok c) :
    ∀ r ∈ c.varintReads, ReadFitsAlloc p r.1 r.2 := by
  obtain ⟨info, hcomp, hv⟩ := parseCell_ok h
  obtain ⟨hceq, _, _⟩ := validateCell_ok hv
  rw [hceq]
  exact computeCell_varints_fit hcomp

theorem buildCells_varints_fit_aux (p : Page) (kind : PageKind)
    (cellOffset nCell maxLocal minLocal : Nat) :
    ∀ (ptrs : List Nat) (cells : List CellExtent),
      buildCells p kind cellOffset nCell maxLocal minLocal ptrs = .ok cells →
      ∀ c ∈ cells, ∀ r ∈ c.varintReads, ReadFitsAlloc p r.1 r.2 := by
  intro ptrs
  induction ptrs with
  | nil =>
      intro cells h c hc
      simp only [buildCells] at h
      cases h
      cases hc
  | cons ptr rest ih =>
      intro cells h c hc
      simp only [buildCells] at h
      by_cases hlo : ptr < cellOffset + 2 * nCell
      · rw [if_pos hlo] at h
        cases h
      · rw [if_neg hlo] at h
        by_cases hhi : p.usable < ptr + 4
        · rw [if_pos hhi] at h
          cases h
        · rw [if_neg hhi] at h
          cases hp : parseCell p kind ptr maxLocal minLocal with
          | error e =>
              simp only [hp] at h
              cases h
          | ok info =>
              simp only [hp] at h
              cases hb : buildCells p kind cellOffset nCell maxLocal minLocal rest with
              | error e =>
                  simp only [hb] at h
                  cases h
              | ok cs =>
                  simp only [hb] at h
                  cases h
                  rcases List.mem_cons.mp hc with rfl | hmem
                  · exact parseCell_varints_fit hp
                  · exact ih cs hb c hmem

/-- Every varint extent the admitted cell walk records lies inside the
allocation. -/
theorem buildCells_varints_fit {p : Page} {kind : PageKind}
    {cellOffset nCell maxLocal minLocal : Nat} {ptrs : List Nat}
    {cells : List CellExtent}
    (h : buildCells p kind cellOffset nCell maxLocal minLocal ptrs = .ok cells) :
    ∀ c ∈ cells, ∀ r ∈ c.varintReads, ReadFitsAlloc p r.1 r.2 :=
  buildCells_varints_fit_aux p kind cellOffset nCell maxLocal minLocal ptrs cells h

/-- Every varint extent the admitted cell-size check records lies inside the
allocation. -/
theorem checkCells_varints_fit {p : Page} {kind : PageKind} {cellOffset nCell : Nat}
    {cells : List CellExtent} (h : checkCells p kind cellOffset nCell = .ok cells) :
    ∀ c ∈ cells, ∀ r ∈ c.varintReads, ReadFitsAlloc p r.1 r.2 := by
  unfold checkCells at h
  cases hp : cellPointers p cellOffset nCell with
  | none =>
      simp only [hp] at h
      cases h
  | some ptrs =>
      simp only [hp] at h
      exact buildCells_varints_fit h

theorem checkCells_rejects_bad_first_pointer {p : Page} {kind : PageKind}
    {cellOffset nCell ptr : Nat} {rest : List Nat}
    (hptr : cellPointers p cellOffset nCell = some (ptr :: rest))
    (hbad : ptr < cellOffset + 2 * nCell ∨ p.usable < ptr + 4) :
    checkCells p kind cellOffset nCell = .error .badCellPointer := by
  unfold checkCells
  rw [hptr]
  by_cases hlo : ptr < cellOffset + 2 * nCell
  · simp [buildCells, hlo]
  · have hhi : p.usable < ptr + 4 := by
      rcases hbad with h | h
      · exact absurd h hlo
      · exact h
    simp [buildCells, hlo, hhi]

/-- The 16-bit truncation the page-size arithmetic uses. -/
def truncU16 (n : Nat) : Nat := n % 65536

theorem truncU16_eq_iff (n : Nat) : truncU16 n = n ↔ n < 65536 := by
  unfold truncU16
  constructor
  · intro h
    have hlt : n % 65536 < 65536 := Nat.mod_lt n (by decide : 0 < 65536)
    omega
  · intro h
    exact Nat.mod_eq_of_lt h

theorem readExtents_within_page {block base usable : Nat} {reads : List (Nat × Nat)}
    (h : ∀ r ∈ reads, base ≤ r.1 ∧ r.1 + r.2 ≤ base + usable) :
    ∀ r ∈ reads, ∀ l : Loc,
      l ∈ (⟨block, r.1, r.2, usable⟩ : WriteExtent).footprint →
        l ∈ Footprint.range block base usable := by
  intro r hr l hl
  have hw : WritesWithin block base usable
      (reads.map (fun r => (⟨block, r.1, r.2, usable⟩ : WriteExtent))) := by
    intro w hwmem
    rcases List.mem_map.mp hwmem with ⟨r', hr', rfl⟩
    exact ⟨rfl, (h r' hr').1, (h r' hr').2⟩
  exact writes_within_capacity hw _ (List.mem_map.mpr ⟨r, hr, rfl⟩) l hl

/-! ## The truncation shape -/

theorem truncation_witness : truncU16 70000 = 4464 := by decide

/-! ## Concrete pages and witnesses -/

/-- A zero-filled page image of `n` bytes. -/
def blankPage (n : Nat) : List UInt8 := List.replicate n (0 : UInt8)

/-- Replace the byte at `i` with `v`; a no-op past the end. -/
def setAt : List UInt8 → Nat → UInt8 → List UInt8
  | [], _, _ => []
  | _ :: rest, 0, v => v :: rest
  | b :: rest, i + 1, v => b :: setAt rest i v

theorem setAt_length (bs : List UInt8) (i : Nat) (v : UInt8) :
    (setAt bs i v).length = bs.length := by
  induction bs generalizing i with
  | nil => cases i <;> rfl
  | cons b rest ih =>
      cases i with
      | zero => rfl
      | succ j => simp [setAt, ih]

/-- Apply a list of `(offset, byte)` writes in order. -/
def putAll (bs : List UInt8) : List (Nat × UInt8) → List UInt8
  | [] => bs
  | e :: rest => putAll (setAt bs e.1 e.2) rest

theorem putAll_length (bs : List UInt8) (es : List (Nat × UInt8)) :
    (putAll bs es).length = bs.length := by
  induction es generalizing bs with
  | nil => rfl
  | cons e rest ih => simp only [putAll, ih, setAt_length]

/-- A 512-byte page image inside a buffer of `512 + slack` bytes, with the
listed bytes written. `slack` is the pager's overrun allocation after the page
image. -/
def mkPage512Slack (slack : Nat) (es : List (Nat × UInt8)) : Page :=
  { bytes := putAll (blankPage (512 + slack)) es
    pageSize := 512
    usable := 512
    slack := slack
    hmin := by decide
    hmax := by decide
    hminUse := by decide
    huse := by decide
    hlen := by
      rw [putAll_length]
      show 512 + slack ≤ (List.replicate (512 + slack) (0 : UInt8)).length
      simp }

/-- A 512-byte page with the listed bytes written and no overrun allocation. -/
def mkPage512 (es : List (Nat × UInt8)) : Page := mkPage512Slack 0 es

/-- A 512-byte leaf-table page with one four-byte cell at 504: flag `0x0D`,
one cell, pointer 504, payload length 2, key 0, two payload bytes. -/
def goodPage : Page :=
  mkPage512 [(0, 13), (4, 1), (8, 1), (9, 248), (504, 2)]

/-- The same shape with an unadmitted flag byte `0xF0`. -/
def badFlagPage : Page := mkPage512 [(0, 240)]

/-- A leaf-table page whose first cell pointer is below the pointer array. -/
def badPointerPage : Page :=
  mkPage512 [(0, 13), (4, 1), (8, 0), (9, 4)]

/-- A leaf-table page whose cell at 504 has a 127-byte payload and no room. -/
def oversizePage : Page :=
  mkPage512 [(0, 13), (4, 1), (8, 1), (9, 248), (504, 127), (505, 0)]

/-- The decoded shape of `goodPage`. -/
def goodDecoded : Decoded :=
  { state := { kind := .intKeyLeaf, cellOffset := 8, nCell := 1,
               cells := [{ off := 504, size := 4,
                           varintReads := [(504, 1), (505, 1)] }] },
    reads := [(0, 1), (3, 2), (8, 2), (504, 4), (504, 1), (505, 1)] }

theorem goodPage_admitted : ∃ d, decode goodPage = .ok d :=
  ⟨goodDecoded, by rfl⟩

theorem badFlagPage_rejected : decode badFlagPage = .error .badFlags := by rfl

theorem badPointerPage_rejected : decode badPointerPage = .error .badCellPointer := by
  rfl

theorem oversizePage_rejected : decode oversizePage = .error .oversizeCell := by rfl

end Sealean.Sqlite.Btree
