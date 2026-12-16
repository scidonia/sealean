/-
Allocation, reallocation and ownership contracts for `newuidmap`.

The pinned C helpers `calloc_T`, `xmalloc_T`, `free` and `reallocf_T` are bound
to the abstract heap of `Sealean.Semantics.Alloc` as extern kernels with named
pre- and postconditions, plus the representation facts a consumer needs: the
`struct map_range` layout and its checked extent, the initialized-region
predicate that makes a `.u64` field load fault-free, and the initialized-prefix
invariant of the output buffer.

`calloc` allocates a fresh zeroed array; refusing returns the null pointer and
leaves the heap unchanged. `xmalloc` allocates a fresh undefined writable block
on the normal path, and its failure is a named non-return predicate because the
semantics has no exit state. `free` consumes a live base pointer, preserves
unrelated allocations, and treats null as a no-op. `reallocf` moves the common
prefix to a fresh block, invalidates every old alias, and releases the original
on failure; it is an environment contract, since no `newuidmap` execution
reaches it.
-/

import Sealean.Semantics.Alloc
import Sealean.Newuidmap.Policy
import Init.Omega
import Init.Data.List.Lemmas

namespace Sealean

/-! ## Encoding lemmas -/

namespace Chunk

/-- A chunk's integer encoding has the chunk's size. -/
theorem encodeInt_length (c : Chunk) (x : Int) : (encodeInt c x).length = c.size := by
  simp [encodeInt]

/-- Every cell of an integer encoding is a concrete byte. -/
theorem encodeInt_all_bytes (c : Chunk) (x : Int) :
    ∀ y ∈ encodeInt c x, ∃ b : UInt8, y = .byte b := by
  intro y hy
  simp only [encodeInt, List.mem_map, List.mem_range] at hy
  obtain ⟨i, -, rfl⟩ := hy
  exact ⟨_, rfl⟩

/-- The `u64` encoding of an integer is a list of concrete bytes. -/
theorem encode_u64_int_bytes (x : Int) :
    ∀ y ∈ encode .u64 (.int x), ∃ b : UInt8, y = .byte b := by
  simpa [encode] using encodeInt_all_bytes .u64 x

end Chunk

/-! ## Allocation contents -/

namespace Alloc

/-- A zero-initialized allocation of `size` bytes: every in-extent byte is a
concrete zero and every byte is writable. `calloc`'s storage; `Alloc.fresh` is
its uninitialized twin. -/
def zeroed (size : Nat) : Alloc where
  size := size
  data := fun _ => .byte 0
  writable := fun _ => true

/-- Every byte of `[0, len)` is a concrete zero byte. -/
def Zeroed (blk : Alloc) (len : Nat) : Prop :=
  ∀ i : Nat, i < len → blk.data i = .byte 0

/-- Every byte of `[off, off + len)` is a concrete byte. This is the
initialized-region predicate: exactly what a `.u64` load needs, and what a
writer's window needs. It excludes `.undef` and pointer fragments. -/
def Initialized (blk : Alloc) (off len : Nat) : Prop :=
  ∀ i : Nat, i < len → ∃ u : UInt8, blk.data (off + i) = .byte u

/-- `Zeroed` implies `Initialized`. -/
theorem zeroed_initialized {blk : Alloc} {len : Nat} (h : blk.Zeroed len) :
    blk.Initialized 0 len := by
  intro i hi
  exact ⟨0, by simpa using h i hi⟩

/-- The first `size` bytes of `src`, `.undef` beyond, wholly writable:
`realloc`'s new storage. `prefixOf (Alloc.fresh 0) size` is wholly undefined,
which unifies "null input" with "empty common prefix". -/
def prefixOf (src : Alloc) (size : Nat) : Alloc where
  size := size
  data := fun j => if j < size ∧ j < src.size then src.data j else .undef
  writable := fun _ => true

/-- A prefix allocation's size is the requested size. -/
theorem prefixOf_size (src : Alloc) (size : Nat) : (prefixOf src size).size = size := rfl

/-- A prefix allocation copies an in-range source byte. -/
theorem prefixOf_data_lt {src : Alloc} {size j : Nat} (hj : j < size) (hjs : j < src.size) :
    (prefixOf src size).data j = src.data j := by
  simp [prefixOf, hj, hjs]

/-- A prefix allocation is undefined beyond the requested size. -/
theorem prefixOf_data_ge {src : Alloc} {size j : Nat} (hj : size ≤ j) :
    (prefixOf src size).data j = .undef := by
  simp [prefixOf, Nat.not_lt.mpr hj]

/-- A prefix allocation is undefined beyond the source's extent. -/
theorem prefixOf_data_src_le {src : Alloc} {size j : Nat} (hj : src.size ≤ j) :
    (prefixOf src size).data j = .undef := by
  simp [prefixOf, Nat.not_lt.mpr hj]

/-- Write `bs` at `off`; every other byte is unchanged, and the size and
writability are unchanged. -/
def writeBytes (blk : Alloc) (off : Nat) (bs : List UInt8) : Alloc where
  size := blk.size
  data := fun j =>
    if off ≤ j ∧ j < off + bs.length then .byte (bs.getD (j - off) 0)
    else blk.data j
  writable := blk.writable

/-- A byte write leaves the allocation's size unchanged. -/
theorem writeBytes_size (blk : Alloc) (off : Nat) (bs : List UInt8) :
    (blk.writeBytes off bs).size = blk.size := rfl

/-- A byte list of concrete bytes gives a concrete byte at every written
position. -/
theorem writeRange_bytes (blk : Alloc) (off : Nat) (vals : List MemVal)
    (hvals : ∀ y ∈ vals, ∃ b : UInt8, y = .byte b) :
    ∀ j : Nat, off ≤ j → j < off + vals.length →
      ∃ b : UInt8, (blk.writeRange off vals).data j = .byte b := by
  intro j h1 h2
  have hmem : off ≤ j ∧ j < off + vals.length := ⟨h1, h2⟩
  have hidx : j - off < vals.length := by omega
  have hget : vals.getD (j - off) (blk.data j) = vals[j - off]'hidx := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
  have hd : (blk.writeRange off vals).data j = vals.getD (j - off) (blk.data j) := by
    unfold writeRange
    simp [hmem]
  rw [hd, hget]
  exact hvals _ (List.getElem_mem hidx)

/-- Writing concrete bytes over an initialized region keeps it initialized on
the same extent. -/
theorem writeRange_initialized {blk : Alloc} {len : Nat} (h : blk.Initialized 0 len)
    {off : Nat} {vals : List MemVal} (hvals : ∀ y ∈ vals, ∃ u : UInt8, y = .byte u) :
    (blk.writeRange off vals).Initialized 0 len := by
  intro i hi
  by_cases hin : off ≤ i ∧ i < off + vals.length
  · obtain ⟨u, hu⟩ := writeRange_bytes blk off vals hvals i hin.1 hin.2
    exact ⟨u, by simpa using hu⟩
  · have hd : (blk.writeRange off vals).data i = blk.data i := by
      unfold writeRange
      simp [hin]
    simpa [hd] using h i hi

/-- The cellwise form of `Initialized`. -/
theorem initialized_of_cells {blk : Alloc} {off len : Nat}
    (h : ∀ i : Nat, i < len → ∃ u : UInt8, blk.data (off + i) = .byte u) :
    blk.Initialized off len := h

/-- A successful byte write on an initialized prefix extends the initialized
prefix by exactly the written length. -/
theorem writeBytes_bytes {blk : Alloc} {len : Nat} (h : blk.Initialized 0 len)
    {bs : List UInt8} :
    (blk.writeBytes len bs).Initialized 0 (len + bs.length) := by
  intro i hi
  by_cases hin : len ≤ i ∧ i < len + bs.length
  · refine ⟨bs.getD (i - len) 0, ?_⟩
    have hmem : len ≤ i ∧ i < len + bs.length := by omega
    have hd : (blk.writeBytes len bs).data i = .byte (bs.getD (i - len) 0) := by
      simp only [writeBytes]
      rw [if_pos hmem]
    simpa using hd
  · have hi' : i < len := by omega
    have hd : (blk.writeBytes len bs).data i = blk.data i := by
      simp only [writeBytes]
      rw [if_neg hin]
    simpa [hd] using h i hi'

end Alloc

/-! ## Heap operations -/

namespace Mem

/-- Allocate `size` fresh, zeroed, writable bytes. The new block is `m.next`. -/
def allocZeroed (m : Mem) (size : Nat) : Mem × Block :=
  let b := m.next
  ({ blocks := fun x => if x = b then some (Alloc.zeroed size) else m.blocks x,
     next := b + 1 }, b)

/-- Allocate `size` bytes holding `src`'s first `size` bytes, `.undef` beyond,
writable. The new block is `m.next`. -/
def allocPrefix (m : Mem) (src : Alloc) (size : Nat) : Mem × Block :=
  let b := m.next
  ({ blocks := fun x => if x = b then some (Alloc.prefixOf src size) else m.blocks x,
     next := b + 1 }, b)

/-- Release `b`, or nothing when `b` is the null block: the C `free` semantics
with null as a no-op. -/
def releaseBlock (m : Mem) (b : Block) : Mem :=
  if b = 0 then m else Mem.free m b

/-- The moving reallocation: allocate the new block, then release the old one. -/
def reallocTo (m : Mem) (b : Block) (src : Alloc) (size : Nat) : Mem × Block :=
  let p := Mem.allocPrefix m src size
  (Mem.releaseBlock p.1 b, p.2)

/-- A prefix allocation advances the next identity. -/
theorem allocPrefix_next (m : Mem) (src : Alloc) (size : Nat) :
    (Mem.allocPrefix m src size).1.next = m.next + 1 := by
  simp [Mem.allocPrefix]

/-- A prefix allocation's block identity is the old next identity. -/
theorem allocPrefix_block (m : Mem) (src : Alloc) (size : Nat) :
    (Mem.allocPrefix m src size).2 = m.next := rfl

/-- A prefix allocation installs its block at the next identity. -/
theorem allocPrefix_blocks_self (m : Mem) (src : Alloc) (size : Nat) :
    (Mem.allocPrefix m src size).1.blocks m.next = some (Alloc.prefixOf src size) := by
  simp [Mem.allocPrefix]

/-- A prefix allocation leaves every other block unchanged. -/
theorem allocPrefix_blocks_other {m : Mem} {src : Alloc} {size : Nat} {x : Block}
    (hx : x ≠ m.next) :
    (Mem.allocPrefix m src size).1.blocks x = m.blocks x := by
  simp [Mem.allocPrefix, hx]

/-- `releaseBlock` on the null block is the identity. -/
theorem releaseBlock_zero (m : Mem) : Mem.releaseBlock m 0 = m := by
  simp [Mem.releaseBlock]

/-- `releaseBlock` on a non-null block is `free`. -/
theorem releaseBlock_ne {m : Mem} {b : Block} (hb : b ≠ 0) :
    Mem.releaseBlock m b = Mem.free m b := by
  simp [Mem.releaseBlock, hb]

/-- `releaseBlock` keeps the next identity. -/
theorem releaseBlock_next (m : Mem) (b : Block) :
    (Mem.releaseBlock m b).next = m.next := by
  unfold Mem.releaseBlock
  split
  · rfl
  · simp [Mem.free]

/-- `releaseBlock` kills a non-null block. -/
theorem releaseBlock_blocks_self {m : Mem} {b : Block} (hb : b ≠ 0) :
    (Mem.releaseBlock m b).blocks b = none := by
  rw [releaseBlock_ne hb]
  simp [Mem.free]

/-- `releaseBlock` leaves every other block unchanged. -/
theorem releaseBlock_blocks_other {m : Mem} {b x : Block} (hx : x ≠ b) :
    (Mem.releaseBlock m b).blocks x = m.blocks x := by
  unfold Mem.releaseBlock
  split
  · rfl
  · simp [Mem.free, hx]

/-- The moved reallocation advances the next identity. -/
theorem reallocTo_next (m : Mem) (b : Block) (src : Alloc) (size : Nat) :
    (Mem.reallocTo m b src size).1.next = m.next + 1 := by
  show (Mem.releaseBlock (Mem.allocPrefix m src size).1 b).next = m.next + 1
  rw [releaseBlock_next, allocPrefix_next]

/-- The moved reallocation's new block is the prefix allocation. -/
theorem reallocTo_blocks_new {m : Mem} {b : Block} {src : Alloc} {size : Nat}
    (hne : b ≠ m.next) :
    (Mem.reallocTo m b src size).1.blocks m.next = some (Alloc.prefixOf src size) := by
  show (Mem.releaseBlock (Mem.allocPrefix m src size).1 b).blocks m.next
      = some (Alloc.prefixOf src size)
  rw [releaseBlock_blocks_other (hx := fun h => hne h.symm)]
  exact allocPrefix_blocks_self m src size

/-- The moved reallocation of the null block keeps the new block. -/
theorem reallocTo_blocks_new_null (m : Mem) (src : Alloc) (size : Nat) :
    (Mem.reallocTo m 0 src size).1.blocks m.next = some (Alloc.prefixOf src size) := by
  show (Mem.releaseBlock (Mem.allocPrefix m src size).1 0).blocks m.next
      = some (Alloc.prefixOf src size)
  rw [releaseBlock_zero]
  exact allocPrefix_blocks_self m src size

/-- The moved reallocation leaves every other block unchanged. -/
theorem reallocTo_blocks_other {m : Mem} {b x : Block} {src : Alloc} {size : Nat}
    (hx1 : x ≠ m.next) (hx2 : x ≠ b) :
    (Mem.reallocTo m b src size).1.blocks x = m.blocks x := by
  show (Mem.releaseBlock (Mem.allocPrefix m src size).1 b).blocks x = m.blocks x
  rw [releaseBlock_blocks_other hx2]
  exact allocPrefix_blocks_other hx1

/-- The moved reallocation's new block has the prefix's bytes. -/
theorem reallocTo_cell_new {m : Mem} {b : Block} {src : Alloc} {size o : Nat}
    (hne : b ≠ m.next) (ho : o < size) :
    (Mem.reallocTo m b src size).1.cell? m.next o
      = some ((Alloc.prefixOf src size).data o) := by
  simp [Mem.cell?, reallocTo_blocks_new hne, Alloc.prefixOf, ho]

/-- The live-block form of `Alloc.Initialized`, including the extent bound, so
a consumer gets the bound and the bytes from one hypothesis. -/
def InitializedRange (m : Mem) (b : Block) (off len : Nat) : Prop :=
  ∃ blk : Alloc, m.blocks b = some blk ∧ off + len ≤ blk.size ∧ blk.Initialized off len

/-- The byte write on a live block: in bounds and writable; single-byte writes
need no alignment. -/
def writeBytes (m : Mem) (b : Block) (off : Nat) (bs : List UInt8) : Except Fault Mem :=
  match m.blocks b with
  | none => .error .invalidPointer
  | some blk =>
      if off + bs.length > blk.size then .error .outOfBounds
      else if !blk.canWrite off bs.length then .error .readOnly
      else .ok { m with
                   blocks := fun x =>
                     if x = b then some (blk.writeBytes off bs) else m.blocks x }

/-- The cellwise form of `InitializedRange`. -/
theorem initializedRange_of_cells {m : Mem} {b : Block} {blk : Alloc} {off len : Nat}
    (hblk : m.blocks b = some blk) (hsize : off + len ≤ blk.size)
    (hcells : ∀ i : Nat, i < len → ∃ u : UInt8, m.cell? b (off + i) = some (.byte u)) :
    Mem.InitializedRange m b off len := by
  refine ⟨blk, hblk, hsize, ?_⟩
  intro i hi
  obtain ⟨u, hu⟩ := hcells i hi
  have hlt : off + i < blk.size := by omega
  have hcell : m.cell? b (off + i) = some (blk.data (off + i)) := by
    simp [Mem.cell?, hblk, hlt]
  rw [hcell] at hu
  exact ⟨u, by simpa using hu⟩

/-- An `InitializedRange` hypothesis and a live block give the extent bound. -/
theorem initializedRange_size_le {m : Mem} {b : Block} {off len : Nat}
    (h : Mem.InitializedRange m b off len) {blk : Alloc} (hblk : m.blocks b = some blk) :
    off + len ≤ blk.size := by
  obtain ⟨blk', hblk', hle, -⟩ := h
  rw [hblk] at hblk'
  cases hblk'
  exact hle

/-- A successful `.u64` store of an integer writes the block's byte range. -/
theorem store_u64_bytes {m m' : Mem} {b : Block} {blk : Alloc} {o : Offset} {x : Int}
    (hblk : m.blocks b = some blk) (hs : m.store .u64 b o (.int x) = .ok m') :
    m'.blocks b = some (blk.writeRange o (Chunk.encode .u64 (.int x))) := by
  simp only [Mem.store, hblk] at hs
  by_cases h1 : o + (Chunk.u64).size > blk.size
  · rw [if_pos h1] at hs
    simp at hs
  · rw [if_neg h1] at hs
    by_cases h2 : o % (Chunk.u64).align ≠ 0
    · rw [if_pos h2] at hs
      simp at hs
    · rw [if_neg h2] at hs
      by_cases h3 : !blk.canWrite o (Chunk.u64).size
      · rw [if_pos h3] at hs
        simp at hs
      · rw [if_neg h3] at hs
        cases hs
        simp [hblk]

/-- A live block, an in-bounds aligned window, and every byte of the window a
concrete byte give a value: the load cannot fault `uninitializedRead`. -/
theorem load_of_bytes {m : Mem} {c : Chunk} {b : Block} {o : Offset} {blk : Alloc}
    (hblk : m.blocks b = some blk) (hbound : o + c.size ≤ blk.size)
    (halign : o % c.align = 0) (hbytes : blk.Initialized o c.size) :
    ∃ v : Val, m.load c b o = .ok v := by
  have hnot : ¬ o + c.size > blk.size := Nat.not_lt.mpr hbound
  have hany : ((List.range c.size).map (fun i => blk.data (o + i))).any
      (fun cell => cell == .undef) = false := by
    rw [List.any_eq_false]
    intro y hy
    simp only [List.mem_map, List.mem_range] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    obtain ⟨u, hu⟩ := hbytes i hi
    simp [hu, memval_byte_beq_undef]
  refine ⟨c.decode ((List.range c.size).map (fun i => blk.data (o + i))), ?_⟩
  simp [Mem.load, hblk, hnot, halign, hany]

/-- A successful byte write whose block was initialized on `[0, len)` leaves
the block initialized on `[0, len + bs.length)` and its size unchanged. -/
theorem writeBytes_bytes {m m' : Mem} {b : Block} {blk blk' : Alloc} {len : Nat}
    {bs : List UInt8}
    (hblk : m.blocks b = some blk) (hbytes : blk.Initialized 0 len)
    (hs : m.writeBytes b len bs = .ok m') (hblk' : m'.blocks b = some blk') :
    blk'.Initialized 0 (len + bs.length) ∧ blk'.size = blk.size := by
  simp only [Mem.writeBytes, hblk] at hs
  by_cases h1 : len + bs.length > blk.size
  · rw [if_pos h1] at hs
    simp at hs
  · rw [if_neg h1] at hs
    by_cases h2 : !blk.canWrite len bs.length
    · rw [if_pos h2] at hs
      simp at hs
    · rw [if_neg h2] at hs
      cases hs
      have hb : blk' = blk.writeBytes len bs := by
        have := hblk'
        simp at this
        exact this.symm
      subst hb
      exact ⟨Alloc.writeBytes_bytes hbytes, Alloc.writeBytes_size ..⟩

/-- The allocator's freshness condition gives a non-null next identity. -/
theorem nextFresh_pos {m : Mem} (h : Mem.nextFresh m = true) : 0 < m.next := by
  unfold Mem.nextFresh at h
  rw [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1

/-- The allocator's freshness condition gives a dead next identity. -/
theorem nextFresh_blocks {m : Mem} (h : Mem.nextFresh m = true) :
    m.blocks m.next = none := by
  unfold Mem.nextFresh at h
  rw [Bool.and_eq_true] at h
  exact Option.isNone_iff_eq_none.mp h.2

/-- A zeroed allocation installs its block at the next identity. -/
theorem allocZeroed_blocks_self (m : Mem) (size : Nat) :
    (Mem.allocZeroed m size).1.blocks m.next = some (Alloc.zeroed size) := by
  simp [Mem.allocZeroed]

/-- A zeroed allocation advances the next identity. -/
theorem allocZeroed_next (m : Mem) (size : Nat) :
    (Mem.allocZeroed m size).1.next = m.next + 1 := by
  simp [Mem.allocZeroed]

/-- A zeroed allocation leaves every other block unchanged. -/
theorem allocZeroed_blocks_other {m : Mem} {size : Nat} {x : Block} (hx : x ≠ m.next) :
    (Mem.allocZeroed m size).1.blocks x = m.blocks x := by
  simp [Mem.allocZeroed, hx]

/-- A zeroed allocation's block identity. -/
theorem allocZeroed_block (m : Mem) (size : Nat) : (Mem.allocZeroed m size).2 = m.next := rfl

end Mem

/-! ## Ownership -/

/-- `p` is the base pointer of a live non-null block. Null is never owned;
ownership names a base pointer, not any pointer into the block. -/
def Owned (m : Mem) (p : Val) : Prop :=
  ∃ b : Block, ∃ blk : Alloc, p = .ptr b 0 ∧ b ≠ 0 ∧ m.blocks b = some blk

/-- `freeTarget` on the null pointer is `none`. -/
@[simp] theorem freeTarget_zero {o : Offset} : freeTarget (.ptr 0 o) = none := rfl

/-- `freeTarget` on a non-null base pointer names its block. -/
@[simp] theorem freeTarget_succ_zero (b : Block) :
    freeTarget (.ptr (Nat.succ b) 0) = some (Nat.succ b) := rfl

/-- `freeTarget` on an interior pointer is `none`. -/
@[simp] theorem freeTarget_off_succ (b : Block) (o : Offset) :
    freeTarget (.ptr b (Nat.succ o)) = none := by
  cases b with
  | zero => rfl
  | succ b => rfl

/-- A release target that names a block is that block's base pointer. -/
theorem freeTarget_eq_some {a : Val} {b : Block} (ht : freeTarget a = some b) :
    a = .ptr b 0 := by
  cases a with
  | undef => simp [freeTarget] at ht
  | int z => simp [freeTarget] at ht
  | ptr pb po =>
      cases po with
      | zero =>
          cases pb with
          | zero => simp at ht
          | succ pb =>
              simp at ht
              cases ht
              rfl
      | succ po => simp at ht

namespace Owned

/-- A release target that names a live block is an owned base pointer. -/
theorem of_freeTarget {a : Val} {m : Mem} {b : Block}
    (ht : freeTarget a = some b) (hlive : ∃ blk : Alloc, m.blocks b = some blk) :
    Owned m a := by
  obtain ⟨blk, hblk⟩ := hlive
  have ha : a = .ptr b 0 := freeTarget_eq_some ht
  subst ha
  have hb : b ≠ 0 := by
    intro h0
    rw [h0] at ht
    simp at ht
  exact ⟨b, blk, rfl, hb, hblk⟩

end Owned

namespace Newuidmap

/-! ## Record layout and the checked extent -/

/-- The stride of `struct map_range`: three 8-byte fields. -/
def mapRangeSize : Nat := 24

/-- The offset of `upper`. -/
def mapRangeUpper : Nat := 0

/-- The offset of `lower`. -/
def mapRangeLower : Nat := 8

/-- The offset of `count`. -/
def mapRangeCount : Nat := 16

/-- The checked array extent: `ranges` records of `mapRangeSize` bytes. -/
def mapRangeArrayExtent (ranges : Nat) : Nat := ranges * mapRangeSize

/-- A field offset is `struct map_range`-aligned whenever it is an 8-byte
multiple: element `k`'s field `o` sits at `k * mapRangeSize + o`. -/
theorem mapRange_element_field_aligned {k o : Nat} (ho : o % 8 = 0) :
    (k * mapRangeSize + o) % 8 = 0 := by
  unfold mapRangeSize
  simp [Nat.add_mod, Nat.mul_mod, ho]

/-- The checked extent covers every field of every checked element. -/
theorem mapRange_extent_covers_field {n k o : Nat} (hk : k < n) (ho : o < mapRangeSize) :
    k * mapRangeSize + o < mapRangeArrayExtent n := by
  have hms : mapRangeSize = 24 := rfl
  have hext : mapRangeArrayExtent n = n * 24 := by
    simp [mapRangeArrayExtent, mapRangeSize]
  rw [hms] at ho ⊢
  rw [hext]
  have h1 : k * 24 + o < k * 24 + 24 := Nat.add_lt_add_left ho _
  have h2 : (k + 1) * 24 = k * 24 + 24 := Nat.succ_mul k 24
  have h3 : (k + 1) * 24 ≤ n * 24 :=
    Nat.mul_le_mul_right 24 (Nat.succ_le_of_lt hk)
  omega

/-- An 8-aligned field offset of a record leaves the 8-byte window inside the
record: `o + 8 ≤ mapRangeSize`. -/
theorem mapRange_field_fits {o : Nat} (ho : o < mapRangeSize) (halign : o % 8 = 0) :
    o + 8 ≤ mapRangeSize := by
  unfold mapRangeSize at *
  have hdvd : 8 ∣ o := Nat.dvd_of_mod_eq_zero halign
  have hcancel : o / 8 * 8 = o := Nat.div_mul_cancel hdvd
  have hlt : o / 8 < 3 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 8)]
    omega
  omega

/-- Any in-bounds aligned `.u64` field of an initialized record loads without a
fault. -/
theorem mapRange_field_load {m : Mem} {b : Block} {n o : Nat} (hn : 1 ≤ n)
    (hbytes : Mem.InitializedRange m b 0 (mapRangeArrayExtent n))
    (ho : o < mapRangeSize) (halign : o % 8 = 0) :
    ∃ v : Val, m.load .u64 b o = .ok v := by
  obtain ⟨blk, hblk, hbound, hinit⟩ := hbytes
  have hfit : o + 8 ≤ mapRangeSize := mapRange_field_fits ho halign
  have hext : mapRangeSize ≤ mapRangeArrayExtent n := by
    unfold mapRangeArrayExtent
    calc mapRangeSize = 1 * mapRangeSize := (Nat.one_mul _).symm
      _ ≤ n * mapRangeSize := Nat.mul_le_mul_right _ hn
  have hbound8 : o + (Chunk.u64).size ≤ blk.size := by
    have h8 : (Chunk.u64).size = 8 := rfl
    rw [h8]
    omega
  have hinit8 : blk.Initialized o (Chunk.u64).size := by
    have h8 : (Chunk.u64).size = 8 := rfl
    rw [h8]
    intro i hi
    have hi' : o + i < mapRangeArrayExtent n := by omega
    simpa using hinit (o + i) hi'
  have halign8 : o % (Chunk.u64).align = 0 := by
    have h8 : (Chunk.u64).align = 8 := rfl
    rwa [h8]
  exact Mem.load_of_bytes hblk hbound8 halign8 hinit8

/-- The consumer's three field loads: `upper`, `lower` and `count` of an
initialized record all load without a fault. -/
theorem mapRange_record_load {m : Mem} {b : Block} {n : Nat} (hn : 1 ≤ n)
    (hbytes : Mem.InitializedRange m b 0 (mapRangeArrayExtent n)) :
    (∃ v : Val, m.load .u64 b mapRangeUpper = .ok v) ∧
      (∃ v : Val, m.load .u64 b mapRangeLower = .ok v) ∧
      (∃ v : Val, m.load .u64 b mapRangeCount = .ok v) := by
  refine ⟨?_, ?_, ?_⟩
  · exact mapRange_field_load hn hbytes (by decide) (by decide)
  · exact mapRange_field_load hn hbytes (by decide) (by decide)
  · exact mapRange_field_load hn hbytes (by decide) (by decide)

/-- A `.u64` store of an integer into an initialized record preserves the
initialized array extent. -/
theorem mapRange_store_preserves {m m' : Mem} {b : Block} {o : Offset} {x : Int} {n : Nat}
    (hn : 1 ≤ n) (hbytes : Mem.InitializedRange m b 0 (mapRangeArrayExtent n))
    (hs : m.store .u64 b o (.int x) = .ok m') :
    Mem.InitializedRange m' b 0 (mapRangeArrayExtent n) := by
  obtain ⟨blk, hblk, hbound, hinit⟩ := hbytes
  have hblocks := Mem.store_u64_bytes hblk hs
  have hsize : (blk.writeRange o (Chunk.encode .u64 (.int x))).size = blk.size :=
    Alloc.writeRange_size ..
  refine ⟨blk.writeRange o (Chunk.encode .u64 (.int x)), hblocks, ?_, ?_⟩
  · simpa [hsize] using hbound
  · exact Alloc.writeRange_initialized hinit (Chunk.encode_u64_int_bytes x)

/-! ## The derived `ranges` bound -/

/-- `ranges = ((argc - 2) + 2) / 3` from the call site, on natural numbers. -/
def rangesOf (argc : Nat) : Nat := argc / 3

/-- Under `2 ≤ argc` the C expression is `argc / 3`. -/
theorem rangesOf_eq_c {argc : Nat} (h : 2 ≤ argc) : ((argc - 2) + 2) / 3 = rangesOf argc := by
  unfold rangesOf
  rw [Nat.sub_add_cancel h]

/-- The record count is at most the `int` ceiling. -/
theorem rangesOf_bound {argc : Nat} (h : argc ≤ 2 ^ 31 - 1) : rangesOf argc ≤ 2 ^ 31 - 1 := by
  unfold rangesOf
  calc argc / 3 ≤ argc := Nat.div_le_self _ _
    _ ≤ 2 ^ 31 - 1 := h

/-- The checked extent is representable in a 64-bit `size_t`. -/
theorem mapRangeArrayExtent_le_u64Max {ranges : Nat} (h : ranges ≤ 2 ^ 31 - 1) :
    mapRangeArrayExtent ranges ≤ u64Max := by
  unfold mapRangeArrayExtent mapRangeSize u64Max
  have hmul : ranges * 24 ≤ (2 ^ 31 - 1) * 24 := Nat.mul_le_mul_right 24 h
  have hnum : (2 ^ 31 - 1) * 24 = 51539607528 := by decide
  have h64 : (2 : Nat) ^ 64 - 1 = 18446744073709551615 := by decide
  rw [h64]
  omega

/-! ## The output buffer's size -/

/-- `WIDTHOF(unsigned long)`: 64 bits on the LP64 profile. -/
def ulongWidth : Nat := 64

/-- `ULONG_DIGITS = ((WIDTHOF(unsigned long) + 9) / 10) * 3`. -/
def ulongDigits : Nat := ((ulongWidth + 9) / 10) * 3

/-- `bufsize = (ULONG_DIGITS + 1) * 3 * ranges + 1`. -/
def bufSize (ranges : Nat) : Nat := (ulongDigits + 1) * 3 * ranges + 1

/-- On the LP64 profile `ULONG_DIGITS = 21`. -/
theorem ulongDigits_eq : ulongDigits = 21 := by
  decide

/-- On the LP64 profile `bufSize ranges = 66 * ranges + 1`. -/
theorem bufSize_eq (ranges : Nat) : bufSize ranges = 66 * ranges + 1 := by
  unfold bufSize ulongDigits ulongWidth
  rfl

/-- For the adopted `ranges` admission the buffer size fits a C `int` and is
non-zero. -/
theorem bufSize_int_bound {ranges : Nat} (h : ranges ≤ 32535128) :
    0 < bufSize ranges ∧ bufSize ranges ≤ 2 ^ 31 - 1 := by
  rw [bufSize_eq]
  have hmul : 66 * ranges ≤ 66 * 32535128 := Nat.mul_le_mul_left 66 h
  have hnum : 66 * 32535128 + 1 = 2147318449 := by decide
  have h31 : (2 : Nat) ^ 31 - 1 = 2147483647 := by decide
  constructor <;> omega

/-- For every `ranges` the record count admits, the buffer size is representable
in a 64-bit `size_t` and is non-zero. -/
theorem bufSize_u64_bound {ranges : Nat} (h : ranges ≤ 2 ^ 31 - 1) :
    0 < bufSize ranges ∧ bufSize ranges ≤ u64Max := by
  rw [bufSize_eq]
  unfold u64Max
  have hmul : 66 * ranges ≤ 66 * (2 ^ 31 - 1) := Nat.mul_le_mul_left 66 h
  have hnum : 66 * (2 ^ 31 - 1) + 1 = 141733920703 := by decide
  have h64 : (2 : Nat) ^ 64 - 1 = 18446744073709551615 := by decide
  constructor <;> omega

/-- The `argc` admission that entails the `int`-ceiling `ranges` admission. -/
theorem bufSize_int_bound_of_argc {argc : Nat} (h : argc ≤ 97605386) :
    0 < bufSize (rangesOf argc) ∧ bufSize (rangesOf argc) ≤ 2 ^ 31 - 1 := by
  apply bufSize_int_bound
  unfold rangesOf
  have hdiv : 97605386 / 3 = 32535128 := by decide
  calc argc / 3 ≤ 97605386 / 3 := Nat.div_le_div_right h
    _ = 32535128 := hdiv

/-! ## `calloc_T`: the fresh zeroed array -/

/-- The requested allocation size of `calloc_T(n, struct map_range)`: the
checked array extent of `n`. -/
def callocSizeOf (args : List Val) : Option Nat :=
  (allocSizeOf args).map mapRangeArrayExtent

/-- `calloc_T`'s computable precondition: the argument shape is exactly
`allocKernel`'s. Refusal is in contract, so the heap's freshness is not a
guard. -/
def callocPre (args : List Val) (m : Mem) : Bool :=
  (callocSizeOf args).isSome

/-- A fresh block of `size` bytes, every cell `fill` and writable, returned as
its base pointer, with every other block and the next identity as before. -/
def FreshRegion (m : Mem) (size : Nat) (fill : MemVal) (v : Val) (m' : Mem) : Prop :=
  ∃ b : Block, b = m.next ∧ b ≠ 0 ∧ m.blocks b = none ∧ v = .ptr b 0 ∧
    m'.next = b + 1 ∧
    (∀ x : Block, x ≠ b → m'.blocks x = m.blocks x) ∧
    ∃ blk : Alloc, m'.blocks b = some blk ∧ blk.size = size ∧
      (∀ o : Offset, o < size → m'.cell? b o = some fill) ∧
      (∀ o : Offset, size ≤ o → m'.cell? b o = none) ∧
      (∀ o : Offset, o < size → blk.writable o = true)

/-- `calloc_T`'s postcondition: either a fresh zeroed array of the checked
extent, or the null pointer with the heap unchanged. -/
def callocPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ size : Nat, callocSizeOf args = some size ∧
    ((Mem.nextFresh m = true ∧ FreshRegion m size (.byte 0) v m')
     ∨ (Mem.nextFresh m = false ∧ v = .ptr 0 0 ∧ m' = m))

/-- `calloc(size)` as an extern kernel: a fresh zeroed block on success, the
null pointer on refusal. -/
def callocKernel : Kernel where
  name := "calloc"
  pre := callocPre
  exec := fun args m =>
    match callocSizeOf args with
    | some size =>
        if Mem.nextFresh m then .ok (.ptr m.next 0) (Mem.allocZeroed m size).1
        else .ok (.ptr 0 0) m
    | none => .fault .undefinedValue
  post := callocPost

/-- `calloc` meets its named contract for every argument list meeting its
precondition; both outcomes satisfy the disjunctive postcondition. -/
theorem callocKernel_satisfies : Kernel.Satisfies callocKernel := by
  intro args m hpre
  change callocPre args m = true at hpre
  unfold callocPre at hpre
  obtain ⟨size, hsize⟩ := Option.isSome_iff_exists.mp hpre
  by_cases hfresh : Mem.nextFresh m = true
  · refine ⟨.ptr m.next 0, (Mem.allocZeroed m size).1, ?_, ?_⟩
    · simp [callocKernel, hsize, hfresh]
    · change callocPost args m (.ptr m.next 0) (Mem.allocZeroed m size).1
      unfold callocPost
      refine ⟨size, hsize, Or.inl ⟨hfresh, ?_⟩⟩
      have hpos : m.next ≠ 0 := Nat.pos_iff_ne_zero.mp (Mem.nextFresh_pos hfresh)
      have hnone : m.blocks m.next = none := Mem.nextFresh_blocks hfresh
      refine ⟨m.next, rfl, hpos, hnone, rfl, ?_, ?_, Alloc.zeroed size, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Mem.allocZeroed]
      · intro x hx
        simp [Mem.allocZeroed, hx]
      · simp [Mem.allocZeroed]
      · rfl
      · intro o ho
        simp [Mem.allocZeroed, Mem.cell?, Alloc.zeroed, ho]
      · intro o ho
        simp [Mem.allocZeroed, Mem.cell?, Alloc.zeroed, Nat.not_lt.mpr ho]
      · intro o _
        simp [Alloc.zeroed]
  · have hfalse : Mem.nextFresh m = false := by
      cases h : Mem.nextFresh m <;> simp_all
    refine ⟨.ptr 0 0, m, ?_, ?_⟩
    · simp [callocKernel, hsize, hfalse]
    · change callocPost args m (.ptr 0 0) m
      unfold callocPost
      exact ⟨size, hsize, Or.inr ⟨hfalse, rfl, rfl⟩⟩

/-- `calloc` as a verified call target; its contract travels with it. -/
def callocVerified : VerifiedKernel := ⟨callocKernel, callocKernel_satisfies⟩

/-- The success half of the `calloc` contract: a fresh zeroed block of the
checked extent, its base pointer, and the initialized array range. -/
theorem calloc_success {args : List Val} {m : Mem} {v : Val} {m' : Mem} {size : Nat}
    (hpre : callocPre args m = true) (hsize : callocSizeOf args = some size)
    (hfresh : Mem.nextFresh m = true) (h : callocKernel.exec args m = .ok v m') :
    v = .ptr m.next 0 ∧ m'.next = m.next + 1 ∧
      (∀ x : Block, x ≠ m.next → m'.blocks x = m.blocks x) ∧
      (∀ o : Offset, o < size → m'.cell? m.next o = some (.byte 0)) ∧
      (∀ o : Offset, size ≤ o → m'.cell? m.next o = none) ∧
      Mem.InitializedRange m' m.next 0 size := by
  have hexec : callocKernel.exec args m = .ok (.ptr m.next 0) (Mem.allocZeroed m size).1 := by
    simp [callocKernel, hsize, hfresh]
  rw [hexec] at h
  cases h
  refine ⟨rfl, by simp [Mem.allocZeroed], ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp [Mem.allocZeroed, hx]
  · intro o ho
    simp [Mem.allocZeroed, Mem.cell?, Alloc.zeroed, ho]
  · intro o ho
    simp [Mem.allocZeroed, Mem.cell?, Alloc.zeroed, Nat.not_lt.mpr ho]
  · refine Mem.initializedRange_of_cells (blk := Alloc.zeroed size) (by simp [Mem.allocZeroed]) ?_ ?_
    · simp [Alloc.zeroed]
    · intro i hi
      exact ⟨0, by simp [Mem.allocZeroed, Mem.cell?, Alloc.zeroed, hi]⟩

/-- The `calloc` call rule on the success path. -/
theorem calloc_step {env : Env} {m : Mem} {a : Val} {args : List Expr}
    {dest : Option VarName} {k : Cont} {size : Nat}
    (hargs : evalExprs env m args = .ok [a]) (hpre : callocPre [a] m = true)
    (hsize : callocSizeOf [a] = some size) (hfresh : Mem.nextFresh m = true) :
    Step ⟨env, m, .extern callocVerified args dest, k⟩
      (finish (bindDest env dest (.ptr m.next 0)) (Mem.allocZeroed m size).1 k) := by
  obtain ⟨v, m', hexec, -, hstep⟩ :=
    extern_step_contract (kd := callocVerified) (vs := [a]) hargs (by
      simpa [callocVerified, callocKernel] using hpre)
  have hexec' : callocVerified.kernel.exec [a] m =
      .ok (.ptr m.next 0) (Mem.allocZeroed m size).1 := by
    simp [callocVerified, callocKernel, hsize, hfresh]
  rw [hexec'] at hexec
  cases hexec
  exact hstep

/-! ## `calloc_T`: refusal and the zero-size pin -/

/-- The refusal half of the `calloc` contract: the null pointer and an
unchanged heap, so no owned region is created. -/
theorem calloc_refusal {args : List Val} {m : Mem} {v : Val} {m' : Mem} {size : Nat}
    (hpre : callocPre args m = true) (hsize : callocSizeOf args = some size)
    (hrefuse : Mem.nextFresh m = false)
    (h : callocKernel.exec args m = .ok v m') :
    v = .ptr 0 0 ∧ m' = m := by
  have hexec : callocKernel.exec args m = .ok (.ptr 0 0) m := by
    simp [callocKernel, hsize, hrefuse]
  rw [hexec] at h
  cases h
  exact ⟨rfl, rfl⟩

/-- The `calloc` call rule on the refusal path. -/
theorem calloc_refusal_step {env : Env} {m : Mem} {a : Val} {args : List Expr}
    {dest : Option VarName} {k : Cont} {size : Nat}
    (hargs : evalExprs env m args = .ok [a]) (hpre : callocPre [a] m = true)
    (hsize : callocSizeOf [a] = some size) (hrefuse : Mem.nextFresh m = false) :
    Step ⟨env, m, .extern callocVerified args dest, k⟩
      (finish (bindDest env dest (.ptr 0 0)) m k) := by
  obtain ⟨v, m', hexec, -, hstep⟩ :=
    extern_step_contract (kd := callocVerified) (vs := [a]) hargs (by
      simpa [callocVerified, callocKernel] using hpre)
  have hexec' : callocVerified.kernel.exec [a] m = .ok (.ptr 0 0) m := by
    simp [callocVerified, callocKernel, hsize, hrefuse]
  rw [hexec'] at hexec
  cases hexec
  exact hstep

/-- A zero-size request is reachable (`argc = 2`) and the pinned environment
returns a unique non-null pointer: a fresh extent-0 block with no readable
cell. -/
theorem calloc_zero_size {m : Mem} (hfresh : Mem.nextFresh m = true) :
    callocKernel.exec [.int 0] m = .ok (.ptr m.next 0) (Mem.allocZeroed m 0).1 ∧
      (Mem.allocZeroed m 0).1.blocks m.next = some (Alloc.zeroed 0) ∧
      (Mem.allocZeroed m 0).1.next = m.next + 1 ∧
      (∀ o : Offset, (Mem.allocZeroed m 0).1.cell? m.next o = none) := by
  have hsize : callocSizeOf [.int 0] = some 0 := by
    simp [callocSizeOf, allocSizeOf, mapRangeArrayExtent]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [callocKernel, hsize, hfresh]
  · simp [Mem.allocZeroed]
  · simp [Mem.allocZeroed]
  · intro o
    simp [Mem.allocZeroed, Mem.cell?, Alloc.zeroed]

/-! ## `xmalloc_T`: the normal return -/

/-- `xmalloc_T` reuses the allocation kernel on the normal path and faults
out of contract when the precondition fails. -/
def xmallocKernel : Kernel where
  name := "xmalloc"
  pre := allocPre
  exec := fun args m =>
    if allocPre args m then allocKernel.exec args m else .fault .invalidPointer
  post := allocPost

/-- `xmalloc` meets its named contract on the normal path. -/
theorem xmallocKernel_satisfies : Kernel.Satisfies xmallocKernel := by
  intro args m hpre
  have hpre' : allocPre args m = true := hpre
  obtain ⟨v, m', hexec, hpost⟩ := allocKernel_satisfies args m hpre'
  exact ⟨v, m', by simp [xmallocKernel, hpre', hexec], hpost⟩

/-- `xmalloc` as a verified call target. -/
def xmallocVerified : VerifiedKernel := ⟨xmallocKernel, xmallocKernel_satisfies⟩

/-- An `.ok` transition implies the allocation precondition: the wrapper's
failure branch is the out-of-contract one. -/
theorem xmalloc_exec_pre {args : List Val} {m : Mem} {v : Val} {m' : Mem}
    (h : xmallocKernel.exec args m = .ok v m') : allocPre args m = true := by
  by_cases hp : allocPre args m = true
  · exact hp
  · simp [xmallocKernel, hp] at h

/-- The normal-return contract: the fresh undefined writable block of the
requested extent, named as the heap's next identity. -/
theorem xmalloc_normal {args : List Val} {m : Mem} {v : Val} {m' : Mem}
    (hpre : xmallocKernel.pre args m = true)
    (h : xmallocKernel.exec args m = .ok v m') :
    ∃ n : Nat, ∃ blk : Alloc, allocSizeOf args = some n ∧ v = .ptr m.next 0 ∧
      m' = (Mem.alloc m n).1 ∧ m'.blocks m.next = some blk ∧ blk.size = n ∧
      (∀ o : Offset, o < n → m'.cell? m.next o = some .undef) ∧
      (∀ o : Offset, n ≤ o → m'.cell? m.next o = none) ∧
      (∀ o : Offset, o < n → blk.writable o = true) := by
  have hsome : (allocSizeOf args).isSome = true := by
    have h' : allocPre args m = true := hpre
    unfold allocPre at h'
    rw [Bool.and_eq_true] at h'
    exact h'.1
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hsome
  have hpre' : allocPre args m = true := hpre
  have hexec : xmallocKernel.exec args m = .ok (.ptr m.next 0) (Mem.alloc m n).1 := by
    simp [xmallocKernel, hpre', allocKernel, hn]
  rw [hexec] at h
  cases h
  refine ⟨n, Alloc.fresh n, hn, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Mem.alloc]
  · rfl
  · intro o ho
    simp [Mem.alloc, Mem.cell?, Alloc.fresh, ho]
  · intro o ho
    simp [Mem.alloc, Mem.cell?, Alloc.fresh, Nat.not_lt.mpr ho]
  · intro o _
    simp [Alloc.fresh]

/-- The `xmalloc` call rule on the normal path. -/
theorem xmalloc_step {env : Env} {m : Mem} {a : Val} {args : List Expr}
    {dest : Option VarName} {k : Cont}
    (hargs : evalExprs env m args = .ok [a]) (hpre : allocPre [a] m = true) :
    ∃ n : Nat, allocSizeOf [a] = some n ∧
      Step ⟨env, m, .extern xmallocVerified args dest, k⟩
        (finish (bindDest env dest (.ptr m.next 0)) (Mem.alloc m n).1 k) := by
  have hsome : (allocSizeOf [a]).isSome = true := by
    have h' : allocPre [a] m = true := hpre
    unfold allocPre at h'
    rw [Bool.and_eq_true] at h'
    exact h'.1
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨v, m', hexec, -, hstep⟩ :=
    extern_step_contract (kd := xmallocVerified) (vs := [a]) hargs (by
      simpa [xmallocVerified, xmallocKernel] using hpre)
  have hexec' : xmallocVerified.kernel.exec [a] m = .ok (.ptr m.next 0) (Mem.alloc m n).1 := by
    simp [xmallocVerified, xmallocKernel, hpre, allocKernel, hn]
  rw [hexec'] at hexec
  cases hexec
  exact ⟨n, hn, hstep⟩

/-! ## `xmalloc_T`: failure as a non-return -/

/-- The allocator's refusal condition under `xmalloc_T`: the size is admitted
and the heap's next identity is not allocatable. The C `exit(13)` is an
environment fact, so this is a named predicate, not a transition. -/
def XmallocExit (args : List Val) (m : Mem) : Prop :=
  (allocSizeOf args).isSome = true ∧ Mem.nextFresh m = false

/-- Under the refusal predicate the call's only step is the out-of-contract
fault. -/
theorem xmalloc_exit_step {env : Env} {m : Mem} {vs : List Val} {args : List Expr}
    {dest : Option VarName} {k : Cont}
    (hargs : evalExprs env m args = .ok vs) (h : XmallocExit vs m) :
    Step ⟨env, m, .extern xmallocVerified args dest, k⟩ (.fault .invalidPointer) := by
  have hpre : xmallocVerified.kernel.pre vs m = false := by
    obtain ⟨hsome, hnf⟩ := h
    simp [xmallocVerified, xmallocKernel, allocPre, hsome, hnf]
  have hpre' : allocPre vs m = false := hpre
  have hexec : xmallocVerified.kernel.exec vs m = .fault .invalidPointer := by
    simp [xmallocVerified, xmallocKernel, hpre']
  exact Step.externOutOfContractFault hargs hpre hexec

/-- Under the refusal predicate every step outcome is a fault, so no value is
bound and the caller cannot proceed as if the allocation succeeded. -/
theorem xmalloc_exit_no_return {env : Env} {m : Mem} {vs : List Val} {args : List Expr}
    {dest : Option VarName} {k : Cont}
    (hargs : evalExprs env m args = .ok vs) (h : XmallocExit vs m) :
    ∀ o : Outcome, Step ⟨env, m, .extern xmallocVerified args dest, k⟩ o →
      ∃ f : Fault, o = .fault f := by
  intro o hstep
  have hpre : xmallocVerified.kernel.pre vs m = false := by
    obtain ⟨hsome, hnf⟩ := h
    simp [xmallocVerified, xmallocKernel, allocPre, hsome, hnf]
  have hpre' : allocPre vs m = false := hpre
  have hexec : xmallocVerified.kernel.exec vs m = .fault .invalidPointer := by
    simp [xmallocVerified, xmallocKernel, hpre']
  cases hstep with
  | extern hargs' hpre' hexec' hres =>
      rw [hargs] at hargs'
      cases hargs'
      rw [hpre] at hpre'
      exact absurd hpre' (by simp)
  | externOutOfContract hargs' hpre' hexec' hres =>
      rw [hargs] at hargs'
      cases hargs'
      rw [hexec] at hexec'
      exact absurd hexec' (by simp)
  | externOutOfContractFault hargs' hpre' hexec' =>
      exact ⟨_, rfl⟩
  | externArgFault hargs' =>
      rw [hargs] at hargs'
      exact absurd hargs' (by simp)

/-! ## `free`: the library contract -/

/-- `free`'s computable precondition: either the null pointer or a live
non-null base pointer. An interior pointer, a non-pointer and a dead block are
out of contract. -/
def freeCPre (args : List Val) (m : Mem) : Bool :=
  match args with
  | [a] =>
      match a with
      | .ptr 0 0 => true
      | _ =>
          match freeTarget a with
          | some b => (m.blocks b).isSome
          | none => false
  | _ => false

/-- `free`'s postcondition: null is a no-op; a live block is dead, every other
block and the next identity are unchanged, and no value is carried. -/
def freeCPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  match args with
  | [a] =>
      (a = .ptr 0 0 ∧ v = .undef ∧ m' = m)
      ∨ (∃ b : Block, ∃ blk : Alloc, freeTarget a = some b ∧ m.blocks b = some blk ∧
            v = .undef ∧ m'.blocks b = none ∧
            (∀ x : Block, x ≠ b → m'.blocks x = m.blocks x) ∧ m'.next = m.next)
  | _ => False

/-- `free` as an extern kernel: null is a no-op, a live base releases its
block. -/
def freeCKernel : Kernel where
  name := "free_c"
  pre := freeCPre
  exec := fun args m =>
    match args with
    | [a] =>
        match a with
        | .ptr 0 0 => .ok .undef m
        | _ =>
            match freeTarget a with
            | some b =>
                match m.blocks b with
                | some _ => .ok .undef (Mem.free m b)
                | none => .fault .invalidPointer
            | none => .fault .invalidPointer
    | _ => .fault .undefinedValue
  post := freeCPost

/-- The `free` transition on the null pointer. -/
theorem freeC_exec_null (m : Mem) : freeCKernel.exec [.ptr 0 0] m = .ok .undef m := rfl

/-- The `free` transition on a live non-null base pointer. -/
theorem freeC_exec_live {m : Mem} {b : Block} {blk : Alloc} (hb : b ≠ 0)
    (hlive : m.blocks b = some blk) :
    freeCKernel.exec [.ptr b 0] m = .ok .undef (Mem.free m b) := by
  cases b with
  | zero => exact absurd rfl hb
  | succ b => simp [freeCKernel, hlive]

/-- The `free` precondition on a live non-null base pointer. -/
theorem freeCPre_live {m : Mem} {b : Block} {blk : Alloc} (hb : b ≠ 0)
    (hlive : m.blocks b = some blk) :
    freeCPre [.ptr b 0] m = true := by
  cases b with
  | zero => exact absurd rfl hb
  | succ b => simp [freeCPre, hlive]

/-- `free` meets its named contract for every argument list meeting its
precondition. -/
theorem freeCKernel_satisfies : Kernel.Satisfies freeCKernel := by
  intro args m hpre
  change freeCPre args m = true at hpre
  match args with
  | [] => simp [freeCPre] at hpre
  | [a] =>
      cases a with
      | undef => simp [freeCPre, freeTarget] at hpre
      | int z => simp [freeCPre, freeTarget] at hpre
      | ptr pb po =>
          cases po with
          | zero =>
              cases pb with
              | zero =>
                  refine ⟨.undef, m, ?_, ?_⟩
                  · exact freeC_exec_null m
                  · exact Or.inl ⟨rfl, rfl, rfl⟩
              | succ pb =>
                  simp only [freeCPre, freeTarget_succ_zero] at hpre
                  obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp hpre
                  refine ⟨.undef, Mem.free m (Nat.succ pb), ?_, ?_⟩
                  · exact freeC_exec_live (Nat.succ_ne_zero pb) hblk
                  · change freeCPost [.ptr (Nat.succ pb) 0] m .undef (Mem.free m (Nat.succ pb))
                    refine Or.inr ⟨Nat.succ pb, blk, freeTarget_succ_zero pb, hblk, rfl, ?_, ?_, rfl⟩
                    · simp [Mem.free]
                    · intro x hx
                      simp [Mem.free, hx]
          | succ po =>
              simp [freeCPre, freeTarget_off_succ] at hpre
  | _ :: _ :: _ => simp [freeCPre] at hpre

/-- `free` as a verified call target. -/
def freeCVerified : VerifiedKernel := ⟨freeCKernel, freeCKernel_satisfies⟩

/-- The null-free call rule: no heap change and no value. -/
theorem freeC_null_step {env : Env} {m : Mem} {args : List Expr}
    {dest : Option VarName} {k : Cont}
    (hargs : evalExprs env m args = .ok [.ptr 0 0]) :
    Step ⟨env, m, .extern freeCVerified args dest, k⟩
      (finish (bindDest env dest .undef) m k) := by
  have hpre : freeCVerified.kernel.pre [.ptr 0 0] m = true := by
    simp [freeCVerified, freeCKernel, freeCPre]
  obtain ⟨v, m', hexec, -, hstep⟩ :=
    extern_step_contract (kd := freeCVerified) (vs := [.ptr 0 0]) hargs hpre
  have hexec' : freeCVerified.kernel.exec [.ptr 0 0] m = .ok .undef m := by
    simpa [freeCVerified] using freeC_exec_null m
  rw [hexec'] at hexec
  cases hexec
  exact hstep

/-- The live-free call rule: the named block is released and no value is
carried. -/
theorem freeC_live_step {env : Env} {m : Mem} {a : Val} {args : List Expr}
    {dest : Option VarName} {k : Cont} {b : Block} {blk : Alloc}
    (hargs : evalExprs env m args = .ok [a]) (ht : freeTarget a = some b)
    (hlive : m.blocks b = some blk) :
    Step ⟨env, m, .extern freeCVerified args dest, k⟩
      (finish (bindDest env dest .undef) (Mem.free m b) k) := by
  have ha : a = .ptr b 0 := freeTarget_eq_some ht
  subst ha
  cases b with
  | zero =>
      rw [freeTarget_zero] at ht
      simp at ht
  | succ b =>
      have hb : Nat.succ b ≠ 0 := by omega
      have hpre : freeCVerified.kernel.pre [.ptr (Nat.succ b) 0] m = true := by
        simpa [freeCVerified, freeCKernel] using freeCPre_live hb hlive
      obtain ⟨v, m', hexec, -, hstep⟩ :=
        extern_step_contract (kd := freeCVerified) (vs := [.ptr (Nat.succ b) 0]) hargs hpre
      have hexec' : freeCVerified.kernel.exec [.ptr (Nat.succ b) 0] m =
          .ok .undef (Mem.free m (Nat.succ b)) := by
        simpa [freeCVerified] using freeC_exec_live hb hlive
      rw [hexec'] at hexec
      cases hexec
      exact hstep

/-- A release consumes a live owned base pointer and invalidates it. -/
theorem free_consumes {m : Mem} {b : Block} {blk : Alloc} (hlive : m.blocks b = some blk)
    (hb : b ≠ 0) :
    Owned m (.ptr b 0) ∧ ¬ Owned (Mem.free m b) (.ptr b 0) := by
  constructor
  · exact ⟨b, blk, rfl, hb, hlive⟩
  · rintro ⟨b', blk', heq, hb', hblock⟩
    cases heq
    simp [Mem.free] at hblock

/-- A release preserves ownership of every unrelated live block. -/
theorem free_preserves_other {m : Mem} {b x : Block} {blkx : Alloc}
    (hx0 : x ≠ 0) (hne : x ≠ b) (hx : m.blocks x = some blkx) :
    Owned (Mem.free m b) (.ptr x 0) := by
  exact ⟨x, blkx, rfl, hx0, by simp [Mem.free, hne, hx]⟩

/-! ## `reallocf_T`: the moving reallocation -/

/-- The pinned `uid_t` is 32 bits. -/
def uidSize : Nat := 4

/-- The wrapper's `(n) ?: 1` normalization on the element count. -/
def normalizeCount (n : Nat) : Nat := if n = 0 then 1 else n

/-- The requested byte count, with the zero-count normalization. -/
def reallocSize (n : Nat) : Nat := normalizeCount n * uidSize

/-- The requested element count: one non-negative integer argument after the
pointer. -/
def reallocfCountOf (args : List Val) : Option Nat :=
  match args with
  | [_, .int n] => if 0 ≤ n then some n.toNat else none
  | _ => none

/-- The source of a reallocation: null input is `(0, Alloc.fresh 0)`; a live
base pointer is its block; anything else is out of contract. -/
def reallocfSource (args : List Val) (m : Mem) : Option (Block × Alloc) :=
  match args with
  | [p, _] =>
      match p with
      | .ptr 0 0 => some (0, Alloc.fresh 0)
      | .ptr b 0 => (m.blocks b).map (fun blk => (b, blk))
      | _ => none
  | _ => none

/-- Null input names the empty source. -/
theorem reallocfSource_null (m : Mem) (q : Val) :
    reallocfSource [.ptr 0 0, q] m = some (0, Alloc.fresh 0) := by
  simp [reallocfSource]

/-- A non-null live source's block is live. -/
theorem reallocfSource_live {args : List Val} {m : Mem} {b : Block} {src : Alloc}
    (h : reallocfSource args m = some (b, src)) (hb : b ≠ 0) :
    m.blocks b = some src := by
  match args with
  | [] => simp [reallocfSource] at h
  | [_] => simp [reallocfSource] at h
  | [p, q] =>
      cases p with
      | undef => simp [reallocfSource] at h
      | int z => simp [reallocfSource] at h
      | ptr pb po =>
          cases po with
          | zero =>
              cases pb with
              | zero =>
                  simp only [reallocfSource] at h
                  cases h
                  exact absurd rfl hb
              | succ pb =>
                  simp only [reallocfSource] at h
                  cases hblk : m.blocks (Nat.succ pb) with
                  | none => simp [hblk] at h
                  | some blk =>
                      simp only [hblk] at h
                      cases h
                      exact hblk
          | succ po => simp [reallocfSource] at h
  | _ :: _ :: _ :: _ => simp [reallocfSource] at h

/-- `reallocf`'s computable precondition: an admitted count and a source. -/
def reallocfPre (args : List Val) (m : Mem) : Bool :=
  (reallocfCountOf args).isSome && (reallocfSource args m).isSome

/-- `reallocf`'s postcondition: either the moved block, or the null pointer
with the original released on failure. -/
def reallocfPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ n : Nat, reallocfCountOf args = some n ∧
    ∃ b : Block, ∃ src : Alloc, reallocfSource args m = some (b, src) ∧
      ((reallocSize n ≤ u64Max ∧ Mem.nextFresh m = true ∧
          v = .ptr (Mem.reallocTo m b src (reallocSize n)).2 0 ∧
          m' = (Mem.reallocTo m b src (reallocSize n)).1)
       ∨ (¬ (reallocSize n ≤ u64Max ∧ Mem.nextFresh m = true) ∧
          v = .ptr 0 0 ∧ m' = Mem.releaseBlock m b))

/-- `reallocf` as an extern kernel: always moves on success, releases the
original on failure. -/
def reallocfKernel : Kernel where
  name := "reallocf"
  pre := reallocfPre
  exec := fun args m =>
    match reallocfCountOf args with
    | none => .fault .undefinedValue
    | some n =>
        match reallocfSource args m with
        | none => .fault .invalidPointer
        | some (b, src) =>
            if reallocSize n ≤ u64Max ∧ Mem.nextFresh m = true then
              .ok (.ptr (Mem.reallocTo m b src (reallocSize n)).2 0)
                (Mem.reallocTo m b src (reallocSize n)).1
            else .ok (.ptr 0 0) (Mem.releaseBlock m b)
  post := reallocfPost

/-- `reallocf` meets its named contract for every argument list meeting its
precondition. This is an environment contract: no `newuidmap` execution
reaches `reallocf_T`, so no call rule is claimed. -/
theorem reallocfKernel_satisfies : Kernel.Satisfies reallocfKernel := by
  intro args m hpre
  change reallocfPre args m = true at hpre
  unfold reallocfPre at hpre
  rw [Bool.and_eq_true] at hpre
  obtain ⟨hcount, hsrc⟩ := hpre
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hcount
  obtain ⟨⟨b, src⟩, hbsrc⟩ := Option.isSome_iff_exists.mp hsrc
  by_cases hadm : reallocSize n ≤ u64Max ∧ Mem.nextFresh m = true
  · refine ⟨.ptr (Mem.reallocTo m b src (reallocSize n)).2 0,
      (Mem.reallocTo m b src (reallocSize n)).1, ?_, ?_⟩
    · simp [reallocfKernel, hn, hbsrc, hadm]
    · change reallocfPost args m _ _
      unfold reallocfPost
      exact ⟨n, hn, b, src, hbsrc, Or.inl ⟨hadm.1, hadm.2, rfl, rfl⟩⟩
  · refine ⟨.ptr 0 0, Mem.releaseBlock m b, ?_, ?_⟩
    · simp [reallocfKernel, hn, hbsrc, hadm]
    · change reallocfPost args m _ _
      unfold reallocfPost
      exact ⟨n, hn, b, src, hbsrc, Or.inr ⟨hadm, rfl, rfl⟩⟩

/-- `reallocf` as a verified kernel value. -/
def reallocfVerified : VerifiedKernel := ⟨reallocfKernel, reallocfKernel_satisfies⟩

/-- The success contract: the moved block's base pointer, the advanced next
identity, the common prefix, the undefined tail, no cell at or beyond the new
extent, writability, and the frame excluding the new block and the old one. -/
theorem reallocf_success {args : List Val} {m : Mem} {v : Val} {m' : Mem} {n : Nat}
    {b : Block} {src : Alloc}
    (hcount : reallocfCountOf args = some n) (hsrc : reallocfSource args m = some (b, src))
    (hadm : reallocSize n ≤ u64Max ∧ Mem.nextFresh m = true)
    (h : reallocfKernel.exec args m = .ok v m') :
    v = .ptr (Mem.reallocTo m b src (reallocSize n)).2 0 ∧
      m' = (Mem.reallocTo m b src (reallocSize n)).1 ∧
      m'.next = m.next + 1 ∧
      (∀ x : Block, x ≠ m.next → x ≠ b → m'.blocks x = m.blocks x) ∧
      (∃ blk : Alloc, m'.blocks m.next = some blk ∧ blk.size = reallocSize n ∧
        (∀ o : Offset, o < reallocSize n → o < src.size →
            m'.cell? m.next o = some (src.data o)) ∧
        (∀ o : Offset, src.size ≤ o → o < reallocSize n →
            m'.cell? m.next o = some .undef) ∧
        (∀ o : Offset, reallocSize n ≤ o → m'.cell? m.next o = none) ∧
        (∀ o : Offset, o < reallocSize n → blk.writable o = true)) := by
  have hexec : reallocfKernel.exec args m =
      .ok (.ptr (Mem.reallocTo m b src (reallocSize n)).2 0)
        (Mem.reallocTo m b src (reallocSize n)).1 := by
    simp [reallocfKernel, hcount, hsrc, hadm]
  rw [hexec] at h
  cases h
  have hnext : Mem.nextFresh m = true := hadm.2
  have hbne : b ≠ m.next := by
    intro hb
    by_cases hb0 : b = 0
    · have : m.next = 0 := by rw [← hb]; exact hb0
      exact absurd this (Nat.ne_of_gt (Mem.nextFresh_pos hnext))
    · have hlive := reallocfSource_live hsrc hb0
      rw [hb, Mem.nextFresh_blocks hnext] at hlive
      simp at hlive
  refine ⟨rfl, rfl, Mem.reallocTo_next m b src (reallocSize n), ?_, ?_⟩
  · intro x hx1 hx2
    exact Mem.reallocTo_blocks_other hx1 hx2
  · refine ⟨Alloc.prefixOf src (reallocSize n), Mem.reallocTo_blocks_new hbne, rfl, ?_, ?_, ?_, ?_⟩
    · intro o ho1 ho2
      rw [Mem.reallocTo_cell_new hbne ho1]
      exact congrArg some (Alloc.prefixOf_data_lt ho1 ho2)
    · intro o ho1 ho2
      rw [Mem.reallocTo_cell_new hbne ho2]
      exact congrArg some (Alloc.prefixOf_data_src_le ho1)
    · intro o ho
      simp [Mem.cell?, Mem.reallocTo_blocks_new hbne, Alloc.prefixOf, Nat.not_lt.mpr ho]
    · intro o _
      simp [Alloc.prefixOf]

/-- The common prefix survives the move: every byte below the old extent and
the new extent is the source's byte. -/
theorem reallocf_prefix {m : Mem} {b : Block} {src : Alloc} {size : Nat}
    (hsrc : m.blocks b = some src) (hnext : Mem.nextFresh m = true) :
    ∀ i : Offset, i < size → i < src.size →
      (Mem.reallocTo m b src size).1.cell? (Mem.reallocTo m b src size).2 i = m.cell? b i := by
  intro i hi his
  have hbne : b ≠ m.next := by
    intro hb
    rw [hb, Mem.nextFresh_blocks hnext] at hsrc
    simp at hsrc
  have hcell : (Mem.reallocTo m b src size).1.cell? (Mem.reallocTo m b src size).2 i =
      some ((Alloc.prefixOf src size).data i) := Mem.reallocTo_cell_new hbne hi
  rw [hcell]
  have hR : m.cell? b i = some (src.data i) := by
    simp [Mem.cell?, hsrc, his]
  rw [hR]
  exact congrArg some (Alloc.prefixOf_data_lt hi his)

/-- Every old alias is invalid after the move: the old base pointer is not
owned. -/
theorem reallocf_aliases_invalid {m : Mem} {b : Block} {src : Alloc} {size : Nat}
    (hb : b ≠ 0) {o : Offset} :
    ¬ Owned (Mem.reallocTo m b src size).1 (.ptr b o) := by
  rintro ⟨b', blk, heq, hb', hblock⟩
  cases heq
  have hnone : (Mem.reallocTo m b src size).1.blocks b = none := by
    show (Mem.releaseBlock (Mem.allocPrefix m src size).1 b).blocks b = none
    rw [Mem.releaseBlock_blocks_self hb]
  rw [hnone] at hblock
  simp at hblock

/-! ## `reallocf_T`: failure, null input, zero size -/

/-- On failure the call returns the null pointer and releases the original. -/
theorem reallocf_failure {args : List Val} {m : Mem} {v : Val} {m' : Mem} {n : Nat}
    {b : Block} {src : Alloc}
    (hcount : reallocfCountOf args = some n) (hsrc : reallocfSource args m = some (b, src))
    (hbad : ¬ (reallocSize n ≤ u64Max ∧ Mem.nextFresh m = true))
    (h : reallocfKernel.exec args m = .ok v m') :
    v = .ptr 0 0 ∧ m' = Mem.releaseBlock m b := by
  have hexec : reallocfKernel.exec args m = .ok (.ptr 0 0) (Mem.releaseBlock m b) := by
    simp [reallocfKernel, hcount, hsrc, hbad]
  rw [hexec] at h
  cases h
  exact ⟨rfl, rfl⟩

/-- A failed reallocation of a live block kills the original, keeps the next
identity and changes no other block. -/
theorem reallocf_releases_original {args : List Val} {m : Mem} {v : Val} {m' : Mem}
    {n : Nat} {b : Block} {src : Alloc}
    (hcount : reallocfCountOf args = some n) (hsrc : reallocfSource args m = some (b, src))
    (hbad : ¬ (reallocSize n ≤ u64Max ∧ Mem.nextFresh m = true)) (hb : b ≠ 0)
    (h : reallocfKernel.exec args m = .ok v m') :
    m'.blocks b = none ∧ m'.next = m.next ∧
      (∀ x : Block, x ≠ b → m'.blocks x = m.blocks x) := by
  obtain ⟨-, hm⟩ := reallocf_failure hcount hsrc hbad h
  rw [hm]
  exact ⟨Mem.releaseBlock_blocks_self hb, Mem.releaseBlock_next m b,
    fun x hx => Mem.releaseBlock_blocks_other hx⟩

/-- Null input is an allocation: the installed block is wholly undefined on
the requested extent, so the common prefix is empty. -/
theorem reallocf_null_input {m : Mem} {n : Nat} :
    ∀ o : Offset, o < reallocSize n →
      (Mem.reallocTo m 0 (Alloc.fresh 0) (reallocSize n)).1.cell?
        (Mem.reallocTo m 0 (Alloc.fresh 0) (reallocSize n)).2 o = some .undef := by
  intro o ho
  change (Mem.reallocTo m 0 (Alloc.fresh 0) (reallocSize n)).1.cell? m.next o = some .undef
  simp [Mem.cell?, Mem.reallocTo_blocks_new_null, Alloc.prefixOf, Alloc.fresh, ho]

/-- The `?: 1` normalization: a zero count still allocates one element. -/
theorem reallocf_zero_size {m : Mem} :
    reallocSize 0 = uidSize ∧
      (Mem.reallocTo m 0 (Alloc.fresh 0) (reallocSize 0)).1.cell?
        (Mem.reallocTo m 0 (Alloc.fresh 0) (reallocSize 0)).2 0 = some .undef := by
  constructor
  · simp [reallocSize, normalizeCount, uidSize]
  · change (Mem.reallocTo m 0 (Alloc.fresh 0) (reallocSize 0)).1.cell? m.next 0 = some .undef
    simp [Mem.cell?, Mem.reallocTo_blocks_new_null, Alloc.prefixOf, Alloc.fresh,
      reallocSize, normalizeCount, uidSize]

/-! ## Disjointness of the buffer and the mapping array -/

/-- The buffer's block is the mapping array's identity plus one. -/
theorem buffer_map_blocks_distinct {m : Mem} {ranges szb : Nat} :
    (Mem.allocZeroed m (mapRangeArrayExtent ranges)).2 ≠
      (Mem.allocPrefix (Mem.allocZeroed m (mapRangeArrayExtent ranges)).1
        (Alloc.fresh 0) szb).2 := by
  simp only [Mem.allocZeroed, Mem.allocPrefix]
  exact Nat.ne_of_lt (Nat.lt_succ_self _)

/-- Allocating the buffer leaves every mapping cell unchanged, so formatting
cannot perturb the verified rows. -/
theorem buffer_map_frame {m : Mem} {ranges szb : Nat} {o : Offset} :
    Mem.cell? (Mem.allocPrefix (Mem.allocZeroed m (mapRangeArrayExtent ranges)).1
        (Alloc.fresh 0) szb).1
        (Mem.allocZeroed m (mapRangeArrayExtent ranges)).2 o =
      Mem.cell? (Mem.allocZeroed m (mapRangeArrayExtent ranges)).1
        (Mem.allocZeroed m (mapRangeArrayExtent ranges)).2 o := by
  have hne : (Mem.allocZeroed m (mapRangeArrayExtent ranges)).2
      ≠ (Mem.allocZeroed m (mapRangeArrayExtent ranges)).1.next := by
    simp only [Mem.allocZeroed]
    exact Nat.ne_of_lt (Nat.lt_succ_self _)
  have hblocks := Mem.allocPrefix_blocks_other
    (m := (Mem.allocZeroed m (mapRangeArrayExtent ranges)).1)
    (src := Alloc.fresh 0) (size := szb) hne
  simp [Mem.cell?, hblocks]

/-! ## Checked witnesses -/

/-- A heap whose next identity `1` is already live: both allocators refuse. -/
def occupiedHeap : Mem :=
  { blocks := fun x => if x = 1 then some (Alloc.fresh 4) else none, next := 1 }

/-- The `calloc` refusal witness: a refused call returns the null pointer and
leaves the heap unchanged. -/
theorem calloc_refusal_witness :
    callocKernel.exec [.int 2] occupiedHeap = .ok (.ptr 0 0) occupiedHeap := by
  have hsize : callocSizeOf [.int 2] = some 48 := by
    simp [callocSizeOf, allocSizeOf, mapRangeArrayExtent, mapRangeSize]
  have hfresh : Mem.nextFresh occupiedHeap = false := by
    decide
  simp [callocKernel, hsize, hfresh]

/-- The allocation-failure witness: `xmalloc` faults out of contract rather
than returning a value. -/
theorem xmalloc_failure_witness :
    xmallocKernel.exec [.int 4] occupiedHeap = .fault .invalidPointer := by
  have hpre : allocPre [.int 4] occupiedHeap = false := by
    decide
  simp [xmallocKernel, hpre]

/-- The mapping array of the composed trace: two records, 48 zeroed bytes. -/
def traceMapHeap : Mem := (Mem.allocZeroed Mem.empty (mapRangeArrayExtent 2)).1

/-- The trace's mapping block. -/
def traceMapBlock : Block := (Mem.allocZeroed Mem.empty (mapRangeArrayExtent 2)).2

/-- The trace's buffer heap: a `bufSize 2`-byte undefined allocation. -/
def traceBufHeap : Mem := (Mem.alloc traceMapHeap (bufSize 2)).1

/-- The trace's buffer block. -/
def traceBufBlock : Block := (Mem.alloc traceMapHeap (bufSize 2)).2

/-- The trace's buffer after writing the formatted bytes `[49, 50]`. -/
def traceWritten : Mem :=
  match traceBufHeap.writeBytes traceBufBlock 0 [49, 50] with
  | .ok m => m
  | .error _ => traceBufHeap

/-- The trace's heap after releasing the mapping array and the buffer. -/
def traceReleased : Mem :=
  Mem.releaseBlock (Mem.releaseBlock traceWritten traceMapBlock) traceBufBlock

/-- The composed trace: zeroed allocation, undefined allocation, a formatted
byte write, the frame on the mapping array, and both releases. -/
theorem allocWriteFree_trace :
    traceMapBlock = 1 ∧ traceBufBlock = 2 ∧
      traceBufHeap.writeBytes traceBufBlock 0 [49, 50] = .ok traceWritten ∧
      Mem.InitializedRange traceWritten traceBufBlock 0 2 ∧
      (∀ o : Offset, o < mapRangeArrayExtent 2 →
          traceMapHeap.cell? traceMapBlock o = some (.byte 0)) ∧
      traceWritten.cell? traceMapBlock 0 = some (.byte 0) ∧
      traceReleased.blocks traceMapBlock = none ∧
      traceReleased.blocks traceBufBlock = none ∧
      traceReleased.next = 3 := by
  have hmap : traceMapBlock = 1 := by
    simp [traceMapBlock, Mem.allocZeroed, Mem.empty]
  have hbuf : traceBufBlock = 2 := by
    simp [traceBufBlock, traceBufHeap, traceMapHeap, Mem.alloc, Mem.allocZeroed, Mem.empty]
  have hwrite : traceBufHeap.writeBytes traceBufBlock 0 [49, 50] = .ok traceWritten := by
    simp [traceWritten, Mem.writeBytes, traceBufHeap, traceBufBlock, traceMapHeap,
      Mem.alloc, Mem.allocZeroed, Mem.empty, Alloc.fresh, Alloc.canWrite, bufSize_eq]
  refine ⟨hmap, hbuf, hwrite, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(Alloc.fresh (bufSize 2)).writeBytes 0 [49, 50], ?_, ?_, ?_⟩
    · simp [traceWritten, Mem.writeBytes, traceBufHeap, traceBufBlock, traceMapHeap,
        Mem.alloc, Mem.allocZeroed, Mem.empty, Alloc.fresh, Alloc.canWrite, bufSize_eq]
    · rw [Alloc.writeBytes_size]
      simp [Alloc.fresh, bufSize_eq]
    · intro i hi
      have hi' : i = 0 ∨ i = 1 := by omega
      rcases hi' with rfl | rfl
      · exact ⟨49, by simp [Alloc.writeBytes]⟩
      · exact ⟨50, by simp [Alloc.writeBytes]⟩
  · intro o ho
    have h48 : mapRangeArrayExtent 2 = 48 := by decide
    have ho' : o < mapRangeArrayExtent 2 := by rw [h48]; exact ho
    simp [traceMapHeap, traceMapBlock, Mem.allocZeroed, Mem.cell?, Alloc.zeroed, ho']
  · simp [traceWritten, Mem.writeBytes, traceBufHeap, traceBufBlock, traceMapHeap,
      traceMapBlock, Mem.alloc, Mem.allocZeroed, Mem.empty, Mem.cell?, Alloc.fresh,
      Alloc.zeroed, Alloc.canWrite, bufSize_eq, mapRangeArrayExtent, mapRangeSize]
  · simp [traceReleased, hmap, hbuf, Mem.releaseBlock, Mem.free]
  · simp [traceReleased, hmap, hbuf, Mem.releaseBlock, Mem.free]
  · simp [traceReleased, traceWritten, Mem.writeBytes, hmap, hbuf, traceBufHeap,
      traceMapHeap, Mem.alloc, Mem.allocZeroed, Mem.empty, Mem.releaseBlock, Mem.free,
      Alloc.fresh, Alloc.canWrite, bufSize_eq]

/-! ## Closed fixtures -/

example : mapRangeSize = 24 ∧ mapRangeUpper = 0 ∧ mapRangeLower = 8 ∧ mapRangeCount = 16 := by
  decide

example : 1 * mapRangeSize + 16 = 40 ∧ 40 < mapRangeArrayExtent 2 := by
  decide

example : callocSizeOf [.int 2] = some 48 := by
  decide

example : bufSize 2 = 133 := by
  decide

example : reallocSize 0 = 4 := by
  decide

example : ¬ Owned Mem.empty (.ptr 0 0) := by
  rintro ⟨b, blk, heq, hb, hblk⟩
  cases heq
  exact hb rfl

example : freeCKernel.exec [.ptr 0 0] Mem.empty = .ok .undef Mem.empty := rfl

example : (Mem.allocZeroed Mem.empty 24).1.load .u64 1 0 = .ok (.int 0) := by
  have hdec : Chunk.decodeBytes (List.map (fun _ => MemVal.byte 0) (List.range 8)) = some 0 := by
    decide
  have hrun : (Mem.allocZeroed Mem.empty 24).1.load .u64 1 0 =
      .ok (Chunk.decode .u64 (List.map (fun _ => MemVal.byte 0) (List.range 8))) := by
    simp [Mem.load, Mem.allocZeroed, Mem.empty, Alloc.zeroed]
  rw [hrun]
  have hdecode : Chunk.decode .u64 (List.map (fun _ => MemVal.byte 0) (List.range 8)) = .int 0 := by
    decide
  rw [hdecode]

example : reallocfKernel.exec [.ptr 1 0, .int 2] (Mem.alloc Mem.empty 4).1 =
    .ok (.ptr (Mem.reallocTo (Mem.alloc Mem.empty 4).1 1 (Alloc.fresh 4) 8).2 0)
      (Mem.reallocTo (Mem.alloc Mem.empty 4).1 1 (Alloc.fresh 4) 8).1 := rfl

example : reallocfKernel.exec [.ptr 1 0, .int 1] occupiedHeap =
    .ok (.ptr 0 0) (Mem.releaseBlock occupiedHeap 1) := rfl

example : (Mem.releaseBlock occupiedHeap 1).blocks 1 = none := by
  simp [Mem.releaseBlock, Mem.free]

end Newuidmap

end Sealean
