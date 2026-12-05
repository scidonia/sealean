/-
The C memory model: abstract blocks, byte-addressed cells that are either a
concrete byte, a fragment of a stored pointer, or undefined, per-byte write
permission, and the `load`/`store`/`alloc`/`free` operations. This is the
`Memdata.v`/`Memory.v` layer of CompCert restricted to the admitted chunks; the
block is an abstract identity, so alignment is a property of the byte offset
inside the block, not of a physical address.

A load of an undefined byte is a fault rather than an undefined value: a
contract that promises a result promises an initialized object. A load whose
bytes are a complete pointer fragment yields that pointer; bytes read as a
different type yield `Val.undef`, which faults when used.
-/

import Sealean.Core.Basic
import Sealean.Core.Ty
import Sealean.Core.Val

namespace Sealean

/-- One memory cell. `frag v q i` is the `i`-th byte of the `q`-byte
representation of `v`; only a complete, matching set of fragments decodes back
to `v`. This is CompCert's `memval`. -/
inductive MemVal where
  | undef
  | byte (b : UInt8)
  | frag (v : Val) (q : Nat) (i : Nat)
deriving Repr, DecidableEq, BEq, Inhabited

/-- A memory chunk: the access width and interpretation of a load or store. -/
inductive Chunk where
  | i8 | u8 | i16 | u16 | i32 | u32 | i64 | u64 | ptr
deriving Repr, DecidableEq, Inhabited

@[simp] theorem memval_byte_beq_undef (b : UInt8) :
    (MemVal.byte b == MemVal.undef) = false := rfl

namespace Chunk

/-- Bytes accessed. -/
def size : Chunk → Nat
  | .i8 | .u8 => 1
  | .i16 | .u16 => 2
  | .i32 | .u32 => 4
  | .i64 | .u64 | .ptr => 8

/-- Required byte alignment. -/
def align (c : Chunk) : Nat := c.size

/-- Whether the chunk interprets its bytes as signed. -/
def signed : Chunk → Bool
  | .i8 | .i16 | .i32 | .i64 => true
  | _ => false

/-- The pointer chunk. -/
def isPtr : Chunk → Bool
  | .ptr => true
  | _ => false

/-- The C type a chunk reads or writes. -/
def ty : Chunk → Ty
  | .i8 => .i8 | .u8 => .u8 | .i16 => .i16 | .u16 => .u16
  | .i32 => .i32 | .u32 => .u32 | .i64 => .i64 | .u64 => .u64
  | .ptr => .ptr .void

/-- The chunk for a C type, when the type is stored as one scalar access. -/
def ofTy? : Ty → Option Chunk
  | .bool | .u8 => some .u8
  | .i8 => some .i8
  | .u16 => some .u16
  | .i16 => some .i16
  | .u32 => some .u32
  | .i32 => some .i32
  | .u64 => some .u64
  | .i64 => some .i64
  | .ptr _ => some .ptr
  | _ => none

/-- The mathematical integer the chunk interprets a raw word as. -/
def interpret (c : Chunk) (x : Int) : Int :=
  if c.signed then Val.signedValue (8 * c.size) x
  else Val.normalize (8 * c.size) x

/-- Little-endian byte encoding of the low `c.size` bytes of an integer. -/
def encodeInt (c : Chunk) (x : Int) : List MemVal :=
  (List.range c.size).map fun i =>
    MemVal.byte (UInt8.ofNat ((x / ((256 : Int) ^ i)) % 256).toNat)

/-- Little-endian reassembly of a byte list; `none` when any cell is not a
concrete byte. -/
def decodeBytes : List MemVal → Option Int
  | [] => some 0
  | .byte b :: rest => (decodeBytes rest).map fun r => (b.toNat : Int) + 256 * r
  | _ => none

/-- Encode a value for a chunk. A pointer is stored as fragments only in the
pointer chunk; an integer chunk over a pointer stores undefined cells, and a
pointer chunk over an integer does the same. -/
def encode (c : Chunk) (v : Val) : List MemVal :=
  match c, v with
  | .ptr, .ptr b o => (List.range 8).map fun i => .frag (.ptr b o) 8 i
  | .ptr, _ => List.replicate 8 .undef
  | _, .int x => encodeInt c x
  | _, _ => List.replicate c.size .undef

/-- Decode a full cell list. A complete, matching pointer fragment list decodes
to the pointer; all-byte cells decode to an integer; anything else is
undefined. -/
def decode (c : Chunk) (cells : List MemVal) : Val :=
  match c, cells with
  | .ptr, .frag v 8 _ :: _ =>
      if cells = (List.range 8).map (fun i => MemVal.frag v 8 i) then v else .undef
  | .ptr, _ => .undef
  | _, _ =>
      match decodeBytes cells with
      | some x => .int (c.interpret x)
      | none => .undef

@[simp] theorem size_i8 : size .i8 = 1 := rfl
@[simp] theorem size_u8 : size .u8 = 1 := rfl
@[simp] theorem size_i16 : size .i16 = 2 := rfl
@[simp] theorem size_u16 : size .u16 = 2 := rfl
@[simp] theorem size_i32 : size .i32 = 4 := rfl
@[simp] theorem size_u32 : size .u32 = 4 := rfl
@[simp] theorem size_i64 : size .i64 = 8 := rfl
@[simp] theorem size_u64 : size .u64 = 8 := rfl
@[simp] theorem size_ptr : size .ptr = 8 := rfl

@[simp] theorem align_i8 : align .i8 = 1 := rfl
@[simp] theorem align_u8 : align .u8 = 1 := rfl
@[simp] theorem align_i16 : align .i16 = 2 := rfl
@[simp] theorem align_u16 : align .u16 = 2 := rfl
@[simp] theorem align_i32 : align .i32 = 4 := rfl
@[simp] theorem align_u32 : align .u32 = 4 := rfl
@[simp] theorem align_i64 : align .i64 = 8 := rfl
@[simp] theorem align_u64 : align .u64 = 8 := rfl
@[simp] theorem align_ptr : align .ptr = 8 := rfl

@[simp] theorem signed_i8 : signed .i8 = true := rfl
@[simp] theorem signed_i16 : signed .i16 = true := rfl
@[simp] theorem signed_i32 : signed .i32 = true := rfl
@[simp] theorem signed_i64 : signed .i64 = true := rfl
@[simp] theorem signed_u8 : signed .u8 = false := rfl
@[simp] theorem signed_u16 : signed .u16 = false := rfl
@[simp] theorem signed_u32 : signed .u32 = false := rfl
@[simp] theorem signed_u64 : signed .u64 = false := rfl
@[simp] theorem signed_ptr : signed .ptr = false := rfl

end Chunk

/-- An allocation: its extent, its per-byte contents, and its per-byte write
permission. Every in-extent byte is readable; `writable` decides stores. -/
structure Alloc where
  size : Nat
  data : Nat → MemVal
  writable : Nat → Bool

namespace Alloc

/-- A fresh allocation of `size` bytes: wholly undefined and wholly writable. -/
def fresh (size : Nat) : Alloc :=
  { size := size, data := fun _ => .undef, writable := fun _ => true }

/-- Replace the byte range `[off, off + vals.length)` with `vals`. -/
def writeRange (blk : Alloc) (off : Nat) (vals : List MemVal) : Alloc :=
  { blk with
    data := fun j =>
      if off ≤ j ∧ j < off + vals.length then vals.getD (j - off) (blk.data j)
      else blk.data j }

/-- Every byte of the range is writable. -/
def canWrite (blk : Alloc) (off : Nat) (len : Nat) : Bool :=
  (List.range len).all (fun i => blk.writable (off + i))

theorem writeRange_size (blk : Alloc) (off : Nat) (vals : List MemVal) :
    (blk.writeRange off vals).size = blk.size := rfl

theorem writeRange_at (blk : Alloc) (off : Nat) (vals : List MemVal)
    {i : Nat} (hi : i < vals.length) :
    (blk.writeRange off vals).data (off + i) = vals.getD i .undef := by
  unfold writeRange
  have hmem : off ≤ off + i ∧ off + i < off + vals.length := by omega
  have hidx : off + i - off = i := by omega
  simp [hmem, hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem writeRange_zero (blk : Alloc) (off : Nat) (vals : List MemVal)
    (h : 0 < vals.length) :
    (blk.writeRange off vals).data off = vals.getD 0 .undef := by
  simpa using writeRange_at blk off vals (i := 0) h

theorem writeRange_out (blk : Alloc) (off : Nat) (vals : List MemVal)
    {j : Nat} (hj : ¬ (off ≤ j ∧ j < off + vals.length)) :
    (blk.writeRange off vals).data j = blk.data j := by
  unfold writeRange
  simp [hj]

end Alloc

/-- A heap: a partial map from block identity to allocation, plus the next
fresh identity. Block `0` is the null block. -/
structure Mem where
  blocks : Block → Option Alloc
  next : Block

namespace Mem

/-- The empty heap. -/
def empty : Mem := { blocks := fun _ => none, next := 1 }

/-- The allocation at a block, if live. -/
def block? (m : Mem) (b : Block) : Option Alloc := m.blocks b

/-- The cell at a byte, or `none` when the block is dead or the offset is out of
its extent. -/
def cell? (m : Mem) (b : Block) (o : Offset) : Option MemVal :=
  match m.blocks b with
  | none => none
  | some blk => if o < blk.size then some (blk.data o) else none

/-- A byte range lies within a live block. -/
def inBounds (m : Mem) (b : Block) (o : Offset) (len : Nat) : Bool :=
  match m.blocks b with
  | none => false
  | some blk => decide (o + len ≤ blk.size)

/-- A byte range is writable. -/
def writable (m : Mem) (b : Block) (o : Offset) (len : Nat) : Bool :=
  match m.blocks b with
  | none => false
  | some blk => blk.canWrite o len

/-- Allocate `size` fresh, wholly undefined, wholly writable bytes. The new
block is `m.next`; identities are never reused. -/
def alloc (m : Mem) (size : Nat) : Mem × Block :=
  let b := m.next
  ({ blocks := fun x => if x = b then some (Alloc.fresh size) else m.blocks x,
     next := b + 1 }, b)

/-- Release a block. A pointer to it is invalid afterwards. -/
def free (m : Mem) (b : Block) : Mem :=
  { m with blocks := fun x => if x = b then none else m.blocks x }

/-- Store a value at a byte offset. The access must be in bounds, aligned for
the chunk, and writable throughout; otherwise it faults and the heap is
unchanged. -/
def store (m : Mem) (c : Chunk) (b : Block) (o : Offset) (v : Val) : Except Fault Mem :=
  match m.blocks b with
  | none => .error .invalidPointer
  | some blk =>
      if o + c.size > blk.size then .error .outOfBounds
      else if o % c.align ≠ 0 then .error .misaligned
      else if !blk.canWrite o c.size then .error .readOnly
      else
        .ok { m with
              blocks := fun x =>
                if x = b then some (blk.writeRange o (c.encode v)) else m.blocks x }

/-- Load a value from a byte offset. The access must be in bounds, aligned for
the chunk, and initialized throughout; bytes read as a different type produce
`Val.undef`. -/
def load (m : Mem) (c : Chunk) (b : Block) (o : Offset) : Except Fault Val :=
  match m.blocks b with
  | none => .error .invalidPointer
  | some blk =>
      if o + c.size > blk.size then .error .outOfBounds
      else if o % c.align ≠ 0 then .error .misaligned
      else
        let cells := (List.range c.size).map (fun i => blk.data (o + i))
        if cells.any (fun cell => cell == .undef) then .error .uninitializedRead
        else .ok (c.decode cells)

/-- Pointer addition inside the block. The one-past-end offset is a valid
pointer value (it is not dereferenceable); anything further is a fault. Null
arithmetic is a fault. -/
def ptrAdd (m : Mem) (p : Val) (k : Int) : Except Fault Val :=
  match p with
  | .ptr b o =>
      let o' := (o : Int) + k
      if o' < 0 then .error .outOfBounds
      else
        match m.blocks b with
        | none => .error .invalidPointer
        | some blk => if o'.toNat ≤ blk.size then .ok (.ptr b o'.toNat)
                      else .error .outOfBounds
  | _ => .error .undefinedValue

/-- Two heaps have the same live blocks. -/
def sameBlocks (m m' : Mem) : Prop := ∀ b, m.blocks b = m'.blocks b

/-- The heap a `u8` store of 42 at `(b, o)` produces, given the block it writes
into. Naming it lets the store and its consequences be stated separately. -/
def stored (m : Mem) (blk : Alloc) (b : Block) (o : Offset) : Mem :=
  { m with
    blocks := fun x =>
      if x = b then some (blk.writeRange o (Chunk.encode .u8 (.int 42))) else m.blocks x }

/-- A `u8` store of 42 succeeds exactly when the range is in bounds, aligned
and writable, and produces `stored`. -/
theorem store_eq_stored {m : Mem} {blk : Alloc} {b : Block} {o : Offset}
    (hblk : m.blocks b = some blk) (hb : o + 1 ≤ blk.size)
    (hw : blk.canWrite o 1 = true) :
    m.store .u8 b o (.int 42) = .ok (stored m blk b o) := by
  have hmod : o % 1 = 0 := Nat.mod_one o
  have hnot : ¬ o + 1 > blk.size := Nat.not_lt.mpr hb
  simp [store, stored, hblk, hnot, hmod, hw]

/-- A byte store followed by a byte load at the same address returns the stored
value. -/
theorem stored_load {m : Mem} {blk : Alloc} {b : Block} {o : Offset}
    (hb : o + 1 ≤ blk.size) :
    (stored m blk b o).load .u8 b o = .ok (.int 42) := by
  have hmod : o % 1 = 0 := Nat.mod_one o
  simp [stored, load, Alloc.writeRange_size, Nat.not_lt.mpr hb, hmod,
    Chunk.encode, Chunk.encodeInt, Chunk.decode, Chunk.decodeBytes,
    Chunk.interpret, Val.normalize, Alloc.writeRange_zero]

/-- A byte store leaves every other block's cells unchanged. -/
theorem stored_cell_other {m : Mem} {blk : Alloc} {b b' : Block} {o j : Offset}
    (hne : b' ≠ b) :
    (stored m blk b o).cell? b' j = m.cell? b' j := by
  simp [stored, cell?, hne]

/-- A byte store leaves the written block's cells outside the written range
unchanged. -/
theorem stored_cell_same_out {m : Mem} {blk : Alloc} {b : Block} {o j : Offset}
    (hblk : m.blocks b = some blk) (hj : ¬ (o ≤ j ∧ j < o + 1)) :
    (stored m blk b o).cell? b j = m.cell? b j := by
  have hlen : (Chunk.encode .u8 (.int 42)).length = 1 := by
    simp [Chunk.encode, Chunk.encodeInt]
  have hout : ¬ (o ≤ j ∧ j < o + (Chunk.encode .u8 (.int 42)).length) := by
    simpa [hlen] using hj
  simp [stored, cell?, hblk, Alloc.writeRange_size, Alloc.writeRange_out, hout]

end Mem

end Sealean
