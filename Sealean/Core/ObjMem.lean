/-
Effective-type memory over the core heap: typed scalar accesses, byte views,
bitfield read-modify-write, aggregate initializers and compound literals, and
the varargs cursor.

This is a self-contained layer over `Sealean.Mem`/`Sealean.Val`: it records a
per-byte effective type beside the heap but does not impose C's aliasing rules
as a dynamic check. A load interprets the bytes at the requested type, as `Mem`
already does, so a signed chunk's load is its signed interpretation and the
scalar law is the decoded value `encoded t v`.
-/

import Sealean.Core.OTy
import Sealean.Core.Mem
import Sealean.Core.Val

namespace Sealean.C.Obj

/-- A typed location: a block and a byte offset inside it. -/
structure Ref where
  block : Block
  off : Offset
deriving Repr, DecidableEq, BEq, Inhabited

/-- A heap with a per-byte effective-type annotation. The annotation is a record
of the object model; a load does not enforce it. -/
structure ObjMem where
  mem : Mem
  eff : Block → Offset → Option OTy

/-- Store a scalar value at a reference. The type must have a chunk; the store
is the chunk store, and the written byte range takes the stored type as its
effective type, leaving the annotation elsewhere unchanged. -/
def storeScalar (m : ObjMem) (r : Ref) (t : OTy) (v : Val) : Except Fault ObjMem :=
  match chunkOf? t with
  | none => .error .badChunk
  | some c =>
      match m.mem.store c r.block r.off v with
      | .error f => .error f
      | .ok mem' =>
          .ok
            { mem := mem'
              eff := fun b o =>
                if b = r.block ∧ r.off ≤ o ∧ o < r.off + sizeOf t then some t
                else m.eff b o }

/-- Load a scalar value at a reference. The load interprets the bytes at the
requested type; it does not consult the effective-type annotation. -/
def loadScalar (m : ObjMem) (r : Ref) (t : OTy) : Except Fault Val :=
  match chunkOf? t with
  | none => .error .badChunk
  | some c => m.mem.load c r.block r.off

/-- The memory cells of `len` bytes, as a byte view. A dead block or a range
outside its extent faults `outOfBounds`; an undefined cell faults
`uninitializedRead`. -/
def byteView (m : ObjMem) (r : Ref) (len : Nat) : Except Fault (List MemVal) :=
  let cells := (List.range len).map (fun i => m.mem.cell? r.block (r.off + i))
  if cells.any (fun c => c == none) then .error .outOfBounds
  else
    let vals := cells.map (fun c => c.getD .undef)
    if vals.any (fun v => v == .undef) then .error .uninitializedRead
    else .ok vals

/-- Write a list of memory cells as raw bytes. The range must be in bounds and
writable; the written range loses its effective-type annotation. -/
def storeBytes (m : ObjMem) (r : Ref) (vals : List MemVal) : Except Fault ObjMem :=
  match m.mem.blocks r.block with
  | none => .error .invalidPointer
  | some blk =>
      if r.off + vals.length > blk.size then .error .outOfBounds
      else if !blk.canWrite r.off vals.length then .error .readOnly
      else
        .ok
          { mem :=
              { m.mem with
                blocks := fun x =>
                  if x = r.block then some (blk.writeRange r.off vals)
                  else m.mem.blocks x }
            eff := fun b o =>
              if b = r.block ∧ r.off ≤ o ∧ o < r.off + vals.length then none
              else m.eff b o }

/-- A bitfield access fits one byte and has positive width. -/
def bitFits (bit width : Nat) : Bool :=
  decide (bit + width ≤ 8) && decide (0 < width)

/-- Extract `width` bits at `bit` from the byte at `(b, o)`; a field crossing
the byte or a zero width is refused. -/
def loadBit (m : ObjMem) (b : Block) (o : Offset) (bit width : Nat) :
    Except Fault Nat :=
  if !bitFits bit width then .error .badChunk
  else
    match m.mem.load .u8 b o with
    | .error f => .error f
    | .ok v =>
        match v with
        | .int x => .ok ((x.toNat >>> bit) &&& ((1 <<< width) - 1))
        | _ => .error .undefinedValue

/-- Insert `width` bits at `bit` into the byte at `(b, o)` as a
read-modify-write, preserving the other bits of the byte. -/
def storeBit (m : ObjMem) (b : Block) (o : Offset) (bit width : Nat) (v : Nat) :
    Except Fault ObjMem :=
  if !bitFits bit width then .error .badChunk
  else
    match m.mem.load .u8 b o with
    | .error f => .error f
    | .ok cell =>
        match cell with
        | .int x =>
            let cur := x.toNat
            let fieldMask := (1 <<< width) - 1
            let curBits := (cur >>> bit) &&& fieldMask
            let nv := cur - (curBits <<< bit) + ((v &&& fieldMask) <<< bit)
            match m.mem.store .u8 b o (.int (nv : Int)) with
            | .error f => .error f
            | .ok mem' => .ok { mem := mem', eff := m.eff }
        | _ => .error .undefinedValue

/-- The packed entry for a named member of a record definition. -/
def fieldLayout? (d : RecordDef) (name : String) : Option FieldLayout :=
  match packRecord d with
  | none => none
  | some (_, _, fls) => fls.find? (fun fl => fl.name == name)

/-- One step of an initializer path. -/
inductive InitPath where
  | field (name : String)
  | index (i : Nat)
deriving Repr, DecidableEq, BEq, Inhabited

/-- An initializer entry: a path to a member and the value written there. -/
structure InitEntry where
  path : List InitPath
  value : Val
deriving Repr, DecidableEq, Inhabited

/-- The packed member at a positional index. -/
private def fieldAt? (d : RecordDef) (i : Nat) : Option FieldLayout :=
  match packRecord d with
  | none => none
  | some (_, _, fls) => fls[i]?

/-- Resolve an initializer path to a member and the next positional index. An
empty path is the next positional member; a single `.field` is designated; a
single `.index` selects by position. Any other path is unsupported. -/
private def resolvePath? (d : RecordDef) (pos : Nat) :
    List InitPath → Option (FieldLayout × Nat)
  | [] => (fieldAt? d pos).map (fun fl => (fl, pos + 1))
  | [.field name] =>
      match fieldLayout? d name with
      | some fl => some (fl, pos)
      | none => none
  | [.index i] => (fieldAt? d i).map (fun fl => (fl, pos))
  | _ => none

/-- Store one initializer value at the resolved member. A bitfield is written
through the byte read-modify-write; an ordinary member through the scalar
store. -/
private def storeField (m : ObjMem) (r : Ref) (fl : FieldLayout) (v : Val) :
    Except Fault ObjMem :=
  match fl.bitWidth with
  | some w =>
      match fl.bitOffset with
      | some bit =>
          match v with
          | .int x => storeBit m r.block (r.off + fl.offset) bit w x.toNat
          | _ => .error .undefinedValue
      | none => .error .badChunk
  | none => storeScalar m { block := r.block, off := r.off + fl.offset } fl.ty v

/-- Apply a list of initializer entries in order, so a later entry overrides an
earlier one. -/
private def initEntries (m : ObjMem) (r : Ref) (d : RecordDef) (pos : Nat) :
    List InitEntry → Except Fault ObjMem
  | [] => .ok m
  | e :: rest =>
      match resolvePath? d pos e.path with
      | none => .error .invalidCast
      | some (fl, pos') =>
          match storeField m r fl e.value with
          | .error f => .error f
          | .ok m' => initEntries m' r d pos' rest

/-- Initialize a record: zero-fill the whole packed object, then apply the
initializer entries in order. An unknown member or an unsupported path is
refused. -/
def initRecord (m : ObjMem) (r : Ref) (d : RecordDef) (es : List InitEntry) :
    Except Fault ObjMem :=
  match packRecord d with
  | none => .error .badChunk
  | some (size, _, _) =>
      match storeBytes m r (List.replicate size (.byte 0)) with
      | .error f => .error f
      | .ok m0 => initEntries m0 r d 0 es

/-- A compound literal: refuse a block already live at `next`, allocate the
packed record size at the fresh block `next`, initialize it at offset 0, and
return the fresh reference. -/
def compoundLit (m : ObjMem) (d : RecordDef) (es : List InitEntry) :
    Except Fault (ObjMem × Ref) :=
  match m.mem.block? m.mem.next with
  | some _ => .error .invalidPointer
  | none =>
      match packRecord d with
      | none => .error .badChunk
      | some (size, _, _) =>
          let (mem', b) := m.mem.alloc size
          let r : Ref := { block := b, off := 0 }
          match initRecord { mem := mem', eff := m.eff } r d es with
          | .error f => .error f
          | .ok m' => .ok (m', r)

/-- A varargs cursor: the argument list and the next index to read. This is not
a byte-level `va_list` and models no calling convention. -/
structure VaList where
  args : List Val
  idx : Nat
deriving Repr, DecidableEq, Inhabited

/-- Open a cursor at the start of an argument list. -/
def vaStart (args : List Val) : VaList :=
  { args := args, idx := 0 }

/-- Read the next argument and advance the cursor; an exhausted cursor faults
`undefinedValue`. -/
def vaArg (vl : VaList) (_t : OTy) : Except Fault (Val × VaList) :=
  match vl.args[vl.idx]? with
  | some v => .ok (v, { vl with idx := vl.idx + 1 })
  | none => .error .undefinedValue

/-- Close a cursor; the model's `va_end` has no effect. -/
def vaEnd (vl : VaList) : VaList := vl

/-! ## Memory helper lemmas -/

/-- A chunk encoding has exactly the chunk's byte length. -/
@[simp] private theorem Chunk.encode_length (c : Chunk) (v : Val) :
    (c.encode v).length = c.size := by
  cases c <;> cases v <;> simp [Chunk.encode, Chunk.encodeInt, Chunk.size]

/-- A type's size is the size of its chunk. The recursion is structural on the
enum base, which the nested-inductive `induction` tactic cannot express. -/
private theorem sizeOf_of_chunkOf? : (t : OTy) → (c : Chunk) →
    chunkOf? t = some c → sizeOf t = c.size
  | .enum _ base, c, h => sizeOf_of_chunkOf? base c h
  | .i8, c, h => by cases h; rfl
  | .u8, c, h => by cases h; rfl
  | .i16, c, h => by cases h; rfl
  | .u16, c, h => by cases h; rfl
  | .i32, c, h => by cases h; rfl
  | .u32, c, h => by cases h; rfl
  | .i64, c, h => by cases h; rfl
  | .u64, c, h => by cases h; rfl
  | .ptr _, c, h => by cases h; rfl
  | .void, c, h => by simp [chunkOf?] at h
  | .array _ _, c, h => by simp [chunkOf?] at h
  | .record _ _ _, c, h => by simp [chunkOf?] at h
  | .func _ _ _, c, h => by simp [chunkOf?] at h

/-- Mapping the lower indices of a list back to its elements recovers the list. -/
private theorem range_map_getD (l : List MemVal) (d : MemVal) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simp [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi]

/-- A successful `Mem.store` exposes the target block and its new contents. -/
private theorem Mem.store_ok {m m' : Mem} {c : Chunk} {b : Block} {o : Offset} {v : Val}
    (h : m.store c b o v = .ok m') :
    ∃ blk, m.blocks b = some blk ∧ o + c.size ≤ blk.size ∧ o % c.align = 0 ∧
      blk.canWrite o c.size = true ∧
      m' = { m with
             blocks := fun x =>
               if x = b then some (blk.writeRange o (c.encode v)) else m.blocks x } := by
  unfold Mem.store at h
  cases hblk : m.blocks b with
  | none => simp [hblk] at h
  | some blk =>
      simp only [hblk] at h
      by_cases hbound : o + c.size > blk.size
      · simp [hbound] at h
      · by_cases halign : o % c.align ≠ 0
        · simp [hbound, halign] at h
        · by_cases hwrite : !blk.canWrite o c.size
          · simp [hbound, halign, hwrite] at h
          · simp only [hbound, halign, hwrite, Except.ok.injEq] at h
            have hle : o + c.size ≤ blk.size := Nat.le_of_not_gt hbound
            have hmod : o % c.align = 0 := by
              by_cases hne : o % c.align = 0
              · exact hne
              · exact absurd hne halign
            have hcan : blk.canWrite o c.size = true := by
              cases hcw : blk.canWrite o c.size with
              | false => simp [hcw] at hwrite
              | true => rfl
            injection h with h
            exact ⟨blk, rfl, hle, hmod, hcan, h.symm⟩

/-- A successful store followed by a load of the same chunk returns the decoded
stored word. -/
private theorem Mem.store_load {m m' : Mem} {c : Chunk} {b : Block} {o : Offset}
    {v : Val} (h : m.store c b o v = .ok m')
    (henc : ∀ cell, cell ∈ c.encode v → cell ≠ MemVal.undef) :
    m'.load c b o = .ok (c.decode (c.encode v)) := by
  obtain ⟨blk, hblk, hle, hmod, _hcan, hm'⟩ := Mem.store_ok h
  subst m'
  have hblk' : ({ m with
      blocks := fun x =>
        if x = b then some (blk.writeRange o (c.encode v)) else m.blocks x } : Mem).blocks b =
      some (blk.writeRange o (c.encode v)) := by
    simp
  have hcells :
      (List.range c.size).map (fun i => (blk.writeRange o (c.encode v)).data (o + i)) =
        c.encode v := by
    rw [← Chunk.encode_length (c := c) (v := v)]
    calc
      (List.range (c.encode v).length).map
          (fun i => (blk.writeRange o (c.encode v)).data (o + i)) =
          (List.range (c.encode v).length).map
            (fun i => (c.encode v).getD i MemVal.undef) := by
        apply List.map_congr_left
        intro i hi
        exact Alloc.writeRange_at blk o (c.encode v) (by simpa using hi)
      _ = c.encode v := range_map_getD (c.encode v) MemVal.undef
  have hany :
      ((List.range c.size).map
        (fun i => (blk.writeRange o (c.encode v)).data (o + i))).any
        (fun cell => cell == MemVal.undef) = false := by
    rw [hcells]
    exact List.any_eq_false.mpr (fun cell hcell => by
      intro hbeq
      have hne := henc cell hcell
      cases cell with
      | undef => exact hne rfl
      | byte b => cases hbeq
      | frag v q i => cases hbeq)
  have hnone : ¬ ∃ x, x ∈ c.encode v ∧ (x == MemVal.undef) = true := by
    rintro ⟨x, hx, hbeq⟩
    have hne := henc x hx
    cases x with
    | undef => exact hne rfl
    | byte b => cases hbeq
    | frag v q i => cases hbeq
  simp [Mem.load, hblk', Alloc.writeRange_size, hle, hmod, hany, hnone, hcells]

/-- A store leaves every byte of the written block at or after the written range
unchanged. -/
private theorem Mem.store_cell_at {m m' : Mem} {c : Chunk} {b : Block} {o : Offset}
    {v : Val} (h : m.store c b o v = .ok m') {i : Nat} (hi : i < c.size) :
    m'.cell? b (o + i) = some ((c.encode v).getD i MemVal.undef) := by
  obtain ⟨blk, hblk, hle, _hmod, _hcan, hm'⟩ := Mem.store_ok h
  subst m'
  have hblk' : ({ m with
      blocks := fun x =>
        if x = b then some (blk.writeRange o (c.encode v)) else m.blocks x } : Mem).blocks b =
      some (blk.writeRange o (c.encode v)) := by
    simp
  have hlt : o + i < blk.size :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi o) hle
  have hlt' : o + i < (blk.writeRange o (c.encode v)).size := by
    simpa [Alloc.writeRange_size] using hlt
  simp [Mem.cell?, hblk', Alloc.writeRange_size, hlt,
    Alloc.writeRange_at blk o (c.encode v) (by simpa using hi)]

/-- A store leaves every other block's cells unchanged. -/
private theorem Mem.store_cell_other {m m' : Mem} {c : Chunk} {b : Block} {o : Offset}
    {v : Val} (h : m.store c b o v = .ok m') {b' : Block} (hne : b' ≠ b)
    {o' : Offset} : m'.cell? b' o' = m.cell? b' o' := by
  obtain ⟨blk, _hblk, _hle, _hmod, _hcan, hm'⟩ := Mem.store_ok h
  subst m'
  simp [Mem.cell?, hne]

/-- A store leaves the written block's cells outside the written range unchanged. -/
private theorem Mem.store_cell_same_out {m m' : Mem} {c : Chunk} {b : Block} {o : Offset}
    {v : Val} (h : m.store c b o v = .ok m') {o' : Offset}
    (hout : ¬ (o ≤ o' ∧ o' < o + c.size)) : m'.cell? b o' = m.cell? b o' := by
  obtain ⟨blk, hblk, _hle, _hmod, _hcan, hm'⟩ := Mem.store_ok h
  subst m'
  have hlen : (c.encode v).length = c.size := Chunk.encode_length c v
  have hout' : ¬ (o ≤ o' ∧ o' < o + (c.encode v).length) := by
    intro hc
    exact hout ⟨hc.1, by simpa [hlen] using hc.2⟩
  simp only [Mem.cell?, hblk, Alloc.writeRange_size]
  by_cases hlt : o' < blk.size
  · simp [hlt, Alloc.writeRange_size, Alloc.writeRange_out blk o (c.encode v) hout']
  · simp [hlt, Alloc.writeRange_size]

/-- A successful `storeScalar` exposes its chunk, heap and effective-type
annotation. -/
private theorem storeScalar_ok {m : ObjMem} {r : Ref} {t : OTy} {v : Val}
    {m' : ObjMem} (h : storeScalar m r t v = .ok m') :
    ∃ c mem', chunkOf? t = some c ∧ m.mem.store c r.block r.off v = .ok mem' ∧
      m' = { mem := mem'
             eff := fun b o =>
               if b = r.block ∧ r.off ≤ o ∧ o < r.off + sizeOf t then some t
               else m.eff b o } := by
  unfold storeScalar at h
  cases hc : chunkOf? t with
  | none => simp [hc] at h
  | some c =>
      simp only [hc] at h
      cases hstore : m.mem.store c r.block r.off v with
      | error f => simp [hstore] at h
      | ok mem' =>
          simp only [hstore, Except.ok.injEq] at h
          exact ⟨c, mem', rfl, hstore, h.symm⟩

/-! ## Proof helpers

The chunk-level facts the scalar laws rest on: a pointer chunk decodes its own
encoding, and an enum type is its base type's chunk. -/

/-- A pointer chunk's own encoding decodes back to the pointer. -/
private theorem Chunk.decode_encode_ptr (b : Block) (o : Offset) :
    Chunk.decode .ptr (Chunk.encode .ptr (.ptr b o)) = .ptr b o := by
  have hlist : Chunk.encode .ptr (.ptr b o) =
      [MemVal.frag (.ptr b o) 8 0, MemVal.frag (.ptr b o) 8 1,
       MemVal.frag (.ptr b o) 8 2, MemVal.frag (.ptr b o) 8 3,
       MemVal.frag (.ptr b o) 8 4, MemVal.frag (.ptr b o) 8 5,
       MemVal.frag (.ptr b o) 8 6, MemVal.frag (.ptr b o) 8 7] := rfl
  rw [hlist]
  simp only [Chunk.decode]
  rw [ite_eq_left (by rfl)]

/-- The decoded value of a pointer at a pointer type is the pointer itself. -/
private theorem encoded_ptr_eq (t : OTy) (b : Block) (o : Offset) :
    encoded (.ptr t) (.ptr b o) = .ptr b o := by
  simp only [encoded, chunkOf?]
  exact Chunk.decode_encode_ptr b o

/-! ## Bitfield arithmetic

The one-byte arithmetic the bitfield laws rest on: clearing and replacing a
field's bits, and the byte round trip the read-modify-write relies on. -/

/-- Clearing the field's bit leaves `0` in that position. -/
private theorem clear_bit_div (cur bit : Nat) :
    (cur - (cur / 2 ^ bit % 2) * 2 ^ bit) / 2 ^ bit % 2 = 0 := by
  generalize hq : cur / 2 ^ bit = q
  generalize hr : cur % 2 ^ bit = r
  have hpos : 0 < 2 ^ bit := Nat.two_pow_pos bit
  have hqr : q * 2 ^ bit + r = cur := by
    rw [← hq, ← hr, Nat.mul_comm]
    exact Nat.div_add_mod cur (2 ^ bit)
  have hrlt : r < 2 ^ bit := by
    rw [← hr]
    exact Nat.mod_lt _ hpos
  have hble : q % 2 ≤ q := Nat.mod_le _ _
  have hBA : q % 2 * 2 ^ bit ≤ q * 2 ^ bit := Nat.mul_le_mul_right _ hble
  have hsplit : cur - q % 2 * 2 ^ bit = (q - q % 2) * 2 ^ bit + r := by
    rw [← hqr, Nat.sub_add_comm hBA, Nat.sub_mul]
  rw [hsplit]
  have hdiv : ((q - q % 2) * 2 ^ bit + r) / 2 ^ bit = q - q % 2 := by
    rw [Nat.mul_comm (q - q % 2) (2 ^ bit), Nat.mul_add_div hpos,
      Nat.div_eq_of_lt hrlt, Nat.add_zero]
  have hsub : q - q % 2 = q / 2 * 2 := by
    have h := Nat.div_add_mod q 2
    omega
  rw [hdiv, hsub]
  simp

/-- Replacing the field's bit with `v` reads back as `v`. -/
private theorem extract_core (cur bit v : Nat) (hv : v < 2) :
    ((cur - (cur / 2 ^ bit % 2) * 2 ^ bit + v * 2 ^ bit) / 2 ^ bit) % 2 = v := by
  have hv01 : v = 0 ∨ v = 1 := by omega
  rcases hv01 with rfl | rfl
  · simp only [Nat.zero_mul, Nat.add_zero]
    exact clear_bit_div cur bit
  · simp only [Nat.one_mul]
    generalize hq : cur / 2 ^ bit = q
    generalize hr : cur % 2 ^ bit = r
    have hpos : 0 < 2 ^ bit := Nat.two_pow_pos bit
    have hqr : q * 2 ^ bit + r = cur := by
      rw [← hq, ← hr, Nat.mul_comm]
      exact Nat.div_add_mod cur (2 ^ bit)
    have hrlt : r < 2 ^ bit := by
      rw [← hr]
      exact Nat.mod_lt _ hpos
    have hble : q % 2 ≤ q := Nat.mod_le _ _
    have hBA : q % 2 * 2 ^ bit ≤ q * 2 ^ bit := Nat.mul_le_mul_right _ hble
    have hsplit : cur - q % 2 * 2 ^ bit + 2 ^ bit =
        (q - q % 2 + 1) * 2 ^ bit + r := by
      rw [← hqr, Nat.sub_add_comm hBA, Nat.add_mul, Nat.sub_mul, Nat.one_mul]
      omega
    rw [hsplit]
    have hdiv : ((q - q % 2 + 1) * 2 ^ bit + r) / 2 ^ bit = q - q % 2 + 1 := by
      rw [Nat.mul_comm (q - q % 2 + 1) (2 ^ bit), Nat.mul_add_div hpos,
        Nat.div_eq_of_lt hrlt, Nat.add_zero]
    have hsub : q - q % 2 = q / 2 * 2 := by
      have h := Nat.div_add_mod q 2
      omega
    rw [hdiv, hsub]
    simp

/-- A one-byte store of an integer loads back as its low byte. -/
private theorem u8_decode_encode (n : Nat) :
    Chunk.decode .u8 (Chunk.encode .u8 (.int (n : Int))) = .int ((n % 256 : Nat) : Int) := by
  simp [Chunk.encode, Chunk.encodeInt, Chunk.decode, Chunk.decodeBytes, Chunk.interpret,
    Val.normalize]
  have h1 : 0 ≤ (n : Int) % 256 := Int.emod_nonneg _ (by decide)
  have h2 : (n : Int) % 256 < 256 := Int.emod_lt_of_pos _ (by decide)
  rw [Int.max_eq_left h1, Int.emod_eq_of_lt h1 h2]

/-- The low byte carries the same bit at `bit`. -/
private theorem mod256_extract (n bit : Nat) (hbit : bit < 8) :
    (n % 256 / 2 ^ bit) % 2 = (n / 2 ^ bit) % 2 := by
  have h := Nat.testBit_mod_two_pow (x := n) (j := 8) (i := bit)
  simp [hbit, Nat.pow_succ] at h
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at h
  have ha := Nat.mod_two_eq_zero_or_one ((n % 256) / 2 ^ bit)
  have hb := Nat.mod_two_eq_zero_or_one (n / 2 ^ bit)
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at h ⊢ <;> simp_all

/-- The read-modify-write stores the field's new bit. -/
private theorem extract_mod256 (cur bit v : Nat) (hbit : bit < 8) (hv : v < 2) :
    ((((cur - (cur >>> bit &&& 1) <<< bit) + (v <<< bit)) % 256) >>> bit) &&& 1 = v := by
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  rw [mod256_extract _ bit hbit]
  exact extract_core cur bit v hv

/-- Replacing one field's bit leaves every other bit unchanged. -/
private theorem replace_other (cur bit v j : Nat) (hv : v < 2) (hbit : bit < 8) (hj : j < 8)
    (hne : j ≠ bit) :
    ((cur - (cur / 2 ^ bit % 2) * 2 ^ bit + v * 2 ^ bit) / 2 ^ j) % 2 = (cur / 2 ^ j) % 2 := by
  have hb : bit = 0 ∨ bit = 1 ∨ bit = 2 ∨ bit = 3 ∨ bit = 4 ∨ bit = 5 ∨ bit = 6 ∨ bit = 7 := by omega
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hjk : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hjk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hjk : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hjk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hjk : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hjk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hjk : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hjk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hjk : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hjk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hjk : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hjk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hjk : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hjk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hjk : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hjk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The read-modify-write leaves every other bit unchanged. -/
private theorem frame_core (cur bit v j : Nat) (hbit : bit < 8) (hj : j < 8) (hne : j ≠ bit) :
    ((((cur - (cur >>> bit &&& 1) <<< bit) + ((v &&& 1) <<< bit)) % 256) >>> j) &&& 1 =
      (cur >>> j) &&& 1 := by
  have hw : v % 2 < 2 := Nat.mod_lt _ (by decide)
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  rw [mod256_extract _ j hj, replace_other cur bit (v % 2) j hw hbit hj hne]

/-- A `u8` encoding of an integer has no undefined cell. -/
private theorem Chunk.encode_u8_int_no_undef (n : Int) :
    ∀ cell, cell ∈ Chunk.encode .u8 (.int n) → cell ≠ MemVal.undef := by
  intro cell hc
  simp only [Chunk.encode, Chunk.encodeInt, Chunk.size_u8, List.range_one] at hc
  rw [List.mem_singleton.mp hc]
  intro hbad
  cases hbad

/-- The shape a fresh allocation has and every write into it keeps: the next
identity is the block after `b`, and `b` is live at the requested size,
writable throughout. -/
private def FreshInv (mem : Mem) (b : Block) (size : Nat) : Prop :=
  mem.next = b + 1 ∧
    ∃ blk, mem.blocks b = some blk ∧ blk.size = size ∧ blk.writable = fun _ => true

/-- A store keeps the fresh-block shape at the block it writes. -/
private theorem Mem.store_freshInv {m m' : Mem} {c : Chunk} {b : Block} {o : Offset}
    {v : Val} (h : m.store c b o v = .ok m') {size : Nat}
    (hinv : FreshInv m b size) : FreshInv m' b size := by
  obtain ⟨hnext, blk, hblk, hsize, hwr⟩ := hinv
  obtain ⟨blk', hblk', _hle, _hmod, _hcan, hm'⟩ := Mem.store_ok h
  subst m'
  have hbk : blk' = blk := by
    rw [hblk] at hblk'
    exact (Option.some.inj hblk').symm
  subst blk'
  exact ⟨by simpa using hnext, blk.writeRange o (c.encode v), by simp,
    by simpa [Alloc.writeRange_size] using hsize, hwr⟩

/-- An allocation has the fresh-block shape at its new block. -/
private theorem Mem.alloc_freshInv (m : Mem) (size : Nat) :
    FreshInv (m.alloc size).1 (m.alloc size).2 size := by
  refine ⟨rfl, Alloc.fresh size, ?_, rfl, rfl⟩
  simp [Mem.alloc]

/-- A byte-view write keeps the fresh-block shape at the block it writes. -/
private theorem storeBytes_freshInv {m m' : ObjMem} {r : Ref} {vals : List MemVal}
    (h : storeBytes m r vals = .ok m') {size : Nat}
    (hinv : FreshInv m.mem r.block size) : FreshInv m'.mem r.block size := by
  obtain ⟨hnext, blk0, hblk0, hsize, hwr⟩ := hinv
  unfold storeBytes at h
  cases hblk : m.mem.blocks r.block with
  | none => simp [hblk] at h
  | some blk =>
      simp only [hblk] at h
      by_cases hb : r.off + vals.length > blk.size
      · simp [hb] at h
      · by_cases hw : !blk.canWrite r.off vals.length
        · simp [hb, hw] at h
        · simp only [hb, hw, Bool.false_eq_true, reduceIte, Except.ok.injEq] at h
          subst m'
          have hbk : blk0 = blk := by
            rw [hblk] at hblk0
            exact (Option.some.inj hblk0).symm
          subst blk0
          exact ⟨by simpa using hnext, blk.writeRange r.off vals, by simp,
            by simpa [Alloc.writeRange_size] using hsize, hwr⟩

/-- A scalar store keeps the fresh-block shape at the block it writes. -/
private theorem storeScalar_freshInv {m : ObjMem} {r : Ref} {t : OTy} {v : Val}
    {m' : ObjMem} (h : storeScalar m r t v = .ok m') {size : Nat}
    (hinv : FreshInv m.mem r.block size) : FreshInv m'.mem r.block size := by
  obtain ⟨c, mem', hc, hstore, rfl⟩ := storeScalar_ok h
  exact Mem.store_freshInv hstore hinv

/-- A bitfield write keeps the fresh-block shape at the block it writes. -/
private theorem storeBit_freshInv {m : ObjMem} {b : Block} {o : Offset} {bit width v : Nat}
    {m' : ObjMem} (h : storeBit m b o bit width v = .ok m') {size : Nat}
    (hinv : FreshInv m.mem b size) : FreshInv m'.mem b size := by
  unfold storeBit at h
  by_cases hfit : !bitFits bit width
  · rw [ite_eq_left hfit] at h
    simp at h
  · rw [ite_eq_right hfit] at h
    cases hload : m.mem.load .u8 b o with
    | error f => simp [hload] at h
    | ok cell =>
        rw [hload] at h
        cases cell with
        | int x =>
            simp only at h
            split at h
            · simp at h
            · rename_i xc mem'' hstore
              simp only [Except.ok.injEq] at h
              subst m'
              exact Mem.store_freshInv hstore hinv
        | undef => simp at h
        | ptr b0 o0 => simp at h

/-- One initializer member keeps the fresh-block shape at the member's block. -/
private theorem storeField_freshInv {m : ObjMem} {r : Ref} {fl : FieldLayout} {v : Val}
    {m' : ObjMem} (h : storeField m r fl v = .ok m') {size : Nat}
    (hinv : FreshInv m.mem r.block size) : FreshInv m'.mem r.block size := by
  unfold storeField at h
  cases hbw : fl.bitWidth with
  | none =>
      simp only [hbw] at h
      exact storeScalar_freshInv h hinv
  | some w =>
      simp only [hbw] at h
      cases hbo : fl.bitOffset with
      | none => simp [hbo] at h
      | some bit =>
          simp only [hbo] at h
          cases v with
          | int x => exact storeBit_freshInv h hinv
          | undef => simp at h
          | ptr b0 o0 => simp at h

/-- The initializer list keeps the fresh-block shape at the object's block. -/
private theorem initEntries_freshInv {r : Ref} {d : RecordDef} :
    ∀ (es : List InitEntry) (pos : Nat) (m m' : ObjMem),
      initEntries m r d pos es = .ok m' →
      ∀ (size : Nat), FreshInv m.mem r.block size → FreshInv m'.mem r.block size := by
  intro es
  induction es with
  | nil =>
      intro pos m m' h size hinv
      simp only [initEntries, Except.ok.injEq] at h
      subst m'
      exact hinv
  | cons e rest ih =>
      intro pos m m' h size hinv
      simp only [initEntries] at h
      cases hr : resolvePath? d pos e.path with
      | none => simp [hr] at h
      | some p =>
          obtain ⟨fl, pos'⟩ := p
          simp only [hr] at h
          cases hsf : storeField m r fl e.value with
          | error f => simp [hsf] at h
          | ok m1 =>
              simp only [hsf] at h
              exact ih pos' m1 m' h size (storeField_freshInv hsf hinv)

/-- Initializing a record keeps the fresh-block shape at the object's block. -/
private theorem initRecord_freshInv {m m' : ObjMem} {r : Ref} {d : RecordDef}
    {es : List InitEntry} (h : initRecord m r d es = .ok m') {size : Nat}
    (hinv : FreshInv m.mem r.block size) : FreshInv m'.mem r.block size := by
  unfold initRecord at h
  cases hp : packRecord d with
  | none => simp [hp] at h
  | some p =>
      obtain ⟨n, a, fls⟩ := p
      simp only [hp] at h
      cases hsb : storeBytes m r (List.replicate n (.byte 0)) with
      | error f => simp [hsb] at h
      | ok m0 =>
          simp only [hsb] at h
          exact initEntries_freshInv es 0 m0 m' h size (storeBytes_freshInv hsb hinv)

/-! ## Approved memory statements

The statements below are the checked form of the operations above; the
remaining proofs are the next slice's work. -/

theorem storeScalar_eff {m : ObjMem} {r : Ref} {t : OTy} {v : Val} {m' : ObjMem}
    (h : storeScalar m r t v = .ok m') :
    ∀ o, r.off ≤ o → o < r.off + sizeOf t → m'.eff r.block o = some t := by
  obtain ⟨c, mem', hc, hstore, rfl⟩ := storeScalar_ok h
  intro o h1 h2
  show (if r.block = r.block ∧ r.off ≤ o ∧ o < r.off + sizeOf t then some t
      else m.eff r.block o) = some t
  rw [ite_eq_left (show r.block = r.block ∧ r.off ≤ o ∧ o < r.off + sizeOf t
    from ⟨rfl, h1, h2⟩)]

theorem storeScalar_load {m : ObjMem} {r : Ref} {t : OTy} {v : Val} {m' : ObjMem}
    (h : storeScalar m r t v = .ok m') (hv : Encodable t v) :
    loadScalar m' r t = .ok (encoded t v) := by
  obtain ⟨c, mem', hc, hstore, rfl⟩ := storeScalar_ok h
  have hno : ∀ cell, cell ∈ c.encode v → cell ≠ MemVal.undef := by
    have hv' := hv
    simp only [Encodable, hc] at hv'
    exact hv'.2
  have hload : mem'.load c r.block r.off = .ok (c.decode (c.encode v)) :=
    Mem.store_load (c := c) (b := r.block) (o := r.off) (v := v) hstore hno
  simpa only [loadScalar, hc, encoded] using hload

theorem storeScalar_load_canonical {m : ObjMem} {r : Ref} {t : OTy} {v : Val}
    {m' : ObjMem} (h : storeScalar m r t v = .ok m') (hv : Canonical t v) :
    loadScalar m' r t = .ok v := by
  obtain ⟨henc, hfix⟩ := hv
  rw [storeScalar_load h henc]
  exact congrArg Except.ok hfix.symm

theorem byteView_storeScalar {m : ObjMem} {r : Ref} {t : OTy} {v : Val}
    {m' : ObjMem} {c : Chunk} (hc : chunkOf? t = some c)
    (h : storeScalar m r t v = .ok m') (hv : Encodable t v) :
    byteView m' r c.size = .ok (c.encode v) := by
  obtain ⟨c', mem', hc', hstore, rfl⟩ := storeScalar_ok h
  have hcc : c' = c := Option.some.inj (hc'.symm.trans hc)
  subst c'
  have hno : ∀ cell, cell ∈ c.encode v → cell ≠ MemVal.undef := by
    have hv' := hv
    simp only [Encodable, hc] at hv'
    exact hv'.2
  have hcell : ∀ i, i ∈ List.range c.size →
      mem'.cell? r.block (r.off + i) = some ((c.encode v).getD i MemVal.undef) := by
    intro i hi
    exact Mem.store_cell_at hstore (by simpa using hi)
  have hsome : (List.range c.size).map (fun i => mem'.cell? r.block (r.off + i)) =
      (List.range c.size).map (fun i => some ((c.encode v).getD i MemVal.undef)) :=
    List.map_congr_left hcell
  have hanyNone :
      ((List.range c.size).map (fun i => some ((c.encode v).getD i MemVal.undef))).any
        (fun x => x == none) = false := by
    rw [List.any_map]
    exact List.any_eq_false.mpr (fun i _ => by intro h; cases h)
  have hvalEq :
      ((List.range c.size).map (fun i => some ((c.encode v).getD i MemVal.undef))).map
        (fun x => x.getD MemVal.undef) = c.encode v := by
    rw [List.map_map]
    have hfun : ((fun x => x.getD MemVal.undef) ∘
        (fun i => some ((c.encode v).getD i MemVal.undef))) =
          (fun i => (c.encode v).getD i MemVal.undef) := rfl
    rw [hfun, ← Chunk.encode_length (c := c) (v := v)]
    exact range_map_getD (c.encode v) MemVal.undef
  have hanyUndef : (c.encode v).any (fun x => x == MemVal.undef) = false := by
    refine List.any_eq_false.mpr (fun cell hcell => ?_)
    intro hbeq
    cases cell with
    | undef => exact absurd rfl (hno _ hcell)
    | byte b => cases hbeq
    | frag v' q i => cases hbeq
  simp only [byteView, hsome, hanyNone, hvalEq, hanyUndef, Bool.false_eq_true, reduceIte]

theorem storeScalar_frame {m : ObjMem} {r : Ref} {t : OTy} {v : Val} {m' : ObjMem}
    (h : storeScalar m r t v = .ok m') :
    (∀ b o, b ≠ r.block → m'.mem.cell? b o = m.mem.cell? b o) ∧
    (∀ o, ¬ (r.off ≤ o ∧ o < r.off + sizeOf t) →
      m'.mem.cell? r.block o = m.mem.cell? r.block o) ∧
    (∀ b o, ¬ (b = r.block ∧ r.off ≤ o ∧ o < r.off + sizeOf t) →
      m'.eff b o = m.eff b o) := by
  obtain ⟨c, mem', hc, hstore, rfl⟩ := storeScalar_ok h
  have hsize : sizeOf t = c.size := sizeOf_of_chunkOf? t c hc
  refine ⟨?_, ?_, ?_⟩
  · intro b o hne
    exact Mem.store_cell_other hstore hne
  · intro o hout
    apply Mem.store_cell_same_out hstore
    rintro ⟨h1, h2⟩
    exact hout ⟨h1, by rw [hsize]; exact h2⟩
  · intro b o hnot
    show (if b = r.block ∧ r.off ≤ o ∧ o < r.off + sizeOf t then some t
      else m.eff b o) = m.eff b o
    rw [ite_eq_right hnot]

theorem storeBit_loadBit {m : ObjMem} {b : Block} {o : Offset} {bit v : Nat}
    {m' : ObjMem} (hbit : bit < 8) (hv : v < 2)
    (h : storeBit m b o bit 1 v = .ok m') :
    loadBit m' b o bit 1 = .ok v := by
  have hfit : bitFits bit 1 = true := by
    unfold bitFits
    simp
    omega
  have hfield : (v &&& 1) = v := by
    rw [Nat.and_one_is_mod, Nat.mod_eq_of_lt hv]
  unfold storeBit at h
  rw [ite_eq_right (by simp [hfit])] at h
  cases hload : m.mem.load .u8 b o with
  | error f => simp [hload] at h
  | ok cell =>
      simp only [hload] at h
      cases cell with
      | int x =>
          simp only at h
          rw [show (1 <<< 1) - 1 = 1 from by decide] at h
          split at h
          · simp at h
          · rename_i xc mem'' hstore
            simp only [Except.ok.injEq] at h
            subst m'
            have hload' := Mem.store_load (c := .u8) hstore
              (Chunk.encode_u8_int_no_undef _)
            simp only [loadBit, hfit, Bool.not_true, Bool.false_eq_true, reduceIte]
            simp only [hload']
            simp only [u8_decode_encode]
            rw [show (1 <<< 1) - 1 = 1 from by decide]
            rw [hfield]
            exact congrArg Except.ok (extract_mod256 x.toNat bit v hbit hv)
      | undef => simp at h
      | ptr b0 o0 => simp at h

theorem storeBit_frame {m : ObjMem} {b : Block} {o : Offset} {bit v : Nat}
    {m' : ObjMem} (hbit : bit < 8) (h : storeBit m b o bit 1 v = .ok m') :
    ∀ j, j < 8 → j ≠ bit → loadBit m' b o j 1 = loadBit m b o j 1 := by
  intro j hj hne
  have hfit : bitFits bit 1 = true := by
    unfold bitFits
    simp
    omega
  have hjfit : bitFits j 1 = true := by
    unfold bitFits
    simp
    omega
  unfold storeBit at h
  rw [ite_eq_right (by simp [hfit])] at h
  cases hload : m.mem.load .u8 b o with
  | error f => simp [hload] at h
  | ok cell =>
      simp only [hload] at h
      cases cell with
      | int x =>
          simp only at h
          rw [show (1 <<< 1) - 1 = 1 from by decide] at h
          split at h
          · simp at h
          · rename_i xc mem'' hstore
            simp only [Except.ok.injEq] at h
            subst m'
            have hload' := Mem.store_load (c := .u8) hstore
              (Chunk.encode_u8_int_no_undef _)
            simp only [loadBit, hjfit, Bool.not_true, Bool.false_eq_true, reduceIte]
            simp only [hload']
            simp only [hload]
            rw [show (1 <<< 1) - 1 = 1 from by decide]
            simp only [u8_decode_encode]
            exact congrArg Except.ok (frame_core x.toNat bit v j hbit hj hne)
      | undef => simp at h
      | ptr b0 o0 => simp at h

theorem enum_store_load {m : ObjMem} {r : Ref} {name : String} {base : OTy}
    {v : Val} {m' : ObjMem}
    (h : storeScalar m r (.enum name base) v = .ok m')
    (hv : Encodable (.enum name base) v) :
    loadScalar m' r (.enum name base) = .ok (encoded (.enum name base) v) :=
  storeScalar_load h hv

theorem enum_store_load_canonical {m : ObjMem} {r : Ref} {name : String}
    {base : OTy} {v : Val} {m' : ObjMem}
    (h : storeScalar m r (.enum name base) v = .ok m')
    (hv : Canonical base v) :
    loadScalar m' r (.enum name base) = .ok v :=
  storeScalar_load_canonical (t := .enum name base) h hv

theorem funcPtr_store_load {m : ObjMem} {r : Ref} {ret : OTy} {ps : List OTy}
    {va : Bool} {b : Block} {o : Offset} {m' : ObjMem}
    (h : storeScalar m r (.ptr (.func ret ps va)) (.ptr b o) = .ok m') :
    loadScalar m' r (.ptr (.func ret ps va)) = .ok (.ptr b o) := by
  have hv : Encodable (.ptr (.func ret ps va)) (.ptr b o) := by
    refine ⟨?_, ?_⟩
    · intro h; cases h
    · intro cell hcell
      simp only [Chunk.encode] at hcell
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hcell
      intro h; cases h
  rw [storeScalar_load h hv, encoded_ptr_eq]

theorem initRecord_zero {m m' : ObjMem} {r : Ref} {d : RecordDef} {size align : Nat}
    {fls : List FieldLayout} (hp : packRecord d = some (size, align, fls))
    (h : initRecord m r d [] = .ok m') :
    byteView m' r size = .ok (List.replicate size (.byte 0)) := by
  unfold initRecord at h
  simp only [hp] at h
  cases hsb : storeBytes m r (List.replicate size (.byte 0)) with
  | error f => simp [hsb] at h
  | ok m0 =>
      simp only [hsb] at h
      simp only [initEntries, Except.ok.injEq] at h
      subst m'
      unfold storeBytes at hsb
      cases hblk : m.mem.blocks r.block with
      | none => simp [hblk] at hsb
      | some blk =>
          simp only [hblk] at hsb
          by_cases hb : r.off + (List.replicate size (MemVal.byte 0)).length > blk.size
          · rw [ite_eq_left hb] at hsb
            simp at hsb
          · rw [ite_eq_right hb] at hsb
            by_cases hw : !blk.canWrite r.off (List.replicate size (MemVal.byte 0)).length
            · rw [ite_eq_left hw] at hsb
              simp at hsb
            · rw [ite_eq_right hw] at hsb
              simp only [Except.ok.injEq] at hsb
              subst m0
              have hlen : (List.replicate size (MemVal.byte 0)).length = size := by simp
              have hbound : r.off + size ≤ blk.size := by
                have hle : r.off + (List.replicate size (MemVal.byte 0)).length ≤ blk.size :=
                  Nat.le_of_not_gt hb
                simpa [hlen] using hle
              have hcells : (List.range size).map (fun i =>
                    ({ m.mem with
                       blocks := fun x =>
                         if x = r.block then
                           some (blk.writeRange r.off (List.replicate size (MemVal.byte 0)))
                         else m.mem.blocks x } : Mem).cell? r.block (r.off + i)) =
                  (List.range size).map (fun _ => some (MemVal.byte 0)) := by
                apply List.map_congr_left
                intro i hi
                have hi' : i < size := by simpa using hi
                have hlt : r.off + i < blk.size :=
                  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi' r.off) hbound
                have hdata : (blk.writeRange r.off (List.replicate size (MemVal.byte 0))).data
                    (r.off + i) = MemVal.byte 0 := by
                  rw [Alloc.writeRange_at blk r.off (List.replicate size (MemVal.byte 0))
                    (by simpa using hi')]
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (l := List.replicate size (MemVal.byte 0))
                      (i := i) (by simpa using hi')]
                  simp only [Option.getD_some]
                  exact List.getElem_replicate (by simpa using hi')
                simp [Mem.cell?, Alloc.writeRange_size, hlt, hdata]
              have hanyNone : ((List.range size).map
                    (fun _ => (some (MemVal.byte 0) : Option MemVal))).any
                  (fun x => x == none) = false := by
                rw [List.any_map]
                exact List.any_eq_false.mpr (fun i _ => by intro hc; cases hc)
              have hvalEq : ((List.range size).map (fun _ => some (MemVal.byte 0))).map
                    (fun x => x.getD MemVal.undef) = List.replicate size (.byte 0) := by
                rw [List.map_map]
                have hfun : ((fun x => x.getD MemVal.undef) ∘
                    (fun (_ : Nat) => some (MemVal.byte 0))) =
                    (fun (_ : Nat) => MemVal.byte 0) := rfl
                rw [hfun, List.map_const']
                simp
              have hanyUndef : (List.replicate size (MemVal.byte 0)).any
                    (fun x => x == MemVal.undef) = false := by
                refine List.any_eq_false.mpr (fun cell hcell => ?_)
                intro hbeq
                rw [List.eq_of_mem_replicate hcell] at hbeq
                cases hbeq
              simp only [byteView, hcells, hanyNone, hvalEq, hanyUndef,
                Bool.false_eq_true, reduceIte]

theorem initRecord_designated {m m' : ObjMem} {r : Ref} {d : RecordDef}
    {name : String} {v : Val} {fl : FieldLayout}
    (hf : fieldLayout? d name = some fl) (hbf : fl.bitWidth = none)
    (hv : Encodable fl.ty v)
    (h : initRecord m r d [⟨[.field name], v⟩] = .ok m') :
    loadScalar m' ⟨r.block, r.off + fl.offset⟩ fl.ty = .ok (encoded fl.ty v) := by
  unfold initRecord at h
  cases hp : packRecord d with
  | none => simp [fieldLayout?, hp] at hf
  | some p =>
      obtain ⟨n, a, fls⟩ := p
      simp only [hp] at h
      cases hsb : storeBytes m r (List.replicate n (.byte 0)) with
      | error f => simp [hsb] at h
      | ok m0 =>
          simp only [hsb] at h
          have hres : resolvePath? d 0 [InitPath.field name] = some (fl, 0) := by
            simp [resolvePath?, hf]
          simp only [initEntries, hres] at h
          cases hsf : storeField m0 r fl v with
          | error f => simp [hsf] at h
          | ok m1 =>
              simp only [hsf, Except.ok.injEq] at h
              subst m'
              simp only [storeField, hbf] at hsf
              exact storeScalar_load hsf hv

theorem initRecord_designated_canonical {m m' : ObjMem} {r : Ref} {d : RecordDef}
    {name : String} {v : Val} {fl : FieldLayout}
    (hf : fieldLayout? d name = some fl) (hbf : fl.bitWidth = none)
    (hv : Canonical fl.ty v)
    (h : initRecord m r d [⟨[.field name], v⟩] = .ok m') :
    loadScalar m' ⟨r.block, r.off + fl.offset⟩ fl.ty = .ok v := by
  unfold initRecord at h
  cases hp : packRecord d with
  | none => simp [fieldLayout?, hp] at hf
  | some p =>
      obtain ⟨n, a, fls⟩ := p
      simp only [hp] at h
      cases hsb : storeBytes m r (List.replicate n (.byte 0)) with
      | error f => simp [hsb] at h
      | ok m0 =>
          simp only [hsb] at h
          have hres : resolvePath? d 0 [InitPath.field name] = some (fl, 0) := by
            simp [resolvePath?, hf]
          simp only [initEntries, hres] at h
          cases hsf : storeField m0 r fl v with
          | error f => simp [hsf] at h
          | ok m1 =>
              simp only [hsf, Except.ok.injEq] at h
              subst m'
              simp only [storeField, hbf] at hsf
              exact storeScalar_load_canonical hsf hv

theorem compoundLit_fresh {m m' : ObjMem} {d : RecordDef} {es : List InitEntry}
    {r : Ref} {size align : Nat} {fls : List FieldLayout}
    (hp : packRecord d = some (size, align, fls))
    (h : compoundLit m d es = .ok (m', r)) :
    r.block = m.mem.next ∧ m'.mem.next = m.mem.next + 1 ∧
      m.mem.block? r.block = none ∧
      (∃ blk, m'.mem.block? r.block = some blk ∧ blk.size = size ∧
        blk.canWrite 0 size = true) := by
  unfold compoundLit at h
  cases hblk : m.mem.block? m.mem.next with
  | some x => simp [hblk] at h
  | none =>
      simp only [hblk, hp] at h
      split at h
      · simp at h
      · rename_i m0 hir
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨hm, hr⟩ := h
        subst m0
        subst r
        have hfinv : FreshInv m'.mem (m.mem.alloc size).snd size :=
          initRecord_freshInv hir (Mem.alloc_freshInv m.mem size)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rfl
        · have hnext := hfinv.1
          rw [show (m.mem.alloc size).snd = m.mem.next from rfl] at hnext
          exact hnext
        · show m.mem.block? (m.mem.alloc size).snd = none
          rw [show (m.mem.alloc size).snd = m.mem.next from rfl]
          exact hblk
        · obtain ⟨blk, hblocks, hsize', hwr⟩ := hfinv.2
          exact ⟨blk, hblocks, hsize', by simp [Alloc.canWrite, hwr]⟩

set_option linter.unusedVariables false in
theorem vaArg_advance {vl : VaList} {t : OTy} {v : Val} {vl' : VaList}
    (hlt : vl.idx < vl.args.length) (hv : vl.args[vl.idx]? = some v)
    (h : vaArg vl t = .ok (v, vl')) :
    vl'.args = vl.args ∧ vl'.idx = vl.idx + 1 := by
  unfold vaArg at h
  rw [hv] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, hvl'⟩ := h
  subst vl'
  exact ⟨rfl, rfl⟩

theorem vaArg_exhausted {vl : VaList} {t : OTy} (h : vl.args.length ≤ vl.idx) :
    vaArg vl t = .error .undefinedValue := by
  unfold vaArg
  have hnone : vl.args[vl.idx]? = none := by
    rw [List.getElem?_eq_none]
    exact h
  rw [hnone]

end Sealean.C.Obj
