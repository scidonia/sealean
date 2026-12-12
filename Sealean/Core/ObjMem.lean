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

/-! ## Approved memory statements

The statements below are the checked form of the operations above. Their proofs
are the next slice's work. -/

theorem storeScalar_eff {m : ObjMem} {r : Ref} {t : OTy} {v : Val} {m' : ObjMem}
    (h : storeScalar m r t v = .ok m') :
    ∀ o, r.off ≤ o → o < r.off + sizeOf t → m'.eff r.block o = some t := by
  sorry

theorem storeScalar_load {m : ObjMem} {r : Ref} {t : OTy} {v : Val} {m' : ObjMem}
    (h : storeScalar m r t v = .ok m') (hv : Encodable t v) :
    loadScalar m' r t = .ok (encoded t v) := by
  sorry

theorem storeScalar_load_canonical {m : ObjMem} {r : Ref} {t : OTy} {v : Val}
    {m' : ObjMem} (h : storeScalar m r t v = .ok m') (hv : Canonical t v) :
    loadScalar m' r t = .ok v := by
  sorry

theorem byteView_storeScalar {m : ObjMem} {r : Ref} {t : OTy} {v : Val}
    {m' : ObjMem} {c : Chunk} (hc : chunkOf? t = some c)
    (h : storeScalar m r t v = .ok m') (hv : Encodable t v) :
    byteView m' r c.size = .ok (c.encode v) := by
  sorry

theorem storeScalar_frame {m : ObjMem} {r : Ref} {t : OTy} {v : Val} {m' : ObjMem}
    (h : storeScalar m r t v = .ok m') :
    (∀ b o, b ≠ r.block → m'.mem.cell? b o = m.mem.cell? b o) ∧
    (∀ o, ¬ (r.off ≤ o ∧ o < r.off + sizeOf t) →
      m'.mem.cell? r.block o = m.mem.cell? r.block o) ∧
    (∀ b o, ¬ (b = r.block ∧ r.off ≤ o ∧ o < r.off + sizeOf t) →
      m'.eff b o = m.eff b o) := by
  sorry

theorem storeBit_loadBit {m : ObjMem} {b : Block} {o : Offset} {bit v : Nat}
    {m' : ObjMem} (hbit : bit < 8) (hv : v < 2)
    (h : storeBit m b o bit 1 v = .ok m') :
    loadBit m' b o bit 1 = .ok v := by
  sorry

theorem storeBit_frame {m : ObjMem} {b : Block} {o : Offset} {bit v : Nat}
    {m' : ObjMem} (hbit : bit < 8) (h : storeBit m b o bit 1 v = .ok m') :
    ∀ j, j < 8 → j ≠ bit → loadBit m' b o j 1 = loadBit m b o j 1 := by
  sorry

theorem enum_store_load {m : ObjMem} {r : Ref} {name : String} {base : OTy}
    {v : Val} {m' : ObjMem}
    (h : storeScalar m r (.enum name base) v = .ok m')
    (hv : Encodable (.enum name base) v) :
    loadScalar m' r (.enum name base) = .ok (encoded (.enum name base) v) := by
  sorry

theorem enum_store_load_canonical {m : ObjMem} {r : Ref} {name : String}
    {base : OTy} {v : Val} {m' : ObjMem}
    (h : storeScalar m r (.enum name base) v = .ok m')
    (hv : Canonical base v) :
    loadScalar m' r (.enum name base) = .ok v := by
  sorry

theorem funcPtr_store_load {m : ObjMem} {r : Ref} {ret : OTy} {ps : List OTy}
    {va : Bool} {b : Block} {o : Offset} {m' : ObjMem}
    (h : storeScalar m r (.ptr (.func ret ps va)) (.ptr b o) = .ok m') :
    loadScalar m' r (.ptr (.func ret ps va)) = .ok (.ptr b o) := by
  sorry

theorem initRecord_zero {m m' : ObjMem} {r : Ref} {d : RecordDef} {size align : Nat}
    {fls : List FieldLayout} (hp : packRecord d = some (size, align, fls))
    (h : initRecord m r d [] = .ok m') :
    byteView m' r size = .ok (List.replicate size (.byte 0)) := by
  sorry

theorem initRecord_designated {m m' : ObjMem} {r : Ref} {d : RecordDef}
    {name : String} {v : Val} {fl : FieldLayout}
    (hf : fieldLayout? d name = some fl) (hbf : fl.bitWidth = none)
    (hv : Encodable fl.ty v)
    (h : initRecord m r d [⟨[.field name], v⟩] = .ok m') :
    loadScalar m' ⟨r.block, r.off + fl.offset⟩ fl.ty = .ok (encoded fl.ty v) := by
  sorry

theorem initRecord_designated_canonical {m m' : ObjMem} {r : Ref} {d : RecordDef}
    {name : String} {v : Val} {fl : FieldLayout}
    (hf : fieldLayout? d name = some fl) (hbf : fl.bitWidth = none)
    (hv : Canonical fl.ty v)
    (h : initRecord m r d [⟨[.field name], v⟩] = .ok m') :
    loadScalar m' ⟨r.block, r.off + fl.offset⟩ fl.ty = .ok v := by
  sorry

theorem compoundLit_fresh {m m' : ObjMem} {d : RecordDef} {es : List InitEntry}
    {r : Ref} {size align : Nat} {fls : List FieldLayout}
    (hp : packRecord d = some (size, align, fls))
    (h : compoundLit m d es = .ok (m', r)) :
    r.block = m.mem.next ∧ m'.mem.next = m.mem.next + 1 ∧
      m.mem.block? r.block = none ∧
      (∃ blk, m'.mem.block? r.block = some blk ∧ blk.size = size ∧
        blk.canWrite 0 size = true) := by
  sorry

theorem vaArg_advance {vl : VaList} {t : OTy} {v : Val} {vl' : VaList}
    (hlt : vl.idx < vl.args.length) (hv : vl.args[vl.idx]? = some v)
    (h : vaArg vl t = .ok (v, vl')) :
    vl'.args = vl.args ∧ vl'.idx = vl.idx + 1 := by
  sorry

theorem vaArg_exhausted {vl : VaList} {t : OTy} (h : vl.args.length ≤ vl.idx) :
    vaArg vl t = .error .undefinedValue := by
  sorry

end Sealean.C.Obj
