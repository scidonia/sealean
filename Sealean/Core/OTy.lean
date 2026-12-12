/-
The object-type vocabulary and LP64 layout algorithm of the C object model.

`OTy` is the type target for the admitted vocabulary the source subset's `STy`
cannot express: plain and signed `char`, `short`, enums, unions,
function-pointer types, and bitfields. The layout algorithm is the model's own,
stated over LP64 widths; it is not a compiler's, and the pinned tables of one
recorded host are checked against it rather than assumed.
-/

import Sealean.Core.Basic
import Sealean.Core.Mem

namespace Sealean.C.Obj

/-- An object type at the LP64 target. A plain or signed `char` is `.i8`,
`unsigned char` and `_Bool` are `.u8`, `short` is `.i16`, `unsigned short` is
`.u16`. A function type is not an object type; `.ptr (.func …)` is the
function-pointer object. -/
inductive OTy where
  | void
  | i8 | u8 | i16 | u16 | i32 | u32 | i64 | u64
  | ptr (t : OTy)
  | array (t : OTy) (n : Nat)
  | record (name : String) (size align : Nat)
  | enum (name : String) (base : OTy)
  | func (ret : OTy) (params : List OTy) (variadic : Bool)
deriving Repr, BEq, Inhabited

/-- Size in bytes. A function type is not an object (size 0); a record carries
the size its definition recorded; an enum is its base type's size. -/
def sizeOf : OTy → Nat
  | .void => 0
  | .i8 | .u8 => 1
  | .i16 | .u16 => 2
  | .i32 | .u32 => 4
  | .i64 | .u64 => 8
  | .ptr _ => 8
  | .array t n => sizeOf t * n
  | .record _ size _ => size
  | .enum _ base => sizeOf base
  | .func _ _ _ => 0

/-- Alignment in bytes. An array has its element's alignment; a record carries
the alignment its definition recorded; an enum is its base type's alignment. -/
def alignOf : OTy → Nat
  | .void => 1
  | .i8 | .u8 => 1
  | .i16 | .u16 => 2
  | .i32 | .u32 => 4
  | .i64 | .u64 => 8
  | .ptr _ => 8
  | .array t _ => alignOf t
  | .record _ _ align => align
  | .enum _ base => alignOf base
  | .func _ _ _ => 1

/-- The memory chunk of a scalar type: the integer chunks, the pointer chunk, and
an enum through its base type. Aggregates, `void` and function types have no
chunk. -/
def chunkOf? : OTy → Option Chunk
  | .i8 => some .i8
  | .u8 => some .u8
  | .i16 => some .i16
  | .u16 => some .u16
  | .i32 => some .i32
  | .u32 => some .u32
  | .i64 => some .i64
  | .u64 => some .u64
  | .ptr _ => some .ptr
  | .enum _ base => chunkOf? base
  | _ => none

/-- `v` is storable at `t`: `t` has a chunk, the value is not undefined, and the
chunk's encoding contains no undefined cell. -/
def Encodable (t : OTy) (v : Val) : Prop :=
  match chunkOf? t with
  | some c => v ≠ .undef ∧ ∀ cell, cell ∈ c.encode v → cell ≠ MemVal.undef
  | none => False

/-- The decoded value of `v` at `t`. A signed chunk's decode is the signed
interpretation of the stored word, so this need not equal `v`. -/
def encoded (t : OTy) (v : Val) : Val :=
  match chunkOf? t with
  | some c => c.decode (c.encode v)
  | none => .undef

/-- The chunk fixpoint: `v` is encodable and survives an encode/decode round
trip unchanged. -/
def Canonical (t : OTy) (v : Val) : Prop :=
  Encodable t v ∧ v = encoded t v

/-- Round `n` up to a multiple of `a`; `a = 0` leaves `n` unchanged. -/
def alignUp (n a : Nat) : Nat :=
  if a = 0 then n else (n + a - 1) / a * a

/-- A declared member. `bitWidth = none` is an ordinary field; `some w` is a
bitfield of `w` bits whose storage unit is `ty`. -/
structure Field where
  name : String
  ty : OTy
  bitWidth : Option Nat
deriving Repr, BEq, Inhabited

/-- Whether a record is a struct or a union. -/
inductive RecordKind where
  | struct
  | union
deriving Repr, DecidableEq, BEq, Inhabited

/-- A record definition: its tag, kind and declared member order. -/
structure RecordDef where
  name : String
  kind : RecordKind
  fields : List Field
deriving Repr, BEq, Inhabited

/-- A packed member: its byte offset, its type (the storage-unit type for a
bitfield), and its relative bit offset and width when it is a bitfield. -/
structure FieldLayout where
  name : String
  offset : Nat
  ty : OTy
  bitOffset : Option Nat
  bitWidth : Option Nat
deriving Repr, BEq, Inhabited

/-- One recorded layout row: the definition, its size and alignment, and the
packed member entries. -/
structure Pin where
  record : RecordDef
  size : Nat
  align : Nat
  fields : List FieldLayout
deriving Repr, BEq, Inhabited

/-- Packing state: the running offset and maximum alignment, the members laid
out so far (reversed), and the open bitfield run's storage unit. -/
private structure StructState where
  cur : Nat
  maxAlign : Nat
  out : List FieldLayout
  runBase : Option OTy
  runOff : Nat
  runBit : Nat

/-- Open a bitfield run: place its storage unit at the next aligned offset and
record the first member. A width beyond the unit is refused. -/
private def startRun (st : StructState) (f : Field) (w : Nat) :
    Option StructState :=
  let base := f.ty
  if w > 8 * sizeOf base then none
  else
    let off := alignUp st.cur (alignOf base)
    let fl : FieldLayout :=
      { name := f.name, offset := off, ty := base,
        bitOffset := some 0, bitWidth := some w }
    some
      { cur := off + sizeOf base
        maxAlign := max st.maxAlign (alignOf base)
        out := fl :: st.out
        runBase := some base
        runOff := off
        runBit := w }

/-- Append a member to the open bitfield run; the run's total width must stay
within its storage unit. -/
private def addBit (st : StructState) (base : OTy) (f : Field) (w : Nat) :
    Option StructState :=
  if st.runBit + w > 8 * sizeOf base then none
  else
    let fl : FieldLayout :=
      { name := f.name, offset := st.runOff, ty := base,
        bitOffset := some st.runBit, bitWidth := some w }
    some { st with out := fl :: st.out, runBit := st.runBit + w }

/-- Place one declared member. An ordinary field closes any open bitfield run;
a bitfield joins the open run or opens a new one. -/
private def stepField (st : StructState) (f : Field) : Option StructState :=
  match f.bitWidth with
  | none =>
      let off := alignUp st.cur (alignOf f.ty)
      let fl : FieldLayout :=
        { name := f.name, offset := off, ty := f.ty,
          bitOffset := none, bitWidth := none }
      some
        { cur := off + sizeOf f.ty
          maxAlign := max st.maxAlign (alignOf f.ty)
          out := fl :: st.out
          runBase := none
          runOff := st.runOff
          runBit := st.runBit }
  | some w =>
      match st.runBase with
      | some base => addBit st base f w
      | none => startRun st f w

private def packFields : List Field → StructState → Option StructState
  | [], st => some st
  | f :: rest, st =>
      match stepField st f with
      | none => none
      | some st' => packFields rest st'

/-- The struct layout algorithm: an ordinary field at the next aligned offset,
a maximal bitfield run in one aligned storage unit of its base type, the size
rounded up to the maximum alignment, and alignment at least one. -/
def packStruct (fields : List Field) : Option (Nat × Nat × List FieldLayout) :=
  let st0 : StructState :=
    { cur := 0, maxAlign := 0, out := [], runBase := none, runOff := 0, runBit := 0 }
  match packFields fields st0 with
  | none => none
  | some st => some (alignUp st.cur st.maxAlign, max 1 st.maxAlign, st.out.reverse)

/-- Pack a union: every member at offset 0, the size rounded up from the largest
member's size to the largest member's alignment, and alignment at least one. A
bitfield in a union is refused. -/
def packUnion (fields : List Field) : Option (Nat × Nat × List FieldLayout) :=
  if fields.any (fun f => f.bitWidth.isSome) then none
  else
    let size := fields.foldl (fun acc f => max acc (sizeOf f.ty)) 0
    let align := fields.foldl (fun acc f => max acc (alignOf f.ty)) 0
    some (alignUp size align, max 1 align,
      fields.map (fun f =>
        { name := f.name, offset := 0, ty := f.ty,
          bitOffset := none, bitWidth := none }))

/-- Pack a record according to its kind. -/
def packRecord (d : RecordDef) : Option (Nat × Nat × List FieldLayout) :=
  match d.kind with
  | .struct => packStruct d.fields
  | .union => packUnion d.fields

/-- The pairwise non-overlap condition on packed members, as a decidable check:
distinct members have disjoint byte ranges, except that bitfields of one run
share a storage unit. -/
def nonoverlapCheck (fls : List FieldLayout) : Bool :=
  fls.all (fun f =>
    fls.all (fun g =>
      f == g ||
      (f.bitWidth.isSome && g.bitWidth.isSome &&
        f.offset == g.offset && f.ty == g.ty) ||
      (f.offset + sizeOf f.ty ≤ g.offset || g.offset + sizeOf g.ty ≤ f.offset)))

/-! ## Approved layout statements

The statements below are the checked form of the algorithm above. Their proofs
are the next slice's work. -/

theorem packStruct_sound {fields : List Field} {size align : Nat}
    {fls : List FieldLayout} (h : packStruct fields = some (size, align, fls)) :
    align > 0 ∧ size % align = 0 ∧
      (∀ f, f ∈ fls → f.offset + sizeOf f.ty ≤ size) ∧
      (∀ f, f ∈ fls → f.offset % alignOf f.ty = 0) ∧
      (∀ f, f ∈ fls → ∀ w b, f.bitWidth = some w → f.bitOffset = some b →
        b + w ≤ 8 * sizeOf f.ty) := by
  sorry

theorem packStruct_nonoverlap {fields : List Field} {size align : Nat}
    {fls : List FieldLayout} (h : packStruct fields = some (size, align, fls)) :
    ∀ f, f ∈ fls → ∀ g, g ∈ fls → f ≠ g →
      ((f.bitWidth = none ∧ g.bitWidth = none) →
        f.offset + sizeOf f.ty ≤ g.offset ∨ g.offset + sizeOf g.ty ≤ f.offset) ∧
      ((f.bitWidth = none ∧ g.bitWidth.isSome) →
        f.offset + sizeOf f.ty ≤ g.offset ∨ g.offset + sizeOf g.ty ≤ f.offset) ∧
      ((f.bitWidth.isSome ∧ g.bitWidth.isSome) →
        (f.offset = g.offset ∧ f.ty = g.ty) ∨
        (f.offset + sizeOf f.ty ≤ g.offset ∨ g.offset + sizeOf g.ty ≤ f.offset)) := by
  sorry

theorem packUnion_sound {fields : List Field} {size align : Nat}
    {fls : List FieldLayout} (h : packUnion fields = some (size, align, fls)) :
    align > 0 ∧ size % align = 0 ∧
      (∀ f, f ∈ fls → f.offset = 0) ∧
      (∀ f, f ∈ fls → sizeOf f.ty ≤ size) := by
  sorry

end Sealean.C.Obj
