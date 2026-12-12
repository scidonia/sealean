/-
The object-type vocabulary and LP64 layout algorithm of the C object model.

`OTy` is the type target for the admitted vocabulary the source subset's `STy`
cannot express: plain and signed `char`, `short`, enums, unions,
function-pointer types, and bitfields. The layout algorithm is the model's own,
stated over LP64 widths; it is not a compiler's, and the pinned tables of one
recorded host are checked against it rather than assumed. An object type whose
alignment is zero is malformed; `packStruct` and `packUnion` refuse it rather
than place a member at a non-multiple of its alignment.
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
  if fields.any (fun f => alignOf f.ty == 0) then none
  else
    let st0 : StructState :=
      { cur := 0, maxAlign := 0, out := [], runBase := none, runOff := 0, runBit := 0 }
    match packFields fields st0 with
    | none => none
    | some st => some (alignUp st.cur st.maxAlign, max 1 st.maxAlign, st.out.reverse)

/-- Pack a union: every member at offset 0, the size rounded up from the largest
member's size to the largest member's alignment, and alignment at least one. A
bitfield in a union is refused. -/
def packUnion (fields : List Field) : Option (Nat × Nat × List FieldLayout) :=
  if fields.any (fun f => alignOf f.ty == 0) ||
      fields.any (fun f => f.bitWidth.isSome) then none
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

/-! ## Layout arithmetic

`alignUp` facts, the union maximum folds, and the non-overlap vocabulary used by
the layout proofs. -/

/-- The next aligned offset is never below the current one. -/
private theorem le_alignUp (n a : Nat) : n ≤ alignUp n a := by
  unfold alignUp
  by_cases ha : a = 0
  · simp [ha]
  · have hapos : 0 < a := Nat.pos_of_ne_zero ha
    rw [ite_eq_right ha]
    let q := (n + a - 1) / a
    have hdiv : a * q + (n + a - 1) % a = n + a - 1 := by
      simpa [q] using Nat.div_add_mod (n + a - 1) a
    have hmod : (n + a - 1) % a < a := Nat.mod_lt _ hapos
    have hle : n ≤ a * q := by omega
    change n ≤ q * a
    rw [Nat.mul_comm]
    exact hle

/-- A positive alignment divides the aligned offset. -/
private theorem alignUp_mul (n a : Nat) (ha : 0 < a) : alignUp n a % a = 0 := by
  unfold alignUp
  rw [ite_eq_right (Nat.ne_of_gt ha)]
  exact Nat.mul_mod_left ((n + a - 1) / a) a

/-- The final size is a multiple of the final alignment `max 1 align`. -/
private theorem alignUp_mod_max_one (n a : Nat) : alignUp n a % max 1 a = 0 := by
  by_cases ha : a = 0
  · have hmax : max 1 a = 1 := by simp [ha]
    rw [hmax]
    simpa [alignUp, ha] using Nat.mod_one n
  · have hpos : 0 < a := Nat.pos_of_ne_zero ha
    have hmax : max 1 a = a := Nat.max_eq_right (Nat.succ_le_of_lt hpos)
    rw [hmax]
    exact alignUp_mul n a hpos

/-- A fold of maximum member sizes never drops below its start. -/
private theorem foldl_max_le_self (l : List Field) (a : Nat) :
    a ≤ l.foldl (fun acc f => max acc (sizeOf f.ty)) a := by
  induction l generalizing a with
  | nil => simp
  | cons h t ih =>
      rw [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left a (sizeOf h.ty))
        (ih (max a (sizeOf h.ty)))

/-- Every member's size is at most the fold of maximum member sizes. -/
private theorem le_foldl_max {fs : List Field} {g : Field} (hg : g ∈ fs) (a : Nat) :
    sizeOf g.ty ≤ fs.foldl (fun acc f => max acc (sizeOf f.ty)) a := by
  induction fs generalizing a with
  | nil => simp at hg
  | cons h t ih =>
      rw [List.foldl_cons]
      rw [List.mem_cons] at hg
      rcases hg with heq | hg
      · subst g
        exact Nat.le_trans (Nat.le_max_right a (sizeOf h.ty))
          (foldl_max_le_self t (max a (sizeOf h.ty)))
      · exact ih hg (max a (sizeOf h.ty))

/-! ## Non-overlap invariant for the struct packer

Placement order is reverse (`out` is prepended), so the invariant records that
the members laid out so far end at or before the running offset, that they are
pairwise compatible (`Compat`: disjoint byte ranges, or one bitfield run sharing
a storage unit), and that an open run's members are the entries at its unit
start or zero-sized entries that happen to share that offset. -/

private def Disjoint (f g : FieldLayout) : Prop :=
  f.offset + sizeOf f.ty ≤ g.offset ∨ g.offset + sizeOf g.ty ≤ f.offset

private def SameUnit (f g : FieldLayout) : Prop :=
  f.offset = g.offset ∧ f.ty = g.ty

private def Compat (f g : FieldLayout) : Prop :=
  (f.bitWidth.isSome = true ∧ g.bitWidth.isSome = true ∧ SameUnit f g) ∨
    Disjoint f g

private theorem Compat_comm {f g : FieldLayout} (h : Compat f g) : Compat g f := by
  rcases h with ⟨hf, hg, ho, ht⟩ | hd
  · exact Or.inl ⟨hg, hf, ho.symm, ht.symm⟩
  · exact Or.inr (Or.symm hd)

/-- `Compat` implies each of the three non-overlap cases of the statement. -/
private theorem compat_imp {f g : FieldLayout} (h : Compat f g) :
    ((f.bitWidth = none ∧ g.bitWidth = none) → Disjoint f g) ∧
    ((f.bitWidth = none ∧ g.bitWidth.isSome) → Disjoint f g) ∧
    ((f.bitWidth.isSome ∧ g.bitWidth.isSome) → SameUnit f g ∨ Disjoint f g) := by
  rcases h with ⟨hf, hg, hs⟩ | hd
  · refine ⟨?_, ?_, ?_⟩
    · intro hc; exact absurd hf (by simp [hc.1])
    · intro hc; exact absurd hf (by simp [hc.1])
    · intro _; exact Or.inl hs
  · exact ⟨fun _ => hd, fun _ => hd, fun _ => Or.inr hd⟩

/-- The invariant of an open bitfield run. -/
private def RunOrder (st : StructState) : Prop :=
  match st.runBase with
  | none => True
  | some base =>
      (∀ f, f ∈ st.out → f.offset = st.runOff →
        (f.bitWidth.isSome = true ∧ f.ty = base) ∨ sizeOf f.ty = 0) ∧
      (∀ f, f ∈ st.out → f.offset ≠ st.runOff →
        f.offset + sizeOf f.ty ≤ st.runOff) ∧
      st.runOff + sizeOf base ≤ st.cur

/-- The packing-state invariant for the non-overlap law. -/
private structure OrderWF (st : StructState) : Prop where
  fit : ∀ f, f ∈ st.out → f.offset + sizeOf f.ty ≤ st.cur
  nonoverlap : ∀ f, f ∈ st.out → ∀ g, g ∈ st.out → f ≠ g → Compat f g
  run : RunOrder st

private theorem orderWF_init :
    OrderWF { cur := 0, maxAlign := 0, out := [], runBase := none,
              runOff := 0, runBit := 0 } := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hf; simp at hf
  · intro f hf; simp at hf
  · simp [RunOrder]

/-- Open a bitfield run, preserving the order invariant. -/
private theorem startRun_orderWF {st st' : StructState} {f : Field} {w : Nat}
    (wf : OrderWF st) (h : startRun st f w = some st') : OrderWF st' := by
  simp only [startRun] at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst st'
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      cases List.mem_cons.mp hg with
      | inl heq =>
          subst g
          simp
      | inr hmem =>
          exact Nat.le_trans (wf.fit g hmem)
            (Nat.le_trans (le_alignUp _ _) (Nat.le_add_right _ _))
    · -- new member against the old list, and its reverse
      have hnew : ∀ g, g ∈ st.out → Compat
          ({ name := f.name, offset := alignUp st.cur (alignOf f.ty),
             ty := f.ty, bitOffset := some 0, bitWidth := some w } : FieldLayout) g := by
        intro g hg
        refine Or.inr (Or.inr ?_)
        simpa using Nat.le_trans (wf.fit g hg) (le_alignUp st.cur (alignOf f.ty))
      intro x hx y hy hne
      rw [List.mem_cons] at hx hy
      rcases hx with rfl | hx
      · rcases hy with rfl | hy
        · exact absurd rfl hne
        · exact hnew y hy
      · rcases hy with rfl | hy
        · refine Or.inr (Or.inl ?_)
          simpa using Nat.le_trans (wf.fit x hx) (le_alignUp st.cur (alignOf f.ty))
        · exact wf.nonoverlap x hx y hy hne
    · simp only [RunOrder]
      refine ⟨?_, ?_, ?_⟩
      · intro g hg hoff
        cases List.mem_cons.mp hg with
        | inl heq =>
            subst g
            exact Or.inl ⟨by simp, rfl⟩
        | inr hmem =>
            have hle : st.cur ≤ g.offset := by
              rw [hoff]
              exact le_alignUp st.cur (alignOf f.ty)
            have hsz : sizeOf g.ty = 0 := by
              have := wf.fit g hmem
              omega
            exact Or.inr hsz
      · intro g hg hoff
        cases List.mem_cons.mp hg with
        | inl heq =>
            subst g
            exact absurd hoff (by simp)
        | inr hmem =>
            exact Nat.le_trans (wf.fit g hmem) (le_alignUp st.cur (alignOf f.ty))
      · exact Nat.le_refl _

/-- Add a member to an open bitfield run, preserving the order invariant. -/
private theorem addBit_orderWF {st st' : StructState} {base : OTy} {f : Field} {w : Nat}
    (wf : OrderWF st) (hr : st.runBase = some base)
    (h : addBit st base f w = some st') : OrderWF st' := by
  unfold addBit at h
  split at h
  · simp at h
  · dsimp only at h
    simp only [Option.some.injEq] at h
    subst st'
    have hrun := wf.run
    simp only [RunOrder, hr] at hrun
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      rw [List.mem_cons] at hg
      rcases hg with rfl | hg
      · simpa using hrun.2.2
      · exact wf.fit g hg
    · have hnew : ∀ g, g ∈ st.out → Compat
          ({ name := f.name, offset := st.runOff, ty := base,
             bitOffset := some st.runBit, bitWidth := some w } : FieldLayout) g := by
        intro g hg
        by_cases ho : g.offset = st.runOff
        · rcases hrun.1 g hg ho with ⟨hgbit, hgty⟩ | hgsz
          · exact Or.inl ⟨by simp, hgbit, ho.symm, hgty.symm⟩
          · refine Or.inr (Or.inr ?_)
            simp [hgsz, ho]
        · exact Or.inr (Or.inr (by simpa using hrun.2.1 g hg ho))
      intro x hx y hy hne
      rw [List.mem_cons] at hx hy
      rcases hx with rfl | hx
      · rcases hy with rfl | hy
        · exact absurd rfl hne
        · exact hnew y hy
      · rcases hy with rfl | hy
        · exact Compat_comm (hnew x hx)
        · exact wf.nonoverlap x hx y hy hne
    · simp only [RunOrder, hr]
      refine ⟨?_, ?_, ?_⟩
      · intro g hg hoff
        cases List.mem_cons.mp hg with
        | inl heq =>
            subst g
            exact Or.inl ⟨by simp, rfl⟩
        | inr hmem =>
            exact hrun.1 g hmem hoff
      · intro g hg hoff
        cases List.mem_cons.mp hg with
        | inl heq =>
            subst g
            exact absurd hoff (by simp)
        | inr hmem =>
            exact hrun.2.1 g hmem hoff
      · simpa using hrun.2.2

/-- One placement step preserves the order invariant. -/
private theorem stepField_orderWF {st st' : StructState} {f : Field}
    (wf : OrderWF st) (h : stepField st f = some st') : OrderWF st' := by
  cases hbw : f.bitWidth with
  | none =>
      simp only [stepField, hbw] at h
      simp only [Option.some.injEq] at h
      subst st'
      refine ⟨?_, ?_, ?_⟩
      · intro g hg
        rw [List.mem_cons] at hg
        rcases hg with rfl | hg
        · simp
        · exact Nat.le_trans (wf.fit g hg)
            (Nat.le_trans (le_alignUp _ _) (Nat.le_add_right _ _))
      · intro x hx y hy hne
        rw [List.mem_cons] at hx hy
        rcases hx with rfl | hx
        · rcases hy with rfl | hy
          · exact absurd rfl hne
          · refine Or.inr (Or.inr ?_)
            exact Nat.le_trans (wf.fit y hy) (le_alignUp _ _)
        · rcases hy with rfl | hy
          · exact Or.inr (Or.inl (Nat.le_trans (wf.fit x hx) (le_alignUp _ _)))
          · exact wf.nonoverlap x hx y hy hne
      · simp [RunOrder]
  | some w =>
      simp only [stepField, hbw] at h
      cases hr : st.runBase with
      | none =>
          simp only [hr] at h
          exact startRun_orderWF wf h
      | some base =>
          simp only [hr] at h
          exact addBit_orderWF wf hr h

/-- `packFields` preserves the order invariant. -/
private theorem packFields_orderWF :
    ∀ (fs : List Field) (st st' : StructState),
      packFields fs st = some st' → OrderWF st → OrderWF st' := by
  intro fs
  induction fs with
  | nil =>
      intro st st' h wf
      simp [packFields] at h
      subst st'
      exact wf
  | cons f rest ih =>
      intro st st' h wf
      simp only [packFields] at h
      cases hs : stepField st f with
      | none => simp [hs] at h
      | some st1 =>
          simp only [hs] at h
          exact ih st1 st' h (stepField_orderWF wf hs)

/-! ## Soundness invariant for the struct packer

The zero-alignment guard makes every placed type's alignment positive, so the
ordinary and run-start offsets are multiples of their alignment. The invariant
also records member extents and the bitfield width bound. -/

/-- Alignment facts of an open bitfield run. -/
private def RunAlign (st : StructState) : Prop :=
  match st.runBase with
  | none => True
  | some base =>
      st.runOff % alignOf base = 0 ∧ st.runOff + sizeOf base ≤ st.cur

private structure SoundWF (st : StructState) : Prop where
  fit : ∀ f, f ∈ st.out → f.offset + sizeOf f.ty ≤ st.cur
  aligned : ∀ f, f ∈ st.out → f.offset % alignOf f.ty = 0
  bitfit : ∀ f, f ∈ st.out → ∀ w b, f.bitWidth = some w → f.bitOffset = some b →
    b + w ≤ 8 * sizeOf f.ty
  run : RunAlign st

private theorem soundWF_init :
    SoundWF { cur := 0, maxAlign := 0, out := [], runBase := none,
              runOff := 0, runBit := 0 } := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf; simp at hf
  · intro f hf; simp at hf
  · intro f hf; simp at hf
  · simp [RunAlign]

private theorem startRun_soundWF {st st' : StructState} {f : Field} {w : Nat}
    (wf : SoundWF st) (hpos : 0 < alignOf f.ty)
    (h : startRun st f w = some st') : SoundWF st' := by
  simp only [startRun] at h
  split at h
  · simp at h
  · rename_i hcheck
    simp only [Option.some.injEq] at h
    subst st'
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g hg
      cases List.mem_cons.mp hg with
      | inl heq =>
          subst g
          simp
      | inr hmem =>
          exact Nat.le_trans (wf.fit g hmem)
            (Nat.le_trans (le_alignUp _ _) (Nat.le_add_right _ _))
    · intro g hg
      cases List.mem_cons.mp hg with
      | inl heq =>
          subst g
          exact alignUp_mul st.cur (alignOf f.ty) hpos
      | inr hmem => exact wf.aligned g hmem
    · intro g hg w' b hw hb
      cases List.mem_cons.mp hg with
      | inl heq =>
          subst g
          injection hw with hw'
          injection hb with hb'
          have hle : w ≤ 8 * sizeOf f.ty := Nat.le_of_not_gt hcheck
          change b + w' ≤ 8 * sizeOf f.ty
          omega
      | inr hmem => exact wf.bitfit g hmem w' b hw hb
    · simp only [RunAlign]
      exact ⟨alignUp_mul st.cur (alignOf f.ty) hpos, Nat.le_refl _⟩

private theorem addBit_soundWF {st st' : StructState} {base : OTy} {f : Field} {w : Nat}
    (wf : SoundWF st) (hr : st.runBase = some base)
    (h : addBit st base f w = some st') : SoundWF st' := by
  unfold addBit at h
  split at h
  · simp at h
  · rename_i hcheck
    simp only [Option.some.injEq] at h
    subst st'
    have hrun := wf.run
    simp only [RunAlign, hr] at hrun
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g hg
      cases List.mem_cons.mp hg with
      | inl heq =>
          subst g
          simpa using hrun.2
      | inr hmem => exact wf.fit g hmem
    · intro g hg
      cases List.mem_cons.mp hg with
      | inl heq =>
          subst g
          simpa using hrun.1
      | inr hmem => exact wf.aligned g hmem
    · intro g hg w' b hw hb
      cases List.mem_cons.mp hg with
      | inl heq =>
          subst g
          injection hw with hw'
          injection hb with hb'
          have hle : st.runBit + w ≤ 8 * sizeOf base := Nat.le_of_not_gt hcheck
          change b + w' ≤ 8 * sizeOf base
          omega
      | inr hmem => exact wf.bitfit g hmem w' b hw hb
    · simp only [RunAlign, hr]
      exact hrun

private theorem stepField_soundWF {st st' : StructState} {f : Field}
    (wf : SoundWF st) (hpos : 0 < alignOf f.ty)
    (h : stepField st f = some st') : SoundWF st' := by
  cases hbw : f.bitWidth with
  | none =>
      simp only [stepField, hbw] at h
      simp only [Option.some.injEq] at h
      subst st'
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro g hg
        cases List.mem_cons.mp hg with
        | inl heq =>
            subst g
            simp
        | inr hmem =>
            exact Nat.le_trans (wf.fit g hmem)
              (Nat.le_trans (le_alignUp _ _) (Nat.le_add_right _ _))
      · intro g hg
        cases List.mem_cons.mp hg with
        | inl heq =>
            subst g
            exact alignUp_mul st.cur (alignOf f.ty) hpos
        | inr hmem => exact wf.aligned g hmem
      · intro g hg w' b hw hb
        cases List.mem_cons.mp hg with
        | inl heq =>
            subst g
            cases hw
        | inr hmem => exact wf.bitfit g hmem w' b hw hb
      · simp [RunAlign]
  | some w =>
      simp only [stepField, hbw] at h
      cases hr : st.runBase with
      | none =>
          simp only [hr] at h
          exact startRun_soundWF wf hpos h
      | some base =>
          simp only [hr] at h
          exact addBit_soundWF wf hr h

private theorem packFields_soundWF :
    ∀ (fs : List Field) (st st' : StructState),
      packFields fs st = some st' → SoundWF st →
      (∀ f, f ∈ fs → 0 < alignOf f.ty) → SoundWF st' := by
  intro fs
  induction fs with
  | nil =>
      intro st st' h wf _
      simp [packFields] at h
      subst st'
      exact wf
  | cons f rest ih =>
      intro st st' h wf hpos
      simp only [packFields] at h
      cases hs : stepField st f with
      | none => simp [hs] at h
      | some st1 =>
          simp only [hs] at h
          exact ih st1 st' h (stepField_soundWF wf (hpos f (by simp)) hs)
            (fun g hg => hpos g (List.mem_cons.mpr (Or.inr hg)))

/-- A `false` zero-alignment guard makes every declared member's alignment
positive. -/
private theorem any_alignZero_false {fields : List Field}
    (h : ¬ (fields.any (fun f => alignOf f.ty == 0) = true)) :
    ∀ f, f ∈ fields → 0 < alignOf f.ty := by
  have hfalse : fields.any (fun f => alignOf f.ty == 0) = false := by
    cases hany : fields.any (fun f => alignOf f.ty == 0) with
    | false => rfl
    | true => exact absurd hany h
  intro f hf
  have hf' := (List.any_eq_false.mp hfalse) f hf
  have hne : alignOf f.ty ≠ 0 := by
    intro hz
    exact hf' (by simp [hz])
  exact Nat.pos_iff_ne_zero.mpr hne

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
  unfold packStruct at h
  split at h
  · simp at h
  · rename_i hno
    dsimp only at h
    split at h
    · simp at h
    · rename_i st hpack
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨hsize, halign, hfls⟩
      subst size
      subst align
      subst fls
      have hpos : ∀ f, f ∈ fields → 0 < alignOf f.ty := any_alignZero_false hno
      have wf := packFields_soundWF fields _ st hpack soundWF_init hpos
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left 1 _)
      · exact alignUp_mod_max_one _ _
      · intro f hf
        rw [List.mem_reverse] at hf
        exact Nat.le_trans (wf.fit f hf) (le_alignUp _ _)
      · intro f hf
        rw [List.mem_reverse] at hf
        exact wf.aligned f hf
      · intro f hf w b hw hb
        rw [List.mem_reverse] at hf
        exact wf.bitfit f hf w b hw hb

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
  unfold packStruct at h
  split at h
  · simp at h
  · dsimp only at h
    split at h
    · simp at h
    · rename_i st hpack
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, _, hfls⟩
      subst fls
      have wf := packFields_orderWF fields _ st hpack orderWF_init
      intro f hf g hg hne
      rw [List.mem_reverse] at hf hg
      exact compat_imp (wf.nonoverlap f hf g hg hne)

theorem packUnion_sound {fields : List Field} {size align : Nat}
    {fls : List FieldLayout} (h : packUnion fields = some (size, align, fls)) :
    align > 0 ∧ size % align = 0 ∧
      (∀ f, f ∈ fls → f.offset = 0) ∧
      (∀ f, f ∈ fls → sizeOf f.ty ≤ size) := by
  unfold packUnion at h
  split at h
  · simp at h
  · dsimp only at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hsize, halign, hfls⟩
    subst size
    subst align
    subst fls
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left 1 _)
    · exact alignUp_mod_max_one _ _
    · intro f hf
      rw [List.mem_map] at hf
      rcases hf with ⟨g, _, rfl⟩
      rfl
    · intro f hf
      rw [List.mem_map] at hf
      rcases hf with ⟨g, hg, rfl⟩
      exact Nat.le_trans (le_foldl_max hg 0) (le_alignUp _ _)

end Sealean.C.Obj
