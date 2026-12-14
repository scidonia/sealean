/-
Tentative file-scope objects and typed zero-initialisation.

A file-scope object without an initialiser and without `extern` storage is a
tentative definition in C: the linker gives it storage and static storage is
zero-initialised. This module states the checker's classification rule and the
allocation law of the executor's `zeroObjectWith`: integer and enum leaves hold
zero bytes, pointer leaves hold the eight null-pointer fragments, and arrays
and records recurse into their elements and fields. A raw byte zero in a
pointer chunk would decode undefined, so the pointer leaf is written as the
null pointer's fragments rather than as zero bytes.
-/
import Sealean.C.Source.Admission.Check
import Sealean.C.Source.Admission.Init

namespace Sealean.C.Source.Admission

open Sealean Sealean.C.Obj Sealean.Extern

/- The zero-initialisation precondition on a type: pointer and integer leaves
are zeroable, arrays with more than one element have positive element size, and
a record's known fields are zeroable with byte ranges inside the record and
compatible with each other. -/
mutual
inductive Zeroable (ctx : ExecCtx) (unit : Option String) : CTy → Prop
  | voidTy : Zeroable ctx unit .void
  | opaqueTy (n : String) : Zeroable ctx unit (.opaque n)
  | funcTy (r : CTy) (ps : List CTy) (v : Bool) :
      Zeroable ctx unit (.func r ps v)
  | ptr (t : CTy) : Zeroable ctx unit (.ptr t)
  | integer {t : CTy} : t.isInteger = true → Zeroable ctx unit t
  | enum {n : String} {base : CTy} : Zeroable ctx unit base →
      Zeroable ctx unit (.enum n base)
  | array {t : CTy} {n : Nat} : Zeroable ctx unit t →
      (n ≤ 1 ∨ 0 < t.sizeOf) → Zeroable ctx unit (.array t n)
  | record {tag : String} {size align : Nat} :
      (∀ fs, ctx.fieldsOf? unit tag = some fs → ∀ f ∈ fs,
        f.offset + f.ty.sizeOf ≤ size) →
      (∀ fs, ctx.fieldsOf? unit tag = some fs → FieldsZeroable ctx unit fs) →
      Zeroable ctx unit (.record tag size align)

inductive FieldsZeroable (ctx : ExecCtx) (unit : Option String) :
    List FieldSlot → Prop
  | nil : FieldsZeroable ctx unit []
  | cons {f : FieldSlot} {fs : List FieldSlot} :
      (f.bitWidth.isNone = true → Zeroable ctx unit f.ty) →
      FieldsZeroable ctx unit fs →
      (∀ g ∈ fs,
        (f.offset + f.ty.sizeOf ≤ g.offset ∨
         g.offset + g.ty.sizeOf ≤ f.offset) ∨
        (f.bitWidth.isSome = true ∧ g.bitWidth.isSome = true)) →
      FieldsZeroable ctx unit (f :: fs)
end

/-- The three tentative `nss` file-scope objects of the recorded shim:
`nss_init_started` and `nss_init_completed` as `u8` flags, and `subid_nss` as a
pointer to the `subid_nss_ops` record. -/
def tentativeNssDecls : List GlobalDecl :=
  [ { name := "nss_init_started", unit := "nss", ty := .u8,
      static := true, init := none },
    { name := "nss_init_completed", unit := "nss", ty := .u8,
      static := true, init := none },
    { name := "subid_nss", unit := "nss",
      ty := .ptr (.record "subid_nss_ops" 40 8),
      static := true, init := none } ]

/-! ## Memory and predicate helpers -/

private theorem zeroable_of_isInteger (ctx : ExecCtx) (unit : Option String) :
    ∀ (ty : CTy), ty.isInteger = true → Zeroable ctx unit ty
  | .void, h => by simp [CTy.isInteger] at h
  | .i8, _ => Zeroable.integer rfl
  | .u8, _ => Zeroable.integer rfl
  | .i16, _ => Zeroable.integer rfl
  | .u16, _ => Zeroable.integer rfl
  | .i32, _ => Zeroable.integer rfl
  | .u32, _ => Zeroable.integer rfl
  | .i64, _ => Zeroable.integer rfl
  | .u64, _ => Zeroable.integer rfl
  | .ptr _, h => by simp [CTy.isInteger] at h
  | .array _ _, h => by simp [CTy.isInteger] at h
  | .record _ _ _, h => by simp [CTy.isInteger] at h
  | .opaque _, h => by simp [CTy.isInteger] at h
  | .enum n base, h =>
      Zeroable.enum
        (zeroable_of_isInteger ctx unit base (by simpa [CTy.isInteger] using h))
  | .func _ _ _, h => by simp [CTy.isInteger] at h

private theorem zeroObjectAt_integer_bytes (ctx : ExecCtx) (unit : Option String) :
    ∀ (ty : CTy), ty.isInteger = true →
      ∀ {m : Mem} {b : Block} {o : Offset},
        ZeroObjectAt ctx unit m b o ty →
        memBytesEq m b o (List.replicate ty.sizeOf (0 : UInt8))
  | .void, hint, _m, _b, _o, _h => by simp [CTy.isInteger] at hint
  | .i8, _hint, _m, _b, _o, h => by cases h with | integer _ hbytes => exact hbytes
  | .u8, _hint, _m, _b, _o, h => by cases h with | integer _ hbytes => exact hbytes
  | .i16, _hint, _m, _b, _o, h => by cases h with | integer _ hbytes => exact hbytes
  | .u16, _hint, _m, _b, _o, h => by cases h with | integer _ hbytes => exact hbytes
  | .i32, _hint, _m, _b, _o, h => by cases h with | integer _ hbytes => exact hbytes
  | .u32, _hint, _m, _b, _o, h => by cases h with | integer _ hbytes => exact hbytes
  | .i64, _hint, _m, _b, _o, h => by cases h with | integer _ hbytes => exact hbytes
  | .u64, _hint, _m, _b, _o, h => by cases h with | integer _ hbytes => exact hbytes
  | .ptr _, hint, _m, _b, _o, _h => by simp [CTy.isInteger] at hint
  | .array _ _, hint, _m, _b, _o, _h => by simp [CTy.isInteger] at hint
  | .record _ _ _, hint, _m, _b, _o, _h => by simp [CTy.isInteger] at hint
  | .opaque _, hint, _m, _b, _o, _h => by simp [CTy.isInteger] at hint
  | .enum _ base, hint, _m, _b, _o, h => by
      cases h with
      | enum hbase =>
          have hb : base.isInteger = true := by simpa [CTy.isInteger] using hint
          have hres := zeroObjectAt_integer_bytes ctx unit base hb hbase
          simpa [CTy.sizeOf] using hres
      | integer _ hbytes => exact hbytes
  | .func _ _ _, hint, _m, _b, _o, _h => by simp [CTy.isInteger] at hint

private theorem zeroObjectAt_ptr_null
    {ctx : ExecCtx} {unit : Option String} {m : Mem} {b : Block} {o : Offset}
    {t : CTy} (h : ZeroObjectAt ctx unit m b o (.ptr t)) :
    memPtrAt m b o .null := by
  cases h with
  | ptr hptr => exact hptr
  | integer hidx _ => simp [CTy.isInteger] at hidx

private def CellsChangeOnly (m m' : Mem) (b : Block) (o w : Nat) : Prop :=
  ∀ (x : Block) (j : Offset), x ≠ b ∨ ¬ (o ≤ j ∧ j < o + w) →
    m'.cell? x j = m.cell? x j

private theorem mem_store_spec {m m' : Mem} {c : Chunk} {b : Block}
    {o : Offset} {v : Val} (h : m.store c b o v = .ok m') :
    ∃ blk, m.blocks b = some blk ∧ o + c.size ≤ blk.size ∧
      o % c.align = 0 ∧ blk.canWrite o c.size = true ∧
      m' = { m with
             blocks := fun x => if x = b then
               some (blk.writeRange o (c.encode v)) else m.blocks x } := by
  unfold Mem.store at h
  cases hb : m.blocks b with
  | none => simp [hb] at h
  | some blk =>
      simp only [hb] at h
      by_cases hbound : o + c.size > blk.size
      · simp [hbound] at h
      · by_cases halign : o % c.align ≠ 0
        · simp [hbound, halign] at h
        · by_cases hwrite : !blk.canWrite o c.size
          · simp [hbound, halign, hwrite] at h
          · have hcan : blk.canWrite o c.size = true := by
              cases hcw : blk.canWrite o c.size with
              | false => simp [hcw] at hwrite
              | true => rfl
            rw [if_neg hbound] at h
            rw [if_neg halign] at h
            rw [if_neg hwrite] at h
            cases h
            refine ⟨blk, rfl, Nat.le_of_not_gt hbound, ?_, hcan, rfl⟩
            · by_cases hmod : o % c.align = 0
              · exact hmod
              · exact False.elim (halign hmod)

private theorem storeBytes_spec {m m' : ObjMem} {r : Ref} {vals : List MemVal}
    (h : storeBytes m r vals = .ok m') :
    ∃ blk, m.mem.blocks r.block = some blk ∧
      r.off + vals.length ≤ blk.size ∧
      m'.mem.blocks = (fun x => if x = r.block then
        some (blk.writeRange r.off vals) else m.mem.blocks x) ∧
      m'.mem.next = m.mem.next := by
  unfold storeBytes at h
  cases hb : m.mem.blocks r.block with
  | none => simp [hb] at h
  | some blk =>
      simp only [hb] at h
      by_cases hbound : r.off + vals.length > blk.size
      · simp [hbound] at h
      · by_cases hwrite : !blk.canWrite r.off vals.length
        · simp [hbound, hwrite] at h
        · have hcan : blk.canWrite r.off vals.length = true := by
            cases hcw : blk.canWrite r.off vals.length with
            | false => simp [hcw] at hwrite
            | true => rfl
          rw [if_neg hbound] at h
          rw [if_neg hwrite] at h
          cases h
          refine ⟨blk, rfl, Nat.le_of_not_gt hbound, rfl, rfl⟩

private theorem storeBytes_cell_in {m m' : ObjMem} {r : Ref}
    {vals : List MemVal} (h : storeBytes m r vals = .ok m')
    {i : Nat} (hi : i < vals.length) :
    m'.mem.cell? r.block (r.off + i) = some (vals.getD i .undef) := by
  obtain ⟨blk, hb, hin, hm, _⟩ := storeBytes_spec h
  unfold Mem.cell?
  simp only [hm, if_pos rfl, Alloc.writeRange_size]
  have hlt : r.off + i < blk.size :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi r.off) hin
  simp [hlt, Alloc.writeRange_size, Alloc.writeRange_at blk r.off vals hi]

private theorem storeBytes_cell_other {m m' : ObjMem} {r : Ref}
    {vals : List MemVal} (h : storeBytes m r vals = .ok m')
    (x : Block) (hx : x ≠ r.block) (j : Offset) :
    m'.mem.cell? x j = m.mem.cell? x j := by
  obtain ⟨blk, hb, hin, hm, _⟩ := storeBytes_spec h
  unfold Mem.cell?
  rw [hm]
  simp [hx]

private theorem storeBytes_cell_out_same {m m' : ObjMem} {r : Ref}
    {vals : List MemVal} (h : storeBytes m r vals = .ok m')
    {j : Offset} (hj : ¬ (r.off ≤ j ∧ j < r.off + vals.length)) :
    m'.mem.cell? r.block j = m.mem.cell? r.block j := by
  obtain ⟨blk, hb, hin, hm, _⟩ := storeBytes_spec h
  unfold Mem.cell?
  simp only [hm, if_pos rfl, Alloc.writeRange_size, hb]
  by_cases hlt : j < blk.size
  · simp [hlt, Alloc.writeRange_size, Alloc.writeRange_out blk r.off vals hj]
  · simp [hlt, Alloc.writeRange_size]

private theorem storeBytes_cellsChangeOnly {m m' : ObjMem} {r : Ref}
    {vals : List MemVal} (h : storeBytes m r vals = .ok m') :
    CellsChangeOnly m.mem m'.mem r.block r.off vals.length := by
  intro x j hcond
  by_cases hx : x = r.block
  · subst hx
    have hnot : ¬ (r.off ≤ j ∧ j < r.off + vals.length) := by
      rcases hcond with hne | hn
      · exact absurd rfl hne
      · exact hn
    exact storeBytes_cell_out_same h hnot
  · exact storeBytes_cell_other h x hx j

private theorem storeBytes_target_block {m m' : ObjMem} {r : Ref}
    {vals : List MemVal} (h : storeBytes m r vals = .ok m')
    (blk : Alloc) (hblk : m.mem.blocks r.block = some blk) :
    ∃ blk', m'.mem.blocks r.block = some blk' ∧ blk'.size = blk.size := by
  obtain ⟨blk0, hb0, hin, hm, _⟩ := storeBytes_spec h
  rw [hb0] at hblk
  injection hblk with habl
  subst habl
  refine ⟨blk0.writeRange r.off vals, ?_, Alloc.writeRange_size blk0 r.off vals⟩
  rw [hm]
  simp

private theorem storeBytes_next {m m' : ObjMem} {r : Ref} {vals : List MemVal}
    (h : storeBytes m r vals = .ok m') : m'.mem.next = m.mem.next := by
  obtain ⟨_, _, _, _, hnext⟩ := storeBytes_spec h
  exact hnext

private theorem storeBytes_other_blocks {m m' : ObjMem} {r : Ref}
    {vals : List MemVal} (h : storeBytes m r vals = .ok m')
    (x : Block) (hx : x ≠ r.block) :
    m'.mem.blocks x = m.mem.blocks x := by
  obtain ⟨_, _, _, hm, _⟩ := storeBytes_spec h
  rw [hm]
  simp [hx]

private theorem getD_replicate_MemVal_zero {n i : Nat} (hi : i < n) :
    (List.replicate n (MemVal.byte (0 : UInt8))).getD i .undef = MemVal.byte 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  rw [if_pos hi]
  rfl

private theorem getD_replicate_UInt8_zero {n i : Nat} (hi : i < n) :
    (List.replicate n (0 : UInt8)).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  rw [if_pos hi]
  rfl

private theorem zeroBytesAt_props {obj obj' : ObjMem} {b : Block} {o : Offset}
    {n : Nat} (h : zeroBytesAt obj b o n = .ok obj') :
    CellsChangeOnly obj.mem obj'.mem b o n ∧
    obj'.mem.next = obj.mem.next ∧
    (∀ x, x ≠ b → obj'.mem.blocks x = obj.mem.blocks x) ∧
    (∀ blk, obj.mem.blocks b = some blk →
      ∃ blk', obj'.mem.blocks b = some blk' ∧ blk'.size = blk.size) ∧
    memBytesEq obj'.mem b o (List.replicate n (0 : UInt8)) := by
  unfold zeroBytesAt at h
  have hcc := storeBytes_cellsChangeOnly h
  have hnxt := storeBytes_next h
  have hlen : (List.replicate n (MemVal.byte 0)).length = n := by simp
  refine ⟨?_, hnxt, ?_, ?_, ?_⟩
  · simpa [hlen] using hcc
  · intro x hx; exact storeBytes_other_blocks h x hx
  · intro blk hb; exact storeBytes_target_block h blk hb
  · intro i hi
    have hiN : i < n := by simpa using hi
    have hi' : i < (List.replicate n (MemVal.byte 0)).length := by simpa [hlen] using hi
    have hcell := storeBytes_cell_in h hi'
    rw [getD_replicate_MemVal_zero (n := n) (i := i) hiN] at hcell
    rw [getD_replicate_UInt8_zero (n := n) (i := i) hiN]
    simpa using hcell

private theorem cell_of_memBytesEq_replicate
    {m : Mem} {b : Block} {o : Offset} {n : Nat} {i : Nat} (hi : i < n)
    (h : memBytesEq m b o (List.replicate n (0 : UInt8))) :
    m.cell? b (o + i) = some (.byte 0) := by
  have hcell := h i (by simpa using hi)
  rw [getD_replicate_UInt8_zero hi] at hcell
  exact hcell

private theorem memPtrAt_stable {m m' : Mem} {b : Block} {x : Offset} {p : Val}
    {a w : Nat} (h : memPtrAt m b x p)
    (hc : CellsChangeOnly m m' b a w)
    (hdisj : x + 8 ≤ a ∨ a + w ≤ x) :
    memPtrAt m' b x p := by
  intro i hi
  rcases hdisj with hle | hle
  · have hj : ¬ (a ≤ x + i ∧ x + i < a + w) := by
      intro hmem
      have hlt := Nat.add_lt_add_left hi x
      exact Nat.lt_irrefl (x + i)
        (Nat.lt_of_lt_of_le hlt (Nat.le_trans hle hmem.1))
    exact (hc b (x + i) (Or.inr hj)).trans (h i hi)
  · have hj : ¬ (a ≤ x + i ∧ x + i < a + w) := by
      intro hmem
      have hxle : x ≤ x + i := Nat.le_add_right x i
      exact Nat.lt_irrefl (a + w)
        (Nat.lt_of_le_of_lt (Nat.le_trans hle hxle) hmem.2)
    exact (hc b (x + i) (Or.inr hj)).trans (h i hi)

private theorem memBytesEq_stable {m m' : Mem} {b : Block} {x : Offset}
    {bs : List UInt8} {a w : Nat} (h : memBytesEq m b x bs)
    (hc : CellsChangeOnly m m' b a w)
    (hdisj : x + bs.length ≤ a ∨ a + w ≤ x) :
    memBytesEq m' b x bs := by
  intro i hi
  rcases hdisj with hle | hle
  · have hj : ¬ (a ≤ x + i ∧ x + i < a + w) := by
      intro hmem
      have hlt := Nat.add_lt_add_left hi x
      exact Nat.lt_irrefl (x + i)
        (Nat.lt_of_lt_of_le hlt (Nat.le_trans hle hmem.1))
    exact (hc b (x + i) (Or.inr hj)).trans (h i hi)
  · have hj : ¬ (a ≤ x + i ∧ x + i < a + w) := by
      intro hmem
      have hxle : x ≤ x + i := Nat.le_add_right x i
      exact Nat.lt_irrefl (a + w)
        (Nat.lt_of_le_of_lt (Nat.le_trans hle hxle) hmem.2)
    exact (hc b (x + i) (Or.inr hj)).trans (h i hi)

private theorem memBytesEq_zero_after_zeroBytesAt
    {obj obj' : ObjMem} {z : Block} {a w : Offset} {b : Block} {x : Offset}
    {n : Nat} (hs : zeroBytesAt obj z a w = .ok obj')
    (h : memBytesEq obj.mem b x (List.replicate n (0 : UInt8))) :
    memBytesEq obj'.mem b x (List.replicate n (0 : UInt8)) := by
  intro i hi
  have hi' : i < n := by simpa using hi
  by_cases hzb : b = z
  · rw [hzb] at h ⊢
    have hold := h i hi
    unfold zeroBytesAt at hs
    by_cases hrange : a ≤ x + i ∧ x + i < a + w
    · have hr1 : a ≤ x + i := hrange.1
      have hr2 : x + i < a + w := hrange.2
      have hk : a + (x + i - a) = x + i := Nat.add_sub_of_le hr1
      have hkw : x + i - a < w := Nat.sub_lt_left_of_lt_add hr1 hr2
      have hklen : x + i - a < (List.replicate w (MemVal.byte 0)).length := by
        simpa using hkw
      have hcell := storeBytes_cell_in hs hklen
      rw [getD_replicate_MemVal_zero (n := w) (i := x + i - a) hkw] at hcell
      have hcell' : obj'.mem.cell? z (a + (x + i - a)) = some (.byte 0) := hcell
      rw [hk] at hcell'
      rw [getD_replicate_UInt8_zero (n := n) (i := i) hi']
      exact hcell'
    · have hnot : ¬ (a ≤ x + i ∧ x + i < a + (List.replicate w (MemVal.byte 0)).length) := by
        simpa using hrange
      have hcell := storeBytes_cell_out_same hs hnot
      exact hcell.trans hold
  · have hold := h i hi
    unfold zeroBytesAt at hs
    have hcell := storeBytes_cell_other hs b hzb (x + i)
    exact hcell.trans hold

private theorem fieldsZeroable_field_zeroable
    {ctx : ExecCtx} {unit : Option String} :
    ∀ {fs : List FieldSlot}, FieldsZeroable ctx unit fs →
      ∀ {f : FieldSlot}, f ∈ fs → f.bitWidth.isNone = true →
        Zeroable ctx unit f.ty := by
  intro fs
  induction fs with
  | nil => intro hfs f hmem _; cases hmem
  | cons head rest ih =>
      intro hfs f hmem hbit
      cases hfs with
      | cons hfTy hfsRest hdisj =>
          rcases List.mem_cons.mp hmem with heq | hmem'
          · subst heq; exact hfTy hbit
          · exact ih hfsRest hmem' hbit

private theorem zeroObjectAt_stable
    (ctx : ExecCtx) (unit : Option String) {m m' : Mem} {b : Block}
    {a w : Nat} (hc : CellsChangeOnly m m' b a w) :
    ∀ {x : Offset} {ty : CTy}, Zeroable ctx unit ty →
      ZeroObjectAt ctx unit m b x ty →
      (x + ty.sizeOf ≤ a ∨ a + w ≤ x) →
      ZeroObjectAt ctx unit m' b x ty := by
  intro x ty hz hrel hdisj
  revert hz hdisj
  induction hrel with
  | nonObjectVoid => intro _ _; exact .nonObjectVoid
  | nonObjectOpaque => intro _ _; exact .nonObjectOpaque
  | nonObjectFunc => intro _ _; exact .nonObjectFunc
  | ptr hptr =>
      intro _ hdisj
      exact .ptr (memPtrAt_stable hptr hc (by simpa [CTy.sizeOf] using hdisj))
  | integer hidx hbytes =>
      intro _ hdisj
      exact .integer hidx (memBytesEq_stable hbytes hc (by simpa using hdisj))
  | enum hbase ih =>
      intro hz hdisj
      cases hz with
      | enum hzb =>
          exact .enum (ih hzb (by simpa [CTy.sizeOf] using hdisj))
      | integer hidx =>
          have hzb : Zeroable ctx unit _ :=
            zeroable_of_isInteger ctx unit _ (by simpa [CTy.isInteger] using hidx)
          exact .enum (ih hzb (by simpa [CTy.sizeOf] using hdisj))
  | array harr ih =>
      intro hz hdisj
      rename_i x0 t n
      cases hz with
      | array hzt hpos =>
          refine .array ?_
          intro i hi
          have hdisjElem :
              (x0 + i * t.sizeOf) + t.sizeOf ≤ a ∨
                a + w ≤ x0 + i * t.sizeOf := by
            rcases hdisj with hleft | hright
            · left
              have h1 : i + 1 ≤ n := Nat.succ_le_of_lt hi
              have hmul : (i + 1) * t.sizeOf ≤ n * t.sizeOf :=
                Nat.mul_le_mul_right t.sizeOf h1
              have hassoc : x0 + i * t.sizeOf + t.sizeOf =
                  x0 + (i + 1) * t.sizeOf := by
                rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
              have hle : x0 + (i + 1) * t.sizeOf ≤ x0 + n * t.sizeOf :=
                Nat.add_le_add_left hmul x0
              have hle' : x0 + (i + 1) * t.sizeOf ≤ x0 + t.sizeOf * n := by
                simpa [Nat.mul_comm n t.sizeOf] using hle
              rw [hassoc]
              exact Nat.le_trans hle' hleft
            · right
              exact Nat.le_trans hright (Nat.le_add_right x0 (i * t.sizeOf))
          exact ih i hi hzt hdisjElem
      | integer hidx => simp [CTy.isInteger] at hidx
  | record hbf hnb hnone ih =>
      intro hz hdisj
      rename_i x0 tag size align
      cases hz with
      | record hext hfieldsz =>
          refine .record ?_ ?_ ?_
          · intro fs hfs f hf hsome
            have hbytes := hbf fs hfs f hf hsome
            have hfend : f.offset + f.ty.sizeOf ≤ size := hext fs hfs f hf
            have hdisjF :
                x0 + f.offset + f.ty.sizeOf ≤ a ∨ a + w ≤ x0 + f.offset := by
              rcases hdisj with hleft | hright
              · left
                have h1 : x0 + f.offset + f.ty.sizeOf =
                    x0 + (f.offset + f.ty.sizeOf) :=
                  Nat.add_assoc x0 f.offset f.ty.sizeOf
                rw [h1]
                exact Nat.le_trans (Nat.add_le_add_left hfend x0) hleft
              · right
                exact Nat.le_trans hright (Nat.le_add_right x0 f.offset)
            exact memBytesEq_stable hbytes hc
              (by simpa [List.length_replicate] using hdisjF)
          · intro fs hfs f hf hnone
            have hrelf := hnb fs hfs f hf hnone
            have hzF : Zeroable ctx unit f.ty :=
              fieldsZeroable_field_zeroable (hfieldsz fs hfs) hf hnone
            have hfend : f.offset + f.ty.sizeOf ≤ size := hext fs hfs f hf
            have hdisjF :
                x0 + f.offset + f.ty.sizeOf ≤ a ∨ a + w ≤ x0 + f.offset := by
              rcases hdisj with hleft | hright
              · left
                have h1 : x0 + f.offset + f.ty.sizeOf =
                    x0 + (f.offset + f.ty.sizeOf) :=
                  Nat.add_assoc x0 f.offset f.ty.sizeOf
                rw [h1]
                exact Nat.le_trans (Nat.add_le_add_left hfend x0) hleft
              · right
                exact Nat.le_trans hright (Nat.le_add_right x0 f.offset)
            exact ih fs hfs f hf hnone hzF hdisjF
          · intro hnoneTag
            have hbytes := hnone hnoneTag
            exact memBytesEq_stable hbytes hc
              (by simpa [List.length_replicate, CTy.sizeOf] using hdisj)
      | integer hidx => simp [CTy.isInteger] at hidx

private theorem range8_eq : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl

private theorem load_ptr_null_of_memPtrAt {m : Mem} {b : Block} {o : Offset}
    (ho : o % 8 = 0) (h : memPtrAt m b o .null) :
    m.load .ptr b o = .ok .null := by
  cases hb : m.blocks b with
  | none =>
      have h0 := h 0 (by decide)
      simp [Mem.cell?, hb] at h0
  | some blk =>
      have hdata : ∀ i, i < 8 → blk.data (o + i) = .frag .null 8 i := by
        intro i hi
        have hc := h i hi
        by_cases hlt : o + i < blk.size
        · simp [Mem.cell?, hb, hlt] at hc
          exact hc
        · simp [Mem.cell?, hb, hlt] at hc
      have h7cell := h 7 (by decide)
      have h7lt : o + 7 < blk.size := by
        by_cases hlt : o + 7 < blk.size
        · exact hlt
        · simp [Mem.cell?, hb, hlt] at h7cell
      have hle : o + Chunk.size .ptr ≤ blk.size := by
        have h7 := Nat.succ_le_of_lt h7lt
        simpa [Chunk.size_ptr, Nat.add_assoc] using h7
      have hnotlt : ¬ (o + Chunk.size .ptr > blk.size) := by
        simpa using Nat.not_lt.mpr hle
      have hmod : o % Chunk.align .ptr = 0 := by
        simpa [Chunk.align, Chunk.size_ptr] using ho
      have hmodne : ¬ (o % Chunk.align .ptr ≠ 0) := by
        intro hne; exact hne hmod
      have hcells :
          (List.range (Chunk.size .ptr)).map (fun i => blk.data (o + i)) =
            (List.range 8).map (fun i => MemVal.frag .null 8 i) := by
        rw [Chunk.size_ptr]
        apply List.map_congr_left
        intro i hi
        exact hdata i (List.mem_range.mp hi)
      have hany :
          ((List.range 8).map (fun i => MemVal.frag .null 8 i)).any
            (fun cell => cell == MemVal.undef) = false := by
        apply List.any_eq_false.mpr
        intro cell hcell hbeq
        rcases List.mem_map.mp hcell with ⟨i, hi, rfl⟩
        have hfalse : (MemVal.frag Val.null 8 i == MemVal.undef) = false := rfl
        rw [hfalse] at hbeq
        exact Bool.noConfusion hbeq
      have hdec : Chunk.decode .ptr
          ((List.range 8).map (fun i => MemVal.frag .null 8 i)) = .null := by
        rw [range8_eq]
        rfl
      unfold Mem.load
      simp only [hb]
      rw [if_neg hnotlt]
      rw [if_neg hmodne]
      rw [hcells]
      rw [hany]
      simp [hdec]

private theorem load_u8_of_cell_byte_zero {m : Mem} {b : Block} {o : Offset}
    (hcell : m.cell? b o = some (.byte 0)) :
    m.load .u8 b o = .ok (.int 0) := by
  cases hb : m.blocks b with
  | none => simp [Mem.cell?, hb] at hcell
  | some blk =>
      have hlt : o < blk.size := by
        by_cases hlt : o < blk.size
        · exact hlt
        · simp [Mem.cell?, hb, hlt] at hcell
      have hdata : blk.data o = .byte 0 := by
        simp [Mem.cell?, hb, hlt] at hcell
        exact hcell
      have hnotgt : ¬ (o + Chunk.size .u8 > blk.size) := by
        have h1 := Nat.succ_le_of_lt hlt
        simpa [Chunk.size_u8] using Nat.not_lt.mpr h1
      have hmod : o % Chunk.align .u8 = 0 := by
        rw [Chunk.align, Chunk.size_u8]
        exact Nat.mod_one o
      have hmodne : ¬ (o % Chunk.align .u8 ≠ 0) := by
        intro hne; exact hne hmod
      have hcells : (List.range (Chunk.size .u8)).map
          (fun i => blk.data (o + i)) = [MemVal.byte 0] := by
        rw [Chunk.size_u8]
        simp [hdata]
      unfold Mem.load
      simp only [hb]
      rw [if_neg hnotgt]
      rw [if_neg hmodne]
      rw [hcells]
      simp [memval_byte_beq_undef, Chunk.decodeBytes, Chunk.decode,
        Chunk.interpret, Val.normalize]

private def MemEffect (m m' : Mem) (b : Block) (o w : Nat) : Prop :=
  CellsChangeOnly m m' b o w ∧
  m'.next = m.next ∧
  (∀ x, x ≠ b → m'.blocks x = m.blocks x) ∧
  (∀ blk, m.blocks b = some blk →
    ∃ blk', m'.blocks b = some blk' ∧ blk'.size = blk.size)

private theorem MemEffect.refl (m : Mem) (b : Block) (o w : Nat) :
    MemEffect m m b o w := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · intro _ _ _; rfl
  · intro _ _; rfl
  · intro blk hblk; exact ⟨blk, hblk, rfl⟩

private theorem MemEffect.trans_same {m m1 m2 : Mem} {b : Block} {o w : Nat}
    (h1 : MemEffect m m1 b o w) (h2 : MemEffect m1 m2 b o w) :
    MemEffect m m2 b o w := by
  rcases h1 with ⟨hc1, hn1, ho1, hb1⟩
  rcases h2 with ⟨hc2, hn2, ho2, hb2⟩
  refine ⟨?_, hn2.trans hn1, ?_, ?_⟩
  · intro x j hcond
    exact (hc2 x j hcond).trans (hc1 x j hcond)
  · intro x hx
    exact (ho2 x hx).trans (ho1 x hx)
  · intro blk hblk
    obtain ⟨blk1, hblk1, hsz1⟩ := hb1 blk hblk
    obtain ⟨blk2, hblk2, hsz2⟩ := hb2 blk1 hblk1
    exact ⟨blk2, hblk2, hsz2.trans hsz1⟩

private theorem MemEffect.trans_cover {m m1 m2 : Mem} {b : Block}
    {o w1 w2 : Nat} (h1 : MemEffect m m1 b o w1)
    (h2 : MemEffect m1 m2 b (o + w1) w2) :
    MemEffect m m2 b o (w1 + w2) := by
  rcases h1 with ⟨hc1, hn1, ho1, hb1⟩
  rcases h2 with ⟨hc2, hn2, ho2, hb2⟩
  refine ⟨?_, hn2.trans hn1, ?_, ?_⟩
  · intro x j hcond
    have h1cond : x ≠ b ∨ ¬ (o ≤ j ∧ j < o + w1) := by
      rcases hcond with hx | hj
      · exact Or.inl hx
      · refine Or.inr ?_
        intro hmem
        have hlt : j < o + (w1 + w2) := by
          have hle : o + w1 ≤ o + (w1 + w2) :=
            Nat.add_le_add_left (Nat.le_add_right w1 w2) o
          exact Nat.lt_of_lt_of_le hmem.2 hle
        exact hj ⟨hmem.1, hlt⟩
    have h2cond : x ≠ b ∨ ¬ (o + w1 ≤ j ∧ j < o + w1 + w2) := by
      rcases hcond with hx | hj
      · exact Or.inl hx
      · refine Or.inr ?_
        intro hmem
        have hge : o ≤ j := Nat.le_trans (Nat.le_add_right o w1) hmem.1
        have hlt : j < o + (w1 + w2) := by
          simpa [Nat.add_assoc] using hmem.2
        exact hj ⟨hge, hlt⟩
    exact (hc2 x j h2cond).trans (hc1 x j h1cond)
  · intro x hx
    exact (ho2 x hx).trans (ho1 x hx)
  · intro blk hblk
    obtain ⟨blk1, hblk1, hsz1⟩ := hb1 blk hblk
    obtain ⟨blk2, hblk2, hsz2⟩ := hb2 blk1 hblk1
    exact ⟨blk2, hblk2, hsz2.trans hsz1⟩

private theorem MemEffect.weaken {m m' : Mem} {b : Block} {o w o' w' : Nat}
    (h : MemEffect m m' b o' w') (ho : o ≤ o')
    (hend : o' + w' ≤ o + w) :
    MemEffect m m' b o w := by
  rcases h with ⟨hc, hn, hoth, hblk⟩
  refine ⟨?_, hn, hoth, hblk⟩
  intro x j hcond
  have hcond' : x ≠ b ∨ ¬ (o' ≤ j ∧ j < o' + w') := by
    rcases hcond with hx | hj
    · exact Or.inl hx
    · refine Or.inr ?_
      intro hmem
      exact hj ⟨Nat.le_trans ho hmem.1, Nat.lt_of_lt_of_le hmem.2 hend⟩
  exact hc x j hcond'

private theorem getD_map_range {α : Type} (f : Nat → α) (d : α) {n i : Nat}
    (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

private theorem cellsChangeOnly_writeRange
    {m m' : Mem} {b : Block} {blk : Alloc} {a : Offset} {vals : List MemVal}
    (hb : m.blocks b = some blk)
    (hm' : m' = { m with blocks := fun x =>
      (if x = b then some (blk.writeRange a vals) else m.blocks x) }) :
    CellsChangeOnly m m' b a vals.length := by
  intro x j hcond
  have hblocks : m'.blocks = (fun x =>
      if x = b then some (blk.writeRange a vals) else m.blocks x) := by
    rw [hm']
  unfold Mem.cell?
  rw [hblocks]
  by_cases hx : x = b
  · subst hx
    have hnot : ¬ (a ≤ j ∧ j < a + vals.length) := by
      rcases hcond with hne | hn
      · exact absurd rfl hne
      · exact hn
    simp only [if_pos rfl, hb, Alloc.writeRange_size]
    by_cases hlt : j < blk.size
    · simp [hlt, Alloc.writeRange_size, Alloc.writeRange_out blk a vals hnot]
    · simp [hlt, Alloc.writeRange_size]
  · simp [hx]

private theorem storeBytes_memEffect {m m' : ObjMem} {r : Ref}
    {vals : List MemVal} (h : storeBytes m r vals = .ok m') :
    MemEffect m.mem m'.mem r.block r.off vals.length := by
  obtain ⟨blk, hb, hin, hm, hn⟩ := storeBytes_spec h
  refine ⟨storeBytes_cellsChangeOnly h, hn, ?_, ?_⟩
  · intro x hx; exact storeBytes_other_blocks h x hx
  · intro blk0 hblk0; exact storeBytes_target_block h blk0 hblk0

private theorem zeroBytesAt_memEffect {obj obj' : ObjMem} {b : Block}
    {o : Offset} {n : Nat} (h : zeroBytesAt obj b o n = .ok obj') :
    MemEffect obj.mem obj'.mem b o n := by
  have hp := zeroBytesAt_props h
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩

private theorem memPtrAt_of_mem_store_ptr_null {m m' : Mem} {b : Block}
    {o : Offset} (h : m.store .ptr b o .null = .ok m') :
    memPtrAt m' b o .null := by
  obtain ⟨blk, hb, hle, hmod, hcan, hm'⟩ := mem_store_spec h
  have hblk' : m'.blocks b = some (blk.writeRange o (Chunk.encode .ptr .null)) := by
    rw [hm']
    simp
  intro i hi
  have hlt : o + i < blk.size :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi o) hle
  have hdata : (blk.writeRange o (Chunk.encode .ptr .null)).data (o + i) =
      MemVal.frag .null 8 i := by
    rw [Alloc.writeRange_at blk o (Chunk.encode .ptr .null) hi]
    change ((List.range 8).map (fun i => MemVal.frag .null 8 i)).getD i .undef =
      MemVal.frag .null 8 i
    rw [getD_map_range (fun i => MemVal.frag .null 8 i) .undef hi]
  unfold Mem.cell?
  rw [hblk']
  simp [Alloc.writeRange_size, hlt, hdata]

private theorem chunk_encode_length (c : Chunk) (v : Val) :
    (c.encode v).length = c.size := by
  cases c <;> cases v <;> simp [Chunk.encode, Chunk.encodeInt, Chunk.size]

private theorem mem_store_effect {m m' : Mem} {c : Chunk} {b : Block}
    {o : Offset} {v : Val} (h : m.store c b o v = .ok m') :
    MemEffect m m' b o c.size := by
  obtain ⟨blk, hb, hle, hmod, hcan, hm'⟩ := mem_store_spec h
  have hcc := cellsChangeOnly_writeRange (m := m) (m' := m') (b := b)
    (blk := blk) (a := o) (vals := c.encode v) hb hm'
  have hlen : (c.encode v).length = c.size := chunk_encode_length c v
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hlen] using hcc
  · rw [hm']
  · intro x hx; rw [hm']; simp [hx]
  · intro blk0 hblk0
    rw [hb] at hblk0
    injection hblk0 with heq
    subst heq
    refine ⟨blk.writeRange o (c.encode v), ?_, Alloc.writeRange_size blk o (c.encode v)⟩
    rw [hm']
    simp

private def ZeroResult (ctx : ExecCtx) (unit : Option String)
    (obj : ObjMem) (b : Block) (o : Offset) (ty : CTy) (obj' : ObjMem) : Prop :=
  ZeroObjectAt ctx unit obj'.mem b o ty ∧
  MemEffect obj.mem obj'.mem b o ty.sizeOf

private def FieldHold (ctx : ExecCtx) (unit : Option String)
    (m : Mem) (b : Block) (o : Offset) (f : FieldSlot) : Prop :=
  (f.bitWidth.isSome = true →
    memBytesEq m b (o + f.offset) (List.replicate f.ty.sizeOf (0 : UInt8))) ∧
  (f.bitWidth.isNone = true →
    ZeroObjectAt ctx unit m b (o + f.offset) f.ty)

private def fieldStep (ctx : ExecCtx) (unit : Option String) (fuel : Nat)
    (b : Block) (o : Offset) (acc : ObjMem) (f : FieldSlot) :
    Except Fault ObjMem :=
  match f.bitWidth with
  | some _ => zeroBytesAt acc b (o + f.offset) f.ty.sizeOf
  | none => zeroObjectWith ctx unit fuel acc b (o + f.offset) f.ty

private theorem disjoint_left_shift {o fOff fSz gOff : Nat}
    (h : fOff + fSz ≤ gOff) : o + fOff + fSz ≤ o + gOff := by
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left h o

private theorem disjoint_right_shift {o gOff gSz fOff : Nat}
    (h : gOff + gSz ≤ fOff) : o + gOff + gSz ≤ o + fOff := by
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left h o

private theorem field_obligation_preserved
    (ctx : ExecCtx) (unit : Option String) (fuel : Nat)
    (hrec : ∀ (obj : ObjMem) (b : Block) (o : Offset) (ty : CTy)
      (obj' : ObjMem), Zeroable ctx unit ty →
      zeroObjectWith ctx unit fuel obj b o ty = .ok obj' →
      ZeroResult ctx unit obj b o ty obj')
    {obj obj' : ObjMem} {b : Block} {o : Offset} {f g : FieldSlot}
    (hcomp : (f.offset + f.ty.sizeOf ≤ g.offset ∨
              g.offset + g.ty.sizeOf ≤ f.offset) ∨
             (f.bitWidth.isSome = true ∧ g.bitWidth.isSome = true))
    (hzF : f.bitWidth.isNone = true → Zeroable ctx unit f.ty)
    (hzG : g.bitWidth.isNone = true → Zeroable ctx unit g.ty)
    (hhold : FieldHold ctx unit obj.mem b o f)
    (hstep : fieldStep ctx unit fuel b o obj g = .ok obj') :
    FieldHold ctx unit obj'.mem b o f := by
  unfold fieldStep at hstep
  cases hwf : f.bitWidth with
  | some wf =>
      constructor
      · intro _
        have hfbytes : memBytesEq obj.mem b (o + f.offset)
            (List.replicate f.ty.sizeOf (0 : UInt8)) :=
          hhold.1 (by simp [hwf])
        cases hwg : g.bitWidth with
        | some wg =>
            have hstep' : zeroBytesAt obj b (o + g.offset) g.ty.sizeOf = .ok obj' := by
              simpa [hwf, hwg] using hstep
            exact memBytesEq_zero_after_zeroBytesAt hstep' hfbytes
        | none =>
            have hstep' : zeroObjectWith ctx unit fuel obj b (o + g.offset) g.ty =
                .ok obj' := by
              simpa [hwf, hwg] using hstep
            have hzGty : Zeroable ctx unit g.ty := hzG (by simp [hwg])
            have hres := hrec obj b (o + g.offset) g.ty obj' hzGty hstep'
            rcases hcomp with (hleft | hright) | hboth
            · have hdisj :
                  (o + f.offset) + f.ty.sizeOf ≤ o + g.offset ∨
                    o + g.offset + g.ty.sizeOf ≤ o + f.offset :=
                Or.inl (disjoint_left_shift (o := o) hleft)
              exact memBytesEq_stable hfbytes hres.2.1
                (by simpa [List.length_replicate] using hdisj)
            · have hdisj :
                  (o + f.offset) + f.ty.sizeOf ≤ o + g.offset ∨
                    o + g.offset + g.ty.sizeOf ≤ o + f.offset :=
                Or.inr (disjoint_right_shift (o := o) hright)
              exact memBytesEq_stable hfbytes hres.2.1
                (by simpa [List.length_replicate] using hdisj)
            · have hgsome : g.bitWidth.isSome = true := hboth.2
              simp [hwg] at hgsome
      · intro hnone; simp [hwf] at hnone
  | none =>
      constructor
      · intro hsome; simp [hwf] at hsome
      · intro _
        have hfrel := hhold.2 (by simp [hwf])
        have hzFty := hzF (by simp [hwf])
        cases hwg : g.bitWidth with
        | some wg =>
            have hstep' : zeroBytesAt obj b (o + g.offset) g.ty.sizeOf = .ok obj' := by
              simpa [hwf, hwg] using hstep
            have hcells := (zeroBytesAt_memEffect hstep').1
            rcases hcomp with (hleft | hright) | hboth
            · have hdisj :
                  (o + f.offset) + f.ty.sizeOf ≤ o + g.offset ∨
                    o + g.offset + g.ty.sizeOf ≤ o + f.offset :=
                Or.inl (disjoint_left_shift (o := o) hleft)
              exact zeroObjectAt_stable ctx unit hcells hzFty hfrel hdisj
            · have hdisj :
                  (o + f.offset) + f.ty.sizeOf ≤ o + g.offset ∨
                    o + g.offset + g.ty.sizeOf ≤ o + f.offset :=
                Or.inr (disjoint_right_shift (o := o) hright)
              exact zeroObjectAt_stable ctx unit hcells hzFty hfrel hdisj
            · have hfsome : f.bitWidth.isSome = true := hboth.1
              simp [hwf] at hfsome
        | none =>
            have hstep' : zeroObjectWith ctx unit fuel obj b (o + g.offset) g.ty =
                .ok obj' := by
              simpa [hwf, hwg] using hstep
            have hzGty : Zeroable ctx unit g.ty := hzG (by simp [hwg])
            have hres := hrec obj b (o + g.offset) g.ty obj' hzGty hstep'
            rcases hcomp with (hleft | hright) | hboth
            · have hdisj :
                  (o + f.offset) + f.ty.sizeOf ≤ o + g.offset ∨
                    o + g.offset + g.ty.sizeOf ≤ o + f.offset :=
                Or.inl (disjoint_left_shift (o := o) hleft)
              exact zeroObjectAt_stable ctx unit hres.2.1 hzFty hfrel hdisj
            · have hdisj :
                  (o + f.offset) + f.ty.sizeOf ≤ o + g.offset ∨
                    o + g.offset + g.ty.sizeOf ≤ o + f.offset :=
                Or.inr (disjoint_right_shift (o := o) hright)
              exact zeroObjectAt_stable ctx unit hres.2.1 hzFty hfrel hdisj
            · have hfsome : f.bitWidth.isSome = true := hboth.1
              simp [hwf] at hfsome

private theorem fieldStep_self
    (ctx : ExecCtx) (unit : Option String) (fuel : Nat)
    (hrec : ∀ (obj : ObjMem) (b : Block) (o : Offset) (ty : CTy)
      (obj' : ObjMem), Zeroable ctx unit ty →
      zeroObjectWith ctx unit fuel obj b o ty = .ok obj' →
      ZeroResult ctx unit obj b o ty obj')
    {obj obj' : ObjMem} {b : Block} {o : Offset} {size : Nat} {f : FieldSlot}
    (hfTy : f.bitWidth.isNone = true → Zeroable ctx unit f.ty)
    (hfBound : f.offset + f.ty.sizeOf ≤ size)
    (hstep : fieldStep ctx unit fuel b o obj f = .ok obj') :
    FieldHold ctx unit obj'.mem b o f ∧ MemEffect obj.mem obj'.mem b o size := by
  unfold fieldStep at hstep
  cases hwf : f.bitWidth with
  | some wf =>
      have hstep' : zeroBytesAt obj b (o + f.offset) f.ty.sizeOf = .ok obj' := by
        simpa [hwf] using hstep
      have hp := zeroBytesAt_props hstep'
      have heff0 := zeroBytesAt_memEffect hstep'
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro _; exact hp.2.2.2.2
      · intro hnone; simp [hwf] at hnone
      · refine MemEffect.weaken heff0 (Nat.le_add_right o f.offset) ?_
        simpa [Nat.add_assoc] using Nat.add_le_add_left hfBound o
  | none =>
      have hstep' : zeroObjectWith ctx unit fuel obj b (o + f.offset) f.ty =
          .ok obj' := by
        simpa [hwf] using hstep
      have hzFty := hfTy (by simp [hwf])
      have hres := hrec obj b (o + f.offset) f.ty obj' hzFty hstep'
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro hsome; simp [hwf] at hsome
      · intro _; exact hres.1
      · refine MemEffect.weaken hres.2 (Nat.le_add_right o f.offset) ?_
        simpa [Nat.add_assoc] using Nat.add_le_add_left hfBound o

private theorem fold_fields_preserves
    (ctx : ExecCtx) (unit : Option String) (fuel : Nat)
    (hrec : ∀ (obj : ObjMem) (b : Block) (o : Offset) (ty : CTy)
      (obj' : ObjMem), Zeroable ctx unit ty →
      zeroObjectWith ctx unit fuel obj b o ty = .ok obj' →
      ZeroResult ctx unit obj b o ty obj')
    {b : Block} {o : Offset} (f : FieldSlot) (gs : List FieldSlot) :
    ∀ {obj obj' : ObjMem},
      (f.bitWidth.isNone = true → Zeroable ctx unit f.ty) →
      (∀ g ∈ gs,
        (f.offset + f.ty.sizeOf ≤ g.offset ∨
         g.offset + g.ty.sizeOf ≤ f.offset) ∨
        (f.bitWidth.isSome = true ∧ g.bitWidth.isSome = true)) →
      FieldsZeroable ctx unit gs →
      gs.foldlM (fieldStep ctx unit fuel b o) obj = .ok obj' →
      FieldHold ctx unit obj.mem b o f →
      FieldHold ctx unit obj'.mem b o f := by
  induction gs with
  | nil =>
      intro obj obj' hzF hcompat hgs hfold hhold
      simp [List.foldlM] at hfold
      change Except.ok obj = Except.ok obj' at hfold
      injection hfold with hobj
      rw [← hobj]
      exact hhold
  | cons g rest ih =>
      intro obj obj' hzF hcompat hgs hfold hhold
      cases hgs with
      | cons hzG hgsRest hdisj =>
          rw [List.foldlM_cons] at hfold
          simp only [bind, Except.bind] at hfold
          cases hstep : fieldStep ctx unit fuel b o obj g with
          | error e =>
              rw [hstep] at hfold
              simp at hfold
          | ok obj1 =>
              rw [hstep] at hfold
              simp at hfold
              have hcompatG := hcompat g (by simp)
              have hhold1 := field_obligation_preserved ctx unit fuel hrec
                hcompatG hzF hzG hhold hstep
              have hcompatRest : ∀ x ∈ rest,
                  (f.offset + f.ty.sizeOf ≤ x.offset ∨
                   x.offset + x.ty.sizeOf ≤ f.offset) ∨
                  (f.bitWidth.isSome = true ∧ x.bitWidth.isSome = true) :=
                fun x hx => hcompat x (List.mem_cons.mpr (Or.inr hx))
              exact ih hzF hcompatRest hgsRest hfold hhold1

private theorem fieldsFold_spec
    (ctx : ExecCtx) (unit : Option String) (fuel : Nat)
    (hrec : ∀ (obj : ObjMem) (b : Block) (o : Offset) (ty : CTy)
      (obj' : ObjMem), Zeroable ctx unit ty →
      zeroObjectWith ctx unit fuel obj b o ty = .ok obj' →
      ZeroResult ctx unit obj b o ty obj')
    (b : Block) (o : Offset) (size : Nat) (fs : List FieldSlot) :
    ∀ {obj0 obj' : ObjMem},
      FieldsZeroable ctx unit fs →
      (∀ f ∈ fs, f.offset + f.ty.sizeOf ≤ size) →
      fs.foldlM (fieldStep ctx unit fuel b o) obj0 = .ok obj' →
      (∀ f ∈ fs, f.bitWidth.isSome = true →
        memBytesEq obj'.mem b (o + f.offset) (List.replicate f.ty.sizeOf 0)) ∧
      (∀ f ∈ fs, f.bitWidth.isNone = true →
        ZeroObjectAt ctx unit obj'.mem b (o + f.offset) f.ty) ∧
      MemEffect obj0.mem obj'.mem b o size := by
  induction fs with
  | nil =>
      intro obj0 obj' hfs hbound hfold
      simp [List.foldlM] at hfold
      change Except.ok obj0 = Except.ok obj' at hfold
      injection hfold with hobj
      rw [← hobj]
      refine ⟨?_, ?_, MemEffect.refl obj0.mem b o size⟩
      · intro f hf; cases hf
      · intro f hf; cases hf
  | cons f rest ih =>
      intro obj0 obj' hfs hbound hfold
      cases hfs with
      | cons hfTy hfsRest hdisj =>
          have hfBound : f.offset + f.ty.sizeOf ≤ size :=
            hbound f (by simp)
          rw [List.foldlM_cons] at hfold
          simp only [bind, Except.bind] at hfold
          cases hstep : fieldStep ctx unit fuel b o obj0 f with
          | error e =>
              rw [hstep] at hfold
              simp at hfold
          | ok obj1 =>
              rw [hstep] at hfold
              simp at hfold
              have hrest := ih hfsRest
                (fun g hg => hbound g (List.mem_cons.mpr (Or.inr hg)))
                hfold
              have hself := fieldStep_self ctx unit fuel hrec hfTy hfBound hstep
              have hhold := fold_fields_preserves ctx unit fuel hrec f rest
                hfTy (fun g hg => hdisj g hg) hfsRest hfold hself.1
              have heff := MemEffect.trans_same hself.2 hrest.2.2
              refine ⟨?_, ?_, heff⟩
              · intro x hx hsome
                rcases List.mem_cons.mp hx with hxf | hxr
                · rw [hxf] at hsome ⊢
                  exact hhold.1 hsome
                · exact hrest.1 x hxr hsome
              · intro x hx hnone
                rcases List.mem_cons.mp hx with hxf | hxr
                · rw [hxf] at hnone ⊢
                  exact hhold.2 hnone
                · exact hrest.2.1 x hxr hnone

private theorem fold_array_aux
    (ctx : ExecCtx) (unit : Option String) (fuel : Nat)
    (hrec : ∀ (obj : ObjMem) (b : Block) (o : Offset) (ty : CTy)
      (obj' : ObjMem), Zeroable ctx unit ty →
      zeroObjectWith ctx unit fuel obj b o ty = .ok obj' →
      ZeroResult ctx unit obj b o ty obj')
    (t : CTy) (n : Nat) (hzt : Zeroable ctx unit t)
    (b : Block) (o : Offset) :
    ∀ (k : Nat), k ≤ n → ∀ (obj0 objk : ObjMem),
      (List.range k).foldlM (fun acc i =>
        zeroObjectWith ctx unit fuel acc b (o + i * t.sizeOf) t) obj0 = .ok objk →
      (∀ i < k, ZeroObjectAt ctx unit objk.mem b (o + i * t.sizeOf) t) ∧
      MemEffect obj0.mem objk.mem b o (k * t.sizeOf) := by
  intro k
  induction k with
  | zero =>
      intro hk obj0 objk hfold
      simp [List.foldlM] at hfold
      change Except.ok obj0 = Except.ok objk at hfold
      injection hfold with hobj
      rw [← hobj]
      refine ⟨?_, ?_⟩
      · intro i hi
        exact False.elim (Nat.not_lt_zero i hi)
      · simpa [Nat.zero_mul] using MemEffect.refl obj0.mem b o 0
  | succ k ih =>
      intro hk obj0 objk hfold
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      rw [List.range_succ, List.foldlM_append] at hfold
      simp only [bind, Except.bind] at hfold
      cases hpre : (List.range k).foldlM (fun acc i =>
          zeroObjectWith ctx unit fuel acc b (o + i * t.sizeOf) t) obj0 with
      | error e =>
          rw [hpre] at hfold
          simp at hfold
      | ok objm =>
          rw [hpre] at hfold
          simp at hfold
          have hstep : zeroObjectWith ctx unit fuel objm b
              (o + k * t.sizeOf) t = .ok objk := hfold
          have hprev := ih hk' obj0 objm hpre
          have hres := hrec objm b (o + k * t.sizeOf) t objk hzt hstep
          refine ⟨?_, ?_⟩
          · intro i hi
            by_cases hik : i < k
            · have hdisj :
                  (o + i * t.sizeOf) + t.sizeOf ≤ o + k * t.sizeOf ∨
                    (o + k * t.sizeOf) + t.sizeOf ≤ o + i * t.sizeOf := by
                left
                have h1 : i + 1 ≤ k := Nat.succ_le_of_lt hik
                have hmul : (i + 1) * t.sizeOf ≤ k * t.sizeOf :=
                  Nat.mul_le_mul_right t.sizeOf h1
                have hassoc : o + i * t.sizeOf + t.sizeOf =
                    o + (i + 1) * t.sizeOf := by
                  rw [Nat.add_assoc, Nat.add_mul, Nat.one_mul]
                rw [hassoc]
                exact Nat.add_le_add_left hmul o
              exact zeroObjectAt_stable ctx unit hres.2.1 hzt
                (hprev.1 i hik) hdisj
            · have hik' : i = k := by
                apply Nat.le_antisymm
                · exact Nat.le_of_lt_succ hi
                · exact Nat.le_of_not_lt hik
              rw [hik']
              exact hres.1
          · have heff := MemEffect.trans_cover hprev.2 hres.2
            simpa [Nat.succ_mul] using heff

private theorem scalarResult (ctx : ExecCtx) (unit : Option String)
    (obj : ObjMem) (b : Block) (o : Offset) (t : CTy) (obj' : ObjMem)
    (hint : t.isInteger = true)
    (hstep : zeroBytesAt obj b o t.sizeOf = .ok obj') :
    ZeroResult ctx unit obj b o t obj' := by
  have hp := zeroBytesAt_props hstep
  refine ⟨.integer hint hp.2.2.2.2, ?_⟩
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩

private theorem zeroObjectWith_aux (ctx : ExecCtx) (unit : Option String) :
    ∀ (fuel : Nat) (obj : ObjMem) (b : Block) (o : Offset) (ty : CTy)
      (obj' : ObjMem),
      Zeroable ctx unit ty →
      zeroObjectWith ctx unit fuel obj b o ty = .ok obj' →
      ZeroResult ctx unit obj b o ty obj' := by
  intro fuel
  induction fuel with
  | zero =>
      intro obj b o ty obj' hz h
      simp [zeroObjectWith] at h
  | succ fuel ih =>
      intro obj b o ty obj' hz h
      cases ty with
      | i8 =>
          cases hz with
          | integer hidx =>
              have hzb : zeroBytesAt obj b o CTy.i8.sizeOf = .ok obj' := by
                simpa [zeroObjectWith, CTy.isInteger] using h
              exact scalarResult ctx unit obj b o CTy.i8 obj' hidx hzb
      | u8 =>
          cases hz with
          | integer hidx =>
              have hzb : zeroBytesAt obj b o CTy.u8.sizeOf = .ok obj' := by
                simpa [zeroObjectWith, CTy.isInteger] using h
              exact scalarResult ctx unit obj b o CTy.u8 obj' hidx hzb
      | i16 =>
          cases hz with
          | integer hidx =>
              have hzb : zeroBytesAt obj b o CTy.i16.sizeOf = .ok obj' := by
                simpa [zeroObjectWith, CTy.isInteger] using h
              exact scalarResult ctx unit obj b o CTy.i16 obj' hidx hzb
      | u16 =>
          cases hz with
          | integer hidx =>
              have hzb : zeroBytesAt obj b o CTy.u16.sizeOf = .ok obj' := by
                simpa [zeroObjectWith, CTy.isInteger] using h
              exact scalarResult ctx unit obj b o CTy.u16 obj' hidx hzb
      | i32 =>
          cases hz with
          | integer hidx =>
              have hzb : zeroBytesAt obj b o CTy.i32.sizeOf = .ok obj' := by
                simpa [zeroObjectWith, CTy.isInteger] using h
              exact scalarResult ctx unit obj b o CTy.i32 obj' hidx hzb
      | u32 =>
          cases hz with
          | integer hidx =>
              have hzb : zeroBytesAt obj b o CTy.u32.sizeOf = .ok obj' := by
                simpa [zeroObjectWith, CTy.isInteger] using h
              exact scalarResult ctx unit obj b o CTy.u32 obj' hidx hzb
      | i64 =>
          cases hz with
          | integer hidx =>
              have hzb : zeroBytesAt obj b o CTy.i64.sizeOf = .ok obj' := by
                simpa [zeroObjectWith, CTy.isInteger] using h
              exact scalarResult ctx unit obj b o CTy.i64 obj' hidx hzb
      | u64 =>
          cases hz with
          | integer hidx =>
              have hzb : zeroBytesAt obj b o CTy.u64.sizeOf = .ok obj' := by
                simpa [zeroObjectWith, CTy.isInteger] using h
              exact scalarResult ctx unit obj b o CTy.u64 obj' hidx hzb
      | void =>
          cases hz with
          | voidTy =>
              have hobj : obj = obj' := by
                simpa [zeroObjectWith, CTy.isInteger] using h
              rw [← hobj]
              refine ⟨.nonObjectVoid, ?_⟩
              simpa [CTy.sizeOf] using MemEffect.refl obj.mem b o 0
          | integer hidx => simp [CTy.isInteger] at hidx
      | «opaque» n =>
          cases hz with
          | opaqueTy =>
              have hobj : obj = obj' := by
                simpa [zeroObjectWith, CTy.isInteger] using h
              rw [← hobj]
              refine ⟨.nonObjectOpaque, ?_⟩
              simpa [CTy.sizeOf] using MemEffect.refl obj.mem b o 0
          | integer hidx => simp [CTy.isInteger] at hidx
      | func r ps v =>
          cases hz with
          | funcTy =>
              have hobj : obj = obj' := by
                simpa [zeroObjectWith, CTy.isInteger] using h
              rw [← hobj]
              refine ⟨.nonObjectFunc, ?_⟩
              simpa [CTy.sizeOf] using MemEffect.refl obj.mem b o 0
          | integer hidx => simp [CTy.isInteger] at hidx
      | ptr t =>
          simp only [zeroObjectWith] at h
          cases hs : obj.mem.store .ptr b o .null with
          | error e => simp [hs] at h
          | ok mem' =>
              simp only [hs] at h
              injection h with hobj
              rw [← hobj]
              have heff0 := mem_store_effect hs
              refine ⟨.ptr (memPtrAt_of_mem_store_ptr_null hs), ?_⟩
              simpa [CTy.sizeOf] using heff0
      | enum n base =>
          have hbase : zeroObjectWith ctx unit fuel obj b o base = .ok obj' := by
            simpa [zeroObjectWith] using h
          cases hz with
          | enum hzb =>
              have hres := ih obj b o base obj' hzb hbase
              refine ⟨.enum hres.1, ?_⟩
              simpa [CTy.sizeOf] using hres.2
          | integer hidx =>
              have hzb : Zeroable ctx unit base :=
                zeroable_of_isInteger ctx unit base
                  (by simpa [CTy.isInteger] using hidx)
              have hres := ih obj b o base obj' hzb hbase
              refine ⟨.enum hres.1, ?_⟩
              simpa [CTy.sizeOf] using hres.2
      | array t n =>
          simp only [zeroObjectWith] at h
          cases hz with
          | array hzt hpos =>
              have hfold : (List.range n).foldlM (fun acc i =>
                  zeroObjectWith ctx unit fuel acc b (o + i * t.sizeOf) t) obj =
                  .ok obj' := by
                simpa using h
              have hres := fold_array_aux ctx unit fuel ih t n hzt b o n
                (Nat.le_refl n) obj obj' hfold
              refine ⟨.array hres.1, ?_⟩
              simpa [CTy.sizeOf, Nat.mul_comm n t.sizeOf] using hres.2
          | integer hidx => simp [CTy.isInteger] at hidx
      | record tag size align =>
          simp only [zeroObjectWith] at h
          cases hz with
          | record hext hfieldsz =>
              cases hfield : ctx.fieldsOf? unit tag with
              | none =>
                  have hzb : zeroBytesAt obj b o size = .ok obj' := by
                    simpa [hfield] using h
                  have hp := zeroBytesAt_props hzb
                  refine ⟨.record ?_ ?_ ?_, ?_⟩
                  · intro fs hfs f hfmem hsome
                    have hcontra : (none : Option (List FieldSlot)) = some fs :=
                      hfield.symm.trans hfs
                    simp at hcontra
                  · intro fs hfs f hfmem hnone
                    have hcontra : (none : Option (List FieldSlot)) = some fs :=
                      hfield.symm.trans hfs
                    simp at hcontra
                  · intro hnone
                    exact hp.2.2.2.2
                  · exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
              | some fs =>
                  cases hzb : zeroBytesAt obj b o size with
                  | error e => simp [hfield, hzb] at h
                  | ok obj0 =>
                      simp [hfield, hzb] at h
                      have hfold : fs.foldlM (fieldStep ctx unit fuel b o) obj0 =
                          .ok obj' := by
                        change fs.foldlM (fun acc f =>
                          match f.bitWidth with
                          | some _ => zeroBytesAt acc b (o + f.offset) f.ty.sizeOf
                          | none => zeroObjectWith ctx unit fuel acc b
                              (o + f.offset) f.ty) obj0 = .ok obj'
                        exact h
                      have hbound : ∀ f ∈ fs, f.offset + f.ty.sizeOf ≤ size :=
                        fun f hfmem => hext fs hfield f hfmem
                      have hfoldRes := fieldsFold_spec ctx unit fuel ih b o size fs
                        (hfieldsz fs hfield) hbound hfold
                      refine ⟨.record ?_ ?_ ?_, ?_⟩
                      · intro fs' hfs' f hfmem hsome
                        have hfsEq : fs' = fs := by
                          have h' := hfs'
                          rw [hfield] at h'
                          injection h' with hEq
                          exact hEq.symm
                        subst fs'
                        exact hfoldRes.1 f hfmem hsome
                      · intro fs' hfs' f hfmem hnone
                        have hfsEq : fs' = fs := by
                          have h' := hfs'
                          rw [hfield] at h'
                          injection h' with hEq
                          exact hEq.symm
                        subst fs'
                        exact hfoldRes.2.1 f hfmem hnone
                      · intro hnoneEq
                        rw [hfield] at hnoneEq
                        simp at hnoneEq
                      · have hzbEff := zeroBytesAt_memEffect hzb
                        exact MemEffect.trans_same hzbEff hfoldRes.2.2
          | integer hidx => simp [CTy.isInteger] at hidx

/-- The checker classifies a file-scope object declarator by its initialiser and
storage class: an initialised object is a global with its initialiser, an
uninitialised `extern` declaration stays a declaration, and any other
uninitialised object is a tentative global with no initialiser. -/
theorem fileScopeObjectDecl_classification
    (name : String) (ty : CTy) (static : Bool) (isExtern : Bool)
    (init : Option TInit) :
    fileScopeObjectDecl name ty static isExtern init =
      match init with
      | some ti => ([], [⟨name, ty, some ti, static⟩], [])
      | none => if isExtern then ([], [], [TDecl.global name ty])
                else ([], [⟨name, ty, none, static⟩], []) := by
  cases init with
  | some ti => simp [fileScopeObjectDecl]
  | none => cases isExtern <;> simp [fileScopeObjectDecl]

/-- A successful `zeroObjectWith` establishes the typed zero-object relation at
its target: pointer leaves hold null fragments and integer/enum leaves hold
zero bytes, recursively through arrays and records. -/
theorem zeroObjectWith_spec
    (ctx : ExecCtx) (unit : Option String) (fuel : Nat) (obj : ObjMem)
    (b : Block) (o : Offset) (ty : CTy) (obj' : ObjMem)
    (hz : Zeroable ctx unit ty)
    (h : zeroObjectWith ctx unit fuel obj b o ty = .ok obj') :
    ZeroObjectAt ctx unit obj'.mem b o ty := by
  exact (zeroObjectWith_aux ctx unit fuel obj b o ty obj' hz h).1

private theorem allocBlock_facts (st : WState) (n : Nat) (st1 : WState)
    (b : Block) (h : allocBlock st n = (st1, b)) :
    b = st.obj.mem.next ∧
    st1.obj.mem.next = b + 1 ∧
    st1.obj.mem.blocks b = some (Alloc.fresh (max 1 n)) ∧
    (∀ x, x ≠ b → st1.obj.mem.blocks x = st.obj.mem.blocks x) := by
  unfold allocBlock Mem.alloc WState.setObj at h
  injection h with hst hb
  subst st1
  subst b
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp
  · intro x hx
    simp [hx]

private theorem zeroObjectAt_congr_cells (ctx : ExecCtx) (unit : Option String)
    {m m' : Mem} {b : Block}
    (hc : ∀ j : Offset, m.cell? b j = m'.cell? b j) :
    ∀ {o : Offset} {ty : CTy}, ZeroObjectAt ctx unit m b o ty →
      ZeroObjectAt ctx unit m' b o ty := by
  intro o ty h
  induction h with
  | nonObjectVoid => exact .nonObjectVoid
  | nonObjectOpaque => exact .nonObjectOpaque
  | nonObjectFunc => exact .nonObjectFunc
  | ptr hp =>
      refine .ptr ?_
      intro i hi
      exact (hc _).symm.trans (hp i hi)
  | integer hidx hbytes =>
      refine .integer hidx ?_
      intro i hi
      exact (hc _).symm.trans (hbytes i hi)
  | enum hbase ih =>
      exact .enum ih
  | array harr ih =>
      refine .array ?_
      intro i hi
      exact ih i hi
  | record hbf hnb hnone ih =>
      refine .record ?_ ?_ ?_
      · intro fs hfs f hf hsome i hi
        exact (hc _).symm.trans (hbf fs hfs f hf hsome i hi)
      · intro fs hfs f hf hnone2
        exact ih fs hfs f hf hnone2
      · intro hnoneTag i hi
        exact (hc _).symm.trans (hnone hnoneTag i hi)

private theorem allocateGlobals_cons_decomp
    (ctx : ExecCtx) (st : WState) (d : GlobalDecl) (rest : List GlobalDecl)
    (st' : WState) (pairs : List (GlobalDecl × Global))
    (h : allocateGlobals ctx st (d :: rest) = .ok (st', pairs)) :
    ∃ (st1 : WState) (b : Block) (obj : ObjMem) (g : Global)
      (st3 : WState) (pairsRest : List (GlobalDecl × Global)),
      allocBlock st (ctx.initExtent (some d.unit) d.ty d.init) = (st1, b) ∧
      zeroObjectWith ctx (some d.unit) (d.ty.sizeOf + 1) st1.obj b 0 d.ty =
        .ok obj ∧
      g = { name := d.name, unit := d.unit, ty := d.ty, static := d.static,
            block := b, off := 0 } ∧
      allocateGlobals ctx
          { (st1.setObj obj) with globals := st1.globals ++ [g] } rest =
        .ok (st3, pairsRest) ∧
      st' = st3 ∧ pairs = (d, g) :: pairsRest := by
  simp only [allocateGlobals] at h
  cases halloc : allocBlock st (ctx.initExtent (some d.unit) d.ty d.init) with
  | mk st1 b =>
      rw [halloc] at h
      dsimp only at h
      cases hzero : zeroObjectWith ctx (some d.unit) (d.ty.sizeOf + 1)
          st1.obj b 0 d.ty with
      | error e =>
          rw [hzero] at h
          simp at h
      | ok obj =>
          rw [hzero] at h
          dsimp only at h
          let g : Global :=
            { name := d.name, unit := d.unit, ty := d.ty, static := d.static,
              block := b, off := 0 }
          let st2 : WState :=
            { obj := (st1.setObj obj).obj, world := (st1.setObj obj).world,
              globals := st1.globals ++ [g], frames := (st1.setObj obj).frames,
              strings := (st1.setObj obj).strings, unit := (st1.setObj obj).unit }
          change (match allocateGlobals ctx st2 rest with
              | Except.error e => Except.error e
              | Except.ok (st3', pairsRest') =>
                  Except.ok (st3', (d, g) :: pairsRest')) =
              Except.ok (st', pairs) at h
          cases hrec : allocateGlobals ctx st2 rest with
          | error e =>
              rw [hrec] at h
              simp at h
          | ok res =>
              obtain ⟨st3, pairsRest⟩ := res
              rw [hrec] at h
              simp only [Except.ok.injEq] at h
              have hst : st3 = st' := congrArg Prod.fst h
              have hp : (d, g) :: pairsRest = pairs := congrArg Prod.snd h
              refine ⟨st1, b, obj, g, st3, pairsRest, rfl, hzero, rfl, hrec,
                hst.symm, hp.symm⟩

private theorem allocateGlobals_pair_mem_fst (ctx : ExecCtx) :
    ∀ (decls : List GlobalDecl) (st st' : WState)
      (pairs : List (GlobalDecl × Global)),
      allocateGlobals ctx st decls = .ok (st', pairs) →
      ∀ d g, (d, g) ∈ pairs → d ∈ decls := by
  intro decls
  induction decls with
  | nil =>
      intro st st' pairs h d g hmem
      simp only [allocateGlobals] at h
      injection h with hEq
      injection hEq with hst hp
      subst pairs
      cases hmem
  | cons d0 rest ih =>
      intro st st' pairs h d g hmem
      obtain ⟨st1, b, obj, g0, st3, pairsRest, halloc, hzero, hg, hrec,
        hst, hpairs⟩ := allocateGlobals_cons_decomp ctx st d0 rest st' pairs h
      rw [hpairs] at hmem
      rcases List.mem_cons.mp hmem with hhead | htail
      · injection hhead with hd hgEq
        subst hd
        exact List.mem_cons.mpr (Or.inl rfl)
      · let st2 : WState :=
          { (st1.setObj obj) with globals := st1.globals ++ [g0] }
        have hdRest := ih st2 st3 pairsRest hrec d g htail
        exact List.mem_cons.mpr (Or.inr hdRest)

private theorem allocateGlobals_preserves_below (ctx : ExecCtx) :
    ∀ (decls : List GlobalDecl) (st st' : WState)
      (pairs : List (GlobalDecl × Global)),
      (∀ d ∈ decls, Zeroable ctx (some d.unit) d.ty) →
      allocateGlobals ctx st decls = .ok (st', pairs) →
      ∀ x : Block, x < st.obj.mem.next →
        st'.obj.mem.blocks x = st.obj.mem.blocks x := by
  intro decls
  induction decls with
  | nil =>
      intro st st' pairs hz h x hx
      simp only [allocateGlobals] at h
      injection h with hEq
      injection hEq with hst hpair
      subst st'
      rfl
  | cons d rest ih =>
      intro st st' pairs hz h x hx
      obtain ⟨st1, b, obj, g, st3, pairsRest, halloc, hzero, hg, hrec,
        hst, hpairs⟩ := allocateGlobals_cons_decomp ctx st d rest st' pairs h
      have hzD : Zeroable ctx (some d.unit) d.ty := hz d (by simp)
      have hzRes := zeroObjectWith_aux ctx (some d.unit) (d.ty.sizeOf + 1)
        st1.obj b 0 d.ty obj hzD hzero
      have hEff := hzRes.2
      have hspec := allocBlock_facts st
        (ctx.initExtent (some d.unit) d.ty d.init) st1 b halloc
      rcases hspec with ⟨hb, hnext1, hfresh, hother⟩
      have hxb : x ≠ b := by
        intro hxb; subst hxb; exact Nat.lt_irrefl _ (hb ▸ hx)
      have hst1Block : st1.obj.mem.blocks x = st.obj.mem.blocks x :=
        hother x hxb
      have hobjBlock : obj.mem.blocks x = st1.obj.mem.blocks x :=
        hEff.2.2.1 x hxb
      have hst2Block : obj.mem.blocks x = st.obj.mem.blocks x :=
        hobjBlock.trans hst1Block
      have hnext2 : obj.mem.next = b + 1 :=
        (hEff.2.1).trans hnext1
      have hxb' : x < b := by simpa [hb] using hx
      have hxnext : x < obj.mem.next := by
        rw [hnext2]
        exact Nat.lt_trans hxb' (Nat.lt_succ_self b)
      have hzRest : ∀ d' ∈ rest, Zeroable ctx (some d'.unit) d'.ty := by
        intro d' hd'
        exact hz d' (List.mem_cons_of_mem d hd')
      let st2 : WState :=
        { (st1.setObj obj) with globals := st1.globals ++ [g] }
      have hrecPres := ih st2 st3 pairsRest hzRest hrec x hxnext
      rw [hst]
      exact hrecPres.trans hst2Block

private theorem allocateGlobals_zero_typed_aux (ctx : ExecCtx) :
    ∀ (decls : List GlobalDecl) (st st' : WState)
      (pairs : List (GlobalDecl × Global)),
      (∀ d ∈ decls, Zeroable ctx (some d.unit) d.ty) →
      allocateGlobals ctx st decls = .ok (st', pairs) →
      ∀ d ∈ decls, ∀ g : Global, (d, g) ∈ pairs →
        g.name = d.name ∧ g.unit = d.unit ∧ g.ty = d.ty ∧
        g.static = d.static ∧ g.off = 0 ∧
        ∃ blk : Alloc, st'.obj.mem.blocks g.block = some blk ∧
          blk.size = max 1 (ctx.initExtent (some d.unit) d.ty d.init) ∧
          ZeroObjectAt ctx (some d.unit) st'.obj.mem g.block g.off d.ty := by
  intro decls
  induction decls with
  | nil =>
      intro st st' pairs hz h d hd g hpair
      cases hd
  | cons d0 rest ih =>
      intro st st' pairs hz h d hd g hpair
      obtain ⟨st1, b, obj, g0, st3, pairsRest, halloc, hzero, hg, hrec,
        hst, hpairs⟩ := allocateGlobals_cons_decomp ctx st d0 rest st' pairs h
      rw [hpairs] at hpair
      rw [hst]
      rcases List.mem_cons.mp hpair with hhead | htail
      · injection hhead with hdEq hgEq
        subst d
        subst g
        have hzD : Zeroable ctx (some d0.unit) d0.ty := hz d0 (by simp)
        have hzRes := zeroObjectWith_aux ctx (some d0.unit) (d0.ty.sizeOf + 1)
          st1.obj b 0 d0.ty obj hzD hzero
        have hEff := hzRes.2
        have hspec := allocBlock_facts st
          (ctx.initExtent (some d0.unit) d0.ty d0.init) st1 b halloc
        rcases hspec with ⟨hb, hnext1, hfresh, hother⟩
        -- block size preserved to obj
        obtain ⟨blkObj, hblkObj, hszObj⟩ := hEff.2.2.2 (Alloc.fresh
          (max 1 (ctx.initExtent (some d0.unit) d0.ty d0.init))) hfresh
        have hnextObj : obj.mem.next = b + 1 :=
          (hEff.2.1).trans hnext1
        let st2 : WState :=
          { (st1.setObj obj) with globals := st1.globals ++ [g0] }
        have hnextSt2 : st2.obj.mem.next = b + 1 := by
          simpa [st2, WState.setObj] using hnextObj
        have hpres := allocateGlobals_preserves_below ctx rest st2 st3 pairsRest
          (fun d' hd' => hz d' (List.mem_cons_of_mem d0 hd')) hrec
        have hst2b : st2.obj.mem.blocks b = some blkObj := by
          simpa [st2, WState.setObj] using hblkObj
        have hbleq : st3.obj.mem.blocks b = st2.obj.mem.blocks b :=
          hpres b (by rw [hnextSt2]; exact Nat.lt_succ_self b)
        have hst3b : st3.obj.mem.blocks b = some blkObj := hbleq.trans hst2b
        have hcells : ∀ j : Offset, st2.obj.mem.cell? b j = st3.obj.mem.cell? b j := by
          intro j
          unfold Mem.cell?
          rw [hst2b, hst3b]
        have hzeroAt : ZeroObjectAt ctx (some d0.unit) st3.obj.mem b 0 d0.ty :=
          zeroObjectAt_congr_cells ctx (some d0.unit) hcells hzRes.1
        refine ⟨?_, ?_, ?_, ?_, ?_, blkObj, ?_, ?_, ?_⟩
        · simp [hg]
        · simp [hg]
        · simp [hg]
        · simp [hg]
        · simp [hg]
        · simpa [hg] using hst3b
        · simpa [hg, Alloc.fresh] using hszObj
        · simpa [hg] using hzeroAt
      · let st2 : WState :=
          { (st1.setObj obj) with globals := st1.globals ++ [g0] }
        have hdRest : d ∈ rest :=
          allocateGlobals_pair_mem_fst ctx rest st2 st3 pairsRest hrec d g htail
        exact ih st2 st3 pairsRest
          (fun d' hd' => hz d' (List.mem_cons_of_mem d0 hd')) hrec
          d hdRest g htail

/-- Every global allocated by `allocateGlobals` has the declaration's name,
unit, type and linkage at offset zero, a live block of the declaration's
extent, and a typed zero-initialised object of the declared type. -/
theorem allocateGlobals_zero_typed
    (ctx : ExecCtx) (st : WState) (decls : List GlobalDecl)
    (st' : WState) (pairs : List (GlobalDecl × Global))
    (hz : ∀ d ∈ decls, Zeroable ctx (some d.unit) d.ty)
    (h : allocateGlobals ctx st decls = .ok (st', pairs)) :
    ∀ d ∈ decls, ∀ g : Global, (d, g) ∈ pairs →
      g.name = d.name ∧ g.unit = d.unit ∧ g.ty = d.ty ∧
      g.static = d.static ∧ g.off = 0 ∧
      ∃ blk : Alloc, st'.obj.mem.blocks g.block = some blk ∧
        blk.size = max 1 (ctx.initExtent (some d.unit) d.ty d.init) ∧
        ZeroObjectAt ctx (some d.unit) st'.obj.mem g.block g.off d.ty :=
  allocateGlobals_zero_typed_aux ctx decls st st' pairs hz h

/-- Kernel regression facts for the concrete `nss` tentative declarations, an
`extern` declaration, and an initialised object. -/
theorem fileScopeObjectDecl_tentative_examples :
    fileScopeObjectDecl "nss_init_started" .u8 true false none =
      ([], [{ name := "nss_init_started", ty := .u8, init := none, static := true }], []) ∧
    fileScopeObjectDecl "nss_init_completed" .u8 true false none =
      ([], [{ name := "nss_init_completed", ty := .u8, init := none, static := true }], []) ∧
    fileScopeObjectDecl "subid_nss"
        (.ptr (.record "subid_nss_ops" 40 8)) true false none =
      ([], [{ name := "subid_nss",
              ty := .ptr (.record "subid_nss_ops" 40 8),
              init := none, static := true }], []) ∧
    fileScopeObjectDecl "ext_obj" .i32 false true none =
      ([], [], [TDecl.global "ext_obj" .i32]) ∧
    (∀ ti : TInit, fileScopeObjectDecl "init_obj" .i32 false false (some ti) =
      ([], [{ name := "init_obj", ty := .i32, init := some ti, static := false }], [])) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro ti
  rfl

/-- A successful pointer zero-initialisation establishes the null-pointer
fragment relation. -/
theorem zeroObjectWith_ptr_null
    (ctx : ExecCtx) (unit : Option String) (fuel : Nat) (obj : ObjMem)
    (b : Block) (o : Offset) (t : CTy) (obj' : ObjMem)
    (h : zeroObjectWith ctx unit fuel obj b o (.ptr t) = .ok obj') :
    memPtrAt obj'.mem b o .null := by
  have hrel := zeroObjectWith_spec ctx unit fuel obj b o (.ptr t) obj'
    (Zeroable.ptr t) h
  exact zeroObjectAt_ptr_null hrel

/-- A successful integer/enum zero-initialisation establishes zero bytes at the
leaf width. -/
theorem zeroObjectWith_integer_zero
    (ctx : ExecCtx) (unit : Option String) (fuel : Nat) (obj : ObjMem)
    (b : Block) (o : Offset) (t : CTy) (obj' : ObjMem)
    (hint : t.isInteger = true)
    (h : zeroObjectWith ctx unit fuel obj b o t = .ok obj') :
    memBytesEq obj'.mem b o (List.replicate t.sizeOf 0) := by
  have hz := zeroable_of_isInteger ctx unit t hint
  have hrel := zeroObjectWith_spec ctx unit fuel obj b o t obj' hz h
  exact zeroObjectAt_integer_bytes ctx unit t hint hrel

/-- Every element index of a zeroed array satisfies the element typed zero
relation at its offset. -/
theorem zeroObjectWith_array_components
    (ctx : ExecCtx) (unit : Option String) (fuel : Nat) (obj : ObjMem)
    (b : Block) (o : Offset) (t : CTy) (n : Nat) (obj' : ObjMem)
    (hz : Zeroable ctx unit (.array t n))
    (h : zeroObjectWith ctx unit fuel obj b o (.array t n) = .ok obj') :
    ∀ i : Nat, i < n →
      ZeroObjectAt ctx unit obj'.mem b (o + i * t.sizeOf) t := by
  have hrel := zeroObjectWith_spec ctx unit fuel obj b o (.array t n) obj' hz h
  cases hrel with
  | array harr => exact harr
  | integer hi _ => simp [CTy.isInteger] at hi

/-- Record zero-initialisation: known bitfields hold zero bytes, known
non-bitfields satisfy the typed zero relation at their offsets, and an unknown
tag zeroes the whole record extent. -/
theorem zeroObjectWith_record_components
    (ctx : ExecCtx) (unit : Option String) (fuel : Nat) (obj : ObjMem)
    (b : Block) (o : Offset) (tag : String) (size align : Nat) (obj' : ObjMem)
    (hz : Zeroable ctx unit (.record tag size align))
    (h : zeroObjectWith ctx unit fuel obj b o (.record tag size align) =
      .ok obj') :
    (∀ fs, ctx.fieldsOf? unit tag = some fs → ∀ f ∈ fs,
      f.bitWidth.isSome = true →
        memBytesEq obj'.mem b (o + f.offset) (List.replicate f.ty.sizeOf 0)) ∧
    (∀ fs, ctx.fieldsOf? unit tag = some fs → ∀ f ∈ fs,
      f.bitWidth.isNone = true →
        ZeroObjectAt ctx unit obj'.mem b (o + f.offset) f.ty) ∧
    (ctx.fieldsOf? unit tag = none →
        memBytesEq obj'.mem b o (List.replicate size 0)) := by
  have hrel := zeroObjectWith_spec ctx unit fuel obj b o
    (.record tag size align) obj' hz h
  cases hrel with
  | record hbf hnb hnone => exact ⟨hbf, hnb, hnone⟩
  | integer hi _ => simp [CTy.isInteger] at hi

/-- Concrete allocation regression for the three tentative `nss` globals: both
flags are zero bytes and `subid_nss` is a null-pointer fragment set. -/
theorem allocateGlobals_tentative_nss
    (ctx : ExecCtx) (st st' : WState) (pairs : List (GlobalDecl × Global))
    (h : allocateGlobals ctx st tentativeNssDecls = .ok (st', pairs)) :
    ∃ (gf gc gp : Global),
      pairs.map (fun p => p.2) = [gf, gc, gp] ∧
      gf.name = "nss_init_started" ∧ gc.name = "nss_init_completed" ∧
      gp.name = "subid_nss" ∧
      gf.ty = .u8 ∧ gc.ty = .u8 ∧
      gp.ty = .ptr (.record "subid_nss_ops" 40 8) ∧
      gf.off = 0 ∧ gc.off = 0 ∧ gp.off = 0 ∧
      memBytesEq st'.obj.mem gf.block 0 [0] ∧
      memBytesEq st'.obj.mem gc.block 0 [0] ∧
      memPtrAt st'.obj.mem gp.block 0 .null := by
  let d1 : GlobalDecl :=
    { name := "nss_init_started", unit := "nss", ty := .u8, static := true, init := none }
  let d2 : GlobalDecl :=
    { name := "nss_init_completed", unit := "nss", ty := .u8, static := true, init := none }
  let d3 : GlobalDecl :=
    { name := "subid_nss", unit := "nss",
      ty := .ptr (.record "subid_nss_ops" 40 8), static := true, init := none }
  have hlist : allocateGlobals ctx st [d1, d2, d3] = .ok (st', pairs) := by
    simpa [tentativeNssDecls, d1, d2, d3] using h
  obtain ⟨st1, b1, obj1, gf, stA, restA, halloc1, hzero1, hg1, hrecA,
    hstA, hpairsA⟩ := allocateGlobals_cons_decomp ctx st d1 [d2, d3] st' pairs hlist
  obtain ⟨st2, b2, obj2, gc, stB, restB, halloc2, hzero2, hg2, hrecB,
    hstB, hpairsB⟩ := allocateGlobals_cons_decomp ctx _ _ _ _ _ hrecA
  obtain ⟨st3, b3, obj3, gp, stC, restC, halloc3, hzero3, hg3, hrecC,
    hstC, hpairsC⟩ := allocateGlobals_cons_decomp ctx _ _ _ _ _ hrecB
  have hnil : restC = [] := by
    simp only [allocateGlobals, Except.ok.injEq] at hrecC
    exact (congrArg Prod.snd hrecC).symm
  have hmap : pairs.map (fun p => p.2) = [gf, gc, gp] := by
    rw [hpairsA, hpairsB, hpairsC, hnil]
    rfl
  have hz : ∀ d ∈ tentativeNssDecls, Zeroable ctx (some d.unit) d.ty := by
    intro d hd
    simp only [tentativeNssDecls, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h1d | h2d | h3d
    · rw [h1d]; exact Zeroable.integer rfl
    · rw [h2d]; exact Zeroable.integer rfl
    · rw [h3d]; exact Zeroable.ptr _
  have ht3 := allocateGlobals_zero_typed ctx st tentativeNssDecls st' pairs hz h
  have hmem1 : (d1, gf) ∈ pairs := by
    rw [hpairsA]; exact List.mem_cons.mpr (Or.inl rfl)
  have hmem2 : (d2, gc) ∈ pairs := by
    rw [hpairsA, hpairsB]; simp
  have hmem3 : (d3, gp) ∈ pairs := by
    rw [hpairsA, hpairsB, hpairsC]; simp
  have p1 := ht3 d1 (by simp [tentativeNssDecls, d1]) gf hmem1
  have p2 := ht3 d2 (by simp [tentativeNssDecls, d2]) gc hmem2
  have p3 := ht3 d3 (by simp [tentativeNssDecls, d3]) gp hmem3
  rcases p1 with ⟨hname1, hunit1, hty1, hstat1, hoff1, blk1, hblk1, hsz1, hzeroAt1⟩
  rcases p2 with ⟨hname2, hunit2, hty2, hstat2, hoff2, blk2, hblk2, hsz2, hzeroAt2⟩
  rcases p3 with ⟨hname3, hunit3, hty3, hstat3, hoff3, blk3, hblk3, hsz3, hzeroAt3⟩
  have hbytes1 : memBytesEq st'.obj.mem gf.block 0 [0] := by
    have hzAt : ZeroObjectAt ctx (some "nss") st'.obj.mem gf.block 0 .u8 := by
      simpa [d1, hoff1] using hzeroAt1
    have hres := zeroObjectAt_integer_bytes ctx (some "nss") .u8
      (by rfl : CTy.isInteger .u8 = true) hzAt
    simpa [CTy.sizeOf] using hres
  have hbytes2 : memBytesEq st'.obj.mem gc.block 0 [0] := by
    have hzAt : ZeroObjectAt ctx (some "nss") st'.obj.mem gc.block 0 .u8 := by
      simpa [d2, hoff2] using hzeroAt2
    have hres := zeroObjectAt_integer_bytes ctx (some "nss") .u8
      (by rfl : CTy.isInteger .u8 = true) hzAt
    simpa [CTy.sizeOf] using hres
  have hptr : memPtrAt st'.obj.mem gp.block 0 .null := by
    have hzAt : ZeroObjectAt ctx (some "nss") st'.obj.mem gp.block 0
        (.ptr (.record "subid_nss_ops" 40 8)) := by
      simpa [d3, hoff3] using hzeroAt3
    exact zeroObjectAt_ptr_null hzAt
  refine ⟨gf, gc, gp, hmap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbytes1, hbytes2, hptr⟩
  · simpa [d1] using hname1
  · simpa [d2] using hname2
  · simpa [d3] using hname3
  · simpa [d1] using hty1
  · simpa [d2] using hty2
  · simpa [d3] using hty3
  · exact hoff1
  · exact hoff2
  · exact hoff3

/-- An aligned `ZeroObjectAt` pointer loads as the null pointer. -/
theorem load_ptr_null_of_zeroObjectAt
    (ctx : ExecCtx) (unit : Option String) (m : Mem) (b : Block)
    (o : Offset) (t : CTy) (ho : o % 8 = 0)
    (h : ZeroObjectAt ctx unit m b o (.ptr t)) :
    m.load .ptr b o = .ok .null := by
  exact load_ptr_null_of_memPtrAt ho (zeroObjectAt_ptr_null h)

/-- A `ZeroObjectAt` byte object loads as integer zero. -/
theorem load_u8_zero_of_zeroObjectAt
    (ctx : ExecCtx) (unit : Option String) (m : Mem) (b : Block)
    (o : Offset) (h : ZeroObjectAt ctx unit m b o .u8) :
    m.load .u8 b o = .ok (.int 0) := by
  have hbytes := zeroObjectAt_integer_bytes ctx unit .u8 (by rfl : CTy.isInteger .u8 = true) h
  have hcell := cell_of_memBytesEq_replicate (n := CTy.sizeOf .u8) (i := 0)
    (by simp [CTy.sizeOf]) hbytes
  rw [Nat.add_zero] at hcell
  have hcell' : m.cell? b o = some (.byte 0) := by
    simpa [CTy.sizeOf] using hcell
  exact load_u8_of_cell_byte_zero hcell'

/-- The concrete `nss` tentative types satisfy the zero-initialisation
precondition. -/
theorem zeroable_nss_types (ctx : ExecCtx) :
    Zeroable ctx (some "nss") .u8 ∧
    Zeroable ctx (some "nss") (.ptr (.record "subid_nss_ops" 40 8)) := by
  constructor
  · exact Zeroable.integer rfl
  · exact Zeroable.ptr _

end Sealean.C.Source.Admission
