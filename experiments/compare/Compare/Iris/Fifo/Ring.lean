import Compare.Iris.Fifo.Abstract
import Compare.Shared.Statements
import Compare.Shared.LowLevel
import Compare.Shared.Workloads
import Compare.Shared.SourceBinding
import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun
import Sealean.C.Source.Compose
import Sealean.Contracts.Footprint
import Sealean.Contracts.Assertion
import Sealean.External.Compose

namespace Compare.Iris
open Compare Sealean Sealean.C.Source Sealean.Contracts Sealean.External

private theorem w2_normalize32_nonneg (x : Int) : 0 ≤ Val.normalize 32 x :=
  Int.emod_nonneg x (by decide)

private theorem w2_normalize32_lt (x : Int) :
    Val.normalize 32 x < (2 : Int) ^ 32 :=
  Int.emod_lt_of_pos x (by decide)

private theorem w2_normalize32_eq {x : Int} (h0 : 0 ≤ x)
    (hlt : x < (2 : Int) ^ 32) : Val.normalize 32 x = x :=
  Int.emod_eq_of_lt h0 hlt

private theorem w2_pow32_cast : ((2 : Int) ^ 32) = ((2 ^ 32 : Nat) : Int) := by decide

private theorem w2_castVal_u32_u32_norm (x : Int) :
    castVal STy.u32 STy.u32 (.int x) =
      .ok (.int (Val.normalize 32 x)) := by
  simp [castVal, STy.target, Val.cast, Ty.interpret, Ty.isSigned,
    Ty.isInteger, Val.normalize]

private theorem w2_castVal_u32_u32_range {x : Int} (h0 : 0 ≤ x)
    (hlt : x < (2 : Int) ^ 32) :
    castVal STy.u32 STy.u32 (.int x) = .ok (.int x) := by
  rw [w2_castVal_u32_u32_norm x, w2_normalize32_eq h0 hlt]

private theorem w2_castVal_int_u32_zero :
    castVal STy.int STy.u32 (.int 0) = .ok (.int 0) := by
  simp [castVal, STy.target, Val.cast, Ty.interpret, Ty.isSigned,
    Ty.isInteger, Ty.bitWidth, Val.signedValue, Val.normalize]

private theorem w2_castVal_int_u32_one :
    castVal STy.int STy.u32 (.int 1) = .ok (.int 1) := by
  simp [castVal, STy.target, Val.cast, Ty.interpret, Ty.isSigned,
    Ty.isInteger, Ty.bitWidth, Val.signedValue, Val.normalize]

private theorem w2_castVal_int_u32_two :
    castVal STy.int STy.u32 (.int 2) = .ok (.int 2) := by
  simp [castVal, STy.target, Val.cast, Ty.interpret, Ty.isSigned,
    Ty.isInteger, Ty.bitWidth, Val.signedValue, Val.normalize]

private theorem w2_castVal_int_u32_three :
    castVal STy.int STy.u32 (.int 3) = .ok (.int 3) := by
  simp [castVal, STy.target, Val.cast, Ty.interpret, Ty.isSigned,
    Ty.isInteger, Ty.bitWidth, Val.signedValue, Val.normalize]

private theorem w2_val_arith_u32_add {a b : Int}
    (ha : Val.normalize 32 a = a) (hb : Val.normalize 32 b = b) :
    Val.arith Ty.u32 .add (.int a) (.int b) =
      .ok (.int (Val.normalize 32 (a + b))) := by
  simp [Val.arith, Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.ofSigned, ha, hb]

private theorem w2_val_arith_u32_sub {a b : Int}
    (ha : Val.normalize 32 a = a) (hb : Val.normalize 32 b = b) :
    Val.arith Ty.u32 .sub (.int a) (.int b) =
      .ok (.int (Val.normalize 32 (a - b))) := by
  simp [Val.arith, Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.ofSigned, ha, hb]

private theorem w2_interpret_i32_zero : Ty.interpret (STy.int).target 0 = 0 := by decide
private theorem w2_interpret_i32_one : Ty.interpret (STy.int).target 1 = 1 := by decide
private theorem w2_sizeOf_u32 : Ty.sizeOf (STy.u32).target = 4 := rfl
private theorem w2_chunk_u32 : Chunk.ofTy? (STy.u32).target = some .u32 := by decide

private theorem w2_ptrAdd_offset {m : Mem} {b : Block} {o : Offset} {blk : Alloc}
    (hblk : m.blocks b = some blk) {k : Nat} (hk : o + k ≤ blk.size) :
    m.ptrAdd (.ptr b o) (k : Int) = .ok (.ptr b (o + k)) := by
  unfold Mem.ptrAdd
  have hcast : ((o : Int) + (k : Int)) = ((o + k : Nat) : Int) := by
    rw [Int.natCast_add]
  simp only [hcast]
  have hnonneg : ¬ (((o + k : Nat) : Int) < 0) := by
    have := Int.natCast_nonneg (o + k)
    omega
  rw [if_neg hnonneg]
  simp only [hblk]
  have hto : (((o + k : Nat) : Int)).toNat = o + k := by
    have h := Int.toNat_of_nonneg (Int.natCast_nonneg (o + k))
    omega
  rw [hto]
  simp [hk]

private theorem w2_ptrAdd_zero {m : Mem} {b : Block} {o : Offset} {blk : Alloc}
    (hblk : m.blocks b = some blk) (ho : o ≤ blk.size) :
    m.ptrAdd (.ptr b o) 0 = .ok (.ptr b o) := by
  simpa using w2_ptrAdd_offset (m := m) (b := b) (o := o) (blk := blk) (k := 0)
    hblk (by simpa using ho)

private theorem w2_ptrAdd_mul4 {m : Mem} {b : Block} {o : Offset} {blk : Alloc}
    (hblk : m.blocks b = some blk) {k : Nat} (hk : o + 4 * k ≤ blk.size) :
    m.ptrAdd (.ptr b o)
      ((k : Int) * (Ty.sizeOf (STy.u32).target : Int)) =
      .ok (.ptr b (o + 4 * k)) := by
  have hdelta : ((k : Int) * (Ty.sizeOf (STy.u32).target : Int)) = ((4 * k : Nat) : Int) := by
    rw [w2_sizeOf_u32]
    have h : ((k : Int) * (4 : Int)) = ((k * 4 : Nat) : Int) := by
      exact_mod_cast (Int.natCast_mul k 4).symm
    have hmul : k * 4 = 4 * k := Nat.mul_comm k 4
    rw [hmul] at h
    exact h
  rw [hdelta]
  exact w2_ptrAdd_offset hblk hk

private theorem w2_canWrite_sub {blk : Alloc} {o : Nat} {len len' : Nat}
    (h : blk.canWrite o len = true) (hsub : len' ≤ len) :
    blk.canWrite o len' = true := by
  unfold Alloc.canWrite at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro i hi
  rw [List.mem_range] at hi
  exact h i (List.mem_range.mpr (Nat.lt_of_lt_of_le hi hsub))

private theorem w2_canWrite_slice {blk : Alloc} {o : Nat} {off len : Nat}
    (h : blk.canWrite o (off + len) = true) :
    blk.canWrite (o + off) len = true := by
  unfold Alloc.canWrite at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro i hi
  rw [List.mem_range] at hi
  have hmem : off + i < off + len := Nat.add_lt_add_left hi off
  have hget := h (off + i) (List.mem_range.mpr hmem)
  have heq : o + off + i = o + (off + i) := by omega
  rw [heq]
  exact hget

private theorem w2_canWrite_step {blk : Alloc} {o d len : Nat}
    (h : blk.canWrite o (d + len) = true) :
    blk.canWrite (o + d) len = true :=
  w2_canWrite_slice (o := o) (off := d) (len := len) h

private theorem w2_decode_u32_bounds {cells : List MemVal} {z : Int}
    (h : Chunk.decode .u32 cells = .int z) :
    0 ≤ z ∧ z < (2 : Int) ^ 32 := by
  unfold Chunk.decode at h
  cases hd : Chunk.decodeBytes cells with
  | none => simp [hd] at h
  | some y =>
    simp [hd, Chunk.interpret, Chunk.signed, Chunk.size, Val.normalize] at h
    subst h
    exact ⟨w2_normalize32_nonneg y, w2_normalize32_lt y⟩

private theorem w2_load_u32_int_bounds {m : Mem} {b : Block} {o : Offset} {z : Int}
    (h : m.load .u32 b o = .ok (.int z)) :
    0 ≤ z ∧ z < (2 : Int) ^ 32 := by
  unfold Mem.load at h
  split at h
  · simp at h
  · rename_i blk hb
    split at h
    · simp at h
    · split at h
      · simp at h
      · dsimp only at h
        split at h
        · simp at h
        · simp only [Except.ok.injEq] at h
          exact w2_decode_u32_bounds h

private theorem w2_wordAt_data {m : Mem} {r : Region} {x : Nat}
    (h : wordAt m r = some x) :
    m.load .u32 r.block r.off = .ok (.int (x : Int)) ∧
      0 ≤ (x : Int) ∧ (x : Int) < (2 : Int) ^ 32 := by
  unfold wordAt at h
  cases hl : m.load .u32 r.block r.off with
  | error f => simp [hl] at h
  | ok v =>
    cases v with
    | undef => simp [hl] at h
    | ptr _ _ => simp [hl] at h
    | int z =>
      have hsome : some z.toNat = some x := by simpa [hl] using h
      have hzx : z.toNat = x := Option.some.inj hsome
      obtain ⟨hz0, hzlt⟩ := w2_load_u32_int_bounds hl
      have hxi : (x : Int) = z := by
        have hz : ((z.toNat : Nat) : Int) = z := by
          have := Int.toNat_of_nonneg hz0
          exact_mod_cast this
        rw [hzx] at hz
        exact hz
      refine ⟨?_, ?_, ?_⟩
      · simp [hxi]
      · rw [hxi]; exact hz0
      · rw [hxi]; exact hzlt

private theorem w2_w2WordAt_data {m : Mem} {b : Block} {o : Offset} {x : Nat}
    (h : w2WordAt m b o = some x) :
    m.load .u32 b o = .ok (.int (x : Int)) ∧
      0 ≤ (x : Int) ∧ (x : Int) < (2 : Int) ^ 32 := by
  unfold w2WordAt at h
  cases hl : m.load .u32 b o with
  | error f => simp [hl] at h
  | ok v =>
    cases v with
    | undef => simp [hl] at h
    | ptr _ _ => simp [hl] at h
    | int z =>
      have hsome : some z.toNat = some x := by simpa [hl] using h
      have hzx : z.toNat = x := Option.some.inj hsome
      obtain ⟨hz0, hzlt⟩ := w2_load_u32_int_bounds hl
      have hxi : (x : Int) = z := by
        have hz : ((z.toNat : Nat) : Int) = z := by
          have := Int.toNat_of_nonneg hz0
          exact_mod_cast this
        rw [hzx] at hz
        exact hz
      refine ⟨?_, ?_, ?_⟩
      · simp [hxi]
      · rw [hxi]; exact hz0
      · rw [hxi]; exact hzlt

private theorem w2_w2WordAt_lt {m : Mem} {b : Block} {o : Offset} {x : Nat}
    (h : w2WordAt m b o = some x) : x < 2 ^ 32 := by
  obtain ⟨_, _, hlt⟩ := w2_w2WordAt_data h
  rw [w2_pow32_cast] at hlt
  exact_mod_cast hlt

private theorem w2_wordAt_region (m : Mem) (r : Region) :
    w2WordAt m r.block r.off = wordAt m r := rfl

private def w2_encList (n : Nat) (x : Int) : List MemVal :=
  (List.range n).map fun i => MemVal.byte (UInt8.ofNat ((x / ((256 : Int) ^ i)) % 256).toNat)

private theorem w2_byte_val (x : Int) (_h0 : 0 ≤ x) :
    ((UInt8.ofNat ((x % 256).toNat)).toNat : Int) = x % 256 := by
  rw [UInt8.toNat_ofNat']
  have hm : (x % 256).toNat % 256 = (x % 256).toNat := by
    apply Nat.mod_eq_of_lt
    have h1 : 0 ≤ x % 256 := Int.emod_nonneg x (by decide)
    have h2 : x % 256 < 256 := Int.emod_lt_of_pos x (by decide)
    omega
  rw [hm, Int.toNat_of_nonneg (Int.emod_nonneg x (by decide))]

private theorem w2_dec_enc_aux (n : Nat) {x : Int} (_h0 : 0 ≤ x)
    (hlt : x < (256 : Int) ^ n) :
    Chunk.decodeBytes (w2_encList n x) = some x := by
  induction n generalizing x with
  | zero =>
      simp [w2_encList, Chunk.decodeBytes] at hlt ⊢
      omega
  | succ n ih =>
      have hpow : (256 : Int) ^ (n + 1) = (256 : Int) ^ n * 256 := Int.pow_succ 256 n
      have hx0 : 0 ≤ x / 256 := Int.ediv_nonneg _h0 (by decide)
      have hxlt : x / 256 < (256 : Int) ^ n := by
        by_cases hlt' : x / 256 < (256 : Int) ^ n
        · exact hlt'
        · exfalso
          have hge' : (256 : Int) ^ n ≤ x / 256 := by omega
          have hmul := Int.mul_le_mul_of_nonneg_right hge' (show (0 : Int) ≤ 256 by decide)
          have hle : 256 * (x / 256) ≤ x :=
            Int.mul_ediv_self_le (x := x) (by decide : (256 : Int) ≠ 0)
          rw [hpow] at hlt
          rw [Int.mul_comm] at hmul
          omega
      have htail : List.map
            (fun i => MemVal.byte (UInt8.ofNat ((x / ((256 : Int) ^ i)) % 256).toNat))
            (List.map Nat.succ (List.range n)) = w2_encList n (x / 256) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro j _
        simp only [Function.comp]
        congr 1
        rw [Int.pow_succ]
        rw [Int.ediv_ediv_of_nonneg (by decide : (0 : Int) ≤ 256)]
        congr 1
        rw [Int.mul_comm]
      rw [w2_encList, List.range_succ_eq_map, List.map_cons, htail]
      simp only [Chunk.decodeBytes]
      rw [ih hx0 hxlt]
      simp only [Option.map_some]
      have hb : ((UInt8.ofNat ((x / ((256 : Int) ^ 0)) % 256).toNat).toNat : Int) =
          x % 256 := by
        simpa using w2_byte_val x _h0
      rw [hb]
      rw [Int.emod_add_mul_ediv]

private theorem w2_decode_encode_u32 (z : Int) (h0 : 0 ≤ z) (h1 : z < (2 : Int) ^ 32) :
    Chunk.decode .u32 (Chunk.encode .u32 (.int z)) = .int z := by
  have h : Chunk.decodeBytes (w2_encList 4 z) = some z := by
    have := w2_dec_enc_aux 4 (x := z) h0 (by
      have hpow : ((2 : Int) ^ 32) = (256 : Int) ^ 4 := by decide
      rw [← hpow]
      exact h1)
    simpa [w2_encList, Chunk.encodeInt] using this
  have henc : Chunk.encode .u32 (.int z) = w2_encList 4 z := by
    simp [Chunk.encode, Chunk.encodeInt, Chunk.size, w2_encList]
  rw [henc]
  simp [Chunk.decode, h, Chunk.interpret, Chunk.signed, Val.normalize, Chunk.size]
  exact w2_normalize32_eq h0 h1

private theorem w2_range_map_getD {α : Type} (l : List α) (d : α) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons]
    congr 1
    rw [List.map_map]
    have hcomp : (fun x => (a :: t).getD x d) ∘ Nat.succ = fun i => t.getD i d := by
      funext i
      rfl
    rw [hcomp]
    exact ih

private theorem w2_load_u32_of_block {m : Mem} {blk : Alloc} {b : Block} {o : Offset} {z : Int}
    (hblk : m.blocks b = some blk)
    (hbound : o + 4 ≤ blk.size) (hal : o % 4 = 0)
    (hdata : ∀ i, i < 4 → blk.data (o + i) = (Chunk.encode .u32 (.int z)).getD i .undef)
    (h0 : 0 ≤ z) (hlt : z < (2 : Int) ^ 32) :
    m.load .u32 b o = .ok (.int z) := by
  have henclen : (Chunk.encode .u32 (.int z)).length = 4 := by
    simp [Chunk.encode, Chunk.encodeInt, Chunk.size]
  have hany : (Chunk.encode .u32 (.int z)).any (fun c => c == MemVal.undef) = false := by
    have he : Chunk.encode .u32 (.int z) = w2_encList 4 z := by
      simp [Chunk.encode, Chunk.encodeInt, Chunk.size, w2_encList]
    rw [he]
    simp [w2_encList, memval_byte_beq_undef]
  have hcells : (List.range (Chunk.size .u32)).map (fun i => blk.data (o + i)) =
      Chunk.encode .u32 (.int z) := by
    have hmap : (List.range (Chunk.size .u32)).map (fun i => blk.data (o + i)) =
        (List.range 4).map (fun i => (Chunk.encode .u32 (.int z)).getD i .undef) := by
      apply List.map_congr_left
      intro i hi
      have hi4 : i < 4 := by simpa [Chunk.size] using hi
      exact hdata i hi4
    rw [hmap, ← henclen]
    exact w2_range_map_getD _ _
  unfold Mem.load
  rw [hblk]
  dsimp only
  have hnot : ¬ o + Chunk.size .u32 > blk.size := by
    simp [Chunk.size]
    omega
  have hmod : ¬ o % Chunk.align .u32 ≠ 0 := by
    rw [Chunk.align_u32]
    exact fun h => h hal
  rw [ite_eq_right hnot, ite_eq_right hmod, hcells, hany]
  simp only [Bool.false_eq_true, ite_false]
  exact congrArg Except.ok (w2_decode_encode_u32 z h0 hlt)

private def w2_storedU32 (m : Mem) (blk : Alloc) (b : Block) (o : Offset) (z : Int) : Mem :=
  { m with
    blocks := fun x =>
      if x = b then some (blk.writeRange o (Chunk.encode .u32 (.int z))) else m.blocks x }

private theorem w2_storeU32_eq {m : Mem} {blk : Alloc} {b : Block} {o : Offset} {z : Int}
    (hblk : m.blocks b = some blk) (hb : o + 4 ≤ blk.size)
    (hal : o % 4 = 0) (hw : blk.canWrite o 4 = true) :
    m.store .u32 b o (.int z) = .ok (w2_storedU32 m blk b o z) := by
  have hnot : ¬ blk.size < o + 4 := Nat.not_lt.mpr hb
  simp [Mem.store, w2_storedU32, hblk, hnot, hal, hw, Chunk.size, Chunk.align]

private theorem w2_storedU32_load {m : Mem} {blk : Alloc} {b : Block} {o : Offset} {z : Int}
    (hb : o + 4 ≤ blk.size) (hal : o % 4 = 0)
    (h0 : 0 ≤ z) (h1 : z < (2 : Int) ^ 32) :
    (w2_storedU32 m blk b o z).load .u32 b o = .ok (.int z) := by
  have hany : (w2_encList 4 z).any (fun cell => cell == MemVal.undef) = false := by
    simp [w2_encList, memval_byte_beq_undef]
  have hcells : (List.range 4).map (fun i =>
      (blk.writeRange o (Chunk.encodeInt .u32 z)).data (o + i)) = w2_encList 4 z := by
    apply List.map_congr_left
    intro i hi
    have hi4 : i < 4 := by simpa using hi
    have hlenE : (Chunk.encodeInt .u32 z).length = 4 := by simp [Chunk.encodeInt, Chunk.size]
    rw [Alloc.writeRange_at blk o _ (by rw [hlenE]; exact hi4)]
    have hget : (Chunk.encodeInt .u32 z).getD i .undef
        = MemVal.byte (UInt8.ofNat ((z / ((256 : Int) ^ i)) % 256).toNat) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlenE]; exact hi4)]
      simp [Chunk.encodeInt, Chunk.size]
    rw [hget]
  have hblock : (w2_storedU32 m blk b o z).blocks b =
      some (blk.writeRange o (Chunk.encode .u32 (.int z))) := by simp [w2_storedU32]
  have henc : Chunk.encode .u32 (.int z) = Chunk.encodeInt .u32 z := rfl
  have hcells' : (List.range (Chunk.size .u32)).map (fun i =>
      (blk.writeRange o (Chunk.encode .u32 (.int z))).data (o + i)) = w2_encList 4 z := by
    rw [henc]; simpa [Chunk.size] using hcells
  have hany' : ((List.range (Chunk.size .u32)).map (fun i =>
      (blk.writeRange o (Chunk.encode .u32 (.int z))).data (o + i))).any
        (fun c => c == MemVal.undef) = false := by
    rw [hcells', hany]
  have hnotUpd : ¬ o + Chunk.size .u32 >
      (blk.writeRange o (Chunk.encode .u32 (.int z))).size := by
    rw [Alloc.writeRange_size, Chunk.size_u32]; exact Nat.not_lt.mpr hb
  have hmod : ¬ o % Chunk.align .u32 ≠ 0 := by
    rw [Chunk.align_u32]; exact fun hne => hne hal
  unfold Mem.load
  rw [hblock]
  dsimp only
  rw [ite_eq_right hnotUpd]
  rw [ite_eq_right hmod]
  rw [hany']
  simp only [Bool.false_eq_true, ite_false]
  have hdec : Chunk.decode .u32 (w2_encList 4 z) = .int z := by
    have := w2_decode_encode_u32 z h0 h1
    have he : Chunk.encode .u32 (.int z) = w2_encList 4 z := by
      simp [Chunk.encode, Chunk.encodeInt, Chunk.size, w2_encList]
    rw [he] at this
    exact this
  rw [hcells']
  exact congrArg Except.ok hdec

private theorem w2_store_result {m m' : Mem} {b : Block} {o : Offset} {z : Int}
    (h : m.store .u32 b o (.int z) = .ok m') :
    ∃ blk, m.blocks b = some blk ∧ m' = w2_storedU32 m blk b o z := by
  unfold Mem.store at h
  cases hm : m.blocks b with
  | none => simp [hm] at h
  | some blk =>
    simp only [hm] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h
          exact ⟨blk, rfl, rfl⟩

private theorem w2_wordAt_stored_self (m : Mem) (blk : Alloc) (r : Region) (z : Int)
    (hb : r.off + 4 ≤ blk.size) (hal : r.off % 4 = 0)
    (h0 : 0 ≤ z) (hlt : z < (2 : Int) ^ 32) :
    wordAt (w2_storedU32 m blk r.block r.off z) r = some z.toNat := by
  unfold wordAt
  rw [w2_storedU32_load hb hal h0 hlt]

private theorem w2_wordAt_store_self {m m1 : Mem} {blk : Alloc} {r : Region} {z : Int}
    (hblk : m.blocks r.block = some blk)
    (hb : r.off + 4 ≤ blk.size) (hal : r.off % 4 = 0)
    (hst : m.store .u32 r.block r.off (.int z) = .ok m1)
    (h0 : 0 ≤ z) (hlt : z < (2 : Int) ^ 32) :
    wordAt m1 r = some z.toNat := by
  obtain ⟨blk', hblk', hm'⟩ := w2_store_result hst
  rw [hblk] at hblk'
  have hbk : blk = blk' := Option.some.inj hblk'
  subst blk'
  rw [hm']
  exact w2_wordAt_stored_self m blk r z hb hal h0 hlt

private theorem w2_blocksAgree_lookup {m m' : Mem}
    (h : ∀ b, match m.block? b, m'.block? b with
      | none, none => True
      | some blk, some blk' => blk.size = blk'.size ∧
          ∀ o, blk.writable o = blk'.writable o
      | _, _ => False)
    {b : Block} {blk : Alloc} (hm : m.blocks b = some blk) :
    ∃ blk', m'.blocks b = some blk' ∧ blk.size = blk'.size ∧
      ∀ o, blk.writable o = blk'.writable o := by
  have hb := h b
  simp only [Mem.block?, hm] at hb
  cases hm' : m'.blocks b with
  | none => simp only [Mem.block?, hm'] at hb
  | some blk' =>
      simp only [Mem.block?, hm'] at hb
      exact ⟨blk', rfl, hb⟩

private theorem w2_inBounds_of_agree {m m' : Mem}
    (h : ∀ b, match m.block? b, m'.block? b with
      | none, none => True
      | some blk, some blk' => blk.size = blk'.size ∧
          ∀ o, blk.writable o = blk'.writable o
      | _, _ => False)
    {b : Block} {o l : Nat} (hm : m.inBounds b o l = true) :
    m'.inBounds b o l = true := by
  unfold Mem.inBounds at hm ⊢
  cases hb : m.blocks b with
  | none => simp [hb] at hm
  | some blk =>
    simp only [hb] at hm
    obtain ⟨blk', hb', hsize, _⟩ := w2_blocksAgree_lookup h hb
    simp only [hb']
    rw [← hsize]
    exact hm

private theorem w2_writable_of_agree {m m' : Mem}
    (h : ∀ b, match m.block? b, m'.block? b with
      | none, none => True
      | some blk, some blk' => blk.size = blk'.size ∧
          ∀ o, blk.writable o = blk'.writable o
      | _, _ => False)
    {b : Block} {o l : Nat} (hm : m.writable b o l = true) :
    m'.writable b o l = true := by
  unfold Mem.writable at hm ⊢
  cases hb : m.blocks b with
  | none => simp [hb] at hm
  | some blk =>
    simp only [hb] at hm
    obtain ⟨blk', hb', _, hwr⟩ := w2_blocksAgree_lookup h hb
    simp only [hb']
    have hcan : blk.canWrite o l = blk'.canWrite o l := by
      simp [Alloc.canWrite, hwr]
    rw [← hcan]
    exact hm

private theorem w2_valid_of_blockAgree {m m' : Mem} {P : Placement}
    (h : ∀ b, match m.block? b, m'.block? b with
      | none, none => True
      | some blk, some blk' => blk.size = blk'.size ∧
          ∀ o, blk.writable o = blk'.writable o
      | _, _ => False)
    (hv : P.Valid m) : P.Valid m' := by
  obtain ⟨hwf, hw, hs, hr⟩ := hv
  refine ⟨hwf, ?_, ?_, ?_⟩
  · intro r hrmem
    obtain ⟨hi, hwr⟩ := hw r hrmem
    exact ⟨w2_inBounds_of_agree h hi, w2_writable_of_agree h hwr⟩
  · intro r hrmem
    obtain ⟨hi, hwr⟩ := hs r hrmem
    exact ⟨w2_inBounds_of_agree h hi, w2_writable_of_agree h hwr⟩
  · intro r hrmem
    exact w2_inBounds_of_agree h (hr r hrmem)

private theorem w2_valid_of_store {m m' : Mem} {c : Chunk} {b : Block} {o : Offset}
    {v : Val} {P : Placement} (hst : m.store c b o v = .ok m')
    (hv : P.Valid m) : P.Valid m' := by
  have hfp := Compare.mem_store_withinFootprint hst
  exact w2_valid_of_blockAgree hfp.1.2.2 hv

private theorem w2_load_u32_congr_of_heapAgrees {m m' : Mem} {fp : Footprint}
    {b : Block} {o : Offset} (h : Compare.HeapAgreesOutside m m' fp)
    (hout : ∀ i, i < 4 → Loc.mk b (o + i) ∉ fp) :
    m.load .u32 b o = m'.load .u32 b o := by
  have hagree := h.1
  have hmeta := h.2.2
  unfold Mem.load
  cases hm : m.blocks b with
  | none =>
      have hm' : m'.blocks b = none := by
        have hb := hmeta b
        simp only [Mem.block?, hm] at hb
        cases h' : m'.blocks b with
        | none => rfl
        | some _ => simp only [Mem.block?, h'] at hb
      simp [hm, hm']
  | some blk =>
      obtain ⟨blk', hm', hsize, _⟩ := w2_blocksAgree_lookup hmeta hm
      simp only [hm, hm']
      rw [← hsize]
      by_cases hOOB : blk.size < o + 4
      · simp [hOOB]
      · by_cases hmod : o % 4 = 0
        · have hcells : (List.range (Chunk.size .u32)).map (fun i => blk.data (o + i)) =
              (List.range (Chunk.size .u32)).map (fun i => blk'.data (o + i)) := by
            apply List.map_congr_left
            intro i hi
            have hi4 : i < 4 := by simpa [Chunk.size] using hi
            have hge : o + 4 ≤ blk.size := Nat.le_of_not_lt hOOB
            have hlt : o + i < blk.size :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi4 o) hge
            have hlt' : o + i < blk'.size := by
              rw [← hsize]
              exact hlt
            have hc := hagree b (o + i) (hout i hi4)
            unfold Mem.cell? at hc
            rw [hm, hm'] at hc
            simp only [hlt, hlt'] at hc
            exact Option.some.inj hc
          rw [hcells]
        · simp [hOOB, hmod]

private theorem w2_wordAt_congr_of_heapAgrees {m m' : Mem} {fp : Footprint}
    {r : Region} (h : Compare.HeapAgreesOutside m m' fp)
    (hout : ∀ i, i < 4 → Loc.mk r.block (r.off + i) ∉ fp) :
    wordAt m r = wordAt m' r := by
  unfold wordAt
  rw [w2_load_u32_congr_of_heapAgrees h hout]

private theorem w2_wordAt_store_other {m m1 : Mem} {rstore r : Region} {z : Int}
    (hst : m.store .u32 rstore.block rstore.off (.int z) = .ok m1)
    (hout : ∀ i, i < 4 →
      Loc.mk r.block (r.off + i) ∉ Footprint.range rstore.block rstore.off 4) :
    wordAt m1 r = wordAt m r := by
  have hfp := Compare.mem_store_withinFootprint hst
  exact (w2_wordAt_congr_of_heapAgrees hfp.1 hout).symm

private theorem w2_range_subset_region {r : Region} {b : Block} {o len : Nat}
    (hb : b = r.block) (ho : r.off ≤ o) (hlen : o + len ≤ r.off + r.len) :
    FootprintSubset (Footprint.range b o len) r.footprint := by
  intro l hl
  unfold Region.footprint
  rw [Footprint.mem_range_iff] at hl ⊢
  exact ⟨hl.1.trans hb, Nat.le_trans ho hl.2.1, Nat.lt_of_lt_of_le hl.2.2 hlen⟩

private theorem w2_slots_subset_data (D : W2Placement) :
    FootprintSubset D.slots.footprint (w2DataFootprint D) := fun l hl =>
  (Footprint.mem_union D.slots.footprint D.ctrl.footprint l).mpr (Or.inl hl)

private theorem w2_ctrl_subset_data (D : W2Placement) :
    FootprintSubset D.ctrl.footprint (w2DataFootprint D) := fun l hl =>
  (Footprint.mem_union D.slots.footprint D.ctrl.footprint l).mpr (Or.inr hl)

private theorem w2_data_subset_union_tmp (D : W2Placement) :
    FootprintSubset (w2DataFootprint D)
      ((w2DataFootprint D).union D.tmp.footprint) :=
  FootprintSubset.union_left _ _

private theorem w2_tmp_subset_union_tmp (D : W2Placement) :
    FootprintSubset D.tmp.footprint
      ((w2DataFootprint D).union D.tmp.footprint) :=
  FootprintSubset.union_right _ _

private theorem w2_interpret_u32_nat (k : Nat) (hk : k < 2 ^ 32) :
    Ty.interpret (STy.u32).target (k : Int) = (k : Int) := by
  have h0 : 0 ≤ (k : Int) := Int.natCast_nonneg k
  have hlt : (k : Int) < (2 : Int) ^ 32 := by
    rw [w2_pow32_cast]; exact_mod_cast hk
  have hn : Val.normalize 32 (k : Int) = (k : Int) := w2_normalize32_eq h0 hlt
  simp [STy.target, Ty.interpret, Ty.isSigned, hn]

private theorem w2_evalCond_cmp_u32 {env : Env} {m : Mem} {op : SCmpOp}
    {a b : SExpr} {x y : Int}
    (hc : STy.usualConversion a.ty b.ty = some STy.u32)
    (ha : Sealean.C.Source.evalExpr env m a = .ok (.int x))
    (hb : Sealean.C.Source.evalExpr env m b = .ok (.int y))
    (hca : castVal a.ty STy.u32 (.int x) = .ok (.int x))
    (hcb : castVal b.ty STy.u32 (.int y) = .ok (.int y))
    (hx0 : 0 ≤ x) (hxlt : x < (2 : Int) ^ 32)
    (hy0 : 0 ≤ y) (hylt : y < (2 : Int) ^ 32) :
    Sealean.C.Source.evalCond env m (.cmp op a b) =
      .ok (match op with
        | .eq => decide (x = y)
        | .ne => decide (x ≠ y)
        | .lt => decide (x < y)
        | .le => decide (x ≤ y)
        | .gt => decide (x > y)
        | .ge => decide (x ≥ y)) := by
  have hcmp := Sealean.C.Source.Fragment.frag_evalExpr_cmp
    (env := env) (m := m) (op := op) (a := a) (b := b)
    (tc := STy.u32) (va := .int x) (vb := .int y) hc ha hb
  unfold Sealean.C.Source.evalCond
  rw [hcmp]
  rw [hca, hcb]
  have hnx : Val.normalize 32 x = x := w2_normalize32_eq hx0 hxlt
  have hny : Val.normalize 32 y = y := w2_normalize32_eq hy0 hylt
  cases op
  · simp [Val.compare, Val.truthy, cmpOpToVal, hnx, hny]
  · simp [Val.compare, Val.truthy, cmpOpToVal, hnx, hny]
  · simp [Val.compare, Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.truthy,
      cmpOpToVal, STy.target, hnx, hny]
  · simp [Val.compare, Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.truthy,
      cmpOpToVal, STy.target, hnx, hny]
  · simp [Val.compare, Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.truthy,
      cmpOpToVal, STy.target, hnx, hny]
  · simp [Val.compare, Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.truthy,
      cmpOpToVal, STy.target, hnx, hny]

private theorem w2_evalCond_eq_u32_zero {env : Env} {m : Mem} {a : SExpr} {x : Int}
    (ha : Sealean.C.Source.evalExpr env m a = .ok (.int x))
    (haTy : a.ty = STy.u32)
    (hx0 : 0 ≤ x) (hxlt : x < (2 : Int) ^ 32) :
    Sealean.C.Source.evalCond env m (.cmp SCmpOp.eq a (.num 0 STy.int)) = .ok (decide (x = 0)) := by
  have hb : Sealean.C.Source.evalExpr env m (.num 0 STy.int) = .ok (.int 0) := rfl
  have hc : STy.usualConversion a.ty (SExpr.num 0 STy.int).ty = some STy.u32 := by
    rw [haTy]; decide
  have hca : castVal a.ty STy.u32 (.int x) = .ok (.int x) := by
    rw [haTy]; exact w2_castVal_u32_u32_range hx0 hxlt
  have hcb : castVal (SExpr.num 0 STy.int).ty STy.u32 (.int 0) = .ok (.int 0) := by
    simpa [SExpr.ty] using w2_castVal_int_u32_zero
  have h := w2_evalCond_cmp_u32 (op := .eq) hc ha hb hca hcb hx0 hxlt
    (by decide) (by decide)
  simpa using h

private theorem w2_evalCond_eq_u32_zero_nat {env : Env} {m : Mem} {a : SExpr} {n : Nat}
    (ha : Sealean.C.Source.evalExpr env m a = .ok (.int (n : Int)))
    (haTy : a.ty = STy.u32)
    (hn : n < 2 ^ 32) :
    Sealean.C.Source.evalCond env m (.cmp SCmpOp.eq a (.num 0 STy.int)) = .ok (decide (n = 0)) := by
  have hx0 : 0 ≤ (n : Int) := Int.natCast_nonneg n
  have hxlt : (n : Int) < (2 : Int) ^ 32 := by
    rw [w2_pow32_cast]; exact_mod_cast hn
  have h := w2_evalCond_eq_u32_zero ha haTy hx0 hxlt
  have heq : decide ((n : Int) = 0) = decide (n = 0) := by
    rw [decide_eq_decide]; constructor <;> intro hh <;> omega
  simpa [heq] using h

private theorem w2_evalCond_ge_u32_nat {env : Env} {m : Mem} {a b : SExpr} {x y : Nat}
    (ha : Sealean.C.Source.evalExpr env m a = .ok (.int (x : Int)))
    (hb : Sealean.C.Source.evalExpr env m b = .ok (.int (y : Int)))
    (haTy : a.ty = STy.u32) (hbTy : b.ty = STy.u32)
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    Sealean.C.Source.evalCond env m (.cmp SCmpOp.ge a b) = .ok (decide (y ≤ x)) := by
  have hc : STy.usualConversion a.ty b.ty = some STy.u32 := by
    rw [haTy, hbTy]; rfl
  have hca : castVal a.ty STy.u32 (.int (x : Int)) = .ok (.int (x : Int)) := by
    rw [haTy]
    exact w2_castVal_u32_u32_range (Int.natCast_nonneg x)
      (by rw [w2_pow32_cast]; exact_mod_cast hx)
  have hcb : castVal b.ty STy.u32 (.int (y : Int)) = .ok (.int (y : Int)) := by
    rw [hbTy]
    exact w2_castVal_u32_u32_range (Int.natCast_nonneg y)
      (by rw [w2_pow32_cast]; exact_mod_cast hy)
  have h := w2_evalCond_cmp_u32 (op := .ge) hc ha hb hca hcb
    (Int.natCast_nonneg x)
    (by rw [w2_pow32_cast]; exact_mod_cast hx)
    (Int.natCast_nonneg y)
    (by rw [w2_pow32_cast]; exact_mod_cast hy)
  have heq : decide ((x : Int) ≥ (y : Int)) = decide (y ≤ x) := by
    rw [decide_eq_decide]
    constructor <;> intro hh <;> omega
  simpa [heq] using h

private theorem w2_normalize32_one : Val.normalize 32 (1 : Int) = 1 := by
  exact w2_normalize32_eq (by decide) (by decide)

private theorem w2_int_toNat_ofNat (a : Nat) : ((a : Int)).toNat = a := by
  have h := Int.toNat_of_nonneg (Int.natCast_nonneg a)
  exact_mod_cast h

private theorem w2_norm_add_nat_cast {a d : Nat} (ha : a + d < 2 ^ 32) :
    Val.normalize 32 ((a : Int) + (d : Int)) = ((a + d : Nat) : Int) := by
  have hadd : ((a : Int) + (d : Int)) = ((a + d : Nat) : Int) := by
    rw [Int.natCast_add]
  rw [hadd]
  exact w2_normalize32_eq (Int.natCast_nonneg _) (by
    rw [w2_pow32_cast]
    exact_mod_cast ha)

private theorem w2_norm_sub_nat_cast {a d : Nat} (hd : d ≤ a) (ha : a < 2 ^ 32) :
    Val.normalize 32 ((a : Int) - (d : Int)) = ((a - d : Nat) : Int) := by
  have hsub : ((a : Int) - (d : Int)) = ((a - d : Nat) : Int) := (Int.ofNat_sub hd).symm
  rw [hsub]
  exact w2_normalize32_eq (Int.natCast_nonneg _) (by
    rw [w2_pow32_cast]
    exact_mod_cast (show a - d < 2 ^ 32 by omega))

private theorem w2_evalExpr_add_nat_to {env : Env} {m : Mem} {base : SExpr}
    {x : Int} {d res : Nat}
    (hbase : Sealean.C.Source.evalExpr env m base = .ok (.int x))
    (hbaseTy : base.ty = STy.u32)
    (hx0 : 0 ≤ x) (hxlt : x < (2 : Int) ^ 32)
    (hcastLit : castVal STy.int STy.u32 (.int (d : Int)) = .ok (.int (d : Int)))
    (hdNorm : Val.normalize 32 (d : Int) = (d : Int))
    (hEq : Val.normalize 32 (x + (d : Int)) = (res : Int)) :
    Sealean.C.Source.evalExpr env m (.arith SArithOp.add base (.num d STy.int) STy.u32) =
      .ok (.int (res : Int)) := by
  have hlit : Sealean.C.Source.evalExpr env m (.num d STy.int) = .ok (.int (d : Int)) := rfl
  rw [Sealean.C.Source.Fragment.frag_evalExpr_arith
    (op := SArithOp.add) (a := base) (b := .num d STy.int)
    (t := STy.u32) (va := .int x) (vb := .int (d : Int)) hbase hlit]
  have hca : castVal base.ty STy.u32 (.int x) = .ok (.int x) := by
    rw [hbaseTy]; exact w2_castVal_u32_u32_range hx0 hxlt
  have hcb : castVal (SExpr.num d STy.int).ty STy.u32 (.int (d : Int)) =
      .ok (.int (d : Int)) := by
    simpa [SExpr.ty] using hcastLit
  rw [hca, hcb]
  have hadd := w2_val_arith_u32_add (a := x) (b := (d : Int))
    (w2_normalize32_eq hx0 hxlt) hdNorm
  rw [hEq] at hadd
  exact hadd

private theorem w2_evalExpr_sub_nat_to {env : Env} {m : Mem} {base : SExpr}
    {x : Int} {d res : Nat}
    (hbase : Sealean.C.Source.evalExpr env m base = .ok (.int x))
    (hbaseTy : base.ty = STy.u32)
    (hx0 : 0 ≤ x) (hxlt : x < (2 : Int) ^ 32)
    (hcastLit : castVal STy.int STy.u32 (.int (d : Int)) = .ok (.int (d : Int)))
    (hdNorm : Val.normalize 32 (d : Int) = (d : Int))
    (hEq : Val.normalize 32 (x - (d : Int)) = (res : Int)) :
    Sealean.C.Source.evalExpr env m (.arith SArithOp.sub base (.num d STy.int) STy.u32) =
      .ok (.int (res : Int)) := by
  have hlit : Sealean.C.Source.evalExpr env m (.num d STy.int) = .ok (.int (d : Int)) := rfl
  rw [Sealean.C.Source.Fragment.frag_evalExpr_arith
    (op := SArithOp.sub) (a := base) (b := .num d STy.int)
    (t := STy.u32) (va := .int x) (vb := .int (d : Int)) hbase hlit]
  have hca : castVal base.ty STy.u32 (.int x) = .ok (.int x) := by
    rw [hbaseTy]; exact w2_castVal_u32_u32_range hx0 hxlt
  have hcb : castVal (SExpr.num d STy.int).ty STy.u32 (.int (d : Int)) =
      .ok (.int (d : Int)) := by
    simpa [SExpr.ty] using hcastLit
  rw [hca, hcb]
  have hsub := w2_val_arith_u32_sub (a := x) (b := (d : Int))
    (w2_normalize32_eq hx0 hxlt) hdNorm
  rw [hEq] at hsub
  exact hsub

private theorem w2_evalExpr_index_num0 {env : Env} {m : Mem} {a : SExpr}
    {b : Block} {o : Offset} {blk : Alloc} {v : Val}
    (ha : Sealean.C.Source.evalExpr env m a = .ok (.ptr b o))
    (hblk : m.blocks b = some blk) (ho : o ≤ blk.size)
    (hload : m.load .u32 b o = .ok v) :
    Sealean.C.Source.evalExpr env m (.index a (.num 0 .int) .u32) = .ok v := by
  have hi : Sealean.C.Source.evalExpr env m (.num 0 .int) = .ok (.int 0) := rfl
  rw [Sealean.C.Source.Fragment.frag_evalExpr_index ha hi]
  have hcoeff : (SExpr.num 0 STy.int).ty.target.interpret 0 *
      (Ty.sizeOf (STy.u32).target : Int) = 0 := by
    change Ty.interpret (STy.int).target 0 * (Ty.sizeOf (STy.u32).target : Int) = 0
    rw [w2_interpret_i32_zero, w2_sizeOf_u32]
    rfl
  have hptr : m.ptrAdd (.ptr b o)
      ((SExpr.num 0 STy.int).ty.target.interpret 0 *
        (Ty.sizeOf (STy.u32).target : Int)) = .ok (.ptr b o) := by
    rw [hcoeff]
    exact w2_ptrAdd_zero hblk ho
  rw [hptr]
  simp only [w2_chunk_u32, hload]

private theorem w2_evalExpr_index_num1 {env : Env} {m : Mem} {a : SExpr}
    {b : Block} {o : Offset} {blk : Alloc} {v : Val}
    (ha : Sealean.C.Source.evalExpr env m a = .ok (.ptr b o))
    (hblk : m.blocks b = some blk) (ho : o + 4 ≤ blk.size)
    (hload : m.load .u32 b (o + 4) = .ok v) :
    Sealean.C.Source.evalExpr env m (.index a (.num 1 .int) .u32) = .ok v := by
  have hi : Sealean.C.Source.evalExpr env m (.num 1 .int) = .ok (.int 1) := rfl
  rw [Sealean.C.Source.Fragment.frag_evalExpr_index ha hi]
  have hcoeff : (SExpr.num 1 STy.int).ty.target.interpret 1 *
      (Ty.sizeOf (STy.u32).target : Int) = 4 := by
    change Ty.interpret (STy.int).target 1 * (Ty.sizeOf (STy.u32).target : Int) = 4
    rw [w2_interpret_i32_one, w2_sizeOf_u32]
    rfl
  have hptr : m.ptrAdd (.ptr b o)
      ((SExpr.num 1 STy.int).ty.target.interpret 1 *
        (Ty.sizeOf (STy.u32).target : Int)) = .ok (.ptr b (o + 4)) := by
    rw [hcoeff]
    exact w2_ptrAdd_offset hblk ho
  rw [hptr]
  simp only [w2_chunk_u32, hload]

private theorem w2_u32_coef (k : Nat) :
    (k : Int) * (Ty.sizeOf (STy.u32).target : Int) = ((4 * k : Nat) : Int) := by
  rw [w2_sizeOf_u32]
  have h1 : ((4 * k : Nat) : Int) = ((4 : Nat) : Int) * (k : Int) := by
    rw [Int.natCast_mul]
  have h2 : ((4 : Nat) : Int) = (4 : Int) := rfl
  rw [h1, h2, Int.mul_comm]

private theorem w2_evalExpr_index_u32 {env : Env} {m : Mem} {base idx : SExpr}
    {b : Block} {o : Offset} {k : Nat} {blk : Alloc} {v : Val}
    (hbase : Sealean.C.Source.evalExpr env m base = .ok (.ptr b o))
    (hidx : Sealean.C.Source.evalExpr env m idx = .ok (.int (k : Int)))
    (hidxTy : idx.ty = STy.u32) (hk : k < 2 ^ 32)
    (hblk : m.blocks b = some blk) (hbound : o + 4 * k ≤ blk.size)
    (hload : m.load .u32 b (o + 4 * k) = .ok v) :
    Sealean.C.Source.evalExpr env m (.index base idx STy.u32) = .ok v := by
  rw [Sealean.C.Source.Fragment.frag_evalExpr_index (t := STy.u32) hbase hidx]
  have hinterp : Ty.interpret idx.ty.target (k : Int) = (k : Int) := by
    rw [hidxTy]; exact w2_interpret_u32_nat k hk
  have hptr : m.ptrAdd (.ptr b o)
      (Ty.interpret idx.ty.target (k : Int) * (Ty.sizeOf (STy.u32).target : Int)) =
      .ok (.ptr b (o + 4 * k)) := by
    rw [hinterp]
    exact w2_ptrAdd_mul4 hblk hbound
  rw [hptr]
  simp [w2_chunk_u32, hload]

private theorem w2_evalAddr_index_general {env : Env} {m : Mem} {base idx : SExpr}
    {b : Block} {o : Offset} {k : Nat} {blk : Alloc}
    (hbase : Sealean.C.Source.evalExpr env m base = .ok (.ptr b o))
    (hidx : Sealean.C.Source.evalExpr env m idx = .ok (.int (k : Int)))
    (hcoef : Ty.interpret idx.ty.target (k : Int) *
        (Ty.sizeOf (STy.u32).target : Int) = ((4 * k : Nat) : Int))
    (hblk : m.blocks b = some blk) (hbound : o + 4 * k ≤ blk.size) :
    Sealean.C.Source.evalAddr env m (.index base idx STy.u32) = .ok (b, o + 4 * k) := by
  rw [Sealean.C.Source.Fragment.frag_evalAddr_index (t := STy.u32) hbase hidx]
  have hptr : m.ptrAdd (.ptr b o)
      (Ty.interpret idx.ty.target (k : Int) *
        (Ty.sizeOf (STy.u32).target : Int)) = .ok (.ptr b (o + 4 * k)) := by
    rw [hcoef]
    exact w2_ptrAdd_offset hblk hbound
  rw [hptr]

private theorem w2_evalAddr_index_num0 {env : Env} {m : Mem} {a : SExpr}
    {b : Block} {o : Offset} {blk : Alloc}
    (ha : Sealean.C.Source.evalExpr env m a = .ok (.ptr b o))
    (hblk : m.blocks b = some blk) (ho : o ≤ blk.size) :
    Sealean.C.Source.evalAddr env m (.index a (.num 0 .int) .u32) = .ok (b, o) := by
  have hi : Sealean.C.Source.evalExpr env m (.num 0 .int) = .ok (.int ((0 : Nat) : Int)) := rfl
  have hcoef : Ty.interpret (SExpr.num 0 STy.int).ty.target ((0 : Nat) : Int) *
      (Ty.sizeOf (STy.u32).target : Int) = ((4 * 0 : Nat) : Int) := by
    change Ty.interpret (STy.int).target 0 * (Ty.sizeOf (STy.u32).target : Int) = 0
    rw [w2_interpret_i32_zero, w2_sizeOf_u32]
    rfl
  simpa using w2_evalAddr_index_general (base := a) (idx := .num 0 STy.int) (k := 0)
    ha hi hcoef hblk (by simpa using ho)

private theorem w2_evalAddr_index_num1 {env : Env} {m : Mem} {a : SExpr}
    {b : Block} {o : Offset} {blk : Alloc}
    (ha : Sealean.C.Source.evalExpr env m a = .ok (.ptr b o))
    (hblk : m.blocks b = some blk) (ho : o + 4 ≤ blk.size) :
    Sealean.C.Source.evalAddr env m (.index a (.num 1 .int) .u32) = .ok (b, o + 4) := by
  have hi : Sealean.C.Source.evalExpr env m (.num 1 .int) = .ok (.int ((1 : Nat) : Int)) := rfl
  have hcoef : Ty.interpret (SExpr.num 1 STy.int).ty.target ((1 : Nat) : Int) *
      (Ty.sizeOf (STy.u32).target : Int) = ((4 * 1 : Nat) : Int) := by
    change Ty.interpret (STy.int).target 1 * (Ty.sizeOf (STy.u32).target : Int) = 4
    rw [w2_interpret_i32_one, w2_sizeOf_u32]
    rfl
  simpa using w2_evalAddr_index_general (base := a) (idx := .num 1 STy.int) (k := 1)
    ha hi hcoef hblk (by simpa using ho)

private theorem w2_evalAddr_index_u32 {env : Env} {m : Mem} {base idx : SExpr}
    {b : Block} {o : Offset} {k : Nat} {blk : Alloc}
    (hbase : Sealean.C.Source.evalExpr env m base = .ok (.ptr b o))
    (hidx : Sealean.C.Source.evalExpr env m idx = .ok (.int (k : Int)))
    (hidxTy : idx.ty = STy.u32) (hk : k < 2 ^ 32)
    (hblk : m.blocks b = some blk) (hbound : o + 4 * k ≤ blk.size) :
    Sealean.C.Source.evalAddr env m (.index base idx STy.u32) = .ok (b, o + 4 * k) := by
  have hinterp : Ty.interpret idx.ty.target (k : Int) = (k : Int) := by
    rw [hidxTy]; exact w2_interpret_u32_nat k hk
  have hcoef : Ty.interpret idx.ty.target (k : Int) *
      (Ty.sizeOf (STy.u32).target : Int) = ((4 * k : Nat) : Int) := by
    rw [hinterp]; exact w2_u32_coef k
  exact w2_evalAddr_index_general hbase hidx hcoef hblk hbound

private theorem w2_storeLValue_u32 {env : Env} {m m' : Mem} {lv : SLValue}
    {src : STy} {b : Block} {o : Offset} {z : Int}
    (haddr : Sealean.C.Source.evalAddr env m lv = .ok (b, o))
    (hlvty : lv.ty = STy.u32)
    (hcast : castVal src STy.u32 (.int z) = .ok (.int z))
    (hstore : m.store .u32 b o (.int z) = .ok m') :
    Sealean.C.Source.storeLValue env m lv src (.int z) = .ok m' := by
  have hchunk : Chunk.ofTy? lv.ty.target = some .u32 := by
    rw [hlvty]; exact w2_chunk_u32
  unfold Sealean.C.Source.storeLValue
  rw [hlvty]
  simp [hcast, haddr, w2_chunk_u32, hstore]

private theorem w2_runN_append {s s' : SState} {n : Nat}
    (h : SRunN s n (.step s')) {n' : Nat} {o : SOutcome}
    (h' : SRunN s' n' o) : SRunN s (n + n') o := by
  have general : ∀ (s : SState) (n : Nat) (o' : SOutcome),
      SRunN s n o' → ∀ (s' : SState) (n' : Nat) (o : SOutcome),
      o' = .step s' → SRunN s' n' o → SRunN s (n + n') o := by
    intro s n o' hrun
    induction hrun with
    | zero s =>
        intro s' n' o heq h'
        cases heq
        simpa using h'
    | ret hstep =>
        intro s' n' o heq h'
        cases heq
    | fault hstep =>
        intro s' n' o heq h'
        cases heq
    | step hstep ht ih =>
        intro s' n' o heq h'
        subst heq
        have hrec := ih s' n' o rfl h'
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using SRunN.step hstep hrec
  exact general s n (.step s') h s' n' o rfl h'

private theorem w2_env_update_self (env : Env) (x : VarName) (v : Val) :
    (Env.update env x v) x = some v := by
  unfold Env.update
  simp

private theorem w2_env_update_ne (env : Env) {x y : VarName} (h : y ≠ x) (v : Val) :
    (Env.update env x v) y = env y := by
  unfold Env.update
  simp [h]

private theorem w2_region_data_of_mem {P : Placement} {m : Mem} {r : Region}
    (hv : P.Valid m) (hmem : r ∈ P.writable ∨ r ∈ P.scratch) :
    ∃ blk, m.blocks r.block = some blk ∧ r.off + r.len ≤ blk.size ∧
      blk.canWrite r.off r.len = true := by
  rcases hv with ⟨_, hW, hS, _⟩
  rcases hmem with hw | hs
  · obtain ⟨hinb, hwr⟩ := hW r hw
    unfold Mem.inBounds at hinb
    unfold Mem.writable at hwr
    cases hb : m.blocks r.block with
    | none => simp [hb] at hinb
    | some blk =>
      simp only [hb] at hinb hwr
      exact ⟨blk, rfl, of_decide_eq_true hinb, hwr⟩
  · obtain ⟨hinb, hwr⟩ := hS r hs
    unfold Mem.inBounds at hinb
    unfold Mem.writable at hwr
    cases hb : m.blocks r.block with
    | none => simp [hb] at hinb
    | some blk =>
      simp only [hb] at hinb hwr
      exact ⟨blk, rfl, of_decide_eq_true hinb, hwr⟩

private theorem w2_shape_slots_data {D : W2Placement} {cap : Nat} {m : Mem}
    (hshape : w2Shape cap D) (hv : D.toPlacement.Valid m) :
    ∃ blk, m.blocks D.slots.block = some blk ∧
      D.slots.off + 4 * cap ≤ blk.size ∧
      D.slots.off % 4 = 0 ∧ blk.canWrite D.slots.off (4 * cap) = true := by
  have hmem : D.slots ∈ D.toPlacement.writable := by simp [W2Placement.toPlacement]
  obtain ⟨blk, hblk, hbound, hcan⟩ := w2_region_data_of_mem hv (Or.inl hmem)
  have hlen : D.slots.len = 4 * cap := hshape.1
  refine ⟨blk, hblk, ?_, hshape.2.1, ?_⟩
  · rw [hlen] at hbound; exact hbound
  · rw [hlen] at hcan; exact hcan

private theorem w2_shape_ctrl_data {D : W2Placement} {cap : Nat} {m : Mem}
    (hshape : w2Shape cap D) (hv : D.toPlacement.Valid m) :
    ∃ blk, m.blocks D.ctrl.block = some blk ∧
      D.ctrl.off + 8 ≤ blk.size ∧
      D.ctrl.off % 4 = 0 ∧ blk.canWrite D.ctrl.off 8 = true := by
  have hmem : D.ctrl ∈ D.toPlacement.writable := by simp [W2Placement.toPlacement]
  obtain ⟨blk, hblk, hbound, hcan⟩ := w2_region_data_of_mem hv (Or.inl hmem)
  have hlen : D.ctrl.len = 8 := hshape.2.2.1
  refine ⟨blk, hblk, ?_, hshape.2.2.2.1, ?_⟩
  · rw [hlen] at hbound; exact hbound
  · rw [hlen] at hcan; exact hcan

private theorem w2_shape_tmp_data {D : W2Placement} {cap : Nat} {m : Mem}
    (hshape : w2Shape cap D) (hv : D.toPlacement.Valid m) :
    ∃ blk, m.blocks D.tmp.block = some blk ∧
      D.tmp.off + 4 ≤ blk.size ∧
      D.tmp.off % 4 = 0 ∧ blk.canWrite D.tmp.off 4 = true := by
  have hmem : D.tmp ∈ D.toPlacement.scratch := by simp [W2Placement.toPlacement]
  obtain ⟨blk, hblk, hbound, hcan⟩ := w2_region_data_of_mem hv (Or.inr hmem)
  have hlen : D.tmp.len = 4 := hshape.2.2.2.2.1
  refine ⟨blk, hblk, ?_, hshape.2.2.2.2.2.1, ?_⟩
  · rw [hlen] at hbound; exact hbound
  · rw [hlen] at hcan; exact hcan

private theorem w2_store_within_region {m m1 : Mem} {b : Block} {o : Offset}
    {z : Int} {r : Region}
    (hst : m.store .u32 b o (.int z) = .ok m1)
    (hb : b = r.block) (ho : r.off ≤ o) (hlen : o + 4 ≤ r.off + r.len) :
    WithinFootprint m m1 r.footprint := by
  have h := Compare.mem_store_withinFootprint hst
  exact h.mono (w2_range_subset_region hb ho hlen)

private theorem w2_store_within_slots {D : W2Placement} {cap : Nat} {m m1 : Mem}
    {o : Offset} {z : Int} (hshape : w2Shape cap D)
    (hst : m.store .u32 D.slots.block o (.int z) = .ok m1)
    (ho : D.slots.off ≤ o) (hlen : o + 4 ≤ D.slots.off + 4 * cap) :
    WithinFootprint m m1 D.slots.footprint := by
  have hshape' : D.slots.len = 4 * cap := hshape.1
  apply w2_store_within_region hst rfl ho
  rw [hshape']
  exact hlen

private theorem w2_store_within_ctrl {D : W2Placement} {cap : Nat} {m m1 : Mem}
    {o : Offset} {z : Int} (hshape : w2Shape cap D)
    (hst : m.store .u32 D.ctrl.block o (.int z) = .ok m1)
    (ho : D.ctrl.off ≤ o) (hlen : o + 4 ≤ D.ctrl.off + 8) :
    WithinFootprint m m1 D.ctrl.footprint := by
  have hshape' : D.ctrl.len = 8 := hshape.2.2.1
  apply w2_store_within_region hst rfl ho
  rw [hshape']
  exact hlen

private theorem w2_store_within_tmp {D : W2Placement} {cap : Nat} {m m1 : Mem}
    {o : Offset} {z : Int} (hshape : w2Shape cap D)
    (hst : m.store .u32 D.tmp.block o (.int z) = .ok m1)
    (ho : D.tmp.off ≤ o) (hlen : o + 4 ≤ D.tmp.off + 4) :
    WithinFootprint m m1 D.tmp.footprint := by
  have hshape' : D.tmp.len = 4 := hshape.2.2.2.2.1
  apply w2_store_within_region hst rfl ho
  rw [hshape']
  exact hlen

private theorem w2_retPass_refl (k : SCont) : RetPass k k := fun h => h

private theorem w2_retPass_seq {b : SStmt} {kw k : SCont}
    (h : RetPass kw k) : RetPass (.seq b kw) k := fun hr => SResumeRet.seq (h hr)

private theorem w2_evalExpr_var {env : Env} {m : Mem} {x : VarName} {ty : STy}
    {v : Val} (h : env x = some v) :
    Sealean.C.Source.evalExpr env m (.var x ty) = .ok v := by
  simp [Sealean.C.Source.evalExpr, h]

private theorem w2_cap_lt_pow32_of_WF {D : W2Placement} {cap : Nat}
    (hWF : D.WellFormed cap) : cap < 2 ^ 32 := by
  have h : cap < 2 ^ 31 := hWF.2.1
  exact Nat.lt_of_lt_of_le h (by decide : 2 ^ 31 ≤ 2 ^ 32)

private theorem w2_four_mul_succ_le {i cap : Nat} (h : i < cap) :
    4 * i + 4 ≤ 4 * cap := by
  have h1 : i + 1 ≤ cap := Nat.succ_le_of_lt h
  have h2 := Nat.mul_le_mul_left 4 h1
  rw [Nat.mul_add, Nat.mul_one] at h2
  exact h2

private theorem w2_ctrl_bound4 {off size : Nat} (h : off + 8 ≤ size) :
    off + 4 ≤ size := by omega

private theorem w2_evalCond_cap_eq_zero {env : Env} {m : Mem} {cap : Nat}
    (henv : env "cap" = some (.int (cap : Int))) (hcap : cap < 2 ^ 32) :
    Sealean.C.Source.evalCond env m (.cmp SCmpOp.eq (.var "cap" STy.u32) (.num 0 STy.int)) =
      .ok (decide (cap = 0)) := by
  have ha : Sealean.C.Source.evalExpr env m (.var "cap" STy.u32) =
      .ok (.int (cap : Int)) := w2_evalExpr_var henv
  exact w2_evalCond_eq_u32_zero_nat ha rfl hcap

private theorem w2_evalCond_count_eq_zero {env : Env} {m : Mem} {n : Nat}
    (henv : env "count" = some (.int (n : Int))) (hn : n < 2 ^ 32) :
    Sealean.C.Source.evalCond env m (.cmp SCmpOp.eq (.var "count" STy.u32) (.num 0 STy.int)) =
      .ok (decide (n = 0)) := by
  have ha : Sealean.C.Source.evalExpr env m (.var "count" STy.u32) =
      .ok (.int (n : Int)) := w2_evalExpr_var henv
  exact w2_evalCond_eq_u32_zero_nat ha rfl hn

private theorem w2_evalCond_ge_count_cap {env : Env} {m : Mem} {count cap : Nat}
    (henvc : env "count" = some (.int (count : Int)))
    (henvp : env "cap" = some (.int (cap : Int)))
    (hcount : count < 2 ^ 32) (hcap : cap < 2 ^ 32) :
    Sealean.C.Source.evalCond env m
      (.cmp SCmpOp.ge (.var "count" STy.u32) (.var "cap" STy.u32)) =
      .ok (decide (cap ≤ count)) := by
  have ha : Sealean.C.Source.evalExpr env m (.var "count" STy.u32) =
      .ok (.int (count : Int)) := w2_evalExpr_var henvc
  have hb : Sealean.C.Source.evalExpr env m (.var "cap" STy.u32) =
      .ok (.int (cap : Int)) := w2_evalExpr_var henvp
  exact w2_evalCond_ge_u32_nat ha hb rfl rfl hcount hcap

private theorem w2_mod4_add4 {x : Nat} (h : x % 4 = 0) : (x + 4) % 4 = 0 := by
  rw [Nat.add_mod, h]

private theorem w2_mod4_slot {x k : Nat} (h : x % 4 = 0) :
    (x + 4 * k) % 4 = 0 := by
  have hk : (4 * k) % 4 = 0 := by
    rw [Nat.mul_mod]
    simp
  rw [Nat.add_mod, h, hk]

private theorem w2_loc_mem_region {r : Region} {b : Block} {o : Offset}
    (hb : b = r.block) (ho : r.off ≤ o) (hlt : o < r.off + r.len) :
    Loc.mk b o ∈ r.footprint := by
  unfold Region.footprint
  rw [Footprint.mem_range_iff]
  exact ⟨hb, ho, hlt⟩

private theorem w2_getD_eq_get {l : List Nat} {j : Nat} (hj : j < l.length) (d : Nat) :
    l.getD j d = l.get ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  simp [List.get_eq_getElem]

private theorem w2_mod_eq_of_lt_two {x cap : Nat} (hcap : 0 < cap) (hx : x < 2 * cap) :
    x % cap = if x < cap then x else x - cap := by
  by_cases hlt : x < cap
  · rw [if_pos hlt]; exact Nat.mod_eq_of_lt hlt
  · rw [if_neg hlt]
    have hle : cap ≤ x := Nat.le_of_not_lt hlt
    have hsub : x - cap < cap := by omega
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hsub]

private theorem w2_val_arith_u32_mod {x y : Nat}
    (hx : x < 2 ^ 32) (hy0 : 0 < y) (hy : y < 2 ^ 32) :
    Val.arith Ty.u32 .mod (.int (x : Int)) (.int (y : Int)) =
      .ok (.int (((x % y : Nat) : Int))) := by
  have hx0 : 0 ≤ (x : Int) := Int.natCast_nonneg x
  have hxlt : (x : Int) < (2 : Int) ^ 32 := by
    rw [w2_pow32_cast]; exact_mod_cast hx
  have hyI0 : 0 ≤ (y : Int) := Int.natCast_nonneg y
  have hylt : (y : Int) < (2 : Int) ^ 32 := by
    rw [w2_pow32_cast]; exact_mod_cast hy
  have hnx : Ty.interpret Ty.u32 (x : Int) = (x : Int) := by
    show Val.normalize 32 (x : Int) = (x : Int)
    exact w2_normalize32_eq hx0 hxlt
  have hny : Ty.interpret Ty.u32 (y : Int) = (y : Int) := by
    show Val.normalize 32 (y : Int) = (y : Int)
    exact w2_normalize32_eq hyI0 hylt
  have hyne : (y : Int) ≠ 0 := by omega
  have htmod : (x : Int).tmod (y : Int) = (x : Int) % (y : Int) :=
    Int.tmod_eq_emod_of_nonneg hx0
  have hmod : (x : Int) % (y : Int) = ((x % y : Nat) : Int) :=
    (Int.natCast_emod x y).symm
  have hnorm : Val.normalize 32 ((x % y : Nat) : Int) = ((x % y : Nat) : Int) := by
    exact w2_normalize32_eq (Int.natCast_nonneg (x % y)) (by
      rw [w2_pow32_cast]
      exact_mod_cast (Nat.lt_of_lt_of_le (Nat.mod_lt x hy0) (Nat.le_of_lt hy)))
  simp only [Val.arith, Ty.isSigned, Bool.false_eq_true, Val.ofSigned, Ty.bitWidth]
  rw [hnx, hny, if_neg hyne, if_neg (by simp)]
  rw [htmod, hmod, hnorm]

private theorem w2_evalExpr_arith_add_u32 {env : Env} {m : Mem} {a b : SExpr}
    {x y : Nat}
    (ha : Sealean.C.Source.evalExpr env m a = .ok (.int (x : Int)))
    (hb : Sealean.C.Source.evalExpr env m b = .ok (.int (y : Int)))
    (haTy : a.ty = STy.u32) (hbTy : b.ty = STy.u32)
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (hsum : x + y < 2 ^ 32) :
    Sealean.C.Source.evalExpr env m (.arith SArithOp.add a b STy.u32) =
      .ok (.int ((x + y : Nat) : Int)) := by
  rw [Sealean.C.Source.Fragment.frag_evalExpr_arith
    (op := SArithOp.add) (a := a) (b := b)
    (t := STy.u32) (va := .int (x : Int)) (vb := .int (y : Int)) ha hb]
  have hca : castVal a.ty STy.u32 (.int (x : Int)) = .ok (.int (x : Int)) := by
    rw [haTy]
    exact w2_castVal_u32_u32_range (Int.natCast_nonneg x)
      (by rw [w2_pow32_cast]; exact_mod_cast hx)
  have hcb : castVal b.ty STy.u32 (.int (y : Int)) = .ok (.int (y : Int)) := by
    rw [hbTy]
    exact w2_castVal_u32_u32_range (Int.natCast_nonneg y)
      (by rw [w2_pow32_cast]; exact_mod_cast hy)
  rw [hca, hcb]
  have hEq : Val.normalize 32 ((x : Int) + (y : Int)) = ((x + y : Nat) : Int) := by
    have hadd : ((x : Int) + (y : Int)) = ((x + y : Nat) : Int) := by
      rw [Int.natCast_add]
    rw [hadd]
    exact w2_normalize32_eq (Int.natCast_nonneg _) (by
      rw [w2_pow32_cast]; exact_mod_cast hsum)
  have hadd := w2_val_arith_u32_add (a := (x : Int)) (b := (y : Int))
    (w2_normalize32_eq (Int.natCast_nonneg x) (by rw [w2_pow32_cast]; exact_mod_cast hx))
    (w2_normalize32_eq (Int.natCast_nonneg y) (by rw [w2_pow32_cast]; exact_mod_cast hy))
  simpa [STy.target, arithOpToVal, hEq] using hadd

private theorem w2_evalExpr_arith_mod_u32 {env : Env} {m : Mem} {a b : SExpr}
    {x y : Nat}
    (ha : Sealean.C.Source.evalExpr env m a = .ok (.int (x : Int)))
    (hb : Sealean.C.Source.evalExpr env m b = .ok (.int (y : Int)))
    (haTy : a.ty = STy.u32) (hbTy : b.ty = STy.u32)
    (hy0 : 0 < y) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    Sealean.C.Source.evalExpr env m (.arith SArithOp.mod a b STy.u32) =
      .ok (.int ((x % y : Nat) : Int)) := by
  rw [Sealean.C.Source.Fragment.frag_evalExpr_arith
    (op := SArithOp.mod) (a := a) (b := b)
    (t := STy.u32) (va := .int (x : Int)) (vb := .int (y : Int)) ha hb]
  have hca : castVal a.ty STy.u32 (.int (x : Int)) = .ok (.int (x : Int)) := by
    rw [haTy]
    exact w2_castVal_u32_u32_range (Int.natCast_nonneg x)
      (by rw [w2_pow32_cast]; exact_mod_cast hx)
  have hcb : castVal b.ty STy.u32 (.int (y : Int)) = .ok (.int (y : Int)) := by
    rw [hbTy]
    exact w2_castVal_u32_u32_range (Int.natCast_nonneg y)
      (by rw [w2_pow32_cast]; exact_mod_cast hy)
  rw [hca, hcb]
  have hmod := w2_val_arith_u32_mod hx hy0 hy
  simpa [STy.target, arithOpToVal] using hmod

private theorem w2_slotWord_store_other {m m1 : Mem} {D : W2Placement}
    {k j : Nat} {z : Int}
    (hst : m.store .u32 D.slots.block (D.slots.off + 4 * k) (.int z) = .ok m1)
    (hjne : j ≠ k) :
    w2SlotWord m1 D j = w2SlotWord m D j := by
  have hout : ∀ i, i < 4 →
      Loc.mk D.slots.block (D.slots.off + 4 * j + i) ∉
        Footprint.range D.slots.block (D.slots.off + 4 * k) 4 := by
    intro i hi hmem
    rw [Footprint.mem_range_iff] at hmem
    obtain ⟨_, hle, hlt⟩ := hmem
    dsimp only at hle hlt
    by_cases hjk : j < k
    · have hj1 : j + 1 ≤ k := Nat.succ_le_of_lt hjk
      have h4 : 4 * j + 4 ≤ 4 * k := by
        have h := Nat.mul_le_mul_left 4 hj1
        rwa [Nat.mul_add, Nat.mul_one] at h
      have hin : 4 * j + i < 4 * k := by
        have h1 : 4 * j + i < 4 * j + 4 := Nat.add_lt_add_left hi (4 * j)
        exact Nat.lt_of_lt_of_le h1 h4
      have hcancel : 4 * k ≤ 4 * j + i := by omega
      omega
    · have hkj : k < j := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hjk) (Ne.symm hjne)
      have hk1 : k + 1 ≤ j := Nat.succ_le_of_lt hkj
      have h4 : 4 * k + 4 ≤ 4 * j := by
        have h := Nat.mul_le_mul_left 4 hk1
        rwa [Nat.mul_add, Nat.mul_one] at h
      have hge : 4 * k + 4 ≤ 4 * j + i :=
        Nat.le_trans h4 (Nat.le_add_right (4 * j) i)
      have hlt' : D.slots.off + 4 * j + i < D.slots.off + 4 * k + 4 := by
        simpa using hlt
      exact (Nat.not_lt.mpr
        (by simpa [Nat.add_assoc] using Nat.add_le_add_left hge D.slots.off)) hlt'
  have heq := w2_wordAt_store_other (m := m) (m1 := m1)
    (rstore := ⟨D.slots.block, D.slots.off + 4 * k, 4⟩)
    (r := ⟨D.slots.block, D.slots.off + 4 * j, 4⟩) hst hout
  unfold w2SlotWord
  rw [w2_wordAt_region m1 ⟨D.slots.block, D.slots.off + 4 * j, 4⟩,
    w2_wordAt_region m ⟨D.slots.block, D.slots.off + 4 * j, 4⟩]
  exact heq

private theorem w2_slotWord_ctrl_store {m m1 : Mem} {D : W2Placement}
    {cap : Nat} {j : Nat} {z : Int}
    (hshape : w2Shape cap D)
    (hst : m.store .u32 D.ctrl.block (D.ctrl.off + 4) (.int z) = .ok m1)
    (hj : j < cap) :
    w2SlotWord m1 D j = w2SlotWord m D j := by
  have hfp : WithinFootprint m m1 D.ctrl.footprint := by
    apply w2_store_within_ctrl hshape hst
    · exact Nat.le_add_right _ _
    · simpa [Nat.add_assoc] using Nat.le_refl (D.ctrl.off + 8)
  have hdisjSC : D.slots.Disjoint D.ctrl := hshape.2.2.2.2.2.2.1
  have hout : ∀ i, i < 4 →
      Loc.mk D.slots.block (D.slots.off + 4 * j + i) ∉ D.ctrl.footprint := by
    intro i hi hmemC
    have hlSlots : Loc.mk D.slots.block (D.slots.off + 4 * j + i) ∈
        D.slots.footprint := by
      apply w2_loc_mem_region (r := D.slots) rfl
      · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      · rw [hshape.1]
        have hjcap : j + 1 ≤ cap := Nat.succ_le_of_lt hj
        have h4 : 4 * j + 4 ≤ 4 * cap := by
          have h := Nat.mul_le_mul_left 4 hjcap
          rwa [Nat.mul_add, Nat.mul_one] at h
        have h1 : 4 * j + i < 4 * j + 4 := Nat.add_lt_add_left hi (4 * j)
        have hbound : 4 * j + i < 4 * cap := Nat.lt_of_lt_of_le h1 h4
        simpa [Nat.add_assoc] using Nat.add_lt_add_left hbound D.slots.off
    exact hdisjSC _ hlSlots hmemC
  have heq := w2_wordAt_congr_of_heapAgrees hfp.1
    (r := ⟨D.slots.block, D.slots.off + 4 * j, 4⟩) hout
  unfold w2SlotWord
  rw [w2_wordAt_region m1 ⟨D.slots.block, D.slots.off + 4 * j, 4⟩,
    w2_wordAt_region m ⟨D.slots.block, D.slots.off + 4 * j, 4⟩]
  exact heq.symm

private theorem w2_slotWord_ctrl_store_at {m m1 : Mem} {D : W2Placement}
    {cap : Nat} {j offc : Nat} {z : Int}
    (hshape : w2Shape cap D)
    (hst : m.store .u32 D.ctrl.block (D.ctrl.off + offc) (.int z) = .ok m1)
    (hoffc : offc + 4 ≤ 8) (hj : j < cap) :
    w2SlotWord m1 D j = w2SlotWord m D j := by
  have hfp : WithinFootprint m m1 D.ctrl.footprint := by
    apply w2_store_within_ctrl hshape hst
    · exact Nat.le_add_right _ _
    · simpa [Nat.add_assoc] using Nat.add_le_add_left hoffc D.ctrl.off
  have hdisjSC : D.slots.Disjoint D.ctrl := hshape.2.2.2.2.2.2.1
  have hout : ∀ i, i < 4 →
      Loc.mk D.slots.block (D.slots.off + 4 * j + i) ∉ D.ctrl.footprint := by
    intro i hi hmemC
    have hlSlots : Loc.mk D.slots.block (D.slots.off + 4 * j + i) ∈
        D.slots.footprint := by
      apply w2_loc_mem_region (r := D.slots) rfl
      · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      · rw [hshape.1]
        have hjcap : j + 1 ≤ cap := Nat.succ_le_of_lt hj
        have h4 : 4 * j + 4 ≤ 4 * cap := by
          have h := Nat.mul_le_mul_left 4 hjcap
          rwa [Nat.mul_add, Nat.mul_one] at h
        have h1 : 4 * j + i < 4 * j + 4 := Nat.add_lt_add_left hi (4 * j)
        have hbound : 4 * j + i < 4 * cap := Nat.lt_of_lt_of_le h1 h4
        simpa [Nat.add_assoc] using Nat.add_lt_add_left hbound D.slots.off
    exact hdisjSC _ hlSlots hmemC
  have heq := w2_wordAt_congr_of_heapAgrees hfp.1
    (r := ⟨D.slots.block, D.slots.off + 4 * j, 4⟩) hout
  unfold w2SlotWord
  rw [w2_wordAt_region m1 ⟨D.slots.block, D.slots.off + 4 * j, 4⟩,
    w2_wordAt_region m ⟨D.slots.block, D.slots.off + 4 * j, 4⟩]
  exact heq.symm

private theorem w2_ctlWord_slot_store {m m1 : Mem} {D : W2Placement}
    {cap : Nat} {i : Nat} {z : Int} {offc : Nat}
    (hshape : w2Shape cap D)
    (hst : m.store .u32 D.slots.block (D.slots.off + 4 * i) (.int z) = .ok m1)
    (hi : i < cap) (hoffc : offc + 4 ≤ 8) :
    w2WordAt m1 D.ctrl.block (D.ctrl.off + offc) =
      w2WordAt m D.ctrl.block (D.ctrl.off + offc) := by
  have hfp : WithinFootprint m m1 D.slots.footprint := by
    apply w2_store_within_slots hshape hst
    · exact Nat.le_add_right _ _
    · have hi1 : i + 1 ≤ cap := Nat.succ_le_of_lt hi
      have h4 : 4 * i + 4 ≤ 4 * cap := by
        have h := Nat.mul_le_mul_left 4 hi1
        rwa [Nat.mul_add, Nat.mul_one] at h
      have h2 := Nat.add_le_add_left h4 D.slots.off
      simpa [Nat.add_assoc] using h2
  have hdisjSC : D.slots.Disjoint D.ctrl := hshape.2.2.2.2.2.2.1
  have hout : ∀ b, b < 4 →
      Loc.mk D.ctrl.block (D.ctrl.off + offc + b) ∉ D.slots.footprint := by
    intro b hb hmemS
    have hctrlmem : Loc.mk D.ctrl.block (D.ctrl.off + offc + b) ∈
        D.ctrl.footprint := by
      apply w2_loc_mem_region (r := D.ctrl) rfl
      · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      · rw [hshape.2.2.1]
        have hoffc4 : offc ≤ 4 := by omega
        have hb3 : b ≤ 3 := Nat.le_of_lt_succ hb
        have hoffb : offc + b < 8 :=
          Nat.lt_of_le_of_lt (Nat.add_le_add hoffc4 hb3) (by decide : 4 + 3 < 8)
        have h' : D.ctrl.off + (offc + b) < D.ctrl.off + 8 :=
          Nat.add_lt_add_left hoffb D.ctrl.off
        simpa [Nat.add_assoc] using h'
    exact hdisjSC _ hmemS hctrlmem
  have heq := w2_wordAt_congr_of_heapAgrees hfp.1
    (r := ⟨D.ctrl.block, D.ctrl.off + offc, 4⟩) hout
  rw [w2_wordAt_region m1 ⟨D.ctrl.block, D.ctrl.off + offc, 4⟩,
    w2_wordAt_region m ⟨D.ctrl.block, D.ctrl.off + offc, 4⟩]
  exact heq.symm

private theorem w2_ctlHead_slot_store {m m1 : Mem} {D : W2Placement}
    {cap : Nat} {i : Nat} {z : Int}
    (hshape : w2Shape cap D)
    (hst : m.store .u32 D.slots.block (D.slots.off + 4 * i) (.int z) = .ok m1)
    (hi : i < cap) :
    w2CtlHead m1 D = w2CtlHead m D := by
  unfold w2CtlHead
  exact w2_ctlWord_slot_store hshape hst hi (by decide : 0 + 4 ≤ 8)

private theorem w2_wordAt_ctrl_store_other {m m1 : Mem} {D : W2Placement}
    {cap : Nat} {offc : Nat} {z : Int} {b : Block} {o : Offset}
    (hshape : w2Shape cap D)
    (hst : m.store .u32 D.ctrl.block (D.ctrl.off + offc) (.int z) = .ok m1)
    (hoffc : offc + 4 ≤ 8)
    (hout : ∀ i, i < 4 → Loc.mk b (o + i) ∉ D.ctrl.footprint) :
    w2WordAt m1 b o = w2WordAt m b o := by
  have hfp : WithinFootprint m m1 D.ctrl.footprint := by
    apply w2_store_within_ctrl hshape hst
    · exact Nat.le_add_right _ _
    · simpa [Nat.add_assoc] using Nat.add_le_add_left hoffc D.ctrl.off
  have heq := w2_wordAt_congr_of_heapAgrees hfp.1 (r := ⟨b, o, 4⟩) hout
  rw [w2_wordAt_region m1 ⟨b, o, 4⟩, w2_wordAt_region m ⟨b, o, 4⟩]
  exact heq.symm

private theorem w2_wordAt_tmp_ctrl_store {m m1 : Mem} {D : W2Placement}
    {cap : Nat} {offc : Nat} {z : Int}
    (hshape : w2Shape cap D)
    (hst : m.store .u32 D.ctrl.block (D.ctrl.off + offc) (.int z) = .ok m1)
    (hoffc : offc + 4 ≤ 8) :
    w2WordAt m1 D.tmp.block D.tmp.off = w2WordAt m D.tmp.block D.tmp.off := by
  have hout : ∀ i, i < 4 →
      Loc.mk D.tmp.block (D.tmp.off + i) ∉ D.ctrl.footprint := by
    intro i hi hmemC
    have hlTmp : Loc.mk D.tmp.block (D.tmp.off + i) ∈ D.tmp.footprint := by
      apply w2_loc_mem_region (r := D.tmp) rfl (Nat.le_add_right _ _)
      rw [hshape.2.2.2.2.1]
      exact Nat.add_lt_add_left hi _
    exact hshape.2.2.2.2.2.2.2.2 _ hmemC hlTmp
  exact w2_wordAt_ctrl_store_other hshape hst hoffc hout

private theorem w2_wordAt_tmp_store_other {m mT : Mem} {D : W2Placement}
    {cap : Nat} {z : Int} {b : Block} {o : Offset}
    (hshape : w2Shape cap D)
    (hst : m.store .u32 D.tmp.block D.tmp.off (.int z) = .ok mT)
    (hout : ∀ i, i < 4 → Loc.mk b (o + i) ∉ D.tmp.footprint) :
    w2WordAt mT b o = w2WordAt m b o := by
  have hfpTmp : WithinFootprint m mT D.tmp.footprint := by
    apply w2_store_within_tmp hshape hst (Nat.le_refl _)
    exact Nat.le_refl _
  have heq := w2_wordAt_congr_of_heapAgrees hfpTmp.1 (r := ⟨b, o, 4⟩) hout
  rw [w2_wordAt_region mT ⟨b, o, 4⟩, w2_wordAt_region m ⟨b, o, 4⟩]
  exact heq.symm

private theorem w2_slotWord_tmp_store {m mT : Mem} {D : W2Placement}
    {cap : Nat} {z : Int} {j : Nat}
    (hshape : w2Shape cap D)
    (hst : m.store .u32 D.tmp.block D.tmp.off (.int z) = .ok mT)
    (hj : j < cap) :
    w2SlotWord mT D j = w2SlotWord m D j := by
  have hout : ∀ i, i < 4 →
      Loc.mk D.slots.block (D.slots.off + 4 * j + i) ∉ D.tmp.footprint := by
    intro i hi hmemTmp
    have hlSlots : Loc.mk D.slots.block (D.slots.off + 4 * j + i) ∈
        D.slots.footprint := by
      apply w2_loc_mem_region (r := D.slots) rfl
      · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      · rw [hshape.1]
        have hjcap : j + 1 ≤ cap := Nat.succ_le_of_lt hj
        have h4 : 4 * j + 4 ≤ 4 * cap := by
          have h := Nat.mul_le_mul_left 4 hjcap
          rwa [Nat.mul_add, Nat.mul_one] at h
        have h1 : 4 * j + i < 4 * j + 4 := Nat.add_lt_add_left hi (4 * j)
        have hbound : 4 * j + i < 4 * cap := Nat.lt_of_lt_of_le h1 h4
        simpa [Nat.add_assoc] using Nat.add_lt_add_left hbound D.slots.off
    have hdisjST : D.slots.Disjoint D.tmp := hshape.2.2.2.2.2.2.2.1
    exact hdisjST _ hlSlots hmemTmp
  unfold w2SlotWord
  exact w2_wordAt_tmp_store_other hshape hst hout

private theorem ring_getD_lt {q : List Nat} {stale k : Nat}
    (hb : ∀ x ∈ q, x < 2 ^ 32) (hs : stale < 2 ^ 32) :
    q.getD k stale < 2 ^ 32 := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : q[k]? with
  | none => simp [hk, hs]
  | some x =>
    have hxmem : x ∈ q := by
      rw [List.mem_iff_getElem?]
      exact ⟨k, hk⟩
    simp [hk, hb x hxmem]

private theorem ring_slot_cycle {head j : Nat} (hhead : head < 3) (hj : j < 3) :
    (((head + j) % 3) + 3 - head) % 3 = j := by
  have hh : head = 0 ∨ head = 1 ∨ head = 2 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hh with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;> decide

private def ringPopDeclHead : SStmt :=
  SStmt.decl "head" STy.u32
    (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 0 STy.int) STy.u32)

private def ringPopDeclCount : SStmt :=
  SStmt.decl "count" STy.u32
    (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32)

private def ringPopDeclV : SStmt :=
  SStmt.decl "v" STy.u32 (SExpr.num 0 STy.int)

private def ringPopIteCap : SStmt :=
  SStmt.ite
    (SExpr.cmp SCmpOp.eq (SExpr.var "cap" STy.u32) (SExpr.num 0 STy.int))
    (SStmt.ret (some (SExpr.num 3 STy.int))) SStmt.skip

private def ringPopIteCount : SStmt :=
  SStmt.ite
    (SExpr.cmp SCmpOp.eq (SExpr.var "count" STy.u32)
      (SExpr.num 0 STy.int))
    (SStmt.ret (some (SExpr.num 2 STy.int))) SStmt.skip

private def ringPopAssignV : SStmt :=
  SStmt.assign (SLValue.var "v" STy.u32)
    (SExpr.index (SExpr.var "slots" (STy.ptr STy.u32))
      (SExpr.var "head" STy.u32) STy.u32)

private def ringPopAssignOut : SStmt :=
  SStmt.assign
    (SLValue.index (SExpr.var "out" (STy.ptr STy.u32))
      (SExpr.num 0 STy.int) STy.u32)
    (SExpr.var "v" STy.u32)

private def ringPopAssignHead : SStmt :=
  SStmt.assign
    (SLValue.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 0 STy.int) STy.u32)
    (SExpr.arith SArithOp.mod
      (SExpr.arith SArithOp.add (SExpr.var "head" STy.u32)
        (SExpr.num 1 STy.int) STy.u32)
      (SExpr.var "cap" STy.u32) STy.u32)

private def ringPopAssignCount : SStmt :=
  SStmt.assign
    (SLValue.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32)
    (SExpr.arith SArithOp.sub (SExpr.var "count" STy.u32)
      (SExpr.num 1 STy.int) STy.u32)

private def ringPopRet0 : SStmt :=
  SStmt.ret (some (SExpr.num 0 STy.int))

private def ringPushDeclHead : SStmt :=
  SStmt.decl "head" STy.u32
    (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 0 STy.int) STy.u32)

private def ringPushDeclCount : SStmt :=
  SStmt.decl "count" STy.u32
    (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32)

private def ringPushDeclIdx : SStmt :=
  SStmt.decl "idx" STy.u32 (SExpr.num 0 STy.int)

private def ringPushIteCap : SStmt :=
  SStmt.ite
    (SExpr.cmp SCmpOp.eq (SExpr.var "cap" STy.u32) (SExpr.num 0 STy.int))
    (SStmt.ret (some (SExpr.num 3 STy.int))) SStmt.skip

private def ringPushIteFull : SStmt :=
  SStmt.ite
    (SExpr.cmp SCmpOp.ge (SExpr.var "count" STy.u32)
      (SExpr.var "cap" STy.u32))
    (SStmt.ret (some (SExpr.num 1 STy.int))) SStmt.skip

private def ringPushAssignIdx : SStmt :=
  SStmt.assign (SLValue.var "idx" STy.u32)
    (SExpr.arith SArithOp.mod
      (SExpr.arith SArithOp.add (SExpr.var "head" STy.u32)
        (SExpr.var "count" STy.u32) STy.u32)
      (SExpr.var "cap" STy.u32) STy.u32)

private def ringPushAssignSlots : SStmt :=
  SStmt.assign
    (SLValue.index (SExpr.var "slots" (STy.ptr STy.u32))
      (SExpr.var "idx" STy.u32) STy.u32)
    (SExpr.var "v" STy.u32)

private def ringPushAssignCtrl : SStmt :=
  SStmt.assign
    (SLValue.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32)
    (SExpr.arith SArithOp.add (SExpr.var "count" STy.u32)
      (SExpr.num 1 STy.int) STy.u32)

private def ringPushRet0 : SStmt :=
  SStmt.ret (some (SExpr.num 0 STy.int))

private def ringPopRest7 : SStmt :=
  SStmt.seq ringPopAssignCount ringPopRet0

private def ringPopRest6 : SStmt :=
  SStmt.seq ringPopAssignHead ringPopRest7

private def ringPopRest5 : SStmt :=
  SStmt.seq ringPopAssignOut ringPopRest6

private def ringPopRest4 : SStmt :=
  SStmt.seq ringPopAssignV ringPopRest5

private def ringPopRest3 : SStmt :=
  SStmt.seq ringPopIteCount ringPopRest4

private def ringPopRest2 : SStmt :=
  SStmt.seq ringPopIteCap ringPopRest3

private def ringPopRest1 : SStmt :=
  SStmt.seq ringPopDeclV ringPopRest2

private def ringPopRest0 : SStmt :=
  SStmt.seq ringPopDeclCount ringPopRest1

private def ringPushRest6 : SStmt :=
  SStmt.seq ringPushAssignCtrl ringPushRet0

private def ringPushRest5 : SStmt :=
  SStmt.seq ringPushAssignSlots ringPushRest6

private def ringPushRest4 : SStmt :=
  SStmt.seq ringPushAssignIdx ringPushRest5

private def ringPushRest3 : SStmt :=
  SStmt.seq ringPushIteFull ringPushRest4

private def ringPushRest2 : SStmt :=
  SStmt.seq ringPushIteCap ringPushRest3

private def ringPushRest1 : SStmt :=
  SStmt.seq ringPushDeclIdx ringPushRest2

private def ringPushRest0 : SStmt :=
  SStmt.seq ringPushDeclCount ringPushRest1

/-! ## Ring helper and public wrapper bodies -/

def ringFifoInitBody : SStmt :=
  SStmt.seq
    (SStmt.ite
      (SExpr.cmp SCmpOp.eq (SExpr.var "cap" STy.u32) (SExpr.num 0 STy.int))
      (SStmt.ret (some (SExpr.num 3 STy.int))) SStmt.skip)
    (SStmt.seq
      (SStmt.assign
        (SLValue.index (SExpr.var "ctrl" (STy.ptr STy.u32))
          (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num 0 STy.int))
      (SStmt.seq
        (SStmt.assign
          (SLValue.index (SExpr.var "ctrl" (STy.ptr STy.u32))
            (SExpr.num 1 STy.int) STy.u32)
          (SExpr.num 0 STy.int))
        (SStmt.ret (some (SExpr.num 0 STy.int)))))

def ringFifoSizeBody : SStmt :=
  SStmt.ret (some (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
    (SExpr.num 1 STy.int) STy.u32))

def ringFifoPushBody : SStmt :=
  SStmt.seq
    (SStmt.decl "head" STy.u32
      (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32))
    (SStmt.seq
      (SStmt.decl "count" STy.u32
        (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
          (SExpr.num 1 STy.int) STy.u32))
      (SStmt.seq
        (SStmt.decl "idx" STy.u32 (SExpr.num 0 STy.int))
        (SStmt.seq
          (SStmt.ite
            (SExpr.cmp SCmpOp.eq (SExpr.var "cap" STy.u32)
              (SExpr.num 0 STy.int))
            (SStmt.ret (some (SExpr.num 3 STy.int))) SStmt.skip)
          (SStmt.seq
            (SStmt.ite
              (SExpr.cmp SCmpOp.ge (SExpr.var "count" STy.u32)
                (SExpr.var "cap" STy.u32))
              (SStmt.ret (some (SExpr.num 1 STy.int))) SStmt.skip)
            (SStmt.seq
              (SStmt.assign (SLValue.var "idx" STy.u32)
                (SExpr.arith SArithOp.mod
                  (SExpr.arith SArithOp.add (SExpr.var "head" STy.u32)
                    (SExpr.var "count" STy.u32) STy.u32)
                  (SExpr.var "cap" STy.u32) STy.u32))
              (SStmt.seq
                (SStmt.assign
                  (SLValue.index (SExpr.var "slots" (STy.ptr STy.u32))
                    (SExpr.var "idx" STy.u32) STy.u32)
                  (SExpr.var "v" STy.u32))
                (SStmt.seq
                  (SStmt.assign
                    (SLValue.index (SExpr.var "ctrl" (STy.ptr STy.u32))
                      (SExpr.num 1 STy.int) STy.u32)
                    (SExpr.arith SArithOp.add (SExpr.var "count" STy.u32)
                      (SExpr.num 1 STy.int) STy.u32))
                  (SStmt.ret (some (SExpr.num 0 STy.int))))))))))

def ringFifoPopBody : SStmt :=
  SStmt.seq
    (SStmt.decl "head" STy.u32
      (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32))
    (SStmt.seq
      (SStmt.decl "count" STy.u32
        (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
          (SExpr.num 1 STy.int) STy.u32))
      (SStmt.seq
        (SStmt.decl "v" STy.u32 (SExpr.num 0 STy.int))
        (SStmt.seq
          (SStmt.ite
            (SExpr.cmp SCmpOp.eq (SExpr.var "cap" STy.u32)
              (SExpr.num 0 STy.int))
            (SStmt.ret (some (SExpr.num 3 STy.int))) SStmt.skip)
          (SStmt.seq
            (SStmt.ite
              (SExpr.cmp SCmpOp.eq (SExpr.var "count" STy.u32)
                (SExpr.num 0 STy.int))
              (SStmt.ret (some (SExpr.num 2 STy.int))) SStmt.skip)
            (SStmt.seq
              (SStmt.assign (SLValue.var "v" STy.u32)
                (SExpr.index (SExpr.var "slots" (STy.ptr STy.u32))
                  (SExpr.var "head" STy.u32) STy.u32))
              (SStmt.seq
                (SStmt.assign
                  (SLValue.index (SExpr.var "out" (STy.ptr STy.u32))
                    (SExpr.num 0 STy.int) STy.u32)
                  (SExpr.var "v" STy.u32))
                (SStmt.seq
                  (SStmt.assign
                    (SLValue.index (SExpr.var "ctrl" (STy.ptr STy.u32))
                      (SExpr.num 0 STy.int) STy.u32)
                    (SExpr.arith SArithOp.mod
                      (SExpr.arith SArithOp.add (SExpr.var "head" STy.u32)
                        (SExpr.num 1 STy.int) STy.u32)
                      (SExpr.var "cap" STy.u32) STy.u32))
                  (SStmt.seq
                    (SStmt.assign
                      (SLValue.index (SExpr.var "ctrl" (STy.ptr STy.u32))
                        (SExpr.num 1 STy.int) STy.u32)
                      (SExpr.arith SArithOp.sub (SExpr.var "count" STy.u32)
                        (SExpr.num 1 STy.int) STy.u32))
                    (SStmt.ret (some (SExpr.num 0 STy.int)))
                  )
                )
              )
            )
          )
        )
      )
    )

def ringPublicInitBody : SStmt :=
  SStmt.seq
    (SStmt.decl "r" STy.u32 (SExpr.num 0 STy.int))
    (SStmt.seq
      (SStmt.call "ring_fifo_init"
        [SExpr.var "ctrl" (STy.ptr STy.u32), SExpr.var "cap" STy.u32]
        (some ("r", STy.u32)))
      (SStmt.ret (some (SExpr.var "r" STy.u32))))

def ringPublicSizeBody : SStmt :=
  SStmt.seq
    (SStmt.decl "r" STy.u32 (SExpr.num 0 STy.int))
    (SStmt.seq
      (SStmt.call "ring_fifo_size"
        [SExpr.var "ctrl" (STy.ptr STy.u32)]
        (some ("r", STy.u32)))
      (SStmt.ret (some (SExpr.var "r" STy.u32))))

def ringPublicPushBody : SStmt :=
  SStmt.seq
    (SStmt.decl "r" STy.u32 (SExpr.num 0 STy.int))
    (SStmt.seq
      (SStmt.call "ring_fifo_push"
        [SExpr.var "slots" (STy.ptr STy.u32), SExpr.var "ctrl" (STy.ptr STy.u32),
         SExpr.var "cap" STy.u32, SExpr.var "v" STy.u32]
        (some ("r", STy.u32)))
      (SStmt.ret (some (SExpr.var "r" STy.u32))))

def ringPublicPopBody : SStmt :=
  SStmt.seq
    (SStmt.decl "r" STy.u32 (SExpr.num 0 STy.int))
    (SStmt.seq
      (SStmt.call "ring_fifo_pop"
        [SExpr.var "slots" (STy.ptr STy.u32), SExpr.var "ctrl" (STy.ptr STy.u32),
         SExpr.var "cap" STy.u32, SExpr.var "out" (STy.ptr STy.u32)]
        (some ("r", STy.u32)))
      (SStmt.ret (some (SExpr.var "r" STy.u32))))

/-! ## Ring function terms -/

def ringFifoInitFunc : SFunc :=
  { name := "ring_fifo_init", ret := STy.u32,
    params := [("ctrl", .ptr .u32), ("cap", .u32)], body := ringFifoInitBody }

def ringFifoSizeFunc : SFunc :=
  { name := "ring_fifo_size", ret := STy.u32,
    params := [("ctrl", .ptr .u32)], body := ringFifoSizeBody }

def ringFifoPushFunc : SFunc :=
  { name := "ring_fifo_push", ret := STy.u32,
    params := [("slots", .ptr .u32), ("ctrl", .ptr .u32), ("cap", .u32),
      ("v", .u32)], body := ringFifoPushBody }

def ringFifoPopFunc : SFunc :=
  { name := "ring_fifo_pop", ret := STy.u32,
    params := [("slots", .ptr .u32), ("ctrl", .ptr .u32), ("cap", .u32),
      ("out", .ptr .u32)], body := ringFifoPopBody }

def ringPublicInitFunc : SFunc :=
  { name := "fifo_init", ret := STy.u32, params := w2InitParams,
    body := ringPublicInitBody }

def ringPublicSizeFunc : SFunc :=
  { name := "fifo_size", ret := STy.u32, params := w2SizeParams,
    body := ringPublicSizeBody }

def ringPublicPushFunc : SFunc :=
  { name := "fifo_push", ret := STy.u32, params := w2PushParams,
    body := ringPublicPushBody }

def ringPublicPopFunc : SFunc :=
  { name := "fifo_pop", ret := STy.u32, params := w2PopParams,
    body := ringPublicPopBody }

private theorem ringPopBody_decomp :
    ringFifoPopBody = SStmt.seq ringPopDeclHead ringPopRest0 := rfl

private theorem ringPushBody_decomp :
    ringFifoPushBody = SStmt.seq ringPushDeclHead ringPushRest0 := rfl

/-! ## Lookup and body pins -/

theorem w2Ring_ring_init_lookup :
    w2RingProg.lookup "ring_fifo_init" = some ringFifoInitFunc := by rfl

theorem w2Ring_ring_size_lookup :
    w2RingProg.lookup "ring_fifo_size" = some ringFifoSizeFunc := by rfl

theorem w2Ring_ring_push_lookup :
    w2RingProg.lookup "ring_fifo_push" = some ringFifoPushFunc := by rfl

theorem w2Ring_ring_pop_lookup :
    w2RingProg.lookup "ring_fifo_pop" = some ringFifoPopFunc := by rfl

theorem w2Ring_fifo_init_lookup :
    w2RingProg.lookup "fifo_init" = some ringPublicInitFunc := by rfl

theorem w2Ring_fifo_size_lookup :
    w2RingProg.lookup "fifo_size" = some ringPublicSizeFunc := by rfl

theorem w2Ring_fifo_push_lookup :
    w2RingProg.lookup "fifo_push" = some ringPublicPushFunc := by rfl

theorem w2Ring_fifo_pop_lookup :
    w2RingProg.lookup "fifo_pop" = some ringPublicPopFunc := by rfl

theorem ring_fifo_init_body :
    bodyOf w2RingProg "ring_fifo_init" = ringFifoInitBody := by rfl

theorem ring_fifo_size_body :
    bodyOf w2RingProg "ring_fifo_size" = ringFifoSizeBody := by rfl

theorem ring_fifo_push_body :
    bodyOf w2RingProg "ring_fifo_push" = ringFifoPushBody := by rfl

theorem ring_fifo_pop_body :
    bodyOf w2RingProg "ring_fifo_pop" = ringFifoPopBody := by rfl

theorem ring_fifo_init_wrapper_body :
    bodyOf w2RingProg "fifo_init" = ringPublicInitBody := by rfl

theorem ring_fifo_size_wrapper_body :
    bodyOf w2RingProg "fifo_size" = ringPublicSizeBody := by rfl

theorem ring_fifo_push_wrapper_body :
    bodyOf w2RingProg "fifo_push" = ringPublicPushBody := by rfl

theorem ring_fifo_pop_wrapper_body :
    bodyOf w2RingProg "fifo_pop" = ringPublicPopBody := by rfl

/-! ## Ring representation predicate and layout laws -/

def ringFifoRepAt (D : W2Placement) (cap : Nat) (head : Nat)
    (q : List Nat) (m : Mem) : Prop :=
  D.WellFormed cap ∧ D.toPlacement.Valid m ∧ q.length ≤ cap ∧ head < cap ∧
  w2CtlHead m D = some head ∧ w2CtlCount m D = some q.length ∧
  (∀ j (hj : j < q.length),
    w2SlotWord m D (FifoLayout.slotIndex .ring head j cap) =
      some (q.get ⟨j, hj⟩))

def ringFifoRep (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem) : Prop :=
  ∃ head : Nat, ringFifoRepAt D cap head q m

theorem ringFifoRep_shape {D : W2Placement} {cap : Nat} {q : List Nat} {m : Mem}
    (h : ringFifoRep D cap q m) :
    D.WellFormed cap ∧ D.toPlacement.Valid m ∧ q.length ≤ cap := by
  rcases h with ⟨head, hAt⟩
  exact ⟨hAt.1, hAt.2.1, hAt.2.2.1⟩

theorem ringFifoRep_head {D : W2Placement} {cap : Nat} {q : List Nat} {m : Mem}
    (h : ringFifoRep D cap q m) :
    ∃ head : Nat, head < cap ∧ w2CtlHead m D = some head ∧
      w2CtlCount m D = some q.length ∧
      (∀ j (hj : j < q.length),
        w2SlotWord m D (FifoLayout.slotIndex .ring head j cap) =
          some (q.get ⟨j, hj⟩)) := by
  rcases h with ⟨head, hAt⟩
  exact ⟨head, hAt.2.2.2.1, hAt.2.2.2.2.1, hAt.2.2.2.2.2.1,
    hAt.2.2.2.2.2.2⟩

theorem ring_slotIndex_injective {head cap j₁ j₂ : Nat}
    (hcap : 0 < cap) (hhead : head < cap)
    (h₁ : j₁ < cap) (h₂ : j₂ < cap)
    (heq : FifoLayout.slotIndex .ring head j₁ cap =
      FifoLayout.slotIndex .ring head j₂ cap) : j₁ = j₂ := by
  simp only [FifoLayout.slotIndex] at heq
  have hlt₁ : head + j₁ < 2 * cap := by omega
  have hlt₂ : head + j₂ < 2 * cap := by omega
  rw [w2_mod_eq_of_lt_two hcap hlt₁, w2_mod_eq_of_lt_two hcap hlt₂] at heq
  by_cases h1 : head + j₁ < cap <;> by_cases h2 : head + j₂ < cap <;>
    simp [h1, h2] at heq <;> omega

theorem ring_slotIndex_succ (head j cap : Nat) (hcap : 0 < cap) :
    FifoLayout.slotIndex .ring ((head + 1) % cap) j cap =
      FifoLayout.slotIndex .ring head (j + 1) cap := by
  simp only [FifoLayout.slotIndex]
  rw [Nat.mod_add_mod (head + 1) cap j]
  have harg : head + 1 + j = head + (j + 1) := by omega
  rw [harg]

theorem ringFifoRepAt_slotIndex_lt {D : W2Placement} {cap head : Nat}
    {q : List Nat} {m : Mem} (h : ringFifoRepAt D cap head q m)
    {j : Nat} (hj : j < q.length) :
    FifoLayout.slotIndex .ring head j cap < cap := by
  exact Compare.ring_slotIndex_lt head j cap h.1.1

theorem ringFifoRepAt_slotIndex_injective {D : W2Placement} {cap head : Nat}
    {q : List Nat} {m : Mem} (h : ringFifoRepAt D cap head q m)
    {j₁ j₂ : Nat} (h₁ : j₁ < q.length) (h₂ : j₂ < q.length)
    (heq : FifoLayout.slotIndex .ring head j₁ cap =
      FifoLayout.slotIndex .ring head j₂ cap) : j₁ = j₂ := by
  have hcap : 0 < cap := h.1.1
  have hhead : head < cap := h.2.2.2.1
  have hlen : q.length ≤ cap := h.2.2.1
  exact ring_slotIndex_injective hcap hhead (Nat.lt_of_lt_of_le h₁ hlen)
    (Nat.lt_of_lt_of_le h₂ hlen) heq

theorem ringFifoRepAt_tail_lt {D : W2Placement} {cap head : Nat}
    {q : List Nat} {m : Mem} (h : ringFifoRepAt D cap head q m)
    (hlen : q.length < cap) :
    FifoLayout.slotIndex .ring head q.length cap < cap := by
  exact Compare.ring_slotIndex_lt head q.length cap h.1.1

theorem ringFifoRepAt_tail_unoccupied {D : W2Placement} {cap head : Nat}
    {q : List Nat} {m : Mem} (h : ringFifoRepAt D cap head q m)
    (hlen : q.length < cap) {j : Nat} (hj : j < q.length) :
    FifoLayout.slotIndex .ring head q.length cap ≠
      FifoLayout.slotIndex .ring head j cap := by
  intro heq
  have hcap : 0 < cap := h.1.1
  have hhead : head < cap := h.2.2.2.1
  have hlenq : q.length ≤ cap := h.2.2.1
  have hinj := ring_slotIndex_injective hcap hhead hlen
    (Nat.lt_of_lt_of_le hj hlenq) heq
  omega

theorem ringFifoRepAt_push_layout {D : W2Placement} {cap head : Nat}
    {q : List Nat} {m m' : Mem} {v : Nat}
    (h : ringFifoRepAt D cap head q m) (hlen : q.length < cap)
    (hvalid : D.toPlacement.Valid m')
    (hhead : w2CtlHead m' D = some head)
    (hcount : w2CtlCount m' D = some (q.length + 1))
    (hslots : ∀ j (hj : j < q.length),
      w2SlotWord m' D (FifoLayout.slotIndex .ring head j cap) =
        w2SlotWord m D (FifoLayout.slotIndex .ring head j cap))
    (htail : w2SlotWord m' D (FifoLayout.slotIndex .ring head q.length cap) = some v) :
    ringFifoRepAt D cap head (q ++ [v]) m' := by
  rcases h with ⟨hWF, hvOld, hlenq, hheadLt, hheadOld, hcountOld, hslotsOld⟩
  refine ⟨hWF, hvalid, ?_, hheadLt, hhead, ?_, ?_⟩
  · rw [List.length_append]
    simp
    omega
  · rw [List.length_append]
    simpa using hcount
  · intro j hj
    have hjlen : j < q.length + 1 := by
      rw [List.length_append] at hj
      simpa using hj
    by_cases hjlt : j < q.length
    · have h1 := hslotsOld j hjlt
      have h2 := hslots j hjlt
      have hget : (q ++ [v]).get ⟨j, hj⟩ = q.get ⟨j, hjlt⟩ := by
        rw [List.get_eq_getElem, List.get_eq_getElem]
        exact List.getElem_append_left hjlt
      rw [h2, h1, hget]
    · have hjeq : j = q.length := by omega
      subst j
      have hget : (q ++ [v]).get ⟨q.length, hj⟩ = v := by
        rw [List.get_eq_getElem]
        simp [List.getElem_append_right (h₁ := Nat.le_refl q.length)]
      rw [hget]
      exact htail

theorem ringFifoRepAt_pop_layout {D : W2Placement} {cap head : Nat}
    {v : Nat} {rest : List Nat} {m m' : Mem}
    (h : ringFifoRepAt D cap head (v :: rest) m)
    (hvalid : D.toPlacement.Valid m')
    (hhead : w2CtlHead m' D = some ((head + 1) % cap))
    (hcount : w2CtlCount m' D = some rest.length)
    (hslots : ∀ j, j < rest.length →
      w2SlotWord m' D
          (FifoLayout.slotIndex .ring ((head + 1) % cap) j cap) =
        w2SlotWord m D (FifoLayout.slotIndex .ring head (j + 1) cap)) :
    ringFifoRepAt D cap ((head + 1) % cap) rest m' := by
  rcases h with ⟨hWF, hvOld, hlenq, hheadLt, hheadOld, hcountOld, hslotsOld⟩
  have hcap : 0 < cap := hWF.1
  have hheadNext : (head + 1) % cap < cap := Compare.ring_next_lt head cap hcap
  have hlenRest : rest.length ≤ cap := by
    have hq : (v :: rest).length ≤ cap := hlenq
    simp at hq
    omega
  refine ⟨hWF, hvalid, hlenRest, hheadNext, hhead, hcount, ?_⟩
  intro j hj
  have hjq : j + 1 < (v :: rest).length := by
    simp
    omega
  have hs := hslotsOld (j + 1) hjq
  have hget : (v :: rest).get ⟨j + 1, hjq⟩ = rest.get ⟨j, hj⟩ := by
    rw [List.get_eq_getElem, List.get_eq_getElem]
    rfl
  rw [hslots j hj, hs, hget]

theorem ringFifoRepAt_stale_irrelevant {D : W2Placement} {cap head : Nat}
    {q : List Nat} {m m' : Mem} (h : ringFifoRepAt D cap head q m)
    (hvalid : D.toPlacement.Valid m')
    (hhead : w2CtlHead m' D = some head)
    (hcount : w2CtlCount m' D = some q.length)
    (hslots : ∀ j (hj : j < q.length),
      w2SlotWord m' D (FifoLayout.slotIndex .ring head j cap) =
        w2SlotWord m D (FifoLayout.slotIndex .ring head j cap)) :
    ringFifoRepAt D cap head q m' := by
  rcases h with ⟨hWF, hvOld, hlenq, hheadLt, hheadOld, hcountOld, hslotsOld⟩
  refine ⟨hWF, hvalid, hlenq, hheadLt, hhead, hcount, ?_⟩
  intro j hj
  rw [hslots j hj]
  exact hslotsOld j hj

theorem ringFifoRepAt_frame {D : W2Placement} {cap head : Nat}
    {q : List Nat} {m m' : Mem} {F : Footprint}
    (h : ringFifoRepAt D cap head q m) (hFp : WithinFootprint m m' F)
    (hdisj : F.Disjoint (w2DataFootprint D)) :
    ringFifoRepAt D cap head q m' := by
  rcases h with ⟨hWF, hvOld, hlenq, hheadLt, hhead, hcount, hslots⟩
  have hshape : w2Shape cap D := hWF.2.2
  have hslotsLen : D.slots.len = 4 * cap := hshape.1
  have hctrlLen : D.ctrl.len = 8 := hshape.2.2.1
  refine ⟨hWF, ?_, hlenq, hheadLt, ?_, ?_, ?_⟩
  · exact w2_valid_of_blockAgree hFp.1.2.2 hvOld
  · have hout : ∀ i, i < 4 →
        Loc.mk D.ctrl.block (D.ctrl.off + i) ∉ F := by
      intro i hi hF
      have hl : Loc.mk D.ctrl.block (D.ctrl.off + i) ∈ D.ctrl.footprint := by
        unfold Region.footprint
        rw [Footprint.mem_range_iff]
        refine ⟨rfl, Nat.le_add_right _ _, ?_⟩
        rw [hctrlLen]
        exact Nat.add_lt_add_left (Nat.lt_trans hi (by decide : 4 < 8)) _
      exact hdisj _ hF (w2_ctrl_subset_data D _ hl)
    have heq := w2_wordAt_congr_of_heapAgrees (m := m) (m' := m')
      (fp := F) (r := ⟨D.ctrl.block, D.ctrl.off, 4⟩) hFp.1 hout
    have hhead' : w2WordAt m D.ctrl.block D.ctrl.off = some head := hhead
    unfold w2CtlHead
    change wordAt m' ⟨D.ctrl.block, D.ctrl.off, 4⟩ = some head
    rw [← heq]
    exact hhead'
  · have hout : ∀ i, i < 4 →
        Loc.mk D.ctrl.block (D.ctrl.off + 4 + i) ∉ F := by
      intro i hi hF
      have hl : Loc.mk D.ctrl.block (D.ctrl.off + 4 + i) ∈ D.ctrl.footprint := by
        unfold Region.footprint
        rw [Footprint.mem_range_iff]
        refine ⟨rfl, ?_, ?_⟩
        · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        · rw [hctrlLen]
          have hin : 4 + i < 8 := Nat.add_lt_add_left hi 4
          simpa [Nat.add_assoc] using Nat.add_lt_add_left hin D.ctrl.off
      exact hdisj _ hF (w2_ctrl_subset_data D _ hl)
    have heq := w2_wordAt_congr_of_heapAgrees (m := m) (m' := m')
      (fp := F) (r := ⟨D.ctrl.block, D.ctrl.off + 4, 4⟩) hFp.1 hout
    have hcount' : w2WordAt m D.ctrl.block (D.ctrl.off + 4) = some q.length := hcount
    unfold w2CtlCount
    change wordAt m' ⟨D.ctrl.block, D.ctrl.off + 4, 4⟩ = some q.length
    rw [← heq]
    exact hcount'
  · intro j hj
    have hidxlt : FifoLayout.slotIndex .ring head j cap < cap :=
      Compare.ring_slotIndex_lt head j cap hWF.1
    have hout : ∀ i, i < 4 →
        Loc.mk D.slots.block (D.slots.off + 4 *
            (FifoLayout.slotIndex .ring head j cap) + i) ∉ F := by
      intro i hi hF
      have hl : Loc.mk D.slots.block (D.slots.off + 4 *
          (FifoLayout.slotIndex .ring head j cap) + i) ∈ D.slots.footprint := by
        unfold Region.footprint
        rw [Footprint.mem_range_iff]
        refine ⟨rfl, ?_, ?_⟩
        · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        · rw [hslotsLen]
          have hj1 : FifoLayout.slotIndex .ring head j cap + 1 ≤ cap :=
            Nat.succ_le_of_lt hidxlt
          have h1 : 4 * (FifoLayout.slotIndex .ring head j cap) + 4 ≤ 4 * cap := by
            have h := Nat.mul_le_mul_left 4 hj1
            rw [Nat.mul_add, Nat.mul_one] at h
            exact h
          have hbound : 4 * (FifoLayout.slotIndex .ring head j cap) + i < 4 * cap := by
            have hin : 4 * (FifoLayout.slotIndex .ring head j cap) + i <
                4 * (FifoLayout.slotIndex .ring head j cap) + 4 :=
              Nat.add_lt_add_left hi (4 * (FifoLayout.slotIndex .ring head j cap))
            exact Nat.lt_of_lt_of_le hin h1
          have h' := Nat.add_lt_add_left hbound D.slots.off
          simpa [Nat.add_assoc] using h'
      exact hdisj _ hF (w2_slots_subset_data D _ hl)
    have heq := w2_wordAt_congr_of_heapAgrees (m := m) (m' := m')
      (fp := F) (r := ⟨D.slots.block, D.slots.off + 4 *
        (FifoLayout.slotIndex .ring head j cap), 4⟩) hFp.1 hout
    unfold w2SlotWord
    have heqW : w2WordAt m' D.slots.block (D.slots.off + 4 *
          (FifoLayout.slotIndex .ring head j cap)) =
        w2WordAt m D.slots.block (D.slots.off + 4 *
          (FifoLayout.slotIndex .ring head j cap)) := by
      rw [w2_wordAt_region m' ⟨D.slots.block, D.slots.off + 4 *
          (FifoLayout.slotIndex .ring head j cap), 4⟩,
        w2_wordAt_region m ⟨D.slots.block, D.slots.off + 4 *
          (FifoLayout.slotIndex .ring head j cap), 4⟩]
      exact heq.symm
    rw [heqW]
    exact hslots j hj

theorem ringFifoRep_frame {D : W2Placement} {cap : Nat}
    {q : List Nat} {m m' : Mem} {F : Footprint}
    (h : ringFifoRep D cap q m) (hFp : WithinFootprint m m' F)
    (hdisj : F.Disjoint (w2DataFootprint D)) :
    ringFifoRep D cap q m' := by
  rcases h with ⟨head, hAt⟩
  exact ⟨head, ringFifoRepAt_frame hAt hFp hdisj⟩

theorem ringFifoRep_bounded {D : W2Placement} {cap : Nat}
    {q : List Nat} {m : Mem} (h : ringFifoRep D cap q m) :
    ∀ x ∈ q, x < 2 ^ 32 := by
  intro x hx
  obtain ⟨j, hj, hxeq⟩ := List.mem_iff_getElem.mp hx
  rcases h with ⟨head, hAt⟩
  have hword := hAt.2.2.2.2.2.2 j hj
  have hword' : w2SlotWord m D (FifoLayout.slotIndex .ring head j cap) = some x := by
    have hget : q.get ⟨j, hj⟩ = x := by
      rw [List.get_eq_getElem, hxeq]
    rw [hword, hget]
  simpa [w2SlotWord] using w2_w2WordAt_lt hword'

set_option linter.unusedVariables false in
def w2RingFifoRep : FifoRep :=
  { rep := ringFifoRep
    shape := fun D cap q m h => ringFifoRep_shape h
    frame := fun D cap q m m' F h hFp hdisj => ringFifoRep_frame h hFp hdisj
    bounded := fun D cap q m h => ringFifoRep_bounded h }

private theorem w2_length_lt_pow32 {D : W2Placement} {cap : Nat} {q : List Nat} {m : Mem}
    (hrep : ringFifoRep D cap q m) : q.length < 2 ^ 32 := by
  obtain ⟨head, hAt⟩ := hrep
  have h1 : q.length ≤ cap := hAt.2.2.1
  have h2 : cap < 2 ^ 32 := w2_cap_lt_pow32_of_WF hAt.1
  exact Nat.lt_of_le_of_lt h1 h2

private theorem ring_fifo_pop_body_run_ok_strong
    (D : W2Placement) (cap : Nat) (v : Nat) (restQ : List Nat)
    (m : Mem) (k : SCont)
    (hrep : ringFifoRep D cap (v :: restQ) m) :
    ∃ m' : Mem,
      BodyRun w2RingProg ringFifoPopFunc
        [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
         .int (cap : Int), .ptr D.tmp.block D.tmp.off] m k (.int 0) m' ∧
      ringFifoRep D cap restQ m' ∧ wordAt m' D.tmp = some v ∧
      WithinFootprint m m' ((w2DataFootprint D).union D.tmp.footprint) ∧
      (∀ j, j < cap → w2SlotWord m' D j = w2SlotWord m D j) := by
  let q : List Nat := v :: restQ
  obtain ⟨head, hAt⟩ := hrep
  rcases hAt with ⟨hWF, hvalid, hlenq, hheadLt, hhead, hcount, hslots⟩
  have hshape : w2Shape cap D := hWF.2.2
  have hcapPos : 0 < cap := hWF.1
  have hcap0 : cap ≠ 0 := Nat.ne_of_gt hcapPos
  have hcap32 : cap < 2 ^ 32 := w2_cap_lt_pow32_of_WF hWF
  have hlenqQ : q.length ≤ cap := hlenq
  have hq32 : q.length < 2 ^ 32 := Nat.lt_of_le_of_lt hlenqQ hcap32
  have hnpos : 0 < q.length := by simp [q]
  have hqlenEq : q.length = restQ.length + 1 := by simp [q]
  have hqSub : q.length - 1 = restQ.length := by omega
  have hlenRest : restQ.length ≤ cap := by omega
  let env0 : Env := Sealean.C.Source.bindParams ringFifoPopFunc.params
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int (cap : Int), .ptr D.tmp.block D.tmp.off]
  have henvSlots0 : env0 "slots" = some (.ptr D.slots.block D.slots.off) := by
    dsimp [env0]; simp [ringFifoPopFunc, Sealean.C.Source.bindParams]
  have henvCtrl0 : env0 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env0]; simp [ringFifoPopFunc, Sealean.C.Source.bindParams]
  have henvCap0 : env0 "cap" = some (.int (cap : Int)) := by
    dsimp [env0]; simp [ringFifoPopFunc, Sealean.C.Source.bindParams]
  have henvOut0 : env0 "out" = some (.ptr D.tmp.block D.tmp.off) := by
    dsimp [env0]; simp [ringFifoPopFunc, Sealean.C.Source.bindParams]
  -- declaration of head
  have hbaseCtrl0 : Sealean.C.Source.evalExpr env0 m
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var henvCtrl0
  obtain ⟨blkC0, hblkC0, hboundC0, halC0, hcanC0⟩ := w2_shape_ctrl_data hshape hvalid
  have hheadW : w2WordAt m D.ctrl.block D.ctrl.off = some head := hhead
  obtain ⟨hloadHead, _, _⟩ := w2_w2WordAt_data (b := D.ctrl.block)
    (o := D.ctrl.off) (x := head) hheadW
  have heHead : Sealean.C.Source.evalExpr env0 m
      (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32) = .ok (.int (head : Int)) :=
    w2_evalExpr_index_num0 hbaseCtrl0 hblkC0
      (Nat.le_trans (Nat.le_add_right _ _) hboundC0) hloadHead
  have hhead32 : head < 2 ^ 32 := Nat.lt_of_lt_of_le hheadLt (Nat.le_of_lt hcap32)
  have hcastHead : castVal (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 0 STy.int) STy.u32).ty STy.u32 (.int (head : Int)) =
      .ok (.int (head : Int)) := by
    simpa [SExpr.ty] using w2_castVal_u32_u32_range (Int.natCast_nonneg head)
      (by rw [w2_pow32_cast]; exact_mod_cast hhead32)
  let env1 : Env := Env.update env0 "head" (.int (head : Int))
  have henv1Head : env1 "head" = some (.int (head : Int)) :=
    w2_env_update_self env0 "head" _
  -- declaration of count
  have henv1Ctrl : env1 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env1]
    rw [w2_env_update_ne env0 (by decide : ("ctrl" : String) ≠ "head")]
    exact henvCtrl0
  have hbaseCtrl1 : Sealean.C.Source.evalExpr env1 m
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var henv1Ctrl
  obtain ⟨blkC1, hblkC1, hboundC1, halC1, hcanC1⟩ := w2_shape_ctrl_data hshape hvalid
  have hcountW : w2WordAt m D.ctrl.block (D.ctrl.off + 4) = some q.length := hcount
  obtain ⟨hloadCount, _, _⟩ := w2_w2WordAt_data (b := D.ctrl.block)
    (o := D.ctrl.off + 4) (x := q.length) hcountW
  have heCount : Sealean.C.Source.evalExpr env1 m
      (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 1 STy.int) STy.u32) = .ok (.int (q.length : Int)) :=
    w2_evalExpr_index_num1 hbaseCtrl1 hblkC1
      (w2_ctrl_bound4 hboundC1) hloadCount
  have hcastCount : castVal (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32).ty STy.u32 (.int (q.length : Int)) =
      .ok (.int (q.length : Int)) := by
    simpa [SExpr.ty] using w2_castVal_u32_u32_range (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hq32)
  let env2 : Env := Env.update env1 "count" (.int (q.length : Int))
  let env3 : Env := Env.update env2 "v" (.int ((0 : Nat) : Int))
  have henv3Slots : env3 "slots" = some (.ptr D.slots.block D.slots.off) := by
    dsimp [env3, env2, env1]; simp [Env.update, henvSlots0]
  have henv3Ctrl : env3 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env3, env2, env1]; simp [Env.update, henvCtrl0]
  have henv3Cap : env3 "cap" = some (.int (cap : Int)) := by
    dsimp [env3, env2, env1]; simp [Env.update, henvCap0]
  have henv3Count : env3 "count" = some (.int (q.length : Int)) := by
    dsimp [env3, env2, env1]; simp [Env.update]
  have henv3Head : env3 "head" = some (.int (head : Int)) := by
    dsimp [env3, env2, env1]; simp [Env.update]
  have henv3Out : env3 "out" = some (.ptr D.tmp.block D.tmp.off) := by
    dsimp [env3, env2, env1]; simp [Env.update, henvOut0]
  have hcondCap : Sealean.C.Source.evalCond env3 m
      (.cmp SCmpOp.eq (SExpr.var "cap" STy.u32) (SExpr.num 0 STy.int)) = .ok false := by
    rw [w2_evalCond_cap_eq_zero (env := env3) (m := m) (cap := cap) henv3Cap hcap32]
    simp [hcap0]
  have hcondCount : Sealean.C.Source.evalCond env3 m
      (.cmp SCmpOp.eq (SExpr.var "count" STy.u32) (SExpr.num 0 STy.int)) = .ok false := by
    rw [w2_evalCond_count_eq_zero (env := env3) (m := m) (n := q.length)
      henv3Count hq32]
    exact congrArg Except.ok (decide_eq_false_iff_not.mpr (Nat.ne_of_gt hnpos))
  have hcastZeroI : castVal (SExpr.num 0 STy.int).ty STy.u32
      (.int ((0 : Nat) : Int)) = .ok (.int ((0 : Nat) : Int)) := by
    simpa [SExpr.ty] using w2_castVal_int_u32_zero
  have heZero1 : Sealean.C.Source.evalExpr env1 m (SExpr.num 0 STy.int) =
      .ok (.int ((0 : Nat) : Int)) := rfl
  have heZero2 : Sealean.C.Source.evalExpr env2 m (SExpr.num 0 STy.int) =
      .ok (.int ((0 : Nat) : Int)) := rfl
  -- read slots[head]
  have hslot0 : w2SlotWord m D (FifoLayout.slotIndex .ring head 0 cap) =
      some (q.get ⟨0, hnpos⟩) := hslots 0 hnpos
  have hidx0 : FifoLayout.slotIndex .ring head 0 cap = head := by
    simp [FifoLayout.slotIndex, Nat.mod_eq_of_lt hheadLt]
  have hqget0 : q.get ⟨0, hnpos⟩ = v := by dsimp [q]; rfl
  have hslotHead : w2SlotWord m D head = some v := by
    rw [← hidx0, hslot0, hqget0]
  have hwordHead : w2WordAt m D.slots.block (D.slots.off + 4 * head) = some v := by
    simpa [w2SlotWord] using hslotHead
  have hv32 : v < 2 ^ 32 := w2_w2WordAt_lt hwordHead
  obtain ⟨blkS, hblkS, hboundS, halS, hcanS⟩ := w2_shape_slots_data hshape hvalid
  obtain ⟨hloadSlotHead, _, _⟩ := w2_w2WordAt_data (b := D.slots.block)
    (o := D.slots.off + 4 * head) (x := v) hwordHead
  have hbaseSlots3 : Sealean.C.Source.evalExpr env3 m
      (.var "slots" (STy.ptr STy.u32)) = .ok (.ptr D.slots.block D.slots.off) :=
    w2_evalExpr_var henv3Slots
  have heIdxHead : Sealean.C.Source.evalExpr env3 m
      (.var "head" STy.u32) = .ok (.int (head : Int)) := w2_evalExpr_var henv3Head
  have hboundHeadSlot : D.slots.off + 4 * head ≤ blkS.size := by
    have h4 : 4 * head ≤ 4 * cap :=
      Nat.mul_le_mul_left 4 (Nat.le_of_lt hheadLt)
    have h2 := Nat.add_le_add_left h4 D.slots.off
    exact Nat.le_trans h2 hboundS
  have heSlot0 : Sealean.C.Source.evalExpr env3 m
      (SExpr.index (SExpr.var "slots" (STy.ptr STy.u32))
        (SExpr.var "head" STy.u32) STy.u32) = .ok (.int (v : Int)) :=
    w2_evalExpr_index_u32 hbaseSlots3 heIdxHead rfl hhead32 hblkS hboundHeadSlot
      hloadSlotHead
  have hcastV : castVal (SExpr.index (SExpr.var "slots" (STy.ptr STy.u32))
      (SExpr.var "head" STy.u32) STy.u32).ty STy.u32 (.int (v : Int)) =
      .ok (.int (v : Int)) := by
    simpa [SExpr.ty] using w2_castVal_u32_u32_range (Int.natCast_nonneg v)
      (by rw [w2_pow32_cast]; exact_mod_cast hv32)
  let env4 : Env := Env.update env3 "v" (.int (v : Int))
  have henv4Out : env4 "out" = some (.ptr D.tmp.block D.tmp.off) := by
    dsimp [env4, env3, env2, env1]; simp [Env.update, henvOut0]
  have henv4V : env4 "v" = some (.int (v : Int)) :=
    w2_env_update_self env3 "v" _
  have henv4Slots : env4 "slots" = some (.ptr D.slots.block D.slots.off) := by
    dsimp [env4, env3, env2, env1]; simp [Env.update, henvSlots0]
  have henv4Ctrl : env4 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env4, env3, env2, env1]; simp [Env.update, henvCtrl0]
  have henv4Cap : env4 "cap" = some (.int (cap : Int)) := by
    dsimp [env4, env3, env2, env1]; simp [Env.update, henvCap0]
  have henv4Head : env4 "head" = some (.int (head : Int)) := by
    dsimp [env4, env3, env2, env1]; simp [Env.update]
  have henv4Count : env4 "count" = some (.int (q.length : Int)) := by
    dsimp [env4, env3, env2, env1]; simp [Env.update]
  -- write out[0] = v
  have heOutVar : Sealean.C.Source.evalExpr env4 m
      (.var "v" STy.u32) = .ok (.int (v : Int)) := w2_evalExpr_var henv4V
  have hbaseOut : Sealean.C.Source.evalExpr env4 m
      (.var "out" (STy.ptr STy.u32)) = .ok (.ptr D.tmp.block D.tmp.off) :=
    w2_evalExpr_var henv4Out
  obtain ⟨blkT, hblkT, hboundT, halT, hcanT⟩ := w2_shape_tmp_data hshape hvalid
  have haddrOut : Sealean.C.Source.evalAddr env4 m
      (.index (SExpr.var "out" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32) = .ok (D.tmp.block, D.tmp.off) :=
    w2_evalAddr_index_num0 hbaseOut hblkT
      (Nat.le_trans (Nat.le_add_right _ _) hboundT)
  have hstoreTmp : m.store .u32 D.tmp.block D.tmp.off (.int (v : Int)) =
      .ok (w2_storedU32 m blkT D.tmp.block D.tmp.off (v : Int)) :=
    w2_storeU32_eq hblkT hboundT halT hcanT
  let mT : Mem := w2_storedU32 m blkT D.tmp.block D.tmp.off (v : Int)
  have hstoreTmp' : m.store .u32 D.tmp.block D.tmp.off (.int (v : Int)) = .ok mT :=
    hstoreTmp
  have hstoreLvOut : Sealean.C.Source.storeLValue env4 m
      (.index (SExpr.var "out" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32)
      STy.u32 (.int (v : Int)) = .ok mT :=
    w2_storeLValue_u32 haddrOut rfl hcastV hstoreTmp'
  have hvalidT : D.toPlacement.Valid mT := w2_valid_of_store hstoreTmp' hvalid
  -- write ctrl[0] = (head + 1) % cap
  let newHead : Nat := (head + 1) % cap
  have hnewHeadLt : newHead < cap := Compare.ring_next_lt head cap hcapPos
  have hnewHead32 : newHead < 2 ^ 32 := Nat.lt_of_lt_of_le hnewHeadLt (Nat.le_of_lt hcap32)
  have heHeadVar : Sealean.C.Source.evalExpr env4 mT
      (.var "head" STy.u32) = .ok (.int (head : Int)) := w2_evalExpr_var henv4Head
  have heCapVar : Sealean.C.Source.evalExpr env4 mT
      (.var "cap" STy.u32) = .ok (.int (cap : Int)) := w2_evalExpr_var henv4Cap
  have heAddHead1 : Sealean.C.Source.evalExpr env4 mT
      (SExpr.arith SArithOp.add (SExpr.var "head" STy.u32)
        (SExpr.num 1 STy.int) STy.u32) =
      .ok (.int ((head + 1 : Nat) : Int)) :=
    w2_evalExpr_add_nat_to (base := .var "head" STy.u32) (x := (head : Int))
      (d := 1) (res := head + 1) heHeadVar rfl (Int.natCast_nonneg head)
      (by rw [w2_pow32_cast]; exact_mod_cast hhead32)
      w2_castVal_int_u32_one w2_normalize32_one
      (w2_norm_add_nat_cast (a := head) (d := 1) (by omega : head + 1 < 2 ^ 32))
  have heHeadNext : Sealean.C.Source.evalExpr env4 mT
      (SExpr.arith SArithOp.mod
        (SExpr.arith SArithOp.add (SExpr.var "head" STy.u32)
          (SExpr.num 1 STy.int) STy.u32)
        (SExpr.var "cap" STy.u32) STy.u32) =
      .ok (.int ((newHead : Nat) : Int)) := by
    simpa [newHead] using
      w2_evalExpr_arith_mod_u32
        (a := SExpr.arith SArithOp.add (SExpr.var "head" STy.u32)
          (SExpr.num 1 STy.int) STy.u32)
        (b := SExpr.var "cap" STy.u32)
        (x := head + 1) (y := cap) heAddHead1 heCapVar rfl rfl
        hcapPos (by omega : head + 1 < 2 ^ 32) hcap32
  have hcastNewHead : castVal STy.u32 STy.u32 (.int (newHead : Int)) =
      .ok (.int (newHead : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg newHead)
      (by rw [w2_pow32_cast]; exact_mod_cast hnewHead32)
  obtain ⟨blkC, hblkC, hboundC, halC, hcanC⟩ := w2_shape_ctrl_data hshape hvalidT
  have hboundC0 : D.ctrl.off + 4 ≤ blkC.size := w2_ctrl_bound4 hboundC
  have hbaseCtrlT : Sealean.C.Source.evalExpr env4 mT
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var henv4Ctrl
  have haddrCtrl0 : Sealean.C.Source.evalAddr env4 mT
      (.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32) = .ok (D.ctrl.block, D.ctrl.off) :=
    w2_evalAddr_index_num0 hbaseCtrlT hblkC
      (Nat.le_trans (Nat.le_add_right _ _) hboundC)
  have hstoreCtrl0 : mT.store .u32 D.ctrl.block D.ctrl.off (.int (newHead : Int)) =
      .ok (w2_storedU32 mT blkC D.ctrl.block D.ctrl.off (newHead : Int)) :=
    w2_storeU32_eq hblkC hboundC0 halC (w2_canWrite_sub hcanC (by decide : 4 ≤ 8))
  let mC1 : Mem := w2_storedU32 mT blkC D.ctrl.block D.ctrl.off (newHead : Int)
  have hstoreCtrl0' : mT.store .u32 D.ctrl.block D.ctrl.off (.int (newHead : Int)) =
      .ok mC1 := hstoreCtrl0
  have hstoreLvCtrl0 : Sealean.C.Source.storeLValue env4 mT
      (.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32)
      STy.u32 (.int (newHead : Int)) = .ok mC1 :=
    w2_storeLValue_u32 haddrCtrl0 rfl hcastNewHead hstoreCtrl0'
  have hvalidC1 : D.toPlacement.Valid mC1 := w2_valid_of_store hstoreCtrl0' hvalidT
  -- write ctrl[1] = count - 1
  have hcount1_32 : q.length - 1 < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) hq32
  have heCountVar : Sealean.C.Source.evalExpr env4 mC1
      (.var "count" STy.u32) = .ok (.int (q.length : Int)) :=
    w2_evalExpr_var henv4Count
  have heSubCount : Sealean.C.Source.evalExpr env4 mC1
      (SExpr.arith SArithOp.sub (SExpr.var "count" STy.u32)
        (SExpr.num 1 STy.int) STy.u32) =
      .ok (.int ((q.length - 1 : Nat) : Int)) :=
    w2_evalExpr_sub_nat_to (base := .var "count" STy.u32) (x := (q.length : Int))
      (d := 1) (res := q.length - 1) heCountVar rfl (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hq32)
      w2_castVal_int_u32_one w2_normalize32_one
      (w2_norm_sub_nat_cast (a := q.length) (d := 1) (by omega) hq32)
  have hcastCount1 : castVal STy.u32 STy.u32 (.int ((q.length - 1 : Nat) : Int)) =
      .ok (.int ((q.length - 1 : Nat) : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hcount1_32)
  obtain ⟨blkC', hblkC', hboundC', halC', hcanC'⟩ :=
    w2_shape_ctrl_data hshape hvalidC1
  have hbaseCtrlC1 : Sealean.C.Source.evalExpr env4 mC1
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var henv4Ctrl
  have haddrCtrl1 : Sealean.C.Source.evalAddr env4 mC1
      (.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 1 STy.int) STy.u32) = .ok (D.ctrl.block, D.ctrl.off + 4) :=
    w2_evalAddr_index_num1 hbaseCtrlC1 hblkC'
      (Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 8) D.ctrl.off) hboundC')
  have halCtrl4 : (D.ctrl.off + 4) % 4 = 0 := w2_mod4_add4 halC'
  have hcanCtrl4 : blkC'.canWrite (D.ctrl.off + 4) 4 = true := by
    have h := w2_canWrite_step (o := D.ctrl.off) (d := 4) (len := 4) hcanC'
    simpa using h
  have hboundCtrl4 : D.ctrl.off + 4 + 4 ≤ blkC'.size := by
    simpa [Nat.add_assoc] using hboundC'
  have hstoreCtrl1 : mC1.store .u32 D.ctrl.block (D.ctrl.off + 4)
      (.int ((q.length - 1 : Nat) : Int)) =
      .ok (w2_storedU32 mC1 blkC' D.ctrl.block (D.ctrl.off + 4)
        ((q.length - 1 : Nat) : Int)) :=
    w2_storeU32_eq hblkC' hboundCtrl4 halCtrl4 hcanCtrl4
  let mC2 : Mem := w2_storedU32 mC1 blkC' D.ctrl.block (D.ctrl.off + 4)
    ((q.length - 1 : Nat) : Int)
  have hstoreCtrl1' : mC1.store .u32 D.ctrl.block (D.ctrl.off + 4)
      (.int ((q.length - 1 : Nat) : Int)) = .ok mC2 := hstoreCtrl1
  have hstoreLvCtrl1 : Sealean.C.Source.storeLValue env4 mC1
      (.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 1 STy.int) STy.u32)
      STy.u32 (.int ((q.length - 1 : Nat) : Int)) = .ok mC2 :=
    w2_storeLValue_u32 haddrCtrl1 rfl hcastCount1 hstoreCtrl1'
  -- final facts
  have hvalid2 : D.toPlacement.Valid mC2 := w2_valid_of_store hstoreCtrl1' hvalidC1
  have hheadNew : w2CtlHead mC2 D = some newHead := by
    have hwordC1 : wordAt mC1 ⟨D.ctrl.block, D.ctrl.off, 4⟩ = some newHead := by
      have hself := w2_wordAt_store_self (r := ⟨D.ctrl.block, D.ctrl.off, 4⟩)
        hblkC hboundC0 halC hstoreCtrl0' (Int.natCast_nonneg newHead)
        (by rw [w2_pow32_cast]; exact_mod_cast hnewHead32)
      have hto : ((newHead : Nat) : Int).toNat = newHead := w2_int_toNat_ofNat _
      simpa [hto] using hself
    have hwordC2 : wordAt mC2 ⟨D.ctrl.block, D.ctrl.off, 4⟩ = some newHead := by
      have hout : ∀ i, i < 4 →
          Loc.mk D.ctrl.block (D.ctrl.off + i) ∉
            Footprint.range D.ctrl.block (D.ctrl.off + 4) 4 := by
        intro i hi hmem
        rw [Footprint.mem_range_iff] at hmem
        obtain ⟨_, hle, _⟩ := hmem
        dsimp only at hle
        have h4i : 4 ≤ i := by
          have hle' : D.ctrl.off + 4 ≤ D.ctrl.off + i := by simpa using hle
          exact Nat.le_of_add_le_add_left hle'
        exact (Nat.not_lt.mpr h4i) hi
      have h := w2_wordAt_store_other (m := mC1) (m1 := mC2)
        (rstore := ⟨D.ctrl.block, D.ctrl.off + 4, 4⟩)
        (r := ⟨D.ctrl.block, D.ctrl.off, 4⟩) hstoreCtrl1' hout
      rw [h]
      exact hwordC1
    unfold w2CtlHead
    rw [w2_wordAt_region mC2 ⟨D.ctrl.block, D.ctrl.off, 4⟩]
    exact hwordC2
  have hcountNew : w2CtlCount mC2 D = some restQ.length := by
    have hself := w2_wordAt_store_self (r := ⟨D.ctrl.block, D.ctrl.off + 4, 4⟩)
      hblkC' hboundCtrl4 halCtrl4 hstoreCtrl1' (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hcount1_32)
    have hto : (((q.length - 1 : Nat) : Int)).toNat = q.length - 1 :=
      w2_int_toNat_ofNat _
    unfold w2CtlCount
    rw [w2_wordAt_region mC2 ⟨D.ctrl.block, D.ctrl.off + 4, 4⟩]
    simpa [hto, hqSub] using hself
  have hslotPreserve : ∀ j, j < cap → w2SlotWord mC2 D j = w2SlotWord m D j := by
    intro j hj
    rw [w2_slotWord_ctrl_store_at hshape hstoreCtrl1' (by decide : (4 : Nat) + 4 ≤ 8) hj,
      w2_slotWord_ctrl_store_at hshape hstoreCtrl0' (by decide : (0 : Nat) + 4 ≤ 8) hj,
      w2_slotWord_tmp_store hshape hstoreTmp' hj]
  have hrepFinal : ringFifoRep D cap restQ mC2 := by
    refine ⟨newHead, ?_⟩
    refine ⟨hWF, hvalid2, hlenRest, hnewHeadLt, hheadNew, hcountNew, ?_⟩
    intro j hj
    have hjcap : j < cap := Nat.lt_of_lt_of_le hj hlenRest
    have hJlt : FifoLayout.slotIndex .ring newHead j cap < cap :=
      Compare.ring_slotIndex_lt newHead j cap hcapPos
    have hpres := hslotPreserve (FifoLayout.slotIndex .ring newHead j cap) hJlt
    have hsucc : FifoLayout.slotIndex .ring newHead j cap =
        FifoLayout.slotIndex .ring head (j + 1) cap := by
      simpa [newHead] using ring_slotIndex_succ head j cap hcapPos
    have hjq : j + 1 < q.length := by
      dsimp [q]; simp; omega
    have hold := hslots (j + 1) hjq
    have hget : q.get ⟨j + 1, hjq⟩ = restQ.get ⟨j, hj⟩ := by
      simp [q]
    rw [hpres, hsucc, hold, hget]
  have htmpT : wordAt mT D.tmp = some v := by
    have hself := w2_wordAt_store_self (r := D.tmp) hblkT hboundT halT
      hstoreTmp' (Int.natCast_nonneg v)
      (by rw [w2_pow32_cast]; exact_mod_cast hv32)
    have hto : ((v : Nat) : Int).toNat = v := w2_int_toNat_ofNat v
    simpa [hto] using hself
  have htmpFinal : wordAt mC2 D.tmp = some v := by
    have htmpT' : w2WordAt mT D.tmp.block D.tmp.off = some v := by
      rw [w2_wordAt_region mT D.tmp]
      exact htmpT
    have htmpC1 : w2WordAt mC1 D.tmp.block D.tmp.off = some v := by
      rw [w2_wordAt_tmp_ctrl_store hshape hstoreCtrl0' (by decide : (0 : Nat) + 4 ≤ 8)]
      exact htmpT'
    have htmpC2 : w2WordAt mC2 D.tmp.block D.tmp.off = some v := by
      rw [w2_wordAt_tmp_ctrl_store hshape hstoreCtrl1' (by decide : (4 : Nat) + 4 ≤ 8)]
      exact htmpC1
    rw [← w2_wordAt_region mC2 D.tmp]
    exact htmpC2
  have hfpTmp : WithinFootprint m mT D.tmp.footprint := by
    apply w2_store_within_tmp hshape hstoreTmp' (Nat.le_refl _)
    exact Nat.le_refl _
  have hfpC1 : WithinFootprint mT mC1 D.ctrl.footprint := by
    apply w2_store_within_ctrl hshape hstoreCtrl0'
    · exact Nat.le_refl _
    · exact Nat.add_le_add_left (by decide : 4 ≤ 8) D.ctrl.off
  have hfpC2 : WithinFootprint mC1 mC2 D.ctrl.footprint := by
    apply w2_store_within_ctrl hshape hstoreCtrl1'
    · exact Nat.le_add_right _ 4
    · exact Nat.le_of_eq (by simp [Nat.add_assoc])
  have hfpFinal : WithinFootprint m mC2
      ((w2DataFootprint D).union D.tmp.footprint) := by
    have h1 : WithinFootprint m mT
        ((w2DataFootprint D).union D.tmp.footprint) :=
      hfpTmp.mono (w2_tmp_subset_union_tmp D)
    have h2 : WithinFootprint mT mC1
        ((w2DataFootprint D).union D.tmp.footprint) :=
      (hfpC1.mono (w2_ctrl_subset_data D)).mono (w2_data_subset_union_tmp D)
    have h3 : WithinFootprint mC1 mC2
        ((w2DataFootprint D).union D.tmp.footprint) :=
      (hfpC2.mono (w2_ctrl_subset_data D)).mono (w2_data_subset_union_tmp D)
    exact WithinFootprint.trans h1 (WithinFootprint.trans h2 h3)
  -- run
  let s0 : SState := ⟨env0, m, w2RingProg, STy.u32, ringFifoPopBody, k⟩
  let s1 : SState := ⟨env0, m, w2RingProg, STy.u32, ringPopDeclHead,
    .seq ringPopRest0 k⟩
  let s2 : SState := ⟨env1, m, w2RingProg, STy.u32, ringPopRest0, k⟩
  let s3 : SState := ⟨env1, m, w2RingProg, STy.u32, ringPopDeclCount,
    .seq ringPopRest1 k⟩
  let s4 : SState := ⟨env2, m, w2RingProg, STy.u32, ringPopRest1, k⟩
  let s5 : SState := ⟨env2, m, w2RingProg, STy.u32, ringPopDeclV,
    .seq ringPopRest2 k⟩
  let s6 : SState := ⟨env3, m, w2RingProg, STy.u32, ringPopRest2, k⟩
  let s7 : SState := ⟨env3, m, w2RingProg, STy.u32, ringPopIteCap,
    .seq ringPopRest3 k⟩
  let s8 : SState := ⟨env3, m, w2RingProg, STy.u32, .skip,
    .seq ringPopRest3 k⟩
  let s9 : SState := ⟨env3, m, w2RingProg, STy.u32, ringPopRest3, k⟩
  let s10 : SState := ⟨env3, m, w2RingProg, STy.u32, ringPopIteCount,
    .seq ringPopRest4 k⟩
  let s11 : SState := ⟨env3, m, w2RingProg, STy.u32, .skip,
    .seq ringPopRest4 k⟩
  let s12 : SState := ⟨env3, m, w2RingProg, STy.u32, ringPopRest4, k⟩
  let s13 : SState := ⟨env3, m, w2RingProg, STy.u32, ringPopAssignV,
    .seq ringPopRest5 k⟩
  let s14 : SState := ⟨env4, m, w2RingProg, STy.u32, ringPopRest5, k⟩
  let s15 : SState := ⟨env4, m, w2RingProg, STy.u32, ringPopAssignOut,
    .seq ringPopRest6 k⟩
  let s16 : SState := ⟨env4, mT, w2RingProg, STy.u32, ringPopRest6, k⟩
  let s17 : SState := ⟨env4, mT, w2RingProg, STy.u32, ringPopAssignHead,
    .seq ringPopRest7 k⟩
  let s18 : SState := ⟨env4, mC1, w2RingProg, STy.u32, ringPopRest7, k⟩
  let s19 : SState := ⟨env4, mC1, w2RingProg, STy.u32, ringPopAssignCount,
    .seq ringPopRet0 k⟩
  let s20 : SState := ⟨env4, mC2, w2RingProg, STy.u32, ringPopRet0, k⟩
  have h1 : SStep s0 (.step s1) := by
    rw [show s0 = ⟨env0, m, w2RingProg, STy.u32, ringFifoPopBody, k⟩ from rfl]
    rw [ringPopBody_decomp]
    exact SStep.seqStep
  have h2 : SStep s1 (.step s2) := by
    unfold s1 s2 ringPopDeclHead
    exact SStep.declOk (he := heHead) (hc := hcastHead) SResume.seq
  have h3 : SStep s2 (.step s3) := by
    unfold s2 s3 ringPopRest0
    exact SStep.seqStep
  have h4 : SStep s3 (.step s4) := by
    unfold s3 s4 ringPopDeclCount
    exact SStep.declOk (he := heCount) (hc := hcastCount) SResume.seq
  have h5 : SStep s4 (.step s5) := by
    unfold s4 s5 ringPopRest1
    exact SStep.seqStep
  have h6 : SStep s5 (.step s6) := by
    unfold s5 s6 ringPopDeclV
    exact SStep.declOk (he := heZero1) (hc := hcastZeroI) SResume.seq
  have h7 : SStep s6 (.step s7) := by
    unfold s6 s7 ringPopRest2
    exact SStep.seqStep
  have h8 : SStep s7 (.step s8) := by
    unfold s7 s8 ringPopIteCap
    exact SStep.iteFalse hcondCap
  have h9 : SStep s8 (.step s9) := by
    unfold s8 s9
    exact SStep.skipStep SResume.seq
  have h10 : SStep s9 (.step s10) := by
    unfold s9 s10 ringPopRest3
    exact SStep.seqStep
  have h11 : SStep s10 (.step s11) := by
    unfold s10 s11 ringPopIteCount
    exact SStep.iteFalse hcondCount
  have h12 : SStep s11 (.step s12) := by
    unfold s11 s12
    exact SStep.skipStep SResume.seq
  have h13 : SStep s12 (.step s13) := by
    unfold s12 s13 ringPopRest4
    exact SStep.seqStep
  have h14 : SStep s13 (.step s14) := by
    unfold s13 s14 ringPopAssignV
    exact SStep.assignLocal (he := heSlot0) (hc := hcastV) SResume.seq
  have h15 : SStep s14 (.step s15) := by
    unfold s14 s15 ringPopRest5
    exact SStep.seqStep
  have h16 : SStep s15 (.step s16) := by
    unfold s15 s16 ringPopAssignOut
    exact SStep.assignHeap (he := heOutVar) (hs := hstoreLvOut) SResume.seq
  have h17 : SStep s16 (.step s17) := by
    unfold s16 s17 ringPopRest6
    exact SStep.seqStep
  have h18 : SStep s17 (.step s18) := by
    unfold s17 s18 ringPopAssignHead
    exact SStep.assignHeap (he := heHeadNext) (hs := hstoreLvCtrl0) SResume.seq
  have h19 : SStep s18 (.step s19) := by
    unfold s18 s19 ringPopRest7
    exact SStep.seqStep
  have h20 : SStep s19 (.step s20) := by
    unfold s19 s20 ringPopAssignCount
    exact SStep.assignHeap (he := heSubCount) (hs := hstoreLvCtrl1) SResume.seq
  have hrun4 : SRunN s0 4 (.step s4) :=
    SRunN.step h1 (SRunN.step h2 (SRunN.step h3 (SRunN.step h4 (SRunN.zero s4))))
  have hrun8 : SRunN s0 8 (.step s8) :=
    w2_runN_append hrun4
      (SRunN.step h5 (SRunN.step h6 (SRunN.step h7 (SRunN.step h8 (SRunN.zero s8)))))
  have hrun12 : SRunN s0 12 (.step s12) :=
    w2_runN_append hrun8
      (SRunN.step h9 (SRunN.step h10 (SRunN.step h11 (SRunN.step h12 (SRunN.zero s12)))))
  have hrun16 : SRunN s0 16 (.step s16) :=
    w2_runN_append hrun12
      (SRunN.step h13 (SRunN.step h14 (SRunN.step h15 (SRunN.step h16 (SRunN.zero s16)))))
  have hrun20 : SRunN s0 20 (.step s20) :=
    w2_runN_append hrun16
      (SRunN.step h17 (SRunN.step h18 (SRunN.step h19 (SRunN.step h20 (SRunN.zero s20)))))
  refine ⟨mC2, ?_, hrepFinal, htmpFinal, hfpFinal, hslotPreserve⟩
  refine ⟨20, SExpr.num 0 STy.int, env4, k, ?_, w2_retPass_refl k, rfl, ?_⟩
  · simpa [s0, s20, env0, ringFifoPopFunc, ringFifoPopBody, ringPopRet0] using hrun20
  · simpa [SExpr.ty, ringFifoPopFunc] using w2_castVal_int_u32_zero

/-! ## Helper operation body-run effects -/

theorem ring_fifo_init_body_run_badCap
    (D : W2Placement) (m : Mem) (k : SCont)
    (hshape : w2Shape 0 D) (hvalid : D.toPlacement.Valid m) :
    BodyRun w2RingProg ringFifoInitFunc
      [.ptr D.ctrl.block D.ctrl.off, .int 0] m k (.int 3) m := by
  let env0 : Env := Sealean.C.Source.bindParams ringFifoInitFunc.params
    [.ptr D.ctrl.block D.ctrl.off, .int 0]
  have hcap : env0 "cap" = some (.int ((0 : Nat) : Int)) := by
    dsimp [env0]
    simp [ringFifoInitFunc, Sealean.C.Source.bindParams]
  have hcond := w2_evalCond_cap_eq_zero (env := env0) (m := m) (cap := 0)
    hcap (by decide)
  have hcondT : Sealean.C.Source.evalCond env0 m
      (.cmp SCmpOp.eq (.var "cap" STy.u32) (.num 0 STy.int)) = .ok true := by
    simpa using hcond
  let rest : SStmt :=
    SStmt.seq
      (SStmt.assign
        (SLValue.index (SExpr.var "ctrl" (STy.ptr STy.u32))
          (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num 0 STy.int))
      (SStmt.seq
        (SStmt.assign
          (SLValue.index (SExpr.var "ctrl" (STy.ptr STy.u32))
            (SExpr.num 1 STy.int) STy.u32)
          (SExpr.num 0 STy.int))
        (SStmt.ret (some (SExpr.num 0 STy.int))))
  let iteS : SStmt := SStmt.ite
    (SExpr.cmp SCmpOp.eq (SExpr.var "cap" STy.u32) (SExpr.num 0 STy.int))
    (SStmt.ret (some (SExpr.num 3 STy.int))) SStmt.skip
  let s1 : SState := ⟨env0, m, w2RingProg, STy.u32, iteS, .seq rest k⟩
  let s2 : SState := ⟨env0, m, w2RingProg, STy.u32,
    SStmt.ret (some (SExpr.num 3 STy.int)), .seq rest k⟩
  have h1 : SStep ⟨env0, m, w2RingProg, STy.u32, ringFifoInitBody, k⟩ (.step s1) := by
    unfold ringFifoInitBody s1 rest iteS
    exact SStep.seqStep
  have h2 : SStep s1 (.step s2) := by
    unfold s1 s2 iteS
    exact SStep.iteTrue hcondT
  have hrun0 : SRunN ⟨env0, m, w2RingProg, STy.u32, ringFifoInitBody, k⟩ 2
      (.step s2) :=
    SRunN.step h1 (SRunN.step h2 (SRunN.zero s2))
  refine ⟨2, SExpr.num 3 STy.int, env0, .seq rest k, ?_, ?_, ?_, ?_⟩
  · simpa [env0, s2, rest, ringFifoInitFunc, ringFifoInitBody] using hrun0
  · exact fun hr => SResumeRet.seq hr
  · rfl
  · simpa [SExpr.ty, ringFifoInitFunc] using w2_castVal_int_u32_three

theorem ring_fifo_init_body_run_ok
    (D : W2Placement) (cap : Nat) (m : Mem) (k : SCont)
    (hWF : D.WellFormed cap) (hvalid : D.toPlacement.Valid m) :
    ∃ m' : Mem,
      BodyRun w2RingProg ringFifoInitFunc
        [.ptr D.ctrl.block D.ctrl.off, .int (cap : Int)] m k (.int 0) m' ∧
      ringFifoRep D cap [] m' ∧ WithinFootprint m m' D.ctrl.footprint := by
  have hshape : w2Shape cap D := hWF.2.2
  have hcapPos : 0 < cap := hWF.1
  have hcap0 : cap ≠ 0 := Nat.ne_of_gt hcapPos
  have hcap32 : cap < 2 ^ 32 := w2_cap_lt_pow32_of_WF hWF
  let env0 : Env := Sealean.C.Source.bindParams ringFifoInitFunc.params
    [.ptr D.ctrl.block D.ctrl.off, .int (cap : Int)]
  have hctrl : env0 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env0]
    simp [ringFifoInitFunc, Sealean.C.Source.bindParams]
  have hcapEnv : env0 "cap" = some (.int (cap : Int)) := by
    dsimp [env0]
    simp [ringFifoInitFunc, Sealean.C.Source.bindParams]
  have hcond := w2_evalCond_cap_eq_zero (env := env0) (m := m) (cap := cap)
    hcapEnv hcap32
  have hcondF : Sealean.C.Source.evalCond env0 m
      (.cmp SCmpOp.eq (.var "cap" STy.u32) (.num 0 STy.int)) = .ok false := by
    rw [hcond]
    simp [hcap0]
  obtain ⟨blk1, hblk1, hbound1, hal1, hcan1⟩ := w2_shape_ctrl_data hshape hvalid
  have hbase0 : Sealean.C.Source.evalExpr env0 m
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var hctrl
  have hbound0 : D.ctrl.off + 4 ≤ blk1.size :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 8) D.ctrl.off) hbound1
  have haddr0 : Sealean.C.Source.evalAddr env0 m
      (.index (.var "ctrl" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32) =
      .ok (D.ctrl.block, D.ctrl.off) :=
    w2_evalAddr_index_num0 hbase0 hblk1
      (Nat.le_trans (Nat.le_add_right _ _) hbound1)
  have hcan01 : blk1.canWrite D.ctrl.off 4 = true :=
    w2_canWrite_sub hcan1 (by decide : 4 ≤ 8)
  have hstore0 : m.store .u32 D.ctrl.block D.ctrl.off (.int 0) =
      .ok (w2_storedU32 m blk1 D.ctrl.block D.ctrl.off 0) :=
    w2_storeU32_eq hblk1 hbound0 hal1 hcan01
  let m1 : Mem := w2_storedU32 m blk1 D.ctrl.block D.ctrl.off 0
  have hstore0' : m.store .u32 D.ctrl.block D.ctrl.off (.int 0) = .ok m1 := hstore0
  have hstoreLv0 : Sealean.C.Source.storeLValue env0 m
      (.index (.var "ctrl" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32)
      STy.int (.int 0) = .ok m1 :=
    w2_storeLValue_u32 haddr0 rfl w2_castVal_int_u32_zero hstore0'
  have hv1 : D.toPlacement.Valid m1 := w2_valid_of_store hstore0' hvalid
  obtain ⟨blk2, hblk2, hbound2, hal2, hcan2⟩ := w2_shape_ctrl_data hshape hv1
  have hbase1 : Sealean.C.Source.evalExpr env0 m1
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var hctrl
  have hbound1' : D.ctrl.off + 4 + 4 ≤ blk2.size := by
    simpa [Nat.add_assoc] using hbound2
  have hbound04 : D.ctrl.off + 4 ≤ blk2.size :=
    Nat.le_trans (Nat.le_add_right _ _) hbound1'
  have haddr1 : Sealean.C.Source.evalAddr env0 m1
      (.index (.var "ctrl" (STy.ptr STy.u32)) (.num 1 STy.int) STy.u32) =
      .ok (D.ctrl.block, D.ctrl.off + 4) :=
    w2_evalAddr_index_num1 hbase1 hblk2 hbound04
  have hal4 : (D.ctrl.off + 4) % 4 = 0 := by
    rw [Nat.add_mod, hal2]
  have hcan4 : blk2.canWrite (D.ctrl.off + 4) 4 = true := by
    have h := w2_canWrite_step (o := D.ctrl.off) (d := 4) (len := 4) hcan2
    simpa using h
  have hstore1 : m1.store .u32 D.ctrl.block (D.ctrl.off + 4) (.int 0) =
      .ok (w2_storedU32 m1 blk2 D.ctrl.block (D.ctrl.off + 4) 0) :=
    w2_storeU32_eq hblk2 hbound1' hal4 hcan4
  let m2 : Mem := w2_storedU32 m1 blk2 D.ctrl.block (D.ctrl.off + 4) 0
  have hstore1' : m1.store .u32 D.ctrl.block (D.ctrl.off + 4) (.int 0) = .ok m2 := hstore1
  have hstoreLv1 : Sealean.C.Source.storeLValue env0 m1
      (.index (.var "ctrl" (STy.ptr STy.u32)) (.num 1 STy.int) STy.u32)
      STy.int (.int 0) = .ok m2 :=
    w2_storeLValue_u32 haddr1 rfl w2_castVal_int_u32_zero hstore1'
  have hv2 : D.toPlacement.Valid m2 := w2_valid_of_store hstore1' hv1
  have hfp1 : WithinFootprint m m1 D.ctrl.footprint :=
    w2_store_within_ctrl hshape hstore0' (Nat.le_refl _)
      (Nat.add_le_add_left (by decide : 4 ≤ 8) _)
  have hfp2 : WithinFootprint m1 m2 D.ctrl.footprint := by
    apply w2_store_within_ctrl hshape hstore1'
    · exact Nat.le_add_right _ _
    · simpa [Nat.add_assoc] using Nat.le_refl (D.ctrl.off + 8)
  have hfp12 : WithinFootprint m m2 D.ctrl.footprint :=
    WithinFootprint.trans hfp1 hfp2
  have hword1 : wordAt m1 ⟨D.ctrl.block, D.ctrl.off, 4⟩ = some 0 :=
    w2_wordAt_store_self (r := ⟨D.ctrl.block, D.ctrl.off, 4⟩) hblk1 hbound0 hal1
      hstore0' (by decide) (by decide)
  have houtHead : ∀ i, i < 4 →
      Loc.mk D.ctrl.block (D.ctrl.off + i) ∉
        Footprint.range D.ctrl.block (D.ctrl.off + 4) 4 := by
    intro i hi hmem
    rw [Footprint.mem_range_iff] at hmem
    obtain ⟨_, hle, _⟩ := hmem
    dsimp only at hle
    have h4i : 4 ≤ i := by
      have hle' : D.ctrl.off + 4 ≤ D.ctrl.off + i := by simpa using hle
      exact Nat.le_of_add_le_add_left hle'
    exact (Nat.not_lt.mpr h4i) hi
  have hhead : w2CtlHead m2 D = some 0 := by
    unfold w2CtlHead
    rw [w2_wordAt_region m2 ⟨D.ctrl.block, D.ctrl.off, 4⟩]
    rw [w2_wordAt_store_other (m := m1) (m1 := m2)
      (rstore := ⟨D.ctrl.block, D.ctrl.off + 4, 4⟩)
      (r := ⟨D.ctrl.block, D.ctrl.off, 4⟩) hstore1' houtHead]
    exact hword1
  have hword2 : wordAt m2 ⟨D.ctrl.block, D.ctrl.off + 4, 4⟩ = some 0 :=
    w2_wordAt_store_self (r := ⟨D.ctrl.block, D.ctrl.off + 4, 4⟩)
      hblk2 hbound1' hal4 hstore1' (by decide) (by decide)
  have hcount : w2CtlCount m2 D = some (0 : Nat) := by
    unfold w2CtlCount
    rw [w2_wordAt_region m2 ⟨D.ctrl.block, D.ctrl.off + 4, 4⟩]
    exact hword2
  have hrep : ringFifoRep D cap [] m2 := by
    refine ⟨0, ?_⟩
    refine ⟨hWF, hv2, ?_, hcapPos, ?_, ?_, ?_⟩
    · exact Nat.zero_le _
    · exact hhead
    · simpa using hcount
    · intro j hj
      simp at hj
  let B : SStmt := SStmt.assign
    (SLValue.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 0 STy.int) STy.u32)
    (SExpr.num 0 STy.int)
  let C : SStmt := SStmt.assign
    (SLValue.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32)
    (SExpr.num 0 STy.int)
  let Dret : SStmt := SStmt.ret (some (SExpr.num 0 STy.int))
  let restBC : SStmt := SStmt.seq B (SStmt.seq C Dret)
  let iteS : SStmt := SStmt.ite
    (SExpr.cmp SCmpOp.eq (SExpr.var "cap" STy.u32) (SExpr.num 0 STy.int))
    (SStmt.ret (some (SExpr.num 3 STy.int))) SStmt.skip
  let s1 : SState := ⟨env0, m, w2RingProg, STy.u32, iteS, .seq restBC k⟩
  let s2 : SState := ⟨env0, m, w2RingProg, STy.u32, .skip, .seq restBC k⟩
  let s3 : SState := ⟨env0, m, w2RingProg, STy.u32, restBC, k⟩
  let s4 : SState := ⟨env0, m, w2RingProg, STy.u32, B, .seq (SStmt.seq C Dret) k⟩
  let s5 : SState := ⟨env0, m1, w2RingProg, STy.u32, SStmt.seq C Dret, k⟩
  let s6 : SState := ⟨env0, m1, w2RingProg, STy.u32, C, .seq Dret k⟩
  let s7 : SState := ⟨env0, m2, w2RingProg, STy.u32, Dret, k⟩
  have h1 : SStep ⟨env0, m, w2RingProg, STy.u32, ringFifoInitBody, k⟩ (.step s1) := by
    unfold ringFifoInitBody s1 restBC iteS B C Dret
    exact SStep.seqStep
  have h2 : SStep s1 (.step s2) := by
    unfold s1 s2 iteS
    exact SStep.iteFalse hcondF
  have h3 : SStep s2 (.step s3) := by
    unfold s2 s3
    exact SStep.skipStep SResume.seq
  have h4 : SStep s3 (.step s4) := by
    unfold s3 s4 restBC B C Dret
    exact SStep.seqStep
  have h5 : SStep s4 (.step s5) := by
    unfold s4 s5 B
    exact SStep.assignHeap (he := rfl) (hs := hstoreLv0) SResume.seq
  have h6 : SStep s5 (.step s6) := by
    unfold s5 s6
    exact SStep.seqStep
  have h7 : SStep s6 (.step s7) := by
    unfold s6 s7 C
    exact SStep.assignHeap (he := rfl) (hs := hstoreLv1) SResume.seq
  have hrun0 : SRunN ⟨env0, m, w2RingProg, STy.u32, ringFifoInitBody, k⟩ 7
      (.step s7) :=
    SRunN.step h1 (SRunN.step h2 (SRunN.step h3 (SRunN.step h4
      (SRunN.step h5 (SRunN.step h6 (SRunN.step h7 (SRunN.zero s7)))))))
  refine ⟨m2, ?_, hrep, hfp12⟩
  refine ⟨7, SExpr.num 0 STy.int, env0, k, ?_, w2_retPass_refl k, rfl, ?_⟩
  · simpa [env0, s7, Dret, ringFifoInitFunc, ringFifoInitBody, restBC, iteS, B, C]
      using hrun0
  · simpa [SExpr.ty, ringFifoInitFunc] using w2_castVal_int_u32_zero

theorem ring_fifo_size_body_run
    (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem) (k : SCont)
    (hrep : ringFifoRep D cap q m) :
    BodyRun w2RingProg ringFifoSizeFunc
      [.ptr D.ctrl.block D.ctrl.off] m k (.int (q.length : Int)) m := by
  have hq32 : q.length < 2 ^ 32 := w2_length_lt_pow32 hrep
  obtain ⟨head, hAt⟩ := hrep
  rcases hAt with ⟨hWF, hvalid, hlenq, hheadLt, hhead, hcount, hslots⟩
  have hshape : w2Shape cap D := hWF.2.2
  let env0 : Env := Sealean.C.Source.bindParams ringFifoSizeFunc.params
    [.ptr D.ctrl.block D.ctrl.off]
  have hctrl : env0 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env0]
    simp [ringFifoSizeFunc, Sealean.C.Source.bindParams]
  have hbase : Sealean.C.Source.evalExpr env0 m
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var hctrl
  obtain ⟨blk, hblk, hbound, _, _⟩ := w2_shape_ctrl_data hshape hvalid
  obtain ⟨hload, _, _⟩ := w2_w2WordAt_data (b := D.ctrl.block) (o := D.ctrl.off + 4)
    (x := q.length) hcount
  have haddr := w2_evalExpr_index_num1 hbase hblk
    (w2_ctrl_bound4 hbound) hload
  have hcast : castVal (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32).ty STy.u32 (.int (q.length : Int)) =
      .ok (.int (q.length : Int)) := by
    simpa [SExpr.ty] using w2_castVal_u32_u32_range (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hq32)
  let e : SExpr := SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
    (SExpr.num 1 STy.int) STy.u32
  let s0 : SState := ⟨env0, m, w2RingProg, STy.u32, .ret (some e), k⟩
  have hrun0 : SRunN s0 0 (.step s0) := SRunN.zero s0
  refine ⟨0, e, env0, k, ?_, w2_retPass_refl k, ?_, hcast⟩
  · simpa [s0, env0, e, ringFifoSizeFunc, ringFifoSizeBody] using hrun0
  · exact haddr

theorem ring_fifo_push_body_run_ok
    (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem)
    (k : SCont) (w : Nat)
    (hrep : ringFifoRep D cap q m) (hlt : q.length < cap) (hw : w < 2 ^ 32) :
    ∃ m' : Mem,
      BodyRun w2RingProg ringFifoPushFunc
        [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
         .int (cap : Int), .int (w : Int)] m k (.int 0) m' ∧
      ringFifoRep D cap (q ++ [w]) m' ∧
      WithinFootprint m m' (w2DataFootprint D) := by
  obtain ⟨head, hAt⟩ := hrep
  rcases hAt with ⟨hWF, hvalid, hlenq, hheadLt, hhead, hcount, hslots⟩
  have hshape : w2Shape cap D := hWF.2.2
  have hcapPos : 0 < cap := hWF.1
  have hcap0 : cap ≠ 0 := Nat.ne_of_gt hcapPos
  have hcap32 : cap < 2 ^ 32 := w2_cap_lt_pow32_of_WF hWF
  have hq32 : q.length < 2 ^ 32 := Nat.lt_of_le_of_lt hlenq hcap32
  have hq1_32 : q.length + 1 < 2 ^ 32 := by
    have : q.length + 1 ≤ cap := Nat.succ_le_of_lt hlt
    exact Nat.lt_of_le_of_lt this hcap32
  have hhead32 : head < 2 ^ 32 := Nat.lt_of_lt_of_le hheadLt (Nat.le_of_lt hcap32)
  let env0 : Env := Sealean.C.Source.bindParams ringFifoPushFunc.params
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int (cap : Int), .int (w : Int)]
  have henvSlots : env0 "slots" = some (.ptr D.slots.block D.slots.off) := by
    dsimp [env0]; simp [ringFifoPushFunc, Sealean.C.Source.bindParams]
  have henvCtrl : env0 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env0]; simp [ringFifoPushFunc, Sealean.C.Source.bindParams]
  have henvCap : env0 "cap" = some (.int (cap : Int)) := by
    dsimp [env0]; simp [ringFifoPushFunc, Sealean.C.Source.bindParams]
  have henvV : env0 "v" = some (.int (w : Int)) := by
    dsimp [env0]; simp [ringFifoPushFunc, Sealean.C.Source.bindParams]
  -- declaration of head
  have hbaseCtrl0 : Sealean.C.Source.evalExpr env0 m
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var henvCtrl
  obtain ⟨blkC0, hblkC0, hboundC0, halC0, hcanC0⟩ := w2_shape_ctrl_data hshape hvalid
  have hheadW : w2WordAt m D.ctrl.block D.ctrl.off = some head := hhead
  obtain ⟨hloadHead, _, _⟩ := w2_w2WordAt_data (b := D.ctrl.block)
    (o := D.ctrl.off) (x := head) hheadW
  have heHead0 : Sealean.C.Source.evalExpr env0 m
      (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32) = .ok (.int (head : Int)) :=
    w2_evalExpr_index_num0 hbaseCtrl0 hblkC0
      (Nat.le_trans (Nat.le_add_right _ _) hboundC0) hloadHead
  have hcastHead0 : castVal (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 0 STy.int) STy.u32).ty STy.u32 (.int (head : Int)) =
      .ok (.int (head : Int)) := by
    simpa [SExpr.ty] using w2_castVal_u32_u32_range (Int.natCast_nonneg head)
      (by rw [w2_pow32_cast]; exact_mod_cast hhead32)
  let env1 : Env := Env.update env0 "head" (.int (head : Int))
  have henv1Ctrl : env1 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env1]
    rw [w2_env_update_ne env0 (by decide : ("ctrl" : String) ≠ "head")]
    exact henvCtrl
  -- declaration of count
  have hbaseCtrl1 : Sealean.C.Source.evalExpr env1 m
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var henv1Ctrl
  obtain ⟨blkC1, hblkC1, hboundC1, halC1, hcanC1⟩ := w2_shape_ctrl_data hshape hvalid
  have hcountW : w2WordAt m D.ctrl.block (D.ctrl.off + 4) = some q.length := hcount
  obtain ⟨hloadCount, _, _⟩ := w2_w2WordAt_data (b := D.ctrl.block)
    (o := D.ctrl.off + 4) (x := q.length) hcountW
  have heCount1 : Sealean.C.Source.evalExpr env1 m
      (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 1 STy.int) STy.u32) = .ok (.int (q.length : Int)) :=
    w2_evalExpr_index_num1 hbaseCtrl1 hblkC1
      (w2_ctrl_bound4 hboundC1) hloadCount
  have hcastCount1 : castVal (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32).ty STy.u32 (.int (q.length : Int)) =
      .ok (.int (q.length : Int)) := by
    simpa [SExpr.ty] using w2_castVal_u32_u32_range (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hq32)
  let env2 : Env := Env.update env1 "count" (.int (q.length : Int))
  -- declaration of idx
  have heZero2 : Sealean.C.Source.evalExpr env2 m (SExpr.num 0 STy.int) =
      .ok (.int ((0 : Nat) : Int)) := rfl
  have hcastZero : castVal (SExpr.num 0 STy.int).ty STy.u32
      (.int ((0 : Nat) : Int)) = .ok (.int ((0 : Nat) : Int)) := by
    simpa [SExpr.ty] using w2_castVal_int_u32_zero
  let env3 : Env := Env.update env2 "idx" (.int ((0 : Nat) : Int))
  have henv3Head : env3 "head" = some (.int (head : Int)) := by
    dsimp [env3, env2, env1]; simp [Env.update]
  have henv3Count : env3 "count" = some (.int (q.length : Int)) := by
    dsimp [env3, env2, env1]; simp [Env.update]
  have henv3Cap : env3 "cap" = some (.int (cap : Int)) := by
    dsimp [env3, env2, env1]; simp [Env.update, henvCap]
  have hcondCap : Sealean.C.Source.evalCond env3 m
      (.cmp SCmpOp.eq (SExpr.var "cap" STy.u32) (SExpr.num 0 STy.int)) = .ok false := by
    rw [w2_evalCond_cap_eq_zero (env := env3) (m := m) (cap := cap) henv3Cap hcap32]
    simp [hcap0]
  have hcondFull : Sealean.C.Source.evalCond env3 m
      (.cmp SCmpOp.ge (SExpr.var "count" STy.u32) (SExpr.var "cap" STy.u32)) = .ok false := by
    rw [w2_evalCond_ge_count_cap (env := env3) (m := m)
      (count := q.length) (cap := cap) henv3Count henv3Cap hq32 hcap32]
    have hnot : ¬ cap ≤ q.length := by omega
    rw [decide_eq_false_iff_not.mpr hnot]
  -- idx = (head + count) % cap
  let kIdx : Nat := (head + q.length) % cap
  have hkLt : kIdx < cap := Nat.mod_lt _ hcapPos
  have hk32 : kIdx < 2 ^ 32 := Nat.lt_of_lt_of_le hkLt (Nat.le_of_lt hcap32)
  have hsum32 : head + q.length < 2 ^ 32 := by
    have hcap31 : cap < 2 ^ 31 := hWF.2.1
    omega
  have heHeadVar3 : Sealean.C.Source.evalExpr env3 m
      (.var "head" STy.u32) = .ok (.int (head : Int)) := w2_evalExpr_var henv3Head
  have heCountVar3 : Sealean.C.Source.evalExpr env3 m
      (.var "count" STy.u32) = .ok (.int (q.length : Int)) :=
    w2_evalExpr_var henv3Count
  have heAddHC : Sealean.C.Source.evalExpr env3 m
      (SExpr.arith SArithOp.add (SExpr.var "head" STy.u32)
        (SExpr.var "count" STy.u32) STy.u32) =
      .ok (.int ((head + q.length : Nat) : Int)) :=
    w2_evalExpr_arith_add_u32 heHeadVar3 heCountVar3 rfl rfl hhead32 hq32 hsum32
  have heCapVar3 : Sealean.C.Source.evalExpr env3 m
      (.var "cap" STy.u32) = .ok (.int (cap : Int)) := w2_evalExpr_var henv3Cap
  have heMod : Sealean.C.Source.evalExpr env3 m
      (SExpr.arith SArithOp.mod
        (SExpr.arith SArithOp.add (SExpr.var "head" STy.u32)
          (SExpr.var "count" STy.u32) STy.u32)
        (SExpr.var "cap" STy.u32) STy.u32) =
      .ok (.int ((kIdx : Nat) : Int)) := by
    simpa [kIdx] using
      w2_evalExpr_arith_mod_u32
        (a := SExpr.arith SArithOp.add (SExpr.var "head" STy.u32)
          (SExpr.var "count" STy.u32) STy.u32)
        (b := SExpr.var "cap" STy.u32)
        (x := head + q.length) (y := cap) heAddHC heCapVar3 rfl rfl
        hcapPos hsum32 hcap32
  have hcastIdx : castVal (SExpr.arith SArithOp.mod
      (SExpr.arith SArithOp.add (SExpr.var "head" STy.u32)
        (SExpr.var "count" STy.u32) STy.u32)
      (SExpr.var "cap" STy.u32) STy.u32).ty STy.u32 (.int ((kIdx : Nat) : Int)) =
      .ok (.int ((kIdx : Nat) : Int)) := by
    simpa [SExpr.ty] using w2_castVal_u32_u32_range (Int.natCast_nonneg kIdx)
      (by rw [w2_pow32_cast]; exact_mod_cast hk32)
  let env4 : Env := Env.update env3 "idx" (.int (kIdx : Int))
  have henv4Slots : env4 "slots" = some (.ptr D.slots.block D.slots.off) := by
    dsimp [env4, env3, env2, env1]; simp [Env.update, henvSlots]
  have henv4Ctrl : env4 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env4, env3, env2, env1]; simp [Env.update, henvCtrl]
  have henv4Cap : env4 "cap" = some (.int (cap : Int)) := by
    dsimp [env4, env3, env2, env1]; simp [Env.update, henvCap]
  have henv4V : env4 "v" = some (.int (w : Int)) := by
    dsimp [env4, env3, env2, env1]; simp [Env.update, henvV]
  have henv4Count : env4 "count" = some (.int (q.length : Int)) := by
    dsimp [env4, env3, env2, env1]; simp [Env.update]
  have henv4Idx : env4 "idx" = some (.int (kIdx : Int)) :=
    w2_env_update_self env3 "idx" _
  -- write slots[idx] = v
  have hbaseSlots4 : Sealean.C.Source.evalExpr env4 m
      (.var "slots" (STy.ptr STy.u32)) = .ok (.ptr D.slots.block D.slots.off) :=
    w2_evalExpr_var henv4Slots
  have heIdxVar4 : Sealean.C.Source.evalExpr env4 m
      (.var "idx" STy.u32) = .ok (.int (kIdx : Int)) := w2_evalExpr_var henv4Idx
  obtain ⟨blkS, hblkS, hboundS, halS, hcanS⟩ := w2_shape_slots_data hshape hvalid
  have hboundSlotSelf : D.slots.off + 4 * kIdx + 4 ≤ blkS.size := by
    have h4 : 4 * kIdx + 4 ≤ 4 * cap := w2_four_mul_succ_le hkLt
    have h2 := Nat.add_le_add_left h4 D.slots.off
    simpa [Nat.add_assoc] using Nat.le_trans h2 hboundS
  have hboundSlot : D.slots.off + 4 * kIdx ≤ blkS.size :=
    Nat.le_trans (Nat.le_add_right _ 4) hboundSlotSelf
  have haddrSlots : Sealean.C.Source.evalAddr env4 m
      (.index (SExpr.var "slots" (STy.ptr STy.u32))
        (SExpr.var "idx" STy.u32) STy.u32) =
      .ok (D.slots.block, D.slots.off + 4 * kIdx) :=
    w2_evalAddr_index_u32 hbaseSlots4 heIdxVar4 rfl hk32 hblkS hboundSlot
  have heVVar : Sealean.C.Source.evalExpr env4 m
      (.var "v" STy.u32) = .ok (.int (w : Int)) := w2_evalExpr_var henv4V
  have hcastW : castVal STy.u32 STy.u32 (.int (w : Int)) = .ok (.int (w : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg w)
      (by rw [w2_pow32_cast]; exact_mod_cast hw)
  have halSlot : (D.slots.off + 4 * kIdx) % 4 = 0 := w2_mod4_slot halS
  have hcanSlot : blkS.canWrite (D.slots.off + 4 * kIdx) 4 = true :=
    w2_canWrite_slice (o := D.slots.off) (off := 4 * kIdx) (len := 4)
      (w2_canWrite_sub hcanS (w2_four_mul_succ_le hkLt))
  have hstoreSlots : m.store .u32 D.slots.block (D.slots.off + 4 * kIdx)
      (.int (w : Int)) =
      .ok (w2_storedU32 m blkS D.slots.block (D.slots.off + 4 * kIdx) (w : Int)) :=
    w2_storeU32_eq hblkS hboundSlotSelf halSlot hcanSlot
  let mA : Mem := w2_storedU32 m blkS D.slots.block (D.slots.off + 4 * kIdx) (w : Int)
  have hstoreSlots' : m.store .u32 D.slots.block (D.slots.off + 4 * kIdx)
      (.int (w : Int)) = .ok mA := hstoreSlots
  have hstoreLvSlots : Sealean.C.Source.storeLValue env4 m
      (.index (SExpr.var "slots" (STy.ptr STy.u32))
        (SExpr.var "idx" STy.u32) STy.u32)
      STy.u32 (.int (w : Int)) = .ok mA :=
    w2_storeLValue_u32 haddrSlots rfl hcastW hstoreSlots'
  have hvA : D.toPlacement.Valid mA := w2_valid_of_store hstoreSlots' hvalid
  -- write ctrl[1] = count + 1
  have hbaseCtrlA : Sealean.C.Source.evalExpr env4 mA
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var henv4Ctrl
  have heCountVar4 : Sealean.C.Source.evalExpr env4 mA
      (.var "count" STy.u32) = .ok (.int (q.length : Int)) :=
    w2_evalExpr_var henv4Count
  have heArith : Sealean.C.Source.evalExpr env4 mA
      (SExpr.arith SArithOp.add (SExpr.var "count" STy.u32)
        (SExpr.num 1 STy.int) STy.u32) =
      .ok (.int ((q.length + 1 : Nat) : Int)) :=
    w2_evalExpr_add_nat_to (base := .var "count" STy.u32) (x := (q.length : Int))
      (d := 1) (res := q.length + 1) heCountVar4 rfl (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hq32)
      w2_castVal_int_u32_one w2_normalize32_one
      (w2_norm_add_nat_cast (a := q.length) (d := 1) hq1_32)
  have hcastArith : castVal (SExpr.arith SArithOp.add (SExpr.var "count" STy.u32)
      (SExpr.num 1 STy.int) STy.u32).ty STy.u32
      (.int ((q.length + 1 : Nat) : Int)) =
      .ok (.int ((q.length + 1 : Nat) : Int)) := by
    have h := w2_castVal_u32_u32_range (x := ((q.length + 1 : Nat) : Int))
      (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hq1_32)
    simpa only [SExpr.ty] using h
  obtain ⟨blkC, hblkC, hboundC, halC, hcanC⟩ := w2_shape_ctrl_data hshape hvA
  have hboundC4 : D.ctrl.off + 4 ≤ blkC.size := w2_ctrl_bound4 hboundC
  have haddrCtrl : Sealean.C.Source.evalAddr env4 mA
      (.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 1 STy.int) STy.u32) =
      .ok (D.ctrl.block, D.ctrl.off + 4) :=
    w2_evalAddr_index_num1 hbaseCtrlA hblkC hboundC4
  have halCtrl4 : (D.ctrl.off + 4) % 4 = 0 := w2_mod4_add4 halC
  have hcanCtrl4 : blkC.canWrite (D.ctrl.off + 4) 4 = true := by
    have h := w2_canWrite_step (o := D.ctrl.off) (d := 4) (len := 4) hcanC
    simpa using h
  have hboundCtrl4 : D.ctrl.off + 4 + 4 ≤ blkC.size := by
    simpa [Nat.add_assoc] using hboundC
  have hstoreCtrl : mA.store .u32 D.ctrl.block (D.ctrl.off + 4)
      (.int ((q.length + 1 : Nat) : Int)) =
      .ok (w2_storedU32 mA blkC D.ctrl.block (D.ctrl.off + 4)
        ((q.length + 1 : Nat) : Int)) :=
    w2_storeU32_eq hblkC hboundCtrl4 halCtrl4 hcanCtrl4
  let m2 : Mem := w2_storedU32 mA blkC D.ctrl.block (D.ctrl.off + 4)
    ((q.length + 1 : Nat) : Int)
  have hstoreCtrl' : mA.store .u32 D.ctrl.block (D.ctrl.off + 4)
      (.int ((q.length + 1 : Nat) : Int)) = .ok m2 := hstoreCtrl
  have hstoreLvCtrl : Sealean.C.Source.storeLValue env4 mA
      (.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 1 STy.int) STy.u32)
      STy.u32 (.int ((q.length + 1 : Nat) : Int)) = .ok m2 :=
    w2_storeLValue_u32 haddrCtrl rfl hcastArith hstoreCtrl'
  have hv2 : D.toPlacement.Valid m2 := w2_valid_of_store hstoreCtrl' hvA
  -- final representation
  have hheadA : w2CtlHead mA D = some head :=
    (w2_ctlHead_slot_store hshape hstoreSlots' hkLt).trans hhead
  have hheadM2 : w2CtlHead m2 D = some head := by
    have hout : ∀ i, i < 4 →
        Loc.mk D.ctrl.block (D.ctrl.off + i) ∉
          Footprint.range D.ctrl.block (D.ctrl.off + 4) 4 := by
      intro i hi hmem
      rw [Footprint.mem_range_iff] at hmem
      obtain ⟨_, hle, _⟩ := hmem
      dsimp only at hle
      have h4i : 4 ≤ i := by
        have hle' : D.ctrl.off + 4 ≤ D.ctrl.off + i := by simpa using hle
        exact Nat.le_of_add_le_add_left hle'
      exact (Nat.not_lt.mpr h4i) hi
    have hmath := w2_wordAt_store_other (m := mA) (m1 := m2)
      (rstore := ⟨D.ctrl.block, D.ctrl.off + 4, 4⟩)
      (r := ⟨D.ctrl.block, D.ctrl.off, 4⟩) hstoreCtrl' hout
    have hwordA : wordAt mA ⟨D.ctrl.block, D.ctrl.off, 4⟩ = some head := by
      unfold w2CtlHead at hheadA
      rw [w2_wordAt_region mA ⟨D.ctrl.block, D.ctrl.off, 4⟩] at hheadA
      exact hheadA
    unfold w2CtlHead
    rw [w2_wordAt_region m2 ⟨D.ctrl.block, D.ctrl.off, 4⟩]
    rw [hmath]
    exact hwordA
  have hcountFinal : w2CtlCount m2 D = some (q ++ [w]).length := by
    have hself := w2_wordAt_store_self (r := ⟨D.ctrl.block, D.ctrl.off + 4, 4⟩)
      hblkC hboundCtrl4 halCtrl4 hstoreCtrl' (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hq1_32)
    have hto : (((q.length + 1 : Nat) : Int)).toNat = q.length + 1 :=
      w2_int_toNat_ofNat _
    have hlenApp : (q ++ [w]).length = q.length + 1 := by simp
    unfold w2CtlCount
    rw [w2_wordAt_region m2 ⟨D.ctrl.block, D.ctrl.off + 4, 4⟩, hself]
    simp [hto, hlenApp]
  have hslots2 : ∀ j (hj : j < (q ++ [w]).length),
      w2SlotWord m2 D (FifoLayout.slotIndex .ring head j cap) =
        some ((q ++ [w]).get ⟨j, hj⟩) := by
    intro j hj
    by_cases hjlt : j < q.length
    · have hJlt : FifoLayout.slotIndex .ring head j cap < cap :=
        Compare.ring_slotIndex_lt head j cap hcapPos
      have hJneK : FifoLayout.slotIndex .ring head j cap ≠ kIdx := by
        intro heqK
        have hkDef : kIdx = FifoLayout.slotIndex .ring head q.length cap := rfl
        rw [hkDef] at heqK
        have hinj := ring_slotIndex_injective hcapPos hheadLt
          (Nat.lt_of_lt_of_le hjlt hlenq) hlt heqK
        omega
      have hA : w2SlotWord mA D (FifoLayout.slotIndex .ring head j cap) =
          w2SlotWord m D (FifoLayout.slotIndex .ring head j cap) :=
        w2_slotWord_store_other (D := D) (k := kIdx)
          (j := FifoLayout.slotIndex .ring head j cap) (z := (w : Int))
          hstoreSlots' hJneK
      have h2 : w2SlotWord m2 D (FifoLayout.slotIndex .ring head j cap) =
          w2SlotWord mA D (FifoLayout.slotIndex .ring head j cap) :=
        w2_slotWord_ctrl_store hshape hstoreCtrl' hJlt
      have hold := hslots j hjlt
      have hget : (q ++ [w]).get ⟨j, hj⟩ = q.get ⟨j, hjlt⟩ := by
        rw [List.get_eq_getElem, List.get_eq_getElem]
        exact List.getElem_append_left hjlt
      rw [h2, hA, hold, hget]
    · have hjEq : j = q.length := by
        have hlenApp : (q ++ [w]).length = q.length + 1 := by simp
        omega
      subst j
      change w2SlotWord m2 D kIdx = some ((q ++ [w]).get ⟨q.length, hj⟩)
      have hselfA : w2SlotWord mA D kIdx = some w := by
        have hword := w2_wordAt_store_self
          (r := ⟨D.slots.block, D.slots.off + 4 * kIdx, 4⟩)
          hblkS hboundSlotSelf halSlot hstoreSlots' (Int.natCast_nonneg w)
          (by rw [w2_pow32_cast]; exact_mod_cast hw)
        have hto : ((w : Nat) : Int).toNat = w := w2_int_toNat_ofNat w
        unfold w2SlotWord
        rw [w2_wordAt_region mA ⟨D.slots.block, D.slots.off + 4 * kIdx, 4⟩]
        simpa [hto] using hword
      have h2 : w2SlotWord m2 D kIdx = w2SlotWord mA D kIdx :=
        w2_slotWord_ctrl_store hshape hstoreCtrl' hkLt
      have hget : (q ++ [w]).get ⟨q.length, hj⟩ = w := by
        rw [List.get_eq_getElem]
        simp [List.getElem_append_right (h₁ := Nat.le_refl q.length)]
      rw [h2, hselfA, hget]
  have hrep2 : ringFifoRep D cap (q ++ [w]) m2 := by
    refine ⟨head, ?_⟩
    refine ⟨hWF, hv2, ?_, hheadLt, hheadM2, hcountFinal, hslots2⟩
    have hlenApp : (q ++ [w]).length = q.length + 1 := by simp
    rw [hlenApp]
    exact Nat.succ_le_of_lt hlt
  have hfpSlots : WithinFootprint m mA D.slots.footprint := by
    apply w2_store_within_slots hshape hstoreSlots'
    · exact Nat.le_add_right _ _
    · have h1 : 4 * kIdx + 4 ≤ 4 * cap := w2_four_mul_succ_le hkLt
      have h2 := Nat.add_le_add_left h1 D.slots.off
      simpa [Nat.add_assoc] using h2
  have hfpCtrl : WithinFootprint mA m2 D.ctrl.footprint := by
    apply w2_store_within_ctrl hshape hstoreCtrl'
    · exact Nat.le_add_right _ _
    · simpa [Nat.add_assoc] using Nat.le_refl (D.ctrl.off + 8)
  have hfpFinal : WithinFootprint m m2 (w2DataFootprint D) := by
    have h1 : WithinFootprint m mA (w2DataFootprint D) :=
      hfpSlots.mono (w2_slots_subset_data D)
    have h2 : WithinFootprint mA m2 (w2DataFootprint D) :=
      hfpCtrl.mono (w2_ctrl_subset_data D)
    exact WithinFootprint.trans h1 h2
  -- run
  let s0 : SState := ⟨env0, m, w2RingProg, STy.u32, ringFifoPushBody, k⟩
  let s1 : SState := ⟨env0, m, w2RingProg, STy.u32, ringPushDeclHead,
    .seq ringPushRest0 k⟩
  let s2 : SState := ⟨env1, m, w2RingProg, STy.u32, ringPushRest0, k⟩
  let s3 : SState := ⟨env1, m, w2RingProg, STy.u32, ringPushDeclCount,
    .seq ringPushRest1 k⟩
  let s4 : SState := ⟨env2, m, w2RingProg, STy.u32, ringPushRest1, k⟩
  let s5 : SState := ⟨env2, m, w2RingProg, STy.u32, ringPushDeclIdx,
    .seq ringPushRest2 k⟩
  let s6 : SState := ⟨env3, m, w2RingProg, STy.u32, ringPushRest2, k⟩
  let s7 : SState := ⟨env3, m, w2RingProg, STy.u32, ringPushIteCap,
    .seq ringPushRest3 k⟩
  let s8 : SState := ⟨env3, m, w2RingProg, STy.u32, .skip,
    .seq ringPushRest3 k⟩
  let s9 : SState := ⟨env3, m, w2RingProg, STy.u32, ringPushRest3, k⟩
  let s10 : SState := ⟨env3, m, w2RingProg, STy.u32, ringPushIteFull,
    .seq ringPushRest4 k⟩
  let s11 : SState := ⟨env3, m, w2RingProg, STy.u32, .skip,
    .seq ringPushRest4 k⟩
  let s12 : SState := ⟨env3, m, w2RingProg, STy.u32, ringPushRest4, k⟩
  let s13 : SState := ⟨env3, m, w2RingProg, STy.u32, ringPushAssignIdx,
    .seq ringPushRest5 k⟩
  let s14 : SState := ⟨env4, m, w2RingProg, STy.u32, ringPushRest5, k⟩
  let s15 : SState := ⟨env4, m, w2RingProg, STy.u32, ringPushAssignSlots,
    .seq ringPushRest6 k⟩
  let s16 : SState := ⟨env4, mA, w2RingProg, STy.u32, ringPushRest6, k⟩
  let s17 : SState := ⟨env4, mA, w2RingProg, STy.u32, ringPushAssignCtrl,
    .seq ringPushRet0 k⟩
  let s18 : SState := ⟨env4, m2, w2RingProg, STy.u32, ringPushRet0, k⟩
  have h1 : SStep s0 (.step s1) := by
    rw [show s0 = ⟨env0, m, w2RingProg, STy.u32, ringFifoPushBody, k⟩ from rfl]
    rw [ringPushBody_decomp]
    exact SStep.seqStep
  have h2 : SStep s1 (.step s2) := by
    unfold s1 s2 ringPushDeclHead
    exact SStep.declOk (he := heHead0) (hc := hcastHead0) SResume.seq
  have h3 : SStep s2 (.step s3) := by
    unfold s2 s3 ringPushRest0
    exact SStep.seqStep
  have h4 : SStep s3 (.step s4) := by
    unfold s3 s4 ringPushDeclCount
    exact SStep.declOk (he := heCount1) (hc := hcastCount1) SResume.seq
  have h5 : SStep s4 (.step s5) := by
    unfold s4 s5 ringPushRest1
    exact SStep.seqStep
  have h6 : SStep s5 (.step s6) := by
    unfold s5 s6 ringPushDeclIdx
    exact SStep.declOk (he := heZero2) (hc := hcastZero) SResume.seq
  have h7 : SStep s6 (.step s7) := by
    unfold s6 s7 ringPushRest2
    exact SStep.seqStep
  have h8 : SStep s7 (.step s8) := by
    unfold s7 s8 ringPushIteCap
    exact SStep.iteFalse hcondCap
  have h9 : SStep s8 (.step s9) := by
    unfold s8 s9
    exact SStep.skipStep SResume.seq
  have h10 : SStep s9 (.step s10) := by
    unfold s9 s10 ringPushRest3
    exact SStep.seqStep
  have h11 : SStep s10 (.step s11) := by
    unfold s10 s11 ringPushIteFull
    exact SStep.iteFalse hcondFull
  have h12 : SStep s11 (.step s12) := by
    unfold s11 s12
    exact SStep.skipStep SResume.seq
  have h13 : SStep s12 (.step s13) := by
    unfold s12 s13 ringPushRest4
    exact SStep.seqStep
  have h14 : SStep s13 (.step s14) := by
    unfold s13 s14 ringPushAssignIdx
    exact SStep.assignLocal (he := heMod) (hc := hcastIdx) SResume.seq
  have h15 : SStep s14 (.step s15) := by
    unfold s14 s15 ringPushRest5
    exact SStep.seqStep
  have h16 : SStep s15 (.step s16) := by
    unfold s15 s16 ringPushAssignSlots
    exact SStep.assignHeap (he := heVVar) (hs := hstoreLvSlots) SResume.seq
  have h17 : SStep s16 (.step s17) := by
    unfold s16 s17 ringPushRest6
    exact SStep.seqStep
  have h18 : SStep s17 (.step s18) := by
    unfold s17 s18 ringPushAssignCtrl
    exact SStep.assignHeap (he := heArith) (hs := hstoreLvCtrl) SResume.seq
  have hrun4 : SRunN s0 4 (.step s4) :=
    SRunN.step h1 (SRunN.step h2 (SRunN.step h3 (SRunN.step h4 (SRunN.zero s4))))
  have hrun8 : SRunN s0 8 (.step s8) :=
    w2_runN_append hrun4
      (SRunN.step h5 (SRunN.step h6 (SRunN.step h7 (SRunN.step h8 (SRunN.zero s8)))))
  have hrun12 : SRunN s0 12 (.step s12) :=
    w2_runN_append hrun8
      (SRunN.step h9 (SRunN.step h10 (SRunN.step h11 (SRunN.step h12 (SRunN.zero s12)))))
  have hrun16 : SRunN s0 16 (.step s16) :=
    w2_runN_append hrun12
      (SRunN.step h13 (SRunN.step h14 (SRunN.step h15 (SRunN.step h16 (SRunN.zero s16)))))
  have hrun18 : SRunN s0 18 (.step s18) :=
    w2_runN_append hrun16
      (SRunN.step h17 (SRunN.step h18 (SRunN.zero s18)))
  refine ⟨m2, ?_, hrep2, hfpFinal⟩
  refine ⟨18, SExpr.num 0 STy.int, env4, k, ?_, w2_retPass_refl k, rfl, ?_⟩
  · simpa [s0, s18, env0, ringFifoPushFunc, ringFifoPushBody, ringPushRet0]
      using hrun18
  · simpa [SExpr.ty, ringFifoPushFunc] using w2_castVal_int_u32_zero

theorem ring_fifo_push_body_run_full
    (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem)
    (k : SCont) (w : Nat)
    (hrep : ringFifoRep D cap q m) (hfull : cap ≤ q.length) :
    BodyRun w2RingProg ringFifoPushFunc
      [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
       .int (cap : Int), .int (w : Int)] m k (.int 1) m := by
  obtain ⟨head, hAt⟩ := hrep
  rcases hAt with ⟨hWF, hvalid, hlenq, hheadLt, hhead, hcount, hslots⟩
  have hshape : w2Shape cap D := hWF.2.2
  have hcapPos : 0 < cap := hWF.1
  have hcap0 : cap ≠ 0 := Nat.ne_of_gt hcapPos
  have hcap32 : cap < 2 ^ 32 := w2_cap_lt_pow32_of_WF hWF
  have hq32 : q.length < 2 ^ 32 := Nat.lt_of_le_of_lt hlenq hcap32
  have hhead32 : head < 2 ^ 32 := Nat.lt_of_lt_of_le hheadLt (Nat.le_of_lt hcap32)
  let env0 : Env := Sealean.C.Source.bindParams ringFifoPushFunc.params
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int (cap : Int), .int (w : Int)]
  have henvSlots : env0 "slots" = some (.ptr D.slots.block D.slots.off) := by
    dsimp [env0]; simp [ringFifoPushFunc, Sealean.C.Source.bindParams]
  have henvCtrl : env0 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env0]; simp [ringFifoPushFunc, Sealean.C.Source.bindParams]
  have henvCap : env0 "cap" = some (.int (cap : Int)) := by
    dsimp [env0]; simp [ringFifoPushFunc, Sealean.C.Source.bindParams]
  have henvV : env0 "v" = some (.int (w : Int)) := by
    dsimp [env0]; simp [ringFifoPushFunc, Sealean.C.Source.bindParams]
  have hbaseCtrl0 : Sealean.C.Source.evalExpr env0 m
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var henvCtrl
  obtain ⟨blkC0, hblkC0, hboundC0, halC0, hcanC0⟩ := w2_shape_ctrl_data hshape hvalid
  have hheadW : w2WordAt m D.ctrl.block D.ctrl.off = some head := hhead
  obtain ⟨hloadHead, _, _⟩ := w2_w2WordAt_data (b := D.ctrl.block)
    (o := D.ctrl.off) (x := head) hheadW
  have heHead0 : Sealean.C.Source.evalExpr env0 m
      (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32) = .ok (.int (head : Int)) :=
    w2_evalExpr_index_num0 hbaseCtrl0 hblkC0
      (Nat.le_trans (Nat.le_add_right _ _) hboundC0) hloadHead
  have hcastHead0 : castVal (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 0 STy.int) STy.u32).ty STy.u32 (.int (head : Int)) =
      .ok (.int (head : Int)) := by
    simpa [SExpr.ty] using w2_castVal_u32_u32_range (Int.natCast_nonneg head)
      (by rw [w2_pow32_cast]; exact_mod_cast hhead32)
  let env1 : Env := Env.update env0 "head" (.int (head : Int))
  have henv1Ctrl : env1 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env1]
    rw [w2_env_update_ne env0 (by decide : ("ctrl" : String) ≠ "head")]
    exact henvCtrl
  have hbaseCtrl1 : Sealean.C.Source.evalExpr env1 m
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var henv1Ctrl
  obtain ⟨blkC1, hblkC1, hboundC1, halC1, hcanC1⟩ := w2_shape_ctrl_data hshape hvalid
  have hcountW : w2WordAt m D.ctrl.block (D.ctrl.off + 4) = some q.length := hcount
  obtain ⟨hloadCount, _, _⟩ := w2_w2WordAt_data (b := D.ctrl.block)
    (o := D.ctrl.off + 4) (x := q.length) hcountW
  have heCount1 : Sealean.C.Source.evalExpr env1 m
      (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 1 STy.int) STy.u32) = .ok (.int (q.length : Int)) :=
    w2_evalExpr_index_num1 hbaseCtrl1 hblkC1
      (w2_ctrl_bound4 hboundC1) hloadCount
  have hcastCount1 : castVal (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32).ty STy.u32 (.int (q.length : Int)) =
      .ok (.int (q.length : Int)) := by
    simpa [SExpr.ty] using w2_castVal_u32_u32_range (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hq32)
  let env2 : Env := Env.update env1 "count" (.int (q.length : Int))
  have heZero2 : Sealean.C.Source.evalExpr env2 m (SExpr.num 0 STy.int) =
      .ok (.int ((0 : Nat) : Int)) := rfl
  have hcastZero : castVal (SExpr.num 0 STy.int).ty STy.u32
      (.int ((0 : Nat) : Int)) = .ok (.int ((0 : Nat) : Int)) := by
    simpa [SExpr.ty] using w2_castVal_int_u32_zero
  let env3 : Env := Env.update env2 "idx" (.int ((0 : Nat) : Int))
  have henv3Cap : env3 "cap" = some (.int (cap : Int)) := by
    dsimp [env3, env2, env1]; simp [Env.update, henvCap]
  have henv3Count : env3 "count" = some (.int (q.length : Int)) := by
    dsimp [env3, env2, env1]; simp [Env.update]
  have hcondCap : Sealean.C.Source.evalCond env3 m
      (.cmp SCmpOp.eq (SExpr.var "cap" STy.u32) (SExpr.num 0 STy.int)) = .ok false := by
    rw [w2_evalCond_cap_eq_zero (env := env3) (m := m) (cap := cap) henv3Cap hcap32]
    simp [hcap0]
  have hcondFull : Sealean.C.Source.evalCond env3 m
      (.cmp SCmpOp.ge (SExpr.var "count" STy.u32) (SExpr.var "cap" STy.u32)) = .ok true := by
    rw [w2_evalCond_ge_count_cap (env := env3) (m := m)
      (count := q.length) (cap := cap) henv3Count henv3Cap hq32 hcap32]
    simp [hfull]
  let s0 : SState := ⟨env0, m, w2RingProg, STy.u32, ringFifoPushBody, k⟩
  let s1 : SState := ⟨env0, m, w2RingProg, STy.u32, ringPushDeclHead,
    .seq ringPushRest0 k⟩
  let s2 : SState := ⟨env1, m, w2RingProg, STy.u32, ringPushRest0, k⟩
  let s3 : SState := ⟨env1, m, w2RingProg, STy.u32, ringPushDeclCount,
    .seq ringPushRest1 k⟩
  let s4 : SState := ⟨env2, m, w2RingProg, STy.u32, ringPushRest1, k⟩
  let s5 : SState := ⟨env2, m, w2RingProg, STy.u32, ringPushDeclIdx,
    .seq ringPushRest2 k⟩
  let s6 : SState := ⟨env3, m, w2RingProg, STy.u32, ringPushRest2, k⟩
  let s7 : SState := ⟨env3, m, w2RingProg, STy.u32, ringPushIteCap,
    .seq ringPushRest3 k⟩
  let s8 : SState := ⟨env3, m, w2RingProg, STy.u32, .skip,
    .seq ringPushRest3 k⟩
  let s9 : SState := ⟨env3, m, w2RingProg, STy.u32, ringPushRest3, k⟩
  let s10 : SState := ⟨env3, m, w2RingProg, STy.u32, ringPushIteFull,
    .seq ringPushRest4 k⟩
  let s11 : SState := ⟨env3, m, w2RingProg, STy.u32,
    SStmt.ret (some (SExpr.num 1 STy.int)), .seq ringPushRest4 k⟩
  have h1 : SStep s0 (.step s1) := by
    rw [show s0 = ⟨env0, m, w2RingProg, STy.u32, ringFifoPushBody, k⟩ from rfl]
    rw [ringPushBody_decomp]
    exact SStep.seqStep
  have h2 : SStep s1 (.step s2) := by
    unfold s1 s2 ringPushDeclHead
    exact SStep.declOk (he := heHead0) (hc := hcastHead0) SResume.seq
  have h3 : SStep s2 (.step s3) := by
    unfold s2 s3 ringPushRest0
    exact SStep.seqStep
  have h4 : SStep s3 (.step s4) := by
    unfold s3 s4 ringPushDeclCount
    exact SStep.declOk (he := heCount1) (hc := hcastCount1) SResume.seq
  have h5 : SStep s4 (.step s5) := by
    unfold s4 s5 ringPushRest1
    exact SStep.seqStep
  have h6 : SStep s5 (.step s6) := by
    unfold s5 s6 ringPushDeclIdx
    exact SStep.declOk (he := heZero2) (hc := hcastZero) SResume.seq
  have h7 : SStep s6 (.step s7) := by
    unfold s6 s7 ringPushRest2
    exact SStep.seqStep
  have h8 : SStep s7 (.step s8) := by
    unfold s7 s8 ringPushIteCap
    exact SStep.iteFalse hcondCap
  have h9 : SStep s8 (.step s9) := by
    unfold s8 s9
    exact SStep.skipStep SResume.seq
  have h10 : SStep s9 (.step s10) := by
    unfold s9 s10 ringPushRest3
    exact SStep.seqStep
  have h11 : SStep s10 (.step s11) := by
    unfold s10 s11 ringPushIteFull
    exact SStep.iteTrue hcondFull
  have hrun0 : SRunN s0 11 (.step s11) :=
    SRunN.step h1 (SRunN.step h2 (SRunN.step h3 (SRunN.step h4
      (SRunN.step h5 (SRunN.step h6 (SRunN.step h7 (SRunN.step h8
        (SRunN.step h9 (SRunN.step h10 (SRunN.step h11
          (SRunN.zero s11)))))))))))
  refine ⟨11, SExpr.num 1 STy.int, env3, .seq ringPushRest4 k, ?_, ?_, ?_, ?_⟩
  · simpa [s0, s11, env0, ringFifoPushFunc, ringFifoPushBody, ringPushRet0]
      using hrun0
  · exact w2_retPass_seq (w2_retPass_refl k)
  · rfl
  · simpa [SExpr.ty, ringFifoPushFunc] using w2_castVal_int_u32_one

theorem ring_fifo_push_body_run_badCap
    (D : W2Placement) (m : Mem) (k : SCont) (w : Nat)
    (hshape : w2Shape 0 D) (hvalid : D.toPlacement.Valid m)
    (hread : w2CtrlReadable D m) (hw : w < 2 ^ 32) :
    BodyRun w2RingProg ringFifoPushFunc
      [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
       .int 0, .int (w : Int)] m k (.int 3) m := by
  obtain ⟨head, count, hhead, hcount⟩ := hread
  have hheadW : w2WordAt m D.ctrl.block D.ctrl.off = some head := hhead
  have hcountW : w2WordAt m D.ctrl.block (D.ctrl.off + 4) = some count := hcount
  obtain ⟨hloadHead, _, _⟩ := w2_w2WordAt_data (b := D.ctrl.block)
    (o := D.ctrl.off) (x := head) hheadW
  obtain ⟨hloadCount, _, _⟩ := w2_w2WordAt_data (b := D.ctrl.block)
    (o := D.ctrl.off + 4) (x := count) hcountW
  have hhead32 : head < 2 ^ 32 := w2_w2WordAt_lt hheadW
  have hcount32 : count < 2 ^ 32 := w2_w2WordAt_lt hcountW
  let env0 : Env := Sealean.C.Source.bindParams ringFifoPushFunc.params
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int ((0 : Nat) : Int), .int (w : Int)]
  have henvCtrl : env0 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env0]; simp [ringFifoPushFunc, Sealean.C.Source.bindParams]
  have henvCap : env0 "cap" = some (.int ((0 : Nat) : Int)) := by
    dsimp [env0]; simp [ringFifoPushFunc, Sealean.C.Source.bindParams]
  have hbaseCtrl0 : Sealean.C.Source.evalExpr env0 m
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var henvCtrl
  obtain ⟨blkC0, hblkC0, hboundC0, halC0, hcanC0⟩ := w2_shape_ctrl_data hshape hvalid
  have heHead0 : Sealean.C.Source.evalExpr env0 m
      (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32) = .ok (.int (head : Int)) :=
    w2_evalExpr_index_num0 hbaseCtrl0 hblkC0
      (Nat.le_trans (Nat.le_add_right _ _) hboundC0) hloadHead
  have hcastHead0 : castVal (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 0 STy.int) STy.u32).ty STy.u32 (.int (head : Int)) =
      .ok (.int (head : Int)) := by
    simpa [SExpr.ty] using w2_castVal_u32_u32_range (Int.natCast_nonneg head)
      (by rw [w2_pow32_cast]; exact_mod_cast hhead32)
  let env1 : Env := Env.update env0 "head" (.int (head : Int))
  have henv1Ctrl : env1 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env1]
    rw [w2_env_update_ne env0 (by decide : ("ctrl" : String) ≠ "head")]
    exact henvCtrl
  have hbaseCtrl1 : Sealean.C.Source.evalExpr env1 m
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var henv1Ctrl
  have heCount1 : Sealean.C.Source.evalExpr env1 m
      (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 1 STy.int) STy.u32) = .ok (.int (count : Int)) :=
    w2_evalExpr_index_num1 hbaseCtrl1 hblkC0
      (w2_ctrl_bound4 hboundC0) hloadCount
  have hcastCount1 : castVal (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32).ty STy.u32 (.int (count : Int)) =
      .ok (.int (count : Int)) := by
    simpa [SExpr.ty] using w2_castVal_u32_u32_range (Int.natCast_nonneg count)
      (by rw [w2_pow32_cast]; exact_mod_cast hcount32)
  let env2 : Env := Env.update env1 "count" (.int (count : Int))
  have heZero2 : Sealean.C.Source.evalExpr env2 m (SExpr.num 0 STy.int) =
      .ok (.int ((0 : Nat) : Int)) := rfl
  have hcastZero : castVal (SExpr.num 0 STy.int).ty STy.u32
      (.int ((0 : Nat) : Int)) = .ok (.int ((0 : Nat) : Int)) := by
    simpa [SExpr.ty] using w2_castVal_int_u32_zero
  let env3 : Env := Env.update env2 "idx" (.int ((0 : Nat) : Int))
  have henv3Cap : env3 "cap" = some (.int ((0 : Nat) : Int)) := by
    dsimp [env3, env2, env1]; simp [Env.update, henvCap]
  have hcondCap : Sealean.C.Source.evalCond env3 m
      (.cmp SCmpOp.eq (SExpr.var "cap" STy.u32) (SExpr.num 0 STy.int)) = .ok true := by
    have h := w2_evalCond_cap_eq_zero (env := env3) (m := m) (cap := 0)
      henv3Cap (by decide)
    simpa using h
  let s0 : SState := ⟨env0, m, w2RingProg, STy.u32, ringFifoPushBody, k⟩
  let s1 : SState := ⟨env0, m, w2RingProg, STy.u32, ringPushDeclHead,
    .seq ringPushRest0 k⟩
  let s2 : SState := ⟨env1, m, w2RingProg, STy.u32, ringPushRest0, k⟩
  let s3 : SState := ⟨env1, m, w2RingProg, STy.u32, ringPushDeclCount,
    .seq ringPushRest1 k⟩
  let s4 : SState := ⟨env2, m, w2RingProg, STy.u32, ringPushRest1, k⟩
  let s5 : SState := ⟨env2, m, w2RingProg, STy.u32, ringPushDeclIdx,
    .seq ringPushRest2 k⟩
  let s6 : SState := ⟨env3, m, w2RingProg, STy.u32, ringPushRest2, k⟩
  let s7 : SState := ⟨env3, m, w2RingProg, STy.u32, ringPushIteCap,
    .seq ringPushRest3 k⟩
  let s8 : SState := ⟨env3, m, w2RingProg, STy.u32,
    SStmt.ret (some (SExpr.num 3 STy.int)), .seq ringPushRest3 k⟩
  have h1 : SStep s0 (.step s1) := by
    rw [show s0 = ⟨env0, m, w2RingProg, STy.u32, ringFifoPushBody, k⟩ from rfl]
    rw [ringPushBody_decomp]
    exact SStep.seqStep
  have h2 : SStep s1 (.step s2) := by
    unfold s1 s2 ringPushDeclHead
    exact SStep.declOk (he := heHead0) (hc := hcastHead0) SResume.seq
  have h3 : SStep s2 (.step s3) := by
    unfold s2 s3 ringPushRest0
    exact SStep.seqStep
  have h4 : SStep s3 (.step s4) := by
    unfold s3 s4 ringPushDeclCount
    exact SStep.declOk (he := heCount1) (hc := hcastCount1) SResume.seq
  have h5 : SStep s4 (.step s5) := by
    unfold s4 s5 ringPushRest1
    exact SStep.seqStep
  have h6 : SStep s5 (.step s6) := by
    unfold s5 s6 ringPushDeclIdx
    exact SStep.declOk (he := heZero2) (hc := hcastZero) SResume.seq
  have h7 : SStep s6 (.step s7) := by
    unfold s6 s7 ringPushRest2
    exact SStep.seqStep
  have h8 : SStep s7 (.step s8) := by
    unfold s7 s8 ringPushIteCap
    exact SStep.iteTrue hcondCap
  have hrun0 : SRunN s0 8 (.step s8) :=
    SRunN.step h1 (SRunN.step h2 (SRunN.step h3 (SRunN.step h4
      (SRunN.step h5 (SRunN.step h6 (SRunN.step h7 (SRunN.step h8
        (SRunN.zero s8))))))))
  refine ⟨8, SExpr.num 3 STy.int, env3, .seq ringPushRest3 k, ?_, ?_, ?_, ?_⟩
  · simpa [s0, s8, env0, ringFifoPushFunc, ringFifoPushBody, ringPushRet0]
      using hrun0
  · exact w2_retPass_seq (w2_retPass_refl k)
  · rfl
  · simpa [SExpr.ty, ringFifoPushFunc] using w2_castVal_int_u32_three

theorem ring_fifo_pop_body_run_ok
    (D : W2Placement) (cap : Nat) (v : Nat) (restQ : List Nat)
    (m : Mem) (k : SCont)
    (hrep : ringFifoRep D cap (v :: restQ) m) :
    ∃ m' : Mem,
      BodyRun w2RingProg ringFifoPopFunc
        [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
         .int (cap : Int), .ptr D.tmp.block D.tmp.off] m k (.int 0) m' ∧
      ringFifoRep D cap restQ m' ∧ wordAt m' D.tmp = some v ∧
      WithinFootprint m m' ((w2DataFootprint D).union D.tmp.footprint) := by
  obtain ⟨m', hBody, hrep', hword', hfp', _⟩ :=
    ring_fifo_pop_body_run_ok_strong D cap v restQ m k hrep
  exact ⟨m', hBody, hrep', hword', hfp'⟩

theorem ring_fifo_pop_body_run_empty
    (D : W2Placement) (cap : Nat) (m : Mem) (k : SCont)
    (hrep : ringFifoRep D cap [] m) :
    BodyRun w2RingProg ringFifoPopFunc
      [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
       .int (cap : Int), .ptr D.tmp.block D.tmp.off] m k (.int 2) m := by
  obtain ⟨head, hAt⟩ := hrep
  rcases hAt with ⟨hWF, hvalid, hlenq, hheadLt, hhead, hcount, hslots⟩
  have hshape : w2Shape cap D := hWF.2.2
  have hcapPos : 0 < cap := hWF.1
  have hcap0 : cap ≠ 0 := Nat.ne_of_gt hcapPos
  have hcap32 : cap < 2 ^ 32 := w2_cap_lt_pow32_of_WF hWF
  have hcount0 : w2CtlCount m D = some 0 := by simpa using hcount
  have hhead32 : head < 2 ^ 32 := Nat.lt_of_lt_of_le hheadLt (Nat.le_of_lt hcap32)
  let env0 : Env := Sealean.C.Source.bindParams ringFifoPopFunc.params
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int (cap : Int), .ptr D.tmp.block D.tmp.off]
  have henvCtrl0 : env0 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env0]; simp [ringFifoPopFunc, Sealean.C.Source.bindParams]
  have henvCap0 : env0 "cap" = some (.int (cap : Int)) := by
    dsimp [env0]; simp [ringFifoPopFunc, Sealean.C.Source.bindParams]
  obtain ⟨blkC, hblkC, hboundC, halC, hcanC⟩ := w2_shape_ctrl_data hshape hvalid
  have hbaseCtrl0 : Sealean.C.Source.evalExpr env0 m
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var henvCtrl0
  have hheadW : w2WordAt m D.ctrl.block D.ctrl.off = some head := hhead
  obtain ⟨hloadHead, _, _⟩ := w2_w2WordAt_data (b := D.ctrl.block)
    (o := D.ctrl.off) (x := head) hheadW
  have heHead0 : Sealean.C.Source.evalExpr env0 m
      (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32) = .ok (.int (head : Int)) :=
    w2_evalExpr_index_num0 hbaseCtrl0 hblkC
      (Nat.le_trans (Nat.le_add_right _ _) hboundC) hloadHead
  have hcastHead0 : castVal (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 0 STy.int) STy.u32).ty STy.u32 (.int (head : Int)) =
      .ok (.int (head : Int)) := by
    simpa [SExpr.ty] using w2_castVal_u32_u32_range (Int.natCast_nonneg head)
      (by rw [w2_pow32_cast]; exact_mod_cast hhead32)
  let env1 : Env := Env.update env0 "head" (.int (head : Int))
  have henv1Ctrl : env1 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env1]
    rw [w2_env_update_ne env0 (by decide : ("ctrl" : String) ≠ "head")]
    exact henvCtrl0
  have hbaseCtrl1 : Sealean.C.Source.evalExpr env1 m
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var henv1Ctrl
  have hcountW : w2WordAt m D.ctrl.block (D.ctrl.off + 4) = some 0 := hcount0
  obtain ⟨hloadCount, _, _⟩ := w2_w2WordAt_data (b := D.ctrl.block)
    (o := D.ctrl.off + 4) (x := 0) hcountW
  have heCount1 : Sealean.C.Source.evalExpr env1 m
      (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 1 STy.int) STy.u32) = .ok (.int ((0 : Nat) : Int)) := by
    have h := w2_evalExpr_index_num1 hbaseCtrl1 hblkC
      (w2_ctrl_bound4 hboundC) hloadCount
    simpa using h
  have hcastCount1 : castVal (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32).ty STy.u32 (.int ((0 : Nat) : Int)) =
      .ok (.int ((0 : Nat) : Int)) := by
    simpa [SExpr.ty] using w2_castVal_u32_u32_range (by decide : (0 : Int) ≤ 0)
      (by decide : (0 : Int) < (2 : Int) ^ 32)
  let env2 : Env := Env.update env1 "count" (.int ((0 : Nat) : Int))
  let env3 : Env := Env.update env2 "v" (.int ((0 : Nat) : Int))
  have heZero1 : Sealean.C.Source.evalExpr env1 m (SExpr.num 0 STy.int) =
      .ok (.int ((0 : Nat) : Int)) := rfl
  have heZero2 : Sealean.C.Source.evalExpr env2 m (SExpr.num 0 STy.int) =
      .ok (.int ((0 : Nat) : Int)) := rfl
  have hcastZeroI : castVal (SExpr.num 0 STy.int).ty STy.u32
      (.int ((0 : Nat) : Int)) = .ok (.int ((0 : Nat) : Int)) := by
    simpa [SExpr.ty] using w2_castVal_int_u32_zero
  have henv3Cap : env3 "cap" = some (.int (cap : Int)) := by
    dsimp [env3, env2, env1]; simp [Env.update, henvCap0]
  have henv3Count : env3 "count" = some (.int ((0 : Nat) : Int)) := by
    dsimp [env3, env2, env1]; simp [Env.update]
  have hcondCap : Sealean.C.Source.evalCond env3 m
      (.cmp SCmpOp.eq (SExpr.var "cap" STy.u32) (SExpr.num 0 STy.int)) = .ok false := by
    rw [w2_evalCond_cap_eq_zero (env := env3) (m := m) (cap := cap) henv3Cap hcap32]
    simp [hcap0]
  have hcondCount : Sealean.C.Source.evalCond env3 m
      (.cmp SCmpOp.eq (SExpr.var "count" STy.u32) (SExpr.num 0 STy.int)) = .ok true := by
    have h := w2_evalCond_count_eq_zero (env := env3) (m := m) (n := 0)
      henv3Count (by decide)
    simpa using h
  let s0 : SState := ⟨env0, m, w2RingProg, STy.u32, ringFifoPopBody, k⟩
  let s1 : SState := ⟨env0, m, w2RingProg, STy.u32, ringPopDeclHead,
    .seq ringPopRest0 k⟩
  let s2 : SState := ⟨env1, m, w2RingProg, STy.u32, ringPopRest0, k⟩
  let s3 : SState := ⟨env1, m, w2RingProg, STy.u32, ringPopDeclCount,
    .seq ringPopRest1 k⟩
  let s4 : SState := ⟨env2, m, w2RingProg, STy.u32, ringPopRest1, k⟩
  let s5 : SState := ⟨env2, m, w2RingProg, STy.u32, ringPopDeclV,
    .seq ringPopRest2 k⟩
  let s6 : SState := ⟨env3, m, w2RingProg, STy.u32, ringPopRest2, k⟩
  let s7 : SState := ⟨env3, m, w2RingProg, STy.u32, ringPopIteCap,
    .seq ringPopRest3 k⟩
  let s8 : SState := ⟨env3, m, w2RingProg, STy.u32, .skip,
    .seq ringPopRest3 k⟩
  let s9 : SState := ⟨env3, m, w2RingProg, STy.u32, ringPopRest3, k⟩
  let s10 : SState := ⟨env3, m, w2RingProg, STy.u32, ringPopIteCount,
    .seq ringPopRest4 k⟩
  let s11 : SState := ⟨env3, m, w2RingProg, STy.u32,
    SStmt.ret (some (SExpr.num 2 STy.int)), .seq ringPopRest4 k⟩
  have h1 : SStep s0 (.step s1) := by
    rw [show s0 = ⟨env0, m, w2RingProg, STy.u32, ringFifoPopBody, k⟩ from rfl]
    rw [ringPopBody_decomp]
    exact SStep.seqStep
  have h2 : SStep s1 (.step s2) := by
    unfold s1 s2 ringPopDeclHead
    exact SStep.declOk (he := heHead0) (hc := hcastHead0) SResume.seq
  have h3 : SStep s2 (.step s3) := by
    unfold s2 s3 ringPopRest0
    exact SStep.seqStep
  have h4 : SStep s3 (.step s4) := by
    unfold s3 s4 ringPopDeclCount
    exact SStep.declOk (he := heCount1) (hc := hcastCount1) SResume.seq
  have h5 : SStep s4 (.step s5) := by
    unfold s4 s5 ringPopRest1
    exact SStep.seqStep
  have h6 : SStep s5 (.step s6) := by
    unfold s5 s6 ringPopDeclV
    exact SStep.declOk (he := heZero1) (hc := hcastZeroI) SResume.seq
  have h7 : SStep s6 (.step s7) := by
    unfold s6 s7 ringPopRest2
    exact SStep.seqStep
  have h8 : SStep s7 (.step s8) := by
    unfold s7 s8 ringPopIteCap
    exact SStep.iteFalse hcondCap
  have h9 : SStep s8 (.step s9) := by
    unfold s8 s9
    exact SStep.skipStep SResume.seq
  have h10 : SStep s9 (.step s10) := by
    unfold s9 s10 ringPopRest3
    exact SStep.seqStep
  have h11 : SStep s10 (.step s11) := by
    unfold s10 s11 ringPopIteCount
    exact SStep.iteTrue hcondCount
  have hrun0 : SRunN s0 11 (.step s11) :=
    SRunN.step h1 (SRunN.step h2 (SRunN.step h3 (SRunN.step h4
      (SRunN.step h5 (SRunN.step h6 (SRunN.step h7 (SRunN.step h8
        (SRunN.step h9 (SRunN.step h10 (SRunN.step h11
          (SRunN.zero s11)))))))))))
  refine ⟨11, SExpr.num 2 STy.int, env3, .seq ringPopRest4 k, ?_, ?_, ?_, ?_⟩
  · simpa [s0, s11, env0, ringFifoPopFunc, ringFifoPopBody, ringPopRet0]
      using hrun0
  · exact w2_retPass_seq (w2_retPass_refl k)
  · rfl
  · simpa [SExpr.ty, ringFifoPopFunc] using w2_castVal_int_u32_two

theorem ring_fifo_pop_body_run_badCap
    (D : W2Placement) (m : Mem) (k : SCont)
    (hshape : w2Shape 0 D) (hvalid : D.toPlacement.Valid m)
    (hread : w2CtrlReadable D m) :
    BodyRun w2RingProg ringFifoPopFunc
      [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
       .int 0, .ptr D.tmp.block D.tmp.off] m k (.int 3) m := by
  obtain ⟨head, count, hhead, hcount⟩ := hread
  have hheadW : w2WordAt m D.ctrl.block D.ctrl.off = some head := hhead
  have hcountW : w2WordAt m D.ctrl.block (D.ctrl.off + 4) = some count := hcount
  obtain ⟨hloadHead, _, _⟩ := w2_w2WordAt_data (b := D.ctrl.block)
    (o := D.ctrl.off) (x := head) hheadW
  obtain ⟨hloadCount, _, _⟩ := w2_w2WordAt_data (b := D.ctrl.block)
    (o := D.ctrl.off + 4) (x := count) hcountW
  have hhead32 : head < 2 ^ 32 := w2_w2WordAt_lt hheadW
  have hcount32 : count < 2 ^ 32 := w2_w2WordAt_lt hcountW
  let env0 : Env := Sealean.C.Source.bindParams ringFifoPopFunc.params
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int ((0 : Nat) : Int), .ptr D.tmp.block D.tmp.off]
  have henvCtrl0 : env0 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env0]; simp [ringFifoPopFunc, Sealean.C.Source.bindParams]
  have henvCap0 : env0 "cap" = some (.int ((0 : Nat) : Int)) := by
    dsimp [env0]; simp [ringFifoPopFunc, Sealean.C.Source.bindParams]
  obtain ⟨blkC, hblkC, hboundC, halC, hcanC⟩ := w2_shape_ctrl_data hshape hvalid
  have hbaseCtrl0 : Sealean.C.Source.evalExpr env0 m
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var henvCtrl0
  have heHead0 : Sealean.C.Source.evalExpr env0 m
      (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32) = .ok (.int (head : Int)) :=
    w2_evalExpr_index_num0 hbaseCtrl0 hblkC
      (Nat.le_trans (Nat.le_add_right _ _) hboundC) hloadHead
  have hcastHead0 : castVal (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 0 STy.int) STy.u32).ty STy.u32 (.int (head : Int)) =
      .ok (.int (head : Int)) := by
    simpa [SExpr.ty] using w2_castVal_u32_u32_range (Int.natCast_nonneg head)
      (by rw [w2_pow32_cast]; exact_mod_cast hhead32)
  let env1 : Env := Env.update env0 "head" (.int (head : Int))
  have henv1Ctrl : env1 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env1]
    rw [w2_env_update_ne env0 (by decide : ("ctrl" : String) ≠ "head")]
    exact henvCtrl0
  have hbaseCtrl1 : Sealean.C.Source.evalExpr env1 m
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var henv1Ctrl
  have heCount1 : Sealean.C.Source.evalExpr env1 m
      (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 1 STy.int) STy.u32) = .ok (.int (count : Int)) :=
    w2_evalExpr_index_num1 hbaseCtrl1 hblkC
      (w2_ctrl_bound4 hboundC) hloadCount
  have hcastCount1 : castVal (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32).ty STy.u32 (.int (count : Int)) =
      .ok (.int (count : Int)) := by
    simpa [SExpr.ty] using w2_castVal_u32_u32_range (Int.natCast_nonneg count)
      (by rw [w2_pow32_cast]; exact_mod_cast hcount32)
  let env2 : Env := Env.update env1 "count" (.int (count : Int))
  let env3 : Env := Env.update env2 "v" (.int ((0 : Nat) : Int))
  have heZero1 : Sealean.C.Source.evalExpr env1 m (SExpr.num 0 STy.int) =
      .ok (.int ((0 : Nat) : Int)) := rfl
  have heZero2 : Sealean.C.Source.evalExpr env2 m (SExpr.num 0 STy.int) =
      .ok (.int ((0 : Nat) : Int)) := rfl
  have hcastZeroI : castVal (SExpr.num 0 STy.int).ty STy.u32
      (.int ((0 : Nat) : Int)) = .ok (.int ((0 : Nat) : Int)) := by
    simpa [SExpr.ty] using w2_castVal_int_u32_zero
  have henv3Cap : env3 "cap" = some (.int ((0 : Nat) : Int)) := by
    dsimp [env3, env2, env1]; simp [Env.update, henvCap0]
  have hcondCap : Sealean.C.Source.evalCond env3 m
      (.cmp SCmpOp.eq (SExpr.var "cap" STy.u32) (SExpr.num 0 STy.int)) = .ok true := by
    have h := w2_evalCond_cap_eq_zero (env := env3) (m := m) (cap := 0)
      henv3Cap (by decide)
    simpa using h
  let s0 : SState := ⟨env0, m, w2RingProg, STy.u32, ringFifoPopBody, k⟩
  let s1 : SState := ⟨env0, m, w2RingProg, STy.u32, ringPopDeclHead,
    .seq ringPopRest0 k⟩
  let s2 : SState := ⟨env1, m, w2RingProg, STy.u32, ringPopRest0, k⟩
  let s3 : SState := ⟨env1, m, w2RingProg, STy.u32, ringPopDeclCount,
    .seq ringPopRest1 k⟩
  let s4 : SState := ⟨env2, m, w2RingProg, STy.u32, ringPopRest1, k⟩
  let s5 : SState := ⟨env2, m, w2RingProg, STy.u32, ringPopDeclV,
    .seq ringPopRest2 k⟩
  let s6 : SState := ⟨env3, m, w2RingProg, STy.u32, ringPopRest2, k⟩
  let s7 : SState := ⟨env3, m, w2RingProg, STy.u32, ringPopIteCap,
    .seq ringPopRest3 k⟩
  let s8 : SState := ⟨env3, m, w2RingProg, STy.u32,
    SStmt.ret (some (SExpr.num 3 STy.int)), .seq ringPopRest3 k⟩
  have h1 : SStep s0 (.step s1) := by
    rw [show s0 = ⟨env0, m, w2RingProg, STy.u32, ringFifoPopBody, k⟩ from rfl]
    rw [ringPopBody_decomp]
    exact SStep.seqStep
  have h2 : SStep s1 (.step s2) := by
    unfold s1 s2 ringPopDeclHead
    exact SStep.declOk (he := heHead0) (hc := hcastHead0) SResume.seq
  have h3 : SStep s2 (.step s3) := by
    unfold s2 s3 ringPopRest0
    exact SStep.seqStep
  have h4 : SStep s3 (.step s4) := by
    unfold s3 s4 ringPopDeclCount
    exact SStep.declOk (he := heCount1) (hc := hcastCount1) SResume.seq
  have h5 : SStep s4 (.step s5) := by
    unfold s4 s5 ringPopRest1
    exact SStep.seqStep
  have h6 : SStep s5 (.step s6) := by
    unfold s5 s6 ringPopDeclV
    exact SStep.declOk (he := heZero1) (hc := hcastZeroI) SResume.seq
  have h7 : SStep s6 (.step s7) := by
    unfold s6 s7 ringPopRest2
    exact SStep.seqStep
  have h8 : SStep s7 (.step s8) := by
    unfold s7 s8 ringPopIteCap
    exact SStep.iteTrue hcondCap
  have hrun0 : SRunN s0 8 (.step s8) :=
    SRunN.step h1 (SRunN.step h2 (SRunN.step h3 (SRunN.step h4
      (SRunN.step h5 (SRunN.step h6 (SRunN.step h7 (SRunN.step h8
        (SRunN.zero s8))))))))
  refine ⟨8, SExpr.num 3 STy.int, env3, .seq ringPopRest3 k, ?_, ?_, ?_, ?_⟩
  · simpa [s0, s8, env0, ringFifoPopFunc, ringFifoPopBody, ringPopRet0]
      using hrun0
  · exact w2_retPass_seq (w2_retPass_refl k)
  · rfl
  · simpa [SExpr.ty, ringFifoPopFunc] using w2_castVal_int_u32_three

private theorem w2_castVal_ptr_self {t : STy} {b : Block} {o : Offset} :
    castVal (STy.ptr t) (STy.ptr t) (.ptr b o) = .ok (.ptr b o) := by
  simp [castVal, STy.target, Val.cast, Ty.isPointer]

private theorem w2Ring_wrapper_body_run
    (f helper : SFunc) (helperName : String) (argExprs : List SExpr)
    (args vs : List Val) (m : Mem) (k : SCont) (v : Val) (m' : Mem)
    (hbody : f.body = SStmt.seq
      (SStmt.decl "r" STy.u32 (SExpr.num 0 STy.int))
      (SStmt.seq (SStmt.call helperName argExprs (some ("r", STy.u32)))
        (SStmt.ret (some (SExpr.var "r" STy.u32)))))
    (hret : f.ret = STy.u32)
    (hfn : w2RingProg.lookup helperName = some helper)
    (hhelperRet : helper.ret = STy.u32)
    (hargs : Sealean.C.Source.evalArgs
      (Env.update (Sealean.C.Source.bindParams f.params args) "r" (.int 0))
      m argExprs (helper.params.map (·.2)) = .ok vs)
    (hbr : BodyRun w2RingProg helper vs m
      (.frame (Env.update (Sealean.C.Source.bindParams f.params args) "r" (.int 0))
        (some ("r", STy.u32)) f.ret
        (.seq (SStmt.ret (some (SExpr.var "r" STy.u32))) k)) v m')
    (hcastDest : castVal helper.ret STy.u32 v = .ok v) :
    BodyRun w2RingProg f args m k v m' := by
  let env0 : Env := Sealean.C.Source.bindParams f.params args
  let env1 : Env := Env.update env0 "r" (.int 0)
  obtain ⟨n, e, env', kw, hrunHelper, hpass, he, hretCast⟩ := hbr
  obtain ⟨nCall, hrunCall⟩ := sStep_call_body_run_some
    (p := w2RingProg) (fname := helperName) (f := helper)
    (argsText := argExprs) (env := env1) (m := m) (retTy := f.ret)
    (x := "r") (t := STy.u32) (rest := SStmt.ret (some (SExpr.var "r" STy.u32)))
    (k := k) (vs := vs) (n := n) (e := e) (env' := env') (kw := kw)
    (v := v) (vRet := v) (v' := v) (m' := m') hfn hargs hrunHelper hpass
    he hretCast hcastDest
  let retStmt : SStmt := SStmt.ret (some (SExpr.var "r" STy.u32))
  let callStmt : SStmt := SStmt.call helperName argExprs (some ("r", STy.u32))
  let declStmt : SStmt := SStmt.decl "r" STy.u32 (SExpr.num 0 STy.int)
  let s0 : SState := ⟨env0, m, w2RingProg, f.ret, f.body, k⟩
  let s1 : SState := ⟨env0, m, w2RingProg, f.ret, declStmt,
    .seq (SStmt.seq callStmt retStmt) k⟩
  let s2 : SState := ⟨env1, m, w2RingProg, f.ret, SStmt.seq callStmt retStmt, k⟩
  let s3 : SState := ⟨env1, m, w2RingProg, f.ret, callStmt, .seq retStmt k⟩
  let sFinal : SState := ⟨Env.update env1 "r" v, m', w2RingProg, f.ret,
    .ret (some (SExpr.var "r" STy.u32)), k⟩
  have h1 : SStep s0 (.step s1) := by
    dsimp [s0, s1, declStmt, callStmt, retStmt]
    rw [hbody]
    exact SStep.seqStep
  have h2 : SStep s1 (.step s2) := by
    dsimp [s1, s2, declStmt, env1, env0]
    exact SStep.declOk (he := rfl)
      (hc := by simpa [SExpr.ty] using w2_castVal_int_u32_zero) SResume.seq
  have h3 : SStep s2 (.step s3) := by
    dsimp [s2, s3, callStmt, retStmt]
    exact SStep.seqStep
  have hrunCall' : SRunN s3 nCall (.step sFinal) := by
    simpa [s3, sFinal, callStmt, retStmt] using hrunCall
  have hrun : SRunN s0 (nCall + 3) (.step sFinal) :=
    SRunN.step h1 (SRunN.step h2 (SRunN.step h3 hrunCall'))
  refine ⟨nCall + 3, .var "r" STy.u32, Env.update env1 "r" v, k, ?_,
    w2_retPass_refl k, ?_, ?_⟩
  · simpa [s0, sFinal, env0, env1, retStmt] using hrun
  · exact w2_evalExpr_var (w2_env_update_self env1 "r" v)
  · simpa [SExpr.ty, hret, hhelperRet] using hcastDest

private theorem w2RingFifoInit_body_run_badCap
    (D : W2Placement) (m : Mem) (k : SCont)
    (hshape : w2Shape 0 D) (hvalid : D.toPlacement.Valid m) :
    BodyRun w2RingProg ringPublicInitFunc (w2InitArgs D 0) m k (.int 3) m := by
  let env1 : Env := Env.update
    (Sealean.C.Source.bindParams ringPublicInitFunc.params (w2InitArgs D 0)) "r" (.int 0)
  have henvCtrl : env1 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env1]
    simp [ringPublicInitFunc, w2InitParams, w2InitArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCap : env1 "cap" = some (.int ((0 : Nat) : Int)) := by
    dsimp [env1]
    simp [ringPublicInitFunc, w2InitParams, w2InitArgs, Sealean.C.Source.bindParams,
      Env.update]
  have hcastCap : castVal STy.u32 STy.u32 (.int (0 : Int)) =
      .ok (.int (0 : Int)) := by
    simpa using w2_castVal_u32_u32_range (by decide : (0 : Int) ≤ 0)
      (by decide : (0 : Int) < (2 : Int) ^ 32)
  have hargs : Sealean.C.Source.evalArgs env1 m
      [SExpr.var "ctrl" (STy.ptr STy.u32), SExpr.var "cap" STy.u32]
      (ringFifoInitFunc.params.map (·.2)) =
      .ok [.ptr D.ctrl.block D.ctrl.off, .int ((0 : Nat) : Int)] := by
    simp [Sealean.C.Source.evalArgs, Sealean.C.Source.evalExpr, SExpr.ty,
      ringFifoInitFunc, henvCtrl, henvCap, w2_castVal_ptr_self, hcastCap]
  have hcastDest : castVal ringFifoInitFunc.ret STy.u32 (.int 3) = .ok (.int 3) :=
    w2_castVal_u32_u32_range (by decide) (by decide)
  exact w2Ring_wrapper_body_run ringPublicInitFunc ringFifoInitFunc "ring_fifo_init"
    [SExpr.var "ctrl" (STy.ptr STy.u32), SExpr.var "cap" STy.u32]
    (w2InitArgs D 0) [.ptr D.ctrl.block D.ctrl.off, .int ((0 : Nat) : Int)]
    m k (.int 3) m
    (by unfold ringPublicInitFunc ringPublicInitBody; rfl) rfl
    w2Ring_ring_init_lookup rfl hargs
    (ring_fifo_init_body_run_badCap D m
      (.frame env1 (some ("r", STy.u32)) ringPublicInitFunc.ret
        (.seq (SStmt.ret (some (SExpr.var "r" STy.u32))) k)) hshape hvalid)
    hcastDest

private theorem w2RingFifoInit_body_run_ok
    (D : W2Placement) (cap : Nat) (m : Mem) (k : SCont)
    (hWF : D.WellFormed cap) (hvalid : D.toPlacement.Valid m) :
    ∃ m' : Mem,
      BodyRun w2RingProg ringPublicInitFunc (w2InitArgs D cap) m k (.int 0) m' ∧
      ringFifoRep D cap [] m' ∧ WithinFootprint m m' D.ctrl.footprint := by
  let env1 : Env := Env.update
    (Sealean.C.Source.bindParams ringPublicInitFunc.params (w2InitArgs D cap)) "r" (.int 0)
  have henvCtrl : env1 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env1]
    simp [ringPublicInitFunc, w2InitParams, w2InitArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCap : env1 "cap" = some (.int (cap : Int)) := by
    dsimp [env1]
    simp [ringPublicInitFunc, w2InitParams, w2InitArgs, Sealean.C.Source.bindParams,
      Env.update]
  have hcap32 : cap < 2 ^ 32 := w2_cap_lt_pow32_of_WF hWF
  have hcastCap : castVal STy.u32 STy.u32 (.int (cap : Int)) =
      .ok (.int (cap : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg cap)
      (by rw [w2_pow32_cast]; exact_mod_cast hcap32)
  have hargs : Sealean.C.Source.evalArgs env1 m
      [SExpr.var "ctrl" (STy.ptr STy.u32), SExpr.var "cap" STy.u32]
      (ringFifoInitFunc.params.map (·.2)) =
      .ok [.ptr D.ctrl.block D.ctrl.off, .int (cap : Int)] := by
    simp [Sealean.C.Source.evalArgs, Sealean.C.Source.evalExpr, SExpr.ty,
      ringFifoInitFunc, henvCtrl, henvCap, w2_castVal_ptr_self, hcastCap]
  have hcastDest : castVal ringFifoInitFunc.ret STy.u32 (.int ((0 : Nat) : Int)) =
      .ok (.int ((0 : Nat) : Int)) := by
    simpa [ringFifoInitFunc] using w2_castVal_u32_u32_range (by decide : (0 : Int) ≤ 0)
      (by decide : (0 : Int) < (2 : Int) ^ 32)
  obtain ⟨m', hBodyH, hrep', hfp'⟩ :=
    ring_fifo_init_body_run_ok D cap m
      (.frame env1 (some ("r", STy.u32)) ringPublicInitFunc.ret
        (.seq (SStmt.ret (some (SExpr.var "r" STy.u32))) k)) hWF hvalid
  refine ⟨m', ?_, hrep', hfp'⟩
  exact w2Ring_wrapper_body_run ringPublicInitFunc ringFifoInitFunc "ring_fifo_init"
    [SExpr.var "ctrl" (STy.ptr STy.u32), SExpr.var "cap" STy.u32]
    (w2InitArgs D cap) [.ptr D.ctrl.block D.ctrl.off, .int (cap : Int)]
    m k (.int 0) m'
    (by unfold ringPublicInitFunc ringPublicInitBody; rfl) rfl
    w2Ring_ring_init_lookup rfl hargs hBodyH hcastDest

private theorem w2RingFifoSize_body_run
    (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem) (k : SCont)
    (hrep : ringFifoRep D cap q m) :
    BodyRun w2RingProg ringPublicSizeFunc (w2SizeArgs D) m k
      (.int (q.length : Int)) m := by
  let env1 : Env := Env.update
    (Sealean.C.Source.bindParams ringPublicSizeFunc.params (w2SizeArgs D)) "r" (.int 0)
  have henvCtrl : env1 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env1]
    simp [ringPublicSizeFunc, w2SizeParams, w2SizeArgs, Sealean.C.Source.bindParams,
      Env.update]
  have hq32 : q.length < 2 ^ 32 := w2_length_lt_pow32 hrep
  have hcastDest : castVal ringFifoSizeFunc.ret STy.u32
      (.int (q.length : Int)) = .ok (.int (q.length : Int)) := by
    exact w2_castVal_u32_u32_range (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hq32)
  have hargs : Sealean.C.Source.evalArgs env1 m
      [SExpr.var "ctrl" (STy.ptr STy.u32)]
      (ringFifoSizeFunc.params.map (·.2)) =
      .ok [.ptr D.ctrl.block D.ctrl.off] := by
    simp [Sealean.C.Source.evalArgs, Sealean.C.Source.evalExpr, SExpr.ty,
      ringFifoSizeFunc, henvCtrl, w2_castVal_ptr_self]
  exact w2Ring_wrapper_body_run ringPublicSizeFunc ringFifoSizeFunc "ring_fifo_size"
    [SExpr.var "ctrl" (STy.ptr STy.u32)]
    (w2SizeArgs D) [.ptr D.ctrl.block D.ctrl.off] m k
    (.int (q.length : Int)) m
    (by unfold ringPublicSizeFunc ringPublicSizeBody; rfl) rfl
    w2Ring_ring_size_lookup rfl hargs
    (ring_fifo_size_body_run D cap q m
      (.frame env1 (some ("r", STy.u32)) ringPublicSizeFunc.ret
        (.seq (SStmt.ret (some (SExpr.var "r" STy.u32))) k)) hrep)
    hcastDest

private theorem w2RingFifoPush_body_run_ok
    (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem) (k : SCont) (w : Nat)
    (hrep : ringFifoRep D cap q m) (hlt : q.length < cap) (hw : w < 2 ^ 32) :
    ∃ m' : Mem,
      BodyRun w2RingProg ringPublicPushFunc (w2PushArgs D cap w) m k (.int 0) m' ∧
      ringFifoRep D cap (q ++ [w]) m' ∧
      WithinFootprint m m' (w2DataFootprint D) := by
  let env1 : Env := Env.update
    (Sealean.C.Source.bindParams ringPublicPushFunc.params (w2PushArgs D cap w))
    "r" (.int 0)
  have henvSlots : env1 "slots" = some (.ptr D.slots.block D.slots.off) := by
    dsimp [env1]
    simp [ringPublicPushFunc, w2PushParams, w2PushArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCtrl : env1 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env1]
    simp [ringPublicPushFunc, w2PushParams, w2PushArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCap : env1 "cap" = some (.int (cap : Int)) := by
    dsimp [env1]
    simp [ringPublicPushFunc, w2PushParams, w2PushArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvV : env1 "v" = some (.int (w : Int)) := by
    dsimp [env1]
    simp [ringPublicPushFunc, w2PushParams, w2PushArgs, Sealean.C.Source.bindParams,
      Env.update]
  have hcap32 : cap < 2 ^ 32 := w2_cap_lt_pow32_of_WF
    (by obtain ⟨head, hAt⟩ := hrep; exact hAt.1)
  have hcastCap : castVal STy.u32 STy.u32 (.int (cap : Int)) =
      .ok (.int (cap : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg cap)
      (by rw [w2_pow32_cast]; exact_mod_cast hcap32)
  have hcastW : castVal STy.u32 STy.u32 (.int (w : Int)) =
      .ok (.int (w : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg w)
      (by rw [w2_pow32_cast]; exact_mod_cast hw)
  have hargs : Sealean.C.Source.evalArgs env1 m
      [SExpr.var "slots" (STy.ptr STy.u32),
       SExpr.var "ctrl" (STy.ptr STy.u32),
       SExpr.var "cap" STy.u32, SExpr.var "v" STy.u32]
      (ringFifoPushFunc.params.map (·.2)) =
      .ok [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
        .int (cap : Int), .int (w : Int)] := by
    simp [Sealean.C.Source.evalArgs, Sealean.C.Source.evalExpr, SExpr.ty,
      ringFifoPushFunc, henvSlots, henvCtrl, henvCap, henvV,
      w2_castVal_ptr_self, hcastCap, hcastW]
  have hcastDest : castVal ringFifoPushFunc.ret STy.u32 (.int ((0 : Nat) : Int)) =
      .ok (.int ((0 : Nat) : Int)) := by
    simpa [ringFifoPushFunc] using w2_castVal_u32_u32_range (by decide : (0 : Int) ≤ 0)
      (by decide : (0 : Int) < (2 : Int) ^ 32)
  obtain ⟨m', hBodyH, hrep', hfp'⟩ :=
    ring_fifo_push_body_run_ok D cap q m
      (.frame env1 (some ("r", STy.u32)) ringPublicPushFunc.ret
        (.seq (SStmt.ret (some (SExpr.var "r" STy.u32))) k)) w
      hrep hlt hw
  refine ⟨m', ?_, hrep', hfp'⟩
  exact w2Ring_wrapper_body_run ringPublicPushFunc ringFifoPushFunc "ring_fifo_push"
    [SExpr.var "slots" (STy.ptr STy.u32),
     SExpr.var "ctrl" (STy.ptr STy.u32),
     SExpr.var "cap" STy.u32, SExpr.var "v" STy.u32]
    (w2PushArgs D cap w)
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int (cap : Int), .int (w : Int)]
    m k (.int 0) m'
    (by unfold ringPublicPushFunc ringPublicPushBody; rfl) rfl
    w2Ring_ring_push_lookup rfl hargs hBodyH hcastDest

private theorem w2RingFifoPush_body_run_full
    (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem) (k : SCont) (w : Nat)
    (hrep : ringFifoRep D cap q m) (hfull : cap ≤ q.length) (hw : w < 2 ^ 32) :
    BodyRun w2RingProg ringPublicPushFunc (w2PushArgs D cap w) m k (.int 1) m := by
  let env1 : Env := Env.update
    (Sealean.C.Source.bindParams ringPublicPushFunc.params (w2PushArgs D cap w))
    "r" (.int 0)
  have henvSlots : env1 "slots" = some (.ptr D.slots.block D.slots.off) := by
    dsimp [env1]
    simp [ringPublicPushFunc, w2PushParams, w2PushArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCtrl : env1 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env1]
    simp [ringPublicPushFunc, w2PushParams, w2PushArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCap : env1 "cap" = some (.int (cap : Int)) := by
    dsimp [env1]
    simp [ringPublicPushFunc, w2PushParams, w2PushArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvV : env1 "v" = some (.int (w : Int)) := by
    dsimp [env1]
    simp [ringPublicPushFunc, w2PushParams, w2PushArgs, Sealean.C.Source.bindParams,
      Env.update]
  have hcap32 : cap < 2 ^ 32 := w2_cap_lt_pow32_of_WF
    (by obtain ⟨head, hAt⟩ := hrep; exact hAt.1)
  have hcastCap : castVal STy.u32 STy.u32 (.int (cap : Int)) =
      .ok (.int (cap : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg cap)
      (by rw [w2_pow32_cast]; exact_mod_cast hcap32)
  have hcastW : castVal STy.u32 STy.u32 (.int (w : Int)) =
      .ok (.int (w : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg w)
      (by rw [w2_pow32_cast]; exact_mod_cast hw)
  have hargs : Sealean.C.Source.evalArgs env1 m
      [SExpr.var "slots" (STy.ptr STy.u32),
       SExpr.var "ctrl" (STy.ptr STy.u32),
       SExpr.var "cap" STy.u32, SExpr.var "v" STy.u32]
      (ringFifoPushFunc.params.map (·.2)) =
      .ok [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
        .int (cap : Int), .int (w : Int)] := by
    simp [Sealean.C.Source.evalArgs, Sealean.C.Source.evalExpr, SExpr.ty,
      ringFifoPushFunc, henvSlots, henvCtrl, henvCap, henvV,
      w2_castVal_ptr_self, hcastCap, hcastW]
  have hcastDest : castVal ringFifoPushFunc.ret STy.u32 (.int 1) = .ok (.int 1) :=
    w2_castVal_u32_u32_range (by decide) (by decide)
  exact w2Ring_wrapper_body_run ringPublicPushFunc ringFifoPushFunc "ring_fifo_push"
    [SExpr.var "slots" (STy.ptr STy.u32),
     SExpr.var "ctrl" (STy.ptr STy.u32),
     SExpr.var "cap" STy.u32, SExpr.var "v" STy.u32]
    (w2PushArgs D cap w)
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int (cap : Int), .int (w : Int)]
    m k (.int 1) m
    (by unfold ringPublicPushFunc ringPublicPushBody; rfl) rfl
    w2Ring_ring_push_lookup rfl hargs
    (ring_fifo_push_body_run_full D cap q m
      (.frame env1 (some ("r", STy.u32)) ringPublicPushFunc.ret
        (.seq (SStmt.ret (some (SExpr.var "r" STy.u32))) k)) w hrep hfull)
    hcastDest

private theorem w2RingFifoPush_body_run_badCap
    (D : W2Placement) (m : Mem) (k : SCont) (w : Nat)
    (hshape : w2Shape 0 D) (hvalid : D.toPlacement.Valid m)
    (hread : w2CtrlReadable D m) (hw : w < 2 ^ 32) :
    BodyRun w2RingProg ringPublicPushFunc (w2PushArgs D 0 w) m k (.int 3) m := by
  let env1 : Env := Env.update
    (Sealean.C.Source.bindParams ringPublicPushFunc.params (w2PushArgs D 0 w))
    "r" (.int 0)
  have henvSlots : env1 "slots" = some (.ptr D.slots.block D.slots.off) := by
    dsimp [env1]
    simp [ringPublicPushFunc, w2PushParams, w2PushArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCtrl : env1 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env1]
    simp [ringPublicPushFunc, w2PushParams, w2PushArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCap : env1 "cap" = some (.int ((0 : Nat) : Int)) := by
    dsimp [env1]
    simp [ringPublicPushFunc, w2PushParams, w2PushArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvV : env1 "v" = some (.int (w : Int)) := by
    dsimp [env1]
    simp [ringPublicPushFunc, w2PushParams, w2PushArgs, Sealean.C.Source.bindParams,
      Env.update]
  have hcastCap : castVal STy.u32 STy.u32 (.int (0 : Int)) =
      .ok (.int (0 : Int)) := by
    simpa using w2_castVal_u32_u32_range (by decide : (0 : Int) ≤ 0)
      (by decide : (0 : Int) < (2 : Int) ^ 32)
  have hcastW : castVal STy.u32 STy.u32 (.int (w : Int)) =
      .ok (.int (w : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg w)
      (by rw [w2_pow32_cast]; exact_mod_cast hw)
  have hargs : Sealean.C.Source.evalArgs env1 m
      [SExpr.var "slots" (STy.ptr STy.u32),
       SExpr.var "ctrl" (STy.ptr STy.u32),
       SExpr.var "cap" STy.u32, SExpr.var "v" STy.u32]
      (ringFifoPushFunc.params.map (·.2)) =
      .ok [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
        .int ((0 : Nat) : Int), .int (w : Int)] := by
    simp [Sealean.C.Source.evalArgs, Sealean.C.Source.evalExpr, SExpr.ty,
      ringFifoPushFunc, henvSlots, henvCtrl, henvCap, henvV,
      w2_castVal_ptr_self, hcastCap, hcastW]
  have hcastDest : castVal ringFifoPushFunc.ret STy.u32 (.int 3) = .ok (.int 3) :=
    w2_castVal_u32_u32_range (by decide) (by decide)
  exact w2Ring_wrapper_body_run ringPublicPushFunc ringFifoPushFunc "ring_fifo_push"
    [SExpr.var "slots" (STy.ptr STy.u32),
     SExpr.var "ctrl" (STy.ptr STy.u32),
     SExpr.var "cap" STy.u32, SExpr.var "v" STy.u32]
    (w2PushArgs D 0 w)
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int ((0 : Nat) : Int), .int (w : Int)]
    m k (.int 3) m
    (by unfold ringPublicPushFunc ringPublicPushBody; rfl) rfl
    w2Ring_ring_push_lookup rfl hargs
    (ring_fifo_push_body_run_badCap D m
      (.frame env1 (some ("r", STy.u32)) ringPublicPushFunc.ret
        (.seq (SStmt.ret (some (SExpr.var "r" STy.u32))) k)) w hshape hvalid
      hread hw)
    hcastDest

private theorem w2RingFifoPop_body_run_ok
    (D : W2Placement) (cap : Nat) (v : Nat) (restQ : List Nat)
    (m : Mem) (k : SCont) (hrep : ringFifoRep D cap (v :: restQ) m) :
    ∃ m' : Mem,
      BodyRun w2RingProg ringPublicPopFunc (w2PopArgs D cap) m k (.int 0) m' ∧
      ringFifoRep D cap restQ m' ∧ wordAt m' D.tmp = some v ∧
      WithinFootprint m m' ((w2DataFootprint D).union D.tmp.footprint) ∧
      (∀ j, j < cap → w2SlotWord m' D j = w2SlotWord m D j) := by
  let env1 : Env := Env.update
    (Sealean.C.Source.bindParams ringPublicPopFunc.params (w2PopArgs D cap)) "r" (.int 0)
  have henvSlots : env1 "slots" = some (.ptr D.slots.block D.slots.off) := by
    dsimp [env1]
    simp [ringPublicPopFunc, w2PopParams, w2PopArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCtrl : env1 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env1]
    simp [ringPublicPopFunc, w2PopParams, w2PopArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCap : env1 "cap" = some (.int (cap : Int)) := by
    dsimp [env1]
    simp [ringPublicPopFunc, w2PopParams, w2PopArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvOut : env1 "out" = some (.ptr D.tmp.block D.tmp.off) := by
    dsimp [env1]
    simp [ringPublicPopFunc, w2PopParams, w2PopArgs, Sealean.C.Source.bindParams,
      Env.update]
  have hcap32 : cap < 2 ^ 32 := w2_cap_lt_pow32_of_WF
    (by obtain ⟨head, hAt⟩ := hrep; exact hAt.1)
  have hcastCap : castVal STy.u32 STy.u32 (.int (cap : Int)) =
      .ok (.int (cap : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg cap)
      (by rw [w2_pow32_cast]; exact_mod_cast hcap32)
  have hargs : Sealean.C.Source.evalArgs env1 m
      [SExpr.var "slots" (STy.ptr STy.u32),
       SExpr.var "ctrl" (STy.ptr STy.u32),
       SExpr.var "cap" STy.u32, SExpr.var "out" (STy.ptr STy.u32)]
      (ringFifoPopFunc.params.map (·.2)) =
      .ok [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
        .int (cap : Int), .ptr D.tmp.block D.tmp.off] := by
    simp [Sealean.C.Source.evalArgs, Sealean.C.Source.evalExpr, SExpr.ty,
      ringFifoPopFunc, henvSlots, henvCtrl, henvCap, henvOut,
      w2_castVal_ptr_self, hcastCap]
  have hcastDest : castVal ringFifoPopFunc.ret STy.u32 (.int 0) = .ok (.int 0) :=
    w2_castVal_u32_u32_range (by decide) (by decide)
  obtain ⟨m', hBodyH, hrep', hword', hfp', hslotPres⟩ :=
    ring_fifo_pop_body_run_ok_strong D cap v restQ m
      (.frame env1 (some ("r", STy.u32)) ringPublicPopFunc.ret
        (.seq (SStmt.ret (some (SExpr.var "r" STy.u32))) k)) hrep
  refine ⟨m', ?_, hrep', hword', hfp', hslotPres⟩
  exact w2Ring_wrapper_body_run ringPublicPopFunc ringFifoPopFunc "ring_fifo_pop"
    [SExpr.var "slots" (STy.ptr STy.u32),
     SExpr.var "ctrl" (STy.ptr STy.u32),
     SExpr.var "cap" STy.u32, SExpr.var "out" (STy.ptr STy.u32)]
    (w2PopArgs D cap)
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int (cap : Int), .ptr D.tmp.block D.tmp.off]
    m k (.int 0) m'
    (by unfold ringPublicPopFunc ringPublicPopBody; rfl) rfl
    w2Ring_ring_pop_lookup rfl hargs hBodyH hcastDest

private theorem w2RingFifoPop_body_run_empty
    (D : W2Placement) (cap : Nat) (m : Mem) (k : SCont)
    (hrep : ringFifoRep D cap [] m) :
    BodyRun w2RingProg ringPublicPopFunc (w2PopArgs D cap) m k (.int 2) m := by
  let env1 : Env := Env.update
    (Sealean.C.Source.bindParams ringPublicPopFunc.params (w2PopArgs D cap)) "r" (.int 0)
  have henvSlots : env1 "slots" = some (.ptr D.slots.block D.slots.off) := by
    dsimp [env1]
    simp [ringPublicPopFunc, w2PopParams, w2PopArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCtrl : env1 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env1]
    simp [ringPublicPopFunc, w2PopParams, w2PopArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCap : env1 "cap" = some (.int (cap : Int)) := by
    dsimp [env1]
    simp [ringPublicPopFunc, w2PopParams, w2PopArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvOut : env1 "out" = some (.ptr D.tmp.block D.tmp.off) := by
    dsimp [env1]
    simp [ringPublicPopFunc, w2PopParams, w2PopArgs, Sealean.C.Source.bindParams,
      Env.update]
  have hcap32 : cap < 2 ^ 32 := w2_cap_lt_pow32_of_WF
    (by obtain ⟨head, hAt⟩ := hrep; exact hAt.1)
  have hcastCap : castVal STy.u32 STy.u32 (.int (cap : Int)) =
      .ok (.int (cap : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg cap)
      (by rw [w2_pow32_cast]; exact_mod_cast hcap32)
  have hargs : Sealean.C.Source.evalArgs env1 m
      [SExpr.var "slots" (STy.ptr STy.u32),
       SExpr.var "ctrl" (STy.ptr STy.u32),
       SExpr.var "cap" STy.u32, SExpr.var "out" (STy.ptr STy.u32)]
      (ringFifoPopFunc.params.map (·.2)) =
      .ok [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
        .int (cap : Int), .ptr D.tmp.block D.tmp.off] := by
    simp [Sealean.C.Source.evalArgs, Sealean.C.Source.evalExpr, SExpr.ty,
      ringFifoPopFunc, henvSlots, henvCtrl, henvCap, henvOut,
      w2_castVal_ptr_self, hcastCap]
  have hcastDest : castVal ringFifoPopFunc.ret STy.u32 (.int 2) = .ok (.int 2) :=
    w2_castVal_u32_u32_range (by decide) (by decide)
  exact w2Ring_wrapper_body_run ringPublicPopFunc ringFifoPopFunc "ring_fifo_pop"
    [SExpr.var "slots" (STy.ptr STy.u32),
     SExpr.var "ctrl" (STy.ptr STy.u32),
     SExpr.var "cap" STy.u32, SExpr.var "out" (STy.ptr STy.u32)]
    (w2PopArgs D cap)
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int (cap : Int), .ptr D.tmp.block D.tmp.off]
    m k (.int 2) m
    (by unfold ringPublicPopFunc ringPublicPopBody; rfl) rfl
    w2Ring_ring_pop_lookup rfl hargs
    (ring_fifo_pop_body_run_empty D cap m
      (.frame env1 (some ("r", STy.u32)) ringPublicPopFunc.ret
        (.seq (SStmt.ret (some (SExpr.var "r" STy.u32))) k)) hrep)
    hcastDest

private theorem w2RingFifoPop_body_run_badCap
    (D : W2Placement) (m : Mem) (k : SCont)
    (hshape : w2Shape 0 D) (hvalid : D.toPlacement.Valid m)
    (hread : w2CtrlReadable D m) :
    BodyRun w2RingProg ringPublicPopFunc (w2PopArgs D 0) m k (.int 3) m := by
  let env1 : Env := Env.update
    (Sealean.C.Source.bindParams ringPublicPopFunc.params (w2PopArgs D 0)) "r" (.int 0)
  have henvSlots : env1 "slots" = some (.ptr D.slots.block D.slots.off) := by
    dsimp [env1]
    simp [ringPublicPopFunc, w2PopParams, w2PopArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCtrl : env1 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env1]
    simp [ringPublicPopFunc, w2PopParams, w2PopArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCap : env1 "cap" = some (.int ((0 : Nat) : Int)) := by
    dsimp [env1]
    simp [ringPublicPopFunc, w2PopParams, w2PopArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvOut : env1 "out" = some (.ptr D.tmp.block D.tmp.off) := by
    dsimp [env1]
    simp [ringPublicPopFunc, w2PopParams, w2PopArgs, Sealean.C.Source.bindParams,
      Env.update]
  have hcastCap : castVal STy.u32 STy.u32 (.int (0 : Int)) =
      .ok (.int (0 : Int)) := by
    simpa using w2_castVal_u32_u32_range (by decide : (0 : Int) ≤ 0)
      (by decide : (0 : Int) < (2 : Int) ^ 32)
  have hargs : Sealean.C.Source.evalArgs env1 m
      [SExpr.var "slots" (STy.ptr STy.u32),
       SExpr.var "ctrl" (STy.ptr STy.u32),
       SExpr.var "cap" STy.u32, SExpr.var "out" (STy.ptr STy.u32)]
      (ringFifoPopFunc.params.map (·.2)) =
      .ok [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
        .int ((0 : Nat) : Int), .ptr D.tmp.block D.tmp.off] := by
    simp [Sealean.C.Source.evalArgs, Sealean.C.Source.evalExpr, SExpr.ty,
      ringFifoPopFunc, henvSlots, henvCtrl, henvCap, henvOut,
      w2_castVal_ptr_self, hcastCap]
  have hcastDest : castVal ringFifoPopFunc.ret STy.u32 (.int 3) = .ok (.int 3) :=
    w2_castVal_u32_u32_range (by decide) (by decide)
  exact w2Ring_wrapper_body_run ringPublicPopFunc ringFifoPopFunc "ring_fifo_pop"
    [SExpr.var "slots" (STy.ptr STy.u32),
     SExpr.var "ctrl" (STy.ptr STy.u32),
     SExpr.var "cap" STy.u32, SExpr.var "out" (STy.ptr STy.u32)]
    (w2PopArgs D 0)
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int ((0 : Nat) : Int), .ptr D.tmp.block D.tmp.off]
    m k (.int 3) m
    (by unfold ringPublicPopFunc ringPublicPopBody; rfl) rfl
    w2Ring_ring_pop_lookup rfl hargs
    (ring_fifo_pop_body_run_badCap D m
      (.frame env1 (some ("r", STy.u32)) ringPublicPopFunc.ret
        (.seq (SStmt.ret (some (SExpr.var "r" STy.u32))) k)) hshape hvalid
      hread)
    hcastDest

private theorem w2Ring_fifo_call_result
    (fname : String) (f : SFunc) (argsText : List SExpr) (argVals : List Val)
    (dest : VarName) (env : Env) (m m' : Mem) (retTy : STy) (rest : SStmt)
    (k : SCont) (v : Val)
    (hfn : w2RingProg.lookup fname = some f)
    (hargs : Sealean.C.Source.evalArgs env m argsText
      (f.params.map (·.2)) = .ok argVals)
    (hbody : BodyRun w2RingProg f argVals m
      (.frame env (some (dest, STy.u32)) retTy (.seq rest k)) v m')
    (hcastDest : castVal f.ret STy.u32 v = .ok v) :
    FifoCallResult w2RingProg fname argsText dest env m retTy rest k v m' := by
  obtain ⟨n, e, env', kw, hrun, hpass, he, hretCast⟩ := hbody
  obtain ⟨n', hrun'⟩ := sStep_call_body_run_some
    (p := w2RingProg) (fname := fname) (f := f) (argsText := argsText)
    (env := env) (m := m) (retTy := retTy) (x := dest) (t := STy.u32)
    (rest := rest) (k := k) (vs := argVals) (n := n) (e := e)
    (env' := env') (kw := kw) (v := v) (vRet := v) (v' := v) (m' := m')
    hfn hargs hrun hpass he hretCast hcastDest
  exact ⟨n', hrun'⟩

private theorem w2RingPushCallArgs_eval
    (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem) (env : Env) (w : Nat)
    (hrep : ringFifoRep D cap q m)
    (hslots : env "dst_slots" = some (.ptr D.slots.block D.slots.off))
    (hctrl : env "dst_ctrl" = some (.ptr D.ctrl.block D.ctrl.off))
    (hcap : env "dst_cap" = some (.int (cap : Int)))
    (htmp : env "tmp" = some (.ptr D.tmp.block D.tmp.off))
    (hword : wordAt m D.tmp = some w) (hw : w < 2 ^ 32) :
    Sealean.C.Source.evalArgs env m
      [SExpr.var "dst_slots" (STy.ptr STy.u32),
       SExpr.var "dst_ctrl" (STy.ptr STy.u32),
       SExpr.var "dst_cap" STy.u32,
       SExpr.index (SExpr.var "tmp" (STy.ptr STy.u32))
         (SExpr.num 0 STy.int) STy.u32]
      (ringFifoPushFunc.params.map (·.2)) =
      .ok [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
        .int (cap : Int), .int (w : Int)] := by
  obtain ⟨head, hAt⟩ := hrep
  have hshape : w2Shape cap D := hAt.1.2.2
  have hvalid : D.toPlacement.Valid m := hAt.2.1
  obtain ⟨blkT, hblkT, hboundT, halT, hcanT⟩ := w2_shape_tmp_data hshape hvalid
  obtain ⟨hloadTmp, _, _⟩ := w2_wordAt_data (r := D.tmp) hword
  have hbaseTmp : Sealean.C.Source.evalExpr env m
      (.var "tmp" (STy.ptr STy.u32)) = .ok (.ptr D.tmp.block D.tmp.off) :=
    w2_evalExpr_var htmp
  have heTmp : Sealean.C.Source.evalExpr env m
      (SExpr.index (SExpr.var "tmp" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32) = .ok (.int (w : Int)) :=
    w2_evalExpr_index_num0 hbaseTmp hblkT
      (Nat.le_trans (Nat.le_add_right _ 4) hboundT) hloadTmp
  have hcap32 : cap < 2 ^ 32 := w2_cap_lt_pow32_of_WF hAt.1
  have hcastCap : castVal STy.u32 STy.u32 (.int (cap : Int)) =
      .ok (.int (cap : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg cap)
      (by rw [w2_pow32_cast]; exact_mod_cast hcap32)
  have hcastTmp : castVal STy.u32 STy.u32 (.int (w : Int)) =
      .ok (.int (w : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg w)
      (by rw [w2_pow32_cast]; exact_mod_cast hw)
  simp [Sealean.C.Source.evalArgs, SExpr.ty, ringFifoPushFunc,
    w2PushParams, w2_evalExpr_var (ty := STy.ptr STy.u32) hslots,
    w2_evalExpr_var (ty := STy.ptr STy.u32) hctrl,
    w2_evalExpr_var (ty := STy.u32) hcap,
    w2_evalExpr_var (ty := STy.ptr STy.u32) htmp,
    heTmp, w2_castVal_ptr_self, hcastCap, hcastTmp]

private theorem w2RingPopCallArgs_eval
    (D : W2Placement) (cap : Nat) (m : Mem) (env : Env)
    (hrepCap : cap < 2 ^ 32)
    (hslots : env "src_slots" = some (.ptr D.slots.block D.slots.off))
    (hctrl : env "src_ctrl" = some (.ptr D.ctrl.block D.ctrl.off))
    (hcap : env "src_cap" = some (.int (cap : Int)))
    (htmp : env "tmp" = some (.ptr D.tmp.block D.tmp.off)) :
    Sealean.C.Source.evalArgs env m
      [SExpr.var "src_slots" (STy.ptr STy.u32),
       SExpr.var "src_ctrl" (STy.ptr STy.u32),
       SExpr.var "src_cap" STy.u32,
       SExpr.var "tmp" (STy.ptr STy.u32)]
      (ringFifoPopFunc.params.map (·.2)) =
      .ok [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
        .int (cap : Int), .ptr D.tmp.block D.tmp.off] := by
  have hcastCap : castVal STy.u32 STy.u32 (.int (cap : Int)) =
      .ok (.int (cap : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg cap)
      (by rw [w2_pow32_cast]; exact_mod_cast hrepCap)
  simp [Sealean.C.Source.evalArgs, Sealean.C.Source.evalExpr, SExpr.ty,
    ringFifoPopFunc, w2PopParams, hslots, hctrl, hcap, htmp,
    w2_castVal_ptr_self, hcastCap]

/-! ## Wrapper call effects and operation interfaces -/

theorem w2Ring_fifo_size_call
    (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem)
    (env : Env) (retTy : STy) (rest : SStmt) (k : SCont)
    (hrep : ringFifoRep D cap q m)
    (hctrl : env "dst_ctrl" = some (.ptr D.ctrl.block D.ctrl.off))
    (hcap : env "dst_cap" = some (.int (cap : Int))) :
    FifoCallResult w2RingProg "fifo_size"
      [SExpr.var "dst_ctrl" (STy.ptr STy.u32)]
      "sz" env m retTy rest k (.int (q.length : Int)) m := by
  have hargs : Sealean.C.Source.evalArgs env m
      [SExpr.var "dst_ctrl" (STy.ptr STy.u32)]
      (ringPublicSizeFunc.params.map (·.2)) =
      .ok [.ptr D.ctrl.block D.ctrl.off] := by
    simp [Sealean.C.Source.evalArgs, Sealean.C.Source.evalExpr, SExpr.ty,
      ringPublicSizeFunc, w2SizeParams, hctrl, w2_castVal_ptr_self]
  have hq32 : q.length < 2 ^ 32 := w2_length_lt_pow32 hrep
  have hcastDest : castVal ringPublicSizeFunc.ret STy.u32
      (.int (q.length : Int)) = .ok (.int (q.length : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hq32)
  exact w2Ring_fifo_call_result "fifo_size" ringPublicSizeFunc
    [SExpr.var "dst_ctrl" (STy.ptr STy.u32)] [.ptr D.ctrl.block D.ctrl.off]
    "sz" env m m retTy rest k (.int (q.length : Int))
    w2Ring_fifo_size_lookup hargs
    (w2RingFifoSize_body_run D cap q m
      (.frame env (some ("sz", STy.u32)) retTy (.seq rest k)) hrep)
    hcastDest

theorem w2Ring_fifo_push_call_ok
    (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem) (env : Env)
    (retTy : STy) (rest : SStmt) (k : SCont) (w : Nat)
    (hrep : ringFifoRep D cap q m)
    (hslots : env "dst_slots" = some (.ptr D.slots.block D.slots.off))
    (hctrl : env "dst_ctrl" = some (.ptr D.ctrl.block D.ctrl.off))
    (hcap : env "dst_cap" = some (.int (cap : Int)))
    (htmp : env "tmp" = some (.ptr D.tmp.block D.tmp.off))
    (hlt : q.length < cap) (hword : wordAt m D.tmp = some w) (hw : w < 2 ^ 32) :
    ∃ m' : Mem,
      FifoCallResult w2RingProg "fifo_push"
        [SExpr.var "dst_slots" (STy.ptr STy.u32),
         SExpr.var "dst_ctrl" (STy.ptr STy.u32),
         SExpr.var "dst_cap" STy.u32,
         SExpr.index (SExpr.var "tmp" (STy.ptr STy.u32))
           (SExpr.num 0 STy.int) STy.u32]
        "st" env m retTy rest k (.int 0) m' ∧
      ringFifoRep D cap (q ++ [w]) m' ∧
      WithinFootprint m m' (w2DataFootprint D) := by
  have hargs := w2RingPushCallArgs_eval D cap q m env w hrep hslots hctrl hcap htmp
    hword hw
  have hcastDest : castVal ringPublicPushFunc.ret STy.u32 (.int 0) = .ok (.int 0) :=
    w2_castVal_u32_u32_range (by decide) (by decide)
  obtain ⟨m', hBody, hrep', hfp'⟩ :=
    w2RingFifoPush_body_run_ok D cap q m
      (.frame env (some ("st", STy.u32)) retTy (.seq rest k)) w hrep hlt hw
  exact ⟨m',
    w2Ring_fifo_call_result "fifo_push" ringPublicPushFunc
      [SExpr.var "dst_slots" (STy.ptr STy.u32),
       SExpr.var "dst_ctrl" (STy.ptr STy.u32),
       SExpr.var "dst_cap" STy.u32,
       SExpr.index (SExpr.var "tmp" (STy.ptr STy.u32))
         (SExpr.num 0 STy.int) STy.u32]
      [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
       .int (cap : Int), .int (w : Int)]
      "st" env m m' retTy rest k (.int 0)
      w2Ring_fifo_push_lookup hargs hBody hcastDest,
    hrep', hfp'⟩

theorem w2Ring_fifo_push_call_full
    (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem) (env : Env)
    (retTy : STy) (rest : SStmt) (k : SCont) (w : Nat)
    (hrep : ringFifoRep D cap q m)
    (hslots : env "dst_slots" = some (.ptr D.slots.block D.slots.off))
    (hctrl : env "dst_ctrl" = some (.ptr D.ctrl.block D.ctrl.off))
    (hcap : env "dst_cap" = some (.int (cap : Int)))
    (htmp : env "tmp" = some (.ptr D.tmp.block D.tmp.off))
    (hfull : cap ≤ q.length) (hword : wordAt m D.tmp = some w) (hw : w < 2 ^ 32) :
    FifoCallResult w2RingProg "fifo_push"
      [SExpr.var "dst_slots" (STy.ptr STy.u32),
       SExpr.var "dst_ctrl" (STy.ptr STy.u32),
       SExpr.var "dst_cap" STy.u32,
       SExpr.index (SExpr.var "tmp" (STy.ptr STy.u32))
         (SExpr.num 0 STy.int) STy.u32]
      "st" env m retTy rest k (.int 1) m := by
  have hargs := w2RingPushCallArgs_eval D cap q m env w hrep hslots hctrl hcap htmp
    hword hw
  have hcastDest : castVal ringPublicPushFunc.ret STy.u32 (.int 1) = .ok (.int 1) :=
    w2_castVal_u32_u32_range (by decide) (by decide)
  exact w2Ring_fifo_call_result "fifo_push" ringPublicPushFunc
    [SExpr.var "dst_slots" (STy.ptr STy.u32),
     SExpr.var "dst_ctrl" (STy.ptr STy.u32),
     SExpr.var "dst_cap" STy.u32,
     SExpr.index (SExpr.var "tmp" (STy.ptr STy.u32))
       (SExpr.num 0 STy.int) STy.u32]
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int (cap : Int), .int (w : Int)]
    "st" env m m retTy rest k (.int 1)
    w2Ring_fifo_push_lookup hargs
    (w2RingFifoPush_body_run_full D cap q m
      (.frame env (some ("st", STy.u32)) retTy (.seq rest k)) w hrep hfull hw)
    hcastDest

theorem w2Ring_fifo_pop_call_ok
    (D : W2Placement) (cap : Nat) (v : Nat) (restQ : List Nat) (m : Mem)
    (env : Env) (retTy : STy) (rest : SStmt) (k : SCont)
    (hrep : ringFifoRep D cap (v :: restQ) m)
    (hslots : env "src_slots" = some (.ptr D.slots.block D.slots.off))
    (hctrl : env "src_ctrl" = some (.ptr D.ctrl.block D.ctrl.off))
    (hcap : env "src_cap" = some (.int (cap : Int)))
    (htmp : env "tmp" = some (.ptr D.tmp.block D.tmp.off)) :
    ∃ m' : Mem,
      FifoCallResult w2RingProg "fifo_pop"
        [SExpr.var "src_slots" (STy.ptr STy.u32),
         SExpr.var "src_ctrl" (STy.ptr STy.u32),
         SExpr.var "src_cap" STy.u32, SExpr.var "tmp" (STy.ptr STy.u32)]
        "st" env m retTy rest k (.int 0) m' ∧
      ringFifoRep D cap restQ m' ∧ wordAt m' D.tmp = some v ∧
      v < 2 ^ 32 ∧
      WithinFootprint m m' ((w2DataFootprint D).union D.tmp.footprint) := by
  have hcap32 : cap < 2 ^ 32 := by
    obtain ⟨head, hAt⟩ := hrep
    exact w2_cap_lt_pow32_of_WF hAt.1
  have hargs := w2RingPopCallArgs_eval D cap m env hcap32 hslots hctrl hcap htmp
  have hv32 : v < 2 ^ 32 := ringFifoRep_bounded hrep v (by simp)
  have hcastDest : castVal ringPublicPopFunc.ret STy.u32 (.int 0) = .ok (.int 0) :=
    w2_castVal_u32_u32_range (by decide) (by decide)
  obtain ⟨m', hBody, hrep', hword', hfp', _⟩ :=
    w2RingFifoPop_body_run_ok D cap v restQ m
      (.frame env (some ("st", STy.u32)) retTy (.seq rest k)) hrep
  exact ⟨m',
    w2Ring_fifo_call_result "fifo_pop" ringPublicPopFunc
      [SExpr.var "src_slots" (STy.ptr STy.u32),
       SExpr.var "src_ctrl" (STy.ptr STy.u32),
       SExpr.var "src_cap" STy.u32,
       SExpr.var "tmp" (STy.ptr STy.u32)]
      [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
       .int (cap : Int), .ptr D.tmp.block D.tmp.off]
      "st" env m m' retTy rest k (.int 0)
      w2Ring_fifo_pop_lookup hargs hBody hcastDest,
    hrep', hword', hv32, hfp'⟩

theorem w2Ring_fifo_pop_call_empty
    (D : W2Placement) (cap : Nat) (m : Mem) (env : Env)
    (retTy : STy) (rest : SStmt) (k : SCont)
    (hrep : ringFifoRep D cap [] m)
    (hslots : env "src_slots" = some (.ptr D.slots.block D.slots.off))
    (hctrl : env "src_ctrl" = some (.ptr D.ctrl.block D.ctrl.off))
    (hcap : env "src_cap" = some (.int (cap : Int)))
    (htmp : env "tmp" = some (.ptr D.tmp.block D.tmp.off)) :
    FifoCallResult w2RingProg "fifo_pop"
      [SExpr.var "src_slots" (STy.ptr STy.u32),
       SExpr.var "src_ctrl" (STy.ptr STy.u32),
       SExpr.var "src_cap" STy.u32, SExpr.var "tmp" (STy.ptr STy.u32)]
      "st" env m retTy rest k (.int 2) m := by
  have hcap32 : cap < 2 ^ 32 := by
    obtain ⟨head, hAt⟩ := hrep
    exact w2_cap_lt_pow32_of_WF hAt.1
  have hargs := w2RingPopCallArgs_eval D cap m env hcap32 hslots hctrl hcap htmp
  have hcastDest : castVal ringPublicPopFunc.ret STy.u32 (.int 2) = .ok (.int 2) :=
    w2_castVal_u32_u32_range (by decide) (by decide)
  exact w2Ring_fifo_call_result "fifo_pop" ringPublicPopFunc
    [SExpr.var "src_slots" (STy.ptr STy.u32),
     SExpr.var "src_ctrl" (STy.ptr STy.u32),
     SExpr.var "src_cap" STy.u32,
     SExpr.var "tmp" (STy.ptr STy.u32)]
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int (cap : Int), .ptr D.tmp.block D.tmp.off]
    "st" env m m retTy rest k (.int 2)
    w2Ring_fifo_pop_lookup hargs
    (w2RingFifoPop_body_run_empty D cap m
      (.frame env (some ("st", STy.u32)) retTy (.seq rest k)) hrep)
    hcastDest

set_option linter.defProp false in
def w2Ring_fifo_source_ops : FifoSourceOps w2RingProg w2RingFifoRep :=
  { pop_ok_call := w2Ring_fifo_pop_call_ok
    pop_empty_call := w2Ring_fifo_pop_call_empty }

set_option linter.defProp false in
def w2Ring_fifo_dest_ops : FifoDestOps w2RingProg w2RingFifoRep :=
  { size_call := w2Ring_fifo_size_call
    push_ok_call := w2Ring_fifo_push_call_ok
    push_full_call := w2Ring_fifo_push_call_full }

def w2Ring_fifo_client_interface : FifoClientInterface w2RingProg :=
  { srcRep := w2RingFifoRep, dstRep := w2RingFifoRep,
    sourceOps := w2Ring_fifo_source_ops, destOps := w2Ring_fifo_dest_ops }

private theorem w2_run_of_halts {p : Program} {entry : String}
    {args : List Val} {m : Mem} {v : Val} {m' : Mem} {f : SFunc}
    (hlookup : p.lookup entry = some f)
    (hhalts : SHaltsTo (initState f p args m) (.ret v m')) :
    Compare.Run p entry args m ⟨v, m'⟩ := by
  refine ⟨⟨f, hlookup, hhalts⟩, f, hlookup, hhalts, ?_, ?_, ?_⟩
  · intro v' m' h'
    have heq := SHaltsTo_deterministic h' hhalts
    cases heq
    exact ⟨rfl, rfl⟩
  · intro fl hfl
    have heq := SHaltsTo_deterministic hfl hhalts
    cases heq
  · intro hdiv
    exact SDiverges_not_halts hdiv hhalts

private theorem w2_verified_of_run
    {entry : String} {c : SequentialContract}
    (hfaults : c.faults = [])
    (hassume : c.assumptions = [])
    (hrun : ∀ args m, c.pre args m →
      ∃ f : SFunc, w2RingProg.lookup entry = some f ∧
        ∃ v : Val, ∃ m' : Mem,
          SHaltsTo (initState f w2RingProg args m) (.ret v m') ∧
          c.post args m v m' ∧
          WithinFootprint m m' c.footprint) :
    Compare.Verified w2RingProg entry c := by
  have hS : c.Satisfies [] w2RingProg entry := by
    intro args m hpre
    obtain ⟨f, hlookup, v, m', hhalts, hpost, hfp⟩ := hrun args m hpre
    refine ⟨⟨v, m'⟩, ⟨f, hlookup, hhalts⟩, hpost, hfp.1.1, ?_, ?_⟩
    · intro fl hfl
      rcases hfl with ⟨f', hlookup', hhaltsF⟩
      have hf' : f' = f := by
        rw [hlookup] at hlookup'
        exact (Option.some.inj hlookup').symm
      subst hf'
      have heq := SHaltsTo_deterministic hhaltsF hhalts
      cases heq
    · intro pair hp
      rw [hassume] at hp
      cases hp
  have hframe : ContractFrame w2RingProg entry c := by
    refine ⟨?_, ?_⟩
    · intro args m hpre r hcr
      obtain ⟨f, hlookup, v, m', hhalts, _hpost, hfp⟩ := hrun args m hpre
      rcases r with ⟨rv, rm⟩
      rcases hcr with ⟨f', hlookup', hhaltsR⟩
      have hf' : f' = f := by
        rw [hlookup] at hlookup'
        exact (Option.some.inj hlookup').symm
      subst hf'
      have heq := SHaltsTo_deterministic hhaltsR hhalts
      cases heq
      exact hfp
    · intro args m hpre fl hfl
      obtain ⟨f, hlookup, v, m', hhalts, _hpost, _hfp⟩ := hrun args m hpre
      rcases hfl with ⟨f', hlookup', hhaltsF⟩
      have hf' : f' = f := by
        rw [hlookup] at hlookup'
        exact (Option.some.inj hlookup').symm
      subst hf'
      have heq := SHaltsTo_deterministic hhaltsF hhalts
      cases heq
  exact ⟨hfaults, hassume, hS, hframe⟩

theorem w2Ring_fifo_init_verified (D : W2Placement) (cap : Nat) :
    Compare.Verified w2RingProg "fifo_init" (fifoInitContract w2RingFifoRep D cap) := by
  refine w2_verified_of_run (entry := "fifo_init")
    (c := fifoInitContract w2RingFifoRep D cap) rfl rfl ?_
  intro args m hpre
  rcases hpre with ⟨hargs, hshape, hvalid, hcapcase⟩
  subst args
  rcases hcapcase with hcapEq | hWF
  · subst cap
    have hBody := w2RingFifoInit_body_run_badCap D m .stop hshape hvalid
    refine ⟨ringPublicInitFunc, w2Ring_fifo_init_lookup, .int 3, m,
      bodyRun_halts hBody, ?_, WithinFootprint.refl m _⟩
    dsimp only [fifoInitContract]
    exact ⟨rfl, hshape, hvalid, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · have hcap0 : cap ≠ 0 := Nat.ne_of_gt hWF.1
    obtain ⟨m', hBody, hrep', hfp'⟩ :=
      w2RingFifoInit_body_run_ok D cap m .stop hWF hvalid
    refine ⟨ringPublicInitFunc, w2Ring_fifo_init_lookup, .int 0, m',
      bodyRun_halts hBody, ?_, hfp'⟩
    dsimp only [fifoInitContract]
    refine ⟨rfl, hshape, hvalid, Or.inr ⟨hcap0, hWF.2.1, rfl, ?_, hfp'⟩⟩
    simpa [w2RingFifoRep] using hrep'

theorem w2Ring_fifo_size_verified (D : W2Placement) (cap : Nat) :
    Compare.Verified w2RingProg "fifo_size" (fifoSizeContract w2RingFifoRep D cap) := by
  refine w2_verified_of_run (entry := "fifo_size")
    (c := fifoSizeContract w2RingFifoRep D cap) rfl rfl ?_
  intro args m hpre
  rcases hpre with ⟨hargs, q, hrep⟩
  subst args
  have hrepR : ringFifoRep D cap q m := by
    simpa [w2RingFifoRep] using hrep
  have hBody := w2RingFifoSize_body_run D cap q m .stop hrepR
  refine ⟨ringPublicSizeFunc, w2Ring_fifo_size_lookup,
    .int (q.length : Int), m, bodyRun_halts hBody, ?_, WithinFootprint.refl m _⟩
  dsimp only [fifoSizeContract]
  exact ⟨rfl, q, hrep, rfl, rfl⟩

theorem w2Ring_fifo_push_verified (D : W2Placement) (cap val : Nat) :
    Compare.Verified w2RingProg "fifo_push"
      (fifoPushContract w2RingFifoRep D cap val) := by
  refine w2_verified_of_run (entry := "fifo_push")
    (c := fifoPushContract w2RingFifoRep D cap val) rfl rfl ?_
  intro args m hpre
  rcases hpre with ⟨hargs, hval0, hval32, hshape, hvalid, hread, hcapcase⟩
  subst args
  rcases hcapcase with hcapEq | hqrep
  · subst cap
    have hBody := w2RingFifoPush_body_run_badCap D m .stop val
      hshape hvalid hread hval32
    refine ⟨ringPublicPushFunc, w2Ring_fifo_push_lookup, .int 3, m,
      bodyRun_halts hBody, ?_, WithinFootprint.refl m _⟩
    dsimp only [fifoPushContract]
    exact ⟨hshape, hvalid, hread, hval0, hval32, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · obtain ⟨q, hrep⟩ := hqrep
    have hrepR : ringFifoRep D cap q m := by
      simpa [w2RingFifoRep] using hrep
    have hcap0 : cap ≠ 0 := Nat.ne_of_gt (ringFifoRep_shape hrepR).1.1
    by_cases hlt : q.length < cap
    · obtain ⟨m', hBody, hrep', hfp'⟩ :=
        w2RingFifoPush_body_run_ok D cap q m .stop val hrepR hlt hval32
      refine ⟨ringPublicPushFunc, w2Ring_fifo_push_lookup, .int 0, m',
        bodyRun_halts hBody, ?_, hfp'⟩
      dsimp only [fifoPushContract]
      refine ⟨hshape, hvalid, hread, hval0, hval32,
        Or.inr ⟨hcap0, q, hrep, ?_⟩⟩
      rw [fifoPush_ok (cap := cap) (q := q) (v := val) hcap0 hlt]
      refine ⟨rfl, ?_, hfp', ?_⟩
      · simpa [w2RingFifoRep] using hrep'
      · intro hfail
        rcases hfail with hfull | hbad
        · cases hfull
        · cases hbad
    · have hfull : cap ≤ q.length := Nat.le_of_not_lt hlt
      have hBody := w2RingFifoPush_body_run_full D cap q m .stop val
        hrepR hfull hval32
      refine ⟨ringPublicPushFunc, w2Ring_fifo_push_lookup, .int 1, m,
        bodyRun_halts hBody, ?_, WithinFootprint.refl m _⟩
      dsimp only [fifoPushContract]
      refine ⟨hshape, hvalid, hread, hval0, hval32,
        Or.inr ⟨hcap0, q, hrep, ?_⟩⟩
      rw [fifoPush_full (cap := cap) (q := q) (v := val) hcap0 hfull]
      refine ⟨rfl, ?_, ?_, ?_⟩
      · exact hrep
      · exact WithinFootprint.refl m _
      · intro _
        rfl

theorem w2Ring_fifo_pop_verified (D : W2Placement) (cap : Nat) :
    Compare.Verified w2RingProg "fifo_pop" (fifoPopContract w2RingFifoRep D cap) := by
  refine w2_verified_of_run (entry := "fifo_pop")
    (c := fifoPopContract w2RingFifoRep D cap) rfl rfl ?_
  intro args m hpre
  rcases hpre with ⟨hargs, hshape, hvalid, hread, hcapcase⟩
  subst args
  rcases hcapcase with hcapEq | hqrep
  · subst cap
    have hBody := w2RingFifoPop_body_run_badCap D m .stop hshape hvalid hread
    refine ⟨ringPublicPopFunc, w2Ring_fifo_pop_lookup, .int 3, m,
      bodyRun_halts hBody, ?_, WithinFootprint.refl m _⟩
    dsimp only [fifoPopContract]
    exact ⟨hshape, hvalid, hread, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · obtain ⟨q, hrep⟩ := hqrep
    have hrepR : ringFifoRep D cap q m := by
      simpa [w2RingFifoRep] using hrep
    have hcap0 : cap ≠ 0 := Nat.ne_of_gt (ringFifoRep_shape hrepR).1.1
    cases q with
    | nil =>
      have hBody := w2RingFifoPop_body_run_empty D cap m .stop hrepR
      refine ⟨ringPublicPopFunc, w2Ring_fifo_pop_lookup, .int 2, m,
        bodyRun_halts hBody, ?_, WithinFootprint.refl m _⟩
      dsimp only [fifoPopContract]
      refine ⟨hshape, hvalid, hread, Or.inr ⟨hcap0, [], hrep, ?_⟩⟩
      rw [fifoPop_empty (cap := cap) hcap0]
      exact ⟨rfl, rfl, rfl⟩
    | cons v restQ =>
      obtain ⟨m', hBody, hrep', hword', hfp', _⟩ :=
        w2RingFifoPop_body_run_ok D cap v restQ m .stop hrepR
      refine ⟨ringPublicPopFunc, w2Ring_fifo_pop_lookup, .int 0, m',
        bodyRun_halts hBody, ?_, hfp'⟩
      dsimp only [fifoPopContract]
      refine ⟨hshape, hvalid, hread,
        Or.inr ⟨hcap0, v :: restQ, hrep, ?_⟩⟩
      rw [fifoPop_ok (cap := cap) (v := v) (rest := restQ) hcap0]
      refine ⟨rfl, ?_, hword', hfp'⟩
      simpa [w2RingFifoRep] using hrep'

/-! ## Concrete placement, witness memory and failure-branch witnesses -/

private def ringWordBytes (x : Nat) : List MemVal :=
  Chunk.encode .u32 (.int (x : Int))

private def ringSlotsAlloc (head : Nat) (q : List Nat) (stale : Nat) : Alloc :=
  { size := 12
    data := fun j =>
      (ringWordBytes (q.getD (((j / 4) + 3 - head) % 3) stale)).getD (j % 4) .undef
    writable := fun _ => true }

private def ringCtrlAlloc (head : Nat) (q : List Nat) : Alloc :=
  { size := 8
    data := fun j =>
      if j < 4 then (ringWordBytes head).getD j .undef
      else (ringWordBytes q.length).getD (j - 4) .undef
    writable := fun _ => true }

private def ringZeroAlloc (size : Nat) : Alloc :=
  { size := size
    data := fun j => (ringWordBytes 0).getD (j % 4) .undef
    writable := fun _ => true }

def ringWitnessMem (head : Nat) (q : List Nat) (stale : Nat) : Mem :=
  { blocks := fun b =>
      if b = 1 then some (ringSlotsAlloc head q stale)
      else if b = 2 then some (ringCtrlAlloc head q)
      else if b = 3 then some (ringZeroAlloc 4)
      else none
    next := 4 }

def ringBadCapPlacement : W2Placement :=
  { slots := ⟨1, 0, 0⟩, ctrl := ⟨2, 0, 8⟩, tmp := ⟨3, 0, 4⟩ }

def ringBadCapMem : Mem :=
  { blocks := fun b =>
      if b = 1 then some (ringZeroAlloc 0)
      else if b = 2 then some (ringZeroAlloc 8)
      else if b = 3 then some (ringZeroAlloc 4)
      else none
    next := 4 }

private theorem ring_disjoint_by_blocks {b1 b2 o1 l1 o2 l2 : Nat} (h : b1 ≠ b2) :
    (⟨b1, o1, l1⟩ : Region).Disjoint ⟨b2, o2, l2⟩ := by
  intro l hl hs
  unfold Region.footprint at hl hs
  dsimp only at hl hs
  rw [Footprint.mem_range_iff] at hl hs
  exact h (hl.1.symm.trans hs.1)

private theorem ring_load_zeroAlloc {m : Mem} {b : Block} {size : Nat}
    (hblk : m.blocks b = some (ringZeroAlloc size))
    {o : Offset} (hbound : o + 4 ≤ size) (hal : o % 4 = 0) :
    m.load .u32 b o = .ok (.int 0) := by
  have hdata : ∀ i, i < 4 → (ringZeroAlloc size).data (o + i) =
      (Chunk.encode .u32 (.int 0)).getD i .undef := by
    intro i hi
    have hmod : (o + i) % 4 = i := by
      rw [Nat.add_mod, hal, Nat.mod_eq_of_lt hi]
      rw [Nat.zero_add, Nat.mod_eq_of_lt hi]
    simp [ringZeroAlloc, ringWordBytes, hmod]
  exact w2_load_u32_of_block (m := m) (blk := ringZeroAlloc size)
    (b := b) (o := o) (z := 0) hblk (by simpa [ringZeroAlloc] using hbound)
    hal hdata (by decide) (by decide)

private theorem ring_load_slots_alloc {m : Mem} {head : Nat} {q : List Nat} {stale : Nat}
    {j : Nat} (hblk : m.blocks 1 = some (ringSlotsAlloc head q stale))
    (hj3 : j < 3)
    (hval : q.getD ((j + 3 - head) % 3) stale < 2 ^ 32) :
    m.load .u32 1 (4 * j) =
      .ok (.int ((q.getD ((j + 3 - head) % 3) stale : Nat) : Int)) := by
  have hbound : 4 * j + 4 ≤ (ringSlotsAlloc head q stale).size := by
    show 4 * j + 4 ≤ 12
    omega
  have hal : (4 * j) % 4 = 0 := by omega
  have hdata : ∀ i, i < 4 → (ringSlotsAlloc head q stale).data (4 * j + i) =
      (Chunk.encode .u32
        (.int ((q.getD ((j + 3 - head) % 3) stale : Nat) : Int))).getD i .undef := by
    intro i hi
    have hdiv : (4 * j + i) / 4 = j := by omega
    have hmod : (4 * j + i) % 4 = i := by omega
    simp [ringSlotsAlloc, ringWordBytes, hdiv, hmod]
  have hlt : ((q.getD ((j + 3 - head) % 3) stale : Nat) : Int) < (2 : Int) ^ 32 := by
    rw [w2_pow32_cast]
    exact_mod_cast hval
  exact w2_load_u32_of_block (m := m) (blk := ringSlotsAlloc head q stale)
    (b := 1) (o := 4 * j) (z := ((q.getD ((j + 3 - head) % 3) stale : Nat) : Int))
    hblk hbound hal hdata (Int.natCast_nonneg _) hlt

private theorem ring_load_ctrl_head_alloc {m : Mem} {head : Nat} {q : List Nat}
    (hblk : m.blocks 2 = some (ringCtrlAlloc head q))
    (hhead : head < 2 ^ 32) :
    m.load .u32 2 0 = .ok (.int (head : Int)) := by
  have hbound : 0 + 4 ≤ (ringCtrlAlloc head q).size := by
    show 0 + 4 ≤ 8
    decide
  have hal : (0 : Nat) % 4 = 0 := by decide
  have hdata : ∀ i, i < 4 → (ringCtrlAlloc head q).data (0 + i) =
      (Chunk.encode .u32 (.int (head : Int))).getD i .undef := by
    intro i hi
    have h0i : 0 + i = i := by omega
    simp [ringCtrlAlloc, ringWordBytes, h0i, hi]
  have hlt : (head : Int) < (2 : Int) ^ 32 := by
    rw [w2_pow32_cast]
    exact_mod_cast hhead
  exact w2_load_u32_of_block (m := m) (blk := ringCtrlAlloc head q)
    (b := 2) (o := 0) (z := (head : Int)) hblk hbound hal hdata
    (Int.natCast_nonneg _) hlt

private theorem ring_load_ctrl_count_alloc {m : Mem} {head : Nat} {q : List Nat}
    (hblk : m.blocks 2 = some (ringCtrlAlloc head q))
    (hlen : q.length < 2 ^ 32) :
    m.load .u32 2 4 = .ok (.int (q.length : Int)) := by
  have hbound : 4 + 4 ≤ (ringCtrlAlloc head q).size := by
    show 4 + 4 ≤ 8
    decide
  have hal : (4 : Nat) % 4 = 0 := by decide
  have hdata : ∀ i, i < 4 → (ringCtrlAlloc head q).data (4 + i) =
      (Chunk.encode .u32 (.int (q.length : Int))).getD i .undef := by
    intro i hi
    have hnot : ¬ (4 + i < 4) := by omega
    have hsub : 4 + i - 4 = i := by omega
    simp [ringCtrlAlloc, ringWordBytes, hnot, hsub]
  have hlt : (q.length : Int) < (2 : Int) ^ 32 := by
    rw [w2_pow32_cast]
    exact_mod_cast hlen
  exact w2_load_u32_of_block (m := m) (blk := ringCtrlAlloc head q)
    (b := 2) (o := 4) (z := (q.length : Int)) hblk hbound hal hdata
    (Int.natCast_nonneg _) hlt

private theorem ringWitnessMem_valid (head : Nat) (q : List Nat) (stale : Nat) :
    w2PlacementWitness.toPlacement.Valid (ringWitnessMem head q stale) := by
  rcases w2Placement_witness with ⟨_,_,_,_,_,_,_,_, hSC, hST, hCT⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · show RegionsDisjoint
      [w2PlacementWitness.slots, w2PlacementWitness.ctrl, w2PlacementWitness.tmp]
    simp [RegionsDisjoint, hSC, hST, hCT]
  · intro r hr
    simp only [W2Placement.toPlacement, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl
    · simp [ringWitnessMem, w2PlacementWitness, Mem.inBounds, Mem.writable,
        Alloc.canWrite, ringSlotsAlloc]
    · simp [ringWitnessMem, w2PlacementWitness, Mem.inBounds, Mem.writable,
        Alloc.canWrite, ringCtrlAlloc]
  · intro r hr
    simp only [W2Placement.toPlacement, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl
    simp [ringWitnessMem, w2PlacementWitness, Mem.inBounds, Mem.writable,
      Alloc.canWrite, ringZeroAlloc]
  · intro r hr
    simp [W2Placement.toPlacement] at hr

private theorem ringWitness_slots_load_priv (head : Nat) (q : List Nat) (stale : Nat)
    (hb : ∀ x ∈ q, x < 2 ^ 32) (hs : stale < 2 ^ 32)
    (j : Nat) (hj : j < 3) :
    (ringWitnessMem head q stale).load .u32 1 (4 * j) =
      .ok (.int ((q.getD ((j + 3 - head) % 3) stale : Nat) : Int)) := by
  have hval : q.getD ((j + 3 - head) % 3) stale < 2 ^ 32 :=
    ring_getD_lt hb hs
  exact ring_load_slots_alloc (m := ringWitnessMem head q stale) (head := head)
    (q := q) (stale := stale) (by simp [ringWitnessMem]) hj hval

private theorem ringWitness_ctlHead_priv (head : Nat) (q : List Nat) (stale : Nat)
    (hhead : head < 3) (hlen : q.length ≤ 3) (hs : stale < 2 ^ 32) :
    w2CtlHead (ringWitnessMem head q stale) w2PlacementWitness = some head := by
  have hload := ring_load_ctrl_head_alloc (m := ringWitnessMem head q stale)
    (head := head) (q := q) (by simp [ringWitnessMem]) (by omega : head < 2 ^ 32)
  unfold w2CtlHead w2WordAt
  change (match (ringWitnessMem head q stale).load .u32 2 0 with
    | Except.ok (Val.int x) => some x.toNat
    | _ => none) = some head
  rw [hload]
  exact congrArg some (w2_int_toNat_ofNat head)

private theorem ringWitness_ctlCount_priv (head : Nat) (q : List Nat) (stale : Nat)
    (hhead : head < 3) (hlen : q.length ≤ 3) (hs : stale < 2 ^ 32) :
    w2CtlCount (ringWitnessMem head q stale) w2PlacementWitness = some q.length := by
  have hq32 : q.length < 2 ^ 32 :=
    Nat.lt_of_le_of_lt hlen (by decide : 3 < 2 ^ 32)
  have hload := ring_load_ctrl_count_alloc (m := ringWitnessMem head q stale)
    (head := head) (q := q) (by simp [ringWitnessMem]) hq32
  unfold w2CtlCount w2WordAt
  change (match (ringWitnessMem head q stale).load .u32 2 4 with
    | Except.ok (Val.int x) => some x.toNat
    | _ => none) = some q.length
  rw [hload]
  exact congrArg some (w2_int_toNat_ofNat q.length)

private theorem ringWitness_slotWord_priv (head : Nat) (q : List Nat) (stale : Nat)
    (hb : ∀ x ∈ q, x < 2 ^ 32) (hs : stale < 2 ^ 32)
    (j : Nat) (hj : j < 3) :
    w2SlotWord (ringWitnessMem head q stale) w2PlacementWitness j =
      some (q.getD ((j + 3 - head) % 3) stale) := by
  have hload := ringWitness_slots_load_priv head q stale hb hs j hj
  unfold w2SlotWord w2WordAt
  dsimp only [w2PlacementWitness]
  simp only [Nat.zero_add]
  rw [hload]
  dsimp only
  rw [w2_int_toNat_ofNat]

private theorem ringBadCapMem_ctrlReadable :
    w2CtrlReadable ringBadCapPlacement ringBadCapMem := by
  have hblk2 : ringBadCapMem.blocks 2 = some (ringZeroAlloc 8) := by
    simp [ringBadCapMem]
  have hload0 := ring_load_zeroAlloc (m := ringBadCapMem) (b := 2) (size := 8)
    (o := 0) hblk2 (by decide) (by decide)
  have hload4 := ring_load_zeroAlloc (m := ringBadCapMem) (b := 2) (size := 8)
    (o := 4) hblk2 (by decide) (by decide)
  refine ⟨0, 0, ?_, ?_⟩
  · unfold w2CtlHead w2WordAt
    change (match ringBadCapMem.load .u32 2 0 with
      | Except.ok (Val.int x) => some x.toNat
      | _ => none) = some 0
    rw [hload0]
    rfl
  · unfold w2CtlCount w2WordAt
    change (match ringBadCapMem.load .u32 2 4 with
      | Except.ok (Val.int x) => some x.toNat
      | _ => none) = some 0
    rw [hload4]
    rfl

private theorem ring_prog_run_of_bodyRun {f : SFunc} {entry : String}
    {args : List Val} {m m' : Mem} {v : Val}
    (hlookup : w2RingProg.lookup entry = some f)
    (hBody : BodyRun w2RingProg f args m .stop v m') :
    Compare.Run w2RingProg entry args m ⟨v, m'⟩ :=
  w2_run_of_halts hlookup (bodyRun_halts hBody)

private theorem ring_bounds_empty : ∀ x ∈ ([] : List Nat), x < 2 ^ 32 := by
  intro x hx
  cases hx

private theorem ring_bounds_7 : ∀ x ∈ ([7] : List Nat), x < 2 ^ 32 := by
  intro x hx
  simp at hx
  rcases hx with rfl
  decide

private theorem ring_bounds_7_8 : ∀ x ∈ ([7, 8] : List Nat), x < 2 ^ 32 := by
  intro x hx
  simp at hx
  rcases hx with rfl | rfl <;> decide

private theorem ring_bounds_7_8_9 : ∀ x ∈ ([7, 8, 9] : List Nat), x < 2 ^ 32 := by
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl <;> decide

theorem ringBadCapPlacement_shape : w2Shape 0 ringBadCapPlacement := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_⟩
  · exact ring_disjoint_by_blocks (b1 := 1) (b2 := 2) (o1 := 0) (l1 := 0)
      (o2 := 0) (l2 := 8) (by decide)
  · exact ring_disjoint_by_blocks (b1 := 1) (b2 := 3) (o1 := 0) (l1 := 0)
      (o2 := 0) (l2 := 4) (by decide)
  · exact ring_disjoint_by_blocks (b1 := 2) (b2 := 3) (o1 := 0) (l1 := 8)
      (o2 := 0) (l2 := 4) (by decide)

theorem ringBadCapMem_valid :
    ringBadCapPlacement.toPlacement.Valid ringBadCapMem := by
  rcases ringBadCapPlacement_shape with ⟨_,_,_,_,_,_, hSC, hST, hCT⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · show RegionsDisjoint
      [ringBadCapPlacement.slots, ringBadCapPlacement.ctrl, ringBadCapPlacement.tmp]
    simp [RegionsDisjoint, hSC, hST, hCT]
  · intro r hr
    simp only [W2Placement.toPlacement, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl
    · simp [ringBadCapMem, ringBadCapPlacement, Mem.inBounds, Mem.writable,
        Alloc.canWrite, ringZeroAlloc]
    · simp [ringBadCapMem, ringBadCapPlacement, Mem.inBounds, Mem.writable,
        Alloc.canWrite, ringZeroAlloc]
  · intro r hr
    simp only [W2Placement.toPlacement, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl
    simp [ringBadCapMem, ringBadCapPlacement, Mem.inBounds, Mem.writable,
      Alloc.canWrite, ringZeroAlloc]
  · intro r hr
    simp [W2Placement.toPlacement] at hr

theorem ringWitnessMem_rep (head : Nat) (q : List Nat) (stale : Nat)
    (hhead : head < 3) (hlen : q.length ≤ 3)
    (hb : ∀ x ∈ q, x < 2 ^ 32) (hs : stale < 2 ^ 32) :
    ringFifoRep w2PlacementWitness 3 q (ringWitnessMem head q stale) := by
  refine ⟨head, ?_⟩
  refine ⟨w2Placement_witness, ringWitnessMem_valid head q stale, hlen, hhead,
    ringWitness_ctlHead_priv head q stale hhead hlen hs,
    ringWitness_ctlCount_priv head q stale hhead hlen hs, ?_⟩
  intro j hj
  have hj3 : j < 3 := Nat.lt_of_lt_of_le hj hlen
  have hi3 : (head + j) % 3 < 3 := Nat.mod_lt _ (by decide)
  have hslot := ringWitness_slotWord_priv head q stale hb hs ((head + j) % 3) hi3
  have hidx : FifoLayout.slotIndex .ring head j 3 = (head + j) % 3 := rfl
  have hcyc := ring_slot_cycle hhead hj3
  rw [hidx, hslot, hcyc, w2_getD_eq_get hj stale]

theorem ringWitnessMem_head (head : Nat) (q : List Nat) (stale : Nat)
    (hhead : head < 3) (hlen : q.length ≤ 3) (hs : stale < 2 ^ 32) :
    w2CtlHead (ringWitnessMem head q stale) w2PlacementWitness = some head := by
  exact ringWitness_ctlHead_priv head q stale hhead hlen hs

theorem ringWitnessMem_count (head : Nat) (q : List Nat) (stale : Nat)
    (hhead : head < 3) (hlen : q.length ≤ 3) (hs : stale < 2 ^ 32) :
    w2CtlCount (ringWitnessMem head q stale) w2PlacementWitness = some q.length := by
  exact ringWitness_ctlCount_priv head q stale hhead hlen hs

theorem ringWitnessMem_slotWord (head : Nat) (q : List Nat) (stale : Nat)
    (hhead : head < 3) (hlen : q.length ≤ 3) (hb : ∀ x ∈ q, x < 2 ^ 32)
    (hs : stale < 2 ^ 32) (j : Nat) (hj : j < 3) :
    w2SlotWord (ringWitnessMem head q stale) w2PlacementWitness j =
      some (q.getD ((j + 3 - head) % 3) stale) := by
  exact ringWitness_slotWord_priv head q stale hb hs j hj

theorem w2Ring_fifo_init_ok_witness :
    ∃ res : SourceResult,
      Compare.Run w2RingProg "fifo_init"
        (w2InitArgs w2PlacementWitness 3) (ringWitnessMem 0 [] 99) res ∧
      res.v = .int 0 ∧ ringFifoRep w2PlacementWitness 3 [] res.mem := by
  let m : Mem := ringWitnessMem 0 [] 99
  obtain ⟨m', hBody, hrep', _⟩ :=
    w2RingFifoInit_body_run_ok w2PlacementWitness 3 m .stop
      w2Placement_witness (ringWitnessMem_valid 0 [] 99)
  refine ⟨⟨.int 0, m'⟩, ?_, rfl, hrep'⟩
  simpa [m] using ring_prog_run_of_bodyRun w2Ring_fifo_init_lookup hBody

theorem w2Ring_fifo_init_badCap_witness :
    ∃ res : SourceResult,
      Compare.Run w2RingProg "fifo_init"
        (w2InitArgs ringBadCapPlacement 0) ringBadCapMem res ∧
      res.v = .int 3 ∧ res.mem = ringBadCapMem := by
  refine ⟨⟨.int 3, ringBadCapMem⟩, ?_, rfl, rfl⟩
  exact ring_prog_run_of_bodyRun w2Ring_fifo_init_lookup
    (w2RingFifoInit_body_run_badCap ringBadCapPlacement ringBadCapMem .stop
      ringBadCapPlacement_shape ringBadCapMem_valid)

theorem w2Ring_fifo_size_witness :
    ∃ res : SourceResult,
      Compare.Run w2RingProg "fifo_size"
        (w2SizeArgs w2PlacementWitness) (ringWitnessMem 2 [7, 8] 99) res ∧
      res.v = .int 2 ∧ res.mem = ringWitnessMem 2 [7, 8] 99 := by
  let m : Mem := ringWitnessMem 2 [7, 8] 99
  have hrep : ringFifoRep w2PlacementWitness 3 [7, 8] m :=
    ringWitnessMem_rep 2 [7, 8] 99 (by decide) (by decide) ring_bounds_7_8 (by decide)
  have hBody := w2RingFifoSize_body_run w2PlacementWitness 3 [7, 8] m .stop hrep
  refine ⟨⟨.int 2, m⟩, ?_, rfl, rfl⟩
  simpa [m] using ring_prog_run_of_bodyRun w2Ring_fifo_size_lookup hBody

theorem w2Ring_fifo_push_ok_witness :
    ∃ res : SourceResult,
      Compare.Run w2RingProg "fifo_push"
        (w2PushArgs w2PlacementWitness 3 9) (ringWitnessMem 2 [7] 99) res ∧
      res.v = .int 0 ∧
      ringFifoRep w2PlacementWitness 3 [7, 9] res.mem := by
  let m : Mem := ringWitnessMem 2 [7] 99
  have hrep : ringFifoRep w2PlacementWitness 3 [7] m :=
    ringWitnessMem_rep 2 [7] 99 (by decide) (by decide) ring_bounds_7 (by decide)
  obtain ⟨m', hBody, hrep', _⟩ :=
    w2RingFifoPush_body_run_ok w2PlacementWitness 3 [7] m .stop 9 hrep
      (by decide) (by decide)
  refine ⟨⟨.int 0, m'⟩, ?_, rfl, ?_⟩
  · simpa [m] using ring_prog_run_of_bodyRun w2Ring_fifo_push_lookup hBody
  · simpa using hrep'

theorem w2Ring_fifo_push_full_witness :
    ∃ res : SourceResult,
      Compare.Run w2RingProg "fifo_push"
        (w2PushArgs w2PlacementWitness 3 10) (ringWitnessMem 2 [7, 8, 9] 99) res ∧
      res.v = .int 1 ∧ res.mem = ringWitnessMem 2 [7, 8, 9] 99 ∧
      ringFifoRep w2PlacementWitness 3 [7, 8, 9] res.mem := by
  let m : Mem := ringWitnessMem 2 [7, 8, 9] 99
  have hrep : ringFifoRep w2PlacementWitness 3 [7, 8, 9] m :=
    ringWitnessMem_rep 2 [7, 8, 9] 99 (by decide) (by decide)
      ring_bounds_7_8_9 (by decide)
  have hBody :=
    w2RingFifoPush_body_run_full w2PlacementWitness 3 [7, 8, 9] m .stop 10 hrep
      (by decide) (by decide)
  refine ⟨⟨.int 1, m⟩, ?_, rfl, rfl, ?_⟩
  · simpa [m] using ring_prog_run_of_bodyRun w2Ring_fifo_push_lookup hBody
  · simpa [m] using hrep

theorem w2Ring_fifo_push_badCap_witness :
    ∃ res : SourceResult,
      Compare.Run w2RingProg "fifo_push"
        (w2PushArgs ringBadCapPlacement 0 10) ringBadCapMem res ∧
      res.v = .int 3 ∧ res.mem = ringBadCapMem := by
  refine ⟨⟨.int 3, ringBadCapMem⟩, ?_, rfl, rfl⟩
  exact ring_prog_run_of_bodyRun w2Ring_fifo_push_lookup
    (w2RingFifoPush_body_run_badCap ringBadCapPlacement ringBadCapMem .stop 10
      ringBadCapPlacement_shape ringBadCapMem_valid ringBadCapMem_ctrlReadable
      (by decide))

theorem w2Ring_fifo_pop_ok_witness :
    ∃ res : SourceResult,
      Compare.Run w2RingProg "fifo_pop"
        (w2PopArgs w2PlacementWitness 3) (ringWitnessMem 2 [7, 8] 99) res ∧
      res.v = .int 0 ∧
      ringFifoRep w2PlacementWitness 3 [8] res.mem ∧
      wordAt res.mem w2PlacementWitness.tmp = some 7 ∧
      w2SlotWord res.mem w2PlacementWitness 1 = some 99 ∧
      w2SlotWord res.mem w2PlacementWitness 2 = some 7 := by
  let m : Mem := ringWitnessMem 2 [7, 8] 99
  have hrep : ringFifoRep w2PlacementWitness 3 (7 :: [8]) m :=
    ringWitnessMem_rep 2 [7, 8] 99 (by decide) (by decide) ring_bounds_7_8 (by decide)
  obtain ⟨m', hBody, hrep', hword', _, hslotPres⟩ :=
    w2RingFifoPop_body_run_ok w2PlacementWitness 3 7 [8] m .stop hrep
  refine ⟨⟨.int 0, m'⟩, ?_, rfl, hrep', hword', ?_, ?_⟩
  · simpa [m] using ring_prog_run_of_bodyRun w2Ring_fifo_pop_lookup hBody
  · have hm1 : w2SlotWord (ringWitnessMem 2 [7, 8] 99) w2PlacementWitness 1 =
        some 99 := by
      have h := ringWitnessMem_slotWord 2 [7, 8] 99 (by decide) (by decide)
        ring_bounds_7_8 (by decide) 1 (by decide)
      simpa using h
    have hs1 := hslotPres 1 (by decide : 1 < 3)
    simpa [m] using hs1.trans hm1
  · have hm2 : w2SlotWord (ringWitnessMem 2 [7, 8] 99) w2PlacementWitness 2 =
        some 7 := by
      have h := ringWitnessMem_slotWord 2 [7, 8] 99 (by decide) (by decide)
        ring_bounds_7_8 (by decide) 2 (by decide)
      simpa using h
    have hs2 := hslotPres 2 (by decide : 2 < 3)
    simpa [m] using hs2.trans hm2

theorem w2Ring_fifo_pop_empty_witness :
    ∃ res : SourceResult,
      Compare.Run w2RingProg "fifo_pop"
        (w2PopArgs w2PlacementWitness 3) (ringWitnessMem 2 [] 99) res ∧
      res.v = .int 2 ∧ res.mem = ringWitnessMem 2 [] 99 ∧
      ringFifoRep w2PlacementWitness 3 [] res.mem := by
  let m : Mem := ringWitnessMem 2 [] 99
  have hrep : ringFifoRep w2PlacementWitness 3 [] m :=
    ringWitnessMem_rep 2 [] 99 (by decide) (by decide) ring_bounds_empty (by decide)
  have hBody := w2RingFifoPop_body_run_empty w2PlacementWitness 3 m .stop hrep
  refine ⟨⟨.int 2, m⟩, ?_, rfl, rfl, ?_⟩
  · simpa [m] using ring_prog_run_of_bodyRun w2Ring_fifo_pop_lookup hBody
  · simpa [m] using hrep

theorem w2Ring_fifo_pop_badCap_witness :
    ∃ res : SourceResult,
      Compare.Run w2RingProg "fifo_pop"
        (w2PopArgs ringBadCapPlacement 0) ringBadCapMem res ∧
      res.v = .int 3 ∧ res.mem = ringBadCapMem := by
  refine ⟨⟨.int 3, ringBadCapMem⟩, ?_, rfl, rfl⟩
  exact ring_prog_run_of_bodyRun w2Ring_fifo_pop_lookup
    (w2RingFifoPop_body_run_badCap ringBadCapPlacement ringBadCapMem .stop
      ringBadCapPlacement_shape ringBadCapMem_valid ringBadCapMem_ctrlReadable)

end Compare.Iris
