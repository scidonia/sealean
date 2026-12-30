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

private theorem w2_region_disjoint_symm {r s : Region} (h : r.Disjoint s) : s.Disjoint r :=
  fun l hl hs => h l hs hl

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
  have hcast : ((4 : Nat) : Int) = (4 : Int) := rfl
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

private theorem w2_evalExpr_i_plus_one {env : Env} {m : Mem} {i : Nat}
    (henvi : env "i" = some (.int (i : Int))) (hi1 : i + 1 < 2 ^ 32) :
    Sealean.C.Source.evalExpr env m
      (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
        (SExpr.num 1 STy.int) STy.u32) =
      .ok (.int ((i + 1 : Nat) : Int)) := by
  have hbase : Sealean.C.Source.evalExpr env m (.var "i" STy.u32) = .ok (.int (i : Int)) := by
    simp [Sealean.C.Source.evalExpr, henvi]
  have hi32 : i < 2 ^ 32 := by omega
  have hbaseTy : (SExpr.var "i" STy.u32).ty = STy.u32 := rfl
  have hEq := w2_norm_add_nat_cast (a := i) (d := 1) hi1
  exact w2_evalExpr_add_nat_to (base := .var "i" STy.u32) (x := (i : Int))
    (d := 1) (res := i + 1) hbase hbaseTy (Int.natCast_nonneg i)
    (by rw [w2_pow32_cast]; exact_mod_cast hi32)
    w2_castVal_int_u32_one w2_normalize32_one hEq

private theorem w2_evalCond_lt_inc_i_count {env : Env} {m : Mem} {i count : Nat}
    (henvi : env "i" = some (.int (i : Int)))
    (henvc : env "count" = some (.int (count : Int)))
    (hi1 : i + 1 < 2 ^ 32) (hcount : count < 2 ^ 32) :
    Sealean.C.Source.evalCond env m
      (SExpr.cmp SCmpOp.lt
        (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
          (SExpr.num 1 STy.int) STy.u32)
        (SExpr.var "count" STy.u32)) =
      .ok (decide (i + 1 < count)) := by
  have ha := w2_evalExpr_i_plus_one (m := m) henvi hi1
  have hb : Sealean.C.Source.evalExpr env m (.var "count" STy.u32) = .ok (.int (count : Int)) := by
    simp [Sealean.C.Source.evalExpr, henvc]
  have hc : STy.usualConversion
      (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
        (SExpr.num 1 STy.int) STy.u32).ty
      (SExpr.var "count" STy.u32).ty = some STy.u32 := by
    decide
  have hca : castVal
      (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
        (SExpr.num 1 STy.int) STy.u32).ty STy.u32
      (.int ((i + 1 : Nat) : Int)) = .ok (.int ((i + 1 : Nat) : Int)) := by
    exact w2_castVal_u32_u32_range (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hi1)
  have hcb : castVal (SExpr.var "count" STy.u32).ty STy.u32
      (.int (count : Int)) = .ok (.int (count : Int)) := by
    exact w2_castVal_u32_u32_range (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hcount)
  have h := w2_evalCond_cmp_u32 (op := .lt) hc ha hb hca hcb
    (Int.natCast_nonneg _)
    (by rw [w2_pow32_cast]; exact_mod_cast hi1)
    (Int.natCast_nonneg _)
    (by rw [w2_pow32_cast]; exact_mod_cast hcount)
  have heq : decide ((i : Int) + 1 < (count : Int)) =
      decide (i + 1 < count) := by
    rw [decide_eq_decide]
    constructor <;> intro hh <;> omega
  simpa [heq] using h

/-! ## Shift helper and public wrapper bodies -/

def shiftFifoInitBody : SStmt :=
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

def shiftFifoSizeBody : SStmt :=
  SStmt.ret (some (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
    (SExpr.num 1 STy.int) STy.u32))

def shiftFifoPushBody : SStmt :=
  SStmt.seq
    (SStmt.decl "count" STy.u32
      (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 1 STy.int) STy.u32))
    (SStmt.seq
      (SStmt.ite
        (SExpr.cmp SCmpOp.eq (SExpr.var "cap" STy.u32) (SExpr.num 0 STy.int))
        (SStmt.ret (some (SExpr.num 3 STy.int))) SStmt.skip)
      (SStmt.seq
        (SStmt.ite
          (SExpr.cmp SCmpOp.ge (SExpr.var "count" STy.u32)
            (SExpr.var "cap" STy.u32))
          (SStmt.ret (some (SExpr.num 1 STy.int))) SStmt.skip)
        (SStmt.seq
          (SStmt.assign
            (SLValue.index (SExpr.var "slots" (STy.ptr STy.u32))
              (SExpr.var "count" STy.u32) STy.u32)
            (SExpr.var "v" STy.u32))
          (SStmt.seq
            (SStmt.assign
              (SLValue.index (SExpr.var "ctrl" (STy.ptr STy.u32))
                (SExpr.num 1 STy.int) STy.u32)
              (SExpr.arith SArithOp.add (SExpr.var "count" STy.u32)
                (SExpr.num 1 STy.int) STy.u32))
            (SStmt.ret (some (SExpr.num 0 STy.int)))))))

def shiftFifoPopBody : SStmt :=
  SStmt.seq
    (SStmt.decl "count" STy.u32
      (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 1 STy.int) STy.u32))
    (SStmt.seq
      (SStmt.decl "i" STy.u32 (SExpr.num 0 STy.int))
      (SStmt.seq
        (SStmt.decl "v" STy.u32 (SExpr.num 0 STy.int))
        (SStmt.seq
          (SStmt.ite
            (SExpr.cmp SCmpOp.eq (SExpr.var "cap" STy.u32) (SExpr.num 0 STy.int))
            (SStmt.ret (some (SExpr.num 3 STy.int))) SStmt.skip)
          (SStmt.seq
            (SStmt.ite
              (SExpr.cmp SCmpOp.eq (SExpr.var "count" STy.u32)
                (SExpr.num 0 STy.int))
              (SStmt.ret (some (SExpr.num 2 STy.int))) SStmt.skip)
            (SStmt.seq
              (SStmt.assign (SLValue.var "v" STy.u32)
                (SExpr.index (SExpr.var "slots" (STy.ptr STy.u32))
                  (SExpr.num 0 STy.int) STy.u32))
              (SStmt.seq
                (SStmt.assign
                  (SLValue.index (SExpr.var "out" (STy.ptr STy.u32))
                    (SExpr.num 0 STy.int) STy.u32)
                  (SExpr.var "v" STy.u32))
                (SStmt.seq
                  (SStmt.assign (SLValue.var "i" STy.u32) (SExpr.num 0 STy.int))
                  (SStmt.seq
                    (SStmt.loop
                      (SExpr.cmp SCmpOp.lt
                        (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
                          (SExpr.num 1 STy.int) STy.u32)
                        (SExpr.var "count" STy.u32))
                      (SStmt.seq
                        (SStmt.assign
                          (SLValue.index (SExpr.var "slots" (STy.ptr STy.u32))
                            (SExpr.var "i" STy.u32) STy.u32)
                          (SExpr.index (SExpr.var "slots" (STy.ptr STy.u32))
                            (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
                              (SExpr.num 1 STy.int) STy.u32) STy.u32))
                        (SStmt.assign (SLValue.var "i" STy.u32)
                          (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
                            (SExpr.num 1 STy.int) STy.u32))))
                    (SStmt.seq
                      (SStmt.assign
                        (SLValue.index (SExpr.var "ctrl" (STy.ptr STy.u32))
                          (SExpr.num 1 STy.int) STy.u32)
                        (SExpr.arith SArithOp.sub (SExpr.var "count" STy.u32)
                          (SExpr.num 1 STy.int) STy.u32))
                      (SStmt.ret (some (SExpr.num 0 STy.int))))))))))))

def fifoInitBody : SStmt :=
  SStmt.seq
    (SStmt.decl "r" STy.u32 (SExpr.num 0 STy.int))
    (SStmt.seq
      (SStmt.call "shift_fifo_init"
        [SExpr.var "ctrl" (STy.ptr STy.u32), SExpr.var "cap" STy.u32]
        (some ("r", STy.u32)))
      (SStmt.ret (some (SExpr.var "r" STy.u32))))

def fifoSizeBody : SStmt :=
  SStmt.seq
    (SStmt.decl "r" STy.u32 (SExpr.num 0 STy.int))
    (SStmt.seq
      (SStmt.call "shift_fifo_size"
        [SExpr.var "ctrl" (STy.ptr STy.u32)]
        (some ("r", STy.u32)))
      (SStmt.ret (some (SExpr.var "r" STy.u32))))

def fifoPushBody : SStmt :=
  SStmt.seq
    (SStmt.decl "r" STy.u32 (SExpr.num 0 STy.int))
    (SStmt.seq
      (SStmt.call "shift_fifo_push"
        [SExpr.var "slots" (STy.ptr STy.u32), SExpr.var "ctrl" (STy.ptr STy.u32),
         SExpr.var "cap" STy.u32, SExpr.var "v" STy.u32]
        (some ("r", STy.u32)))
      (SStmt.ret (some (SExpr.var "r" STy.u32))))

def fifoPopBody : SStmt :=
  SStmt.seq
    (SStmt.decl "r" STy.u32 (SExpr.num 0 STy.int))
    (SStmt.seq
      (SStmt.call "shift_fifo_pop"
        [SExpr.var "slots" (STy.ptr STy.u32), SExpr.var "ctrl" (STy.ptr STy.u32),
         SExpr.var "cap" STy.u32, SExpr.var "out" (STy.ptr STy.u32)]
        (some ("r", STy.u32)))
      (SStmt.ret (some (SExpr.var "r" STy.u32))))

/-! ## Shift function terms -/

def shiftFifoInitFunc : SFunc :=
  { name := "shift_fifo_init", ret := STy.u32,
    params := [("ctrl", .ptr .u32), ("cap", .u32)], body := shiftFifoInitBody }

def shiftFifoSizeFunc : SFunc :=
  { name := "shift_fifo_size", ret := STy.u32,
    params := [("ctrl", .ptr .u32)], body := shiftFifoSizeBody }

def shiftFifoPushFunc : SFunc :=
  { name := "shift_fifo_push", ret := STy.u32,
    params := [("slots", .ptr .u32), ("ctrl", .ptr .u32), ("cap", .u32),
      ("v", .u32)], body := shiftFifoPushBody }

def shiftFifoPopFunc : SFunc :=
  { name := "shift_fifo_pop", ret := STy.u32,
    params := [("slots", .ptr .u32), ("ctrl", .ptr .u32), ("cap", .u32),
      ("out", .ptr .u32)], body := shiftFifoPopBody }

def fifoInitFunc : SFunc :=
  { name := "fifo_init", ret := STy.u32, params := w2InitParams,
    body := fifoInitBody }

def fifoSizeFunc : SFunc :=
  { name := "fifo_size", ret := STy.u32, params := w2SizeParams,
    body := fifoSizeBody }

def fifoPushFunc : SFunc :=
  { name := "fifo_push", ret := STy.u32, params := w2PushParams,
    body := fifoPushBody }

def fifoPopFunc : SFunc :=
  { name := "fifo_pop", ret := STy.u32, params := w2PopParams,
    body := fifoPopBody }

/-! ## Lookup and body pins -/

theorem w2Shift_shift_init_lookup : w2ShiftProg.lookup "shift_fifo_init" = some shiftFifoInitFunc := by rfl

theorem w2Shift_shift_size_lookup : w2ShiftProg.lookup "shift_fifo_size" = some shiftFifoSizeFunc := by rfl

theorem w2Shift_shift_push_lookup : w2ShiftProg.lookup "shift_fifo_push" = some shiftFifoPushFunc := by rfl

theorem w2Shift_shift_pop_lookup : w2ShiftProg.lookup "shift_fifo_pop" = some shiftFifoPopFunc := by rfl

theorem w2Shift_fifo_init_lookup : w2ShiftProg.lookup "fifo_init" = some fifoInitFunc := by rfl

theorem w2Shift_fifo_size_lookup : w2ShiftProg.lookup "fifo_size" = some fifoSizeFunc := by rfl

theorem w2Shift_fifo_push_lookup : w2ShiftProg.lookup "fifo_push" = some fifoPushFunc := by rfl

theorem w2Shift_fifo_pop_lookup : w2ShiftProg.lookup "fifo_pop" = some fifoPopFunc := by rfl

theorem shift_fifo_init_body : bodyOf w2ShiftProg "shift_fifo_init" = shiftFifoInitBody := by rfl

theorem shift_fifo_size_body : bodyOf w2ShiftProg "shift_fifo_size" = shiftFifoSizeBody := by rfl

theorem shift_fifo_push_body : bodyOf w2ShiftProg "shift_fifo_push" = shiftFifoPushBody := by rfl

theorem shift_fifo_pop_body : bodyOf w2ShiftProg "shift_fifo_pop" = shiftFifoPopBody := by rfl

theorem fifo_init_body : bodyOf w2ShiftProg "fifo_init" = fifoInitBody := by rfl

theorem fifo_size_body : bodyOf w2ShiftProg "fifo_size" = fifoSizeBody := by rfl

theorem fifo_push_body : bodyOf w2ShiftProg "fifo_push" = fifoPushBody := by rfl

theorem fifo_pop_body : bodyOf w2ShiftProg "fifo_pop" = fifoPopBody := by rfl

/-! ## Shift representation predicate -/

def shiftFifoRep (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem) : Prop :=
  D.WellFormed cap ∧ D.toPlacement.Valid m ∧ q.length ≤ cap ∧
  w2CtlHead m D = some 0 ∧ w2CtlCount m D = some q.length ∧
  (∀ j (hj : j < q.length), w2SlotWord m D j = some (q.get ⟨j, hj⟩))

theorem shiftFifoRep_shape {D : W2Placement} {cap : Nat} {q : List Nat} {m : Mem}
    (h : shiftFifoRep D cap q m) :
    D.WellFormed cap ∧ D.toPlacement.Valid m ∧ q.length ≤ cap := by
  rcases h with ⟨hWF, hvalid, hlen, _, _, _⟩
  exact ⟨hWF, hvalid, hlen⟩

theorem shiftFifoRep_frame {D : W2Placement} {cap : Nat} {q : List Nat}
    {m m' : Mem} {F : Footprint}
    (h : shiftFifoRep D cap q m) (hFp : WithinFootprint m m' F)
    (hdisj : F.Disjoint (w2DataFootprint D)) : shiftFifoRep D cap q m' := by
  rcases h with ⟨hWF, hvalid, hlen, hhead, hcount, hslots⟩
  have hshape : w2Shape cap D := hWF.2.2
  have hslotsLen : D.slots.len = 4 * cap := hshape.1
  have hctrlLen : D.ctrl.len = 8 := hshape.2.2.1
  refine ⟨hWF, ?_, hlen, ?_, ?_, ?_⟩
  · exact w2_valid_of_blockAgree hFp.1.2.2 hvalid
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
    have hhead' : w2WordAt m D.ctrl.block D.ctrl.off = some 0 := hhead
    unfold w2CtlHead
    change wordAt m' ⟨D.ctrl.block, D.ctrl.off, 4⟩ = some 0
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
    have hout : ∀ i, i < 4 →
        Loc.mk D.slots.block (D.slots.off + 4 * j + i) ∉ F := by
      intro i hi hF
      have hl : Loc.mk D.slots.block (D.slots.off + 4 * j + i) ∈ D.slots.footprint := by
        unfold Region.footprint
        rw [Footprint.mem_range_iff]
        refine ⟨rfl, ?_, ?_⟩
        · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        · rw [hslotsLen]
          have hjcap : j + 1 ≤ cap := Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hj hlen)
          have h1 : 4 * j + 4 ≤ 4 * cap := by
            have h := Nat.mul_le_mul_left 4 hjcap
            rw [Nat.mul_add, Nat.mul_one] at h
            exact h
          have hbound : 4 * j + i < 4 * cap := by
            have hin : 4 * j + i < 4 * j + 4 := Nat.add_lt_add_left hi (4 * j)
            exact Nat.lt_of_lt_of_le hin h1
          have h' := Nat.add_lt_add_left hbound D.slots.off
          simpa [Nat.add_assoc] using h'
      exact hdisj _ hF (w2_slots_subset_data D _ hl)
    have heq := w2_wordAt_congr_of_heapAgrees (m := m) (m' := m')
      (fp := F) (r := ⟨D.slots.block, D.slots.off + 4 * j, 4⟩) hFp.1 hout
    unfold w2SlotWord
    have heqW : w2WordAt m' D.slots.block (D.slots.off + 4 * j) =
        w2WordAt m D.slots.block (D.slots.off + 4 * j) := by
      rw [w2_wordAt_region m' ⟨D.slots.block, D.slots.off + 4 * j, 4⟩,
        w2_wordAt_region m ⟨D.slots.block, D.slots.off + 4 * j, 4⟩]
      exact heq.symm
    rw [heqW]
    exact hslots j hj

theorem shiftFifoRep_bounded {D : W2Placement} {cap : Nat} {q : List Nat} {m : Mem}
    (h : shiftFifoRep D cap q m) : ∀ x ∈ q, x < 2 ^ 32 := by
  intro x hx
  obtain ⟨j, hj, hxeq⟩ := List.mem_iff_getElem.mp hx
  have hword := h.2.2.2.2.2 j hj
  have hword' : w2SlotWord m D j = some x := by
    have hget : q.get ⟨j, hj⟩ = x := by
      rw [List.get_eq_getElem, hxeq]
    rw [hword, hget]
  simpa [w2SlotWord] using w2_w2WordAt_lt hword'

set_option linter.unusedVariables false in
def w2ShiftFifoRep : FifoRep :=
  { rep := shiftFifoRep
    shape := fun D cap q m h => shiftFifoRep_shape h
    frame := fun D cap q m m' F h hFp hdisj => shiftFifoRep_frame h hFp hdisj
    bounded := fun D cap q m h => shiftFifoRep_bounded h }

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

private theorem w2_length_lt_pow32 {D : W2Placement} {cap : Nat} {q : List Nat} {m : Mem}
    (hrep : shiftFifoRep D cap q m) : q.length < 2 ^ 32 := by
  have h : q.length ≤ cap := hrep.2.2.1
  exact Nat.lt_of_le_of_lt h (w2_cap_lt_pow32_of_WF hrep.1)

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

private def w2PopDeclCount : SStmt :=
  SStmt.decl "count" STy.u32
    (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32)

private def w2PopDeclI : SStmt :=
  SStmt.decl "i" STy.u32 (SExpr.num 0 STy.int)

private def w2PopDeclV : SStmt :=
  SStmt.decl "v" STy.u32 (SExpr.num 0 STy.int)

private def w2PopIteCap : SStmt :=
  SStmt.ite
    (SExpr.cmp SCmpOp.eq (SExpr.var "cap" STy.u32) (SExpr.num 0 STy.int))
    (SStmt.ret (some (SExpr.num 3 STy.int))) SStmt.skip

private def w2PopIteCount : SStmt :=
  SStmt.ite
    (SExpr.cmp SCmpOp.eq (SExpr.var "count" STy.u32)
      (SExpr.num 0 STy.int))
    (SStmt.ret (some (SExpr.num 2 STy.int))) SStmt.skip

private def w2PopAssignV : SStmt :=
  SStmt.assign (SLValue.var "v" STy.u32)
    (SExpr.index (SExpr.var "slots" (STy.ptr STy.u32))
      (SExpr.num 0 STy.int) STy.u32)

private def w2PopAssignOut : SStmt :=
  SStmt.assign
    (SLValue.index (SExpr.var "out" (STy.ptr STy.u32))
      (SExpr.num 0 STy.int) STy.u32)
    (SExpr.var "v" STy.u32)

private def w2PopAssignI : SStmt :=
  SStmt.assign (SLValue.var "i" STy.u32) (SExpr.num 0 STy.int)

private def w2PopIncI : SStmt :=
  SStmt.assign (SLValue.var "i" STy.u32)
    (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
      (SExpr.num 1 STy.int) STy.u32)

private def w2PopLoopCond : SExpr :=
  SExpr.cmp SCmpOp.lt
    (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
      (SExpr.num 1 STy.int) STy.u32)
    (SExpr.var "count" STy.u32)

private def w2PopLoopBody : SStmt :=
  SStmt.seq
    (SStmt.assign
      (SLValue.index (SExpr.var "slots" (STy.ptr STy.u32))
        (SExpr.var "i" STy.u32) STy.u32)
      (SExpr.index (SExpr.var "slots" (STy.ptr STy.u32))
        (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
          (SExpr.num 1 STy.int) STy.u32) STy.u32))
    w2PopIncI

private def w2PopLoop : SStmt :=
  SStmt.loop w2PopLoopCond w2PopLoopBody

private def w2PopAssignCtrl : SStmt :=
  SStmt.assign
    (SLValue.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32)
    (SExpr.arith SArithOp.sub (SExpr.var "count" STy.u32)
      (SExpr.num 1 STy.int) STy.u32)

private def w2PopRet0 : SStmt :=
  SStmt.ret (some (SExpr.num 0 STy.int))

private def w2PopRestLoop : SStmt :=
  SStmt.seq w2PopAssignCtrl w2PopRet0

private def w2PopRestI : SStmt :=
  SStmt.seq w2PopLoop w2PopRestLoop

private def w2PopRestOut : SStmt :=
  SStmt.seq w2PopAssignI w2PopRestI

private def w2PopRestV : SStmt :=
  SStmt.seq w2PopAssignOut w2PopRestOut

private def w2PopRestCount : SStmt :=
  SStmt.seq w2PopAssignV w2PopRestV

private def w2PopRestCap : SStmt :=
  SStmt.seq w2PopIteCount w2PopRestCount

private def w2PopRestVDecl : SStmt :=
  SStmt.seq w2PopIteCap w2PopRestCap

private def w2PopRestIDecl : SStmt :=
  SStmt.seq w2PopDeclV w2PopRestVDecl

private def w2PopRestCountDecl : SStmt :=
  SStmt.seq w2PopDeclI w2PopRestIDecl

private theorem w2PopBody_decomp :
    shiftFifoPopBody = SStmt.seq w2PopDeclCount w2PopRestCountDecl := rfl

private theorem w2_getD_eq_get {l : List Nat} {j : Nat} (hj : j < l.length) :
    l.getD j 0 = l.get ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  simp [List.get_eq_getElem]

private theorem w2_cons_getD_succ (v : Nat) (l : List Nat) (j : Nat) :
    (v :: l).getD (j + 1) 0 = l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  cases j <;> simp

private def w2PopLoopK (k : SCont) : SCont :=
  SCont.loop w2PopLoopCond w2PopLoopBody (.seq w2PopRestLoop k)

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

private theorem w2_ctlCount_slot_store {m m1 : Mem} {D : W2Placement}
    {cap : Nat} {i : Nat} {z : Int}
    (hshape : w2Shape cap D)
    (hst : m.store .u32 D.slots.block (D.slots.off + 4 * i) (.int z) = .ok m1)
    (hi : i < cap) :
    w2CtlCount m1 D = w2CtlCount m D := by
  unfold w2CtlCount
  exact w2_ctlWord_slot_store hshape hst hi (by decide : 4 + 4 ≤ 8)

private noncomputable def w2PopBodyState (env : Env) (m : Mem) (k : SCont) : SState :=
  ⟨env, m, w2ShiftProg, STy.u32, w2PopLoopBody, w2PopLoopK k⟩

private noncomputable def w2PopExitState (env : Env) (m : Mem) (k : SCont) : SState :=
  ⟨env, m, w2ShiftProg, STy.u32, w2PopRestLoop, k⟩

private noncomputable def w2PopLoopState (env : Env) (m : Mem) (k : SCont) : SState :=
  ⟨env, m, w2ShiftProg, STy.u32, w2PopLoop, .seq w2PopRestLoop k⟩

private theorem w2Pop_body_iter_run
    (D : W2Placement) (cap : Nat) (kOut : SCont) (q : List Nat) (m0 : Mem)
    (hshape : w2Shape cap D) (hnle : q.length ≤ cap)
    (hnpos : 0 < q.length) (hn32 : q.length < 2 ^ 32) :
    ∀ (r : Nat) (i : Nat) (m : Mem) (env : Env),
      q.length - 1 - i = r → i + 1 < q.length →
      D.toPlacement.Valid m →
      w2CtlHead m D = some 0 →
      w2CtlCount m D = some q.length →
      (∀ j, j < i → w2SlotWord m D j = some (q.getD (j + 1) 0)) →
      (∀ j, i ≤ j → j < q.length → w2SlotWord m D j = some (q.getD j 0)) →
      WithinFootprint m0 m (w2DataFootprint D) →
      env "slots" = some (.ptr D.slots.block D.slots.off) →
      env "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) →
      env "count" = some (.int (q.length : Int)) →
      env "i" = some (.int (i : Int)) →
      ∃ steps m' env',
        SRunN (w2PopBodyState env m kOut) steps
          (.step (w2PopExitState env' m' kOut)) ∧
        D.toPlacement.Valid m' ∧
        w2CtlHead m' D = some 0 ∧
        w2CtlCount m' D = some q.length ∧
        (∀ j, j < q.length - 1 →
          w2SlotWord m' D j = some (q.getD (j + 1) 0)) ∧
        WithinFootprint m0 m' (w2DataFootprint D) ∧
        env' "count" = some (.int (q.length : Int)) ∧
        env' "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) ∧
        env' "i" = some (.int ((q.length - 1 : Nat) : Int)) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro i m env hr hiBody hvalid hhead hcount hshift hunshift hfp
      henvSlots henvCtrl henvCount henvI
    have hiLt : i < q.length := by omega
    have hiCap : i < cap := Nat.lt_of_lt_of_le hiLt hnle
    have hi1_32 : i + 1 < 2 ^ 32 := Nat.lt_trans hiBody hn32
    have hi32 : i < 2 ^ 32 := Nat.lt_trans hiLt hn32
    obtain ⟨blkS, hblkS, hboundS, halS, hcanS⟩ := w2_shape_slots_data hshape hvalid
    have hbaseSlots : Sealean.C.Source.evalExpr env m
        (.var "slots" (STy.ptr STy.u32)) = .ok (.ptr D.slots.block D.slots.off) :=
      w2_evalExpr_var henvSlots
    -- load slot i+1 for the right-hand side
    have hwordRhs0 : w2SlotWord m D (i + 1) =
        some (q.getD (i + 1) 0) := hunshift (i + 1) (by omega) hiBody
    unfold w2SlotWord at hwordRhs0
    obtain ⟨hloadRhs, _, _⟩ := w2_w2WordAt_data (b := D.slots.block)
      (o := D.slots.off + 4 * (i + 1)) (x := q.getD (i + 1) 0) hwordRhs0
    have hvalLt : q.getD (i + 1) 0 < 2 ^ 32 :=
      w2_w2WordAt_lt hwordRhs0
    have hi1le : i + 1 ≤ cap := Nat.le_trans (Nat.le_of_lt hiBody) hnle
    have hboundRhs : D.slots.off + 4 * (i + 1) ≤ blkS.size :=
      Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hi1le) D.slots.off)
        hboundS
    have hidxExpr : Sealean.C.Source.evalExpr env m
        (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
          (SExpr.num 1 STy.int) STy.u32) =
        .ok (.int ((i + 1 : Nat) : Int)) :=
      w2_evalExpr_i_plus_one (m := m) henvI hi1_32
    have heRhs : Sealean.C.Source.evalExpr env m
        (SExpr.index (SExpr.var "slots" (STy.ptr STy.u32))
          (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
            (SExpr.num 1 STy.int) STy.u32) STy.u32) =
        .ok (.int ((q.getD (i + 1) 0 : Nat) : Int)) :=
      w2_evalExpr_index_u32 hbaseSlots hidxExpr rfl hi1_32 hblkS hboundRhs hloadRhs
    have hcastRhs : castVal (SExpr.index (SExpr.var "slots" (STy.ptr STy.u32))
        (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
          (SExpr.num 1 STy.int) STy.u32) STy.u32).ty STy.u32
        (.int ((q.getD (i + 1) 0 : Nat) : Int)) =
        .ok (.int ((q.getD (i + 1) 0 : Nat) : Int)) := by
      simpa [SExpr.ty] using
        w2_castVal_u32_u32_range (Int.natCast_nonneg _)
          (by rw [w2_pow32_cast]; exact_mod_cast hvalLt)
    -- left-hand address slot i
    have hidxVar : Sealean.C.Source.evalExpr env m (.var "i" STy.u32) =
        .ok (.int (i : Int)) := w2_evalExpr_var henvI
    have hboundSelf : D.slots.off + 4 * i + 4 ≤ blkS.size := by
      have h4 : 4 * i + 4 ≤ 4 * cap := w2_four_mul_succ_le hiCap
      have h2 := Nat.add_le_add_left h4 D.slots.off
      simpa [Nat.add_assoc] using Nat.le_trans h2 hboundS
    have hboundLhs : D.slots.off + 4 * i ≤ blkS.size :=
      Nat.le_trans (Nat.le_add_right _ 4) hboundSelf
    have haddrLhs : Sealean.C.Source.evalAddr env m
        (.index (SExpr.var "slots" (STy.ptr STy.u32))
          (SExpr.var "i" STy.u32) STy.u32) =
        .ok (D.slots.block, D.slots.off + 4 * i) :=
      w2_evalAddr_index_u32 hbaseSlots hidxVar rfl hi32 hblkS hboundLhs
    have halSlot : (D.slots.off + 4 * i) % 4 = 0 := w2_mod4_slot halS
    have hcanSlot : blkS.canWrite (D.slots.off + 4 * i) 4 = true := by
      have h4 : 4 * i + 4 ≤ 4 * cap := w2_four_mul_succ_le hiCap
      have hcanSub := w2_canWrite_sub hcanS h4
      exact w2_canWrite_slice (o := D.slots.off) (off := 4 * i) (len := 4) hcanSub
    have hstore : m.store .u32 D.slots.block (D.slots.off + 4 * i)
        (.int ((q.getD (i + 1) 0 : Nat) : Int)) =
        .ok (w2_storedU32 m blkS D.slots.block (D.slots.off + 4 * i)
          ((q.getD (i + 1) 0 : Nat) : Int)) :=
      w2_storeU32_eq hblkS hboundSelf halSlot hcanSlot
    let mA : Mem := w2_storedU32 m blkS D.slots.block (D.slots.off + 4 * i)
      ((q.getD (i + 1) 0 : Nat) : Int)
    have hstore' : m.store .u32 D.slots.block (D.slots.off + 4 * i)
        (.int ((q.getD (i + 1) 0 : Nat) : Int)) = .ok mA := hstore
    have hstoreLv : Sealean.C.Source.storeLValue env m
        (.index (SExpr.var "slots" (STy.ptr STy.u32))
          (SExpr.var "i" STy.u32) STy.u32)
        STy.u32 (.int ((q.getD (i + 1) 0 : Nat) : Int)) = .ok mA :=
      w2_storeLValue_u32 haddrLhs rfl hcastRhs hstore'
    have hvalidA : D.toPlacement.Valid mA := w2_valid_of_store hstore' hvalid
    have hheadA : w2CtlHead mA D = some 0 :=
      (w2_ctlHead_slot_store hshape hstore' hiCap).trans hhead
    have hcountA : w2CtlCount mA D = some q.length :=
      (w2_ctlCount_slot_store hshape hstore' hiCap).trans hcount
    have hfpStep : WithinFootprint m0 mA (w2DataFootprint D) := by
      have hfpSlot : WithinFootprint m mA D.slots.footprint := by
        apply w2_store_within_slots hshape hstore'
        · exact Nat.le_add_right _ _
        · have h4 : 4 * i + 4 ≤ 4 * cap := w2_four_mul_succ_le hiCap
          have h2 := Nat.add_le_add_left h4 D.slots.off
          simpa [Nat.add_assoc] using h2
      exact WithinFootprint.trans hfp (hfpSlot.mono (w2_slots_subset_data D))
    -- slot i self
    have hwordSelf : wordAt mA ⟨D.slots.block, D.slots.off + 4 * i, 4⟩ =
        some (q.getD (i + 1) 0) := by
      have hz0 : 0 ≤ ((q.getD (i + 1) 0 : Nat) : Int) := Int.natCast_nonneg _
      have hzlt : ((q.getD (i + 1) 0 : Nat) : Int) < (2 : Int) ^ 32 := by
        rw [w2_pow32_cast]; exact_mod_cast hvalLt
      have hself := w2_wordAt_store_self
        (r := ⟨D.slots.block, D.slots.off + 4 * i, 4⟩)
        hblkS hboundSelf halSlot hstore' hz0 hzlt
      have hto : (((q.getD (i + 1) 0 : Nat) : Int)).toNat = q.getD (i + 1) 0 :=
        w2_int_toNat_ofNat _
      simpa [hto] using hself
    have hslotSelf : w2SlotWord mA D i = some (q.getD (i + 1) 0) := by
      unfold w2SlotWord
      rw [w2_wordAt_region mA ⟨D.slots.block, D.slots.off + 4 * i, 4⟩]
      exact hwordSelf
    -- steps from the body entry to the assignment of i
    let sSlots : SState := ⟨env, m, w2ShiftProg, STy.u32,
      SStmt.assign
        (SLValue.index (SExpr.var "slots" (STy.ptr STy.u32))
          (SExpr.var "i" STy.u32) STy.u32)
        (SExpr.index (SExpr.var "slots" (STy.ptr STy.u32))
          (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
            (SExpr.num 1 STy.int) STy.u32) STy.u32),
      .seq w2PopIncI (w2PopLoopK kOut)⟩
    let sAssignI : SState := ⟨env, mA, w2ShiftProg, STy.u32,
      w2PopIncI, w2PopLoopK kOut⟩
    have hStepSeq : SStep (w2PopBodyState env m kOut) (.step sSlots) := by
      unfold w2PopBodyState w2PopLoopBody sSlots
      exact SStep.seqStep
    have hStepSlots : SStep sSlots (.step sAssignI) := by
      unfold sSlots sAssignI
      exact SStep.assignHeap (he := heRhs) (hs := hstoreLv) SResume.seq
    -- assignment of i
    let envNew : Env := Env.update env "i" (.int ((i + 1 : Nat) : Int))
    have heI : Sealean.C.Source.evalExpr env mA
        (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
          (SExpr.num 1 STy.int) STy.u32) =
        .ok (.int ((i + 1 : Nat) : Int)) :=
      w2_evalExpr_i_plus_one (m := mA) henvI hi1_32
    have hcastI : castVal (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
        (SExpr.num 1 STy.int) STy.u32).ty STy.u32
        (.int ((i + 1 : Nat) : Int)) = .ok (.int ((i + 1 : Nat) : Int)) := by
      exact w2_castVal_u32_u32_range (Int.natCast_nonneg _)
        (by rw [w2_pow32_cast]; exact_mod_cast hi1_32)
    have henvNewI : envNew "i" = some (.int ((i + 1 : Nat) : Int)) :=
      w2_env_update_self env "i" _
    have henvNewCount : envNew "count" = some (.int (q.length : Int)) := by
      dsimp [envNew]
      simp [Env.update, henvCount]
    have henvNewCtrl : envNew "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
      dsimp [envNew]
      simp [Env.update, henvCtrl]
    have henvNewSlots : envNew "slots" = some (.ptr D.slots.block D.slots.off) := by
      dsimp [envNew]
      simp [Env.update, henvSlots]
    have hcondEval : Sealean.C.Source.evalCond envNew mA w2PopLoopCond =
        .ok (decide (i + 1 + 1 < q.length)) := by
      unfold w2PopLoopCond
      have hi2 : (i + 1) + 1 < 2 ^ 32 := by omega
      exact w2_evalCond_lt_inc_i_count (env := envNew) (m := mA)
        (i := i + 1) (count := q.length) henvNewI henvNewCount hi2 hn32
    -- updated suffix and prefix invariants
    have hshiftNew : ∀ j, j < i + 1 →
        w2SlotWord mA D j = some (q.getD (j + 1) 0) := by
      intro j hj
      by_cases hji : j < i
      · have hjne : j ≠ i := by omega
        rw [w2_slotWord_store_other (D := D) (k := i) (z := ((q.getD (i + 1) 0 : Nat) : Int))
          hstore' hjne]
        exact hshift j hji
      · have hjeq : j = i := by omega
        subst j
        exact hslotSelf
    have hunshiftNew : ∀ j, i + 1 ≤ j → j < q.length →
        w2SlotWord mA D j = some (q.getD j 0) := by
      intro j hj1 hj2
      have hjne : j ≠ i := by omega
      rw [w2_slotWord_store_other (D := D) (k := i) (z := ((q.getD (i + 1) 0 : Nat) : Int))
        hstore' hjne]
      exact hunshift j (by omega) hj2
    -- classify termination
    by_cases hbase : i + 1 + 1 = q.length
    · -- final body iteration
      have hnot : ¬ (i + 1 + 1 < q.length) := by omega
      have hdec : decide (i + 1 + 1 < q.length) = false :=
        decide_eq_false_iff_not.mpr hnot
      have hcondF : Sealean.C.Source.evalCond envNew mA w2PopLoopCond = .ok false := by
        rw [hcondEval, hdec]
      -- the exact outcome is the exit state
      have hAssignI : SStep sAssignI (.step (w2PopExitState envNew mA kOut)) := by
        unfold sAssignI w2PopIncI w2PopLoopK
        exact SStep.assignLocal (he := heI) (hc := hcastI)
          (SResume.loopFalse hcondF (SResume.seq (k := kOut) (b := w2PopRestLoop)))
      have hrun : SRunN (w2PopBodyState env m kOut) 3
          (.step (w2PopExitState envNew mA kOut)) :=
        SRunN.step hStepSeq (SRunN.step hStepSlots
          (SRunN.step hAssignI (SRunN.zero _)))
      have hshiftFinal : ∀ j, j < q.length - 1 →
          w2SlotWord mA D j = some (q.getD (j + 1) 0) := by
        intro j hj
        have hjlt : j < i + 1 := by omega
        exact hshiftNew j hjlt
      have henvFinalI : envNew "i" =
          some (.int ((q.length - 1 : Nat) : Int)) := by
        rw [← hbase]
        exact henvNewI
      refine ⟨3, mA, envNew, hrun, hvalidA, hheadA, hcountA, hshiftFinal,
        hfpStep, henvNewCount, henvNewCtrl, henvFinalI⟩
    · -- more iterations
      have hcont : i + 1 + 1 < q.length := by omega
      have hdec : decide (i + 1 + 1 < q.length) = true :=
        decide_eq_true_eq.mpr hcont
      have hcondT : Sealean.C.Source.evalCond envNew mA w2PopLoopCond = .ok true := by
        rw [hcondEval, hdec]
      have hAssignI : SStep sAssignI (.step (w2PopBodyState envNew mA kOut)) := by
        unfold sAssignI w2PopIncI w2PopBodyState w2PopLoopK
        exact SStep.assignLocal (he := heI) (hc := hcastI)
          (SResume.loopTrue (c := w2PopLoopCond) (body := w2PopLoopBody)
            (k := .seq w2PopRestLoop kOut) hcondT)
      have hr' : q.length - 1 - (i + 1) = r - 1 := by omega
      have hlt : r - 1 < r := by omega
      obtain ⟨steps', m', env', hrun', hvalid', hhead', hcount', hshift', hfp',
        henvCount', henvCtrl', henvI'⟩ :=
        ih (r - 1) hlt (i + 1) mA envNew hr' hcont hvalidA hheadA hcountA
          hshiftNew hunshiftNew hfpStep henvNewSlots henvNewCtrl henvNewCount henvNewI
      have hrun : SRunN (w2PopBodyState env m kOut) (steps' + 3)
          (.step (w2PopExitState env' m' kOut)) :=
        SRunN.step hStepSeq (SRunN.step hStepSlots
          (SRunN.step hAssignI hrun'))
      exact ⟨steps' + 3, m', env', hrun, hvalid', hhead', hcount', hshift',
        hfp', henvCount', henvCtrl', henvI'⟩

private noncomputable def w2PopRet0State (env : Env) (m : Mem) (k : SCont) : SState :=
  ⟨env, m, w2ShiftProg, STy.u32, w2PopRet0, k⟩

private theorem w2Pop_tail_run
    (D : W2Placement) (cap : Nat) (kOut : SCont) (q : List Nat)
    (m0 mExit : Mem) (envExit : Env)
    (hshape : w2Shape cap D) (hnle : q.length ≤ cap)
    (hnpos : 0 < q.length) (hn32 : q.length < 2 ^ 32)
    (hvalid : D.toPlacement.Valid mExit)
    (hhead : w2CtlHead mExit D = some 0)
    (hcount : w2CtlCount mExit D = some q.length)
    (hslots : ∀ j, j < q.length - 1 →
      w2SlotWord mExit D j = some (q.getD (j + 1) 0))
    (hfp : WithinFootprint m0 mExit (w2DataFootprint D))
    (henvCount : envExit "count" = some (.int (q.length : Int)))
    (henvCtrl : envExit "ctrl" = some (.ptr D.ctrl.block D.ctrl.off)) :
    ∃ steps m',
      SRunN (w2PopExitState envExit mExit kOut) steps
        (.step (w2PopRet0State envExit m' kOut)) ∧
      D.toPlacement.Valid m' ∧
      w2CtlHead m' D = some 0 ∧
      w2CtlCount m' D = some (q.length - 1) ∧
      (∀ j, j < q.length - 1 →
        w2SlotWord m' D j = some (q.getD (j + 1) 0)) ∧
      WithinFootprint m0 m' (w2DataFootprint D) := by
  have hn1 : 1 ≤ q.length := hnpos
  have hn1_32 : q.length - 1 < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hn32
  obtain ⟨blkC, hblkC, hboundC, halC, hcanC⟩ := w2_shape_ctrl_data hshape hvalid
  have hbaseCtrl : Sealean.C.Source.evalExpr envExit mExit
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var henvCtrl
  have hcountVar : Sealean.C.Source.evalExpr envExit mExit
      (.var "count" STy.u32) = .ok (.int (q.length : Int)) :=
    w2_evalExpr_var henvCount
  have heSub : Sealean.C.Source.evalExpr envExit mExit
      (SExpr.arith SArithOp.sub (SExpr.var "count" STy.u32)
        (SExpr.num 1 STy.int) STy.u32) =
      .ok (.int ((q.length - 1 : Nat) : Int)) :=
    w2_evalExpr_sub_nat_to (base := .var "count" STy.u32) (x := (q.length : Int))
      (d := 1) (res := q.length - 1) hcountVar rfl (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hn32)
      w2_castVal_int_u32_one w2_normalize32_one
      (w2_norm_sub_nat_cast (a := q.length) (d := 1) hn1 hn32)
  have hcastSub : castVal (SExpr.arith SArithOp.sub (SExpr.var "count" STy.u32)
      (SExpr.num 1 STy.int) STy.u32).ty STy.u32
      (.int ((q.length - 1 : Nat) : Int)) =
      .ok (.int ((q.length - 1 : Nat) : Int)) := by
    simpa [SExpr.ty] using
      w2_castVal_u32_u32_range (Int.natCast_nonneg _)
        (by rw [w2_pow32_cast]; exact_mod_cast hn1_32)
  have haddrCtrl : Sealean.C.Source.evalAddr envExit mExit
      (.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 1 STy.int) STy.u32) =
      .ok (D.ctrl.block, D.ctrl.off + 4) :=
    w2_evalAddr_index_num1 hbaseCtrl hblkC
      (Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 8) D.ctrl.off) hboundC)
  have halCtrl4 : (D.ctrl.off + 4) % 4 = 0 := w2_mod4_add4 halC
  have hcanCtrl4 : blkC.canWrite (D.ctrl.off + 4) 4 = true := by
    have h := w2_canWrite_step (o := D.ctrl.off) (d := 4) (len := 4) hcanC
    simpa using h
  have hboundCtrl4 : D.ctrl.off + 4 + 4 ≤ blkC.size := by
    simpa [Nat.add_assoc] using hboundC
  have hstoreCtrl : mExit.store .u32 D.ctrl.block (D.ctrl.off + 4)
      (.int ((q.length - 1 : Nat) : Int)) =
      .ok (w2_storedU32 mExit blkC D.ctrl.block (D.ctrl.off + 4)
        ((q.length - 1 : Nat) : Int)) :=
    w2_storeU32_eq hblkC hboundCtrl4 halCtrl4 hcanCtrl4
  let m' : Mem := w2_storedU32 mExit blkC D.ctrl.block (D.ctrl.off + 4)
    ((q.length - 1 : Nat) : Int)
  have hstoreCtrl' : mExit.store .u32 D.ctrl.block (D.ctrl.off + 4)
      (.int ((q.length - 1 : Nat) : Int)) = .ok m' := hstoreCtrl
  have hstoreLv : Sealean.C.Source.storeLValue envExit mExit
      (.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 1 STy.int) STy.u32)
      STy.u32 (.int ((q.length - 1 : Nat) : Int)) = .ok m' :=
    w2_storeLValue_u32 haddrCtrl rfl hcastSub hstoreCtrl'
  let sAssign : SState := ⟨envExit, mExit, w2ShiftProg, STy.u32,
    w2PopAssignCtrl, .seq w2PopRet0 kOut⟩
  have hSeq : SStep (w2PopExitState envExit mExit kOut) (.step sAssign) := by
    unfold w2PopExitState w2PopRestLoop sAssign
    exact SStep.seqStep
  have hAssign : SStep sAssign (.step (w2PopRet0State envExit m' kOut)) := by
    unfold sAssign w2PopAssignCtrl w2PopRet0State
    exact SStep.assignHeap (he := heSub) (hs := hstoreLv) SResume.seq
  have hrun : SRunN (w2PopExitState envExit mExit kOut) 2
      (.step (w2PopRet0State envExit m' kOut)) :=
    SRunN.step hSeq (SRunN.step hAssign (SRunN.zero _))
  have hvalid' : D.toPlacement.Valid m' := w2_valid_of_store hstoreCtrl' hvalid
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
  have hhead' : w2CtlHead m' D = some 0 := by
    have hheadW : w2WordAt mExit D.ctrl.block D.ctrl.off = some 0 := hhead
    unfold w2CtlHead
    rw [w2_wordAt_region m' ⟨D.ctrl.block, D.ctrl.off, 4⟩]
    rw [w2_wordAt_store_other (m := mExit) (m1 := m')
      (rstore := ⟨D.ctrl.block, D.ctrl.off + 4, 4⟩)
      (r := ⟨D.ctrl.block, D.ctrl.off, 4⟩) hstoreCtrl' houtHead]
    rw [← w2_wordAt_region mExit ⟨D.ctrl.block, D.ctrl.off, 4⟩]
    exact hheadW
  have hcount' : w2CtlCount m' D = some (q.length - 1) := by
    have hself := w2_wordAt_store_self
      (r := ⟨D.ctrl.block, D.ctrl.off + 4, 4⟩)
      hblkC hboundCtrl4 halCtrl4 hstoreCtrl' (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hn1_32)
    have hto : (((q.length - 1 : Nat) : Int)).toNat = q.length - 1 :=
      w2_int_toNat_ofNat _
    unfold w2CtlCount
    rw [w2_wordAt_region m' ⟨D.ctrl.block, D.ctrl.off + 4, 4⟩]
    simpa [hto] using hself
  have hslots' : ∀ j, j < q.length - 1 →
      w2SlotWord m' D j = some (q.getD (j + 1) 0) := by
    intro j hj
    have hjcap : j < cap := by
      have : j < q.length := Nat.lt_of_lt_of_le hj (Nat.sub_le q.length 1)
      exact Nat.lt_of_lt_of_le this hnle
    rw [w2_slotWord_ctrl_store hshape hstoreCtrl' hjcap]
    exact hslots j hj
  have hfpCtrl : WithinFootprint mExit m' D.ctrl.footprint := by
    apply w2_store_within_ctrl hshape hstoreCtrl'
    · exact Nat.le_add_right _ _
    · simpa [Nat.add_assoc] using Nat.le_refl (D.ctrl.off + 8)
  have hfp' : WithinFootprint m0 m' (w2DataFootprint D) :=
    WithinFootprint.trans hfp (hfpCtrl.mono (w2_ctrl_subset_data D))
  exact ⟨2, m', hrun, hvalid', hhead', hcount', hslots', hfp'⟩

private theorem w2Pop_loop_run
    (D : W2Placement) (cap : Nat) (kOut : SCont) (q : List Nat)
    (m0 : Mem) (env0 : Env)
    (hshape : w2Shape cap D) (hnle : q.length ≤ cap)
    (hnpos : 0 < q.length) (hn32 : q.length < 2 ^ 32)
    (hvalid : D.toPlacement.Valid m0)
    (hhead : w2CtlHead m0 D = some 0)
    (hcount : w2CtlCount m0 D = some q.length)
    (hslots : ∀ j (hj : j < q.length),
      w2SlotWord m0 D j = some (q.get ⟨j, hj⟩))
    (henvSlots : env0 "slots" = some (.ptr D.slots.block D.slots.off))
    (henvCtrl : env0 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off))
    (henvCount : env0 "count" = some (.int (q.length : Int)))
    (henvI : env0 "i" = some (.int 0)) :
    ∃ steps m' env',
      SRunN (w2PopLoopState env0 m0 kOut) steps
        (.step (w2PopRet0State env' m' kOut)) ∧
      D.toPlacement.Valid m' ∧
      w2CtlHead m' D = some 0 ∧
      w2CtlCount m' D = some (q.length - 1) ∧
      (∀ j, j < q.length - 1 →
        w2SlotWord m' D j = some (q.getD (j + 1) 0)) ∧
      WithinFootprint m0 m' (w2DataFootprint D) := by
  by_cases hlen1 : q.length = 1
  · have hcondEval : Sealean.C.Source.evalCond env0 m0 w2PopLoopCond =
        .ok (decide (0 + 1 < q.length)) := by
      unfold w2PopLoopCond
      exact w2_evalCond_lt_inc_i_count (env := env0) (m := m0)
        (i := 0) (count := q.length) henvI henvCount (by decide) hn32
    have hnot : ¬ (0 + 1 < q.length) := by omega
    have hcondF : Sealean.C.Source.evalCond env0 m0 w2PopLoopCond = .ok false := by
      rw [hcondEval, decide_eq_false_iff_not.mpr hnot]
    have hLoopStep : SStep (w2PopLoopState env0 m0 kOut)
        (.step (w2PopExitState env0 m0 kOut)) := by
      unfold w2PopLoopState w2PopExitState w2PopLoop
      exact SStep.loopEnter (SResume.loopFalse hcondF SResume.seq)
    have hslotsEmpty : ∀ j, j < q.length - 1 →
        w2SlotWord m0 D j = some (q.getD (j + 1) 0) := by
      intro j hj
      omega
    obtain ⟨stepsT, m', hrunT, hvalid', hhead', hcount', hslots', hfp'⟩ :=
      w2Pop_tail_run D cap kOut q m0 m0 env0 hshape hnle hnpos hn32
        hvalid hhead hcount hslotsEmpty (WithinFootprint.refl m0 _)
        henvCount henvCtrl
    have hrun : SRunN (w2PopLoopState env0 m0 kOut) (stepsT + 1)
        (.step (w2PopRet0State env0 m' kOut)) :=
      SRunN.step hLoopStep hrunT
    exact ⟨stepsT + 1, m', env0, hrun, hvalid', hhead', hcount', hslots', hfp'⟩
  · have hnge2 : 2 ≤ q.length := by omega
    have hcondEval : Sealean.C.Source.evalCond env0 m0 w2PopLoopCond =
        .ok (decide (0 + 1 < q.length)) := by
      unfold w2PopLoopCond
      exact w2_evalCond_lt_inc_i_count (env := env0) (m := m0)
        (i := 0) (count := q.length) henvI henvCount (by decide) hn32
    have hcondT : Sealean.C.Source.evalCond env0 m0 w2PopLoopCond = .ok true := by
      rw [hcondEval, decide_eq_true_eq.mpr (by omega : 0 + 1 < q.length)]
    have hLoopStep : SStep (w2PopLoopState env0 m0 kOut)
        (.step (w2PopBodyState env0 m0 kOut)) := by
      unfold w2PopLoopState w2PopBodyState w2PopLoopK w2PopLoop
      exact SStep.loopEnter (SResume.loopTrue hcondT)
    have hshift0 : ∀ j, j < 0 →
        w2SlotWord m0 D j = some (q.getD (j + 1) 0) := by
      intro j hj; omega
    have hunshift0 : ∀ j, 0 ≤ j → j < q.length →
        w2SlotWord m0 D j = some (q.getD j 0) := by
      intro j _ hj
      rw [w2_getD_eq_get hj]
      exact hslots j hj
    obtain ⟨stepsB, mExit, envExit, hrunB, hvalidE, hheadE, hcountE,
      hslotsE, hfpE, henvCountE, henvCtrlE, _⟩ :=
      w2Pop_body_iter_run D cap kOut q m0 hshape hnle hnpos hn32
        (q.length - 1) 0 m0 env0 (by simp) (by omega) hvalid hhead hcount
        hshift0 hunshift0 (WithinFootprint.refl m0 _) henvSlots henvCtrl
        henvCount henvI
    obtain ⟨stepsT, m', hrunT, hvalid', hhead', hcount', hslots', hfp'⟩ :=
      w2Pop_tail_run D cap kOut q m0 mExit envExit hshape hnle hnpos hn32
        hvalidE hheadE hcountE hslotsE hfpE henvCountE henvCtrlE
    have hrunBody : SRunN (w2PopBodyState env0 m0 kOut) (stepsB + stepsT)
        (.step (w2PopRet0State envExit m' kOut)) :=
      w2_runN_append hrunB hrunT
    have hrun : SRunN (w2PopLoopState env0 m0 kOut) (stepsB + stepsT + 1)
        (.step (w2PopRet0State envExit m' kOut)) :=
      SRunN.step hLoopStep hrunBody
    exact ⟨stepsB + stepsT + 1, m', envExit, hrun, hvalid', hhead', hcount',
      hslots', hfp'⟩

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

private theorem w2_ctlHead_tmp_store {m mT : Mem} {D : W2Placement}
    {cap : Nat} {z : Int}
    (hshape : w2Shape cap D)
    (hst : m.store .u32 D.tmp.block D.tmp.off (.int z) = .ok mT) :
    w2CtlHead mT D = w2CtlHead m D := by
  unfold w2CtlHead
  have hout : ∀ i, i < 4 →
      Loc.mk D.ctrl.block (D.ctrl.off + i) ∉ D.tmp.footprint := by
    intro i hi hmemTmp
    have hctrlmem : Loc.mk D.ctrl.block (D.ctrl.off + i) ∈ D.ctrl.footprint := by
      apply w2_loc_mem_region (r := D.ctrl) rfl (Nat.le_add_right _ _)
      rw [hshape.2.2.1]
      exact Nat.add_lt_add_left (Nat.lt_trans hi (by decide : 4 < 8)) _
    have hdisjCT : D.ctrl.Disjoint D.tmp := hshape.2.2.2.2.2.2.2.2
    exact hdisjCT _ hctrlmem hmemTmp
  exact w2_wordAt_tmp_store_other hshape hst hout

private theorem w2_ctlCount_tmp_store {m mT : Mem} {D : W2Placement}
    {cap : Nat} {z : Int}
    (hshape : w2Shape cap D)
    (hst : m.store .u32 D.tmp.block D.tmp.off (.int z) = .ok mT) :
    w2CtlCount mT D = w2CtlCount m D := by
  unfold w2CtlCount
  have hout : ∀ i, i < 4 →
      Loc.mk D.ctrl.block (D.ctrl.off + 4 + i) ∉ D.tmp.footprint := by
    intro i hi hmemTmp
    have hctrlmem : Loc.mk D.ctrl.block (D.ctrl.off + 4 + i) ∈ D.ctrl.footprint := by
      apply w2_loc_mem_region (r := D.ctrl) rfl
      · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      · rw [hshape.2.2.1]
        have h' : D.ctrl.off + 4 + i < D.ctrl.off + 8 := by
          have h1 : 4 + i < 8 := Nat.add_lt_add_left hi 4
          have h2 : D.ctrl.off + (4 + i) < D.ctrl.off + 8 :=
            Nat.add_lt_add_left h1 D.ctrl.off
          simpa [Nat.add_assoc] using h2
        exact h'
    have hdisjCT : D.ctrl.Disjoint D.tmp := hshape.2.2.2.2.2.2.2.2
    exact hdisjCT _ hctrlmem hmemTmp
  exact w2_wordAt_tmp_store_other hshape hst hout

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

/-! ## Helper operation body-run effects -/

theorem shift_fifo_init_body_run_badCap
    (D : W2Placement) (m : Mem) (k : SCont)
    (hshape : w2Shape 0 D) (hvalid : D.toPlacement.Valid m) :
    BodyRun w2ShiftProg shiftFifoInitFunc
      [.ptr D.ctrl.block D.ctrl.off, .int 0] m k (.int 3) m := by
  let env0 : Env := Sealean.C.Source.bindParams shiftFifoInitFunc.params
    [.ptr D.ctrl.block D.ctrl.off, .int 0]
  have hcap : env0 "cap" = some (.int ((0 : Nat) : Int)) := by
    dsimp [env0]
    simp [shiftFifoInitFunc, Sealean.C.Source.bindParams]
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
  let s1 : SState := ⟨env0, m, w2ShiftProg, STy.u32, iteS, .seq rest k⟩
  let s2 : SState := ⟨env0, m, w2ShiftProg, STy.u32,
    SStmt.ret (some (SExpr.num 3 STy.int)), .seq rest k⟩
  have h1 : SStep ⟨env0, m, w2ShiftProg, STy.u32, shiftFifoInitBody, k⟩ (.step s1) := by
    unfold shiftFifoInitBody s1 rest iteS
    exact SStep.seqStep
  have h2 : SStep s1 (.step s2) := by
    unfold s1 s2 iteS
    exact SStep.iteTrue hcondT
  have hrun0 : SRunN ⟨env0, m, w2ShiftProg, STy.u32, shiftFifoInitBody, k⟩ 2
      (.step s2) :=
    SRunN.step h1 (SRunN.step h2 (SRunN.zero s2))
  refine ⟨2, SExpr.num 3 STy.int, env0, .seq rest k, ?_, ?_, ?_, ?_⟩
  · simpa [env0, s2, rest, shiftFifoInitFunc, shiftFifoInitBody] using hrun0
  · exact fun hr => SResumeRet.seq hr
  · rfl
  · simpa [SExpr.ty, shiftFifoInitFunc] using w2_castVal_int_u32_three

theorem shift_fifo_init_body_run_ok
    (D : W2Placement) (cap : Nat) (m : Mem) (k : SCont)
    (hWF : D.WellFormed cap) (hvalid : D.toPlacement.Valid m) :
    ∃ m' : Mem,
      BodyRun w2ShiftProg shiftFifoInitFunc
        [.ptr D.ctrl.block D.ctrl.off, .int (cap : Int)] m k (.int 0) m' ∧
      shiftFifoRep D cap [] m' ∧ WithinFootprint m m' D.ctrl.footprint := by
  have hshape : w2Shape cap D := hWF.2.2
  have hcapPos : 0 < cap := hWF.1
  have hcap0 : cap ≠ 0 := Nat.ne_of_gt hcapPos
  have hcap32 : cap < 2 ^ 32 := w2_cap_lt_pow32_of_WF hWF
  let env0 : Env := Sealean.C.Source.bindParams shiftFifoInitFunc.params
    [.ptr D.ctrl.block D.ctrl.off, .int (cap : Int)]
  have hctrl : env0 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env0]
    simp [shiftFifoInitFunc, Sealean.C.Source.bindParams]
  have hcapEnv : env0 "cap" = some (.int (cap : Int)) := by
    dsimp [env0]
    simp [shiftFifoInitFunc, Sealean.C.Source.bindParams]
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
  have hrep : shiftFifoRep D cap [] m2 := by
    refine ⟨hWF, hv2, ?_, hhead, ?_, ?_⟩
    · exact Nat.zero_le _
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
  let s1 : SState := ⟨env0, m, w2ShiftProg, STy.u32, iteS, .seq restBC k⟩
  let s2 : SState := ⟨env0, m, w2ShiftProg, STy.u32, .skip, .seq restBC k⟩
  let s3 : SState := ⟨env0, m, w2ShiftProg, STy.u32, restBC, k⟩
  let s4 : SState := ⟨env0, m, w2ShiftProg, STy.u32, B, .seq (SStmt.seq C Dret) k⟩
  let s5 : SState := ⟨env0, m1, w2ShiftProg, STy.u32, SStmt.seq C Dret, k⟩
  let s6 : SState := ⟨env0, m1, w2ShiftProg, STy.u32, C, .seq Dret k⟩
  let s7 : SState := ⟨env0, m2, w2ShiftProg, STy.u32, Dret, k⟩
  have h1 : SStep ⟨env0, m, w2ShiftProg, STy.u32, shiftFifoInitBody, k⟩ (.step s1) := by
    unfold shiftFifoInitBody s1 restBC iteS B C Dret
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
  have hrun0 : SRunN ⟨env0, m, w2ShiftProg, STy.u32, shiftFifoInitBody, k⟩ 7
      (.step s7) :=
    SRunN.step h1 (SRunN.step h2 (SRunN.step h3 (SRunN.step h4
      (SRunN.step h5 (SRunN.step h6 (SRunN.step h7 (SRunN.zero s7)))))))
  refine ⟨m2, ?_, hrep, hfp12⟩
  refine ⟨7, SExpr.num 0 STy.int, env0, k, ?_, w2_retPass_refl k, rfl, ?_⟩
  · simpa [env0, s7, Dret, shiftFifoInitFunc, shiftFifoInitBody, restBC, iteS, B, C]
      using hrun0
  · simpa [SExpr.ty, shiftFifoInitFunc] using w2_castVal_int_u32_zero

theorem shift_fifo_size_body_run
    (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem) (k : SCont)
    (hrep : shiftFifoRep D cap q m) :
    BodyRun w2ShiftProg shiftFifoSizeFunc
      [.ptr D.ctrl.block D.ctrl.off] m k (.int (q.length : Int)) m := by
  have hshape : w2Shape cap D := hrep.1.2.2
  have hvalid : D.toPlacement.Valid m := hrep.2.1
  let env0 : Env := Sealean.C.Source.bindParams shiftFifoSizeFunc.params
    [.ptr D.ctrl.block D.ctrl.off]
  have hctrl : env0 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env0]
    simp [shiftFifoSizeFunc, Sealean.C.Source.bindParams]
  have hbase : Sealean.C.Source.evalExpr env0 m
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var hctrl
  obtain ⟨blk, hblk, hbound, _, _⟩ := w2_shape_ctrl_data hshape hvalid
  have hcount : w2CtlCount m D = some q.length := hrep.2.2.2.2.1
  obtain ⟨hload, _, _⟩ := w2_w2WordAt_data (b := D.ctrl.block) (o := D.ctrl.off + 4)
    (x := q.length) hcount
  have haddr := w2_evalExpr_index_num1 hbase hblk
    (w2_ctrl_bound4 hbound) hload
  have hq32 : q.length < 2 ^ 32 := w2_length_lt_pow32 hrep
  have hcast : castVal (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32).ty STy.u32 (.int (q.length : Int)) =
      .ok (.int (q.length : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hq32)
  let e : SExpr := SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
    (SExpr.num 1 STy.int) STy.u32
  let s0 : SState := ⟨env0, m, w2ShiftProg, STy.u32, .ret (some e), k⟩
  have hrun0 : SRunN s0 0 (.step s0) := SRunN.zero s0
  refine ⟨0, e, env0, k, ?_, w2_retPass_refl k, ?_, hcast⟩
  · simpa [s0, env0, e, shiftFifoSizeFunc, shiftFifoSizeBody] using hrun0
  · exact haddr

theorem shift_fifo_push_body_run_ok
    (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem) (k : SCont) (w : Nat)
    (hrep : shiftFifoRep D cap q m) (hlt : q.length < cap) (hw : w < 2 ^ 32) :
    ∃ m' : Mem,
      BodyRun w2ShiftProg shiftFifoPushFunc
        [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
         .int (cap : Int), .int (w : Int)] m k (.int 0) m' ∧
      shiftFifoRep D cap (q ++ [w]) m' ∧
      WithinFootprint m m' (w2DataFootprint D) := by
  rcases hrep with ⟨hWF, hvalid, hlen, hhead, hcount, hslots⟩
  have hshape : w2Shape cap D := hWF.2.2
  have hcapPos : 0 < cap := hWF.1
  have hcap0 : cap ≠ 0 := Nat.ne_of_gt hcapPos
  have hcap32 : cap < 2 ^ 32 := w2_cap_lt_pow32_of_WF hWF
  have hq32 : q.length < 2 ^ 32 := Nat.lt_of_le_of_lt hlen hcap32
  have hq1_32 : q.length + 1 < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) hcap32
  have hdisjSC : D.slots.Disjoint D.ctrl := hshape.2.2.2.2.2.2.1
  let env0 : Env := Sealean.C.Source.bindParams shiftFifoPushFunc.params
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int (cap : Int), .int (w : Int)]
  have henvSlots : env0 "slots" = some (.ptr D.slots.block D.slots.off) := by
    dsimp [env0]
    simp [shiftFifoPushFunc, Sealean.C.Source.bindParams]
  have henvCtrl : env0 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env0]
    simp [shiftFifoPushFunc, Sealean.C.Source.bindParams]
  have henvCap : env0 "cap" = some (.int (cap : Int)) := by
    dsimp [env0]
    simp [shiftFifoPushFunc, Sealean.C.Source.bindParams]
  have henvV : env0 "v" = some (.int (w : Int)) := by
    dsimp [env0]
    simp [shiftFifoPushFunc, Sealean.C.Source.bindParams]
  let env1 : Env := Env.update env0 "count" (.int (q.length : Int))
  have henv1Count : env1 "count" = some (.int (q.length : Int)) :=
    w2_env_update_self env0 "count" _
  have henv1Slots : env1 "slots" = some (.ptr D.slots.block D.slots.off) := by
    dsimp [env1]
    rw [w2_env_update_ne env0 (by decide : ("slots" : String) ≠ "count")]
    exact henvSlots
  have henv1Ctrl : env1 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env1]
    rw [w2_env_update_ne env0 (by decide : ("ctrl" : String) ≠ "count")]
    exact henvCtrl
  have henv1Cap : env1 "cap" = some (.int (cap : Int)) := by
    dsimp [env1]
    rw [w2_env_update_ne env0 (by decide : ("cap" : String) ≠ "count")]
    exact henvCap
  have henv1V : env1 "v" = some (.int (w : Int)) := by
    dsimp [env1]
    rw [w2_env_update_ne env0 (by decide : ("v" : String) ≠ "count")]
    exact henvV
  have hbaseCtrl0 : Sealean.C.Source.evalExpr env0 m
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var henvCtrl
  obtain ⟨blkC0, hblkC0, hboundC0, halC0, hcanC0⟩ :=
    w2_shape_ctrl_data hshape hvalid
  obtain ⟨hloadCount, _, _⟩ := w2_w2WordAt_data (b := D.ctrl.block)
    (o := D.ctrl.off + 4) (x := q.length) hcount
  have heCount : Sealean.C.Source.evalExpr env0 m
      (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 1 STy.int) STy.u32) = .ok (.int (q.length : Int)) :=
    w2_evalExpr_index_num1 hbaseCtrl0 hblkC0
      (w2_ctrl_bound4 hboundC0) hloadCount
  have hcastCount : castVal (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32).ty STy.u32 (.int (q.length : Int)) =
      .ok (.int (q.length : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hq32)
  have hcondCap : Sealean.C.Source.evalCond env1 m
      (.cmp SCmpOp.eq (.var "cap" STy.u32) (.num 0 STy.int)) = .ok false := by
    rw [w2_evalCond_cap_eq_zero (env := env1) (m := m) (cap := cap) henv1Cap hcap32]
    simp [hcap0]
  have hcondFull : Sealean.C.Source.evalCond env1 m
      (.cmp SCmpOp.ge (.var "count" STy.u32) (.var "cap" STy.u32)) = .ok false := by
    rw [w2_evalCond_ge_count_cap (env := env1) (m := m)
      (count := q.length) (cap := cap) henv1Count henv1Cap hq32 hcap32]
    have hnot : ¬ cap ≤ q.length := by omega
    rw [decide_eq_false_iff_not.mpr hnot]
  -- slot store
  obtain ⟨blkS, hblkS, hboundS, halS, hcanS⟩ := w2_shape_slots_data hshape hvalid
  have hbaseSlots1 : Sealean.C.Source.evalExpr env1 m
      (.var "slots" (STy.ptr STy.u32)) = .ok (.ptr D.slots.block D.slots.off) :=
    w2_evalExpr_var henv1Slots
  have hcountVar : Sealean.C.Source.evalExpr env1 m
      (.var "count" STy.u32) = .ok (.int (q.length : Int)) :=
    w2_evalExpr_var henv1Count
  have hboundSlots4 : D.slots.off + 4 * q.length + 4 ≤ blkS.size := by
    have h4 : 4 * q.length + 4 ≤ 4 * cap := w2_four_mul_succ_le hlt
    have h2 := Nat.add_le_add_left h4 D.slots.off
    simpa [Nat.add_assoc] using Nat.le_trans h2 hboundS
  have hboundSlots : D.slots.off + 4 * q.length ≤ blkS.size :=
    Nat.le_trans (Nat.le_add_right _ 4) hboundSlots4
  have haddrSlots : Sealean.C.Source.evalAddr env1 m
      (.index (SExpr.var "slots" (STy.ptr STy.u32))
        (SExpr.var "count" STy.u32) STy.u32) =
      .ok (D.slots.block, D.slots.off + 4 * q.length) :=
    w2_evalAddr_index_u32 hbaseSlots1 hcountVar rfl hq32 hblkS hboundSlots
  have hcanSlotSub : blkS.canWrite D.slots.off (4 * q.length + 4) = true := by
    apply w2_canWrite_sub hcanS
    have hj1 : q.length + 1 ≤ cap := Nat.succ_le_of_lt hlt
    have h := Nat.mul_le_mul_left 4 hj1
    rwa [Nat.mul_add, Nat.mul_one] at h
  have hcanSlot : blkS.canWrite (D.slots.off + 4 * q.length) 4 = true :=
    w2_canWrite_slice (o := D.slots.off) (off := 4 * q.length) (len := 4) hcanSlotSub
  have halSlot : (D.slots.off + 4 * q.length) % 4 = 0 := w2_mod4_slot halS
  have hstoreSlots : m.store .u32 D.slots.block (D.slots.off + 4 * q.length)
      (.int (w : Int)) =
      .ok (w2_storedU32 m blkS D.slots.block (D.slots.off + 4 * q.length) (w : Int)) :=
    w2_storeU32_eq hblkS hboundSlots4 halSlot hcanSlot
  let mA : Mem := w2_storedU32 m blkS D.slots.block
    (D.slots.off + 4 * q.length) (w : Int)
  have hstoreSlots' : m.store .u32 D.slots.block (D.slots.off + 4 * q.length)
      (.int (w : Int)) = .ok mA := hstoreSlots
  have henvVExpr : Sealean.C.Source.evalExpr env1 m (.var "v" STy.u32) =
      .ok (.int (w : Int)) := w2_evalExpr_var henv1V
  have hcastV : castVal (SExpr.var "v" STy.u32).ty STy.u32 (.int (w : Int)) =
      .ok (.int (w : Int)) := by
    simpa [SExpr.ty] using
      w2_castVal_u32_u32_range (Int.natCast_nonneg w)
        (by rw [w2_pow32_cast]; exact_mod_cast hw)
  have hstoreLvSlots : Sealean.C.Source.storeLValue env1 m
      (.index (SExpr.var "slots" (STy.ptr STy.u32))
        (SExpr.var "count" STy.u32) STy.u32)
      STy.u32 (.int (w : Int)) = .ok mA :=
    w2_storeLValue_u32 haddrSlots rfl hcastV hstoreSlots'
  have hvA : D.toPlacement.Valid mA := w2_valid_of_store hstoreSlots' hvalid
  -- ctrl count store
  obtain ⟨blkC, hblkC, hboundC, halC, hcanC⟩ := w2_shape_ctrl_data hshape hvA
  have hbaseCtrl1 : Sealean.C.Source.evalExpr env1 mA
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var henv1Ctrl
  have hbaseCount : Sealean.C.Source.evalExpr env1 mA (.var "count" STy.u32) =
      .ok (.int (q.length : Int)) := w2_evalExpr_var henv1Count
  have heArith : Sealean.C.Source.evalExpr env1 mA
      (SExpr.arith SArithOp.add (SExpr.var "count" STy.u32)
        (SExpr.num 1 STy.int) STy.u32) =
      .ok (.int ((q.length + 1 : Nat) : Int)) :=
    w2_evalExpr_add_nat_to (base := .var "count" STy.u32) (x := (q.length : Int))
      (d := 1) (res := q.length + 1) hbaseCount rfl (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hq32)
      w2_castVal_int_u32_one w2_normalize32_one
      (w2_norm_add_nat_cast (a := q.length) (d := 1) hq1_32)
  have hcastArith : castVal (SExpr.arith SArithOp.add (SExpr.var "count" STy.u32)
      (SExpr.num 1 STy.int) STy.u32).ty STy.u32
      (.int ((q.length + 1 : Nat) : Int)) =
      .ok (.int ((q.length + 1 : Nat) : Int)) := by
    exact w2_castVal_u32_u32_range (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hq1_32)
  have haddrCtrl : Sealean.C.Source.evalAddr env1 mA
      (.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 1 STy.int) STy.u32) =
      .ok (D.ctrl.block, D.ctrl.off + 4) :=
    w2_evalAddr_index_num1 hbaseCtrl1 hblkC
      (Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 8) D.ctrl.off) hboundC)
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
  have hstoreLvCtrl : Sealean.C.Source.storeLValue env1 mA
      (.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 1 STy.int) STy.u32)
      STy.u32 (.int ((q.length + 1 : Nat) : Int)) = .ok m2 :=
    w2_storeLValue_u32 haddrCtrl rfl hcastArith hstoreCtrl'
  have hv2 : D.toPlacement.Valid m2 := w2_valid_of_store hstoreCtrl' hvA
  -- footprints
  have hfpSlots : WithinFootprint m mA D.slots.footprint :=
    w2_store_within_slots hshape hstoreSlots' (Nat.le_add_right _ _)
      (by
        have h1 : 4 * q.length + 4 ≤ 4 * cap := w2_four_mul_succ_le hlt
        have h2 := Nat.add_le_add_left h1 D.slots.off
        simpa [Nat.add_assoc] using h2)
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
  -- word preservation helpers
  have hctrlHeadInSlots : ∀ i, i < 4 →
      Loc.mk D.ctrl.block (D.ctrl.off + i) ∉ D.slots.footprint := by
    intro i hi hmem
    have hctrlmem : Loc.mk D.ctrl.block (D.ctrl.off + i) ∈ D.ctrl.footprint :=
      w2_loc_mem_region (r := D.ctrl) rfl (Nat.le_add_right _ _)
        (by
          rw [hshape.2.2.1]
          exact Nat.add_lt_add_left (Nat.lt_trans hi (by decide : 4 < 8)) _)
    exact hdisjSC _ hmem hctrlmem
  have hctrlCountInSlots : ∀ i, i < 4 →
      Loc.mk D.ctrl.block (D.ctrl.off + 4 + i) ∉ D.slots.footprint := by
    intro i hi hmem
    have hctrlmem : Loc.mk D.ctrl.block (D.ctrl.off + 4 + i) ∈ D.ctrl.footprint :=
      w2_loc_mem_region (r := D.ctrl) rfl
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        (by
          rw [hshape.2.2.1]
          have h' : (D.ctrl.off + 4) + i < (D.ctrl.off + 4) + 4 :=
            Nat.add_lt_add_left hi (D.ctrl.off + 4)
          simpa [Nat.add_assoc] using h')
    exact hdisjSC _ hmem hctrlmem
  have houtHeadCtrl : ∀ i, i < 4 →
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
  have hhead_m : wordAt m ⟨D.ctrl.block, D.ctrl.off, 4⟩ = some 0 := by
    rw [← w2_wordAt_region m ⟨D.ctrl.block, D.ctrl.off, 4⟩]
    exact hhead
  have heqHeadSlots : wordAt m ⟨D.ctrl.block, D.ctrl.off, 4⟩ =
      wordAt mA ⟨D.ctrl.block, D.ctrl.off, 4⟩ :=
    w2_wordAt_congr_of_heapAgrees hfpSlots.1 hctrlHeadInSlots
  have hhead_m2 : wordAt m2 ⟨D.ctrl.block, D.ctrl.off, 4⟩ = some 0 := by
    rw [w2_wordAt_store_other (m := mA) (m1 := m2)
      (rstore := ⟨D.ctrl.block, D.ctrl.off + 4, 4⟩)
      (r := ⟨D.ctrl.block, D.ctrl.off, 4⟩) hstoreCtrl' houtHeadCtrl]
    rw [← heqHeadSlots]
    exact hhead_m
  have hhead2 : w2CtlHead m2 D = some 0 := by
    unfold w2CtlHead
    rw [w2_wordAt_region m2 ⟨D.ctrl.block, D.ctrl.off, 4⟩]
    exact hhead_m2
  have heqCountSlots : wordAt m ⟨D.ctrl.block, D.ctrl.off + 4, 4⟩ =
      wordAt mA ⟨D.ctrl.block, D.ctrl.off + 4, 4⟩ :=
    w2_wordAt_congr_of_heapAgrees hfpSlots.1 hctrlCountInSlots
  have hwordCount : wordAt m2 ⟨D.ctrl.block, D.ctrl.off + 4, 4⟩ =
      some (q.length + 1) := by
    have hself := w2_wordAt_store_self (r := ⟨D.ctrl.block, D.ctrl.off + 4, 4⟩)
      hblkC hboundCtrl4 halCtrl4 hstoreCtrl' (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hq1_32)
    have hto : (((q.length + 1 : Nat) : Int)).toNat = q.length + 1 :=
      w2_int_toNat_ofNat _
    simpa [hto] using hself
  have hcount2 : w2CtlCount m2 D = some (q ++ [w]).length := by
    unfold w2CtlCount
    rw [w2_wordAt_region m2 ⟨D.ctrl.block, D.ctrl.off + 4, 4⟩]
    rw [hwordCount]
    simp [List.length_append]
  have hslots2 : ∀ j (hj : j < (q ++ [w]).length),
      w2SlotWord m2 D j = some ((q ++ [w]).get ⟨j, hj⟩) := by
    intro j hj
    have hbase : w2SlotWord m2 D j =
        wordAt m2 ⟨D.slots.block, D.slots.off + 4 * j, 4⟩ := by
      unfold w2SlotWord
      exact w2_wordAt_region m2 ⟨D.slots.block, D.slots.off + 4 * j, 4⟩
    by_cases hjlt : j < q.length
    · have hleJ : j + 1 ≤ q.length := Nat.succ_le_of_lt hjlt
      have h4j : 4 * j + 4 ≤ 4 * q.length := by
        have h := Nat.mul_le_mul_left 4 hleJ
        rwa [Nat.mul_add, Nat.mul_one] at h
      have houtSlot : ∀ i, i < 4 →
          Loc.mk D.slots.block (D.slots.off + 4 * j + i) ∉
            Footprint.range D.slots.block (D.slots.off + 4 * q.length) 4 := by
        intro i hi hmem
        rw [Footprint.mem_range_iff] at hmem
        obtain ⟨_, hle, _⟩ := hmem
        dsimp only at hle
        have hin : 4 * j + i < 4 * q.length := by
          have h1 : 4 * j + i < 4 * j + 4 := Nat.add_lt_add_left hi (4 * j)
          exact Nat.lt_of_lt_of_le h1 h4j
        omega
      have hslot_mA : wordAt mA ⟨D.slots.block, D.slots.off + 4 * j, 4⟩ =
          some (q.get ⟨j, hjlt⟩) := by
        have h := w2_wordAt_store_other (m := m) (m1 := mA)
          (rstore := ⟨D.slots.block, D.slots.off + 4 * q.length, 4⟩)
          (r := ⟨D.slots.block, D.slots.off + 4 * j, 4⟩) hstoreSlots' houtSlot
        rw [h]
        have hold : w2SlotWord m D j = some (q.get ⟨j, hjlt⟩) := hslots j hjlt
        unfold w2SlotWord at hold
        rw [w2_wordAt_region m ⟨D.slots.block, D.slots.off + 4 * j, 4⟩] at hold
        exact hold
      have hleSlotsJ : D.slots.off ≤ D.slots.off + 4 * j ∧
          D.slots.off + 4 * j + 4 ≤ D.slots.off + 4 * cap := by
        constructor
        · exact Nat.le_add_right _ _
        · have hjcap : j + 1 ≤ cap :=
            Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hjlt hlen)
          have h := Nat.mul_le_mul_left 4 hjcap
          rw [Nat.mul_add, Nat.mul_one] at h
          simpa [Nat.add_assoc] using Nat.add_le_add_left h D.slots.off
      have hnotCtrl : ∀ i, i < 4 →
          Loc.mk D.slots.block (D.slots.off + 4 * j + i) ∉ D.ctrl.footprint := by
        intro i hi hmemC
        have hlSlots : Loc.mk D.slots.block (D.slots.off + 4 * j + i) ∈
            D.slots.footprint := by
          apply w2_loc_mem_region (r := D.slots) rfl
          · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
          · rw [hshape.1]
            have hjcap : j + 1 ≤ cap :=
              Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hjlt hlen)
            have h4cap : 4 * j + 4 ≤ 4 * cap := by
              have h := Nat.mul_le_mul_left 4 hjcap
              rwa [Nat.mul_add, Nat.mul_one] at h
            have h1 : 4 * j + i < 4 * j + 4 := Nat.add_lt_add_left hi (4 * j)
            have hbound : 4 * j + i < 4 * cap := Nat.lt_of_lt_of_le h1 h4cap
            simpa [Nat.add_assoc] using Nat.add_lt_add_left hbound D.slots.off
        exact hdisjSC _ hlSlots hmemC
      -- final slot word
      have hslot_final : wordAt m2 ⟨D.slots.block, D.slots.off + 4 * j, 4⟩ =
          some (q.get ⟨j, hjlt⟩) := by
        have heqCtrlSlots : wordAt mA ⟨D.slots.block, D.slots.off + 4 * j, 4⟩ =
            wordAt m2 ⟨D.slots.block, D.slots.off + 4 * j, 4⟩ :=
          w2_wordAt_congr_of_heapAgrees hfpCtrl.1 hnotCtrl
        rw [← heqCtrlSlots]
        exact hslot_mA
      have hget : (q ++ [w]).get ⟨j, hj⟩ = q.get ⟨j, hjlt⟩ := by
        rw [List.get_eq_getElem, List.get_eq_getElem]
        exact List.getElem_append_left hjlt
      rw [hbase, hslot_final, hget]
    · have hjEq : j = q.length := by
        have hlenApp : (q ++ [w]).length = q.length + 1 := by simp
        omega
      have hleJ : q.length ≤ j := Nat.le_of_not_lt hjlt
      have hboundSlotJ : 4 * q.length + 4 ≤ 4 * cap := w2_four_mul_succ_le hlt
      have hwordA : wordAt mA ⟨D.slots.block, D.slots.off + 4 * j, 4⟩ =
          some w := by
        rw [hjEq]
        have hself := w2_wordAt_store_self
          (r := ⟨D.slots.block, D.slots.off + 4 * q.length, 4⟩)
          hblkS hboundSlots4 halSlot hstoreSlots' (Int.natCast_nonneg w)
          (by rw [w2_pow32_cast]; exact_mod_cast hw)
        have hto : ((w : Nat) : Int).toNat = w := w2_int_toNat_ofNat w
        simpa [hto] using hself
      have hnotCtrl : ∀ i, i < 4 →
          Loc.mk D.slots.block (D.slots.off + 4 * j + i) ∉ D.ctrl.footprint := by
        intro i hi hmemC
        have hlSlots : Loc.mk D.slots.block (D.slots.off + 4 * j + i) ∈
            D.slots.footprint := by
          apply w2_loc_mem_region (r := D.slots) rfl
          · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
          · rw [hshape.1]
            have h1 : 4 * j + i < 4 * j + 4 := Nat.add_lt_add_left hi (4 * j)
            have h2 : 4 * j + 4 = 4 * q.length + 4 := by rw [hjEq]
            have h3 : 4 * j + 4 ≤ 4 * cap := by
              rw [h2]; exact hboundSlotJ
            have hbound : 4 * j + i < 4 * cap := Nat.lt_of_lt_of_le h1 h3
            simpa [Nat.add_assoc] using Nat.add_lt_add_left hbound D.slots.off
        exact hdisjSC _ hlSlots hmemC
      have hwordFinal : wordAt m2 ⟨D.slots.block, D.slots.off + 4 * j, 4⟩ =
          some w := by
        have heqCtrlSlots : wordAt mA ⟨D.slots.block, D.slots.off + 4 * j, 4⟩ =
            wordAt m2 ⟨D.slots.block, D.slots.off + 4 * j, 4⟩ :=
          w2_wordAt_congr_of_heapAgrees hfpCtrl.1 hnotCtrl
        rw [← heqCtrlSlots]
        exact hwordA
      have hget : (q ++ [w]).get ⟨j, hj⟩ = w := by
        subst j
        simp [List.get_eq_getElem, List.getElem_append_right (h₁ := Nat.le_refl q.length)]
      rw [hbase, hwordFinal, hget]
  have hrep2 : shiftFifoRep D cap (q ++ [w]) m2 := by
    refine ⟨hWF, hv2, ?_, hhead2, hcount2, hslots2⟩
    have hlen' : (q ++ [w]).length = q.length + 1 := by simp
    rw [hlen']
    exact Nat.succ_le_of_lt hlt
  -- run
  let declCount : SStmt := SStmt.decl "count" STy.u32
    (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32)
  let iteCap : SStmt := SStmt.ite
    (SExpr.cmp SCmpOp.eq (SExpr.var "cap" STy.u32) (SExpr.num 0 STy.int))
    (SStmt.ret (some (SExpr.num 3 STy.int))) SStmt.skip
  let iteFull : SStmt := SStmt.ite
    (SExpr.cmp SCmpOp.ge (SExpr.var "count" STy.u32) (SExpr.var "cap" STy.u32))
    (SStmt.ret (some (SExpr.num 1 STy.int))) SStmt.skip
  let assignSlots : SStmt := SStmt.assign
    (SLValue.index (SExpr.var "slots" (STy.ptr STy.u32))
      (SExpr.var "count" STy.u32) STy.u32)
    (SExpr.var "v" STy.u32)
  let assignCtrl : SStmt := SStmt.assign
    (SLValue.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32)
    (SExpr.arith SArithOp.add (SExpr.var "count" STy.u32)
      (SExpr.num 1 STy.int) STy.u32)
  let ret0 : SStmt := SStmt.ret (some (SExpr.num 0 STy.int))
  let restD : SStmt := SStmt.seq assignCtrl ret0
  let restC : SStmt := SStmt.seq assignSlots restD
  let restB : SStmt := SStmt.seq iteFull restC
  let restA : SStmt := SStmt.seq iteCap restB
  let s1 : SState := ⟨env0, m, w2ShiftProg, STy.u32, declCount, .seq restA k⟩
  let s2 : SState := ⟨env1, m, w2ShiftProg, STy.u32, restA, k⟩
  let s3 : SState := ⟨env1, m, w2ShiftProg, STy.u32, iteCap, .seq restB k⟩
  let s4 : SState := ⟨env1, m, w2ShiftProg, STy.u32, .skip, .seq restB k⟩
  let s5 : SState := ⟨env1, m, w2ShiftProg, STy.u32, restB, k⟩
  let s6 : SState := ⟨env1, m, w2ShiftProg, STy.u32, iteFull, .seq restC k⟩
  let s7 : SState := ⟨env1, m, w2ShiftProg, STy.u32, .skip, .seq restC k⟩
  let s8 : SState := ⟨env1, m, w2ShiftProg, STy.u32, restC, k⟩
  let s9 : SState := ⟨env1, m, w2ShiftProg, STy.u32, assignSlots, .seq restD k⟩
  let s10 : SState := ⟨env1, mA, w2ShiftProg, STy.u32, restD, k⟩
  let s11 : SState := ⟨env1, mA, w2ShiftProg, STy.u32, assignCtrl, .seq ret0 k⟩
  let s12 : SState := ⟨env1, m2, w2ShiftProg, STy.u32, ret0, k⟩
  have h1 : SStep ⟨env0, m, w2ShiftProg, STy.u32, shiftFifoPushBody, k⟩ (.step s1) := by
    dsimp only [shiftFifoPushBody, s1, restA, declCount, iteCap, iteFull, assignSlots,
      assignCtrl, ret0, restB, restC, restD]
    exact SStep.seqStep
  have h2 : SStep s1 (.step s2) := by
    unfold s1 s2 declCount
    exact SStep.declOk (he := heCount) (hc := hcastCount) SResume.seq
  have h3 : SStep s2 (.step s3) := by
    unfold s2 s3 restA
    exact SStep.seqStep
  have h4 : SStep s3 (.step s4) := by
    unfold s3 s4 iteCap
    exact SStep.iteFalse hcondCap
  have h5 : SStep s4 (.step s5) := by
    unfold s4 s5
    exact SStep.skipStep SResume.seq
  have h6 : SStep s5 (.step s6) := by
    unfold s5 s6 restB
    exact SStep.seqStep
  have h7 : SStep s6 (.step s7) := by
    unfold s6 s7 iteFull
    exact SStep.iteFalse hcondFull
  have h8 : SStep s7 (.step s8) := by
    unfold s7 s8
    exact SStep.skipStep SResume.seq
  have h9 : SStep s8 (.step s9) := by
    unfold s8 s9 restC
    exact SStep.seqStep
  have h10 : SStep s9 (.step s10) := by
    unfold s9 s10 assignSlots
    exact SStep.assignHeap (he := henvVExpr) (hs := hstoreLvSlots) SResume.seq
  have h11 : SStep s10 (.step s11) := by
    unfold s10 s11 restD
    exact SStep.seqStep
  have h12 : SStep s11 (.step s12) := by
    unfold s11 s12 assignCtrl
    exact SStep.assignHeap (he := heArith) (hs := hstoreLvCtrl) SResume.seq
  have hrun0 : SRunN ⟨env0, m, w2ShiftProg, STy.u32, shiftFifoPushBody, k⟩ 12
      (.step s12) :=
    SRunN.step h1 (SRunN.step h2 (SRunN.step h3 (SRunN.step h4
      (SRunN.step h5 (SRunN.step h6 (SRunN.step h7 (SRunN.step h8
        (SRunN.step h9 (SRunN.step h10 (SRunN.step h11
          (SRunN.step h12 (SRunN.zero s12))))))))))))
  refine ⟨m2, ?_, hrep2, hfpFinal⟩
  refine ⟨12, SExpr.num 0 STy.int, env1, k, ?_, w2_retPass_refl k, rfl, ?_⟩
  · simpa [env0, s12, ret0, restD, restC, restB, restA, declCount, iteCap,
      iteFull, assignSlots, assignCtrl, shiftFifoPushFunc, shiftFifoPushBody] using hrun0
  · simpa [SExpr.ty, shiftFifoPushFunc] using w2_castVal_int_u32_zero

theorem shift_fifo_push_body_run_full
    (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem) (k : SCont) (w : Nat)
    (hrep : shiftFifoRep D cap q m) (hfull : cap ≤ q.length) :
    BodyRun w2ShiftProg shiftFifoPushFunc
      [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
       .int (cap : Int), .int (w : Int)] m k (.int 1) m := by
  rcases hrep with ⟨hWF, hvalid, hlen, hhead, hcount, hslots⟩
  have hshape : w2Shape cap D := hWF.2.2
  have hcapPos : 0 < cap := hWF.1
  have hcap0 : cap ≠ 0 := Nat.ne_of_gt hcapPos
  have hcap32 : cap < 2 ^ 32 := w2_cap_lt_pow32_of_WF hWF
  have hq32 : q.length < 2 ^ 32 := Nat.lt_of_le_of_lt hlen hcap32
  let env0 : Env := Sealean.C.Source.bindParams shiftFifoPushFunc.params
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int (cap : Int), .int (w : Int)]
  have henvCtrl : env0 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env0]
    simp [shiftFifoPushFunc, Sealean.C.Source.bindParams]
  have henvCap : env0 "cap" = some (.int (cap : Int)) := by
    dsimp [env0]
    simp [shiftFifoPushFunc, Sealean.C.Source.bindParams]
  let env1 : Env := Env.update env0 "count" (.int (q.length : Int))
  have henv1Count : env1 "count" = some (.int (q.length : Int)) :=
    w2_env_update_self env0 "count" _
  have henv1Cap : env1 "cap" = some (.int (cap : Int)) := by
    dsimp [env1]
    rw [w2_env_update_ne env0 (by decide : ("cap" : String) ≠ "count")]
    exact henvCap
  have hbaseCtrl0 : Sealean.C.Source.evalExpr env0 m
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var henvCtrl
  obtain ⟨blkC0, hblkC0, hboundC0, halC0, hcanC0⟩ :=
    w2_shape_ctrl_data hshape hvalid
  obtain ⟨hloadCount, _, _⟩ := w2_w2WordAt_data (b := D.ctrl.block)
    (o := D.ctrl.off + 4) (x := q.length) hcount
  have heCount : Sealean.C.Source.evalExpr env0 m
      (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 1 STy.int) STy.u32) = .ok (.int (q.length : Int)) :=
    w2_evalExpr_index_num1 hbaseCtrl0 hblkC0
      (w2_ctrl_bound4 hboundC0) hloadCount
  have hcastCount : castVal (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32).ty STy.u32 (.int (q.length : Int)) =
      .ok (.int (q.length : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hq32)
  have hcondCap : Sealean.C.Source.evalCond env1 m
      (.cmp SCmpOp.eq (.var "cap" STy.u32) (.num 0 STy.int)) = .ok false := by
    rw [w2_evalCond_cap_eq_zero (env := env1) (m := m) (cap := cap) henv1Cap hcap32]
    simp [hcap0]
  have hcondFull : Sealean.C.Source.evalCond env1 m
      (.cmp SCmpOp.ge (.var "count" STy.u32) (.var "cap" STy.u32)) = .ok true := by
    rw [w2_evalCond_ge_count_cap (env := env1) (m := m)
      (count := q.length) (cap := cap) henv1Count henv1Cap hq32 hcap32]
    simp [hfull]
  let declCount : SStmt := SStmt.decl "count" STy.u32
    (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32)
  let iteCap : SStmt := SStmt.ite
    (SExpr.cmp SCmpOp.eq (SExpr.var "cap" STy.u32) (SExpr.num 0 STy.int))
    (SStmt.ret (some (SExpr.num 3 STy.int))) SStmt.skip
  let iteFull : SStmt := SStmt.ite
    (SExpr.cmp SCmpOp.ge (SExpr.var "count" STy.u32) (SExpr.var "cap" STy.u32))
    (SStmt.ret (some (SExpr.num 1 STy.int))) SStmt.skip
  let assignSlots : SStmt := SStmt.assign
    (SLValue.index (SExpr.var "slots" (STy.ptr STy.u32))
      (SExpr.var "count" STy.u32) STy.u32)
    (SExpr.var "v" STy.u32)
  let assignCtrl : SStmt := SStmt.assign
    (SLValue.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32)
    (SExpr.arith SArithOp.add (SExpr.var "count" STy.u32)
      (SExpr.num 1 STy.int) STy.u32)
  let ret0 : SStmt := SStmt.ret (some (SExpr.num 0 STy.int))
  let restD : SStmt := SStmt.seq assignCtrl ret0
  let restC : SStmt := SStmt.seq assignSlots restD
  let restB : SStmt := SStmt.seq iteFull restC
  let restA : SStmt := SStmt.seq iteCap restB
  let s1 : SState := ⟨env0, m, w2ShiftProg, STy.u32, declCount, .seq restA k⟩
  let s2 : SState := ⟨env1, m, w2ShiftProg, STy.u32, restA, k⟩
  let s3 : SState := ⟨env1, m, w2ShiftProg, STy.u32, iteCap, .seq restB k⟩
  let s4 : SState := ⟨env1, m, w2ShiftProg, STy.u32, .skip, .seq restB k⟩
  let s5 : SState := ⟨env1, m, w2ShiftProg, STy.u32, restB, k⟩
  let s6 : SState := ⟨env1, m, w2ShiftProg, STy.u32, iteFull, .seq restC k⟩
  let s7 : SState := ⟨env1, m, w2ShiftProg, STy.u32,
    SStmt.ret (some (SExpr.num 1 STy.int)), .seq restC k⟩
  have h1 : SStep ⟨env0, m, w2ShiftProg, STy.u32, shiftFifoPushBody, k⟩ (.step s1) := by
    dsimp only [shiftFifoPushBody, s1, restA, declCount, iteCap, iteFull, assignSlots,
      assignCtrl, ret0, restB, restC, restD]
    exact SStep.seqStep
  have h2 : SStep s1 (.step s2) := by
    unfold s1 s2 declCount
    exact SStep.declOk (he := heCount) (hc := hcastCount) SResume.seq
  have h3 : SStep s2 (.step s3) := by
    unfold s2 s3 restA
    exact SStep.seqStep
  have h4 : SStep s3 (.step s4) := by
    unfold s3 s4 iteCap
    exact SStep.iteFalse hcondCap
  have h5 : SStep s4 (.step s5) := by
    unfold s4 s5
    exact SStep.skipStep SResume.seq
  have h6 : SStep s5 (.step s6) := by
    unfold s5 s6 restB
    exact SStep.seqStep
  have h7 : SStep s6 (.step s7) := by
    unfold s6 s7 iteFull
    exact SStep.iteTrue hcondFull
  have hrun0 : SRunN ⟨env0, m, w2ShiftProg, STy.u32, shiftFifoPushBody, k⟩ 7
      (.step s7) :=
    SRunN.step h1 (SRunN.step h2 (SRunN.step h3 (SRunN.step h4
      (SRunN.step h5 (SRunN.step h6 (SRunN.step h7 (SRunN.zero s7)))))))
  refine ⟨7, SExpr.num 1 STy.int, env1, .seq restC k, ?_, ?_, ?_, ?_⟩
  · simpa [env0, s7, restD, restC, restB, restA, declCount, iteCap,
      iteFull, assignSlots, assignCtrl, ret0, shiftFifoPushFunc,
      shiftFifoPushBody] using hrun0
  · exact w2_retPass_seq (w2_retPass_refl k)
  · rfl
  · simpa [SExpr.ty, shiftFifoPushFunc] using w2_castVal_int_u32_one

theorem shift_fifo_push_body_run_badCap
    (D : W2Placement) (m : Mem) (k : SCont) (w : Nat)
    (hshape : w2Shape 0 D) (hvalid : D.toPlacement.Valid m)
    (hread : w2CtrlReadable D m) (hw : w < 2 ^ 32) :
    BodyRun w2ShiftProg shiftFifoPushFunc
      [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
       .int 0, .int (w : Int)] m k (.int 3) m := by
  obtain ⟨_, count, _, hcountWord⟩ := hread
  obtain ⟨hloadCount, _, _⟩ := w2_w2WordAt_data (b := D.ctrl.block)
    (o := D.ctrl.off + 4) (x := count) hcountWord
  have hcount32 : count < 2 ^ 32 := w2_w2WordAt_lt hcountWord
  let env0 : Env := Sealean.C.Source.bindParams shiftFifoPushFunc.params
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int ((0 : Nat) : Int), .int (w : Int)]
  have henvCtrl : env0 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env0]
    simp [shiftFifoPushFunc, Sealean.C.Source.bindParams]
  have henvCap : env0 "cap" = some (.int ((0 : Nat) : Int)) := by
    dsimp [env0]
    simp [shiftFifoPushFunc, Sealean.C.Source.bindParams]
  let env1 : Env := Env.update env0 "count" (.int (count : Int))
  have henv1Cap : env1 "cap" = some (.int ((0 : Nat) : Int)) := by
    dsimp [env1]
    rw [w2_env_update_ne env0 (by decide : ("cap" : String) ≠ "count")]
    exact henvCap
  have hbaseCtrl0 : Sealean.C.Source.evalExpr env0 m
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var henvCtrl
  obtain ⟨blkC0, hblkC0, hboundC0, halC0, hcanC0⟩ :=
    w2_shape_ctrl_data hshape hvalid
  have heCount : Sealean.C.Source.evalExpr env0 m
      (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 1 STy.int) STy.u32) = .ok (.int (count : Int)) :=
    w2_evalExpr_index_num1 hbaseCtrl0 hblkC0
      (w2_ctrl_bound4 hboundC0) hloadCount
  have hcastCount : castVal (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32).ty STy.u32 (.int (count : Int)) =
      .ok (.int (count : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hcount32)
  have hcondCap : Sealean.C.Source.evalCond env1 m
      (.cmp SCmpOp.eq (.var "cap" STy.u32) (.num 0 STy.int)) = .ok true := by
    have h := w2_evalCond_cap_eq_zero (env := env1) (m := m) (cap := 0)
      henv1Cap (by decide)
    simpa using h
  let declCount : SStmt := SStmt.decl "count" STy.u32
    (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32)
  let iteCap : SStmt := SStmt.ite
    (SExpr.cmp SCmpOp.eq (SExpr.var "cap" STy.u32) (SExpr.num 0 STy.int))
    (SStmt.ret (some (SExpr.num 3 STy.int))) SStmt.skip
  let iteFull : SStmt := SStmt.ite
    (SExpr.cmp SCmpOp.ge (SExpr.var "count" STy.u32) (SExpr.var "cap" STy.u32))
    (SStmt.ret (some (SExpr.num 1 STy.int))) SStmt.skip
  let assignSlots : SStmt := SStmt.assign
    (SLValue.index (SExpr.var "slots" (STy.ptr STy.u32))
      (SExpr.var "count" STy.u32) STy.u32)
    (SExpr.var "v" STy.u32)
  let assignCtrl : SStmt := SStmt.assign
    (SLValue.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32)
    (SExpr.arith SArithOp.add (SExpr.var "count" STy.u32)
      (SExpr.num 1 STy.int) STy.u32)
  let ret0 : SStmt := SStmt.ret (some (SExpr.num 0 STy.int))
  let restD : SStmt := SStmt.seq assignCtrl ret0
  let restC : SStmt := SStmt.seq assignSlots restD
  let restB : SStmt := SStmt.seq iteFull restC
  let restA : SStmt := SStmt.seq iteCap restB
  let s1 : SState := ⟨env0, m, w2ShiftProg, STy.u32, declCount, .seq restA k⟩
  let s2 : SState := ⟨env1, m, w2ShiftProg, STy.u32, restA, k⟩
  let s3 : SState := ⟨env1, m, w2ShiftProg, STy.u32, iteCap, .seq restB k⟩
  let s4 : SState := ⟨env1, m, w2ShiftProg, STy.u32,
    SStmt.ret (some (SExpr.num 3 STy.int)), .seq restB k⟩
  have h1 : SStep ⟨env0, m, w2ShiftProg, STy.u32, shiftFifoPushBody, k⟩ (.step s1) := by
    dsimp only [shiftFifoPushBody, s1, restA, declCount, iteCap, iteFull, assignSlots,
      assignCtrl, ret0, restB, restC, restD]
    exact SStep.seqStep
  have h2 : SStep s1 (.step s2) := by
    unfold s1 s2 declCount
    exact SStep.declOk (he := heCount) (hc := hcastCount) SResume.seq
  have h3 : SStep s2 (.step s3) := by
    unfold s2 s3 restA
    exact SStep.seqStep
  have h4 : SStep s3 (.step s4) := by
    unfold s3 s4 iteCap
    exact SStep.iteTrue hcondCap
  have hrun0 : SRunN ⟨env0, m, w2ShiftProg, STy.u32, shiftFifoPushBody, k⟩ 4
      (.step s4) :=
    SRunN.step h1 (SRunN.step h2 (SRunN.step h3 (SRunN.step h4 (SRunN.zero s4))))
  refine ⟨4, SExpr.num 3 STy.int, env1, .seq restB k, ?_, ?_, ?_, ?_⟩
  · simpa [env0, s4, restD, restC, restB, restA, declCount, iteCap,
      iteFull, assignSlots, assignCtrl, ret0, shiftFifoPushFunc,
      shiftFifoPushBody] using hrun0
  · exact w2_retPass_seq (w2_retPass_refl k)
  · rfl
  · simpa [SExpr.ty, shiftFifoPushFunc] using w2_castVal_int_u32_three

theorem shift_fifo_pop_body_run_ok
    (D : W2Placement) (cap : Nat) (v : Nat) (restQ : List Nat)
    (m : Mem) (k : SCont)
    (hrep : shiftFifoRep D cap (v :: restQ) m) :
    ∃ m' : Mem,
      BodyRun w2ShiftProg shiftFifoPopFunc
        [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
         .int (cap : Int), .ptr D.tmp.block D.tmp.off] m k (.int 0) m' ∧
      shiftFifoRep D cap restQ m' ∧ wordAt m' D.tmp = some v ∧
      WithinFootprint m m' ((w2DataFootprint D).union D.tmp.footprint) := by
  let q : List Nat := v :: restQ
  have hrepq : shiftFifoRep D cap q m := hrep
  rcases hrepq with ⟨hWF, hvalid, hlenq, hhead, hcount, hslotsq⟩
  have hshape : w2Shape cap D := hWF.2.2
  have hcapPos : 0 < cap := hWF.1
  have hcap0 : cap ≠ 0 := Nat.ne_of_gt hcapPos
  have hcap32 : cap < 2 ^ 32 := w2_cap_lt_pow32_of_WF hWF
  have hq32 : q.length < 2 ^ 32 := Nat.lt_of_le_of_lt hlenq hcap32
  have hnpos : 0 < q.length := by
    dsimp [q]
    simp
  have hqlenEq : q.length = restQ.length + 1 := by
    dsimp [q]
  let env0 : Env := Sealean.C.Source.bindParams shiftFifoPopFunc.params
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int (cap : Int), .ptr D.tmp.block D.tmp.off]
  have henvSlots0 : env0 "slots" = some (.ptr D.slots.block D.slots.off) := by
    dsimp [env0]
    simp [shiftFifoPopFunc, Sealean.C.Source.bindParams]
  have henvCtrl0 : env0 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env0]
    simp [shiftFifoPopFunc, Sealean.C.Source.bindParams]
  have henvCap0 : env0 "cap" = some (.int (cap : Int)) := by
    dsimp [env0]
    simp [shiftFifoPopFunc, Sealean.C.Source.bindParams]
  have henvOut0 : env0 "out" = some (.ptr D.tmp.block D.tmp.off) := by
    dsimp [env0]
    simp [shiftFifoPopFunc, Sealean.C.Source.bindParams]
  have hbaseCtrl0 : Sealean.C.Source.evalExpr env0 m
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var henvCtrl0
  obtain ⟨blkC, hblkC, hboundC, halC, hcanC⟩ := w2_shape_ctrl_data hshape hvalid
  obtain ⟨hloadCount, _, _⟩ := w2_w2WordAt_data (b := D.ctrl.block)
    (o := D.ctrl.off + 4) (x := q.length) hcount
  have heCount : Sealean.C.Source.evalExpr env0 m
      (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 1 STy.int) STy.u32) = .ok (.int (q.length : Int)) :=
    w2_evalExpr_index_num1 hbaseCtrl0 hblkC
      (w2_ctrl_bound4 hboundC) hloadCount
  have hcastCount : castVal (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32).ty STy.u32 (.int (q.length : Int)) =
      .ok (.int (q.length : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hq32)
  let env1 : Env := Env.update env0 "count" (.int (q.length : Int))
  let env2 : Env := Env.update env1 "i" (.int ((0 : Nat) : Int))
  let env3 : Env := Env.update env2 "v" (.int ((0 : Nat) : Int))
  have henv3Slots : env3 "slots" = some (.ptr D.slots.block D.slots.off) := by
    dsimp [env3, env2, env1]
    simp [Env.update, henvSlots0]
  have henv3Cap : env3 "cap" = some (.int (cap : Int)) := by
    dsimp [env3, env2, env1]
    simp [Env.update, henvCap0]
  have henv3Count : env3 "count" = some (.int (q.length : Int)) := by
    dsimp [env3, env2, env1]
    simp [Env.update]
  have hcondCap : Sealean.C.Source.evalCond env3 m
      (.cmp SCmpOp.eq (.var "cap" STy.u32) (.num 0 STy.int)) = .ok false := by
    rw [w2_evalCond_cap_eq_zero (env := env3) (m := m) (cap := cap) henv3Cap hcap32]
    simp [hcap0]
  have hcondCount : Sealean.C.Source.evalCond env3 m
      (.cmp SCmpOp.eq (.var "count" STy.u32) (.num 0 STy.int)) = .ok false := by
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
  -- slots and first element
  have hv32 : v < 2 ^ 32 := by
    have h0lt : 0 < q.length := hnpos
    have hslot0q := hslotsq 0 h0lt
    have hget0 : q.get ⟨0, h0lt⟩ = v := by
      dsimp [q]
      rfl
    have hslot0 : w2SlotWord m D 0 = some v := by
      rw [hslot0q, hget0]
    have hword0 : w2WordAt m D.slots.block D.slots.off = some v := by
      simpa [w2SlotWord] using hslot0
    exact w2_w2WordAt_lt hword0
  obtain ⟨blkS, hblkS, hboundS, halS, hcanS⟩ := w2_shape_slots_data hshape hvalid
  have h0lt : 0 < q.length := hnpos
  have hslot0q := hslotsq 0 h0lt
  have hget0 : q.get ⟨0, h0lt⟩ = v := by
    dsimp [q]
    rfl
  have hslot0 : w2SlotWord m D 0 = some v := by
    rw [hslot0q, hget0]
  have hword0 : w2WordAt m D.slots.block D.slots.off = some v := by
    simpa [w2SlotWord] using hslot0
  obtain ⟨hloadSlot0, _, _⟩ := w2_w2WordAt_data (b := D.slots.block)
    (o := D.slots.off) (x := v) hword0
  have hbaseSlots3 : Sealean.C.Source.evalExpr env3 m
      (.var "slots" (STy.ptr STy.u32)) = .ok (.ptr D.slots.block D.slots.off) :=
    w2_evalExpr_var henv3Slots
  have heSlot0 : Sealean.C.Source.evalExpr env3 m
      (SExpr.index (SExpr.var "slots" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32) = .ok (.int (v : Int)) :=
    w2_evalExpr_index_num0 hbaseSlots3 hblkS
      (Nat.le_trans (Nat.le_add_right _ _) hboundS) hloadSlot0
  have hcastV : castVal STy.u32 STy.u32 (.int (v : Int)) =
      .ok (.int (v : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg v)
      (by rw [w2_pow32_cast]; exact_mod_cast hv32)
  let env4 : Env := Env.update env3 "v" (.int (v : Int))
  have henv4Out : env4 "out" = some (.ptr D.tmp.block D.tmp.off) := by
    dsimp [env4, env3, env2, env1]
    simp [Env.update, henvOut0]
  have henv4V : env4 "v" = some (.int (v : Int)) :=
    w2_env_update_self env3 "v" _
  have hbaseOut : Sealean.C.Source.evalExpr env4 m
      (.var "out" (STy.ptr STy.u32)) = .ok (.ptr D.tmp.block D.tmp.off) :=
    w2_evalExpr_var henv4Out
  obtain ⟨blkT, hblkT, hboundT, halT, hcanT⟩ := w2_shape_tmp_data hshape hvalid
  have haddrOut : Sealean.C.Source.evalAddr env4 m
      (.index (SExpr.var "out" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32) =
      .ok (D.tmp.block, D.tmp.off) :=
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
  have heOutVar : Sealean.C.Source.evalExpr env4 m (.var "v" STy.u32) =
      .ok (.int (v : Int)) := w2_evalExpr_var henv4V
  let env5 : Env := Env.update env4 "i" (.int ((0 : Nat) : Int))
  have henv5Slots : env5 "slots" = some (.ptr D.slots.block D.slots.off) := by
    dsimp [env5, env4, env3, env2, env1]
    simp [Env.update, henvSlots0]
  have henv5Ctrl : env5 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env5, env4, env3, env2, env1]
    simp [Env.update, henvCtrl0]
  have henv5Count : env5 "count" = some (.int (q.length : Int)) := by
    dsimp [env5, env4, env3, env2, env1]
    simp [Env.update]
  have henv5I : env5 "i" = some (.int 0) := by
    dsimp [env5]
    simpa using w2_env_update_self env4 "i" (.int ((0 : Nat) : Int))
  -- valid and frame after the tmp store
  have hvalidT : D.toPlacement.Valid mT := w2_valid_of_store hstoreTmp' hvalid
  have hheadT : w2CtlHead mT D = some 0 :=
    (w2_ctlHead_tmp_store hshape hstoreTmp').trans hhead
  have hcountT : w2CtlCount mT D = some q.length :=
    (w2_ctlCount_tmp_store hshape hstoreTmp').trans hcount
  have hslotsT : ∀ j (hj : j < q.length),
      w2SlotWord mT D j = some (q.get ⟨j, hj⟩) := by
    intro j hj
    have hjcap : j < cap := Nat.lt_of_lt_of_le hj hlenq
    rw [w2_slotWord_tmp_store hshape hstoreTmp' hjcap]
    exact hslotsq j hj
  -- loop run
  obtain ⟨stepsL, mFinal, envFinal, hrunL, hvalidF, hheadF, hcountF,
    hslotsF, hfpData⟩ :=
    w2Pop_loop_run D cap k q mT env5 hshape hlenq hnpos hq32 hvalidT
      hheadT hcountT hslotsT henv5Slots henv5Ctrl henv5Count henv5I
  -- prefix states
  let s1 : SState := ⟨env0, m, w2ShiftProg, STy.u32, w2PopDeclCount,
    .seq w2PopRestCountDecl k⟩
  let s2 : SState := ⟨env1, m, w2ShiftProg, STy.u32, w2PopRestCountDecl, k⟩
  let s3 : SState := ⟨env1, m, w2ShiftProg, STy.u32, w2PopDeclI,
    .seq w2PopRestIDecl k⟩
  let s4 : SState := ⟨env2, m, w2ShiftProg, STy.u32, w2PopRestIDecl, k⟩
  let s5 : SState := ⟨env2, m, w2ShiftProg, STy.u32, w2PopDeclV,
    .seq w2PopRestVDecl k⟩
  let s6 : SState := ⟨env3, m, w2ShiftProg, STy.u32, w2PopRestVDecl, k⟩
  let s7 : SState := ⟨env3, m, w2ShiftProg, STy.u32, w2PopIteCap,
    .seq w2PopRestCap k⟩
  let s8 : SState := ⟨env3, m, w2ShiftProg, STy.u32, .skip, .seq w2PopRestCap k⟩
  let s9 : SState := ⟨env3, m, w2ShiftProg, STy.u32, w2PopRestCap, k⟩
  let s10 : SState := ⟨env3, m, w2ShiftProg, STy.u32, w2PopIteCount,
    .seq w2PopRestCount k⟩
  let s11 : SState := ⟨env3, m, w2ShiftProg, STy.u32, .skip, .seq w2PopRestCount k⟩
  let s12 : SState := ⟨env3, m, w2ShiftProg, STy.u32, w2PopRestCount, k⟩
  let s13 : SState := ⟨env3, m, w2ShiftProg, STy.u32, w2PopAssignV,
    .seq w2PopRestV k⟩
  let s14 : SState := ⟨env4, m, w2ShiftProg, STy.u32, w2PopRestV, k⟩
  let s15 : SState := ⟨env4, m, w2ShiftProg, STy.u32, w2PopAssignOut,
    .seq w2PopRestOut k⟩
  let s16 : SState := ⟨env4, mT, w2ShiftProg, STy.u32, w2PopRestOut, k⟩
  let s17 : SState := ⟨env4, mT, w2ShiftProg, STy.u32, w2PopAssignI,
    .seq w2PopRestI k⟩
  let s18 : SState := ⟨env5, mT, w2ShiftProg, STy.u32, w2PopRestI, k⟩
  let s19 : SState := ⟨env5, mT, w2ShiftProg, STy.u32, w2PopLoop,
    .seq w2PopRestLoop k⟩
  have h1 : SStep ⟨env0, m, w2ShiftProg, STy.u32, shiftFifoPopBody, k⟩ (.step s1) := by
    rw [w2PopBody_decomp]
    unfold s1
    exact SStep.seqStep
  have h2 : SStep s1 (.step s2) := by
    unfold s1 s2 w2PopDeclCount
    exact SStep.declOk (he := heCount) (hc := hcastCount) SResume.seq
  have h3 : SStep s2 (.step s3) := by
    unfold s2 s3 w2PopRestCountDecl
    exact SStep.seqStep
  have h4 : SStep s3 (.step s4) := by
    unfold s3 s4 w2PopDeclI
    exact SStep.declOk (he := heZero1) (hc := hcastZeroI) SResume.seq
  have h5 : SStep s4 (.step s5) := by
    unfold s4 s5 w2PopRestIDecl
    exact SStep.seqStep
  have h6 : SStep s5 (.step s6) := by
    unfold s5 s6 w2PopDeclV
    exact SStep.declOk (he := heZero2) (hc := hcastZeroI) SResume.seq
  have h7 : SStep s6 (.step s7) := by
    unfold s6 s7 w2PopRestVDecl
    exact SStep.seqStep
  have h8 : SStep s7 (.step s8) := by
    unfold s7 s8 w2PopIteCap
    exact SStep.iteFalse hcondCap
  have h9 : SStep s8 (.step s9) := by
    unfold s8 s9
    exact SStep.skipStep SResume.seq
  have h10 : SStep s9 (.step s10) := by
    unfold s9 s10 w2PopRestCap
    exact SStep.seqStep
  have h11 : SStep s10 (.step s11) := by
    unfold s10 s11 w2PopIteCount
    exact SStep.iteFalse hcondCount
  have h12 : SStep s11 (.step s12) := by
    unfold s11 s12
    exact SStep.skipStep SResume.seq
  have h13 : SStep s12 (.step s13) := by
    unfold s12 s13 w2PopRestCount
    exact SStep.seqStep
  have h14 : SStep s13 (.step s14) := by
    unfold s13 s14 w2PopAssignV
    exact SStep.assignLocal (he := heSlot0) (hc := hcastV) SResume.seq
  have h15 : SStep s14 (.step s15) := by
    unfold s14 s15 w2PopRestV
    exact SStep.seqStep
  have h16 : SStep s15 (.step s16) := by
    unfold s15 s16 w2PopAssignOut
    exact SStep.assignHeap (he := heOutVar) (hs := hstoreLvOut) SResume.seq
  have h17 : SStep s16 (.step s17) := by
    unfold s16 s17 w2PopRestOut
    exact SStep.seqStep
  have h18 : SStep s17 (.step s18) := by
    unfold s17 s18 w2PopAssignI
    exact SStep.assignLocal (he := rfl) (hc := hcastZeroI) SResume.seq
  have h19 : SStep s18 (.step s19) := by
    unfold s18 s19 w2PopRestI
    exact SStep.seqStep
  have hrunPrefix : SRunN ⟨env0, m, w2ShiftProg, STy.u32, shiftFifoPopBody, k⟩ 19
      (.step s19) :=
    SRunN.step h1 (SRunN.step h2 (SRunN.step h3 (SRunN.step h4
      (SRunN.step h5 (SRunN.step h6 (SRunN.step h7 (SRunN.step h8
        (SRunN.step h9 (SRunN.step h10 (SRunN.step h11 (SRunN.step h12
          (SRunN.step h13 (SRunN.step h14 (SRunN.step h15 (SRunN.step h16
            (SRunN.step h17 (SRunN.step h18 (SRunN.step h19
              (SRunN.zero s19)))))))))))))))))))
  have hrunAll : SRunN ⟨env0, m, w2ShiftProg, STy.u32, shiftFifoPopBody, k⟩
      (19 + stepsL) (.step (w2PopRet0State envFinal mFinal k)) := by
    have hloopStart : w2PopLoopState env5 mT k = s19 := by
      unfold w2PopLoopState s19
      rfl
    have hL := hrunL
    rw [hloopStart] at hL
    simpa [Nat.add_comm] using w2_runN_append hrunPrefix hL
  -- final representation
  have hqSub : q.length - 1 = restQ.length := by omega
  have hrepFinal : shiftFifoRep D cap restQ mFinal := by
    refine ⟨hWF, hvalidF, ?_, hheadF, ?_, ?_⟩
    · have hlenRest : restQ.length ≤ cap := by omega
      exact hlenRest
    · have hc : w2CtlCount mFinal D = some restQ.length := by
        have := hcountF
        rw [hqSub] at this
        exact this
      exact hc
    · intro j hj
      have hj' : j < q.length - 1 := by omega
      have h := hslotsF j hj'
      have hval : q.getD (j + 1) 0 = restQ.getD j 0 := by
        dsimp [q]
        exact w2_cons_getD_succ v restQ j
      rw [h, hval, w2_getD_eq_get hj]
  -- tmp word at the end
  have htmpT : wordAt mT D.tmp = some v := by
    have hz0 : 0 ≤ (v : Int) := Int.natCast_nonneg v
    have hzlt : (v : Int) < (2 : Int) ^ 32 := by
      rw [w2_pow32_cast]; exact_mod_cast hv32
    have hself := w2_wordAt_store_self (r := D.tmp) hblkT hboundT halT
      hstoreTmp' hz0 hzlt
    have hto : ((v : Nat) : Int).toNat = v := w2_int_toNat_ofNat v
    simpa [hto] using hself
  have htmpFinal : wordAt mFinal D.tmp = some v := by
    have hout : ∀ i, i < 4 →
        Loc.mk D.tmp.block (D.tmp.off + i) ∉ w2DataFootprint D := by
      intro i hi hdata
      rcases (Footprint.mem_union D.slots.footprint D.ctrl.footprint _).mp hdata with
        hslotsMem | hctrlMem
      · have htmpmem : Loc.mk D.tmp.block (D.tmp.off + i) ∈ D.tmp.footprint := by
          apply w2_loc_mem_region (r := D.tmp) rfl (Nat.le_add_right _ _)
          rw [hshape.2.2.2.2.1]
          exact Nat.add_lt_add_left hi _
        have hdisjST : D.slots.Disjoint D.tmp := hshape.2.2.2.2.2.2.2.1
        exact (w2_region_disjoint_symm hdisjST _ htmpmem) hslotsMem
      · have htmpmem : Loc.mk D.tmp.block (D.tmp.off + i) ∈ D.tmp.footprint := by
          apply w2_loc_mem_region (r := D.tmp) rfl (Nat.le_add_right _ _)
          rw [hshape.2.2.2.2.1]
          exact Nat.add_lt_add_left hi _
        have hdisjCT : D.ctrl.Disjoint D.tmp := hshape.2.2.2.2.2.2.2.2
        exact (w2_region_disjoint_symm hdisjCT _ htmpmem) hctrlMem
    have heq := w2_wordAt_congr_of_heapAgrees hfpData.1 (r := D.tmp) hout
    rw [← heq]
    exact htmpT
  have hfpFinal : WithinFootprint m mFinal
      ((w2DataFootprint D).union D.tmp.footprint) := by
    have hfpTmp : WithinFootprint m mT D.tmp.footprint := by
      apply w2_store_within_tmp hshape hstoreTmp' (Nat.le_refl _)
      exact Nat.le_refl _
    have h1' : WithinFootprint m mT
        ((w2DataFootprint D).union D.tmp.footprint) :=
      hfpTmp.mono (w2_tmp_subset_union_tmp D)
    have h2' : WithinFootprint mT mFinal
        ((w2DataFootprint D).union D.tmp.footprint) :=
      hfpData.mono (w2_data_subset_union_tmp D)
    exact WithinFootprint.trans h1' h2'
  -- finish
  refine ⟨mFinal, ?_, hrepFinal, htmpFinal, hfpFinal⟩
  refine ⟨19 + stepsL, SExpr.num 0 STy.int, envFinal, k, ?_, w2_retPass_refl k, rfl, ?_⟩
  · simpa [env0, s19, w2PopRet0State, w2PopRet0, shiftFifoPopFunc,
      shiftFifoPopBody, w2PopLoopState] using hrunAll
  · simpa [SExpr.ty, shiftFifoPopFunc] using w2_castVal_int_u32_zero

theorem shift_fifo_pop_body_run_empty
    (D : W2Placement) (cap : Nat) (m : Mem) (k : SCont)
    (hrep : shiftFifoRep D cap [] m) :
    BodyRun w2ShiftProg shiftFifoPopFunc
      [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
       .int (cap : Int), .ptr D.tmp.block D.tmp.off] m k (.int 2) m := by
  rcases hrep with ⟨hWF, hvalid, _, hhead, hcount, _⟩
  have hshape : w2Shape cap D := hWF.2.2
  have hcapPos : 0 < cap := hWF.1
  have hcap0 : cap ≠ 0 := Nat.ne_of_gt hcapPos
  have hcap32 : cap < 2 ^ 32 := w2_cap_lt_pow32_of_WF hWF
  let env0 : Env := Sealean.C.Source.bindParams shiftFifoPopFunc.params
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int (cap : Int), .ptr D.tmp.block D.tmp.off]
  have henvCtrl : env0 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env0]
    simp [shiftFifoPopFunc, Sealean.C.Source.bindParams]
  have henvCap : env0 "cap" = some (.int (cap : Int)) := by
    dsimp [env0]
    simp [shiftFifoPopFunc, Sealean.C.Source.bindParams]
  have hcount0 : w2CtlCount m D = some 0 := by
    simpa using hcount
  obtain ⟨hloadCount, _, _⟩ := w2_w2WordAt_data (b := D.ctrl.block)
    (o := D.ctrl.off + 4) (x := 0) hcount0
  have hbaseCtrl0 : Sealean.C.Source.evalExpr env0 m
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var henvCtrl
  obtain ⟨blkC0, hblkC0, hboundC0, halC0, hcanC0⟩ :=
    w2_shape_ctrl_data hshape hvalid
  have heCount : Sealean.C.Source.evalExpr env0 m
      (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 1 STy.int) STy.u32) = .ok (.int ((0 : Nat) : Int)) := by
    have h := w2_evalExpr_index_num1 hbaseCtrl0 hblkC0
      (w2_ctrl_bound4 hboundC0) hloadCount
    simpa using h
  have hcastCount : castVal (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32).ty STy.u32 (.int ((0 : Nat) : Int)) =
      .ok (.int ((0 : Nat) : Int)) := by
    simpa [SExpr.ty] using w2_castVal_u32_u32_range (by decide : 0 ≤ (0 : Int))
      (by decide : (0 : Int) < (2 : Int) ^ 32)
  let env1 : Env := Env.update env0 "count" (.int ((0 : Nat) : Int))
  let env2 : Env := Env.update env1 "i" (.int ((0 : Nat) : Int))
  let env3 : Env := Env.update env2 "v" (.int ((0 : Nat) : Int))
  have henv3Count : env3 "count" = some (.int ((0 : Nat) : Int)) := by
    dsimp [env3, env2, env1]
    simp [Env.update]
  have henv3Cap : env3 "cap" = some (.int (cap : Int)) := by
    dsimp [env3, env2, env1]
    simp [Env.update, henvCap]
  have hcondCap : Sealean.C.Source.evalCond env3 m
      (.cmp SCmpOp.eq (.var "cap" STy.u32) (.num 0 STy.int)) = .ok false := by
    rw [w2_evalCond_cap_eq_zero (env := env3) (m := m) (cap := cap) henv3Cap hcap32]
    simp [hcap0]
  have hcondCount : Sealean.C.Source.evalCond env3 m
      (.cmp SCmpOp.eq (.var "count" STy.u32) (.num 0 STy.int)) = .ok true := by
    have h := w2_evalCond_count_eq_zero (env := env3) (m := m) (n := 0)
      henv3Count (by decide)
    simpa using h
  have hcastZeroI : castVal (SExpr.num 0 STy.int).ty STy.u32 (.int ((0 : Nat) : Int)) =
      .ok (.int ((0 : Nat) : Int)) := by
    simpa [SExpr.ty] using w2_castVal_int_u32_zero
  have heZero : Sealean.C.Source.evalExpr env1 m (SExpr.num 0 STy.int) =
      .ok (.int ((0 : Nat) : Int)) := rfl
  have heZeroV : Sealean.C.Source.evalExpr env2 m (SExpr.num 0 STy.int) =
      .ok (.int ((0 : Nat) : Int)) := rfl
  let s1 : SState := ⟨env0, m, w2ShiftProg, STy.u32, w2PopDeclCount,
    .seq w2PopRestCountDecl k⟩
  let s2 : SState := ⟨env1, m, w2ShiftProg, STy.u32, w2PopRestCountDecl, k⟩
  let s3 : SState := ⟨env1, m, w2ShiftProg, STy.u32, w2PopDeclI,
    .seq w2PopRestIDecl k⟩
  let s4 : SState := ⟨env2, m, w2ShiftProg, STy.u32, w2PopRestIDecl, k⟩
  let s5 : SState := ⟨env2, m, w2ShiftProg, STy.u32, w2PopDeclV,
    .seq w2PopRestVDecl k⟩
  let s6 : SState := ⟨env3, m, w2ShiftProg, STy.u32, w2PopRestVDecl, k⟩
  let s7 : SState := ⟨env3, m, w2ShiftProg, STy.u32, w2PopIteCap,
    .seq w2PopRestCap k⟩
  let s8 : SState := ⟨env3, m, w2ShiftProg, STy.u32, .skip, .seq w2PopRestCap k⟩
  let s9 : SState := ⟨env3, m, w2ShiftProg, STy.u32, w2PopRestCap, k⟩
  let s10 : SState := ⟨env3, m, w2ShiftProg, STy.u32, w2PopIteCount,
    .seq w2PopRestCount k⟩
  let s11 : SState := ⟨env3, m, w2ShiftProg, STy.u32,
    SStmt.ret (some (SExpr.num 2 STy.int)), .seq w2PopRestCount k⟩
  have h1 : SStep ⟨env0, m, w2ShiftProg, STy.u32, shiftFifoPopBody, k⟩ (.step s1) := by
    rw [w2PopBody_decomp]
    unfold s1
    exact SStep.seqStep
  have h2 : SStep s1 (.step s2) := by
    unfold s1 s2 w2PopDeclCount
    exact SStep.declOk (he := heCount) (hc := hcastCount) SResume.seq
  have h3 : SStep s2 (.step s3) := by
    unfold s2 s3 w2PopRestCountDecl
    exact SStep.seqStep
  have h4 : SStep s3 (.step s4) := by
    unfold s3 s4 w2PopDeclI
    exact SStep.declOk (he := heZero) (hc := hcastZeroI) SResume.seq
  have h5 : SStep s4 (.step s5) := by
    unfold s4 s5 w2PopRestIDecl
    exact SStep.seqStep
  have h6 : SStep s5 (.step s6) := by
    unfold s5 s6 w2PopDeclV
    exact SStep.declOk (he := heZeroV) (hc := hcastZeroI) SResume.seq
  have h7 : SStep s6 (.step s7) := by
    unfold s6 s7 w2PopRestVDecl
    exact SStep.seqStep
  have h8 : SStep s7 (.step s8) := by
    unfold s7 s8 w2PopIteCap
    exact SStep.iteFalse hcondCap
  have h9 : SStep s8 (.step s9) := by
    unfold s8 s9
    exact SStep.skipStep SResume.seq
  have h10 : SStep s9 (.step s10) := by
    unfold s9 s10 w2PopRestCap
    exact SStep.seqStep
  have h11 : SStep s10 (.step s11) := by
    unfold s10 s11 w2PopIteCount
    exact SStep.iteTrue hcondCount
  have hrun0 : SRunN ⟨env0, m, w2ShiftProg, STy.u32, shiftFifoPopBody, k⟩ 11
      (.step s11) :=
    SRunN.step h1 (SRunN.step h2 (SRunN.step h3 (SRunN.step h4
      (SRunN.step h5 (SRunN.step h6 (SRunN.step h7 (SRunN.step h8
        (SRunN.step h9 (SRunN.step h10 (SRunN.step h11
          (SRunN.zero s11)))))))))))
  refine ⟨11, SExpr.num 2 STy.int, env3, .seq w2PopRestCount k, ?_, ?_, ?_, ?_⟩
  · simpa [env0, s11, shiftFifoPopFunc, shiftFifoPopBody, w2PopBody_decomp] using hrun0
  · exact w2_retPass_seq (w2_retPass_refl k)
  · rfl
  · simpa [SExpr.ty, shiftFifoPopFunc] using w2_castVal_int_u32_two

theorem shift_fifo_pop_body_run_badCap
    (D : W2Placement) (m : Mem) (k : SCont)
    (hshape : w2Shape 0 D) (hvalid : D.toPlacement.Valid m)
    (hread : w2CtrlReadable D m) :
    BodyRun w2ShiftProg shiftFifoPopFunc
      [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
       .int 0, .ptr D.tmp.block D.tmp.off] m k (.int 3) m := by
  obtain ⟨_, count, _, hcountWord⟩ := hread
  obtain ⟨hloadCount, _, _⟩ := w2_w2WordAt_data (b := D.ctrl.block)
    (o := D.ctrl.off + 4) (x := count) hcountWord
  have hcount32 : count < 2 ^ 32 := w2_w2WordAt_lt hcountWord
  let env0 : Env := Sealean.C.Source.bindParams shiftFifoPopFunc.params
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int ((0 : Nat) : Int), .ptr D.tmp.block D.tmp.off]
  have henvCtrl : env0 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env0]
    simp [shiftFifoPopFunc, Sealean.C.Source.bindParams]
  have henvCap : env0 "cap" = some (.int ((0 : Nat) : Int)) := by
    dsimp [env0]
    simp [shiftFifoPopFunc, Sealean.C.Source.bindParams]
  have hbaseCtrl0 : Sealean.C.Source.evalExpr env0 m
      (.var "ctrl" (STy.ptr STy.u32)) = .ok (.ptr D.ctrl.block D.ctrl.off) :=
    w2_evalExpr_var henvCtrl
  obtain ⟨blkC0, hblkC0, hboundC0, halC0, hcanC0⟩ :=
    w2_shape_ctrl_data hshape hvalid
  have heCount : Sealean.C.Source.evalExpr env0 m
      (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
        (SExpr.num 1 STy.int) STy.u32) = .ok (.int (count : Int)) :=
    w2_evalExpr_index_num1 hbaseCtrl0 hblkC0
      (w2_ctrl_bound4 hboundC0) hloadCount
  have hcastCount : castVal (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
      (SExpr.num 1 STy.int) STy.u32).ty STy.u32 (.int (count : Int)) =
      .ok (.int (count : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hcount32)
  let env1 : Env := Env.update env0 "count" (.int (count : Int))
  let env2 : Env := Env.update env1 "i" (.int ((0 : Nat) : Int))
  let env3 : Env := Env.update env2 "v" (.int ((0 : Nat) : Int))
  have henv3Cap : env3 "cap" = some (.int ((0 : Nat) : Int)) := by
    dsimp [env3, env2, env1]
    simp [Env.update, henvCap]
  have hcondCap : Sealean.C.Source.evalCond env3 m
      (.cmp SCmpOp.eq (.var "cap" STy.u32) (.num 0 STy.int)) = .ok true := by
    have h := w2_evalCond_cap_eq_zero (env := env3) (m := m) (cap := 0)
      henv3Cap (by decide)
    simpa using h
  have hcastZeroI : castVal (SExpr.num 0 STy.int).ty STy.u32 (.int ((0 : Nat) : Int)) =
      .ok (.int ((0 : Nat) : Int)) := by
    simpa [SExpr.ty] using w2_castVal_int_u32_zero
  have heZero : Sealean.C.Source.evalExpr env1 m (SExpr.num 0 STy.int) =
      .ok (.int ((0 : Nat) : Int)) := rfl
  have heZeroV : Sealean.C.Source.evalExpr env2 m (SExpr.num 0 STy.int) =
      .ok (.int ((0 : Nat) : Int)) := rfl
  let s1 : SState := ⟨env0, m, w2ShiftProg, STy.u32, w2PopDeclCount,
    .seq w2PopRestCountDecl k⟩
  let s2 : SState := ⟨env1, m, w2ShiftProg, STy.u32, w2PopRestCountDecl, k⟩
  let s3 : SState := ⟨env1, m, w2ShiftProg, STy.u32, w2PopDeclI,
    .seq w2PopRestIDecl k⟩
  let s4 : SState := ⟨env2, m, w2ShiftProg, STy.u32, w2PopRestIDecl, k⟩
  let s5 : SState := ⟨env2, m, w2ShiftProg, STy.u32, w2PopDeclV,
    .seq w2PopRestVDecl k⟩
  let s6 : SState := ⟨env3, m, w2ShiftProg, STy.u32, w2PopRestVDecl, k⟩
  let s7 : SState := ⟨env3, m, w2ShiftProg, STy.u32, w2PopIteCap,
    .seq w2PopRestCap k⟩
  let s8 : SState := ⟨env3, m, w2ShiftProg, STy.u32,
    SStmt.ret (some (SExpr.num 3 STy.int)), .seq w2PopRestCap k⟩
  have h1 : SStep ⟨env0, m, w2ShiftProg, STy.u32, shiftFifoPopBody, k⟩ (.step s1) := by
    rw [w2PopBody_decomp]
    unfold s1
    exact SStep.seqStep
  have h2 : SStep s1 (.step s2) := by
    unfold s1 s2 w2PopDeclCount
    exact SStep.declOk (he := heCount) (hc := hcastCount) SResume.seq
  have h3 : SStep s2 (.step s3) := by
    unfold s2 s3 w2PopRestCountDecl
    exact SStep.seqStep
  have h4 : SStep s3 (.step s4) := by
    unfold s3 s4 w2PopDeclI
    exact SStep.declOk (he := heZero) (hc := hcastZeroI) SResume.seq
  have h5 : SStep s4 (.step s5) := by
    unfold s4 s5 w2PopRestIDecl
    exact SStep.seqStep
  have h6 : SStep s5 (.step s6) := by
    unfold s5 s6 w2PopDeclV
    exact SStep.declOk (he := heZeroV) (hc := hcastZeroI) SResume.seq
  have h7 : SStep s6 (.step s7) := by
    unfold s6 s7 w2PopRestVDecl
    exact SStep.seqStep
  have h8 : SStep s7 (.step s8) := by
    unfold s7 s8 w2PopIteCap
    exact SStep.iteTrue hcondCap
  have hrun0 : SRunN ⟨env0, m, w2ShiftProg, STy.u32, shiftFifoPopBody, k⟩ 8
      (.step s8) :=
    SRunN.step h1 (SRunN.step h2 (SRunN.step h3 (SRunN.step h4
      (SRunN.step h5 (SRunN.step h6 (SRunN.step h7 (SRunN.step h8
        (SRunN.zero s8))))))))
  refine ⟨8, SExpr.num 3 STy.int, env3, .seq w2PopRestCap k, ?_, ?_, ?_, ?_⟩
  · simpa [env0, s8, shiftFifoPopFunc, shiftFifoPopBody, w2PopBody_decomp] using hrun0
  · exact w2_retPass_seq (w2_retPass_refl k)
  · rfl
  · simpa [SExpr.ty, shiftFifoPopFunc] using w2_castVal_int_u32_three

private theorem w2_castVal_ptr_self {t : STy} {b : Block} {o : Offset} :
    castVal (STy.ptr t) (STy.ptr t) (.ptr b o) = .ok (.ptr b o) := by
  simp [castVal, STy.target, Val.cast, Ty.isPointer]

private theorem w2_wrapper_body_run
    (f helper : SFunc) (helperName : String) (argExprs : List SExpr)
    (args vs : List Val) (m : Mem) (k : SCont) (v : Val) (m' : Mem)
    (hbody : f.body = SStmt.seq
      (SStmt.decl "r" STy.u32 (SExpr.num 0 STy.int))
      (SStmt.seq (SStmt.call helperName argExprs (some ("r", STy.u32)))
        (SStmt.ret (some (SExpr.var "r" STy.u32)))))
    (hret : f.ret = STy.u32)
    (hfn : w2ShiftProg.lookup helperName = some helper)
    (hhelperRet : helper.ret = STy.u32)
    (hargs : Sealean.C.Source.evalArgs
      (Env.update (Sealean.C.Source.bindParams f.params args) "r" (.int 0))
      m argExprs (helper.params.map (·.2)) = .ok vs)
    (hbr : BodyRun w2ShiftProg helper vs m
      (.frame (Env.update (Sealean.C.Source.bindParams f.params args) "r" (.int 0))
        (some ("r", STy.u32)) f.ret
        (.seq (SStmt.ret (some (SExpr.var "r" STy.u32))) k)) v m')
    (hcastDest : castVal helper.ret STy.u32 v = .ok v) :
    BodyRun w2ShiftProg f args m k v m' := by
  let env0 : Env := Sealean.C.Source.bindParams f.params args
  let env1 : Env := Env.update env0 "r" (.int 0)
  obtain ⟨n, e, env', kw, hrunHelper, hpass, he, hretCast⟩ := hbr
  obtain ⟨nCall, hrunCall⟩ := sStep_call_body_run_some
    (p := w2ShiftProg) (fname := helperName) (f := helper)
    (argsText := argExprs) (env := env1) (m := m) (retTy := f.ret)
    (x := "r") (t := STy.u32) (rest := SStmt.ret (some (SExpr.var "r" STy.u32)))
    (k := k) (vs := vs) (n := n) (e := e) (env' := env') (kw := kw)
    (v := v) (vRet := v) (v' := v) (m' := m') hfn hargs hrunHelper hpass
    he hretCast hcastDest
  let retStmt : SStmt := SStmt.ret (some (SExpr.var "r" STy.u32))
  let callStmt : SStmt := SStmt.call helperName argExprs (some ("r", STy.u32))
  let declStmt : SStmt := SStmt.decl "r" STy.u32 (SExpr.num 0 STy.int)
  let s0 : SState := ⟨env0, m, w2ShiftProg, f.ret, f.body, k⟩
  let s1 : SState := ⟨env0, m, w2ShiftProg, f.ret, declStmt,
    .seq (SStmt.seq callStmt retStmt) k⟩
  let s2 : SState := ⟨env1, m, w2ShiftProg, f.ret, SStmt.seq callStmt retStmt, k⟩
  let s3 : SState := ⟨env1, m, w2ShiftProg, f.ret, callStmt, .seq retStmt k⟩
  let sFinal : SState := ⟨Env.update env1 "r" v, m', w2ShiftProg, f.ret,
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

private theorem w2FifoInit_body_run_badCap
    (D : W2Placement) (m : Mem) (k : SCont)
    (hshape : w2Shape 0 D) (hvalid : D.toPlacement.Valid m) :
    BodyRun w2ShiftProg fifoInitFunc (w2InitArgs D 0) m k (.int 3) m := by
  let env1 : Env := Env.update
    (Sealean.C.Source.bindParams fifoInitFunc.params (w2InitArgs D 0)) "r" (.int 0)
  have henvCtrl : env1 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env1]
    simp [fifoInitFunc, w2InitParams, w2InitArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCap : env1 "cap" = some (.int ((0 : Nat) : Int)) := by
    dsimp [env1]
    simp [fifoInitFunc, w2InitParams, w2InitArgs, Sealean.C.Source.bindParams,
      Env.update]
  have hcastCap : castVal STy.u32 STy.u32 (.int (0 : Int)) =
      .ok (.int (0 : Int)) := by
    simpa using w2_castVal_u32_u32_range (by decide : (0 : Int) ≤ 0)
      (by decide : (0 : Int) < (2 : Int) ^ 32)
  have hargs : Sealean.C.Source.evalArgs env1 m
      [SExpr.var "ctrl" (STy.ptr STy.u32), SExpr.var "cap" STy.u32]
      (shiftFifoInitFunc.params.map (·.2)) =
      .ok [.ptr D.ctrl.block D.ctrl.off, .int ((0 : Nat) : Int)] := by
    simp [Sealean.C.Source.evalArgs, Sealean.C.Source.evalExpr, SExpr.ty, shiftFifoInitFunc,
      henvCtrl, henvCap, w2_castVal_ptr_self, hcastCap]
  have hcastDest : castVal shiftFifoInitFunc.ret STy.u32 (.int 3) = .ok (.int 3) := by
    exact w2_castVal_u32_u32_range (by decide) (by decide)
  exact w2_wrapper_body_run fifoInitFunc shiftFifoInitFunc "shift_fifo_init"
    [SExpr.var "ctrl" (STy.ptr STy.u32), SExpr.var "cap" STy.u32]
    (w2InitArgs D 0) [.ptr D.ctrl.block D.ctrl.off, .int ((0 : Nat) : Int)]
    m k (.int 3) m
    (by unfold fifoInitFunc fifoInitBody; rfl) rfl
    w2Shift_shift_init_lookup rfl hargs
    (shift_fifo_init_body_run_badCap D m
      (.frame env1 (some ("r", STy.u32)) fifoInitFunc.ret
        (.seq (SStmt.ret (some (SExpr.var "r" STy.u32))) k)) hshape hvalid)
    hcastDest

private theorem w2FifoInit_body_run_ok
    (D : W2Placement) (cap : Nat) (m : Mem) (k : SCont)
    (hWF : D.WellFormed cap) (hvalid : D.toPlacement.Valid m) :
    ∃ m' : Mem,
      BodyRun w2ShiftProg fifoInitFunc (w2InitArgs D cap) m k (.int 0) m' ∧
      shiftFifoRep D cap [] m' ∧ WithinFootprint m m' D.ctrl.footprint := by
  let env1 : Env := Env.update
    (Sealean.C.Source.bindParams fifoInitFunc.params (w2InitArgs D cap)) "r" (.int 0)
  have henvCtrl : env1 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env1]
    simp [fifoInitFunc, w2InitParams, w2InitArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCap : env1 "cap" = some (.int (cap : Int)) := by
    dsimp [env1]
    simp [fifoInitFunc, w2InitParams, w2InitArgs, Sealean.C.Source.bindParams,
      Env.update]
  have hcap32 : cap < 2 ^ 32 := w2_cap_lt_pow32_of_WF hWF
  have hcastCap : castVal STy.u32 STy.u32 (.int (cap : Int)) =
      .ok (.int (cap : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg cap)
      (by rw [w2_pow32_cast]; exact_mod_cast hcap32)
  have hargs : Sealean.C.Source.evalArgs env1 m
      [SExpr.var "ctrl" (STy.ptr STy.u32), SExpr.var "cap" STy.u32]
      (shiftFifoInitFunc.params.map (·.2)) =
      .ok [.ptr D.ctrl.block D.ctrl.off, .int (cap : Int)] := by
    simp [Sealean.C.Source.evalArgs, Sealean.C.Source.evalExpr, SExpr.ty, shiftFifoInitFunc,
      henvCtrl, henvCap, w2_castVal_ptr_self, hcastCap]
  have hcastDest : castVal shiftFifoInitFunc.ret STy.u32 (.int ((0 : Nat) : Int)) =
      .ok (.int ((0 : Nat) : Int)) := by
    simpa [shiftFifoInitFunc] using w2_castVal_u32_u32_range (by decide : (0 : Int) ≤ 0)
      (by decide : (0 : Int) < (2 : Int) ^ 32)
  obtain ⟨m', hBodyH, hrep', hfp'⟩ :=
    shift_fifo_init_body_run_ok D cap m
      (.frame env1 (some ("r", STy.u32)) fifoInitFunc.ret
        (.seq (SStmt.ret (some (SExpr.var "r" STy.u32))) k)) hWF hvalid
  refine ⟨m', ?_, hrep', hfp'⟩
  exact w2_wrapper_body_run fifoInitFunc shiftFifoInitFunc "shift_fifo_init"
    [SExpr.var "ctrl" (STy.ptr STy.u32), SExpr.var "cap" STy.u32]
    (w2InitArgs D cap) [.ptr D.ctrl.block D.ctrl.off, .int (cap : Int)]
    m k (.int 0) m'
    (by unfold fifoInitFunc fifoInitBody; rfl) rfl
    w2Shift_shift_init_lookup rfl hargs hBodyH hcastDest

private theorem w2FifoSize_body_run
    (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem) (k : SCont)
    (hrep : shiftFifoRep D cap q m) :
    BodyRun w2ShiftProg fifoSizeFunc (w2SizeArgs D) m k
      (.int (q.length : Int)) m := by
  let env1 : Env := Env.update
    (Sealean.C.Source.bindParams fifoSizeFunc.params (w2SizeArgs D)) "r" (.int 0)
  have henvCtrl : env1 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env1]
    simp [fifoSizeFunc, w2SizeParams, w2SizeArgs, Sealean.C.Source.bindParams,
      Env.update]
  have hq32 : q.length < 2 ^ 32 := w2_length_lt_pow32 hrep
  have hcastDest : castVal shiftFifoSizeFunc.ret STy.u32
      (.int (q.length : Int)) = .ok (.int (q.length : Int)) := by
    exact w2_castVal_u32_u32_range (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hq32)
  have hargs : Sealean.C.Source.evalArgs env1 m
      [SExpr.var "ctrl" (STy.ptr STy.u32)]
      (shiftFifoSizeFunc.params.map (·.2)) =
      .ok [.ptr D.ctrl.block D.ctrl.off] := by
    simp [Sealean.C.Source.evalArgs, Sealean.C.Source.evalExpr, SExpr.ty, shiftFifoSizeFunc,
      henvCtrl, w2_castVal_ptr_self]
  exact w2_wrapper_body_run fifoSizeFunc shiftFifoSizeFunc "shift_fifo_size"
    [SExpr.var "ctrl" (STy.ptr STy.u32)]
    (w2SizeArgs D) [.ptr D.ctrl.block D.ctrl.off] m k
    (.int (q.length : Int)) m
    (by unfold fifoSizeFunc fifoSizeBody; rfl) rfl
    w2Shift_shift_size_lookup rfl hargs
    (shift_fifo_size_body_run D cap q m
      (.frame env1 (some ("r", STy.u32)) fifoSizeFunc.ret
        (.seq (SStmt.ret (some (SExpr.var "r" STy.u32))) k)) hrep)
    hcastDest

private theorem w2FifoPush_body_run_ok
    (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem) (k : SCont) (w : Nat)
    (hrep : shiftFifoRep D cap q m) (hlt : q.length < cap) (hw : w < 2 ^ 32) :
    ∃ m' : Mem,
      BodyRun w2ShiftProg fifoPushFunc (w2PushArgs D cap w) m k (.int 0) m' ∧
      shiftFifoRep D cap (q ++ [w]) m' ∧
      WithinFootprint m m' (w2DataFootprint D) := by
  let env1 : Env := Env.update
    (Sealean.C.Source.bindParams fifoPushFunc.params (w2PushArgs D cap w)) "r" (.int 0)
  have henvSlots : env1 "slots" = some (.ptr D.slots.block D.slots.off) := by
    dsimp [env1]
    simp [fifoPushFunc, w2PushParams, w2PushArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCtrl : env1 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env1]
    simp [fifoPushFunc, w2PushParams, w2PushArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCap : env1 "cap" = some (.int (cap : Int)) := by
    dsimp [env1]
    simp [fifoPushFunc, w2PushParams, w2PushArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvV : env1 "v" = some (.int (w : Int)) := by
    dsimp [env1]
    simp [fifoPushFunc, w2PushParams, w2PushArgs, Sealean.C.Source.bindParams,
      Env.update]
  have hcap32 : cap < 2 ^ 32 := w2_cap_lt_pow32_of_WF hrep.1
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
      (shiftFifoPushFunc.params.map (·.2)) =
      .ok [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
        .int (cap : Int), .int (w : Int)] := by
    simp [Sealean.C.Source.evalArgs, Sealean.C.Source.evalExpr, SExpr.ty, shiftFifoPushFunc,
      henvSlots, henvCtrl, henvCap, henvV, w2_castVal_ptr_self, hcastCap, hcastW]
  have hcastDest : castVal shiftFifoPushFunc.ret STy.u32 (.int ((0 : Nat) : Int)) =
      .ok (.int ((0 : Nat) : Int)) := by
    simpa [shiftFifoPushFunc] using w2_castVal_u32_u32_range (by decide : (0 : Int) ≤ 0)
      (by decide : (0 : Int) < (2 : Int) ^ 32)
  obtain ⟨m', hBodyH, hrep', hfp'⟩ :=
    shift_fifo_push_body_run_ok D cap q m
      (.frame env1 (some ("r", STy.u32)) fifoPushFunc.ret
        (.seq (SStmt.ret (some (SExpr.var "r" STy.u32))) k)) w
      hrep hlt hw
  refine ⟨m', ?_, hrep', hfp'⟩
  exact w2_wrapper_body_run fifoPushFunc shiftFifoPushFunc "shift_fifo_push"
    [SExpr.var "slots" (STy.ptr STy.u32),
     SExpr.var "ctrl" (STy.ptr STy.u32),
     SExpr.var "cap" STy.u32, SExpr.var "v" STy.u32]
    (w2PushArgs D cap w)
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int (cap : Int), .int (w : Int)]
    m k (.int 0) m'
    (by unfold fifoPushFunc fifoPushBody; rfl) rfl
    w2Shift_shift_push_lookup rfl hargs hBodyH hcastDest

private theorem w2FifoPush_body_run_full
    (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem) (k : SCont) (w : Nat)
    (hrep : shiftFifoRep D cap q m) (hfull : cap ≤ q.length)
    (hw : w < 2 ^ 32) :
    BodyRun w2ShiftProg fifoPushFunc (w2PushArgs D cap w) m k (.int 1) m := by
  let env1 : Env := Env.update
    (Sealean.C.Source.bindParams fifoPushFunc.params (w2PushArgs D cap w)) "r" (.int 0)
  have henvSlots : env1 "slots" = some (.ptr D.slots.block D.slots.off) := by
    dsimp [env1]
    simp [fifoPushFunc, w2PushParams, w2PushArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCtrl : env1 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env1]
    simp [fifoPushFunc, w2PushParams, w2PushArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCap : env1 "cap" = some (.int (cap : Int)) := by
    dsimp [env1]
    simp [fifoPushFunc, w2PushParams, w2PushArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvV : env1 "v" = some (.int (w : Int)) := by
    dsimp [env1]
    simp [fifoPushFunc, w2PushParams, w2PushArgs, Sealean.C.Source.bindParams,
      Env.update]
  have hcap32 : cap < 2 ^ 32 := w2_cap_lt_pow32_of_WF hrep.1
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
      (shiftFifoPushFunc.params.map (·.2)) =
      .ok [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
        .int (cap : Int), .int (w : Int)] := by
    simp [Sealean.C.Source.evalArgs, Sealean.C.Source.evalExpr, SExpr.ty, shiftFifoPushFunc,
      henvSlots, henvCtrl, henvCap, henvV, w2_castVal_ptr_self, hcastCap, hcastW]
  have hcastDest : castVal shiftFifoPushFunc.ret STy.u32 (.int 1) = .ok (.int 1) :=
    w2_castVal_u32_u32_range (by decide) (by decide)
  exact w2_wrapper_body_run fifoPushFunc shiftFifoPushFunc "shift_fifo_push"
    [SExpr.var "slots" (STy.ptr STy.u32),
     SExpr.var "ctrl" (STy.ptr STy.u32),
     SExpr.var "cap" STy.u32, SExpr.var "v" STy.u32]
    (w2PushArgs D cap w)
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int (cap : Int), .int (w : Int)]
    m k (.int 1) m
    (by unfold fifoPushFunc fifoPushBody; rfl) rfl
    w2Shift_shift_push_lookup rfl hargs
    (shift_fifo_push_body_run_full D cap q m
      (.frame env1 (some ("r", STy.u32)) fifoPushFunc.ret
        (.seq (SStmt.ret (some (SExpr.var "r" STy.u32))) k)) w hrep hfull)
    hcastDest

private theorem w2FifoPush_body_run_badCap
    (D : W2Placement) (m : Mem) (k : SCont) (w : Nat)
    (hshape : w2Shape 0 D) (hvalid : D.toPlacement.Valid m)
    (hread : w2CtrlReadable D m) (hw : w < 2 ^ 32) :
    BodyRun w2ShiftProg fifoPushFunc (w2PushArgs D 0 w) m k (.int 3) m := by
  let env1 : Env := Env.update
    (Sealean.C.Source.bindParams fifoPushFunc.params (w2PushArgs D 0 w)) "r" (.int 0)
  have henvSlots : env1 "slots" = some (.ptr D.slots.block D.slots.off) := by
    dsimp [env1]
    simp [fifoPushFunc, w2PushParams, w2PushArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCtrl : env1 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env1]
    simp [fifoPushFunc, w2PushParams, w2PushArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCap : env1 "cap" = some (.int ((0 : Nat) : Int)) := by
    dsimp [env1]
    simp [fifoPushFunc, w2PushParams, w2PushArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvV : env1 "v" = some (.int (w : Int)) := by
    dsimp [env1]
    simp [fifoPushFunc, w2PushParams, w2PushArgs, Sealean.C.Source.bindParams,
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
      (shiftFifoPushFunc.params.map (·.2)) =
      .ok [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
        .int ((0 : Nat) : Int), .int (w : Int)] := by
    simp [Sealean.C.Source.evalArgs, Sealean.C.Source.evalExpr, SExpr.ty, shiftFifoPushFunc,
      henvSlots, henvCtrl, henvCap, henvV, w2_castVal_ptr_self, hcastCap, hcastW]
  have hcastDest : castVal shiftFifoPushFunc.ret STy.u32 (.int 3) = .ok (.int 3) :=
    w2_castVal_u32_u32_range (by decide) (by decide)
  exact w2_wrapper_body_run fifoPushFunc shiftFifoPushFunc "shift_fifo_push"
    [SExpr.var "slots" (STy.ptr STy.u32),
     SExpr.var "ctrl" (STy.ptr STy.u32),
     SExpr.var "cap" STy.u32, SExpr.var "v" STy.u32]
    (w2PushArgs D 0 w)
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int ((0 : Nat) : Int), .int (w : Int)]
    m k (.int 3) m
    (by unfold fifoPushFunc fifoPushBody; rfl) rfl
    w2Shift_shift_push_lookup rfl hargs
    (shift_fifo_push_body_run_badCap D m
      (.frame env1 (some ("r", STy.u32)) fifoPushFunc.ret
        (.seq (SStmt.ret (some (SExpr.var "r" STy.u32))) k)) w hshape hvalid
      hread hw)
    hcastDest

private theorem w2FifoPop_body_run_ok
    (D : W2Placement) (cap : Nat) (v : Nat) (restQ : List Nat)
    (m : Mem) (k : SCont) (hrep : shiftFifoRep D cap (v :: restQ) m) :
    ∃ m' : Mem,
      BodyRun w2ShiftProg fifoPopFunc (w2PopArgs D cap) m k (.int 0) m' ∧
      shiftFifoRep D cap restQ m' ∧ wordAt m' D.tmp = some v ∧
      WithinFootprint m m' ((w2DataFootprint D).union D.tmp.footprint) := by
  let env1 : Env := Env.update
    (Sealean.C.Source.bindParams fifoPopFunc.params (w2PopArgs D cap)) "r" (.int 0)
  have henvSlots : env1 "slots" = some (.ptr D.slots.block D.slots.off) := by
    dsimp [env1]
    simp [fifoPopFunc, w2PopParams, w2PopArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCtrl : env1 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env1]
    simp [fifoPopFunc, w2PopParams, w2PopArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCap : env1 "cap" = some (.int (cap : Int)) := by
    dsimp [env1]
    simp [fifoPopFunc, w2PopParams, w2PopArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvOut : env1 "out" = some (.ptr D.tmp.block D.tmp.off) := by
    dsimp [env1]
    simp [fifoPopFunc, w2PopParams, w2PopArgs, Sealean.C.Source.bindParams,
      Env.update]
  have hcap32 : cap < 2 ^ 32 := w2_cap_lt_pow32_of_WF hrep.1
  have hcastCap : castVal STy.u32 STy.u32 (.int (cap : Int)) =
      .ok (.int (cap : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg cap)
      (by rw [w2_pow32_cast]; exact_mod_cast hcap32)
  have hargs : Sealean.C.Source.evalArgs env1 m
      [SExpr.var "slots" (STy.ptr STy.u32),
       SExpr.var "ctrl" (STy.ptr STy.u32),
       SExpr.var "cap" STy.u32, SExpr.var "out" (STy.ptr STy.u32)]
      (shiftFifoPopFunc.params.map (·.2)) =
      .ok [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
        .int (cap : Int), .ptr D.tmp.block D.tmp.off] := by
    simp [Sealean.C.Source.evalArgs, Sealean.C.Source.evalExpr, SExpr.ty, shiftFifoPopFunc,
      henvSlots, henvCtrl, henvCap, henvOut, w2_castVal_ptr_self, hcastCap]
  have hcastDest : castVal shiftFifoPopFunc.ret STy.u32 (.int 0) = .ok (.int 0) :=
    w2_castVal_u32_u32_range (by decide) (by decide)
  obtain ⟨m', hBodyH, hrep', hword', hfp'⟩ :=
    shift_fifo_pop_body_run_ok D cap v restQ m
      (.frame env1 (some ("r", STy.u32)) fifoPopFunc.ret
        (.seq (SStmt.ret (some (SExpr.var "r" STy.u32))) k)) hrep
  refine ⟨m', ?_, hrep', hword', hfp'⟩
  exact w2_wrapper_body_run fifoPopFunc shiftFifoPopFunc "shift_fifo_pop"
    [SExpr.var "slots" (STy.ptr STy.u32),
     SExpr.var "ctrl" (STy.ptr STy.u32),
     SExpr.var "cap" STy.u32, SExpr.var "out" (STy.ptr STy.u32)]
    (w2PopArgs D cap)
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int (cap : Int), .ptr D.tmp.block D.tmp.off]
    m k (.int 0) m'
    (by unfold fifoPopFunc fifoPopBody; rfl) rfl
    w2Shift_shift_pop_lookup rfl hargs hBodyH hcastDest

private theorem w2FifoPop_body_run_empty
    (D : W2Placement) (cap : Nat) (m : Mem) (k : SCont)
    (hrep : shiftFifoRep D cap [] m) :
    BodyRun w2ShiftProg fifoPopFunc (w2PopArgs D cap) m k (.int 2) m := by
  let env1 : Env := Env.update
    (Sealean.C.Source.bindParams fifoPopFunc.params (w2PopArgs D cap)) "r" (.int 0)
  have henvSlots : env1 "slots" = some (.ptr D.slots.block D.slots.off) := by
    dsimp [env1]
    simp [fifoPopFunc, w2PopParams, w2PopArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCtrl : env1 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env1]
    simp [fifoPopFunc, w2PopParams, w2PopArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCap : env1 "cap" = some (.int (cap : Int)) := by
    dsimp [env1]
    simp [fifoPopFunc, w2PopParams, w2PopArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvOut : env1 "out" = some (.ptr D.tmp.block D.tmp.off) := by
    dsimp [env1]
    simp [fifoPopFunc, w2PopParams, w2PopArgs, Sealean.C.Source.bindParams,
      Env.update]
  have hcap32 : cap < 2 ^ 32 := w2_cap_lt_pow32_of_WF hrep.1
  have hcastCap : castVal STy.u32 STy.u32 (.int (cap : Int)) =
      .ok (.int (cap : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg cap)
      (by rw [w2_pow32_cast]; exact_mod_cast hcap32)
  have hargs : Sealean.C.Source.evalArgs env1 m
      [SExpr.var "slots" (STy.ptr STy.u32),
       SExpr.var "ctrl" (STy.ptr STy.u32),
       SExpr.var "cap" STy.u32, SExpr.var "out" (STy.ptr STy.u32)]
      (shiftFifoPopFunc.params.map (·.2)) =
      .ok [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
        .int (cap : Int), .ptr D.tmp.block D.tmp.off] := by
    simp [Sealean.C.Source.evalArgs, Sealean.C.Source.evalExpr, SExpr.ty, shiftFifoPopFunc,
      henvSlots, henvCtrl, henvCap, henvOut, w2_castVal_ptr_self, hcastCap]
  have hcastDest : castVal shiftFifoPopFunc.ret STy.u32 (.int 2) = .ok (.int 2) :=
    w2_castVal_u32_u32_range (by decide) (by decide)
  exact w2_wrapper_body_run fifoPopFunc shiftFifoPopFunc "shift_fifo_pop"
    [SExpr.var "slots" (STy.ptr STy.u32),
     SExpr.var "ctrl" (STy.ptr STy.u32),
     SExpr.var "cap" STy.u32, SExpr.var "out" (STy.ptr STy.u32)]
    (w2PopArgs D cap)
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int (cap : Int), .ptr D.tmp.block D.tmp.off]
    m k (.int 2) m
    (by unfold fifoPopFunc fifoPopBody; rfl) rfl
    w2Shift_shift_pop_lookup rfl hargs
    (shift_fifo_pop_body_run_empty D cap m
      (.frame env1 (some ("r", STy.u32)) fifoPopFunc.ret
        (.seq (SStmt.ret (some (SExpr.var "r" STy.u32))) k)) hrep)
    hcastDest

private theorem w2FifoPop_body_run_badCap
    (D : W2Placement) (m : Mem) (k : SCont)
    (hshape : w2Shape 0 D) (hvalid : D.toPlacement.Valid m)
    (hread : w2CtrlReadable D m) :
    BodyRun w2ShiftProg fifoPopFunc (w2PopArgs D 0) m k (.int 3) m := by
  let env1 : Env := Env.update
    (Sealean.C.Source.bindParams fifoPopFunc.params (w2PopArgs D 0)) "r" (.int 0)
  have henvSlots : env1 "slots" = some (.ptr D.slots.block D.slots.off) := by
    dsimp [env1]
    simp [fifoPopFunc, w2PopParams, w2PopArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCtrl : env1 "ctrl" = some (.ptr D.ctrl.block D.ctrl.off) := by
    dsimp [env1]
    simp [fifoPopFunc, w2PopParams, w2PopArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvCap : env1 "cap" = some (.int ((0 : Nat) : Int)) := by
    dsimp [env1]
    simp [fifoPopFunc, w2PopParams, w2PopArgs, Sealean.C.Source.bindParams,
      Env.update]
  have henvOut : env1 "out" = some (.ptr D.tmp.block D.tmp.off) := by
    dsimp [env1]
    simp [fifoPopFunc, w2PopParams, w2PopArgs, Sealean.C.Source.bindParams,
      Env.update]
  have hcastCap : castVal STy.u32 STy.u32 (.int (0 : Int)) =
      .ok (.int (0 : Int)) := by
    simpa using w2_castVal_u32_u32_range (by decide : (0 : Int) ≤ 0)
      (by decide : (0 : Int) < (2 : Int) ^ 32)
  have hargs : Sealean.C.Source.evalArgs env1 m
      [SExpr.var "slots" (STy.ptr STy.u32),
       SExpr.var "ctrl" (STy.ptr STy.u32),
       SExpr.var "cap" STy.u32, SExpr.var "out" (STy.ptr STy.u32)]
      (shiftFifoPopFunc.params.map (·.2)) =
      .ok [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
        .int ((0 : Nat) : Int), .ptr D.tmp.block D.tmp.off] := by
    simp [Sealean.C.Source.evalArgs, Sealean.C.Source.evalExpr, SExpr.ty, shiftFifoPopFunc,
      henvSlots, henvCtrl, henvCap, henvOut, w2_castVal_ptr_self, hcastCap]
  have hcastDest : castVal shiftFifoPopFunc.ret STy.u32 (.int 3) = .ok (.int 3) :=
    w2_castVal_u32_u32_range (by decide) (by decide)
  exact w2_wrapper_body_run fifoPopFunc shiftFifoPopFunc "shift_fifo_pop"
    [SExpr.var "slots" (STy.ptr STy.u32),
     SExpr.var "ctrl" (STy.ptr STy.u32),
     SExpr.var "cap" STy.u32, SExpr.var "out" (STy.ptr STy.u32)]
    (w2PopArgs D 0)
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int ((0 : Nat) : Int), .ptr D.tmp.block D.tmp.off]
    m k (.int 3) m
    (by unfold fifoPopFunc fifoPopBody; rfl) rfl
    w2Shift_shift_pop_lookup rfl hargs
    (shift_fifo_pop_body_run_badCap D m
      (.frame env1 (some ("r", STy.u32)) fifoPopFunc.ret
        (.seq (SStmt.ret (some (SExpr.var "r" STy.u32))) k)) hshape hvalid
      hread)
    hcastDest

private theorem w2_fifo_call_result
    (fname : String) (f : SFunc) (argsText : List SExpr) (argVals : List Val)
    (dest : VarName) (env : Env) (m m' : Mem) (retTy : STy) (rest : SStmt)
    (k : SCont) (v : Val)
    (hfn : w2ShiftProg.lookup fname = some f)
    (hargs : Sealean.C.Source.evalArgs env m argsText
      (f.params.map (·.2)) = .ok argVals)
    (hbody : BodyRun w2ShiftProg f argVals m
      (.frame env (some (dest, STy.u32)) retTy (.seq rest k)) v m')
    (hcastDest : castVal f.ret STy.u32 v = .ok v) :
    FifoCallResult w2ShiftProg fname argsText dest env m retTy rest k v m' := by
  obtain ⟨n, e, env', kw, hrun, hpass, he, hretCast⟩ := hbody
  obtain ⟨n', hrun'⟩ := sStep_call_body_run_some
    (p := w2ShiftProg) (fname := fname) (f := f) (argsText := argsText)
    (env := env) (m := m) (retTy := retTy) (x := dest) (t := STy.u32)
    (rest := rest) (k := k) (vs := argVals) (n := n) (e := e)
    (env' := env') (kw := kw) (v := v) (vRet := v) (v' := v) (m' := m')
    hfn hargs hrun hpass he hretCast hcastDest
  exact ⟨n', hrun'⟩

/-! ## Wrapper call effects and operation interfaces -/

theorem w2Shift_fifo_size_call
    (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem)
    (env : Env) (retTy : STy) (rest : SStmt) (k : SCont)
    (hrep : shiftFifoRep D cap q m)
    (hctrl : env "dst_ctrl" = some (.ptr D.ctrl.block D.ctrl.off))
    (hcap : env "dst_cap" = some (.int (cap : Int))) :
    FifoCallResult w2ShiftProg "fifo_size"
      [SExpr.var "dst_ctrl" (STy.ptr STy.u32)]
      "sz" env m retTy rest k (.int (q.length : Int)) m := by
  have hargs : Sealean.C.Source.evalArgs env m
      [SExpr.var "dst_ctrl" (STy.ptr STy.u32)]
      (fifoSizeFunc.params.map (·.2)) =
      .ok [.ptr D.ctrl.block D.ctrl.off] := by
    simp [Sealean.C.Source.evalArgs, Sealean.C.Source.evalExpr, SExpr.ty, fifoSizeFunc,
      w2SizeParams, hctrl, w2_castVal_ptr_self]
  have hq32 : q.length < 2 ^ 32 := w2_length_lt_pow32 hrep
  have hcastDest : castVal fifoSizeFunc.ret STy.u32 (.int (q.length : Int)) =
      .ok (.int (q.length : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg _)
      (by rw [w2_pow32_cast]; exact_mod_cast hq32)
  exact w2_fifo_call_result "fifo_size" fifoSizeFunc
    [SExpr.var "dst_ctrl" (STy.ptr STy.u32)] [.ptr D.ctrl.block D.ctrl.off]
    "sz" env m m retTy rest k (.int (q.length : Int))
    w2Shift_fifo_size_lookup hargs
    (w2FifoSize_body_run D cap q m
      (.frame env (some ("sz", STy.u32)) retTy (.seq rest k)) hrep)
    hcastDest

private theorem w2PushCallArgs_eval
    (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem) (env : Env) (w : Nat)
    (hrep : shiftFifoRep D cap q m)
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
      (fifoPushFunc.params.map (·.2)) =
      .ok [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
        .int (cap : Int), .int (w : Int)] := by
  have hshape : w2Shape cap D := hrep.1.2.2
  have hvalid : D.toPlacement.Valid m := hrep.2.1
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
  have hcap32 : cap < 2 ^ 32 := w2_cap_lt_pow32_of_WF hrep.1
  have hcastCap : castVal STy.u32 STy.u32 (.int (cap : Int)) =
      .ok (.int (cap : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg cap)
      (by rw [w2_pow32_cast]; exact_mod_cast hcap32)
  have hcastTmp : castVal STy.u32 STy.u32 (.int (w : Int)) =
      .ok (.int (w : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg w)
      (by rw [w2_pow32_cast]; exact_mod_cast hw)
  simp [Sealean.C.Source.evalArgs, SExpr.ty, fifoPushFunc,
    w2PushParams, w2_evalExpr_var (ty := STy.ptr STy.u32) hslots,
    w2_evalExpr_var (ty := STy.ptr STy.u32) hctrl,
    w2_evalExpr_var (ty := STy.u32) hcap,
    w2_evalExpr_var (ty := STy.ptr STy.u32) htmp,
    heTmp, w2_castVal_ptr_self, hcastCap, hcastTmp]

theorem w2Shift_fifo_push_call_ok
    (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem)
    (env : Env) (retTy : STy) (rest : SStmt) (k : SCont) (w : Nat)
    (hrep : shiftFifoRep D cap q m)
    (hslots : env "dst_slots" = some (.ptr D.slots.block D.slots.off))
    (hctrl : env "dst_ctrl" = some (.ptr D.ctrl.block D.ctrl.off))
    (hcap : env "dst_cap" = some (.int (cap : Int)))
    (htmp : env "tmp" = some (.ptr D.tmp.block D.tmp.off))
    (hlt : q.length < cap)
    (hword : wordAt m D.tmp = some w) (hw : w < 2 ^ 32) :
    ∃ m' : Mem,
      FifoCallResult w2ShiftProg "fifo_push"
        [SExpr.var "dst_slots" (STy.ptr STy.u32),
         SExpr.var "dst_ctrl" (STy.ptr STy.u32),
         SExpr.var "dst_cap" STy.u32,
         SExpr.index (SExpr.var "tmp" (STy.ptr STy.u32))
           (SExpr.num 0 STy.int) STy.u32]
        "st" env m retTy rest k (.int 0) m' ∧
      shiftFifoRep D cap (q ++ [w]) m' ∧
      WithinFootprint m m' (w2DataFootprint D) := by
  have hargs := w2PushCallArgs_eval D cap q m env w hrep hslots hctrl hcap htmp
    hword hw
  have hcastDest : castVal fifoPushFunc.ret STy.u32 (.int 0) = .ok (.int 0) :=
    w2_castVal_u32_u32_range (by decide) (by decide)
  obtain ⟨m', hBody, hrep', hfp'⟩ :=
    w2FifoPush_body_run_ok D cap q m
      (.frame env (some ("st", STy.u32)) retTy (.seq rest k)) w hrep hlt hw
  exact ⟨m',
    w2_fifo_call_result "fifo_push" fifoPushFunc
      [SExpr.var "dst_slots" (STy.ptr STy.u32),
       SExpr.var "dst_ctrl" (STy.ptr STy.u32),
       SExpr.var "dst_cap" STy.u32,
       SExpr.index (SExpr.var "tmp" (STy.ptr STy.u32))
         (SExpr.num 0 STy.int) STy.u32]
      [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
       .int (cap : Int), .int (w : Int)]
      "st" env m m' retTy rest k (.int 0)
      w2Shift_fifo_push_lookup hargs hBody hcastDest,
    hrep', hfp'⟩

theorem w2Shift_fifo_push_call_full
    (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem)
    (env : Env) (retTy : STy) (rest : SStmt) (k : SCont) (w : Nat)
    (hrep : shiftFifoRep D cap q m)
    (hslots : env "dst_slots" = some (.ptr D.slots.block D.slots.off))
    (hctrl : env "dst_ctrl" = some (.ptr D.ctrl.block D.ctrl.off))
    (hcap : env "dst_cap" = some (.int (cap : Int)))
    (htmp : env "tmp" = some (.ptr D.tmp.block D.tmp.off))
    (hfull : cap ≤ q.length)
    (hword : wordAt m D.tmp = some w) (hw : w < 2 ^ 32) :
    FifoCallResult w2ShiftProg "fifo_push"
      [SExpr.var "dst_slots" (STy.ptr STy.u32),
       SExpr.var "dst_ctrl" (STy.ptr STy.u32),
       SExpr.var "dst_cap" STy.u32,
       SExpr.index (SExpr.var "tmp" (STy.ptr STy.u32))
         (SExpr.num 0 STy.int) STy.u32]
      "st" env m retTy rest k (.int 1) m := by
  have hargs := w2PushCallArgs_eval D cap q m env w hrep hslots hctrl hcap htmp
    hword hw
  have hcastDest : castVal fifoPushFunc.ret STy.u32 (.int 1) = .ok (.int 1) :=
    w2_castVal_u32_u32_range (by decide) (by decide)
  exact w2_fifo_call_result "fifo_push" fifoPushFunc
    [SExpr.var "dst_slots" (STy.ptr STy.u32),
     SExpr.var "dst_ctrl" (STy.ptr STy.u32),
     SExpr.var "dst_cap" STy.u32,
     SExpr.index (SExpr.var "tmp" (STy.ptr STy.u32))
       (SExpr.num 0 STy.int) STy.u32]
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int (cap : Int), .int (w : Int)]
    "st" env m m retTy rest k (.int 1)
    w2Shift_fifo_push_lookup hargs
    (w2FifoPush_body_run_full D cap q m
      (.frame env (some ("st", STy.u32)) retTy (.seq rest k)) w hrep hfull hw)
    hcastDest

private theorem w2PopCallArgs_eval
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
      (fifoPopFunc.params.map (·.2)) =
      .ok [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
        .int (cap : Int), .ptr D.tmp.block D.tmp.off] := by
  have hcastCap : castVal STy.u32 STy.u32 (.int (cap : Int)) =
      .ok (.int (cap : Int)) :=
    w2_castVal_u32_u32_range (Int.natCast_nonneg cap)
      (by rw [w2_pow32_cast]; exact_mod_cast hrepCap)
  simp [Sealean.C.Source.evalArgs, Sealean.C.Source.evalExpr, SExpr.ty, fifoPopFunc,
    w2PopParams, hslots, hctrl, hcap, htmp, w2_castVal_ptr_self, hcastCap]

theorem w2Shift_fifo_pop_call_ok
    (D : W2Placement) (cap : Nat) (v : Nat) (restQ : List Nat)
    (m : Mem) (env : Env) (retTy : STy) (rest : SStmt) (k : SCont)
    (hrep : shiftFifoRep D cap (v :: restQ) m)
    (hslots : env "src_slots" = some (.ptr D.slots.block D.slots.off))
    (hctrl : env "src_ctrl" = some (.ptr D.ctrl.block D.ctrl.off))
    (hcap : env "src_cap" = some (.int (cap : Int)))
    (htmp : env "tmp" = some (.ptr D.tmp.block D.tmp.off)) :
    ∃ m' : Mem,
      FifoCallResult w2ShiftProg "fifo_pop"
        [SExpr.var "src_slots" (STy.ptr STy.u32),
         SExpr.var "src_ctrl" (STy.ptr STy.u32),
         SExpr.var "src_cap" STy.u32,
         SExpr.var "tmp" (STy.ptr STy.u32)]
        "st" env m retTy rest k (.int 0) m' ∧
      shiftFifoRep D cap restQ m' ∧ wordAt m' D.tmp = some v ∧
      v < 2 ^ 32 ∧
      WithinFootprint m m' ((w2DataFootprint D).union D.tmp.footprint) := by
  have hcap32 : cap < 2 ^ 32 := w2_cap_lt_pow32_of_WF hrep.1
  have hargs := w2PopCallArgs_eval D cap m env hcap32 hslots hctrl hcap htmp
  have hv32 : v < 2 ^ 32 := shiftFifoRep_bounded hrep v (by simp)
  have hcastDest : castVal fifoPopFunc.ret STy.u32 (.int 0) = .ok (.int 0) :=
    w2_castVal_u32_u32_range (by decide) (by decide)
  obtain ⟨m', hBody, hrep', hword', hfp'⟩ :=
    w2FifoPop_body_run_ok D cap v restQ m
      (.frame env (some ("st", STy.u32)) retTy (.seq rest k)) hrep
  exact ⟨m',
    w2_fifo_call_result "fifo_pop" fifoPopFunc
      [SExpr.var "src_slots" (STy.ptr STy.u32),
       SExpr.var "src_ctrl" (STy.ptr STy.u32),
       SExpr.var "src_cap" STy.u32,
       SExpr.var "tmp" (STy.ptr STy.u32)]
      [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
       .int (cap : Int), .ptr D.tmp.block D.tmp.off]
      "st" env m m' retTy rest k (.int 0)
      w2Shift_fifo_pop_lookup hargs hBody hcastDest,
    hrep', hword', hv32, hfp'⟩

theorem w2Shift_fifo_pop_call_empty
    (D : W2Placement) (cap : Nat) (m : Mem) (env : Env)
    (retTy : STy) (rest : SStmt) (k : SCont)
    (hrep : shiftFifoRep D cap [] m)
    (hslots : env "src_slots" = some (.ptr D.slots.block D.slots.off))
    (hctrl : env "src_ctrl" = some (.ptr D.ctrl.block D.ctrl.off))
    (hcap : env "src_cap" = some (.int (cap : Int)))
    (htmp : env "tmp" = some (.ptr D.tmp.block D.tmp.off)) :
    FifoCallResult w2ShiftProg "fifo_pop"
      [SExpr.var "src_slots" (STy.ptr STy.u32),
       SExpr.var "src_ctrl" (STy.ptr STy.u32),
       SExpr.var "src_cap" STy.u32,
       SExpr.var "tmp" (STy.ptr STy.u32)]
      "st" env m retTy rest k (.int 2) m := by
  have hcap32 : cap < 2 ^ 32 := w2_cap_lt_pow32_of_WF hrep.1
  have hargs := w2PopCallArgs_eval D cap m env hcap32 hslots hctrl hcap htmp
  have hcastDest : castVal fifoPopFunc.ret STy.u32 (.int 2) = .ok (.int 2) :=
    w2_castVal_u32_u32_range (by decide) (by decide)
  exact w2_fifo_call_result "fifo_pop" fifoPopFunc
    [SExpr.var "src_slots" (STy.ptr STy.u32),
     SExpr.var "src_ctrl" (STy.ptr STy.u32),
     SExpr.var "src_cap" STy.u32,
     SExpr.var "tmp" (STy.ptr STy.u32)]
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int (cap : Int), .ptr D.tmp.block D.tmp.off]
    "st" env m m retTy rest k (.int 2)
    w2Shift_fifo_pop_lookup hargs
    (w2FifoPop_body_run_empty D cap m
      (.frame env (some ("st", STy.u32)) retTy (.seq rest k)) hrep)
    hcastDest

set_option linter.defProp false in
def w2Shift_fifo_source_ops : FifoSourceOps w2ShiftProg w2ShiftFifoRep :=
  { pop_ok_call := w2Shift_fifo_pop_call_ok
    pop_empty_call := w2Shift_fifo_pop_call_empty }

set_option linter.defProp false in
def w2Shift_fifo_dest_ops : FifoDestOps w2ShiftProg w2ShiftFifoRep :=
  { size_call := w2Shift_fifo_size_call
    push_ok_call := w2Shift_fifo_push_call_ok
    push_full_call := w2Shift_fifo_push_call_full }

def w2Shift_fifo_client_interface : FifoClientInterface w2ShiftProg :=
  { srcRep := w2ShiftFifoRep, dstRep := w2ShiftFifoRep,
    sourceOps := w2Shift_fifo_source_ops, destOps := w2Shift_fifo_dest_ops }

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
      ∃ f : SFunc, w2ShiftProg.lookup entry = some f ∧
        ∃ v : Val, ∃ m' : Mem,
          SHaltsTo (initState f w2ShiftProg args m) (.ret v m') ∧
          c.post args m v m' ∧
          WithinFootprint m m' c.footprint) :
    Compare.Verified w2ShiftProg entry c := by
  have hS : c.Satisfies [] w2ShiftProg entry := by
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
  have hframe : ContractFrame w2ShiftProg entry c := by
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

theorem w2Shift_fifo_init_verified (D : W2Placement) (cap : Nat) :
    Compare.Verified w2ShiftProg "fifo_init" (fifoInitContract w2ShiftFifoRep D cap) := by
  refine w2_verified_of_run (entry := "fifo_init")
    (c := fifoInitContract w2ShiftFifoRep D cap) rfl rfl ?_
  intro args m hpre
  rcases hpre with ⟨hargs, hshape, hvalid, hcapcase⟩
  subst args
  rcases hcapcase with hcapEq | hWF
  · subst cap
    have hBody := w2FifoInit_body_run_badCap D m .stop hshape hvalid
    refine ⟨fifoInitFunc, w2Shift_fifo_init_lookup, .int 3, m,
      bodyRun_halts hBody, ?_, WithinFootprint.refl m _⟩
    dsimp only [fifoInitContract]
    exact ⟨rfl, hshape, hvalid, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · have hcap0 : cap ≠ 0 := Nat.ne_of_gt hWF.1
    obtain ⟨m', hBody, hrep', hfp'⟩ :=
      w2FifoInit_body_run_ok D cap m .stop hWF hvalid
    refine ⟨fifoInitFunc, w2Shift_fifo_init_lookup, .int 0, m',
      bodyRun_halts hBody, ?_, hfp'⟩
    dsimp only [fifoInitContract]
    refine ⟨rfl, hshape, hvalid, Or.inr ⟨hcap0, hWF.2.1, rfl, ?_, hfp'⟩⟩
    simpa [w2ShiftFifoRep] using hrep'

theorem w2Shift_fifo_size_verified (D : W2Placement) (cap : Nat) :
    Compare.Verified w2ShiftProg "fifo_size" (fifoSizeContract w2ShiftFifoRep D cap) := by
  refine w2_verified_of_run (entry := "fifo_size")
    (c := fifoSizeContract w2ShiftFifoRep D cap) rfl rfl ?_
  intro args m hpre
  rcases hpre with ⟨hargs, q, hrep⟩
  subst args
  have hrepS : shiftFifoRep D cap q m := by
    simpa [w2ShiftFifoRep] using hrep
  have hBody := w2FifoSize_body_run D cap q m .stop hrepS
  refine ⟨fifoSizeFunc, w2Shift_fifo_size_lookup,
    .int (q.length : Int), m, bodyRun_halts hBody, ?_, WithinFootprint.refl m _⟩
  dsimp only [fifoSizeContract]
  exact ⟨rfl, q, hrep, rfl, rfl⟩

theorem w2Shift_fifo_push_verified (D : W2Placement) (cap val : Nat) :
    Compare.Verified w2ShiftProg "fifo_push"
      (fifoPushContract w2ShiftFifoRep D cap val) := by
  refine w2_verified_of_run (entry := "fifo_push")
    (c := fifoPushContract w2ShiftFifoRep D cap val) rfl rfl ?_
  intro args m hpre
  rcases hpre with ⟨hargs, hval0, hval32, hshape, hvalid, hread, hcapcase⟩
  subst args
  rcases hcapcase with hcapEq | hqrep
  · subst cap
    have hBody := w2FifoPush_body_run_badCap D m .stop val
      hshape hvalid hread hval32
    refine ⟨fifoPushFunc, w2Shift_fifo_push_lookup, .int 3, m,
      bodyRun_halts hBody, ?_, WithinFootprint.refl m _⟩
    dsimp only [fifoPushContract]
    exact ⟨hshape, hvalid, hread, hval0, hval32, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · obtain ⟨q, hrep⟩ := hqrep
    have hrepS : shiftFifoRep D cap q m := by
      simpa [w2ShiftFifoRep] using hrep
    have hcap0 : cap ≠ 0 := Nat.ne_of_gt hrepS.1.1
    by_cases hlt : q.length < cap
    · obtain ⟨m', hBody, hrep', hfp'⟩ :=
        w2FifoPush_body_run_ok D cap q m .stop val hrepS hlt hval32
      refine ⟨fifoPushFunc, w2Shift_fifo_push_lookup, .int 0, m',
        bodyRun_halts hBody, ?_, hfp'⟩
      dsimp only [fifoPushContract]
      refine ⟨hshape, hvalid, hread, hval0, hval32,
        Or.inr ⟨hcap0, q, hrep, ?_⟩⟩
      rw [fifoPush_ok (cap := cap) (q := q) (v := val) hcap0 hlt]
      refine ⟨rfl, ?_, hfp', ?_⟩
      · simpa [w2ShiftFifoRep] using hrep'
      · intro hfail
        rcases hfail with hfull | hbad
        · cases hfull
        · cases hbad
    · have hfull : cap ≤ q.length := by omega
      have hBody := w2FifoPush_body_run_full D cap q m .stop val
        hrepS hfull hval32
      refine ⟨fifoPushFunc, w2Shift_fifo_push_lookup, .int 1, m,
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

theorem w2Shift_fifo_pop_verified (D : W2Placement) (cap : Nat) :
    Compare.Verified w2ShiftProg "fifo_pop" (fifoPopContract w2ShiftFifoRep D cap) := by
  refine w2_verified_of_run (entry := "fifo_pop")
    (c := fifoPopContract w2ShiftFifoRep D cap) rfl rfl ?_
  intro args m hpre
  rcases hpre with ⟨hargs, hshape, hvalid, hread, hcapcase⟩
  subst args
  rcases hcapcase with hcapEq | hqrep
  · subst cap
    have hBody := w2FifoPop_body_run_badCap D m .stop hshape hvalid hread
    refine ⟨fifoPopFunc, w2Shift_fifo_pop_lookup, .int 3, m,
      bodyRun_halts hBody, ?_, WithinFootprint.refl m _⟩
    dsimp only [fifoPopContract]
    exact ⟨hshape, hvalid, hread, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · obtain ⟨q, hrep⟩ := hqrep
    have hrepS : shiftFifoRep D cap q m := by
      simpa [w2ShiftFifoRep] using hrep
    have hcap0 : cap ≠ 0 := Nat.ne_of_gt hrepS.1.1
    cases q with
    | nil =>
      have hBody := w2FifoPop_body_run_empty D cap m .stop hrepS
      refine ⟨fifoPopFunc, w2Shift_fifo_pop_lookup, .int 2, m,
        bodyRun_halts hBody, ?_, WithinFootprint.refl m _⟩
      dsimp only [fifoPopContract]
      refine ⟨hshape, hvalid, hread, Or.inr ⟨hcap0, [], hrep, ?_⟩⟩
      rw [fifoPop_empty (cap := cap) hcap0]
      exact ⟨rfl, rfl, rfl⟩
    | cons v restQ =>
      obtain ⟨m', hBody, hrep', hword', hfp'⟩ :=
        w2FifoPop_body_run_ok D cap v restQ m .stop hrepS
      refine ⟨fifoPopFunc, w2Shift_fifo_pop_lookup, .int 0, m',
        bodyRun_halts hBody, ?_, hfp'⟩
      dsimp only [fifoPopContract]
      refine ⟨hshape, hvalid, hread,
        Or.inr ⟨hcap0, v :: restQ, hrep, ?_⟩⟩
      rw [fifoPop_ok (cap := cap) (v := v) (rest := restQ) hcap0]
      refine ⟨rfl, ?_, hword', hfp'⟩
      simpa [w2ShiftFifoRep] using hrep'

private def w2WordBytes (x : Nat) : List MemVal :=
  Chunk.encode .u32 (.int (x : Int))

private def w2ShiftSlotsAlloc (q : List Nat) : Alloc :=
  { size := 12
    data := fun j =>
      (w2WordBytes (q.getD (j / 4) 0)).getD (j % 4) .undef
    writable := fun _ => true }

private def w2ShiftCtrlAlloc (q : List Nat) : Alloc :=
  { size := 8
    data := fun j =>
      if j < 4 then (w2WordBytes 0).getD j .undef
      else (w2WordBytes q.length).getD (j - 4) .undef
    writable := fun _ => true }

private def w2ZeroAlloc (size : Nat) : Alloc :=
  { size := size
    data := fun j => (w2WordBytes 0).getD (j % 4) .undef
    writable := fun _ => true }

def shiftWitnessMem (q : List Nat) : Mem :=
  { blocks := fun b =>
      if b = 1 then some (w2ShiftSlotsAlloc q)
      else if b = 2 then some (w2ShiftCtrlAlloc q)
      else if b = 3 then some (w2ZeroAlloc 4)
      else none
    next := 4 }

def w2BadCapPlacement : W2Placement :=
  { slots := ⟨1, 0, 0⟩, ctrl := ⟨2, 0, 8⟩, tmp := ⟨3, 0, 4⟩ }

def w2BadCapMem : Mem :=
  { blocks := fun b =>
      if b = 1 then some (w2ZeroAlloc 0)
      else if b = 2 then some (w2ZeroAlloc 8)
      else if b = 3 then some (w2ZeroAlloc 4)
      else none
    next := 4 }

private theorem w2_disjoint_by_blocks {b1 b2 o1 l1 o2 l2 : Nat} (h : b1 ≠ b2) :
    (⟨b1, o1, l1⟩ : Region).Disjoint ⟨b2, o2, l2⟩ := by
  intro l hl hs
  unfold Region.footprint at hl hs
  dsimp only at hl hs
  rw [Footprint.mem_range_iff] at hl hs
  exact h (hl.1.symm.trans hs.1)

private theorem w2_load_zeroAlloc {m : Mem} {b : Block} {size : Nat}
    (hblk : m.blocks b = some (w2ZeroAlloc size))
    {o : Offset} (hbound : o + 4 ≤ size) (hal : o % 4 = 0) :
    m.load .u32 b o = .ok (.int 0) := by
  have hdata : ∀ i, i < 4 → (w2ZeroAlloc size).data (o + i) =
      (Chunk.encode .u32 (.int 0)).getD i .undef := by
    intro i hi
    have hmod : (o + i) % 4 = i := by
      rw [Nat.add_mod, hal, Nat.mod_eq_of_lt hi]
      rw [Nat.zero_add, Nat.mod_eq_of_lt hi]
    simp [w2ZeroAlloc, w2WordBytes, hmod]
  exact w2_load_u32_of_block (m := m) (blk := w2ZeroAlloc size)
    (b := b) (o := o) (z := 0) hblk (by simpa [w2ZeroAlloc] using hbound)
    hal hdata (by decide) (by decide)

private theorem w2_load_slots_alloc {m : Mem} {q : List Nat} {j : Nat}
    (hblk : m.blocks 1 = some (w2ShiftSlotsAlloc q)) (hj3 : j < 3)
    (hval : q.getD j 0 < 2 ^ 32) :
    m.load .u32 1 (4 * j) =
      .ok (.int ((q.getD j 0 : Nat) : Int)) := by
  have hbound : 4 * j + 4 ≤ (w2ShiftSlotsAlloc q).size := by
    show 4 * j + 4 ≤ 12
    omega
  have hal : (4 * j) % 4 = 0 := by omega
  have hdata : ∀ i, i < 4 → (w2ShiftSlotsAlloc q).data (4 * j + i) =
      (Chunk.encode .u32 (.int ((q.getD j 0 : Nat) : Int))).getD i .undef := by
    intro i hi
    have hdiv : (4 * j + i) / 4 = j := by omega
    have hmod : (4 * j + i) % 4 = i := by omega
    simp [w2ShiftSlotsAlloc, w2WordBytes, hdiv, hmod]
  have hlt : ((q.getD j 0 : Nat) : Int) < (2 : Int) ^ 32 := by
    rw [w2_pow32_cast]
    exact_mod_cast hval
  exact w2_load_u32_of_block (m := m) (blk := w2ShiftSlotsAlloc q)
    (b := 1) (o := 4 * j) (z := ((q.getD j 0 : Nat) : Int))
    hblk hbound hal hdata (Int.natCast_nonneg _) hlt

private theorem w2_load_ctrl_head_alloc {m : Mem} {q : List Nat}
    (hblk : m.blocks 2 = some (w2ShiftCtrlAlloc q)) :
    m.load .u32 2 0 = .ok (.int 0) := by
  have hbound : 0 + 4 ≤ (w2ShiftCtrlAlloc q).size := by
    show 0 + 4 ≤ 8
    decide
  have hal : (0 : Nat) % 4 = 0 := by decide
  have hdata : ∀ i, i < 4 → (w2ShiftCtrlAlloc q).data (0 + i) =
      (Chunk.encode .u32 (.int 0)).getD i .undef := by
    intro i hi
    have h0i : 0 + i = i := by omega
    simp [w2ShiftCtrlAlloc, w2WordBytes, h0i, hi]
  exact w2_load_u32_of_block (m := m) (blk := w2ShiftCtrlAlloc q)
    (b := 2) (o := 0) (z := 0) hblk hbound hal hdata
    (by decide) (by decide)

private theorem w2_load_ctrl_count_alloc {m : Mem} {q : List Nat}
    (hblk : m.blocks 2 = some (w2ShiftCtrlAlloc q))
    (hlen : q.length < 2 ^ 32) :
    m.load .u32 2 4 = .ok (.int (q.length : Int)) := by
  have hbound : 4 + 4 ≤ (w2ShiftCtrlAlloc q).size := by
    show 4 + 4 ≤ 8
    decide
  have hal : (4 : Nat) % 4 = 0 := by decide
  have hdata : ∀ i, i < 4 → (w2ShiftCtrlAlloc q).data (4 + i) =
      (Chunk.encode .u32 (.int (q.length : Int))).getD i .undef := by
    intro i hi
    have hnot : ¬ (4 + i < 4) := by omega
    have hsub : 4 + i - 4 = i := by omega
    simp [w2ShiftCtrlAlloc, w2WordBytes, hnot, hsub]
  have hlt : (q.length : Int) < (2 : Int) ^ 32 := by
    rw [w2_pow32_cast]
    exact_mod_cast hlen
  exact w2_load_u32_of_block (m := m) (blk := w2ShiftCtrlAlloc q)
    (b := 2) (o := 4) (z := (q.length : Int)) hblk hbound hal hdata
    (Int.natCast_nonneg _) hlt

private theorem w2WitnessMem_valid (q : List Nat) :
    w2PlacementWitness.toPlacement.Valid (shiftWitnessMem q) := by
  rcases w2Placement_witness with ⟨_,_,_,_,_,_,_,_, hSC, hST, hCT⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · show RegionsDisjoint
      [w2PlacementWitness.slots, w2PlacementWitness.ctrl, w2PlacementWitness.tmp]
    simp [RegionsDisjoint, hSC, hST, hCT]
  · intro r hr
    simp only [W2Placement.toPlacement, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl
    · simp [shiftWitnessMem, w2PlacementWitness, Mem.inBounds, Mem.writable,
        Alloc.canWrite, w2ShiftSlotsAlloc]
    · simp [shiftWitnessMem, w2PlacementWitness, Mem.inBounds, Mem.writable,
        Alloc.canWrite, w2ShiftCtrlAlloc]
  · intro r hr
    simp only [W2Placement.toPlacement, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl
    simp [shiftWitnessMem, w2PlacementWitness, Mem.inBounds, Mem.writable,
      Alloc.canWrite, w2ZeroAlloc]
  · intro r hr
    simp [W2Placement.toPlacement] at hr

private theorem w2Witness_slots_load (q : List Nat) (j : Nat)
    (hlen : q.length ≤ 3) (hb : ∀ x ∈ q, x < 2 ^ 32) (hj : j < q.length) :
    (shiftWitnessMem q).load .u32 1 (4 * j) =
      .ok (.int ((q.getD j 0 : Nat) : Int)) := by
  have hj3 : j < 3 := Nat.lt_of_lt_of_le hj hlen
  have hval : q.getD j 0 < 2 ^ 32 := by
    rw [w2_getD_eq_get hj]
    have hmem : q.get ⟨j, hj⟩ ∈ q := by
      rw [List.get_eq_getElem]
      exact List.getElem_mem hj
    exact hb _ hmem
  exact w2_load_slots_alloc (m := shiftWitnessMem q) (q := q)
    (by simp [shiftWitnessMem]) hj3 hval

private theorem w2Witness_ctlHead (q : List Nat) (hlen : q.length ≤ 3) :
    w2CtlHead (shiftWitnessMem q) w2PlacementWitness = some 0 := by
  have hload := w2_load_ctrl_head_alloc (m := shiftWitnessMem q) (q := q)
    (by simp [shiftWitnessMem])
  unfold w2CtlHead w2WordAt
  change (match (shiftWitnessMem q).load .u32 2 0 with
    | Except.ok (Val.int x) => some x.toNat
    | _ => none) = some 0
  rw [hload]
  rfl

private theorem w2Witness_ctlCount (q : List Nat) (hlen : q.length ≤ 3) :
    w2CtlCount (shiftWitnessMem q) w2PlacementWitness = some q.length := by
  have hq32 : q.length < 2 ^ 32 :=
    Nat.lt_of_le_of_lt hlen (by decide : 3 < 2 ^ 32)
  have hload := w2_load_ctrl_count_alloc (m := shiftWitnessMem q) (q := q)
    (by simp [shiftWitnessMem]) hq32
  unfold w2CtlCount w2WordAt
  change (match (shiftWitnessMem q).load .u32 2 4 with
    | Except.ok (Val.int x) => some x.toNat
    | _ => none) = some q.length
  rw [hload]
  exact congrArg some (w2_int_toNat_ofNat q.length)

private theorem w2Witness_slotWord (q : List Nat) (j : Nat)
    (hlen : q.length ≤ 3) (hb : ∀ x ∈ q, x < 2 ^ 32) (hj : j < q.length) :
    w2SlotWord (shiftWitnessMem q) w2PlacementWitness j =
      some (q.get ⟨j, hj⟩) := by
  have hload := w2Witness_slots_load q j hlen hb hj
  unfold w2SlotWord w2WordAt
  dsimp only [w2PlacementWitness]
  simp only [Nat.zero_add]
  rw [hload]
  dsimp only
  have hto : (((q.getD j 0 : Nat) : Int)).toNat = q.getD j 0 :=
    w2_int_toNat_ofNat _
  rw [hto, w2_getD_eq_get hj]

theorem shiftWitnessMem_rep (q : List Nat) (hlen : q.length ≤ 3)
    (hb : ∀ x ∈ q, x < 2 ^ 32) :
    shiftFifoRep w2PlacementWitness 3 q (shiftWitnessMem q) := by
  refine ⟨w2Placement_witness, w2WitnessMem_valid q, hlen, ?_, ?_, ?_⟩
  · exact w2Witness_ctlHead q hlen
  · exact w2Witness_ctlCount q hlen
  · intro j hj
    exact w2Witness_slotWord q j hlen hb hj

theorem w2BadCapPlacement_shape : w2Shape 0 w2BadCapPlacement := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_⟩
  · exact w2_disjoint_by_blocks (b1 := 1) (b2 := 2) (o1 := 0) (l1 := 0)
      (o2 := 0) (l2 := 8) (by decide)
  · exact w2_disjoint_by_blocks (b1 := 1) (b2 := 3) (o1 := 0) (l1 := 0)
      (o2 := 0) (l2 := 4) (by decide)
  · exact w2_disjoint_by_blocks (b1 := 2) (b2 := 3) (o1 := 0) (l1 := 8)
      (o2 := 0) (l2 := 4) (by decide)

theorem w2BadCapMem_valid : w2BadCapPlacement.toPlacement.Valid w2BadCapMem := by
  rcases w2BadCapPlacement_shape with ⟨_,_,_,_,_,_, hSC, hST, hCT⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · show RegionsDisjoint
      [w2BadCapPlacement.slots, w2BadCapPlacement.ctrl, w2BadCapPlacement.tmp]
    simp [RegionsDisjoint, hSC, hST, hCT]
  · intro r hr
    simp only [W2Placement.toPlacement, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl
    · simp [w2BadCapMem, w2BadCapPlacement, Mem.inBounds, Mem.writable,
        Alloc.canWrite, w2ZeroAlloc]
    · simp [w2BadCapMem, w2BadCapPlacement, Mem.inBounds, Mem.writable,
        Alloc.canWrite, w2ZeroAlloc]
  · intro r hr
    simp only [W2Placement.toPlacement, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl
    simp [w2BadCapMem, w2BadCapPlacement, Mem.inBounds, Mem.writable,
      Alloc.canWrite, w2ZeroAlloc]
  · intro r hr
    simp [W2Placement.toPlacement] at hr

private theorem w2BadCapMem_ctrlReadable :
    w2CtrlReadable w2BadCapPlacement w2BadCapMem := by
  have hblk2 : w2BadCapMem.blocks 2 = some (w2ZeroAlloc 8) := by
    simp [w2BadCapMem]
  have hload0 := w2_load_zeroAlloc (m := w2BadCapMem) (b := 2) (size := 8)
    (o := 0) hblk2 (by decide) (by decide)
  have hload4 := w2_load_zeroAlloc (m := w2BadCapMem) (b := 2) (size := 8)
    (o := 4) hblk2 (by decide) (by decide)
  refine ⟨0, 0, ?_, ?_⟩
  · unfold w2CtlHead w2WordAt
    change (match w2BadCapMem.load .u32 2 0 with
      | Except.ok (Val.int x) => some x.toNat
      | _ => none) = some 0
    rw [hload0]
    rfl
  · unfold w2CtlCount w2WordAt
    change (match w2BadCapMem.load .u32 2 4 with
      | Except.ok (Val.int x) => some x.toNat
      | _ => none) = some 0
    rw [hload4]
    rfl

private theorem w2_run_of_bodyRun {f : SFunc} {entry : String}
    {args : List Val} {m m' : Mem} {v : Val}
    (hlookup : w2ShiftProg.lookup entry = some f)
    (hBody : BodyRun w2ShiftProg f args m .stop v m') :
    Compare.Run w2ShiftProg entry args m ⟨v, m'⟩ :=
  w2_run_of_halts hlookup (bodyRun_halts hBody)

private theorem w2_bounds_7_8 : ∀ x ∈ ([7, 8] : List Nat), x < 2 ^ 32 := by
  intro x hx
  simp at hx
  rcases hx with rfl | rfl <;> decide

private theorem w2_bounds_7_8_9 : ∀ x ∈ ([7, 8, 9] : List Nat), x < 2 ^ 32 := by
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl <;> decide

theorem w2Shift_fifo_init_ok_witness :
    ∃ res : SourceResult,
      Compare.Run w2ShiftProg "fifo_init"
        (w2InitArgs w2PlacementWitness 3) (shiftWitnessMem []) res ∧
      res.v = .int 0 ∧
      shiftFifoRep w2PlacementWitness 3 [] res.mem := by
  let m : Mem := shiftWitnessMem []
  have hrep0 : shiftFifoRep w2PlacementWitness 3 [] m :=
    shiftWitnessMem_rep [] (by decide) (by intro x hx; simp at hx)
  obtain ⟨m', hBody, hrep', _⟩ :=
    w2FifoInit_body_run_ok w2PlacementWitness 3 m .stop
      w2Placement_witness hrep0.2.1
  refine ⟨⟨.int 0, m'⟩, ?_, rfl, hrep'⟩
  simpa [m] using w2_run_of_bodyRun w2Shift_fifo_init_lookup hBody

theorem w2Shift_fifo_init_badCap_witness :
    ∃ res : SourceResult,
      Compare.Run w2ShiftProg "fifo_init"
        (w2InitArgs w2BadCapPlacement 0) w2BadCapMem res ∧
      res.v = .int 3 ∧ res.mem = w2BadCapMem := by
  refine ⟨⟨.int 3, w2BadCapMem⟩, ?_, rfl, rfl⟩
  exact w2_run_of_bodyRun w2Shift_fifo_init_lookup
    (w2FifoInit_body_run_badCap w2BadCapPlacement w2BadCapMem .stop
      w2BadCapPlacement_shape w2BadCapMem_valid)

theorem w2Shift_fifo_size_witness :
    ∃ res : SourceResult,
      Compare.Run w2ShiftProg "fifo_size"
        (w2SizeArgs w2PlacementWitness) (shiftWitnessMem [7, 8]) res ∧
      res.v = .int 2 ∧ res.mem = shiftWitnessMem [7, 8] := by
  let m : Mem := shiftWitnessMem [7, 8]
  have hrep : shiftFifoRep w2PlacementWitness 3 [7, 8] m :=
    shiftWitnessMem_rep [7, 8] (by decide) w2_bounds_7_8
  have hBody := w2FifoSize_body_run w2PlacementWitness 3 [7, 8] m .stop hrep
  refine ⟨⟨.int 2, m⟩, ?_, rfl, rfl⟩
  simpa [m] using w2_run_of_bodyRun w2Shift_fifo_size_lookup hBody

theorem w2Shift_fifo_push_ok_witness :
    ∃ res : SourceResult,
      Compare.Run w2ShiftProg "fifo_push"
        (w2PushArgs w2PlacementWitness 3 9) (shiftWitnessMem [7, 8]) res ∧
      res.v = .int 0 ∧
      shiftFifoRep w2PlacementWitness 3 [7, 8, 9] res.mem := by
  let m : Mem := shiftWitnessMem [7, 8]
  have hrep : shiftFifoRep w2PlacementWitness 3 [7, 8] m :=
    shiftWitnessMem_rep [7, 8] (by decide) w2_bounds_7_8
  obtain ⟨m', hBody, hrep', _⟩ :=
    w2FifoPush_body_run_ok w2PlacementWitness 3 [7, 8] m .stop 9 hrep
      (by decide) (by decide)
  refine ⟨⟨.int 0, m'⟩, ?_, rfl, hrep'⟩
  simpa [m] using w2_run_of_bodyRun w2Shift_fifo_push_lookup hBody

theorem w2Shift_fifo_push_full_witness :
    ∃ res : SourceResult,
      Compare.Run w2ShiftProg "fifo_push"
        (w2PushArgs w2PlacementWitness 3 10) (shiftWitnessMem [7, 8, 9]) res ∧
      res.v = .int 1 ∧ res.mem = shiftWitnessMem [7, 8, 9] := by
  let m : Mem := shiftWitnessMem [7, 8, 9]
  have hrep : shiftFifoRep w2PlacementWitness 3 [7, 8, 9] m :=
    shiftWitnessMem_rep [7, 8, 9] (by decide) w2_bounds_7_8_9
  have hBody :=
    w2FifoPush_body_run_full w2PlacementWitness 3 [7, 8, 9] m .stop 10 hrep
      (by decide) (by decide)
  refine ⟨⟨.int 1, m⟩, ?_, rfl, rfl⟩
  simpa [m] using w2_run_of_bodyRun w2Shift_fifo_push_lookup hBody

theorem w2Shift_fifo_push_badCap_witness :
    ∃ res : SourceResult,
      Compare.Run w2ShiftProg "fifo_push"
        (w2PushArgs w2BadCapPlacement 0 10) w2BadCapMem res ∧
      res.v = .int 3 ∧ res.mem = w2BadCapMem := by
  have hBody :=
    w2FifoPush_body_run_badCap w2BadCapPlacement w2BadCapMem .stop 10
      w2BadCapPlacement_shape w2BadCapMem_valid w2BadCapMem_ctrlReadable
      (by decide)
  refine ⟨⟨.int 3, w2BadCapMem⟩, ?_, rfl, rfl⟩
  exact w2_run_of_bodyRun w2Shift_fifo_push_lookup hBody

theorem w2Shift_fifo_pop_ok_witness :
    ∃ res : SourceResult,
      Compare.Run w2ShiftProg "fifo_pop"
        (w2PopArgs w2PlacementWitness 3) (shiftWitnessMem [7, 8]) res ∧
      res.v = .int 0 ∧
      shiftFifoRep w2PlacementWitness 3 [8] res.mem ∧
      wordAt res.mem w2PlacementWitness.tmp = some 7 := by
  let m : Mem := shiftWitnessMem [7, 8]
  have hrep : shiftFifoRep w2PlacementWitness 3 (7 :: [8]) m :=
    shiftWitnessMem_rep [7, 8] (by decide) w2_bounds_7_8
  obtain ⟨m', hBody, hrep', hword', _⟩ :=
    w2FifoPop_body_run_ok w2PlacementWitness 3 7 [8] m .stop hrep
  refine ⟨⟨.int 0, m'⟩, ?_, rfl, hrep', hword'⟩
  simpa [m] using w2_run_of_bodyRun w2Shift_fifo_pop_lookup hBody

theorem w2Shift_fifo_pop_empty_witness :
    ∃ res : SourceResult,
      Compare.Run w2ShiftProg "fifo_pop"
        (w2PopArgs w2PlacementWitness 3) (shiftWitnessMem []) res ∧
      res.v = .int 2 ∧ res.mem = shiftWitnessMem [] := by
  let m : Mem := shiftWitnessMem []
  have hrep : shiftFifoRep w2PlacementWitness 3 [] m :=
    shiftWitnessMem_rep [] (by decide) (by intro x hx; simp at hx)
  have hBody := w2FifoPop_body_run_empty w2PlacementWitness 3 m .stop hrep
  refine ⟨⟨.int 2, m⟩, ?_, rfl, rfl⟩
  simpa [m] using w2_run_of_bodyRun w2Shift_fifo_pop_lookup hBody

theorem w2Shift_fifo_pop_badCap_witness :
    ∃ res : SourceResult,
      Compare.Run w2ShiftProg "fifo_pop"
        (w2PopArgs w2BadCapPlacement 0) w2BadCapMem res ∧
      res.v = .int 3 ∧ res.mem = w2BadCapMem := by
  have hBody :=
    w2FifoPop_body_run_badCap w2BadCapPlacement w2BadCapMem .stop
      w2BadCapPlacement_shape w2BadCapMem_valid w2BadCapMem_ctrlReadable
  refine ⟨⟨.int 3, w2BadCapMem⟩, ?_, rfl, rfl⟩
  exact w2_run_of_bodyRun w2Shift_fifo_pop_lookup hBody
