import Compare.Iris.Loop
import Compare.Iris.TWP
import Compare.Iris.StateInterp
import Compare.Iris.Adequacy
import Compare.Shared.Statements
import Compare.Shared.LowLevel
import Compare.Shared.Workloads
import Compare.Shared.SourceBinding
import Sealean.C.Source.Candidate
import Sealean.C.Source.Exec
import Sealean.C.Source.Fragment
import Sealean.C.Source.SourceRun
import Sealean.Contracts.Footprint
import Sealean.Contracts.Assertion
import Sealean.External.Compose

namespace Compare.Iris

open Sealean Sealean.C.Source Sealean.Contracts Sealean.External
open Compare

/-! ## W1 function terms, frozen lookup, loop vocabulary and invariants -/

def w1OneFunc : SFunc :=
  { name := "transfer_one", ret := .void,
    params := [("a", .ptr .u32), ("b", .ptr .u32), ("n", .u32)],
    body := w1OneExpectedBody }

def w1TwoFunc : SFunc :=
  { name := "transfer_two", ret := .void,
    params := [("a", .ptr .u32), ("b", .ptr .u32), ("n", .u32)],
    body := w1TwoExpectedBody }

theorem w1_one_lookup : w1Prog.lookup "transfer_one" = some w1OneFunc := rfl

theorem w1_two_lookup : w1Prog.lookup "transfer_two" = some w1TwoFunc := rfl

def w1OneCond : SExpr :=
  SExpr.cmp SCmpOp.lt (SExpr.var "i" STy.u32) (SExpr.var "n" STy.u32)

def w1TwoCond : SExpr :=
  SExpr.cmp SCmpOp.lt
    (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32)
    (SExpr.var "n" STy.u32)

def w1OneIterBody : SStmt :=
  SStmt.seq
    (SStmt.assign
      (SLValue.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
      (SExpr.arith SArithOp.sub
        (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num 1 STy.int) STy.u32))
    (SStmt.seq
      (SStmt.assign
        (SLValue.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.arith SArithOp.add
          (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.num 1 STy.int) STy.u32))
      (SStmt.assign (SLValue.var "i" STy.u32)
        (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32)))

def w1TwoIterBody : SStmt :=
  SStmt.seq
    (SStmt.assign
      (SLValue.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
      (SExpr.arith SArithOp.sub
        (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num 2 STy.int) STy.u32))
    (SStmt.seq
      (SStmt.assign
        (SLValue.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.arith SArithOp.add
          (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.num 2 STy.int) STy.u32))
      (SStmt.assign (SLValue.var "i" STy.u32)
        (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 2 STy.int) STy.u32)))

def w1TwoCleanupBody : SStmt :=
  SStmt.ite
    (SExpr.cmp SCmpOp.lt (SExpr.var "i" STy.u32) (SExpr.var "n" STy.u32))
    (SStmt.seq
      (SStmt.assign
        (SLValue.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.arith SArithOp.sub
          (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.num 1 STy.int) STy.u32))
      (SStmt.seq
        (SStmt.assign
          (SLValue.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.arith SArithOp.add
            (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
            (SExpr.num 1 STy.int) STy.u32))
        (SStmt.assign (SLValue.var "i" STy.u32)
          (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32))))
    SStmt.skip

def w1OneInv (D : W1Placement) (x y n : Nat) (m0 : Mem) (i : Nat) (env : Env)
    (m : Mem) : Prop :=
  D.WellFormed ∧ D.toPlacement.Valid m ∧
  env "a" = some (.ptr D.a.block D.a.off) ∧ env "b" = some (.ptr D.b.block D.b.off) ∧
  env "n" = some (.int (n : Int)) ∧ env "i" = some (.int (i : Int)) ∧
  i ≤ n ∧ n ≤ x ∧ n < 2 ^ 32 ∧ x < 2 ^ 32 ∧ y < 2 ^ 32 ∧ y + n < 2 ^ 32 ∧
  wordAt m D.a = some (x - i) ∧ wordAt m D.b = some (y + i) ∧
  WithinFootprint m0 m (w1Contract D).footprint

def w1TwoInv (D : W1Placement) (x y n : Nat) (m0 : Mem) (i : Nat) (env : Env)
    (m : Mem) : Prop :=
  D.WellFormed ∧ D.toPlacement.Valid m ∧
  env "a" = some (.ptr D.a.block D.a.off) ∧ env "b" = some (.ptr D.b.block D.b.off) ∧
  env "n" = some (.int (n : Int)) ∧ env "i" = some (.int (i : Int)) ∧
  i % 2 = 0 ∧ i ≤ n ∧ n ≤ x ∧ n < 2 ^ 32 ∧ x < 2 ^ 32 ∧ y < 2 ^ 32 ∧ y + n < 2 ^ 32 ∧
  wordAt m D.a = some (x - i) ∧ wordAt m D.b = some (y + i) ∧
  WithinFootprint m0 m (w1Contract D).footprint

def w1EnvFor (D : W1Placement) (n i : Nat) : Env :=
  fun x => if x = "a" then some (.ptr D.a.block D.a.off) else
    if x = "b" then some (.ptr D.b.block D.b.off) else
    if x = "n" then some (.int (n : Int)) else
    if x = "i" then some (.int (i : Int)) else none

def w1WitnessArgs (n : Nat) : List Val :=
  [.ptr w1PlacementWitness.a.block w1PlacementWitness.a.off,
   .ptr w1PlacementWitness.b.block w1PlacementWitness.b.off, .int (n : Int)]

def w1WordMem (x y : Nat) : Mem :=
  { blocks := fun b =>
      if b = 1 then
        some { size := 8,
               data := fun j =>
                 if j < 4 then (Chunk.encode .u32 (.int (x : Int))).getD j .undef
                 else if j < 8 then (Chunk.encode .u32 (.int (y : Int))).getD (j - 4) .undef
                 else .undef,
               writable := fun _ => true }
      else none
    next := 2 }

/-! ## W1 exit and cleanup source theorems -/


private theorem w1_normalize32_nonneg (x : Int) : 0 ≤ Sealean.Val.normalize 32 x :=
  Int.emod_nonneg x (by decide)

private theorem w1_normalize32_lt (x : Int) :
    Sealean.Val.normalize 32 x < (2 : Int) ^ 32 :=
  Int.emod_lt_of_pos x (by decide)

private theorem w1_normalize32_eq_of_range {x : Int} (h0 : 0 ≤ x)
    (hlt : x < (2 : Int) ^ 32) : Sealean.Val.normalize 32 x = x :=
  Int.emod_eq_of_lt h0 hlt

private theorem w1_castVal_u32_u32_norm (x : Int) :
    castVal STy.u32 STy.u32 (.int x) =
      .ok (.int (Sealean.Val.normalize 32 x)) := by
  simp [castVal, STy.target, Sealean.Val.cast, Sealean.Ty.interpret,
    Sealean.Ty.isSigned, Sealean.Ty.isInteger, Sealean.Val.normalize]

private theorem w1_castVal_u32_u32_range {x : Int} (h0 : 0 ≤ x)
    (hlt : x < (2 : Int) ^ 32) :
    castVal STy.u32 STy.u32 (.int x) = .ok (.int x) := by
  rw [w1_castVal_u32_u32_norm x, w1_normalize32_eq_of_range h0 hlt]

private theorem w1_castVal_int_u32_one :
    castVal STy.int STy.u32 (.int 1) = .ok (.int 1) := by
  simp [castVal, STy.target, Sealean.Val.cast, Sealean.Ty.interpret,
    Sealean.Ty.isSigned, Sealean.Ty.isInteger, Sealean.Ty.bitWidth,
    Sealean.Val.signedValue, Sealean.Val.normalize]

private theorem w1_castVal_int_u32_two :
    castVal STy.int STy.u32 (.int 2) = .ok (.int 2) := by
  simp [castVal, STy.target, Sealean.Val.cast, Sealean.Ty.interpret,
    Sealean.Ty.isSigned, Sealean.Ty.isInteger, Sealean.Ty.bitWidth,
    Sealean.Val.signedValue, Sealean.Val.normalize]

private theorem w1_castVal_int_u32_zero :
    castVal STy.int STy.u32 (.int 0) = .ok (.int 0) := by
  simp [castVal, STy.target, Sealean.Val.cast, Sealean.Ty.interpret,
    Sealean.Ty.isSigned, Sealean.Ty.isInteger, Sealean.Ty.bitWidth,
    Sealean.Val.signedValue, Sealean.Val.normalize]

private theorem w1_normalize32_one : Sealean.Val.normalize 32 (1 : Int) = 1 := by
  rw [w1_normalize32_eq_of_range (by decide) (by decide)]

private theorem w1_normalize32_two : Sealean.Val.normalize 32 (2 : Int) = 2 := by
  rw [w1_normalize32_eq_of_range (by decide) (by decide)]

private theorem w1_val_arith_u32_add {a b : Int}
    (ha : Sealean.Val.normalize 32 a = a) (hb : Sealean.Val.normalize 32 b = b) :
    Sealean.Val.arith Sealean.Ty.u32 .add (.int a) (.int b) =
      .ok (.int (Sealean.Val.normalize 32 (a + b))) := by
  simp [Sealean.Val.arith, Sealean.Ty.interpret, Sealean.Ty.isSigned,
    Sealean.Ty.bitWidth, Sealean.Val.ofSigned, ha, hb]

private theorem w1_val_arith_u32_sub {a b : Int}
    (ha : Sealean.Val.normalize 32 a = a) (hb : Sealean.Val.normalize 32 b = b) :
    Sealean.Val.arith Sealean.Ty.u32 .sub (.int a) (.int b) =
      .ok (.int (Sealean.Val.normalize 32 (a - b))) := by
  simp [Sealean.Val.arith, Sealean.Ty.interpret, Sealean.Ty.isSigned,
    Sealean.Ty.bitWidth, Sealean.Val.ofSigned, ha, hb]

private theorem w1_interpret_i32_zero : Sealean.Ty.interpret (STy.int).target 0 = 0 := by decide

private theorem w1_sizeOf_u32 : Sealean.Ty.sizeOf (STy.u32).target = 4 := rfl

private theorem w1_chunk_u32 : Chunk.ofTy? (STy.u32).target = some .u32 := by decide

private theorem w1_ptrAdd_zero {m : Mem} {b : Block} {o : Offset} {blk : Alloc}
    (hblk : m.blocks b = some blk) (ho : o ≤ blk.size) :
    m.ptrAdd (.ptr b o) 0 = .ok (.ptr b o) := by
  unfold Mem.ptrAdd
  have hnonneg : ¬ (o : Int) < 0 := by simp
  simp [hblk, hnonneg, ho]

private theorem w1_evalExpr_index_zero {env : Env} {m : Mem} {a : SExpr}
    {b : Block} {o : Offset} {blk : Alloc} {v : Val}
    (ha : Sealean.C.Source.evalExpr env m a = .ok (.ptr b o))
    (hblk : m.blocks b = some blk) (ho : o ≤ blk.size)
    (hload : m.load .u32 b o = .ok v) :
    Sealean.C.Source.evalExpr env m (.index a (.num 0 .int) .u32) = .ok v := by
  have hi : Sealean.C.Source.evalExpr env m (.num 0 .int) = .ok (.int 0) := rfl
  rw [Sealean.C.Source.Fragment.frag_evalExpr_index ha hi]
  have hcoeff : (SExpr.num 0 STy.int).ty.target.interpret 0 *
      (Sealean.Ty.sizeOf (STy.u32).target : Int) = 0 := by
    change Sealean.Ty.interpret (STy.int).target 0 *
      (Sealean.Ty.sizeOf (STy.u32).target : Int) = 0
    rw [w1_interpret_i32_zero, w1_sizeOf_u32]
    rfl
  have hptr : m.ptrAdd (.ptr b o)
      ((SExpr.num 0 STy.int).ty.target.interpret 0 *
        (Sealean.Ty.sizeOf (STy.u32).target : Int)) = .ok (.ptr b o) := by
    rw [hcoeff]
    exact w1_ptrAdd_zero hblk ho
  rw [hptr]
  simp only [w1_chunk_u32, hload]

private theorem w1_evalAddr_index_zero {env : Env} {m : Mem} {a : SExpr}
    {b : Block} {o : Offset} {blk : Alloc}
    (ha : Sealean.C.Source.evalExpr env m a = .ok (.ptr b o))
    (hblk : m.blocks b = some blk) (ho : o ≤ blk.size) :
    Sealean.C.Source.evalAddr env m (.index a (.num 0 .int) .u32) = .ok (b, o) := by
  have hi : Sealean.C.Source.evalExpr env m (.num 0 .int) = .ok (.int 0) := rfl
  rw [Sealean.C.Source.Fragment.frag_evalAddr_index ha hi]
  have hcoeff : (SExpr.num 0 STy.int).ty.target.interpret 0 *
      (Sealean.Ty.sizeOf (STy.u32).target : Int) = 0 := by
    change Sealean.Ty.interpret (STy.int).target 0 *
      (Sealean.Ty.sizeOf (STy.u32).target : Int) = 0
    rw [w1_interpret_i32_zero, w1_sizeOf_u32]
    rfl
  have hptr : m.ptrAdd (.ptr b o)
      ((SExpr.num 0 STy.int).ty.target.interpret 0 *
        (Sealean.Ty.sizeOf (STy.u32).target : Int)) = .ok (.ptr b o) := by
    rw [hcoeff]
    exact w1_ptrAdd_zero hblk ho
  rw [hptr]

private theorem w1_decode_u32_bounds {cells : List MemVal} {z : Int}
    (h : Chunk.decode .u32 cells = .int z) :
    0 ≤ z ∧ z < (2 : Int) ^ 32 := by
  unfold Chunk.decode at h
  cases hd : Chunk.decodeBytes cells with
  | none => simp [hd] at h
  | some y =>
    simp [hd, Chunk.interpret, Chunk.signed, Chunk.size, Sealean.Val.normalize] at h
    subst h
    exact ⟨w1_normalize32_nonneg y, w1_normalize32_lt y⟩

private theorem w1_load_u32_int_bounds {m : Mem} {b : Block} {o : Offset} {z : Int}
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
          exact w1_decode_u32_bounds h

private theorem w1_wordAt_data {m : Mem} {r : Region} {x : Nat}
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
      obtain ⟨hz0, hzlt⟩ := w1_load_u32_int_bounds hl
      have hxi : (x : Int) = z := by
        have hz : ((z.toNat : Nat) : Int) = z := Int.toNat_of_nonneg hz0
        rw [hzx] at hz
        exact hz
      refine ⟨?_, ?_, ?_⟩
      · simp [hxi]
      · rw [hxi]; exact hz0
      · rw [hxi]; exact hzlt

private def w1_encList (n : Nat) (x : Int) : List MemVal :=
  (List.range n).map fun i => MemVal.byte (UInt8.ofNat ((x / ((256 : Int) ^ i)) % 256).toNat)

private theorem w1_byte_val (x : Int) (_h0 : 0 ≤ x) :
    ((UInt8.ofNat ((x % 256).toNat)).toNat : Int) = x % 256 := by
  rw [UInt8.toNat_ofNat']
  have hm : (x % 256).toNat % 256 = (x % 256).toNat := by
    apply Nat.mod_eq_of_lt
    have h1 : 0 ≤ x % 256 := Int.emod_nonneg x (by decide)
    have h2 : x % 256 < 256 := Int.emod_lt_of_pos x (by decide)
    omega
  rw [hm, Int.toNat_of_nonneg (Int.emod_nonneg x (by decide))]

private theorem w1_dec_enc_aux (n : Nat) {x : Int} (_h0 : 0 ≤ x)
    (hlt : x < (256 : Int) ^ n) :
    Chunk.decodeBytes (w1_encList n x) = some x := by
  induction n generalizing x with
  | zero =>
      simp [w1_encList, Chunk.decodeBytes] at hlt ⊢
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
            (List.map Nat.succ (List.range n)) = w1_encList n (x / 256) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro j _
        simp only [Function.comp]
        congr 1
        rw [Int.pow_succ]
        rw [Int.ediv_ediv_of_nonneg (by decide : (0 : Int) ≤ 256)]
        congr 1
        rw [Int.mul_comm]
      rw [w1_encList, List.range_succ_eq_map, List.map_cons, htail]
      simp only [Chunk.decodeBytes]
      rw [ih hx0 hxlt]
      simp only [Option.map_some]
      have hb : ((UInt8.ofNat ((x / ((256 : Int) ^ 0)) % 256).toNat).toNat : Int) =
          x % 256 := by
        simpa using w1_byte_val x _h0
      rw [hb]
      rw [Int.emod_add_mul_ediv]

private theorem w1_decode_encode_u32 (z : Int) (h0 : 0 ≤ z) (h1 : z < (2 : Int) ^ 32) :
    Chunk.decode .u32 (Chunk.encode .u32 (.int z)) = .int z := by
  have h : Chunk.decodeBytes (w1_encList 4 z) = some z := by
    have := w1_dec_enc_aux 4 (x := z) h0 (by
      have hpow : ((2 : Int) ^ 32) = (256 : Int) ^ 4 := by decide
      rw [← hpow]
      exact h1)
    simpa [w1_encList, Chunk.encodeInt] using this
  have henc : Chunk.encode .u32 (.int z) = w1_encList 4 z := by
    simp [Chunk.encode, Chunk.encodeInt, Chunk.size, w1_encList]
  rw [henc]
  simp [Chunk.decode, h, Chunk.interpret, Chunk.signed, Sealean.Val.normalize, Chunk.size]
  exact w1_normalize32_eq_of_range h0 h1

private def w1_storedU32 (m : Mem) (blk : Alloc) (b : Block) (o : Offset) (z : Int) : Mem :=
  { m with
    blocks := fun x =>
      if x = b then some (blk.writeRange o (Chunk.encode .u32 (.int z))) else m.blocks x }

private theorem w1_storeU32_eq {m : Mem} {blk : Alloc} {b : Block} {o : Offset} {z : Int}
    (hblk : m.blocks b = some blk) (hb : o + 4 ≤ blk.size)
    (hal : o % 4 = 0) (hw : blk.canWrite o 4 = true) :
    m.store .u32 b o (.int z) = .ok (w1_storedU32 m blk b o z) := by
  have hnot : ¬ blk.size < o + 4 := Nat.not_lt.mpr hb
  simp [Mem.store, w1_storedU32, hblk, hnot, hal, hw, Chunk.size, Chunk.align]

private theorem w1_storedU32_load {m : Mem} {blk : Alloc} {b : Block} {o : Offset} {z : Int}
    (hb : o + 4 ≤ blk.size) (hal : o % 4 = 0)
    (h0 : 0 ≤ z) (h1 : z < (2 : Int) ^ 32) :
    (w1_storedU32 m blk b o z).load .u32 b o = .ok (.int z) := by
  have hany : (w1_encList 4 z).any (fun cell => cell == MemVal.undef) = false := by
    simp [w1_encList, memval_byte_beq_undef]
  have hcells : (List.range 4).map (fun i =>
      (blk.writeRange o (Chunk.encodeInt .u32 z)).data (o + i)) = w1_encList 4 z := by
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
  have hblock : (w1_storedU32 m blk b o z).blocks b =
      some (blk.writeRange o (Chunk.encode .u32 (.int z))) := by simp [w1_storedU32]
  have henc : Chunk.encode .u32 (.int z) = Chunk.encodeInt .u32 z := rfl
  have hcells' : (List.range (Chunk.size .u32)).map (fun i =>
      (blk.writeRange o (Chunk.encode .u32 (.int z))).data (o + i)) = w1_encList 4 z := by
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
  have hdec : Chunk.decode .u32 (w1_encList 4 z) = .int z := by
    have := w1_decode_encode_u32 z h0 h1
    have he : Chunk.encode .u32 (.int z) = w1_encList 4 z := by
      simp [Chunk.encode, Chunk.encodeInt, Chunk.size, w1_encList]
    rw [he] at this
    exact this
  rw [hcells']
  exact congrArg Except.ok hdec

private theorem w1_store_result {m m' : Mem} {b : Block} {o : Offset} {z : Int}
    (h : m.store .u32 b o (.int z) = .ok m') :
    ∃ blk, m.blocks b = some blk ∧ m' = w1_storedU32 m blk b o z := by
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

private theorem w1_wordAt_stored_self (m : Mem) (blk : Alloc) (r : Region) (z : Int)
    (hb : r.off + 4 ≤ blk.size) (hal : r.off % 4 = 0)
    (h0 : 0 ≤ z) (hlt : z < (2 : Int) ^ 32) :
    wordAt (w1_storedU32 m blk r.block r.off z) r = some z.toNat := by
  unfold wordAt
  rw [w1_storedU32_load hb hal h0 hlt]

private theorem w1_wordAt_store_self {m m1 : Mem} {blk : Alloc} {r : Region} {z : Int}
    (hblk : m.blocks r.block = some blk)
    (hb : r.off + 4 ≤ blk.size) (hal : r.off % 4 = 0)
    (hst : m.store .u32 r.block r.off (.int z) = .ok m1)
    (h0 : 0 ≤ z) (hlt : z < (2 : Int) ^ 32) :
    wordAt m1 r = some z.toNat := by
  obtain ⟨blk', hblk', hm'⟩ := w1_store_result hst
  rw [hblk] at hblk'
  have hbk : blk = blk' := Option.some.inj hblk'
  subst blk'
  rw [hm']
  exact w1_wordAt_stored_self m blk r z hb hal h0 hlt

private theorem w1_blocksAgree_lookup {m m' : Mem}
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
  | none =>
      simp only [Mem.block?, hm'] at hb
  | some blk' =>
      simp only [Mem.block?, hm'] at hb
      exact ⟨blk', rfl, hb⟩

private theorem w1_inBounds_of_agree {m m' : Mem}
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
    obtain ⟨blk', hb', hsize, _⟩ := w1_blocksAgree_lookup h hb
    simp only [hb']
    rw [← hsize]
    exact hm

private theorem w1_writable_of_agree {m m' : Mem}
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
    obtain ⟨blk', hb', _, hwr⟩ := w1_blocksAgree_lookup h hb
    simp only [hb']
    have hcan : blk.canWrite o l = blk'.canWrite o l := by
      simp [Alloc.canWrite, hwr]
    rw [← hcan]
    exact hm

private theorem w1_valid_of_blockAgree {m m' : Mem} {D : W1Placement}
    (h : ∀ b, match m.block? b, m'.block? b with
      | none, none => True
      | some blk, some blk' => blk.size = blk'.size ∧
          ∀ o, blk.writable o = blk'.writable o
      | _, _ => False)
    (hv : D.toPlacement.Valid m) : D.toPlacement.Valid m' := by
  obtain ⟨hwf, hw, hs, hr⟩ := hv
  refine ⟨hwf, ?_, ?_, ?_⟩
  · intro r hrmem
    obtain ⟨hi, hwr⟩ := hw r hrmem
    exact ⟨w1_inBounds_of_agree h hi, w1_writable_of_agree h hwr⟩
  · intro r hrmem
    obtain ⟨hi, hwr⟩ := hs r hrmem
    exact ⟨w1_inBounds_of_agree h hi, w1_writable_of_agree h hwr⟩
  · intro r hrmem
    exact w1_inBounds_of_agree h (hr r hrmem)

private theorem w1_valid_of_store {m m' : Mem} {c : Chunk} {b : Block} {o : Offset}
    {v : Val} {D : W1Placement} (hst : m.store c b o v = .ok m')
    (hv : D.toPlacement.Valid m) : D.toPlacement.Valid m' := by
  have hfp := Compare.mem_store_withinFootprint hst
  exact w1_valid_of_blockAgree hfp.1.2.2 hv

private theorem w1_load_u32_congr_of_heapAgrees {m m' : Mem} {fp : Footprint}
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
        | some _ =>
            simp only [Mem.block?, h'] at hb
      simp [hm, hm']
  | some blk =>
      obtain ⟨blk', hm', hsize, _⟩ := w1_blocksAgree_lookup hmeta hm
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

private theorem w1_wordAt_congr_of_heapAgrees {m m' : Mem} {fp : Footprint}
    {r : Region} (h : Compare.HeapAgreesOutside m m' fp)
    (hout : ∀ i, i < 4 → Loc.mk r.block (r.off + i) ∉ fp) :
    wordAt m r = wordAt m' r := by
  unfold wordAt
  rw [w1_load_u32_congr_of_heapAgrees h hout]

private theorem w1_region_data {D : W1Placement} {m : Mem} {r : Region}
    (hv : D.toPlacement.Valid m) (hrmem : r ∈ D.toPlacement.writable)
    (hrlen : r.len = 4) (hral : r.off % 4 = 0) :
    ∃ blk, m.blocks r.block = some blk ∧ r.off + 4 ≤ blk.size ∧
      r.off % 4 = 0 ∧ blk.canWrite r.off 4 = true := by
  rcases hv with ⟨_hwf, hW, _hScratch, _hRead⟩
  obtain ⟨hinb, hwritable⟩ := hW r hrmem
  unfold Mem.inBounds at hinb
  unfold Mem.writable at hwritable
  cases hb : m.blocks r.block with
  | none => simp [hb] at hinb
  | some blk =>
    simp only [hb] at hinb hwritable
    refine ⟨blk, rfl, ?_, hral, ?_⟩
    · rw [← hrlen]
      exact of_decide_eq_true hinb
    · simpa [hrlen] using hwritable

private theorem w1_a_data {D : W1Placement} {m : Mem} (hD : D.WellFormed)
    (hv : D.toPlacement.Valid m) :
    ∃ blk, m.blocks D.a.block = some blk ∧ D.a.off + 4 ≤ blk.size ∧
      D.a.off % 4 = 0 ∧ blk.canWrite D.a.off 4 = true :=
  w1_region_data hv (by simp [W1Placement.toPlacement]) hD.1 hD.2.1

private theorem w1_b_data {D : W1Placement} {m : Mem} (hD : D.WellFormed)
    (hv : D.toPlacement.Valid m) :
    ∃ blk, m.blocks D.b.block = some blk ∧ D.b.off + 4 ≤ blk.size ∧
      D.b.off % 4 = 0 ∧ blk.canWrite D.b.off 4 = true :=
  w1_region_data hv (by simp [W1Placement.toPlacement]) hD.2.2.1 hD.2.2.2.1

private theorem w1_other_notin_a {D : W1Placement} (hD : D.WellFormed) {i : Nat}
    (hi : i < 4) :
    Loc.mk D.b.block (D.b.off + i) ∉ Footprint.range D.a.block D.a.off 4 := by
  intro hmem
  have hb : Loc.mk D.b.block (D.b.off + i) ∈ D.b.footprint := by
    unfold Region.footprint
    rw [Footprint.mem_range_iff]
    refine ⟨rfl, Nat.le_add_right _ _, ?_⟩
    have hlenB : D.b.len = 4 := hD.2.2.1
    rw [hlenB]
    exact Nat.add_lt_add_left hi _
  have ha : Loc.mk D.b.block (D.b.off + i) ∈ D.a.footprint := by
    unfold Region.footprint
    rw [hD.1]
    exact hmem
  exact hD.2.2.2.2 _ ha hb

private theorem w1_other_notin_b {D : W1Placement} (hD : D.WellFormed) {i : Nat}
    (hi : i < 4) :
    Loc.mk D.a.block (D.a.off + i) ∉ Footprint.range D.b.block D.b.off 4 := by
  intro hmem
  have ha : Loc.mk D.a.block (D.a.off + i) ∈ D.a.footprint := by
    unfold Region.footprint
    rw [Footprint.mem_range_iff]
    refine ⟨rfl, Nat.le_add_right _ _, ?_⟩
    have hlenA : D.a.len = 4 := hD.1
    rw [hlenA]
    exact Nat.add_lt_add_left hi _
  have hb : Loc.mk D.a.block (D.a.off + i) ∈ D.b.footprint := by
    unfold Region.footprint
    rw [hD.2.2.1]
    exact hmem
  exact hD.2.2.2.2 _ ha hb

private theorem w1_range_subset_union_a {D : W1Placement} (hD : D.WellFormed) :
    FootprintSubset (Footprint.range D.a.block D.a.off 4) (w1Contract D).footprint := by
  intro l hl
  have hl' : l ∈ D.a.footprint := by
    unfold Region.footprint
    rw [hD.1]
    exact hl
  show l ∈ D.a.footprint.union D.b.footprint
  exact (Footprint.mem_union D.a.footprint D.b.footprint l).mpr (Or.inl hl')

private theorem w1_range_subset_union_b {D : W1Placement} (hD : D.WellFormed) :
    FootprintSubset (Footprint.range D.b.block D.b.off 4) (w1Contract D).footprint := by
  intro l hl
  have hl' : l ∈ D.b.footprint := by
    unfold Region.footprint
    rw [hD.2.2.1]
    exact hl
  show l ∈ D.a.footprint.union D.b.footprint
  exact (Footprint.mem_union D.a.footprint D.b.footprint l).mpr (Or.inr hl')

private theorem w1_wordAt_store_other {m m1 : Mem} {rstore r : Region} {z : Int}
    (hst : m.store .u32 rstore.block rstore.off (.int z) = .ok m1)
    (hout : ∀ i, i < 4 →
      Loc.mk r.block (r.off + i) ∉ Footprint.range rstore.block rstore.off 4) :
    wordAt m1 r = wordAt m r := by
  have hfp := Compare.mem_store_withinFootprint hst
  exact (w1_wordAt_congr_of_heapAgrees hfp.1 hout).symm

private theorem w1_evalCond_cmp_lt_u32 {env : Env} {m : Mem} {a b : SExpr} {x y : Int}
    (ha : Sealean.C.Source.evalExpr env m a = .ok (.int x))
    (hb : Sealean.C.Source.evalExpr env m b = .ok (.int y))
    (haTy : a.ty = STy.u32) (hbTy : b.ty = STy.u32)
    (hx0 : 0 ≤ x) (hxlt : x < (2 : Int) ^ 32)
    (hy0 : 0 ≤ y) (hylt : y < (2 : Int) ^ 32) :
    evalCond env m (.cmp SCmpOp.lt a b) = .ok (decide (x < y)) := by
  have hc : STy.usualConversion a.ty b.ty = some STy.u32 := by
    rw [haTy, hbTy]; rfl
  have hcmp := Sealean.C.Source.Fragment.frag_evalExpr_cmp
    (env := env) (m := m) (op := SCmpOp.lt) (a := a) (b := b)
    (tc := STy.u32) (va := .int x) (vb := .int y) hc ha hb
  unfold Sealean.C.Source.evalCond
  rw [hcmp]
  have hca : castVal a.ty STy.u32 (.int x) = .ok (.int x) := by
    rw [haTy]; exact w1_castVal_u32_u32_range hx0 hxlt
  have hcb : castVal b.ty STy.u32 (.int y) = .ok (.int y) := by
    rw [hbTy]; exact w1_castVal_u32_u32_range hy0 hylt
  rw [hca, hcb]
  have hnx : Sealean.Val.normalize 32 x = x := w1_normalize32_eq_of_range hx0 hxlt
  have hny : Sealean.Val.normalize 32 y = y := w1_normalize32_eq_of_range hy0 hylt
  have htruth : ((if decide (x < y) then (1 : Int) else 0) ≠ 0) = decide (x < y) := by
    by_cases h : x < y <;> simp [h]
  simp [Sealean.Val.compare, Sealean.Ty.interpret, Sealean.Ty.isSigned,
    Sealean.Ty.bitWidth, Sealean.Val.truthy, hnx, hny, htruth,
    cmpOpToVal, STy.target]

private theorem w1_evalCond_one {env : Env} {m : Mem} {i n : Nat}
    (henvi : env "i" = some (.int (i : Int)))
    (henvn : env "n" = some (.int (n : Int)))
    (hi32 : i < 2 ^ 32) (hn32 : n < 2 ^ 32) :
    evalCond env m w1OneCond = .ok (decide (i < n)) := by
  have ha : Sealean.C.Source.evalExpr env m (.var "i" STy.u32) = .ok (.int (i : Int)) := by
    simp [Sealean.C.Source.evalExpr, henvi]
  have hb : Sealean.C.Source.evalExpr env m (.var "n" STy.u32) = .ok (.int (n : Int)) := by
    simp [Sealean.C.Source.evalExpr, henvn]
  have h := w1_evalCond_cmp_lt_u32 (a := .var "i" STy.u32) (b := .var "n" STy.u32)
    (x := (i : Int)) (y := (n : Int)) ha hb rfl rfl
    (Int.natCast_nonneg i) (by exact_mod_cast hi32)
    (Int.natCast_nonneg n) (by exact_mod_cast hn32)
  have hlt : decide ((i : Int) < (n : Int)) = decide (i < n) := by
    rw [decide_eq_decide]
    exact Int.ofNat_lt
  simpa [w1OneCond, hlt] using h

private theorem w1_evalCond_two {env : Env} {m : Mem} {i n : Nat}
    (henvi : env "i" = some (.int (i : Int)))
    (henvn : env "n" = some (.int (n : Int)))
    (hmod : i % 2 = 0) (hi32 : i < 2 ^ 32) (hn32 : n < 2 ^ 32) :
    evalCond env m w1TwoCond = .ok (decide (i + 1 < n)) := by
  have hdvd : 2 ∣ i := Nat.dvd_of_mod_eq_zero hmod
  obtain ⟨k, hk⟩ := hdvd
  have hi1_32 : i + 1 < 2 ^ 32 := by
    rw [hk]
    omega
  have ha : Sealean.C.Source.evalExpr env m (.var "i" STy.u32) = .ok (.int (i : Int)) := by
    simp [Sealean.C.Source.evalExpr, henvi]
  have hl : Sealean.C.Source.evalExpr env m (.num 1 STy.int) = .ok (.int 1) := rfl
  have harith : Sealean.C.Source.evalExpr env m
      (.arith SArithOp.add (.var "i" STy.u32) (.num 1 STy.int) STy.u32) =
      .ok (.int ((i + 1 : Nat) : Int)) := by
    rw [Sealean.C.Source.Fragment.frag_evalExpr_arith
      (op := SArithOp.add) (a := .var "i" STy.u32) (b := .num 1 STy.int)
      (t := STy.u32) (va := .int (i : Int)) (vb := .int 1) ha hl]
    have hca : castVal (SExpr.var "i" STy.u32).ty STy.u32 (.int (i : Int)) =
        .ok (.int (i : Int)) := by
      have h0 : 0 ≤ (i : Int) := Int.natCast_nonneg i
      have hlt : (i : Int) < (2 : Int) ^ 32 := by exact_mod_cast hi32
      exact w1_castVal_u32_u32_range h0 hlt
    have hcb : castVal (SExpr.num 1 STy.int).ty STy.u32 (.int 1) = .ok (.int 1) :=
      w1_castVal_int_u32_one
    rw [hca, hcb]
    have hadd1 : (i : Int) + 1 = ((i + 1 : Nat) : Int) := by
      rw [Int.natCast_add]
      simp
    have hsum : Sealean.Val.normalize 32 ((i : Int) + 1) = ((i + 1 : Nat) : Int) := by
      have h0 : 0 ≤ (i : Int) + 1 := by omega
      have hlt : (i : Int) + 1 < (2 : Int) ^ 32 := by exact_mod_cast hi1_32
      rw [w1_normalize32_eq_of_range h0 hlt]
      exact hadd1
    have hadd := w1_val_arith_u32_add
      (a := (i : Int)) (b := 1)
      (by
        have h0 : 0 ≤ (i : Int) := Int.natCast_nonneg i
        have hlt : (i : Int) < (2 : Int) ^ 32 := by exact_mod_cast hi32
        exact w1_normalize32_eq_of_range h0 hlt)
      w1_normalize32_one
    rw [hsum] at hadd
    exact hadd
  have hb : Sealean.C.Source.evalExpr env m (.var "n" STy.u32) = .ok (.int (n : Int)) := by
    simp [Sealean.C.Source.evalExpr, henvn]
  have h := w1_evalCond_cmp_lt_u32
    (a := SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32)
    (b := .var "n" STy.u32) (x := ((i + 1 : Nat) : Int)) (y := (n : Int))
    harith hb rfl rfl (Int.natCast_nonneg _) (by exact_mod_cast hi1_32)
    (Int.natCast_nonneg _) (by exact_mod_cast hn32)
  have hadd1 : (i : Int) + 1 = ((i + 1 : Nat) : Int) := by
    rw [Int.natCast_add]
    simp
  have hlt : decide ((i : Int) + 1 < (n : Int)) = decide (i + 1 < n) := by
    rw [hadd1]
    rw [decide_eq_decide]
    exact Int.ofNat_lt
  simpa [w1TwoCond, hlt] using h

private theorem w1_pow32_cast : ((2 : Int) ^ 32) = ((2 ^ 32 : Nat) : Int) := by decide

private theorem w1_int_toNat_ofNat (a : Nat) : ((a : Int)).toNat = a := by
  have h := Int.toNat_of_nonneg (Int.ofNat_nonneg a)
  exact_mod_cast h

private theorem w1_evalExpr_add_nat {env : Env} {m : Mem} {base : SExpr}
    {x : Int} {d : Nat}
    (hbase : Sealean.C.Source.evalExpr env m base = .ok (.int x))
    (hbaseTy : base.ty = STy.u32)
    (hx0 : 0 ≤ x) (hxlt : x < (2 : Int) ^ 32)
    (hcastLit : castVal STy.int STy.u32 (.int (d : Int)) = .ok (.int (d : Int)))
    (hdNorm : Sealean.Val.normalize 32 (d : Int) = (d : Int)) :
    Sealean.C.Source.evalExpr env m (.arith SArithOp.add base (.num d STy.int) STy.u32) =
      .ok (.int (Sealean.Val.normalize 32 (x + (d : Int)))) := by
  have hlit : Sealean.C.Source.evalExpr env m (.num d STy.int) = .ok (.int (d : Int)) := rfl
  rw [Sealean.C.Source.Fragment.frag_evalExpr_arith
    (op := SArithOp.add) (a := base) (b := .num d STy.int)
    (t := STy.u32) (va := .int x) (vb := .int (d : Int)) hbase hlit]
  have hca : castVal base.ty STy.u32 (.int x) = .ok (.int x) := by
    rw [hbaseTy]; exact w1_castVal_u32_u32_range hx0 hxlt
  have hcb : castVal (SExpr.num d STy.int).ty STy.u32 (.int (d : Int)) =
      .ok (.int (d : Int)) := by
    simpa [SExpr.ty] using hcastLit
  rw [hca, hcb]
  exact w1_val_arith_u32_add (w1_normalize32_eq_of_range hx0 hxlt) hdNorm

private theorem w1_evalExpr_sub_nat {env : Env} {m : Mem} {base : SExpr}
    {x : Int} {d : Nat}
    (hbase : Sealean.C.Source.evalExpr env m base = .ok (.int x))
    (hbaseTy : base.ty = STy.u32)
    (hx0 : 0 ≤ x) (hxlt : x < (2 : Int) ^ 32)
    (hcastLit : castVal STy.int STy.u32 (.int (d : Int)) = .ok (.int (d : Int)))
    (hdNorm : Sealean.Val.normalize 32 (d : Int) = (d : Int)) :
    Sealean.C.Source.evalExpr env m (.arith SArithOp.sub base (.num d STy.int) STy.u32) =
      .ok (.int (Sealean.Val.normalize 32 (x - (d : Int)))) := by
  have hlit : Sealean.C.Source.evalExpr env m (.num d STy.int) = .ok (.int (d : Int)) := rfl
  rw [Sealean.C.Source.Fragment.frag_evalExpr_arith
    (op := SArithOp.sub) (a := base) (b := .num d STy.int)
    (t := STy.u32) (va := .int x) (vb := .int (d : Int)) hbase hlit]
  have hca : castVal base.ty STy.u32 (.int x) = .ok (.int x) := by
    rw [hbaseTy]; exact w1_castVal_u32_u32_range hx0 hxlt
  have hcb : castVal (SExpr.num d STy.int).ty STy.u32 (.int (d : Int)) =
      .ok (.int (d : Int)) := by
    simpa [SExpr.ty] using hcastLit
  rw [hca, hcb]
  exact w1_val_arith_u32_sub (w1_normalize32_eq_of_range hx0 hxlt) hdNorm

private theorem w1_evalExpr_sub_nat_to {env : Env} {m : Mem} {base : SExpr}
    {x : Int} {d res : Nat}
    (hbase : Sealean.C.Source.evalExpr env m base = .ok (.int x))
    (hbaseTy : base.ty = STy.u32)
    (hx0 : 0 ≤ x) (hxlt : x < (2 : Int) ^ 32)
    (hcastLit : castVal STy.int STy.u32 (.int (d : Int)) = .ok (.int (d : Int)))
    (hdNorm : Sealean.Val.normalize 32 (d : Int) = (d : Int))
    (hEq : Sealean.Val.normalize 32 (x - (d : Int)) = (res : Int)) :
    Sealean.C.Source.evalExpr env m (.arith SArithOp.sub base (.num d STy.int) STy.u32) =
      .ok (.int (res : Int)) := by
  have h := w1_evalExpr_sub_nat hbase hbaseTy hx0 hxlt hcastLit hdNorm
  rw [hEq] at h
  exact h

private theorem w1_evalExpr_add_nat_to {env : Env} {m : Mem} {base : SExpr}
    {x : Int} {d res : Nat}
    (hbase : Sealean.C.Source.evalExpr env m base = .ok (.int x))
    (hbaseTy : base.ty = STy.u32)
    (hx0 : 0 ≤ x) (hxlt : x < (2 : Int) ^ 32)
    (hcastLit : castVal STy.int STy.u32 (.int (d : Int)) = .ok (.int (d : Int)))
    (hdNorm : Sealean.Val.normalize 32 (d : Int) = (d : Int))
    (hEq : Sealean.Val.normalize 32 (x + (d : Int)) = (res : Int)) :
    Sealean.C.Source.evalExpr env m (.arith SArithOp.add base (.num d STy.int) STy.u32) =
      .ok (.int (res : Int)) := by
  have h := w1_evalExpr_add_nat hbase hbaseTy hx0 hxlt hcastLit hdNorm
  rw [hEq] at h
  exact h

private theorem w1_evalExpr_a_load {D : W1Placement} {env : Env} {m : Mem}
    {blk : Alloc} {v : Val}
    (henva : env "a" = some (.ptr D.a.block D.a.off))
    (hblk : m.blocks D.a.block = some blk)
    (hbo : D.a.off + 4 ≤ blk.size)
    (hload : m.load .u32 D.a.block D.a.off = .ok v) :
    Sealean.C.Source.evalExpr env m
      (.index (.var "a" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32) = .ok v := by
  have ha : Sealean.C.Source.evalExpr env m (.var "a" (STy.ptr STy.u32)) =
      .ok (.ptr D.a.block D.a.off) := by
    simp [Sealean.C.Source.evalExpr, henva]
  exact w1_evalExpr_index_zero ha hblk
    (Nat.le_trans (Nat.le_add_right D.a.off 4) hbo) hload

private theorem w1_evalExpr_b_load {D : W1Placement} {env : Env} {m : Mem}
    {blk : Alloc} {v : Val}
    (henvb : env "b" = some (.ptr D.b.block D.b.off))
    (hblk : m.blocks D.b.block = some blk)
    (hbo : D.b.off + 4 ≤ blk.size)
    (hload : m.load .u32 D.b.block D.b.off = .ok v) :
    Sealean.C.Source.evalExpr env m
      (.index (.var "b" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32) = .ok v := by
  have ha : Sealean.C.Source.evalExpr env m (.var "b" (STy.ptr STy.u32)) =
      .ok (.ptr D.b.block D.b.off) := by
    simp [Sealean.C.Source.evalExpr, henvb]
  exact w1_evalExpr_index_zero ha hblk
    (Nat.le_trans (Nat.le_add_right D.b.off 4) hbo) hload

private theorem w1_storeLValue_a {D : W1Placement} {env : Env} {m : Mem}
    {blk : Alloc} {z : Int}
    (henva : env "a" = some (.ptr D.a.block D.a.off))
    (hblk : m.blocks D.a.block = some blk)
    (hbound : D.a.off + 4 ≤ blk.size) (hal : D.a.off % 4 = 0)
    (hcan : blk.canWrite D.a.off 4 = true)
    (hz0 : 0 ≤ z) (hzlt : z < (2 : Int) ^ 32) :
    Sealean.C.Source.storeLValue env m
      (.index (.var "a" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32)
      STy.u32 (.int z) =
      .ok (w1_storedU32 m blk D.a.block D.a.off z) := by
  have heval : Sealean.C.Source.evalExpr env m (.var "a" (STy.ptr STy.u32)) =
      .ok (.ptr D.a.block D.a.off) := by
    simp [Sealean.C.Source.evalExpr, henva]
  have haddr := w1_evalAddr_index_zero heval hblk
    (Nat.le_trans (Nat.le_add_right D.a.off 4) hbound)
  have hcast : castVal STy.u32 STy.u32 (.int z) = .ok (.int z) :=
    w1_castVal_u32_u32_range hz0 hzlt
  have hchunk : Chunk.ofTy? (STy.u32).target = some .u32 := w1_chunk_u32
  have hstore : m.store .u32 D.a.block D.a.off (.int z) =
      .ok (w1_storedU32 m blk D.a.block D.a.off z) :=
    w1_storeU32_eq hblk hbound hal hcan
  unfold Sealean.C.Source.storeLValue
  simp [SLValue.ty, hcast, haddr, hchunk, hstore]

private theorem w1_storeLValue_b {D : W1Placement} {env : Env} {m : Mem}
    {blk : Alloc} {z : Int}
    (henvb : env "b" = some (.ptr D.b.block D.b.off))
    (hblk : m.blocks D.b.block = some blk)
    (hbound : D.b.off + 4 ≤ blk.size) (hal : D.b.off % 4 = 0)
    (hcan : blk.canWrite D.b.off 4 = true)
    (hz0 : 0 ≤ z) (hzlt : z < (2 : Int) ^ 32) :
    Sealean.C.Source.storeLValue env m
      (.index (.var "b" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32)
      STy.u32 (.int z) =
      .ok (w1_storedU32 m blk D.b.block D.b.off z) := by
  have heval : Sealean.C.Source.evalExpr env m (.var "b" (STy.ptr STy.u32)) =
      .ok (.ptr D.b.block D.b.off) := by
    simp [Sealean.C.Source.evalExpr, henvb]
  have haddr := w1_evalAddr_index_zero heval hblk
    (Nat.le_trans (Nat.le_add_right D.b.off 4) hbound)
  have hcast : castVal STy.u32 STy.u32 (.int z) = .ok (.int z) :=
    w1_castVal_u32_u32_range hz0 hzlt
  have hchunk : Chunk.ofTy? (STy.u32).target = some .u32 := w1_chunk_u32
  have hstore : m.store .u32 D.b.block D.b.off (.int z) =
      .ok (w1_storedU32 m blk D.b.block D.b.off z) :=
    w1_storeU32_eq hblk hbound hal hcan
  unfold Sealean.C.Source.storeLValue
  simp [SLValue.ty, hcast, haddr, hchunk, hstore]

private theorem w1_transfer_two_stores (D : W1Placement) {m : Mem} {x y i d : Nat}
    {blkA : Alloc} (hD : D.WellFormed) (hv : D.toPlacement.Valid m)
    (hblkA : m.blocks D.a.block = some blkA)
    (hboundA : D.a.off + 4 ≤ blkA.size) (halA : D.a.off % 4 = 0)
    (hcanA : blkA.canWrite D.a.off 4 = true)
    (hwa : wordAt m D.a = some (x - i))
    (hwb : wordAt m D.b = some (y + i))
    (hxd : i + d ≤ x) (hyd : y + i + d < 2 ^ 32) (hx32 : x < 2 ^ 32) :
    ∃ (blkB : Alloc) (m1 m2 : Mem),
      m1 = w1_storedU32 m blkA D.a.block D.a.off ((x - (i + d) : Nat) : Int) ∧
      m1.blocks D.b.block = some blkB ∧
      D.b.off + 4 ≤ blkB.size ∧ D.b.off % 4 = 0 ∧
      blkB.canWrite D.b.off 4 = true ∧
      m2 = w1_storedU32 m1 blkB D.b.block D.b.off ((y + i + d : Nat) : Int) ∧
      D.toPlacement.Valid m1 ∧ D.toPlacement.Valid m2 ∧
      wordAt m1 D.a = some (x - (i + d)) ∧
      wordAt m1 D.b = some (y + i) ∧
      wordAt m2 D.a = some (x - (i + d)) ∧
      wordAt m2 D.b = some (y + i + d) ∧
      WithinFootprint m m1 (w1Contract D).footprint ∧
      WithinFootprint m m2 (w1Contract D).footprint := by
  let za : Int := ((x - (i + d) : Nat) : Int)
  let zb : Int := ((y + i + d : Nat) : Int)
  let m1 : Mem := w1_storedU32 m blkA D.a.block D.a.off za
  have hAstore : m.store .u32 D.a.block D.a.off (.int za) = .ok m1 :=
    w1_storeU32_eq hblkA hboundA halA hcanA
  have hv1 : D.toPlacement.Valid m1 := w1_valid_of_store hAstore hv
  obtain ⟨blkB, hblkB, hboundB, halB, hcanB⟩ := w1_b_data hD hv1
  let m2 : Mem := w1_storedU32 m1 blkB D.b.block D.b.off zb
  have hBstore : m1.store .u32 D.b.block D.b.off (.int zb) = .ok m2 :=
    w1_storeU32_eq hblkB hboundB halB hcanB
  have hv2 : D.toPlacement.Valid m2 := w1_valid_of_store hBstore hv1
  have hza0 : 0 ≤ za := by unfold za; exact Int.natCast_nonneg _
  have hzalt : za < (2 : Int) ^ 32 := by
    unfold za
    rw [w1_pow32_cast]
    exact_mod_cast (show x - (i + d) < 2 ^ 32 by omega)
  have hzb0 : 0 ≤ zb := by unfold zb; exact Int.natCast_nonneg _
  have hzblt : zb < (2 : Int) ^ 32 := by
    unfold zb
    rw [w1_pow32_cast]
    exact_mod_cast hyd
  have hwa1 : wordAt m1 D.a = some (x - (i + d)) := by
    have h := w1_wordAt_store_self hblkA hboundA halA hAstore hza0 hzalt
    have htoNat : za.toNat = x - (i + d) := by
      unfold za; exact w1_int_toNat_ofNat _
    simpa [htoNat] using h
  have hwb1 : wordAt m1 D.b = some (y + i) := by
    have h := w1_wordAt_store_other hAstore
      (fun j hj => w1_other_notin_a hD hj)
    rw [h, hwb]
  have hwa2 : wordAt m2 D.a = some (x - (i + d)) := by
    have h := w1_wordAt_store_other hBstore
      (fun j hj => w1_other_notin_b hD hj)
    rw [h, hwa1]
  have hwb2 : wordAt m2 D.b = some (y + i + d) := by
    have h := w1_wordAt_store_self hblkB hboundB halB hBstore hzb0 hzblt
    have htoNat : zb.toNat = y + i + d := by
      unfold zb; exact w1_int_toNat_ofNat _
    simpa [htoNat] using h
  have hfp_a : WithinFootprint m m1 (w1Contract D).footprint := by
    have h := Compare.mem_store_withinFootprint hAstore
    exact h.mono (w1_range_subset_union_a hD)
  have hfp_b : WithinFootprint m1 m2 (w1Contract D).footprint := by
    have h := Compare.mem_store_withinFootprint hBstore
    exact h.mono (w1_range_subset_union_b hD)
  have hfp_ab : WithinFootprint m m2 (w1Contract D).footprint :=
    WithinFootprint.trans hfp_a hfp_b
  refine ⟨blkB, m1, m2, rfl, hblkB, hboundB, halB, hcanB, rfl, hv1, hv2,
    hwa1, hwb1, hwa2, hwb2, hfp_a, hfp_ab⟩

private noncomputable def w1OneIterState (env : Env) (m : Mem) : SState :=
  ⟨env, m, w1Prog, STy.void, w1OneIterBody,
    .loop w1OneCond w1OneIterBody (.seq (.ret none) .stop)⟩

private noncomputable def w1TwoIterState (env : Env) (m : Mem) : SState :=
  ⟨env, m, w1Prog, STy.void, w1TwoIterBody,
    .loop w1TwoCond w1TwoIterBody (.seq (.seq w1TwoCleanupBody (.ret none)) .stop)⟩

private theorem w1_runN_append {s s' : SState} {n : Nat}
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

private theorem w1_halts_of_step {s s' : SState} {o : SOutcome}
    (hstep : SStep s (.step s')) (h : SHaltsTo s' o) : SHaltsTo s o := by
  cases h with
  | ret hrun => exact SHaltsTo.ret (SRunN.step hstep hrun)
  | fault hrun => exact SHaltsTo.fault (SRunN.step hstep hrun)

private theorem w1_halts_of_run {s s' : SState} {n : Nat} {o : SOutcome}
    (hrun : SRunN s n (.step s')) (h : SHaltsTo s' o) : SHaltsTo s o := by
  cases h with
  | ret h' => exact SHaltsTo.ret (w1_runN_append hrun h')
  | fault h' => exact SHaltsTo.fault (w1_runN_append hrun h')

private theorem w1_env_update_i_self (env : Env) (v : Val) :
    (Env.update env "i" v) "i" = some v := by
  unfold Env.update
  simp

private theorem w1_env_update_i_a (env : Env) (v : Val) :
    (Env.update env "i" v) "a" = env "a" := by
  unfold Env.update
  have hne : ("a" : String) ≠ "i" := by decide
  simp [hne]

private theorem w1_env_update_i_b (env : Env) (v : Val) :
    (Env.update env "i" v) "b" = env "b" := by
  unfold Env.update
  have hne : ("b" : String) ≠ "i" := by decide
  simp [hne]

private theorem w1_env_update_i_n (env : Env) (v : Val) :
    (Env.update env "i" v) "n" = env "n" := by
  unfold Env.update
  have hne : ("n" : String) ≠ "i" := by decide
  simp [hne]

private theorem w1_env_update_idem (env : Env) (v w : Val) :
    Env.update (Env.update env "i" v) "i" w = Env.update env "i" w := by
  funext x
  by_cases h : x = "i"
  · subst h
    simp [Env.update]
  · simp [Env.update, h]

private theorem w1_envFor_a (D : W1Placement) (n i : Nat) :
    w1EnvFor D n i "a" = some (.ptr D.a.block D.a.off) := by
  simp [w1EnvFor]

private theorem w1_envFor_b (D : W1Placement) (n i : Nat) :
    w1EnvFor D n i "b" = some (.ptr D.b.block D.b.off) := by
  simp [w1EnvFor]

private theorem w1_envFor_n (D : W1Placement) (n i : Nat) :
    w1EnvFor D n i "n" = some (.int (n : Int)) := by
  simp [w1EnvFor]

private theorem w1_envFor_i (D : W1Placement) (n i : Nat) :
    w1EnvFor D n i "i" = some (.int (i : Int)) := by
  simp [w1EnvFor]

private theorem w1_norm_sub_nat_cast {a d : Nat} (hd : d ≤ a) (ha : a < 2 ^ 32) :
    Sealean.Val.normalize 32 ((a : Int) - (d : Int)) = ((a - d : Nat) : Int) := by
  have hsub : ((a : Int) - (d : Int)) = ((a - d : Nat) : Int) := (Int.ofNat_sub hd).symm
  rw [hsub]
  exact w1_normalize32_eq_of_range (Int.natCast_nonneg _) (by
    rw [w1_pow32_cast]
    exact_mod_cast (show a - d < 2 ^ 32 by omega))

private theorem w1_norm_add_nat_cast {a d : Nat} (ha : a + d < 2 ^ 32) :
    Sealean.Val.normalize 32 ((a : Int) + (d : Int)) = ((a + d : Nat) : Int) := by
  have hadd : ((a : Int) + (d : Int)) = ((a + d : Nat) : Int) := by
    rw [Int.natCast_add]
  rw [hadd]
  exact w1_normalize32_eq_of_range (Int.natCast_nonneg _) (by
    rw [w1_pow32_cast]
    exact_mod_cast ha)

private theorem w1_one_body_prefix (D : W1Placement) {x y n i : Nat} {m0 : Mem}
    {env : Env} {m : Mem}
    (h : w1OneInv D x y n m0 i env m)
    (hguard : evalCond env m w1OneCond = .ok true) :
    ∃ (m2 : Mem),
      w1OneInv D x y n m0 (i + 1)
        (Env.update env "i" (.int ((i + 1 : Nat) : Int))) m2 ∧
      WithinFootprint m m2 (w1Contract D).footprint ∧
      evalCond (Env.update env "i" (.int ((i + 1 : Nat) : Int))) m2 w1OneCond =
        .ok (decide (i + 1 < n)) ∧
      Sealean.C.Source.evalExpr env m2
        (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32) =
        .ok (.int ((i + 1 : Nat) : Int)) ∧
      castVal STy.u32 STy.u32 (.int ((i + 1 : Nat) : Int)) =
        .ok (.int ((i + 1 : Nat) : Int)) ∧
      SRunN (w1OneIterState env m) 4
        (.step ⟨env, m2, w1Prog, STy.void,
          SStmt.assign (SLValue.var "i" STy.u32)
            (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32),
          .loop w1OneCond w1OneIterBody (.seq (.ret none) .stop)⟩) := by
  rcases h with ⟨hD, hv, henva, henvb, henvn, henvi, hile, hnx, hn32, hx32, hy32,
    hyn32, hwa, hwb, hfp0⟩
  have hguardEval := hguard
  rw [w1_evalCond_one henvi henvn (by omega) hn32] at hguardEval
  have hiltn : i < n := by
    have hdec : decide (i < n) = true := Except.ok.inj hguardEval
    exact of_decide_eq_true hdec
  have hi32 : i < 2 ^ 32 := by omega
  have hi1le : i + 1 ≤ n := by omega
  obtain ⟨blkA, hblkA, hboundA, halA, hcanA⟩ := w1_a_data hD hv
  have hxd : i + 1 ≤ x := by omega
  have hyd : y + i + 1 < 2 ^ 32 := by omega
  obtain ⟨blkB, m1, m2, hm1, hblkB, hboundB, halB, hcanB, hm2, hv1, hv2,
    hwa1, hwb1, hwa2, hwb2, hfp_a, hfp_ab⟩ :=
    w1_transfer_two_stores D hD hv hblkA hboundA halA hcanA hwa hwb hxd hyd hx32
  -- evaluate a[0] - 1
  obtain ⟨hloadA0, hxA0, hxAlt⟩ := w1_wordAt_data hwa
  have haLoad0 : Sealean.C.Source.evalExpr env m
      (.index (.var "a" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32) =
      .ok (.int ((x - i : Nat) : Int)) :=
    w1_evalExpr_a_load henva hblkA hboundA hloadA0
  have hEqA : Sealean.Val.normalize 32
      (((x - i : Nat) : Int) - (1 : Int)) = ((x - (i + 1) : Nat) : Int) := by
    have h := w1_norm_sub_nat_cast (a := x - i) (d := 1) (by omega) (by omega)
    have hsub : x - i - 1 = x - (i + 1) := by omega
    rw [hsub] at h
    exact h
  have hevalA : Sealean.C.Source.evalExpr env m
      (SExpr.arith SArithOp.sub
        (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num 1 STy.int) STy.u32) =
      .ok (.int ((x - (i + 1) : Nat) : Int)) :=
    w1_evalExpr_sub_nat_to (base := .index (.var "a" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32)
      (x := ((x - i : Nat) : Int)) (d := 1) (res := x - (i + 1))
      haLoad0 rfl hxA0 hxAlt w1_castVal_int_u32_one w1_normalize32_one hEqA
  have hzA0 : 0 ≤ ((x - (i + 1) : Nat) : Int) := Int.natCast_nonneg _
  have hzAlt : ((x - (i + 1) : Nat) : Int) < (2 : Int) ^ 32 := by
    rw [w1_pow32_cast]
    exact_mod_cast (show x - (i + 1) < 2 ^ 32 by omega)
  have hAstore0 := w1_storeLValue_a (D := D) henva hblkA hboundA halA hcanA
    (z := ((x - (i + 1) : Nat) : Int)) hzA0 hzAlt
  have hAstore : Sealean.C.Source.storeLValue env m
      (.index (.var "a" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32)
      (SExpr.arith SArithOp.sub
        (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num 1 STy.int) STy.u32).ty
      (.int ((x - (i + 1) : Nat) : Int)) = .ok m1 := by
    have htmp := hAstore0
    rw [← hm1] at htmp
    simpa [SExpr.ty] using htmp
  -- evaluate b[0] + 1 on m1
  obtain ⟨hloadB1, hyB0, hyBlt⟩ := w1_wordAt_data hwb1
  have hbLoad1 : Sealean.C.Source.evalExpr env m1
      (.index (.var "b" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32) =
      .ok (.int ((y + i : Nat) : Int)) :=
    w1_evalExpr_b_load henvb hblkB hboundB hloadB1
  have hEqB : Sealean.Val.normalize 32
      (((y + i : Nat) : Int) + (1 : Int)) = ((y + i + 1 : Nat) : Int) :=
    w1_norm_add_nat_cast (a := y + i) (d := 1) hyd
  have hevalB : Sealean.C.Source.evalExpr env m1
      (SExpr.arith SArithOp.add
        (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num 1 STy.int) STy.u32) =
      .ok (.int ((y + i + 1 : Nat) : Int)) :=
    w1_evalExpr_add_nat_to (base := .index (.var "b" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32)
      (x := ((y + i : Nat) : Int)) (d := 1) (res := y + i + 1)
      hbLoad1 rfl hyB0 hyBlt w1_castVal_int_u32_one w1_normalize32_one hEqB
  have hzB0 : 0 ≤ ((y + i + 1 : Nat) : Int) := Int.natCast_nonneg _
  have hzBlt : ((y + i + 1 : Nat) : Int) < (2 : Int) ^ 32 := by
    rw [w1_pow32_cast]
    exact_mod_cast hyd
  have hBstore0 := w1_storeLValue_b (D := D) henvb hblkB hboundB halB hcanB
    (z := ((y + i + 1 : Nat) : Int)) hzB0 hzBlt
  have hBstore : Sealean.C.Source.storeLValue env m1
      (.index (.var "b" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32)
      (SExpr.arith SArithOp.add
        (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num 1 STy.int) STy.u32).ty
      (.int ((y + i + 1 : Nat) : Int)) = .ok m2 := by
    have htmp := hBstore0
    rw [← hm2] at htmp
    simpa [SExpr.ty] using htmp
  -- intermediate steps
  let A : SStmt := SStmt.assign
    (SLValue.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
    (SExpr.arith SArithOp.sub
      (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
      (SExpr.num 1 STy.int) STy.u32)
  let B : SStmt := SStmt.assign
    (SLValue.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
    (SExpr.arith SArithOp.add
      (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
      (SExpr.num 1 STy.int) STy.u32)
  let C : SStmt := SStmt.assign (SLValue.var "i" STy.u32)
    (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32)
  let K : SCont := .loop w1OneCond w1OneIterBody (.seq (.ret none) .stop)
  let s1 : SState := ⟨env, m, w1Prog, STy.void, A, .seq (SStmt.seq B C) K⟩
  let s2 : SState := ⟨env, m1, w1Prog, STy.void, SStmt.seq B C, K⟩
  let s3 : SState := ⟨env, m1, w1Prog, STy.void, B, .seq C K⟩
  let s4 : SState := ⟨env, m2, w1Prog, STy.void, C, K⟩
  have hstep1 : SStep (w1OneIterState env m) (.step s1) := by
    have hs : SStep ⟨env, m, w1Prog, STy.void, SStmt.seq A (SStmt.seq B C), K⟩
        (.step ⟨env, m, w1Prog, STy.void, A, .seq (SStmt.seq B C) K⟩) := SStep.seqStep
    simpa [w1OneIterState, w1OneIterBody, A, B, C, K, s1] using hs
  have hstep2 : SStep s1 (.step s2) := by
    have hs : SStep ⟨env, m, w1Prog, STy.void, A, .seq (SStmt.seq B C) K⟩
        (.step ⟨env, m1, w1Prog, STy.void, SStmt.seq B C, K⟩) :=
      SStep.assignHeap (a := SExpr.var "a" (STy.ptr STy.u32))
        (i := SExpr.num 0 STy.int) (t := STy.u32)
        (e := SExpr.arith SArithOp.sub
          (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.num 1 STy.int) STy.u32)
        (v := .int ((x - (i + 1) : Nat) : Int)) (m' := m1)
        hevalA hAstore SResume.seq
    simpa [A, s1, s2] using hs
  have hstep3 : SStep s2 (.step s3) := by
    have hs : SStep ⟨env, m1, w1Prog, STy.void, SStmt.seq B C, K⟩
        (.step ⟨env, m1, w1Prog, STy.void, B, .seq C K⟩) := SStep.seqStep
    simpa [s2, s3] using hs
  have hstep4 : SStep s3 (.step s4) := by
    have hs : SStep ⟨env, m1, w1Prog, STy.void, B, .seq C K⟩
        (.step ⟨env, m2, w1Prog, STy.void, C, K⟩) :=
      SStep.assignHeap (a := SExpr.var "b" (STy.ptr STy.u32))
        (i := SExpr.num 0 STy.int) (t := STy.u32)
        (e := SExpr.arith SArithOp.add
          (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.num 1 STy.int) STy.u32)
        (v := .int ((y + i + 1 : Nat) : Int)) (m' := m2)
        hevalB hBstore SResume.seq
    simpa [B, s3, s4] using hs
  have hrun4 : SRunN (w1OneIterState env m) 4 (.step s4) :=
    SRunN.step hstep1 (SRunN.step hstep2 (SRunN.step hstep3
      (SRunN.step hstep4 (SRunN.zero s4))))
  -- invariant at i+1
  have hwb2' : wordAt m2 D.b = some (y + (i + 1)) := by
    rw [← Nat.add_assoc y i 1]
    exact hwb2
  have hInv : w1OneInv D x y n m0 (i + 1)
      (Env.update env "i" (.int ((i + 1 : Nat) : Int))) m2 := by
    refine ⟨hD, hv2, ?_, ?_, ?_, ?_, by omega, hnx, hn32, hx32, hy32, hyn32,
      hwa2, hwb2', ?_⟩
    · rw [w1_env_update_i_a]; exact henva
    · rw [w1_env_update_i_b]; exact henvb
    · rw [w1_env_update_i_n]; exact henvn
    · exact w1_env_update_i_self env _
    · exact WithinFootprint.trans hfp0 hfp_ab
  have hguard' : evalCond (Env.update env "i" (.int ((i + 1 : Nat) : Int))) m2 w1OneCond =
      .ok (decide (i + 1 < n)) := by
    have hi' : (Env.update env "i" (.int ((i + 1 : Nat) : Int))) "i" =
        some (.int (((i + 1 : Nat)) : Int)) := w1_env_update_i_self env _
    have hn' : (Env.update env "i" (.int ((i + 1 : Nat) : Int))) "n" =
        some (.int (n : Int)) := by rw [w1_env_update_i_n]; exact henvn
    exact w1_evalCond_one hi' hn' (by omega) hn32
  -- evaluate i + 1 and cast
  have hevalC : Sealean.C.Source.evalExpr env m2
      (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32) =
      .ok (.int ((i + 1 : Nat) : Int)) := by
    have hbase : Sealean.C.Source.evalExpr env m2 (.var "i" STy.u32) =
        .ok (.int (i : Int)) := by simp [Sealean.C.Source.evalExpr, henvi]
    have hEq : Sealean.Val.normalize 32 ((i : Int) + (1 : Int)) = ((i + 1 : Nat) : Int) :=
      w1_norm_add_nat_cast (a := i) (d := 1) (by omega)
    exact w1_evalExpr_add_nat_to (base := .var "i" STy.u32) (x := (i : Int))
      (d := 1) (res := i + 1) hbase rfl (Int.natCast_nonneg i) (by exact_mod_cast hi32)
      w1_castVal_int_u32_one w1_normalize32_one hEq
  have hcastC : castVal STy.u32 STy.u32 (.int ((i + 1 : Nat) : Int)) =
      .ok (.int ((i + 1 : Nat) : Int)) := by
    have h0 : 0 ≤ (((i + 1 : Nat)) : Int) := Int.natCast_nonneg _
    have hlt : (((i + 1 : Nat)) : Int) < (2 : Int) ^ 32 := by
      rw [w1_pow32_cast]; exact_mod_cast (show i + 1 < 2 ^ 32 by omega)
    exact w1_castVal_u32_u32_range h0 hlt
  refine ⟨m2, hInv, hfp_ab, hguard', hevalC, hcastC, ?_⟩
  simpa [s4, C, K] using hrun4

private theorem w1_one_body_run_true (D : W1Placement) {x y n i : Nat} {m0 : Mem}
    {env : Env} {m : Mem}
    (h : w1OneInv D x y n m0 i env m)
    (hguard : evalCond env m w1OneCond = .ok true)
    (hnext : i + 1 < n) :
    ∃ (env' : Env) (m' : Mem),
      env' = Env.update env "i" (.int ((i + 1 : Nat) : Int)) ∧
      SRunN (w1OneIterState env m) 5
        (.step (w1OneIterState env' m')) ∧
      evalCond env' m' w1OneCond = .ok true ∧
      WithinFootprint m m' (w1Contract D).footprint ∧
      w1OneInv D x y n m0 (i + 1) env' m' := by
  obtain ⟨m2, hInv, hfp, hcond, hevalC, hcastC, hrun4⟩ :=
    w1_one_body_prefix D h hguard
  let env' : Env := Env.update env "i" (.int ((i + 1 : Nat) : Int))
  have hguardT : evalCond env' m2 w1OneCond = .ok true := by
    rw [hcond]
    have hdec : decide (i + 1 < n) = true := decide_eq_true_eq.mpr hnext
    rw [hdec]
  have h5 : SStep ⟨env, m2, w1Prog, STy.void,
      SStmt.assign (SLValue.var "i" STy.u32)
        (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32),
      .loop w1OneCond w1OneIterBody (.seq (.ret none) .stop)⟩
      (.step (w1OneIterState env' m2)) := by
    have hres : SResume env' m2 w1Prog STy.void
        (.loop w1OneCond w1OneIterBody (.seq (.ret none) .stop))
        (.step ⟨env', m2, w1Prog, STy.void, w1OneIterBody,
          .loop w1OneCond w1OneIterBody (.seq (.ret none) .stop)⟩) :=
      SResume.loopTrue hguardT
    exact SStep.assignLocal (x := "i") (t := STy.u32)
      (e := SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32)
      (v := .int ((i + 1 : Nat) : Int)) (v' := .int ((i + 1 : Nat) : Int))
      hevalC hcastC hres
  have hrun5 : SRunN (w1OneIterState env m) 5
      (.step (w1OneIterState env' m2)) := by
    have hrun4' : SRunN (w1OneIterState env m) 4
        (.step ⟨env, m2, w1Prog, STy.void,
          SStmt.assign (SLValue.var "i" STy.u32)
            (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32),
          .loop w1OneCond w1OneIterBody (.seq (.ret none) .stop)⟩) := hrun4
    have hrest : SRunN ⟨env, m2, w1Prog, STy.void,
        SStmt.assign (SLValue.var "i" STy.u32)
          (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32),
        .loop w1OneCond w1OneIterBody (.seq (.ret none) .stop)⟩ 1
        (.step (w1OneIterState env' m2)) :=
      SRunN.step h5 (SRunN.zero _)
    have h := w1_runN_append hrun4' hrest
    simpa [Nat.add_comm] using h
  refine ⟨env', m2, rfl, hrun5, hguardT, hfp, by simpa [env'] using hInv⟩

private theorem w1_one_body_run_false (D : W1Placement) {x y n i : Nat} {m0 : Mem}
    {env : Env} {m : Mem}
    (h : w1OneInv D x y n m0 i env m)
    (hguard : evalCond env m w1OneCond = .ok true)
    (heq : i + 1 = n) :
    ∃ (env' : Env) (m' : Mem),
      env' = Env.update env "i" (.int ((i + 1 : Nat) : Int)) ∧
      SRunN (w1OneIterState env m) 5
        (.step ⟨env', m', w1Prog, STy.void, .ret none, .stop⟩) ∧
      evalCond env' m' w1OneCond = .ok false ∧
      WithinFootprint m m' (w1Contract D).footprint ∧
      w1OneInv D x y n m0 (i + 1) env' m' := by
  obtain ⟨m2, hInv, hfp, hcond, hevalC, hcastC, hrun4⟩ :=
    w1_one_body_prefix D h hguard
  let env' : Env := Env.update env "i" (.int ((i + 1 : Nat) : Int))
  have hnot : ¬ (i + 1 < n) := by omega
  have hguardF : evalCond env' m2 w1OneCond = .ok false := by
    rw [hcond]
    have hdec : decide (i + 1 < n) = false := decide_eq_false_iff_not.mpr hnot
    rw [hdec]
  have h5 : SStep ⟨env, m2, w1Prog, STy.void,
      SStmt.assign (SLValue.var "i" STy.u32)
        (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32),
      .loop w1OneCond w1OneIterBody (.seq (.ret none) .stop)⟩
      (.step ⟨env', m2, w1Prog, STy.void, .ret none, .stop⟩) := by
    have hres : SResume env' m2 w1Prog STy.void
        (.loop w1OneCond w1OneIterBody (.seq (.ret none) .stop))
        (.step ⟨env', m2, w1Prog, STy.void, .ret none, .stop⟩) :=
      SResume.loopFalse hguardF SResume.seq
    exact SStep.assignLocal (x := "i") (t := STy.u32)
      (e := SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32)
      (v := .int ((i + 1 : Nat) : Int)) (v' := .int ((i + 1 : Nat) : Int))
      hevalC hcastC hres
  have hrun5 : SRunN (w1OneIterState env m) 5
      (.step ⟨env', m2, w1Prog, STy.void, .ret none, .stop⟩) := by
    have hrun4' : SRunN (w1OneIterState env m) 4
        (.step ⟨env, m2, w1Prog, STy.void,
          SStmt.assign (SLValue.var "i" STy.u32)
            (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32),
          .loop w1OneCond w1OneIterBody (.seq (.ret none) .stop)⟩) := hrun4
    have hrest : SRunN ⟨env, m2, w1Prog, STy.void,
        SStmt.assign (SLValue.var "i" STy.u32)
          (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32),
        .loop w1OneCond w1OneIterBody (.seq (.ret none) .stop)⟩ 1
        (.step ⟨env', m2, w1Prog, STy.void, .ret none, .stop⟩) :=
      SRunN.step h5 (SRunN.zero _)
    have h := w1_runN_append hrun4' hrest
    simpa [Nat.add_comm] using h
  refine ⟨env', m2, rfl, hrun5, hguardF, hfp, by simpa [env'] using hInv⟩

private theorem w1_two_body_prefix (D : W1Placement) {x y n i : Nat} {m0 : Mem}
    {env : Env} {m : Mem}
    (h : w1TwoInv D x y n m0 i env m)
    (hguard : evalCond env m w1TwoCond = .ok true) :
    ∃ (m2 : Mem),
      w1TwoInv D x y n m0 (i + 2)
        (Env.update env "i" (.int ((i + 2 : Nat) : Int))) m2 ∧
      WithinFootprint m m2 (w1Contract D).footprint ∧
      evalCond (Env.update env "i" (.int ((i + 2 : Nat) : Int))) m2 w1TwoCond =
        .ok (decide (i + 3 < n)) ∧
      Sealean.C.Source.evalExpr env m2
        (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 2 STy.int) STy.u32) =
        .ok (.int ((i + 2 : Nat) : Int)) ∧
      castVal STy.u32 STy.u32 (.int ((i + 2 : Nat) : Int)) =
        .ok (.int ((i + 2 : Nat) : Int)) ∧
      SRunN (w1TwoIterState env m) 4
        (.step ⟨env, m2, w1Prog, STy.void,
          SStmt.assign (SLValue.var "i" STy.u32)
            (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 2 STy.int) STy.u32),
          .loop w1TwoCond w1TwoIterBody
            (.seq (.seq w1TwoCleanupBody (.ret none)) .stop)⟩) := by
  rcases h with ⟨hD, hv, henva, henvb, henvn, henvi, hmod, hile, hnx, hn32, hx32,
    hy32, hyn32, hwa, hwb, hfp0⟩
  have hguardEval := hguard
  rw [w1_evalCond_two henvi henvn hmod (by omega) hn32] at hguardEval
  have hi1n : i + 1 < n := by
    have hdec : decide (i + 1 < n) = true := Except.ok.inj hguardEval
    exact of_decide_eq_true hdec
  have hi32 : i < 2 ^ 32 := by omega
  have hi2le : i + 2 ≤ n := by omega
  have hi2_32 : i + 2 < 2 ^ 32 := by omega
  have hmod2 : (i + 2) % 2 = 0 := by
    rw [Nat.add_mod, hmod]
  obtain ⟨blkA, hblkA, hboundA, halA, hcanA⟩ := w1_a_data hD hv
  have hxd : i + 2 ≤ x := by omega
  have hyd : y + i + 2 < 2 ^ 32 := by omega
  obtain ⟨blkB, m1, m2, hm1, hblkB, hboundB, halB, hcanB, hm2, hv1, hv2,
    hwa1, hwb1, hwa2, hwb2, hfp_a, hfp_ab⟩ :=
    w1_transfer_two_stores D hD hv hblkA hboundA halA hcanA hwa hwb hxd hyd hx32
  -- evaluate a[0] - 2
  obtain ⟨hloadA0, hxA0, hxAlt⟩ := w1_wordAt_data hwa
  have haLoad0 : Sealean.C.Source.evalExpr env m
      (.index (.var "a" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32) =
      .ok (.int ((x - i : Nat) : Int)) :=
    w1_evalExpr_a_load henva hblkA hboundA hloadA0
  have hEqA : Sealean.Val.normalize 32
      (((x - i : Nat) : Int) - (2 : Int)) = ((x - (i + 2) : Nat) : Int) := by
    have h := w1_norm_sub_nat_cast (a := x - i) (d := 2) (by omega) (by omega)
    have hsub : x - i - 2 = x - (i + 2) := by omega
    rw [hsub] at h
    exact h
  have hevalA : Sealean.C.Source.evalExpr env m
      (SExpr.arith SArithOp.sub
        (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num 2 STy.int) STy.u32) =
      .ok (.int ((x - (i + 2) : Nat) : Int)) :=
    w1_evalExpr_sub_nat_to (base := .index (.var "a" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32)
      (x := ((x - i : Nat) : Int)) (d := 2) (res := x - (i + 2))
      haLoad0 rfl hxA0 hxAlt w1_castVal_int_u32_two w1_normalize32_two hEqA
  have hzA0 : 0 ≤ ((x - (i + 2) : Nat) : Int) := Int.natCast_nonneg _
  have hzAlt : ((x - (i + 2) : Nat) : Int) < (2 : Int) ^ 32 := by
    rw [w1_pow32_cast]
    exact_mod_cast (show x - (i + 2) < 2 ^ 32 by omega)
  have hAstore0 := w1_storeLValue_a (D := D) henva hblkA hboundA halA hcanA
    (z := ((x - (i + 2) : Nat) : Int)) hzA0 hzAlt
  have hAstore : Sealean.C.Source.storeLValue env m
      (.index (.var "a" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32)
      (SExpr.arith SArithOp.sub
        (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num 2 STy.int) STy.u32).ty
      (.int ((x - (i + 2) : Nat) : Int)) = .ok m1 := by
    have htmp := hAstore0
    rw [← hm1] at htmp
    simpa [SExpr.ty] using htmp
  -- evaluate b[0] + 2 on m1
  obtain ⟨hloadB1, hyB0, hyBlt⟩ := w1_wordAt_data hwb1
  have hbLoad1 : Sealean.C.Source.evalExpr env m1
      (.index (.var "b" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32) =
      .ok (.int ((y + i : Nat) : Int)) :=
    w1_evalExpr_b_load henvb hblkB hboundB hloadB1
  have hEqB : Sealean.Val.normalize 32
      (((y + i : Nat) : Int) + (2 : Int)) = ((y + i + 2 : Nat) : Int) :=
    w1_norm_add_nat_cast (a := y + i) (d := 2) hyd
  have hevalB : Sealean.C.Source.evalExpr env m1
      (SExpr.arith SArithOp.add
        (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num 2 STy.int) STy.u32) =
      .ok (.int ((y + i + 2 : Nat) : Int)) :=
    w1_evalExpr_add_nat_to (base := .index (.var "b" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32)
      (x := ((y + i : Nat) : Int)) (d := 2) (res := y + i + 2)
      hbLoad1 rfl hyB0 hyBlt w1_castVal_int_u32_two w1_normalize32_two hEqB
  have hzB0 : 0 ≤ ((y + i + 2 : Nat) : Int) := Int.natCast_nonneg _
  have hzBlt : ((y + i + 2 : Nat) : Int) < (2 : Int) ^ 32 := by
    rw [w1_pow32_cast]
    exact_mod_cast hyd
  have hBstore0 := w1_storeLValue_b (D := D) henvb hblkB hboundB halB hcanB
    (z := ((y + i + 2 : Nat) : Int)) hzB0 hzBlt
  have hBstore : Sealean.C.Source.storeLValue env m1
      (.index (.var "b" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32)
      (SExpr.arith SArithOp.add
        (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num 2 STy.int) STy.u32).ty
      (.int ((y + i + 2 : Nat) : Int)) = .ok m2 := by
    have htmp := hBstore0
    rw [← hm2] at htmp
    simpa [SExpr.ty] using htmp
  let A : SStmt := SStmt.assign
    (SLValue.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
    (SExpr.arith SArithOp.sub
      (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
      (SExpr.num 2 STy.int) STy.u32)
  let B : SStmt := SStmt.assign
    (SLValue.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
    (SExpr.arith SArithOp.add
      (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
      (SExpr.num 2 STy.int) STy.u32)
  let C : SStmt := SStmt.assign (SLValue.var "i" STy.u32)
    (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 2 STy.int) STy.u32)
  let K : SCont := .loop w1TwoCond w1TwoIterBody
    (.seq (.seq w1TwoCleanupBody (.ret none)) .stop)
  let s1 : SState := ⟨env, m, w1Prog, STy.void, A, .seq (SStmt.seq B C) K⟩
  let s2 : SState := ⟨env, m1, w1Prog, STy.void, SStmt.seq B C, K⟩
  let s3 : SState := ⟨env, m1, w1Prog, STy.void, B, .seq C K⟩
  let s4 : SState := ⟨env, m2, w1Prog, STy.void, C, K⟩
  have hstep1 : SStep (w1TwoIterState env m) (.step s1) := by
    have hs : SStep ⟨env, m, w1Prog, STy.void, SStmt.seq A (SStmt.seq B C), K⟩
        (.step ⟨env, m, w1Prog, STy.void, A, .seq (SStmt.seq B C) K⟩) := SStep.seqStep
    simpa [w1TwoIterState, w1TwoIterBody, A, B, C, K, s1] using hs
  have hstep2 : SStep s1 (.step s2) := by
    have hs : SStep ⟨env, m, w1Prog, STy.void, A, .seq (SStmt.seq B C) K⟩
        (.step ⟨env, m1, w1Prog, STy.void, SStmt.seq B C, K⟩) :=
      SStep.assignHeap (a := SExpr.var "a" (STy.ptr STy.u32))
        (i := SExpr.num 0 STy.int) (t := STy.u32)
        (e := SExpr.arith SArithOp.sub
          (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.num 2 STy.int) STy.u32)
        (v := .int ((x - (i + 2) : Nat) : Int)) (m' := m1)
        hevalA hAstore SResume.seq
    simpa [A, s1, s2] using hs
  have hstep3 : SStep s2 (.step s3) := by
    have hs : SStep ⟨env, m1, w1Prog, STy.void, SStmt.seq B C, K⟩
        (.step ⟨env, m1, w1Prog, STy.void, B, .seq C K⟩) := SStep.seqStep
    simpa [s2, s3] using hs
  have hstep4 : SStep s3 (.step s4) := by
    have hs : SStep ⟨env, m1, w1Prog, STy.void, B, .seq C K⟩
        (.step ⟨env, m2, w1Prog, STy.void, C, K⟩) :=
      SStep.assignHeap (a := SExpr.var "b" (STy.ptr STy.u32))
        (i := SExpr.num 0 STy.int) (t := STy.u32)
        (e := SExpr.arith SArithOp.add
          (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.num 2 STy.int) STy.u32)
        (v := .int ((y + i + 2 : Nat) : Int)) (m' := m2)
        hevalB hBstore SResume.seq
    simpa [B, s3, s4] using hs
  have hrun4 : SRunN (w1TwoIterState env m) 4 (.step s4) :=
    SRunN.step hstep1 (SRunN.step hstep2 (SRunN.step hstep3
      (SRunN.step hstep4 (SRunN.zero s4))))
  have hwb2' : wordAt m2 D.b = some (y + (i + 2)) := by
    rw [← Nat.add_assoc y i 2]
    exact hwb2
  have hInv : w1TwoInv D x y n m0 (i + 2)
      (Env.update env "i" (.int ((i + 2 : Nat) : Int))) m2 := by
    refine ⟨hD, hv2, ?_, ?_, ?_, ?_, ?_, by omega, hnx, hn32, hx32, hy32, hyn32,
      hwa2, hwb2', ?_⟩
    · rw [w1_env_update_i_a]; exact henva
    · rw [w1_env_update_i_b]; exact henvb
    · rw [w1_env_update_i_n]; exact henvn
    · exact w1_env_update_i_self env _
    · exact hmod2
    · exact WithinFootprint.trans hfp0 hfp_ab
  have hi' : (Env.update env "i" (.int ((i + 2 : Nat) : Int))) "i" =
      some (.int ((i + 2 : Nat) : Int)) := w1_env_update_i_self env _
  have hn' : (Env.update env "i" (.int ((i + 2 : Nat) : Int))) "n" =
      some (.int (n : Int)) := by rw [w1_env_update_i_n]; exact henvn
  have hguard' : evalCond (Env.update env "i" (.int ((i + 2 : Nat) : Int))) m2 w1TwoCond =
      .ok (decide (i + 3 < n)) := by
    have hraw := w1_evalCond_two (m := m2) hi' hn' hmod2 (by omega) hn32
    have hidx : (i + 2) + 1 = i + 3 := by omega
    simpa [hidx] using hraw
  have hevalC : Sealean.C.Source.evalExpr env m2
      (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 2 STy.int) STy.u32) =
      .ok (.int ((i + 2 : Nat) : Int)) := by
    have hbase : Sealean.C.Source.evalExpr env m2 (.var "i" STy.u32) =
        .ok (.int (i : Int)) := by simp [Sealean.C.Source.evalExpr, henvi]
    have hEq : Sealean.Val.normalize 32 ((i : Int) + (2 : Int)) = ((i + 2 : Nat) : Int) :=
      w1_norm_add_nat_cast (a := i) (d := 2) hi2_32
    exact w1_evalExpr_add_nat_to (base := .var "i" STy.u32) (x := (i : Int))
      (d := 2) (res := i + 2) hbase rfl (Int.natCast_nonneg i) (by exact_mod_cast hi32)
      w1_castVal_int_u32_two w1_normalize32_two hEq
  have hcastC : castVal STy.u32 STy.u32 (.int ((i + 2 : Nat) : Int)) =
      .ok (.int ((i + 2 : Nat) : Int)) := by
    have h0 : 0 ≤ (((i + 2 : Nat)) : Int) := Int.natCast_nonneg _
    have hlt : (((i + 2 : Nat)) : Int) < (2 : Int) ^ 32 := by
      rw [w1_pow32_cast]; exact_mod_cast hi2_32
    exact w1_castVal_u32_u32_range h0 hlt
  refine ⟨m2, hInv, hfp_ab, hguard', hevalC, hcastC, ?_⟩
  simpa [s4, C, K] using hrun4

private theorem w1_two_body_run_true (D : W1Placement) {x y n i : Nat} {m0 : Mem}
    {env : Env} {m : Mem}
    (h : w1TwoInv D x y n m0 i env m)
    (hguard : evalCond env m w1TwoCond = .ok true)
    (hnext : i + 3 < n) :
    ∃ (env' : Env) (m' : Mem),
      env' = Env.update env "i" (.int ((i + 2 : Nat) : Int)) ∧
      SRunN (w1TwoIterState env m) 5
        (.step (w1TwoIterState env' m')) ∧
      evalCond env' m' w1TwoCond = .ok true ∧
      WithinFootprint m m' (w1Contract D).footprint ∧
      w1TwoInv D x y n m0 (i + 2) env' m' := by
  obtain ⟨m2, hInv, hfp, hcond, hevalC, hcastC, hrun4⟩ :=
    w1_two_body_prefix D h hguard
  let env' : Env := Env.update env "i" (.int ((i + 2 : Nat) : Int))
  have hguardT : evalCond env' m2 w1TwoCond = .ok true := by
    rw [hcond]
    have hdec : decide (i + 3 < n) = true := decide_eq_true_eq.mpr hnext
    rw [hdec]
  have h5 : SStep ⟨env, m2, w1Prog, STy.void,
      SStmt.assign (SLValue.var "i" STy.u32)
        (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 2 STy.int) STy.u32),
      .loop w1TwoCond w1TwoIterBody
        (.seq (.seq w1TwoCleanupBody (.ret none)) .stop)⟩
      (.step (w1TwoIterState env' m2)) := by
    have hres : SResume env' m2 w1Prog STy.void
        (.loop w1TwoCond w1TwoIterBody (.seq (.seq w1TwoCleanupBody (.ret none)) .stop))
        (.step (w1TwoIterState env' m2)) :=
      SResume.loopTrue hguardT
    exact SStep.assignLocal (x := "i") (t := STy.u32)
      (e := SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 2 STy.int) STy.u32)
      (v := .int ((i + 2 : Nat) : Int)) (v' := .int ((i + 2 : Nat) : Int))
      hevalC hcastC hres
  have hrun5 : SRunN (w1TwoIterState env m) 5
      (.step (w1TwoIterState env' m2)) := by
    have hrun4' : SRunN (w1TwoIterState env m) 4
        (.step ⟨env, m2, w1Prog, STy.void,
          SStmt.assign (SLValue.var "i" STy.u32)
            (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 2 STy.int) STy.u32),
          .loop w1TwoCond w1TwoIterBody
            (.seq (.seq w1TwoCleanupBody (.ret none)) .stop)⟩) := hrun4
    have hrest : SRunN ⟨env, m2, w1Prog, STy.void,
        SStmt.assign (SLValue.var "i" STy.u32)
          (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 2 STy.int) STy.u32),
        .loop w1TwoCond w1TwoIterBody
          (.seq (.seq w1TwoCleanupBody (.ret none)) .stop)⟩ 1
        (.step (w1TwoIterState env' m2)) :=
      SRunN.step h5 (SRunN.zero _)
    have h := w1_runN_append hrun4' hrest
    simpa [Nat.add_comm] using h
  refine ⟨env', m2, rfl, hrun5, hguardT, hfp, by simpa [env'] using hInv⟩



theorem w1_one_exit (D : W1Placement) {x y n i : Nat} {m0 : Mem} {env : Env} {m : Mem}
    (h : w1OneInv D x y n m0 i env m) (hguard : evalCond env m w1OneCond = .ok false) :
    i = n ∧ SHaltsTo ⟨env, m, w1Prog, STy.void, .ret none, .stop⟩ (.ret .undef m) ∧
      wordAt m D.a = some (x - n) ∧ wordAt m D.b = some (y + n) ∧
      WithinFootprint m m (w1Contract D).footprint := by
  rcases h with ⟨_hD, _hv, _henva, _henvb, henvn, henvi, hile, _hnx, hn32, _hx32,
    _hy32, _hyn32, hwa, hwb, _hfp0⟩
  have hguardEval := hguard
  rw [w1_evalCond_one henvi henvn (by omega) hn32] at hguardEval
  have hnot : ¬ i < n := by
    have hdec : decide (i < n) = false := Except.ok.inj hguardEval
    exact of_decide_eq_false hdec
  have hiEq : i = n := by omega
  have hstep : SStep ⟨env, m, w1Prog, STy.void, .ret none, .stop⟩ (.ret .undef m) :=
    SStep.retNone rfl (SResumeRet.stop .undef)
  refine ⟨hiEq, SHaltsTo.ret (SRunN.ret hstep), ?_, ?_, ?_⟩
  · simpa [hiEq] using hwa
  · simpa [hiEq] using hwb
  · exact WithinFootprint.refl m _

theorem w1_two_cleanup (D : W1Placement) {x y n i : Nat} {m0 : Mem} {env : Env} {m : Mem}
    (h : w1TwoInv D x y n m0 i env m) (hguard : evalCond env m w1TwoCond = .ok false) :
    ∃ (v : Val) (m' : Mem),
      SHaltsTo ⟨env, m, w1Prog, STy.void, .seq w1TwoCleanupBody (.ret none), .stop⟩
        (.ret v m') ∧
      v = .undef ∧ wordAt m' D.a = some (x - n) ∧ wordAt m' D.b = some (y + n) ∧
      WithinFootprint m m' (w1Contract D).footprint := by
  rcases h with ⟨hD, hv, henva, henvb, henvn, henvi, hmod, hile, hnx, hn32, hx32,
    hy32, hyn32, hwa, hwb, _hfp0⟩
  have hguardEval := hguard
  rw [w1_evalCond_two henvi henvn hmod (by omega) hn32] at hguardEval
  have hnot1 : ¬ (i + 1 < n) := by
    have hdec : decide (i + 1 < n) = false := Except.ok.inj hguardEval
    exact of_decide_eq_false hdec
  have hcondEq : evalCond env m
      (SExpr.cmp SCmpOp.lt (SExpr.var "i" STy.u32) (SExpr.var "n" STy.u32)) =
      .ok (decide (i < n)) := w1_evalCond_one henvi henvn (by omega) hn32
  by_cases hilt : i < n
  · have hieq : i + 1 = n := by omega
    obtain ⟨blkA, hblkA, hboundA, halA, hcanA⟩ := w1_a_data hD hv
    have hxd : i + 1 ≤ x := by omega
    have hyd : y + i + 1 < 2 ^ 32 := by omega
    obtain ⟨blkB, m1, m2, hm1, hblkB, hboundB, halB, hcanB, hm2, hv1, hv2,
      hwa1, hwb1, hwa2, hwb2, hfp_a, hfp_ab⟩ :=
      w1_transfer_two_stores D hD hv hblkA hboundA halA hcanA hwa hwb hxd hyd hx32
    obtain ⟨hloadA0, hxA0, hxAlt⟩ := w1_wordAt_data hwa
    have haLoad0 : Sealean.C.Source.evalExpr env m
        (.index (.var "a" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32) =
        .ok (.int ((x - i : Nat) : Int)) :=
      w1_evalExpr_a_load henva hblkA hboundA hloadA0
    have hEqA : Sealean.Val.normalize 32
        (((x - i : Nat) : Int) - (1 : Int)) = ((x - (i + 1) : Nat) : Int) := by
      have h := w1_norm_sub_nat_cast (a := x - i) (d := 1) (by omega) (by omega)
      have hsub : x - i - 1 = x - (i + 1) := by omega
      rw [hsub] at h
      exact h
    have hevalA : Sealean.C.Source.evalExpr env m
        (SExpr.arith SArithOp.sub
          (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.num 1 STy.int) STy.u32) =
        .ok (.int ((x - (i + 1) : Nat) : Int)) :=
      w1_evalExpr_sub_nat_to
        (base := .index (.var "a" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32)
        (x := ((x - i : Nat) : Int)) (d := 1) (res := x - (i + 1))
        haLoad0 rfl hxA0 hxAlt w1_castVal_int_u32_one w1_normalize32_one hEqA
    have hzA0 : 0 ≤ ((x - (i + 1) : Nat) : Int) := Int.natCast_nonneg _
    have hzAlt : ((x - (i + 1) : Nat) : Int) < (2 : Int) ^ 32 := by
      rw [w1_pow32_cast]
      exact_mod_cast (show x - (i + 1) < 2 ^ 32 by omega)
    have hAstore0 := w1_storeLValue_a (D := D) henva hblkA hboundA halA hcanA
      (z := ((x - (i + 1) : Nat) : Int)) hzA0 hzAlt
    have hAstore : Sealean.C.Source.storeLValue env m
        (.index (.var "a" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32)
        (SExpr.arith SArithOp.sub
          (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.num 1 STy.int) STy.u32).ty
        (.int ((x - (i + 1) : Nat) : Int)) = .ok m1 := by
      have htmp := hAstore0
      rw [← hm1] at htmp
      simpa [SExpr.ty] using htmp
    obtain ⟨hloadB1, hyB0, hyBlt⟩ := w1_wordAt_data hwb1
    have hbLoad1 : Sealean.C.Source.evalExpr env m1
        (.index (.var "b" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32) =
        .ok (.int ((y + i : Nat) : Int)) :=
      w1_evalExpr_b_load henvb hblkB hboundB hloadB1
    have hEqB : Sealean.Val.normalize 32
        (((y + i : Nat) : Int) + (1 : Int)) = ((y + i + 1 : Nat) : Int) :=
      w1_norm_add_nat_cast (a := y + i) (d := 1) hyd
    have hevalB : Sealean.C.Source.evalExpr env m1
        (SExpr.arith SArithOp.add
          (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.num 1 STy.int) STy.u32) =
        .ok (.int ((y + i + 1 : Nat) : Int)) :=
      w1_evalExpr_add_nat_to
        (base := .index (.var "b" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32)
        (x := ((y + i : Nat) : Int)) (d := 1) (res := y + i + 1)
        hbLoad1 rfl hyB0 hyBlt w1_castVal_int_u32_one w1_normalize32_one hEqB
    have hzB0 : 0 ≤ ((y + i + 1 : Nat) : Int) := Int.natCast_nonneg _
    have hzBlt : ((y + i + 1 : Nat) : Int) < (2 : Int) ^ 32 := by
      rw [w1_pow32_cast]
      exact_mod_cast hyd
    have hBstore0 := w1_storeLValue_b (D := D) henvb hblkB hboundB halB hcanB
      (z := ((y + i + 1 : Nat) : Int)) hzB0 hzBlt
    have hBstore : Sealean.C.Source.storeLValue env m1
        (.index (.var "b" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32)
        (SExpr.arith SArithOp.add
          (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.num 1 STy.int) STy.u32).ty
        (.int ((y + i + 1 : Nat) : Int)) = .ok m2 := by
      have htmp := hBstore0
      rw [← hm2] at htmp
      simpa [SExpr.ty] using htmp
    have hevalC : Sealean.C.Source.evalExpr env m2
        (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32) =
        .ok (.int ((i + 1 : Nat) : Int)) := by
      have hbase : Sealean.C.Source.evalExpr env m2 (.var "i" STy.u32) =
          .ok (.int (i : Int)) := by simp [Sealean.C.Source.evalExpr, henvi]
      have hEq : Sealean.Val.normalize 32 ((i : Int) + (1 : Int)) = ((i + 1 : Nat) : Int) :=
        w1_norm_add_nat_cast (a := i) (d := 1) (by omega)
      exact w1_evalExpr_add_nat_to (base := .var "i" STy.u32) (x := (i : Int))
        (d := 1) (res := i + 1) hbase rfl (Int.natCast_nonneg i) (by exact_mod_cast (by omega : i < 2^32))
        w1_castVal_int_u32_one w1_normalize32_one hEq
    have hcastC : castVal STy.u32 STy.u32 (.int ((i + 1 : Nat) : Int)) =
        .ok (.int ((i + 1 : Nat) : Int)) := by
      have h0 : 0 ≤ (((i + 1 : Nat)) : Int) := Int.natCast_nonneg _
      have hlt : (((i + 1 : Nat)) : Int) < (2 : Int) ^ 32 := by
        rw [w1_pow32_cast]; exact_mod_cast (show i + 1 < 2 ^ 32 by omega)
      exact w1_castVal_u32_u32_range h0 hlt
    let A : SStmt := SStmt.assign
      (SLValue.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
      (SExpr.arith SArithOp.sub
        (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num 1 STy.int) STy.u32)
    let B : SStmt := SStmt.assign
      (SLValue.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
      (SExpr.arith SArithOp.add
        (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num 1 STy.int) STy.u32)
    let C : SStmt := SStmt.assign (SLValue.var "i" STy.u32)
      (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32)
    let env' : Env := Env.update env "i" (.int ((i + 1 : Nat) : Int))
    let s0 : SState := ⟨env, m, w1Prog, STy.void, .seq w1TwoCleanupBody (.ret none), .stop⟩
    let s1 : SState := ⟨env, m, w1Prog, STy.void, w1TwoCleanupBody, .seq (.ret none) .stop⟩
    let s2 : SState := ⟨env, m, w1Prog, STy.void, SStmt.seq A (SStmt.seq B C),
      .seq (.ret none) .stop⟩
    let s3 : SState := ⟨env, m, w1Prog, STy.void, A,
      .seq (SStmt.seq B C) (.seq (.ret none) .stop)⟩
    let s4 : SState := ⟨env, m1, w1Prog, STy.void, SStmt.seq B C,
      .seq (.ret none) .stop⟩
    let s5 : SState := ⟨env, m1, w1Prog, STy.void, B, .seq C (.seq (.ret none) .stop)⟩
    let s6 : SState := ⟨env, m2, w1Prog, STy.void, C, .seq (.ret none) .stop⟩
    let s7 : SState := ⟨env', m2, w1Prog, STy.void, .ret none, .stop⟩
    have htrue : decide (i < n) = true := decide_eq_true_eq.mpr hilt
    have hcondT : evalCond env m
        (SExpr.cmp SCmpOp.lt (SExpr.var "i" STy.u32) (SExpr.var "n" STy.u32)) =
        .ok true := by
      rw [hcondEq, htrue]
    have hstep1 : SStep s0 (.step s1) := by
      have hs : SStep ⟨env, m, w1Prog, STy.void, .seq w1TwoCleanupBody (.ret none), .stop⟩
          (.step ⟨env, m, w1Prog, STy.void, w1TwoCleanupBody, .seq (.ret none) .stop⟩) :=
        SStep.seqStep
      simpa [s0, s1] using hs
    have hstep2 : SStep s1 (.step s2) := by
      have hs : SStep ⟨env, m, w1Prog, STy.void, w1TwoCleanupBody, .seq (.ret none) .stop⟩
          (.step ⟨env, m, w1Prog, STy.void, SStmt.seq A (SStmt.seq B C),
            .seq (.ret none) .stop⟩) := by
        have hite : SStep ⟨env, m, w1Prog, STy.void,
            .ite (SExpr.cmp SCmpOp.lt (SExpr.var "i" STy.u32) (SExpr.var "n" STy.u32))
              (SStmt.seq A (SStmt.seq B C)) SStmt.skip,
            .seq (.ret none) .stop⟩
            (.step ⟨env, m, w1Prog, STy.void, SStmt.seq A (SStmt.seq B C),
              .seq (.ret none) .stop⟩) := SStep.iteTrue hcondT
        simpa [w1TwoCleanupBody, A, B, C] using hite
      simpa [s1, s2] using hs
    have hstep3 : SStep s2 (.step s3) := by
      have hs : SStep ⟨env, m, w1Prog, STy.void, SStmt.seq A (SStmt.seq B C),
          .seq (.ret none) .stop⟩
          (.step ⟨env, m, w1Prog, STy.void, A,
            .seq (SStmt.seq B C) (.seq (.ret none) .stop)⟩) := SStep.seqStep
      simpa [s2, s3] using hs
    have hstep4 : SStep s3 (.step s4) := by
      have hs : SStep ⟨env, m, w1Prog, STy.void, A,
          .seq (SStmt.seq B C) (.seq (.ret none) .stop)⟩
          (.step ⟨env, m1, w1Prog, STy.void, SStmt.seq B C,
            .seq (.ret none) .stop⟩) :=
        SStep.assignHeap (a := SExpr.var "a" (STy.ptr STy.u32))
          (i := SExpr.num 0 STy.int) (t := STy.u32)
          (e := SExpr.arith SArithOp.sub
            (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
            (SExpr.num 1 STy.int) STy.u32)
          (v := .int ((x - (i + 1) : Nat) : Int)) (m' := m1)
          hevalA hAstore SResume.seq
      simpa [A, s3, s4] using hs
    have hstep5 : SStep s4 (.step s5) := by
      have hs : SStep ⟨env, m1, w1Prog, STy.void, SStmt.seq B C,
          .seq (.ret none) .stop⟩
          (.step ⟨env, m1, w1Prog, STy.void, B, .seq C (.seq (.ret none) .stop)⟩) :=
        SStep.seqStep
      simpa [s4, s5] using hs
    have hstep6 : SStep s5 (.step s6) := by
      have hs : SStep ⟨env, m1, w1Prog, STy.void, B,
          .seq C (.seq (.ret none) .stop)⟩
          (.step ⟨env, m2, w1Prog, STy.void, C, .seq (.ret none) .stop⟩) :=
        SStep.assignHeap (a := SExpr.var "b" (STy.ptr STy.u32))
          (i := SExpr.num 0 STy.int) (t := STy.u32)
          (e := SExpr.arith SArithOp.add
            (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
            (SExpr.num 1 STy.int) STy.u32)
          (v := .int ((y + i + 1 : Nat) : Int)) (m' := m2)
          hevalB hBstore SResume.seq
      simpa [B, s5, s6] using hs
    have hstep7 : SStep s6 (.step s7) := by
      have hs : SStep ⟨env, m2, w1Prog, STy.void, C,
          .seq (.ret none) .stop⟩
          (.step ⟨env', m2, w1Prog, STy.void, .ret none, .stop⟩) := by
        have hres : SResume env' m2 w1Prog STy.void (.seq (.ret none) .stop)
            (.step ⟨env', m2, w1Prog, STy.void, .ret none, .stop⟩) := SResume.seq
        have hass : SStep ⟨env, m2, w1Prog, STy.void,
            .assign (.var "i" STy.u32)
              (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32),
            .seq (.ret none) .stop⟩
            (.step ⟨env', m2, w1Prog, STy.void, .ret none, .stop⟩) :=
          SStep.assignLocal (x := "i") (t := STy.u32)
            (e := SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32)
            (v := .int ((i + 1 : Nat) : Int)) (v' := .int ((i + 1 : Nat) : Int))
            hevalC hcastC hres
        simpa [C] using hass
      simpa [s6, s7] using hs
    have hstep8 : SStep s7 (.ret .undef m2) :=
      SStep.retNone rfl (SResumeRet.stop .undef)
    have hrun : SRunN s0 8 (.ret .undef m2) :=
      SRunN.step hstep1 (SRunN.step hstep2 (SRunN.step hstep3
        (SRunN.step hstep4 (SRunN.step hstep5 (SRunN.step hstep6
          (SRunN.step hstep7 (SRunN.ret hstep8)))))))
    have hhalts : SHaltsTo s0 (.ret .undef m2) := SHaltsTo.ret hrun
    have hwaN : wordAt m2 D.a = some (x - n) := by
      rw [← hieq]
      exact hwa2
    have hwbN : wordAt m2 D.b = some (y + n) := by
      rw [← hieq, ← Nat.add_assoc y i 1]
      exact hwb2
    exact ⟨.undef, m2, hhalts, rfl, hwaN, hwbN, hfp_ab⟩
  · have hieq : i = n := by omega
    have hdecF : decide (i < n) = false := decide_eq_false_iff_not.mpr hilt
    have hcondF : evalCond env m
        (SExpr.cmp SCmpOp.lt (SExpr.var "i" STy.u32) (SExpr.var "n" STy.u32)) =
        .ok false := by
      rw [hcondEq, hdecF]
    let s0 : SState := ⟨env, m, w1Prog, STy.void, .seq w1TwoCleanupBody (.ret none), .stop⟩
    let s1 : SState := ⟨env, m, w1Prog, STy.void, w1TwoCleanupBody, .seq (.ret none) .stop⟩
    let s2 : SState := ⟨env, m, w1Prog, STy.void, .skip, .seq (.ret none) .stop⟩
    let s3 : SState := ⟨env, m, w1Prog, STy.void, .ret none, .stop⟩
    have hstep1 : SStep s0 (.step s1) := by
      have hs : SStep ⟨env, m, w1Prog, STy.void, .seq w1TwoCleanupBody (.ret none), .stop⟩
          (.step ⟨env, m, w1Prog, STy.void, w1TwoCleanupBody, .seq (.ret none) .stop⟩) :=
        SStep.seqStep
      simpa [s0, s1] using hs
    have hstep2 : SStep s1 (.step s2) := by
      have hits : SStep ⟨env, m, w1Prog, STy.void, w1TwoCleanupBody,
          .seq (.ret none) .stop⟩
          (.step ⟨env, m, w1Prog, STy.void, .skip, .seq (.ret none) .stop⟩) := by
        have hite : SStep ⟨env, m, w1Prog, STy.void,
            .ite (SExpr.cmp SCmpOp.lt (SExpr.var "i" STy.u32) (SExpr.var "n" STy.u32))
              (SStmt.seq (SStmt.assign
                (SLValue.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
                (SExpr.arith SArithOp.sub
                  (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
                  (SExpr.num 1 STy.int) STy.u32))
                (SStmt.seq (SStmt.assign
                  (SLValue.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
                  (SExpr.arith SArithOp.add
                    (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
                    (SExpr.num 1 STy.int) STy.u32))
                  (SStmt.assign (SLValue.var "i" STy.u32)
                    (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32))))
              SStmt.skip, .seq (.ret none) .stop⟩
            (.step ⟨env, m, w1Prog, STy.void, .skip, .seq (.ret none) .stop⟩) :=
          SStep.iteFalse hcondF
        simpa [w1TwoCleanupBody] using hite
      simpa [s1, s2] using hits
    have hstep3 : SStep s2 (.step s3) := by
      have hs : SStep ⟨env, m, w1Prog, STy.void, .skip, .seq (.ret none) .stop⟩
          (.step ⟨env, m, w1Prog, STy.void, .ret none, .stop⟩) :=
        SStep.skipStep SResume.seq
      simpa [s2, s3] using hs
    have hstep4 : SStep s3 (.ret .undef m) :=
      SStep.retNone rfl (SResumeRet.stop .undef)
    have hrun : SRunN s0 4 (.ret .undef m) :=
      SRunN.step hstep1 (SRunN.step hstep2 (SRunN.step hstep3 (SRunN.ret hstep4)))
    have hhalts : SHaltsTo s0 (.ret .undef m) := SHaltsTo.ret hrun
    have hwaN : wordAt m D.a = some (x - n) := by simpa [hieq] using hwa
    have hwbN : wordAt m D.b = some (y + n) := by simpa [hieq] using hwb
    exact ⟨.undef, m, hhalts, rfl, hwaN, hwbN, WithinFootprint.refl m _⟩



open _root_.Iris.Std

private theorem w1i_blockShapeAgree_trans {a b c : Mem}
    (h1 : BlockShapeAgree a b) (h2 : BlockShapeAgree b c) :
    BlockShapeAgree a c := by
  obtain ⟨hn1, hb1⟩ := h1
  obtain ⟨hn2, hb2⟩ := h2
  refine ⟨hn2.trans hn1, ?_⟩
  intro blk
  have h1' := hb1 blk
  have h2' := hb2 blk
  cases ha : a.block? blk with
  | none =>
      cases hb : b.block? blk with
      | none =>
          cases hc : c.block? blk with
          | none => trivial
          | some _ => simp [hb, hc] at h2'
      | some _ => simp [ha, hb] at h1'
  | some ba =>
      cases hb : b.block? blk with
      | none => simp [ha, hb] at h1'
      | some bb =>
          cases hc : c.block? blk with
          | none => simp [hb, hc] at h2'
          | some bc =>
              have e1 := h1'
              have e2 := h2'
              simp only [ha, hb] at e1
              simp only [hb, hc] at e2
              simp only [ha, hc]
              exact ⟨e1.1.trans e2.1, fun o => (e1.2 o).trans (e2.2 o)⟩

private theorem w1i_blockShapeAgree_refl (m : Mem) : BlockShapeAgree m m := by
  refine ⟨rfl, ?_⟩
  intro b
  cases h : m.block? b with
  | none => trivial
  | some blk => exact ⟨rfl, fun _ => rfl⟩

private theorem w1i_blockShapeAgree_cases {snap σ : Mem} (h : BlockShapeAgree snap σ)
    (b : Block) :
    (snap.block? b = none ∧ σ.block? b = none) ∨
    ∃ blk blk', snap.block? b = some blk ∧ σ.block? b = some blk' ∧
      blk.size = blk'.size ∧ ∀ o, blk.writable o = blk'.writable o := by
  have hb := h.2 b
  cases h1 : snap.block? b with
  | none =>
      cases h2 : σ.block? b with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some blk' => simp only [h1, h2] at hb
  | some blk =>
      cases h2 : σ.block? b with
      | none => simp only [h1, h2] at hb
      | some blk' =>
          simp only [h1, h2] at hb
          exact Or.inr ⟨blk, blk', rfl, rfl, hb.1, hb.2⟩


private theorem w1i_interpret_int_zero_mul :
    Ty.interpret (SExpr.num 0 STy.int).ty.target 0 *
      (Ty.sizeOf STy.u32.target : Int) = 0 := by
  have h1 : Ty.interpret .i32 ((0 : Nat) : Int) = 0 := by decide
  have h2 : Ty.sizeOf .u32 = 4 := by decide
  change Ty.interpret .i32 ((0 : Nat) : Int) * ((Ty.sizeOf .u32 : Nat) : Int) = 0
  rw [h1, h2]
  rfl

private theorem w1i_agreesOn_mono {m m' : Mem} {fp fq : Footprint}
    (hsub : ∀ l, l ∈ fp → l ∈ fq) (h : AgreesOn m m' fq) : AgreesOn m m' fp := by
  rcases h with ⟨hn, hb, hc⟩
  exact ⟨hn, hb, fun l hl => hc l (hsub l hl)⟩

private theorem w1i_load_eq_of_agreesOn {m m' : Mem} {c : Chunk} {b : Block} {o : Offset}
    (hbs : BlockShapeAgree m m')
    (hcells : ∀ l ∈ Footprint.range b o c.size,
      m.cell? l.block l.off = m'.cell? l.block l.off) :
    m.load c b o = m'.load c b o := by
  rcases w1i_blockShapeAgree_cases hbs b with ⟨h1, h2⟩ | ⟨blk, blk', h1, h2, hsz, _⟩
  · have h1' : m.blocks b = none := h1
    have h2' : m'.blocks b = none := h2
    simp only [Mem.load, h1', h2']
  · have h1' : m.blocks b = some blk := h1
    have h2' : m'.blocks b = some blk' := h2
    simp only [Mem.load, h1', h2']
    by_cases hout : o + c.size > blk.size
    · have hout' : o + c.size > blk'.size := by rw [← hsz]; exact hout
      simp only [hout, hout', if_true]
    · have hout' : ¬ o + c.size > blk'.size := by rw [← hsz]; exact hout
      by_cases hal : o % c.align ≠ 0
      · simp [hout, hout', hal]
      · simp only [hout, hout', hal, Bool.false_eq_true, if_false]
        have hle : o + c.size ≤ blk.size := Nat.le_of_not_gt hout
        have hlist : (List.range c.size).map (fun i => blk.data (o + i)) =
            (List.range c.size).map (fun i => blk'.data (o + i)) := by
          apply List.map_congr_left
          intro i hi
          have hilt : i < c.size := List.mem_range.mp hi
          have hlt : o + i < o + c.size := Nat.add_lt_add_left hilt o
          have hoilt : o + i < blk.size := Nat.lt_of_lt_of_le hlt hle
          have hoilt' : o + i < blk'.size := by rw [← hsz]; exact hoilt
          have hmem : Loc.mk b (o + i) ∈ Footprint.range b o c.size :=
            Footprint.mem_range_iff.mpr ⟨rfl, Nat.le_add_right o i, hlt⟩
          have hc1 : m.cell? b (o + i) = some (blk.data (o + i)) := by
            simp only [Mem.cell?, h1']
            exact if_pos hoilt
          have hc2 : m'.cell? b (o + i) = some (blk'.data (o + i)) := by
            simp only [Mem.cell?, h2']
            exact if_pos hoilt'
          have hcell := hcells (Loc.mk b (o + i)) hmem
          rw [hc1, hc2] at hcell
          exact Option.some.inj hcell
        simp only [hlist]

private theorem w1i_outcomeTransport_step_same {s a b : SState} {μ : Mem}
    (hnext : μ.next = s.mem.next) (hbs : BlockShapeAgree s.mem μ)
    (henv : b.env = a.env) (hprog : b.prog = a.prog) (hret : b.retTy = a.retTy)
    (hstmt : b.stmt = a.stmt) (hk : b.k = a.k)
    (hamem : a.mem = s.mem) (hbmem : b.mem = μ) :
    OutcomeTransport s (.step a) μ (.step b) Footprint.empty := by
  refine ⟨henv, hprog, hret, hstmt, hk, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbmem, hamem]
    exact hnext
  · rw [hamem, hbmem]
    exact hbs
  · intro l _
    rw [hamem]
  · intro l _
    rw [hbmem]
  · intro l hl
    exact absurd hl (Footprint.mem_empty l)

private theorem w1i_outcomeTransport_step_store {s a b : SState} {μ : Mem} {W : Footprint}
    (hnext : b.mem.next = a.mem.next) (hbs : BlockShapeAgree a.mem b.mem)
    (henv : b.env = a.env) (hprog : b.prog = a.prog) (hret : b.retTy = a.retTy)
    (hstmt : b.stmt = a.stmt) (hk : b.k = a.k)
    (ha : ∀ l : Loc, l ∉ W → a.mem.cell? l.block l.off = s.mem.cell? l.block l.off)
    (hb : ∀ l : Loc, l ∉ W → b.mem.cell? l.block l.off = μ.cell? l.block l.off)
    (hmem : ∀ l : Loc, l ∈ W → b.mem.cell? l.block l.off = a.mem.cell? l.block l.off) :
    OutcomeTransport s (.step a) μ (.step b) W :=
  ⟨henv, hprog, hret, hstmt, hk, hnext, hbs, ha, hb, hmem⟩

private theorem w1i_store_exists_full {m m' : Mem} {c : Chunk} {b : Block} {o : Offset}
    {v : Val} (h : m.store c b o v = .ok m') :
    ∃ blk, m.blocks b = some blk ∧ o + c.size ≤ blk.size ∧ o % c.align = 0 ∧
      m' = { m with blocks := fun x =>
        if x = b then some (blk.writeRange o (c.encode v)) else m.blocks x } := by
  unfold Mem.store at h
  cases hm : m.blocks b with
  | none => simp only [hm] at h; cases h
  | some blk =>
      simp only [hm] at h
      by_cases h1 : o + c.size > blk.size
      · rw [if_pos h1] at h; cases h
      · rw [if_neg h1] at h
        by_cases h2 : o % c.align ≠ 0
        · rw [if_pos h2] at h; cases h
        · rw [if_neg h2] at h
          split at h
          · cases h
          · cases h
            refine ⟨blk, rfl, Nat.le_of_not_gt h1, ?_, rfl⟩
            by_cases hcon : o % c.align = 0
            · exact hcon
            · exact absurd hcon h2

private theorem w1i_store_cell_in_range {m m' : Mem} {c : Chunk} {b : Block} {o j : Offset}
    {v : Val} (h : m.store c b o v = .ok m')
    (hj : o ≤ j ∧ j < o + c.size) :
    m'.cell? b j = some ((c.encode v).getD (j - o) MemVal.undef) := by
  obtain ⟨blk, hblk, hbound, _, hm'⟩ := w1i_store_exists_full h
  subst hm'
  obtain ⟨hjo, hjlt⟩ := hj
  have henc : (c.encode v).length = c.size := by
    cases c <;> cases v <;> simp [Chunk.encode, Chunk.encodeInt, Chunk.size]
  have hnew : ({ m with blocks := fun x =>
      if x = b then some (blk.writeRange o (c.encode v)) else m.blocks x } : Mem).blocks b =
      some (blk.writeRange o (c.encode v)) := by simp
  have hlt : j < (blk.writeRange o (c.encode v)).size := by
    rw [Alloc.writeRange_size]
    exact Nat.lt_of_lt_of_le hjlt hbound
  have hjlen : j - o < (c.encode v).length := by
    rw [henc]
    have hlt' := hjlt
    rw [← Nat.add_sub_of_le hjo] at hlt'
    exact Nat.add_lt_add_iff_left.mp hlt'
  have hdata : (blk.writeRange o (c.encode v)).data j =
      (c.encode v).getD (j - o) MemVal.undef := by
    have hidx : o + (j - o) = j := Nat.add_sub_of_le hjo
    have h := Alloc.writeRange_at blk o (c.encode v) (i := j - o) hjlen
    simpa [hidx] using h
  unfold Mem.cell?
  rw [hnew]
  simp only [hlt, if_true]
  exact congrArg some hdata

private theorem w1i_store_canWrite_of_ok {m m' : Mem} {c : Chunk} {b : Block}
    {o : Offset} {v : Val} (h : m.store c b o v = .ok m') {blk : Alloc}
    (hblk : m.blocks b = some blk) : blk.canWrite o c.size = true := by
  unfold Mem.store at h
  rw [hblk] at h
  dsimp only at h
  by_cases h1 : o + c.size > blk.size
  · rw [if_pos h1] at h; cases h
  · rw [if_neg h1] at h
    by_cases h2 : o % c.align ≠ 0
    · rw [if_pos h2] at h; cases h
    · rw [if_neg h2] at h
      by_cases h3 : (!blk.canWrite o c.size) = true
      · rw [if_pos h3] at h; cases h
      · rw [if_neg h3] at h
        by_cases hc : blk.canWrite o c.size = true
        · exact hc
        · have hc' : (!blk.canWrite o c.size) = true := by simp [hc]
          exact absurd hc' h3

private theorem w1i_store_succeeds {m : Mem} {c : Chunk} {b : Block} {o : Offset}
    {v : Val} {blk : Alloc} (hblk : m.blocks b = some blk)
    (hbound : o + c.size ≤ blk.size) (halign : o % c.align = 0)
    (hcan : blk.canWrite o c.size = true) :
    ∃ m' : Mem, m.store c b o v = .ok m' ∧
      m' = { m with blocks := fun x =>
        if x = b then some (blk.writeRange o (c.encode v)) else m.blocks x } := by
  refine ⟨_, ?_, rfl⟩
  unfold Mem.store
  rw [hblk]
  dsimp only
  rw [if_neg (Nat.not_lt.mpr hbound)]
  rw [if_neg (fun h => h halign)]
  rw [if_neg (by simp [hcan])]

private theorem w1i_store_transport {m μ m' : Mem} {c : Chunk} {b : Block} {o : Offset}
    {v : Val} (hstore : m.store c b o v = .ok m')
    (hbs : BlockShapeAgree m μ) :
    ∃ μ' : Mem, μ.store c b o v = .ok μ' ∧
      BlockShapeAgree m' μ' ∧
      (∀ l : Loc, l ∉ Footprint.range b o c.size →
        μ'.cell? l.block l.off = μ.cell? l.block l.off) ∧
      (∀ l : Loc, l ∈ Footprint.range b o c.size →
        μ'.cell? l.block l.off = m'.cell? l.block l.off) := by
  obtain ⟨blk, hblk, hbound, halign, hm'⟩ := w1i_store_exists_full hstore
  rcases w1i_blockShapeAgree_cases hbs b with ⟨h1, h2⟩ | ⟨b1, b2, h1, h2, hsz, hwr⟩
  · have hboth : m.block? b = some blk := hblk
    rw [hboth] at h1
    cases h1
  · have hboth : m.block? b = some blk := hblk
    rw [hboth] at h1
    injection h1 with hb1
    subst hb1
    have hμblk : μ.blocks b = some b2 := h2
    have hbound' : o + c.size ≤ b2.size := by
      rw [← hsz]
      exact hbound
    have hcan : blk.canWrite o c.size = true := w1i_store_canWrite_of_ok hstore hblk
    have hcan' : b2.canWrite o c.size = true := by
      unfold Alloc.canWrite at hcan ⊢
      rw [List.all_eq_true] at hcan ⊢
      intro i hi
      have hw := hwr (o + i)
      rw [← hw]
      exact hcan i hi
    obtain ⟨μ', hstoreμ, hμ'rec⟩ := w1i_store_succeeds hμblk hbound' halign hcan'
    refine ⟨μ', hstoreμ, ?_, ?_, ?_⟩
    · rw [hm', hμ'rec]
      refine ⟨hbs.1, ?_⟩
      intro x
      by_cases hx : x = b
      · have hmx : ({ m with blocks := fun x =>
            if x = b then some (blk.writeRange o (c.encode v)) else m.blocks x } : Mem).block? x =
            some (blk.writeRange o (c.encode v)) := by simp [Mem.block?, hx]
        have hμx : ({ μ with blocks := fun x =>
            if x = b then some (b2.writeRange o (c.encode v)) else μ.blocks x } : Mem).block? x =
            some (b2.writeRange o (c.encode v)) := by simp [Mem.block?, hx]
        rw [hmx, hμx]
        refine ⟨?_, ?_⟩
        · simpa [Alloc.writeRange_size] using hsz
        · intro o'
          exact hwr o'
      · have hmx : ({ m with blocks := fun x =>
            if x = b then some (blk.writeRange o (c.encode v)) else m.blocks x } : Mem).block? x =
            m.block? x := by simp [Mem.block?, hx]
        have hμx : ({ μ with blocks := fun x =>
            if x = b then some (b2.writeRange o (c.encode v)) else μ.blocks x } : Mem).block? x =
            μ.block? x := by simp [Mem.block?, hx]
        rw [hmx, hμx]
        exact hbs.2 x
    · intro l hl
      have hwf := mem_store_withinFootprint hstoreμ
      exact (hwf.1.1 l.block l.off hl).symm
    · intro l hl
      rw [Footprint.mem_range_iff] at hl
      obtain ⟨hb, hle, hlt⟩ := hl
      have hj : o ≤ l.off ∧ l.off < o + c.size := ⟨hle, hlt⟩
      have h1 := w1i_store_cell_in_range hstore (b := b) (o := o) (j := l.off) hj
      have h2 := w1i_store_cell_in_range hstoreμ (b := b) (o := o) (j := l.off) hj
      rw [hb]
      exact h2.trans h1.symm

private theorem w1i_cell_exists_of_load_u32 {m : Mem} {b : Block} {o : Offset}
    {x0 : Int} (hload : m.load .u32 b o = .ok (.int x0)) {j : Offset}
    (hj : o ≤ j ∧ j < o + Chunk.u32.size) :
    ∃ v, m.cell? b j = some v := by
  unfold Mem.load at hload
  cases hb : m.blocks b with
  | none => simp [hb] at hload
  | some blk =>
      simp only [hb] at hload
      by_cases h1 : o + Chunk.u32.size > blk.size
      · rw [if_pos h1] at hload
        cases hload
      · have hle : o + Chunk.u32.size ≤ blk.size := Nat.le_of_not_lt h1
        have hjlt : j < blk.size := Nat.lt_of_lt_of_le hj.2 hle
        refine ⟨blk.data j, ?_⟩
        unfold Mem.cell?
        rw [hb]
        exact if_pos hjlt

private theorem w1i_wordAt_region_of_heapAgreesOutside_empty {r : Region}
    {m m' : Mem} {x : Nat} (h : HeapAgreesOutside m m' Footprint.empty)
    (hword : wordAt m r = some x) :
    wordAt m' r = some x := by
  have hcells : ∀ l ∈ Footprint.range r.block r.off Chunk.u32.size,
      m.cell? l.block l.off = m'.cell? l.block l.off := by
    intro l _
    exact h.1 l.block l.off (Footprint.mem_empty _)
  have hload := w1i_load_eq_of_agreesOn (m := m) (m' := m') (c := .u32)
    (b := r.block) (o := r.off) ⟨h.2.1, h.2.2⟩ hcells
  unfold wordAt at hword ⊢
  rw [← hload]
  exact hword

private theorem w1i_withinFootprint_of_heapAgreesOutside_empty {m m' m'' : Mem}
    {fp : Footprint} (hwf : WithinFootprint m m' fp)
    (h : HeapAgreesOutside m' m'' Footprint.empty) :
    WithinFootprint m m'' fp := by
  have h2 : WithinFootprint m' m'' fp := by
    refine ⟨?_, ?_⟩
    · exact HeapAgreesOutside.mono h (fun l hl => absurd hl (Footprint.mem_empty l))
    · intro b o hne
      exfalso
      exact hne (h.1 b o (Footprint.mem_empty _))
  exact WithinFootprint.trans hwf h2

private theorem w1i_heapShape2_refl {priv pub : Footprint} {m : Mem}
    (hdisj : priv.Disjoint pub) :
    HeapShape2 priv pub m m := by
  refine ⟨hdisj, ?_, ?_, w1i_blockShapeAgree_refl m, ?_, ?_⟩
  · intro l _; exact Footprint.mem_empty l
  · intro l _; exact Footprint.mem_empty l
  · intro b o _ _ _; rfl
  · intro l _; rfl

private theorem w1i_heapShape2_store {priv pub : Footprint} {snap m m' : Mem}
    {c : Chunk} {b : Block} {o : Offset} {v : Val}
    (hshape : HeapShape2 priv pub snap m)
    (hsub : FootprintSubset (Footprint.range b o c.size) priv)
    (hstore : m.store c b o v = .ok m') :
    HeapShape2 priv pub snap m' := by
  obtain ⟨hdp, hpe1, hpe2, hbsa, hout, hpub⟩ := hshape
  have hwf := mem_store_withinFootprint hstore
  have hnext : m'.next = m.next := hwf.1.2.1
  have hbsmm' : BlockShapeAgree m m' := ⟨hnext, hwf.1.2.2⟩
  refine ⟨hdp, hpe1, hpe2, w1i_blockShapeAgree_trans hbsa hbsmm', ?_, ?_⟩
  · intro b0 o0 hnp hnpub hne
    have hnot : Loc.mk b0 o0 ∉ Footprint.range b o c.size :=
      fun hmem => hnp (hsub _ hmem)
    have hcell := hwf.1.1 b0 o0 hnot
    exact hcell.symm.trans (hout b0 o0 hnp hnpub hne)
  · intro l hl
    have hnp : l ∉ priv := fun hp => hdp l hp hl
    have hnot : l ∉ Footprint.range b o c.size :=
      fun hmem => hnp (hsub _ hmem)
    have hcell := hwf.1.1 l.block l.off hnot
    exact hcell.symm.trans (hpub l hl)

private theorem w1i_cell_exist_store {m m' : Mem} {c : Chunk} {b : Block} {o : Offset}
    {v : Val} (hstore : m.store c b o v = .ok m') {priv : Footprint}
    (hcell : ∀ l ∈ priv, ∃ w, m.cell? l.block l.off = some w) :
    ∀ l ∈ priv, ∃ w, m'.cell? l.block l.off = some w := by
  intro l hl
  have hwf := mem_store_withinFootprint hstore
  by_cases hmem : l ∈ Footprint.range b o c.size
  · rw [Footprint.mem_range_iff] at hmem
    obtain ⟨hb, hle, hlt⟩ := hmem
    have hj : o ≤ l.off ∧ l.off < o + c.size := ⟨hle, hlt⟩
    have hc := w1i_store_cell_in_range hstore (b := b) (o := o) (j := l.off) hj
    exact ⟨_, by rw [hb]; exact hc⟩
  · obtain ⟨w, hw⟩ := hcell l hl
    have h1 := hwf.1.1 l.block l.off hmem
    exact ⟨w, h1.symm.trans hw⟩

private theorem w1i_footprint_closed (D : W1Placement) (hD : D.WellFormed) :
    (w1Contract D).footprint.Closed := by
  have hDa : D.a.footprint = Footprint.range D.a.block D.a.off 4 := by
    unfold Region.footprint
    rw [hD.1]
  have hDb : D.b.footprint = Footprint.range D.b.block D.b.off 4 := by
    unfold Region.footprint
    rw [hD.2.2.1]
  show (D.a.footprint.union D.b.footprint).Closed
  rw [hDa, hDb]
  exact Footprint.Closed.union (Footprint.range_closed _ _ _) (Footprint.range_closed _ _ _)
    (by rw [← hDa, ← hDb]; exact hD.2.2.2.2)

private theorem w1i_footprint_cells (D : W1Placement) {m : Mem} {x y : Nat}
    (hD : D.WellFormed) (hwa : wordAt m D.a = some x) (hwb : wordAt m D.b = some y) :
    ∀ l ∈ (w1Contract D).footprint, ∃ v, m.cell? l.block l.off = some v := by
  have hDa : D.a.footprint = Footprint.range D.a.block D.a.off 4 := by
    unfold Region.footprint
    rw [hD.1]
  have hDb : D.b.footprint = Footprint.range D.b.block D.b.off 4 := by
    unfold Region.footprint
    rw [hD.2.2.1]
  have hloadA : m.load .u32 D.a.block D.a.off = .ok (.int (x : Int)) :=
    (w1_wordAt_data hwa).1
  have hloadB : m.load .u32 D.b.block D.b.off = .ok (.int (y : Int)) :=
    (w1_wordAt_data hwb).1
  intro l hl
  rcases (Footprint.mem_union D.a.footprint D.b.footprint l).mp hl with hla | hlb
  · have hlR : l ∈ Footprint.range D.a.block D.a.off 4 := by rw [← hDa]; exact hla
    rw [Footprint.mem_range_iff] at hlR
    obtain ⟨hb, hle, hlt⟩ := hlR
    obtain ⟨v, hv⟩ := w1i_cell_exists_of_load_u32 hloadA (b := D.a.block) (o := D.a.off)
      (j := l.off) ⟨hle, hlt⟩
    exact ⟨v, by rw [hb]; exact hv⟩
  · have hlR : l ∈ Footprint.range D.b.block D.b.off 4 := by rw [← hDb]; exact hlb
    rw [Footprint.mem_range_iff] at hlR
    obtain ⟨hb, hle, hlt⟩ := hlR
    obtain ⟨v, hv⟩ := w1i_cell_exists_of_load_u32 hloadB (b := D.b.block) (o := D.b.off)
      (j := l.off) ⟨hle, hlt⟩
    exact ⟨v, by rw [hb]; exact hv⟩

private theorem w1i_evalCond_one_irrel (env : Env) (m m' : Mem) :
    evalCond env m' w1OneCond = evalCond env m w1OneCond := rfl

private theorem w1i_evalCond_two_irrel (env : Env) (m m' : Mem) :
    evalCond env m' w1TwoCond = evalCond env m w1TwoCond := rfl

private theorem w1i_evalExpr_add_i_irrel (env : Env) (m m' : Mem) (d : Nat) :
    Sealean.C.Source.evalExpr env m'
      (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
        (SExpr.num d STy.int) STy.u32) =
    Sealean.C.Source.evalExpr env m
      (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
        (SExpr.num d STy.int) STy.u32) := rfl

private theorem w1i_evalExpr_var_load_zero {env : Env} {m : Mem} {x : VarName}
    {ρ : Region} {blk : Alloc} {v : Val}
    (henv : env x = some (.ptr ρ.block ρ.off)) (hblk : m.blocks ρ.block = some blk)
    (hbound : ρ.off + 4 ≤ blk.size) (hload : m.load .u32 ρ.block ρ.off = .ok v) :
    Sealean.C.Source.evalExpr env m
      (SExpr.index (SExpr.var x (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32) =
      .ok v := by
  have ha : Sealean.C.Source.evalExpr env m (SExpr.var x (STy.ptr STy.u32)) =
      .ok (.ptr ρ.block ρ.off) := by
    simp [Sealean.C.Source.evalExpr, henv]
  exact w1_evalExpr_index_zero ha hblk
    (Nat.le_trans (Nat.le_add_right ρ.off 4) hbound) hload

private theorem w1i_exprReads_arith_index {env : Env} {m : Mem} {x : VarName}
    {ρ : Region} {op : SArithOp} {d : Nat} {blk : Alloc}
    (henv : env x = some (.ptr ρ.block ρ.off)) (hblk : m.blocks ρ.block = some blk)
    (hbound : ρ.off + 4 ≤ blk.size) :
    ExprReads env m
      (SExpr.arith op
        (SExpr.index (SExpr.var x (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num d STy.int) STy.u32)
      (((Footprint.empty.union Footprint.empty).union
        (Footprint.range ρ.block ρ.off 4)).union Footprint.empty) := by
  have hpa : m.ptrAdd (.ptr ρ.block ρ.off)
      (Ty.interpret (SExpr.num 0 STy.int).ty.target 0 *
        (Ty.sizeOf STy.u32.target : Int)) =
      .ok (.ptr ρ.block ρ.off) := by
    rw [w1i_interpret_int_zero_mul]
    exact w1_ptrAdd_zero hblk
      (Nat.le_trans (Nat.le_add_right ρ.off 4) hbound)
  have hidx : ExprReads env m
      (SExpr.index (SExpr.var x (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
      ((Footprint.empty.union Footprint.empty).union
        (Footprint.range ρ.block ρ.off 4)) :=
    exprReads_index (env := env) (m := m)
      (a := SExpr.var x (STy.ptr STy.u32)) (i := SExpr.num 0 STy.int) (t := STy.u32)
      (Ra := Footprint.empty) (Ri := Footprint.empty)
      (b := ρ.block) (o := ρ.off) (k := ((0 : Nat) : Int))
      (b' := ρ.block) (o' := ρ.off) (c := Chunk.u32)
      (exprReads_var env m x (STy.ptr STy.u32)) (exprReads_num env m 0 STy.int)
      (by simp [Sealean.C.Source.evalExpr, henv]) rfl hpa w1_chunk_u32
  exact exprReads_arith (env := env) (m := m) (op := op)
    (a := SExpr.index (SExpr.var x (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
    (b := SExpr.num d STy.int) (t := STy.u32)
    hidx (exprReads_num env m d STy.int)

private theorem w1i_evalExpr_dec_region {env : Env} {m : Mem} {x : VarName}
    {ρ : Region} {blk : Alloc} {cur res d : Nat}
    (henv : env x = some (.ptr ρ.block ρ.off))
    (hblk : m.blocks ρ.block = some blk) (hbound : ρ.off + 4 ≤ blk.size)
    (hword : wordAt m ρ = some cur)
    (hCast : castVal STy.int STy.u32 (.int (d : Int)) = .ok (.int (d : Int)))
    (hNorm : Sealean.Val.normalize 32 (d : Int) = (d : Int))
    (hEq : Sealean.Val.normalize 32 ((cur : Int) - (d : Int)) = (res : Int)) :
    Sealean.C.Source.evalExpr env m
      (SExpr.arith SArithOp.sub
        (SExpr.index (SExpr.var x (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num d STy.int) STy.u32) =
      .ok (.int (res : Int)) := by
  obtain ⟨hload, h0, hlt⟩ := w1_wordAt_data (m := m) (r := ρ) hword
  have hbase := w1i_evalExpr_var_load_zero (x := x) (ρ := ρ) henv hblk hbound hload
  exact w1_evalExpr_sub_nat_to
    (base := SExpr.index (SExpr.var x (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
    (x := (cur : Int)) (d := d) (res := res) hbase rfl h0 hlt hCast hNorm hEq

private theorem w1i_evalExpr_inc_region {env : Env} {m : Mem} {x : VarName}
    {ρ : Region} {blk : Alloc} {cur res d : Nat}
    (henv : env x = some (.ptr ρ.block ρ.off))
    (hblk : m.blocks ρ.block = some blk) (hbound : ρ.off + 4 ≤ blk.size)
    (hword : wordAt m ρ = some cur)
    (hCast : castVal STy.int STy.u32 (.int (d : Int)) = .ok (.int (d : Int)))
    (hNorm : Sealean.Val.normalize 32 (d : Int) = (d : Int))
    (hEq : Sealean.Val.normalize 32 ((cur : Int) + (d : Int)) = (res : Int)) :
    Sealean.C.Source.evalExpr env m
      (SExpr.arith SArithOp.add
        (SExpr.index (SExpr.var x (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num d STy.int) STy.u32) =
      .ok (.int (res : Int)) := by
  obtain ⟨hload, h0, hlt⟩ := w1_wordAt_data (m := m) (r := ρ) hword
  have hbase := w1i_evalExpr_var_load_zero (x := x) (ρ := ρ) henv hblk hbound hload
  exact w1_evalExpr_add_nat_to
    (base := SExpr.index (SExpr.var x (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
    (x := (cur : Int)) (d := d) (res := res) hbase rfl h0 hlt hCast hNorm hEq

private theorem w1i_evalExpr_add_i {env : Env} {m : Mem} {cur res d : Nat}
    (henvi : env "i" = some (.int (cur : Int))) (hcur32 : cur < 2 ^ 32)
    (hCast : castVal STy.int STy.u32 (.int (d : Int)) = .ok (.int (d : Int)))
    (hNorm : Sealean.Val.normalize 32 (d : Int) = (d : Int))
    (hEq : Sealean.Val.normalize 32 ((cur : Int) + (d : Int)) = (res : Int)) :
    Sealean.C.Source.evalExpr env m
      (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num d STy.int) STy.u32) =
      .ok (.int (res : Int)) := by
  have hbase : Sealean.C.Source.evalExpr env m (SExpr.var "i" STy.u32) =
      .ok (.int (cur : Int)) := by
    simp [Sealean.C.Source.evalExpr, henvi]
  exact w1_evalExpr_add_nat_to (base := SExpr.var "i" STy.u32)
    (x := (cur : Int)) (d := d) (res := res) hbase rfl
    (Int.natCast_nonneg cur)
    (by rw [w1_pow32_cast]; exact_mod_cast hcur32) hCast hNorm hEq

private theorem w1i_cast_u32_nat {z : Nat} (hz : z < 2 ^ 32) :
    castVal STy.u32 STy.u32 (.int (z : Int)) = .ok (.int (z : Int)) := by
  have h0 : 0 ≤ (z : Int) := Int.natCast_nonneg z
  have hlt : (z : Int) < (2 : Int) ^ 32 := by
    rw [w1_pow32_cast]
    exact_mod_cast hz
  exact w1_castVal_u32_u32_range h0 hlt

private noncomputable def w1i_stepAccess_seq (env : Env) (m : Mem) (p : Program)
    (retTy : STy) (a b : SStmt) (k : SCont) :
    StepAccess ⟨env, m, p, retTy, SStmt.seq a b, k⟩
      (.step ⟨env, m, p, retTy, a, SCont.seq b k⟩) := by
  refine ⟨Footprint.empty, Footprint.empty, SStep.seqStep, ?_⟩
  intro μ hA
  refine ⟨.step ⟨env, μ, p, retTy, a, SCont.seq b k⟩, SStep.seqStep, ?_⟩
  exact w1i_outcomeTransport_step_same
    (s := ⟨env, m, p, retTy, SStmt.seq a b, k⟩)
    (a := ⟨env, m, p, retTy, a, SCont.seq b k⟩)
    (b := ⟨env, μ, p, retTy, a, SCont.seq b k⟩) (μ := μ)
    hA.1.symm hA.2.1 rfl rfl rfl rfl rfl rfl rfl

private noncomputable def w1i_stepAccess_decl_i0 (p : Program) (retTy : STy)
    (env : Env) (m : Mem) (rest : SStmt) (k' : SCont) :
    StepAccess
      ⟨env, m, p, retTy, SStmt.decl "i" STy.u32 (SExpr.num 0 STy.int), SCont.seq rest k'⟩
      (.step ⟨Env.update env "i" (.int 0), m, p, retTy, rest, k'⟩) := by
  have hcast : castVal (SExpr.num 0 STy.int).ty STy.u32 (.int 0) = .ok (.int 0) := by
    simpa [SExpr.ty] using w1_castVal_int_u32_zero
  refine ⟨Footprint.empty, Footprint.empty, ?_, ?_⟩
  · exact SStep.declOk (x := "i") (t := STy.u32) (e := SExpr.num 0 STy.int)
      (v := .int 0) (v' := .int 0) rfl hcast SResume.seq
  · intro μ hA
    refine ⟨.step ⟨Env.update env "i" (.int 0), μ, p, retTy, rest, k'⟩, ?_, ?_⟩
    · exact SStep.declOk (x := "i") (t := STy.u32) (e := SExpr.num 0 STy.int)
        (v := .int 0) (v' := .int 0) rfl hcast SResume.seq
    · exact w1i_outcomeTransport_step_same
        (s := ⟨env, m, p, retTy,
          SStmt.decl "i" STy.u32 (SExpr.num 0 STy.int), SCont.seq rest k'⟩)
        (a := ⟨Env.update env "i" (.int 0), m, p, retTy, rest, k'⟩)
        (b := ⟨Env.update env "i" (.int 0), μ, p, retTy, rest, k'⟩) (μ := μ)
        hA.1.symm hA.2.1 rfl rfl rfl rfl rfl rfl rfl

private noncomputable def w1i_stepAccess_assignHeap_region
    {D : W1Placement} {p : Program} {retTy : STy} {env : Env} {m m' : Mem}
    {rest : SStmt} {k' : SCont} {ρ : Region} {x : VarName} {rhs : SExpr} {z : Int}
    {R : Footprint}
    (hD : D.WellFormed) (hv : D.toPlacement.Valid m)
    (hρmem : ρ ∈ D.toPlacement.writable) (hρlen : ρ.len = 4) (hρal : ρ.off % 4 = 0)
    (henv : env x = some (.ptr ρ.block ρ.off))
    (heval : Sealean.C.Source.evalExpr env m rhs = .ok (.int z))
    (hreads : ExprReads env m rhs R)
    (hcast : castVal rhs.ty
      (SLValue.index (SExpr.var x (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32).ty
      (.int z) = .ok (.int z))
    (hstore : m.store .u32 ρ.block ρ.off (.int z) = .ok m') :
    StepAccess
      ⟨env, m, p, retTy,
        SStmt.assign
          (SLValue.index (SExpr.var x (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32) rhs,
        SCont.seq rest k'⟩
      (.step ⟨env, m', p, retTy, rest, k'⟩) := by
  have hof : Chunk.ofTy? (SLValue.index (SExpr.var x (STy.ptr STy.u32))
      (SExpr.num 0 STy.int) STy.u32).ty.target = some Chunk.u32 := rfl
  refine ⟨R, Footprint.range ρ.block ρ.off 4, ?_, ?_⟩
  · obtain ⟨blk, hblk, hbound, _hal, _hcan⟩ := w1_region_data hv hρmem hρlen hρal
    have hstoreL : Sealean.C.Source.storeLValue env m
        (SLValue.index (SExpr.var x (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        rhs.ty (.int z) = .ok m' := by
      have hevx : Sealean.C.Source.evalExpr env m (SExpr.var x (STy.ptr STy.u32)) =
          .ok (.ptr ρ.block ρ.off) := by simp [Sealean.C.Source.evalExpr, henv]
      have haddr := w1_evalAddr_index_zero (a := SExpr.var x (STy.ptr STy.u32))
        (b := ρ.block) (o := ρ.off) (blk := blk) hevx hblk
        (Nat.le_trans (Nat.le_add_right ρ.off 4) hbound)
      unfold Sealean.C.Source.storeLValue
      simp only [hcast, haddr, hof]
      exact hstore
    exact SStep.assignHeap (v := .int z) heval hstoreL SResume.seq
  · intro μ hA
    obtain ⟨blk, hblk, hbound, _hal, _hcan⟩ := w1_region_data hv hρmem hρlen hρal
    have hbs : BlockShapeAgree m μ := hA.2.1
    have hA_R : AgreesOn m μ R :=
      w1i_agreesOn_mono
        (fun l hl => (Footprint.mem_union R (Footprint.range ρ.block ρ.off 4) l).mpr
          (Or.inl hl)) hA
    have hevalμ : Sealean.C.Source.evalExpr env μ rhs = .ok (.int z) := by
      have h := hreads μ hA_R
      rw [heval] at h
      exact h
    obtain ⟨blk', hblkμ, hsize, _⟩ := w1_blocksAgree_lookup hbs.2 hblk
    have hevxμ : Sealean.C.Source.evalExpr env μ (SExpr.var x (STy.ptr STy.u32)) =
        .ok (.ptr ρ.block ρ.off) := by simp [Sealean.C.Source.evalExpr, henv]
    have haddrμ := w1_evalAddr_index_zero (a := SExpr.var x (STy.ptr STy.u32))
      (b := ρ.block) (o := ρ.off) (blk := blk') hevxμ hblkμ
      (Nat.le_trans (Nat.le_add_right ρ.off 4) (by rw [← hsize]; exact hbound))
    obtain ⟨μ', hstoreμ, hbsm', houtμ, hinμ⟩ := w1i_store_transport hstore hbs
    have hstoreLμ : Sealean.C.Source.storeLValue env μ
        (SLValue.index (SExpr.var x (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        rhs.ty (.int z) = .ok μ' := by
      unfold Sealean.C.Source.storeLValue
      simp only [hcast, haddrμ, hof]
      exact hstoreμ
    refine ⟨.step ⟨env, μ', p, retTy, rest, k'⟩, ?_, ?_⟩
    · exact SStep.assignHeap (v := .int z) hevalμ hstoreLμ SResume.seq
    · have hnext : μ'.next = m'.next := by
        rw [mem_store_next hstoreμ, hbs.1, ← mem_store_next hstore]
      exact w1i_outcomeTransport_step_store
        (s := ⟨env, m, p, retTy,
          SStmt.assign
            (SLValue.index (SExpr.var x (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
            rhs, SCont.seq rest k'⟩)
        (a := ⟨env, m', p, retTy, rest, k'⟩)
        (b := ⟨env, μ', p, retTy, rest, k'⟩) (μ := μ)
        (W := Footprint.range ρ.block ρ.off 4)
        hnext hbsm' rfl rfl rfl rfl rfl
        (fun l hl => (mem_store_withinFootprint hstore).1.1 l.block l.off hl |>.symm)
        (fun l hl => houtμ l hl)
        (fun l hl => hinμ l hl)

private noncomputable def w1i_stepAccess_assignLocal_loopTrue
    {p : Program} {retTy : STy} {env : Env} {m : Mem} {c : SExpr}
    {body : SStmt} {k : SCont} {d : Nat} {v v' : Val}
    (heval : Sealean.C.Source.evalExpr env m
      (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num d STy.int) STy.u32) =
        .ok v)
    (hcast : castVal STy.u32 STy.u32 v = .ok v')
    (hcond : evalCond (Env.update env "i" v') m c = .ok true)
    (hcond_irrel : ∀ (μ : Mem),
      evalCond (Env.update env "i" v') μ c = evalCond (Env.update env "i" v') m c) :
    StepAccess
      ⟨env, m, p, retTy,
        SStmt.assign (SLValue.var "i" STy.u32)
          (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num d STy.int) STy.u32),
        SCont.loop c body k⟩
      (.step ⟨Env.update env "i" v', m, p, retTy, body, SCont.loop c body k⟩) := by
  have hstep : SStep
      ⟨env, m, p, retTy,
        SStmt.assign (SLValue.var "i" STy.u32)
          (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num d STy.int) STy.u32),
        SCont.loop c body k⟩
      (.step ⟨Env.update env "i" v', m, p, retTy, body, SCont.loop c body k⟩) :=
    SStep.assignLocal (x := "i") (t := STy.u32)
      (e := SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
        (SExpr.num d STy.int) STy.u32)
      (v := v) (v' := v') heval hcast (SResume.loopTrue hcond)
  refine ⟨Footprint.empty, Footprint.empty, hstep, ?_⟩
  intro μ hA
  have hevalμ : Sealean.C.Source.evalExpr env μ
      (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num d STy.int) STy.u32) =
      .ok v := by
    have h := w1i_evalExpr_add_i_irrel env m μ d
    rw [h]
    exact heval
  have hcondμ : evalCond (Env.update env "i" v') μ c = .ok true := by
    rw [hcond_irrel μ]
    exact hcond
  refine ⟨.step ⟨Env.update env "i" v', μ, p, retTy, body, SCont.loop c body k⟩, ?_, ?_⟩
  · exact SStep.assignLocal (x := "i") (t := STy.u32)
      (e := SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
        (SExpr.num d STy.int) STy.u32)
      (v := v) (v' := v') hevalμ hcast (SResume.loopTrue hcondμ)
  · exact w1i_outcomeTransport_step_same
      (s := ⟨env, m, p, retTy,
        SStmt.assign (SLValue.var "i" STy.u32)
          (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
            (SExpr.num d STy.int) STy.u32),
        SCont.loop c body k⟩)
      (a := ⟨Env.update env "i" v', m, p, retTy, body, SCont.loop c body k⟩)
      (b := ⟨Env.update env "i" v', μ, p, retTy, body, SCont.loop c body k⟩) (μ := μ)
      hA.1.symm hA.2.1 rfl rfl rfl rfl rfl rfl rfl

private noncomputable def w1i_stepAccess_assignLocal_loopFalse
    {p : Program} {retTy : STy} {env : Env} {m : Mem} {c : SExpr}
    {body : SStmt} {rest : SStmt} {k0 : SCont} {d : Nat} {v v' : Val}
    (heval : Sealean.C.Source.evalExpr env m
      (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num d STy.int) STy.u32) =
        .ok v)
    (hcast : castVal STy.u32 STy.u32 v = .ok v')
    (hcond : evalCond (Env.update env "i" v') m c = .ok false)
    (hcond_irrel : ∀ (μ : Mem),
      evalCond (Env.update env "i" v') μ c = evalCond (Env.update env "i" v') m c) :
    StepAccess
      ⟨env, m, p, retTy,
        SStmt.assign (SLValue.var "i" STy.u32)
          (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num d STy.int) STy.u32),
        SCont.loop c body (SCont.seq rest k0)⟩
      (.step ⟨Env.update env "i" v', m, p, retTy, rest, k0⟩) := by
  have hstep : SStep
      ⟨env, m, p, retTy,
        SStmt.assign (SLValue.var "i" STy.u32)
          (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num d STy.int) STy.u32),
        SCont.loop c body (SCont.seq rest k0)⟩
      (.step ⟨Env.update env "i" v', m, p, retTy, rest, k0⟩) :=
    SStep.assignLocal (x := "i") (t := STy.u32)
      (e := SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
        (SExpr.num d STy.int) STy.u32)
      (v := v) (v' := v') heval hcast
      (SResume.loopFalse hcond (SResume.seq (b := rest) (k := k0)))
  refine ⟨Footprint.empty, Footprint.empty, hstep, ?_⟩
  intro μ hA
  have hevalμ : Sealean.C.Source.evalExpr env μ
      (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num d STy.int) STy.u32) =
      .ok v := by
    have h := w1i_evalExpr_add_i_irrel env m μ d
    rw [h]
    exact heval
  have hcondμ : evalCond (Env.update env "i" v') μ c = .ok false := by
    rw [hcond_irrel μ]
    exact hcond
  refine ⟨.step ⟨Env.update env "i" v', μ, p, retTy, rest, k0⟩, ?_, ?_⟩
  · exact SStep.assignLocal (x := "i") (t := STy.u32)
      (e := SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
        (SExpr.num d STy.int) STy.u32)
      (v := v) (v' := v') hevalμ hcast
      (SResume.loopFalse hcondμ (SResume.seq (b := rest) (k := k0)))
  · exact w1i_outcomeTransport_step_same
      (s := ⟨env, m, p, retTy,
        SStmt.assign (SLValue.var "i" STy.u32)
          (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
            (SExpr.num d STy.int) STy.u32),
        SCont.loop c body (SCont.seq rest k0)⟩)
      (a := ⟨Env.update env "i" v', m, p, retTy, rest, k0⟩)
      (b := ⟨Env.update env "i" v', μ, p, retTy, rest, k0⟩) (μ := μ)
      hA.1.symm hA.2.1 rfl rfl rfl rfl rfl rfl rfl

private noncomputable def w1i_stepAccess_assignLocal_seq
    {p : Program} {retTy : STy} {env : Env} {m : Mem}
    {rest : SStmt} {k0 : SCont} {d : Nat} {v v' : Val}
    (heval : Sealean.C.Source.evalExpr env m
      (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num d STy.int) STy.u32) =
        .ok v)
    (hcast : castVal STy.u32 STy.u32 v = .ok v') :
    StepAccess
      ⟨env, m, p, retTy,
        SStmt.assign (SLValue.var "i" STy.u32)
          (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num d STy.int) STy.u32),
        SCont.seq rest k0⟩
      (.step ⟨Env.update env "i" v', m, p, retTy, rest, k0⟩) := by
  have hstep : SStep
      ⟨env, m, p, retTy,
        SStmt.assign (SLValue.var "i" STy.u32)
          (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num d STy.int) STy.u32),
        SCont.seq rest k0⟩
      (.step ⟨Env.update env "i" v', m, p, retTy, rest, k0⟩) :=
    SStep.assignLocal (x := "i") (t := STy.u32)
      (e := SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
        (SExpr.num d STy.int) STy.u32)
      (v := v) (v' := v') heval hcast (SResume.seq (b := rest) (k := k0))
  refine ⟨Footprint.empty, Footprint.empty, hstep, ?_⟩
  intro μ hA
  have hevalμ : Sealean.C.Source.evalExpr env μ
      (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num d STy.int) STy.u32) =
      .ok v := by
    have h := w1i_evalExpr_add_i_irrel env m μ d
    rw [h]
    exact heval
  refine ⟨.step ⟨Env.update env "i" v', μ, p, retTy, rest, k0⟩, ?_, ?_⟩
  · exact SStep.assignLocal (x := "i") (t := STy.u32)
      (e := SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
        (SExpr.num d STy.int) STy.u32)
      (v := v) (v' := v') hevalμ hcast (SResume.seq (b := rest) (k := k0))
  · exact w1i_outcomeTransport_step_same
      (s := ⟨env, m, p, retTy,
        SStmt.assign (SLValue.var "i" STy.u32)
          (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
            (SExpr.num d STy.int) STy.u32),
        SCont.seq rest k0⟩)
      (a := ⟨Env.update env "i" v', m, p, retTy, rest, k0⟩)
      (b := ⟨Env.update env "i" v', μ, p, retTy, rest, k0⟩) (μ := μ)
      hA.1.symm hA.2.1 rfl rfl rfl rfl rfl rfl rfl

private noncomputable def w1i_stepAccess_ite_oneCond_true
    {p : Program} {retTy : STy} {env : Env} {m : Mem} {t e : SStmt} {k : SCont}
    (hcond : evalCond env m w1OneCond = .ok true) :
    StepAccess ⟨env, m, p, retTy, SStmt.ite w1OneCond t e, k⟩
      (.step ⟨env, m, p, retTy, t, k⟩) := by
  refine ⟨Footprint.empty, Footprint.empty, SStep.iteTrue hcond, ?_⟩
  intro μ hA
  have hcondμ : evalCond env μ w1OneCond = .ok true := by
    rw [w1i_evalCond_one_irrel env m μ]
    exact hcond
  refine ⟨.step ⟨env, μ, p, retTy, t, k⟩, SStep.iteTrue hcondμ, ?_⟩
  exact w1i_outcomeTransport_step_same
    (s := ⟨env, m, p, retTy, SStmt.ite w1OneCond t e, k⟩)
    (a := ⟨env, m, p, retTy, t, k⟩)
    (b := ⟨env, μ, p, retTy, t, k⟩) (μ := μ)
    hA.1.symm hA.2.1 rfl rfl rfl rfl rfl rfl rfl

private noncomputable def w1i_stepAccess_ite_oneCond_false
    {p : Program} {retTy : STy} {env : Env} {m : Mem} {t e : SStmt} {k : SCont}
    (hcond : evalCond env m w1OneCond = .ok false) :
    StepAccess ⟨env, m, p, retTy, SStmt.ite w1OneCond t e, k⟩
      (.step ⟨env, m, p, retTy, e, k⟩) := by
  refine ⟨Footprint.empty, Footprint.empty, SStep.iteFalse hcond, ?_⟩
  intro μ hA
  have hcondμ : evalCond env μ w1OneCond = .ok false := by
    rw [w1i_evalCond_one_irrel env m μ]
    exact hcond
  refine ⟨.step ⟨env, μ, p, retTy, e, k⟩, SStep.iteFalse hcondμ, ?_⟩
  exact w1i_outcomeTransport_step_same
    (s := ⟨env, m, p, retTy, SStmt.ite w1OneCond t e, k⟩)
    (a := ⟨env, m, p, retTy, e, k⟩)
    (b := ⟨env, μ, p, retTy, e, k⟩) (μ := μ)
    hA.1.symm hA.2.1 rfl rfl rfl rfl rfl rfl rfl

private noncomputable def w1i_stepAccess_retNone (env : Env) (m : Mem) (p : Program)
    (retTy : STy) (hrt : retTy = STy.void) :
    StepAccess ⟨env, m, p, retTy, SStmt.ret none, .stop⟩ (.ret .undef m) := by
  have hres : SResumeRet env m p retTy .stop .undef (.ret .undef m) :=
    SResumeRet.stop (env := env) (m := m) (p := p) (retTy := retTy) .undef
  refine ⟨Footprint.empty, Footprint.empty, SStep.retNone hrt hres, ?_⟩
  intro μ hA
  have hresμ : SResumeRet env μ p retTy .stop .undef (.ret .undef μ) :=
    SResumeRet.stop (env := env) (m := μ) (p := p) (retTy := retTy) .undef
  exact ⟨.ret .undef μ, SStep.retNone hrt hresμ, rfl⟩

private theorem w1_pre_decomp {D : W1Placement} {args : List Val} {m : Mem}
    (h : (w1Contract D).pre args m) :
    ∃ (ab ao bb bo : Nat) (n : Int) (x y : Nat),
      args = [.ptr ab ao, .ptr bb bo, .int n] ∧
      ab = D.a.block ∧ ao = D.a.off ∧ bb = D.b.block ∧ bo = D.b.off ∧
      D.WellFormed ∧ D.toPlacement.Valid m ∧
      0 ≤ n ∧ n < (2 : Int) ^ 32 ∧
      wordAt m D.a = some x ∧ wordAt m D.b = some y ∧
      x + y < 2 ^ 32 ∧ n.toNat ≤ x := by
  unfold w1Contract at h
  rcases h with ⟨hD, hv, hargs⟩
  split at hargs
  · rename_i ab ao bb bo n
    rcases hargs with ⟨hab, hao, hbb, hbo, hn0, hnlt, x, y, hwx, hwy, hsum, hnx⟩
    exact ⟨ab, ao, bb, bo, n, x, y, rfl, hab, hao, hbb, hbo, hD, hv,
      hn0, hnlt, hwx, hwy, hsum, hnx⟩
  · exact False.elim hargs

private def w1OneGhost (D : W1Placement) (x y n : Nat) (m0 : Mem) : LoopGhost Nat :=
  { inv := fun g env m => w1OneInv D x y n m0 g env m
    rank := fun g _ _ => n - g }

private noncomputable def w1i_stepAccess_skip_seq (env : Env) (m : Mem) (p : Program)
    (retTy : STy) (rest : SStmt) (k : SCont) :
    StepAccess ⟨env, m, p, retTy, SStmt.skip, SCont.seq rest k⟩
      (.step ⟨env, m, p, retTy, rest, k⟩) := by
  have hstep : SStep ⟨env, m, p, retTy, SStmt.skip, SCont.seq rest k⟩
      (.step ⟨env, m, p, retTy, rest, k⟩) := SStep.skipStep SResume.seq
  refine ⟨Footprint.empty, Footprint.empty, hstep, ?_⟩
  intro μ hA
  refine ⟨.step ⟨env, μ, p, retTy, rest, k⟩, SStep.skipStep SResume.seq, ?_⟩
  exact w1i_outcomeTransport_step_same
    (s := ⟨env, m, p, retTy, SStmt.skip, SCont.seq rest k⟩)
    (a := ⟨env, m, p, retTy, rest, k⟩)
    (b := ⟨env, μ, p, retTy, rest, k⟩) (μ := μ)
    hA.1.symm hA.2.1 rfl rfl rfl rfl rfl rfl rfl

private def w1TwoGhost (D : W1Placement) (x y n : Nat) (m0 : Mem) : LoopGhost Nat :=
  { inv := fun g env m => w1TwoInv D x y n m0 g env m
    rank := fun g _ _ => n - g }

private theorem w1i_post_of_final_words {D : W1Placement} {args : List Val} {m : Mem}
    {x y nn : Nat}
    (hargs : args = [.ptr D.a.block D.a.off, .ptr D.b.block D.b.off, .int (nn : Int)])
    (hwa : wordAt m D.a = some x) (hwb : wordAt m D.b = some y)
    {mcur mstar : Mem} (hwaF : wordAt mcur D.a = some (x - nn))
    (hwbF : wordAt mcur D.b = some (y + nn))
    (hwf : WithinFootprint m mcur (w1Contract D).footprint)
    (hagree : HeapAgreesOutside mcur mstar Footprint.empty) :
    (w1Contract D).post args m .undef mstar ∧
      Compare.WithinFootprint m mstar (w1Contract D).footprint := by
  constructor
  · unfold w1Contract
    rw [hargs]
    dsimp only
    refine ⟨x, y, hwa, hwb, ?_, ?_, rfl⟩
    · rw [w1_int_toNat_ofNat nn]
      exact w1i_wordAt_region_of_heapAgreesOutside_empty hagree hwaF
    · rw [w1_int_toNat_ofNat nn]
      exact w1i_wordAt_region_of_heapAgreesOutside_empty hagree hwbF
  · exact w1i_withinFootprint_of_heapAgreesOutside_empty hwf hagree

private theorem w1i_condReads_one (env : Env) (m : Mem) :
    CondReads env m w1OneCond (Footprint.empty.union Footprint.empty) :=
  condReads_cmp (env := env) (m := m) (op := SCmpOp.lt)
    (a := SExpr.var "i" STy.u32) (b := SExpr.var "n" STy.u32)
    (Ra := Footprint.empty) (Rb := Footprint.empty)
    (exprReads_var env m "i" STy.u32) (exprReads_var env m "n" STy.u32)

private theorem w1i_condReads_two (env : Env) (m : Mem) :
    CondReads env m w1TwoCond
      ((Footprint.empty.union Footprint.empty).union Footprint.empty) :=
  condReads_cmp (env := env) (m := m) (op := SCmpOp.lt)
    (a := SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
      (SExpr.num 1 STy.int) STy.u32)
    (b := SExpr.var "n" STy.u32)
    (Ra := Footprint.empty.union Footprint.empty) (Rb := Footprint.empty)
    (exprReads_arith (env := env) (m := m) (op := SArithOp.add)
      (a := SExpr.var "i" STy.u32) (b := SExpr.num 1 STy.int) (t := STy.u32)
      (Ra := Footprint.empty) (Rb := Footprint.empty)
      (exprReads_var env m "i" STy.u32) (exprReads_num env m 1 STy.int))
    (exprReads_var env m "n" STy.u32)

/-! ## W1 one-at-a-time unary TWP contract -/

theorem w1_one_TWPFor (D : W1Placement) (args : List Val) (m : Mem)
    (hpre : (w1Contract D).pre args m) :
    TWPFor Compare.Iris.HeapGF (Expr.initExpr w1OneFunc w1Prog args) m
      (fun r => (w1Contract D).post args m r.v r.mem ∧
        Compare.WithinFootprint m r.mem (w1Contract D).footprint) := by
  intro hlc
  obtain ⟨ab, ao, bb, bo, nInt, x, y, hargsEq, hab, hao, hbb, hbo, hD, hv,
    hn0, hnlt, hwa, hwb, hsum, hnx⟩ := w1_pre_decomp hpre
  let nn : Nat := nInt.toNat
  have hnInt : ((nn : Nat) : Int) = nInt := Int.toNat_of_nonneg hn0
  have hargsList : args = [.ptr D.a.block D.a.off, .ptr D.b.block D.b.off, .int (nn : Int)] := by
    rw [hargsEq, hab, hao, hbb, hbo, ← hnInt]
  have hnn32 : nn < 2 ^ 32 := by
    have hI : (nn : Int) < ((2 ^ 32 : Nat) : Int) := by
      rw [hnInt, ← w1_pow32_cast]
      exact hnlt
    exact_mod_cast hI
  have hnnx : nn ≤ x := by simpa [nn] using hnx
  have hx32 : x < 2 ^ 32 := by omega
  have hy32 : y < 2 ^ 32 := by omega
  have hyn32 : y + nn < 2 ^ 32 := by omega
  let envP : Env := Sealean.C.Source.bindParams w1OneFunc.params args
  let envI : Env := Env.update envP "i" (.int 0)
  have henvP_a : envP "a" = some (.ptr D.a.block D.a.off) := by
    dsimp only [envP]
    rw [hargsList]
    simp [w1OneFunc, Sealean.C.Source.bindParams]
  have henvP_b : envP "b" = some (.ptr D.b.block D.b.off) := by
    dsimp only [envP]
    rw [hargsList]
    simp [w1OneFunc, Sealean.C.Source.bindParams]
  have henvP_n : envP "n" = some (.int (nn : Int)) := by
    dsimp only [envP]
    rw [hargsList]
    simp [w1OneFunc, Sealean.C.Source.bindParams]
  have henvI_a : envI "a" = some (.ptr D.a.block D.a.off) := by
    dsimp only [envI]
    rw [w1_env_update_i_a]
    exact henvP_a
  have henvI_b : envI "b" = some (.ptr D.b.block D.b.off) := by
    dsimp only [envI]
    rw [w1_env_update_i_b]
    exact henvP_b
  have henvI_n : envI "n" = some (.int (nn : Int)) := by
    dsimp only [envI]
    rw [w1_env_update_i_n]
    exact henvP_n
  have henvI_i : envI "i" = some (.int 0) := by
    dsimp only [envI]
    exact w1_env_update_i_self envP (.int 0)
  have hclosed : (w1Contract D).footprint.Closed := w1i_footprint_closed D hD
  have hcell : ∀ l ∈ (w1Contract D).footprint, ∃ v, m.cell? l.block l.off = some v :=
    w1i_footprint_cells D hD hwa hwb
  have hshape0 : HeapShape2 (w1Contract D).footprint Footprint.empty m m :=
    w1i_heapShape2_refl (by intro l _ hl; exact Footprint.mem_empty l hl)
  have hInit : w1OneInv D x y nn m 0 envI m := by
    refine ⟨hD, hv, henvI_a, henvI_b, henvI_n, ?_, by omega, hnnx, hnn32,
      hx32, hy32, hyn32, ?_, ?_, ?_⟩
    · simpa using henvI_i
    · simpa using hwa
    · simpa using hwb
    · exact WithinFootprint.refl m _
  let φ : SourceResult → Prop := fun r =>
    (w1Contract D).post args m r.v r.mem ∧
      Compare.WithinFootprint m r.mem (w1Contract D).footprint
  iintro %Hinv
  letI : Iris.InvGS_gen hlc HeapGF := Hinv
  imod (heap_init (hlc := hlc) m (w1Contract D).footprint hclosed hcell) with
    ⟨%γ, %M0, Hauth, Hown, %hfacts⟩
  have hcont0 : CellContents M0 m := hfacts.2.1
  have hdom0 : CellDomain M0 (w1Contract D).footprint := hfacts.2.2
  let stateI := physStateI γ (w1Contract D).footprint Footprint.empty Footprint.empty m
  iexists stateI, (fun _ => iprop(True)), (fun _ _ _ _ => Iris.fupd_intro)
  dsimp only
  imodintro
  letI iG : Iris.IrisGS_gen hlc Compare.Iris.Expr HeapGF :=
    { stateInterp := stateI
      invGS := Hinv
      numLatersPerStep := fun _ => 0
      forkPost := fun _ => iprop(True)
      stateInterp_mono := fun _ _ _ _ => Iris.fupd_intro }
  have hSI : StateIso iG γ (w1Contract D).footprint Footprint.empty m :=
    fun _ _ _ _ => rfl
  have hPost : ∀ {μ mstar : Mem} {env' : Env} {i : Nat},
      w1OneInv D x y nn m i env' μ →
      evalCond env' μ w1OneCond = .ok false →
      HeapAgreesOutside μ mstar Footprint.empty →
      φ ⟨.undef, mstar⟩ := by
    intro μ mstar env' i hinv hg hagree
    obtain ⟨_, _, hwaF, hwbF, _⟩ := w1_one_exit D hinv hg
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hwf0⟩ := hinv
    exact w1i_post_of_final_words hargsList hwa hwb hwaF hwbF hwf0 hagree
  have hRetWP : ∀ (env' : Env) (μ : Mem) (M : HeapMap) (i : Nat),
      w1OneInv D x y nn m i env' μ →
      evalCond env' μ w1OneCond = .ok false →
      HeapShape2 (w1Contract D).footprint Footprint.empty m μ →
      CellDomain M (w1Contract D).footprint →
      CellContents M μ →
      heapOwn γ M -∗
        WP (Expr.runningExpr ⟨env', μ, w1Prog, STy.void, SStmt.ret none, SCont.stop⟩) @
          Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }] := by
    intro env' μ M i hinv hg hshape hdom hcont
    have hacc : StepAccess
        ⟨env', μ, w1Prog, STy.void, SStmt.ret none, SCont.stop⟩ (.ret .undef μ) :=
      w1i_stepAccess_retNone env' μ w1Prog STy.void rfl
    exact twp_step_return (hlc := hlc) (iG := iG) (γ := γ)
      (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
      (M := M) (s := ⟨env', μ, w1Prog, STy.void, SStmt.ret none, SCont.stop⟩)
      (v := .undef) (m' := μ) (φ := φ)
      hSI hshape hdom hcont hacc (fun mstar ha => hPost hinv hg ha)
  have hGuardOne : ∀ g env' μ, w1OneInv D x y nn m g env' μ →
      ∃ b : Bool, evalCond env' μ w1OneCond = .ok b := by
    intro g env' μ hinv
    obtain ⟨_, _, _, _, henvn', henvi', hile', _, hn32', _, _, _, _, _, _⟩ := hinv
    exact ⟨decide (g < nn), w1_evalCond_one (m := μ) henvi' henvn' (by omega) hn32'⟩
  have hTrueAccessOne : ∀ g env' μ,
      w1OneInv D x y nn m g env' μ →
      evalCond env' μ w1OneCond = .ok true →
      StepAccess
        (loopHeadState w1Prog STy.void w1OneCond w1OneIterBody
          (.seq (.ret none) .stop) env' μ)
        (.step (loopBodyState w1Prog STy.void w1OneCond w1OneIterBody
          (.seq (.ret none) .stop) env' μ)) := by
    intro g env' μ hinv hg
    exact stepAccess_loop_true (p := w1Prog) (retTy := STy.void)
      (c := w1OneCond) (body := w1OneIterBody) (k := .seq (.ret none) .stop)
      hg (w1i_condReads_one env' μ)
  have hFalseOne : ∀ g env' μ M,
      w1OneInv D x y nn m g env' μ →
      HeapShape2 (w1Contract D).footprint Footprint.empty m μ →
      CellDomain M (w1Contract D).footprint →
      CellContents M μ →
      evalCond env' μ w1OneCond = .ok false →
      ∃ s' : SState,
        SResume env' μ w1Prog STy.void (.seq (.ret none) .stop) (.step s') ∧
        HeapShape2 (w1Contract D).footprint Footprint.empty m s'.mem ∧
        CellDomain M (w1Contract D).footprint ∧
        CellContents M s'.mem ∧
        Nonempty (StepAccess
          (loopHeadState w1Prog STy.void w1OneCond w1OneIterBody
            (.seq (.ret none) .stop) env' μ) (.step s')) ∧
        (heapOwn γ M -∗
          WP (Expr.runningExpr s') @ Iris.Stuckness.NotStuck ;
            ⊤ [{ r, iprop(⌜φ r⌝) }]) := by
    intro g env' μ M hinv hshape hdom hcont hg
    refine ⟨⟨env', μ, w1Prog, STy.void, SStmt.ret none, SCont.stop⟩,
      SResume.seq, hshape, hdom, hcont, ?_, ?_⟩
    · exact ⟨stepAccess_loop_false_seq (p := w1Prog) (retTy := STy.void)
        (c := w1OneCond) (body := w1OneIterBody) (rest := SStmt.ret none)
        (k := SCont.stop) hg (w1i_condReads_one env' μ)⟩
    · exact hRetWP env' μ M g hinv hg hshape hdom hcont
  have hBodyOne : ∀ g env' μ M,
      w1OneInv D x y nn m g env' μ →
      HeapShape2 (w1Contract D).footprint Footprint.empty m μ →
      CellDomain M (w1Contract D).footprint →
      CellContents M μ →
      evalCond env' μ w1OneCond = .ok true →
      (∀ g' env'' m'' M',
        w1OneInv D x y nn m g' env'' m'' →
        nn - g' < nn - g →
        HeapShape2 (w1Contract D).footprint Footprint.empty m m'' →
        CellDomain M' (w1Contract D).footprint →
        CellContents M' m'' →
        evalCond env'' m'' w1OneCond = .ok true →
        heapOwn γ M' -∗
          WP (Expr.runningExpr
            (loopBodyState w1Prog STy.void w1OneCond w1OneIterBody
              (.seq (.ret none) .stop) env'' m'')) @ Iris.Stuckness.NotStuck ;
            ⊤ [{ r, iprop(⌜φ r⌝) }]) →
      heapOwn γ M -∗
        WP (Expr.runningExpr
          (loopBodyState w1Prog STy.void w1OneCond w1OneIterBody
            (.seq (.ret none) .stop) env' μ)) @ Iris.Stuckness.NotStuck ;
          ⊤ [{ r, iprop(⌜φ r⌝) }] := by
    intro g env' μ M hinv hshape hdom hcont hgTrue IH
    obtain ⟨hDb, hvb, henvaB, henvbB, henvnB, henviB, hileB, hnxB, hn32B,
      hx32B, hy32B, hyn32B, hwaB, hwbB, hfp0B⟩ := hinv
    have hguardEval := w1_evalCond_one (m := μ) henviB henvnB (by omega) hn32B
    have hgLt : g < nn := by
      rw [hguardEval] at hgTrue
      exact of_decide_eq_true (Except.ok.inj hgTrue)
    have hg32 : g < 2 ^ 32 := by omega
    let envNext : Env := Env.update env' "i" (.int ((g + 1 : Nat) : Int))
    obtain ⟨blkA, hblkA, hboundA, halA, hcanA⟩ := w1_a_data hDb hvb
    have hxd : g + 1 ≤ x := by omega
    have hyd : y + g + 1 < 2 ^ 32 := by omega
    obtain ⟨blkB, m1, m2, hm1, hblkB, hboundB, halB, hcanB, hm2, hv1, hv2,
      hwa1, hwb1, hwa2, hwb2, hfp_a, hfp_ab⟩ :=
      w1_transfer_two_stores D hDb hvb hblkA hboundA halA hcanA hwaB hwbB
        hxd hyd hx32B
    have hEqA : Sealean.Val.normalize 32 (((x - g : Nat) : Int) - (1 : Int)) =
        ((x - (g + 1) : Nat) : Int) := by
      have h := w1_norm_sub_nat_cast (a := x - g) (d := 1) (by omega) (by omega)
      have hsub : x - g - 1 = x - (g + 1) := by omega
      rw [hsub] at h
      exact h
    let Ae : SExpr := SExpr.arith SArithOp.sub
      (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
      (SExpr.num 1 STy.int) STy.u32
    let Be : SExpr := SExpr.arith SArithOp.add
      (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
      (SExpr.num 1 STy.int) STy.u32
    let Ce : SExpr := SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
      (SExpr.num 1 STy.int) STy.u32
    have hevalA : Sealean.C.Source.evalExpr env' μ Ae =
        .ok (.int ((x - (g + 1) : Nat) : Int)) := by
      simpa [Ae] using
        w1i_evalExpr_dec_region (x := "a") (ρ := D.a) (blk := blkA)
          (cur := x - g) (res := x - (g + 1)) (d := 1)
          henvaB hblkA hboundA hwaB w1_castVal_int_u32_one w1_normalize32_one hEqA
    have hreadsA : ExprReads env' μ Ae
        (((Footprint.empty.union Footprint.empty).union
          (Footprint.range D.a.block D.a.off 4)).union Footprint.empty) := by
      simpa [Ae] using
        w1i_exprReads_arith_index (x := "a") (ρ := D.a) (blk := blkA)
          (op := SArithOp.sub) (d := 1) henvaB hblkA hboundA
    have hcastA : castVal Ae.ty
        (SLValue.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32).ty
        (.int ((x - (g + 1) : Nat) : Int)) =
        .ok (.int ((x - (g + 1) : Nat) : Int)) :=
      w1i_cast_u32_nat (by omega : x - (g + 1) < 2 ^ 32)
    have hstoreA : μ.store .u32 D.a.block D.a.off
        (.int ((x - (g + 1) : Nat) : Int)) = .ok m1 := by
      rw [hm1]
      exact w1_storeU32_eq hblkA hboundA halA hcanA
    have hEqB : Sealean.Val.normalize 32 (((y + g : Nat) : Int) + (1 : Int)) =
        ((y + g + 1 : Nat) : Int) :=
      w1_norm_add_nat_cast (a := y + g) (d := 1) hyd
    have hevalB : Sealean.C.Source.evalExpr env' m1 Be =
        .ok (.int ((y + g + 1 : Nat) : Int)) := by
      simpa [Be] using
        w1i_evalExpr_inc_region (x := "b") (ρ := D.b) (blk := blkB)
          (cur := y + g) (res := y + g + 1) (d := 1)
          henvbB hblkB hboundB hwb1 w1_castVal_int_u32_one w1_normalize32_one hEqB
    have hreadsB : ExprReads env' m1 Be
        (((Footprint.empty.union Footprint.empty).union
          (Footprint.range D.b.block D.b.off 4)).union Footprint.empty) := by
      simpa [Be] using
        w1i_exprReads_arith_index (x := "b") (ρ := D.b) (blk := blkB)
          (op := SArithOp.add) (d := 1) henvbB hblkB hboundB
    have hcastB : castVal Be.ty
        (SLValue.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32).ty
        (.int ((y + g + 1 : Nat) : Int)) =
        .ok (.int ((y + g + 1 : Nat) : Int)) :=
      w1i_cast_u32_nat hyd
    have hstoreB : m1.store .u32 D.b.block D.b.off
        (.int ((y + g + 1 : Nat) : Int)) = .ok m2 := by
      rw [hm2]
      exact w1_storeU32_eq hblkB hboundB halB hcanB
    have hEqC : Sealean.Val.normalize 32 ((g : Int) + (1 : Int)) =
        ((g + 1 : Nat) : Int) :=
      w1_norm_add_nat_cast (a := g) (d := 1) (by omega)
    have hevalC : Sealean.C.Source.evalExpr env' m2 Ce =
        .ok (.int ((g + 1 : Nat) : Int)) := by
      simpa [Ce] using
        w1i_evalExpr_add_i (m := m2) (cur := g) (res := g + 1) (d := 1)
          henviB hg32 w1_castVal_int_u32_one w1_normalize32_one hEqC
    have hcastC : castVal Ce.ty (SLValue.var "i" STy.u32).ty
        (.int ((g + 1 : Nat) : Int)) = .ok (.int ((g + 1 : Nat) : Int)) :=
      w1i_cast_u32_nat (by omega : g + 1 < 2 ^ 32)
    have hsubA : FootprintSubset (Footprint.range D.a.block D.a.off 4)
        (w1Contract D).footprint := w1_range_subset_union_a hDb
    have hsubB : FootprintSubset (Footprint.range D.b.block D.b.off 4)
        (w1Contract D).footprint := w1_range_subset_union_b hDb
    have hshape1 : HeapShape2 (w1Contract D).footprint Footprint.empty m m1 :=
      w1i_heapShape2_store (hshape := hshape) hsubA hstoreA
    have hshape2 : HeapShape2 (w1Contract D).footprint Footprint.empty m m2 :=
      w1i_heapShape2_store (hshape := hshape1) hsubB hstoreB
    have hclosedB : (w1Contract D).footprint.Closed := w1i_footprint_closed D hDb
    have hcellμ : ∀ l ∈ (w1Contract D).footprint,
        ∃ v, μ.cell? l.block l.off = some v := by
      intro l hl
      have hsome : (PartialMap.get? M l).isSome = true := (hdom.2 l).mp hl
      cases hv' : PartialMap.get? M l with
      | none => simp [hv'] at hsome
      | some v => exact ⟨v, hcont l v hv'⟩
    have hcell1 := w1i_cell_exist_store hstoreA hcellμ
    have hcell2 := w1i_cell_exist_store hstoreB hcell1
    let M1 : HeapMap := cellMapOf m1 (w1Contract D).footprint
    let M2 : HeapMap := cellMapOf m2 (w1Contract D).footprint
    have hdom1 : CellDomain M1 (w1Contract D).footprint :=
      (cellMapOf_domain hclosedB hcell1).2
    have hcont1 : CellContents M1 m1 := (cellMapOf_domain hclosedB hcell1).1
    have hdom2 : CellDomain M2 (w1Contract D).footprint :=
      (cellMapOf_domain hclosedB hcell2).2
    have hcont2 : CellContents M2 m2 := (cellMapOf_domain hclosedB hcell2).1
    let A : SStmt := SStmt.assign
      (SLValue.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32) Ae
    let B : SStmt := SStmt.assign
      (SLValue.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32) Be
    let C : SStmt := SStmt.assign (SLValue.var "i" STy.u32) Ce
    let K : SCont := .loop w1OneCond w1OneIterBody (.seq (.ret none) .stop)
    let B0 : SState := ⟨env', μ, w1Prog, STy.void, SStmt.seq A (SStmt.seq B C), K⟩
    let B1 : SState := ⟨env', μ, w1Prog, STy.void, A, SCont.seq (SStmt.seq B C) K⟩
    let B2 : SState := ⟨env', m1, w1Prog, STy.void, SStmt.seq B C, K⟩
    let B3 : SState := ⟨env', m1, w1Prog, STy.void, B, SCont.seq C K⟩
    let B4 : SState := ⟨env', m2, w1Prog, STy.void, C, K⟩
    have hacc01 : StepAccess B0 (.step B1) :=
      w1i_stepAccess_seq env' μ w1Prog STy.void A (SStmt.seq B C) K
    have hacc12 : StepAccess B1 (.step B2) :=
      w1i_stepAccess_assignHeap_region
        (D := D) (p := w1Prog) (retTy := STy.void) (env := env')
        (m := μ) (m' := m1) (rest := SStmt.seq B C) (k' := K)
        (ρ := D.a) (x := "a") (rhs := Ae)
        hDb hvb (by simp [W1Placement.toPlacement]) hDb.1 hDb.2.1
        henvaB hevalA hreadsA hcastA hstoreA
    have hacc23 : StepAccess B2 (.step B3) :=
      w1i_stepAccess_seq env' m1 w1Prog STy.void B C K
    have hacc34 : StepAccess B3 (.step B4) :=
      w1i_stepAccess_assignHeap_region
        (D := D) (p := w1Prog) (retTy := STy.void) (env := env')
        (m := m1) (m' := m2) (rest := C) (k' := K)
        (ρ := D.b) (x := "b") (rhs := Be)
        hDb hv1 (by simp [W1Placement.toPlacement]) hDb.2.2.1 hDb.2.2.2.1
        henvbB hevalB hreadsB hcastB hstoreB
    have hwb2' : wordAt m2 D.b = some (y + (g + 1)) := by
      rw [← Nat.add_assoc y g 1]
      exact hwb2
    have hinvNext : w1OneInv D x y nn m (g + 1) envNext m2 := by
      refine ⟨hDb, hv2, ?_, ?_, ?_, ?_, by omega, hnxB, hn32B, hx32B, hy32B,
        hyn32B, hwa2, hwb2', ?_⟩
      · dsimp only [envNext]
        rw [w1_env_update_i_a]
        exact henvaB
      · dsimp only [envNext]
        rw [w1_env_update_i_b]
        exact henvbB
      · dsimp only [envNext]
        rw [w1_env_update_i_n]
        exact henvnB
      · dsimp only [envNext]
        exact w1_env_update_i_self env' _
      · exact WithinFootprint.trans hfp0B hfp_ab
    have hguardNextEq : evalCond envNext m2 w1OneCond = .ok (decide (g + 1 < nn)) := by
      have hi' : envNext "i" = some (.int (((g + 1 : Nat)) : Int)) := by
        dsimp only [envNext]
        exact w1_env_update_i_self env' _
      have hn' : envNext "n" = some (.int (nn : Int)) := by
        dsimp only [envNext]
        rw [w1_env_update_i_n]
        exact henvnB
      exact w1_evalCond_one (m := m2) hi' hn' (by omega) hn32B
    have hWP4 : heapOwn γ M2 -∗
        WP (Expr.runningExpr B4) @ Iris.Stuckness.NotStuck ;
          ⊤ [{ r, iprop(⌜φ r⌝) }] := by
      by_cases hnext : g + 1 < nn
      · have hgNextTrue : evalCond envNext m2 w1OneCond = .ok true := by
          rw [hguardNextEq]
          exact congrArg Except.ok (decide_eq_true_eq.mpr hnext)
        let Bnext : SState :=
          loopBodyState w1Prog STy.void w1OneCond w1OneIterBody
            (.seq (.ret none) .stop) envNext m2
        have hacc45 : StepAccess B4 (.step Bnext) :=
          w1i_stepAccess_assignLocal_loopTrue
            (p := w1Prog) (retTy := STy.void) (env := env') (m := m2)
            (c := w1OneCond) (body := w1OneIterBody)
            (k := .seq (.ret none) .stop) (d := 1)
            (v := .int ((g + 1 : Nat) : Int))
            (v' := .int ((g + 1 : Nat) : Int))
            hevalC hcastC
            (by simpa [envNext] using hgNextTrue)
            (fun μ' => w1i_evalCond_one_irrel
              (Env.update env' "i" (.int ((g + 1 : Nat) : Int))) μ' m2)
        have hWPnext := IH (g + 1) envNext m2 M2 hinvNext (by omega)
          hshape2 hdom2 hcont2 hgNextTrue
        exact twp_assignLocal (hlc := hlc) (iG := iG) (γ := γ)
          (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
          (M := M2) (M' := M2) (s' := Bnext) (φ := φ)
          (v := .int ((g + 1 : Nat) : Int)) (v' := .int ((g + 1 : Nat) : Int))
          hSI hshape2 hshape2 hdom2 hcont2 hdom2 hcont2 hacc45.step hacc45 hWPnext
      · have hiNext : g + 1 = nn := by omega
        have hgNextFalse : evalCond envNext m2 w1OneCond = .ok false := by
          rw [hguardNextEq]
          exact congrArg Except.ok (decide_eq_false_iff_not.mpr hnext)
        let Bexit : SState :=
          ⟨envNext, m2, w1Prog, STy.void, SStmt.ret none, SCont.stop⟩
        have hacc45 : StepAccess B4 (.step Bexit) :=
          w1i_stepAccess_assignLocal_loopFalse
            (p := w1Prog) (retTy := STy.void) (env := env') (m := m2)
            (c := w1OneCond) (body := w1OneIterBody)
            (rest := SStmt.ret none) (k0 := SCont.stop) (d := 1)
            (v := .int ((g + 1 : Nat) : Int))
            (v' := .int ((g + 1 : Nat) : Int))
            hevalC hcastC
            (by simpa [envNext] using hgNextFalse)
            (fun μ' => w1i_evalCond_one_irrel
              (Env.update env' "i" (.int ((g + 1 : Nat) : Int))) μ' m2)
        have hWPexit := hRetWP envNext m2 M2 (g + 1) hinvNext hgNextFalse
          hshape2 hdom2 hcont2
        exact twp_assignLocal (hlc := hlc) (iG := iG) (γ := γ)
          (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
          (M := M2) (M' := M2) (s' := Bexit) (φ := φ)
          (v := .int ((g + 1 : Nat) : Int)) (v' := .int ((g + 1 : Nat) : Int))
          hSI hshape2 hshape2 hdom2 hcont2 hdom2 hcont2 hacc45.step hacc45 hWPexit
    have hWP3 : heapOwn γ M1 -∗
        WP (Expr.runningExpr B3) @ Iris.Stuckness.NotStuck ;
          ⊤ [{ r, iprop(⌜φ r⌝) }] :=
      twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
        (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
        (M := M1) (M' := M2) (s := B3) (s' := B4) (φ := φ)
        (fun σ ns obs nt => hSI σ ns obs nt)
        hshape1 hshape2 hdom1 hcont1 hdom2 hcont2 hacc34 hWP4
    have hWP2 : heapOwn γ M1 -∗
        WP (Expr.runningExpr B2) @ Iris.Stuckness.NotStuck ;
          ⊤ [{ r, iprop(⌜φ r⌝) }] :=
      twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
        (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
        (M := M1) (M' := M1) (s := B2) (s' := B3) (φ := φ)
        (fun σ ns obs nt => hSI σ ns obs nt)
        hshape1 hshape1 hdom1 hcont1 hdom1 hcont1 hacc23 hWP3
    have hWP1 : heapOwn γ M -∗
        WP (Expr.runningExpr B1) @ Iris.Stuckness.NotStuck ;
          ⊤ [{ r, iprop(⌜φ r⌝) }] :=
      twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
        (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
        (M := M) (M' := M1) (s := B1) (s' := B2) (φ := φ)
        (fun σ ns obs nt => hSI σ ns obs nt)
        hshape hshape1 hdom hcont hdom1 hcont1 hacc12 hWP2
    have hWP0 : heapOwn γ M -∗
        WP (Expr.runningExpr B0) @ Iris.Stuckness.NotStuck ;
          ⊤ [{ r, iprop(⌜φ r⌝) }] :=
      twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
        (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
        (M := M) (M' := M) (s := B0) (s' := B1) (φ := φ)
        (fun σ ns obs nt => hSI σ ns obs nt)
        hshape hshape hdom hcont hdom hcont hacc01 hWP1
    simpa [Expr.runningExpr, loopBodyState, B0, A, B, C, K, w1OneIterBody,
      w1OneCond, Ae, Be, Ce] using hWP0
  have hLoopWP : heapOwn γ M0 -∗
      WP (Expr.runningExpr
        (loopHeadState w1Prog STy.void w1OneCond w1OneIterBody
          (.seq (.ret none) .stop) envI m)) @ Iris.Stuckness.NotStuck ;
        ⊤ [{ r, iprop(⌜φ r⌝) }] :=
    rule_loop (hlc := hlc) (iG := iG) (γ := γ)
      (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
      (M0 := M0) (p := w1Prog) (retTy := STy.void)
      (c := w1OneCond) (body := w1OneIterBody) (k := .seq (.ret none) .stop)
      (G := Nat) (g0 := 0) (env0 := envI) (m0 := m)
      (L := w1OneGhost D x y nn m) (φ := φ)
      hSI hshape0 hdom0 hcont0 hInit hGuardOne hTrueAccessOne hFalseOne hBodyOne
  let s0 : SState := Sealean.C.Source.initState w1OneFunc w1Prog args m
  let s1 : SState :=
    ⟨envP, m, w1Prog, STy.void, SStmt.decl "i" STy.u32 (SExpr.num 0 STy.int),
      SCont.seq (SStmt.seq (SStmt.loop w1OneCond w1OneIterBody) (SStmt.ret none))
        SCont.stop⟩
  let s2 : SState :=
    ⟨envI, m, w1Prog, STy.void,
      SStmt.seq (SStmt.loop w1OneCond w1OneIterBody) (SStmt.ret none), SCont.stop⟩
  let s3 : SState :=
    loopHeadState w1Prog STy.void w1OneCond w1OneIterBody (.seq (.ret none) .stop)
      envI m
  have hacc01 : StepAccess s0 (.step s1) := by
    have h := w1i_stepAccess_seq envP m w1Prog STy.void
      (SStmt.decl "i" STy.u32 (SExpr.num 0 STy.int))
      (SStmt.seq (SStmt.loop w1OneCond w1OneIterBody) (SStmt.ret none))
      SCont.stop
    simpa [s0, s1, envP, Sealean.C.Source.initState, w1OneFunc, w1OneExpectedBody,
      w1OneCond, w1OneIterBody] using h
  have hacc12 : StepAccess s1 (.step s2) := by
    simpa [s1, s2, envI] using
      w1i_stepAccess_decl_i0 w1Prog STy.void envP m
        (SStmt.seq (SStmt.loop w1OneCond w1OneIterBody) (SStmt.ret none))
        SCont.stop
  have hacc23 : StepAccess s2 (.step s3) := by
    simpa [s2, s3, loopHeadState] using
      w1i_stepAccess_seq envI m w1Prog STy.void
        (SStmt.loop w1OneCond w1OneIterBody) (SStmt.ret none) SCont.stop
  have hWP3 : heapOwn γ M0 -∗
      WP (Expr.runningExpr s3) @ Iris.Stuckness.NotStuck ;
        ⊤ [{ r, iprop(⌜φ r⌝) }] := hLoopWP
  have hWP2 : heapOwn γ M0 -∗
      WP (Expr.runningExpr s2) @ Iris.Stuckness.NotStuck ;
        ⊤ [{ r, iprop(⌜φ r⌝) }] :=
    twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
      (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
      (M := M0) (M' := M0) (s := s2) (s' := s3) (φ := φ)
      (fun σ ns obs nt => hSI σ ns obs nt)
      hshape0 hshape0 hdom0 hcont0 hdom0 hcont0 hacc23 hWP3
  have hWP1 : heapOwn γ M0 -∗
      WP (Expr.runningExpr s1) @ Iris.Stuckness.NotStuck ;
        ⊤ [{ r, iprop(⌜φ r⌝) }] :=
    twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
      (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
      (M := M0) (M' := M0) (s := s1) (s' := s2) (φ := φ)
      (fun σ ns obs nt => hSI σ ns obs nt)
      hshape0 hshape0 hdom0 hcont0 hdom0 hcont0 hacc12 hWP2
  have hWP0 : heapOwn γ M0 -∗
      WP (Expr.runningExpr s0) @ Iris.Stuckness.NotStuck ;
        ⊤ [{ r, iprop(⌜φ r⌝) }] :=
    twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
      (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
      (M := M0) (M' := M0) (s := s0) (s' := s1) (φ := φ)
      (fun σ ns obs nt => hSI σ ns obs nt)
      hshape0 hshape0 hdom0 hcont0 hdom0 hcont0 hacc01 hWP1
  have hEqInit : Expr.initExpr w1OneFunc w1Prog args = Expr.runningExpr s0 := by
    rw [Expr.initExpr_eq_runningExpr]
  have hWP0' : heapOwn γ M0 -∗
      WP (Expr.initExpr w1OneFunc w1Prog args) @ Iris.Stuckness.NotStuck ;
        ⊤ [{ r, iprop(⌜(w1Contract D).post args m r.v r.mem ∧
          Compare.WithinFootprint m r.mem (w1Contract D).footprint⌝) }] := by
    rw [hEqInit]
    simpa [φ] using hWP0
  isplitl [Hauth]
  · iunfold stateI
    iunfold physStateI
    iunfold physInterp
    iexists M0
    iunfold heapAuth at Hauth
    iframe Hauth
    ipureintro
    exact ⟨hcont0, hdom0, hshape0⟩
  · iapply hWP0' $$ Hown

/-! ## W1 batched two-at-a-time unary TWP contract -/

theorem w1_two_TWPFor (D : W1Placement) (args : List Val) (m : Mem)
    (hpre : (w1Contract D).pre args m) :
    TWPFor Compare.Iris.HeapGF (Expr.initExpr w1TwoFunc w1Prog args) m
      (fun r => (w1Contract D).post args m r.v r.mem ∧
        Compare.WithinFootprint m r.mem (w1Contract D).footprint) := by
  intro hlc
  obtain ⟨ab, ao, bb, bo, nInt, x, y, hargsEq, hab, hao, hbb, hbo, hD, hv,
    hn0, hnlt, hwa, hwb, hsum, hnx⟩ := w1_pre_decomp hpre
  let nn : Nat := nInt.toNat
  have hnInt : ((nn : Nat) : Int) = nInt := Int.toNat_of_nonneg hn0
  have hargsList : args = [.ptr D.a.block D.a.off, .ptr D.b.block D.b.off, .int (nn : Int)] := by
    rw [hargsEq, hab, hao, hbb, hbo, ← hnInt]
  have hnn32 : nn < 2 ^ 32 := by
    have hI : (nn : Int) < ((2 ^ 32 : Nat) : Int) := by
      rw [hnInt, ← w1_pow32_cast]
      exact hnlt
    exact_mod_cast hI
  have hnnx : nn ≤ x := by simpa [nn] using hnx
  have hx32 : x < 2 ^ 32 := by omega
  have hy32 : y < 2 ^ 32 := by omega
  have hyn32 : y + nn < 2 ^ 32 := by omega
  let envP : Env := Sealean.C.Source.bindParams w1TwoFunc.params args
  let envI : Env := Env.update envP "i" (.int 0)
  have henvP_a : envP "a" = some (.ptr D.a.block D.a.off) := by
    dsimp only [envP]
    rw [hargsList]
    simp [w1TwoFunc, Sealean.C.Source.bindParams]
  have henvP_b : envP "b" = some (.ptr D.b.block D.b.off) := by
    dsimp only [envP]
    rw [hargsList]
    simp [w1TwoFunc, Sealean.C.Source.bindParams]
  have henvP_n : envP "n" = some (.int (nn : Int)) := by
    dsimp only [envP]
    rw [hargsList]
    simp [w1TwoFunc, Sealean.C.Source.bindParams]
  have henvI_a : envI "a" = some (.ptr D.a.block D.a.off) := by
    dsimp only [envI]
    rw [w1_env_update_i_a]
    exact henvP_a
  have henvI_b : envI "b" = some (.ptr D.b.block D.b.off) := by
    dsimp only [envI]
    rw [w1_env_update_i_b]
    exact henvP_b
  have henvI_n : envI "n" = some (.int (nn : Int)) := by
    dsimp only [envI]
    rw [w1_env_update_i_n]
    exact henvP_n
  have henvI_i : envI "i" = some (.int 0) := by
    dsimp only [envI]
    exact w1_env_update_i_self envP (.int 0)
  have hclosed : (w1Contract D).footprint.Closed := w1i_footprint_closed D hD
  have hcell : ∀ l ∈ (w1Contract D).footprint, ∃ v, m.cell? l.block l.off = some v :=
    w1i_footprint_cells D hD hwa hwb
  have hshape0 : HeapShape2 (w1Contract D).footprint Footprint.empty m m :=
    w1i_heapShape2_refl (by intro l _ hl; exact Footprint.mem_empty l hl)
  have hInit : w1TwoInv D x y nn m 0 envI m := by
    refine ⟨hD, hv, henvI_a, henvI_b, henvI_n, ?_, ?_, by omega, hnnx, hnn32,
      hx32, hy32, hyn32, ?_, ?_, ?_⟩
    · simpa using henvI_i
    · simpa using (show (0 : Nat) % 2 = 0 from rfl)
    · simpa using hwa
    · simpa using hwb
    · exact WithinFootprint.refl m _
  let φ : SourceResult → Prop := fun r =>
    (w1Contract D).post args m r.v r.mem ∧
      Compare.WithinFootprint m r.mem (w1Contract D).footprint
  iintro %Hinv
  letI : Iris.InvGS_gen hlc HeapGF := Hinv
  imod (heap_init (hlc := hlc) m (w1Contract D).footprint hclosed hcell) with
    ⟨%γ, %M0, Hauth, Hown, %hfacts⟩
  have hcont0 : CellContents M0 m := hfacts.2.1
  have hdom0 : CellDomain M0 (w1Contract D).footprint := hfacts.2.2
  let stateI := physStateI γ (w1Contract D).footprint Footprint.empty Footprint.empty m
  iexists stateI, (fun _ => iprop(True)), (fun _ _ _ _ => Iris.fupd_intro)
  dsimp only
  imodintro
  letI iG : Iris.IrisGS_gen hlc Compare.Iris.Expr HeapGF :=
    { stateInterp := stateI
      invGS := Hinv
      numLatersPerStep := fun _ => 0
      forkPost := fun _ => iprop(True)
      stateInterp_mono := fun _ _ _ _ => Iris.fupd_intro }
  have hSI : StateIso iG γ (w1Contract D).footprint Footprint.empty m :=
    fun _ _ _ _ => rfl
  have hPostWords : ∀ (μ mstar : Mem),
      wordAt μ D.a = some (x - nn) → wordAt μ D.b = some (y + nn) →
      WithinFootprint m μ (w1Contract D).footprint →
      HeapAgreesOutside μ mstar Footprint.empty → φ ⟨.undef, mstar⟩ := by
    intro μ mstar hwaF hwbF hwf hagree
    exact w1i_post_of_final_words hargsList hwa hwb hwaF hwbF hwf hagree
  have hRetExitWP : ∀ (env' : Env) (μ : Mem) (M : HeapMap),
      wordAt μ D.a = some (x - nn) → wordAt μ D.b = some (y + nn) →
      WithinFootprint m μ (w1Contract D).footprint →
      HeapShape2 (w1Contract D).footprint Footprint.empty m μ →
      CellDomain M (w1Contract D).footprint → CellContents M μ →
      heapOwn γ M -∗
        WP (Expr.runningExpr ⟨env', μ, w1Prog, STy.void, SStmt.ret none, SCont.stop⟩) @
          Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }] := by
    intro env' μ M hwaF hwbF hwf hshape hdom hcont
    have hacc : StepAccess
        ⟨env', μ, w1Prog, STy.void, SStmt.ret none, SCont.stop⟩ (.ret .undef μ) :=
      w1i_stepAccess_retNone env' μ w1Prog STy.void rfl
    exact twp_step_return (hlc := hlc) (iG := iG) (γ := γ)
      (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
      (M := M) (s := ⟨env', μ, w1Prog, STy.void, SStmt.ret none, SCont.stop⟩)
      (v := .undef) (m' := μ) (φ := φ)
      hSI hshape hdom hcont hacc
      (fun mstar ha => hPostWords μ mstar hwaF hwbF hwf ha)
  have hGuardTwo : ∀ g env' μ, w1TwoInv D x y nn m g env' μ →
      ∃ b : Bool, evalCond env' μ w1TwoCond = .ok b := by
    intro g env' μ hinv
    obtain ⟨_, _, _, _, henvn', henvi', hmod', hile', _, hn32', _, _, _, _, _, _⟩ := hinv
    exact ⟨decide (g + 1 < nn),
      w1_evalCond_two (m := μ) henvi' henvn' hmod' (by omega) hn32'⟩
  have hTrueAccessTwo : ∀ g env' μ,
      w1TwoInv D x y nn m g env' μ →
      evalCond env' μ w1TwoCond = .ok true →
      StepAccess
        (loopHeadState w1Prog STy.void w1TwoCond w1TwoIterBody
          (.seq (.seq w1TwoCleanupBody (.ret none)) .stop) env' μ)
        (.step (loopBodyState w1Prog STy.void w1TwoCond w1TwoIterBody
          (.seq (.seq w1TwoCleanupBody (.ret none)) .stop) env' μ)) := by
    intro g env' μ hinv hg
    exact stepAccess_loop_true (p := w1Prog) (retTy := STy.void)
      (c := w1TwoCond) (body := w1TwoIterBody)
      (k := .seq (.seq w1TwoCleanupBody (.ret none)) .stop)
      hg (w1i_condReads_two env' μ)
  have hCleanupWP : ∀ (env' : Env) (μ : Mem) (M : HeapMap) (i : Nat),
      w1TwoInv D x y nn m i env' μ →
      evalCond env' μ w1TwoCond = .ok false →
      HeapShape2 (w1Contract D).footprint Footprint.empty m μ →
      CellDomain M (w1Contract D).footprint →
      CellContents M μ →
      heapOwn γ M -∗
        WP (Expr.runningExpr
          ⟨env', μ, w1Prog, STy.void, SStmt.seq w1TwoCleanupBody (.ret none),
            SCont.stop⟩) @
          Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }] := by
    intro env' μ M i hinv hgFalse hshape hdom hcont
    obtain ⟨hDb, hvb, henvaB, henvbB, henvnB, henviB, hmodB, hileB, hnxB,
      hn32B, hx32B, hy32B, hyn32B, hwaB, hwbB, hfp0B⟩ := hinv
    have hguardEval := w1_evalCond_two (m := μ) henviB henvnB hmodB (by omega) hn32B
    have hnot1 : ¬ (i + 1 < nn) := by
      rw [hguardEval] at hgFalse
      exact of_decide_eq_false (Except.ok.inj hgFalse)
    have heCond : evalCond env' μ w1OneCond = .ok (decide (i < nn)) :=
      w1_evalCond_one (m := μ) henviB henvnB (by omega) hn32B
    let s0 : SState :=
      ⟨env', μ, w1Prog, STy.void, SStmt.seq w1TwoCleanupBody (.ret none), SCont.stop⟩
    let s1 : SState :=
      ⟨env', μ, w1Prog, STy.void, w1TwoCleanupBody,
        SCont.seq (.ret none) SCont.stop⟩
    have hacc01 : StepAccess s0 (.step s1) :=
      w1i_stepAccess_seq env' μ w1Prog STy.void w1TwoCleanupBody
        (SStmt.ret none) SCont.stop
    have hhead : heapOwn γ M -∗
        WP (Expr.runningExpr s0) @ Iris.Stuckness.NotStuck ;
          ⊤ [{ r, iprop(⌜φ r⌝) }] := by
      by_cases hlt : i < nn
      · have hi1 : i + 1 = nn := by omega
        have hcondT : evalCond env' μ w1OneCond = .ok true := by
          rw [heCond]
          exact congrArg Except.ok (decide_eq_true_eq.mpr hlt)
        let Aec : SExpr := SExpr.arith SArithOp.sub
          (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.num 1 STy.int) STy.u32
        let Bec : SExpr := SExpr.arith SArithOp.add
          (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.num 1 STy.int) STy.u32
        let Cec : SExpr := SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
          (SExpr.num 1 STy.int) STy.u32
        let Ac : SStmt := SStmt.assign
          (SLValue.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32) Aec
        let Bc : SStmt := SStmt.assign
          (SLValue.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32) Bec
        let Cc : SStmt := SStmt.assign (SLValue.var "i" STy.u32) Cec
        let Tc : SStmt := SStmt.seq Ac (SStmt.seq Bc Cc)
        obtain ⟨blkA, hblkA, hboundA, halA, hcanA⟩ := w1_a_data hDb hvb
        have hxd : i + 1 ≤ x := by omega
        have hyd : y + i + 1 < 2 ^ 32 := by omega
        obtain ⟨blkB, m1, m2, hm1, hblkB, hboundB, halB, hcanB, hm2, hv1, hv2,
          hwa1, hwb1, hwa2, hwb2, hfp_a, hfp_ab⟩ :=
          w1_transfer_two_stores D hDb hvb hblkA hboundA halA hcanA hwaB hwbB
            hxd hyd hx32B
        have hEqAc : Sealean.Val.normalize 32 (((x - i : Nat) : Int) - (1 : Int)) =
            ((x - (i + 1) : Nat) : Int) := by
          have h := w1_norm_sub_nat_cast (a := x - i) (d := 1) (by omega) (by omega)
          have hsub : x - i - 1 = x - (i + 1) := by omega
          rw [hsub] at h
          exact h
        have hevalAc : Sealean.C.Source.evalExpr env' μ Aec =
            .ok (.int ((x - (i + 1) : Nat) : Int)) := by
          simpa [Aec] using
            w1i_evalExpr_dec_region (x := "a") (ρ := D.a) (blk := blkA)
              (cur := x - i) (res := x - (i + 1)) (d := 1)
              henvaB hblkA hboundA hwaB w1_castVal_int_u32_one w1_normalize32_one hEqAc
        have hreadsAc : ExprReads env' μ Aec
            (((Footprint.empty.union Footprint.empty).union
              (Footprint.range D.a.block D.a.off 4)).union Footprint.empty) := by
          simpa [Aec] using
            w1i_exprReads_arith_index (x := "a") (ρ := D.a) (blk := blkA)
              (op := SArithOp.sub) (d := 1) henvaB hblkA hboundA
        have hcastAc : castVal Aec.ty
            (SLValue.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32).ty
            (.int ((x - (i + 1) : Nat) : Int)) =
            .ok (.int ((x - (i + 1) : Nat) : Int)) :=
          w1i_cast_u32_nat (by omega : x - (i + 1) < 2 ^ 32)
        have hstoreAc : μ.store .u32 D.a.block D.a.off
            (.int ((x - (i + 1) : Nat) : Int)) = .ok m1 := by
          rw [hm1]
          exact w1_storeU32_eq hblkA hboundA halA hcanA
        have hEqBc : Sealean.Val.normalize 32 (((y + i : Nat) : Int) + (1 : Int)) =
            ((y + i + 1 : Nat) : Int) :=
          w1_norm_add_nat_cast (a := y + i) (d := 1) hyd
        have hevalBc : Sealean.C.Source.evalExpr env' m1 Bec =
            .ok (.int ((y + i + 1 : Nat) : Int)) := by
          simpa [Bec] using
            w1i_evalExpr_inc_region (x := "b") (ρ := D.b) (blk := blkB)
              (cur := y + i) (res := y + i + 1) (d := 1)
              henvbB hblkB hboundB hwb1 w1_castVal_int_u32_one w1_normalize32_one hEqBc
        have hreadsBc : ExprReads env' m1 Bec
            (((Footprint.empty.union Footprint.empty).union
              (Footprint.range D.b.block D.b.off 4)).union Footprint.empty) := by
          simpa [Bec] using
            w1i_exprReads_arith_index (x := "b") (ρ := D.b) (blk := blkB)
              (op := SArithOp.add) (d := 1) henvbB hblkB hboundB
        have hcastBc : castVal Bec.ty
            (SLValue.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32).ty
            (.int ((y + i + 1 : Nat) : Int)) =
            .ok (.int ((y + i + 1 : Nat) : Int)) :=
          w1i_cast_u32_nat hyd
        have hstoreBc : m1.store .u32 D.b.block D.b.off
            (.int ((y + i + 1 : Nat) : Int)) = .ok m2 := by
          rw [hm2]
          exact w1_storeU32_eq hblkB hboundB halB hcanB
        have hEqCc : Sealean.Val.normalize 32 ((i : Int) + (1 : Int)) =
            ((i + 1 : Nat) : Int) :=
          w1_norm_add_nat_cast (a := i) (d := 1) (by omega)
        have hi32 : i < 2 ^ 32 := by omega
        have hevalCc : Sealean.C.Source.evalExpr env' m2 Cec =
            .ok (.int ((i + 1 : Nat) : Int)) := by
          simpa [Cec] using
            w1i_evalExpr_add_i (m := m2) (cur := i) (res := i + 1) (d := 1)
              henviB hi32 w1_castVal_int_u32_one w1_normalize32_one hEqCc
        have hcastCc : castVal Cec.ty (SLValue.var "i" STy.u32).ty
            (.int ((i + 1 : Nat) : Int)) = .ok (.int ((i + 1 : Nat) : Int)) :=
          w1i_cast_u32_nat (by omega : i + 1 < 2 ^ 32)
        have hsubA : FootprintSubset (Footprint.range D.a.block D.a.off 4)
            (w1Contract D).footprint := w1_range_subset_union_a hDb
        have hsubB : FootprintSubset (Footprint.range D.b.block D.b.off 4)
            (w1Contract D).footprint := w1_range_subset_union_b hDb
        have hshape1 : HeapShape2 (w1Contract D).footprint Footprint.empty m m1 :=
          w1i_heapShape2_store (hshape := hshape) hsubA hstoreAc
        have hshape2 : HeapShape2 (w1Contract D).footprint Footprint.empty m m2 :=
          w1i_heapShape2_store (hshape := hshape1) hsubB hstoreBc
        have hclosedB : (w1Contract D).footprint.Closed := w1i_footprint_closed D hDb
        have hcellμ : ∀ l ∈ (w1Contract D).footprint,
            ∃ v, μ.cell? l.block l.off = some v := by
          intro l hl
          have hsome : (PartialMap.get? M l).isSome = true := (hdom.2 l).mp hl
          cases hv' : PartialMap.get? M l with
          | none => simp [hv'] at hsome
          | some v => exact ⟨v, hcont l v hv'⟩
        have hcell1 := w1i_cell_exist_store hstoreAc hcellμ
        have hcell2 := w1i_cell_exist_store hstoreBc hcell1
        let M1 : HeapMap := cellMapOf m1 (w1Contract D).footprint
        let M2 : HeapMap := cellMapOf m2 (w1Contract D).footprint
        have hdom1 : CellDomain M1 (w1Contract D).footprint :=
          (cellMapOf_domain hclosedB hcell1).2
        have hcont1 : CellContents M1 m1 := (cellMapOf_domain hclosedB hcell1).1
        have hdom2 : CellDomain M2 (w1Contract D).footprint :=
          (cellMapOf_domain hclosedB hcell2).2
        have hcont2 : CellContents M2 m2 := (cellMapOf_domain hclosedB hcell2).1
        let envF : Env := Env.update env' "i" (.int ((i + 1 : Nat) : Int))
        let t2 : SState :=
          ⟨env', μ, w1Prog, STy.void, Tc, SCont.seq (.ret none) SCont.stop⟩
        let t3 : SState :=
          ⟨env', μ, w1Prog, STy.void, Ac,
            SCont.seq (SStmt.seq Bc Cc) (SCont.seq (.ret none) SCont.stop)⟩
        let t4 : SState :=
          ⟨env', m1, w1Prog, STy.void, SStmt.seq Bc Cc,
            SCont.seq (.ret none) SCont.stop⟩
        let t5 : SState :=
          ⟨env', m1, w1Prog, STy.void, Bc,
            SCont.seq Cc (SCont.seq (.ret none) SCont.stop)⟩
        let t6 : SState :=
          ⟨env', m2, w1Prog, STy.void, Cc, SCont.seq (.ret none) SCont.stop⟩
        let t7 : SState :=
          ⟨envF, m2, w1Prog, STy.void, SStmt.ret none, SCont.stop⟩
        have hacc12 : StepAccess s1 (.step t2) := by
          have h := w1i_stepAccess_ite_oneCond_true
            (p := w1Prog) (retTy := STy.void) (env := env') (m := μ)
            (t := Tc) (e := SStmt.skip) (k := SCont.seq (.ret none) SCont.stop)
            hcondT
          simpa [s1, t2, w1TwoCleanupBody, w1OneCond, Tc, Ac, Bc, Cc, Aec, Bec, Cec] using h
        have hacc23 : StepAccess t2 (.step t3) := by
          have h := w1i_stepAccess_seq env' μ w1Prog STy.void Ac
            (SStmt.seq Bc Cc) (SCont.seq (.ret none) SCont.stop)
          simpa [t2, t3, Tc, Ac, Bc, Cc] using h
        have hacc34 : StepAccess t3 (.step t4) :=
          w1i_stepAccess_assignHeap_region
            (D := D) (p := w1Prog) (retTy := STy.void) (env := env')
            (m := μ) (m' := m1) (rest := SStmt.seq Bc Cc)
            (k' := SCont.seq (.ret none) SCont.stop)
            (ρ := D.a) (x := "a") (rhs := Aec)
            hDb hvb (by simp [W1Placement.toPlacement]) hDb.1 hDb.2.1
            henvaB hevalAc hreadsAc hcastAc hstoreAc
        have hacc45 : StepAccess t4 (.step t5) := by
          have h := w1i_stepAccess_seq env' m1 w1Prog STy.void Bc Cc
            (SCont.seq (.ret none) SCont.stop)
          simpa [t4, t5] using h
        have hacc56 : StepAccess t5 (.step t6) :=
          w1i_stepAccess_assignHeap_region
            (D := D) (p := w1Prog) (retTy := STy.void) (env := env')
            (m := m1) (m' := m2) (rest := Cc)
            (k' := SCont.seq (.ret none) SCont.stop)
            (ρ := D.b) (x := "b") (rhs := Bec)
            hDb hv1 (by simp [W1Placement.toPlacement]) hDb.2.2.1 hDb.2.2.2.1
            henvbB hevalBc hreadsBc hcastBc hstoreBc
        have hacc67 : StepAccess t6 (.step t7) := by
          have h := w1i_stepAccess_assignLocal_seq
            (p := w1Prog) (retTy := STy.void) (env := env') (m := m2)
            (rest := SStmt.ret none) (k0 := SCont.stop) (d := 1)
            (v := .int ((i + 1 : Nat) : Int)) (v' := .int ((i + 1 : Nat) : Int))
            hevalCc hcastCc
          simpa [t6, t7, envF, Cc, Cec] using h
        have hwa2' : wordAt m2 D.a = some (x - nn) := by
          rw [← hi1]
          exact hwa2
        have hwb2' : wordAt m2 D.b = some (y + nn) := by
          rw [← hi1]
          simpa [Nat.add_assoc] using hwb2
        have hwf2 : WithinFootprint m m2 (w1Contract D).footprint :=
          WithinFootprint.trans hfp0B hfp_ab
        have hWP7 : heapOwn γ M2 -∗
            WP (Expr.runningExpr t7) @ Iris.Stuckness.NotStuck ;
              ⊤ [{ r, iprop(⌜φ r⌝) }] :=
          hRetExitWP envF m2 M2 hwa2' hwb2' hwf2 hshape2 hdom2 hcont2
        have hWP6 : heapOwn γ M2 -∗
            WP (Expr.runningExpr t6) @ Iris.Stuckness.NotStuck ;
              ⊤ [{ r, iprop(⌜φ r⌝) }] :=
          twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
            (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
            (M := M2) (M' := M2) (s := t6) (s' := t7) (φ := φ)
            (fun σ ns obs nt => hSI σ ns obs nt)
            hshape2 hshape2 hdom2 hcont2 hdom2 hcont2 hacc67 hWP7
        have hWP5 : heapOwn γ M1 -∗
            WP (Expr.runningExpr t5) @ Iris.Stuckness.NotStuck ;
              ⊤ [{ r, iprop(⌜φ r⌝) }] :=
          twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
            (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
            (M := M1) (M' := M2) (s := t5) (s' := t6) (φ := φ)
            (fun σ ns obs nt => hSI σ ns obs nt)
            hshape1 hshape2 hdom1 hcont1 hdom2 hcont2 hacc56 hWP6
        have hWP4 : heapOwn γ M1 -∗
            WP (Expr.runningExpr t4) @ Iris.Stuckness.NotStuck ;
              ⊤ [{ r, iprop(⌜φ r⌝) }] :=
          twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
            (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
            (M := M1) (M' := M1) (s := t4) (s' := t5) (φ := φ)
            (fun σ ns obs nt => hSI σ ns obs nt)
            hshape1 hshape1 hdom1 hcont1 hdom1 hcont1 hacc45 hWP5
        have hWP3 : heapOwn γ M -∗
            WP (Expr.runningExpr t3) @ Iris.Stuckness.NotStuck ;
              ⊤ [{ r, iprop(⌜φ r⌝) }] :=
          twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
            (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
            (M := M) (M' := M1) (s := t3) (s' := t4) (φ := φ)
            (fun σ ns obs nt => hSI σ ns obs nt)
            hshape hshape1 hdom hcont hdom1 hcont1 hacc34 hWP4
        have hWP2 : heapOwn γ M -∗
            WP (Expr.runningExpr t2) @ Iris.Stuckness.NotStuck ;
              ⊤ [{ r, iprop(⌜φ r⌝) }] :=
          twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
            (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
            (M := M) (M' := M) (s := t2) (s' := t3) (φ := φ)
            (fun σ ns obs nt => hSI σ ns obs nt)
            hshape hshape hdom hcont hdom hcont hacc23 hWP3
        have hWP1 : heapOwn γ M -∗
            WP (Expr.runningExpr s1) @ Iris.Stuckness.NotStuck ;
              ⊤ [{ r, iprop(⌜φ r⌝) }] :=
          twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
            (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
            (M := M) (M' := M) (s := s1) (s' := t2) (φ := φ)
            (fun σ ns obs nt => hSI σ ns obs nt)
            hshape hshape hdom hcont hdom hcont hacc12 hWP2
        exact twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
          (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
          (M := M) (M' := M) (s := s0) (s' := s1) (φ := φ)
          (fun σ ns obs nt => hSI σ ns obs nt)
          hshape hshape hdom hcont hdom hcont hacc01 hWP1
      · have hiEq : i = nn := by omega
        have hcondF : evalCond env' μ w1OneCond = .ok false := by
          rw [heCond]
          exact congrArg Except.ok (decide_eq_false_iff_not.mpr hlt)
        let s2 : SState :=
          ⟨env', μ, w1Prog, STy.void, SStmt.skip, SCont.seq (.ret none) SCont.stop⟩
        let s3 : SState :=
          ⟨env', μ, w1Prog, STy.void, SStmt.ret none, SCont.stop⟩
        have hacc12 : StepAccess s1 (.step s2) :=
          w1i_stepAccess_ite_oneCond_false
            (p := w1Prog) (retTy := STy.void) (env := env') (m := μ)
            (e := SStmt.skip) (k := SCont.seq (.ret none) SCont.stop) hcondF
        have hacc23 : StepAccess s2 (.step s3) := by
          have h := w1i_stepAccess_skip_seq env' μ w1Prog STy.void
            (SStmt.ret none) SCont.stop
          simpa [s2, s3] using h
        have hwaF : wordAt μ D.a = some (x - nn) := by simpa [hiEq] using hwaB
        have hwbF : wordAt μ D.b = some (y + nn) := by simpa [hiEq] using hwbB
        have hWP3 : heapOwn γ M -∗
            WP (Expr.runningExpr s3) @ Iris.Stuckness.NotStuck ;
              ⊤ [{ r, iprop(⌜φ r⌝) }] :=
          hRetExitWP env' μ M hwaF hwbF hfp0B hshape hdom hcont
        have hWP2 : heapOwn γ M -∗
            WP (Expr.runningExpr s2) @ Iris.Stuckness.NotStuck ;
              ⊤ [{ r, iprop(⌜φ r⌝) }] :=
          twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
            (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
            (M := M) (M' := M) (s := s2) (s' := s3) (φ := φ)
            (fun σ ns obs nt => hSI σ ns obs nt)
            hshape hshape hdom hcont hdom hcont hacc23 hWP3
        have hWP1 : heapOwn γ M -∗
            WP (Expr.runningExpr s1) @ Iris.Stuckness.NotStuck ;
              ⊤ [{ r, iprop(⌜φ r⌝) }] :=
          twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
            (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
            (M := M) (M' := M) (s := s1) (s' := s2) (φ := φ)
            (fun σ ns obs nt => hSI σ ns obs nt)
            hshape hshape hdom hcont hdom hcont hacc12 hWP2
        exact twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
          (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
          (M := M) (M' := M) (s := s0) (s' := s1) (φ := φ)
          (fun σ ns obs nt => hSI σ ns obs nt)
          hshape hshape hdom hcont hdom hcont hacc01 hWP1
    simpa [s0] using hhead
  have hFalseTwo : ∀ g env' μ M,
      w1TwoInv D x y nn m g env' μ →
      HeapShape2 (w1Contract D).footprint Footprint.empty m μ →
      CellDomain M (w1Contract D).footprint →
      CellContents M μ →
      evalCond env' μ w1TwoCond = .ok false →
      ∃ s' : SState,
        SResume env' μ w1Prog STy.void
          (.seq (.seq w1TwoCleanupBody (.ret none)) .stop) (.step s') ∧
        HeapShape2 (w1Contract D).footprint Footprint.empty m s'.mem ∧
        CellDomain M (w1Contract D).footprint ∧
        CellContents M s'.mem ∧
        Nonempty (StepAccess
          (loopHeadState w1Prog STy.void w1TwoCond w1TwoIterBody
            (.seq (.seq w1TwoCleanupBody (.ret none)) .stop) env' μ) (.step s')) ∧
        (heapOwn γ M -∗
          WP (Expr.runningExpr s') @ Iris.Stuckness.NotStuck ;
            ⊤ [{ r, iprop(⌜φ r⌝) }]) := by
    intro g env' μ M hinv hshape hdom hcont hg
    refine ⟨⟨env', μ, w1Prog, STy.void, SStmt.seq w1TwoCleanupBody (.ret none),
      SCont.stop⟩, SResume.seq, hshape, hdom, hcont, ?_, ?_⟩
    · exact ⟨stepAccess_loop_false_seq (p := w1Prog) (retTy := STy.void)
        (c := w1TwoCond) (body := w1TwoIterBody)
        (rest := SStmt.seq w1TwoCleanupBody (.ret none)) (k := SCont.stop)
        hg (w1i_condReads_two env' μ)⟩
    · exact hCleanupWP env' μ M g hinv hg hshape hdom hcont
  have hBodyTwo : ∀ g env' μ M,
      w1TwoInv D x y nn m g env' μ →
      HeapShape2 (w1Contract D).footprint Footprint.empty m μ →
      CellDomain M (w1Contract D).footprint →
      CellContents M μ →
      evalCond env' μ w1TwoCond = .ok true →
      (∀ g' env'' m'' M',
        w1TwoInv D x y nn m g' env'' m'' →
        nn - g' < nn - g →
        HeapShape2 (w1Contract D).footprint Footprint.empty m m'' →
        CellDomain M' (w1Contract D).footprint →
        CellContents M' m'' →
        evalCond env'' m'' w1TwoCond = .ok true →
        heapOwn γ M' -∗
          WP (Expr.runningExpr
            (loopBodyState w1Prog STy.void w1TwoCond w1TwoIterBody
              (.seq (.seq w1TwoCleanupBody (.ret none)) .stop) env'' m'')) @
            Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]) →
      heapOwn γ M -∗
        WP (Expr.runningExpr
          (loopBodyState w1Prog STy.void w1TwoCond w1TwoIterBody
            (.seq (.seq w1TwoCleanupBody (.ret none)) .stop) env' μ)) @
          Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }] := by
    intro g env' μ M hinv hshape hdom hcont hgTrue IH
    obtain ⟨hDb, hvb, henvaB, henvbB, henvnB, henviB, hmodB, hileB, hnxB,
      hn32B, hx32B, hy32B, hyn32B, hwaB, hwbB, hfp0B⟩ := hinv
    have hguardEval := w1_evalCond_two (m := μ) henviB henvnB hmodB (by omega) hn32B
    have hgLt : g + 1 < nn := by
      rw [hguardEval] at hgTrue
      exact of_decide_eq_true (Except.ok.inj hgTrue)
    have hgLtnn : g < nn := by omega
    have hg32 : g < 2 ^ 32 := by omega
    let envNext : Env := Env.update env' "i" (.int ((g + 2 : Nat) : Int))
    obtain ⟨blkA, hblkA, hboundA, halA, hcanA⟩ := w1_a_data hDb hvb
    have hxd : g + 2 ≤ x := by omega
    have hyd : y + g + 2 < 2 ^ 32 := by omega
    obtain ⟨blkB, m1, m2, hm1, hblkB, hboundB, halB, hcanB, hm2, hv1, hv2,
      hwa1, hwb1, hwa2, hwb2, hfp_a, hfp_ab⟩ :=
      w1_transfer_two_stores D hDb hvb hblkA hboundA halA hcanA hwaB hwbB
        hxd hyd hx32B
    have hEqA : Sealean.Val.normalize 32 (((x - g : Nat) : Int) - (2 : Int)) =
        ((x - (g + 2) : Nat) : Int) := by
      have h := w1_norm_sub_nat_cast (a := x - g) (d := 2) (by omega) (by omega)
      have hsub : x - g - 2 = x - (g + 2) := by omega
      rw [hsub] at h
      exact h
    let Ae : SExpr := SExpr.arith SArithOp.sub
      (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
      (SExpr.num 2 STy.int) STy.u32
    let Be : SExpr := SExpr.arith SArithOp.add
      (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
      (SExpr.num 2 STy.int) STy.u32
    let Ce : SExpr := SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
      (SExpr.num 2 STy.int) STy.u32
    have hevalA : Sealean.C.Source.evalExpr env' μ Ae =
        .ok (.int ((x - (g + 2) : Nat) : Int)) := by
      simpa [Ae] using
        w1i_evalExpr_dec_region (x := "a") (ρ := D.a) (blk := blkA)
          (cur := x - g) (res := x - (g + 2)) (d := 2)
          henvaB hblkA hboundA hwaB w1_castVal_int_u32_two w1_normalize32_two hEqA
    have hreadsA : ExprReads env' μ Ae
        (((Footprint.empty.union Footprint.empty).union
          (Footprint.range D.a.block D.a.off 4)).union Footprint.empty) := by
      simpa [Ae] using
        w1i_exprReads_arith_index (x := "a") (ρ := D.a) (blk := blkA)
          (op := SArithOp.sub) (d := 2) henvaB hblkA hboundA
    have hcastA : castVal Ae.ty
        (SLValue.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32).ty
        (.int ((x - (g + 2) : Nat) : Int)) =
        .ok (.int ((x - (g + 2) : Nat) : Int)) :=
      w1i_cast_u32_nat (by omega : x - (g + 2) < 2 ^ 32)
    have hstoreA : μ.store .u32 D.a.block D.a.off
        (.int ((x - (g + 2) : Nat) : Int)) = .ok m1 := by
      rw [hm1]
      exact w1_storeU32_eq hblkA hboundA halA hcanA
    have hEqB : Sealean.Val.normalize 32 (((y + g : Nat) : Int) + (2 : Int)) =
        ((y + g + 2 : Nat) : Int) :=
      w1_norm_add_nat_cast (a := y + g) (d := 2) hyd
    have hevalB : Sealean.C.Source.evalExpr env' m1 Be =
        .ok (.int ((y + g + 2 : Nat) : Int)) := by
      simpa [Be] using
        w1i_evalExpr_inc_region (x := "b") (ρ := D.b) (blk := blkB)
          (cur := y + g) (res := y + g + 2) (d := 2)
          henvbB hblkB hboundB hwb1 w1_castVal_int_u32_two w1_normalize32_two hEqB
    have hreadsB : ExprReads env' m1 Be
        (((Footprint.empty.union Footprint.empty).union
          (Footprint.range D.b.block D.b.off 4)).union Footprint.empty) := by
      simpa [Be] using
        w1i_exprReads_arith_index (x := "b") (ρ := D.b) (blk := blkB)
          (op := SArithOp.add) (d := 2) henvbB hblkB hboundB
    have hcastB : castVal Be.ty
        (SLValue.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32).ty
        (.int ((y + g + 2 : Nat) : Int)) =
        .ok (.int ((y + g + 2 : Nat) : Int)) :=
      w1i_cast_u32_nat hyd
    have hstoreB : m1.store .u32 D.b.block D.b.off
        (.int ((y + g + 2 : Nat) : Int)) = .ok m2 := by
      rw [hm2]
      exact w1_storeU32_eq hblkB hboundB halB hcanB
    have hEqC : Sealean.Val.normalize 32 ((g : Int) + (2 : Int)) =
        ((g + 2 : Nat) : Int) :=
      w1_norm_add_nat_cast (a := g) (d := 2) (by omega)
    have hevalC : Sealean.C.Source.evalExpr env' m2 Ce =
        .ok (.int ((g + 2 : Nat) : Int)) := by
      simpa [Ce] using
        w1i_evalExpr_add_i (m := m2) (cur := g) (res := g + 2) (d := 2)
          henviB hg32 w1_castVal_int_u32_two w1_normalize32_two hEqC
    have hcastC : castVal Ce.ty (SLValue.var "i" STy.u32).ty
        (.int ((g + 2 : Nat) : Int)) = .ok (.int ((g + 2 : Nat) : Int)) :=
      w1i_cast_u32_nat (by omega : g + 2 < 2 ^ 32)
    have hsubA : FootprintSubset (Footprint.range D.a.block D.a.off 4)
        (w1Contract D).footprint := w1_range_subset_union_a hDb
    have hsubB : FootprintSubset (Footprint.range D.b.block D.b.off 4)
        (w1Contract D).footprint := w1_range_subset_union_b hDb
    have hshape1 : HeapShape2 (w1Contract D).footprint Footprint.empty m m1 :=
      w1i_heapShape2_store (hshape := hshape) hsubA hstoreA
    have hshape2 : HeapShape2 (w1Contract D).footprint Footprint.empty m m2 :=
      w1i_heapShape2_store (hshape := hshape1) hsubB hstoreB
    have hclosedB : (w1Contract D).footprint.Closed := w1i_footprint_closed D hDb
    have hcellμ : ∀ l ∈ (w1Contract D).footprint,
        ∃ v, μ.cell? l.block l.off = some v := by
      intro l hl
      have hsome : (PartialMap.get? M l).isSome = true := (hdom.2 l).mp hl
      cases hv' : PartialMap.get? M l with
      | none => simp [hv'] at hsome
      | some v => exact ⟨v, hcont l v hv'⟩
    have hcell1 := w1i_cell_exist_store hstoreA hcellμ
    have hcell2 := w1i_cell_exist_store hstoreB hcell1
    let M1 : HeapMap := cellMapOf m1 (w1Contract D).footprint
    let M2 : HeapMap := cellMapOf m2 (w1Contract D).footprint
    have hdom1 : CellDomain M1 (w1Contract D).footprint :=
      (cellMapOf_domain hclosedB hcell1).2
    have hcont1 : CellContents M1 m1 := (cellMapOf_domain hclosedB hcell1).1
    have hdom2 : CellDomain M2 (w1Contract D).footprint :=
      (cellMapOf_domain hclosedB hcell2).2
    have hcont2 : CellContents M2 m2 := (cellMapOf_domain hclosedB hcell2).1
    have hmodNext : (g + 2) % 2 = 0 := by
      rw [Nat.add_mod, hmodB]
    have hwb2' : wordAt m2 D.b = some (y + (g + 2)) := by
      simpa [Nat.add_assoc] using hwb2
    have hinvNext : w1TwoInv D x y nn m (g + 2) envNext m2 := by
      refine ⟨hDb, hv2, ?_, ?_, ?_, ?_, hmodNext, by omega, hnxB, hn32B,
        hx32B, hy32B, hyn32B, hwa2, hwb2', ?_⟩
      · dsimp only [envNext]
        rw [w1_env_update_i_a]
        exact henvaB
      · dsimp only [envNext]
        rw [w1_env_update_i_b]
        exact henvbB
      · dsimp only [envNext]
        rw [w1_env_update_i_n]
        exact henvnB
      · dsimp only [envNext]
        exact w1_env_update_i_self env' _
      · exact WithinFootprint.trans hfp0B hfp_ab
    have hguardNextEq : evalCond envNext m2 w1TwoCond =
        .ok (decide (g + 3 < nn)) := by
      have hi' : envNext "i" = some (.int (((g + 2 : Nat)) : Int)) := by
        dsimp only [envNext]
        exact w1_env_update_i_self env' _
      have hn' : envNext "n" = some (.int (nn : Int)) := by
        dsimp only [envNext]
        rw [w1_env_update_i_n]
        exact henvnB
      have h := w1_evalCond_two (m := m2) (i := g + 2) (n := nn) hi' hn'
        hmodNext (by omega) hn32B
      have hidx : (g + 2) + 1 = g + 3 := by omega
      simpa [hidx] using h
    let A : SStmt := SStmt.assign
      (SLValue.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32) Ae
    let B : SStmt := SStmt.assign
      (SLValue.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32) Be
    let C : SStmt := SStmt.assign (SLValue.var "i" STy.u32) Ce
    let K : SCont := .loop w1TwoCond w1TwoIterBody
      (.seq (.seq w1TwoCleanupBody (.ret none)) .stop)
    let B0 : SState := ⟨env', μ, w1Prog, STy.void, SStmt.seq A (SStmt.seq B C), K⟩
    let B1 : SState := ⟨env', μ, w1Prog, STy.void, A, SCont.seq (SStmt.seq B C) K⟩
    let B2 : SState := ⟨env', m1, w1Prog, STy.void, SStmt.seq B C, K⟩
    let B3 : SState := ⟨env', m1, w1Prog, STy.void, B, SCont.seq C K⟩
    let B4 : SState := ⟨env', m2, w1Prog, STy.void, C, K⟩
    have hacc01 : StepAccess B0 (.step B1) :=
      w1i_stepAccess_seq env' μ w1Prog STy.void A (SStmt.seq B C) K
    have hacc12 : StepAccess B1 (.step B2) :=
      w1i_stepAccess_assignHeap_region
        (D := D) (p := w1Prog) (retTy := STy.void) (env := env')
        (m := μ) (m' := m1) (rest := SStmt.seq B C) (k' := K)
        (ρ := D.a) (x := "a") (rhs := Ae)
        hDb hvb (by simp [W1Placement.toPlacement]) hDb.1 hDb.2.1
        henvaB hevalA hreadsA hcastA hstoreA
    have hacc23 : StepAccess B2 (.step B3) :=
      w1i_stepAccess_seq env' m1 w1Prog STy.void B C K
    have hacc34 : StepAccess B3 (.step B4) :=
      w1i_stepAccess_assignHeap_region
        (D := D) (p := w1Prog) (retTy := STy.void) (env := env')
        (m := m1) (m' := m2) (rest := C) (k' := K)
        (ρ := D.b) (x := "b") (rhs := Be)
        hDb hv1 (by simp [W1Placement.toPlacement]) hDb.2.2.1 hDb.2.2.2.1
        henvbB hevalB hreadsB hcastB hstoreB
    have hWP4 : heapOwn γ M2 -∗
        WP (Expr.runningExpr B4) @ Iris.Stuckness.NotStuck ;
          ⊤ [{ r, iprop(⌜φ r⌝) }] := by
      by_cases hnext : g + 3 < nn
      · have hgNextTrue : evalCond envNext m2 w1TwoCond = .ok true := by
          rw [hguardNextEq]
          exact congrArg Except.ok (decide_eq_true_eq.mpr hnext)
        let Bnext : SState :=
          loopBodyState w1Prog STy.void w1TwoCond w1TwoIterBody
            (.seq (.seq w1TwoCleanupBody (.ret none)) .stop) envNext m2
        have hacc45 : StepAccess B4 (.step Bnext) :=
          w1i_stepAccess_assignLocal_loopTrue
            (p := w1Prog) (retTy := STy.void) (env := env') (m := m2)
            (c := w1TwoCond) (body := w1TwoIterBody)
            (k := .seq (.seq w1TwoCleanupBody (.ret none)) .stop) (d := 2)
            (v := .int ((g + 2 : Nat) : Int))
            (v' := .int ((g + 2 : Nat) : Int))
            hevalC hcastC
            (by simpa [envNext] using hgNextTrue)
            (fun μ' => w1i_evalCond_two_irrel
              (Env.update env' "i" (.int ((g + 2 : Nat) : Int))) μ' m2)
        have hWPnext := IH (g + 2) envNext m2 M2 hinvNext (by omega)
          hshape2 hdom2 hcont2 hgNextTrue
        exact twp_assignLocal (hlc := hlc) (iG := iG) (γ := γ)
          (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
          (M := M2) (M' := M2) (s' := Bnext) (φ := φ)
          (v := .int ((g + 2 : Nat) : Int))
          (v' := .int ((g + 2 : Nat) : Int))
          hSI hshape2 hshape2 hdom2 hcont2 hdom2 hcont2 hacc45.step hacc45 hWPnext
      · have hgNextFalse : evalCond envNext m2 w1TwoCond = .ok false := by
          rw [hguardNextEq]
          exact congrArg Except.ok (decide_eq_false_iff_not.mpr hnext)
        let Bexit : SState :=
          ⟨envNext, m2, w1Prog, STy.void,
            SStmt.seq w1TwoCleanupBody (.ret none), SCont.stop⟩
        have hacc45 : StepAccess B4 (.step Bexit) :=
          w1i_stepAccess_assignLocal_loopFalse
            (p := w1Prog) (retTy := STy.void) (env := env') (m := m2)
            (c := w1TwoCond) (body := w1TwoIterBody)
            (rest := SStmt.seq w1TwoCleanupBody (.ret none))
            (k0 := SCont.stop) (d := 2)
            (v := .int ((g + 2 : Nat) : Int))
            (v' := .int ((g + 2 : Nat) : Int))
            hevalC hcastC
            (by simpa [envNext] using hgNextFalse)
            (fun μ' => w1i_evalCond_two_irrel
              (Env.update env' "i" (.int ((g + 2 : Nat) : Int))) μ' m2)
        have hWPexit := hCleanupWP envNext m2 M2 (g + 2) hinvNext hgNextFalse
          hshape2 hdom2 hcont2
        exact twp_assignLocal (hlc := hlc) (iG := iG) (γ := γ)
          (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
          (M := M2) (M' := M2) (s' := Bexit) (φ := φ)
          (v := .int ((g + 2 : Nat) : Int))
          (v' := .int ((g + 2 : Nat) : Int))
          hSI hshape2 hshape2 hdom2 hcont2 hdom2 hcont2 hacc45.step hacc45 hWPexit
    have hWP3 : heapOwn γ M1 -∗
        WP (Expr.runningExpr B3) @ Iris.Stuckness.NotStuck ;
          ⊤ [{ r, iprop(⌜φ r⌝) }] :=
      twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
        (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
        (M := M1) (M' := M2) (s := B3) (s' := B4) (φ := φ)
        (fun σ ns obs nt => hSI σ ns obs nt)
        hshape1 hshape2 hdom1 hcont1 hdom2 hcont2 hacc34 hWP4
    have hWP2 : heapOwn γ M1 -∗
        WP (Expr.runningExpr B2) @ Iris.Stuckness.NotStuck ;
          ⊤ [{ r, iprop(⌜φ r⌝) }] :=
      twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
        (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
        (M := M1) (M' := M1) (s := B2) (s' := B3) (φ := φ)
        (fun σ ns obs nt => hSI σ ns obs nt)
        hshape1 hshape1 hdom1 hcont1 hdom1 hcont1 hacc23 hWP3
    have hWP1 : heapOwn γ M -∗
        WP (Expr.runningExpr B1) @ Iris.Stuckness.NotStuck ;
          ⊤ [{ r, iprop(⌜φ r⌝) }] :=
      twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
        (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
        (M := M) (M' := M1) (s := B1) (s' := B2) (φ := φ)
        (fun σ ns obs nt => hSI σ ns obs nt)
        hshape hshape1 hdom hcont hdom1 hcont1 hacc12 hWP2
    have hWP0 : heapOwn γ M -∗
        WP (Expr.runningExpr B0) @ Iris.Stuckness.NotStuck ;
          ⊤ [{ r, iprop(⌜φ r⌝) }] :=
      twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
        (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
        (M := M) (M' := M) (s := B0) (s' := B1) (φ := φ)
        (fun σ ns obs nt => hSI σ ns obs nt)
        hshape hshape hdom hcont hdom hcont hacc01 hWP1
    simpa [Expr.runningExpr, loopBodyState, B0, A, B, C, K, w1TwoIterBody,
      w1TwoCond, w1TwoCleanupBody, Ae, Be, Ce] using hWP0
  have hLoopWP : heapOwn γ M0 -∗
      WP (Expr.runningExpr
        (loopHeadState w1Prog STy.void w1TwoCond w1TwoIterBody
          (.seq (.seq w1TwoCleanupBody (.ret none)) .stop) envI m)) @
        Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }] :=
    rule_loop (hlc := hlc) (iG := iG) (γ := γ)
      (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
      (M0 := M0) (p := w1Prog) (retTy := STy.void)
      (c := w1TwoCond) (body := w1TwoIterBody)
      (k := .seq (.seq w1TwoCleanupBody (.ret none)) .stop)
      (G := Nat) (g0 := 0) (env0 := envI) (m0 := m)
      (L := w1TwoGhost D x y nn m) (φ := φ)
      hSI hshape0 hdom0 hcont0 hInit hGuardTwo hTrueAccessTwo hFalseTwo hBodyTwo
  let s0 : SState := Sealean.C.Source.initState w1TwoFunc w1Prog args m
  let s1 : SState :=
    ⟨envP, m, w1Prog, STy.void, SStmt.decl "i" STy.u32 (SExpr.num 0 STy.int),
      SCont.seq
        (SStmt.seq (SStmt.loop w1TwoCond w1TwoIterBody)
          (SStmt.seq w1TwoCleanupBody (SStmt.ret none)))
        SCont.stop⟩
  let s2 : SState :=
    ⟨envI, m, w1Prog, STy.void,
      SStmt.seq (SStmt.loop w1TwoCond w1TwoIterBody)
        (SStmt.seq w1TwoCleanupBody (SStmt.ret none)), SCont.stop⟩
  let s3 : SState :=
    loopHeadState w1Prog STy.void w1TwoCond w1TwoIterBody
      (.seq (.seq w1TwoCleanupBody (.ret none)) .stop) envI m
  have hacc01 : StepAccess s0 (.step s1) := by
    have h := w1i_stepAccess_seq envP m w1Prog STy.void
      (SStmt.decl "i" STy.u32 (SExpr.num 0 STy.int))
      (SStmt.seq (SStmt.loop w1TwoCond w1TwoIterBody)
        (SStmt.seq w1TwoCleanupBody (SStmt.ret none)))
      SCont.stop
    simpa [s0, s1, envP, Sealean.C.Source.initState, w1TwoFunc,
      w1TwoExpectedBody, w1TwoCond, w1TwoIterBody, w1TwoCleanupBody] using h
  have hacc12 : StepAccess s1 (.step s2) := by
    simpa [s1, s2, envI] using
      w1i_stepAccess_decl_i0 w1Prog STy.void envP m
        (SStmt.seq (SStmt.loop w1TwoCond w1TwoIterBody)
          (SStmt.seq w1TwoCleanupBody (SStmt.ret none)))
        SCont.stop
  have hacc23 : StepAccess s2 (.step s3) := by
    simpa [s2, s3, loopHeadState] using
      w1i_stepAccess_seq envI m w1Prog STy.void
        (SStmt.loop w1TwoCond w1TwoIterBody)
        (SStmt.seq w1TwoCleanupBody (SStmt.ret none)) SCont.stop
  have hWP3 : heapOwn γ M0 -∗
      WP (Expr.runningExpr s3) @ Iris.Stuckness.NotStuck ;
        ⊤ [{ r, iprop(⌜φ r⌝) }] := hLoopWP
  have hWP2 : heapOwn γ M0 -∗
      WP (Expr.runningExpr s2) @ Iris.Stuckness.NotStuck ;
        ⊤ [{ r, iprop(⌜φ r⌝) }] :=
    twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
      (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
      (M := M0) (M' := M0) (s := s2) (s' := s3) (φ := φ)
      (fun σ ns obs nt => hSI σ ns obs nt)
      hshape0 hshape0 hdom0 hcont0 hdom0 hcont0 hacc23 hWP3
  have hWP1 : heapOwn γ M0 -∗
      WP (Expr.runningExpr s1) @ Iris.Stuckness.NotStuck ;
        ⊤ [{ r, iprop(⌜φ r⌝) }] :=
    twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
      (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
      (M := M0) (M' := M0) (s := s1) (s' := s2) (φ := φ)
      (fun σ ns obs nt => hSI σ ns obs nt)
      hshape0 hshape0 hdom0 hcont0 hdom0 hcont0 hacc12 hWP2
  have hWP0 : heapOwn γ M0 -∗
      WP (Expr.runningExpr s0) @ Iris.Stuckness.NotStuck ;
        ⊤ [{ r, iprop(⌜φ r⌝) }] :=
    twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
      (priv := (w1Contract D).footprint) (pub := Footprint.empty) (snap := m)
      (M := M0) (M' := M0) (s := s0) (s' := s1) (φ := φ)
      (fun σ ns obs nt => hSI σ ns obs nt)
      hshape0 hshape0 hdom0 hcont0 hdom0 hcont0 hacc01 hWP1
  have hEqInit : Expr.initExpr w1TwoFunc w1Prog args = Expr.runningExpr s0 := by
    rw [Expr.initExpr_eq_runningExpr]
  have hWP0' : heapOwn γ M0 -∗
      WP (Expr.initExpr w1TwoFunc w1Prog args) @ Iris.Stuckness.NotStuck ;
        ⊤ [{ r, iprop(⌜(w1Contract D).post args m r.v r.mem ∧
          Compare.WithinFootprint m r.mem (w1Contract D).footprint⌝) }] := by
    rw [hEqInit]
    simpa [φ] using hWP0
  isplitl [Hauth]
  · iunfold stateI
    iunfold physStateI
    iunfold physInterp
    iexists M0
    iunfold heapAuth at Hauth
    iframe Hauth
    ipureintro
    exact ⟨hcont0, hdom0, hshape0⟩
  · iapply hWP0' $$ Hown

/-! ## Frozen `Compare.Verified` targets for both W1 entries -/

theorem w1_one_verified (D : W1Placement) :
    Compare.Verified w1Prog "transfer_one" (w1Contract D) := by
  refine verified_of_TWPFor (GF := HeapGF) (f := w1OneFunc) w1_one_lookup rfl rfl ?_
  intro args m hpre
  exact w1_one_TWPFor D args m hpre

theorem w1_two_verified (D : W1Placement) :
    Compare.Verified w1Prog "transfer_two" (w1Contract D) := by
  refine verified_of_TWPFor (GF := HeapGF) (f := w1TwoFunc) w1_two_lookup rfl rfl ?_
  intro args m hpre
  exact w1_two_TWPFor D args m hpre

/-! ## Concrete zero/one/two/three and boundary-sum witnesses -/

private theorem w1_range_map_getD {α : Type} (l : List α) (d : α) :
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

private theorem w1_load_u32_of_block {m : Mem} {blk : Alloc} {b : Block} {o : Offset} {z : Int}
    (hblk : m.blocks b = some blk)
    (hbound : o + 4 ≤ blk.size) (hal : o % 4 = 0)
    (hdata : ∀ i, i < 4 → blk.data (o + i) = (Chunk.encode .u32 (.int z)).getD i .undef)
    (h0 : 0 ≤ z) (hlt : z < (2 : Int) ^ 32) :
    m.load .u32 b o = .ok (.int z) := by
  have henclen : (Chunk.encode .u32 (.int z)).length = 4 := by
    simp [Chunk.encode, Chunk.encodeInt, Chunk.size]
  have hany : (Chunk.encode .u32 (.int z)).any (fun c => c == MemVal.undef) = false := by
    have he : Chunk.encode .u32 (.int z) = w1_encList 4 z := by
      simp [Chunk.encode, Chunk.encodeInt, Chunk.size, w1_encList]
    rw [he]
    simp [w1_encList, memval_byte_beq_undef]
  have hcells : (List.range (Chunk.size .u32)).map (fun i => blk.data (o + i)) =
      Chunk.encode .u32 (.int z) := by
    have hmap : (List.range (Chunk.size .u32)).map (fun i => blk.data (o + i)) =
        (List.range 4).map (fun i => (Chunk.encode .u32 (.int z)).getD i .undef) := by
      apply List.map_congr_left
      intro i hi
      have hi4 : i < 4 := by simpa [Chunk.size] using hi
      exact hdata i hi4
    rw [hmap, ← henclen]
    exact w1_range_map_getD _ _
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
  exact congrArg Except.ok (w1_decode_encode_u32 z h0 hlt)

private noncomputable def w1WordBlock (x y : Nat) : Alloc :=
  { size := 8
    data := fun j =>
      if j < 4 then (Chunk.encode .u32 (.int (x : Int))).getD j .undef
      else if j < 8 then (Chunk.encode .u32 (.int (y : Int))).getD (j - 4) .undef
      else .undef
    writable := fun _ => true }

private theorem w1WordMem_blocks (x y : Nat) :
    (w1WordMem x y).blocks 1 = some (w1WordBlock x y) := by
  simp [w1WordMem, w1WordBlock]

private theorem w1_wordMem_load_a (x y : Nat) (hx : x < 2 ^ 32) :
    (w1WordMem x y).load .u32 1 0 = .ok (.int (x : Int)) := by
  have hdata : ∀ i, i < 4 → (w1WordBlock x y).data (0 + i) =
      (Chunk.encode .u32 (.int (x : Int))).getD i .undef := by
    intro i hi
    have h0i : 0 + i = i := Nat.zero_add i
    rw [h0i]
    simp [w1WordBlock, hi]
  have hlt : (x : Int) < (2 : Int) ^ 32 := by
    rw [w1_pow32_cast]
    exact_mod_cast hx
  exact w1_load_u32_of_block (m := w1WordMem x y) (blk := w1WordBlock x y)
    (b := 1) (o := 0) (z := (x : Int))
    (w1WordMem_blocks x y) (by simp [w1WordBlock]) (by decide) hdata
    (Int.natCast_nonneg x) hlt

private theorem w1_wordMem_load_b (x y : Nat) (hy : y < 2 ^ 32) :
    (w1WordMem x y).load .u32 1 4 = .ok (.int (y : Int)) := by
  have hdata : ∀ i, i < 4 → (w1WordBlock x y).data (4 + i) =
      (Chunk.encode .u32 (.int (y : Int))).getD i .undef := by
    intro i hi
    have hnot : ¬ (4 + i < 4) := by omega
    have hlt8 : 4 + i < 8 := by omega
    have hsub : 4 + i - 4 = i := by omega
    simp [w1WordBlock, hnot, hlt8, hsub]
  have hlt : (y : Int) < (2 : Int) ^ 32 := by
    rw [w1_pow32_cast]
    exact_mod_cast hy
  exact w1_load_u32_of_block (m := w1WordMem x y) (blk := w1WordBlock x y)
    (b := 1) (o := 4) (z := (y : Int))
    (w1WordMem_blocks x y) (by simp [w1WordBlock]) (by decide) hdata
    (Int.natCast_nonneg y) hlt

private theorem w1_wordMem_wordAt_a (x y : Nat) (hx : x < 2 ^ 32) :
    wordAt (w1WordMem x y) w1PlacementWitness.a = some x := by
  unfold wordAt
  have hload : (w1WordMem x y).load .u32 w1PlacementWitness.a.block
      w1PlacementWitness.a.off = .ok (.int (x : Int)) := by
    simpa [w1PlacementWitness] using w1_wordMem_load_a x y hx
  rw [hload]
  simp [w1_int_toNat_ofNat]

private theorem w1_wordMem_wordAt_b (x y : Nat) (hy : y < 2 ^ 32) :
    wordAt (w1WordMem x y) w1PlacementWitness.b = some y := by
  unfold wordAt
  have hload : (w1WordMem x y).load .u32 w1PlacementWitness.b.block
      w1PlacementWitness.b.off = .ok (.int (y : Int)) := by
    simpa [w1PlacementWitness] using w1_wordMem_load_b x y hy
  rw [hload]
  simp [w1_int_toNat_ofNat]

private theorem w1_wordMem_valid (x y : Nat) :
    w1PlacementWitness.toPlacement.Valid (w1WordMem x y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show RegionsDisjoint [w1PlacementWitness.a, w1PlacementWitness.b]
    have hdisj : w1PlacementWitness.a.Disjoint w1PlacementWitness.b :=
      w1Placement_witness.2.2.2.2
    simp [Placement.WellFormed, W1Placement.toPlacement, Placement.allRegions,
      RegionsDisjoint, hdisj]
  · intro r hr
    simp only [W1Placement.toPlacement, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp [w1WordMem, w1PlacementWitness, Mem.inBounds, Mem.writable, Alloc.canWrite]
    · simp [w1WordMem, w1PlacementWitness, Mem.inBounds, Mem.writable, Alloc.canWrite]
  · intro r hr
    simp [W1Placement.toPlacement] at hr
  · intro r hr
    simp [W1Placement.toPlacement] at hr

private theorem w1_witness_pre {x y n : Nat}
    (hwa : wordAt (w1WordMem x y) w1PlacementWitness.a = some x)
    (hwb : wordAt (w1WordMem x y) w1PlacementWitness.b = some y)
    (hnlt : n < 2 ^ 32) (hsum : x + y < 2 ^ 32) (hnx : n ≤ x) :
    (w1Contract w1PlacementWitness).pre (w1WitnessArgs n) (w1WordMem x y) := by
  unfold w1Contract
  refine ⟨w1Placement_witness, w1_wordMem_valid x y, ?_⟩
  dsimp [w1WitnessArgs, w1PlacementWitness]
  refine ⟨rfl, rfl, rfl, rfl, Int.natCast_nonneg n, ?_, x, y, hwa, hwb, hsum, ?_⟩
  · have h' : (n : Int) < ((2 ^ 32 : Nat) : Int) := by exact_mod_cast hnlt
    exact h'
  · simpa [w1_int_toNat_ofNat n] using hnx

private theorem w1_one_run_at {x y n : Nat}
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (hn : n < 2 ^ 32)
    (hsum : x + y < 2 ^ 32) (hnx : n ≤ x) :
    ∃ r : SourceResult,
      Compare.Run w1Prog "transfer_one" (w1WitnessArgs n) (w1WordMem x y) r ∧
      wordAt r.mem w1PlacementWitness.a = some (x - n) ∧
      wordAt r.mem w1PlacementWitness.b = some (y + n) := by
  have hwa := w1_wordMem_wordAt_a x y hx
  have hwb := w1_wordMem_wordAt_b x y hy
  have hpre := w1_witness_pre hwa hwb hn hsum hnx
  obtain ⟨r, hrun, hpost, _hfp⟩ :=
    run_of_TWPFor (GF := HeapGF) (p := w1Prog) (entry := "transfer_one")
      (f := w1OneFunc) w1_one_lookup
      (w1_one_TWPFor w1PlacementWitness (w1WitnessArgs n) (w1WordMem x y) hpre)
  have hpost' := hpost
  unfold w1Contract at hpost'
  dsimp [w1WitnessArgs] at hpost'
  obtain ⟨x0, y0, hx0, hy0, hx0', hy0', _hv⟩ := hpost'
  have hxEq : x0 = x := Option.some.inj (hx0.symm.trans hwa)
  have hyEq : y0 = y := Option.some.inj (hy0.symm.trans hwb)
  subst x0; subst y0
  have hnToNat : (((n : Nat)) : Int).toNat = n := w1_int_toNat_ofNat n
  refine ⟨r, hrun, ?_, ?_⟩
  · simpa [hnToNat] using hx0'
  · simpa [hnToNat] using hy0'

private theorem w1_two_run_at {x y n : Nat}
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (hn : n < 2 ^ 32)
    (hsum : x + y < 2 ^ 32) (hnx : n ≤ x) :
    ∃ r : SourceResult,
      Compare.Run w1Prog "transfer_two" (w1WitnessArgs n) (w1WordMem x y) r ∧
      wordAt r.mem w1PlacementWitness.a = some (x - n) ∧
      wordAt r.mem w1PlacementWitness.b = some (y + n) := by
  have hwa := w1_wordMem_wordAt_a x y hx
  have hwb := w1_wordMem_wordAt_b x y hy
  have hpre := w1_witness_pre hwa hwb hn hsum hnx
  obtain ⟨r, hrun, hpost, _hfp⟩ :=
    run_of_TWPFor (GF := HeapGF) (p := w1Prog) (entry := "transfer_two")
      (f := w1TwoFunc) w1_two_lookup
      (w1_two_TWPFor w1PlacementWitness (w1WitnessArgs n) (w1WordMem x y) hpre)
  have hpost' := hpost
  unfold w1Contract at hpost'
  dsimp [w1WitnessArgs] at hpost'
  obtain ⟨x0, y0, hx0, hy0, hx0', hy0', _hv⟩ := hpost'
  have hxEq : x0 = x := Option.some.inj (hx0.symm.trans hwa)
  have hyEq : y0 = y := Option.some.inj (hy0.symm.trans hwb)
  subst x0; subst y0
  have hnToNat : (((n : Nat)) : Int).toNat = n := w1_int_toNat_ofNat n
  refine ⟨r, hrun, ?_, ?_⟩
  · simpa [hnToNat] using hx0'
  · simpa [hnToNat] using hy0'

theorem w1_one_witnesses :
  (∃ (r0 r1 r2 r3 : SourceResult),
    Compare.Run w1Prog "transfer_one" (w1WitnessArgs 0) (w1WordMem 10 20) r0 ∧
    wordAt r0.mem w1PlacementWitness.a = some 10 ∧
      wordAt r0.mem w1PlacementWitness.b = some 20 ∧
    Compare.Run w1Prog "transfer_one" (w1WitnessArgs 1) (w1WordMem 10 20) r1 ∧
    wordAt r1.mem w1PlacementWitness.a = some 9 ∧
      wordAt r1.mem w1PlacementWitness.b = some 21 ∧
    Compare.Run w1Prog "transfer_one" (w1WitnessArgs 2) (w1WordMem 10 20) r2 ∧
    wordAt r2.mem w1PlacementWitness.a = some 8 ∧
      wordAt r2.mem w1PlacementWitness.b = some 22 ∧
    Compare.Run w1Prog "transfer_one" (w1WitnessArgs 3) (w1WordMem 10 20) r3 ∧
    wordAt r3.mem w1PlacementWitness.a = some 7 ∧
      wordAt r3.mem w1PlacementWitness.b = some 23) ∧
  (∃ (rB : SourceResult),
    Compare.Run w1Prog "transfer_one" (w1WitnessArgs 4294967295)
      (w1WordMem 4294967295 0) rB ∧
    wordAt rB.mem w1PlacementWitness.a = some 0 ∧
      wordAt rB.mem w1PlacementWitness.b = some 4294967295) := by
  obtain ⟨r0, h0r, h0a, h0b⟩ := w1_one_run_at (x := 10) (y := 20) (n := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r1, h1r, h1a, h1b⟩ := w1_one_run_at (x := 10) (y := 20) (n := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r2, h2r, h2a, h2b⟩ := w1_one_run_at (x := 10) (y := 20) (n := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r3, h3r, h3a, h3b⟩ := w1_one_run_at (x := 10) (y := 20) (n := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨rB, hBr, hBa, hBb⟩ := w1_one_run_at (x := 4294967295) (y := 0)
    (n := 4294967295) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨r0, r1, r2, r3, h0r, ?_, ?_, h1r, ?_, ?_, h2r, ?_, ?_, h3r, ?_, ?_⟩,
    ⟨rB, hBr, ?_, ?_⟩⟩
  · simpa using h0a
  · simpa using h0b
  · simpa using h1a
  · simpa using h1b
  · simpa using h2a
  · simpa using h2b
  · simpa using h3a
  · simpa using h3b
  · simpa using hBa
  · simpa using hBb

theorem w1_two_witnesses :
  (∃ (r0 r1 r2 r3 : SourceResult),
    Compare.Run w1Prog "transfer_two" (w1WitnessArgs 0) (w1WordMem 10 20) r0 ∧
    wordAt r0.mem w1PlacementWitness.a = some 10 ∧
      wordAt r0.mem w1PlacementWitness.b = some 20 ∧
    Compare.Run w1Prog "transfer_two" (w1WitnessArgs 1) (w1WordMem 10 20) r1 ∧
    wordAt r1.mem w1PlacementWitness.a = some 9 ∧
      wordAt r1.mem w1PlacementWitness.b = some 21 ∧
    Compare.Run w1Prog "transfer_two" (w1WitnessArgs 2) (w1WordMem 10 20) r2 ∧
    wordAt r2.mem w1PlacementWitness.a = some 8 ∧
      wordAt r2.mem w1PlacementWitness.b = some 22 ∧
    Compare.Run w1Prog "transfer_two" (w1WitnessArgs 3) (w1WordMem 10 20) r3 ∧
    wordAt r3.mem w1PlacementWitness.a = some 7 ∧
      wordAt r3.mem w1PlacementWitness.b = some 23) ∧
  (∃ (rB : SourceResult),
    Compare.Run w1Prog "transfer_two" (w1WitnessArgs 4294967295)
      (w1WordMem 4294967295 0) rB ∧
    wordAt rB.mem w1PlacementWitness.a = some 0 ∧
      wordAt rB.mem w1PlacementWitness.b = some 4294967295) := by
  obtain ⟨r0, h0r, h0a, h0b⟩ := w1_two_run_at (x := 10) (y := 20) (n := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r1, h1r, h1a, h1b⟩ := w1_two_run_at (x := 10) (y := 20) (n := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r2, h2r, h2a, h2b⟩ := w1_two_run_at (x := 10) (y := 20) (n := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r3, h3r, h3a, h3b⟩ := w1_two_run_at (x := 10) (y := 20) (n := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨rB, hBr, hBa, hBb⟩ := w1_two_run_at (x := 4294967295) (y := 0)
    (n := 4294967295) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨r0, r1, r2, r3, h0r, ?_, ?_, h1r, ?_, ?_, h2r, ?_, ?_, h3r, ?_, ?_⟩,
    ⟨rB, hBr, ?_, ?_⟩⟩
  · simpa using h0a
  · simpa using h0b
  · simpa using h1a
  · simpa using h1b
  · simpa using h2a
  · simpa using h2b
  · simpa using h3a
  · simpa using h3b
  · simpa using hBa
  · simpa using hBb

/-! ## Placement-explicit W1 replacement over frozen relational statements -/

def w1Decode : Val → Option Nat :=
  fun v => match v with | .undef => some 0 | _ => none

private theorem w1_writeFootprint_eq (D : W1Placement) :
    (w1Contract D).footprint = D.toPlacement.writeFootprint := by
  show D.a.footprint.union D.b.footprint = regionsFootprint ([D.a, D.b] ++ [])
  simp [W1Placement.toPlacement, regionsFootprint, Footprint.union, List.flatMap]

theorem w1_replacement (D₁ D₂ : W1Placement) (F : Footprint)
    (hF : ∀ l, l ∈ F → l ∉ D₁.toPlacement.writeFootprint ∧ l ∉ D₂.toPlacement.writeFootprint)
    (a : List Val) (m₁ : Mem) (b : List Val) (m₂ : Mem)
    (hrel : Compare.RelatedInputs D₁.toPlacement D₂.toPlacement
      (fun a m₁ b m₂ => (w1Contract D₁).pre a m₁ ∧ (w1Contract D₂).pre b m₂) a m₁ b m₂) :
    ∃ r t : SourceResult,
      Compare.Run w1Prog "transfer_one" a m₁ r ∧
      Compare.Run w1Prog "transfer_two" b m₂ t ∧
      Compare.RelatedOutputs D₁.toPlacement D₂.toPlacement
        (fun a m₁ b m₂ r t => (w1Contract D₁).post a m₁ r.v r.mem ∧
          (w1Contract D₂).post b m₂ t.v t.mem ∧ r.v = t.v) w1Decode a m₁ r b m₂ t ∧
      WithinFootprint m₁ r.mem (D₁.toPlacement.writeFootprint.union F) ∧
      WithinFootprint m₂ t.mem (D₂.toPlacement.writeFootprint.union F) := by
  unfold Compare.RelatedInputs at hrel
  obtain ⟨_hv1, _hv2, hpre1, hpre2⟩ := hrel
  obtain ⟨r, hrun1, hpost1, hfp1⟩ :=
    run_of_TWPFor (GF := HeapGF) (p := w1Prog) (entry := "transfer_one")
      (f := w1OneFunc) w1_one_lookup (w1_one_TWPFor D₁ a m₁ hpre1)
  obtain ⟨t, hrun2, hpost2, hfp2⟩ :=
    run_of_TWPFor (GF := HeapGF) (p := w1Prog) (entry := "transfer_two")
      (f := w1TwoFunc) w1_two_lookup (w1_two_TWPFor D₂ b m₂ hpre2)
  obtain ⟨_, _, _, _, _, _, _, hargs1, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    w1_pre_decomp hpre1
  obtain ⟨_, _, _, _, _, _, _, hargs2, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    w1_pre_decomp hpre2
  have hv1undef : r.v = .undef := by
    have h := hpost1
    unfold w1Contract at h
    rw [hargs1] at h
    dsimp only at h
    obtain ⟨_, _, _, _, _, _, hv⟩ := h
    exact hv
  have hv2undef : t.v = .undef := by
    have h := hpost2
    unfold w1Contract at h
    rw [hargs2] at h
    dsimp only at h
    obtain ⟨_, _, _, _, _, _, hv⟩ := h
    exact hv
  have hw1' : WithinFootprint m₁ r.mem D₁.toPlacement.writeFootprint := by
    rw [← w1_writeFootprint_eq D₁]
    exact hfp1
  have hw2' : WithinFootprint m₂ t.mem D₂.toPlacement.writeFootprint := by
    rw [← w1_writeFootprint_eq D₂]
    exact hfp2
  refine ⟨r, t, hrun1, hrun2, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, hw1', hw2'⟩
    · simp only [w1Decode]
      rw [hv1undef, hv2undef]
    · exact ⟨hpost1, hpost2, hv1undef.trans hv2undef.symm⟩
  · exact hw1'.mono (FootprintSubset.union_left _ _)
  · exact hw2'.mono (FootprintSubset.union_left _ _)

/-! ## Direct stuttering exercise -/

noncomputable def W1BodyState (env : Env) (m : Mem) (body : SStmt) (cond : SExpr)
    (rest : SStmt) : SState :=
  ⟨env, m, w1Prog, STy.void, body, .loop cond body (.seq rest .stop)⟩

def w1Sync (D : W1Placement) (x y n i : Nat) (m0 : Mem)
    (envL : Env) (mL : Mem) (envR : Env) (mR : Mem) : Prop :=
  w1TwoInv D x y n m0 i envL mL ∧ w1OneInv D x y n m0 i envR mR

def w1LeftAhead (D : W1Placement) (x y n i : Nat) (m0 : Mem)
    (envL : Env) (mL : Mem) (envR : Env) (mR : Mem) : Prop :=
  w1TwoInv D x y n m0 (i + 2) envL mL ∧ w1OneInv D x y n m0 i envR mR

theorem w1_direct_relational_left (D : W1Placement) (x y n i : Nat) (m0 : Mem)
    (envL : Env) (mL : Mem) (envR : Env) (mR : Mem)
    (hSync : w1Sync D x y n i m0 envL mL envR mR) (hNext : i + 3 < n) :
    ∃ (envL' : Env) (mL' : Mem),
      SRunN (W1BodyState envL mL w1TwoIterBody w1TwoCond (.seq w1TwoCleanupBody (.ret none))) 5
        (.step (W1BodyState envL' mL' w1TwoIterBody w1TwoCond (.seq w1TwoCleanupBody (.ret none)))) ∧
      w1LeftAhead D x y n i m0 envL' mL' envR mR := by
  rcases hSync with ⟨hTwo, hOne⟩
  have hguard : evalCond envL mL w1TwoCond = .ok true := by
    rcases hTwo with ⟨_, _, _, _, henvn, henvi, hmod, _, _, hn32, _, _, _, _, _, _⟩
    have h := w1_evalCond_two (m := mL) henvi henvn hmod (by omega) hn32
    rw [h]
    exact congrArg Except.ok (decide_eq_true_eq.mpr (by omega))
  obtain ⟨envL', mL', _henvEq, hrun, _hguard', _hfp, hinv'⟩ :=
    w1_two_body_run_true D hTwo hguard hNext
  refine ⟨envL', mL', ?_, ⟨hinv', hOne⟩⟩
  simpa [W1BodyState, w1TwoIterState] using hrun

theorem w1_direct_relational_right (D : W1Placement) (x y n i : Nat) (m0 : Mem)
    (envL : Env) (mL : Mem) (envR : Env) (mR : Mem)
    (hAhead : w1LeftAhead D x y n i m0 envL mL envR mR) (hNext : i + 3 < n) :
    ∃ (envR1 : Env) (mR1 : Mem) (envR2 : Env) (mR2 : Mem),
      SRunN (W1BodyState envR mR w1OneIterBody w1OneCond (.ret none)) 5
        (.step (W1BodyState envR1 mR1 w1OneIterBody w1OneCond (.ret none))) ∧
      SRunN (W1BodyState envR1 mR1 w1OneIterBody w1OneCond (.ret none)) 5
        (.step (W1BodyState envR2 mR2 w1OneIterBody w1OneCond (.ret none))) ∧
      w1Sync D x y n (i + 2) m0 envL mL envR2 mR2 := by
  rcases hAhead with ⟨hTwo2, hOne⟩
  have hguard1 : evalCond envR mR w1OneCond = .ok true := by
    rcases hOne with ⟨_, _, _, _, henvn, henvi, hile, _, hn32, _, _, _, _, _, _⟩
    have h := w1_evalCond_one (m := mR) henvi henvn (by omega) hn32
    rw [h]
    exact congrArg Except.ok (decide_eq_true_eq.mpr (by omega))
  obtain ⟨envR1, mR1, _henv1Eq, hrun1, _hguard1', _hfp1, hinv1⟩ :=
    w1_one_body_run_true D hOne hguard1 (by omega)
  have hguard2 : evalCond envR1 mR1 w1OneCond = .ok true := by
    rcases hinv1 with ⟨_, _, _, _, henvn', henvi', _, _, hn32', _, _, _, _, _, _⟩
    have h := w1_evalCond_one (m := mR1) henvi' henvn' (by omega) hn32'
    rw [h]
    exact congrArg Except.ok (decide_eq_true_eq.mpr (by omega))
  obtain ⟨envR2, mR2, _henv2Eq, hrun2, _hguard2', _hfp2, hinv2⟩ :=
    w1_one_body_run_true D hinv1 hguard2 (by omega)
  have hidx : (i + 1) + 1 = i + 2 := by omega
  rw [hidx] at hinv2
  refine ⟨envR1, mR1, envR2, mR2, ?_, ?_, ⟨hTwo2, hinv2⟩⟩
  · simpa [W1BodyState, w1OneIterState] using hrun1
  · simpa [W1BodyState, w1OneIterState] using hrun2

theorem w1_direct_stuttering (D : W1Placement) (x y n i : Nat) (m0 : Mem)
    (envL : Env) (mL : Mem) (envR : Env) (mR : Mem)
    (hSync : w1Sync D x y n i m0 envL mL envR mR) (hNext : i + 3 < n) :
    ∃ (envL' : Env) (mL' : Mem) (envR1 : Env) (mR1 : Mem) (envR2 : Env) (mR2 : Mem),
      SRunN (W1BodyState envL mL w1TwoIterBody w1TwoCond (.seq w1TwoCleanupBody (.ret none))) 5
        (.step (W1BodyState envL' mL' w1TwoIterBody w1TwoCond (.seq w1TwoCleanupBody (.ret none)))) ∧
      SRunN (W1BodyState envR mR w1OneIterBody w1OneCond (.ret none)) 5
        (.step (W1BodyState envR1 mR1 w1OneIterBody w1OneCond (.ret none))) ∧
      SRunN (W1BodyState envR1 mR1 w1OneIterBody w1OneCond (.ret none)) 5
        (.step (W1BodyState envR2 mR2 w1OneIterBody w1OneCond (.ret none))) ∧
      w1Sync D x y n (i + 2) m0 envL' mL' envR2 mR2 := by
  obtain ⟨envL', mL', hrunL, hAhead'⟩ :=
    w1_direct_relational_left D x y n i m0 envL mL envR mR hSync hNext
  obtain ⟨envR1, mR1, envR2, mR2, hrunR1, hrunR2, hSync'⟩ :=
    w1_direct_relational_right D x y n i m0 envL' mL' envR mR hAhead' hNext
  exact ⟨envL', mL', envR1, mR1, envR2, mR2, hrunL, hrunR1, hrunR2, hSync'⟩

/-! ## Odd-case cleanup discharge -/

theorem w1_direct_relational_odd (D : W1Placement) (x y j : Nat) (m0 : Mem)
    (envL : Env) (mL : Mem) (envR : Env) (mR : Mem)
    (hSync : w1Sync D x y (2 * j + 1) (2 * j) m0 envL mL envR mR) :
    ∃ (vL : Val) (mL' : Mem) (vR : Val) (mR' : Mem),
      SHaltsTo ⟨envL, mL, w1Prog, STy.void,
          .loop w1TwoCond w1TwoIterBody, .seq (.seq w1TwoCleanupBody (.ret none)) .stop⟩
        (.ret vL mL') ∧
      SHaltsTo ⟨envR, mR, w1Prog, STy.void,
          .loop w1OneCond w1OneIterBody, .seq (.ret none) .stop⟩
        (.ret vR mR') ∧
      vL = .undef ∧ vR = .undef ∧
      wordAt mL' D.a = some (x - (2 * j + 1)) ∧
      wordAt mL' D.b = some (y + (2 * j + 1)) ∧
      wordAt mR' D.a = some (x - (2 * j + 1)) ∧
      wordAt mR' D.b = some (y + (2 * j + 1)) ∧
      WithinFootprint mL mL' (w1Contract D).footprint ∧
      WithinFootprint mR mR' (w1Contract D).footprint := by
  rcases hSync with ⟨hTwo, hOne⟩
  have hguardTwoF : evalCond envL mL w1TwoCond = .ok false := by
    rcases hTwo with ⟨_, _, _, _, henvn, henvi, hmod, _, _, hn32, _, _, _, _, _, _⟩
    have h := w1_evalCond_two (m := mL) henvi henvn hmod (by omega) hn32
    have hltfalse : ¬ (2 * j + 1 < 2 * j + 1) := by omega
    rw [h]
    exact congrArg Except.ok (decide_eq_false_iff_not.mpr hltfalse)
  obtain ⟨vL, mL', hcleanupHalts, hvL, hwaL, hwbL, hfpL⟩ :=
    w1_two_cleanup D hTwo hguardTwoF
  have hloopStepL : SStep
      ⟨envL, mL, w1Prog, STy.void, .loop w1TwoCond w1TwoIterBody,
        .seq (.seq w1TwoCleanupBody (.ret none)) .stop⟩
      (.step ⟨envL, mL, w1Prog, STy.void,
        .seq w1TwoCleanupBody (.ret none), .stop⟩) :=
    SStep.loopEnter (SResume.loopFalse hguardTwoF SResume.seq)
  have hhaltsL : SHaltsTo
      ⟨envL, mL, w1Prog, STy.void, .loop w1TwoCond w1TwoIterBody,
        .seq (.seq w1TwoCleanupBody (.ret none)) .stop⟩ (.ret vL mL') :=
    w1_halts_of_step hloopStepL hcleanupHalts
  have hguardOne : evalCond envR mR w1OneCond = .ok true := by
    rcases hOne with ⟨_, _, _, _, henvn, henvi, hile, _, hn32, _, _, _, _, _, _⟩
    have h := w1_evalCond_one (m := mR) henvi henvn (by omega) hn32
    rw [h]
    exact congrArg Except.ok (decide_eq_true_eq.mpr (by omega))
  obtain ⟨envR', mR', _henvEq, hrunOne5, _hcondF, hfpR, hinvOne'⟩ :=
    w1_one_body_run_false D hOne hguardOne (by omega)
  have hretR : SStep ⟨envR', mR', w1Prog, STy.void, .ret none, .stop⟩
      (.ret .undef mR') :=
    SStep.retNone rfl (SResumeRet.stop .undef)
  have hbodyR : SHaltsTo (w1OneIterState envR mR) (.ret .undef mR') :=
    w1_halts_of_run hrunOne5 (SHaltsTo.ret (SRunN.ret hretR))
  have hloopStepR : SStep
      ⟨envR, mR, w1Prog, STy.void, .loop w1OneCond w1OneIterBody,
        .seq (.ret none) .stop⟩
      (.step ⟨envR, mR, w1Prog, STy.void, w1OneIterBody,
        .loop w1OneCond w1OneIterBody (.seq (.ret none) .stop)⟩) :=
    SStep.loopEnter (SResume.loopTrue hguardOne)
  have hhaltsR : SHaltsTo
      ⟨envR, mR, w1Prog, STy.void, .loop w1OneCond w1OneIterBody,
        .seq (.ret none) .stop⟩ (.ret .undef mR') :=
    w1_halts_of_step hloopStepR hbodyR
  rcases hinvOne' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwaR, hwbR, _⟩
  exact ⟨vL, mL', .undef, mR', hhaltsL, hhaltsR, hvL, rfl, hwaL, hwbL,
    hwaR, hwbR, hfpL, hfpR⟩

/-! ## Incremental equality of one batched and two unary body iterations -/

theorem w1_incremental_eq (D : W1Placement) {x y n i : Nat} {m0 : Mem} {env : Env} {m : Mem}
    (hTwo : w1TwoInv D x y n m0 i env m) (hOne : w1OneInv D x y n m0 i env m)
    (hNext : i + 3 < n) :
    ∃ (envR1 : Env) (mR1 : Mem) (envR2 : Env) (mR2 : Mem) (envL : Env) (mL : Mem),
      SRunN (W1BodyState env m w1OneIterBody w1OneCond (.ret none)) 5
        (.step (W1BodyState envR1 mR1 w1OneIterBody w1OneCond (.ret none))) ∧
      SRunN (W1BodyState envR1 mR1 w1OneIterBody w1OneCond (.ret none)) 5
        (.step (W1BodyState envR2 mR2 w1OneIterBody w1OneCond (.ret none))) ∧
      SRunN (W1BodyState env m w1TwoIterBody w1TwoCond (.seq w1TwoCleanupBody (.ret none))) 5
        (.step (W1BodyState envL mL w1TwoIterBody w1TwoCond (.seq w1TwoCleanupBody (.ret none)))) ∧
      envR2 = envL ∧
      wordAt mR2 D.a = wordAt mL D.a ∧
      wordAt mR2 D.b = wordAt mL D.b := by
  have hguard1 : evalCond env m w1OneCond = .ok true := by
    rcases hOne with ⟨_, _, _, _, henvn, henvi, hile, _, hn32, _, _, _, _, _, _⟩
    have h := w1_evalCond_one (m := m) henvi henvn (by omega) hn32
    rw [h]
    exact congrArg Except.ok (decide_eq_true_eq.mpr (by omega))
  obtain ⟨envR1, mR1, henvR1Eq, hrun1, _hg1, _hfp1, hinvR1⟩ :=
    w1_one_body_run_true D hOne hguard1 (by omega)
  have hguard2 : evalCond envR1 mR1 w1OneCond = .ok true := by
    rcases hinvR1 with ⟨_, _, _, _, henvn', henvi', _, _, hn32', _, _, _, _, _, _⟩
    have h := w1_evalCond_one (m := mR1) henvi' henvn' (by omega) hn32'
    rw [h]
    exact congrArg Except.ok (decide_eq_true_eq.mpr (by omega))
  obtain ⟨envR2, mR2, henvR2Eq, hrun2, _hg2, _hfp2, hinvR2⟩ :=
    w1_one_body_run_true D hinvR1 hguard2 (by omega)
  have hguardD : evalCond env m w1TwoCond = .ok true := by
    rcases hTwo with ⟨_, _, _, _, henvn, henvi, hmod, _, _, hn32, _, _, _, _, _, _⟩
    have h := w1_evalCond_two (m := m) henvi henvn hmod (by omega) hn32
    rw [h]
    exact congrArg Except.ok (decide_eq_true_eq.mpr (by omega))
  obtain ⟨envL, mL, henvLEq, hrunD, _hgD, _hfpD, hinvL⟩ :=
    w1_two_body_run_true D hTwo hguardD hNext
  have hidx : (i + 1) + 1 = i + 2 := by omega
  rw [hidx] at hinvR2
  have henvEq : envR2 = envL := by
    rw [henvR2Eq, henvR1Eq, henvLEq]
    exact w1_env_update_idem env (.int ((i + 1 : Nat) : Int))
      (.int ((i + 2 : Nat) : Int))
  rcases hinvR2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwaR, hwbR, _⟩
  rcases hinvL with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hwaL, hwbL, _⟩
  refine ⟨envR1, mR1, envR2, mR2, envL, mL, ?_, ?_, ?_, henvEq, ?_, ?_⟩
  · simpa [W1BodyState, w1OneIterState] using hrun1
  · simpa [W1BodyState, w1OneIterState] using hrun2
  · simpa [W1BodyState, w1TwoIterState] using hrunD
  · rw [hwaR, hwaL]
  · rw [hwbR, hwbL]

/-! ## Intermediate-write observation -/

theorem w1_intermediate_write_observed :
    (∃ sA sB sEnd : SState,
      SRunN (W1BodyState (w1EnvFor w1PlacementWitness 5 0) (w1WordMem 5 7) w1OneIterBody w1OneCond (.ret none)) 2 (.step sA) ∧
      SRunN sA 2 (.step sB) ∧ SRunN sB 1 (.step sEnd) ∧
      wordAt sA.mem w1PlacementWitness.a = some 4 ∧
      wordAt sA.mem w1PlacementWitness.b = some 7 ∧
      wordAt sB.mem w1PlacementWitness.a = some 4 ∧
      wordAt sB.mem w1PlacementWitness.b = some 8 ∧
      sEnd.env "i" = some (.int 1) ∧
      wordAt sEnd.mem w1PlacementWitness.a = some 4 ∧
      wordAt sEnd.mem w1PlacementWitness.b = some 8) ∧
    (∃ tA tB tEnd : SState,
      SRunN (W1BodyState (w1EnvFor w1PlacementWitness 5 0) (w1WordMem 5 7) w1TwoIterBody w1TwoCond (.seq w1TwoCleanupBody (.ret none))) 2 (.step tA) ∧
      SRunN tA 2 (.step tB) ∧ SRunN tB 1 (.step tEnd) ∧
      wordAt tA.mem w1PlacementWitness.a = some 3 ∧
      wordAt tA.mem w1PlacementWitness.b = some 7 ∧
      wordAt tB.mem w1PlacementWitness.a = some 3 ∧
      wordAt tB.mem w1PlacementWitness.b = some 9 ∧
      tEnd.env "i" = some (.int 2) ∧
      wordAt tEnd.mem w1PlacementWitness.a = some 3 ∧
      wordAt tEnd.mem w1PlacementWitness.b = some 9) := by
  let D : W1Placement := w1PlacementWitness
  let e : Env := w1EnvFor w1PlacementWitness 5 0
  let m : Mem := w1WordMem 5 7
  have hD : D.WellFormed := w1Placement_witness
  have hv : D.toPlacement.Valid m := w1_wordMem_valid 5 7
  have hwa0 : wordAt m D.a = some 5 := by
    dsimp only [D, m]
    exact w1_wordMem_wordAt_a 5 7 (by decide)
  have hwb0 : wordAt m D.b = some 7 := by
    dsimp only [D, m]
    exact w1_wordMem_wordAt_b 5 7 (by decide)
  have hea : e "a" = some (.ptr D.a.block D.a.off) := by
    dsimp only [e, D]
    exact w1_envFor_a w1PlacementWitness 5 0
  have heb : e "b" = some (.ptr D.b.block D.b.off) := by
    dsimp only [e, D]
    exact w1_envFor_b w1PlacementWitness 5 0
  have hen : e "n" = some (.int 5) := by
    dsimp only [e]
    exact w1_envFor_n w1PlacementWitness 5 0
  have hei : e "i" = some (.int 0) := by
    dsimp only [e]
    exact w1_envFor_i w1PlacementWitness 5 0
  obtain ⟨blkA, hblkA, hboundA, halA, hcanA⟩ := w1_a_data hD hv
  refine ⟨?_, ?_⟩
  · -- one iteration
    have hxd1 : 0 + 1 ≤ 5 := by decide
    have hyd1 : 7 + 0 + 1 < 2 ^ 32 := by decide
    have hx32_1 : 5 < 2 ^ 32 := by decide
    obtain ⟨blkB, m1, m2, hm1, hblkB, hboundB, halB, hcanB, hm2, hv1, hv2,
      hwa1, hwb1, hwa2, hwb2, _hfp_a, _hfp_ab⟩ :=
      w1_transfer_two_stores (D := D) (m := m) (x := 5) (y := 7) (i := 0) (d := 1)
        (blkA := blkA) hD hv hblkA hboundA halA hcanA hwa0 hwb0 hxd1 hyd1 hx32_1
    obtain ⟨hloadA0, hxA0, hxAlt⟩ := w1_wordAt_data hwa0
    have haLoad0 : Sealean.C.Source.evalExpr e m
        (.index (.var "a" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32) =
        .ok (.int ((5 : Nat) : Int)) :=
      w1_evalExpr_a_load (D := D) hea hblkA hboundA hloadA0
    have hEqA : Sealean.Val.normalize 32 ((5 : Int) - (1 : Int)) =
        ((5 - (0 + 1) : Nat) : Int) := by
      have h := w1_norm_sub_nat_cast (a := 5) (d := 1) (by decide) (by decide)
      have hsub : 5 - 1 = 5 - (0 + 1) := by decide
      rw [hsub] at h
      exact h
    have hevalA : Sealean.C.Source.evalExpr e m
        (SExpr.arith SArithOp.sub
          (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.num 1 STy.int) STy.u32) =
        .ok (.int ((5 - (0 + 1) : Nat) : Int)) :=
      w1_evalExpr_sub_nat_to
        (base := .index (.var "a" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32)
        (x := (5 : Int)) (d := 1) (res := 5 - (0 + 1))
        haLoad0 rfl (by decide) (by decide) w1_castVal_int_u32_one w1_normalize32_one hEqA
    have hAstore0 := w1_storeLValue_a (D := D) hea hblkA hboundA halA hcanA
      (z := ((5 - (0 + 1) : Nat) : Int))
      (Int.natCast_nonneg _)
      (by rw [w1_pow32_cast]; exact_mod_cast (show 5 - (0 + 1) < 2 ^ 32 by decide))
    have hAstore : Sealean.C.Source.storeLValue e m
        (.index (.var "a" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32)
        (SExpr.arith SArithOp.sub
          (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.num 1 STy.int) STy.u32).ty
        (.int ((5 - (0 + 1) : Nat) : Int)) = .ok m1 := by
      have htmp := hAstore0
      rw [← hm1] at htmp
      simpa [SExpr.ty] using htmp
    obtain ⟨hloadB1, hyB0, hyBlt⟩ := w1_wordAt_data hwb1
    have hbLoad1 : Sealean.C.Source.evalExpr e m1
        (.index (.var "b" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32) =
        .ok (.int ((7 + 0 : Nat) : Int)) :=
      w1_evalExpr_b_load (D := D) heb hblkB hboundB hloadB1
    have hEqB : Sealean.Val.normalize 32
        (((7 + 0 : Nat) : Int) + (1 : Int)) = ((7 + 0 + 1 : Nat) : Int) :=
      w1_norm_add_nat_cast (a := 7 + 0) (d := 1) hyd1
    have hevalB : Sealean.C.Source.evalExpr e m1
        (SExpr.arith SArithOp.add
          (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.num 1 STy.int) STy.u32) =
        .ok (.int ((7 + 0 + 1 : Nat) : Int)) :=
      w1_evalExpr_add_nat_to
        (base := .index (.var "b" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32)
        (x := ((7 + 0 : Nat) : Int)) (d := 1) (res := 7 + 0 + 1)
        hbLoad1 rfl hyB0 hyBlt w1_castVal_int_u32_one w1_normalize32_one hEqB
    have hBstore0 := w1_storeLValue_b (D := D) heb hblkB hboundB halB hcanB
      (z := ((7 + 0 + 1 : Nat) : Int))
      (Int.natCast_nonneg _)
      (by rw [w1_pow32_cast]; exact_mod_cast hyd1)
    have hBstore : Sealean.C.Source.storeLValue e m1
        (.index (.var "b" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32)
        (SExpr.arith SArithOp.add
          (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.num 1 STy.int) STy.u32).ty
        (.int ((7 + 0 + 1 : Nat) : Int)) = .ok m2 := by
      have htmp := hBstore0
      rw [← hm2] at htmp
      simpa [SExpr.ty] using htmp
    let env' : Env := Env.update e "i" (.int 1)
    have hevalC : Sealean.C.Source.evalExpr e m2
        (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32) =
        .ok (.int 1) := by
      have hbase : Sealean.C.Source.evalExpr e m2 (.var "i" STy.u32) =
          .ok (.int 0) := by simp [Sealean.C.Source.evalExpr, hei]
      have hEq : Sealean.Val.normalize 32 ((0 : Int) + (1 : Int)) = (1 : Int) := by
        have h := w1_norm_add_nat_cast (a := 0) (d := 1) (by decide)
        simpa using h
      exact w1_evalExpr_add_nat_to (base := .var "i" STy.u32) (x := (0 : Int))
        (d := 1) (res := 1) hbase rfl (by decide) (by decide)
        w1_castVal_int_u32_one w1_normalize32_one hEq
    have hcastC : castVal STy.u32 STy.u32 (.int 1) = .ok (.int 1) :=
      w1_castVal_u32_u32_range (by decide) (by decide)
    have hguard1 : evalCond env' m2 w1OneCond = .ok true := by
      have henv'i : env' "i" = some (.int 1) := by
        dsimp only [env']
        exact w1_env_update_i_self e (.int 1)
      have henv'n : env' "n" = some (.int 5) := by
        dsimp only [env']
        rw [w1_env_update_i_n]
        exact hen
      have h := w1_evalCond_one (m := m2) (i := 1) (n := 5)
        (by simpa using henv'i) (by simpa using henv'n) (by decide) (by decide)
      rw [h]
      exact congrArg Except.ok (decide_eq_true_eq.mpr (by decide))
    let A : SStmt := SStmt.assign
      (SLValue.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
      (SExpr.arith SArithOp.sub
        (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num 1 STy.int) STy.u32)
    let B : SStmt := SStmt.assign
      (SLValue.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
      (SExpr.arith SArithOp.add
        (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num 1 STy.int) STy.u32)
    let C : SStmt := SStmt.assign (SLValue.var "i" STy.u32)
      (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32)
    let K : SCont := .loop w1OneCond w1OneIterBody (.seq (.ret none) .stop)
    let s1 : SState := ⟨e, m, w1Prog, STy.void, A, .seq (SStmt.seq B C) K⟩
    let sA : SState := ⟨e, m1, w1Prog, STy.void, SStmt.seq B C, K⟩
    let s3 : SState := ⟨e, m1, w1Prog, STy.void, B, .seq C K⟩
    let sB : SState := ⟨e, m2, w1Prog, STy.void, C, K⟩
    let sEnd : SState := W1BodyState env' m2 w1OneIterBody w1OneCond (.ret none)
    have hstep1 : SStep (W1BodyState e m w1OneIterBody w1OneCond (.ret none)) (.step s1) := by
      have hs : SStep ⟨e, m, w1Prog, STy.void, SStmt.seq A (SStmt.seq B C), K⟩
          (.step ⟨e, m, w1Prog, STy.void, A, .seq (SStmt.seq B C) K⟩) := SStep.seqStep
      simpa [W1BodyState, w1OneIterBody, A, B, C, K, s1] using hs
    have hstep2 : SStep s1 (.step sA) := by
      have hs : SStep ⟨e, m, w1Prog, STy.void, A, .seq (SStmt.seq B C) K⟩
          (.step ⟨e, m1, w1Prog, STy.void, SStmt.seq B C, K⟩) :=
        SStep.assignHeap (a := SExpr.var "a" (STy.ptr STy.u32))
          (i := SExpr.num 0 STy.int) (t := STy.u32)
          (e := SExpr.arith SArithOp.sub
            (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
            (SExpr.num 1 STy.int) STy.u32)
          (v := .int ((5 - (0 + 1) : Nat) : Int)) (m' := m1)
          hevalA hAstore SResume.seq
      simpa [A, s1, sA] using hs
    have hstep3 : SStep sA (.step s3) := by
      have hs : SStep ⟨e, m1, w1Prog, STy.void, SStmt.seq B C, K⟩
          (.step ⟨e, m1, w1Prog, STy.void, B, .seq C K⟩) := SStep.seqStep
      simpa [sA, s3] using hs
    have hstep4 : SStep s3 (.step sB) := by
      have hs : SStep ⟨e, m1, w1Prog, STy.void, B, .seq C K⟩
          (.step ⟨e, m2, w1Prog, STy.void, C, K⟩) :=
        SStep.assignHeap (a := SExpr.var "b" (STy.ptr STy.u32))
          (i := SExpr.num 0 STy.int) (t := STy.u32)
          (e := SExpr.arith SArithOp.add
            (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
            (SExpr.num 1 STy.int) STy.u32)
          (v := .int ((7 + 0 + 1 : Nat) : Int)) (m' := m2)
          hevalB hBstore SResume.seq
      simpa [B, s3, sB] using hs
    have hstep5 : SStep sB (.step sEnd) := by
      have hres : SResume env' m2 w1Prog STy.void K
          (.step (W1BodyState env' m2 w1OneIterBody w1OneCond (.ret none))) :=
        SResume.loopTrue hguard1
      have hs : SStep ⟨e, m2, w1Prog, STy.void, C, K⟩
          (.step (W1BodyState env' m2 w1OneIterBody w1OneCond (.ret none))) := by
        have hass : SStep ⟨e, m2, w1Prog, STy.void,
            .assign (.var "i" STy.u32)
              (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32),
            K⟩
            (.step (W1BodyState env' m2 w1OneIterBody w1OneCond (.ret none))) :=
          SStep.assignLocal (x := "i") (t := STy.u32)
            (e := SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32)
            (v := .int 1) (v' := .int 1) hevalC hcastC hres
        simpa [C] using hass
      simpa [sB, sEnd] using hs
    have hrunA : SRunN (W1BodyState e m w1OneIterBody w1OneCond (.ret none)) 2 (.step sA) :=
      SRunN.step hstep1 (SRunN.step hstep2 (SRunN.zero sA))
    have hrunB : SRunN sA 2 (.step sB) :=
      SRunN.step hstep3 (SRunN.step hstep4 (SRunN.zero sB))
    have hrunEnd : SRunN sB 1 (.step sEnd) :=
      SRunN.step hstep5 (SRunN.zero sEnd)
    have hsAwa : wordAt sA.mem w1PlacementWitness.a = some 4 := by
      dsimp only [sA]
      simpa [D] using hwa1
    have hsAwb : wordAt sA.mem w1PlacementWitness.b = some 7 := by
      dsimp only [sA]
      simpa [D] using hwb1
    have hsBwa : wordAt sB.mem w1PlacementWitness.a = some 4 := by
      dsimp only [sB]
      simpa [D] using hwa2
    have hsBwb : wordAt sB.mem w1PlacementWitness.b = some 8 := by
      dsimp only [sB]
      simpa [D] using hwb2
    have hsEndEnv : sEnd.env "i" = some (.int 1) := by
      dsimp only [sEnd, W1BodyState]
      exact w1_env_update_i_self e (.int 1)
    have hsEndwa : wordAt sEnd.mem w1PlacementWitness.a = some 4 := by
      dsimp only [sEnd, W1BodyState]
      simpa [D] using hwa2
    have hsEndwb : wordAt sEnd.mem w1PlacementWitness.b = some 8 := by
      dsimp only [sEnd, W1BodyState]
      simpa [D] using hwb2
    exact ⟨sA, sB, sEnd, hrunA, hrunB, hrunEnd, hsAwa, hsAwb, hsBwa, hsBwb,
      hsEndEnv, hsEndwa, hsEndwb⟩
  · -- two iterations
    have hxd2 : 0 + 2 ≤ 5 := by decide
    have hyd2 : 7 + 0 + 2 < 2 ^ 32 := by decide
    have hx32_2 : 5 < 2 ^ 32 := by decide
    obtain ⟨blkB, m1, m2, hm1, hblkB, hboundB, halB, hcanB, hm2, hv1, hv2,
      hwa1, hwb1, hwa2, hwb2, _hfp_a, _hfp_ab⟩ :=
      w1_transfer_two_stores (D := D) (m := m) (x := 5) (y := 7) (i := 0) (d := 2)
        (blkA := blkA) hD hv hblkA hboundA halA hcanA hwa0 hwb0 hxd2 hyd2 hx32_2
    obtain ⟨hloadA0, hxA0, hxAlt⟩ := w1_wordAt_data hwa0
    have haLoad0 : Sealean.C.Source.evalExpr e m
        (.index (.var "a" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32) =
        .ok (.int ((5 : Nat) : Int)) :=
      w1_evalExpr_a_load (D := D) hea hblkA hboundA hloadA0
    have hEqA : Sealean.Val.normalize 32 ((5 : Int) - (2 : Int)) =
        ((5 - (0 + 2) : Nat) : Int) := by
      have h := w1_norm_sub_nat_cast (a := 5) (d := 2) (by decide) (by decide)
      have hsub : 5 - 2 = 5 - (0 + 2) := by decide
      rw [hsub] at h
      exact h
    have hevalA : Sealean.C.Source.evalExpr e m
        (SExpr.arith SArithOp.sub
          (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.num 2 STy.int) STy.u32) =
        .ok (.int ((5 - (0 + 2) : Nat) : Int)) :=
      w1_evalExpr_sub_nat_to
        (base := .index (.var "a" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32)
        (x := (5 : Int)) (d := 2) (res := 5 - (0 + 2))
        haLoad0 rfl (by decide) (by decide) w1_castVal_int_u32_two w1_normalize32_two hEqA
    have hAstore0 := w1_storeLValue_a (D := D) hea hblkA hboundA halA hcanA
      (z := ((5 - (0 + 2) : Nat) : Int))
      (Int.natCast_nonneg _)
      (by rw [w1_pow32_cast]; exact_mod_cast (show 5 - (0 + 2) < 2 ^ 32 by decide))
    have hAstore : Sealean.C.Source.storeLValue e m
        (.index (.var "a" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32)
        (SExpr.arith SArithOp.sub
          (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.num 2 STy.int) STy.u32).ty
        (.int ((5 - (0 + 2) : Nat) : Int)) = .ok m1 := by
      have htmp := hAstore0
      rw [← hm1] at htmp
      simpa [SExpr.ty] using htmp
    obtain ⟨hloadB1, hyB0, hyBlt⟩ := w1_wordAt_data hwb1
    have hbLoad1 : Sealean.C.Source.evalExpr e m1
        (.index (.var "b" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32) =
        .ok (.int ((7 + 0 : Nat) : Int)) :=
      w1_evalExpr_b_load (D := D) heb hblkB hboundB hloadB1
    have hEqB : Sealean.Val.normalize 32
        (((7 + 0 : Nat) : Int) + (2 : Int)) = ((7 + 0 + 2 : Nat) : Int) :=
      w1_norm_add_nat_cast (a := 7 + 0) (d := 2) hyd2
    have hevalB : Sealean.C.Source.evalExpr e m1
        (SExpr.arith SArithOp.add
          (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.num 2 STy.int) STy.u32) =
        .ok (.int ((7 + 0 + 2 : Nat) : Int)) :=
      w1_evalExpr_add_nat_to
        (base := .index (.var "b" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32)
        (x := ((7 + 0 : Nat) : Int)) (d := 2) (res := 7 + 0 + 2)
        hbLoad1 rfl hyB0 hyBlt w1_castVal_int_u32_two w1_normalize32_two hEqB
    have hBstore0 := w1_storeLValue_b (D := D) heb hblkB hboundB halB hcanB
      (z := ((7 + 0 + 2 : Nat) : Int))
      (Int.natCast_nonneg _)
      (by rw [w1_pow32_cast]; exact_mod_cast hyd2)
    have hBstore : Sealean.C.Source.storeLValue e m1
        (.index (.var "b" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32)
        (SExpr.arith SArithOp.add
          (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.num 2 STy.int) STy.u32).ty
        (.int ((7 + 0 + 2 : Nat) : Int)) = .ok m2 := by
      have htmp := hBstore0
      rw [← hm2] at htmp
      simpa [SExpr.ty] using htmp
    let env' : Env := Env.update e "i" (.int 2)
    have hevalC : Sealean.C.Source.evalExpr e m2
        (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 2 STy.int) STy.u32) =
        .ok (.int 2) := by
      have hbase : Sealean.C.Source.evalExpr e m2 (.var "i" STy.u32) =
          .ok (.int 0) := by simp [Sealean.C.Source.evalExpr, hei]
      have hEq : Sealean.Val.normalize 32 ((0 : Int) + (2 : Int)) = (2 : Int) := by
        have h := w1_norm_add_nat_cast (a := 0) (d := 2) (by decide)
        simpa using h
      exact w1_evalExpr_add_nat_to (base := .var "i" STy.u32) (x := (0 : Int))
        (d := 2) (res := 2) hbase rfl (by decide) (by decide)
        w1_castVal_int_u32_two w1_normalize32_two hEq
    have hcastC : castVal STy.u32 STy.u32 (.int 2) = .ok (.int 2) :=
      w1_castVal_u32_u32_range (by decide) (by decide)
    have hguard2 : evalCond env' m2 w1TwoCond = .ok true := by
      have henv'i : env' "i" = some (.int 2) := by
        dsimp only [env']
        exact w1_env_update_i_self e (.int 2)
      have henv'n : env' "n" = some (.int 5) := by
        dsimp only [env']
        rw [w1_env_update_i_n]
        exact hen
      have h := w1_evalCond_two (m := m2) (i := 2) (n := 5)
        (by simpa using henv'i) (by simpa using henv'n) (by decide) (by decide) (by decide)
      rw [h]
      exact congrArg Except.ok (decide_eq_true_eq.mpr (by decide))
    let A : SStmt := SStmt.assign
      (SLValue.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
      (SExpr.arith SArithOp.sub
        (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num 2 STy.int) STy.u32)
    let B : SStmt := SStmt.assign
      (SLValue.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
      (SExpr.arith SArithOp.add
        (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num 2 STy.int) STy.u32)
    let C : SStmt := SStmt.assign (SLValue.var "i" STy.u32)
      (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 2 STy.int) STy.u32)
    let K : SCont := .loop w1TwoCond w1TwoIterBody
      (.seq (.seq w1TwoCleanupBody (.ret none)) .stop)
    let t1 : SState := ⟨e, m, w1Prog, STy.void, A, .seq (SStmt.seq B C) K⟩
    let tA : SState := ⟨e, m1, w1Prog, STy.void, SStmt.seq B C, K⟩
    let t3 : SState := ⟨e, m1, w1Prog, STy.void, B, .seq C K⟩
    let tB : SState := ⟨e, m2, w1Prog, STy.void, C, K⟩
    let tEnd : SState := W1BodyState env' m2 w1TwoIterBody w1TwoCond
      (.seq w1TwoCleanupBody (.ret none))
    have hstep1 : SStep (W1BodyState e m w1TwoIterBody w1TwoCond
        (.seq w1TwoCleanupBody (.ret none))) (.step t1) := by
      have hs : SStep ⟨e, m, w1Prog, STy.void, SStmt.seq A (SStmt.seq B C), K⟩
          (.step ⟨e, m, w1Prog, STy.void, A, .seq (SStmt.seq B C) K⟩) := SStep.seqStep
      simpa [W1BodyState, w1TwoIterBody, A, B, C, K, t1] using hs
    have hstep2 : SStep t1 (.step tA) := by
      have hs : SStep ⟨e, m, w1Prog, STy.void, A, .seq (SStmt.seq B C) K⟩
          (.step ⟨e, m1, w1Prog, STy.void, SStmt.seq B C, K⟩) :=
        SStep.assignHeap (a := SExpr.var "a" (STy.ptr STy.u32))
          (i := SExpr.num 0 STy.int) (t := STy.u32)
          (e := SExpr.arith SArithOp.sub
            (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
            (SExpr.num 2 STy.int) STy.u32)
          (v := .int ((5 - (0 + 2) : Nat) : Int)) (m' := m1)
          hevalA hAstore SResume.seq
      simpa [A, t1, tA] using hs
    have hstep3 : SStep tA (.step t3) := by
      have hs : SStep ⟨e, m1, w1Prog, STy.void, SStmt.seq B C, K⟩
          (.step ⟨e, m1, w1Prog, STy.void, B, .seq C K⟩) := SStep.seqStep
      simpa [tA, t3] using hs
    have hstep4 : SStep t3 (.step tB) := by
      have hs : SStep ⟨e, m1, w1Prog, STy.void, B, .seq C K⟩
          (.step ⟨e, m2, w1Prog, STy.void, C, K⟩) :=
        SStep.assignHeap (a := SExpr.var "b" (STy.ptr STy.u32))
          (i := SExpr.num 0 STy.int) (t := STy.u32)
          (e := SExpr.arith SArithOp.add
            (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
            (SExpr.num 2 STy.int) STy.u32)
          (v := .int ((7 + 0 + 2 : Nat) : Int)) (m' := m2)
          hevalB hBstore SResume.seq
      simpa [B, t3, tB] using hs
    have hstep5 : SStep tB (.step tEnd) := by
      have hres : SResume env' m2 w1Prog STy.void K
          (.step (W1BodyState env' m2 w1TwoIterBody w1TwoCond
            (.seq w1TwoCleanupBody (.ret none)))) :=
        SResume.loopTrue hguard2
      have hs : SStep ⟨e, m2, w1Prog, STy.void, C, K⟩
          (.step (W1BodyState env' m2 w1TwoIterBody w1TwoCond
            (.seq w1TwoCleanupBody (.ret none)))) := by
        have hass : SStep ⟨e, m2, w1Prog, STy.void,
            .assign (.var "i" STy.u32)
              (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 2 STy.int) STy.u32),
            K⟩
            (.step (W1BodyState env' m2 w1TwoIterBody w1TwoCond
              (.seq w1TwoCleanupBody (.ret none)))) :=
          SStep.assignLocal (x := "i") (t := STy.u32)
            (e := SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 2 STy.int) STy.u32)
            (v := .int 2) (v' := .int 2) hevalC hcastC hres
        simpa [C] using hass
      simpa [tB, tEnd] using hs
    have hrunA : SRunN (W1BodyState e m w1TwoIterBody w1TwoCond
        (.seq w1TwoCleanupBody (.ret none))) 2 (.step tA) :=
      SRunN.step hstep1 (SRunN.step hstep2 (SRunN.zero tA))
    have hrunB : SRunN tA 2 (.step tB) :=
      SRunN.step hstep3 (SRunN.step hstep4 (SRunN.zero tB))
    have hrunEnd : SRunN tB 1 (.step tEnd) :=
      SRunN.step hstep5 (SRunN.zero tEnd)
    have htAwa : wordAt tA.mem w1PlacementWitness.a = some 3 := by
      dsimp only [tA]
      simpa [D] using hwa1
    have htAwb : wordAt tA.mem w1PlacementWitness.b = some 7 := by
      dsimp only [tA]
      simpa [D] using hwb1
    have htBwa : wordAt tB.mem w1PlacementWitness.a = some 3 := by
      dsimp only [tB]
      simpa [D] using hwa2
    have htBwb : wordAt tB.mem w1PlacementWitness.b = some 9 := by
      dsimp only [tB]
      simpa [D] using hwb2
    have htEndEnv : tEnd.env "i" = some (.int 2) := by
      dsimp only [tEnd, W1BodyState]
      exact w1_env_update_i_self e (.int 2)
    have htEndwa : wordAt tEnd.mem w1PlacementWitness.a = some 3 := by
      dsimp only [tEnd, W1BodyState]
      simpa [D] using hwa2
    have htEndwb : wordAt tEnd.mem w1PlacementWitness.b = some 9 := by
      dsimp only [tEnd, W1BodyState]
      simpa [D] using hwb2
    exact ⟨tA, tB, tEnd, hrunA, hrunB, hrunEnd, htAwa, htAwb, htBwa, htBwb,
      htEndEnv, htEndwa, htEndwb⟩

/-! ## Missing-cleanup mutant rejection -/

def w1NoCleanupBody : SStmt :=
  SStmt.seq (SStmt.decl "i" STy.u32 (SExpr.num 0 STy.int))
    (SStmt.seq (SStmt.loop w1TwoCond w1TwoIterBody) (SStmt.ret none))

def w1NoCleanupFunc : SFunc :=
  { name := "transfer_two", ret := .void,
    params := [("a", .ptr .u32), ("b", .ptr .u32), ("n", .u32)],
    body := w1NoCleanupBody }

candidateProgram w1NoCleanupProg
  (entry := "transfer_two")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .void))
  (src := "typedef unsigned int uint32_t;\n\nvoid transfer_one(uint32_t *a, uint32_t *b, uint32_t n) {\n  uint32_t i = 0;\n  while (i < n) {\n    a[0] = a[0] - 1;\n    b[0] = b[0] + 1;\n    i = i + 1;\n  }\n  return;\n}\n\nvoid transfer_two(uint32_t *a, uint32_t *b, uint32_t n) {\n  uint32_t i = 0;\n  while (i + 1 < n) {\n    a[0] = a[0] - 2;\n    b[0] = b[0] + 2;\n    i = i + 2;\n  }\n  return;\n}\n")

private theorem w1_noCleanup_lookup :
    w1NoCleanupProg.lookup "transfer_two" = some w1NoCleanupFunc := rfl

theorem w1Mutant_pre : (w1Contract w1PlacementWitness).pre (w1WitnessArgs 1) (w1WordMem 5 7) := by
  exact w1_witness_pre (x := 5) (y := 7) (n := 1)
    (w1_wordMem_wordAt_a 5 7 (by decide))
    (w1_wordMem_wordAt_b 5 7 (by decide))
    (by decide) (by decide) (by decide)

theorem w1Mutant_differs :
    (w1Contract w1PlacementWitness).pre (w1WitnessArgs 1) (w1WordMem 5 7) ∧
      ∃ m' : Mem,
        SHaltsTo (initState w1NoCleanupFunc w1NoCleanupProg (w1WitnessArgs 1) (w1WordMem 5 7))
          (.ret .undef m') ∧
        wordAt m' w1PlacementWitness.a = some 5 ∧
        wordAt m' w1PlacementWitness.b = some 7 ∧
        ¬ (w1Contract w1PlacementWitness).post (w1WitnessArgs 1) (w1WordMem 5 7) .undef m' := by
  refine ⟨w1Mutant_pre, ?_⟩
  let m0 : Mem := w1WordMem 5 7
  let envP : Env :=
    Sealean.C.Source.bindParams w1NoCleanupFunc.params (w1WitnessArgs 1)
  let env0 : Env := Env.update envP "i" (.int 0)
  have hargsList : w1WitnessArgs 1 = [.ptr 1 0, .ptr 1 4, .int 1] := rfl
  have henvPn : envP "n" = some (.int 1) := by
    dsimp only [envP]
    rw [hargsList]
    simp [w1NoCleanupFunc, Sealean.C.Source.bindParams]
  have hguardEq : evalCond env0 m0 w1TwoCond = .ok (decide (0 + 1 < 1)) := by
    have henv0i : env0 "i" = some (.int ((0 : Nat) : Int)) := by
      dsimp only [env0]
      simpa using w1_env_update_i_self envP (.int 0)
    have henv0n : env0 "n" = some (.int ((1 : Nat) : Int)) := by
      dsimp only [env0]
      rw [w1_env_update_i_n]
      simpa using henvPn
    exact w1_evalCond_two (m := m0) (i := 0) (n := 1)
      henv0i henv0n (by decide) (by decide) (by decide)
  have hguardF : evalCond env0 m0 w1TwoCond = .ok false := by
    rw [hguardEq]
    have hdec : decide (0 + 1 < 1) = false := by decide
    rw [hdec]
  have hstep1 : SStep (Sealean.C.Source.initState w1NoCleanupFunc w1NoCleanupProg (w1WitnessArgs 1) m0)
      (.step ⟨envP, m0, w1NoCleanupProg, STy.void, .decl "i" STy.u32 (.num 0 STy.int),
        .seq (.seq (.loop w1TwoCond w1TwoIterBody) (.ret none)) .stop⟩) :=
    SStep.seqStep
  have hstep2 : SStep ⟨envP, m0, w1NoCleanupProg, STy.void,
        .decl "i" STy.u32 (.num 0 STy.int),
        .seq (.seq (.loop w1TwoCond w1TwoIterBody) (.ret none)) .stop⟩
      (.step ⟨env0, m0, w1NoCleanupProg, STy.void,
        .seq (.loop w1TwoCond w1TwoIterBody) (.ret none), .stop⟩) := by
    have hcast : castVal (SExpr.num 0 STy.int).ty STy.u32 (.int 0) = .ok (.int 0) := by
      simpa [SExpr.ty] using w1_castVal_int_u32_zero
    exact SStep.declOk (x := "i") (t := STy.u32) (e := SExpr.num 0 STy.int)
      (v := .int 0) (v' := .int 0) rfl hcast SResume.seq
  have hstep3 : SStep ⟨env0, m0, w1NoCleanupProg, STy.void,
        .seq (.loop w1TwoCond w1TwoIterBody) (.ret none), .stop⟩
      (.step ⟨env0, m0, w1NoCleanupProg, STy.void, .loop w1TwoCond w1TwoIterBody,
        .seq (.ret none) .stop⟩) := SStep.seqStep
  have hstep4 : SStep ⟨env0, m0, w1NoCleanupProg, STy.void,
        .loop w1TwoCond w1TwoIterBody, .seq (.ret none) .stop⟩
      (.step ⟨env0, m0, w1NoCleanupProg, STy.void, .ret none, .stop⟩) :=
    SStep.loopEnter (SResume.loopFalse hguardF SResume.seq)
  have hstep5 : SStep ⟨env0, m0, w1NoCleanupProg, STy.void, .ret none, .stop⟩
      (.ret .undef m0) :=
    SStep.retNone rfl (SResumeRet.stop .undef)
  have hrun : SRunN (Sealean.C.Source.initState w1NoCleanupFunc w1NoCleanupProg (w1WitnessArgs 1) m0) 5
      (.ret .undef m0) :=
    SRunN.step hstep1 (SRunN.step hstep2 (SRunN.step hstep3
      (SRunN.step hstep4 (SRunN.ret hstep5))))
  have hhalts : SHaltsTo
      (Sealean.C.Source.initState w1NoCleanupFunc w1NoCleanupProg (w1WitnessArgs 1) m0) (.ret .undef m0) :=
    SHaltsTo.ret hrun
  have hwa : wordAt m0 w1PlacementWitness.a = some 5 := by
    dsimp only [m0]
    exact w1_wordMem_wordAt_a 5 7 (by decide)
  have hwb : wordAt m0 w1PlacementWitness.b = some 7 := by
    dsimp only [m0]
    exact w1_wordMem_wordAt_b 5 7 (by decide)
  have hnotPost : ¬ (w1Contract w1PlacementWitness).post
      (w1WitnessArgs 1) m0 .undef m0 := by
    intro hpost
    unfold w1Contract at hpost
    dsimp only [w1WitnessArgs, w1PlacementWitness] at hpost
    obtain ⟨x0, y0, hx0, hy0, hx0', _hy0', _hv⟩ := hpost
    have hx5 : x0 = 5 := Option.some.inj (hx0.symm.trans hwa)
    have hy7 : y0 = 7 := Option.some.inj (hy0.symm.trans hwb)
    subst x0; subst y0
    rw [hx0] at hx0'
    rw [w1_int_toNat_ofNat 1] at hx0'
    injection hx0' with hnum
    exact absurd hnum (by decide)
  exact ⟨m0, hhalts, hwa, hwb, hnotPost⟩

theorem w1Mutant_rejected :
    ¬ Compare.Verified w1NoCleanupProg "transfer_two" (w1Contract w1PlacementWitness) := by
  intro hver
  have hs := hver.2.2.1
  obtain ⟨r, hcr, hpost, _hagree, _hfault, _hass⟩ :=
    hs (w1WitnessArgs 1) (w1WordMem 5 7) w1Mutant_pre
  obtain ⟨f, hlookup, hhalts⟩ := hcr
  rw [w1_noCleanup_lookup] at hlookup
  injection hlookup with hf
  subst hf
  obtain ⟨m', hhalts', _hwa', _hwb', hnotpost⟩ := w1Mutant_differs.2
  have heq := SHaltsTo_deterministic hhalts hhalts'
  injection heq with hv hm
  rw [hm] at hpost
  rw [hv] at hpost
  exact hnotpost hpost

end Compare.Iris
