import Compare.Iris.StateInterp
import Compare.Iris.TWP
import Compare.Iris.Adequacy
import Compare.Shared.Statements
import Compare.Shared.LowLevel
import Compare.Shared.Workloads
import Compare.Shared.SourceBinding
import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun
import Sealean.C.Source.Program
import Iris.ProgramLogic.TotalWeakestPre

namespace Compare.Iris

open Sealean Sealean.C.Source Sealean.Contracts
open Compare
open _root_.Iris _root_.Iris.BI _root_.Iris.Std _root_.Iris.Std.PartialMap
  _root_.Auth _root_.FromMathlib

private theorem normalize32_nonneg (x : Int) : 0 ≤ Val.normalize 32 x := by
  unfold Val.normalize
  exact Int.emod_nonneg x (by decide)

private theorem normalize32_lt (x : Int) : Val.normalize 32 x < (2 : Int) ^ 32 := by
  unfold Val.normalize
  have hpow : ((2 : Int) ^ 32) = ((2 ^ 32 : Nat) : Int) := by decide
  have hlt := Int.emod_lt_of_pos x (show (0 : Int) < (2 : Int) ^ 32 by decide)
  simpa [hpow] using hlt

private theorem normalize32_idem (x : Int) :
    Val.normalize 32 (Val.normalize 32 x) = Val.normalize 32 x := by
  unfold Val.normalize
  exact Int.emod_eq_of_lt (normalize32_nonneg x) (normalize32_lt x)

private theorem mem_normalize32 {x : Int} (h0 : 0 ≤ x) (h : x < (2 : Int) ^ 32) :
    Val.normalize 32 x = x := by
  unfold Val.normalize
  exact Int.emod_eq_of_lt h0 h

private theorem word32_normalize (y : Int) :
    word32 (Val.normalize 32 y) = word32 y := by
  unfold word32
  rw [normalize32_idem]

private theorem castVal_u32_u32 (x : Int) :
    castVal STy.u32 STy.u32 (.int x) = .ok (.int (Val.normalize 32 x)) := by
  simp [castVal, Val.cast, STy.target, Ty.isInteger, Ty.interpret, Ty.isSigned,
    normalize32_idem]

private theorem blockShapeAgree_refl (m : Mem) : BlockShapeAgree m m := by
  refine ⟨rfl, ?_⟩
  intro b
  cases h : m.block? b with
  | none => trivial
  | some blk => exact ⟨rfl, fun _ => rfl⟩

private theorem blockShapeAgree_cases {snap σ : Mem} (h : BlockShapeAgree snap σ)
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

private theorem ptrAdd_eq_of_blockShapeAgree {m m' : Mem}
    (h : BlockShapeAgree m m') (p : Val) (k : Int) :
    m.ptrAdd p k = m'.ptrAdd p k := by
  cases p with
  | int x => rfl
  | undef => rfl
  | ptr b o =>
      rcases blockShapeAgree_cases h b with ⟨h1, h2⟩ | ⟨blk, blk', h1, h2, hsz, _⟩
      · have h1' : m.blocks b = none := h1
        have h2' : m'.blocks b = none := h2
        simp only [Mem.ptrAdd, h1', h2']
      · have h1' : m.blocks b = some blk := h1
        have h2' : m'.blocks b = some blk' := h2
        simp only [Mem.ptrAdd, h1', h2']
        by_cases hneg : (o : Int) + k < 0
        · simp only [hneg, ite_true]
        · have hle : ((o : Int) + k).toNat ≤ blk.size ↔
              ((o : Int) + k).toNat ≤ blk'.size := by rw [hsz]
          by_cases hb : ((o : Int) + k).toNat ≤ blk.size
          · have hb' : ((o : Int) + k).toNat ≤ blk'.size := hle.mp hb
            simp only [hneg, ite_false, hb, hb', ite_true]
          · have hb' : ¬ ((o : Int) + k).toNat ≤ blk'.size :=
              fun hc => hb (hle.mpr hc)
            simp only [hneg, ite_false, hb, hb', ite_false]

private theorem ptrAdd_zero_of_inBounds {m : Mem} {b : Block} {o : Offset}
    (h : m.inBounds b o 4 = true) :
    m.ptrAdd (.ptr b o) 0 = .ok (.ptr b o) := by
  unfold Mem.inBounds at h
  cases hb : m.blocks b with
  | none => simp [hb] at h
  | some blk =>
      rw [hb] at h
      have hle : o + 4 ≤ blk.size := by simpa using h
      have ho : o ≤ blk.size := Nat.le_trans (Nat.le_add_right o 4) hle
      have hnonneg : (0 : Int) ≤ (o : Int) := Int.natCast_nonneg o
      have hto : ((o : Int) + 0).toNat = o := by simp
      unfold Mem.ptrAdd
      simp only [hb, hnonneg, hto]
      exact if_pos ho

private theorem encodeInt_u32_eq (y : Int) :
    Chunk.encodeInt .u32 y = Chunk.encodeInt .u32 (Val.normalize 32 y) := by
  simp only [Chunk.encodeInt, Chunk.size]
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.map_cons, List.map_nil,
    show (256 : Int) ^ 0 = 1 from rfl,
    show (256 : Int) ^ 1 = 256 from rfl,
    show (256 : Int) ^ 2 = 65536 from rfl,
    show (256 : Int) ^ 3 = 16777216 from rfl, Val.normalize]
  have h0 : (y / 1) % 256 = (y % (2 : Int) ^ 32 / 1) % 256 := by omega
  have h1 : (y / 256) % 256 = (y % (2 : Int) ^ 32 / 256) % 256 := by omega
  have h2 : (y / 65536) % 256 = (y % (2 : Int) ^ 32 / 65536) % 256 := by omega
  have h3 : (y / 16777216) % 256 = (y % (2 : Int) ^ 32 / 16777216) % 256 := by omega
  rw [h0, h1, h2, h3]

private theorem encodeInt_u32 (x : Int) :
    Chunk.encodeInt .u32 x =
      [MemVal.byte (UInt8.ofNat ((x / 1) % 256).toNat),
       MemVal.byte (UInt8.ofNat ((x / 256) % 256).toNat),
       MemVal.byte (UInt8.ofNat ((x / 65536) % 256).toNat),
       MemVal.byte (UInt8.ofNat ((x / 16777216) % 256).toNat)] := by
  simp only [Chunk.encodeInt, Chunk.size]
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.map_cons, List.map_nil,
    show (256 : Int) ^ 0 = 1 from rfl,
    show (256 : Int) ^ 1 = 256 from rfl,
    show (256 : Int) ^ 2 = 65536 from rfl,
    show (256 : Int) ^ 3 = 16777216 from rfl]

private theorem decodeBytes_byte4 (a b c d : UInt8) :
    Chunk.decodeBytes [MemVal.byte a, MemVal.byte b, MemVal.byte c, MemVal.byte d] =
      some ((a.toNat : Int) + 256 * ((b.toNat : Int) + 256 * ((c.toNat : Int) + 256 * (d.toNat : Int)))) := by
  simp [Chunk.decodeBytes]

private theorem decodeBytes_encodeInt_u32 {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 32) :
    Chunk.decodeBytes (Chunk.encodeInt .u32 x) = some x := by
  rw [encodeInt_u32, decodeBytes_byte4, Option.some.injEq]
  have hbyte : ∀ n : Nat, (UInt8.ofNat n).toNat = n % 256 := fun n => rfl
  simp only [hbyte]
  have hm : ∀ d : Int, ((x / d) % 256).toNat % 256 = ((x / d) % 256).toNat := by
    intro d
    have hnon : 0 ≤ (x / d) % 256 := Int.emod_nonneg _ (by decide)
    have hcast : ((((x / d) % 256).toNat : Nat) : Int) = (x / d) % 256 :=
      Int.toNat_of_nonneg hnon
    have hnlt : ((x / d) % 256).toNat < 256 := by omega
    exact Nat.mod_eq_of_lt hnlt
  have hc : ∀ d : Int, ((((x / d) % 256).toNat : Nat) : Int) = (x / d) % 256 := by
    intro d
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  simp only [hm, hc, Int.ediv_one]
  have e1 : x / 65536 = x / 256 / 256 := by
    rw [show (65536 : Int) = 256 * 256 by decide]
    exact (Int.ediv_ediv_of_nonneg (x := x) (y := 256) (z := 256) (by decide)).symm
  have e2 : x / 16777216 = x / 256 / 256 / 256 := by
    rw [show (16777216 : Int) = 256 * (256 * 256) by decide,
      ← Int.ediv_ediv_of_nonneg (x := x) (y := 256) (z := 256 * 256) (by decide),
      ← Int.ediv_ediv_of_nonneg (x := x / 256) (y := 256) (z := 256) (by decide)]
  rw [e1, e2]
  have hA : x % 256 + x / 256 * 256 = x := Int.emod_add_ediv_mul x 256
  have hB : (x / 256) % 256 + (x / 256) / 256 * 256 = x / 256 :=
    Int.emod_add_ediv_mul (x / 256) 256
  have hC : ((x / 256) / 256) % 256 + ((x / 256) / 256) / 256 * 256 =
      (x / 256) / 256 := Int.emod_add_ediv_mul ((x / 256) / 256) 256
  have hD : (((x / 256) / 256) / 256) % 256 +
      (((x / 256) / 256) / 256) / 256 * 256 = ((x / 256) / 256) / 256 :=
    Int.emod_add_ediv_mul (((x / 256) / 256) / 256) 256
  have hq0 : 0 ≤ x / 256 := Int.ediv_nonneg h0 (by decide)
  have hq1 : 0 ≤ x / 256 / 256 := Int.ediv_nonneg hq0 (by decide)
  have hq2 : 0 ≤ x / 256 / 256 / 256 := Int.ediv_nonneg hq1 (by decide)
  have hq : 0 ≤ x / 256 / 256 / 256 / 256 := Int.ediv_nonneg hq2 (by decide)
  have hx : x < 4294967296 := by
    have hp : (2 : Int) ^ 32 = 4294967296 := by decide
    rw [← hp]
    exact h1
  omega

private theorem decode_u32_encodeInt (y : Int) :
    Chunk.decode .u32 (Chunk.encodeInt .u32 y) = .int (Val.normalize 32 y) := by
  rw [encodeInt_u32_eq]
  have h0 : 0 ≤ Val.normalize 32 y := normalize32_nonneg y
  have h1 : Val.normalize 32 y < (2 : Int) ^ 32 := normalize32_lt y
  have hdec : Chunk.decodeBytes (Chunk.encodeInt .u32 (Val.normalize 32 y)) =
      some (Val.normalize 32 y) := decodeBytes_encodeInt_u32 h0 h1
  rw [show Chunk.decode .u32 (Chunk.encodeInt .u32 (Val.normalize 32 y)) =
      (match Chunk.decodeBytes (Chunk.encodeInt .u32 (Val.normalize 32 y)) with
       | some x => .int (Chunk.interpret .u32 x)
       | none => .undef) from rfl]
  rw [hdec]
  dsimp only
  rw [show Chunk.interpret .u32 (Val.normalize 32 y) =
      Val.normalize 32 (Val.normalize 32 y) from rfl]
  rw [normalize32_idem]

private theorem store_exists_full {m m' : Mem} {c : Chunk} {b : Block} {o : Offset}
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

private theorem store_cell_in_range {m m' : Mem} {c : Chunk} {b : Block} {o j : Offset}
    {v : Val} (h : m.store c b o v = .ok m')
    (hj : o ≤ j ∧ j < o + c.size) :
    m'.cell? b j = some ((c.encode v).getD (j - o) MemVal.undef) := by
  obtain ⟨blk, hblk, hbound, _, hm'⟩ := store_exists_full h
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

private theorem store_load_u32_int {m m' : Mem} {b : Block} {o : Offset} {y : Int}
    (h : m.store .u32 b o (.int y) = .ok m') :
    m'.load .u32 b o = .ok (.int (Val.normalize 32 y)) := by
  obtain ⟨blk, hblk, hbound, halign, hm'⟩ := store_exists_full h
  subst hm'
  have hnot : ¬ o + Chunk.u32.size > blk.size := by
    show ¬ blk.size < o + Chunk.u32.size
    rw [show Chunk.u32.size = 4 from rfl]
    exact Nat.not_lt.mpr hbound
  have hmod : o % Chunk.u32.align = 0 := by
    simpa [Chunk.align_u32, Chunk.size_u32] using halign
  have hsb : ({ m with blocks := fun x =>
      if x = b then some (blk.writeRange o (Chunk.encode .u32 (.int y))) else m.blocks x } : Mem).blocks b =
      some (blk.writeRange o (Chunk.encode .u32 (.int y))) := by simp
  have hsize : (blk.writeRange o (Chunk.encode .u32 (.int y))).size = blk.size :=
    Alloc.writeRange_size _ _ _
  have hnot' : ¬ o + Chunk.u32.size >
      (blk.writeRange o (Chunk.encode .u32 (.int y))).size := by
    rw [hsize]; exact hnot
  unfold Mem.load
  rw [hsb]
  simp only
  rw [if_neg hnot']
  rw [if_neg (by intro hc; exact hc hmod)]
  have hcells : (List.range Chunk.u32.size).map
      (fun i => (blk.writeRange o (Chunk.encode .u32 (.int y))).data (o + i)) =
      Chunk.encode .u32 (.int y) := by
    simp only [Chunk.size_u32]
    rw [show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil]
    have henc : (Chunk.encode .u32 (.int y)).length = 4 := by
      rw [show Chunk.encode .u32 (.int y) = Chunk.encodeInt .u32 y from rfl]
      simp [Chunk.encodeInt, Chunk.size]
    have hget : ∀ i : Nat, i < 4 →
        (blk.writeRange o (Chunk.encode .u32 (.int y))).data (o + i) =
          (Chunk.encode .u32 (.int y)).getD i MemVal.undef := fun i hi =>
      Alloc.writeRange_at blk o (Chunk.encode .u32 (.int y)) (by simpa [henc] using hi)
    rw [hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)]
    rw [show Chunk.encode .u32 (.int y) = Chunk.encodeInt .u32 y from rfl]
    rw [encodeInt_u32]
    simp
  rw [hcells]
  have hany : (Chunk.encode .u32 (.int y)).any (fun cell => cell == MemVal.undef) = false := by
    rw [show Chunk.encode .u32 (.int y) = Chunk.encodeInt .u32 y from rfl]
    rw [encodeInt_u32_eq]
    rw [encodeInt_u32]
    simp
  rw [hany]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show Chunk.encode .u32 (.int y) = Chunk.encodeInt .u32 y from rfl]
  rw [decode_u32_encodeInt]

private theorem decode_u32_int_bounds {cells : List MemVal} {x0 : Int}
    (h : Chunk.decode .u32 cells = .int x0) :
    0 ≤ x0 ∧ x0 < (2 : Int) ^ 32 := by
  unfold Chunk.decode at h
  dsimp only at h
  cases hd : Chunk.decodeBytes cells with
  | none => simp [hd] at h
  | some x =>
      simp only [hd] at h
      injection h with hx
      rw [← hx]
      simp only [Chunk.interpret, Chunk.signed, Chunk.size]
      exact ⟨normalize32_nonneg x, normalize32_lt x⟩

private theorem load_u32_int_bounds {m : Mem} {b : Block} {o : Offset} {x0 : Int}
    (h : m.load .u32 b o = .ok (.int x0)) :
    0 ≤ x0 ∧ x0 < (2 : Int) ^ 32 := by
  unfold Mem.load at h
  cases hb : m.blocks b with
  | none => simp [hb] at h
  | some blk =>
      simp only [hb] at h
      by_cases h1 : o + Chunk.u32.size > blk.size
      · rw [if_pos h1] at h; cases h
      · rw [if_neg h1] at h
        by_cases h2 : o % Chunk.u32.align ≠ 0
        · rw [if_pos h2] at h; cases h
        · rw [if_neg h2] at h
          split at h
          · cases h
          · injection h with hdec
            exact decode_u32_int_bounds hdec

private theorem w0_word_inBounds {D : W0Placement} {m : Mem}
    (hwell : D.WellFormed) (hvalid : D.toPlacement.Valid m) :
    m.inBounds D.word.block D.word.off 4 = true := by
  rcases hvalid with ⟨_, hwrite, _, _⟩
  have hmem : D.word ∈ D.toPlacement.writable := by simp [W0Placement.toPlacement]
  have hin := (hwrite D.word hmem).1
  simpa [hwell.1] using hin

private theorem w0_word_writable {D : W0Placement} {m : Mem}
    (hwell : D.WellFormed) (hvalid : D.toPlacement.Valid m) :
    m.writable D.word.block D.word.off 4 = true := by
  rcases hvalid with ⟨_, hwrite, _, _⟩
  have hmem : D.word ∈ D.toPlacement.writable := by simp [W0Placement.toPlacement]
  have hwr := (hwrite D.word hmem).2
  simpa [hwell.1] using hwr

private theorem interpret_int_zero_mul :
    Ty.interpret .i32 ((0 : Nat) : Int) * ((Ty.sizeOf .u32 : Nat) : Int) = 0 := by
  have h1 : Ty.interpret .i32 ((0 : Nat) : Int) = 0 := by decide
  have h2 : Ty.sizeOf .u32 = 4 := by decide
  rw [h1, h2]; rfl

private theorem evalAddr_word_zero {env : Env} {m : Mem} {x : VarName} {wb wo : Nat}
    (henv : env x = some (.ptr wb wo))
    (hptr : m.ptrAdd (Val.ptr wb wo)
      (Ty.interpret .i32 ((0 : Nat) : Int) * ((Ty.sizeOf .u32 : Nat) : Int)) =
      .ok (Val.ptr wb wo)) :
    evalAddr env m (SLValue.index (SExpr.var x (STy.ptr STy.u32))
      (SExpr.num 0 STy.int) STy.u32) = .ok (wb, wo) := by
  simp only [Sealean.C.Source.evalAddr, Sealean.C.Source.evalExpr, henv, SExpr.ty,
    STy.target]
  rw [hptr]

noncomputable def w0Entry : SFunc :=
  { name := "w0", ret := STy.u32,
    params := [("word", STy.ptr STy.u32), ("sentinel", STy.ptr STy.u32),
      ("n", STy.u32)],
    body := w0ExpectedBody }

theorem w0_lookup : w0Prog.lookup "w0" = some w0Entry := by
  decide

def w0WitnessMem : Mem :=
  { blocks := fun b =>
      if b = 1 then
        some
          { size := 8,
            data := fun o =>
              if o < 4 then
                (Chunk.encode .u32 (.int 5)).getD o MemVal.undef
              else if o < 8 then MemVal.byte 7
              else MemVal.undef,
            writable := fun o => decide (o < 4) }
      else none,
    next := 2 }

def w0WitnessArgs : List Val := [.ptr 1 0, .ptr 1 4, .int 1]

private theorem w0Witness_valid :
    w0PlacementWitness.toPlacement.Valid w0WitnessMem := by
  have hd := w0Placement_witness
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Placement.WellFormed, Placement.allRegions, W0Placement.toPlacement,
      RegionsDisjoint] using hd.2.2.2
  · intro r hr
    simp only [W0Placement.toPlacement, List.mem_singleton] at hr
    subst hr
    exact ⟨by decide, by decide⟩
  · intro r hr
    simp [W0Placement.toPlacement] at hr
  · intro r hr
    simp only [W0Placement.toPlacement, List.mem_singleton] at hr
    subst hr
    decide

private noncomputable def w0Env0 : Env :=
  Sealean.C.Source.bindParams w0Entry.params w0WitnessArgs

private noncomputable def w0Env1 : Env := Env.update w0Env0 "x" (.int 5)

private noncomputable def w0Env2 : Env := Env.update w0Env1 "y" (.int 6)

private theorem w0Env0_word : w0Env0 "word" = some (.ptr 1 0) := by
  simp [w0Env0, w0WitnessArgs, w0Entry, Sealean.C.Source.bindParams]

private theorem w0Env0_sentinel : w0Env0 "sentinel" = some (.ptr 1 4) := by
  simp [w0Env0, w0WitnessArgs, w0Entry, Sealean.C.Source.bindParams]

private theorem w0Env0_n : w0Env0 "n" = some (.int 1) := by
  simp [w0Env0, w0WitnessArgs, w0Entry, Sealean.C.Source.bindParams]

private theorem w0Env1_x : w0Env1 "x" = some (.int 5) := by
  simp [w0Env1, Env.update]

private theorem w0Env1_n : w0Env1 "n" = some (.int 1) := by
  simp [w0Env1, Env.update, w0Env0_n]

private theorem w0Env2_y : w0Env2 "y" = some (.int 6) := by
  simp [w0Env2, Env.update]

private theorem w0Env2_x : w0Env2 "x" = some (.int 5) := by
  simp [w0Env2, w0Env1, Env.update]

private theorem w0Env2_word : w0Env2 "word" = some (.ptr 1 0) := by
  simp [w0Env2, w0Env1, Env.update, w0Env0_word]

private theorem w0Env2_sentinel : w0Env2 "sentinel" = some (.ptr 1 4) := by
  simp [w0Env2, w0Env1, Env.update, w0Env0_sentinel]

private def stmtX : SStmt :=
  SStmt.decl "x" STy.u32
    (SExpr.index (SExpr.var "word" (STy.ptr STy.u32))
      (SExpr.num 0 STy.int) STy.u32)

private def stmtY : SStmt :=
  SStmt.decl "y" STy.u32
    (SExpr.arith SArithOp.add (SExpr.var "x" STy.u32)
      (SExpr.var "n" STy.u32) STy.u32)

private def stmtAssign : SStmt :=
  SStmt.assign
    (SLValue.index (SExpr.var "word" (STy.ptr STy.u32))
      (SExpr.num 0 STy.int) STy.u32)
    (SExpr.var "y" STy.u32)

private def stmtAssignWrong : SStmt :=
  SStmt.assign
    (SLValue.index (SExpr.var "word" (STy.ptr STy.u32))
      (SExpr.num 0 STy.int) STy.u32)
    (SExpr.var "x" STy.u32)

private def stmtAssignFault : SStmt :=
  SStmt.assign
    (SLValue.index (SExpr.var "sentinel" (STy.ptr STy.u32))
      (SExpr.num 0 STy.int) STy.u32)
    (SExpr.var "y" STy.u32)

private def stmtRet : SStmt :=
  SStmt.ret (some (SExpr.var "y" STy.u32))

private def blkW : Alloc :=
  { size := 8,
    data := fun o =>
      if o < 4 then (Chunk.encode .u32 (.int 5)).getD o MemVal.undef
      else if o < 8 then MemVal.byte 7
      else MemVal.undef,
    writable := fun o => decide (o < 4) }

private theorem w0WitnessMem_eq :
    w0WitnessMem = { blocks := fun b => if b = 1 then some blkW else none, next := 2 } := rfl

private theorem blkW_writable_zero :
    blkW.canWrite 0 4 = true := by
  unfold Alloc.canWrite
  rw [List.all_eq_true]
  intro i hi
  have hilt : i < 4 := List.mem_range.mp hi
  show decide (0 + i < 4) = true
  rw [decide_eq_true_eq]
  omega

private theorem blkW_not_writable_four :
    blkW.canWrite 4 4 = false := by
  unfold Alloc.canWrite
  apply List.all_eq_false.mpr
  refine ⟨0, by simp, ?_⟩
  unfold blkW
  decide

private theorem blkW_writeRange_zero :
    blkW.writeRange 0 (Chunk.encode .u32 (.int 5)) = blkW := by
  unfold blkW
  unfold Alloc.writeRange
  dsimp only
  congr 1
  funext j
  have hlen : (Chunk.encode .u32 (.int 5)).length = 4 := by
    rw [show Chunk.encode .u32 (.int 5) = Chunk.encodeInt .u32 5 from rfl]
    simp [Chunk.encodeInt, Chunk.size]
  by_cases hj : j < 4
  · have hmem : 0 ≤ j ∧ j < 0 + (Chunk.encode .u32 (.int 5)).length := by omega
    rw [if_pos hmem, if_pos hj, Nat.sub_zero]
    have hsome : ∃ b, (Chunk.encode .u32 (.int 5))[j]? = some b := by
      rw [List.getElem?_eq_getElem (by omega)]
      exact ⟨_, rfl⟩
    obtain ⟨b, hb⟩ := hsome
    simp [List.getD_eq_getElem?_getD, hb]
  · have hmem : ¬ (0 ≤ j ∧ j < 0 + (Chunk.encode .u32 (.int 5)).length) := by omega
    rw [if_neg hmem, if_neg hj]

private theorem w0WitnessMem_store_5 :
    w0WitnessMem.store .u32 1 0 (.int 5) = .ok w0WitnessMem := by
  rw [w0WitnessMem_eq]
  have hb : ({ blocks := fun b => if b = 1 then some blkW else none, next := 2 } : Mem).blocks 1 =
      some blkW := by simp
  have hnot : ¬ (0 + Chunk.u32.size > blkW.size) := by
    show ¬ 8 < 0 + Chunk.u32.size
    simp [Chunk.size_u32]
  have hmod : ¬ (0 % Chunk.u32.align ≠ 0) := by
    show ¬ (0 % 4 ≠ 0)
    simp
  have hcan : ¬ ((!blkW.canWrite 0 Chunk.u32.size) = true) := by
    rw [show Chunk.u32.size = 4 from rfl, blkW_writable_zero]
    decide
  unfold Mem.store
  rw [hb]
  dsimp only
  rw [if_neg hnot]
  rw [if_neg hmod]
  rw [if_neg hcan]
  have hwr := blkW_writeRange_zero
  have hblocks : (fun x => if x = 1 then
        some (blkW.writeRange 0 (Chunk.u32.encode (Val.int 5)))
      else if x = 1 then some blkW else none) =
      (fun b => if b = 1 then some blkW else none) := by
    funext x
    by_cases hx : x = 1
    · subst hx
      simp [hwr]
    · simp [hx]
  rw [hblocks]

private theorem w0WitnessMem_store_sentinel_fault :
    w0WitnessMem.store .u32 1 4 (.int 6) = .error .readOnly := by
  rw [w0WitnessMem_eq]
  have hb : ({ blocks := fun b => if b = 1 then some blkW else none, next := 2 } : Mem).blocks 1 =
      some blkW := by simp
  have hnot : ¬ (4 + Chunk.u32.size > blkW.size) := by
    show ¬ 8 < 4 + Chunk.u32.size
    simp [Chunk.size_u32]
  have hmod : ¬ (4 % Chunk.u32.align ≠ 0) := by
    show ¬ (4 % 4 ≠ 0)
    simp
  have hcan : ((!blkW.canWrite 4 Chunk.u32.size) = true) := by
    rw [show Chunk.u32.size = 4 from rfl, blkW_not_writable_four]
    rfl
  unfold Mem.store
  rw [hb]
  dsimp only
  rw [if_neg hnot]
  rw [if_neg hmod]
  rw [if_pos hcan]

theorem w0Witness_wordAt : wordAt w0WitnessMem w0PlacementWitness.word = some 5 := by
  decide

theorem w0Witness_pre : (w0Contract w0PlacementWitness).pre w0WitnessArgs w0WitnessMem := by
  have hvalid : w0PlacementWitness.toPlacement.Valid w0WitnessMem := by
    have hd := w0Placement_witness
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [Placement.WellFormed, Placement.allRegions, W0Placement.toPlacement,
        RegionsDisjoint] using hd.2.2.2
    · intro r hr
      simp only [W0Placement.toPlacement, List.mem_singleton] at hr
      subst hr
      exact ⟨by decide, by decide⟩
    · intro r hr
      simp [W0Placement.toPlacement] at hr
    · intro r hr
      simp only [W0Placement.toPlacement, List.mem_singleton] at hr
      subst hr
      decide
  unfold w0Contract w0WitnessArgs
  refine ⟨w0Placement_witness, hvalid, ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, by decide, by decide, ?_⟩
  exact ⟨5, w0Witness_wordAt⟩

theorem wordAt_load_iff {m : Mem} {D : W0Placement} {x : Nat} :
    wordAt m D.word = some x ↔
      ∃ x0 : Int, 0 ≤ x0 ∧ x0 < (2 : Int) ^ 32 ∧ x0.toNat = x ∧
        m.load .u32 D.word.block D.word.off = .ok (.int x0) := by
  unfold wordAt
  cases hl : m.load .u32 D.word.block D.word.off with
  | error f => simp [hl]
  | ok v =>
      cases v with
      | undef => simp [hl]
      | ptr b o => simp [hl]
      | int x0 =>
          simp only [hl, Option.some.injEq]
          constructor
          · intro hx
            obtain ⟨h0, hlt⟩ := load_u32_int_bounds hl
            exact ⟨x0, h0, hlt, hx, rfl⟩
          · rintro ⟨y, _, _, hynat, hload⟩
            injection hload with hval
            injection hval with hxy
            subst hxy
            exact hynat

theorem w0_load_ok {D : W0Placement} {wb wo sb so : Nat} {n x : Nat} {m : Mem}
    (hwb : wb = D.word.block) (hwo : wo = D.word.off)
    (hwell : D.WellFormed) (hvalid : D.toPlacement.Valid m)
    (hword : wordAt m D.word = some x) :
    evalExpr (bindParams w0Entry.params [.ptr wb wo, .ptr sb so, .int n]) m
      (SExpr.index (SExpr.var "word" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32) = .ok (.int (x : Int)) := by
  have henv : Sealean.C.Source.bindParams w0Entry.params
      [.ptr wb wo, .ptr sb so, .int n] "word" = some (.ptr wb wo) := by
    simp [w0Entry, Sealean.C.Source.bindParams]
  have hinb := w0_word_inBounds hwell hvalid
  have hptr0 : m.ptrAdd (Val.ptr wb wo)
      (Ty.interpret .i32 ((0 : Nat) : Int) * ((Ty.sizeOf .u32 : Nat) : Int)) =
      .ok (Val.ptr wb wo) := by
    rw [interpret_int_zero_mul]
    apply ptrAdd_zero_of_inBounds
    rw [hwb, hwo]
    exact hinb
  obtain ⟨x0, hx0nonneg, hx0lt, hx0nat, hload⟩ :=
    (wordAt_load_iff (m := m) (D := D) (x := x)).mp hword
  have hx0eq : x0 = (x : Int) := by
    have h := Int.toNat_of_nonneg hx0nonneg
    rw [hx0nat] at h
    exact h.symm
  have hload' : m.load .u32 wb wo = .ok (.int (x : Int)) := by
    rw [hwb, hwo, ← hx0eq]
    exact hload
  simp only [Sealean.C.Source.evalExpr, henv, SExpr.ty, STy.target]
  rw [hptr0]
  simp only [Chunk.ofTy?, STy.target]
  exact hload'

theorem w0_add_ok {env : Env} {m : Mem} {x n : Int}
    (hx : env "x" = some (.int x)) (hn : env "n" = some (.int n))
    (hxr : 0 ≤ x ∧ x < (2 : Int) ^ 32)
    (hnr : 0 ≤ n ∧ n < (2 : Int) ^ 32) :
    evalExpr env m
      (SExpr.arith SArithOp.add (SExpr.var "x" STy.u32)
        (SExpr.var "n" STy.u32) STy.u32) =
      .ok (word32Val ((x : Int) + n)) := by
  have hx' := mem_normalize32 hxr.1 hxr.2
  have hn' := mem_normalize32 hnr.1 hnr.2
  have hcastx : castVal STy.u32 STy.u32 (.int x) = .ok (.int x) := by
    rw [castVal_u32_u32, hx']
  have hcastn : castVal STy.u32 STy.u32 (.int n) = .ok (.int n) := by
    rw [castVal_u32_u32, hn']
  simp [Sealean.C.Source.evalExpr, hx, hn, hcastx, hcastn, Val.arith,
    SExpr.ty, STy.target, arithOpToVal, Ty.isSigned, Ty.bitWidth, Ty.interpret,
    Ty.isInteger, Ty.isPointer, Val.ofSigned, word32Val, hx', hn']

theorem w0_store_ok {D : W0Placement} {wb wo : Nat} {m : Mem} {y : Int}
    (hwb : wb = D.word.block) (hwo : wo = D.word.off)
    (hwell : D.WellFormed) (hvalid : D.toPlacement.Valid m) :
    ∃ m' : Mem, m.store .u32 wb wo (.int y) = .ok m' ∧
      WithinFootprint m m' D.word.footprint ∧
      wordAt m' D.word = some (word32 y) ∧
      (∀ l ∈ D.sentinel.footprint,
        m'.cell? l.block l.off = m.cell? l.block l.off) := by
  have hlen := hwell.1
  have halign := hwell.2.1
  have hdisj := hwell.2.2.2
  have hinbD := w0_word_inBounds hwell hvalid
  have hwrD := w0_word_writable hwell hvalid
  have hinb' : m.inBounds wb wo 4 = true := by
    rw [hwb, hwo]; exact hinbD
  have hwr' : m.writable wb wo 4 = true := by
    rw [hwb, hwo]; exact hwrD
  have hblk : ∃ blk, m.blocks wb = some blk ∧ wo + 4 ≤ blk.size ∧
      blk.canWrite wo 4 = true := by
    unfold Mem.inBounds at hinb'
    cases hb : m.blocks wb with
    | none => simp [hb] at hinb'
    | some blk =>
        rw [hb] at hinb'
        have hle : wo + 4 ≤ blk.size := by simpa using hinb'
        have hcan : blk.canWrite wo 4 = true := by
          unfold Mem.writable at hwr'
          rw [hb] at hwr'
          exact hwr'
        exact ⟨blk, rfl, hle, hcan⟩
  obtain ⟨blk, hb, hle, hcan⟩ := hblk
  have hnot : ¬ blk.size < wo + 4 := Nat.not_lt.mpr hle
  have hmod : wo % 4 = 0 := by
    rw [hwo]; exact halign
  have hstore : ∃ m', m.store .u32 wb wo (.int y) = .ok m' := by
    let m' : Mem := { m with blocks := fun x =>
      if x = wb then (some (blk.writeRange wo (Chunk.encode .u32 (.int y)))) else m.blocks x }
    refine ⟨m', ?_⟩
    unfold Mem.store
    rw [hb]
    simp [hnot, hmod, hcan, Chunk.size_u32]
    rfl
  obtain ⟨m', hstoreEq⟩ := hstore
  have hload := store_load_u32_int hstoreEq
  have hfp : Footprint.range wb wo Chunk.u32.size = D.word.footprint := by
    unfold Region.footprint
    rw [hwb, hwo, hlen]
    rfl
  have hwf : WithinFootprint m m' D.word.footprint := by
    rw [← hfp]
    exact mem_store_withinFootprint hstoreEq
  have hwordAt : wordAt m' D.word = some (word32 y) := by
    unfold wordAt
    have hload' : m'.load .u32 D.word.block D.word.off =
        .ok (.int (Val.normalize 32 y)) := by
      rw [← hwb, ← hwo]
      exact hload
    rw [hload']
    rfl
  have hsent : ∀ l ∈ D.sentinel.footprint,
      m'.cell? l.block l.off = m.cell? l.block l.off := by
    intro l hl
    have hnotword : l ∉ D.word.footprint :=
      (Footprint.disjoint_comm D.word.footprint D.sentinel.footprint).mp hdisj l hl
    exact (hwf.1.1 l.block l.off hnotword).symm
  exact ⟨m', hstoreEq, hwf, hwordAt, hsent⟩

theorem w0_storeLValue_ok {D : W0Placement} {env : Env} {m : Mem}
    {wb wo : Nat} {y : Int} (henv : env "word" = some (.ptr wb wo))
    (hwb : wb = D.word.block) (hwo : wo = D.word.off)
    (hwell : D.WellFormed) (hvalid : D.toPlacement.Valid m) :
    ∃ m' : Mem,
      storeLValue env m
        (.index (SExpr.var "word" (STy.ptr STy.u32))
          (SExpr.num 0 STy.int) STy.u32)
        STy.u32 (.int y) = .ok m' ∧
      WithinFootprint m m' D.word.footprint ∧
      wordAt m' D.word = some (word32 y) ∧
      (∀ l ∈ D.sentinel.footprint,
        m'.cell? l.block l.off = m.cell? l.block l.off) := by
  have hinb := w0_word_inBounds hwell hvalid
  have hptr0 : m.ptrAdd (Val.ptr wb wo)
      (Ty.interpret .i32 ((0 : Nat) : Int) * ((Ty.sizeOf .u32 : Nat) : Int)) =
      .ok (Val.ptr wb wo) := by
    rw [interpret_int_zero_mul]
    apply ptrAdd_zero_of_inBounds
    rw [hwb, hwo]
    exact hinb
  have haddr := evalAddr_word_zero (x := "word") henv hptr0
  obtain ⟨m', hstore, hwf, hword, hsent⟩ :=
    w0_store_ok (D := D) (wb := wb) (wo := wo) (m := m)
      (y := Val.normalize 32 y) hwb hwo hwell hvalid
  refine ⟨m', ?_, hwf, ?_, hsent⟩
  · unfold Sealean.C.Source.storeLValue
    simp only [SLValue.ty, castVal_u32_u32]
    rw [haddr]
    simp only [SLValue.ty, STy.target, Chunk.ofTy?]
    exact hstore
  · simpa [word32_normalize] using hword

theorem w0_step_sequence :
    ∃ s1 s2 s3 s4 s5 s6 : SState, ∃ m' : Mem,
      SStep (initState w0Entry w0Prog w0WitnessArgs w0WitnessMem) (.step s1) ∧
      SStep s1 (.step s2) ∧ SStep s2 (.step s3) ∧ SStep s3 (.step s4) ∧
      SStep s4 (.step s5) ∧ SStep s5 (.step s6) ∧
      SStep s6 (.ret (.int 6) m') ∧
      wordAt m' w0PlacementWitness.word = some 6 ∧
      m'.cell? 1 4 = some (.byte 7) := by
  have hvalid := w0Witness_valid
  have he_load := w0_load_ok (D := w0PlacementWitness) (wb := 1) (wo := 0)
    (sb := 1) (so := 4) (n := 1) (x := 5) (m := w0WitnessMem)
    rfl rfl w0Placement_witness hvalid w0Witness_wordAt
  have hc5 : castVal STy.u32 STy.u32 (.int 5) = .ok (.int 5) := by
    rw [castVal_u32_u32, mem_normalize32 (by decide) (by decide)]
  have h6 : Val.normalize 32 (6 : Int) = 6 :=
    mem_normalize32 (by decide) (by decide)
  have he_add : Sealean.C.Source.evalExpr w0Env1 w0WitnessMem
      (SExpr.arith SArithOp.add (SExpr.var "x" STy.u32)
        (SExpr.var "n" STy.u32) STy.u32) = .ok (.int 6) := by
    have h := w0_add_ok (env := w0Env1) (m := w0WitnessMem) (x := 5) (n := 1)
      w0Env1_x w0Env1_n (by decide) (by decide)
    simpa [word32Val, h6] using h
  have hc6 : castVal STy.u32 STy.u32 (.int 6) = .ok (.int 6) := by
    rw [castVal_u32_u32, mem_normalize32 (by decide) (by decide)]
  obtain ⟨m', hstore, hwf, hwordAt, hsent⟩ :=
    w0_storeLValue_ok (D := w0PlacementWitness) (env := w0Env2)
      (m := w0WitnessMem) (wb := 1) (wo := 0) (y := 6)
      w0Env2_word rfl rfl w0Placement_witness hvalid
  have he_y : Sealean.C.Source.evalExpr w0Env2 w0WitnessMem
      (SExpr.var "y" STy.u32) = .ok (.int 6) := by
    simp [Sealean.C.Source.evalExpr, w0Env2_y]
  let s1 : SState :=
    ⟨w0Env0, w0WitnessMem, w0Prog, STy.u32, stmtX,
      SCont.seq (SStmt.seq stmtY (SStmt.seq stmtAssign stmtRet)) SCont.stop⟩
  let s2 : SState :=
    ⟨w0Env1, w0WitnessMem, w0Prog, STy.u32,
      SStmt.seq stmtY (SStmt.seq stmtAssign stmtRet), SCont.stop⟩
  let s3 : SState :=
    ⟨w0Env1, w0WitnessMem, w0Prog, STy.u32, stmtY,
      SCont.seq (SStmt.seq stmtAssign stmtRet) SCont.stop⟩
  let s4 : SState :=
    ⟨w0Env2, w0WitnessMem, w0Prog, STy.u32,
      SStmt.seq stmtAssign stmtRet, SCont.stop⟩
  let s5 : SState :=
    ⟨w0Env2, w0WitnessMem, w0Prog, STy.u32, stmtAssign,
      SCont.seq stmtRet SCont.stop⟩
  let s6 : SState :=
    ⟨w0Env2, m', w0Prog, STy.u32, stmtRet, SCont.stop⟩
  have h1 : SStep (initState w0Entry w0Prog w0WitnessArgs w0WitnessMem) (.step s1) := by
    exact SStep.seqStep
  have h2 : SStep s1 (.step s2) := by
    apply SStep.declOk (v := .int 5) (v' := .int 5)
    · exact he_load
    · exact hc5
    · exact SResume.seq
  have h3 : SStep s2 (.step s3) := by
    exact SStep.seqStep
  have h4 : SStep s3 (.step s4) := by
    apply SStep.declOk (v := .int 6) (v' := .int 6)
    · exact he_add
    · exact hc6
    · exact SResume.seq
  have h5 : SStep s4 (.step s5) := by
    exact SStep.seqStep
  have h6step : SStep s5 (.step s6) := by
    apply SStep.assignHeap (v := .int 6) (m' := m')
    · exact he_y
    · exact hstore
    · exact SResume.seq
  have h7 : SStep s6 (.ret (.int 6) m') := by
    have hys : Sealean.C.Source.evalExpr w0Env2 m' (SExpr.var "y" STy.u32) =
        .ok (.int 6) := by
      simp [Sealean.C.Source.evalExpr, w0Env2_y]
    have hret : SStep
        ⟨w0Env2, m', w0Prog, STy.u32,
          SStmt.ret (some (SExpr.var "y" STy.u32)), SCont.stop⟩
        (.ret (.int 6) m') :=
      SStep.retSome (e := SExpr.var "y" STy.u32) (v := .int 6) (v' := .int 6)
        hys hc6 (SResumeRet.stop (.int 6))
    simpa [s6, stmtRet] using hret
  have hword6 : word32 (6 : Int) = 6 := word32_ofNat 6 (by decide)
  have hw : wordAt m' w0PlacementWitness.word = some 6 := by
    simpa [hword6] using hwordAt
  have hmem : (Loc.mk 1 4) ∈ w0PlacementWitness.sentinel.footprint := by
    change (Loc.mk 1 4) ∈ Footprint.range 1 4 4
    exact Footprint.mem_range_iff.mpr ⟨rfl, by decide, by decide⟩
  have hsan0 := hsent (Loc.mk 1 4) hmem
  have hsan : m'.cell? 1 4 = some (.byte 7) := by
    simpa [w0PlacementWitness, w0WitnessMem, Mem.cell?] using hsan0
  exact ⟨s1, s2, s3, s4, s5, s6, m', h1, h2, h3, h4, h5, h6step, h7, hw, hsan⟩

theorem w0_return_ok {env : Env} {m : Mem} {y : Int}
    (hy : env "y" = some (.int y)) :
    SStep ⟨env, m, w0Prog, STy.u32,
      .ret (some (SExpr.var "y" STy.u32)), .stop⟩
      (.ret (.int (Val.normalize 32 y)) m) := by
  have he : Sealean.C.Source.evalExpr env m (SExpr.var "y" STy.u32) =
      .ok (.int y) := by
    simp [Sealean.C.Source.evalExpr, hy]
  have hc : castVal STy.u32 STy.u32 (.int y) = .ok (.int (Val.normalize 32 y)) :=
    castVal_u32_u32 y
  exact SStep.retSome he hc (SResumeRet.stop (.int (Val.normalize 32 y)))

private theorem agreesOn_mono {m m' : Mem} {fp fq : Footprint}
    (hsub : ∀ l, l ∈ fp → l ∈ fq) (h : AgreesOn m m' fq) : AgreesOn m m' fp := by
  rcases h with ⟨hn, hb, hc⟩
  exact ⟨hn, hb, fun l hl => hc l (hsub l hl)⟩

private theorem load_eq_of_agreesOn {m m' : Mem} {c : Chunk} {b : Block} {o : Offset}
    (hbs : BlockShapeAgree m m')
    (hcells : ∀ l ∈ Footprint.range b o c.size,
      m.cell? l.block l.off = m'.cell? l.block l.off) :
    m.load c b o = m'.load c b o := by
  rcases blockShapeAgree_cases hbs b with ⟨h1, h2⟩ | ⟨blk, blk', h1, h2, hsz, _⟩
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

private theorem outcomeTransport_step_same {s a b : SState} {μ : Mem}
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

private theorem outcomeTransport_step_store {s a b : SState} {μ : Mem} {W : Footprint}
    (hnext : b.mem.next = a.mem.next) (hbs : BlockShapeAgree a.mem b.mem)
    (henv : b.env = a.env) (hprog : b.prog = a.prog) (hret : b.retTy = a.retTy)
    (hstmt : b.stmt = a.stmt) (hk : b.k = a.k)
    (ha : ∀ l : Loc, l ∉ W → a.mem.cell? l.block l.off = s.mem.cell? l.block l.off)
    (hb : ∀ l : Loc, l ∉ W → b.mem.cell? l.block l.off = μ.cell? l.block l.off)
    (hmem : ∀ l : Loc, l ∈ W → b.mem.cell? l.block l.off = a.mem.cell? l.block l.off) :
    OutcomeTransport s (.step a) μ (.step b) W :=
  ⟨henv, hprog, hret, hstmt, hk, hnext, hbs, ha, hb, hmem⟩

private theorem word_footprint_eq_range {D : W0Placement} {wb wo : Nat}
    (hwb : wb = D.word.block) (hwo : wo = D.word.off) (hwell : D.WellFormed) :
    D.word.footprint = Footprint.range wb wo Chunk.u32.size := by
  unfold Region.footprint
  rw [← hwb, ← hwo, hwell.1]
  rfl

private theorem evalExpr_word_index_ok {D : W0Placement} {env : Env} {m : Mem}
    {wb wo : Nat} {x : Nat}
    (hwb : wb = D.word.block) (hwo : wo = D.word.off)
    (hwell : D.WellFormed) (hvalid : D.toPlacement.Valid m)
    (hword : wordAt m D.word = some x)
    (henv : env "word" = some (.ptr wb wo)) :
    Sealean.C.Source.evalExpr env m
      (SExpr.index (SExpr.var "word" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32) = .ok (.int (x : Int)) := by
  have hinb := w0_word_inBounds hwell hvalid
  have hptr0 : m.ptrAdd (Val.ptr wb wo)
      (Ty.interpret .i32 ((0 : Nat) : Int) * ((Ty.sizeOf .u32 : Nat) : Int)) =
      .ok (Val.ptr wb wo) := by
    rw [interpret_int_zero_mul]
    apply ptrAdd_zero_of_inBounds
    rw [hwb, hwo]
    exact hinb
  obtain ⟨x0, hx0nonneg, hx0lt, hx0nat, hload⟩ :=
    (wordAt_load_iff (m := m) (D := D) (x := x)).mp hword
  have hx0eq : x0 = (x : Int) := by
    have h := Int.toNat_of_nonneg hx0nonneg
    rw [hx0nat] at h
    exact h.symm
  have hload' : m.load .u32 wb wo = .ok (.int (x : Int)) := by
    rw [hwb, hwo, ← hx0eq]
    exact hload
  simp only [Sealean.C.Source.evalExpr, henv, SExpr.ty, STy.target]
  rw [hptr0]
  simp only [Chunk.ofTy?]
  exact hload'

private theorem evalExpr_word_index_eq {D : W0Placement} {env : Env} {m μ : Mem}
    {wb wo : Nat} (henv : env "word" = some (.ptr wb wo))
    (hwb : wb = D.word.block) (hwo : wo = D.word.off)
    (hwell : D.WellFormed) (hvalid : D.toPlacement.Valid m)
    (hA : AgreesOn m μ D.word.footprint) :
    Sealean.C.Source.evalExpr env μ
      (SExpr.index (SExpr.var "word" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32) =
    Sealean.C.Source.evalExpr env m
      (SExpr.index (SExpr.var "word" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32) := by
  have hfp := word_footprint_eq_range (D := D) hwb hwo hwell
  have hcells : ∀ l ∈ Footprint.range wb wo Chunk.u32.size,
      m.cell? l.block l.off = μ.cell? l.block l.off := by
    intro l hl
    apply hA.2.2 l
    rw [hfp]
    exact hl
  have hload := load_eq_of_agreesOn (m := m) (m' := μ) (c := .u32)
    (b := wb) (o := wo) hA.2.1 hcells
  have hinb := w0_word_inBounds hwell hvalid
  have hm_ptr : m.ptrAdd (Val.ptr wb wo)
      (Ty.interpret .i32 ((0 : Nat) : Int) * ((Ty.sizeOf .u32 : Nat) : Int)) =
      .ok (Val.ptr wb wo) := by
    rw [interpret_int_zero_mul]
    apply ptrAdd_zero_of_inBounds
    rw [hwb, hwo]
    exact hinb
  have hμ_ptr : μ.ptrAdd (Val.ptr wb wo)
      (Ty.interpret .i32 ((0 : Nat) : Int) * ((Ty.sizeOf .u32 : Nat) : Int)) =
      .ok (Val.ptr wb wo) := by
    rw [← ptrAdd_eq_of_blockShapeAgree hA.2.1]
    exact hm_ptr
  simp only [Sealean.C.Source.evalExpr, henv, SExpr.ty, STy.target]
  rw [hμ_ptr, hm_ptr]
  simp only [Chunk.ofTy?]
  exact hload.symm

private theorem wordAt_eq_of_heapAgreesOutside_empty {D : W0Placement} {m m' : Mem}
    {x : Nat} (h : HeapAgreesOutside m m' Footprint.empty)
    (hword : wordAt m D.word = some x) :
    wordAt m' D.word = some x := by
  have hcells : ∀ l ∈ Footprint.range D.word.block D.word.off Chunk.u32.size,
      m.cell? l.block l.off = m'.cell? l.block l.off := by
    intro l _
    exact h.1 l.block l.off (Footprint.mem_empty _)
  have hload := load_eq_of_agreesOn (m := m) (m' := m') (c := .u32)
    (b := D.word.block) (o := D.word.off) ⟨h.2.1, h.2.2⟩ hcells
  unfold wordAt at hword ⊢
  rw [← hload]
  exact hword

private theorem withinFootprint_of_heapAgreesOutside_empty {m m' m'' : Mem}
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

private theorem heapShape2_refl {D : W0Placement} {m : Mem}
    (hwell : D.WellFormed) :
    HeapShape2 D.word.footprint D.sentinel.footprint m m := by
  refine ⟨hwell.2.2.2, ?_, ?_, blockShapeAgree_refl m, ?_, ?_⟩
  · intro l _; exact Footprint.mem_empty l
  · intro l _; exact Footprint.mem_empty l
  · intro b o _ _ _; rfl
  · intro l _; rfl

private theorem heapShape2_store {D : W0Placement} {m m' : Mem}
    (hwell : D.WellFormed) (hwf : WithinFootprint m m' D.word.footprint) :
    HeapShape2 D.word.footprint D.sentinel.footprint m m' := by
  refine ⟨hwell.2.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro l _; exact Footprint.mem_empty l
  · intro l _; exact Footprint.mem_empty l
  · exact ⟨hwf.1.2.1, hwf.1.2.2⟩
  · intro b o hnp _ _
    exact (hwf.1.1 b o hnp).symm
  · intro l hl
    have hnotword : l ∉ D.word.footprint :=
      (Footprint.disjoint_comm D.word.footprint D.sentinel.footprint).mp
        hwell.2.2.2 l hl
    exact (hwf.1.1 l.block l.off hnotword).symm

private theorem store_canWrite_of_ok {m m' : Mem} {c : Chunk} {b : Block}
    {o : Offset} {v : Val} (h : m.store c b o v = .ok m') {blk : Alloc}
    (hblk : m.blocks b = some blk) : blk.canWrite o c.size = true := by
  unfold Mem.store at h
  rw [hblk] at h
  dsimp only at h
  by_cases h1 : o + c.size > blk.size
  · rw [if_pos h1] at h
    cases h
  · rw [if_neg h1] at h
    by_cases h2 : o % c.align ≠ 0
    · rw [if_pos h2] at h
      cases h
    · rw [if_neg h2] at h
      by_cases h3 : (!blk.canWrite o c.size) = true
      · rw [if_pos h3] at h
        cases h
      · rw [if_neg h3] at h
        by_cases hc : blk.canWrite o c.size = true
        · exact hc
        · have hc' : (!blk.canWrite o c.size) = true := by simp [hc]
          exact absurd hc' h3

private theorem store_succeeds {m : Mem} {c : Chunk} {b : Block} {o : Offset}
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

private theorem store_transport {m μ m' : Mem} {c : Chunk} {b : Block} {o : Offset}
    {v : Val} (hstore : m.store c b o v = .ok m')
    (hbs : BlockShapeAgree m μ) :
    ∃ μ' : Mem, μ.store c b o v = .ok μ' ∧
      BlockShapeAgree m' μ' ∧
      (∀ l : Loc, l ∉ Footprint.range b o c.size →
        μ'.cell? l.block l.off = μ.cell? l.block l.off) ∧
      (∀ l : Loc, l ∈ Footprint.range b o c.size →
        μ'.cell? l.block l.off = m'.cell? l.block l.off) := by
  obtain ⟨blk, hblk, hbound, halign, hm'⟩ := store_exists_full hstore
  rcases blockShapeAgree_cases hbs b with ⟨h1, h2⟩ | ⟨b1, b2, h1, h2, hsz, hwr⟩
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
    have hcan : blk.canWrite o c.size = true := store_canWrite_of_ok hstore hblk
    have hcan' : b2.canWrite o c.size = true := by
      unfold Alloc.canWrite at hcan ⊢
      rw [List.all_eq_true] at hcan ⊢
      intro i hi
      have hw := hwr (o + i)
      rw [← hw]
      exact hcan i hi
    obtain ⟨μ', hstoreμ, hμ'rec⟩ := store_succeeds hμblk hbound' halign hcan'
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
            m.block? x := by
          simp [Mem.block?, hx]
        have hμx : ({ μ with blocks := fun x =>
            if x = b then some (b2.writeRange o (c.encode v)) else μ.blocks x } : Mem).block? x =
            μ.block? x := by
          simp [Mem.block?, hx]
        rw [hmx, hμx]
        exact hbs.2 x
    · intro l hl
      have hwf := mem_store_withinFootprint hstoreμ
      exact (hwf.1.1 l.block l.off hl).symm
    · intro l hl
      rw [Footprint.mem_range_iff] at hl
      obtain ⟨hb, hle, hlt⟩ := hl
      have hj : o ≤ l.off ∧ l.off < o + c.size := ⟨hle, hlt⟩
      have h1 := store_cell_in_range hstore (b := b) (o := o) (j := l.off) hj
      have h2 := store_cell_in_range hstoreμ (b := b) (o := o) (j := l.off) hj
      rw [hb]
      exact h2.trans h1.symm

private theorem storeLValue_word_eq {env : Env} {m m' : Mem} {wb wo : Nat}
    {z : Int}
    (henv : env "word" = some (.ptr wb wo))
    (hptr : m.ptrAdd (Val.ptr wb wo)
      (Ty.interpret .i32 ((0 : Nat) : Int) * ((Ty.sizeOf .u32 : Nat) : Int)) =
      .ok (Val.ptr wb wo))
    (hcast : castVal STy.u32 STy.u32 (.int z) = .ok (.int z))
    (hstore : m.store .u32 wb wo (.int z) = .ok m') :
    Sealean.C.Source.storeLValue env m
      (SLValue.index (SExpr.var "word" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32)
      STy.u32 (.int z) = .ok m' := by
  have haddr := evalAddr_word_zero (x := "word") henv hptr
  unfold Sealean.C.Source.storeLValue
  simp only [SLValue.ty, hcast, haddr, STy.target, Chunk.ofTy?]
  exact hstore

private noncomputable def stepAccess_seq (env : Env) (m : Mem) (p : Program) (retTy : STy)
    (a b : SStmt) (k : SCont) :
    StepAccess ⟨env, m, p, retTy, SStmt.seq a b, k⟩
      (.step ⟨env, m, p, retTy, a, SCont.seq b k⟩) := by
  refine ⟨Footprint.empty, Footprint.empty, SStep.seqStep, ?_⟩
  intro μ hA
  refine ⟨.step ⟨env, μ, p, retTy, a, SCont.seq b k⟩, SStep.seqStep, ?_⟩
  exact outcomeTransport_step_same
    (s := ⟨env, m, p, retTy, SStmt.seq a b, k⟩)
    (a := ⟨env, m, p, retTy, a, SCont.seq b k⟩)
    (b := ⟨env, μ, p, retTy, a, SCont.seq b k⟩) (μ := μ)
    hA.1.symm hA.2.1 rfl rfl rfl rfl rfl rfl rfl

private theorem castVal_int_of_wordAt {D : W0Placement} {m : Mem} {x : Nat}
    (hword : wordAt m D.word = some x) :
    castVal STy.u32 STy.u32 (.int (x : Int)) = .ok (.int (x : Int)) := by
  obtain ⟨x0, h0, hlt, hxn, _⟩ :=
    (wordAt_load_iff (m := m) (D := D) (x := x)).mp hword
  have hx0eq : x0 = (x : Int) := by
    have h := Int.toNat_of_nonneg h0
    rw [hxn] at h
    exact h.symm
  have hxb : 0 ≤ (x : Int) ∧ (x : Int) < (2 : Int) ^ 32 := by
    rw [← hx0eq]
    exact ⟨h0, hlt⟩
  rw [castVal_u32_u32, mem_normalize32 hxb.1 hxb.2]

private noncomputable def stepAccess_decl_load {D : W0Placement} {p : Program} {retTy : STy}
    {env : Env} {m : Mem} {rest : SStmt} {k' : SCont}
    {xname : VarName} {wb wo : Nat} {x : Nat}
    (hwb : wb = D.word.block) (hwo : wo = D.word.off)
    (hwell : D.WellFormed) (hvalid : D.toPlacement.Valid m)
    (hword : wordAt m D.word = some x)
    (henv : env "word" = some (.ptr wb wo)) :
    StepAccess
      ⟨env, m, p, retTy,
        SStmt.decl xname STy.u32
          (SExpr.index (SExpr.var "word" (STy.ptr STy.u32))
            (SExpr.num 0 STy.int) STy.u32),
        SCont.seq rest k'⟩
      (.step ⟨Env.update env xname (.int (x : Int)), m, p, retTy, rest, k'⟩) := by
  refine ⟨D.word.footprint, Footprint.empty, ?_, ?_⟩
  · have hcast := castVal_int_of_wordAt hword
    apply SStep.declOk (v := .int (x : Int)) (v' := .int (x : Int))
    · exact evalExpr_word_index_ok hwb hwo hwell hvalid hword henv
    · exact hcast
    · exact SResume.seq
  · intro μ hA
    have hcast := castVal_int_of_wordAt hword
    have hAword : AgreesOn m μ D.word.footprint :=
      agreesOn_mono (fun l hl =>
        (Footprint.mem_union D.word.footprint Footprint.empty l).mpr (Or.inl hl)) hA
    have heq := evalExpr_word_index_eq (D := D) (env := env) (m := m) (μ := μ)
      (wb := wb) (wo := wo) henv hwb hwo hwell hvalid hAword
    have heμ : Sealean.C.Source.evalExpr env μ
        (SExpr.index (SExpr.var "word" (STy.ptr STy.u32))
          (SExpr.num 0 STy.int) STy.u32) = .ok (.int (x : Int)) := by
      rw [heq]
      exact evalExpr_word_index_ok hwb hwo hwell hvalid hword henv
    refine ⟨.step ⟨Env.update env xname (.int (x : Int)), μ, p, retTy, rest, k'⟩,
      ?_, ?_⟩
    · apply SStep.declOk (v := .int (x : Int)) (v' := .int (x : Int))
      · exact heμ
      · exact hcast
      · exact SResume.seq
    · exact outcomeTransport_step_same
        (s := ⟨env, m, p, retTy,
          SStmt.decl xname STy.u32
            (SExpr.index (SExpr.var "word" (STy.ptr STy.u32))
              (SExpr.num 0 STy.int) STy.u32),
          SCont.seq rest k'⟩)
        (a := ⟨Env.update env xname (.int (x : Int)), m, p, retTy, rest, k'⟩)
        (b := ⟨Env.update env xname (.int (x : Int)), μ, p, retTy, rest, k'⟩)
        (μ := μ) hA.1.symm hA.2.1 rfl rfl rfl rfl rfl rfl rfl

private noncomputable def stepAccess_decl_arith {p : Program} {retTy : STy} {env : Env}
    {m : Mem} {rest : SStmt} {k' : SCont} {x n : Int}
    (hx : env "x" = some (.int x)) (hn : env "n" = some (.int n))
    (hxr : 0 ≤ x ∧ x < (2 : Int) ^ 32)
    (hnr : 0 ≤ n ∧ n < (2 : Int) ^ 32) :
    StepAccess
      ⟨env, m, p, retTy,
        SStmt.decl "y" STy.u32
          (SExpr.arith SArithOp.add (SExpr.var "x" STy.u32)
            (SExpr.var "n" STy.u32) STy.u32),
        SCont.seq rest k'⟩
      (.step ⟨Env.update env "y" (.int (Val.normalize 32 ((x : Int) + n))),
        m, p, retTy, rest, k'⟩) := by
  have he : Sealean.C.Source.evalExpr env m
      (SExpr.arith SArithOp.add (SExpr.var "x" STy.u32)
        (SExpr.var "n" STy.u32) STy.u32) =
      .ok (.int (Val.normalize 32 ((x : Int) + n))) := by
    have h := w0_add_ok (env := env) (m := m) (x := x) (n := n) hx hn hxr hnr
    simpa [word32Val] using h
  have hc : castVal STy.u32 STy.u32
      (.int (Val.normalize 32 ((x : Int) + n))) =
      .ok (.int (Val.normalize 32 ((x : Int) + n))) := by
    rw [castVal_u32_u32, normalize32_idem]
  refine ⟨Footprint.empty, Footprint.empty, ?_, ?_⟩
  · apply SStep.declOk (v := .int (Val.normalize 32 ((x : Int) + n)))
      (v' := .int (Val.normalize 32 ((x : Int) + n)))
    · exact he
    · exact hc
    · exact SResume.seq
  · intro μ hA
    have hEq : Sealean.C.Source.evalExpr env μ
        (SExpr.arith SArithOp.add (SExpr.var "x" STy.u32)
          (SExpr.var "n" STy.u32) STy.u32) =
        Sealean.C.Source.evalExpr env m
          (SExpr.arith SArithOp.add (SExpr.var "x" STy.u32)
            (SExpr.var "n" STy.u32) STy.u32) := rfl
    have heμ : Sealean.C.Source.evalExpr env μ
        (SExpr.arith SArithOp.add (SExpr.var "x" STy.u32)
          (SExpr.var "n" STy.u32) STy.u32) =
        .ok (.int (Val.normalize 32 ((x : Int) + n))) := by
      rw [hEq]
      exact he
    refine ⟨.step ⟨Env.update env "y" (.int (Val.normalize 32 ((x : Int) + n))),
      μ, p, retTy, rest, k'⟩, ?_, ?_⟩
    · apply SStep.declOk (v := .int (Val.normalize 32 ((x : Int) + n)))
        (v' := .int (Val.normalize 32 ((x : Int) + n)))
      · exact heμ
      · exact hc
      · exact SResume.seq
    · exact outcomeTransport_step_same
        (s := ⟨env, m, p, retTy,
          SStmt.decl "y" STy.u32
            (SExpr.arith SArithOp.add (SExpr.var "x" STy.u32)
              (SExpr.var "n" STy.u32) STy.u32),
          SCont.seq rest k'⟩)
        (a := ⟨Env.update env "y" (.int (Val.normalize 32 ((x : Int) + n))),
          m, p, retTy, rest, k'⟩)
        (b := ⟨Env.update env "y" (.int (Val.normalize 32 ((x : Int) + n))),
          μ, p, retTy, rest, k'⟩)
        (μ := μ) hA.1.symm hA.2.1 rfl rfl rfl rfl rfl rfl rfl

private noncomputable def stepAccess_assign_store {D : W0Placement} {p : Program} {retTy : STy}
    {env : Env} {m m' : Mem} {rest : SStmt} {k' : SCont}
    {wb wo : Nat} {z : Int}
    (hwb : wb = D.word.block) (hwo : wo = D.word.off)
    (hwell : D.WellFormed) (hvalid : D.toPlacement.Valid m)
    (henv : env "word" = some (.ptr wb wo))
    (henvy : env "y" = some (.int z))
    (hz : 0 ≤ z ∧ z < (2 : Int) ^ 32)
    (hstore : m.store .u32 wb wo (.int z) = .ok m') :
    StepAccess
      ⟨env, m, p, retTy,
        SStmt.assign
          (SLValue.index (SExpr.var "word" (STy.ptr STy.u32))
            (SExpr.num 0 STy.int) STy.u32)
          (SExpr.var "y" STy.u32),
        SCont.seq rest k'⟩
      (.step ⟨env, m', p, retTy, rest, k'⟩) := by
  have hinb := w0_word_inBounds hwell hvalid
  have hptr_m : m.ptrAdd (Val.ptr wb wo)
      (Ty.interpret .i32 ((0 : Nat) : Int) * ((Ty.sizeOf .u32 : Nat) : Int)) =
      .ok (Val.ptr wb wo) := by
    rw [interpret_int_zero_mul]
    apply ptrAdd_zero_of_inBounds
    rw [hwb, hwo]
    exact hinb
  have hcastz : castVal STy.u32 STy.u32 (.int z) = .ok (.int z) := by
    rw [castVal_u32_u32, mem_normalize32 hz.1 hz.2]
  have he_m : Sealean.C.Source.evalExpr env m (SExpr.var "y" STy.u32) =
      .ok (.int z) := by
    simp [Sealean.C.Source.evalExpr, henvy]
  have hstoreL_m : Sealean.C.Source.storeLValue env m
      (SLValue.index (SExpr.var "word" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32)
      STy.u32 (.int z) = .ok m' :=
    storeLValue_word_eq henv hptr_m hcastz hstore
  have hfpR := word_footprint_eq_range (D := D) hwb hwo hwell
  refine ⟨Footprint.empty, D.word.footprint, ?_, ?_⟩
  · apply SStep.assignHeap (v := .int z) (m' := m')
    · exact he_m
    · exact hstoreL_m
    · exact SResume.seq
  · intro μ hA
    have hAword : AgreesOn m μ D.word.footprint :=
      agreesOn_mono (fun l hl =>
        (Footprint.mem_union Footprint.empty D.word.footprint l).mpr (Or.inr hl)) hA
    have hbs : BlockShapeAgree m μ := hA.2.1
    obtain ⟨μ', hstoreμ, hshapeμ, houtμ, hinμ⟩ :=
      store_transport (m := m) (μ := μ) (m' := m') (c := .u32)
        (b := wb) (o := wo) (v := .int z) hstore hbs
    have hptr_μ : μ.ptrAdd (Val.ptr wb wo)
        (Ty.interpret .i32 ((0 : Nat) : Int) * ((Ty.sizeOf .u32 : Nat) : Int)) =
        .ok (Val.ptr wb wo) := by
      rw [← ptrAdd_eq_of_blockShapeAgree hbs]
      exact hptr_m
    have hstoreL_μ : Sealean.C.Source.storeLValue env μ
        (SLValue.index (SExpr.var "word" (STy.ptr STy.u32))
          (SExpr.num 0 STy.int) STy.u32)
        STy.u32 (.int z) = .ok μ' :=
      storeLValue_word_eq henv hptr_μ hcastz hstoreμ
    have he_μ : Sealean.C.Source.evalExpr env μ (SExpr.var "y" STy.u32) =
        .ok (.int z) := by
      simp [Sealean.C.Source.evalExpr, henvy]
    refine ⟨.step ⟨env, μ', p, retTy, rest, k'⟩, ?_, ?_⟩
    · apply SStep.assignHeap (v := .int z) (m' := μ')
      · exact he_μ
      · exact hstoreL_μ
      · exact SResume.seq
    · have hn_μ : μ'.next = μ.next := mem_store_next hstoreμ
      have hn_m : m'.next = m.next := mem_store_next hstore
      have hnext : μ'.next = m'.next := by
        rw [hn_μ, hbs.1, ← hn_m]
      refine outcomeTransport_step_store
        (s := ⟨env, m, p, retTy,
          SStmt.assign
            (SLValue.index (SExpr.var "word" (STy.ptr STy.u32))
              (SExpr.num 0 STy.int) STy.u32)
            (SExpr.var "y" STy.u32),
          SCont.seq rest k'⟩)
        (a := ⟨env, m', p, retTy, rest, k'⟩)
        (b := ⟨env, μ', p, retTy, rest, k'⟩) (μ := μ)
        (W := D.word.footprint) hnext hshapeμ rfl rfl rfl rfl rfl ?_ ?_ ?_
      · intro l hl
        have hnotr : l ∉ Footprint.range wb wo Chunk.u32.size := by
          intro hmem
          apply hl
          rw [hfpR]
          exact hmem
        have hwf := mem_store_withinFootprint hstore
        exact (hwf.1.1 l.block l.off hnotr).symm
      · intro l hl
        have hnotr : l ∉ Footprint.range wb wo Chunk.u32.size := by
          intro hmem
          apply hl
          rw [hfpR]
          exact hmem
        exact houtμ l hnotr
      · intro l hl
        have hmem : l ∈ Footprint.range wb wo Chunk.u32.size := by
          rw [← hfpR]
          exact hl
        exact hinμ l hmem

private theorem cell_exists_of_load_u32 {m : Mem} {b : Block} {o : Offset}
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

theorem w0_TWPFor (D : W0Placement) (args : List Val) (m : Mem)
    (hpre : (w0Contract D).pre args m) :
    TWPFor Compare.Iris.HeapGF (Expr.initExpr w0Entry w0Prog args) m
      (fun r => (w0Contract D).post args m r.v r.mem ∧
        Compare.WithinFootprint m r.mem D.word.footprint) := by
  intro hlc
  unfold w0Contract at hpre
  rcases hpre with ⟨hwell, hvalid, hargs⟩
  split at hargs
  · rename_i _args wb wo sb so n
    rcases hargs with ⟨hwb, hwo, hsb, hso, hn0, hn1, x, hword⟩
    have hxr : 0 ≤ (x : Int) ∧ (x : Int) < (2 : Int) ^ 32 := by
      obtain ⟨x0, h0, hlt, hxn, _⟩ :=
        (wordAt_load_iff (m := m) (D := D) (x := x)).mp hword
      have hx0eq : x0 = (x : Int) := by
        have h := Int.toNat_of_nonneg h0
        rw [hxn] at h
        exact h.symm
      rw [← hx0eq]
      exact ⟨h0, hlt⟩
    have hnlt : n < (2 : Int) ^ 32 := by
      have hpow : (2 : Int) ^ 32 = 4294967296 := by decide
      rw [hpow]
      rw [hpow] at hn1
      omega
    have hnr : 0 ≤ n ∧ n < (2 : Int) ^ 32 := ⟨hn0, hnlt⟩
    let z : Int := Val.normalize 32 ((x : Int) + n)
    have hz : 0 ≤ z ∧ z < (2 : Int) ^ 32 := by
      dsimp only [z]
      exact ⟨normalize32_nonneg _, normalize32_lt _⟩
    let env0 : Env := Sealean.C.Source.bindParams w0Entry.params
      [.ptr wb wo, .ptr sb so, .int n]
    let env1 : Env := Env.update env0 "x" (.int (x : Int))
    let env2 : Env := Env.update env1 "y" (.int z)
    have henv0_word : env0 "word" = some (.ptr wb wo) := by
      dsimp only [env0]
      simp [w0Entry, Sealean.C.Source.bindParams]
    have henv0_n : env0 "n" = some (.int n) := by
      dsimp only [env0]
      simp [w0Entry, Sealean.C.Source.bindParams]
    have henv1_x : env1 "x" = some (.int (x : Int)) := by
      simp [env1, Env.update]
    have henv1_n : env1 "n" = some (.int n) := by
      simp [env1, Env.update, henv0_n]
    have henv2_y : env2 "y" = some (.int z) := by
      simp [env2, Env.update]
    have henv2_word : env2 "word" = some (.ptr wb wo) := by
      simp [env2, env1, Env.update, henv0_word]
    have hcastx : castVal STy.u32 STy.u32 (.int (x : Int)) = .ok (.int (x : Int)) :=
      castVal_int_of_wordAt hword
    have hcastz : castVal STy.u32 STy.u32 (.int z) = .ok (.int z) := by
      rw [castVal_u32_u32, mem_normalize32 hz.1 hz.2]
    have hptr_m : m.ptrAdd (Val.ptr wb wo)
        (Ty.interpret .i32 ((0 : Nat) : Int) * ((Ty.sizeOf .u32 : Nat) : Int)) =
        .ok (Val.ptr wb wo) := by
      rw [interpret_int_zero_mul]
      apply ptrAdd_zero_of_inBounds
      rw [hwb, hwo]
      exact w0_word_inBounds hwell hvalid
    obtain ⟨m', hstore, hwf_store, hword_m', hsent_store⟩ :=
      w0_store_ok (D := D) (wb := wb) (wo := wo) (m := m) (y := z)
        hwb hwo hwell hvalid
    have hword32z : word32 z = word32 ((x : Int) + n) := by
      dsimp only [z]
      exact word32_normalize ((x : Int) + n)
    have hclosed : D.word.footprint.Closed := by
      unfold Region.footprint
      exact Footprint.range_closed _ _ _
    have hfpR := word_footprint_eq_range (D := D) hwb hwo hwell
    have hcell0 : ∀ l ∈ D.word.footprint, ∃ v, m.cell? l.block l.off = some v := by
      intro l hl
      obtain ⟨x0, _, _, _, hload⟩ :=
        (wordAt_load_iff (m := m) (D := D) (x := x)).mp hword
      have hload' : m.load .u32 wb wo = .ok (.int x0) := by
        rw [hwb, hwo]
        exact hload
      have hlR : l ∈ Footprint.range wb wo Chunk.u32.size := by
        rw [← hfpR]
        exact hl
      rw [Footprint.mem_range_iff] at hlR
      obtain ⟨hb, hlo, hlt⟩ := hlR
      have hj : wo ≤ l.off ∧ l.off < wo + Chunk.u32.size := ⟨hlo, hlt⟩
      obtain ⟨v, hv⟩ := cell_exists_of_load_u32 hload' hj
      exact ⟨v, by rw [hb]; exact hv⟩
    have hcell1 : ∀ l ∈ D.word.footprint, ∃ v, m'.cell? l.block l.off = some v := by
      intro l hl
      have hlR : l ∈ Footprint.range wb wo Chunk.u32.size := by
        rw [← hfpR]
        exact hl
      rw [Footprint.mem_range_iff] at hlR
      obtain ⟨hb, hlo, hlt⟩ := hlR
      have hj : wo ≤ l.off ∧ l.off < wo + Chunk.u32.size := ⟨hlo, hlt⟩
      refine ⟨(Chunk.u32.encode (.int z)).getD (l.off - wo) MemVal.undef, ?_⟩
      rw [hb]
      exact store_cell_in_range hstore (b := wb) (o := wo) (j := l.off) hj
    have hshape0 : HeapShape2 D.word.footprint D.sentinel.footprint m m :=
      heapShape2_refl hwell
    have hshape1 : HeapShape2 D.word.footprint D.sentinel.footprint m m' :=
      heapShape2_store hwell hwf_store
    have he_y_m : Sealean.C.Source.evalExpr env2 m (SExpr.var "y" STy.u32) =
        .ok (.int z) := by
      simp [Sealean.C.Source.evalExpr, henv2_y]
    have hstoreL_m : Sealean.C.Source.storeLValue env2 m
        (SLValue.index (SExpr.var "word" (STy.ptr STy.u32))
          (SExpr.num 0 STy.int) STy.u32)
        STy.u32 (.int z) = .ok m' :=
      storeLValue_word_eq henv2_word hptr_m hcastz hstore
    let s0 : SState := initState w0Entry w0Prog
      [.ptr wb wo, .ptr sb so, .int n] m
    let s1 : SState :=
      ⟨env0, m, w0Prog, STy.u32, stmtX,
        SCont.seq (SStmt.seq stmtY (SStmt.seq stmtAssign stmtRet)) SCont.stop⟩
    let s2 : SState :=
      ⟨env1, m, w0Prog, STy.u32,
        SStmt.seq stmtY (SStmt.seq stmtAssign stmtRet), SCont.stop⟩
    let s3 : SState :=
      ⟨env1, m, w0Prog, STy.u32, stmtY,
        SCont.seq (SStmt.seq stmtAssign stmtRet) SCont.stop⟩
    let s4 : SState :=
      ⟨env2, m, w0Prog, STy.u32,
        SStmt.seq stmtAssign stmtRet, SCont.stop⟩
    let s5 : SState :=
      ⟨env2, m, w0Prog, STy.u32, stmtAssign,
        SCont.seq stmtRet SCont.stop⟩
    let s6 : SState :=
      ⟨env2, m', w0Prog, STy.u32, stmtRet, SCont.stop⟩
    have hacc1 : StepAccess s0 (.step s1) :=
      stepAccess_seq env0 m w0Prog STy.u32 stmtX
        (SStmt.seq stmtY (SStmt.seq stmtAssign stmtRet)) SCont.stop
    have hacc2 : StepAccess s1 (.step s2) :=
      stepAccess_decl_load (D := D) (p := w0Prog) (retTy := STy.u32)
        (env := env0) (m := m)
        (rest := SStmt.seq stmtY (SStmt.seq stmtAssign stmtRet))
        (k' := SCont.stop) (xname := "x") (wb := wb) (wo := wo) (x := x)
        hwb hwo hwell hvalid hword henv0_word
    have hacc3 : StepAccess s2 (.step s3) :=
      stepAccess_seq env1 m w0Prog STy.u32 stmtY
        (SStmt.seq stmtAssign stmtRet) SCont.stop
    have hacc4 : StepAccess s3 (.step s4) :=
      stepAccess_decl_arith (p := w0Prog) (retTy := STy.u32)
        (env := env1) (m := m) (rest := SStmt.seq stmtAssign stmtRet)
        (k' := SCont.stop) (x := x) (n := n) henv1_x henv1_n hxr hnr
    have hacc5 : StepAccess s4 (.step s5) :=
      stepAccess_seq env2 m w0Prog STy.u32 stmtAssign stmtRet SCont.stop
    have hacc6 : StepAccess s5 (.step s6) :=
      stepAccess_assign_store (D := D) (p := w0Prog) (retTy := STy.u32)
        (env := env2) (m := m) (m' := m') (rest := stmtRet)
        (k' := SCont.stop) (wb := wb) (wo := wo) (z := z)
        hwb hwo hwell hvalid henv2_word henv2_y hz hstore
    have hret_step : SStep s6 (.ret (.int z) m') := by
      have hys : Sealean.C.Source.evalExpr env2 m' (SExpr.var "y" STy.u32) =
          .ok (.int z) := by
        simp [Sealean.C.Source.evalExpr, henv2_y]
      have h : SStep
          ⟨env2, m', w0Prog, STy.u32, stmtRet, SCont.stop⟩
          (.ret (.int z) m') :=
        SStep.retSome (e := SExpr.var "y" STy.u32) (v := .int z) (v' := .int z)
          hys hcastz (SResumeRet.stop (.int z))
      simpa [s6, stmtRet] using h
    have hacc_ret : StepAccess s6 (.ret (.int z) m') :=
      { reads := Footprint.empty
        writes := Footprint.empty
        step := hret_step
        read_step := by
          intro μ hA
          refine ⟨.ret (.int z) μ, ?_, rfl⟩
          have hys : Sealean.C.Source.evalExpr env2 μ (SExpr.var "y" STy.u32) =
              .ok (.int z) := by
            simp [Sealean.C.Source.evalExpr, henv2_y]
          have h : SStep
              ⟨env2, μ, w0Prog, STy.u32, stmtRet, SCont.stop⟩
              (.ret (.int z) μ) :=
            SStep.retSome (e := SExpr.var "y" STy.u32) (v := .int z) (v' := .int z)
              hys hcastz (SResumeRet.stop (.int z))
          simpa [s6, stmtRet] using h }
    let φ : SourceResult → Prop := fun r =>
      (w0Contract D).post [.ptr wb wo, .ptr sb so, .int n] m r.v r.mem ∧
        WithinFootprint m r.mem D.word.footprint
    have hpost_ret : ∀ mstar : Mem,
        HeapAgreesOutside s6.mem mstar Footprint.empty → φ ⟨.int z, mstar⟩ := by
      intro mstar hagree
      have hagree' : HeapAgreesOutside m' mstar Footprint.empty := by
        simpa [s6] using hagree
      constructor
      · unfold w0Contract
        have hwm' : wordAt m' D.word = some (word32 ((x : Int) + n)) := by
          rw [← hword32z]
          exact hword_m'
        have hwmstar := wordAt_eq_of_heapAgreesOutside_empty (D := D) hagree' hwm'
        have hsent_mem : (Loc.mk D.sentinel.block D.sentinel.off) ∈
            D.sentinel.footprint := by
          have hlen : D.sentinel.len = 4 := hwell.2.2.1
          unfold Region.footprint
          rw [hlen]
          exact Footprint.mem_range_iff.mpr ⟨rfl, Nat.le_refl _,
            Nat.lt_add_of_pos_right (by decide)⟩
        have hsm : m'.cell? D.sentinel.block D.sentinel.off =
            m.cell? D.sentinel.block D.sentinel.off :=
          hsent_store _ hsent_mem
        have hsmstar : m'.cell? D.sentinel.block D.sentinel.off =
            mstar.cell? D.sentinel.block D.sentinel.off :=
          hagree'.1 D.sentinel.block D.sentinel.off (Footprint.mem_empty _)
        refine ⟨x, hword, hwmstar, ?_, ?_⟩
        · show (.int z : Val) = word32Val ((x : Int) + n)
          dsimp only [z, word32Val]
        · exact hsm.symm.trans hsmstar
      · exact withinFootprint_of_heapAgreesOutside_empty hwf_store hagree'
    iintro %Hinv
    letI : Iris.InvGS_gen hlc HeapGF := Hinv
    imod (heap_init (hlc := hlc) m D.word.footprint hclosed hcell0) with
      ⟨%γ, %M0, Hauth, Hown, %hfacts⟩
    let M1 : HeapMap := cellMapOf m' D.word.footprint
    have hcont0 : CellContents M0 m := hfacts.2.1
    have hdom0 : CellDomain M0 D.word.footprint := hfacts.2.2
    have hdom1 : CellDomain M1 D.word.footprint :=
      (cellMapOf_domain hclosed hcell1).2
    have hcont1 : CellContents M1 m' :=
      (cellMapOf_domain hclosed hcell1).1
    let stateI := physStateI γ D.word.footprint D.sentinel.footprint
      Footprint.empty m
    iexists stateI, (fun _ => iprop(True)),
      (fun _ _ _ _ => Iris.fupd_intro)
    dsimp only
    imodintro
    letI iG : Iris.IrisGS_gen hlc Compare.Iris.Expr HeapGF :=
      { stateInterp := stateI
        invGS := Hinv
        numLatersPerStep := fun _ => 0
        forkPost := fun _ => iprop(True)
        stateInterp_mono := fun _ _ _ _ => Iris.fupd_intro }
    have hSI : StateIso iG γ D.word.footprint D.sentinel.footprint m :=
      fun _ _ _ _ => rfl
    have hWP6 : heapOwn γ M1 -∗
        WP (Expr.runningExpr s6) @ Iris.Stuckness.NotStuck ;
          ⊤ [{ r, iprop(⌜φ r⌝) }] :=
      twp_step_return (hlc := hlc) (iG := iG) (γ := γ)
        (priv := D.word.footprint) (pub := D.sentinel.footprint) (snap := m)
        (M := M1) (s := s6) (v := .int z) (m' := m') (φ := φ)
        hSI hshape1 hdom1 hcont1 hacc_ret hpost_ret
    have hWP5 : heapOwn γ M0 -∗
        WP (Expr.runningExpr s5) @ Iris.Stuckness.NotStuck ;
          ⊤ [{ r, iprop(⌜φ r⌝) }] :=
      twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
        (priv := D.word.footprint) (pub := D.sentinel.footprint) (snap := m)
        (M := M0) (M' := M1) (s := s5) (s' := s6) (φ := φ)
        (fun σ ns obs nt => hSI σ ns obs nt)
        hshape0 hshape1 hdom0 hcont0 hdom1 hcont1 hacc6 hWP6
    have hWP4 : heapOwn γ M0 -∗
        WP (Expr.runningExpr s4) @ Iris.Stuckness.NotStuck ;
          ⊤ [{ r, iprop(⌜φ r⌝) }] :=
      twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
        (priv := D.word.footprint) (pub := D.sentinel.footprint) (snap := m)
        (M := M0) (M' := M0) (s := s4) (s' := s5) (φ := φ)
        (fun σ ns obs nt => hSI σ ns obs nt)
        hshape0 hshape0 hdom0 hcont0 hdom0 hcont0 hacc5 hWP5
    have hWP3 : heapOwn γ M0 -∗
        WP (Expr.runningExpr s3) @ Iris.Stuckness.NotStuck ;
          ⊤ [{ r, iprop(⌜φ r⌝) }] :=
      twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
        (priv := D.word.footprint) (pub := D.sentinel.footprint) (snap := m)
        (M := M0) (M' := M0) (s := s3) (s' := s4) (φ := φ)
        (fun σ ns obs nt => hSI σ ns obs nt)
        hshape0 hshape0 hdom0 hcont0 hdom0 hcont0 hacc4 hWP4
    have hWP2 : heapOwn γ M0 -∗
        WP (Expr.runningExpr s2) @ Iris.Stuckness.NotStuck ;
          ⊤ [{ r, iprop(⌜φ r⌝) }] :=
      twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
        (priv := D.word.footprint) (pub := D.sentinel.footprint) (snap := m)
        (M := M0) (M' := M0) (s := s2) (s' := s3) (φ := φ)
        (fun σ ns obs nt => hSI σ ns obs nt)
        hshape0 hshape0 hdom0 hcont0 hdom0 hcont0 hacc3 hWP3
    have hWP1 : heapOwn γ M0 -∗
        WP (Expr.runningExpr s1) @ Iris.Stuckness.NotStuck ;
          ⊤ [{ r, iprop(⌜φ r⌝) }] :=
      twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
        (priv := D.word.footprint) (pub := D.sentinel.footprint) (snap := m)
        (M := M0) (M' := M0) (s := s1) (s' := s2) (φ := φ)
        (fun σ ns obs nt => hSI σ ns obs nt)
        hshape0 hshape0 hdom0 hcont0 hdom0 hcont0 hacc2 hWP2
    have hWP0 : heapOwn γ M0 -∗
        WP (Expr.runningExpr s0) @ Iris.Stuckness.NotStuck ;
          ⊤ [{ r, iprop(⌜φ r⌝) }] :=
      twp_step_continue (hlc := hlc) (iG := iG) (γ := γ)
        (priv := D.word.footprint) (pub := D.sentinel.footprint) (snap := m)
        (M := M0) (M' := M0) (s := s0) (s' := s1) (φ := φ)
        (fun σ ns obs nt => hSI σ ns obs nt)
        hshape0 hshape0 hdom0 hcont0 hdom0 hcont0 hacc1 hWP1
    have hEqInit : Expr.initExpr w0Entry w0Prog [.ptr wb wo, .ptr sb so, .int n] =
        Expr.runningExpr s0 := by
      rw [Expr.initExpr_eq_runningExpr]
    have hWP0' : heapOwn γ M0 -∗
        WP (Expr.initExpr w0Entry w0Prog [.ptr wb wo, .ptr sb so, .int n]) @
          Iris.Stuckness.NotStuck ;
          ⊤ [{ r, iprop(⌜(w0Contract D).post [.ptr wb wo, .ptr sb so, .int n]
            m r.v r.mem ∧ WithinFootprint m r.mem D.word.footprint⌝) }] := by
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
  · cases hargs

theorem w0_verified (D : W0Placement) :
    Compare.Verified w0Prog "w0" (w0Contract D) := by
  refine verified_of_TWPFor (GF := HeapGF) (f := w0Entry) w0_lookup rfl rfl ?_
  intro args m hpre
  exact w0_TWPFor D args m hpre

theorem w0_witness_run :
    ∃ r : SourceResult,
      Compare.Run w0Prog "w0" w0WitnessArgs w0WitnessMem r ∧
      (w0Contract w0PlacementWitness).post w0WitnessArgs w0WitnessMem r.v r.mem ∧
      Compare.WithinFootprint w0WitnessMem r.mem w0PlacementWitness.word.footprint := by
  obtain ⟨r, hrun, hpost, hwf⟩ :=
    run_of_TWPFor (GF := HeapGF) (p := w0Prog) (entry := "w0") (f := w0Entry)
      w0_lookup (w0_TWPFor w0PlacementWitness w0WitnessArgs w0WitnessMem
        w0Witness_pre)
  exact ⟨r, hrun, hpost, hwf⟩

def w0WrongStoreBody : SStmt :=
  SStmt.seq
    (SStmt.decl "x" STy.u32
      (SExpr.index (SExpr.var "word" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32))
    (SStmt.seq
      (SStmt.decl "y" STy.u32
        (SExpr.arith SArithOp.add (SExpr.var "x" STy.u32)
          (SExpr.var "n" STy.u32) STy.u32))
      (SStmt.seq
        (SStmt.assign
          (SLValue.index (SExpr.var "word" (STy.ptr STy.u32))
            (SExpr.num 0 STy.int) STy.u32)
          (SExpr.var "x" STy.u32))
        (SStmt.ret (some (SExpr.var "y" STy.u32)))))

def w0WrongStoreEntry : SFunc :=
  { name := "w0", ret := STy.u32,
    params := [("word", STy.ptr STy.u32), ("sentinel", STy.ptr STy.u32),
      ("n", STy.u32)],
    body := w0WrongStoreBody }

def w0WrongStoreProg : Program := { funcs := [w0WrongStoreEntry] }

theorem w0_wrong_store_halts :
    SHaltsTo (initState w0WrongStoreEntry w0WrongStoreProg
      w0WitnessArgs w0WitnessMem) (.ret (.int 6) w0WitnessMem) := by
  have hvalid := w0Witness_valid
  have he_load := w0_load_ok (D := w0PlacementWitness) (wb := 1) (wo := 0)
    (sb := 1) (so := 4) (n := 1) (x := 5) (m := w0WitnessMem)
    rfl rfl w0Placement_witness hvalid w0Witness_wordAt
  have hc5 : castVal STy.u32 STy.u32 (.int 5) = .ok (.int 5) := by
    rw [castVal_u32_u32, mem_normalize32 (by decide) (by decide)]
  have h6 : Val.normalize 32 (6 : Int) = 6 :=
    mem_normalize32 (by decide) (by decide)
  have he_add : Sealean.C.Source.evalExpr w0Env1 w0WitnessMem
      (SExpr.arith SArithOp.add (SExpr.var "x" STy.u32)
        (SExpr.var "n" STy.u32) STy.u32) = .ok (.int 6) := by
    have h := w0_add_ok (env := w0Env1) (m := w0WitnessMem) (x := 5) (n := 1)
      w0Env1_x w0Env1_n (by decide) (by decide)
    simpa [word32Val, h6] using h
  have hc6 : castVal STy.u32 STy.u32 (.int 6) = .ok (.int 6) := by
    rw [castVal_u32_u32, mem_normalize32 (by decide) (by decide)]
  have he_x : Sealean.C.Source.evalExpr w0Env2 w0WitnessMem
      (SExpr.var "x" STy.u32) = .ok (.int 5) := by
    simp [Sealean.C.Source.evalExpr, w0Env2_x]
  have he_y : Sealean.C.Source.evalExpr w0Env2 w0WitnessMem
      (SExpr.var "y" STy.u32) = .ok (.int 6) := by
    simp [Sealean.C.Source.evalExpr, w0Env2_y]
  have hinb : w0WitnessMem.inBounds 1 0 4 = true := by decide
  have hptr0 : w0WitnessMem.ptrAdd (Val.ptr 1 0)
      (Ty.interpret .i32 ((0 : Nat) : Int) * ((Ty.sizeOf .u32 : Nat) : Int)) =
      .ok (Val.ptr 1 0) := by
    rw [interpret_int_zero_mul]
    apply ptrAdd_zero_of_inBounds
    exact hinb
  have haddr := evalAddr_word_zero (x := "word") w0Env2_word hptr0
  have hstoreL : Sealean.C.Source.storeLValue w0Env2 w0WitnessMem
      (SLValue.index (SExpr.var "word" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32)
      STy.u32 (.int 5) = .ok w0WitnessMem := by
    unfold Sealean.C.Source.storeLValue
    simp only [SLValue.ty, hc5, haddr, STy.target, Chunk.ofTy?]
    exact w0WitnessMem_store_5
  let s1 : SState :=
    ⟨w0Env0, w0WitnessMem, w0WrongStoreProg, STy.u32, stmtX,
      SCont.seq (SStmt.seq stmtY (SStmt.seq stmtAssignWrong stmtRet)) SCont.stop⟩
  let s2 : SState :=
    ⟨w0Env1, w0WitnessMem, w0WrongStoreProg, STy.u32,
      SStmt.seq stmtY (SStmt.seq stmtAssignWrong stmtRet), SCont.stop⟩
  let s3 : SState :=
    ⟨w0Env1, w0WitnessMem, w0WrongStoreProg, STy.u32, stmtY,
      SCont.seq (SStmt.seq stmtAssignWrong stmtRet) SCont.stop⟩
  let s4 : SState :=
    ⟨w0Env2, w0WitnessMem, w0WrongStoreProg, STy.u32,
      SStmt.seq stmtAssignWrong stmtRet, SCont.stop⟩
  let s5 : SState :=
    ⟨w0Env2, w0WitnessMem, w0WrongStoreProg, STy.u32, stmtAssignWrong,
      SCont.seq stmtRet SCont.stop⟩
  let s6 : SState :=
    ⟨w0Env2, w0WitnessMem, w0WrongStoreProg, STy.u32, stmtRet, SCont.stop⟩
  have h1 : SStep (initState w0WrongStoreEntry w0WrongStoreProg
      w0WitnessArgs w0WitnessMem) (.step s1) := by
    exact SStep.seqStep
  have h2 : SStep s1 (.step s2) := by
    apply SStep.declOk (v := .int 5) (v' := .int 5)
    · exact he_load
    · exact hc5
    · exact SResume.seq
  have h3 : SStep s2 (.step s3) := by
    exact SStep.seqStep
  have h4 : SStep s3 (.step s4) := by
    apply SStep.declOk (v := .int 6) (v' := .int 6)
    · exact he_add
    · exact hc6
    · exact SResume.seq
  have h5 : SStep s4 (.step s5) := by
    exact SStep.seqStep
  have h6step : SStep s5 (.step s6) := by
    apply SStep.assignHeap (v := .int 5) (m' := w0WitnessMem)
    · exact he_x
    · exact hstoreL
    · exact SResume.seq
  have h7 : SStep s6 (.ret (.int 6) w0WitnessMem) := by
    have hret : SStep
        ⟨w0Env2, w0WitnessMem, w0WrongStoreProg, STy.u32,
          SStmt.ret (some (SExpr.var "y" STy.u32)), SCont.stop⟩
        (.ret (.int 6) w0WitnessMem) :=
      SStep.retSome (e := SExpr.var "y" STy.u32) (v := .int 6) (v' := .int 6)
        he_y hc6 (SResumeRet.stop (.int 6))
    simpa [s6, stmtRet] using hret
  exact SHaltsTo.ret
    (SRunN.step h1 (SRunN.step h2 (SRunN.step h3 (SRunN.step h4
      (SRunN.step h5 (SRunN.step h6step (SRunN.ret h7)))))))

theorem w0_wrong_store_post_fails :
    ¬ (w0Contract w0PlacementWitness).post w0WitnessArgs w0WitnessMem
      (.int 6) w0WitnessMem := by
  intro hpost
  unfold w0Contract w0WitnessArgs at hpost
  obtain ⟨x, hx, hx6, _⟩ := hpost
  rw [w0Witness_wordAt] at hx hx6
  injection hx with hxeq
  subst hxeq
  injection hx6 with h6
  exact absurd h6 (by decide)

theorem w0_wrong_store_not_verified :
    ¬ Compare.Verified w0WrongStoreProg "w0" (w0Contract w0PlacementWitness) := by
  intro hV
  obtain ⟨r, hcr, hpost, _⟩ :=
    Verified.satisfies hV w0WitnessArgs w0WitnessMem w0Witness_pre
  obtain ⟨f, hlookup, hhalts⟩ := hcr
  have hf : f = w0WrongStoreEntry := by
    have h : w0WrongStoreProg.lookup "w0" = some w0WrongStoreEntry := rfl
    rw [h] at hlookup
    exact Option.some.inj hlookup.symm
  subst hf
  have heq := SHaltsTo_deterministic hhalts w0_wrong_store_halts
  injection heq with hv hm
  rw [hv, hm] at hpost
  exact w0_wrong_store_post_fails hpost

def w0FaultBody : SStmt :=
  SStmt.seq
    (SStmt.decl "x" STy.u32
      (SExpr.index (SExpr.var "word" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32))
    (SStmt.seq
      (SStmt.decl "y" STy.u32
        (SExpr.arith SArithOp.add (SExpr.var "x" STy.u32)
          (SExpr.var "n" STy.u32) STy.u32))
      (SStmt.seq
        (SStmt.assign
          (SLValue.index (SExpr.var "sentinel" (STy.ptr STy.u32))
            (SExpr.num 0 STy.int) STy.u32)
          (SExpr.var "y" STy.u32))
        (SStmt.ret (some (SExpr.var "y" STy.u32)))))

def w0FaultEntry : SFunc :=
  { name := "w0", ret := STy.u32,
    params := [("word", STy.ptr STy.u32), ("sentinel", STy.ptr STy.u32),
      ("n", STy.u32)],
    body := w0FaultBody }

def w0FaultProg : Program := { funcs := [w0FaultEntry] }

theorem w0_fault_step :
    ∃ s : SState, SStep s (.fault .readOnly) ∧
      SHaltsTo (initState w0FaultEntry w0FaultProg w0WitnessArgs w0WitnessMem)
        (.fault .readOnly) := by
  have hvalid := w0Witness_valid
  have he_load := w0_load_ok (D := w0PlacementWitness) (wb := 1) (wo := 0)
    (sb := 1) (so := 4) (n := 1) (x := 5) (m := w0WitnessMem)
    rfl rfl w0Placement_witness hvalid w0Witness_wordAt
  have hc5 : castVal STy.u32 STy.u32 (.int 5) = .ok (.int 5) := by
    rw [castVal_u32_u32, mem_normalize32 (by decide) (by decide)]
  have h6 : Val.normalize 32 (6 : Int) = 6 :=
    mem_normalize32 (by decide) (by decide)
  have he_add : Sealean.C.Source.evalExpr w0Env1 w0WitnessMem
      (SExpr.arith SArithOp.add (SExpr.var "x" STy.u32)
        (SExpr.var "n" STy.u32) STy.u32) = .ok (.int 6) := by
    have h := w0_add_ok (env := w0Env1) (m := w0WitnessMem) (x := 5) (n := 1)
      w0Env1_x w0Env1_n (by decide) (by decide)
    simpa [word32Val, h6] using h
  have hc6 : castVal STy.u32 STy.u32 (.int 6) = .ok (.int 6) := by
    rw [castVal_u32_u32, mem_normalize32 (by decide) (by decide)]
  have he_y : Sealean.C.Source.evalExpr w0Env2 w0WitnessMem
      (SExpr.var "y" STy.u32) = .ok (.int 6) := by
    simp [Sealean.C.Source.evalExpr, w0Env2_y]
  have hinb : w0WitnessMem.inBounds 1 4 4 = true := by decide
  have hptr0 : w0WitnessMem.ptrAdd (Val.ptr 1 4)
      (Ty.interpret .i32 ((0 : Nat) : Int) * ((Ty.sizeOf .u32 : Nat) : Int)) =
      .ok (Val.ptr 1 4) := by
    rw [interpret_int_zero_mul]
    apply ptrAdd_zero_of_inBounds
    exact hinb
  have haddr := evalAddr_word_zero (x := "sentinel") w0Env2_sentinel hptr0
  have hstoreF : Sealean.C.Source.storeLValue w0Env2 w0WitnessMem
      (SLValue.index (SExpr.var "sentinel" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32)
      STy.u32 (.int 6) = .error .readOnly := by
    unfold Sealean.C.Source.storeLValue
    simp only [SLValue.ty, hc6, haddr, STy.target, Chunk.ofTy?]
    exact w0WitnessMem_store_sentinel_fault
  let s1 : SState :=
    ⟨w0Env0, w0WitnessMem, w0FaultProg, STy.u32, stmtX,
      SCont.seq (SStmt.seq stmtY (SStmt.seq stmtAssignFault stmtRet)) SCont.stop⟩
  let s2 : SState :=
    ⟨w0Env1, w0WitnessMem, w0FaultProg, STy.u32,
      SStmt.seq stmtY (SStmt.seq stmtAssignFault stmtRet), SCont.stop⟩
  let s3 : SState :=
    ⟨w0Env1, w0WitnessMem, w0FaultProg, STy.u32, stmtY,
      SCont.seq (SStmt.seq stmtAssignFault stmtRet) SCont.stop⟩
  let s4 : SState :=
    ⟨w0Env2, w0WitnessMem, w0FaultProg, STy.u32,
      SStmt.seq stmtAssignFault stmtRet, SCont.stop⟩
  let s5 : SState :=
    ⟨w0Env2, w0WitnessMem, w0FaultProg, STy.u32, stmtAssignFault,
      SCont.seq stmtRet SCont.stop⟩
  have h1 : SStep (initState w0FaultEntry w0FaultProg
      w0WitnessArgs w0WitnessMem) (.step s1) := by
    exact SStep.seqStep
  have h2 : SStep s1 (.step s2) := by
    apply SStep.declOk (v := .int 5) (v' := .int 5)
    · exact he_load
    · exact hc5
    · exact SResume.seq
  have h3 : SStep s2 (.step s3) := by
    exact SStep.seqStep
  have h4 : SStep s3 (.step s4) := by
    apply SStep.declOk (v := .int 6) (v' := .int 6)
    · exact he_add
    · exact hc6
    · exact SResume.seq
  have h5 : SStep s4 (.step s5) := by
    exact SStep.seqStep
  have hfault : SStep s5 (.fault .readOnly) := by
    apply SStep.assignHeapStoreFault (e := SExpr.var "y" STy.u32) (v := .int 6)
    · exact he_y
    · exact hstoreF
  have hrun : SHaltsTo (initState w0FaultEntry w0FaultProg
      w0WitnessArgs w0WitnessMem) (.fault .readOnly) :=
    SHaltsTo.fault
      (SRunN.step h1 (SRunN.step h2 (SRunN.step h3 (SRunN.step h4
        (SRunN.step h5 (SRunN.fault hfault))))))
  exact ⟨s5, hfault, hrun⟩

theorem w0_fault_not_verified :
    ¬ Compare.Verified w0FaultProg "w0" (w0Contract w0PlacementWitness) := by
  intro hV
  obtain ⟨r, hcr, _⟩ :=
    Verified.satisfies hV w0WitnessArgs w0WitnessMem w0Witness_pre
  obtain ⟨f, hlookup, hhalts⟩ := hcr
  have hf : f = w0FaultEntry := by
    have h : w0FaultProg.lookup "w0" = some w0FaultEntry := rfl
    rw [h] at hlookup
    exact Option.some.inj hlookup.symm
  subst hf
  obtain ⟨s, hstepF, hhaltsF⟩ := w0_fault_step
  cases SHaltsTo_deterministic hhalts hhaltsF

theorem w0_sentinel_preserved (D : W0Placement) (args : List Val) (m : Mem)
    (r : SourceResult) (hpre : (w0Contract D).pre args m)
    (hrun : Compare.Run w0Prog "w0" args m r) :
    m.cell? D.sentinel.block D.sentinel.off =
      r.mem.cell? D.sentinel.block D.sentinel.off := by
  have hpre' : (w0Contract D).pre args m := hpre
  unfold w0Contract at hpre
  rcases hpre with ⟨hwell, hvalid, hargs⟩
  have hV := w0_verified D
  rcases hV with ⟨_, _, _, hframe⟩
  rcases hframe with ⟨hfp, _⟩
  have hwf : WithinFootprint m r.mem D.word.footprint :=
    hfp args m hpre' r hrun.1
  have hsent_mem : (Loc.mk D.sentinel.block D.sentinel.off) ∈ D.sentinel.footprint := by
    have hlen : D.sentinel.len = 4 := hwell.2.2.1
    unfold Region.footprint
    rw [hlen]
    exact Footprint.mem_range_iff.mpr ⟨rfl, Nat.le_refl _,
      Nat.lt_add_of_pos_right (by decide)⟩
  have hdisj : D.sentinel.footprint.Disjoint D.word.footprint :=
    (Footprint.disjoint_comm D.word.footprint D.sentinel.footprint).mp hwell.2.2.2
  have hnotword : Loc.mk D.sentinel.block D.sentinel.off ∉ D.word.footprint :=
    hdisj _ hsent_mem
  exact hwf.1.1 D.sentinel.block D.sentinel.off hnotword

theorem w0_sentinel_preserved_from_verified (D : W0Placement) (args : List Val)
    (m : Mem) (hpre : (w0Contract D).pre args m) :
    ∃ r : SourceResult,
      Compare.Run w0Prog "w0" args m r ∧
      m.cell? D.sentinel.block D.sentinel.off =
        r.mem.cell? D.sentinel.block D.sentinel.off := by
  obtain ⟨r, hrun, _⟩ :=
    run_of_TWPFor (GF := HeapGF) (p := w0Prog) (entry := "w0") (f := w0Entry)
      w0_lookup (w0_TWPFor D args m hpre)
  exact ⟨r, hrun, w0_sentinel_preserved D args m r hpre hrun⟩

theorem w0_witness_sentinel_preserved :
    ∃ r : SourceResult,
      Compare.Run w0Prog "w0" w0WitnessArgs w0WitnessMem r ∧
      w0WitnessMem.cell? 1 4 = r.mem.cell? 1 4 := by
  exact w0_sentinel_preserved_from_verified w0PlacementWitness w0WitnessArgs
    w0WitnessMem w0Witness_pre

end Compare.Iris
