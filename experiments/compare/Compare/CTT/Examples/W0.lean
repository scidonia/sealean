import Compare.CTT.Rules
import Compare.CTT.Proc
import Compare.Shared.Statements
import Compare.Shared.LowLevel
import Compare.Shared.Workloads
import Compare.Shared.SourceBinding
import Compare.Shared.Coverage
import Sealean.C.Source.Candidate
import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun
import Sealean.C.Source.Compose
import Sealean.Contracts.Footprint
import Sealean.Contracts.Assertion
import Sealean.External.Compose

namespace Compare.CTT
open Compare Sealean Sealean.C.Source Sealean.Contracts Sealean.External

def w0Func : SFunc :=
  { name := "w0", ret := .u32,
    params := [("word", .ptr .u32), ("sentinel", .ptr .u32), ("n", .u32)],
    body := w0ExpectedBody }

def w0WitnessArgs : List Val := [.ptr 1 0, .ptr 1 4, .int 3]

def w0WitnessMem : Mem :=
  { blocks := fun b =>
      if b = 1 then
        some { size := 8
               data := fun j =>
                 match j with
                 | 0 => .byte (UInt8.ofNat 5)
                 | 1 => .byte (UInt8.ofNat 0)
                 | 2 => .byte (UInt8.ofNat 0)
                 | 3 => .byte (UInt8.ofNat 0)
                 | 4 => .byte (UInt8.ofNat 99)
                 | 5 => .byte (UInt8.ofNat 0)
                 | 6 => .byte (UInt8.ofNat 0)
                 | 7 => .byte (UInt8.ofNat 0)
                 | _ => .undef
               writable := fun _ => true }
      else none
    next := 2 }

def w0InvalidD : W0Placement := { word := ⟨1, 0, 4⟩, sentinel := ⟨2, 0, 4⟩ }
def w0InvalidArgs : List Val := [.ptr 1 0, .ptr 2 0, .int 0]

def w0InvalidMem : Mem :=
  { blocks := fun b =>
      if b = 1 ∨ b = 2 then
        some { size := 4
               data := fun j =>
                 if j < 4 then .byte (UInt8.ofNat 0) else .undef
               writable := fun _ => true }
      else none
    next := 3 }

def w0InvalidAccessBody : SStmt :=
  .seq (.decl "x" .u32
          (.index (.var "word" (.ptr .u32)) (.num 1 .int) .u32))
    (.ret (some (.var "x" .u32)))

def w0InvalidAccessFunc : SFunc :=
  { name := "w0", ret := .u32,
    params := [("word", .ptr .u32), ("sentinel", .ptr .u32), ("n", .u32)],
    body := w0InvalidAccessBody }

candidateProgram w0WrongStoreProg
  (entry := "w0")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := "typedef unsigned int uint32_t;\n\nuint32_t w0(uint32_t *word, uint32_t *sentinel, uint32_t n) {\n  uint32_t x = word[0];\n  uint32_t y = x + n;\n  sentinel[0] = y;\n  return y;\n}\n")

candidateProgram w0InvalidAccessProg
  (entry := "w0")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := "typedef unsigned int uint32_t;\n\nuint32_t w0(uint32_t *word, uint32_t *sentinel, uint32_t n) {\n  uint32_t x = word[1];\n  return x;\n}\n")

/-! Private proof helpers -/

private theorem w0_pre_decomp {D : W0Placement} {args : List Val} {m : Mem}
    (h : (w0Contract D).pre args m) :
    ∃ wb wo sb so n,
      args = [.ptr wb wo, .ptr sb so, .int n] ∧
      D.WellFormed ∧ D.toPlacement.Valid m ∧
      wb = D.word.block ∧ wo = D.word.off ∧
      sb = D.sentinel.block ∧ so = D.sentinel.off ∧
      0 ≤ n ∧ n < (2 : Int) ^ 32 - 1 ∧
      ∃ x : Nat, wordAt m D.word = some x := by
  unfold w0Contract at h
  rcases h with ⟨hD, hv, hargs⟩
  split at hargs
  · rename_i wb wo sb so n
    rcases hargs with
      ⟨hwb, hwo, hsb, hso, hn0, hn1, hx⟩
    exact ⟨wb, wo, sb, so, n, rfl, hD, hv, hwb, hwo, hsb, hso,
      hn0, hn1, hx⟩
  · exact False.elim hargs

private theorem w0_placement_word_data {D : W0Placement} {m : Mem}
    (hD : D.WellFormed) (hv : D.toPlacement.Valid m) :
    ∃ blk, m.blocks D.word.block = some blk ∧
      D.word.off + 4 ≤ blk.size ∧
      D.word.off % 4 = 0 ∧
      blk.canWrite D.word.off 4 = true := by
  rcases hD with ⟨hlen, hal, _hslen, _hdisj⟩
  rcases hv with ⟨_hwf, hW, _hScratch, _hRead⟩
  have hmem : D.word ∈ D.toPlacement.writable := by
    simp [W0Placement.toPlacement]
  obtain ⟨hinb, hwritable⟩ := hW D.word hmem
  unfold Mem.inBounds at hinb
  unfold Mem.writable at hwritable
  cases hb : m.blocks D.word.block with
  | none => simp [hb] at hinb
  | some blk =>
    simp [hb] at hinb hwritable
    refine ⟨blk, rfl, ?_, hal, ?_⟩
    · rw [← hlen]
      exact hinb
    · simpa [hlen] using hwritable

private theorem w0_normalize32_nonneg (x : Int) : 0 ≤ Val.normalize 32 x := by
  unfold Val.normalize
  exact Int.emod_nonneg x (by decide)

private theorem w0_normalize32_lt (x : Int) : Val.normalize 32 x < (2 : Int) ^ 32 := by
  unfold Val.normalize
  have hpow : ((2 : Int) ^ 32) = ((2 ^ 32 : Nat) : Int) := by decide
  have hlt := Int.emod_lt_of_pos x (show (0 : Int) < (2 : Int) ^ 32 by decide)
  simpa [hpow] using hlt

private theorem w0_normalize32_eq {z : Int} (h0 : 0 ≤ z) (h1 : z < (2 : Int) ^ 32) :
    Val.normalize 32 z = z := by
  unfold Val.normalize
  exact Int.emod_eq_of_lt h0 h1

private theorem w0_normalize32_five_add_three :
    Val.normalize 32 (((5 : Nat) : Int) + 3) = 8 := by
  have hval : ((5 : Nat) : Int) + 3 = 8 := by decide
  rw [hval]
  exact w0_normalize32_eq (by decide) (by decide)

private theorem w0_word32_five_add_three :
    word32 (((5 : Nat) : Int) + 3) = 8 := by
  unfold word32
  rw [w0_normalize32_five_add_three]
  rfl

private theorem w0_word32Val_five_add_three :
    word32Val (((5 : Nat) : Int) + 3) = .int 8 := by
  unfold word32Val
  rw [w0_normalize32_five_add_three]

private theorem w0_castVal_u32_u32 {z : Int} (h0 : 0 ≤ z) (h1 : z < (2 : Int) ^ 32) :
    castVal .u32 .u32 (.int z) = .ok (.int z) := by
  unfold castVal
  simp [Val.cast, STy.target, Ty.interpret, Ty.isSigned, STy.target, Ty.isInteger,
    Val.normalize]
  have hpow : ((2 : Int) ^ 32) = 4294967296 := by decide
  rw [hpow] at h1
  exact Int.emod_eq_of_lt h0 h1

private def w0_encList (n : Nat) (x : Int) : List MemVal :=
  (List.range n).map fun i => MemVal.byte (UInt8.ofNat ((x / ((256 : Int) ^ i)) % 256).toNat)

private theorem w0_byte_val (x : Int) (_h0 : 0 ≤ x) :
    ((UInt8.ofNat ((x % 256).toNat)).toNat : Int) = x % 256 := by
  rw [UInt8.toNat_ofNat']
  have hm : (x % 256).toNat % 256 = (x % 256).toNat := by
    apply Nat.mod_eq_of_lt
    have h1 : 0 ≤ x % 256 := Int.emod_nonneg x (by decide)
    have h2 : x % 256 < 256 := Int.emod_lt_of_pos x (by decide)
    omega
  rw [hm, Int.toNat_of_nonneg (Int.emod_nonneg x (by decide))]

private theorem w0_dec_enc_aux (n : Nat) {x : Int} (_h0 : 0 ≤ x) (hlt : x < (256 : Int) ^ n) :
    Chunk.decodeBytes (w0_encList n x) = some x := by
  induction n generalizing x with
  | zero =>
      simp [w0_encList, Chunk.decodeBytes] at hlt ⊢
      omega
  | succ n ih =>
      have hpow : (256 : Int) ^ (n + 1) = (256 : Int) ^ n * 256 := Int.pow_succ 256 n
      have hx0 : 0 ≤ x / 256 := Int.ediv_nonneg _h0 (by decide)
      have hxlt : x / 256 < (256 : Int) ^ n := by
        by_cases hlt' : x / 256 < (256 : Int) ^ n
        · exact hlt'
        · exfalso
          have hge' : (256 : Int) ^ n ≤ x / 256 := by omega
          have hmul := Int.mul_le_mul_of_nonneg_right hge' (show (0:Int) ≤ 256 by decide)
          have hle : 256 * (x / 256) ≤ x := Int.mul_ediv_self_le (x := x) (by decide : (256:Int) ≠ 0)
          rw [hpow] at hlt
          rw [Int.mul_comm] at hmul
          omega
      have htail : List.map (fun i => MemVal.byte (UInt8.ofNat ((x / ((256 : Int) ^ i)) % 256).toNat))
            (List.map Nat.succ (List.range n)) = w0_encList n (x / 256) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro j _
        simp only [Function.comp]
        congr 1
        rw [Int.pow_succ]
        rw [Int.ediv_ediv_of_nonneg (by decide : (0:Int) ≤ 256)]
        congr 1
        rw [Int.mul_comm]
      rw [w0_encList, List.range_succ_eq_map, List.map_cons, htail]
      simp only [Chunk.decodeBytes]
      rw [ih hx0 hxlt]
      simp only [Option.map_some]
      have hb : ((UInt8.ofNat ((x / ((256:Int) ^ 0)) % 256).toNat).toNat : Int) = x % 256 := by
        simpa using w0_byte_val x _h0
      rw [hb]
      rw [Int.emod_add_mul_ediv]

private theorem w0_decode_encode_u32 (z : Int) (h0 : 0 ≤ z) (h1 : z < (2 : Int) ^ 32) :
    Chunk.decode .u32 (Chunk.encode .u32 (.int z)) = .int z := by
  have h : Chunk.decodeBytes (w0_encList 4 z) = some z := by
    have := w0_dec_enc_aux 4 (x := z) h0 (by
      have hpow : ((2 : Int) ^ 32) = (256 : Int) ^ 4 := by decide
      rw [← hpow]
      exact h1)
    simpa [w0_encList, Chunk.encodeInt] using this
  have henc : Chunk.encode .u32 (.int z) = w0_encList 4 z := by
    simp [Chunk.encode, Chunk.encodeInt, Chunk.size, w0_encList]
  rw [henc]
  simp [Chunk.decode, h, Chunk.interpret, Chunk.signed, Val.normalize, Chunk.size]
  exact w0_normalize32_eq h0 h1

private def w0_storedU32 (m : Mem) (blk : Alloc) (b : Block) (o : Offset) (z : Int) : Mem :=
  { m with
    blocks := fun x =>
      if x = b then some (blk.writeRange o (Chunk.encode .u32 (.int z))) else m.blocks x }

private theorem w0_storeU32_eq {m : Mem} {blk : Alloc} {b : Block} {o : Offset} {z : Int}
    (hblk : m.blocks b = some blk) (hb : o + 4 ≤ blk.size)
    (hal : o % 4 = 0) (hw : blk.canWrite o 4 = true) :
    m.store .u32 b o (.int z) = .ok (w0_storedU32 m blk b o z) := by
  have hnot : ¬ blk.size < o + 4 := Nat.not_lt.mpr hb
  simp [Mem.store, w0_storedU32, hblk, hnot, hal, hw, Chunk.size, Chunk.align]

private theorem w0_storedU32_load {m : Mem} {blk : Alloc} {b : Block} {o : Offset} {z : Int}
    (hb : o + 4 ≤ blk.size) (hal : o % 4 = 0)
    (h0 : 0 ≤ z) (h1 : z < (2 : Int) ^ 32) :
    (w0_storedU32 m blk b o z).load .u32 b o = .ok (.int z) := by
  have hany : (w0_encList 4 z).any (fun cell => cell == MemVal.undef) = false := by
    simp [w0_encList, memval_byte_beq_undef]
  have hcells : (List.range 4).map (fun i =>
      (blk.writeRange o (Chunk.encodeInt .u32 z)).data (o + i)) = w0_encList 4 z := by
    apply List.map_congr_left
    intro i hi
    have hi4 : i < 4 := by simpa using hi
    have hlenE : (Chunk.encodeInt .u32 z).length = 4 := by simp [Chunk.encodeInt, Chunk.size]
    rw [Alloc.writeRange_at blk o _ (by rw [hlenE]; exact hi4)]
    have hget : (Chunk.encodeInt .u32 z).getD i .undef
        = MemVal.byte (UInt8.ofNat ((z / ((256:Int) ^ i)) % 256).toNat) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlenE]; exact hi4)]
      simp [Chunk.encodeInt, Chunk.size]
    rw [hget]
  have hblock : (w0_storedU32 m blk b o z).blocks b =
      some (blk.writeRange o (Chunk.encode .u32 (.int z))) := by simp [w0_storedU32]
  have henc : Chunk.encode .u32 (.int z) = Chunk.encodeInt .u32 z := rfl
  have hcells' : (List.range (Chunk.size .u32)).map (fun i =>
      (blk.writeRange o (Chunk.encode .u32 (.int z))).data (o + i)) = w0_encList 4 z := by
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
  have hdec : Chunk.decode .u32 (w0_encList 4 z) = .int z := by
    have := w0_decode_encode_u32 z h0 h1
    have he : Chunk.encode .u32 (.int z) = w0_encList 4 z := by
      simp [Chunk.encode, Chunk.encodeInt, Chunk.size, w0_encList]
    rw [he] at this
    exact this
  rw [hcells']
  exact congrArg Except.ok hdec

private theorem w0_ptrAdd_zero {m : Mem} {b : Block} {o : Offset} {blk : Alloc}
    (hblk : m.blocks b = some blk) (ho : o ≤ blk.size) :
    m.ptrAdd (.ptr b o) 0 = .ok (.ptr b o) := by
  unfold Mem.ptrAdd
  have hnonneg : ¬ (o : Int) < 0 := by simp
  simp [hblk, hnonneg, ho]

private theorem w0_decode_u32_bounds {cells : List MemVal} {z : Int}
    (h : Chunk.decode .u32 cells = .int z) :
    0 ≤ z ∧ z < (2 : Int) ^ 32 := by
  unfold Chunk.decode at h
  cases hd : Chunk.decodeBytes cells with
  | none => simp [hd] at h
  | some y =>
    simp [hd, Chunk.interpret, Chunk.signed, Chunk.size, Val.normalize] at h
    subst h
    exact ⟨w0_normalize32_nonneg y, w0_normalize32_lt y⟩

private theorem w0_load_u32_int_bounds {m : Mem} {b : Block} {o : Offset} {z : Int}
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
          exact w0_decode_u32_bounds h

private theorem w0_wordAt_data {m : Mem} {r : Region} {x : Nat}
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
      obtain ⟨hz0, hzlt⟩ := w0_load_u32_int_bounds hl
      have hxi : (x : Int) = z := by
        have hz : ((z.toNat : Nat) : Int) = z := Int.toNat_of_nonneg hz0
        rw [hzx] at hz
        exact hz
      refine ⟨?_, ?_, ?_⟩
      · simp [hxi]
      · rw [hxi]; exact hz0
      · rw [hxi]; exact hzlt

private theorem w0_sentinel_notin_word {D : W0Placement} (hD : D.WellFormed) :
    Loc.mk D.sentinel.block D.sentinel.off ∉ D.word.footprint := by
  intro hw
  have hs : Loc.mk D.sentinel.block D.sentinel.off ∈ D.sentinel.footprint := by
    unfold Region.footprint
    rw [Footprint.mem_range_iff]
    refine ⟨rfl, Nat.le_refl _, ?_⟩
    have hlen : D.sentinel.len = 4 := hD.2.2.1
    rw [hlen]
    exact Nat.lt_add_of_pos_right (by decide)
  exact hD.2.2.2 _ hw hs

private theorem w0_evalExpr_add_u32 {env : Env} {m : Mem} {x n : Int}
    (hx : env "x" = some (.int x)) (hn : env "n" = some (.int n))
    (hx0 : 0 ≤ x) (hxlt : x < (2 : Int) ^ 32)
    (hn0 : 0 ≤ n) (hnlt : n < (2 : Int) ^ 32) :
    Sealean.C.Source.evalExpr env m (.arith .add (.var "x" .u32) (.var "n" .u32) .u32) =
      .ok (.int (Val.normalize 32 (x + n))) := by
  have hcastx : castVal .u32 .u32 (.int x) = .ok (.int x) := w0_castVal_u32_u32 hx0 hxlt
  have hcastn : castVal .u32 .u32 (.int n) = .ok (.int n) := w0_castVal_u32_u32 hn0 hnlt
  have hnx : Val.normalize 32 x = x := w0_normalize32_eq hx0 hxlt
  have hnn : Val.normalize 32 n = n := w0_normalize32_eq hn0 hnlt
  simp [Sealean.C.Source.evalExpr, hx, hn, SExpr.ty, hcastx, hcastn, Val.arith,
    arithOpToVal, Ty.interpret, Ty.isSigned, STy.target, Val.ofSigned, hnx, hnn]

private theorem w0_interpret_i32_zero : Ty.interpret (STy.int).target 0 = 0 := by decide

private theorem w0_sizeOf_u32 : Ty.sizeOf (STy.u32).target = 4 := rfl

private theorem w0_chunk_u32 : Chunk.ofTy? (STy.u32).target = some .u32 := by decide

private theorem w0_evalExpr_index_u32_zero {env : Env} {m : Mem} {a : SExpr}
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
    rw [w0_interpret_i32_zero, w0_sizeOf_u32]
    rfl
  have hptr : m.ptrAdd (.ptr b o)
      ((SExpr.num 0 STy.int).ty.target.interpret 0 *
        (Ty.sizeOf (STy.u32).target : Int)) = .ok (.ptr b o) := by
    rw [hcoeff]
    exact w0_ptrAdd_zero hblk ho
  rw [hptr]
  simp only [w0_chunk_u32, hload]

private theorem w0_evalAddr_index_u32_zero {env : Env} {m : Mem} {a : SExpr}
    {b : Block} {o : Offset} {blk : Alloc}
    (ha : Sealean.C.Source.evalExpr env m a = .ok (.ptr b o))
    (hblk : m.blocks b = some blk) (ho : o ≤ blk.size) :
    Sealean.C.Source.evalAddr env m (.index a (.num 0 .int) .u32) = .ok (b, o) := by
  have hi : Sealean.C.Source.evalExpr env m (.num 0 .int) = .ok (.int 0) := rfl
  rw [Sealean.C.Source.Fragment.frag_evalAddr_index ha hi]
  have hcoeff : (SExpr.num 0 STy.int).ty.target.interpret 0 *
      (Ty.sizeOf (STy.u32).target : Int) = 0 := by
    change Ty.interpret (STy.int).target 0 * (Ty.sizeOf (STy.u32).target : Int) = 0
    rw [w0_interpret_i32_zero, w0_sizeOf_u32]
    rfl
  have hptr : m.ptrAdd (.ptr b o)
      ((SExpr.num 0 STy.int).ty.target.interpret 0 *
        (Ty.sizeOf (STy.u32).target : Int)) = .ok (.ptr b o) := by
    rw [hcoeff]
    exact w0_ptrAdd_zero hblk ho
  rw [hptr]

private theorem w0_region_disjoint_blocks {b₁ o₁ l₁ b₂ o₂ l₂ : Nat} (h : b₁ ≠ b₂) :
    (⟨b₁, o₁, l₁⟩ : Region).Disjoint ⟨b₂, o₂, l₂⟩ := by
  intro l hl hs
  unfold Region.footprint at hl hs
  dsimp only at hl hs
  rw [Footprint.mem_range_iff] at hl hs
  exact h (hl.1.symm.trans hs.1)

private def w0WitnessBlock : Alloc :=
  { size := 8
    data := fun j =>
      match j with
      | 0 => .byte (UInt8.ofNat 5)
      | 1 => .byte (UInt8.ofNat 0)
      | 2 => .byte (UInt8.ofNat 0)
      | 3 => .byte (UInt8.ofNat 0)
      | 4 => .byte (UInt8.ofNat 99)
      | 5 => .byte (UInt8.ofNat 0)
      | 6 => .byte (UInt8.ofNat 0)
      | 7 => .byte (UInt8.ofNat 0)
      | _ => .undef
    writable := fun _ => true }

private theorem w0Witness_block :
    w0WitnessMem.blocks 1 = some w0WitnessBlock := rfl

private theorem w0Witness_wordAt :
    wordAt w0WitnessMem w0PlacementWitness.word = some 5 := by
  rfl

private theorem w0Witness_sentinel :
    w0WitnessMem.cell? w0PlacementWitness.sentinel.block
      w0PlacementWitness.sentinel.off = some (.byte (99 : UInt8)) := rfl

private theorem w0Witness_pre :
    (w0Contract w0PlacementWitness).pre w0WitnessArgs w0WitnessMem := by
  unfold w0Contract
  refine ⟨w0Placement_witness, ?_, ?_⟩
  · -- toPlacement.Valid
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- toPlacement.WellFormed
      have hdisj : w0PlacementWitness.word.Disjoint w0PlacementWitness.sentinel :=
        w0Placement_witness.2.2.2
      simpa [Placement.WellFormed, W0Placement.toPlacement, Placement.allRegions,
        RegionsDisjoint] using hdisj
    · intro r hr
      simp only [W0Placement.toPlacement, List.mem_singleton] at hr
      subst hr
      decide
    · intro r hr
      simp [W0Placement.toPlacement] at hr
    · intro r hr
      simp only [W0Placement.toPlacement, List.mem_singleton] at hr
      subst hr
      decide
  · dsimp [w0WitnessArgs, w0PlacementWitness]
    refine ⟨rfl, rfl, rfl, rfl, by decide, by decide, ?_⟩
    exact ⟨5, w0Witness_wordAt⟩

private theorem w0InvalidMem_wordAt :
    wordAt w0InvalidMem w0InvalidD.word = some 0 := by
  rfl

private theorem w0Invalid_pre :
    (w0Contract w0InvalidD).pre w0InvalidArgs w0InvalidMem := by
  unfold w0Contract
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨rfl, by decide, rfl, ?_⟩
    exact w0_region_disjoint_blocks (b₁ := 1) (b₂ := 2) (by decide)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have hdisj : w0InvalidD.word.Disjoint w0InvalidD.sentinel :=
        w0_region_disjoint_blocks (b₁ := 1) (b₂ := 2) (by decide)
      simpa [Placement.WellFormed, W0Placement.toPlacement, Placement.allRegions,
        RegionsDisjoint] using hdisj
    · intro r hr
      simp only [W0Placement.toPlacement, List.mem_singleton] at hr
      subst hr
      decide
    · intro r hr
      simp [W0Placement.toPlacement] at hr
    · intro r hr
      simp only [W0Placement.toPlacement, List.mem_singleton] at hr
      subst hr
      decide
  · dsimp [w0InvalidArgs, w0InvalidD]
    refine ⟨rfl, rfl, rfl, rfl, by decide, by decide, ?_⟩
    exact ⟨0, w0InvalidMem_wordAt⟩

private def w0WrongStoreBody : SStmt :=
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

private def w0WrongStoreFunc : SFunc :=
  { name := "w0", ret := .u32,
    params := [("word", .ptr .u32), ("sentinel", .ptr .u32), ("n", .u32)],
    body := w0WrongStoreBody }

private theorem w0_lookup : w0Prog.lookup "w0" = some w0Func := rfl

private theorem w0_wrongStore_lookup :
    w0WrongStoreProg.lookup "w0" = some w0WrongStoreFunc := rfl

private theorem w0_invalidAccess_lookup :
    w0InvalidAccessProg.lookup "w0" = some w0InvalidAccessFunc := rfl

private theorem w0_wrongStore_trace :
    SHaltsTo (Sealean.C.Source.initState w0WrongStoreFunc w0WrongStoreProg w0WitnessArgs w0WitnessMem)
      (.ret (.int 8) (w0_storedU32 w0WitnessMem w0WitnessBlock 1 4 8)) := by
  have hload5 : w0WitnessMem.load .u32 1 0 = .ok (.int 5) := by
    have := w0_wordAt_data (r := w0PlacementWitness.word) w0Witness_wordAt
    simpa [w0PlacementWitness] using this.1
  have hcast5 : castVal .u32 .u32 (.int 5) = .ok (.int 5) := by
    apply w0_castVal_u32_u32
    · decide
    · decide
  have hload8val : Val.normalize 32 (((5 : Nat) : Int) + 3) = 8 := w0_normalize32_five_add_three
  let env0 : Env := Sealean.C.Source.bindParams w0WrongStoreFunc.params w0WitnessArgs
  let env1 : Env := Env.update env0 "x" (.int 5)
  let env2 : Env := Env.update env1 "y" (.int 8)
  let mWS : Mem := w0_storedU32 w0WitnessMem w0WitnessBlock 1 4 8
  let A : SStmt := .decl "x" .u32 (.index (.var "word" (.ptr .u32)) (.num 0 .int) .u32)
  let B : SStmt := .decl "y" .u32 (.arith .add (.var "x" .u32) (.var "n" .u32) .u32)
  let Cw : SStmt := .assign (.index (.var "sentinel" (.ptr .u32)) (.num 0 .int) .u32)
    (.var "y" .u32)
  let Dr : SStmt := .ret (some (.var "y" .u32))
  have hEnvWord : env0 "word" = some (.ptr 1 0) := by
    dsimp [env0]
    simp [w0WrongStoreFunc, Sealean.C.Source.bindParams, w0WitnessArgs]
  have hEnvSent : env0 "sentinel" = some (.ptr 1 4) := by
    dsimp [env0]
    simp [w0WrongStoreFunc, Sealean.C.Source.bindParams, w0WitnessArgs]
  have hEnvN : env0 "n" = some (.int 3) := by
    dsimp [env0]
    simp [w0WrongStoreFunc, Sealean.C.Source.bindParams, w0WitnessArgs]
  have hWordEval0 : Sealean.C.Source.evalExpr env0 w0WitnessMem (.var "word" (.ptr .u32)) =
      .ok (.ptr 1 0) := by
    simp [Sealean.C.Source.evalExpr, hEnvWord]
  have heA : Sealean.C.Source.evalExpr env0 w0WitnessMem
      (.index (.var "word" (.ptr .u32)) (.num 0 .int) .u32) = .ok (.int 5) :=
    w0_evalExpr_index_u32_zero hWordEval0 w0Witness_block (by decide) hload5
  have hx1 : env1 "x" = some (.int 5) := by
    dsimp [env1]
    simp [Env.update]
  have hn1 : env1 "n" = some (.int 3) := by
    dsimp [env1]
    simp [Env.update, hEnvN]
  have heB : Sealean.C.Source.evalExpr env1 w0WitnessMem
      (.arith .add (.var "x" .u32) (.var "n" .u32) .u32) = .ok (.int 8) := by
    have h := w0_evalExpr_add_u32 (env := env1) (m := w0WitnessMem)
      (x := ((5 : Nat) : Int)) (n := 3) hx1 hn1 (by decide) (by decide) (by decide) (by decide)
    rw [hload8val] at h
    exact h
  have hcast8 : castVal .u32 .u32 (.int 8) = .ok (.int 8) := by
    apply w0_castVal_u32_u32
    · decide
    · decide
  have hEnvY : env2 "y" = some (.int 8) := by
    dsimp [env2]
    simp [Env.update]
  have hWordEval2 : Sealean.C.Source.evalExpr env2 w0WitnessMem (.var "sentinel" (.ptr .u32)) =
      .ok (.ptr 1 4) := by
    have hS2 : env2 "sentinel" = some (.ptr 1 4) := by
      dsimp [env2, env1]
      simp [Env.update, hEnvSent]
    simp [Sealean.C.Source.evalExpr, hS2]
  have haddr : Sealean.C.Source.evalAddr env2 w0WitnessMem
      (.index (.var "sentinel" (.ptr .u32)) (.num 0 .int) .u32) = .ok (1, 4) :=
    w0_evalAddr_index_u32_zero hWordEval2 w0Witness_block (by decide)
  have hblk : w0WitnessMem.blocks 1 = some w0WitnessBlock := w0Witness_block
  have hstore : w0WitnessMem.store .u32 1 4 (.int 8) = .ok mWS := by
    dsimp [mWS]
    exact w0_storeU32_eq hblk (by decide) (by decide) (by decide)
  have hsC : Sealean.C.Source.storeLValue env2 w0WitnessMem
      (.index (.var "sentinel" (.ptr .u32)) (.num 0 .int) .u32) .u32 (.int 8) = .ok mWS := by
    unfold Sealean.C.Source.storeLValue
    simp [SLValue.ty, hcast8, haddr, w0_chunk_u32, hstore]
  have heC : Sealean.C.Source.evalExpr env2 w0WitnessMem (.var "y" .u32) = .ok (.int 8) := by
    simp [Sealean.C.Source.evalExpr, hEnvY]
  let s0 : SState := ⟨env0, w0WitnessMem, w0WrongStoreProg, .u32, .seq A (.seq B (.seq Cw Dr)), .stop⟩
  let s1 : SState := ⟨env0, w0WitnessMem, w0WrongStoreProg, .u32, A, .seq (.seq B (.seq Cw Dr)) .stop⟩
  let s2 : SState := ⟨env1, w0WitnessMem, w0WrongStoreProg, .u32, .seq B (.seq Cw Dr), .stop⟩
  let s3 : SState := ⟨env1, w0WitnessMem, w0WrongStoreProg, .u32, B, .seq (.seq Cw Dr) .stop⟩
  let s4 : SState := ⟨env2, w0WitnessMem, w0WrongStoreProg, .u32, .seq Cw Dr, .stop⟩
  let s5 : SState := ⟨env2, w0WitnessMem, w0WrongStoreProg, .u32, Cw, .seq Dr .stop⟩
  let s6 : SState := ⟨env2, mWS, w0WrongStoreProg, .u32, Dr, .stop⟩
  have h1 : SStep s0 (.step s1) := SStep.seqStep
  have h2 : SStep s1 (.step s2) :=
    SStep.declOk (v := .int 5) (v' := .int 5) heA hcast5 SResume.seq
  have h3 : SStep s2 (.step s3) := SStep.seqStep
  have h4 : SStep s3 (.step s4) :=
    SStep.declOk (v := .int 8) (v' := .int 8) heB hcast8 SResume.seq
  have h5 : SStep s4 (.step s5) := SStep.seqStep
  have h6 : SStep s5 (.step s6) :=
    SStep.assignHeap (e := .var "y" .u32) (v := .int 8) (m' := mWS) heC hsC SResume.seq
  have heCret : Sealean.C.Source.evalExpr env2 mWS (.var "y" .u32) = .ok (.int 8) := by
    simp [Sealean.C.Source.evalExpr, hEnvY]
  have h7 : SStep s6 (.ret (.int 8) mWS) :=
    SStep.retSome (e := .var "y" .u32) (v := .int 8) (v' := .int 8)
      heCret hcast8 (SResumeRet.stop (.int 8))
  have hrun : SRunN s0 7 (.ret (.int 8) mWS) :=
    SRunN.step h1 (SRunN.step h2 (SRunN.step h3 (SRunN.step h4
      (SRunN.step h5 (SRunN.step h6 (SRunN.ret h7))))))
  apply SHaltsTo.ret
  simpa [s0, env0, A, B, Cw, Dr, mWS, w0WrongStoreFunc, w0WrongStoreBody, Sealean.C.Source.initState]
    using hrun

private theorem w0_wrongStore_final_wordAt :
    wordAt (w0_storedU32 w0WitnessMem w0WitnessBlock 1 4 8) w0PlacementWitness.word = some 5 := by
  rfl

private theorem w0_invalidAccess_trace :
    SHaltsTo (Sealean.C.Source.initState w0InvalidAccessFunc w0InvalidAccessProg w0InvalidArgs w0InvalidMem)
      (.fault .outOfBounds) := by
  let env0 : Env := Sealean.C.Source.bindParams w0InvalidAccessFunc.params w0InvalidArgs
  have hEnvWord : env0 "word" = some (.ptr 1 0) := by
    dsimp [env0]
    simp [w0InvalidAccessFunc, Sealean.C.Source.bindParams, w0InvalidArgs]
  have heval : Sealean.C.Source.evalExpr env0 w0InvalidMem
      (.index (.var "word" (.ptr .u32)) (.num 1 .int) .u32) = .error .outOfBounds := by
    have ha : Sealean.C.Source.evalExpr env0 w0InvalidMem (.var "word" (.ptr .u32)) = .ok (.ptr 1 0) := by
      simp [Sealean.C.Source.evalExpr, hEnvWord]
    have hi : Sealean.C.Source.evalExpr env0 w0InvalidMem (.num 1 .int) = .ok (.int 1) := rfl
    rw [Sealean.C.Source.Fragment.frag_evalExpr_index ha hi]
    have hcoeff : (SExpr.num 1 STy.int).ty.target.interpret 1 *
        (Ty.sizeOf (STy.u32).target : Int) = 4 := by
      change Ty.interpret (STy.int).target 1 * (Ty.sizeOf (STy.u32).target : Int) = 4
      decide
    have hptr : w0InvalidMem.ptrAdd (.ptr 1 0)
        ((SExpr.num 1 STy.int).ty.target.interpret 1 *
          (Ty.sizeOf (STy.u32).target : Int)) = .ok (.ptr 1 4) := by
      rw [hcoeff]
      unfold Mem.ptrAdd
      simp [w0InvalidMem]
    rw [hptr]
    simp only [w0_chunk_u32]
    rfl
  let s0 : SState := ⟨env0, w0InvalidMem, w0InvalidAccessProg, .u32, w0InvalidAccessBody, .stop⟩
  let s1 : SState := ⟨env0, w0InvalidMem, w0InvalidAccessProg, .u32,
    .decl "x" .u32 (.index (.var "word" (.ptr .u32)) (.num 1 .int) .u32),
    .seq (.ret (some (.var "x" .u32))) .stop⟩
  have h1 : SStep s0 (.step s1) := SStep.seqStep
  have h2 : SStep s1 (.fault .outOfBounds) := SStep.declFault heval
  have hrun : SRunN s0 2 (.fault .outOfBounds) := SRunN.step h1 (SRunN.fault h2)
  apply SHaltsTo.fault
  simpa [s0, env0, Sealean.C.Source.initState, w0InvalidAccessFunc, w0InvalidAccessBody] using hrun

theorem w0_halts (D : W0Placement) (args : List Val) (m : Mem) (hpre : (w0Contract D).pre args m) : ∃ (v : Val) (m' : Mem), SHaltsTo (initState w0Func w0Prog args m) (.ret v m') ∧ (w0Contract D).post args m v m' ∧ WithinFootprint m m' D.word.footprint := by
  obtain ⟨wb, wo, sb, so, n, hargsEq, hD, hvalid, hwb, hwo, hsb, hso,
    hn0, hn1, hwx⟩ := w0_pre_decomp hpre
  subst wb; subst wo; subst sb; subst so
  obtain ⟨blk, hblk, hbound, hal, hw⟩ := w0_placement_word_data hD hvalid
  rcases hwx with ⟨x, hwx⟩
  obtain ⟨hload0, hx0, hxlt⟩ := w0_wordAt_data (r := D.word) hwx
  have hn32 : n < (2 : Int) ^ 32 := by omega
  let z : Int := Val.normalize 32 ((x : Int) + n)
  let yVal : Val := .int z
  let m1 : Mem := w0_storedU32 m blk D.word.block D.word.off z
  have hz0 : 0 ≤ z := w0_normalize32_nonneg _
  have hzlt : z < (2 : Int) ^ 32 := w0_normalize32_lt _
  let env0 : Env := Sealean.C.Source.bindParams w0Func.params args
  let env1 : Env := Env.update env0 "x" (.int (x : Int))
  let env2 : Env := Env.update env1 "y" yVal
  let A : SStmt := .decl "x" .u32 (.index (.var "word" (.ptr .u32)) (.num 0 .int) .u32)
  let B : SStmt := .decl "y" .u32 (.arith .add (.var "x" .u32) (.var "n" .u32) .u32)
  let C : SStmt := .assign (.index (.var "word" (.ptr .u32)) (.num 0 .int) .u32) (.var "y" .u32)
  let Dr : SStmt := .ret (some (.var "y" .u32))
  have hEnvWord : env0 "word" = some (.ptr D.word.block D.word.off) := by
    dsimp [env0]
    simp [w0Func, Sealean.C.Source.bindParams, hargsEq]
  have hEnvSent : env0 "sentinel" = some (.ptr D.sentinel.block D.sentinel.off) := by
    dsimp [env0]
    simp [w0Func, Sealean.C.Source.bindParams, hargsEq]
  have hEnvN : env0 "n" = some (.int n) := by
    dsimp [env0]
    simp [w0Func, Sealean.C.Source.bindParams, hargsEq]
  have hcastX : castVal .u32 .u32 (.int (x : Int)) = .ok (.int (x : Int)) :=
    w0_castVal_u32_u32 hx0 hxlt
  have hcastN : castVal .u32 .u32 (.int n) = .ok (.int n) :=
    w0_castVal_u32_u32 hn0 hn32
  have hcastY : castVal .u32 .u32 yVal = .ok yVal := by
    dsimp [yVal]
    exact w0_castVal_u32_u32 hz0 hzlt
  have hWordEval0 : Sealean.C.Source.evalExpr env0 m (.var "word" (.ptr .u32)) =
      .ok (.ptr D.word.block D.word.off) := by
    simp [Sealean.C.Source.evalExpr, hEnvWord]
  have hWordEval2 : Sealean.C.Source.evalExpr env2 m (.var "word" (.ptr .u32)) =
      .ok (.ptr D.word.block D.word.off) := by
    have hw2 : env2 "word" = some (.ptr D.word.block D.word.off) := by
      dsimp [env2, env1]
      simp [Env.update, hEnvWord]
    simp [Sealean.C.Source.evalExpr, hw2]
  have heA : Sealean.C.Source.evalExpr env0 m (.index (.var "word" (.ptr .u32)) (.num 0 .int) .u32) =
      .ok (.int (x : Int)) :=
    w0_evalExpr_index_u32_zero (b := D.word.block) (o := D.word.off) (blk := blk)
      (v := .int (x : Int)) hWordEval0 hblk
      (Nat.le_trans (Nat.le_add_right D.word.off 4) hbound) hload0
  have heB : Sealean.C.Source.evalExpr env1 m (.arith .add (.var "x" .u32) (.var "n" .u32) .u32) =
      .ok yVal := by
    have hx1 : env1 "x" = some (.int (x : Int)) := by
      dsimp [env1]
      simp [Env.update]
    have hn1' : env1 "n" = some (.int n) := by
      dsimp [env1]
      simp [Env.update, hEnvN]
    have hadd := w0_evalExpr_add_u32 (env := env1) (m := m) (x := (x : Int)) (n := n)
      hx1 hn1' hx0 hxlt hn0 hn32
    simpa [yVal, z] using hadd
  have hEnvY : env2 "y" = some yVal := by
    dsimp [env2]
    simp [Env.update]
  have heC : Sealean.C.Source.evalExpr env2 m (.var "y" .u32) = .ok yVal := by
    simp [Sealean.C.Source.evalExpr, hEnvY]
  have haddr : Sealean.C.Source.evalAddr env2 m (.index (.var "word" (.ptr .u32)) (.num 0 .int) .u32) =
      .ok (D.word.block, D.word.off) :=
    w0_evalAddr_index_u32_zero (b := D.word.block) (o := D.word.off) (blk := blk)
      hWordEval2 hblk (Nat.le_trans (Nat.le_add_right D.word.off 4) hbound)
  have hstoreU32 : m.store .u32 D.word.block D.word.off (.int z) = .ok m1 :=
    w0_storeU32_eq hblk hbound hal hw
  have hsC : Sealean.C.Source.storeLValue env2 m
      (.index (.var "word" (.ptr .u32)) (.num 0 .int) .u32) .u32 yVal = .ok m1 := by
    have hstoreEq : m.store .u32 D.word.block D.word.off yVal = .ok m1 := by
      dsimp [yVal]
      exact hstoreU32
    unfold Sealean.C.Source.storeLValue
    simp [SLValue.ty, hcastY, haddr, w0_chunk_u32, hstoreEq]
  have hfp : WithinFootprint m m1 D.word.footprint := by
    have h1 := Compare.mem_store_withinFootprint hstoreU32
    simpa [Region.footprint, hD.1, Chunk.size] using h1
  let s0 : SState := ⟨env0, m, w0Prog, .u32, .seq A (.seq B (.seq C Dr)), .stop⟩
  let s1 : SState := ⟨env0, m, w0Prog, .u32, A, .seq (.seq B (.seq C Dr)) .stop⟩
  let s2 : SState := ⟨env1, m, w0Prog, .u32, .seq B (.seq C Dr), .stop⟩
  let s3 : SState := ⟨env1, m, w0Prog, .u32, B, .seq (.seq C Dr) .stop⟩
  let s4 : SState := ⟨env2, m, w0Prog, .u32, .seq C Dr, .stop⟩
  let s5 : SState := ⟨env2, m, w0Prog, .u32, C, .seq Dr .stop⟩
  let s6 : SState := ⟨env2, m1, w0Prog, .u32, Dr, .stop⟩
  have h1 : SStep s0 (.step s1) := SStep.seqStep
  have h2 : SStep s1 (.step s2) :=
    SStep.declOk (v := .int (x : Int)) (v' := .int (x : Int)) heA hcastX SResume.seq
  have h3 : SStep s2 (.step s3) := SStep.seqStep
  have h4 : SStep s3 (.step s4) :=
    SStep.declOk (v := yVal) (v' := yVal) heB hcastY SResume.seq
  have h5 : SStep s4 (.step s5) := SStep.seqStep
  have h6 : SStep s5 (.step s6) :=
    SStep.assignHeap (e := .var "y" .u32) (v := yVal) (m' := m1) heC hsC SResume.seq
  have heCret : Sealean.C.Source.evalExpr env2 m1 (.var "y" .u32) = .ok yVal := by
    simp [Sealean.C.Source.evalExpr, hEnvY]
  have h7 : SStep s6 (.ret yVal m1) :=
    SStep.retSome (e := .var "y" .u32) (v := yVal) (v' := yVal)
      heCret hcastY (SResumeRet.stop yVal)
  have hrun : SRunN s0 7 (.ret yVal m1) :=
    SRunN.step h1 (SRunN.step h2 (SRunN.step h3 (SRunN.step h4
      (SRunN.step h5 (SRunN.step h6 (SRunN.ret h7))))))
  have hhalts : SHaltsTo (Sealean.C.Source.initState w0Func w0Prog args m) (.ret yVal m1) := by
    apply SHaltsTo.ret
    simpa [s0, env0, A, B, C, Dr, w0Func, w0ExpectedBody, Sealean.C.Source.initState] using hrun
  have hsent : m.cell? D.sentinel.block D.sentinel.off =
      m1.cell? D.sentinel.block D.sentinel.off :=
    hfp.1.1 D.sentinel.block D.sentinel.off (w0_sentinel_notin_word hD)
  have hload1 : m1.load .u32 D.word.block D.word.off = .ok (.int z) := by
    dsimp [m1]
    exact w0_storedU32_load hbound hal hz0 hzlt
  have hwordAt1 : wordAt m1 D.word = some (word32 ((x : Int) + n)) := by
    unfold wordAt
    rw [hload1]
    rfl
  have hpost : (w0Contract D).post args m yVal m1 := by
    unfold w0Contract
    rw [hargsEq]
    dsimp only
    refine ⟨x, hwx, hwordAt1, ?_, hsent⟩
    rfl
  exact ⟨yVal, m1, hhalts, hpost, hfp⟩

theorem w0_verified (D : W0Placement) : Compare.Verified w0Prog "w0" (w0Contract D) := by
  have hfaults : (w0Contract D).faults = [] := rfl
  have hass : (w0Contract D).assumptions = [] := rfl
  refine ⟨hfaults, hass, ?_, ?_⟩
  · intro args m hpre
    obtain ⟨v, m', hhalts, hpost, hfp⟩ := w0_halts D args m hpre
    refine ⟨⟨v, m'⟩, ⟨w0Func, w0_lookup, hhalts⟩, hpost, hfp.1.1, ?_, ?_⟩
    · intro fl hfl
      obtain ⟨f, hf, hfhalts⟩ := hfl
      rw [w0_lookup] at hf
      injection hf with hff
      subst hff
      have heq := SHaltsTo_deterministic hfhalts hhalts
      cases heq
    · intro pair hp
      simp [w0Contract] at hp
  · refine ⟨?_, ?_⟩
    · intro args m hpre r hcr
      obtain ⟨f, hf, hcrHalts⟩ := hcr
      rw [w0_lookup] at hf
      injection hf with hff
      subst hff
      obtain ⟨v, m', hhalts, hpost, hfp⟩ := w0_halts D args m hpre
      have heq := SHaltsTo_deterministic hcrHalts hhalts
      injection heq with hv hm
      rw [hm]
      exact hfp
    · intro args m hpre fl hfl
      obtain ⟨f, hf, hfhalts⟩ := hfl
      rw [w0_lookup] at hf
      injection hf with hff
      subst hff
      obtain ⟨v, m', hhalts, hpost, hfp⟩ := w0_halts D args m hpre
      have heq := SHaltsTo_deterministic hfhalts hhalts
      cases heq

theorem w0_sentinel_preserved (D : W0Placement) {args : List Val} {m : Mem} {v : Val} {m' : Mem} (hpre : (w0Contract D).pre args m) (hret : CReturns w0Prog "w0" args m ⟨v, m'⟩) : m.cell? D.sentinel.block D.sentinel.off = m'.cell? D.sentinel.block D.sentinel.off := by
  have hpre' : (w0Contract D).pre args m := hpre
  unfold w0Contract at hpre
  rcases hpre with ⟨hD, _hv, _hargs⟩
  obtain ⟨f, hf, hhaltsR⟩ := hret
  rw [w0_lookup] at hf
  injection hf with hff
  subst hff
  obtain ⟨v0, m0, hhalts0, hpost0, hfp0⟩ := w0_halts D args m hpre'
  have heq := SHaltsTo_deterministic hhaltsR hhalts0
  injection heq with hv hm
  have hm' : m' = m0 := by simpa using hm
  rw [hm']
  exact hfp0.1.1 D.sentinel.block D.sentinel.off (w0_sentinel_notin_word hD)

theorem w0_frame_preserved (D : W0Placement) {args : List Val} {m : Mem} {v : Val} {m' : Mem} (hpre : (w0Contract D).pre args m) (hret : CReturns w0Prog "w0" args m ⟨v, m'⟩) : ∀ (l : Loc), l ∉ D.word.footprint → m.cell? l.block l.off = m'.cell? l.block l.off := by
  intro l hl
  obtain ⟨f, hf, hhaltsR⟩ := hret
  rw [w0_lookup] at hf
  injection hf with hff
  subst hff
  obtain ⟨v0, m0, hhalts0, hpost0, hfp0⟩ := w0_halts D args m hpre
  have heq := SHaltsTo_deterministic hhaltsR hhalts0
  injection heq with hv hm
  have hm' : m' = m0 := by simpa using hm
  rw [hm']
  cases l with
  | mk b o => exact hfp0.1.1 b o hl

theorem w0_nonvacuity :
    (w0Contract w0PlacementWitness).pre w0WitnessArgs w0WitnessMem ∧
    ∃ (v : Val) (m' : Mem),
      CReturns w0Prog "w0" w0WitnessArgs w0WitnessMem ⟨v, m'⟩ ∧
      v = .int 8 ∧
      (w0Contract w0PlacementWitness).post w0WitnessArgs w0WitnessMem v m' ∧
      m'.cell? w0PlacementWitness.sentinel.block
           w0PlacementWitness.sentinel.off = some (.byte (99 : UInt8)) := by
  refine ⟨w0Witness_pre, ?_⟩
  obtain ⟨v, m', hhalts, hpost, hfp⟩ :=
    w0_halts w0PlacementWitness w0WitnessArgs w0WitnessMem w0Witness_pre
  have hcr : CReturns w0Prog "w0" w0WitnessArgs w0WitnessMem ⟨v, m'⟩ :=
    ⟨w0Func, w0_lookup, hhalts⟩
  have hpostAll : (w0Contract w0PlacementWitness).post w0WitnessArgs w0WitnessMem v m' := hpost
  unfold w0Contract at hpost
  dsimp [w0WitnessArgs] at hpost
  rcases hpost with ⟨x, hwx, hwx', hv, hsent⟩
  have hx5 : x = 5 := by
    rw [w0Witness_wordAt] at hwx
    exact (Option.some.inj hwx).symm
  subst x
  refine ⟨v, m', hcr, ?_, hpostAll, ?_⟩
  · rw [hv]
    exact w0_word32Val_five_add_three
  · rw [← hsent]
    exact w0Witness_sentinel

theorem w0WrongStore_rejected : ¬ Compare.Verified w0WrongStoreProg "w0" (w0Contract w0PlacementWitness) := by
  intro h
  have hs : (w0Contract w0PlacementWitness).Satisfies [] w0WrongStoreProg "w0" := h.2.2.1
  obtain ⟨r, hcr, hpost, _hagree, _hfault, _hass⟩ :=
    hs w0WitnessArgs w0WitnessMem w0Witness_pre
  obtain ⟨f, hf, hhalts⟩ := hcr
  rw [w0_wrongStore_lookup] at hf
  injection hf with hff
  subst hff
  have heq := SHaltsTo_deterministic hhalts w0_wrongStore_trace
  injection heq with hv hm
  rw [hm] at hpost
  unfold w0Contract at hpost
  dsimp [w0WitnessArgs] at hpost
  rcases hpost with ⟨x, hwx, hwx', _hv, _hsent⟩
  have hx5 : x = 5 := by
    rw [w0Witness_wordAt] at hwx
    exact (Option.some.inj hwx).symm
  subst x
  rw [w0_wrongStore_final_wordAt] at hwx'
  have hcontra : (5 : Nat) = word32 (((5 : Nat) : Int) + 3) := by
    injection hwx'
  rw [w0_word32_five_add_three] at hcontra
  exact absurd hcontra (by decide)

theorem w0InvalidAccess_faults : SHaltsTo (initState w0InvalidAccessFunc w0InvalidAccessProg w0InvalidArgs w0InvalidMem) (.fault .outOfBounds) ∧ CFaults w0InvalidAccessProg "w0" w0InvalidArgs w0InvalidMem .outOfBounds ∧ Compare.faultName .outOfBounds = "Fault.outOfBounds" := by
  refine ⟨w0_invalidAccess_trace,
    ⟨w0InvalidAccessFunc, w0_invalidAccess_lookup, w0_invalidAccess_trace⟩, ?_⟩
  rfl

theorem w0InvalidAccess_rejected : ¬ Compare.Verified w0InvalidAccessProg "w0" (w0Contract w0InvalidD) := by
  exact not_verified_of_fault (c := w0Contract w0InvalidD) w0Invalid_pre
    w0InvalidAccess_faults.2.1

theorem w0WrongStore_pre :
    (w0Contract w0PlacementWitness).pre w0WitnessArgs w0WitnessMem := w0Witness_pre

theorem w0InvalidAccess_pre :
    (w0Contract w0InvalidD).pre w0InvalidArgs w0InvalidMem := w0Invalid_pre

theorem w0InvalidAccess_fault_covered :
    (Compare.faultCoverage .outOfBounds).Valid Compare.allCorpusRowIds = true ∧
    (Compare.faultCoverage .outOfBounds).rows = ["fault-oob"] := ⟨Compare.faultCoverage_valid .outOfBounds, rfl⟩

end Compare.CTT
