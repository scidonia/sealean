import Compare.Iris.Fifo.Abstract
import Compare.Iris.Fifo.Shift
import Compare.Iris.Rel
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

/-! ## Client signature, witness memory and client specification -/

def w2ClientSig : List STy × STy :=
  (w2ClientParams.map (·.2), STy.u32)

private def w2ClientWordBytes (x : Nat) : List MemVal :=
  Chunk.encode .u32 (.int (x : Int))

private def w2ClientSlotsAlloc (q : List Nat) : Alloc :=
  { size := 12
    data := fun j =>
      (w2ClientWordBytes (q.getD (j / 4) 0)).getD (j % 4) .undef
    writable := fun _ => true }

private def w2ClientCtrlAlloc (q : List Nat) : Alloc :=
  { size := 8
    data := fun j =>
      if j < 4 then (w2ClientWordBytes 0).getD j .undef
      else (w2ClientWordBytes q.length).getD (j - 4) .undef
    writable := fun _ => true }

private def w2ClientZeroAlloc (size : Nat) : Alloc :=
  { size := size
    data := fun j => (w2ClientWordBytes 0).getD (j % 4) .undef
    writable := fun _ => true }

def w2ClientWitnessMem (srcQ dstQ : List Nat) : Mem :=
  { blocks := fun b =>
      if b = 1 then some (w2ClientSlotsAlloc srcQ)
      else if b = 2 then some (w2ClientCtrlAlloc srcQ)
      else if b = 3 then some (w2ClientSlotsAlloc dstQ)
      else if b = 4 then some (w2ClientCtrlAlloc dstQ)
      else if b = 5 then some (w2ClientZeroAlloc 4)
      else none
    next := 6 }

private def w2ClientEncList (n : Nat) (x : Int) : List MemVal :=
  (List.range n).map fun i =>
    MemVal.byte (UInt8.ofNat ((x / ((256 : Int) ^ i)) % 256).toNat)

def w2ShiftClientSpec (D : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ0 dstQ0 : List Nat) : ClientSpec :=
  let I := w2Shift_fifo_client_interface
  let q := fifoTransfer srcCap dstCap n srcQ0 dstQ0
  { pre := fifoClientInput I I D D srcCap dstCap n srcQ0 dstQ0
    post := fifoClientOutput I I D D srcCap dstCap n srcQ0 dstQ0
    invariant := fun m m' =>
      shiftFifoRep D.srcPlacement srcCap q.2.1 m ∧
      shiftFifoRep D.dstPlacement dstCap q.2.2 m ∧
      shiftFifoRep D.srcPlacement srcCap q.2.1 m' ∧
      shiftFifoRep D.dstPlacement dstCap q.2.2 m'
    rank := fun _ _ => 0
    failure := fun r t => r.v = t.v }

/-! ## Client entry lookup, AST identity and call-site checks -/

theorem w2Shift_fifo_transfer_lookup : w2ShiftProg.lookup "fifo_transfer" = some w2ClientFunc := by
  rfl

theorem w2Ring_fifo_transfer_lookup : w2RingProg.lookup "fifo_transfer" = some w2ClientFunc := by
  rfl

theorem w2_client_function_identical :
    w2ShiftProg.lookup "fifo_transfer" = w2RingProg.lookup "fifo_transfer" := by
  rw [w2Shift_fifo_transfer_lookup, w2Ring_fifo_transfer_lookup]

theorem w2_client_ast_identity_check :
    bodyOf w2ShiftProg "fifo_transfer" = w2ClientExpectedBody ∧
    bodyOf w2RingProg "fifo_transfer" = w2ClientExpectedBody ∧
    bodyOf w2ShiftProg "fifo_transfer" = bodyOf w2RingProg "fifo_transfer" ∧
    w2ShiftProg.lookup "fifo_transfer" = some w2ClientFunc ∧
    w2RingProg.lookup "fifo_transfer" = some w2ClientFunc ∧
    lookupSig? w2ShiftProg "fifo_transfer" = some w2ClientSig ∧
    lookupSig? w2RingProg "fifo_transfer" = some w2ClientSig := by
  refine ⟨w2_client_body_shift, w2_client_body_ring, w2_client_ast_identical,
    w2Shift_fifo_transfer_lookup, w2Ring_fifo_transfer_lookup, ?_, ?_⟩
  · simp only [lookupSig?, w2Shift_fifo_transfer_lookup, Option.map_some,
      w2ClientFunc, w2ClientSig]
  · simp only [lookupSig?, w2Ring_fifo_transfer_lookup, Option.map_some,
      w2ClientFunc, w2ClientSig]

theorem w2_client_call_sites_shared :
    (bodyOf w2ShiftProg "fifo_transfer").callSites =
      [("fifo_size", 1), ("fifo_pop", 4), ("fifo_push", 4)] ∧
    (bodyOf w2RingProg "fifo_transfer").callSites =
      [("fifo_size", 1), ("fifo_pop", 4), ("fifo_push", 4)] := by
  exact ⟨w2Shift_census.1, w2Ring_census.1⟩

/-! ## Shift/Shift linked client membership, run, invariant/rank/failure and branch controls -/

theorem w2_shift_shift_linked
    (D : W2ClientPlacement) (srcCap dstCap n : Nat) (srcQ0 dstQ0 : List Nat)
    (m : Mem) (F : Footprint)
    (hD : D.WellFormed srcCap dstCap) (hn : n < 2 ^ 32)
    (hsrc : shiftFifoRep D.srcPlacement srcCap srcQ0 m)
    (hdst : shiftFifoRep D.dstPlacement dstCap dstQ0 m)
    (hF : ∀ l, l ∈ F → l ∉ D.toPlacement.writeFootprint) :
    let r := fifoTransfer srcCap dstCap n srcQ0 dstQ0;
    ∃ res : SourceResult,
      Compare.Run w2ShiftProg "fifo_transfer" (w2TransferArgs D srcCap dstCap n) m res ∧
      res.v = .int (r.1 : Int) ∧
      shiftFifoRep D.srcPlacement srcCap r.2.1 res.mem ∧
      shiftFifoRep D.dstPlacement dstCap r.2.2 res.mem ∧
      WithinFootprint m res.mem (D.toPlacement.writeFootprint.union F) ∧
      ∀ l, l ∈ F → m.cell? l.block l.off = res.mem.cell? l.block l.off := by
  exact fifo_transfer_run w2ShiftProg w2ClientFunc
    w2Shift_fifo_transfer_lookup rfl rfl rfl
    w2Shift_fifo_client_interface D srcCap dstCap n srcQ0 dstQ0 m F
    hD hn hsrc hdst hF

theorem w2_shift_shift_refines
    (D : W2ClientPlacement) (srcCap dstCap n : Nat) (srcQ0 dstQ0 : List Nat) :
    Refines w2ShiftProg w2ShiftProg "fifo_transfer" "fifo_transfer"
      (fifoClientInput w2Shift_fifo_client_interface w2Shift_fifo_client_interface
        D D srcCap dstCap n srcQ0 dstQ0)
      (fifoClientOutput w2Shift_fifo_client_interface w2Shift_fifo_client_interface
        D D srcCap dstCap n srcQ0 dstQ0) := by
  exact fifo_transfer_member (L := w2ShiftProg) (R := w2ShiftProg)
    w2Shift_fifo_transfer_lookup rfl rfl rfl
    w2Shift_fifo_transfer_lookup rfl rfl rfl
    w2Shift_fifo_client_interface w2Shift_fifo_client_interface
    D D srcCap dstCap n srcQ0 dstQ0

theorem w2_shift_shift_client_compatibility
    (D : W2ClientPlacement) (srcCap dstCap n : Nat) (srcQ0 dstQ0 : List Nat) :
    ∀ a m b m', (w2ShiftClientSpec D srcCap dstCap n srcQ0 dstQ0).pre a m b m' →
      ∃ r t, Compare.Run w2ShiftProg "fifo_transfer" a m r ∧
        Compare.Run w2ShiftProg "fifo_transfer" b m' t ∧
        (w2ShiftClientSpec D srcCap dstCap n srcQ0 dstQ0).post a m b m' r t ∧
        (w2ShiftClientSpec D srcCap dstCap n srcQ0 dstQ0).invariant r.mem t.mem ∧
        (w2ShiftClientSpec D srcCap dstCap n srcQ0 dstQ0).rank r.mem t.mem = 0 ∧
        (w2ShiftClientSpec D srcCap dstCap n srcQ0 dstQ0).failure r t := by
  refine fifo_transfer_client_compat (L := w2ShiftProg) (R := w2ShiftProg)
    w2Shift_fifo_transfer_lookup rfl rfl rfl
    w2Shift_fifo_transfer_lookup rfl rfl rfl
    w2Shift_fifo_client_interface w2Shift_fifo_client_interface
    D D srcCap dstCap n srcQ0 dstQ0
    (w2ShiftClientSpec D srcCap dstCap n srcQ0 dstQ0) ?_ ?_ ?_ ?_ ?_
  · intro a m b m' hpre
    simpa [w2ShiftClientSpec] using hpre
  · intro a m b m' r t hpost
    simpa [w2ShiftClientSpec] using hpost
  · intro a m b m' r t hpost
    have hpost' : fifoClientOutput w2Shift_fifo_client_interface
        w2Shift_fifo_client_interface D D srcCap dstCap n srcQ0 dstQ0 a m b m' r t := by
      simpa [w2ShiftClientSpec] using hpost
    dsimp only [fifoClientOutput] at hpost'
    rcases hpost' with ⟨_, _, _, _, hsrcr, hdstr, hsrct, hdstt, _, _⟩
    exact ⟨hsrcr, hdstr, hsrct, hdstt⟩
  · intro a m b m' r t _hpost
    rfl
  · intro a m b m' r t hpost
    have hpost' : fifoClientOutput w2Shift_fifo_client_interface
        w2Shift_fifo_client_interface D D srcCap dstCap n srcQ0 dstQ0 a m b m' r t := by
      simpa [w2ShiftClientSpec] using hpost
    dsimp only [fifoClientOutput] at hpost'
    rcases hpost' with ⟨_, _, hrv, htv, _, _, _, _, _, _⟩
    exact hrv.trans htv.symm

theorem w2Shift_client_push_status_zero
    (D : W2ClientPlacement) (dstCap : Nat) (q : List Nat) (m : Mem)
    (env : Env) (retTy : STy) (rest : SStmt) (k : SCont) (w : Nat)
    (hrep : shiftFifoRep D.dstPlacement dstCap q m)
    (hlt : q.length < dstCap)
    (hslots : env "dst_slots" = some (.ptr D.dstSlots.block D.dstSlots.off))
    (hctrl : env "dst_ctrl" = some (.ptr D.dstCtrl.block D.dstCtrl.off))
    (hcap : env "dst_cap" = some (.int (dstCap : Int)))
    (htmp : env "tmp" = some (.ptr D.tmp.block D.tmp.off))
    (hword : wordAt m D.tmp = some w) (hw : w < 2 ^ 32) :
    ∃ m' : Mem,
      FifoCallResult w2ShiftProg "fifo_push"
        [SExpr.var "dst_slots" (STy.ptr STy.u32),
         SExpr.var "dst_ctrl" (STy.ptr STy.u32),
         SExpr.var "dst_cap" STy.u32,
         SExpr.index (SExpr.var "tmp" (STy.ptr STy.u32))
           (SExpr.num 0 STy.int) STy.u32]
        "st" env m retTy rest k (.int 0) m' ∧
      shiftFifoRep D.dstPlacement dstCap (q ++ [w]) m' ∧
      WithinFootprint m m' (w2DataFootprint D.dstPlacement) := by
  exact w2Shift_fifo_push_call_ok D.dstPlacement dstCap q m env retTy rest k w
    hrep hslots hctrl hcap htmp hlt hword hw

private theorem w2PopEffect_ret_cases {R : FifoRep} {D : W2Placement}
    {cap : Nat} {m : Mem} {v : Val} {m' : Mem}
    (h : w2PopEffect R D cap m v m') :
    (cap = 0 ∧ v = .int 3) ∨ (cap ≠ 0 ∧ (v = .int 0 ∨ v = .int 2)) := by
  unfold w2PopEffect at h
  rcases h with ⟨_, _, _, hcases⟩
  rcases hcases with ⟨h0, hv, _⟩ | ⟨hcap, q, _hrep, hmatch⟩
  · exact Or.inl ⟨h0, hv⟩
  · refine Or.inr ⟨hcap, ?_⟩
    split at hmatch
    · exact Or.inl hmatch.1
    · exact False.elim hmatch
    · exact Or.inr hmatch.1
    · exact False.elim hmatch
    · exact False.elim hmatch

private theorem w2PushEffect_ret_cases {R : FifoRep} {D : W2Placement}
    {cap val : Nat} {m : Mem} {v : Val} {m' : Mem}
    (h : w2PushEffect R D cap val m v m') :
    (cap = 0 ∧ v = .int 3) ∨ (cap ≠ 0 ∧ (v = .int 0 ∨ v = .int 1)) := by
  unfold w2PushEffect at h
  rcases h with ⟨_, _, _, _, _, hcases⟩
  rcases hcases with ⟨h0, hv, _⟩ | ⟨hcap, q, _hrep, htail⟩
  · exact Or.inl ⟨h0, hv⟩
  · dsimp only at htail
    rcases htail with ⟨hret, _, _, _⟩
    refine Or.inr ⟨hcap, ?_⟩
    by_cases hlt : q.length < cap
    · left
      rw [hret]
      have hfifo : fifoPush cap q val = (.ok, q ++ [val]) := by
        unfold fifoPush
        rw [ite_eq_right hcap, ite_eq_left hlt]
      rw [hfifo]
      rfl
    · right
      rw [hret]
      have hfifo : fifoPush cap q val = (.full, q) := by
        unfold fifoPush
        rw [ite_eq_right hcap, ite_eq_right hlt]
      rw [hfifo]
      rfl

theorem w2Shift_client_badCapacity_unreachable
    (D : W2ClientPlacement) (srcCap dstCap : Nat)
    (hD : D.WellFormed srcCap dstCap) :
    srcCap ≠ 0 ∧ dstCap ≠ 0 ∧
    (∀ (q : List Nat) (m : Mem),
      shiftFifoRep D.srcPlacement srcCap q m →
        ∀ (v : Val) (m' : Mem),
          w2PopEffect w2ShiftFifoRep D.srcPlacement srcCap m v m' →
            v ≠ .int 3) ∧
    (∀ (q : List Nat) (val : Nat) (m : Mem),
      shiftFifoRep D.dstPlacement dstCap q m →
        ∀ (v : Val) (m' : Mem),
          w2PushEffect w2ShiftFifoRep D.dstPlacement dstCap val m v m' →
            v ≠ .int 3) := by
  rcases hD with ⟨hs0, _, hd0, _⟩
  have hsn : srcCap ≠ 0 := Nat.ne_of_gt hs0
  have hdn : dstCap ≠ 0 := Nat.ne_of_gt hd0
  refine ⟨hsn, hdn, ?_, ?_⟩
  · intro q m _hrep v m' hpop hv3
    rcases w2PopEffect_ret_cases hpop with ⟨h0, _⟩ | ⟨_, hv | hv⟩
    · exact hsn h0
    · rw [hv] at hv3
      exact absurd hv3 (by decide)
    · rw [hv] at hv3
      exact absurd hv3 (by decide)
  · intro q val m _hrep v m' hpush hv3
    rcases w2PushEffect_ret_cases hpush with ⟨h0, _⟩ | ⟨_, hv | hv⟩
    · exact hdn h0
    · rw [hv] at hv3
      exact absurd hv3 (by decide)
    · rw [hv] at hv3
      exact absurd hv3 (by decide)

/-! ## Concrete client witnesses and failure controls -/

private theorem w2Client_pow32_cast :
    ((2 : Int) ^ 32) = ((2 ^ 32 : Nat) : Int) := by decide

private theorem w2Client_int_toNat_ofNat (a : Nat) : ((a : Int)).toNat = a := by
  have h := Int.toNat_of_nonneg (Int.natCast_nonneg a)
  exact_mod_cast h

private theorem w2Client_normalize32_eq_of_range {x : Int} (h0 : 0 ≤ x)
    (hlt : x < (2 : Int) ^ 32) : Sealean.Val.normalize 32 x = x :=
  Int.emod_eq_of_lt h0 hlt



private theorem w2Client_byte_val (x : Int) :
    ((UInt8.ofNat ((x % 256).toNat)).toNat : Int) = x % 256 := by
  rw [UInt8.toNat_ofNat']
  have hm : (x % 256).toNat % 256 = (x % 256).toNat := by
    apply Nat.mod_eq_of_lt
    have h1 : 0 ≤ x % 256 := Int.emod_nonneg x (by decide)
    have h2 : x % 256 < 256 := Int.emod_lt_of_pos x (by decide)
    omega
  rw [hm, Int.toNat_of_nonneg (Int.emod_nonneg x (by decide))]

private theorem w2Client_dec_enc_aux (n : Nat) {x : Int} (h0 : 0 ≤ x)
    (hlt : x < (256 : Int) ^ n) :
    Chunk.decodeBytes (w2ClientEncList n x) = some x := by
  induction n generalizing x with
  | zero =>
      simp [w2ClientEncList, Chunk.decodeBytes] at hlt ⊢
      omega
  | succ n ih =>
      have hpow : (256 : Int) ^ (n + 1) = (256 : Int) ^ n * 256 :=
        Int.pow_succ 256 n
      have hx0 : 0 ≤ x / 256 := Int.ediv_nonneg h0 (by decide)
      have hxlt : x / 256 < (256 : Int) ^ n := by
        by_cases hlt' : x / 256 < (256 : Int) ^ n
        · exact hlt'
        · exfalso
          have hge' : (256 : Int) ^ n ≤ x / 256 := by omega
          have hmul := Int.mul_le_mul_of_nonneg_right hge'
            (show (0 : Int) ≤ 256 by decide)
          have hle : 256 * (x / 256) ≤ x :=
            Int.mul_ediv_self_le (x := x) (by decide : (256 : Int) ≠ 0)
          rw [hpow] at hlt
          rw [Int.mul_comm] at hmul
          omega
      have htail : List.map
            (fun i => MemVal.byte
              (UInt8.ofNat ((x / ((256 : Int) ^ i)) % 256).toNat))
            (List.map Nat.succ (List.range n)) = w2ClientEncList n (x / 256) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro j _
        simp only [Function.comp]
        congr 1
        rw [Int.pow_succ]
        rw [Int.ediv_ediv_of_nonneg (by decide : (0 : Int) ≤ 256)]
        congr 1
        rw [Int.mul_comm]
      rw [w2ClientEncList, List.range_succ_eq_map, List.map_cons, htail]
      simp only [Chunk.decodeBytes]
      rw [ih hx0 hxlt]
      simp only [Option.map_some]
      have hb : ((UInt8.ofNat ((x / ((256 : Int) ^ 0)) % 256).toNat).toNat : Int) =
          x % 256 := by
        simpa using w2Client_byte_val x
      rw [hb]
      rw [Int.emod_add_mul_ediv]

private theorem w2Client_decode_encode_u32 (z : Int) (h0 : 0 ≤ z)
    (h1 : z < (2 : Int) ^ 32) :
    Chunk.decode .u32 (Chunk.encode .u32 (.int z)) = .int z := by
  have h : Chunk.decodeBytes (w2ClientEncList 4 z) = some z := by
    have := w2Client_dec_enc_aux 4 (x := z) h0 (by
      have hpow : ((2 : Int) ^ 32) = (256 : Int) ^ 4 := by decide
      rw [← hpow]
      exact h1)
    simpa [w2ClientEncList, Chunk.encodeInt] using this
  have henc : Chunk.encode .u32 (.int z) = w2ClientEncList 4 z := by
    simp [Chunk.encode, Chunk.encodeInt, Chunk.size, w2ClientEncList]
  rw [henc]
  simp [Chunk.decode, h, Chunk.interpret, Chunk.signed, Sealean.Val.normalize,
    Chunk.size]
  exact w2Client_normalize32_eq_of_range h0 h1

private theorem w2Client_range_map_getD {α : Type} (l : List α) (d : α) :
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

private theorem w2Client_load_u32_of_block {m : Mem} {blk : Alloc}
    {b : Block} {o : Offset} {z : Int}
    (hblk : m.blocks b = some blk)
    (hbound : o + 4 ≤ blk.size) (hal : o % 4 = 0)
    (hdata : ∀ i, i < 4 → blk.data (o + i) =
      (Chunk.encode .u32 (.int z)).getD i .undef)
    (h0 : 0 ≤ z) (hlt : z < (2 : Int) ^ 32) :
    m.load .u32 b o = .ok (.int z) := by
  have henclen : (Chunk.encode .u32 (.int z)).length = 4 := by
    simp [Chunk.encode, Chunk.encodeInt, Chunk.size]
  have hany : (Chunk.encode .u32 (.int z)).any (fun c => c == MemVal.undef) = false := by
    have he : Chunk.encode .u32 (.int z) = w2ClientEncList 4 z := by
      simp [Chunk.encode, Chunk.encodeInt, Chunk.size, w2ClientEncList]
    rw [he]
    simp [w2ClientEncList, memval_byte_beq_undef]
  have hcells : (List.range (Chunk.size .u32)).map (fun i => blk.data (o + i)) =
      Chunk.encode .u32 (.int z) := by
    have hmap : (List.range (Chunk.size .u32)).map (fun i => blk.data (o + i)) =
        (List.range 4).map (fun i => (Chunk.encode .u32 (.int z)).getD i .undef) := by
      apply List.map_congr_left
      intro i hi
      have hi4 : i < 4 := by simpa [Chunk.size] using hi
      exact hdata i hi4
    rw [hmap, ← henclen]
    exact w2Client_range_map_getD _ _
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
  exact congrArg Except.ok (w2Client_decode_encode_u32 z h0 hlt)

private theorem w2Client_load_ctrl_head (m : Mem) (q : List Nat) (b : Block)
    (hblk : m.blocks b = some (w2ClientCtrlAlloc q)) :
    m.load .u32 b 0 = .ok (.int 0) := by
  have hdata : ∀ i, i < 4 → (w2ClientCtrlAlloc q).data (0 + i) =
      (Chunk.encode .u32 (.int (0 : Int))).getD i .undef := by
    intro i hi
    have hic : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hic with rfl | rfl | rfl | rfl <;>
      simp [w2ClientCtrlAlloc, w2ClientWordBytes]
  exact w2Client_load_u32_of_block (o := 0) hblk
    (by simp [w2ClientCtrlAlloc]) (by decide)
    hdata (by decide) (by decide)

private theorem w2Client_load_ctrl_count (m : Mem) (q : List Nat) (b : Block)
    (hblk : m.blocks b = some (w2ClientCtrlAlloc q))
    (hq : q.length < 2 ^ 32) :
    m.load .u32 b 4 = .ok (.int (q.length : Int)) := by
  have hdata : ∀ i, i < 4 → (w2ClientCtrlAlloc q).data (4 + i) =
      (Chunk.encode .u32 (.int (q.length : Int))).getD i .undef := by
    intro i hi
    have hic : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hic with rfl | rfl | rfl | rfl <;>
      simp [w2ClientCtrlAlloc, w2ClientWordBytes]
  have hlt : (q.length : Int) < (2 : Int) ^ 32 := by
    rw [w2Client_pow32_cast]
    exact_mod_cast hq
  exact w2Client_load_u32_of_block (o := 4) hblk
    (by simp [w2ClientCtrlAlloc]) (by decide)
    hdata (Int.natCast_nonneg _) hlt

private theorem w2Client_load_slots_word (m : Mem) (q : List Nat) (b : Block)
    (j : Nat) (hblk : m.blocks b = some (w2ClientSlotsAlloc q))
    (hj : j < 3) (hbound : q.getD j 0 < 2 ^ 32) :
    m.load .u32 b (4 * j) = .ok (.int ((q.getD j 0 : Nat) : Int)) := by
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have hlt : ((q.getD j 0 : Nat) : Int) < (2 : Int) ^ 32 := by
    rw [w2Client_pow32_cast]
    exact_mod_cast hbound
  rcases hjc with rfl | rfl | rfl
  · have hdata : ∀ i, i < 4 → (w2ClientSlotsAlloc q).data (4 * 0 + i) =
        (Chunk.encode .u32 (.int ((q.getD 0 0 : Nat) : Int))).getD i .undef := by
      intro i hi
      have hic : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hic with rfl | rfl | rfl | rfl <;>
        simp [w2ClientSlotsAlloc, w2ClientWordBytes]
    exact w2Client_load_u32_of_block (o := 4 * 0) hblk
      (by simp [w2ClientSlotsAlloc]) (by decide)
      hdata (Int.natCast_nonneg _) hlt
  · have hdata : ∀ i, i < 4 → (w2ClientSlotsAlloc q).data (4 * 1 + i) =
        (Chunk.encode .u32 (.int ((q.getD 1 0 : Nat) : Int))).getD i .undef := by
      intro i hi
      have hic : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hic with rfl | rfl | rfl | rfl <;>
        simp [w2ClientSlotsAlloc, w2ClientWordBytes]
    exact w2Client_load_u32_of_block (o := 4 * 1) hblk
      (by simp [w2ClientSlotsAlloc]) (by decide)
      hdata (Int.natCast_nonneg _) hlt
  · have hdata : ∀ i, i < 4 → (w2ClientSlotsAlloc q).data (4 * 2 + i) =
        (Chunk.encode .u32 (.int ((q.getD 2 0 : Nat) : Int))).getD i .undef := by
      intro i hi
      have hic : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hic with rfl | rfl | rfl | rfl <;>
        simp [w2ClientSlotsAlloc, w2ClientWordBytes]
    exact w2Client_load_u32_of_block (o := 4 * 2) hblk
      (by simp [w2ClientSlotsAlloc]) (by decide)
      hdata (Int.natCast_nonneg _) hlt

private theorem w2Client_wordAt_of_load {m : Mem} {b : Block} {o : Offset} {z : Nat}
    (h : m.load .u32 b o = .ok (.int (z : Int))) :
    w2WordAt m b o = some z := by
  unfold w2WordAt
  rw [h]
  show some ((z : Int)).toNat = some z
  rw [w2Client_int_toNat_ofNat]

private theorem w2Client_getD_eq_get {q : List Nat} {j : Nat}
    (hj : j < q.length) :
    q.getD j 0 = q.get ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  simp [List.get_eq_getElem]

private theorem w2Client_getD_mem {q : List Nat} {j : Nat}
    (hj : j < q.length) : q.getD j 0 ∈ q := by
  rw [w2Client_getD_eq_get hj, List.get_eq_getElem]
  exact List.getElem_mem hj

private theorem w2Client_lt_pow32_of_le3 {n : Nat} (h : n ≤ 3) :
    n < 2 ^ 32 :=
  Nat.lt_of_le_of_lt h (by decide)

private theorem w2Client_regionsDisjoint_three {r₁ r₂ r₃ : Region}
    (h12 : r₁.Disjoint r₂) (h13 : r₁.Disjoint r₃) (h23 : r₂.Disjoint r₃) :
    RegionsDisjoint [r₁, r₂, r₃] := by
  show (∀ s ∈ [r₂, r₃], r₁.Disjoint s) ∧ RegionsDisjoint [r₂, r₃]
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact h12
    · exact h13
  · show (∀ s ∈ [r₃], r₂.Disjoint s) ∧ RegionsDisjoint [r₃]
    refine ⟨?_, ?_⟩
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      subst hs
      exact h23
    · show (∀ s ∈ [], r₃.Disjoint s) ∧ RegionsDisjoint []
      exact ⟨fun _ h => by simp at h, trivial⟩

private theorem w2ClientWitnessMem_valid_src (srcQ dstQ : List Nat) :
    w2ClientPlacementWitness.srcPlacement.toPlacement.Valid
      (w2ClientWitnessMem srcQ dstQ) := by
  rcases w2ClientPlacement_wellFormed_src w2ClientPlacementWitness 3 3
      w2ClientPlacement_witness with
    ⟨_, _, _, _, _, _, _, _, hsc, hst, hct⟩
  refine ⟨w2Client_regionsDisjoint_three hsc hst hct, ?_, ?_, ?_⟩
  · intro r hr
    simp only [W2Placement.toPlacement, W2ClientPlacement.srcPlacement,
      w2ClientPlacementWitness, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · intro r hr
    simp only [W2Placement.toPlacement, W2ClientPlacement.srcPlacement,
      w2ClientPlacementWitness, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    exact ⟨rfl, rfl⟩
  · intro r hr
    simp [W2Placement.toPlacement] at hr

private theorem w2ClientWitnessMem_valid_dst (srcQ dstQ : List Nat) :
    w2ClientPlacementWitness.dstPlacement.toPlacement.Valid
      (w2ClientWitnessMem srcQ dstQ) := by
  rcases w2ClientPlacement_wellFormed_dst w2ClientPlacementWitness 3 3
      w2ClientPlacement_witness with
    ⟨_, _, _, _, _, _, _, _, hsc, hst, hct⟩
  refine ⟨w2Client_regionsDisjoint_three hsc hst hct, ?_, ?_, ?_⟩
  · intro r hr
    simp only [W2Placement.toPlacement, W2ClientPlacement.dstPlacement,
      w2ClientPlacementWitness, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · intro r hr
    simp only [W2Placement.toPlacement, W2ClientPlacement.dstPlacement,
      w2ClientPlacementWitness, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    exact ⟨rfl, rfl⟩
  · intro r hr
    simp [W2Placement.toPlacement] at hr


private theorem w2Client_bounds_of_list (l : List Nat)
    (h : l.all (fun x => decide (x < 2 ^ 32)) = true) :
    ∀ x ∈ l, x < 2 ^ 32 := by
  intro x hx
  have hx' := (List.all_eq_true.mp h) x hx
  exact of_decide_eq_true hx'

private theorem w2Client_fifoTransfer_n0 :
    fifoTransfer 3 3 0 [1, 2] [7] = (0, [1, 2], [7]) := rfl

private theorem w2Client_fifoTransfer_n1 :
    fifoTransfer 3 3 1 [1, 2] [7] = (1, [2], [7, 1]) := by decide

private theorem w2Client_fifoTransfer_n2 :
    fifoTransfer 3 3 2 [1, 2] [7] = (2, [], [7, 1, 2]) := by decide

private theorem w2Client_fifoTransfer_n3 :
    fifoTransfer 3 3 3 [1, 2] [7] = (2, [], [7, 1, 2]) := by decide

private theorem w2Client_fifoTransfer_full :
    fifoTransfer 3 3 1 [1] [7, 8, 9] = (0, [1], [7, 8, 9]) := by decide

private theorem w2Client_fifoTransfer_popfail :
    fifoTransfer 3 3 1 [] [7] = (0, [], [7]) := by decide

theorem w2ClientWitnessMem_shift_rep (srcQ dstQ : List Nat)
    (hsrcLen : srcQ.length ≤ 3) (hdstLen : dstQ.length ≤ 3)
    (hsrcB : ∀ x ∈ srcQ, x < 2 ^ 32)
    (hdstB : ∀ x ∈ dstQ, x < 2 ^ 32) :
    shiftFifoRep w2ClientPlacementWitness.srcPlacement 3 srcQ
      (w2ClientWitnessMem srcQ dstQ) ∧
    shiftFifoRep w2ClientPlacementWitness.dstPlacement 3 dstQ
      (w2ClientWitnessMem srcQ dstQ) := by
  have hsrcWF := w2ClientPlacement_wellFormed_src w2ClientPlacementWitness 3 3
    w2ClientPlacement_witness
  have hdstWF := w2ClientPlacement_wellFormed_dst w2ClientPlacementWitness 3 3
    w2ClientPlacement_witness
  constructor
  · refine ⟨hsrcWF, w2ClientWitnessMem_valid_src srcQ dstQ, hsrcLen, ?_, ?_, ?_⟩
    · unfold w2CtlHead
      show w2WordAt (w2ClientWitnessMem srcQ dstQ) 2 0 = some 0
      have hblk : (w2ClientWitnessMem srcQ dstQ).blocks 2 =
          some (w2ClientCtrlAlloc srcQ) := by
        simp [w2ClientWitnessMem]
      exact w2Client_wordAt_of_load (w2Client_load_ctrl_head _ srcQ 2 hblk)
    · unfold w2CtlCount
      show w2WordAt (w2ClientWitnessMem srcQ dstQ) 2 4 = some srcQ.length
      have hblk : (w2ClientWitnessMem srcQ dstQ).blocks 2 =
          some (w2ClientCtrlAlloc srcQ) := by
        simp [w2ClientWitnessMem]
      exact w2Client_wordAt_of_load
        (w2Client_load_ctrl_count _ srcQ 2 hblk (w2Client_lt_pow32_of_le3 hsrcLen))
    · intro j hj
      unfold w2SlotWord
      show w2WordAt (w2ClientWitnessMem srcQ dstQ) 1 (0 + 4 * j) =
        some (srcQ.get ⟨j, hj⟩)
      rw [Nat.zero_add]
      have hblk : (w2ClientWitnessMem srcQ dstQ).blocks 1 =
          some (w2ClientSlotsAlloc srcQ) := by
        simp [w2ClientWitnessMem]
      have hj3 : j < 3 := Nat.lt_of_lt_of_le hj hsrcLen
      have hbound : srcQ.getD j 0 < 2 ^ 32 :=
        hsrcB _ (w2Client_getD_mem hj)
      have hload := w2Client_load_slots_word _ srcQ 1 j hblk hj3 hbound
      have hword := w2Client_wordAt_of_load hload
      rw [hword]
      congr 1
      exact w2Client_getD_eq_get hj
  · refine ⟨hdstWF, w2ClientWitnessMem_valid_dst srcQ dstQ, hdstLen, ?_, ?_, ?_⟩
    · unfold w2CtlHead
      show w2WordAt (w2ClientWitnessMem srcQ dstQ) 4 0 = some 0
      have hblk : (w2ClientWitnessMem srcQ dstQ).blocks 4 =
          some (w2ClientCtrlAlloc dstQ) := by
        simp [w2ClientWitnessMem]
      exact w2Client_wordAt_of_load (w2Client_load_ctrl_head _ dstQ 4 hblk)
    · unfold w2CtlCount
      show w2WordAt (w2ClientWitnessMem srcQ dstQ) 4 4 = some dstQ.length
      have hblk : (w2ClientWitnessMem srcQ dstQ).blocks 4 =
          some (w2ClientCtrlAlloc dstQ) := by
        simp [w2ClientWitnessMem]
      exact w2Client_wordAt_of_load
        (w2Client_load_ctrl_count _ dstQ 4 hblk (w2Client_lt_pow32_of_le3 hdstLen))
    · intro j hj
      unfold w2SlotWord
      show w2WordAt (w2ClientWitnessMem srcQ dstQ) 3 (0 + 4 * j) =
        some (dstQ.get ⟨j, hj⟩)
      rw [Nat.zero_add]
      have hblk : (w2ClientWitnessMem srcQ dstQ).blocks 3 =
          some (w2ClientSlotsAlloc dstQ) := by
        simp [w2ClientWitnessMem]
      have hj3 : j < 3 := Nat.lt_of_lt_of_le hj hdstLen
      have hbound : dstQ.getD j 0 < 2 ^ 32 :=
        hdstB _ (w2Client_getD_mem hj)
      have hload := w2Client_load_slots_word _ dstQ 3 j hblk hj3 hbound
      have hword := w2Client_wordAt_of_load hload
      rw [hword]
      congr 1
      exact w2Client_getD_eq_get hj

private theorem w2Client_linked_at (srcQ dstQ : List Nat) (n : Nat)
    (hsrcLen : srcQ.length ≤ 3) (hdstLen : dstQ.length ≤ 3)
    (hsrcB : ∀ x ∈ srcQ, x < 2 ^ 32)
    (hdstB : ∀ x ∈ dstQ, x < 2 ^ 32)
    (hn : n < 2 ^ 32) :
    ∃ res : SourceResult,
      Compare.Run w2ShiftProg "fifo_transfer"
        (w2TransferArgs w2ClientPlacementWitness 3 3 n)
        (w2ClientWitnessMem srcQ dstQ) res ∧
      res.v = .int ((fifoTransfer 3 3 n srcQ dstQ).1 : Int) ∧
      shiftFifoRep w2ClientPlacementWitness.srcPlacement 3
        (fifoTransfer 3 3 n srcQ dstQ).2.1 res.mem ∧
      shiftFifoRep w2ClientPlacementWitness.dstPlacement 3
        (fifoTransfer 3 3 n srcQ dstQ).2.2 res.mem := by
  have hrep := w2ClientWitnessMem_shift_rep srcQ dstQ hsrcLen hdstLen hsrcB hdstB
  obtain ⟨res, hrun, hv, hsrc, hdst, _hfp, _hframe⟩ :=
    w2_shift_shift_linked w2ClientPlacementWitness 3 3 n srcQ dstQ
      (w2ClientWitnessMem srcQ dstQ) Footprint.empty
      w2ClientPlacement_witness hn hrep.1 hrep.2
      (fun l hl => False.elim (Footprint.mem_empty l hl))
  exact ⟨res, hrun, hv, hsrc, hdst⟩

theorem w2Shift_transfer_witnesses :
    (∃ r : SourceResult,
      Compare.Run w2ShiftProg "fifo_transfer"
        (w2TransferArgs w2ClientPlacementWitness 3 3 0)
        (w2ClientWitnessMem [1, 2] [7]) r ∧
      r.v = .int 0 ∧
      shiftFifoRep w2ClientPlacementWitness.srcPlacement 3 [1, 2] r.mem ∧
      shiftFifoRep w2ClientPlacementWitness.dstPlacement 3 [7] r.mem) ∧
    (∃ r : SourceResult,
      Compare.Run w2ShiftProg "fifo_transfer"
        (w2TransferArgs w2ClientPlacementWitness 3 3 1)
        (w2ClientWitnessMem [1, 2] [7]) r ∧
      r.v = .int 1 ∧
      shiftFifoRep w2ClientPlacementWitness.srcPlacement 3 [2] r.mem ∧
      shiftFifoRep w2ClientPlacementWitness.dstPlacement 3 [7, 1] r.mem) ∧
    (∃ r : SourceResult,
      Compare.Run w2ShiftProg "fifo_transfer"
        (w2TransferArgs w2ClientPlacementWitness 3 3 2)
        (w2ClientWitnessMem [1, 2] [7]) r ∧
      r.v = .int 2 ∧
      shiftFifoRep w2ClientPlacementWitness.srcPlacement 3 [] r.mem ∧
      shiftFifoRep w2ClientPlacementWitness.dstPlacement 3 [7, 1, 2] r.mem) ∧
    (∃ r : SourceResult,
      Compare.Run w2ShiftProg "fifo_transfer"
        (w2TransferArgs w2ClientPlacementWitness 3 3 3)
        (w2ClientWitnessMem [1, 2] [7]) r ∧
      r.v = .int 2 ∧
      shiftFifoRep w2ClientPlacementWitness.srcPlacement 3 [] r.mem ∧
      shiftFifoRep w2ClientPlacementWitness.dstPlacement 3 [7, 1, 2] r.mem) := by
  have h0 := w2Client_linked_at [1, 2] [7] 0 (by decide) (by decide)
    (w2Client_bounds_of_list [1, 2] (by decide))
    (w2Client_bounds_of_list [7] (by decide)) (by decide)
  obtain ⟨r0, hrun0, hv0, hsrc0, hdst0⟩ := h0
  have h1 := w2Client_linked_at [1, 2] [7] 1 (by decide) (by decide)
    (w2Client_bounds_of_list [1, 2] (by decide))
    (w2Client_bounds_of_list [7] (by decide)) (by decide)
  obtain ⟨r1, hrun1, hv1, hsrc1, hdst1⟩ := h1
  have h2 := w2Client_linked_at [1, 2] [7] 2 (by decide) (by decide)
    (w2Client_bounds_of_list [1, 2] (by decide))
    (w2Client_bounds_of_list [7] (by decide)) (by decide)
  obtain ⟨r2, hrun2, hv2, hsrc2, hdst2⟩ := h2
  have h3 := w2Client_linked_at [1, 2] [7] 3 (by decide) (by decide)
    (w2Client_bounds_of_list [1, 2] (by decide))
    (w2Client_bounds_of_list [7] (by decide)) (by decide)
  obtain ⟨r3, hrun3, hv3, hsrc3, hdst3⟩ := h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨r0, hrun0, ?_, ?_, ?_⟩
    · simpa [w2Client_fifoTransfer_n0] using hv0
    · simpa [w2Client_fifoTransfer_n0] using hsrc0
    · simpa [w2Client_fifoTransfer_n0] using hdst0
  · refine ⟨r1, hrun1, ?_, ?_, ?_⟩
    · simpa [w2Client_fifoTransfer_n1] using hv1
    · simpa [w2Client_fifoTransfer_n1] using hsrc1
    · simpa [w2Client_fifoTransfer_n1] using hdst1
  · refine ⟨r2, hrun2, ?_, ?_, ?_⟩
    · simpa [w2Client_fifoTransfer_n2] using hv2
    · simpa [w2Client_fifoTransfer_n2] using hsrc2
    · simpa [w2Client_fifoTransfer_n2] using hdst2
  · refine ⟨r3, hrun3, ?_, ?_, ?_⟩
    · simpa [w2Client_fifoTransfer_n3] using hv3
    · simpa [w2Client_fifoTransfer_n3] using hsrc3
    · simpa [w2Client_fifoTransfer_n3] using hdst3

theorem w2Shift_transfer_dst_full_witness :
    ∃ r : SourceResult,
      Compare.Run w2ShiftProg "fifo_transfer"
        (w2TransferArgs w2ClientPlacementWitness 3 3 1)
        (w2ClientWitnessMem [1] [7, 8, 9]) r ∧
      r.v = .int 0 ∧
      shiftFifoRep w2ClientPlacementWitness.srcPlacement 3 [1] r.mem ∧
      shiftFifoRep w2ClientPlacementWitness.dstPlacement 3 [7, 8, 9] r.mem := by
  have h := w2Client_linked_at [1] [7, 8, 9] 1 (by decide) (by decide)
    (w2Client_bounds_of_list [1] (by decide))
    (w2Client_bounds_of_list [7, 8, 9] (by decide)) (by decide)
  obtain ⟨r, hrun, hv, hsrc, hdst⟩ := h
  refine ⟨r, hrun, ?_, ?_, ?_⟩
  · simpa [w2Client_fifoTransfer_full] using hv
  · simpa [w2Client_fifoTransfer_full] using hsrc
  · simpa [w2Client_fifoTransfer_full] using hdst

theorem w2Shift_transfer_pop_failure_witness :
    ∃ r : SourceResult,
      Compare.Run w2ShiftProg "fifo_transfer"
        (w2TransferArgs w2ClientPlacementWitness 3 3 1)
        (w2ClientWitnessMem [] [7]) r ∧
      r.v = .int 0 ∧
      shiftFifoRep w2ClientPlacementWitness.srcPlacement 3 [] r.mem ∧
      shiftFifoRep w2ClientPlacementWitness.dstPlacement 3 [7] r.mem := by
  have h := w2Client_linked_at [] [7] 1 (by decide) (by decide)
    (w2Client_bounds_of_list [] (by decide))
    (w2Client_bounds_of_list [7] (by decide)) (by decide)
  obtain ⟨r, hrun, hv, hsrc, hdst⟩ := h
  refine ⟨r, hrun, ?_, ?_, ?_⟩
  · simpa [w2Client_fifoTransfer_popfail] using hv
  · simpa [w2Client_fifoTransfer_popfail] using hsrc
  · simpa [w2Client_fifoTransfer_popfail] using hdst

/-! ## Package realization -/

private theorem w2_client_verified_of_run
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

theorem w2Shift_fifo_transfer_verified
    (D : W2ClientPlacement) (srcCap dstCap n : Nat) (srcQ0 dstQ0 : List Nat) :
    Compare.Verified w2ShiftProg "fifo_transfer"
      (fifoTransferContract w2ShiftFifoRep w2ShiftFifoRep D srcCap dstCap n srcQ0 dstQ0) := by
  refine w2_client_verified_of_run (entry := "fifo_transfer")
    (c := fifoTransferContract w2ShiftFifoRep w2ShiftFifoRep D srcCap dstCap n srcQ0 dstQ0)
    rfl rfl ?_
  intro args m hpre
  rcases hpre with ⟨hargs, hD, hn, hsrc, hdst⟩
  subst args
  have hsrcS : shiftFifoRep D.srcPlacement srcCap srcQ0 m := by
    simpa [w2ShiftFifoRep] using hsrc
  have hdstS : shiftFifoRep D.dstPlacement dstCap dstQ0 m := by
    simpa [w2ShiftFifoRep] using hdst
  obtain ⟨res, hrun, hv, hsrc', hdst', hfp, _hframe⟩ :=
    w2_shift_shift_linked D srcCap dstCap n srcQ0 dstQ0 m Footprint.empty
      hD hn hsrcS hdstS (fun l hl => False.elim (Footprint.mem_empty l hl))
  rcases res with ⟨v, m'⟩
  rcases hrun with ⟨hcr, _hmax⟩
  rcases hcr with ⟨f, hlookup, hhalts⟩
  have hfpW : WithinFootprint m m' D.toPlacement.writeFootprint :=
    WithinFootprint.mono hfp (by
      intro l hl
      rcases (Footprint.mem_union (D.toPlacement.writeFootprint) Footprint.empty l).mp hl with
        h | h
      · exact h
      · exact absurd h (Footprint.mem_empty l))
  refine ⟨f, hlookup, v, m', hhalts, ?_, hfpW⟩
  dsimp only [fifoTransferContract]
  exact ⟨hv, by simpa [w2ShiftFifoRep] using hsrc',
    by simpa [w2ShiftFifoRep] using hdst', hfpW⟩

def w2Shift_fifo_package : FifoPackage w2ShiftProg :=
  { rep := w2ShiftFifoRep
    sourceOps := w2Shift_fifo_source_ops
    destOps := w2Shift_fifo_dest_ops
    initVerified := w2Shift_fifo_init_verified
    sizeVerified := w2Shift_fifo_size_verified
    pushVerified := w2Shift_fifo_push_verified
    popVerified := w2Shift_fifo_pop_verified
    transferVerified := w2Shift_fifo_transfer_verified }

/-! ## G3 freeze manifest -/

structure G3FreezeEntry where
  path : String
  sha256 : String
deriving Repr, DecidableEq

def g3SelfPath : String :=
  "experiments/compare/Compare/Iris/Fifo/Client.lean"

def g3FreezePaths : List String :=
  [ "experiments/compare/Compare/Shared/Statements.lean",
    "experiments/compare/Compare/Shared/LowLevel.lean",
    "experiments/compare/Compare/Shared/Workloads.lean",
    "experiments/compare/Compare/Shared/SourceBinding.lean",
    "experiments/compare/Compare/Shared.lean",
    "experiments/compare/c/w2/shift_impl.c",
    "experiments/compare/c/w2/ring_impl.c",
    "experiments/compare/c/w2/client.c",
    "experiments/compare/c/w2/w2_shift.c",
    "experiments/compare/c/w2/w2_ring.c",
    "experiments/compare/c/README.md",
    "experiments/compare/Compare/CTT/PER.lean",
    "experiments/compare/Compare/CTT/Proc.lean",
    "experiments/compare/Compare/CTT/Rules.lean",
    "experiments/compare/Compare/CTT/Loop.lean",
    "experiments/compare/Compare/CTT/Examples/W0.lean",
    "experiments/compare/Compare/CTT/Examples/W1.lean",
    "experiments/compare/Compare/CTT/Fifo/Abstract.lean",
    "experiments/compare/Compare/CTT/Fifo/Shift.lean",
    "experiments/compare/Compare/CTT/Fifo/Client.lean",
    "experiments/compare/Compare/Iris/Language.lean",
    "experiments/compare/Compare/Iris/Adequacy.lean",
    "experiments/compare/Compare/Iris/StateInterp.lean",
    "experiments/compare/Compare/Iris/TWP.lean",
    "experiments/compare/Compare/Iris/Loop.lean",
    "experiments/compare/Compare/Iris/Examples/W0.lean",
    "experiments/compare/Compare/Iris/Examples/W1.lean",
    "experiments/compare/Compare/Iris/SpecMachine.lean",
    "experiments/compare/Compare/Iris/Rel.lean",
    "experiments/compare/Compare/Iris/Fifo/Abstract.lean",
    "experiments/compare/Compare/Iris/Fifo/Shift.lean",
    "experiments/compare/lakefile.toml",
    "experiments/compare/lake-manifest.json",
    "experiments/compare/lean-toolchain",
    "lean-toolchain",
    "lakefile.toml",
    "lake-manifest.json",
    "experiments/compare/scripts/differential.sh",
    "experiments/compare/scripts/import_audit.sh",
    "experiments/compare/scripts/probe.sh" ]

def g3FreezeFiles : List String := g3FreezePaths ++ [g3SelfPath]

def g3FreezeEntries : List G3FreezeEntry :=
  [ { path := "experiments/compare/Compare/Shared/Statements.lean",
      sha256 := "a6d7714efd807dca547d49379d461f9a5273e11a38351d0598b9267c3fd748f5" },
    { path := "experiments/compare/Compare/Shared/LowLevel.lean",
      sha256 := "ca6d7d6c073156b5aab41d6d201e8b7ec033006860a1ea33078935fb11b6dda0" },
    { path := "experiments/compare/Compare/Shared/Workloads.lean",
      sha256 := "1958aa01f002ba6f91db7d6b6178cedd05265e6708b9777d1c9b4a3fa81e26c5" },
    { path := "experiments/compare/Compare/Shared/SourceBinding.lean",
      sha256 := "473032f5ca12dd0c7ad98dbd0385c721586864db81e48e9976c34c59745cc6b6" },
    { path := "experiments/compare/Compare/Shared.lean",
      sha256 := "fe7e233424ddf2a6cf7c1825067e5df3e7eb3359be7105474c751d21cb9d76d6" },
    { path := "experiments/compare/c/w2/shift_impl.c",
      sha256 := "34f69bcd68c9e6fd149b4b9e91d9f1f33d985dda51be6936f56d9b1b149b99da" },
    { path := "experiments/compare/c/w2/ring_impl.c",
      sha256 := "fc1f67505a1906719ba886e8c1cf489363fd1be3167758894839dfb052087093" },
    { path := "experiments/compare/c/w2/client.c",
      sha256 := "45eac8b40d0c8348345aeafa9118a31f775980bc7de94e7f7eefa91047adfa2f" },
    { path := "experiments/compare/c/w2/w2_shift.c",
      sha256 := "791053c87994bc3e60d9c6498d1fddb530ae6c2e64358828b0d739071c9c8736" },
    { path := "experiments/compare/c/w2/w2_ring.c",
      sha256 := "f482713d8ba6a11b83d997e96de496dbafcdafa7f41a7a7518cf8c50f4ddb1cd" },
    { path := "experiments/compare/c/README.md",
      sha256 := "8f1a4eee5d6bbb5bb7e25f58e526d6470367ca6ec791d201fd5984e1757720c7" },
    { path := "experiments/compare/Compare/CTT/PER.lean",
      sha256 := "09fe4c5c071640501b6f8d1a8eb20003ab5bb4a65b0efb2527effc80c1ba81d5" },
    { path := "experiments/compare/Compare/CTT/Proc.lean",
      sha256 := "e91b1f83775156221d2d6afb7391a8cf90af355859863ba085017adcda2a0ee4" },
    { path := "experiments/compare/Compare/CTT/Rules.lean",
      sha256 := "64869bc7b6330969525d305e63f4bf25ec341b22b44aa184c99edffd375730a2" },
    { path := "experiments/compare/Compare/CTT/Loop.lean",
      sha256 := "9d4119ea84af61c2813282aa825bf1ec62f68004fdb14fdac8110a5cd4c50f57" },
    { path := "experiments/compare/Compare/CTT/Examples/W0.lean",
      sha256 := "1177581da33aab6262abe9e0caf6a1a216cefff4970a49d8849e3b3a362262cd" },
    { path := "experiments/compare/Compare/CTT/Examples/W1.lean",
      sha256 := "248164b32105c59ed69c6c5078e4bbb160b05ef97b4022dac70c85ce1b26db0d" },
    { path := "experiments/compare/Compare/CTT/Fifo/Abstract.lean",
      sha256 := "2013779f97064b5122539f2d3d78119398113d76856199cc281503f3523e0d49" },
    { path := "experiments/compare/Compare/CTT/Fifo/Shift.lean",
      sha256 := "64ed51d4274e886e0a55ff3429b5532a92c3dba1d6033e827bf8184d32ac3628" },
    { path := "experiments/compare/Compare/CTT/Fifo/Client.lean",
      sha256 := "230215b48e9150d2136d6076dc7bfa5479abeab3199bb66c454455b227c65e1f" },
    { path := "experiments/compare/Compare/Iris/Language.lean",
      sha256 := "021251816db51a130e30d3fe29a2a5f8cc6b807f2b3021038922765dc729efdf" },
    { path := "experiments/compare/Compare/Iris/Adequacy.lean",
      sha256 := "f21127c0c3d449320d69686d5f31314e2e04ccc7a7ffe28793816b6ef2bff040" },
    { path := "experiments/compare/Compare/Iris/StateInterp.lean",
      sha256 := "ed53392a4526f55c546114c84bf1250dacf99b9453d1f77256e75316dab01fce" },
    { path := "experiments/compare/Compare/Iris/TWP.lean",
      sha256 := "17b5eb0b64dcb150c09ab8e617294beb52e56e224ae9c5e720dd40d2726c9cf8" },
    { path := "experiments/compare/Compare/Iris/Loop.lean",
      sha256 := "ad1feb4d39512d93f6652b4a01151691f96135f4e7b7123c735981372e4078d4" },
    { path := "experiments/compare/Compare/Iris/Examples/W0.lean",
      sha256 := "abcd41826b239f49f3c2fb4c00b19ea4e88ad08821d8478bc1d9e98f403c802b" },
    { path := "experiments/compare/Compare/Iris/Examples/W1.lean",
      sha256 := "e3701ba5a15ba4a1479d99bf22fc22e6f018c99b4395aefe832aa4fdf110219b" },
    { path := "experiments/compare/Compare/Iris/SpecMachine.lean",
      sha256 := "288992c9e6ba1719ce06f2508d53a0890e7fddaa2327b5258ecab22fa8cf3d94" },
    { path := "experiments/compare/Compare/Iris/Rel.lean",
      sha256 := "c3f078baba8574a1cd2726a1a80a0cc1c9f5dd2144b0c7cf9b66e31ab8adcef6" },
    { path := "experiments/compare/Compare/Iris/Fifo/Abstract.lean",
      sha256 := "b3093eb9353be355fe63b215040a2d7b849913e5b1c0375d941613974936f66c" },
    { path := "experiments/compare/Compare/Iris/Fifo/Shift.lean",
      sha256 := "016c2679414a6ddd18436e3e6d42a46f6bfbd8558cc7761660f2f4d958e897ba" },
    { path := "experiments/compare/lakefile.toml",
      sha256 := "1ae7dc780976cdf1ed8acd03348fb23d8b3784b51a87e14d7e0afe50d4464715" },
    { path := "experiments/compare/lake-manifest.json",
      sha256 := "7b9152767949da1def576c5bab7cf5c438e0eead18e032402cf874fd4ca48135" },
    { path := "experiments/compare/lean-toolchain",
      sha256 := "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c" },
    { path := "lean-toolchain",
      sha256 := "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c" },
    { path := "lakefile.toml",
      sha256 := "022303ec33be366e6e87e375a89afd8277aa18b120484ef4be5ce46512997490" },
    { path := "lake-manifest.json",
      sha256 := "ef8c11aea8bcc8d8ebaa2c21a37eff892d0846635d5e816efe5470c58d3c13c6" },
    { path := "experiments/compare/scripts/differential.sh",
      sha256 := "7d63e4eea7761754c7eff7d60741268ddb75b8e1c527ae92566dabff41a7d898" },
    { path := "experiments/compare/scripts/import_audit.sh",
      sha256 := "e76e0e03120b8a7b8a516394aad8ee5b3c4e8c42981829a92b8cf318f3c338cd" },
    { path := "experiments/compare/scripts/probe.sh",
      sha256 := "5534ad3db93d0c6fb81949966c5360564bf71ffd69051e89d6e2d9a22e7ffdd8" } ]

def g3ManifestDigest : String :=
  "09d5821a072c3c0b487a1240930e2db0d83ae214808c157dff657671aef27f38"

private def g3IsHex64 (s : String) : Bool :=
  s.length = 64 && s.toList.all (fun c =>
    ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f'))

def g3FreezeCheck : Bool :=
  decide (g3FreezeEntries.map (·.path) = g3FreezePaths) &&
  g3FreezeEntries.all (fun e => g3IsHex64 e.sha256) &&
  decide g3FreezePaths.Nodup &&
  decide (g3FreezeFiles = g3FreezePaths ++ [g3SelfPath]) &&
  decide ("experiments/compare/Compare/Iris/Fifo/Shift.lean" ∈ g3FreezePaths) &&
  decide ("experiments/compare/Compare/CTT/Fifo/Shift.lean" ∈ g3FreezePaths) &&
  decide ("experiments/compare/Compare/Shared/SourceBinding.lean" ∈ g3FreezePaths) &&
  decide ("experiments/compare/c/w2/client.c" ∈ g3FreezePaths)

theorem g3FreezeFiles_paths : g3FreezeFiles = g3FreezePaths ++ [g3SelfPath] := rfl

theorem g3FreezeEntries_paths : g3FreezeEntries.map (·.path) = g3FreezePaths := rfl

theorem g3FreezeCheck_true : g3FreezeCheck = true := by decide

theorem g3_shift_only_linked_check :
    g3FreezeCheck = true ∧
    ("experiments/compare/Compare/Iris/Fifo/Shift.lean" ∈ g3FreezePaths) ∧
    ("experiments/compare/Compare/CTT/Fifo/Shift.lean" ∈ g3FreezePaths) ∧
    ("experiments/compare/Compare/Shared/SourceBinding.lean" ∈ g3FreezePaths) ∧
    ("experiments/compare/c/w2/client.c" ∈ g3FreezePaths) ∧
    (w2ShiftProg.lookup "fifo_transfer" = some w2ClientFunc) ∧
    (bodyOf w2ShiftProg "fifo_transfer" = bodyOf w2RingProg "fifo_transfer") ∧
    (AdmissionWitness w2ShiftProg "fifo_transfer"
      ([.ptr .u32, .ptr .u32, .u32, .ptr .u32, .ptr .u32, .u32,
        .ptr .u32, .u32], .u32)) ∧
    (bodyOf w2ShiftProg "fifo_transfer" = w2ClientExpectedBody ∧
     bodyOf w2RingProg "fifo_transfer" = w2ClientExpectedBody ∧
     bodyOf w2ShiftProg "fifo_transfer" = bodyOf w2RingProg "fifo_transfer" ∧
     w2ShiftProg.lookup "fifo_transfer" = some w2ClientFunc ∧
     w2RingProg.lookup "fifo_transfer" = some w2ClientFunc ∧
     lookupSig? w2ShiftProg "fifo_transfer" = some w2ClientSig ∧
     lookupSig? w2RingProg "fifo_transfer" = some w2ClientSig) ∧
    (g3FreezeEntries.map (·.path) = g3FreezePaths) ∧
    (g3FreezeFiles = g3FreezePaths ++ [g3SelfPath]) := by
  refine ⟨g3FreezeCheck_true, by decide, by decide, by decide, by decide,
    w2Shift_fifo_transfer_lookup, w2_client_ast_identical, w2Shift_admission,
    w2_client_ast_identity_check, g3FreezeEntries_paths, g3FreezeFiles_paths⟩

/-! ## Operation-level Shift relational theorems -/

theorem w2_shift_shift_init_refines (D : W2Placement) (cap : Nat) :
    Refines w2ShiftProg w2ShiftProg "fifo_init" "fifo_init"
      (fun a m b n => (fifoInitContract w2ShiftFifoRep D cap).pre a m ∧
        (fifoInitContract w2ShiftFifoRep D cap).pre b n)
      (fun a m b n r t => (fifoInitContract w2ShiftFifoRep D cap).post a m r.v r.mem ∧
        (fifoInitContract w2ShiftFifoRep D cap).post b n t.v t.mem) := by
  refine abstract_operation_rule
    (op := contractOp (fifoInitContract w2ShiftFifoRep D cap))
    (verified_realizes_op (w2Shift_fifo_init_verified D cap)
      ⟨fifoInitFunc, w2Shift_fifo_init_lookup⟩)
    (verified_realizes_op (w2Shift_fifo_init_verified D cap)
      ⟨fifoInitFunc, w2Shift_fifo_init_lookup⟩) ?_ ?_
  · intro a m b n hpre
    exact hpre
  · intro a m b n r t hpostL hpostR
    exact ⟨hpostL, hpostR⟩

theorem w2_shift_shift_size_refines (D : W2Placement) (cap : Nat) :
    Refines w2ShiftProg w2ShiftProg "fifo_size" "fifo_size"
      (fun a m b n => (fifoSizeContract w2ShiftFifoRep D cap).pre a m ∧
        (fifoSizeContract w2ShiftFifoRep D cap).pre b n)
      (fun a m b n r t => (fifoSizeContract w2ShiftFifoRep D cap).post a m r.v r.mem ∧
        (fifoSizeContract w2ShiftFifoRep D cap).post b n t.v t.mem) := by
  refine abstract_operation_rule
    (op := contractOp (fifoSizeContract w2ShiftFifoRep D cap))
    (verified_realizes_op (w2Shift_fifo_size_verified D cap)
      ⟨fifoSizeFunc, w2Shift_fifo_size_lookup⟩)
    (verified_realizes_op (w2Shift_fifo_size_verified D cap)
      ⟨fifoSizeFunc, w2Shift_fifo_size_lookup⟩) ?_ ?_
  · intro a m b n hpre
    exact hpre
  · intro a m b n r t hpostL hpostR
    exact ⟨hpostL, hpostR⟩

theorem w2_shift_shift_push_refines (D : W2Placement) (cap val : Nat) :
    Refines w2ShiftProg w2ShiftProg "fifo_push" "fifo_push"
      (fun a m b n => (fifoPushContract w2ShiftFifoRep D cap val).pre a m ∧
        (fifoPushContract w2ShiftFifoRep D cap val).pre b n)
      (fun a m b n r t => (fifoPushContract w2ShiftFifoRep D cap val).post a m r.v r.mem ∧
        (fifoPushContract w2ShiftFifoRep D cap val).post b n t.v t.mem) := by
  refine abstract_operation_rule
    (op := contractOp (fifoPushContract w2ShiftFifoRep D cap val))
    (verified_realizes_op (w2Shift_fifo_push_verified D cap val)
      ⟨fifoPushFunc, w2Shift_fifo_push_lookup⟩)
    (verified_realizes_op (w2Shift_fifo_push_verified D cap val)
      ⟨fifoPushFunc, w2Shift_fifo_push_lookup⟩) ?_ ?_
  · intro a m b n hpre
    exact hpre
  · intro a m b n r t hpostL hpostR
    exact ⟨hpostL, hpostR⟩

theorem w2_shift_shift_pop_refines (D : W2Placement) (cap : Nat) :
    Refines w2ShiftProg w2ShiftProg "fifo_pop" "fifo_pop"
      (fun a m b n => (fifoPopContract w2ShiftFifoRep D cap).pre a m ∧
        (fifoPopContract w2ShiftFifoRep D cap).pre b n)
      (fun a m b n r t => (fifoPopContract w2ShiftFifoRep D cap).post a m r.v r.mem ∧
        (fifoPopContract w2ShiftFifoRep D cap).post b n t.v t.mem) := by
  refine abstract_operation_rule
    (op := contractOp (fifoPopContract w2ShiftFifoRep D cap))
    (verified_realizes_op (w2Shift_fifo_pop_verified D cap)
      ⟨fifoPopFunc, w2Shift_fifo_pop_lookup⟩)
    (verified_realizes_op (w2Shift_fifo_pop_verified D cap)
      ⟨fifoPopFunc, w2Shift_fifo_pop_lookup⟩) ?_ ?_
  · intro a m b n hpre
    exact hpre
  · intro a m b n r t hpostL hpostR
    exact ⟨hpostL, hpostR⟩
