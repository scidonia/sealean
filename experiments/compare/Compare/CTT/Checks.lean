import Compare.CTT.Fifo.Abstract
import Compare.CTT.Fifo.Shift
import Compare.CTT.Fifo.Client
import Compare.CTT.Fifo.Ring
import Compare.CTT.Fifo.Replace
import Compare.CTT.Loop
import Compare.CTT.Rules
import Compare.CTT.Proc
import Compare.CTT.PER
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

namespace Compare.CTT
open Compare Sealean Sealean.C.Source Sealean.Contracts Sealean.External

/-! ## N=3 wrong-tail-index mutation -/

def ringWrongTailIndex (_head count _cap : Nat) : Nat := count

def ringWrongTailMem : Mem := ringWitnessMem 2 [7, 99] 9

/-! ## Arm-local type ascriptions matching frozen statements -/

theorem check_frozen_fifo_transfer_member
    (p : Program) (client : SFunc)
    (hclient : p.lookup "fifo_transfer" = some client)
    (hparams : client.params = w2ClientParams)
    (hret : client.ret = STy.u32)
    (hbody : client.body = w2ClientExpectedBody)
    (I : FifoClientInterface p)
    (D : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ0 dstQ0 : List Nat) (m : Mem)
    (hD : D.WellFormed srcCap dstCap) (hn : n < 2 ^ 32)
    (hsrc : I.srcRep.rep D.srcPlacement srcCap srcQ0 m)
    (hdst : I.dstRep.rep D.dstPlacement dstCap dstQ0 m) :
    (fifoTransferType I.srcRep I.dstRep D srcCap dstCap n srcQ0 dstQ0).Member
      (initState client p (w2TransferArgs D srcCap dstCap n) m) :=
  fifo_transfer_member p client hclient hparams hret hbody I D srcCap dstCap n
    srcQ0 dstQ0 m hD hn hsrc hdst

theorem check_frozen_fifo_transfer_run
    (p : Program) (client : SFunc)
    (hclient : p.lookup "fifo_transfer" = some client)
    (hparams : client.params = w2ClientParams)
    (hret : client.ret = STy.u32)
    (hbody : client.body = w2ClientExpectedBody)
    (I : FifoClientInterface p)
    (D : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ0 dstQ0 : List Nat) (m : Mem) (F : Footprint)
    (hD : D.WellFormed srcCap dstCap) (hn : n < 2 ^ 32)
    (hsrc : I.srcRep.rep D.srcPlacement srcCap srcQ0 m)
    (hdst : I.dstRep.rep D.dstPlacement dstCap dstQ0 m)
    (hF : ∀ l, l ∈ F → l ∉ D.toPlacement.writeFootprint) :
    let r := fifoTransfer srcCap dstCap n srcQ0 dstQ0;
    ∃ res : SourceResult,
      Compare.Run p "fifo_transfer" (w2TransferArgs D srcCap dstCap n) m res ∧
      res.v = .int (r.1 : Int) ∧
      I.srcRep.rep D.srcPlacement srcCap r.2.1 res.mem ∧
      I.dstRep.rep D.dstPlacement dstCap r.2.2 res.mem ∧
      WithinFootprint m res.mem (D.toPlacement.writeFootprint.union F) ∧
      ∀ l, l ∈ F → m.cell? l.block l.off = res.mem.cell? l.block l.off :=
  fifo_transfer_run p client hclient hparams hret hbody I D srcCap dstCap n
    srcQ0 dstQ0 m F hD hn hsrc hdst hF

theorem check_ringFifoRep_shape {D : W2Placement} {cap : Nat} {q : List Nat} {m : Mem}
    (h : ringFifoRep D cap q m) :
    D.WellFormed cap ∧ D.toPlacement.Valid m ∧ q.length ≤ cap :=
  ringFifoRep_shape h

theorem check_ringFifoRep_head {D : W2Placement} {cap : Nat} {q : List Nat} {m : Mem}
    (h : ringFifoRep D cap q m) :
    ∃ head : Nat, head < cap ∧ w2CtlHead m D = some head ∧
      w2CtlCount m D = some q.length ∧
      (∀ j (hj : j < q.length),
        w2SlotWord m D (FifoLayout.slotIndex .ring head j cap) =
          some (q.get ⟨j, hj⟩)) :=
  ringFifoRep_head h

theorem check_ring_slotIndex_injective {head cap j₁ j₂ : Nat}
    (hcap : 0 < cap) (hhead : head < cap)
    (h₁ : j₁ < cap) (h₂ : j₂ < cap)
    (heq : FifoLayout.slotIndex .ring head j₁ cap =
      FifoLayout.slotIndex .ring head j₂ cap) : j₁ = j₂ :=
  ring_slotIndex_injective hcap hhead h₁ h₂ heq

theorem check_ring_slotIndex_succ (head j cap : Nat) (hcap : 0 < cap) :
    FifoLayout.slotIndex .ring ((head + 1) % cap) j cap =
      FifoLayout.slotIndex .ring head (j + 1) cap :=
  ring_slotIndex_succ head j cap hcap

theorem check_ringFifoRepAt_slotIndex_lt {D : W2Placement} {cap head : Nat}
    {q : List Nat} {m : Mem} (h : ringFifoRepAt D cap head q m)
    {j : Nat} (hj : j < q.length) :
    FifoLayout.slotIndex .ring head j cap < cap :=
  ringFifoRepAt_slotIndex_lt h hj

theorem check_ringFifoRepAt_slotIndex_injective {D : W2Placement} {cap head : Nat}
    {q : List Nat} {m : Mem} (h : ringFifoRepAt D cap head q m)
    {j₁ j₂ : Nat} (h₁ : j₁ < q.length) (h₂ : j₂ < q.length)
    (heq : FifoLayout.slotIndex .ring head j₁ cap =
      FifoLayout.slotIndex .ring head j₂ cap) : j₁ = j₂ :=
  ringFifoRepAt_slotIndex_injective h h₁ h₂ heq

theorem check_ringFifoRepAt_tail_lt {D : W2Placement} {cap head : Nat}
    {q : List Nat} {m : Mem} (h : ringFifoRepAt D cap head q m)
    (hlen : q.length < cap) :
    FifoLayout.slotIndex .ring head q.length cap < cap :=
  ringFifoRepAt_tail_lt h hlen

theorem check_ringFifoRepAt_tail_unoccupied {D : W2Placement} {cap head : Nat}
    {q : List Nat} {m : Mem} (h : ringFifoRepAt D cap head q m)
    (hlen : q.length < cap) {j : Nat} (hj : j < q.length) :
    FifoLayout.slotIndex .ring head q.length cap ≠
      FifoLayout.slotIndex .ring head j cap :=
  ringFifoRepAt_tail_unoccupied h hlen hj

theorem check_ringFifoRepAt_push_layout {D : W2Placement} {cap head : Nat}
    {q : List Nat} {m m' : Mem} {v : Nat}
    (h : ringFifoRepAt D cap head q m) (hlen : q.length < cap)
    (hvalid : D.toPlacement.Valid m')
    (hhead : w2CtlHead m' D = some head)
    (hcount : w2CtlCount m' D = some (q.length + 1))
    (hslots : ∀ j (hj : j < q.length),
      w2SlotWord m' D (FifoLayout.slotIndex .ring head j cap) =
        w2SlotWord m D (FifoLayout.slotIndex .ring head j cap))
    (htail : w2SlotWord m' D (FifoLayout.slotIndex .ring head q.length cap) = some v) :
    ringFifoRepAt D cap head (q ++ [v]) m' :=
  ringFifoRepAt_push_layout h hlen hvalid hhead hcount hslots htail

theorem check_ringFifoRepAt_pop_layout {D : W2Placement} {cap head : Nat}
    {v : Nat} {rest : List Nat} {m m' : Mem}
    (h : ringFifoRepAt D cap head (v :: rest) m)
    (hvalid : D.toPlacement.Valid m')
    (hhead : w2CtlHead m' D = some ((head + 1) % cap))
    (hcount : w2CtlCount m' D = some rest.length)
    (hslots : ∀ j, j < rest.length →
      w2SlotWord m' D
          (FifoLayout.slotIndex .ring ((head + 1) % cap) j cap) =
        w2SlotWord m D (FifoLayout.slotIndex .ring head (j + 1) cap)) :
    ringFifoRepAt D cap ((head + 1) % cap) rest m' :=
  ringFifoRepAt_pop_layout h hvalid hhead hcount hslots

theorem check_ringFifoRepAt_stale_irrelevant {D : W2Placement} {cap head : Nat}
    {q : List Nat} {m m' : Mem} (h : ringFifoRepAt D cap head q m)
    (hvalid : D.toPlacement.Valid m')
    (hhead : w2CtlHead m' D = some head)
    (hcount : w2CtlCount m' D = some q.length)
    (hslots : ∀ j (hj : j < q.length),
      w2SlotWord m' D (FifoLayout.slotIndex .ring head j cap) =
        w2SlotWord m D (FifoLayout.slotIndex .ring head j cap)) :
    ringFifoRepAt D cap head q m' :=
  ringFifoRepAt_stale_irrelevant h hvalid hhead hcount hslots

theorem check_ringFifoRepAt_frame {D : W2Placement} {cap head : Nat}
    {q : List Nat} {m m' : Mem} {F : Footprint}
    (h : ringFifoRepAt D cap head q m) (hFp : WithinFootprint m m' F)
    (hdisj : F.Disjoint (w2DataFootprint D)) :
    ringFifoRepAt D cap head q m' :=
  ringFifoRepAt_frame h hFp hdisj

theorem check_ringFifoRep_frame {D : W2Placement} {cap : Nat}
    {q : List Nat} {m m' : Mem} {F : Footprint}
    (h : ringFifoRep D cap q m) (hFp : WithinFootprint m m' F)
    (hdisj : F.Disjoint (w2DataFootprint D)) :
    ringFifoRep D cap q m' :=
  ringFifoRep_frame h hFp hdisj

theorem check_ringFifoRep_bounded {D : W2Placement} {cap : Nat}
    {q : List Nat} {m : Mem} (h : ringFifoRep D cap q m) :
    ∀ x ∈ q, x < 2 ^ 32 :=
  ringFifoRep_bounded h

theorem check_ring_fifo_push_body_run_ok
    (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem)
    (k : SCont) (w : Nat)
    (hrep : ringFifoRep D cap q m) (hlt : q.length < cap) (hw : w < 2 ^ 32) :
    ∃ m' : Mem,
      BodyRun w2RingProg ringFifoPushFunc
        [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
         .int (cap : Int), .int (w : Int)] m k (.int 0) m' ∧
      ringFifoRep D cap (q ++ [w]) m' ∧
      WithinFootprint m m' (w2DataFootprint D) :=
  ring_fifo_push_body_run_ok D cap q m k w hrep hlt hw

theorem check_ring_fifo_pop_body_run_ok
    (D : W2Placement) (cap : Nat) (v : Nat) (restQ : List Nat)
    (m : Mem) (k : SCont)
    (hrep : ringFifoRep D cap (v :: restQ) m) :
    ∃ m' : Mem,
      BodyRun w2RingProg ringFifoPopFunc
        [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
         .int (cap : Int), .ptr D.tmp.block D.tmp.off] m k (.int 0) m' ∧
      ringFifoRep D cap restQ m' ∧ wordAt m' D.tmp = some v ∧
      WithinFootprint m m' ((w2DataFootprint D).union D.tmp.footprint) :=
  ring_fifo_pop_body_run_ok D cap v restQ m k hrep

theorem check_w2Ring_fifo_init_member
    (D : W2Placement) (cap : Nat) (m : Mem)
    (hpre : (fifoInitType w2RingFifoRep D cap).pre
      (initState ringPublicInitFunc w2RingProg (w2InitArgs D cap) m)) :
    (fifoInitType w2RingFifoRep D cap).Member
      (initState ringPublicInitFunc w2RingProg (w2InitArgs D cap) m) :=
  w2Ring_fifo_init_member D cap m hpre

theorem check_w2Ring_fifo_size_member
    (D : W2Placement) (cap : Nat) (m : Mem)
    (hpre : (fifoSizeType w2RingFifoRep D cap).pre
      (initState ringPublicSizeFunc w2RingProg (w2SizeArgs D) m)) :
    (fifoSizeType w2RingFifoRep D cap).Member
      (initState ringPublicSizeFunc w2RingProg (w2SizeArgs D) m) :=
  w2Ring_fifo_size_member D cap m hpre

theorem check_w2Ring_fifo_push_member
    (D : W2Placement) (cap val : Nat) (m : Mem)
    (hpre : (fifoPushType w2RingFifoRep D cap val).pre
      (initState ringPublicPushFunc w2RingProg (w2PushArgs D cap val) m)) :
    (fifoPushType w2RingFifoRep D cap val).Member
      (initState ringPublicPushFunc w2RingProg (w2PushArgs D cap val) m) :=
  w2Ring_fifo_push_member D cap val m hpre

theorem check_w2Ring_fifo_pop_member
    (D : W2Placement) (cap : Nat) (m : Mem)
    (hpre : (fifoPopType w2RingFifoRep D cap).pre
      (initState ringPublicPopFunc w2RingProg (w2PopArgs D cap) m)) :
    (fifoPopType w2RingFifoRep D cap).Member
      (initState ringPublicPopFunc w2RingProg (w2PopArgs D cap) m) :=
  w2Ring_fifo_pop_member D cap m hpre

theorem check_w2_layout_transfer_member (L : FifoLayout)
    (D : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ0 dstQ0 : List Nat) (m : Mem)
    (hD : D.WellFormed srcCap dstCap) (hn : n < 2 ^ 32)
    (hsrc : (w2LayoutRep L).rep D.srcPlacement srcCap srcQ0 m)
    (hdst : (w2LayoutRep L).rep D.dstPlacement dstCap dstQ0 m) :
    (fifoTransferType (w2LayoutRep L) (w2LayoutRep L) D srcCap dstCap n
      srcQ0 dstQ0).Member
      (initState w2ClientFunc (w2LayoutProg L)
        (w2TransferArgs D srcCap dstCap n) m) :=
  w2_layout_transfer_member L D srcCap dstCap n srcQ0 dstQ0 m hD hn hsrc hdst

theorem check_w2_layout_transfer_run (L : FifoLayout)
    (D : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ0 dstQ0 : List Nat) (m : Mem) (F : Footprint)
    (hD : D.WellFormed srcCap dstCap) (hn : n < 2 ^ 32)
    (hsrc : (w2LayoutRep L).rep D.srcPlacement srcCap srcQ0 m)
    (hdst : (w2LayoutRep L).rep D.dstPlacement dstCap dstQ0 m)
    (hF : ∀ l, l ∈ F → l ∉ D.toPlacement.writeFootprint) :
    let r := fifoTransfer srcCap dstCap n srcQ0 dstQ0;
    ∃ res : SourceResult,
      Compare.Run (w2LayoutProg L) "fifo_transfer"
        (w2TransferArgs D srcCap dstCap n) m res ∧
      res.v = .int (r.1 : Int) ∧
      (w2LayoutRep L).rep D.srcPlacement srcCap r.2.1 res.mem ∧
      (w2LayoutRep L).rep D.dstPlacement dstCap r.2.2 res.mem ∧
      WithinFootprint m res.mem (D.toPlacement.writeFootprint.union F) ∧
      ∀ l, l ∈ F → m.cell? l.block l.off = res.mem.cell? l.block l.off :=
  w2_layout_transfer_run L D srcCap dstCap n srcQ0 dstQ0 m F hD hn hsrc hdst hF

theorem check_w2_fifo_replacement_all (L₁ L₂ : FifoLayout) : PublicReplacement L₁ L₂ :=
  w2_fifo_replacement_all L₁ L₂

theorem check_w2_shift_shift_replacement : PublicReplacement .shift .shift :=
  w2_shift_shift_replacement

theorem check_w2_shift_ring_replacement : PublicReplacement .shift .ring :=
  w2_shift_ring_replacement

theorem check_w2_ring_shift_replacement : PublicReplacement .ring .shift :=
  w2_ring_shift_replacement

theorem check_w2_ring_ring_replacement : PublicReplacement .ring .ring :=
  w2_ring_ring_replacement

theorem check_w2_public_replace_refl (L : FifoLayout) : PublicReplacement L L :=
  w2_public_replace_refl L

theorem check_w2_public_replace_symm {L₁ L₂ : FifoLayout} (h : PublicReplacement L₁ L₂) :
    PublicReplacement L₂ L₁ :=
  w2_public_replace_symm h

theorem check_w2_public_replace_trans {L₁ L₂ L₃ : FifoLayout}
    (h₁ : PublicReplacement L₁ L₂) (h₂ : PublicReplacement L₂ L₃) :
    PublicReplacement L₁ L₃ :=
  w2_public_replace_trans h₁ h₂

theorem check_third_resource_preserved {P : Mem → Prop} {F : Footprint} {m m' : Mem}
    (hP : FramedOn P F)
    (heq : ∀ l, l ∈ F → m.cell? l.block l.off = m'.cell? l.block l.off)
    (hm : P m) : P m' :=
  third_resource_preserved hP heq hm

theorem check_replacement_third_resource
    (L₁ L₂ : FifoLayout) (D₁ D₂ : W2ClientPlacement)
    (srcCap dstCap n : Nat) (srcQ0 dstQ0 : List Nat)
    (m₁ m₂ : Mem) (F : Footprint) (P : Mem → Prop) (hP : FramedOn P F)
    (hD₁ : D₁.WellFormed srcCap dstCap) (hD₂ : D₂.WellFormed srcCap dstCap)
    (hn : n < 2 ^ 32)
    (hsrc₁ : (w2LayoutRep L₁).rep D₁.srcPlacement srcCap srcQ0 m₁)
    (hdst₁ : (w2LayoutRep L₁).rep D₁.dstPlacement dstCap dstQ0 m₁)
    (hsrc₂ : (w2LayoutRep L₂).rep D₂.srcPlacement srcCap srcQ0 m₂)
    (hdst₂ : (w2LayoutRep L₂).rep D₂.dstPlacement dstCap dstQ0 m₂)
    (hF₁ : ∀ l, l ∈ F → l ∉ D₁.toPlacement.writeFootprint)
    (hF₂ : ∀ l, l ∈ F → l ∉ D₂.toPlacement.writeFootprint)
    (hm₁ : P m₁) (hm₂ : P m₂) :
    let r := fifoTransfer srcCap dstCap n srcQ0 dstQ0;
    ∃ res₁ res₂ : SourceResult,
      Compare.Run (w2LayoutProg L₁) "fifo_transfer"
        (w2TransferArgs D₁ srcCap dstCap n) m₁ res₁ ∧
      Compare.Run (w2LayoutProg L₂) "fifo_transfer"
        (w2TransferArgs D₂ srcCap dstCap n) m₂ res₂ ∧
      res₁.v = .int (r.1 : Int) ∧ res₂.v = .int (r.1 : Int) ∧
      (w2LayoutRep L₁).rep D₁.srcPlacement srcCap r.2.1 res₁.mem ∧
      (w2LayoutRep L₁).rep D₁.dstPlacement dstCap r.2.2 res₁.mem ∧
      (w2LayoutRep L₂).rep D₂.srcPlacement srcCap r.2.1 res₂.mem ∧
      (w2LayoutRep L₂).rep D₂.dstPlacement dstCap r.2.2 res₂.mem ∧
      WithinFootprint m₁ res₁.mem (D₁.toPlacement.writeFootprint.union F) ∧
      WithinFootprint m₂ res₂.mem (D₂.toPlacement.writeFootprint.union F) ∧
      (∀ l, l ∈ F → m₁.cell? l.block l.off = res₁.mem.cell? l.block l.off) ∧
      (∀ l, l ∈ F → m₂.cell? l.block l.off = res₂.mem.cell? l.block l.off) ∧
      P res₁.mem ∧ P res₂.mem :=
  replacement_third_resource L₁ L₂ D₁ D₂ srcCap dstCap n srcQ0 dstQ0 m₁ m₂ F P
    hP hD₁ hD₂ hn hsrc₁ hdst₁ hsrc₂ hdst₂ hF₁ hF₂ hm₁ hm₂

theorem check_head_client_counterexample :
    shiftFifoRep w2PlacementWitness 3 [7] (shiftWitnessMem [7]) ∧
    ringFifoRep w2PlacementWitness 3 [7] (ringWitnessMem 1 [7] 0) ∧
    w2CtlHead (shiftWitnessMem [7]) w2PlacementWitness = some 0 ∧
    w2CtlHead (ringWitnessMem 1 [7] 0) w2PlacementWitness = some 1 ∧
    ¬ HeadRelated w2PlacementWitness w2PlacementWitness
      (shiftWitnessMem [7]) (ringWitnessMem 1 [7] 0) :=
  head_client_counterexample

theorem check_head_reading_client_violates_premise :
    (¬ ∀ (D : W2Placement) (cap : Nat) (q : List Nat) (m₁ m₂ : Mem),
      shiftFifoRep D cap q m₁ → ringFifoRep D cap q m₂ →
        HeadRelated D D m₁ m₂) ∧
    w2HeadClientBody ≠ w2ClientExpectedBody ∧
    w2HeadClientBody.callSites = [] :=
  head_reading_client_violates_premise

theorem check_ring_wrong_tail_mutation_rejected :
    FifoLayout.slotIndex .ring 2 1 3 = 0 ∧
    ringWrongTailIndex 2 1 3 = 1 ∧
    ringWrongTailIndex 2 1 3 < 3 ∧
    ringFifoRep w2PlacementWitness 3 [7, 9] (ringWitnessMem 2 [7, 9] 99) ∧
    w2SlotWord ringWrongTailMem w2PlacementWitness 0 = some 99 ∧
    w2SlotWord ringWrongTailMem w2PlacementWitness 1 = some 9 ∧
    w2SlotWord ringWrongTailMem w2PlacementWitness 2 = some 7 ∧
    w2SlotWord (ringWitnessMem 2 [7, 9] 99) w2PlacementWitness 0 = some 9 ∧
    ¬ ringFifoRep w2PlacementWitness 3 [7, 9] ringWrongTailMem := by
  have hb79 : ∀ x ∈ [7, 9], x < 2 ^ 32 := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> decide
  have hb799 : ∀ x ∈ [7, 99], x < 2 ^ 32 := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> decide
  have hs0 : w2SlotWord ringWrongTailMem w2PlacementWitness 0 = some 99 := by
    have h := ringWitnessMem_slotWord 2 [7, 99] 9 (by decide) (by decide)
      hb799 (by decide) 0 (by decide)
    simpa [ringWrongTailMem] using h
  have hs1 : w2SlotWord ringWrongTailMem w2PlacementWitness 1 = some 9 := by
    have h := ringWitnessMem_slotWord 2 [7, 99] 9 (by decide) (by decide)
      hb799 (by decide) 1 (by decide)
    simpa [ringWrongTailMem] using h
  have hs2 : w2SlotWord ringWrongTailMem w2PlacementWitness 2 = some 7 := by
    have h := ringWitnessMem_slotWord 2 [7, 99] 9 (by decide) (by decide)
      hb799 (by decide) 2 (by decide)
    simpa [ringWrongTailMem] using h
  have hs9 : w2SlotWord (ringWitnessMem 2 [7, 9] 99) w2PlacementWitness 0 = some 9 := by
    have h := ringWitnessMem_slotWord 2 [7, 9] 99 (by decide) (by decide)
      hb79 (by decide) 0 (by decide)
    simpa using h
  have hrep : ringFifoRep w2PlacementWitness 3 [7, 9] (ringWitnessMem 2 [7, 9] 99) :=
    ringWitnessMem_rep 2 [7, 9] 99 (by decide) (by decide) hb79 (by decide)
  have hnot : ¬ ringFifoRep w2PlacementWitness 3 [7, 9] ringWrongTailMem := by
    intro hbad
    obtain ⟨head, _, hctl, _, hslots⟩ := ringFifoRep_head hbad
    have hwhead : w2CtlHead ringWrongTailMem w2PlacementWitness = some 2 :=
      ringWitnessMem_head 2 [7, 99] 9 (by decide) (by decide) (by decide)
    have hheq : head = 2 := Option.some.inj (hctl.symm.trans hwhead)
    subst hheq
    have hword := hslots 1 (by decide : 1 < [7, 9].length)
    have hidx : FifoLayout.slotIndex .ring 2 1 3 = 0 := by decide
    rw [hidx, hs0] at hword
    exact absurd hword (by decide)
  exact ⟨by decide, rfl, by decide, hrep, hs0, hs1, hs2, hs9, hnot⟩

theorem check_ring_full_push_control :
    ∃ res : SourceResult,
      Compare.Run w2RingProg "fifo_push"
        (w2PushArgs w2PlacementWitness 3 10)
        (ringWitnessMem 2 [7, 8, 9] 99) res ∧
      res.v = .int 1 ∧
      res.mem = ringWitnessMem 2 [7, 8, 9] 99 ∧
      ringFifoRep w2PlacementWitness 3 [7, 8, 9] res.mem :=
  w2Ring_fifo_push_full_witness

theorem check_ring_empty_pop_control :
    ∃ res : SourceResult,
      Compare.Run w2RingProg "fifo_pop"
        (w2PopArgs w2PlacementWitness 3)
        (ringWitnessMem 2 [] 99) res ∧
      res.v = .int 2 ∧
      res.mem = ringWitnessMem 2 [] 99 ∧
      ringFifoRep w2PlacementWitness 3 [] res.mem :=
  w2Ring_fifo_pop_empty_witness

/-! ## Mutation rejection and positive controls -/

theorem ring_wrong_tail_mutation_rejected :
    FifoLayout.slotIndex .ring 2 1 3 = 0 ∧
    ringWrongTailIndex 2 1 3 = 1 ∧
    ringWrongTailIndex 2 1 3 < 3 ∧
    ringFifoRep w2PlacementWitness 3 [7, 9] (ringWitnessMem 2 [7, 9] 99) ∧
    w2SlotWord ringWrongTailMem w2PlacementWitness 0 = some 99 ∧
    w2SlotWord ringWrongTailMem w2PlacementWitness 1 = some 9 ∧
    w2SlotWord ringWrongTailMem w2PlacementWitness 2 = some 7 ∧
    w2SlotWord (ringWitnessMem 2 [7, 9] 99) w2PlacementWitness 0 = some 9 ∧
    ¬ ringFifoRep w2PlacementWitness 3 [7, 9] ringWrongTailMem :=
  check_ring_wrong_tail_mutation_rejected

theorem ring_full_push_control :
    ∃ res : SourceResult,
      Compare.Run w2RingProg "fifo_push"
        (w2PushArgs w2PlacementWitness 3 10)
        (ringWitnessMem 2 [7, 8, 9] 99) res ∧
      res.v = .int 1 ∧
      res.mem = ringWitnessMem 2 [7, 8, 9] 99 ∧
      ringFifoRep w2PlacementWitness 3 [7, 8, 9] res.mem :=
  w2Ring_fifo_push_full_witness

theorem ring_empty_pop_control :
    ∃ res : SourceResult,
      Compare.Run w2RingProg "fifo_pop"
        (w2PopArgs w2PlacementWitness 3)
        (ringWitnessMem 2 [] 99) res ∧
      res.v = .int 2 ∧
      res.mem = ringWitnessMem 2 [] 99 ∧
      ringFifoRep w2PlacementWitness 3 [] res.mem :=
  w2Ring_fifo_pop_empty_witness

/-! ## Assumption report -/

#print axioms w2Ring_ring_init_lookup
#print axioms w2Ring_ring_size_lookup
#print axioms w2Ring_ring_push_lookup
#print axioms w2Ring_ring_pop_lookup
#print axioms w2Ring_fifo_init_lookup
#print axioms w2Ring_fifo_size_lookup
#print axioms w2Ring_fifo_push_lookup
#print axioms w2Ring_fifo_pop_lookup
#print axioms ring_fifo_init_body
#print axioms ring_fifo_size_body
#print axioms ring_fifo_push_body
#print axioms ring_fifo_pop_body
#print axioms ring_fifo_init_wrapper_body
#print axioms ring_fifo_size_wrapper_body
#print axioms ring_fifo_push_wrapper_body
#print axioms ring_fifo_pop_wrapper_body
#print axioms ringFifoRep_shape
#print axioms ringFifoRep_head
#print axioms ring_slotIndex_injective
#print axioms ring_slotIndex_succ
#print axioms ringFifoRepAt_slotIndex_lt
#print axioms ringFifoRepAt_slotIndex_injective
#print axioms ringFifoRepAt_tail_lt
#print axioms ringFifoRepAt_tail_unoccupied
#print axioms ringFifoRepAt_push_layout
#print axioms ringFifoRepAt_pop_layout
#print axioms ringFifoRepAt_stale_irrelevant
#print axioms ringFifoRepAt_frame
#print axioms ringFifoRep_frame
#print axioms ringFifoRep_bounded
#print axioms ring_fifo_init_body_run_badCap
#print axioms ring_fifo_init_body_run_ok
#print axioms ring_fifo_push_body_run_ok
#print axioms ring_fifo_push_body_run_full
#print axioms ring_fifo_push_body_run_badCap
#print axioms ring_fifo_pop_body_run_ok
#print axioms ring_fifo_pop_body_run_empty
#print axioms ring_fifo_pop_body_run_badCap
#print axioms ring_fifo_size_body_run
#print axioms w2Ring_fifo_size_call
#print axioms w2Ring_fifo_push_call_ok
#print axioms w2Ring_fifo_push_call_full
#print axioms w2Ring_fifo_pop_call_ok
#print axioms w2Ring_fifo_pop_call_empty
#print axioms w2Ring_fifo_init_member
#print axioms w2Ring_fifo_size_member
#print axioms w2Ring_fifo_push_member
#print axioms w2Ring_fifo_pop_member
#print axioms ringBadCapPlacement_shape
#print axioms ringBadCapMem_valid
#print axioms ringWitnessMem_rep
#print axioms ringWitnessMem_head
#print axioms ringWitnessMem_count
#print axioms ringWitnessMem_slotWord
#print axioms w2Ring_fifo_init_ok_witness
#print axioms w2Ring_fifo_init_badCap_witness
#print axioms w2Ring_fifo_size_witness
#print axioms w2Ring_fifo_push_ok_witness
#print axioms w2Ring_fifo_push_full_witness
#print axioms w2Ring_fifo_push_badCap_witness
#print axioms w2Ring_fifo_pop_ok_witness
#print axioms w2Ring_fifo_pop_empty_witness
#print axioms w2Ring_fifo_pop_badCap_witness
#print axioms w2_layout_transfer_member
#print axioms w2_layout_transfer_run
#print axioms w2_fifo_replacement_all
#print axioms w2_shift_shift_replacement
#print axioms w2_shift_ring_replacement
#print axioms w2_ring_shift_replacement
#print axioms w2_ring_ring_replacement
#print axioms w2_public_replace_refl
#print axioms w2_public_replace_symm
#print axioms w2_public_replace_trans
#print axioms third_resource_preserved
#print axioms replacement_third_resource
#print axioms head_client_counterexample
#print axioms head_reading_client_violates_premise
#print axioms check_frozen_fifo_transfer_member
#print axioms check_frozen_fifo_transfer_run
#print axioms check_ringFifoRep_shape
#print axioms check_ringFifoRep_head
#print axioms check_ring_slotIndex_injective
#print axioms check_ring_slotIndex_succ
#print axioms check_ringFifoRepAt_slotIndex_lt
#print axioms check_ringFifoRepAt_slotIndex_injective
#print axioms check_ringFifoRepAt_tail_lt
#print axioms check_ringFifoRepAt_tail_unoccupied
#print axioms check_ringFifoRepAt_push_layout
#print axioms check_ringFifoRepAt_pop_layout
#print axioms check_ringFifoRepAt_stale_irrelevant
#print axioms check_ringFifoRepAt_frame
#print axioms check_ringFifoRep_frame
#print axioms check_ringFifoRep_bounded
#print axioms check_ring_fifo_push_body_run_ok
#print axioms check_ring_fifo_pop_body_run_ok
#print axioms check_w2Ring_fifo_init_member
#print axioms check_w2Ring_fifo_size_member
#print axioms check_w2Ring_fifo_push_member
#print axioms check_w2Ring_fifo_pop_member
#print axioms check_w2_layout_transfer_member
#print axioms check_w2_layout_transfer_run
#print axioms check_w2_fifo_replacement_all
#print axioms check_w2_shift_shift_replacement
#print axioms check_w2_shift_ring_replacement
#print axioms check_w2_ring_shift_replacement
#print axioms check_w2_ring_ring_replacement
#print axioms check_w2_public_replace_refl
#print axioms check_w2_public_replace_symm
#print axioms check_w2_public_replace_trans
#print axioms check_third_resource_preserved
#print axioms check_replacement_third_resource
#print axioms check_head_client_counterexample
#print axioms check_head_reading_client_violates_premise
#print axioms check_ring_wrong_tail_mutation_rejected
#print axioms check_ring_full_push_control
#print axioms check_ring_empty_pop_control
#print axioms ring_wrong_tail_mutation_rejected
#print axioms ring_full_push_control
#print axioms ring_empty_pop_control
#print axioms w2RingFifoRep
#print axioms w2Ring_fifo_source_ops
#print axioms w2Ring_fifo_dest_ops
#print axioms w2Ring_fifo_client_interface
#print axioms w2LayoutClientInterface

end Compare.CTT
