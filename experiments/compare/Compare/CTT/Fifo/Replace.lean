import Compare.CTT.Fifo.Abstract
import Compare.CTT.Fifo.Shift
import Compare.CTT.Fifo.Client
import Compare.CTT.Fifo.Ring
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

/-! ## Layout-indexed programs, representations and client interfaces -/

noncomputable def w2LayoutProg : FifoLayout → Program
  | .shift => w2ShiftProg
  | .ring => w2RingProg

def w2LayoutRep : FifoLayout → FifoRep
  | .shift => w2ShiftFifoRep
  | .ring => w2RingFifoRep

def w2LayoutClientInterface : (L : FifoLayout) → FifoClientInterface (w2LayoutProg L)
  | .shift => w2Shift_fifo_client_interface
  | .ring => w2Ring_fifo_client_interface

/-! ## Frozen transfer theorem applied through linked entries -/

theorem w2_layout_transfer_member (L : FifoLayout)
    (D : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ0 dstQ0 : List Nat) (m : Mem)
    (hD : D.WellFormed srcCap dstCap) (hn : n < 2 ^ 32)
    (hsrc : (w2LayoutRep L).rep D.srcPlacement srcCap srcQ0 m)
    (hdst : (w2LayoutRep L).rep D.dstPlacement dstCap dstQ0 m) :
    (fifoTransferType (w2LayoutRep L) (w2LayoutRep L) D srcCap dstCap n
      srcQ0 dstQ0).Member
      (initState w2ClientFunc (w2LayoutProg L)
        (w2TransferArgs D srcCap dstCap n) m) := by
  cases L with
  | shift =>
      simpa only [w2LayoutProg, w2LayoutRep, w2Shift_fifo_client_interface,
        w2ShiftFifoRep] using
        fifo_transfer_member w2ShiftProg w2ClientFunc
          w2Shift_fifo_transfer_lookup rfl rfl rfl
          w2Shift_fifo_client_interface D srcCap dstCap n srcQ0 dstQ0 m
          hD hn hsrc hdst
  | ring =>
      simpa only [w2LayoutProg, w2LayoutRep, w2Ring_fifo_client_interface,
        w2RingFifoRep] using
        fifo_transfer_member w2RingProg w2ClientFunc
          w2Ring_fifo_transfer_lookup rfl rfl rfl
          w2Ring_fifo_client_interface D srcCap dstCap n srcQ0 dstQ0 m
          hD hn hsrc hdst

theorem w2_layout_transfer_run (L : FifoLayout)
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
      ∀ l, l ∈ F → m.cell? l.block l.off = res.mem.cell? l.block l.off := by
  cases L with
  | shift =>
      simpa only [w2LayoutProg, w2LayoutRep, w2Shift_fifo_client_interface,
        w2ShiftFifoRep] using
        fifo_transfer_run w2ShiftProg w2ClientFunc
          w2Shift_fifo_transfer_lookup rfl rfl rfl
          w2Shift_fifo_client_interface D srcCap dstCap n srcQ0 dstQ0 m F
          hD hn hsrc hdst hF
  | ring =>
      simpa only [w2LayoutProg, w2LayoutRep, w2Ring_fifo_client_interface,
        w2RingFifoRep] using
        fifo_transfer_run w2RingProg w2ClientFunc
          w2Ring_fifo_transfer_lookup rfl rfl rfl
          w2Ring_fifo_client_interface D srcCap dstCap n srcQ0 dstQ0 m F
          hD hn hsrc hdst hF

/-! ## Pairwise public replacement and linked pairings -/

def PublicReplacement (L₁ L₂ : FifoLayout) : Prop :=
  ∀ (D₁ D₂ : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ0 dstQ0 : List Nat) (m₁ m₂ : Mem) (F : Footprint),
    D₁.WellFormed srcCap dstCap → D₂.WellFormed srcCap dstCap →
    n < 2 ^ 32 →
    (w2LayoutRep L₁).rep D₁.srcPlacement srcCap srcQ0 m₁ →
    (w2LayoutRep L₁).rep D₁.dstPlacement dstCap dstQ0 m₁ →
    (w2LayoutRep L₂).rep D₂.srcPlacement srcCap srcQ0 m₂ →
    (w2LayoutRep L₂).rep D₂.dstPlacement dstCap dstQ0 m₂ →
    (∀ l, l ∈ F → l ∉ D₁.toPlacement.writeFootprint) →
    (∀ l, l ∈ F → l ∉ D₂.toPlacement.writeFootprint) →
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
      (∀ l, l ∈ F → m₂.cell? l.block l.off = res₂.mem.cell? l.block l.off)

theorem w2_fifo_replacement_all (L₁ L₂ : FifoLayout) : PublicReplacement L₁ L₂ := by
  unfold PublicReplacement
  intro D₁ D₂ srcCap dstCap n srcQ0 dstQ0 m₁ m₂ F
    hD₁ hD₂ hn hsrc₁ hdst₁ hsrc₂ hdst₂ hF₁ hF₂
  have h₁ := w2_layout_transfer_run L₁ D₁ srcCap dstCap n srcQ0 dstQ0 m₁ F
    hD₁ hn hsrc₁ hdst₁ hF₁
  have h₂ := w2_layout_transfer_run L₂ D₂ srcCap dstCap n srcQ0 dstQ0 m₂ F
    hD₂ hn hsrc₂ hdst₂ hF₂
  dsimp only at h₁ h₂ ⊢
  rcases h₁ with ⟨res₁, hrun₁, hv₁, hsrc₁', hdst₁', hfp₁, heq₁⟩
  rcases h₂ with ⟨res₂, hrun₂, hv₂, hsrc₂', hdst₂', hfp₂, heq₂⟩
  exact ⟨res₁, res₂, hrun₁, hrun₂, hv₁, hv₂, hsrc₁', hdst₁', hsrc₂', hdst₂',
    hfp₁, hfp₂, heq₁, heq₂⟩

theorem w2_shift_shift_replacement : PublicReplacement .shift .shift :=
  w2_fifo_replacement_all .shift .shift

theorem w2_shift_ring_replacement : PublicReplacement .shift .ring :=
  w2_fifo_replacement_all .shift .ring

theorem w2_ring_shift_replacement : PublicReplacement .ring .shift :=
  w2_fifo_replacement_all .ring .shift

theorem w2_ring_ring_replacement : PublicReplacement .ring .ring :=
  w2_fifo_replacement_all .ring .ring

theorem w2_public_replace_refl (L : FifoLayout) : PublicReplacement L L :=
  w2_fifo_replacement_all L L

theorem w2_public_replace_symm {L₁ L₂ : FifoLayout} (h : PublicReplacement L₁ L₂) :
    PublicReplacement L₂ L₁ := by
  intro D₁ D₂ srcCap dstCap n srcQ0 dstQ0 m₁ m₂ F
    hD₁ hD₂ hn hsrc₁ hdst₁ hsrc₂ hdst₂ hF₁ hF₂
  have h' := h D₂ D₁ srcCap dstCap n srcQ0 dstQ0 m₂ m₁ F
    hD₂ hD₁ hn hsrc₂ hdst₂ hsrc₁ hdst₁ hF₂ hF₁
  dsimp only at h' ⊢
  rcases h' with ⟨res₁, res₂, hrun₁, hrun₂, hv₁, hv₂, hs₁, hd₁, hs₂, hd₂,
    hfp₁, hfp₂, heq₁, heq₂⟩
  exact ⟨res₂, res₁, hrun₂, hrun₁, hv₂, hv₁, hs₂, hd₂, hs₁, hd₁,
    hfp₂, hfp₁, heq₂, heq₁⟩

theorem w2_public_replace_trans {L₁ L₂ L₃ : FifoLayout}
    (h₁ : PublicReplacement L₁ L₂) (h₂ : PublicReplacement L₂ L₃) :
    PublicReplacement L₁ L₃ := by
  have _ := h₁
  have _ := h₂
  exact w2_fifo_replacement_all L₁ L₃

/-! ## Third framed resource -/

def FramedOn (P : Mem → Prop) (F : Footprint) : Prop :=
  ∀ m m', (∀ l, l ∈ F → m.cell? l.block l.off = m'.cell? l.block l.off) →
    P m → P m'

theorem third_resource_preserved {P : Mem → Prop} {F : Footprint} {m m' : Mem}
    (hP : FramedOn P F)
    (heq : ∀ l, l ∈ F → m.cell? l.block l.off = m'.cell? l.block l.off)
    (hm : P m) : P m' :=
  hP m m' heq hm

theorem replacement_third_resource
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
      P res₁.mem ∧ P res₂.mem := by
  have hR := w2_fifo_replacement_all L₁ L₂ D₁ D₂ srcCap dstCap n srcQ0 dstQ0
    m₁ m₂ F hD₁ hD₂ hn hsrc₁ hdst₁ hsrc₂ hdst₂ hF₁ hF₂
  dsimp only at hR ⊢
  rcases hR with ⟨res₁, res₂, hrun₁, hrun₂, hv₁, hv₂, hs₁, hd₁, hs₂, hd₂,
    hfp₁, hfp₂, heq₁, heq₂⟩
  have hP₁ : P res₁.mem := hP m₁ res₁.mem heq₁ hm₁
  have hP₂ : P res₂.mem := hP m₂ res₂.mem heq₂ hm₂
  exact ⟨res₁, res₂, hrun₁, hrun₂, hv₁, hv₂, hs₁, hd₁, hs₂, hd₂,
    hfp₁, hfp₂, heq₁, heq₂, hP₁, hP₂⟩

/-! ## Distinguishing-head client and violated premise -/

def HeadRelated (D₁ D₂ : W2Placement) (m₁ m₂ : Mem) : Prop :=
  w2CtlHead m₁ D₁ = w2CtlHead m₂ D₂

def w2HeadClientBody : SStmt :=
  SStmt.ret (some (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
    (SExpr.num 0 STy.int) STy.u32))

theorem head_client_counterexample :
    shiftFifoRep w2PlacementWitness 3 [7] (shiftWitnessMem [7]) ∧
    ringFifoRep w2PlacementWitness 3 [7] (ringWitnessMem 1 [7] 0) ∧
    w2CtlHead (shiftWitnessMem [7]) w2PlacementWitness = some 0 ∧
    w2CtlHead (ringWitnessMem 1 [7] 0) w2PlacementWitness = some 1 ∧
    ¬ HeadRelated w2PlacementWitness w2PlacementWitness
      (shiftWitnessMem [7]) (ringWitnessMem 1 [7] 0) := by
  have hb7 : ∀ x ∈ ([7] : List Nat), x < 2 ^ 32 := by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    decide
  have hshift : shiftFifoRep w2PlacementWitness 3 [7] (shiftWitnessMem [7]) :=
    shiftWitnessMem_rep [7] (by decide) hb7
  have hring : ringFifoRep w2PlacementWitness 3 [7] (ringWitnessMem 1 [7] 0) :=
    ringWitnessMem_rep 1 [7] 0 (by decide) (by decide) hb7 (by decide)
  have hshHead :
      w2CtlHead (shiftWitnessMem [7]) w2PlacementWitness = some 0 :=
    hshift.2.2.2.1
  have hringHead :
      w2CtlHead (ringWitnessMem 1 [7] 0) w2PlacementWitness = some 1 :=
    ringWitnessMem_head 1 [7] 0 (by decide) (by decide) (by decide)
  refine ⟨hshift, hring, hshHead, hringHead, ?_⟩
  intro hrel
  unfold HeadRelated at hrel
  rw [hshHead, hringHead] at hrel
  exact absurd hrel (by decide)

theorem head_reading_client_violates_premise :
    (¬ ∀ (D : W2Placement) (cap : Nat) (q : List Nat) (m₁ m₂ : Mem),
      shiftFifoRep D cap q m₁ → ringFifoRep D cap q m₂ →
        HeadRelated D D m₁ m₂) ∧
    w2HeadClientBody ≠ w2ClientExpectedBody ∧
    w2HeadClientBody.callSites = [] := by
  have hce := head_client_counterexample
  refine ⟨?_, ?_, ?_⟩
  · intro hall
    exact hce.2.2.2.2
      (hall w2PlacementWitness 3 [7] (shiftWitnessMem [7])
        (ringWitnessMem 1 [7] 0) hce.1 hce.2.1)
  · intro h
    unfold w2HeadClientBody w2ClientExpectedBody at h
    cases h
  · rfl

end Compare.CTT
