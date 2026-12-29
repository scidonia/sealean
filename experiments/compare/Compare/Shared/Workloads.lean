import Compare.Shared.Statements
import Compare.Shared.LowLevel
import Compare.Shared.SourceBinding
import Sealean.C.Source.Program

namespace Compare

open Sealean Sealean.C.Source Sealean.Contracts Sealean.External

structure W0Placement where
  word : Region
  sentinel : Region
deriving Repr, DecidableEq

namespace W0Placement
def toPlacement (D : W0Placement) : Placement :=
  { writable := [D.word], readable := [D.sentinel], scratch := [] }
def WellFormed (D : W0Placement) : Prop :=
  D.word.len = 4 ∧ D.word.off % 4 = 0 ∧ D.sentinel.len = 4 ∧
    D.word.Disjoint D.sentinel
end W0Placement

structure W1Placement where
  a : Region
  b : Region
deriving Repr, DecidableEq

namespace W1Placement
def toPlacement (D : W1Placement) : Placement :=
  { writable := [D.a, D.b], readable := [], scratch := [] }
def WellFormed (D : W1Placement) : Prop :=
  D.a.len = 4 ∧ D.a.off % 4 = 0 ∧ D.b.len = 4 ∧ D.b.off % 4 = 0 ∧
    D.a.Disjoint D.b
end W1Placement

structure W2Placement where
  slots : Region
  ctrl : Region
  tmp : Region
deriving Repr, DecidableEq

namespace W2Placement
def toPlacement (D : W2Placement) : Placement :=
  { writable := [D.slots, D.ctrl], readable := [], scratch := [D.tmp] }
def WellFormed (cap : Nat) (D : W2Placement) : Prop :=
  0 < cap ∧ cap < 2 ^ 31 ∧ D.slots.len = 4 * cap ∧ D.slots.off % 4 = 0 ∧
    D.ctrl.len = 8 ∧ D.ctrl.off % 4 = 0 ∧
    D.tmp.len = 4 ∧ D.tmp.off % 4 = 0 ∧
    D.slots.Disjoint D.ctrl ∧ D.slots.Disjoint D.tmp ∧ D.ctrl.Disjoint D.tmp
end W2Placement

/-- W0 contract: read word `x`, store `x + n` modulo 2^32, return it, preserve
sentinel and all memory outside the word footprint; bound `n < 2^32 - 1`. -/
def w0Contract (D : W0Placement) : SequentialContract :=
  { pre := fun args m =>
      D.WellFormed ∧ D.toPlacement.Valid m ∧
      match args with
      | [.ptr wb wo, .ptr sb so, .int n] =>
          wb = D.word.block ∧ wo = D.word.off ∧
          sb = D.sentinel.block ∧ so = D.sentinel.off ∧
          0 ≤ n ∧ n < (2 : Int) ^ 32 - 1 ∧
          ∃ x : Nat, wordAt m D.word = some x
      | _ => False
    post := fun args m v m' =>
      match args with
      | [.ptr wb wo, .ptr sb so, .int n] =>
          ∃ x : Nat, wordAt m D.word = some x ∧
            wordAt m' D.word = some (word32 ((x : Int) + n)) ∧
            v = word32Val ((x : Int) + n) ∧
            m.cell? D.sentinel.block D.sentinel.off =
              m'.cell? D.sentinel.block D.sentinel.off
      | _ => False
    footprint := D.word.footprint
    faults := []
    assumptions := [] }

/-- W1 shared contract for both transfer entries: move `n` units from `a` to
`b`, preserving sum, with `n ≤ x` and boundary-sum condition `x + y < 2^32`. -/
def w1Contract (D : W1Placement) : SequentialContract :=
  { pre := fun args m =>
      D.WellFormed ∧ D.toPlacement.Valid m ∧
      match args with
      | [.ptr ab ao, .ptr bb bo, .int n] =>
          ab = D.a.block ∧ ao = D.a.off ∧ bb = D.b.block ∧ bo = D.b.off ∧
          0 ≤ n ∧ n < (2 : Int) ^ 32 ∧
          ∃ x y : Nat, wordAt m D.a = some x ∧ wordAt m D.b = some y ∧
            x + y < 2 ^ 32 ∧ n.toNat ≤ x
      | _ => False
    post := fun args m v m' =>
      match args with
      | [.ptr _ _, .ptr _ _, .int n] =>
          ∃ x y : Nat, wordAt m D.a = some x ∧ wordAt m D.b = some y ∧
            wordAt m' D.a = some (x - n.toNat) ∧
            wordAt m' D.b = some (y + n.toNat) ∧ v = .undef
      | _ => False
    footprint := D.a.footprint.union D.b.footprint
    faults := []
    assumptions := [] }

inductive FifoLayout where
  | shift
  | ring
deriving Repr, DecidableEq

inductive FifoStatus where
  | ok
  | full
  | empty
  | badCapacity
deriving Repr, DecidableEq

def FifoStatus.code : FifoStatus → Nat
  | .ok => 0 | .full => 1 | .empty => 2 | .badCapacity => 3

def FifoStatus.ofCode : Nat → Option FifoStatus
  | 0 => some .ok | 1 => some .full | 2 => some .empty
  | 3 => some .badCapacity | _ => none

def fifoSize (q : List Nat) : Nat := q.length

def fifoPush (cap : Nat) (q : List Nat) (v : Nat) : FifoStatus × List Nat :=
  if cap = 0 then (.badCapacity, q)
  else if q.length < cap then (.ok, q ++ [v]) else (.full, q)

def fifoPop (cap : Nat) (q : List Nat) :
    FifoStatus × Option Nat × List Nat :=
  if cap = 0 then (.badCapacity, none, q)
  else match q with
    | [] => (.empty, none, q)
    | v :: rest => (.ok, some v, rest)

def fifoTransferAux (fuel srcCap dstCap : Nat) (src dst : List Nat) :
    Nat × List Nat × List Nat :=
  match fuel with
  | 0 => (0, src, dst)
  | k + 1 =>
      if src.isEmpty || dst.length >= dstCap then (0, src, dst)
      else match fifoPop srcCap src with
        | (.ok, some v, src') =>
            match fifoPush dstCap dst v with
            | (.ok, dst') =>
                let (m, s, d) := fifoTransferAux k srcCap dstCap src' dst'
                (m + 1, s, d)
            | _ => (0, src, dst)
        | _ => (0, src, dst)

def fifoTransfer (srcCap dstCap n : Nat) (src dst : List Nat) :
    Nat × List Nat × List Nat :=
  fifoTransferAux n srcCap dstCap src dst

def FifoLayout.slotIndex : FifoLayout → Nat → Nat → Nat → Nat
  | .shift, _, j, _ => j
  | .ring, head, j, cap => (head + j) % cap

inductive W2Op where
  | init | size | push | pop | transfer
deriving Repr, DecidableEq

def W2Op.name : W2Op → String
  | .init => "fifo_init" | .size => "fifo_size" | .push => "fifo_push"
  | .pop => "fifo_pop" | .transfer => "fifo_transfer"

def w2OpSig (op : W2Op) : List STy × STy :=
  match op with
  | .init => ([.ptr .u32, .ptr .u32, .u32], .u32)
  | .size => ([.ptr .u32], .u32)
  | .push => ([.ptr .u32, .ptr .u32, .u32, .u32], .u32)
  | .pop => ([.ptr .u32, .ptr .u32, .u32, .ptr .u32], .u32)
  | .transfer =>
      ([.ptr .u32, .ptr .u32, .u32, .ptr .u32, .ptr .u32, .u32,
        .ptr .u32, .u32], .u32)

theorem fifoPush_ok_spec {cap : Nat} {q : List Nat} {v : Nat}
    (h : (fifoPush cap q v).1 = .ok) :
    (fifoPush cap q v).2 = q ++ [v] ∧ (fifoPush cap q v).2.length = q.length + 1 := by
  unfold fifoPush at h ⊢
  by_cases h0 : cap = 0
  · rw [if_pos h0] at h
    cases h
  · rw [if_neg h0] at h ⊢
    by_cases hlt : q.length < cap
    · rw [if_pos hlt] at h ⊢
      exact ⟨rfl, by simp⟩
    · rw [if_neg hlt] at h
      cases h

theorem fifoPush_full_spec {cap : Nat} {q : List Nat} {v : Nat}
    (h : (fifoPush cap q v).1 = .full) : (fifoPush cap q v).2 = q := by
  unfold fifoPush at h ⊢
  by_cases h0 : cap = 0
  · rw [if_pos h0] at h
    cases h
  · rw [if_neg h0] at h ⊢
    by_cases hlt : q.length < cap
    · rw [if_pos hlt] at h
      cases h
    · rw [if_neg hlt] at h ⊢

theorem fifoPush_badCap_spec {q : List Nat} {v : Nat} :
    fifoPush 0 q v = (.badCapacity, q) := by
  simp [fifoPush]

theorem fifoPop_ok_spec {cap : Nat} {q : List Nat} {v : Nat}
    {rest : List Nat} (h : fifoPop cap q = (.ok, some v, rest)) :
    q = v :: rest := by
  unfold fifoPop at h
  by_cases h0 : cap = 0
  · rw [if_pos h0] at h
    cases h
  · rw [if_neg h0] at h
    cases q with
    | nil => simp at h
    | cons w ws =>
        dsimp at h
        injection h with _ htail
        injection htail with hv hrest
        injection hv with hv'
        subst hv'
        subst hrest
        rfl

theorem fifoPop_empty_spec {cap : Nat} {q : List Nat}
    (h : (fifoPop cap q).1 = .empty) : (fifoPop cap q).2.2 = q := by
  unfold fifoPop at h ⊢
  by_cases h0 : cap = 0
  · rw [if_pos h0] at h
    cases h
  · rw [if_neg h0] at h ⊢
    cases q with
    | nil => rfl
    | cons _ _ => simp at h

theorem fifoPop_badCap_spec (q : List Nat) :
    fifoPop 0 q = (.badCapacity, none, q) := by
  simp [fifoPop]

theorem fifoTransfer_zero (srcCap dstCap : Nat) (src dst : List Nat) :
    fifoTransfer srcCap dstCap 0 src dst = (0, src, dst) := by
  rfl

theorem ring_slotIndex_lt (head j cap : Nat) (hcap : 0 < cap) :
    (FifoLayout.slotIndex .ring head j cap) < cap := by
  simp only [FifoLayout.slotIndex]
  exact Nat.mod_lt (head + j) hcap

theorem shift_slotIndex_eq (head j cap : Nat) :
    FifoLayout.slotIndex .shift head j cap = j := by
  rfl

def w0PlacementWitness : W0Placement := { word := ⟨1, 0, 4⟩, sentinel := ⟨1, 4, 4⟩ }

private theorem region_disjoint_by_blocks {b₁ o₁ l₁ b₂ o₂ l₂ : Nat} (h : b₁ ≠ b₂) :
    (⟨b₁, o₁, l₁⟩ : Region).Disjoint ⟨b₂, o₂, l₂⟩ := by
  intro l hl hs
  unfold Region.footprint at hl hs
  dsimp only at hl hs
  rw [Footprint.mem_range_iff] at hl hs
  exact h (hl.1.symm.trans hs.1)

private theorem region_disjoint_adjacent {b o₁ l₁ o₂ l₂ : Nat}
    (h : o₁ + l₁ ≤ o₂) :
    (⟨b, o₁, l₁⟩ : Region).Disjoint ⟨b, o₂, l₂⟩ := by
  intro l hl hs
  unfold Region.footprint at hl hs
  dsimp only at hl hs
  rw [Footprint.mem_range_iff] at hl hs
  exact (Nat.not_lt.mpr (Nat.le_trans h hs.2.1)) hl.2.2

theorem w0Placement_witness : w0PlacementWitness.WellFormed := by
  refine ⟨rfl, by decide, rfl, ?_⟩
  exact region_disjoint_adjacent (b := 1) (o₁ := 0) (l₁ := 4)
    (o₂ := 4) (l₂ := 4) (by decide)

def w1PlacementWitness : W1Placement := { a := ⟨1, 0, 4⟩, b := ⟨1, 4, 4⟩ }

theorem w1Placement_witness : w1PlacementWitness.WellFormed := by
  refine ⟨rfl, by decide, rfl, by decide, ?_⟩
  exact region_disjoint_adjacent (b := 1) (o₁ := 0) (l₁ := 4)
    (o₂ := 4) (l₂ := 4) (by decide)

def w2PlacementWitness : W2Placement :=
  { slots := ⟨1, 0, 12⟩, ctrl := ⟨2, 0, 8⟩, tmp := ⟨3, 0, 4⟩ }

theorem w2Placement_witness : w2PlacementWitness.WellFormed 3 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_, ?_⟩
  · exact region_disjoint_by_blocks (b₁ := 1) (b₂ := 2) (by decide)
  · exact region_disjoint_by_blocks (b₁ := 1) (b₂ := 3) (by decide)
  · exact region_disjoint_by_blocks (b₁ := 2) (b₂ := 3) (by decide)

theorem fifoPush_witness : fifoPush 1 [] 7 = (.ok, [7]) := by
  decide

def hasWhile : SStmt → Bool
  | .skip => false
  | .seq a b => hasWhile a || hasWhile b
  | .decl _ _ _ => false
  | .declCell _ _ => false
  | .declArray _ _ _ _ => false
  | .block body => hasWhile body
  | .assign _ _ => false
  | .ite _ t e => hasWhile t || hasWhile e
  | .loop _ _ => true
  | .ret _ => false
  | .call _ _ _ => false
  | .externCall _ _ _ => false

def hasIf : SStmt → Bool
  | .skip => false
  | .seq a b => hasIf a || hasIf b
  | .decl _ _ _ => false
  | .declCell _ _ => false
  | .declArray _ _ _ _ => false
  | .block body => hasIf body
  | .assign _ _ => false
  | .ite _ _ _ => true
  | .loop _ body => hasIf body
  | .ret _ => false
  | .call _ _ _ => false
  | .externCall _ _ _ => false

def hasDerefAssign (x : String) : SStmt → Bool
  | .skip => false
  | .seq a b => hasDerefAssign x a || hasDerefAssign x b
  | .decl _ _ _ => false
  | .declCell _ _ => false
  | .declArray _ _ _ _ => false
  | .block body => hasDerefAssign x body
  | .assign (.index (.var y (.ptr .u32)) (.num 0 .int) .u32) _ => y == x
  | .assign _ _ => false
  | .ite _ t e => hasDerefAssign x t || hasDerefAssign x e
  | .loop _ body => hasDerefAssign x body
  | .ret _ => false
  | .call _ _ _ => false
  | .externCall _ _ _ => false

def exprHasModBy (v : String) : SExpr → Bool
  | .num _ _ => false
  | .hexNum _ _ => false
  | .var _ _ => false
  | .index a i _ => exprHasModBy v a || exprHasModBy v i
  | .un _ a _ => exprHasModBy v a
  | .arith .mod a b _ =>
      (match b with
       | .var y _ => y == v
       | _ => false) || exprHasModBy v a || exprHasModBy v b
  | .arith _ a b _ => exprHasModBy v a || exprHasModBy v b
  | .cmp _ a b => exprHasModBy v a || exprHasModBy v b
  | .ptrCmp _ a b => exprHasModBy v a || exprHasModBy v b
  | .land a b => exprHasModBy v a || exprHasModBy v b
  | .lor a b => exprHasModBy v a || exprHasModBy v b
  | .cond c a b _ =>
      exprHasModBy v c || exprHasModBy v a || exprHasModBy v b
  | .shift _ a b _ => exprHasModBy v a || exprHasModBy v b
  | .cast a _ => exprHasModBy v a
  | .addrOfIndex a i _ => exprHasModBy v a || exprHasModBy v i
  | .fieldLoad base _ _ _ => exprHasModBy v base
  | .addrOfField base _ _ _ => exprHasModBy v base
  | .decay base _ _ _ => exprHasModBy v base
  | .memcmp a b _ => exprHasModBy v a || exprHasModBy v b
  | .bswap32 a => exprHasModBy v a
  | .sizeofType _ => false
  | .sizeofExpr e => exprHasModBy v e
  | .alignofType _ => false
  | .offsetofField _ _ _ => false
  | .undef _ => false

private def lvalueHasModBy (v : String) : SLValue → Bool
  | .var _ _ => false
  | .index a i _ => exprHasModBy v a || exprHasModBy v i

def stmtHasModBy (v : String) : SStmt → Bool
  | .skip => false
  | .seq a b => stmtHasModBy v a || stmtHasModBy v b
  | .decl _ _ init => exprHasModBy v init
  | .declCell _ _ => false
  | .declArray _ _ _ init =>
      match init with
      | none => false
      | some xs => xs.any (exprHasModBy v)
  | .block body => stmtHasModBy v body
  | .assign lv rhs => lvalueHasModBy v lv || exprHasModBy v rhs
  | .ite c t e =>
      exprHasModBy v c || stmtHasModBy v t || stmtHasModBy v e
  | .loop c body => exprHasModBy v c || stmtHasModBy v body
  | .ret e =>
      match e with
      | none => false
      | some e => exprHasModBy v e
  | .call _ args _ => args.any (exprHasModBy v)
  | .externCall _ args _ => args.any (exprHasModBy v)

-- Golden bodies transcribed from the emitted terms; exact sequence/expr nodes.
def w0ExpectedBody : SStmt :=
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
          (SExpr.var "y" STy.u32))
        (SStmt.ret (some (SExpr.var "y" STy.u32)))))

def w1OneExpectedBody : SStmt :=
  SStmt.seq
    (SStmt.decl "i" STy.u32 (SExpr.num 0 STy.int))
    (SStmt.seq
      (SStmt.loop
        (SExpr.cmp SCmpOp.lt (SExpr.var "i" STy.u32)
          (SExpr.var "n" STy.u32))
        (SStmt.seq
          (SStmt.assign
            (SLValue.index (SExpr.var "a" (STy.ptr STy.u32))
              (SExpr.num 0 STy.int) STy.u32)
            (SExpr.arith SArithOp.sub
              (SExpr.index (SExpr.var "a" (STy.ptr STy.u32))
                (SExpr.num 0 STy.int) STy.u32)
              (SExpr.num 1 STy.int) STy.u32))
          (SStmt.seq
            (SStmt.assign
              (SLValue.index (SExpr.var "b" (STy.ptr STy.u32))
                (SExpr.num 0 STy.int) STy.u32)
              (SExpr.arith SArithOp.add
                (SExpr.index (SExpr.var "b" (STy.ptr STy.u32))
                  (SExpr.num 0 STy.int) STy.u32)
                (SExpr.num 1 STy.int) STy.u32))
            (SStmt.assign (SLValue.var "i" STy.u32)
              (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
                (SExpr.num 1 STy.int) STy.u32)))))
      (SStmt.ret none))

def w1TwoExpectedBody : SStmt :=
  SStmt.seq
    (SStmt.decl "i" STy.u32 (SExpr.num 0 STy.int))
    (SStmt.seq
      (SStmt.loop
        (SExpr.cmp SCmpOp.lt
          (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
            (SExpr.num 1 STy.int) STy.u32)
          (SExpr.var "n" STy.u32))
        (SStmt.seq
          (SStmt.assign
            (SLValue.index (SExpr.var "a" (STy.ptr STy.u32))
              (SExpr.num 0 STy.int) STy.u32)
            (SExpr.arith SArithOp.sub
              (SExpr.index (SExpr.var "a" (STy.ptr STy.u32))
                (SExpr.num 0 STy.int) STy.u32)
              (SExpr.num 2 STy.int) STy.u32))
          (SStmt.seq
            (SStmt.assign
              (SLValue.index (SExpr.var "b" (STy.ptr STy.u32))
                (SExpr.num 0 STy.int) STy.u32)
              (SExpr.arith SArithOp.add
                (SExpr.index (SExpr.var "b" (STy.ptr STy.u32))
                  (SExpr.num 0 STy.int) STy.u32)
                (SExpr.num 2 STy.int) STy.u32))
            (SStmt.assign (SLValue.var "i" STy.u32)
              (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
                (SExpr.num 2 STy.int) STy.u32)))))
      (SStmt.seq
        (SStmt.ite
          (SExpr.cmp SCmpOp.lt (SExpr.var "i" STy.u32)
            (SExpr.var "n" STy.u32))
          (SStmt.seq
            (SStmt.assign
              (SLValue.index (SExpr.var "a" (STy.ptr STy.u32))
                (SExpr.num 0 STy.int) STy.u32)
              (SExpr.arith SArithOp.sub
                (SExpr.index (SExpr.var "a" (STy.ptr STy.u32))
                  (SExpr.num 0 STy.int) STy.u32)
                (SExpr.num 1 STy.int) STy.u32))
            (SStmt.seq
              (SStmt.assign
                (SLValue.index (SExpr.var "b" (STy.ptr STy.u32))
                  (SExpr.num 0 STy.int) STy.u32)
                (SExpr.arith SArithOp.add
                  (SExpr.index (SExpr.var "b" (STy.ptr STy.u32))
                    (SExpr.num 0 STy.int) STy.u32)
                  (SExpr.num 1 STy.int) STy.u32))
              (SStmt.assign (SLValue.var "i" STy.u32)
                (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32)
                  (SExpr.num 1 STy.int) STy.u32))))
          SStmt.skip)
        (SStmt.ret none)))

def w2ClientExpectedBody : SStmt :=
  SStmt.seq
    (SStmt.decl "i" STy.u32 (SExpr.num 0 STy.int))
    (SStmt.seq
      (SStmt.decl "st" STy.u32 (SExpr.num 0 STy.int))
      (SStmt.seq
        (SStmt.decl "sz" STy.u32 (SExpr.num 0 STy.int))
        (SStmt.seq
          (SStmt.loop
            (SExpr.cmp SCmpOp.lt (SExpr.var "i" STy.u32)
              (SExpr.var "n" STy.u32))
            (SStmt.seq
              (SStmt.call "fifo_size"
                [SExpr.var "dst_ctrl" (STy.ptr STy.u32)]
                (some ("sz", STy.u32)))
              (SStmt.seq
                (SStmt.ite
                  (SExpr.cmp SCmpOp.ge (SExpr.var "sz" STy.u32)
                    (SExpr.var "dst_cap" STy.u32))
                  (SStmt.ret (some (SExpr.var "i" STy.u32)))
                  SStmt.skip)
                (SStmt.seq
                  (SStmt.call "fifo_pop"
                    [SExpr.var "src_slots" (STy.ptr STy.u32),
                     SExpr.var "src_ctrl" (STy.ptr STy.u32),
                     SExpr.var "src_cap" STy.u32,
                     SExpr.var "tmp" (STy.ptr STy.u32)]
                    (some ("st", STy.u32)))
                  (SStmt.seq
                    (SStmt.ite
                      (SExpr.cmp SCmpOp.ne (SExpr.var "st" STy.u32)
                        (SExpr.num 0 STy.int))
                      (SStmt.ret (some (SExpr.var "i" STy.u32)))
                      SStmt.skip)
                    (SStmt.seq
                      (SStmt.call "fifo_push"
                        [SExpr.var "dst_slots" (STy.ptr STy.u32),
                         SExpr.var "dst_ctrl" (STy.ptr STy.u32),
                         SExpr.var "dst_cap" STy.u32,
                         SExpr.index (SExpr.var "tmp" (STy.ptr STy.u32))
                           (SExpr.num 0 STy.int) STy.u32]
                        (some ("st", STy.u32)))
                      (SStmt.seq
                        (SStmt.ite
                          (SExpr.cmp SCmpOp.ne
                            (SExpr.var "st" STy.u32)
                            (SExpr.num 0 STy.int))
                          (SStmt.ret (some (SExpr.var "i" STy.u32)))
                          SStmt.skip)
                        (SStmt.assign (SLValue.var "i" STy.u32)
                          (SExpr.arith SArithOp.add
                            (SExpr.var "i" STy.u32)
                            (SExpr.num 1 STy.int) STy.u32)))))))))
          (SStmt.ret (some (SExpr.var "i" STy.u32))))))

theorem w0_body : bodyOf w0Prog "w0" = w0ExpectedBody := rfl

theorem w1_one_body : bodyOf w1Prog "transfer_one" = w1OneExpectedBody := rfl

theorem w1_two_body : bodyOf w1Prog "transfer_two" = w1TwoExpectedBody := rfl

theorem w2_client_body_shift :
    bodyOf w2ShiftProg "fifo_transfer" = w2ClientExpectedBody := rfl

theorem w2_client_body_ring :
    bodyOf w2RingProg "fifo_transfer" = w2ClientExpectedBody := rfl

theorem w2_client_ast_identical :
    bodyOf w2ShiftProg "fifo_transfer" = bodyOf w2RingProg "fifo_transfer" := by
  rw [w2_client_body_shift, w2_client_body_ring]

theorem w0_lookup_sig :
    lookupSig? w0Prog "w0" = some ([.ptr .u32, .ptr .u32, .u32], .u32) := by
  decide

theorem w1_one_lookup_sig :
    lookupSig? w1Prog "transfer_one" = some ([.ptr .u32, .ptr .u32, .u32], .void) := by
  decide

theorem w1_two_lookup_sig :
    lookupSig? w1Prog "transfer_two" = some ([.ptr .u32, .ptr .u32, .u32], .void) := by
  decide

theorem w1_names : programNames w1Prog = ["transfer_one", "transfer_two"] := by
  decide

theorem w2Shift_names :
    programNames w2ShiftProg =
      ["shift_fifo_init", "shift_fifo_size", "shift_fifo_push", "shift_fifo_pop",
       "fifo_init", "fifo_size", "fifo_push", "fifo_pop", "fifo_transfer"] := by
  decide

theorem w2Ring_names :
    programNames w2RingProg =
      ["ring_fifo_init", "ring_fifo_size", "ring_fifo_push", "ring_fifo_pop",
       "fifo_init", "fifo_size", "fifo_push", "fifo_pop", "fifo_transfer"] := by
  decide

theorem w2Shift_call_targets :
    programCallTargets w2ShiftProg =
      ["shift_fifo_init", "shift_fifo_size", "shift_fifo_push", "shift_fifo_pop",
       "fifo_size", "fifo_push", "fifo_pop"] := by
  decide

theorem w2Ring_call_targets :
    programCallTargets w2RingProg =
      ["ring_fifo_init", "ring_fifo_size", "ring_fifo_push", "ring_fifo_pop",
       "fifo_size", "fifo_push", "fifo_pop"] := by
  decide

theorem w2Shift_census :
    (bodyOf w2ShiftProg "fifo_transfer").callSites =
      [("fifo_size", 1), ("fifo_pop", 4), ("fifo_push", 4)] ∧
    (bodyOf w2ShiftProg "fifo_init").callSites = [("shift_fifo_init", 2)] ∧
    (bodyOf w2ShiftProg "fifo_size").callSites = [("shift_fifo_size", 1)] ∧
    (bodyOf w2ShiftProg "fifo_push").callSites = [("shift_fifo_push", 4)] ∧
    (bodyOf w2ShiftProg "fifo_pop").callSites = [("shift_fifo_pop", 4)] ∧
    (bodyOf w2ShiftProg "shift_fifo_pop").callSites = [] ∧
    hasWhile (bodyOf w2ShiftProg "shift_fifo_pop") = true ∧
    stmtHasModBy "cap" (bodyOf w2ShiftProg "shift_fifo_pop") = false := by
  decide

theorem w2Ring_census :
    (bodyOf w2RingProg "fifo_transfer").callSites =
      [("fifo_size", 1), ("fifo_pop", 4), ("fifo_push", 4)] ∧
    (bodyOf w2RingProg "fifo_init").callSites = [("ring_fifo_init", 2)] ∧
    (bodyOf w2RingProg "fifo_size").callSites = [("ring_fifo_size", 1)] ∧
    (bodyOf w2RingProg "fifo_push").callSites = [("ring_fifo_push", 4)] ∧
    (bodyOf w2RingProg "fifo_pop").callSites = [("ring_fifo_pop", 4)] ∧
    (bodyOf w2RingProg "ring_fifo_push").callSites = [] ∧
    (bodyOf w2RingProg "ring_fifo_pop").callSites = [] ∧
    stmtHasModBy "cap" (bodyOf w2RingProg "ring_fifo_push") = true ∧
    stmtHasModBy "cap" (bodyOf w2RingProg "ring_fifo_pop") = true := by
  decide

theorem w2_helper_names_distinct :
    lookupSig? w2ShiftProg "ring_fifo_push" = none ∧
    lookupSig? w2RingProg "shift_fifo_push" = none ∧
    lookupSig? w2ShiftProg "shift_fifo_push" ≠ none ∧
    lookupSig? w2RingProg "ring_fifo_push" ≠ none := by
  decide

theorem w0_census :
    (bodyOf w0Prog "w0").callSites = [] ∧
    hasWhile (bodyOf w0Prog "w0") = false ∧
    hasDerefAssign "word" (bodyOf w0Prog "w0") = true ∧
    hasDerefAssign "sentinel" (bodyOf w0Prog "w0") = false := by
  decide

theorem w1_census :
    (bodyOf w1Prog "transfer_one").callSites = [] ∧
    (bodyOf w1Prog "transfer_two").callSites = [] ∧
    hasWhile (bodyOf w1Prog "transfer_one") = true ∧
    hasWhile (bodyOf w1Prog "transfer_two") = true ∧
    hasIf (bodyOf w1Prog "transfer_two") = true ∧
    hasIf (bodyOf w1Prog "transfer_one") = false ∧
    hasDerefAssign "a" (bodyOf w1Prog "transfer_two") = true ∧
    hasDerefAssign "b" (bodyOf w1Prog "transfer_two") = true := by
  decide

end Compare
