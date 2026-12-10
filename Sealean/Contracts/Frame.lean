/-
The frame and invariance layer shared by the parser and helper proofs.

`agreesOutside` is the memory-agreement relation the parser proofs call a
frame: two heaps agree on every block but one, and on the cells of that block
outside a written region. The relation is reflexive, monotone in the region
length, and re-baseable, and it is preserved by a store inside the region and by
the two block-update shapes the `u64` store produces.

The store facts `Mem.store_inBounds_of_ok` and `Mem.store_writable_of_ok` live
here too, with the source-level store frame and the resumption memory facts, so
the writability and in-bounds invariance families can be stated once instead of
per helper.

This module imports only the memory model and the source execution relation; it
does not import `Sealean.Examples.*`, so the parser modules can import it.
-/
import Sealean.Core.Mem
import Sealean.C.Source.Exec

namespace Sealean.Contracts.Frame

/-- Two heaps agree outside a region: every other block is unchanged, and the
region's block agrees byte for byte outside `[o, o + len)`. -/
def agreesOutside (m m' : Mem) (b : Block) (o len : Nat) : Prop :=
  (∀ b', b' ≠ b → m'.blocks b' = m.blocks b') ∧
    ∀ j, ¬ (o ≤ j ∧ j < o + len) → m'.cell? b j = m.cell? b j

/-- A heap agrees with itself outside every region. -/
theorem refl (m : Mem) (b : Block) (o len : Nat) : agreesOutside m m b o len :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Agreement outside a region implies agreement outside any longer region. -/
theorem mono {m m' : Mem} {b : Block} {o len : Nat}
    (h : agreesOutside m m' b o len) {len' : Nat} (hle : len ≤ len') :
    agreesOutside m m' b o len' := by
  refine ⟨h.1, ?_⟩
  intro j hj
  apply h.2 j
  intro hmem
  exact hj ⟨hmem.1, Nat.lt_of_lt_of_le hmem.2 (Nat.add_le_add_left hle o)⟩

/-- Re-base the written region: agreement outside `[o + k, o + k + len)` is
agreement outside `[o, o + (k + len))`. -/
theorem shift {m m' : Mem} {b : Block} {o k len : Nat}
    (h : agreesOutside m m' b (o + k) len) : agreesOutside m m' b o (k + len) := by
  refine ⟨h.1, ?_⟩
  intro j hj
  apply h.2 j
  intro hmem
  exact hj ⟨Nat.le_trans (Nat.le_add_right o k) hmem.1, by omega⟩

/-- The region's block agrees with the other heap at every offset outside the
region, and every other block agrees outright. -/
theorem cell_other {m m' : Mem} {b : Block} {o len : Nat}
    (h : agreesOutside m m' b o len) (b' : Block) (j : Offset) (hb : b' ≠ b) :
    m'.cell? b' j = m.cell? b' j := by
  simp [Mem.cell?, h.1 b' hb]

/-- Replacing a range inside the written region keeps the agreement. -/
theorem update_blocks {m m' : Mem} {b : Block} {blk : Alloc}
    {o o' : Offset} {len : Nat} {vals : List MemVal}
    (h : agreesOutside m m' b o len) (hblk : m'.blocks b = some blk)
    (ho : o ≤ o' ∧ o' + vals.length ≤ o + len) :
    agreesOutside m
      { m' with blocks := fun x =>
          if x = b then some (blk.writeRange o' vals) else m'.blocks x }
      b o len := by
  refine ⟨?_, ?_⟩
  · intro b' hb
    show (if b' = b then some (blk.writeRange o' vals) else m'.blocks b') =
      m.blocks b'
    rw [if_neg hb]
    exact h.1 b' hb
  · intro j hj
    have hout : ¬ (o' ≤ j ∧ j < o' + vals.length) := by
      intro hmem
      exact hj ⟨Nat.le_trans ho.1 hmem.1, Nat.lt_of_lt_of_le hmem.2 ho.2⟩
    have hsame : Mem.cell?
        { m' with blocks := fun x =>
            if x = b then some (blk.writeRange o' vals) else m'.blocks x } b j
        = m'.cell? b j := by
      show (match (if b = b then some (blk.writeRange o' vals) else m'.blocks b) with
            | none => none
            | some blk' => if j < blk'.size then some (blk'.data j) else none) =
           (match m'.blocks b with
            | none => none
            | some blk' => if j < blk'.size then some (blk'.data j) else none)
      rw [if_pos rfl, hblk]
      dsimp only
      rw [Alloc.writeRange_size, Alloc.writeRange_out blk o' vals hout]
    exact hsame.trans (h.2 j hj)

/-- Extending the written region by one stored chunk keeps the agreement. -/
theorem update_blocks_extend {m m' : Mem} {b : Block} {blk : Alloc}
    {o len : Nat} {vals : List MemVal}
    (h : agreesOutside m m' b o len) (hblk : m'.blocks b = some blk) :
    agreesOutside m
      { m' with blocks := fun x =>
          if x = b then some (blk.writeRange (o + len) vals) else m'.blocks x }
      b o (len + vals.length) := by
  refine ⟨?_, ?_⟩
  · intro b' hb
    show (if b' = b then some (blk.writeRange (o + len) vals) else m'.blocks b') =
      m.blocks b'
    rw [if_neg hb]
    exact h.1 b' hb
  · intro j hj
    have hout : ¬ (o + len ≤ j ∧ j < o + len + vals.length) := by
      intro hmem
      exact hj ⟨Nat.le_trans (Nat.le_add_right o len) hmem.1, by omega⟩
    have hsame : Mem.cell?
        { m' with blocks := fun x =>
            if x = b then some (blk.writeRange (o + len) vals) else m'.blocks x } b j
        = m'.cell? b j := by
      show (match (if b = b then some (blk.writeRange (o + len) vals) else m'.blocks b) with
            | none => none
            | some blk' => if j < blk'.size then some (blk'.data j) else none) =
           (match m'.blocks b with
            | none => none
            | some blk' => if j < blk'.size then some (blk'.data j) else none)
      rw [if_pos rfl, hblk]
      dsimp only
      rw [Alloc.writeRange_size, Alloc.writeRange_out blk (o + len) vals hout]
    exact hsame.trans (h.2 j (by intro hmem; exact hj ⟨hmem.1, by omega⟩))

/-- A successful store inside the written region keeps the agreement. -/
theorem mem_store {m m' m'' : Mem} {c : Chunk} {b : Block} {o o' : Offset}
    {len : Nat} {v : Val}
    (h : agreesOutside m m' b o len)
    (hst : m'.store c b o' v = .ok m'')
    (ho : o ≤ o' ∧ o' + Chunk.size c ≤ o + len) :
    agreesOutside m m'' b o len := by
  have henc : (Chunk.encode c v).length = Chunk.size c := by
    cases c <;> cases v <;> simp [Chunk.encode, Chunk.encodeInt]
  unfold Mem.store at hst
  cases hb : m'.blocks b with
  | none => simp [hb] at hst
  | some blk =>
      simp only [hb] at hst
      split at hst
      · exact absurd hst (by simp)
      · split at hst
        · exact absurd hst (by simp)
        · split at hst
          · exact absurd hst (by simp)
          · cases hst
            exact update_blocks h hb ⟨ho.1, by rw [henc]; exact ho.2⟩

end Sealean.Contracts.Frame

namespace Sealean.C.Source

open Sealean.Contracts.Frame

/-- A store through a heap lvalue preserves agreement outside a region when the
lvalue's address lies inside it. -/
theorem storeLValue_frame {env : Env} {m m' : Mem} {lv : SLValue} {src : STy}
    {v : Val} {c : Chunk} {b : Block} {o o' : Offset} {len : Nat}
    (h : storeLValue env m lv src v = .ok m')
    (hc : Chunk.ofTy? lv.ty.target = some c)
    (ha : evalAddr env m lv = .ok (b, o'))
    (ho : o ≤ o' ∧ o' + Chunk.size c ≤ o + len) :
    agreesOutside m m' b o len := by
  unfold storeLValue at h
  cases hcv : castVal src lv.ty v with
  | error f => rw [hcv] at h; cases h
  | ok v' =>
      rw [hcv] at h
      cases hea : evalAddr env m lv with
      | error f => rw [hea] at h; cases h
      | ok p =>
          obtain ⟨b0, o0⟩ := p
          rw [hea] at h
          cases hck : Chunk.ofTy? lv.ty.target with
          | none => rw [hck] at h; cases h
          | some c0 =>
              rw [hck] at h
              rw [hck] at hc
              have hcc : c0 = c := Option.some.inj hc
              subst hcc
              rw [hea] at ha
              cases ha
              exact mem_store (Sealean.Contracts.Frame.refl m b o len) h ho

end Sealean.C.Source

namespace Sealean.Mem

/-- A successful `Mem.store` leaves every block's in-bounds check unchanged. -/
theorem store_inBounds_of_ok {m : Mem} {c : Chunk} {b : Block} {o : Offset}
    {v : Val} {m' : Mem} (h : m.store c b o v = .ok m') (b' : Block) (o' : Offset)
    (l : Nat) :
    m'.inBounds b' o' l = m.inBounds b' o' l := by
  unfold Mem.store at h
  cases hb : m.blocks b with
  | none =>
      simp only [hb] at h
      exact absurd h (by simp)
  | some blk =>
      simp only [hb] at h
      split at h
      · exact absurd h (by simp)
      · split at h
        · exact absurd h (by simp)
        · split at h
          · exact absurd h (by simp)
          · cases h
            by_cases hbb : b' = b
            · rw [hbb]
              unfold Mem.inBounds
              rw [hb]
              dsimp only
              rw [if_pos (rfl : b = b)]
              dsimp only
              rfl
            · have hbo : (if b' = b then some (blk.writeRange o (Chunk.encode c v))
                  else m.blocks b') = m.blocks b' := by simp [hbb]
              show (match (if b' = b then some (blk.writeRange o (Chunk.encode c v))
                  else m.blocks b') with
                | none => false
                | some blk => decide (o' + l ≤ blk.size)) =
                (match m.blocks b' with
                | none => false
                | some blk => decide (o' + l ≤ blk.size))
              rw [hbo]

/-- A successful `Mem.store` leaves every block's writability unchanged. -/
theorem store_writable_of_ok {m : Mem} {c : Chunk} {b : Block} {o : Offset}
    {v : Val} {m' : Mem} (h : m.store c b o v = .ok m') (b' : Block) (o' : Offset)
    (l : Nat) :
    m'.writable b' o' l = m.writable b' o' l := by
  unfold Mem.store at h
  cases hb : m.blocks b with
  | none =>
      simp only [hb] at h
      exact absurd h (by simp)
  | some blk =>
      simp only [hb] at h
      split at h
      · exact absurd h (by simp)
      · split at h
        · exact absurd h (by simp)
        · split at h
          · exact absurd h (by simp)
          · cases h
            by_cases hbb : b' = b
            · rw [hbb]
              unfold Mem.writable
              rw [hb]
              dsimp only
              rw [if_pos (rfl : b = b)]
              dsimp only
              rfl
            · have hbo : (if b' = b then some (blk.writeRange o (Chunk.encode c v))
                  else m.blocks b') = m.blocks b' := by simp [hbb]
              show (match (if b' = b then some (blk.writeRange o (Chunk.encode c v))
                  else m.blocks b') with
                | none => false
                | some blk => blk.canWrite o' l) =
                (match m.blocks b' with
                | none => false
                | some blk => blk.canWrite o' l)
              rw [hbo]

end Sealean.Mem

namespace Sealean.C.Source

/-- A resumption that continues reports the heap it started from. -/
private theorem sResume_step_mem_private {env : Env} {m : Mem} {p : Program} {rt : STy} :
    ∀ (k : SCont) {o : SOutcome}, SResume env m p rt k o →
      ∀ {s' : SState}, o = .step s' → s'.mem = m := by
  intro k
  induction k with
  | stop =>
      intro o h s' he
      cases h with
      | stop => cases he
  | seq b k ih =>
      intro o h s' he
      cases h with
      | seq => cases he; rfl
  | loop c body k ih =>
      intro o h s' he
      cases h with
      | loopTrue _ => cases he; rfl
      | loopFalse _ hk => exact ih hk he
      | loopFault _ => cases he
  | frame env' dest rt' k ih =>
      intro o h s' he
      cases h with
      | frame => cases he

/-- A resumption never returns a value: it continues or faults. -/
private theorem no_ret_resume {env : Env} {m : Mem} {p : Program} {rt : STy} :
    ∀ (k : SCont) {o : SOutcome}, SResume env m p rt k o →
      ∀ (v : Val) (m' : Mem), o ≠ .ret v m' := by
  intro k
  induction k with
  | stop =>
      intro o h v m' he
      cases h with
      | stop => cases he
  | seq b k ih =>
      intro o h v m' he
      cases h with
      | seq => cases he
  | loop c body k ih =>
      intro o h v m' he
      cases h with
      | loopTrue _ => cases he
      | loopFalse _ hk => exact ih hk v m' he
      | loopFault _ => cases he
  | frame env' dest rt' k ih =>
      intro o h v m' he
      cases h with
      | frame => cases he

/-- A return resumption that ends reports the heap it started from. -/
private theorem sResumeRet_ret_mem_private {env : Env} {m : Mem} {p : Program} {rt : STy} :
    ∀ (k : SCont) (v : Val) {o : SOutcome}, SResumeRet env m p rt k v o →
      ∀ {v' : Val} {m' : Mem}, o = .ret v' m' → m' = m := by
  intro k
  induction k with
  | stop =>
      intro v o h v' m' he
      cases h with
      | stop => cases he; rfl
  | seq b k ih =>
      intro v o h v' m' he
      cases h with
      | seq hk => exact ih v hk he
  | loop c body k ih =>
      intro v o h v' m' he
      cases h with
      | loop hk => exact ih v hk he
  | frame env' dest rt' k ih =>
      intro v o h v' m' he
      cases h with
      | frameSome _ hk => exact absurd he (no_ret_resume k hk v' m')
      | frameCastFault _ => cases he
      | frameNone hk => exact absurd he (no_ret_resume k hk v' m')

/-- A return resumption that continues reports the heap it started from. -/
private theorem sResumeRet_step_mem_private {env : Env} {m : Mem} {p : Program}
    {rt : STy} :
    ∀ (k : SCont) (v : Val) {o : SOutcome}, SResumeRet env m p rt k v o →
      ∀ {s' : SState}, o = .step s' → s'.mem = m := by
  intro k
  induction k with
  | stop =>
      intro v o h s' he
      cases h with
      | stop => cases he
  | seq b k ih =>
      intro v o h s' he
      cases h with
      | seq hk => exact ih v hk he
  | loop c body k ih =>
      intro v o h s' he
      cases h with
      | loop hk => exact ih v hk he
  | frame env' dest rt' k ih =>
      intro v o h s' he
      cases h with
      | frameSome _ hk => exact sResume_step_mem_private k hk he
      | frameCastFault _ => cases he
      | frameNone hk => exact sResume_step_mem_private k hk he

end Sealean.C.Source

namespace Sealean.C.Source

/-- Storing through an lvalue never changes a byte's write permission. -/
theorem storeLValue_writable {env : Env} {m : Mem} {lv : SLValue} {src : STy}
    {v : Val} {m' : Mem} (h : storeLValue env m lv src v = .ok m') :
    ∀ (b : Block) (o len : Nat),
      m'.writable b o len = m.writable b o len := by
  intro b o len
  unfold storeLValue at h
  cases hc : castVal src lv.ty v with
  | error f => rw [hc] at h; cases h
  | ok v' =>
      rw [hc] at h
      cases ha : evalAddr env m lv with
      | error f => rw [ha] at h; cases h
      | ok p =>
          obtain ⟨bb, oo⟩ := p
          rw [ha] at h
          cases hk : Chunk.ofTy? lv.ty.target with
          | none => rw [hk] at h; cases h
          | some c =>
              rw [hk] at h
              exact Mem.store_writable_of_ok h b o len

/-- Storing through a heap lvalue preserves every range's in-bounds predicate. -/
theorem storeLValue_inBounds {env : Env} {m : Mem} {lv : SLValue} {src : STy}
    {v : Val} {m' : Mem} (h : storeLValue env m lv src v = .ok m') :
    ∀ (b : Block) (o len : Nat),
      m'.inBounds b o len = m.inBounds b o len := by
  intro b o len
  unfold storeLValue at h
  cases hc : castVal src lv.ty v with
  | error f => rw [hc] at h; cases h
  | ok v' =>
      rw [hc] at h
      cases ha : evalAddr env m lv with
      | error f => rw [ha] at h; cases h
      | ok p =>
          obtain ⟨bb, oo⟩ := p
          rw [ha] at h
          cases hk : Chunk.ofTy? lv.ty.target with
          | none => rw [hk] at h; cases h
          | some c =>
              rw [hk] at h
              exact Mem.store_inBounds_of_ok h b o len

/-- Byte copying never changes a byte's write permission. -/
theorem copyBytes_writable {n : Nat} {m m' : Mem} {src dst : Block × Offset}
    (h : copyBytes m src dst n = .ok m') :
    ∀ (b : Block) (o len : Nat),
      m'.writable b o len = m.writable b o len := by
  induction n generalizing m src dst with
  | zero =>
      intro b o len
      simp only [copyBytes, Except.ok.injEq] at h
      subst h
      rfl
  | succ k ih =>
      intro b o len
      simp only [copyBytes] at h
      split at h
      · cases h
      · rename_i v hv
        split at h
        · cases h
        · rename_i m'' hs
          exact (ih h b o len).trans (Mem.store_writable_of_ok hs b o len)

/-- Byte copying never changes a range's in-bounds predicate. -/
theorem copyBytes_inBounds {n : Nat} {m m' : Mem} {src dst : Block × Offset}
    (h : copyBytes m src dst n = .ok m') :
    ∀ (b : Block) (o len : Nat),
      m'.inBounds b o len = m.inBounds b o len := by
  induction n generalizing m src dst with
  | zero =>
      intro b o len
      simp only [copyBytes, Except.ok.injEq] at h
      subst h
      rfl
  | succ k ih =>
      intro b o len
      simp only [copyBytes] at h
      split at h
      · cases h
      · rename_i v hv
        split at h
        · cases h
        · rename_i m'' hs
          exact (ih h b o len).trans (Mem.store_inBounds_of_ok hs b o len)

/-- A library transition never changes a byte's write permission. -/
theorem externExec_writable {name : String} {m m' : Mem} {v : Val} {vs : List Val}
    (h : externExec name m vs = .ok (m', v)) :
    ∀ (b : Block) (o len : Nat),
      m'.writable b o len = m.writable b o len := by
  intro b o len
  unfold externExec at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i m'' hcpy
        cases h
        exact copyBytes_writable hcpy b o len
  · cases h

/-- A library transition never changes a range's in-bounds predicate. -/
theorem externExec_inBounds {name : String} {m m' : Mem} {v : Val} {vs : List Val}
    (h : externExec name m vs = .ok (m', v)) :
    ∀ (b : Block) (o len : Nat),
      m'.inBounds b o len = m.inBounds b o len := by
  intro b o len
  unfold externExec at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i m'' hcpy
        cases h
        exact copyBytes_inBounds hcpy b o len
  · cases h

/-- A library call's heap outcome never changes a byte's write permission. -/
theorem externCallExec_writable {env : Env} {m : Mem} {name : String}
    {args : List SExpr} {m' : Mem} {r : Val}
    (h : externCallExec env m name args = .ok (m', r)) :
    ∀ (b : Block) (o len : Nat),
      m'.writable b o len = m.writable b o len := by
  intro b o len
  unfold externCallExec at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i vs hargs
      exact externExec_writable h b o len

/-- A library call's heap outcome never changes a range's in-bounds predicate. -/
theorem externCallExec_inBounds {env : Env} {m : Mem} {name : String}
    {args : List SExpr} {m' : Mem} {r : Val}
    (h : externCallExec env m name args = .ok (m', r)) :
    ∀ (b : Block) (o len : Nat),
      m'.inBounds b o len = m.inBounds b o len := by
  intro b o len
  unfold externCallExec at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i vs hargs
      exact externExec_inBounds h b o len

/-! ## Statement and continuation provenance -/

/-- A statement declares no addressable-local cell. A promotion is the only
source statement form whose step allocates, so this is the syntactic condition
under which a step leaves the heap's block set and extents alone. -/
def SStmt.cellFree : SStmt → Bool
  | .skip => true
  | .seq a b => a.cellFree && b.cellFree
  | .decl _ _ _ => true
  | .declCell _ _ => false
  | .assign _ _ => true
  | .ite _ t e => t.cellFree && e.cellFree
  | .loop _ body => body.cellFree
  | .ret _ => true
  | .call _ _ _ => true
  | .externCall _ _ _ => true

/-- Every statement a continuation can execute declares no cell. -/
def SCont.cellFree : SCont → Bool
  | .stop => true
  | .seq b k => b.cellFree && k.cellFree
  | .loop _ body k => body.cellFree && k.cellFree
  | .frame _ _ _ k => k.cellFree

/-- The current statement and every statement the continuation can execute
declare no cell. -/
def SState.cellFree (s : SState) : Bool := s.stmt.cellFree && s.k.cellFree

/-- Every function body of the program declares no cell. -/
def Program.cellFree (p : Program) : Bool := p.funcs.all (fun f => f.body.cellFree)

/-- A cell-free program's callee body is cell free. -/
theorem program_cellFree_body {p : Program} (hp : p.cellFree = true)
    {f : String} {g : SFunc} (hg : p.lookup f = some g) : g.body.cellFree = true := by
  unfold Program.cellFree at hp
  rw [List.all_eq_true] at hp
  unfold Program.lookup at hg
  exact hp g (List.mem_of_find?_eq_some hg)

/-- A continuing resumption's only heap effect is the statements it runs, so a
cell-free continuation reaches a cell-free continuing state. -/
private theorem sResume_cellFree {env : Env} {m : Mem} {p : Program} {rt : STy} :
    ∀ (k : SCont), k.cellFree = true → ∀ {o : SOutcome}, SResume env m p rt k o →
      ∀ {s' : SState}, o = .step s' → s'.cellFree = true := by
  intro k
  induction k with
  | stop =>
      intro hk o h s' he
      cases h with
      | stop => cases he
  | seq b k ih =>
      intro hk o h s' he
      simp only [SCont.cellFree, Bool.and_eq_true] at hk
      cases h with
      | seq =>
          cases he
          simp [SState.cellFree, SCont.cellFree, hk.1, hk.2]
  | loop c body k ih =>
      intro hk o h s' he
      simp only [SCont.cellFree, Bool.and_eq_true] at hk
      cases h with
      | loopTrue hc =>
          cases he
          simp [SState.cellFree, SCont.cellFree, SStmt.cellFree, hk.1, hk.2]
      | loopFalse hc hres => exact ih hk.2 hres he
      | loopFault hc => cases he
  | frame env' dest rt' k ih =>
      intro hk o h s' he
      simp only [SCont.cellFree] at hk
      cases h with
      | frame => cases he

/-- A returning resumption's continuing successor keeps the provenance. -/
private theorem sResumeRet_cellFree {env : Env} {m : Mem} {p : Program} {rt : STy} :
    ∀ (k : SCont), k.cellFree = true → ∀ (v : Val) {o : SOutcome},
      SResumeRet env m p rt k v o →
      ∀ {s' : SState}, o = .step s' → s'.cellFree = true := by
  intro k
  induction k with
  | stop =>
      intro hk v o h s' he
      cases h with
      | stop => cases he
  | seq b k ih =>
      intro hk v o h s' he
      simp only [SCont.cellFree, Bool.and_eq_true] at hk
      cases h with
      | seq hres => exact ih hk.2 v hres he
  | loop c body k ih =>
      intro hk v o h s' he
      simp only [SCont.cellFree, Bool.and_eq_true] at hk
      cases h with
      | loop hres => exact ih hk.2 v hres he
  | frame env' dest rt' k ih =>
      intro hk v o h s' he
      simp only [SCont.cellFree] at hk
      cases h with
      | frameSome hc hres => exact sResume_cellFree k hk hres he
      | frameCastFault hc => cases he
      | frameNone hres => exact sResume_cellFree k hk hres he

/-- One step keeps the provenance: from a cell-free state of a cell-free
program, a continuing step reaches a cell-free state. -/
private theorem sStep_cellFree {s : SState} {o : SOutcome} (h : SStep s o)
    (hs : s.cellFree = true) (hp : s.prog.cellFree = true) :
    ∀ {s' : SState}, o = .step s' → s'.cellFree = true := by
  intro s' he
  have hs' : s.stmt.cellFree = true ∧ s.k.cellFree = true := by
    simpa only [SState.cellFree, Bool.and_eq_true] using hs
  obtain ⟨hstmt, hk⟩ := hs'
  cases h with
  | skipStep hres => exact sResume_cellFree _ hk hres he
  | seqStep =>
      cases he
      simp only [SStmt.cellFree, Bool.and_eq_true] at hstmt
      simp [SState.cellFree, SCont.cellFree, hstmt.1, hstmt.2, hk]
  | declOk he' hc hres => exact sResume_cellFree _ hk hres he
  | declFault he' => cases he
  | declCastFault he' hc => cases he
  | declCell ha hres =>
      simp only [SStmt.cellFree] at hstmt
      cases hstmt
  | assignLocal he' hc hres => exact sResume_cellFree _ hk hres he
  | assignLocalFault he' => cases he
  | assignLocalCastFault he' hc => cases he
  | assignHeap he' hstore hres => exact sResume_cellFree _ hk hres he
  | assignHeapEvalFault he' => cases he
  | assignHeapStoreFault he' hstore => cases he
  | iteTrue hc =>
      cases he
      simp only [SStmt.cellFree, Bool.and_eq_true] at hstmt
      simp [SState.cellFree, hstmt.1, hk]
  | iteFalse hc =>
      cases he
      simp only [SStmt.cellFree, Bool.and_eq_true] at hstmt
      simp [SState.cellFree, hstmt.2, hk]
  | iteFault hc => cases he
  | loopEnter hres =>
      exact sResume_cellFree _
        (by
          simp only [SCont.cellFree, SStmt.cellFree] at hstmt ⊢
          simp [hstmt, hk])
        hres he
  | retNone hrt hres => exact sResumeRet_cellFree _ hk _ hres he
  | retSome he' hc hres => exact sResumeRet_cellFree _ hk _ hres he
  | retFault he' => cases he
  | retCastFault he' hc => cases he
  | call hfn hargs =>
      cases he
      have hbody := program_cellFree_body hp hfn
      simp [SState.cellFree, SCont.cellFree, hbody, hk]
  | callFault hfn hargs => cases he
  | callUnresolved hfn => cases he
  | externOk hsig hx hb hres => exact sResume_cellFree _ hk hres he
  | externCallFault hsig hx => cases he
  | externDestCastFault hsig hx hb => cases he
  | externUnresolved hsig => cases he

/-- A continuing resumption's successor runs in the resumption's program. -/
private theorem sResume_step_prog {env : Env} {m : Mem} {p : Program} {rt : STy} :
    ∀ (k : SCont) {o : SOutcome}, SResume env m p rt k o →
      ∀ {s' : SState}, o = .step s' → s'.prog = p := by
  intro k
  induction k with
  | stop =>
      intro o h s' he
      cases h with
      | stop => cases he
  | seq b k ih =>
      intro o h s' he
      cases h with
      | seq => cases he; rfl
  | loop c body k ih =>
      intro o h s' he
      cases h with
      | loopTrue hc => cases he; rfl
      | loopFalse hc hres => exact ih hres he
      | loopFault hc => cases he
  | frame env' dest rt' k ih =>
      intro o h s' he
      cases h with
      | frame => cases he

/-- A returning resumption's continuing successor runs in its program. -/
private theorem sResumeRet_step_prog {env : Env} {m : Mem} {p : Program} {rt : STy} :
    ∀ (k : SCont) (v : Val) {o : SOutcome}, SResumeRet env m p rt k v o →
      ∀ {s' : SState}, o = .step s' → s'.prog = p := by
  intro k
  induction k with
  | stop =>
      intro v o h s' he
      cases h with
      | stop => cases he
  | seq b k ih =>
      intro v o h s' he
      cases h with
      | seq hres => exact ih v hres he
  | loop c body k ih =>
      intro v o h s' he
      cases h with
      | loop hres => exact ih v hres he
  | frame env' dest rt' k ih =>
      intro v o h s' he
      cases h with
      | frameSome hc hres => exact sResume_step_prog _ hres he
      | frameCastFault hc => cases he
      | frameNone hres => exact sResume_step_prog _ hres he

/-- One step keeps the program: every rule runs its successor in the same
program. -/
private theorem sStep_prog {s : SState} {o : SOutcome} (h : SStep s o) :
    ∀ {s' : SState}, o = .step s' → s'.prog = s.prog := by
  intro s' he
  cases h with
  | skipStep hres => exact sResume_step_prog _ hres he
  | seqStep => cases he; rfl
  | declOk he' hc hres => exact sResume_step_prog _ hres he
  | declFault he' => cases he
  | declCastFault he' hc => cases he
  | declCell ha hres => exact sResume_step_prog _ hres he
  | assignLocal he' hc hres => exact sResume_step_prog _ hres he
  | assignLocalFault he' => cases he
  | assignLocalCastFault he' hc => cases he
  | assignHeap he' hstore hres => exact sResume_step_prog _ hres he
  | assignHeapEvalFault he' => cases he
  | assignHeapStoreFault he' hstore => cases he
  | iteTrue hc => cases he; rfl
  | iteFalse hc => cases he; rfl
  | iteFault hc => cases he
  | loopEnter hres => exact sResume_step_prog _ hres he
  | retNone hrt hres => exact sResumeRet_step_prog _ _ hres he
  | retSome he' hc hres => exact sResumeRet_step_prog _ _ hres he
  | retFault he' => cases he
  | retCastFault he' hc => cases he
  | call hfn hargs => cases he; rfl
  | callFault hfn hargs => cases he
  | callUnresolved hfn => cases he
  | externOk hsig hx hb hres => exact sResume_step_prog _ hres he
  | externCallFault hsig hx => cases he
  | externDestCastFault hsig hx hb => cases he
  | externUnresolved hsig => cases he

/-- One continuing source step preserves write permission, provided the step's
statement declares no cell. -/
theorem SStep_writable {s s' : SState} (h : SStep s (.step s'))
    (hs : s.cellFree = true) :
    ∀ (b : Block) (o len : Nat),
      s'.mem.writable b o len = s.mem.writable b o len := by
  intro b o len
  have hs' : s.stmt.cellFree = true ∧ s.k.cellFree = true := by
    simpa only [SState.cellFree, Bool.and_eq_true] using hs
  have hstmt := hs'.1
  cases h with
  | skipStep hres =>
      exact (sResume_step_mem_private _ hres rfl) ▸ rfl
  | seqStep => rfl
  | declOk he hc hres =>
      exact (sResume_step_mem_private _ hres rfl) ▸ rfl
  | declCell ha hres =>
      simp only [SStmt.cellFree] at hstmt
      cases hstmt
  | assignLocal he hc hres =>
      exact (sResume_step_mem_private _ hres rfl) ▸ rfl
  | assignHeap he hstore hres =>
      have h1 : s'.mem = _ := sResume_step_mem_private _ hres rfl
      rw [h1]
      exact storeLValue_writable hstore b o len
  | iteTrue hc => rfl
  | iteFalse hc => rfl
  | loopEnter hres =>
      exact (sResume_step_mem_private _ hres rfl) ▸ rfl
  | retNone hrt hres =>
      exact (sResumeRet_step_mem_private _ _ hres rfl) ▸ rfl
  | retSome he hc hres =>
      exact (sResumeRet_step_mem_private _ _ hres rfl) ▸ rfl
  | call hfn hargs => rfl
  | externOk hsig hx hb hres =>
      have h1 : s'.mem = _ := sResume_step_mem_private _ hres rfl
      rw [h1]
      exact externCallExec_writable hx b o len

/-- One continuing source step preserves every range's in-bounds predicate,
provided the step's statement declares no cell. -/
theorem SStep_inBounds {s s' : SState} (h : SStep s (.step s'))
    (hs : s.cellFree = true) :
    ∀ (b : Block) (o len : Nat),
      s'.mem.inBounds b o len = s.mem.inBounds b o len := by
  intro b o len
  have hs' : s.stmt.cellFree = true ∧ s.k.cellFree = true := by
    simpa only [SState.cellFree, Bool.and_eq_true] using hs
  have hstmt := hs'.1
  cases h with
  | skipStep hres =>
      exact (sResume_step_mem_private _ hres rfl) ▸ rfl
  | seqStep => rfl
  | declOk he hc hres =>
      exact (sResume_step_mem_private _ hres rfl) ▸ rfl
  | declCell ha hres =>
      simp only [SStmt.cellFree] at hstmt
      cases hstmt
  | assignLocal he hc hres =>
      exact (sResume_step_mem_private _ hres rfl) ▸ rfl
  | assignHeap he hstore hres =>
      have h1 : s'.mem = _ := sResume_step_mem_private _ hres rfl
      rw [h1]
      exact storeLValue_inBounds hstore b o len
  | iteTrue hc => rfl
  | iteFalse hc => rfl
  | loopEnter hres =>
      exact (sResume_step_mem_private _ hres rfl) ▸ rfl
  | retNone hrt hres =>
      exact (sResumeRet_step_mem_private _ _ hres rfl) ▸ rfl
  | retSome he hc hres =>
      exact (sResumeRet_step_mem_private _ _ hres rfl) ▸ rfl
  | call hfn hargs => rfl
  | externOk hsig hx hb hres =>
      have h1 : s'.mem = _ := sResume_step_mem_private _ hres rfl
      rw [h1]
      exact externCallExec_inBounds hx b o len

/-- The run-level writable preservation: a cell-free run of a cell-free
program keeps every block's write permission. -/
private theorem SRunN_writable_aux {n : Nat} {s : SState} {o : SOutcome}
    (h : SRunN s n o) :
    s.cellFree = true → s.prog.cellFree = true →
    ∀ {s' : SState}, o = .step s' →
    ∀ (b : Block) (o' len : Nat),
      s'.mem.writable b o' len = s.mem.writable b o' len := by
  induction h with
  | zero s0 =>
      intro hs hp s' he b o' len
      cases he
      rfl
  | ret hstep =>
      intro hs hp s' he b o' len
      cases he
  | fault hstep =>
      intro hs hp s' he b o' len
      cases he
  | step hstep ht ih =>
      intro hs hp s' he b o' len
      exact (ih (sStep_cellFree hstep hs hp rfl)
        (by rw [sStep_prog hstep rfl]; exact hp) he b o' len).trans
        (SStep_writable hstep hs b o' len)

/-- A finite source run to a state preserves write permission, provided the run
is cell free and its program is. -/
theorem SRunN_writable {n : Nat} {s s' : SState}
    (h : SRunN s n (.step s')) (hs : s.cellFree = true) (hp : s.prog.cellFree = true) :
    ∀ (b : Block) (o len : Nat),
      s'.mem.writable b o len = s.mem.writable b o len :=
  SRunN_writable_aux h hs hp rfl

/-- The run-level in-bounds preservation. -/
private theorem SRunN_inBounds_aux {n : Nat} {s : SState} {o : SOutcome}
    (h : SRunN s n o) :
    s.cellFree = true → s.prog.cellFree = true →
    ∀ {s' : SState}, o = .step s' →
    ∀ (b : Block) (o' len : Nat),
      s'.mem.inBounds b o' len = s.mem.inBounds b o' len := by
  induction h with
  | zero s0 =>
      intro hs hp s' he b o' len
      cases he
      rfl
  | ret hstep =>
      intro hs hp s' he b o' len
      cases he
  | fault hstep =>
      intro hs hp s' he b o' len
      cases he
  | step hstep ht ih =>
      intro hs hp s' he b o' len
      exact (ih (sStep_cellFree hstep hs hp rfl)
        (by rw [sStep_prog hstep rfl]; exact hp) he b o' len).trans
        (SStep_inBounds hstep hs b o' len)

/-- A finite source run to a state preserves every range's in-bounds predicate,
provided the run is cell free and its program is. -/
theorem SRunN_inBounds {n : Nat} {s s' : SState}
    (h : SRunN s n (.step s')) (hs : s.cellFree = true) (hp : s.prog.cellFree = true) :
    ∀ (b : Block) (o len : Nat),
      s'.mem.inBounds b o len = s.mem.inBounds b o len :=
  SRunN_inBounds_aux h hs hp rfl

/-- A return step reports the heap it started from. -/
private theorem sStep_ret_mem_private {s : SState} {v : Val} {m' : Mem}
    (h : SStep s (.ret v m')) : m' = s.mem := by
  cases h with
  | skipStep hres => exact absurd rfl (no_ret_resume _ hres v m')
  | declOk he hc hres => exact absurd rfl (no_ret_resume _ hres v m')
  | declCell ha hres => exact absurd rfl (no_ret_resume _ hres v m')
  | assignLocal he hc hres => exact absurd rfl (no_ret_resume _ hres v m')
  | assignHeap he hs hres => exact absurd rfl (no_ret_resume _ hres v m')
  | loopEnter hres => exact absurd rfl (no_ret_resume _ hres v m')
  | retNone hrt hres => exact sResumeRet_ret_mem_private _ _ hres rfl
  | retSome he hc hres => exact sResumeRet_ret_mem_private _ _ hres rfl
  | externOk hsig hx hb hres => exact absurd rfl (no_ret_resume _ hres v m')

/-- A finite cell-free source run to a return preserves write permission. -/
private theorem sRunN_ret_writable_private {s : SState} {n : Nat} {o : SOutcome}
    (h : SRunN s n o) :
    s.cellFree = true → s.prog.cellFree = true →
    ∀ {v : Val} {m' : Mem}, o = .ret v m' →
      ∀ (b : Block) (o' len : Nat),
        m'.writable b o' len = s.mem.writable b o' len := by
  induction h with
  | zero =>
      intro hs hp v m' he
      cases he
  | ret hstep =>
      intro hs hp v m' he b o' len
      cases he
      rw [sStep_ret_mem_private hstep]
  | fault hstep =>
      intro hs hp v m' he
      cases he
  | step hstep ht ih =>
      intro hs hp v m' he b o' len
      exact (ih (sStep_cellFree hstep hs hp rfl)
        (by rw [sStep_prog hstep rfl]; exact hp) he b o' len).trans
        (SStep_writable hstep hs b o' len)

/-- A finite cell-free source run to a return preserves every range's in-bounds
predicate. -/
private theorem sRunN_ret_inBounds_private {s : SState} {n : Nat} {o : SOutcome}
    (h : SRunN s n o) :
    s.cellFree = true → s.prog.cellFree = true →
    ∀ {v : Val} {m' : Mem}, o = .ret v m' →
      ∀ (b : Block) (o' len : Nat),
        m'.inBounds b o' len = s.mem.inBounds b o' len := by
  induction h with
  | zero =>
      intro hs hp v m' he
      cases he
  | ret hstep =>
      intro hs hp v m' he b o' len
      cases he
      rw [sStep_ret_mem_private hstep]
  | fault hstep =>
      intro hs hp v m' he
      cases he
  | step hstep ht ih =>
      intro hs hp v m' he b o' len
      exact (ih (sStep_cellFree hstep hs hp rfl)
        (by rw [sStep_prog hstep rfl]; exact hp) he b o' len).trans
        (SStep_inBounds hstep hs b o' len)

/-- A cell-free source halt at a return preserves write permission. -/
theorem SHaltsTo_writable {s : SState} {v : Val} {m' : Mem}
    (h : SHaltsTo s (.ret v m')) (hs : s.cellFree = true) (hp : s.prog.cellFree = true) :
    ∀ (b : Block) (o len : Nat),
      m'.writable b o len = s.mem.writable b o len := by
  intro b o len
  cases h with
  | ret hrun => exact sRunN_ret_writable_private hrun hs hp rfl b o len

/-- A cell-free source halt at a return preserves every range's in-bounds
predicate. -/
theorem SHaltsTo_inBounds {s : SState} {v : Val} {m' : Mem}
    (h : SHaltsTo s (.ret v m')) (hs : s.cellFree = true) (hp : s.prog.cellFree = true) :
    ∀ (b : Block) (o len : Nat),
      m'.inBounds b o len = s.mem.inBounds b o len := by
  intro b o len
  cases h with
  | ret hrun => exact sRunN_ret_inBounds_private hrun hs hp rfl b o len

end Sealean.C.Source
