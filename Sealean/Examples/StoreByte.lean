/-
A worked contract: `void store_byte(uint8_t *p) { *p = 42; }`.

The precondition is a live, writable byte at `p`; the postcondition is that the
byte loads back as 42, every other block is unchanged, and the written block's
cells outside that byte are unchanged. The proof goes through the statement
triples of `Sealean/Proofs/Hoare.lean`: the store is framed by `store_frame`,
the assignment and the `return;` are discharged by the statement rules, and
`satisfiesTotal_of_triple` turns the triple at the empty continuation into the
total-correctness claim. Loops are discharged by the rule in
`Sealean/Proofs/While.lean`.
-/

import Sealean.Contracts.Contract
import Sealean.Proofs.Hoare

namespace Sealean.Examples

open Sealean
open Sealean.Contracts
open Sealean.Proofs

/-- `void store_byte(uint8_t *p) { *p = 42; }` -/
def storeByteFunc : Func where
  name := "store_byte"
  params := [{ name := "p", ty := .ptr .u8 }]
  ret := .void
  body :=
    .seq (.assign (.deref (.var "p" (.ptr .u8)) .u8) (.const (.int 42) .u8))
      (.ret none)

/-- `p` points at a live, writable, in-bounds byte. -/
def storeBytePre (args : List Val) (m : Mem) : Prop :=
  ∃ b o, args = [.ptr b o] ∧ m.inBounds b o 1 = true ∧ m.writable b o 1 = true

/-- The byte reads back as 42; every other block and every cell of the written
block outside the stored byte is unchanged. -/
def storeBytePost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ b o, args = [.ptr b o] ∧ v = .undef ∧
    m'.load .u8 b o = .ok (.int 42) ∧
    (∀ b' j, b' ≠ b → m'.cell? b' j = m.cell? b' j) ∧
    (∀ j, ¬ (o ≤ j ∧ j < o + 1) → m'.cell? b j = m.cell? b j)

/-- The contract of `store_byte`. -/
def storeByteContract : Contract where
  pre := storeBytePre
  post := storeBytePost

/-- The call reaches a return satisfying the postcondition. -/
theorem storeByte_totalCorrect : SatisfiesTotal storeByteFunc storeByteContract := by
  refine satisfiesTotal_of_triple ?_
  intro args m hpre
  rcases hpre with ⟨b, o, hargs, hb, hw⟩
  subst hargs
  cases hblk : m.blocks b with
  | none =>
      simp [Mem.inBounds, hblk] at hb
  | some blk =>
      simp [Mem.inBounds, hblk] at hb
      simp [Mem.writable, hblk] at hw
      -- `hb : o + 1 ≤ blk.size`, `hw : blk.canWrite o 1 = true`.
      let m' : Mem := Mem.stored m blk b o
      have henv : (bindArgs storeByteFunc.params [.ptr b o]) "p" = some (.ptr b o) := by
        simp [bindArgs, storeByteFunc]
      have hvar : evalExpr (bindArgs storeByteFunc.params [.ptr b o]) m
          (.var "p" (.ptr .u8)) = .ok (.ptr b o) := by
        simp [evalExpr, henv]
      have haddr : evalAddr (bindArgs storeByteFunc.params [.ptr b o]) m
          (.deref (.var "p" (.ptr .u8)) .u8) = .ok (b, o) := by
        simp [evalAddr, hvar]
      have hstoreLv : storeLValue (bindArgs storeByteFunc.params [.ptr b o]) m
          (.deref (.var "p" (.ptr .u8)) .u8) (.int 42) = .ok m' := by
        simp [storeLValue, haddr, LValue.ty, Chunk.ofTy?, m', Mem.store_eq_stored hblk hb hw]
      have hstored : m.store .u8 b o (.int 42) = .ok m' :=
        Mem.store_eq_stored hblk hb hw
      -- The store's frame: the preserved assertion and the written cell hold
      -- after the store, and the heaps agree outside the written byte.
      have hframe := store_frame (P := Contracts.Assertion.pure True)
        (m := m) (m' := m') (b := b) (o := o) (c := .u8) (v := .int 42)
        (hstable := stable_pure True b o (Chunk.size .u8))
        (hs := hstored)
        (hd := pure_disjoint True (Contracts.Footprint.range b o (Chunk.size .u8)))
        (hP := trivial)
        (hload := Mem.stored_load hb)
      have hpost : storeBytePost [.ptr b o] m .undef m' := by
        refine ⟨b, o, rfl, rfl, hframe.1.2.1, ?_, ?_⟩
        · intro b' j hne
          exact (hframe.2 b' j (fun hmem =>
            hne (Contracts.Footprint.mem_range_iff.mp hmem).1)).symm
        · intro j hj
          exact (hframe.2 b j (fun hmem =>
            hj ⟨(Contracts.Footprint.mem_range_iff.mp hmem).2.1,
              (Contracts.Footprint.mem_range_iff.mp hmem).2.2⟩)).symm
      -- The residual `return;` at the function boundary.
      have hret : Triple (fun _ m'' => m'' = m') (.ret none) .stop
          (Returns (storeBytePost [.ptr b o] m)) :=
        retNone_rule (P := fun _ m'' => m'' = m') (k := .stop)
          (Q := Returns (storeBytePost [.ptr b o] m))
          (fun _ m'' hEq => by
            cases hEq
            exact ⟨.ret .undef m', hpost, HaltFrom.ret⟩)
      refine seq_rule (a := .assign (.deref (.var "p" (.ptr .u8)) .u8)
        (.const (.int 42) .u8)) (b := .ret none) (k := .stop) ?_
      refine assignHeap_rule (lv := .deref (.var "p" (.ptr .u8)) .u8)
        (e := .const (.int 42) .u8) (k := .seq (.ret none) .stop) ?_ ?_ ?_
      · intro env₀ m₀ hP v he m'' hs
        obtain ⟨rfl, rfl⟩ := hP
        have hv : v = .int 42 := by
          simpa [evalExpr] using he.symm
        subst hv
        rw [hstoreLv] at hs
        injection hs with hmm
        have hmm' : m'' = m' := hmm.symm
        rw [hmm']
        obtain ⟨o', hQ, hH⟩ :=
          hret (bindArgs storeByteFunc.params [.ptr b o]) m' rfl
        exact ⟨o', hQ, HaltFrom.step hH⟩
      · intro env₀ m₀ hP f hf
        obtain ⟨rfl, rfl⟩ := hP
        rcases hf with hf | ⟨v, he, hs⟩
        · exact absurd hf (by simp [evalExpr])
        · have hv : v = .int 42 := by
            simpa [evalExpr] using he.symm
          subst hv
          rw [hstoreLv] at hs
          exact absurd hs (by simp)
      · intro _ _ _
        exact LValue.IsNonlocal.deref _ _

-- Axiom report: the worked contract rests only on the kernel's primitives.
#print axioms storeByte_totalCorrect

end Sealean.Examples
