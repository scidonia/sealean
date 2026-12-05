/-
A worked contract: `void store_byte(uint8_t *p) { *p = 42; }`.

The precondition is a live, writable byte at `p`; the postcondition is that the
byte loads back as 42, every other block is unchanged, and the written block's
cells outside that byte are unchanged. The proof constructs the finite run
directly from the statement semantics, which is how a straight-line contract is
discharged; loops are discharged by the rule in `Sealean/Proofs/While.lean`.
-/

import Sealean.Contracts.Contract

namespace Sealean.Examples

open Sealean
open Sealean.Contracts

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
      let env : Env := bindArgs storeByteFunc.params [.ptr b o]
      let m' : Mem := Mem.stored m blk b o
      have henv : env "p" = some (.ptr b o) := by
        simp [env, bindArgs, storeByteFunc]
      have hvar : evalExpr env m (.var "p" (.ptr .u8)) = .ok (.ptr b o) := by
        simp [evalExpr, henv]
      have haddr : evalAddr env m (.deref (.var "p" (.ptr .u8)) .u8) = .ok (b, o) := by
        simp [evalAddr, hvar]
      have hstore : storeLValue env m (.deref (.var "p" (.ptr .u8)) .u8) (.int 42)
          = .ok m' := by
        simp [storeLValue, haddr, LValue.ty, Chunk.ofTy?, m', Mem.store_eq_stored hblk hb hw]
      have h1 : Step ⟨env, m, .seq
            (.assign (.deref (.var "p" (.ptr .u8)) .u8) (.const (.int 42) .u8))
            (.ret none), .stop⟩
          (.step ⟨env, m,
            .assign (.deref (.var "p" (.ptr .u8)) .u8) (.const (.int 42) .u8),
            .seq (.ret none) .stop⟩) := Step.seq
      have h2 : Step ⟨env, m,
            .assign (.deref (.var "p" (.ptr .u8)) .u8) (.const (.int 42) .u8),
            .seq (.ret none) .stop⟩
          (.step ⟨env, m', .ret none, .stop⟩) :=
        Step.assignHeap (he := by simp [evalExpr])
          (hs := hstore) (h := Resume.seq ..)
      have h3 : Step ⟨env, m', .ret none, .stop⟩ (.ret .undef m') := Step.retNone
      refine ⟨.undef, m', ?_, ?_⟩
      · exact HaltsTo.step h1 (HaltsTo.step h2 (HaltsTo.ret h3))
      · refine ⟨b, o, rfl, rfl, ?_, ?_, ?_⟩
        · exact Mem.stored_load hb
        · intro b' j hne
          exact Mem.stored_cell_other hne
        · intro j hj
          exact Mem.stored_cell_same_out hblk hj

-- Axiom report: the worked contract rests only on the kernel's primitives.
#print axioms storeByte_totalCorrect

end Sealean.Examples
