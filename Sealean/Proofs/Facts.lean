/-
The proof facts the semantics proofs reuse.

Every declaration here was stated and proved in a proof module, and several
were copied into each proof that needed them: the canonical `u64` modulo, the
three interpretation facts, the byte load, the finite-run relation and its
composition, the `&&` re-association, and run resumption. Stating each once
keeps their propositions and binder shapes from diverging.

`Steps` lives here rather than in `Sealean.Proofs.While` because `While` uses
`nat_mod_2_64` and so must import this module, which would otherwise import
`While` back. The two namespace-qualified facts below (`Sealean.C.Lex` and
`Sealean.C.SourceSemantics`) are declared in this module inside their original
namespaces, so their fully qualified names — which the executable checks cite —
are unchanged.
-/

import Sealean.Core.Ty
import Sealean.Core.Val
import Sealean.Core.Mem
import Sealean.Semantics.Eval
import Sealean.Semantics.Run

namespace Sealean.Proofs

/-- The finite-run relation: a sequence of machine steps reaching a state. -/
inductive Steps : State → State → Prop
  | refl (s : State) : Steps s s
  | step {s s' t : State} (h : Step s (.step s')) (ht : Steps s' t) : Steps s t

/-- A finite-run relation composes. -/
theorem Steps_trans {s t u : State} (h : Steps s t) (h' : Steps t u) : Steps s u := by
  induction h with
  | refl => exact h'
  | step hs _ ih => exact Steps.step hs (ih h')

/-- Canonical `u64` words are fixed by modulo `2^64`. -/
theorem nat_mod_2_64 (a : Nat) (h : a < 2 ^ 64) :
    (a : Int) % (2 ^ 64 : Int) = (a : Int) := by
  rw [Int.emod_eq_of_lt]
  · exact Int.natCast_nonneg a
  · exact_mod_cast h

/-- `x` as an unsigned byte interpreted at `.u8` is `x` itself. -/
theorem interpret_u8_of_range (x : Int) (h0 : 0 ≤ x) (h1 : x < 256) :
    Ty.interpret .u8 x = x := by
  simp [Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize, Int.emod_eq_of_lt h0 h1]

/-- A non-negative `x` below `2^64` is fixed by the `.u64` interpretation. -/
theorem interpret_u64_of (x : Int) (h0 : 0 ≤ x) (h : x < 2 ^ 64) :
    Ty.interpret .u64 x = x := by
  show Val.normalize 64 x = x
  unfold Val.normalize
  rw [Int.emod_eq_of_lt h0 h]

/-- For a non-negative `x` below `2^31`, the signed `int` interpretation is `x` itself. -/
theorem interpret_i32_of_range (x : Int) (h0 : 0 ≤ x) (h1 : x < 2 ^ 31) :
    Ty.interpret .i32 x = x := by
  have h2 : (2 : Int) ^ 32 = 4294967296 := by decide
  have h2' : (2 : Int) ^ (32 - 1) = 2147483648 := by decide
  have hmod : x % (2 : Int) ^ 32 = x := Int.emod_eq_of_lt h0 (by omega)
  show (let r := x % (2 : Int) ^ 32;
        if r < (2 : Int) ^ (32 - 1) then r else r - (2 : Int) ^ 32) = x
  dsimp only
  rw [hmod, h2', h2]
  exact ite_eq_left (by omega)

/-- A `u8` load from a cell holding a byte succeeds with that byte's value. -/
theorem mem_load_u8_byte {m : Mem} {b o : Nat} {c : UInt8}
    (h : m.cell? b o = some (.byte c)) :
    m.load .u8 b o = .ok (.int (c.toNat : Int)) := by
  have hnorm : Chunk.interpret .u8 (c.toNat : Int) = (c.toNat : Int) := by
    simp [Chunk.interpret, Val.normalize]
    rw [Int.emod_eq_of_lt]
    · exact Int.natCast_nonneg _
    · exact Int.ofNat_lt.mpr c.toNat_lt
  unfold Mem.cell? at h
  split at h
  · simp at h
  · rename_i blk hb
    split at h
    · rename_i hlt
      injection h with hv
      have h1 : ¬ o + 1 > blk.size := Nat.not_lt.mpr (Nat.succ_le_of_lt hlt)
      have h2 : ¬ o % 1 ≠ 0 := by rw [Nat.mod_one]; simp
      simp [Mem.load, hb, h1, h2, hv, Chunk.size, Chunk.align,
        Chunk.decode, Chunk.decodeBytes, hnorm]
    · simp at h

end Sealean.Proofs

namespace Sealean.C.SourceSemantics

/-- `&&` is associative up to its value and fault. -/
theorem eval_andThen_assoc (env : Env) (m : Mem) (a b c : Expr) :
    evalExpr env m (.andThen (.andThen a b) c) =
      evalExpr env m (.andThen a (.andThen b c)) := by
  simp only [evalExpr]
  cases ha : evalExpr env m a with
  | error f => simp only [] <;> rfl
  | ok va =>
      cases ht : Val.truthy va with
      | error f => simp only [ht] <;> rfl
      | ok ba =>
          cases ba
          · simp only [ht] <;> rfl
          · cases hb : evalExpr env m b with
            | error f => simp only [ht] <;> rfl
            | ok vb =>
                cases hu : Val.truthy vb with
                | error f => simp only [ht, hu] <;> rfl
                | ok bb =>
                    cases bb
                    · simp only [ht, hu] <;> rfl
                    · cases hc : evalExpr env m c with
                      | error f => simp only [ht, hu] <;> rfl
                      | ok vc =>
                          cases hv : Val.truthy vc with
                          | error f =>
                              simp only [ht, hu, hv] <;> rfl
                          | ok bc =>
                              cases bc <;> simp only [ht, hu, hv] <;> rfl

end Sealean.C.SourceSemantics

namespace Sealean.C.Lex

theorem resume_finish (env : Env) (m : Mem) (k : Cont) :
    Resume env m k (finish env m k) :=
  Resume_finish env m k

end Sealean.C.Lex
