/-
Statement triples over the computable statement semantics.

`Triple P st k Q` says that every run of `st` under a heap and locals satisfying
`P` reaches an outcome satisfying `Q`; the continuation is part of the state the
triple is indexed by, which is the shape `Step` already has. `Returns` is the
return-only postcondition the worked contracts use, and `HaltFrom` — the
outcome-level resumption relation — turns a continuation's result back into a
run, so it lives here below the loop layer that also uses it.

The statement rules delivered here are `skip_rule`, `seq_rule`,
`assignLocal_rule`, `assignHeap_rule` and `retNone_rule`, each sound against
`Step`; `ite`, call, extern, block, `break` and `continue` have no statement
rule here. `store_agreesOutside` reads the store's region agreement off
`Contracts.Frame.mem_store`, and `store_frame` is the frame rule:
`(star P (pointsTo b o c v)).holds m'` from a preserved assertion, the written
cell, their footprint disjointness, and the stored value's load. Preservation is
premise-carrying in `Stable`, because `Assertion.holds` is opaque and its
footprint does not determine it; `stable_pure` and `pure_disjoint` discharge the
premises for a pure fact. `satisfiesTotal_of_triple` connects the calculus to
`Contracts.SatisfiesTotal`.
-/

import Sealean.Contracts.Frame
import Sealean.Semantics.Run

namespace Sealean.Proofs

open Sealean

/-- A statement-level total-correctness triple: from every `P`-state, running
`st` in continuation `k` reaches an outcome satisfying `Q`. -/
def Triple (P : Env → Mem → Prop) (st : Stmt) (k : Cont) (Q : Outcome → Prop) : Prop :=
  ∀ env m, P env m → ∃ o, Q o ∧ HaltsTo ⟨env, m, st, k⟩ o

/-- The return-only outcome postcondition: a return satisfying `R`, and no
other outcome. -/
def Returns (R : Val → Mem → Prop) : Outcome → Prop
  | .ret v m => R v m
  | .step _ => False
  | .fault _ => False

/-- Resuming from an outcome halts at another. -/
inductive HaltFrom : Outcome → Outcome → Prop
  | ret {v : Val} {m : Mem} : HaltFrom (.ret v m) (.ret v m)
  | fault {f : Fault} : HaltFrom (.fault f) (.fault f)
  | step {s : State} {o : Outcome} (h : HaltsTo s o) : HaltFrom (.step s) o

/-- A step into a resuming halting run is a halting run. -/
theorem HaltFrom.haltsTo {s : State} {o' o : Outcome} (hs : Step s o') (h : HaltFrom o' o) :
    HaltsTo s o := by
  cases h with
  | ret => exact HaltsTo.ret hs
  | fault => exact HaltsTo.fault hs
  | step hh => exact HaltsTo.step hs hh

/-- `skip` hands the state to the continuation: the triple at `skip` is the
continuation's resumption satisfying the postcondition. -/
theorem skip_rule {P : Env → Mem → Prop} {k : Cont} {Q : Outcome → Prop}
    (h : ∀ env m, P env m → ∃ o, Q o ∧ HaltFrom (finish env m k) o) :
    Triple P .skip k Q := by
  intro env m hP
  obtain ⟨o, hQ, hH⟩ := h env m hP
  exact ⟨o, hQ, HaltFrom.haltsTo (Step.skip (Resume_finish env m k)) hH⟩

/-- A sequence runs its first statement under the second's continuation, which
is the semantics' own sequence step. -/
theorem seq_rule {P : Env → Mem → Prop} {a b : Stmt} {k : Cont} {Q : Outcome → Prop}
    (h : Triple P a (.seq b k) Q) : Triple P (.seq a b) k Q := by
  intro env m hP
  obtain ⟨o, hQ, hH⟩ := h env m hP
  exact ⟨o, hQ, HaltsTo.step Step.seq hH⟩

/-- A local assignment never touches the heap: the rule carries the evaluated
value's resumption and the evaluation fault. -/
theorem assignLocal_rule {P : Env → Mem → Prop} {x : VarName} {e : Expr} {k : Cont}
    {Q : Outcome → Prop}
    (hok : ∀ env m, P env m → ∀ v, evalExpr env m e = .ok v →
      ∃ o, Q o ∧ HaltFrom (finish (env.update x v) m k) o)
    (herror : ∀ env m, P env m → ∀ f, evalExpr env m e = .error f → Q (.fault f)) :
    Triple P (.assign (.local x) e) k Q := by
  intro env m hP
  cases h : evalExpr env m e with
  | ok v =>
      obtain ⟨o, hQ, hH⟩ := hok env m hP v h
      exact ⟨o, hQ,
        HaltFrom.haltsTo (Step.assignLocal h (Resume_finish (env.update x v) m k)) hH⟩
  | error f =>
      exact ⟨.fault f, herror env m hP f h,
        HaltsTo.fault (Step.assignLocalFault h)⟩

/-- Assignment through an lvalue is a heap store: one obligation for the stored
heap's resumption and one for either fault arm. -/
theorem assignHeap_rule {P : Env → Mem → Prop} {lv : LValue} {e : Expr} {k : Cont}
    {Q : Outcome → Prop}
    (hok : ∀ env m, P env m → ∀ v, evalExpr env m e = .ok v →
      ∀ m', storeLValue env m lv v = .ok m' →
        ∃ o, Q o ∧ HaltFrom (finish env m' k) o)
    (herror : ∀ env m, P env m → ∀ f,
      (evalExpr env m e = .error f ∨
        ∃ v, evalExpr env m e = .ok v ∧ storeLValue env m lv v = .error f) →
      Q (.fault f))
    (hlv : ∀ env m, P env m → lv.IsNonlocal) :
    Triple P (.assign lv e) k Q := by
  intro env m hP
  cases he : evalExpr env m e with
  | ok v =>
      cases hs : storeLValue env m lv v with
      | ok m' =>
          obtain ⟨o, hQ, hH⟩ := hok env m hP v he m' hs
          exact ⟨o, hQ,
            HaltFrom.haltsTo (Step.assignHeap he hs (Resume_finish env m' k)
              (hlv env m hP)) hH⟩
      | error f =>
          exact ⟨.fault f, herror env m hP f (Or.inr ⟨v, he, hs⟩),
            HaltsTo.fault (Step.assignHeapStoreFault he hs (hlv env m hP))⟩
  | error f =>
      exact ⟨.fault f, herror env m hP f (Or.inl he),
        HaltsTo.fault (Step.assignHeapEvalFault he (hlv env m hP))⟩

/-- `return;` unwinds to the continuation's return resumption. -/
theorem retNone_rule {P : Env → Mem → Prop} {k : Cont} {Q : Outcome → Prop}
    (h : ∀ env m, P env m → ∃ o, Q o ∧ HaltFrom (finishRet env m k .undef) o) :
    Triple P (.ret none) k Q := by
  intro env m hP
  obtain ⟨o, hQ, hH⟩ := h env m hP
  exact ⟨o, hQ,
    HaltFrom.haltsTo (Step.retNoneResume (ResumeRet_finishRet env m k .undef)) hH⟩

/-- A successful store agrees with the old heap outside the stored region. -/
theorem store_agreesOutside {m m' : Mem} {c : Chunk} {b : Block} {o : Offset} {v : Val}
    (h : m.store c b o v = .ok m') :
    Contracts.Frame.agreesOutside m m' b o (Chunk.size c) :=
  Contracts.Frame.mem_store (Contracts.Frame.refl m b o (Chunk.size c)) h
    ⟨Nat.le_refl o, Nat.le_refl (o + Chunk.size c)⟩

/-- An assertion is stable under writes in a region: two heaps that agree
outside the region give the same truth. This is a premise rather than a theorem
because `Assertion.holds` is opaque and its footprint does not determine it. -/
def Stable (P : Contracts.Assertion) (b : Block) (o len : Nat) : Prop :=
  ∀ m m', Contracts.Frame.agreesOutside m m' b o len → P.holds m → P.holds m'

/-- A store preserves a stable assertion. -/
theorem store_preserves {P : Contracts.Assertion} {m m' : Mem} {c : Chunk} {b : Block}
    {o : Offset} {v : Val} (h : m.store c b o v = .ok m')
    (hstable : Stable P b o (Chunk.size c)) (hP : P.holds m) :
    P.holds m' :=
  hstable m m' (store_agreesOutside h) hP

/-- A pure fact is stable under every store: its truth does not read the heap. -/
theorem stable_pure (φ : Prop) (b : Block) (o len : Nat) :
    Stable (Contracts.Assertion.pure φ) b o len :=
  fun _ _ _ h => h

/-- A pure fact's empty footprint is disjoint from every footprint. -/
theorem pure_disjoint (φ : Prop) (fp : Contracts.Footprint) :
    (Contracts.Assertion.pure φ).fp.Disjoint fp := by
  intro l hl
  have h : l ∈ (Contracts.Footprint.empty : Contracts.Footprint) := by
    simpa [Contracts.Assertion.pure] using hl
  exact absurd h (Contracts.Footprint.mem_empty l)

/-- The store's region agreement is the footprint-indexed agreement of the
written range: another block is untouched, and the written block agrees outside
the range. -/
theorem mem_store_cells_outside {m m' : Mem} {c : Chunk} {b : Block} {o : Offset}
    {v : Val} (h : m.store c b o v = .ok m') :
    Contracts.agreesOutside m m' (Contracts.Footprint.range b o (Chunk.size c)) := by
  intro b' j hj
  by_cases hb : b' = b
  · subst hb
    have hout : ¬ (o ≤ j ∧ j < o + Chunk.size c) := by
      intro hmem
      exact hj (Contracts.Footprint.mem_range_iff.mpr ⟨rfl, hmem.1, hmem.2⟩)
    exact ((store_agreesOutside h).2 j hout).symm
  · exact ((Contracts.Frame.cell_other (store_agreesOutside h) b' j hb)).symm

/-- The frame rule: a stable assertion, the written cell and their disjointness
hold after the store, together with the footprint agreement. The stored value's
load is the caller's fact, packaged beside the preserved assertion. -/
theorem store_frame {P : Contracts.Assertion} {m m' : Mem} {c : Chunk} {b : Block}
    {o : Offset} {v : Val} (hstable : Stable P b o (Chunk.size c))
    (hs : m.store c b o v = .ok m')
    (hd : P.fp.Disjoint (Contracts.Footprint.range b o (Chunk.size c)))
    (hP : P.holds m) (hload : m'.load c b o = .ok v) :
    (Contracts.Assertion.star P (Contracts.Assertion.pointsTo b o c v)).holds m' ∧
      Contracts.agreesOutside m m' (Contracts.Footprint.range b o (Chunk.size c)) :=
  ⟨⟨store_preserves hs hstable hP, hload, hd⟩, mem_store_cells_outside hs⟩

/-- A triple at the empty continuation is the contract's total correctness. -/
theorem satisfiesTotal_of_triple {f : Func} {c : Contracts.Contract}
    (h : ∀ args m, c.pre args m →
      Triple (fun env m' => env = Contracts.bindArgs f.params args ∧ m' = m)
        f.body .stop (Returns (c.post args m))) :
    Contracts.SatisfiesTotal f c := by
  intro args m hpre
  obtain ⟨o, ho, hrun⟩ := h args m hpre (Contracts.bindArgs f.params args) m ⟨rfl, rfl⟩
  cases o with
  | step s => exact absurd ho (by simp [Returns])
  | fault fl => exact absurd ho (by simp [Returns])
  | ret v m' =>
      exact ⟨v, m', by simpa [Contracts.initState] using hrun, ho⟩

end Sealean.Proofs
