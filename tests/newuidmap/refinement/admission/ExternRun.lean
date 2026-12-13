/-
The runnable rows for the contract-aware extern step: the projection round
trip, a registered `memcpy` dispatch, an unregistered spelling's fallback, and
the `malloc` dispatch witness.

The contract dispatch picks its post witness with a classical choice, so a
registered call's result is specified rather than computed. A row therefore
observes the computable part of the dispatch — the inventory lookup, the
argument evaluation against the signature's parameter kinds and the row's
precondition — while the post-satisfying pair is a theorem checked when the
file elaborates. The unregistered row observes that the spelling is absent from
the inventory and the concrete result of `externCallExec`; the kernel also
reduces `externCallExecC` itself on that term, since the fallback branch never
reaches `contractCall`. The adapter row observes the two shapes the C calls and
the contracts disagree on, together with a row whose call already matches its
contract.
-/
import Sealean.C.Source.ExternStep

namespace RefinementExternRun

open Sealean Sealean.C.Source

/-- The heap `memcpy` copies from and to: block `1` holds `"abc"` and a NUL,
block `2` is a fresh four-byte buffer. -/
def copyHeap : Mem := (Sealean.Extern.strBufWorld [97, 98, 99] 4).mem

/-- An environment binding the two pointers `memcpy` receives. -/
def argEnv : Env :=
  fun x =>
    if x = "dst" then some (.ptr 2 0)
    else if x = "src" then some (.ptr 1 0) else none

/-- The argument list `memcpy(dst, src, 4)`. -/
def copyArgs : List SExpr :=
  [.var "dst" (.ptr .u8), .var "src" (.ptr .u8), .num 4 .u64]

/-- A one-argument list for a spelling outside the inventory. -/
def probeArgs : List SExpr := [.var "dst" (.ptr .u8)]

/-- The fault an extern step reports, or `none` for a successful step. -/
def faultOf : Except Fault (Mem × Val) → Option Fault
  | .error f => some f
  | .ok _ => none

/-! ## The rows' observations -/

/-- The projection returns the heap it started from, read at its next identity
and at the cells of both fixture blocks. -/
def projectionCheck : Bool :=
  (memOfWorld (worldOf copyHeap)).next == copyHeap.next &&
    (memOfWorld (worldOf copyHeap)).cell? 1 0 == copyHeap.cell? 1 0 &&
    (memOfWorld (worldOf copyHeap)).cell? 2 0 == copyHeap.cell? 2 0 &&
    (memOfWorld (worldOf copyHeap)).cell? 2 3 == copyHeap.cell? 2 3

/-- The `memcpy` spelling is in the inventory, its arguments evaluate against
its signature, and the row's precondition holds on the fixture heap. -/
def registeredCheck : Bool :=
  (rowOf? "memcpy").isSome &&
    (match libSig "memcpy" with
     | some (ps, _) =>
         match evalLibArgs argEnv copyHeap copyArgs ps with
         | .ok vs =>
             match rowOf? "memcpy" with
             | some r => r.contract.pre (worldOf copyHeap) vs
             | none => false
         | .error _ => false
     | none => false)

/-- The `jpeg_read_scanlines` spelling is absent from the inventory, and the
uninterpreted step on the fixture heap and argument list faults
`undefinedValue`. -/
def unregisteredCheck : Bool :=
  !(rowOf? "jpeg_read_scanlines").isSome &&
    decide (faultOf (externCallExec argEnv copyHeap "jpeg_read_scanlines"
      probeArgs) = some .undefinedValue)

/-- The `malloc` spelling is in the inventory and its precondition holds on the
empty heap with the argument `4`. -/
def mallocCheck : Bool :=
  (rowOf? "malloc").isSome &&
    Sealean.Extern.mallocContract.pre (worldOf Mem.empty) [.int 4]

/-- The two-argument `open` call and the five-argument `getpwuid_r` call reach
their contracts' preconditions after adaptation, and a matching call is left
alone. -/
def argAdapterCheck : Bool :=
  Sealean.Extern.openPre (worldOf copyHeap)
      (adaptArgs "open" [.ptr 1 0, .int 0]) &&
    Sealean.Extern.passwdLookupPre Sealean.Extern.passwdWitnessWorld
      (adaptArgs "getpwuid_r" [.int 1000, .ptr 3 0, .ptr 1 0, .int 40, .ptr 2 0]) &&
    decide (adaptArgs "sscanf" [.ptr 1 0, .ptr 2 0, .ptr 3 0] =
      [.ptr 1 0, .ptr 2 0, .ptr 3 0])

/-! ## The contract-level statements -/

/-- The projection law on the fixture heap. -/
example : memOfWorld (worldOf copyHeap) = copyHeap := memOfWorld_worldOf copyHeap

/-- A concrete `memcpy` post witness: the destination's four cells hold the
source bytes and the destination pointer is returned. -/
theorem memcpy_post_witness :
    Sealean.Extern.memcpyContract.post (worldOf copyHeap)
      [.ptr 2 0, .ptr 1 0, .int 4]
      { worldOf copyHeap with
        mem := Sealean.Extern.memWriteBytes copyHeap 2 0 [97, 98, 99, 0] }
      (.ptr 2 0) := by
  refine ⟨2, 0, 1, 0, 4, [97, 98, 99, 0], rfl, ?_, rfl, rfl, rfl, ?_, rfl, rfl,
    rfl⟩
  · exact Sealean.Extern.memBytesEqB_eq.mp (by decide)
  · exact Sealean.Extern.memBytesEqB_eq.mp (by decide)

/-- A registered name's step through `externCallExecC` returns the contract
world projected onto the heap together with a value satisfying the post. -/
theorem memcpy_registered_post :
    ∃ w' v, externCallExecC argEnv copyHeap "memcpy" copyArgs =
        .ok (memOfWorld w', v) ∧
      Sealean.Extern.memcpyContract.post (worldOf copyHeap)
        [.ptr 2 0, .ptr 1 0, .int 4] w' v := by
  have hsig : libSig "memcpy" =
      some ([.objPtr, .objPtr, .size], .void) := by decide
  have hvs : evalLibArgs argEnv copyHeap copyArgs [.objPtr, .objPtr, .size] =
      .ok [.ptr 2 0, .ptr 1 0, .int 4] := rfl
  have hpre : Sealean.Extern.memcpyContract.pre (worldOf copyHeap)
      [.ptr 2 0, .ptr 1 0, .int 4] = true := by decide
  have hfind : rowOf? "memcpy" =
      some { sym := Sealean.Extern.Sym.symMemcpy
             role := Sealean.Extern.Role.stringFormat
             arity := ⟨3, false⟩
             contract := Sealean.Extern.memcpyContract } := rfl
  have hex : ∃ p : Sealean.Extern.World × Val,
      Sealean.Extern.memcpyContract.post (worldOf copyHeap)
        [.ptr 2 0, .ptr 1 0, .int 4] p.1 p.2 :=
    ⟨⟨_, .ptr 2 0⟩, memcpy_post_witness⟩
  have hcall : contractCall Sealean.Extern.memcpyContract (worldOf copyHeap)
      [.ptr 2 0, .ptr 1 0, .int 4] = some (Classical.choose hex) := by
    simp only [contractCall]
    rw [if_pos hpre, dif_pos hex]
  refine ⟨(Classical.choose hex).1, (Classical.choose hex).2, ?_,
    contractCall_post hcall⟩
  unfold externCallExecC
  simp only [hsig, hvs, hfind, adaptArgs_memcpy, hcall]

/-- No inventory row carries the `jpeg_read_scanlines` spelling. -/
theorem jpeg_not_registered :
    ∀ r ∈ Sealean.Extern.rows, r.sym.toString ≠ "jpeg_read_scanlines" := by
  intro r hr h
  have hall : Sealean.Extern.rows.all
      (fun r => decide (r.sym.toString ≠ "jpeg_read_scanlines")) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hall r hr) h

/-- The unregistered step on the fixture term is the uninterpreted step, and
the kernel reduces both to the same fault. -/
theorem unregistered_step :
    externCallExecC argEnv copyHeap "jpeg_read_scanlines" probeArgs =
      externCallExec argEnv copyHeap "jpeg_read_scanlines" probeArgs :=
  externCallExecC_unregistered jpeg_not_registered

example :
    faultOf (externCallExec argEnv copyHeap "jpeg_read_scanlines" probeArgs) =
      some .undefinedValue := by
  decide

example :
    faultOf (externCallExecC argEnv copyHeap "jpeg_read_scanlines" probeArgs) =
      some .undefinedValue := by
  decide

/-- The `malloc(4)` dispatch selects a post-satisfying pair. -/
example :
    (contractCall Sealean.Extern.mallocContract (worldOf Mem.empty)
      [.int 4]).isSome = true :=
  contractCall_witness_malloc

/-- The two-argument `open` call is accepted once its mode is supplied. -/
example :
    Sealean.Extern.openPre (worldOf copyHeap)
      (adaptArgs "open" [.ptr 1 0, .int 0]) = true := by
  decide

/-- The unadapted two-argument `open` call is refused by the contract. -/
example :
    Sealean.Extern.openPre (worldOf copyHeap) [.ptr 1 0, .int 0] = false := by
  decide

/-- The five-argument `getpwuid_r` call is accepted once the result object is
dropped. -/
example :
    Sealean.Extern.passwdLookupPre Sealean.Extern.passwdWitnessWorld
      (adaptArgs "getpwuid_r"
        [.int 1000, .ptr 3 0, .ptr 1 0, .int 40, .ptr 2 0]) = true := by
  rw [adaptArgs_getpwuid_r]
  exact Sealean.Extern.passwd_found_witness.1

/-- The unadapted five-argument `getpwuid_r` call is refused by the contract. -/
example :
    Sealean.Extern.passwdLookupPre Sealean.Extern.passwdWitnessWorld
      [.int 1000, .ptr 3 0, .ptr 1 0, .int 40, .ptr 2 0] = false := by
  decide

/-! ## Axiom census -/

#print axioms memOfWorld_worldOf
#print axioms contractCall_post
#print axioms contractCall_faithful
#print axioms externCallExecC_unregistered
#print axioms externCallExecC_registered
#print axioms contractCall_witness_malloc
#print axioms memcpy_post_witness
#print axioms memcpy_registered_post
#print axioms jpeg_not_registered
#print axioms unregistered_step
#print axioms adaptArgs_open_short
#print axioms adaptArgs_open_full
#print axioms adaptArgs_getpwuid_r
#print axioms adaptArgs_getpwnam_r
#print axioms adaptArgs_memcpy
#print axioms adaptArgs_sscanf

end RefinementExternRun

open RefinementExternRun in
/-- Run the rows, print `PASS`/`FAIL` for each, and exit `0` when all pass. -/
def main : IO UInt32 := do
  let checks : List (String × Bool) :=
    [("extern-projection", projectionCheck),
     ("extern-registered-post", registeredCheck),
     ("extern-unregistered-equivalence", unregisteredCheck),
     ("extern-malloc-witness", mallocCheck),
     ("extern-arg-adapter", argAdapterCheck)]
  let mut passed := 0
  let mut failed := 0
  for (name, ok) in checks do
    if ok then
      IO.println s!"PASS {name}"
      passed := passed + 1
    else
      IO.println s!"FAIL {name}"
      failed := failed + 1
  IO.println s!"{passed} passed, {failed} failed"
  pure (if failed = 0 then 0 else 1)
