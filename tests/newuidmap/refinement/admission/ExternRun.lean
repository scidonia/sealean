/-
The runnable rows for the contract-aware extern step: the projection round
trip, a registered `memcpy` dispatch, an unregistered spelling's fallback, and
the `malloc` dispatch witness.

The contract dispatch picks its post witness with a classical choice, so the
specification-level step is not computable. The runnable rows execute
`externCallExecO` with a finite oracle and assert its exact `Except` result and
heap; the specification-level theorems (`externCallExecC`) are checked when the
file elaborates. The unregistered row observes that the spelling is absent from
the inventory and the dispatch's fallback fault; the kernel also reduces
`externCallExecC` itself on that term, since the fallback branch never reaches
`contractCall`. The adapter row observes the two shapes the C calls and the
contracts disagree on, together with a row whose call already matches its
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

/-- The argument list `strlen(src)`. -/
def strlenArgs : List SExpr := [.var "src" (.ptr .u8)]

/-- An environment with no binding: the fixtures pass their arguments as
bound values and literals. -/
def emptyEnv : Env := fun _ => none

/-- The fault an extern step reports, or `none` for a successful step. -/
def faultOf : Except Fault (Mem × Val) → Option Fault
  | .error f => some f
  | .ok _ => none

/-- The bytes at `(b, o)` for `n` cells, or `none` when a cell is not a
concrete byte. -/
def bytesAt (m : Mem) (b : Block) (o : Offset) (n : Nat) : Option (List UInt8) :=
  (List.range n).mapM fun i =>
    match m.cell? b (o + i) with
    | some (.byte x) => some x
    | _ => none

/-- The cells `[0, n)` of a block, in order. -/
def heapCells (m : Mem) (b : Block) (n : Nat) : List (Option MemVal) :=
  (List.range n).map (fun i => m.cell? b i)

/-- The computable oracle the runnable extern step takes: the concrete kernels
for the `strlen`, `memcpy` and `malloc` fixtures.

`strlen` reads the three bytes at block `1`; `memcpy` reads the source bytes and
writes them at the destination, returning the destination pointer; `malloc`
allocates a fresh block of the requested extent. A call outside these fixtures
has no answer. -/
def witnessOracle : ExternOracle
  | w, "strlen", [.ptr 1 0] => some (w, .int 3)
  | w, "memcpy", [.ptr db do_, .ptr sb so, .int n] =>
      match bytesAt w.mem sb so n.toNat with
      | some bytes =>
          some ({ w with mem := Sealean.Extern.memWriteBytes w.mem db do_ bytes },
            .ptr db do_)
      | none => none
  | w, "malloc", [.int n] =>
      let r := w.mem.alloc n.toNat
      some ({ w with mem := r.1 }, .ptr r.2 0)
  | _, _, _ => none

/-! ## The rows' observations -/

/-- The projection returns the heap it started from, read at its next identity
and at the cells of both fixture blocks. -/
def projectionCheck : Bool :=
  (memOfWorld (worldOf copyHeap)).next == copyHeap.next &&
    (memOfWorld (worldOf copyHeap)).cell? 1 0 == copyHeap.cell? 1 0 &&
    (memOfWorld (worldOf copyHeap)).cell? 2 0 == copyHeap.cell? 2 0 &&
    (memOfWorld (worldOf copyHeap)).cell? 2 3 == copyHeap.cell? 2 3

/-- The `strlen` fixture executed through the oracle dispatch: the result is
`3` and the heap is unchanged. -/
def registeredCheck : Bool :=
  match externCallExecO witnessOracle argEnv copyHeap "strlen" strlenArgs with
  | .ok (m', v) =>
      m'.next == copyHeap.next &&
        heapCells m' 1 4 == heapCells copyHeap 1 4 &&
        decide (v = .int 3)
  | .error _ => false

/-- The `jpeg_read_scanlines` spelling is absent from the inventory, and the
dispatch's fallback on the fixture heap and argument list faults
`undefinedValue`. -/
def unregisteredCheck : Bool :=
  !(rowOf? "jpeg_read_scanlines").isSome &&
    (match externCallExecO witnessOracle argEnv copyHeap "jpeg_read_scanlines"
        probeArgs with
     | .error .undefinedValue => true
     | _ => false)

/-- The `malloc(4)` fixture executed through the oracle dispatch: a fresh block
`1` and the next identity `2`. -/
def mallocCheck : Bool :=
  match externCallExecO witnessOracle emptyEnv Mem.empty "malloc" [.num 4 .u64] with
  | .ok (m', v) =>
      m'.next == 2 && (m'.blocks 1).isSome && decide (v = .ptr 1 0)
  | .error _ => false

/-- The `memcpy` fixture executed through the oracle dispatch: the four source
bytes reach the destination and the destination pointer is returned. -/
def oracleFaithfulCheck : Bool :=
  match externCallExecO witnessOracle argEnv copyHeap "memcpy" copyArgs with
  | .ok (m', v) =>
      m'.next == copyHeap.next &&
        heapCells m' 2 4 ==
          [some (.byte 97), some (.byte 98), some (.byte 99), some (.byte 0)] &&
        decide (v = .ptr 2 0)
  | .error _ => false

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

/-- The `strlen` fixture's dispatch result is exactly the unchanged heap and
`3`. -/
example :
    externCallExecO witnessOracle argEnv copyHeap "strlen" strlenArgs =
      .ok (copyHeap, .int 3) := rfl

/-- The `malloc(4)` fixture's dispatch result is the fresh block and the next
identity. -/
example :
    externCallExecO witnessOracle emptyEnv Mem.empty "malloc" [.num 4 .u64] =
      .ok ((Mem.alloc Mem.empty 4).1, .ptr 1 0) := rfl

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

/-- The oracle dispatch answers the `memcpy` fixture with a post-satisfying
pair. -/
theorem memcpy_oracle_post :
    ∃ w' v, externCallExecO witnessOracle argEnv copyHeap "memcpy" copyArgs =
        .ok (memOfWorld w', v) ∧
      Sealean.Extern.memcpyContract.post (worldOf copyHeap)
        [.ptr 2 0, .ptr 1 0, .int 4] w' v := by
  refine ⟨_, .ptr 2 0, ?_, memcpy_post_witness⟩
  rfl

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
#print axioms externCallExecO_faithful
#print axioms externCallExecO_unregistered
#print axioms memcpy_oracle_post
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
     ("extern-arg-adapter", argAdapterCheck),
     ("extern-oracle-faithful", oracleFaithfulCheck)]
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
