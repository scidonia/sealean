/-
The runnable rows for the contract-aware extern step: the projection round
trip, the `strlen` and `malloc` fixtures executed through the oracle dispatch,
an unregistered spelling's fallback, and the argument adapter.

Each row executes the dispatch and asserts its exact result and heap, so a
dispatch that leaves a registered name uninterpreted (`externCallExec`'s
`.error .undefinedValue`) faults at the row's own assertion rather than at
elaboration. The kernel facts about the dispatch — the concrete results, the
post witnesses and the axiom census — are in `ExternStepCheck.lean`, which this
driver does not import.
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

/-! ## The rows -/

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
