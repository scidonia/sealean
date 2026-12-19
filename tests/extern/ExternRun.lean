/-
  Driver for the typed-call extern registry rows.

  Runs the downstream registration/lookup/assumption checks, resolved
  signatures, modeled `malloc`/`calloc`/`free`/`realloc`/`memcpy` behavior,
  typed `malloc` destination binding to `.ptr .u8`, and opaque refusal without
  a witness.

  Rows print `PASS <row>` or `FAIL <row>: <detail>`; the run ends with
  `N passed, M failed`. Exit status: 0 every row passed, 1 a row failure,
  2 a usage or setup error.
-/
import Sealean.C.Source.ExternStep
import Sealean.C.Source.ExternSig
import Fixture

open Sealean
open Sealean.C.Source

namespace ExternRun

/-! ## Row bookkeeping -/

private structure Tally where
  passed : Nat := 0
  failed : Nat := 0

private def passRow (t : Tally) (row : String) : IO Tally := do
  IO.println s!"PASS {row}"
  pure { t with passed := t.passed + 1 }

private def failRow (t : Tally) (row detail : String) : IO Tally := do
  IO.eprintln s!"FAIL {row}: {detail}"
  pure { t with failed := t.failed + 1 }

private def pureRow (t : Tally) (row : String) (r : Except String Unit) :
    IO Tally :=
  match r with
  | .ok () => passRow t row
  | .error detail => failRow t row detail

private def expectTrue (what : String) (cond : Bool) : Except String Unit :=
  if cond then .ok () else .error what

private def expectSig (R : ExternRegistry) (name : String)
    (ps : List LibParam) (ret : STy) : Except String Unit :=
  match resolveTypedCall R name with
  | .ok (ps', ret') =>
      if decide (ps' = ps) && decide (ret' = ret) then .ok ()
      else .error s!"resolveTypedCall {name} = ({repr ps'}, {repr ret'})"
  | .error e => .error s!"resolveTypedCall {name} failed: {repr e}"

/-! ## Rows -/

private def downstreamRegistrationRow : Except String Unit := do
  match downstreamRegistry.lookup "acme_buf_acquire" with
  | none => throw "acme_buf_acquire is not registered"
  | some e =>
    expectTrue "acme contract name" (decide (e.contract.name = "acme_buf_acquire"))
    expectTrue "acme contract params" (decide (e.contract.params = [.size]))
    expectTrue "acme contract result" (decide (e.contract.result = .ptr .u8))
    expectTrue "acme contract ownership"
      (decide (e.contract.effect.ownership = .acquire))
    expectTrue "acme contract trust"
      (decide (e.contract.trust = .assumed "downstream.acme:buf_acquire"))
    match e.assumptionId? with
    | some id =>
      expectTrue "acme entry assumption id"
        (decide (id = "downstream.acme:buf_acquire"))
    | none => throw "acme entry has no assumption id"
    match e.exec? with
    | none => pure ()
    | some _ => throw "opaque entry has an executable transition"
    match e.toKernel with
    | none => pure ()
    | some _ => throw "opaque entry has a verified kernel"
  expectTrue
    s!"downstream assumptions: {repr downstreamRegistry.assumptions}"
    (decide (downstreamRegistry.assumptions =
      [("acme_buf_acquire", "downstream.acme:buf_acquire")]))
  expectTrue
    s!"default assumptions: {repr defaultExternRegistry.assumptions}"
    (decide (defaultExternRegistry.assumptions = []))

private def resolvedSignaturesRow : Except String Unit := do
  expectSig defaultExternRegistry "malloc" [.size] (.ptr .void)
  expectSig defaultExternRegistry "calloc" [.size, .size] (.ptr .void)
  expectSig defaultExternRegistry "free" [.objPtr] .void
  expectSig defaultExternRegistry "realloc" [.objPtr, .size] (.ptr .void)
  expectSig defaultExternRegistry "memcpy" [.objPtr, .objPtr, .size] .void
  expectSig downstreamRegistry "acme_buf_acquire" [.size] (.ptr .u8)
  expectTrue "libSig \"realloc\" = none" (decide (libSig "realloc" = none))

private def modeledMallocRow : Except String Unit := do
  match externExecWith defaultExternRegistry "malloc" Mem.empty [.int 4] with
  | .error f => throw s!"malloc faulted: {repr f}"
  | .ok (m', v) =>
    expectTrue s!"malloc result {repr v}" (decide (v = .ptr 1 0))
    expectTrue s!"malloc next {m'.next}" (decide (m'.next = 2))
    match m'.blocks 1 with
    | none => throw "malloc left block 1 unallocated"
    | some blk =>
      expectTrue s!"malloc block size {blk.size}" (decide (blk.size = 4))
      expectTrue "malloc block not writable" (blk.writable 0)
      expectTrue s!"malloc cell 0: {repr (m'.cell? 1 0)}"
        (decide (m'.cell? 1 0 = some .undef))
      expectTrue s!"malloc cell 4: {repr (m'.cell? 1 4)}"
        (decide (m'.cell? 1 4 = none))

private def modeledCallocRow : Except String Unit := do
  match externExecWith defaultExternRegistry "calloc" Mem.empty [.int 2, .int 3] with
  | .error f => throw s!"calloc faulted: {repr f}"
  | .ok (m', v) =>
    expectTrue s!"calloc result {repr v}" (decide (v = .ptr 1 0))
    expectTrue s!"calloc next {m'.next}" (decide (m'.next = 2))
    match m'.blocks 1 with
    | none => throw "calloc left block 1 unallocated"
    | some blk =>
      expectTrue s!"calloc block size {blk.size}" (decide (blk.size = 6))
      expectTrue s!"calloc cell 0: {repr (m'.cell? 1 0)}"
        (decide (m'.cell? 1 0 = some (.byte (0 : UInt8))))
      expectTrue s!"calloc cell 5: {repr (m'.cell? 1 5)}"
        (decide (m'.cell? 1 5 = some (.byte (0 : UInt8))))
      expectTrue s!"calloc cell 6: {repr (m'.cell? 1 6)}"
        (decide (m'.cell? 1 6 = none))

private def modeledFreeRow : Except String Unit := do
  let m1 : Mem := (Mem.alloc Mem.empty 4).1
  match externExecWith defaultExternRegistry "free" m1 [.ptr 1 0] with
  | .error f => throw s!"free faulted: {repr f}"
  | .ok (m2, v) =>
    expectTrue s!"free result {repr v}" (decide (v = .undef))
    expectTrue s!"free next {m2.next}" (decide (m2.next = 2))
    match m2.blocks 1 with
    | none => pure ()
    | some _ => throw "free left block 1 live"

private def modeledReallocRow : Except String Unit := do
  let m1 : Mem := (Mem.alloc Mem.empty 4).1
  match m1.store .u8 1 0 (.int 7) with
  | .error f => throw s!"setup store faulted: {repr f}"
  | .ok m2 =>
    match externExecWith defaultExternRegistry "realloc" m2 [.ptr 1 0, .int 8] with
    | .error f => throw s!"realloc faulted: {repr f}"
    | .ok (m3, v) =>
      expectTrue s!"realloc result {repr v}" (decide (v = .ptr 2 0))
      expectTrue s!"realloc next {m3.next}" (decide (m3.next = 3))
      match m3.blocks 1 with
      | none => pure ()
      | some _ => throw "realloc left the old block live"
      match m3.blocks 2 with
      | none => throw "realloc did not allocate block 2"
      | some blk =>
        expectTrue s!"realloc block size {blk.size}" (decide (blk.size = 8))
        expectTrue s!"realloc copied byte 0: {repr (m3.cell? 2 0)}"
          (decide (m3.cell? 2 0 = some (.byte (7 : UInt8))))
        expectTrue s!"realloc cell 4: {repr (m3.cell? 2 4)}"
          (decide (m3.cell? 2 4 = some .undef))
        expectTrue s!"realloc cell 8: {repr (m3.cell? 2 8)}"
          (decide (m3.cell? 2 8 = none))

private def byteBlock (xs : List UInt8) : Alloc :=
  { size := xs.length,
    data := fun o => MemVal.byte (xs.getD o 0),
    writable := fun _ => true }

private def modeledMemcpyRow : Except String Unit := do
  let m : Mem :=
    { blocks := fun x =>
        if x = 1 then some (byteBlock [10, 20, 30, 40])
        else if x = 2 then some (byteBlock [0, 0, 0, 0])
        else none,
      next := 3 }
  match externExecWith defaultExternRegistry "memcpy" m [.ptr 2 0, .ptr 1 0, .int 4] with
  | .error f => throw s!"memcpy faulted: {repr f}"
  | .ok (m', v) =>
    expectTrue s!"memcpy result {repr v}" (decide (v = .undef))
    expectTrue s!"memcpy next {m'.next}" (decide (m'.next = 3))
    expectTrue s!"memcpy dst byte 0: {repr (m'.cell? 2 0)}"
      (decide (m'.cell? 2 0 = some (.byte (10 : UInt8))))
    expectTrue s!"memcpy dst byte 3: {repr (m'.cell? 2 3)}"
      (decide (m'.cell? 2 3 = some (.byte (40 : UInt8))))
    expectTrue s!"memcpy src byte 0: {repr (m'.cell? 1 0)}"
      (decide (m'.cell? 1 0 = some (.byte (10 : UInt8))))

/-- An overlapping `memcpyPre` call is outside the contract pre-domain and
refused, while a disjoint call on the same heap is admitted. -/
private def memcpyOverlapRefusedRow : Except String Unit := do
  let m : Mem :=
    { blocks := fun x =>
        if x = 1 then some (byteBlock [10, 20, 30, 40])
        else if x = 2 then some (byteBlock [0, 0, 0, 0])
        else none,
      next := 3 }
  expectTrue "same-block overlapping memcpyPre accepted"
    (decide (memcpyPre [.ptr 1 0, .ptr 1 0, .int 4] m = false))
  expectTrue "partially overlapping memcpyPre accepted"
    (decide (memcpyPre [.ptr 1 2, .ptr 1 0, .int 4] m = false))
  expectTrue "disjoint memcpyPre refused"
    (decide (memcpyPre [.ptr 2 0, .ptr 1 0, .int 4] m = true))

private def typedMallocDestRow : Except String Unit := do
  match checkStmtWithExtern shippedRegistry defaultExternRegistry
      { funcs := [] } .void [("p", .ptr .u8)]
      (.externCall "malloc" [.num 4 .int] (some ("p", .ptr .u8))) with
  | .ok Γ' =>
    expectTrue s!"checked environment: {repr Γ'}"
      (decide (Γ' = [("p", .ptr .u8)]))
  | .error msg => throw s!"checkStmtWithExtern failed: {msg}"

private def acmeProgramRow : Except String Unit := do
  match checkProgramWithExtern shippedRegistry downstreamRegistry acmeProgram with
  | .ok () => pure ()
  | .error msg => throw s!"checkProgramWithExtern failed: {msg}"

private def opaqueRefusalRow : Except String Unit := do
  match externExecWith downstreamRegistry "acme_buf_acquire" Mem.empty [.int 4] with
  | .error .undefinedValue => pure ()
  | .error f =>
    throw s!"externExecWith expected undefinedValue, got fault {repr f}"
  | .ok _ => throw "opaque acme_buf_acquire executed without a witness"
  match externCallExecWith downstreamRegistry (fun _ => none) Mem.empty
      "acme_buf_acquire" [.num 4 .int] with
  | .error .undefinedValue => pure ()
  | .error f =>
    throw s!"externCallExecWith expected undefinedValue, got fault {repr f}"
  | .ok _ => throw "externCallExecWith executed opaque acme_buf_acquire without a witness"

private def opaqueStepWitnessRow : Except String Unit := do
  match witnessOpaqueRegistry.lookup "witness_opaque" with
  | none => throw "witness_opaque is not registered"
  | some e =>
    expectTrue "witness contract name"
      (decide (e.contract.name = "witness_opaque"))
    expectTrue "witness contract params"
      (decide (e.contract.params = []))
    expectTrue "witness contract result"
      (decide (e.contract.result = .void))
    expectTrue "witness contract pre"
      (decide (witnessOpaqueContract.pre [] Mem.empty = true))
    match e.assumptionId? with
    | some id =>
      expectTrue "witness entry assumption id"
        (decide (id = "witness.opaque"))
    | none => throw "witness entry has no assumption id"
  expectSig witnessOpaqueRegistry "witness_opaque" [] .void

/-! ## Entry point -/

private def usage : String := "usage: ExternRun.lean [--help]"

private def runAll : IO UInt32 := do
  let mut t : Tally := {}
  t ← pureRow t "downstream-registration" downstreamRegistrationRow
  t ← pureRow t "resolved-signatures" resolvedSignaturesRow
  t ← pureRow t "modeled-malloc" modeledMallocRow
  t ← pureRow t "modeled-calloc" modeledCallocRow
  t ← pureRow t "modeled-free" modeledFreeRow
  t ← pureRow t "modeled-realloc" modeledReallocRow
  t ← pureRow t "modeled-memcpy" modeledMemcpyRow
  t ← pureRow t "memcpy-overlap-refused" memcpyOverlapRefusedRow
  t ← pureRow t "typed-malloc-destination" typedMallocDestRow
  t ← pureRow t "acme-program" acmeProgramRow
  t ← pureRow t "opaque-refusal" opaqueRefusalRow
  t ← pureRow t "opaque-step-witness" opaqueStepWitnessRow
  IO.println s!"{t.passed} passed, {t.failed} failed"
  return if t.failed = 0 then 0 else 1

end ExternRun

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => ExternRun.runAll
  | ["--help"] =>
    IO.println ExternRun.usage
    return 0
  | _ =>
    IO.eprintln ExternRun.usage
    return 2
