/-
The write-request bridge: the C execution of `write_full` against the
transcription and the model's write-full boundary.

The bridge's observable is S0's write row: the `write_full` result, the bytes a
successful write accounted for, and the three-way request result (rejected,
allocation failure, request). It is stated over the model's own write path:
`newuidmapWrite` produces the verifier's rows and the formatted request buffer,
`cWriteFull` is the transcription of the loop that the C body runs, and
`writeFullKernel` is the model's boundary on that buffer.

The transcription side closes for every admitted input: each input lands in
exactly one of the three request outcomes, and a request carries the loop's
result and the request bytes to the boundary's pre and post in both the
whole-count success and the `-1`-with-prefix failure. The allocation failure is
the caller's `xmalloc`, on the caller's heap, and the `write_full` body
allocates nothing.

The executor half is value-only. The admitted closure does not commit a
`write_full` term, so no source run of it exists; the executor's observable is
the returned `Val`, and the loop's `(result, written)` pair is not a function of
that value. The transfer theorem is stated and instantiated at the `seven`
witness, and the heap gap is pinned by a block that the executor's frame
allocates and the source heap does not hold. What does close on the C side is
the loop body's one library call: the `write` extern step at both row outcomes,
full write and `EIO`, with the errno cell carrying the row's errno.

The non-value-determination statement carries the hypothesis `1 < count` rather
than `0 < count`: at a one-byte request the single writable step finishes the
loop, so no trace both writes a byte and then fails, and every trace's result is
`(-1, 0)` or `(0, 1)`. The two-byte hypothesis is what makes the failure branch
reachable after a write.
-/
import Sealean.Newuidmap.Write
import Sealean.Newuidmap.Extern
import Sealean.Newuidmap.Refinement
import Sealean.C.Source.Admission.Refinement
import Sealean.C.Source.Admission.Reconcile
import Sealean.C.Source.Program
import Sealean.Semantics.ExternFd

set_option maxRecDepth 1000000

namespace Sealean.Newuidmap.Bridge

open Sealean Sealean.Newuidmap Sealean.C.Source Sealean.C.Source.Admission

/-! ## The bridge vocabulary -/

structure WriteInput where
  v : Verifier
  is : List RowInputs
  m : Mem
  fd : Nat
  steps : List WriteStep

inductive WriteObservable where
  | rejected
  | allocFailure
  | wrote (result : Int) (written : List UInt8)
deriving DecidableEq, Repr

def writeTranscribe (a : WriteInput) : WriteObservable :=
  match newuidmapWrite a.v a.is a.m with
  | .rejected => .rejected
  | .allocFailure => .allocFailure
  | .request rows _ _ =>
      let r := cWriteFull (requestBytes rows).length a.steps
      .wrote r.1 ((requestBytes rows).take r.2)

def WriteAdmitted (a : WriteInput) : Prop :=
  ∀ rows : List ParsedRow, verifyInputs a.v a.is = some rows → RowsBounded (RowsToC rows)

/-! ## The written-prefix spec at the request byte count -/

theorem cWriteFull_bytes_spec (bytes : List UInt8) (steps : List WriteStep) :
    ((cWriteFull bytes.length steps).1 = 0 ∨ (cWriteFull bytes.length steps).1 = -1) ∧
      ((cWriteFull bytes.length steps).1 = 0 →
        (cWriteFull bytes.length steps).2 = bytes.length) ∧
      ((cWriteFull bytes.length steps).1 = -1 →
        (cWriteFull bytes.length steps).2 ≤ bytes.length) :=
  writeFull_refines bytes.length steps

/-! ## `EINTR` is a no-progress retry outside the frozen row -/

theorem cWriteFullGo_eintr (fuel count written : Nat) (rest : List WriteStep) :
    cWriteFullGo (fuel + 1) (count + 1) written (.eintr :: rest) =
      cWriteFullGo fuel (count + 1) written rest := rfl

theorem eintr_is_not_eio : Sealean.Extern.Errno.eintr ≠ Sealean.Extern.Errno.eio := by
  decide

/-! ## The frozen `write` row's two outcomes -/

theorem writePost_outcome {w w' : Sealean.Extern.World} {args : List Val} {v : Val}
    (h : Sealean.Extern.writePost w args w' v) :
    (∃ (fd : Nat) (b : Block) (o : Offset) (n : Nat) (bytes : List UInt8),
        args = [.int (fd : Int), .ptr b o, .int (n : Int)] ∧
          v = .int (bytes.length : Int) ∧ bytes.length = n) ∨
      (∃ (fd : Nat) (b : Block) (o : Offset) (n : Nat),
        args = [.int (fd : Int), .ptr b o, .int (n : Int)] ∧
          v = .int (-1) ∧ w'.errno = some Sealean.Extern.Errno.eio) := by
  rcases h with
      ⟨fd, e, b, o, n, bytes, hargs, hl, hmb, hlen, hv, hfds, hfiles, hmem,
        herrno⟩ |
      ⟨fd, b, o, n, hargs, hv, hfailed⟩
  · exact Or.inl ⟨fd, b, o, n, bytes, hargs, hv, hlen⟩
  · exact Or.inr ⟨fd, b, o, n, hargs, hv, Sealean.Extern.failedFrom_errno hfailed⟩

theorem writePost_failure_errno {w w' : Sealean.Extern.World} {args : List Val} {v : Val}
    (h : Sealean.Extern.writePost w args w' v) (hv : v = .int (-1)) :
    w'.errno = some Sealean.Extern.Errno.eio := by
  rcases h with
      ⟨fd, e, b, o, n, bytes, hargs, hl, hmb, hlen, hvlen, hfds, hfiles, hmem,
        herrno⟩ |
      ⟨fd, b, o, n, hargs, hv', hfailed⟩
  · rw [hv] at hvlen
    have hneg : (-1 : Int) = (bytes.length : Int) := Val.int.inj hvlen
    have hnonneg : (0 : Int) ≤ (bytes.length : Int) := Int.natCast_nonneg _
    omega
  · exact Sealean.Extern.failedFrom_errno hfailed

/-! ## The boundary allocates nothing and the refusal is caller-side -/

theorem writeFullKernel_post_heap (buf : Block) (off count : Nat) (res : Int)
    (args : List Val) (m : Mem) (v : Val) (m' : Mem) :
    (writeFullKernel buf off count res).post args m v m' → m' = m := by
  intro h
  exact h.2.1

theorem allocation_failure_caller_side :
    (∀ (args : List Val) (m : Mem), XmallocExit args m → Mem.nextFresh m = false) ∧
      (∀ (buf : Block) (off count : Nat) (res : Int) (args : List Val)
          (m : Mem) (v : Val) (m' : Mem),
        (writeFullKernel buf off count res).post args m v m' → m' = m) := by
  refine ⟨?_, ?_⟩
  · intro args m h
    exact h.2
  · intro buf off count res args m v m' h
    exact writeFullKernel_post_heap buf off count res args m v m' h

/-! ## The three-way request path and its boundary -/

theorem writeAdmitted (a : WriteInput) : WriteAdmitted a := by
  intro rows h
  exact rowsBounded_toC_of_parseRows (verifyInputs_some_iff.mp h).1

theorem writeRequest_observable (a : WriteInput) :
    (verifyInputs a.v a.is = none → writeTranscribe a = .rejected) ∧
      (∀ (rows : List ParsedRow), verifyInputs a.v a.is = some rows →
        Mem.nextFresh a.m = false →
          writeTranscribe a = .allocFailure ∧
            XmallocExit [.int ((bufSize (RowsToC rows).length : Int))] a.m) ∧
      (∀ (rows : List ParsedRow), verifyInputs a.v a.is = some rows →
        Mem.nextFresh a.m = true →
          ∃ (buf : Block) (m' : Mem),
            newuidmapWrite a.v a.is a.m = .request rows buf m' ∧
              writeTranscribe a = .wrote
                (cWriteFull (requestBytes rows).length a.steps).1
                ((requestBytes rows).take (cWriteFull (requestBytes rows).length a.steps).2) ∧
              (writeFullKernel buf 0 (requestBytes rows).length
                  ((cWriteFull (requestBytes rows).length a.steps).1 : Int)).pre
                [.int (a.fd : Int), .ptr buf 0, .int ((requestBytes rows).length : Int)] m' = true ∧
              (writeFullKernel buf 0 (requestBytes rows).length
                  ((cWriteFull (requestBytes rows).length a.steps).1 : Int)).post
                [.int (a.fd : Int), .ptr buf 0, .int ((requestBytes rows).length : Int)]
                m' (.int ((cWriteFull (requestBytes rows).length a.steps).1 : Int)) m') := by
  refine ⟨?_, ?_, ?_⟩
  · intro hnone
    have hwrite : newuidmapWrite a.v a.is a.m = .rejected :=
      newuidmapWrite_rejected hnone a.m
    simp only [writeTranscribe, hwrite]
  · intro rows hv hm
    have hb : RowsBounded (RowsToC rows) :=
      rowsBounded_toC_of_parseRows (verifyInputs_some_iff.mp hv).1
    have hwrite : newuidmapWrite a.v a.is a.m = .allocFailure :=
      newuidmapWrite_allocFailure hv hb hm
    refine ⟨?_, ?_⟩
    · simp only [writeTranscribe, hwrite]
    · exact xmallocExit_of_writeMapping_none hb ((writeMapping_none_iff hb).mpr hm)
  · intro rows hv hm
    have hb : RowsBounded (RowsToC rows) :=
      rowsBounded_toC_of_parseRows (verifyInputs_some_iff.mp hv).1
    obtain ⟨buf, m', hreq, -⟩ := newuidmapWrite_requested hv hb hm
    have hres : (cWriteFull (requestBytes rows).length a.steps).1 = 0 ∨
        (cWriteFull (requestBytes rows).length a.steps).1 = -1 :=
      (writeFull_refines _ _).1
    refine ⟨buf, m', hreq, ?_, ?_, ?_⟩
    · simp only [writeTranscribe, hreq]
    · exact (writeRequest_post (fd := a.fd) hreq hres).1
    · exact (writeRequest_post (fd := a.fd) hreq hres).2

/-! ## No committed `write_full` term -/

theorem shippedProgram_no_write_full (args : List Val) (m : Mem)
    (r : Sealean.C.Source.SourceResult) :
    Sealean.C.Source.programLookup Sealean.C.Source.shippedProgram "write_full" = none ∧
      ¬ Sealean.C.Source.CReturns Sealean.C.Source.shippedProgram "write_full" args m r := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f, hf, -⟩
  have h : Program.lookup shippedProgram "write_full" = none := by decide
  rw [h] at hf
  cases hf

/-! ## The `write` extern step, full write and `EIO` -/

/-- The heap the `write` step runs on: the string fixture's block `1` holding
`abc`, plus the reserved errno cell at block `2 ^ 20` holding four zero bytes,
with the next identity following the cell. -/
def errnoCellMem (m : Mem) : Mem where
  blocks b :=
    if b = errnoCellBlock then
      some { size := errnoCellBytes, data := fun _ => .byte 0,
             writable := fun _ => true }
    else m.blocks b
  next := errnoCellBlock + 1

/-- The step's heap: `abc` in block `1` and the zeroed errno cell. -/
def writeStepMem : Mem := errnoCellMem (Sealean.Extern.heapWithString [97, 98, 99])

/-- The executor state the `write` step runs on: the fixture heap, and the
process world of the `write` witness over it with no errno. -/
def writeStepState : WState where
  obj := ⟨writeStepMem, fun _ _ => none⟩
  world := { Sealean.Extern.writeWitnessWorld with mem := writeStepMem }
  globals := []
  frames := []
  strings := []
  unit := none

/-- The world the step projects into the `write` contract: the state's heap with
no errno. -/
def writeW0 : Sealean.Extern.World :=
  { writeStepState.world with mem := writeStepState.obj.mem, errno := none }

/-- The oracle's full-write answer: the `write` witness's success world at the
step's heap. -/
def writeFullW' : Sealean.Extern.World :=
  { Sealean.Extern.writeWitnessWorld with
    mem := writeStepMem
    fds := Sealean.Extern.writeWitnessWorld.fds.update 3
      { Sealean.Extern.openedEntry Sealean.Extern.subuidPath with off := 3 }
    files := fun p =>
      if p = Sealean.Extern.subuidPath then
        Sealean.Extern.fileSplice
          (Sealean.Extern.writeWitnessWorld.files Sealean.Extern.subuidPath) 0
          [97, 98, 99]
      else Sealean.Extern.writeWitnessWorld.files p }

/-- The oracle's `EIO` answer: the step's world with the errno set. -/
def writeEioW' : Sealean.Extern.World :=
  { writeStepState.world with errno := some Sealean.Extern.Errno.eio }

/-- An oracle answering the fixture's `write` call with the full write. -/
def writeFullOracle : Sealean.C.Source.ExternOracle :=
  fun _ name args =>
    if decide (name = "write" ∧ args = [.int 3, .ptr 1 0, .int 3]) then
      some (writeFullW', .int 3)
    else none

/-- An oracle answering the fixture's `write` call with `EIO`. -/
def writeEioOracle : Sealean.C.Source.ExternOracle :=
  fun _ name args =>
    if decide (name = "write" ∧ args = [.int 3, .ptr 1 0, .int 3]) then
      some (writeEioW', .int (-1))
    else none

/-- The errno cell after the full-write step's write, named so the step's result
state can be written down without unfolding the store. -/
def writeFullObj' : Sealean.C.Obj.ObjMem :=
  match writeErrno { writeStepState.obj with mem := writeFullW'.mem } writeFullW'.errno with
  | .ok obj => obj
  | .error _ => writeStepState.obj

/-- The full-write step's result state. -/
def writeFullSt' : WState :=
  { writeStepState.setObj writeFullObj' with
    world := { writeFullW' with mem := writeFullObj'.mem } }

/-- The errno cell after the `EIO` step's write. -/
def writeEioObj' : Sealean.C.Obj.ObjMem :=
  match writeErrno { writeStepState.obj with mem := writeEioW'.mem } writeEioW'.errno with
  | .ok obj => obj
  | .error _ => writeStepState.obj

/-- The `EIO` step's result state. -/
def writeEioSt' : WState :=
  { writeStepState.setObj writeEioObj' with
    world := { writeEioW' with mem := writeEioObj'.mem } }

/-- The errno cell leaves block `1` alone. -/
theorem errnoCellMem_cell (m : Mem) (i : Nat) :
    (errnoCellMem m).cell? 1 i = m.cell? 1 i := by
  unfold errnoCellMem Mem.cell?
  rfl

/-- The fixture heap's block `1` holds `abc`: the errno cell leaves block `1`
alone. -/
theorem writeStepMem_bytes : Sealean.Extern.memBytesEq writeStepMem 1 0 [97, 98, 99] := by
  intro i hi
  have h := Sealean.Extern.heapWithString_bytes [97, 98, 99] i hi
  have hc : writeStepMem.cell? 1 (0 + i) =
      (Sealean.Extern.heapWithString [97, 98, 99]).cell? 1 (0 + i) := by
    unfold writeStepMem
    exact errnoCellMem_cell _ _
  rw [hc]
  exact h

/-- The step's read of the errno cell sees no error. -/
theorem readErrno_writeStep : Sealean.C.Source.Admission.readErrno
    writeStepState.obj.mem = .ok none := rfl

/-- The `write(3)` call of the full-write world satisfies the frozen row. -/
theorem writePost_writeFull :
    Sealean.Extern.writeContract.post writeW0 [.int 3, .ptr 1 0, .int 3]
      writeFullW' (.int 3) :=
  Or.inl ⟨3, Sealean.Extern.openedEntry Sealean.Extern.subuidPath, 1, 0, 3,
    [97, 98, 99], rfl, rfl, writeStepMem_bytes, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The `write(3)` call of the `EIO` world satisfies the frozen row's failure
branch. -/
theorem writePost_writeEio :
    Sealean.Extern.writeContract.post writeW0 [.int 3, .ptr 1 0, .int 3]
      writeEioW' (.int (-1)) :=
  Or.inr ⟨3, 1, 0, 3, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The errno write the full-write step performs succeeds. -/
theorem writeFullObj'_write :
    writeErrno { writeStepState.obj with mem := writeFullW'.mem } writeFullW'.errno =
      .ok writeFullObj' := by
  unfold writeFullObj'
  rfl

/-- The errno write the `EIO` step performs succeeds. -/
theorem writeEioObj'_write :
    writeErrno { writeStepState.obj with mem := writeEioW'.mem } writeEioW'.errno =
      .ok writeEioObj' := by
  unfold writeEioObj'
  rfl

/-- The full-write step's result, at the state and value the oracle returns. -/
theorem writeStep_full :
    Sealean.C.Source.Admission.externStep writeFullOracle writeStepState "write"
        [.int 3, .ptr 1 0, .int 3] = .ok (writeFullSt', .int 3) := by
  unfold Sealean.C.Source.Admission.externStep
  rw [show Sealean.C.Source.libSig "write" = some ([.size, .objPtr, .size], .long) by
    decide]
  dsimp only
  rw [show Sealean.C.Source.Admission.adaptLibVals [.int 3, .ptr 1 0, .int 3]
      [.size, .objPtr, .size] = .ok [.int 3, .ptr 1 0, .int 3] by rfl]
  dsimp only
  rw [readErrno_writeStep]
  dsimp only
  have hrow : (Sealean.C.Source.rowOf? "write").isSome = true := rfl
  cases h : Sealean.C.Source.rowOf? "write" with
  | none =>
      rw [h] at hrow
      exact absurd hrow (by decide)
  | some r =>
      dsimp only
      rfl

/-- The `EIO` step's result, at the state and value the oracle returns. -/
theorem writeStep_eio :
    Sealean.C.Source.Admission.externStep writeEioOracle writeStepState "write"
        [.int 3, .ptr 1 0, .int 3] = .ok (writeEioSt', .int (-1)) := by
  unfold Sealean.C.Source.Admission.externStep
  rw [show Sealean.C.Source.libSig "write" = some ([.size, .objPtr, .size], .long) by
    decide]
  dsimp only
  rw [show Sealean.C.Source.Admission.adaptLibVals [.int 3, .ptr 1 0, .int 3]
      [.size, .objPtr, .size] = .ok [.int 3, .ptr 1 0, .int 3] by rfl]
  dsimp only
  rw [readErrno_writeStep]
  dsimp only
  have hrow : (Sealean.C.Source.rowOf? "write").isSome = true := rfl
  cases h : Sealean.C.Source.rowOf? "write" with
  | none =>
      rw [h] at hrow
      exact absurd hrow (by decide)
  | some r =>
      dsimp only
      rfl

theorem externStep_write_full :
    ∃ (o : Sealean.C.Source.ExternOracle) (w' : Sealean.Extern.World)
      (st' : Sealean.C.Source.Admission.WState) (v : Val),
      Sealean.C.Source.Admission.externStep o writeStepState "write"
          [.int 3, .ptr 1 0, .int 3] = .ok (st', v) ∧
        o { writeStepState.world with mem := writeStepState.obj.mem, errno := none }
          "write" [.int 3, .ptr 1 0, .int 3] = some (w', v) ∧
        Sealean.Extern.writeContract.post
          { writeStepState.world with mem := writeStepState.obj.mem, errno := none }
          [.int 3, .ptr 1 0, .int 3] w' v ∧
        st'.world = { w' with mem := st'.obj.mem } ∧
        Sealean.C.Source.Admission.readErrno st'.obj.mem = .ok w'.errno ∧
        v = .int 3 := by
  refine ⟨writeFullOracle, writeFullW', writeFullSt', .int 3, writeStep_full, ?_,
    writePost_writeFull, ?_, ?_, rfl⟩
  · rfl
  · unfold writeFullSt' WState.setObj
    rfl
  · exact Sealean.C.Source.Admission.readErrno_writeErrno writeFullObj'_write

theorem externStep_write_eio :
    ∃ (o : Sealean.C.Source.ExternOracle) (w' : Sealean.Extern.World)
      (st' : Sealean.C.Source.Admission.WState) (v : Val),
      Sealean.C.Source.Admission.externStep o writeStepState "write"
          [.int 3, .ptr 1 0, .int 3] = .ok (st', v) ∧
        o { writeStepState.world with mem := writeStepState.obj.mem, errno := none }
          "write" [.int 3, .ptr 1 0, .int 3] = some (w', v) ∧
        Sealean.Extern.writeContract.post
          { writeStepState.world with mem := writeStepState.obj.mem, errno := none }
          [.int 3, .ptr 1 0, .int 3] w' v ∧
        st'.world = { w' with mem := st'.obj.mem } ∧
        Sealean.C.Source.Admission.readErrno st'.obj.mem = .ok w'.errno ∧
        v = .int (-1) ∧ w'.errno = some Sealean.Extern.Errno.eio := by
  refine ⟨writeEioOracle, writeEioW', writeEioSt', .int (-1), writeStep_eio, ?_,
    writePost_writeEio, ?_, ?_, rfl, rfl⟩
  · rfl
  · unfold writeEioSt' WState.setObj
    rfl
  · exact Sealean.C.Source.Admission.readErrno_writeErrno writeEioObj'_write

/-! ## The executor transfer and its witness -/

theorem executorRefines_transfer
    {ctx : Sealean.C.Source.Admission.ExecCtx}
    {o : Sealean.C.Source.ExternOracle} {entry : String} {fuel : Nat}
    {st : Sealean.C.Source.Admission.WState}
    {p : Sealean.C.Source.Program} {args : List Val}
    (hrep : Sealean.C.Source.Admission.ExecutorRefines ctx o entry fuel st p args)
    {st' : Sealean.C.Source.Admission.WState} {v : Val}
    (h : Sealean.C.Source.Admission.runProgram ctx o entry fuel st args = .ok (st', v))
    {Obs : Type} {obs : Sealean.C.Source.SOutcome → Option Obs} {tr : Obs}
    (hobs : ∀ r : Sealean.C.Source.SourceResult,
      Sealean.C.Source.CReturns p entry args st.obj.mem r → r.v = v →
        obs (.ret r.v r.mem) = some tr) :
    ∃ r : Sealean.C.Source.SourceResult,
      Sealean.C.Source.CReturns p entry args st.obj.mem r ∧
        Sealean.C.Source.AllMaximalSourceRunsReturn p entry args st.obj.mem r ∧
          obs (.ret r.v r.mem) = some tr := by
  obtain ⟨r, hcr, hall, hrv⟩ := hrep st' v h
  exact ⟨r, hcr, hall, hobs r hcr hrv⟩

theorem seven_run_ok :
    ∃ st' : Sealean.C.Source.Admission.WState,
      Sealean.C.Source.Admission.runProgram Sealean.C.Source.Admission.sevenCtx
        Sealean.C.Source.Admission.noExternOracle "seven"
        Sealean.C.Source.Admission.sevenFuel Sealean.C.Source.Admission.sevenState [] =
          .ok (st', .int 7) := by
  have h := Sealean.C.Source.Admission.executorRefines_witness.2
  cases hr : Sealean.C.Source.Admission.runProgram Sealean.C.Source.Admission.sevenCtx
      Sealean.C.Source.Admission.noExternOracle "seven"
      Sealean.C.Source.Admission.sevenFuel Sealean.C.Source.Admission.sevenState [] with
  | error e =>
      rw [hr] at h
      cases h
  | ok p =>
      obtain ⟨st', v⟩ := p
      rw [hr] at h
      cases v with
      | undef => cases h
      | ptr b o => cases h
      | int n =>
          change (n == 7) = true at h
          have hn : n = 7 := by simpa using h
          rw [hn]
          exact ⟨st', rfl⟩

theorem executorRefines_transfer_seven :
    ∃ r : Sealean.C.Source.SourceResult,
      Sealean.C.Source.CReturns Sealean.C.Source.Admission.sevenProg "seven" []
          Sealean.C.Source.Admission.sevenState.obj.mem r ∧
        Sealean.C.Source.AllMaximalSourceRunsReturn Sealean.C.Source.Admission.sevenProg
          "seven" [] Sealean.C.Source.Admission.sevenState.obj.mem r ∧
          r.v = .int 7 := by
  obtain ⟨st', hv⟩ := seven_run_ok
  have hrep := Sealean.C.Source.Admission.executorRefines_witness.1
  exact hrep st' (.int 7) hv

/-! ## The write observable is not value-determined -/

/-- A loop whose first outcome is a failure returns `-1` having written nothing. -/
private theorem cWriteFull_failed (count : Nat) (h : 0 < count) :
    cWriteFull count [.failed] = (-1, 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, count = k + 1 := ⟨count - 1, by omega⟩
  simp [cWriteFull, cWriteFullGo]

/-- A loop that writes one byte of a request of at least two and then fails
returns `-1` having written that byte. One byte of a one-byte request finishes
the loop instead, so the two-byte hypothesis is what makes the failure branch
reachable after a write. -/
private theorem cWriteFull_wrote_failed (count : Nat) (h : 1 < count) :
    cWriteFull count [.wrote 1, .failed] = (-1, 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, count = k + 2 := ⟨count - 2, by omega⟩
  simp [cWriteFull, cWriteFullGo]

theorem cWriteFull_not_value_determined (count : Nat) (hpos : 1 < count) :
    ∃ s t : List WriteStep,
      (cWriteFull count s).1 = (cWriteFull count t).1 ∧
        (cWriteFull count s).2 ≠ (cWriteFull count t).2 := by
  have h0 : 0 < count := by omega
  refine ⟨[.failed], [.wrote 1, .failed], ?_, ?_⟩
  · simp [cWriteFull_failed count h0, cWriteFull_wrote_failed count hpos]
  · simp [cWriteFull_failed count h0, cWriteFull_wrote_failed count hpos]

/-! ## The executor heap and the source heap at a block -/

theorem seven_frame_block_outside_source_heap :
    (Sealean.C.Source.Admission.sevenSt1.obj.mem.blocks 1).isSome = true ∧
      (Sealean.C.Source.Admission.sevenState.obj.mem.blocks 1).isSome = false := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ## The observable in both outcome shapes -/

theorem writeTranscribe_witness :
    writeTranscribe
        { v := twoRowVerifier, is := [row100, row102], m := Mem.empty, fd := 1,
          steps := [.wrote (requestBytes [parsedRow100, parsedRow102]).length] } =
      .wrote 0 (requestBytes [parsedRow100, parsedRow102]) ∧
    writeTranscribe
        { v := twoRowVerifier, is := [row100, row102], m := Mem.empty, fd := 1,
          steps := [.wrote 1, .failed] } =
      .wrote (-1) [49] := by
  have hv : verifyInputs twoRowVerifier [row100, row102] =
      some [parsedRow100, parsedRow102] := by decide
  have hb : RowsBounded (RowsToC [parsedRow100, parsedRow102]) := by
    have hparsed : parseRows [row100, row102] = some [parsedRow100, parsedRow102] := by
      decide
    exact rowsBounded_toC_of_parseRows hparsed
  have hm : Mem.nextFresh Mem.empty = true := by decide
  obtain ⟨buf, m', hreq, -⟩ := newuidmapWrite_requested hv hb hm
  have hcount : 1 < (requestBytes [parsedRow100, parsedRow102]).length := by decide
  have htake : (requestBytes [parsedRow100, parsedRow102]).take 1 = [49] := by decide
  refine ⟨?_, ?_⟩
  · simp only [writeTranscribe, hreq, cWriteFull_full, List.take_length]
  · simp only [writeTranscribe, hreq, cWriteFull_wrote_failed _ hcount]
    rw [htake]

/-! ## Write-request corollaries -/

theorem requestBytes_decode (rs : List ParsedRow) :
    decode (requestBytes rs) = some (RowsToC rs) := by
  simpa [requestBytes] using decode_encode (RowsToC rs)

theorem writeRequest_request_full {v : Verifier} {is : List RowInputs}
    {rows : List ParsedRow} {m₀ m : Mem} {buf : Block} {fd : Nat}
    (h : newuidmapWrite v is m₀ = .request rows buf m) :
    writeMapping m₀ rows = some (buf, m) ∧
      BytesAt m buf 0 (requestBytes rows) ∧
      Mem.InitializedRange m buf 0 (requestBytes rows).length ∧
      decode (requestBytes rows) = some (RowsToC rows) ∧
      (∀ c ∈ RowsToC rows, Authorized v.rows v.snap (MapRange.ofC c)) ∧
      (∀ res : Int, res = 0 ∨ res = -1 →
        (writeFullKernel buf 0 (requestBytes rows).length res).pre
            [.int (fd : Int), .ptr buf 0,
             .int ((requestBytes rows).length : Int)] m = true ∧
        (writeFullKernel buf 0 (requestBytes rows).length res).post
            [.int (fd : Int), .ptr buf 0,
             .int ((requestBytes rows).length : Int)] m (.int res) m) := by
  have hwm := newuidmapWrite_request_writeMapping h
  obtain ⟨-, hbytes, hinit⟩ := writeMapping_spec hwm
  obtain ⟨-, -, -, -, -, hdec, hauth⟩ := writeRequest_authorized h
  refine ⟨hwm, hbytes, hinit, hdec, hauth, ?_⟩
  intro res hres
  exact writeRequest_post (fd := fd) h hres

theorem writeRequest_rejected_no_request {v : Verifier} {is : List RowInputs}
    {m : Mem} (h : verifyInputs v is = none) :
    newuidmapWrite v is m = .rejected ∧
      ¬ WriteResult.IsRequest (newuidmapWrite v is m) := by
  exact ⟨newuidmapWrite_rejected h m, writeRequest_rejected h m⟩

theorem writeRequest_allocFailure_no_request {v : Verifier} {is : List RowInputs}
    {rows : List ParsedRow} (hv : verifyInputs v is = some rows)
    (hb : RowsBounded (RowsToC rows)) {m : Mem} (hm : Mem.nextFresh m = false) :
    newuidmapWrite v is m = .allocFailure ∧
      XmallocExit [.int ((bufSize (RowsToC rows).length : Int))] m ∧
      ¬ WriteResult.IsRequest (newuidmapWrite v is m) := by
  exact writeRequest_allocFailure hv hb hm

end Sealean.Newuidmap.Bridge
