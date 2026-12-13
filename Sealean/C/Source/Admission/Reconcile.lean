/-
The executor's extern step reconciled with the frozen inventory's rows.

The step `externStep` dispatches a registered library call to a runnable oracle
on the argument list adapted to the row's shape, after materialising the errno
cell's value into the contract world, and writes the returned world's errno back
into the cell. This module proves the two facts the reconciliation needs:

* the errno cell's 24 codes round-trip through the executor's integer encoding,
  so a successful errno write is observable again through `readErrno`; and
* a row faithful oracle makes the step's result satisfy the row's post at the
  world the oracle returned, with the executor's state related to that world by
  the errno rewrite exactly as `externStep` performs it.

The concrete instance runs `malloc(4)` through the step. The state's errno cell
is the reserved block `2 ^ 20`, allocated with four zero bytes, so the step's
read sees "no error" and the oracle's allocation is the malloc contract's
precondition at that world.
-/
import Sealean.C.Source.Admission.Exec
import Sealean.C.Source.ExternStep
import Sealean.Semantics.ExternFd

namespace Sealean.C.Source.Admission

open Sealean Sealean.C.Obj

/-! ## The errno code round trip -/

/-- The errno cell's code round-trips: the 24 `Errno` codes have distinct
nonzero numbers, and "no error" is zero. -/
theorem errnoOfCode_errnoCodeOf (e : Option Sealean.Extern.Errno) :
    errnoOfCode (errnoCodeOf e) = e := by
  cases e with
  | none => rfl
  | some e => cases e <;> rfl

/-- Every integer the executor writes into the errno cell is canonical at
`.i32`: the value survives the chunk's encode/decode round trip. -/
private theorem encodable_i32_int (n : Int) : Encodable .i32 (.int n) := by
  simp only [Encodable, chunkOf?]
  refine ⟨?_, ?_⟩
  · simp
  · intro cell hc
    simp only [Chunk.encode, Chunk.encodeInt, List.mem_map, List.mem_range] at hc
    obtain ⟨i, -, hfi⟩ := hc
    rw [← hfi]
    simp

/-- Every errno code the executor can write is canonical at `.i32`. -/
private theorem canonical_i32_errnoCode (e : Option Sealean.Extern.Errno) :
    Canonical .i32 (.int (errnoCodeOf e)) := by
  cases e with
  | none => exact ⟨encodable_i32_int 0, by decide⟩
  | some e => cases e <;> exact ⟨encodable_i32_int _, by decide⟩

/-- A successful errno write is readable again: the reserved cell afterwards
reads the world's errno. -/
theorem readErrno_writeErrno {obj obj' : ObjMem}
    {e : Option Sealean.Extern.Errno}
    (h : writeErrno obj e = .ok obj') : readErrno obj'.mem = .ok e := by
  unfold writeErrno at h
  have hcanon : Canonical .i32 (.int (errnoCodeOf e)) := canonical_i32_errnoCode e
  have hload := storeScalar_load_canonical
    (r := ({ block := errnoCellBlock, off := 0 } : Ref))
    (t := .i32) (v := .int (errnoCodeOf e)) h hcanon
  have hload' : obj'.mem.load .i32 errnoCellBlock 0 =
      .ok (.int (errnoCodeOf e)) := by
    simpa only [loadScalar, chunkOf?] using hload
  unfold readErrno
  rw [hload']
  exact congrArg Except.ok (errnoOfCode_errnoCodeOf e)

/-! ## The registered row's post -/

/-- A registered row whose precondition holds at the executor's projected world
is answered by a row-faithful oracle with a post-satisfying pair; the world the
oracle returned (not the cell-adjusted `st'.world`) satisfies the row's post, and
the reserved cell afterwards reads that world's errno. -/
theorem externStep_post
    {o : Sealean.C.Source.ExternOracle} {st : WState} {name : String}
    {vs : List Val} {st' : WState} {v : Val}
    {ps : List LibParam} {ret : STy} {vs' : List Val}
    {e0 : Option Sealean.Extern.Errno} {r : Sealean.Extern.SymbolSpec}
    (hrow : Sealean.C.Source.rowOf? name = some r)
    (hsig : Sealean.C.Source.libSig name = some (ps, ret))
    (hadapt : adaptLibVals vs ps = .ok vs')
    (he0 : readErrno st.obj.mem = .ok e0)
    (hpre : r.contract.pre { st.world with mem := st.obj.mem, errno := e0 }
      (Sealean.C.Source.adaptArgs name vs') = true)
    (hfaith : ∀ (w : Sealean.Extern.World) (a : List Val),
      r.contract.pre w a = true →
        ∃ w' v', o w name a = some (w', v') ∧ r.contract.post w a w' v')
    (h : externStep o st name vs = .ok (st', v)) :
    ∃ w', o { st.world with mem := st.obj.mem, errno := e0 } name
            (Sealean.C.Source.adaptArgs name vs') = some (w', v) ∧
      r.contract.post { st.world with mem := st.obj.mem, errno := e0 }
        (Sealean.C.Source.adaptArgs name vs') w' v ∧
      st'.world = { w' with mem := st'.obj.mem } ∧
      readErrno st'.obj.mem = .ok w'.errno := by
  obtain ⟨w', v', hsome, hpost⟩ :=
    hfaith { st.world with mem := st.obj.mem, errno := e0 }
      (Sealean.C.Source.adaptArgs name vs') hpre
  unfold externStep at h
  rw [hsig] at h
  dsimp only at h
  rw [hadapt] at h
  dsimp only at h
  rw [hrow] at h
  dsimp only at h
  rw [he0] at h
  dsimp only at h
  rw [hsome] at h
  dsimp only at h
  cases hw : writeErrno { mem := w'.mem, eff := st.obj.eff } w'.errno with
  | error f =>
      rw [hw] at h
      dsimp only at h
      cases h
  | ok obj' =>
      rw [hw] at h
      dsimp only at h
      injection h with hpair
      injection hpair with hst hv
      refine ⟨w', hv ▸ hsome, hv ▸ hpost, ?_, ?_⟩
      · rw [← hst]
        rfl
      · rw [← hst]
        exact readErrno_writeErrno hw

/-! ## The concrete allocation instance -/

/-- The initialised heap: the reserved errno cell is the only live block, four
writable zero bytes at block `2 ^ 20`, and the next identity follows it. -/
def mallocMem : Mem where
  blocks b :=
    if b = errnoCellBlock then
      some { size := errnoCellBytes, data := fun _ => .byte 0,
             writable := fun _ => true }
    else none
  next := errnoCellBlock + 1

/-- The executor state `malloc(4)` runs on: the errno cell allocated and zeroed,
no globals, frames or interned strings. -/
def mallocState : WState where
  obj := { mem := mallocMem, eff := fun _ _ => none }
  world := Sealean.Extern.World.heapOnly mallocMem
  globals := []
  frames := []
  strings := []
  unit := none

/-- The world the step projects into the malloc contract: the state's heap with
no errno. -/
def mallocW0 : Sealean.Extern.World :=
  { mallocState.world with mem := mallocState.obj.mem, errno := none }

/-- The oracle's answer: the fresh block allocated in the projected heap, with
the process fields (and errno) unchanged. -/
def mallocW' : Sealean.Extern.World :=
  { mallocState.world with mem := (Mem.alloc mallocState.obj.mem 4).1, errno := none }

/-- The value `malloc(4)` returns at the initialised heap. -/
def mallocV : Val := .ptr mallocMem.next 0

/-- An oracle answering the `malloc(4)` call and nothing else. -/
def mallocOracle : Sealean.C.Source.ExternOracle :=
  fun _ name args =>
    if decide (name = "malloc" ∧ args = [.int 4]) then
      some (mallocW', mallocV)
    else none

/-- The initialised heap's next identity holds no live block. -/
private theorem mallocMem_blocks_next : mallocMem.blocks mallocMem.next = none := by
  simp only [mallocMem]
  exact ite_eq_right (by decide : ¬ (errnoCellBlock + 1 = errnoCellBlock))

/-- The allocation postcondition at the initialised heap: a fresh block of four
undefined, writable bytes at the next identity. -/
private theorem allocPost_mallocMem :
    Sealean.allocPost [.int 4] mallocMem (.ptr mallocMem.next 0)
      (Mem.alloc mallocMem 4).1 := by
  unfold Sealean.allocPost
  refine ⟨4, by decide, mallocMem.next, rfl, ?_,
    mallocMem_blocks_next, rfl, rfl, ?_, ?_⟩
  · have h : 0 < mallocMem.next := by decide
    exact Nat.pos_iff_ne_zero.mp h
  · intro x hx
    simp [Mem.alloc, hx]
  · refine ⟨Alloc.fresh 4, ?_, rfl, ?_, ?_, ?_⟩
    · simp [Mem.alloc]
    · intro o ho
      simp [Mem.cell?, Mem.alloc, Alloc.fresh, ho]
    · intro o ho
      simp [Mem.cell?, Mem.alloc, Alloc.fresh, Nat.not_lt.mpr ho]
    · intro o _
      rfl

/-- The errno cell after the step's write: the write into the reserved cell of
the freshly allocated heap, named so the step's result state can be written
down without unfolding the store. -/
private def mallocObj' : ObjMem :=
  match writeErrno { mallocState.obj with mem := mallocW'.mem } mallocW'.errno with
  | .ok obj => obj
  | .error _ => mallocState.obj

/-- The errno write the step performs succeeds and returns `mallocObj'`. -/
private theorem mallocObj'_write :
    writeErrno { mallocState.obj with mem := mallocW'.mem } mallocW'.errno =
      .ok mallocObj' := by
  unfold mallocObj'
  rfl

/-- The step's result state for the `malloc(4)` call. -/
private def mallocSt' : WState :=
  { mallocState.setObj mallocObj' with
    world := { mallocW' with mem := mallocObj'.mem } }

/-- The `malloc(4)` step's result, at the state and value the oracle returns. -/
private theorem malloc_step :
    externStep mallocOracle mallocState "malloc" [.int 4] =
      .ok (mallocSt', mallocV) := by
  unfold externStep
  rw [show Sealean.C.Source.libSig "malloc" = some ([.size], .ptr .void) by decide]
  rw [show readErrno mallocState.obj.mem = .ok none by rfl]
  rfl

/-- The concrete instance: `malloc(4)` through the executor's extern step. -/
theorem externStep_malloc_reconciled :
    ∃ (o : Sealean.C.Source.ExternOracle) (w' : Sealean.Extern.World)
      (st' : WState) (v : Val),
      externStep o mallocState "malloc" [.int 4] = .ok (st', v) ∧
        o { mallocState.world with mem := mallocState.obj.mem, errno := none }
          "malloc" [.int 4] = some (w', v) ∧
        Sealean.Extern.mallocContract.post
          { mallocState.world with mem := mallocState.obj.mem, errno := none }
          [.int 4] w' v ∧
        st'.world = { w' with mem := st'.obj.mem } ∧
        readErrno st'.obj.mem = .ok w'.errno := by
  refine ⟨mallocOracle, mallocW', mallocSt', mallocV, malloc_step, ?_, ?_, ?_, ?_⟩
  · rfl
  · refine Or.inl ⟨4, rfl, allocPost_mallocMem, rfl, rfl, rfl⟩
  · rfl
  · exact readErrno_writeErrno
      (obj := { mallocState.obj with mem := mallocW'.mem })
      (obj' := mallocObj') (h := mallocObj'_write)

/-! ## Axiom census -/

#print axioms errnoOfCode_errnoCodeOf
#print axioms readErrno_writeErrno
#print axioms externStep_post
#print axioms externStep_malloc_reconciled

end Sealean.C.Source.Admission
