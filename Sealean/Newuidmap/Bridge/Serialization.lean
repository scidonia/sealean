/-
The byte observable of the serialization bridge, its laws, the bridge
predicates on both layers, the composition that transfers an executor run to
the source relation, and the measured gap facts.

The request text is observed as `len` bytes at a heap offset, read through
`Mem.cell?`. The projection is total by construction: a missing cell and a
non-byte cell both read `0`, so a projection equality alone does not prove
initialization. The stronger `memBytesEq` form is the one used where
initialization matters.

The composition states that a successful executor run, together with its
returned value, its rendered payload and heap agreement at the buffer, gives
the source relation's halting return at the same observable. The premises it
cannot discharge from the tree are named: the returned-value half, the
format-rendering premise and the heap-agreement premise.
-/
import Sealean.Newuidmap.Write
import Sealean.C.Source.Admission.Refinement
import Sealean.C.Source.Admission.Reconcile
import Sealean.C.Source.Exec
import Sealean.Semantics.ExternString
import Sealean.Newuidmap.Bridge.Pinned

namespace Sealean.Newuidmap.Bridge

open Sealean.C.Source
open Sealean.C.Source.Admission
open Sealean.C.Obj
open Sealean.Extern

/-! ## The byte projection -/

/-- The `len` bytes at `(b, off)`, read through `Mem.cell?`. A missing cell or a
non-byte cell reads as `0`, so the projection is total and never faults. -/
def bytesAt (m : Mem) (b : Block) (off : Nat) (len : Nat) : List UInt8 :=
  (List.range len).map (fun i =>
    match m.cell? b (off + i) with
    | some (.byte x) => x
    | _ => 0)

/-- The same projection on the executor's state, through `WState.obj.mem`. -/
def execBytesAt (st : WState) (b : Block) (off : Nat) (len : Nat) : List UInt8 :=
  bytesAt st.obj.mem b off len

/-! ## The bridge predicates -/

/-- The executor-side observable: an executor run returns the encoded byte count
and the state's heap holds the encoded request text at `(buf, off)`. -/
def ExecutorRequestBytes (ctx : ExecCtx) (o : ExternOracle) (entry : String)
    (fuel : Nat) (st : WState) (args : List Val) (buf : Block) (off : Nat)
    (rows : List CMapRange) : Prop :=
  ∃ st' v, runProgram ctx o entry fuel st args = .ok (st', v) ∧
    v = .int ((encode rows).length : Int) ∧
    execBytesAt st' buf off (encode rows).length = encode rows

/-- The source-side observable at the same projection over the source's `Mem`. -/
def SourceRequestBytes (p : Program) (entry : String) (args : List Val) (mem0 : Mem)
    (buf : Block) (off : Nat) (rows : List CMapRange) : Prop :=
  ∃ r : SourceResult,
    CReturns p entry args mem0 r ∧
      AllMaximalSourceRunsReturn p entry args mem0 r ∧
      r.v = .int ((encode rows).length : Int) ∧
      bytesAt r.mem buf off (encode rows).length = encode rows

/-! ## Laws -/

/-- A range of cells holding `bs` is the projection. -/
private theorem bytesAt_eq_of_cells {m : Mem} {b : Block} {o : Nat} {bs : List UInt8}
    (h : ∀ i, i < bs.length → m.cell? b (o + i) = some (.byte (bs.getD i 0))) :
    bytesAt m b o bs.length = bs := by
  apply List.ext_getElem
  · simp [bytesAt]
  · intro i h1 h2
    simp only [bytesAt, List.getElem_map, List.getElem_range]
    rw [h i h2]
    show bs.getD i 0 = bs[i]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rfl

/-- The projection has the requested length. -/
theorem bytesAt_length (m : Mem) (b : Block) (off len : Nat) :
    (bytesAt m b off len).length = len := by
  simp [bytesAt]

/-- The `seprintf` step succeeds exactly where the row's bytes fit. -/
theorem seprintfStep_some_iff {pos limit : Nat} {r : CMapRange} :
    (seprintfStep pos limit r = some (pos + (encodeRow r).length)) ↔
      pos + (encodeRow r).length < limit := by
  by_cases h : pos + (encodeRow r).length < limit <;> simp [seprintfStep, h]

/-- A byte write leaves the written bytes in place, in `memBytesEq` form. -/
theorem memBytesEq_memWriteBytes {m : Mem} {b : Block} {o : Nat} {bs : List UInt8}
    {blk : Alloc} (hblk : m.blocks b = some blk) (hin : o + bs.length ≤ blk.size) :
    memBytesEq (memWriteBytes m b o bs) b o bs := by
  intro i hi
  exact memWriteBytes_cell_self m b o bs hblk hin hi

/-- The same write, read back through the projection. -/
theorem bytesAt_memWriteBytes {m : Mem} {b : Block} {o : Nat} {bs : List UInt8}
    {blk : Alloc} (hblk : m.blocks b = some blk) (hin : o + bs.length ≤ blk.size) :
    bytesAt (memWriteBytes m b o bs) b o bs.length = bs := by
  exact bytesAt_eq_of_cells (memBytesEq_memWriteBytes hblk hin)

/-- A write outside the observed range leaves the projection unchanged. -/
theorem bytesAt_memWriteBytes_disjoint {m : Mem} {b : Block} {o : Nat}
    {bs : List UInt8} {off len : Nat}
    (h : off + len ≤ o ∨ o + bs.length ≤ off) :
    bytesAt (memWriteBytes m b o bs) b off len = bytesAt m b off len := by
  unfold bytesAt
  apply List.map_congr_left
  intro i hi
  have hi' : i < len := List.mem_range.mp hi
  have hout : ¬ (o ≤ off + i ∧ off + i < o + bs.length) := by
    rintro ⟨h1, h2⟩
    rcases h with hA | hB
    · have h3 : off + i < off + len := Nat.add_lt_add_left hi' off
      exact absurd (Nat.lt_of_lt_of_le h3 (Nat.le_trans hA h1))
        (Nat.lt_irrefl (off + i))
    · have h3 : off + i < off := Nat.lt_of_lt_of_le h2 hB
      exact absurd h3 (Nat.not_lt.mpr (Nat.le_add_right off i))
  rw [memWriteBytes_cell_out (i := off + i) m b o bs hout]

/-- A `BytesAt` fact gives the projection equality. -/
theorem bytesAt_of_BytesAt {m : Mem} {b : Block} {off : Nat} {bs : List UInt8}
    (h : BytesAt m b off bs) : bytesAt m b off bs.length = bs := by
  exact bytesAt_eq_of_cells h

/-! ## The composition -/

/-- An executor run transfers to the source relation's halting return at the
request-bytes observable, under the returned value, the rendered payload and
heap agreement at the buffer. -/
theorem sourceRequestBytes_of_executor
    {ctx : ExecCtx} {o : ExternOracle} {entry : String} {fuel : Nat} {st : WState}
    {p : Program} {args : List Val} {st' : WState} {v : Val} {buf : Block}
    {off : Nat} {rows : List CMapRange}
    (href : ExecutorRefines ctx o entry fuel st p args)
    (hrun : runProgram ctx o entry fuel st args = .ok (st', v))
    (hval : v = .int ((encode rows).length : Int))
    (hpayload : execBytesAt st' buf off (encode rows).length = encode rows)
    (hagree : ∀ r : SourceResult, CReturns p entry args st.obj.mem r →
      bytesAt r.mem buf off (encode rows).length =
        execBytesAt st' buf off (encode rows).length) :
    SourceRequestBytes p entry args st.obj.mem buf off rows := by
  obtain ⟨r, hcre, hall, hv⟩ := href st' v hrun
  exact ⟨r, hcre, hall, hv.trans hval, (hagree r hcre).trans hpayload⟩

/-! ## The witness unit -/

/-- `int emptyRequest(void) { return 0; }`, as a source program. -/
def emptyRequestFunc : Sealean.C.Source.SFunc where
  name := "emptyRequest"
  ret := .u64
  params := []
  body := .ret (some (.num 0 .u64))

/-- The source program of the witness. -/
def emptyRequestProg : Sealean.C.Source.Program := { funcs := [emptyRequestFunc] }

/-- The same function as typed IR: the constant zero returned at `u64`. -/
def emptyRequestTFunc : TFunc where
  name := "emptyRequest"
  ret := .u64
  params := []
  variadic := false
  body := .return (some (.intConst 0 .u64))
  static := false

/-- The same function as a typed unit, its entry non-`static`. -/
def emptyRequestUnit : TypedUnit where
  unit := "emptyRequest"
  funcs := [emptyRequestTFunc]
  globals := []
  decls := []
  typedefs := []
  records := []
  enums := []
  strings := []
  exprCounts := []
  stmtCounts := []

/-- The executor context of the witness unit. -/
def emptyRequestCtx : ExecCtx := ExecCtx.ofUnits [emptyRequestUnit]

/-- A minimal executor state: an empty heap with no effective-type
annotations, the heap-only process world, no globals, frames or interned
strings, and no current unit. -/
def emptyRequestState : WState where
  obj := ⟨Mem.empty, fun _ _ => none⟩
  world := Sealean.Extern.World.heapOnly Mem.empty
  globals := []
  frames := []
  strings := []
  unit := none

/-- The least fuel at which the witness's executor run completes. -/
def emptyRequestFuel : Nat := 3

/-- An oracle that answers no extern call; the witness makes none. -/
def emptyRequestOracle : ExternOracle := fun _ _ _ => none

/-- The source state the witness's run starts from. -/
def emptyRequestInit : SState :=
  initState emptyRequestFunc emptyRequestProg [] emptyRequestState.obj.mem

/-- The link-time entry the witness's unit contributes. -/
def emptyRequestRef : FuncRef where
  name := "emptyRequest"
  unit := "emptyRequest"
  ret := .u64
  params := []
  variadic := false
  body := .return (some (.intConst 0 .u64))
  static := false
  addr := .ptr funcBlockBase 0

private theorem emptyRequest_find :
    List.find? (fun f => decide (f.name = "emptyRequest") && !f.static)
      emptyRequestCtx.funcTable = some emptyRequestRef := rfl

/-- The state after the witness's frame block is allocated. -/
abbrev emptyRequestSt1 : WState :=
  emptyRequestState.setObj
    { emptyRequestState.obj with mem := (Mem.alloc Mem.empty 8).1 }

/-- The witness's call frame: no locals, its return slot at offset zero, and
its bump cursor after the return reservation. -/
abbrev emptyRequestFrame : Frame where
  func := "emptyRequest"
  unit := "emptyRequest"
  block := 1
  retSlot := 0
  retTy := .u64
  locals := []
  variadic := []
  scopes := []
  cursor := 8

/-- The state with the witness's frame pushed. -/
abbrev emptyRequestStFrame : WState where
  obj := emptyRequestSt1.obj
  world := emptyRequestSt1.world
  globals := emptyRequestSt1.globals
  frames := emptyRequestFrame :: emptyRequestSt1.frames
  strings := emptyRequestSt1.strings
  unit := emptyRequestSt1.unit

private theorem emptyRequest_open :
    openFrame emptyRequestCtx emptyRequestRef [] emptyRequestState =
      .ok (emptyRequestSt1, emptyRequestFrame) := rfl

private theorem emptyRequest_body :
    compileBody [emptyRequestRef.body] =
      .ok [Instr.ret (some (.intConst 0 .u64))] := rfl

set_option maxRecDepth 200000 in
private theorem emptyRequest_runInstrs :
    runInstrsWith emptyRequestCtx emptyRequestOracle
        (machineAt emptyRequestCtx emptyRequestOracle 2) 2
        [Instr.ret (some (.intConst 0 .u64))] 0 none emptyRequestStFrame
      = .ok (emptyRequestStFrame, Flow.ret (some (.int 0)), none) := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem emptyRequest_finishReturn :
    (match finishReturn emptyRequestFrame
        { obj := emptyRequestSt1.obj, world := emptyRequestSt1.world,
          globals := emptyRequestSt1.globals, frames := emptyRequestSt1.frames,
          strings := emptyRequestSt1.strings, unit := emptyRequestSt1.unit }
        (Flow.ret (some (.int 0))) with
     | .ok (_, v) => v == .int 0
     | .error _ => false) = true := by
  simp (config := { maxSteps := 400000 }) only [finishReturn, CTy.toOTy?.eq_def]
  decide

/-- The witness's source program halts at `.ret (.int 0)` on the witness heap. -/
private theorem emptyRequest_halts :
    SHaltsTo emptyRequestInit (.ret (.int 0) emptyRequestState.obj.mem) :=
  SHaltsTo.ret (SRunN.ret
    (SStep.retSome (v := .int 0) (v' := .int 0) rfl rfl
      (SResumeRet.stop (.int 0))))

/-- Every step of the witness's source state returns `.int 0` on the witness
heap: a `.ret` statement has no continuing, faulting or differently-typed step. -/
private theorem emptyRequest_step_ret_outcome {o : SOutcome}
    (h : SStep emptyRequestInit o) :
    o = .ret (.int 0) emptyRequestState.obj.mem := by
  cases h with
  | retSome he hc hres =>
      cases hres with
      | stop v' =>
          cases he
          cases hc
          rfl
  | retFault he => cases he
  | retCastFault he hc =>
      cases he
      cases hc

/-- Every halting run of the witness's source state returns `.int 0` on the
witness heap: the run reaches its terminal in one step, and a continuing step
is impossible. -/
private theorem emptyRequest_halts_ret_outcome {o : SOutcome}
    (h : SHaltsTo emptyRequestInit o) :
    o = .ret (.int 0) emptyRequestState.obj.mem := by
  cases h with
  | ret hrun =>
      cases hrun with
      | ret hstep => exact emptyRequest_step_ret_outcome hstep
      | step hstep _ =>
          have hout := emptyRequest_step_ret_outcome hstep
          cases hout
  | fault hrun =>
      cases hrun with
      | fault hstep =>
          have hout := emptyRequest_step_ret_outcome hstep
          cases hout
      | step hstep _ =>
          have hout := emptyRequest_step_ret_outcome hstep
          cases hout

/-- The witness unit's executor run returns zero. -/
theorem emptyRequest_run :
    (match runProgram emptyRequestCtx emptyRequestOracle "emptyRequest"
        emptyRequestFuel emptyRequestState [] with
      | .ok (_, v) => v == .int 0
      | .error _ => false) = true := by
  simp only [emptyRequestFuel, runProgram, emptyRequest_find]
  simp only [runDef, runFunctionWith, emptyRequest_open, emptyRequest_body]
  rw [machineAt_three_run]
  simp only [emptyRequest_runInstrs]
  cases h : finishReturn emptyRequestFrame
      { obj := emptyRequestSt1.obj, world := emptyRequestSt1.world,
        globals := emptyRequestSt1.globals, frames := emptyRequestSt1.frames,
        strings := emptyRequestSt1.strings, unit := emptyRequestSt1.unit }
      (Flow.ret (some (.int 0))) with
  | error e =>
      have hfin := emptyRequest_finishReturn
      rw [h] at hfin
      cases hfin
  | ok p =>
      obtain ⟨st4, v⟩ := p
      have hfin := emptyRequest_finishReturn
      rw [h] at hfin
      simp only []
      exact hfin

/-- The witness's executor run succeeds with the returned value zero. -/
private theorem emptyRequest_run_ok :
    ∃ st' v, runProgram emptyRequestCtx emptyRequestOracle "emptyRequest"
      emptyRequestFuel emptyRequestState [] = .ok (st', v) ∧ v = .int 0 := by
  have hrun := emptyRequest_run
  cases h : runProgram emptyRequestCtx emptyRequestOracle "emptyRequest"
      emptyRequestFuel emptyRequestState [] with
  | error e =>
      rw [h] at hrun
      cases hrun
  | ok p =>
      obtain ⟨st', v⟩ := p
      refine ⟨st', v, rfl, ?_⟩
      rw [h] at hrun
      cases v with
      | undef => cases hrun
      | ptr b o => cases hrun
      | int n =>
          change (n == 0) = true at hrun
          have hn : n = 0 := by simpa using hrun
          subst hn
          rfl

/-- The witness unit's executor run refines its source program. -/
theorem emptyRequest_refines :
    ExecutorRefines emptyRequestCtx emptyRequestOracle "emptyRequest"
      emptyRequestFuel emptyRequestState emptyRequestProg [] := by
  intro st' v h
  have hrun := emptyRequest_run
  have hv : v = .int 0 := by
    rw [h] at hrun
    cases v with
    | undef => cases hrun
    | ptr b o => cases hrun
    | int n =>
        change (n == 0) = true at hrun
        have hn : n = 0 := by simpa using hrun
        subst hn
        rfl
  rw [hv]
  refine ⟨⟨.int 0, emptyRequestState.obj.mem⟩, ?_, ?_, rfl⟩
  · refine ⟨emptyRequestFunc, by decide, ?_⟩
    exact emptyRequest_halts
  · refine ⟨emptyRequestFunc, by decide, emptyRequest_halts, ?_, ?_, ?_⟩
    · intro v' m' h'
      have hout := emptyRequest_halts_ret_outcome h'
      injection hout with hv' hm'
      exact ⟨hv', hm'⟩
    · intro fl hfl
      have hout := emptyRequest_halts_ret_outcome hfl
      cases hout
    · intro hd
      obtain ⟨s', hs'⟩ := hd 0
      cases hs' with
      | step hstep _ =>
          have hout := emptyRequest_step_ret_outcome hstep
          cases hout

/-- The executor-side bridge predicate is inhabited at the witness input. -/
theorem executorRequestBytes_nil :
    ExecutorRequestBytes emptyRequestCtx emptyRequestOracle "emptyRequest"
      emptyRequestFuel emptyRequestState [] 0 0 [] := by
  obtain ⟨st', v, hrun, hv⟩ := emptyRequest_run_ok
  exact ⟨st', v, hrun, by rw [hv]; rfl, rfl⟩

/-- The composition is instantiated at the witness input. -/
theorem sourceRequestBytes_nil :
    SourceRequestBytes emptyRequestProg "emptyRequest" [] Mem.empty 0 0 [] := by
  obtain ⟨st', v, hrun, hv⟩ := emptyRequest_run_ok
  refine sourceRequestBytes_of_executor emptyRequest_refines hrun ?_ ?_ ?_
  · rw [hv]
    rfl
  · rfl
  · intro r _
    rfl

/-! ## The measured gap -/

/-- The world the underdetermination pair starts from: an eight-byte block at
block `1` on the empty heap. -/
private def vsnprintfW : World :=
  Sealean.Extern.World.heapOnly (Mem.alloc Mem.empty 8).1

/-- The first post-satisfying world: the rendered prefix is `ABC`. -/
private def vsnprintfW₁ : World :=
  { vsnprintfW with mem := memWriteBytes vsnprintfW.mem 1 0 [65, 66, 67, 0] }

/-- The second post-satisfying world: the rendered prefix is `ABD`. -/
private def vsnprintfW₂ : World :=
  { vsnprintfW with mem := memWriteBytes vsnprintfW.mem 1 0 [65, 66, 68, 0] }

private theorem vsnprintfW₁_cell2 :
    vsnprintfW₁.mem.cell? 1 2 = some (.byte 67) := by decide

private theorem vsnprintfW₂_cell2 :
    vsnprintfW₂.mem.cell? 1 2 = some (.byte 68) := by decide

private theorem vsnprintfPost_vsnprintfW₁ :
    vsnprintfPost vsnprintfW [.ptr 1 0, .int 4, .ptr 1 0, .ptr 1 0]
      vsnprintfW₁ (.int 4) := by
  refine ⟨1, 0, 4, 1, 0, 1, 0, [65, 66, 67, 68], rfl, by decide, rfl, ?_,
    rfl, rfl, rfl⟩
  refine Or.inr (Or.inl ⟨by decide, by decide, rfl, ?_, ?_⟩)
  · intro i hi
    have hi3 : i < 3 := by simpa using hi
    have h0 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> decide
  · decide

private theorem vsnprintfPost_vsnprintfW₂ :
    vsnprintfPost vsnprintfW [.ptr 1 0, .int 4, .ptr 1 0, .ptr 1 0]
      vsnprintfW₂ (.int 4) := by
  refine ⟨1, 0, 4, 1, 0, 1, 0, [65, 66, 68, 68], rfl, by decide, rfl, ?_,
    rfl, rfl, rfl⟩
  refine Or.inr (Or.inl ⟨by decide, by decide, rfl, ?_, ?_⟩)
  · intro i hi
    have hi3 : i < 3 := by simpa using hi
    have h0 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> decide
  · decide

/-- The frozen `vsnprintf` post does not determine the rendered bytes: two worlds
satisfy it for the same world and arguments and differ on the buffer. -/
theorem vsnprintfPost_underdetermined :
    ∃ (w : World) (args : List Val) (w₁ w₂ : World) (v : Val),
      vsnprintfPost w args w₁ v ∧ vsnprintfPost w args w₂ v ∧ w₁.mem ≠ w₂.mem := by
  refine ⟨vsnprintfW, [.ptr 1 0, .int 4, .ptr 1 0, .ptr 1 0],
    vsnprintfW₁, vsnprintfW₂, .int 4, vsnprintfPost_vsnprintfW₁,
    vsnprintfPost_vsnprintfW₂, ?_⟩
  intro h
  have hc := congrArg (fun m : Mem => m.cell? 1 2) h
  rw [vsnprintfW₁_cell2, vsnprintfW₂_cell2] at hc
  exact absurd hc (by decide)

/-- The source relation has no `seprintf` transition: it faults. -/
theorem externExec_seprintf (m : Mem) (vs : List Val) :
    externExec "seprintf" m vs = .error .undefinedValue := by
  unfold externExec
  rfl

private theorem libSig_seprintf :
    libSig "seprintf" = some ([.objPtr, .objPtr, .objPtr, .varargs], .ptr .u8) := by
  decide

/-- The source relation's extern call is never a successful pair for `seprintf`. -/
theorem externCallExec_seprintf_ne_ok (env : Env) (m : Mem) (args : List SExpr)
    (m' : Mem) (r : Val) :
    externCallExec env m "seprintf" args ≠ .ok (m', r) := by
  intro h
  unfold externCallExec at h
  rw [libSig_seprintf] at h
  dsimp only at h
  cases hev : evalLibArgs env m args [.objPtr, .objPtr, .objPtr, .varargs] with
  | error f =>
      rw [hev] at h
      dsimp only at h
      cases h
  | ok vs =>
      rw [hev] at h
      dsimp only at h
      rw [externExec_seprintf] at h
      cases h

/-- Every source step out of a `seprintf` call faults. -/
theorem sStep_seprintf_faults {env : Env} {m : Mem} {p : Program} {retTy : STy}
    {args : List SExpr} {dest : Option (VarName × STy)} {k : SCont}
    {o : SOutcome}
    (h : SStep ⟨env, m, p, retTy, .externCall "seprintf" args dest, k⟩ o) :
    ∃ f : Fault, o = .fault f := by
  cases h with
  | externOk hsig hx hb hres =>
      exact absurd hx (externCallExec_seprintf_ne_ok env m args _ _)
  | externCallFault hsig hx =>
      exact ⟨_, rfl⟩
  | externDestCastFault hsig hx hb =>
      exact absurd hx (externCallExec_seprintf_ne_ok env m args _ _)
  | externUnresolved hsig =>
      rw [libSig_seprintf] at hsig
      cases hsig

/-- `seprintf` is not a frozen inventory row. -/
theorem seprintf_not_a_row :
    ¬ ∃ r ∈ Sealean.Extern.rows, r.sym.toString = "seprintf" := by
  intro h
  obtain ⟨r, hr, hs⟩ := h
  have hmem : ("seprintf" : String) ∈
      Sealean.Extern.rows.map (fun r => r.sym.toString) :=
    List.mem_map.mpr ⟨r, hr, hs⟩
  have hnot : ("seprintf" : String) ∉
      Sealean.Extern.rows.map (fun r => r.sym.toString) := by decide
  exact hnot hmem

/-- The same detector finds `vsnprintf`: the affirmative control. -/
theorem vsnprintf_is_a_row :
    ∃ r ∈ Sealean.Extern.rows, r.sym.toString = "vsnprintf" := by
  have h : ("vsnprintf" : String) ∈
      Sealean.Extern.rows.map (fun r => r.sym.toString) := by decide
  obtain ⟨r, hr, he⟩ := List.mem_map.mp h
  exact ⟨r, hr, he⟩

/-! ## The executor's extern step -/

/-- The executor's extern step leaves a frozen row's rendered bytes in the
post-state heap, whenever the buffer block is not the reserved errno cell. -/
theorem executorBytes_of_externStep {o : ExternOracle} {st : WState}
    {name : String} {vs : List Val} {st' : WState} {v : Val} {ps : List LibParam}
    {ret : STy} {vs' : List Val} {e0 : Option Sealean.Extern.Errno}
    {r : Sealean.Extern.SymbolSpec} (hrow : rowOf? name = some r)
    (hsig : libSig name = some (ps, ret)) (hadapt : adaptLibVals vs ps = .ok vs')
    (he0 : readErrno st.obj.mem = .ok e0)
    (hpre : r.contract.pre { st.world with mem := st.obj.mem, errno := e0 }
      (adaptArgs name vs') = true)
    (hfaith : ∀ (w : World) (a : List Val), r.contract.pre w a = true →
      ∃ w' v', o w name a = some (w', v') ∧ r.contract.post w a w' v')
    (h : externStep o st name vs = .ok (st', v)) {b : Block} {off : Offset}
    {out : List UInt8} (hb : b ≠ errnoCellBlock)
    (hpost : ∀ (w' : World) (v' : Val),
      r.contract.post { st.world with mem := st.obj.mem, errno := e0 }
        (adaptArgs name vs') w' v' →
      v' = .int (out.length : Int) ∧ memBytesEq w'.mem b off out) :
    v = .int (out.length : Int) ∧ memBytesEq st'.obj.mem b off out := by
  obtain ⟨w', hsome, hpostw, _hworld, _herrno⟩ :=
    externStep_post hrow hsig hadapt he0 hpre hfaith h
  obtain ⟨hv, hbytes⟩ := hpost w' v hpostw
  refine ⟨hv, ?_⟩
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
      injection hpair with hst _
      have hw' : Sealean.C.Obj.storeScalar { mem := w'.mem, eff := st.obj.eff }
          { block := errnoCellBlock, off := 0 } .i32
          (.int (errnoCodeOf w'.errno)) = .ok obj' := by
        unfold writeErrno at hw
        exact hw
      have hmem : st'.obj.mem = obj'.mem := by
        rw [← hst]
        rfl
      rw [hmem]
      intro i hi
      have hframe := (Sealean.C.Obj.storeScalar_frame hw').1 b (off + i) hb
      rw [hframe]
      exact hbytes i hi

/-- The initialised heap's fresh eight-byte block is not the reserved errno
cell: C15's side condition is satisfiable. -/
theorem mallocMem_fresh_ne_errnoCell :
    (Mem.alloc mallocMem 8).2 ≠ errnoCellBlock := by
  show mallocMem.next ≠ errnoCellBlock
  rw [show mallocMem.next = errnoCellBlock + 1 from rfl]
  decide

/-! ## Row-formatting contracts -/

/-- The twelve bytes of the selected formatter format string `"%lu %lu %lu\n"`. -/
def formatRowBytes : List UInt8 :=
  [37, 108, 117, 32, 37, 108, 117, 32, 37, 108, 117, 10]

/-- Exact formatting result for one row at the selected call site. -/
def FormatRowArgs (r : CMapRange) (w : Sealean.Extern.World)
    (b : Block) (o : Offset) (n : Nat) (fb : Block) (fo : Offset)
    (ap : Block) (apo : Offset) (w' : Sealean.Extern.World) (v : Val) : Prop :=
  (encodeRow r).length < n ∧
    Sealean.Extern.CStringAt w.mem fb fo formatRowBytes ∧
    v = .int ((encodeRow r).length : Int) ∧
    w' = { w with mem :=
      Sealean.Extern.memWriteBytes w.mem b o (encodeRow r ++ [0]) }

def FormatRowPost (r : CMapRange) (w : Sealean.Extern.World)
    (args : List Val) (w' : Sealean.Extern.World) (v : Val) : Prop :=
  ∃ (b fb ap : Block) (o fo apo n : Nat),
    args = [.ptr b o, .int (n : Int), .ptr fb fo, .ptr ap apo] ∧
    b ≠ 0 ∧
    FormatRowArgs r w b o n fb fo ap apo w' v

def FormatterOracleContract (r : CMapRange) (o : Sealean.C.Source.ExternOracle) : Prop :=
  ∀ (w : Sealean.Extern.World) (args : List Val)
    (w' : Sealean.Extern.World) (v : Val),
    o w "vsnprintf" args = some (w', v) →
    FormatRowPost r w args w' v

/-! ## Row-formatting theorem signatures -/

theorem formatRowPost_unique {r : CMapRange} {w : Sealean.Extern.World}
    {args : List Val} {w₁ w₂ : Sealean.Extern.World} {v₁ v₂ : Val}
    (h₁ : FormatRowPost r w args w₁ v₁)
    (h₂ : FormatRowPost r w args w₂ v₂) :
    w₁ = w₂ ∧ v₁ = v₂ := by
  rcases h₁ with ⟨b₁, fb₁, ap₁, o₁, fo₁, apo₁, n₁, hargs₁, _, hfmt₁⟩
  rcases h₂ with ⟨b₂, fb₂, ap₂, o₂, fo₂, apo₂, n₂, hargs₂, _, hfmt₂⟩
  rcases hfmt₁ with ⟨_, _, hv₁, hw₁⟩
  rcases hfmt₂ with ⟨_, _, hv₂, hw₂⟩
  have hArgs : ([.ptr b₁ o₁, .int (n₁ : Int), .ptr fb₁ fo₁, .ptr ap₁ apo₁] : List Val) =
      ([.ptr b₂ o₂, .int (n₂ : Int), .ptr fb₂ fo₂, .ptr ap₂ apo₂] : List Val) :=
    hargs₁.symm.trans hargs₂
  rw [List.cons.injEq] at hArgs
  obtain ⟨hfirst, _⟩ := hArgs
  simp only [Val.ptr.injEq] at hfirst
  obtain ⟨hb, ho⟩ := hfirst
  have hb₂ : b₂ = b₁ := hb.symm
  have ho₂ : o₂ = o₁ := ho.symm
  subst b₂; subst o₂
  exact ⟨hw₁.trans hw₂.symm, hv₁.trans hv₂.symm⟩

theorem formatRowPost_implies_vsnprintfPost {r : CMapRange}
    {w : Sealean.Extern.World} {args : List Val} {w' : Sealean.Extern.World}
    {v : Val} (hpre : Sealean.Extern.vsnprintfPre w args = true)
    (h : FormatRowPost r w args w' v) :
    Sealean.Extern.vsnprintfPost w args w' v := by
  rcases h with ⟨b, fb, ap, o, fo, apo, nrow, hargs, hbne, hfmt⟩
  rcases hfmt with ⟨hlt, hC, hv, hw⟩
  rw [hargs] at hpre
  unfold Sealean.Extern.vsnprintfPre at hpre
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hpre
  have hrest := hpre.2
  have hle : 0 ≤ (nrow : Int) := hrest.1.2
  have hor : (nrow : Int) = 0 ∨
      (w.mem.inBounds b o (nrow : Int).toNat = true ∧
        w.mem.writable b o (nrow : Int).toNat = true) := hrest.2
  have hnpos : 0 < nrow := by
    have := Sealean.Newuidmap.encodeRow_length_pos r
    omega
  have hinB : w.mem.inBounds b o (nrow : Int).toNat = true := by
    rcases hor with h0 | hp
    · exfalso
      omega
    · exact hp.1
  unfold Mem.inBounds at hinB
  cases hblk : w.mem.blocks b with
  | none =>
      rw [hblk] at hinB
      cases hinB
  | some blk =>
      rw [hblk] at hinB
      simp only [decide_eq_true_eq] at hinB
      have hfit : o + nrow ≤ blk.size := by
        have hnt : (nrow : Int).toNat = nrow :=
          Int.ofNat_inj.mp (Int.toNat_of_nonneg hle)
        simpa [hnt] using hinB
      have hin2 : o + (encodeRow r ++ [0]).length ≤ blk.size := by
        have hlen1 : (encodeRow r ++ [0]).length ≤ nrow := by
          simp only [List.length_append, List.length_singleton]
          omega
        omega
      unfold Sealean.Extern.vsnprintfPost
      refine ⟨b, o, nrow, fb, fo, ap, apo, encodeRow r, hargs, hbne, hv,
        Or.inr (Or.inr ⟨hnpos, hlt, ?_, ?_, ?_⟩), ?_, ?_, ?_⟩
      · rw [hw]
      · intro i hi
        have hcell := Sealean.Extern.memWriteBytes_cell_self w.mem b o
          (encodeRow r ++ [0]) hblk hin2 (i := i)
          (by
            have hlen1 : (encodeRow r ++ [0]).length = (encodeRow r).length + 1 := by simp
            omega)
        rw [hw]
        rw [Sealean.Extern.getD_append_left (encodeRow r) [0] hi] at hcell
        exact hcell
      · have hcell := Sealean.Extern.memWriteBytes_cell_self w.mem b o
          (encodeRow r ++ [0]) hblk hin2 (i := (encodeRow r).length)
          (by simp)
        rw [hw]
        rw [Sealean.Extern.getD_append_at (encodeRow r) [0]] at hcell
        simpa using hcell
      · rw [hw]
      · rw [hw]
      · rw [hw]

theorem formatRowArgs_bytesAt_decode {r : CMapRange} {w : Sealean.Extern.World}
    {b : Block} {o : Offset} {n : Nat} {fb : Block} {fo : Offset}
    {ap : Block} {apo : Offset} {w' : Sealean.Extern.World} {v : Val}
    (h : FormatRowArgs r w b o n fb fo ap apo w' v)
    {blk : Alloc} (hblk : w.mem.blocks b = some blk)
    (hin : o + (encodeRow r ++ [0]).length ≤ blk.size) :
    bytesAt w'.mem b o (encodeRow r).length = encodeRow r ∧
      decode (bytesAt w'.mem b o (encodeRow r).length) = some [r] := by
  rcases h with ⟨hlt, hC, hv, hw⟩
  have hbytes : bytesAt w'.mem b o (encodeRow r).length = encodeRow r := by
    rw [hw]
    apply bytesAt_eq_of_cells
    intro i hi
    have hcell := Sealean.Extern.memWriteBytes_cell_self w.mem b o
      (encodeRow r ++ [0]) hblk hin (i := i)
      (by
        have hlen1 : (encodeRow r ++ [0]).length = (encodeRow r).length + 1 := by simp
        omega)
    rw [Sealean.Extern.getD_append_left (encodeRow r) [0] hi] at hcell
    exact hcell
  refine ⟨hbytes, ?_⟩
  rw [hbytes]
  simpa [Sealean.Newuidmap.encode] using Sealean.Newuidmap.decode_encode [r]

theorem formatRowPost_exact_bytes {r : CMapRange} {w : Sealean.Extern.World}
    {args : List Val} {w' : Sealean.Extern.World} {v : Val}
    (hpre : Sealean.Extern.vsnprintfPre w args = true)
    (h : FormatRowPost r w args w' v) :
    ∃ (b : Block) (o : Offset) (n : Nat) (fb : Block) (fo : Offset)
      (ap : Block) (apo : Offset),
      args = [.ptr b o, .int (n : Int), .ptr fb fo, .ptr ap apo] ∧
      bytesAt w'.mem b o (encodeRow r).length = encodeRow r ∧
      decode (bytesAt w'.mem b o (encodeRow r).length) = some [r] := by
  rcases h with ⟨b, fb, ap, o, fo, apo, nrow, hargs, hbne, hfmt⟩
  rw [hargs] at hpre
  unfold Sealean.Extern.vsnprintfPre at hpre
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hpre
  have hrest := hpre.2
  have hle : 0 ≤ (nrow : Int) := hrest.1.2
  have hor : (nrow : Int) = 0 ∨
      (w.mem.inBounds b o (nrow : Int).toNat = true ∧
        w.mem.writable b o (nrow : Int).toNat = true) := hrest.2
  have hlt : (encodeRow r).length < nrow := hfmt.1
  have hnpos : 0 < nrow := by
    have := Sealean.Newuidmap.encodeRow_length_pos r
    omega
  have hinB : w.mem.inBounds b o (nrow : Int).toNat = true := by
    rcases hor with h0 | hp
    · exfalso
      omega
    · exact hp.1
  unfold Mem.inBounds at hinB
  cases hblk : w.mem.blocks b with
  | none =>
      rw [hblk] at hinB
      cases hinB
  | some blk =>
      rw [hblk] at hinB
      simp only [decide_eq_true_eq] at hinB
      have hfit : o + nrow ≤ blk.size := by
        have hnt : (nrow : Int).toNat = nrow :=
          Int.ofNat_inj.mp (Int.toNat_of_nonneg hle)
        simpa [hnt] using hinB
      have hin : o + (encodeRow r ++ [0]).length ≤ blk.size := by
        have hlen1 : (encodeRow r ++ [0]).length ≤ nrow := by
          simp only [List.length_append, List.length_singleton]
          omega
        omega
      obtain ⟨hb, hd⟩ := formatRowArgs_bytesAt_decode hfmt hblk hin
      exact ⟨b, o, nrow, fb, fo, ap, apo, hargs, hb, hd⟩

theorem externStep_vsnprintf_post {r : CMapRange} {o : Sealean.C.Source.ExternOracle}
    {st : WState} {vs : List Val} {st' : WState} {v : Val}
    {ps : List LibParam} {ret : STy} {vs' : List Val}
    {e0 : Option Sealean.Extern.Errno}
    {rrow : Sealean.Extern.SymbolSpec}
    (hrow : Sealean.C.Source.rowOf? "vsnprintf" = some rrow)
    (hsig : Sealean.C.Source.libSig "vsnprintf" = some (ps, ret))
    (hadapt : Sealean.C.Source.Admission.adaptLibVals vs ps = .ok vs')
    (he0 : Sealean.C.Source.Admission.readErrno st.obj.mem = .ok e0)
    (hcontract : FormatterOracleContract r o)
    (h : Sealean.C.Source.Admission.externStep o st "vsnprintf" vs =
      .ok (st', v)) :
    ∃ (w' : Sealean.Extern.World),
      o { st.world with mem := st.obj.mem, errno := e0 } "vsnprintf"
          (Sealean.C.Source.adaptArgs "vsnprintf" vs') = some (w', v) ∧
      FormatRowPost r
        { st.world with mem := st.obj.mem, errno := e0 }
        (Sealean.C.Source.adaptArgs "vsnprintf" vs') w' v ∧
      st'.world = { w' with mem := st'.obj.mem } ∧
      Sealean.C.Source.Admission.readErrno st'.obj.mem = .ok w'.errno := by
  unfold Sealean.C.Source.Admission.externStep at h
  rw [hsig] at h
  dsimp only at h
  rw [hadapt] at h
  dsimp only at h
  rw [hrow] at h
  dsimp only at h
  rw [he0] at h
  dsimp only at h
  cases hans : o { st.world with mem := st.obj.mem, errno := e0 } "vsnprintf"
      (Sealean.C.Source.adaptArgs "vsnprintf" vs') with
  | none =>
      rw [hans] at h
      cases h
  | some p =>
      obtain ⟨w', v'⟩ := p
      rw [hans] at h
      dsimp only at h
      cases hw : Sealean.C.Source.Admission.writeErrno
          { st.obj with mem := w'.mem } w'.errno with
      | error f =>
          rw [hw] at h
          cases h
      | ok obj' =>
          rw [hw] at h
          dsimp only at h
          injection h with hpair
          injection hpair with hst hv
          have hpost := hcontract
            { st.world with mem := st.obj.mem, errno := e0 }
            (Sealean.C.Source.adaptArgs "vsnprintf" vs') w' v' hans
          refine ⟨w', by simpa [hv] using hans, by simpa [hv] using hpost, ?_, ?_⟩
          · rw [← hst]
            rfl
          · rw [← hst]
            exact readErrno_writeErrno hw

theorem executorFormatRow_of_externStep {r : CMapRange} {o : Sealean.C.Source.ExternOracle}
    {st : WState} {vs : List Val} {st' : WState} {v : Val}
    {ps : List LibParam} {ret : STy} {vs' : List Val}
    {e0 : Option Sealean.Extern.Errno}
    {rrow : Sealean.Extern.SymbolSpec}
    (hrow : Sealean.C.Source.rowOf? "vsnprintf" = some rrow)
    (hsig : Sealean.C.Source.libSig "vsnprintf" = some (ps, ret))
    (hadapt : Sealean.C.Source.Admission.adaptLibVals vs ps = .ok vs')
    (he0 : Sealean.C.Source.Admission.readErrno st.obj.mem = .ok e0)
    (hpre : Sealean.Extern.vsnprintfPre
      { st.world with mem := st.obj.mem, errno := e0 }
      (Sealean.C.Source.adaptArgs "vsnprintf" vs') = true)
    (hcontract : FormatterOracleContract r o)
    (h : Sealean.C.Source.Admission.externStep o st "vsnprintf" vs =
      .ok (st', v))
    {b : Block} {off : Offset}
    (hargs : ∃ (n : Nat) (fb : Block) (fo : Offset) (ap : Block) (apo : Offset),
      Sealean.C.Source.adaptArgs "vsnprintf" vs' =
        [.ptr b off, .int (n : Int), .ptr fb fo, .ptr ap apo])
    (hb : b ≠ Sealean.C.Source.Admission.errnoCellBlock) :
    ∃ (w' : Sealean.Extern.World),
      o { st.world with mem := st.obj.mem, errno := e0 } "vsnprintf"
          (Sealean.C.Source.adaptArgs "vsnprintf" vs') = some (w', v) ∧
      FormatRowPost r
        { st.world with mem := st.obj.mem, errno := e0 }
        (Sealean.C.Source.adaptArgs "vsnprintf" vs') w' v ∧
      v = .int ((encodeRow r).length : Int) ∧
      bytesAt st'.obj.mem b off (encodeRow r).length = encodeRow r ∧
      decode (bytesAt st'.obj.mem b off (encodeRow r).length) = some [r] := by
  obtain ⟨w', hans, hpost, _hworld, _herrno⟩ :=
    externStep_vsnprintf_post hrow hsig hadapt he0 hcontract h
  obtain ⟨n, fb, fo, ap, apo, harg⟩ := hargs
  obtain ⟨b0, o0, n0, fb0, fo0, ap0, apo0, harg0, hbytes0, hdec0⟩ :=
    formatRowPost_exact_bytes hpre hpost
  rw [harg] at harg0
  simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, and_true] at harg0
  obtain ⟨⟨hb0, ho0⟩, _, _, _⟩ := harg0
  rw [← hb0, ← ho0] at hbytes0 hdec0
  have hval : v = .int ((encodeRow r).length : Int) := by
    rcases hpost with ⟨b1, fb1, ap1, o1, fo1, apo1, n1, _, _, hfmt⟩
    exact hfmt.2.2.1
  unfold Sealean.C.Source.Admission.externStep at h
  rw [hsig] at h
  dsimp only at h
  rw [hadapt] at h
  dsimp only at h
  rw [hrow] at h
  dsimp only at h
  rw [he0] at h
  dsimp only at h
  rw [hans] at h
  dsimp only at h
  cases hw : Sealean.C.Source.Admission.writeErrno
      { st.obj with mem := w'.mem } w'.errno with
  | error f =>
      rw [hw] at h
      dsimp only at h
      cases h
  | ok obj' =>
      rw [hw] at h
      dsimp only at h
      injection h with hpair
      injection hpair with hst _hv
      have hmem : st'.obj.mem = obj'.mem := by
        rw [← hst]
        rfl
      have hwS : Sealean.C.Obj.storeScalar { mem := w'.mem, eff := st.obj.eff }
          { block := Sealean.C.Source.Admission.errnoCellBlock, off := 0 } .i32
          (.int (Sealean.C.Source.Admission.errnoCodeOf w'.errno)) = .ok obj' := by
        unfold Sealean.C.Source.Admission.writeErrno at hw
        exact hw
      have hmemBytes : bytesAt obj'.mem b off (encodeRow r).length =
          bytesAt w'.mem b off (encodeRow r).length := by
        unfold bytesAt
        apply List.map_congr_left
        intro i _hi
        have hframe := (Sealean.C.Obj.storeScalar_frame hwS).1 b (off + i) hb
        rw [hframe]
      have hbytes : bytesAt st'.obj.mem b off (encodeRow r).length = encodeRow r := by
        rw [hmem, hmemBytes, hbytes0]
      have hdec : decode (bytesAt st'.obj.mem b off (encodeRow r).length) = some [r] := by
        rw [hbytes]
        rw [← hbytes0]
        exact hdec0
      exact ⟨w', hans, hpost, hval, hbytes, hdec⟩

set_option maxHeartbeats 0 in
theorem witnessOracle_formatterContract :
    FormatterOracleContract witnessBridgeRow witnessOracle := by
  intro w args w' v h
  have hreal := witnessOracle_realizes
  unfold WitnessOracleContract at hreal
  rcases hreal with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hVsn, _, _, _⟩
  have hposts := hVsn w args w' v h
  rcases hposts with ⟨hcore, hrow⟩
  rcases hcore with
    ⟨bc, oc, nc, fbc, foc, apc, apoc, outc, hargsc, hbne_c, hvc, _, _, _, _⟩
  rcases hrow with ⟨b, fb, ap, o, fo, apo, n, hargs, hn, hC, hv, hw⟩
  have hargseq : ([.ptr b o, .int (n : Int), .ptr fb fo, .ptr ap apo] : List Val) =
      [.ptr bc oc, .int (nc : Int), .ptr fbc foc, .ptr apc apoc] := by
    rw [← hargs, hargsc]
  simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, and_true] at hargseq
  obtain ⟨hbeq, _⟩ := hargseq
  obtain ⟨hb_eq, _⟩ := hbeq
  have hbne : b ≠ 0 := by
    intro hb0
    rw [hb_eq] at hb0
    exact hbne_c hb0
  have hwb : witnessRowBytes = encodeRow witnessBridgeRow := witness_row_encoding.1
  refine ⟨b, fb, ap, o, fo, apo, n, hargs, hbne, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hn, ← hwb]
    decide
  · simpa [formatRowBytes, witnessFormatBytes] using hC
  · rw [hv, hwb]
  · rw [hw, hwb]

theorem pinned_serialization_consumer :
    FormatterOracleContract witnessBridgeRow witnessOracle ∧
    (∃ stMap stVerify stWrite mapsPtr mapsBlk,
      runUnit witnessCtx witnessOracle "idmapping" "get_map_ranges"
          witnessFuel witnessState [.int 1, .int 3, .ptr witnessArgvBlock 0]
        = .ok (stMap, mapsPtr) ∧
      mapsPtr = .ptr mapsBlk 0 ∧
      loadScalar stMap.obj { block := mapsBlk, off := 0 } .u64 =
        .ok (.int (witnessRowUpper : Int)) ∧
      loadScalar stMap.obj { block := mapsBlk, off := 8 } .u64 =
        .ok (.int (witnessRowLower : Int)) ∧
      loadScalar stMap.obj { block := mapsBlk, off := 16 } .u64 =
        .ok (.int (witnessRowCount : Int)) ∧
      runUnit witnessCtx witnessOracle "newuidmap" "verify_ranges"
          witnessFuel stMap [.ptr witnessPwBlock 0, .int 1, mapsPtr]
        = .ok (stVerify, .undef) ∧
      runUnit witnessCtx witnessOracle "idmapping" "write_mapping"
          witnessFuel stVerify [.int 0, .int 1, mapsPtr,
            .ptr witnessMapPathBlock 0, .int (witnessPwUid : Int)]
        = .ok (stWrite, .undef) ∧
      stWrite.world.files witnessMapPathBytes = encodeRow witnessBridgeRow ∧
      decode (stWrite.world.files witnessMapPathBytes) =
        some [witnessBridgeRow]) := by
  obtain ⟨hwb, _, hdec, _⟩ := witness_row_encoding
  refine ⟨witnessOracle_formatterContract, ?_⟩
  obtain ⟨stMap, stVerify, stWrite, mapsPtr, mapsBlk,
    h1, h2, h3, h4, h5, h6, h7, h8⟩ := witness_stages
  refine ⟨stMap, stVerify, stWrite, mapsPtr, mapsBlk,
    h1, h2, h3, h4, h5, h6, h7, ?_, ?_⟩
  · rw [h8]
    exact hwb
  · rw [h8]
    exact hdec

end Sealean.Newuidmap.Bridge
