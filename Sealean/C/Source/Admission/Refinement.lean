/-
The executor-refinement predicate and its concrete inhabitant.

The admission executor runs a typed function body on the whole-program machine
(`runProgram`), while the C source semantics (`Sealean.C.Source`) runs the
corresponding source statement through `SHaltsTo`. The predicate below fixes
the sense in which the executor refines the semantics at the returned-value
observable: every successful executor run is matched by a source run of the
source program whose every maximal run returns the same value. The source half
is the stronger contract, because `AllMaximalSourceRunsReturn` bundles
existence, terminal uniqueness, fault freedom and no divergence.

The witness is `int seven(void) { return 7; }`. Its typed unit is executed by
`runProgram` and its source program is run by the source step relation; both
return `.int 7`, so the predicate is inhabited rather than merely declared. The
statement's executor half is a `Bool` match because `WState` has no decidable
equality; the state itself is never named, which keeps the witness insensitive
to heap addresses. The observable is the returned `Val`; the heap conjunct is
not part of this statement.

The executor half is evaluated in stages. `runProgram` and its machine tower
are unfolded to the concrete frame of the witness's one function, and the
resulting run needs the machine projection, the compiled body and the return
materialisation to be reduced in turn. `CTy.toOTy?` is compiled through a
well-founded recursion and is therefore irreducible to the kernel, so the
return materialisation is reduced through its equation lemma; each stage is
then a small concrete computation.
-/
import Sealean.C.Source.Admission.Exec
import Sealean.C.Source.Theorem

namespace Sealean.C.Source.Admission

/-- The executor-refinement predicate at the returned-value observable. A
successful `runProgram` is matched by a source run of `p` whose every maximal
run returns the same value; `AllMaximalSourceRunsReturn` supplies existence,
terminal uniqueness, fault freedom and no divergence. -/
def ExecutorRefines (ctx : ExecCtx) (o : Sealean.C.Source.ExternOracle)
    (entry : String) (fuel : Nat) (st : WState)
    (p : Sealean.C.Source.Program) (args : List Val) : Prop :=
  ∀ st' v, runProgram ctx o entry fuel st args = .ok (st', v) →
    ∃ r : Sealean.C.Source.SourceResult,
      Sealean.C.Source.CReturns p entry args st.obj.mem r ∧
        Sealean.C.Source.AllMaximalSourceRunsReturn p entry args st.obj.mem r ∧
          r.v = v

/-! ## The witness program -/

/-- `int seven(void) { return 7; }`, as a source program. -/
def sevenFunc : Sealean.C.Source.SFunc where
  name := "seven"
  ret := .u64
  params := []
  body := .ret (some (.num 7 .u64))

/-- The source program of the witness. -/
def sevenProg : Sealean.C.Source.Program := { funcs := [sevenFunc] }

/-- The same function as typed IR: the constant seven returned at `u64`. -/
def sevenTFunc : TFunc where
  name := "seven"
  ret := .u64
  params := []
  variadic := false
  body := .return (some (.intConst 7 .u64))
  static := false

/-- The same function as a typed unit, its entry non-`static`. -/
def sevenUnit : TypedUnit where
  unit := "seven"
  funcs := [sevenTFunc]
  globals := []
  decls := []
  typedefs := []
  records := []
  enums := []
  strings := []
  exprCounts := []
  stmtCounts := []

/-- The executor context of the witness unit. -/
def sevenCtx : ExecCtx := ExecCtx.ofUnits [sevenUnit]

/-- A minimal executor state: an empty heap with no effective-type
annotations, the heap-only process world, no globals, frames or interned
strings, and no current unit. The witness makes no extern call, so state
initialisation's reserved errno cell is not needed. -/
def sevenState : WState where
  obj := ⟨Mem.empty, fun _ _ => none⟩
  world := Sealean.Extern.World.heapOnly Mem.empty
  globals := []
  frames := []
  strings := []
  unit := none

/-- The least fuel at which the witness's executor run completes: `runProgram`
at fuels zero to two faults `undefinedValue`, because the machine, the statement
and the expression each spend one level. -/
def sevenFuel : Nat := 3

/-- An oracle that answers no extern call; the witness makes none. -/
def noExternOracle : Sealean.C.Source.ExternOracle := fun _ _ _ => none

/-! ## The source run -/

/-- The source state the witness's run starts from. -/
def sevenInit : SState :=
  Sealean.C.Source.initState sevenFunc sevenProg [] sevenState.obj.mem

/-- The witness's source program halts at `.ret (.int 7)` on the witness heap. -/
theorem seven_halts :
    Sealean.C.Source.SHaltsTo sevenInit
      (.ret (.int 7) sevenState.obj.mem) :=
  Sealean.C.Source.SHaltsTo.ret
    (Sealean.C.Source.SRunN.ret
      (Sealean.C.Source.SStep.retSome (v := .int 7) (v' := .int 7) rfl rfl
        (Sealean.C.Source.SResumeRet.stop (.int 7))))

/-- Every step of the witness's source state returns `.int 7` on the witness
heap: a `.ret` statement has no continuing, faulting or differently-typed
step. -/
theorem seven_step_ret_outcome {o : SOutcome} (h : SStep sevenInit o) :
    o = .ret (.int 7) sevenState.obj.mem := by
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

/-- Every halting run of the witness's source state returns `.int 7` on the
witness heap: the run reaches its terminal in one step, and a continuing step
is impossible. -/
theorem seven_halts_ret_outcome {o : SOutcome} (h : SHaltsTo sevenInit o) :
    o = .ret (.int 7) sevenState.obj.mem := by
  cases h with
  | ret hrun =>
      cases hrun with
      | ret hstep => exact seven_step_ret_outcome hstep
      | step hstep _ =>
          have hout := seven_step_ret_outcome hstep
          cases hout
  | fault hrun =>
      cases hrun with
      | fault hstep =>
          have hout := seven_step_ret_outcome hstep
          cases hout
      | step hstep _ =>
          have hout := seven_step_ret_outcome hstep
          cases hout

/-! ## The executor run's concrete frame -/

/-- The link-time entry the witness's unit contributes: its address is the
first in-closure function slot. -/
def sevenRef : FuncRef where
  name := "seven"
  unit := "seven"
  ret := .u64
  params := []
  variadic := false
  body := .return (some (.intConst 7 .u64))
  static := false
  addr := .ptr funcBlockBase 0

/-- The entry lookup selects the witness's function. -/
theorem seven_find :
    List.find? (fun f => decide (f.name = "seven") && !f.static)
      sevenCtx.funcTable = some sevenRef := rfl

/-- The machine at fuel three is one machine level over the zero machine, so its
run component is the instruction loop at fuel two. -/
theorem machineAt_three_run (c : ExecCtx)
    (o : Sealean.C.Source.ExternOracle) :
    (machineAt c o 3).run = runInstrsWith c o (machineAt c o 2) := by
  rw [machineAt.eq_2]

/-- The state after the witness's frame block is allocated: the witness heap
with one eight-byte block. -/
abbrev sevenSt1 : WState :=
  sevenState.setObj { sevenState.obj with mem := (Mem.alloc Mem.empty 8).1 }

/-- The witness's call frame: its function's body needs no locals, its return
slot is at offset zero and its bump cursor sits after the return reservation. -/
abbrev sevenFrame : Frame where
  func := "seven"
  unit := "seven"
  block := 1
  retSlot := 0
  retTy := .u64
  locals := []
  variadic := []
  scopes := []
  cursor := 8

/-- The state with the witness's frame pushed. -/
abbrev sevenStFrame : WState where
  obj := sevenSt1.obj
  world := sevenSt1.world
  globals := sevenSt1.globals
  frames := sevenFrame :: sevenSt1.frames
  strings := sevenSt1.strings
  unit := sevenSt1.unit

/-- Opening the witness's frame allocates one eight-byte block and binds no
parameters. -/
theorem seven_open :
    openFrame sevenCtx sevenRef [] sevenState = .ok (sevenSt1, sevenFrame) := rfl

/-- The witness's body compiles to the single return instruction. -/
theorem seven_body :
    compileBody [sevenRef.body]
      = .ok [Instr.ret (some (.intConst 7 .u64))] := rfl

/-- The compiled body returns `.int 7` in one instruction, leaving the state
unchanged. -/
theorem seven_runInstrs :
    runInstrsWith sevenCtx noExternOracle (machineAt sevenCtx noExternOracle 2) 2
        [Instr.ret (some (.intConst 7 .u64))] 0 none sevenStFrame
      = .ok (sevenStFrame, Flow.ret (some (.int 7)), none) := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- The return materialisation at the witness's frame converts, stores and
reloads `.int 7`, so its observed value is the pinned constant. -/
theorem seven_finishReturn :
    (match finishReturn sevenFrame
        { obj := sevenSt1.obj, world := sevenSt1.world, globals := sevenSt1.globals,
          frames := sevenSt1.frames, strings := sevenSt1.strings,
          unit := sevenSt1.unit }
        (Flow.ret (some (.int 7))) with
     | .ok (_, v) => v == .int 7
     | .error _ => false) = true := by
  simp (config := { maxSteps := 400000 }) only [finishReturn, CTy.toOTy?.eq_def]
  decide

/-! ## The witness -/

/-- The executor run returns `.int 7`, and every successful executor run is
matched by the source contract: the refinement predicate is inhabited. -/
theorem executorRefines_witness :
    ExecutorRefines sevenCtx noExternOracle "seven" sevenFuel sevenState
        sevenProg [] ∧
      (match runProgram sevenCtx noExternOracle "seven" sevenFuel sevenState [] with
        | .ok (_, v) => v == .int 7
        | .error _ => false) = true := by
  have hrun :
      (match runProgram sevenCtx noExternOracle "seven" sevenFuel sevenState [] with
        | .ok (_, v) => v == .int 7
        | .error _ => false) = true := by
    simp only [sevenFuel, runProgram, seven_find]
    simp only [runDef, runFunctionWith, seven_open, seven_body]
    rw [machineAt_three_run]
    simp only [seven_runInstrs]
    cases h : finishReturn sevenFrame
        { obj := sevenSt1.obj, world := sevenSt1.world,
          globals := sevenSt1.globals, frames := sevenSt1.frames,
          strings := sevenSt1.strings, unit := sevenSt1.unit }
        (Flow.ret (some (.int 7))) with
    | error e =>
        have hfin := seven_finishReturn
        rw [h] at hfin
        cases hfin
    | ok p =>
        obtain ⟨st4, v⟩ := p
        have hfin := seven_finishReturn
        rw [h] at hfin
        simp only []
        exact hfin
  refine ⟨?_, hrun⟩
  intro st' v h
  have hv : v = .int 7 := by
    rw [h] at hrun
    cases v with
    | undef => cases hrun
    | ptr b o => cases hrun
    | int n =>
        change (n == 7) = true at hrun
        have hn : n = 7 := by simpa using hrun
        subst hn
        rfl
  rw [hv]
  refine ⟨⟨.int 7, sevenState.obj.mem⟩, ?_, ?_, rfl⟩
  · refine ⟨sevenFunc, by decide, ?_⟩
    exact seven_halts
  · refine ⟨sevenFunc, by decide, seven_halts, ?_, ?_, ?_⟩
    · intro v' m' h'
      have hout := seven_halts_ret_outcome h'
      injection hout with hv' hm'
      exact ⟨hv', hm'⟩
    · intro fl hfl
      have hout := seven_halts_ret_outcome hfl
      cases hout
    · intro hd
      obtain ⟨s', hs'⟩ := hd 0
      cases hs' with
      | step hstep _ =>
          have hout := seven_step_ret_outcome hstep
          cases hout

#print axioms ExecutorRefines
#print axioms executorRefines_witness

end Sealean.C.Source.Admission
