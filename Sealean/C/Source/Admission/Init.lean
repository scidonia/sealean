/-
Link-time initialisation for the whole-program executor.

Initialisation runs in three passes so that an address-valued initialiser can
name any file-scope object: the errno cell is reserved and zeroed, every
distinct string literal is interned into one static block (identical contents
across units share it), every global is allocated and zero-filled, and only
then are the initialisers run in declaration order. Zero filling is C's static
storage rule: a member an initialiser does not mention reads as zero rather
than faulting.

The initialiser runs under `initHooks`, which faults a call or a statement
expression: a static initialiser is a constant expression, and the admitted
surface has neither. String literal initialisation copies the interned bytes
into the object, including the terminator, so `char x[] = "abc"` allocates and
fills its inferred extent.

The result carries the number of allocated globals and the number of interned
string blocks, which is the deterministic count the admission gate prints.
-/
import Sealean.C.Source.Admission.Exec

namespace Sealean.C.Source.Admission

open Sealean Sealean.C.Obj

/-- The outcome of link-time initialisation: the state, and the deterministic
counts of allocated globals and interned string blocks. -/
structure InitResult where
  state : WState
  globals : Nat
  strings : Nat

/-- An initializer that needs a call or a statement expression is outside the
constant-expression surface and faults. -/
def initHooks : Hooks :=
  { call := fun _ _ _ _ => EvalM.fail .undefinedValue
    block := fun _ _ => EvalM.fail .undefinedValue }

/-- The fuel one initialiser gets. It is far beyond any admitted initialiser's
node count, and exhaustion is the named fault. -/
def initFuel : Nat := 4096

/-- Allocate a fresh block. -/
def allocBlock (st : WState) (n : Nat) : WState × Block :=
  let r := Mem.alloc st.obj.mem (max 1 n)
  (st.setObj { st.obj with mem := r.1 }, r.2)

/-- The empty state with R3's errno cell reserved, allocated and zeroed. -/
def errnoState : Except Fault WState :=
  let mem0 : Mem := { Mem.empty with next := errnoCellBlock }
  let r := mem0.alloc errnoCellBytes
  if r.2 = errnoCellBlock then
    let st : WState :=
      { obj := { mem := r.1, eff := fun _ _ => none }
        world := Sealean.Extern.World.heapOnly r.1
        globals := []
        frames := []
        strings := []
        unit := none }
    match writeErrno st.obj none with
    | .error e => .error e
    | .ok obj => .ok (st.setObj obj)
  else .error .invalidPointer

/-- Intern one literal: identical contents share one block, and a new block
holds the bytes and their terminator. -/
def internString (st : WState) (bytes : List Nat) : Except Fault (WState × Block) :=
  match st.stringBlock? bytes with
  | some b => .ok (st, b)
  | none =>
      let cells := bytes.map (fun x => MemVal.byte (UInt8.ofNat x)) ++ [MemVal.byte 0]
      let (st1, b) := allocBlock st cells.length
      match storeBytes st1.obj { block := b, off := 0 } cells with
      | .error e => .error e
      | .ok obj =>
          .ok ({ (st1.setObj obj) with strings := st1.strings ++ [(bytes, b)] }, b)

/-- Intern one unit's literals. -/
def internUnitStrings (st : WState) : List (List Nat) → Except Fault WState
  | [] => .ok st
  | bytes :: rest =>
      match internString st bytes with
      | .error e => .error e
      | .ok (st', _) => internUnitStrings st' rest

/-- Intern every unit's literals in first-occurrence order. -/
def internUnits (st : WState) : List TypedUnit → Except Fault WState
  | [] => .ok st
  | u :: rest =>
      match internUnitStrings st u.strings with
      | .error e => .error e
      | .ok st' => internUnits st' rest

/-- Allocate and zero-fill every declared global, keeping the declaration with
its object for the initialiser pass. -/
def allocateGlobals (ctx : ExecCtx) (st : WState) : List GlobalDecl →
    Except Fault (WState × List (GlobalDecl × Global))
  | [] => .ok (st, [])
  | d :: rest =>
      let extent := ctx.initExtent (some d.unit) d.ty d.init
      let (st1, b) := allocBlock st extent
      match zeroRefObj st1.obj { block := b, off := 0 } extent with
      | .error e => .error e
      | .ok obj =>
          let g : Global :=
            { name := d.name, unit := d.unit, ty := d.ty, static := d.static,
              block := b, off := 0 }
          let st2 := { (st1.setObj obj) with globals := st1.globals ++ [g] }
          match allocateGlobals ctx st2 rest with
          | .error e => .error e
          | .ok (st3, pairs) => .ok (st3, (d, g) :: pairs)

/-- Run each global's initialiser in declaration order. -/
def runInitialisers (ctx : ExecCtx) (st : WState) :
    List (GlobalDecl × Global) → Except Fault WState
  | [] => .ok st
  | (d, g) :: rest =>
      match d.init with
      | none => runInitialisers ctx st rest
      | some i =>
          match initInto ctx initHooks initFuel { block := g.block, off := g.off }
              d.ty i { st with unit := some d.unit } with
          | .error e => .error e
          | .ok (st1, .normal, _) => runInitialisers ctx st1 rest
          | .ok (_, _, _) => .error .undefinedValue

/-- Initialise a program made of the given units and global declarations. -/
def initializeWith (ctx : ExecCtx) (units : List TypedUnit)
    (decls : List GlobalDecl) : Except Fault InitResult := do
  let st0 ← errnoState
  let st1 ← internUnits st0 units
  let nstrings := st1.strings.length
  let (st2, pairs) ← allocateGlobals ctx st1 decls
  let st3 ← runInitialisers ctx st2 pairs
  .ok { state := { st3 with unit := none }, globals := pairs.length, strings := nstrings }

/-- Initialise every unit of the program. -/
def initializeProgram (ctx : ExecCtx) : Except Fault InitResult :=
  initializeWith ctx ctx.units ctx.globalDecls

/-- Initialise one unit: its literals and its file-scope objects. -/
def initializeUnit (ctx : ExecCtx) (unit : String) : Except Fault InitResult :=
  initializeWith ctx (ctx.units.filter (fun u => u.unit = unit))
    (ctx.globalDecls.filter (fun d => d.unit = unit))

end Sealean.C.Source.Admission
