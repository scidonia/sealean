/-
Link-time initialisation for the whole-program executor.

Initialisation runs in three passes so that an address-valued initialiser can
name any file-scope object: the errno cell is reserved and zeroed, every distinct string literal is interned into one static block (identical contents
across units share it), every global is allocated and zero-initialised by its
type, and only then are the initialisers run in declaration order. Typed zero
filling is C's static storage rule: pointer leaves hold null-pointer fragments,
byte leaves read as zero, and a member an initialiser does not mention reads as
zero rather than faulting.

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

open Sealean Sealean.C.Obj Sealean.Extern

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

/-- A typed zero-initialisation witness for an object at `(b, o)`: integer and
enum leaves hold zero bytes, pointer leaves hold the eight null-pointer
fragments, arrays and records recurse into their elements and fields, and
non-object zero-extent types are held unchanged by the initialiser. -/
inductive ZeroObjectAt (ctx : ExecCtx) (unit : Option String) (m : Mem) :
    Block → Offset → CTy → Prop
  | nonObjectVoid {b o} : ZeroObjectAt ctx unit m b o .void
  | nonObjectOpaque {b o n} : ZeroObjectAt ctx unit m b o (.opaque n)
  | nonObjectFunc {b o r ps v} :
      ZeroObjectAt ctx unit m b o (.func r ps v)
  | ptr {b o t} : memPtrAt m b o .null → ZeroObjectAt ctx unit m b o (.ptr t)
  | integer {b o t} : t.isInteger = true →
      memBytesEq m b o (List.replicate t.sizeOf 0) → ZeroObjectAt ctx unit m b o t
  | enum {b o n base} : ZeroObjectAt ctx unit m b o base →
      ZeroObjectAt ctx unit m b o (.enum n base)
  | array {b o t n} : (∀ i, i < n → ZeroObjectAt ctx unit m b (o + i * t.sizeOf) t) →
      ZeroObjectAt ctx unit m b o (.array t n)
  | record {b o tag size align} :
      (∀ fs, ctx.fieldsOf? unit tag = some fs → ∀ f ∈ fs,
        f.bitWidth.isSome = true →
          memBytesEq m b (o + f.offset) (List.replicate f.ty.sizeOf 0)) →
      (∀ fs, ctx.fieldsOf? unit tag = some fs → ∀ f ∈ fs,
        f.bitWidth.isNone = true →
          ZeroObjectAt ctx unit m b (o + f.offset) f.ty) →
      (ctx.fieldsOf? unit tag = none →
          memBytesEq m b o (List.replicate size 0)) →
      ZeroObjectAt ctx unit m b o (.record tag size align)

/-- Store `n` zero bytes at `(b, o)` in an object memory. The byte-range
zeroing shared by integer/enum leaves and bitfield storage ranges; a successful
store leaves `memBytesEq` at `(b, o)` for `List.replicate n 0`. -/
def zeroBytesAt (obj : ObjMem) (b : Block) (o : Offset) (n : Nat) :
    Except Fault ObjMem :=
  storeBytes obj { block := b, off := o } (List.replicate n (.byte 0))

/-- Zero-initialise an object of type `ty` at `(b, o)` by type: a pointer leaf
is stored as the null pointer's fragments, integer and enum leaves as zero
bytes, and arrays and records recurse into their elements and fields. -/
def zeroObjectWith (ctx : ExecCtx) (unit : Option String) :
    Nat → ObjMem → Block → Offset → CTy → Except Fault ObjMem
  | 0, _, _, _, _ => .error .undefinedValue
  | fuel + 1, obj, b, o, ty =>
      match ty with
      | .ptr _ =>
          match obj.mem.store .ptr b o .null with
          | .error e => .error e
          | .ok mem' => .ok { obj with mem := mem' }
      | .enum _ base => zeroObjectWith ctx unit fuel obj b o base
      | .array t n =>
          (List.range n).foldlM (fun acc i =>
            zeroObjectWith ctx unit fuel acc b (o + i * t.sizeOf) t) obj
      | .record tag size _ =>
          match ctx.fieldsOf? unit tag with
          | some fs =>
              match zeroBytesAt obj b o size with
              | .error e => .error e
              | .ok obj0 =>
                  fs.foldlM (fun acc f =>
                    match f.bitWidth with
                    | some _ => zeroBytesAt acc b (o + f.offset) f.ty.sizeOf
                    | none =>
                        zeroObjectWith ctx unit fuel acc b (o + f.offset) f.ty) obj0
          | none => zeroBytesAt obj b o size
      | t =>
          if t.isInteger then zeroBytesAt obj b o t.sizeOf else .ok obj

/-- Allocate and zero-fill every declared global, keeping the declaration with
its object for the initialiser pass. Each object is zero-initialised by its
type so pointer-valued leaves hold null-pointer fragments rather than raw zero
bytes; typed zeroing precedes the initialiser pass, so a `none` initialiser
retains it. -/
def allocateGlobals (ctx : ExecCtx) (st : WState) : List GlobalDecl →
    Except Fault (WState × List (GlobalDecl × Global))
  | [] => .ok (st, [])
  | d :: rest =>
      let extent := ctx.initExtent (some d.unit) d.ty d.init
      let (st1, b) := allocBlock st extent
      match zeroObjectWith ctx (some d.unit) (d.ty.sizeOf + 1)
          st1.obj b 0 d.ty with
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
