/-
The runtime state of the whole-program executor.

The typed IR names functions, globals, records and string literals by spelling
and index; this module fixes the link-time tables that turn those names into
addresses, the call frames that hold locals, and the heap the executor threads.

Addresses. An in-closure function's address is the pointer to the reserved
block `funcBlockBase + i`, where `i` is the function's position in the link
table; the block is never allocated, and an indirect call looks the pointer up
in the table rather than dereferencing it. A library function's designator is
the pointer to `libFuncBlockBase`; it is not in the table, so an indirect call
through it faults `invalidPointer` (an NSS plugin or `dlsym` result is the same
case). A library object such as `stderr` that no unit defines is the pointer to
`libObjectBlockBase`; it is likewise not dereferenceable. The errno cell is
R3's reserved block `2 ^ 20`, allocated with four writable bytes at state
initialisation.

Locals. Every call owns one frame block. A parameter or a declared local is a
byte range inside it, so taking a local's address is an ordinary pointer into a
live block. Scope entry saves the visible binding list and the bump cursor;
scope exit restores both, so sibling scopes share bytes and a local of a block
that has ended is unbound. A `goto` re-establishes the target label's lexical
scope depth, so jumping out of (or into) a block leaves the binding list
consistent.

Type information. The functions that walk the IR to size a frame are ordinary
structural recursions; the parameter `declSize` lets the expression side decide
an unspecified-length array's extent from its initialising literal without
making this module depend on the evaluator.
-/
import Sealean.C.Source.Admission.IR
import Sealean.C.Source.ExternStep

namespace Sealean.C.Source.Admission

open Sealean Sealean.C.Obj

/-! ## Reserved blocks -/

/-- The first block of the in-closure function address range. -/
def funcBlockBase : Block := 2 ^ 21

/-- The block standing for a library function designator. -/
def libFuncBlockBase : Block := 2 ^ 22

/-- The block standing for a library object the program does not define. -/
def libObjectBlockBase : Block := 2 ^ 23

/-- R3's errno cell block. -/
def errnoCellBlock : Block := Sealean.Extern.errnoBlock

/-- The errno cell's extent: one four-byte `int`. -/
def errnoCellBytes : Nat := 4

/-! ## Frames -/

/-- A local object in a call frame: its byte offset in the frame block and its
declared type. -/
structure LocalVal where
  off : Offset
  ty : CTy
deriving Repr, Inhabited

/-- One call frame. `locals` is innermost-first; `scopes` holds the binding
list and bump cursor saved at each open lexical scope; `cursor` is the next
free byte in the frame block; `variadic` holds the arguments past the declared
parameters. -/
structure Frame where
  /-- The definition's spelling, for diagnostics and recursion depth. -/
  func : String
  /-- The unit whose body is executing; static linkage resolves through it. -/
  unit : String
  /-- The frame block. -/
  block : Block
  /-- Where the return value is materialised. -/
  retSlot : Offset
  /-- The declared return type. -/
  retTy : CTy
  /-- Visible local bindings, innermost first. -/
  locals : List (String × LocalVal) := []
  /-- Arguments past the declared parameter list. -/
  variadic : List Val := []
  /-- Saved `(locals, cursor)` pairs, one per open scope. -/
  scopes : List (List (String × LocalVal) × Offset) := []
  /-- The next free byte. -/
  cursor : Offset := 0
deriving Repr

namespace Frame

/-- A visible local by name, innermost binding first. -/
def local? (f : Frame) (name : String) : Option LocalVal :=
  (f.locals.find? (fun p => p.1 = name)).map (fun p => p.2)

end Frame

/-! ## Link-time objects -/

/-- A project function definition and its address. -/
structure FuncRef where
  name : String
  unit : String
  ret : CTy
  params : List (String × CTy)
  variadic : Bool
  body : TStmt
  static : Bool
  /-- The designator's value. -/
  addr : Val

/-- An allocated file-scope object. -/
structure Global where
  name : String
  unit : String
  ty : CTy
  static : Bool
  block : Block
  off : Offset := 0
deriving Repr

/-- A file-scope object as the unit declares it, before allocation. -/
structure GlobalDecl where
  name : String
  unit : String
  ty : CTy
  static : Bool
  init : Option TInit

/-- One packed member of a record, with its bitfield geometry. -/
structure FieldSlot where
  offset : Nat
  ty : CTy
  bitOffset : Option Nat
  bitWidth : Option Nat
deriving Repr

/-! ## Program tables -/

/-- The link-time tables of the admitted program: its units, the function
address table, the file-scope object declarations, the enum constants and the
record definitions. -/
structure ExecCtx where
  units : List TypedUnit
  funcTable : List FuncRef
  globalDecls : List GlobalDecl
  /-- `(unit, spelling, value)`. -/
  enums : List (String × String × Int)
  /-- `(unit, definition)`. -/
  records : List (String × TRecord)

namespace ExecCtx

/-- The visible definition of a function: a `static` definition in the same
unit, else the first non-`static` definition. -/
def funcOf? (c : ExecCtx) (unit name : String) : Option FuncRef :=
  match c.funcTable.find? (fun f => f.name = name && f.unit = unit) with
  | some f => some f
  | none => c.funcTable.find? (fun f => f.name = name && !f.static)

/-- The function an address designates, when it is in the link table. -/
def funcAt? (c : ExecCtx) (v : Val) : Option FuncRef :=
  match v with
  | .ptr b o =>
      if o = 0 && funcBlockBase ≤ b then
        c.funcTable[b - funcBlockBase]?
      else none
  | _ => none

/-- An enumerator's value, preferring the current unit's definition. -/
def enumValue? (c : ExecCtx) (unit : Option String) (name : String) : Option Int :=
  let any : Option Int :=
    (c.enums.find? (fun e => e.2.1 = name)).map (fun e => e.2.2)
  match unit with
  | some u =>
      match c.enums.find? (fun e => e.1 = u && e.2.1 = name) with
      | some e => some e.2.2
      | none => any
  | none => any

/-- A unit's interned string bytes. -/
def stringBytes? (c : ExecCtx) (unit : Option String) (idx : Nat) : Option (List Nat) :=
  match unit with
  | none => none
  | some u =>
      match c.units.find? (fun x => x.unit = u) with
      | some x => x.strings[idx]?
      | none => none

/-- A record definition's packed members. -/
def fieldsOfRecord (r : TRecord) : List FieldSlot :=
  r.fields.map (fun f =>
    { offset := f.offset, ty := f.ty, bitOffset := f.bitOffset, bitWidth := f.bitWidth })

/-- A pinned record table's packed members. -/
def fieldsOfInfo (r : RecordInfo) : List FieldSlot :=
  r.fields.map (fun f =>
    { offset := f.offset, ty := CTy.ofOTy f.ty,
      bitOffset := f.bitOffset, bitWidth := f.bitWidth })

/-- A record by tag with no unit preference: any unit's definition, then the
pinned project and system-header tables. -/
def fieldsOfAny? (c : ExecCtx) (tag : String) : Option (List FieldSlot) :=
  match c.records.find? (fun p => p.2.name = tag) with
  | some p => some (fieldsOfRecord p.2)
  | none => (recordInfoOf? tag).map fieldsOfInfo

/-- A record's packed members, preferring the current unit's definition and
falling back to any definition or the pinned tables. -/
def fieldsOf? (c : ExecCtx) (unit : Option String) (tag : String) : Option (List FieldSlot) :=
  match unit with
  | some u =>
      match c.records.find? (fun p => p.1 = u && p.2.name = tag) with
      | some p => some (fieldsOfRecord p.2)
      | none => fieldsOfAny? c tag
  | none => fieldsOfAny? c tag

/-- The extent an initialised object needs: an unspecified-length `char` array
takes the length of its initialising literal plus its terminator. -/
def initExtent (c : ExecCtx) (unit : Option String) (ty : CTy)
    (init : Option TInit) : Nat :=
  match init with
  | some (.expr (.strLit idx _)) =>
      match ty, c.stringBytes? unit idx with
      | .array .i8 0, some bytes => bytes.length + 1
      | _, _ => ty.sizeOf
  | _ => ty.sizeOf

end ExecCtx

/-- The in-closure functions of the units, with their addresses. -/
def funcRefsOf (units : List TypedUnit) : List FuncRef :=
  (units.foldl (fun (acc : Nat × List FuncRef) (u : TypedUnit) =>
      u.funcs.foldl (fun (p : Nat × List FuncRef) (f : TFunc) =>
          (p.1 + 1,
           p.2 ++ [({ name := f.name, unit := u.unit, ret := f.ret,
                      params := f.params, variadic := f.variadic, body := f.body,
                      static := f.static,
                      addr := .ptr (funcBlockBase + p.1) 0 } : FuncRef)]))
        (acc.1, acc.2)) (0, [])).2

/-- Every unit's enumerators, in unit and declaration order. -/
def enumPairsOf (units : List TypedUnit) : List (String × String × Int) :=
  units.flatMap (fun u =>
    u.enums.flatMap (fun e => e.constants.map (fun p => (u.unit, p.1, p.2))))

/-- The link-time tables of a set of units. -/
def ExecCtx.ofUnits (units : List TypedUnit) : ExecCtx :=
  { units := units
    funcTable := funcRefsOf units
    globalDecls :=
      units.flatMap (fun u =>
        u.globals.map (fun g =>
          { name := g.name, unit := u.unit, ty := g.ty, static := g.static,
            init := g.init }))
    enums := enumPairsOf units
    records := units.flatMap (fun u => u.records.map (fun r => (u.unit, r))) }

/-! ## Runtime state -/

/-- The executor's state: the heap and its effective-type annotation, the
process world the extern oracle reads, the allocated globals, the call frames,
the interned string blocks and the unit whose code is running. -/
structure WState where
  obj : ObjMem
  world : Sealean.Extern.World
  globals : List Global
  frames : List Frame
  /-- Interned string contents and the block holding them, in first-occurrence
  order. -/
  strings : List (List Nat × Block)
  /-- The unit whose code is running, for static linkage and the string pool. -/
  unit : Option String

namespace WState

/-- Replace the heap, keeping the process world's heap half in step. -/
def setObj (st : WState) (obj : ObjMem) : WState :=
  { st with obj, world := { st.world with mem := obj.mem } }

/-- The innermost frame. -/
def top? (st : WState) : Option Frame := st.frames.head?

/-- Replace the innermost frame. -/
def setTop (st : WState) (f : Frame) : WState :=
  match st.frames with
  | [] => st
  | _ :: rest => { st with frames := f :: rest }

/-- The unit whose code is running: the innermost frame's, else the state's. -/
def currentUnit (st : WState) : Option String :=
  match st.frames with
  | f :: _ => some f.unit
  | [] => st.unit

/-- A file-scope object visible from `unit`: a `static` definition in that
unit, else the first non-`static` definition. -/
def globalOf? (st : WState) (unit name : String) : Option Global :=
  match st.globals.find? (fun g => g.name = name && g.unit = unit) with
  | some g => some g
  | none => st.globals.find? (fun g => g.name = name && !g.static)

/-- The interned block holding a literal's bytes. -/
def stringBlock? (st : WState) (bytes : List Nat) : Option Block :=
  (st.strings.find? (fun p => p.1 = bytes)).map (fun p => p.2)

end WState

/-! ## Call dispatch -/

/-- A call's callee as the expression side classifies it: a designator's
spelling (with a flag for a library signature) or the value of a
function-pointer expression. -/
inductive Callee where
  | direct (name : String) (lib : Bool)
  | indirect (v : Val)
deriving Repr

/-- How a piece of code left the current function: normally, or by a `return`
carrying the expression's value (`none` for `return;`). -/
inductive Flow where
  | normal
  | ret (v : Option Val)
deriving Repr

/-- An evaluation result: the threaded state, the flow, and the value when the
flow is normal. A `ret` short-circuits the rest of the expression or statement
list it appears in, which is what a `return` inside a GNU statement expression
must do. -/
abbrev EvalM (α : Type) := WState → Except Fault (WState × Flow × Option α)

namespace EvalM

/-- A completed computation with a value. -/
def pure (a : α) : EvalM α := fun st => .ok (st, .normal, some a)

/-- Sequence two computations, dropping the second once a `return` has
happened. -/
def bind (f : EvalM α) (g : α → EvalM β) : EvalM β := fun st =>
  match f st with
  | .error e => .error e
  | .ok (st', fl, none) => .ok (st', fl, none)
  | .ok (st', .normal, some a) => g a st'
  | .ok (st', .ret v, some _) => .ok (st', .ret v, none)

/-- A fault. -/
def fail (e : Fault) : EvalM α := fun _ => .error e

/-- Lift a plain state-and-value result. -/
def lift (r : Except Fault (WState × α)) : EvalM α := fun _ =>
  match r with
  | .error e => .error e
  | .ok (st, a) => .ok (st, .normal, some a)

/-- The current state. -/
def get : EvalM WState := fun st => .ok (st, .normal, some st)

/-- Replace the state. -/
def set (st : WState) : EvalM Unit := fun _ => .ok (st, .normal, some ())

/-- Update the state. -/
def modify (f : WState → WState) : EvalM Unit := fun st => .ok (f st, .normal, some ())

/-- Leave the current function with an optional value. -/
def ret {α : Type} (v : Option Val) : EvalM α := fun st => .ok (st, .ret v, none)

/-- Leave the current function from a computation that has already produced a
new state. -/
def abort (st : WState) (v : Option Val) : EvalM α := fun _ => .ok (st, .ret v, none)

end EvalM

instance : Monad EvalM where
  pure := EvalM.pure
  bind := EvalM.bind

/-- The two operations expression evaluation needs from the statement side: a
call, and the execution of a GNU statement expression's statement list whose
last expression statement's value is returned. -/
structure Hooks where
  call : Nat → Callee → List Val → CTy → EvalM Val
  block : Nat → List TStmt → EvalM (Option Val)

/-! ## Frame sizing -/

/-- Align a value up to a power-of-two-ish alignment; zero leaves it alone. -/
def alignTo (n a : Nat) : Nat := alignUp n (max 1 a)

/-- The bytes a declaration list's slots need, aligned in declaration order. -/
def declBytesWith (extent : CTy → Option TInit → Nat)
    (ds : List (String × CTy × Option TInit)) : Nat :=
  ds.foldl (fun (acc : Nat) (d : String × CTy × Option TInit) =>
      alignTo acc d.2.1.alignOf + extent d.2.1 d.2.2) 0

mutual

/-- The additional frame bytes a statement's declarations need, given the
initialised extent of a declaration. -/
def stmtNeedWith (extent : CTy → Option TInit → Nat) : TStmt → Nat
  | .block ss => blockNeedWith extent ss
  | .decl ds => declBytesWith extent ds
  | .expr e => exprNeedWith extent e
  | .null => 0
  | .ifThen c t e =>
      max (exprNeedWith extent c)
        (max (stmtNeedWith extent t)
          (match e with
           | some s => stmtNeedWith extent s
           | none => 0))
  | .switch c b => max (exprNeedWith extent c) (stmtNeedWith extent b)
  | .while c b => max (exprNeedWith extent c) (stmtNeedWith extent b)
  | .doWhile b c => max (stmtNeedWith extent b) (exprNeedWith extent c)
  | .forLoop init cond post b =>
      let i := match init with
        | some s => stmtNeedWith extent s
        | none => 0
      i + max (match cond with
               | some e => exprNeedWith extent e
               | none => 0)
            (max (stmtNeedWith extent b)
              (match post with
               | some e => exprNeedWith extent e
               | none => 0))
  | .label _ b => stmtNeedWith extent b
  | .case _ b => stmtNeedWith extent b
  | .default b => stmtNeedWith extent b
  | .goto _ => 0
  | .continue => 0
  | .break => 0
  | .return e =>
      match e with
      | some e => exprNeedWith extent e
      | none => 0

/-- The additional frame bytes a statement list needs: a declaration's bytes
stay live for the rest of its block, and a nested statement's need starts at
the cursor it finds. -/
def blockNeedWith (extent : CTy → Option TInit → Nat) : List TStmt → Nat
  | [] => 0
  | .decl ds :: rest =>
      let d := declBytesWith extent ds
      max d (d + blockNeedWith extent rest)
  | s :: rest =>
      max (stmtNeedWith extent s) (blockNeedWith extent rest)

/-- The additional frame bytes an expression's statement expressions need. -/
def exprNeedWith (extent : CTy → Option TInit → Nat) : TExpr → Nat
  | .ident _ _ _ => 0
  | .intConst _ _ => 0
  | .strLit _ _ => 0
  | .generic e _ => exprNeedWith extent e
  | .subscript b i _ => max (exprNeedWith extent b) (exprNeedWith extent i)
  | .call callee args _ _ =>
      max (exprNeedWith extent callee) (argsNeedWith extent args)
  | .member b _ _ _ _ _ _ => exprNeedWith extent b
  | .memberPtr b _ _ _ _ _ _ => exprNeedWith extent b
  | .postIncr e _ => exprNeedWith extent e
  | .postDecr e _ => exprNeedWith extent e
  | .compound _ inits => initsNeedWith extent inits
  | .unary _ e _ => exprNeedWith extent e
  | .sizeofType _ => 0
  | .sizeofExpr _ _ => 0
  | .cast _ e => exprNeedWith extent e
  | .binary _ a b _ => max (exprNeedWith extent a) (exprNeedWith extent b)
  | .cond c a b _ =>
      max (exprNeedWith extent c) (max (exprNeedWith extent a) (exprNeedWith extent b))
  | .condGNU c b _ => max (exprNeedWith extent c) (exprNeedWith extent b)
  | .assign _ l r _ => max (exprNeedWith extent l) (exprNeedWith extent r)
  | .comma a b _ => max (exprNeedWith extent a) (exprNeedWith extent b)
  | .stmtExpr body _ _ => blockNeedWith extent body

/-- The largest of a call's argument expressions. -/
def argsNeedWith (extent : CTy → Option TInit → Nat) : List TExpr → Nat
  | [] => 0
  | a :: rest => max (exprNeedWith extent a) (argsNeedWith extent rest)

/-- The largest of an initializer list's expression needs. -/
def initsNeedWith (extent : CTy → Option TInit → Nat) : List TInit → Nat
  | [] => 0
  | .expr e :: rest => max (exprNeedWith extent e) (initsNeedWith extent rest)
  | .list items :: rest => max (initsNeedWith extent items) (initsNeedWith extent rest)

end

/-- The extra frame bytes a statement needs, with an object's extent its packed
size. -/
def stmtNeed (s : TStmt) : Nat := stmtNeedWith (fun ty _ => ty.sizeOf) s

end Sealean.C.Source.Admission
