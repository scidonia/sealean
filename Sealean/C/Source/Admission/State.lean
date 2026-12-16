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
  | some (.list items) =>
      match ty with
      | .array elem 0 => max 1 (items.length * elem.sizeOf)
      | _ => ty.sizeOf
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

mutual

/-- The syntax weight of a statement: one plus the weight of its subterms. -/
def stmtWeight : TStmt → Nat
  | .block ss => 1 + blockWeight ss
  | .decl ds => 1 + declWeight ds
  | .expr e => 1 + exprWeight e
  | .null => 1
  | .ifThen c t e =>
      1 + exprWeight c + stmtWeight t + (match e with | none => 0 | some s => stmtWeight s)
  | .switch c b => 1 + exprWeight c + stmtWeight b
  | .while c b => 1 + exprWeight c + stmtWeight b
  | .doWhile b c => 1 + stmtWeight b + exprWeight c
  | .forLoop i c p b =>
      1 + (match i with | none => 0 | some s => stmtWeight s) +
        (match c with | none => 0 | some e => exprWeight e) +
        (match p with | none => 0 | some e => exprWeight e) + stmtWeight b
  | .label _ b => 1 + stmtWeight b
  | .case _ b => 1 + stmtWeight b
  | .default b => 1 + stmtWeight b
  | .goto _ => 1
  | .continue => 1
  | .break => 1
  | .return e => 1 + (match e with | none => 0 | some e => exprWeight e)

/-- The syntax weight of a statement list. -/
def blockWeight : List TStmt → Nat
  | [] => 0
  | s :: rest => stmtWeight s + blockWeight rest

/-- The syntax weight of an expression list. -/
def exprListWeight : List TExpr → Nat
  | [] => 0
  | e :: rest => exprWeight e + exprListWeight rest

/-- The syntax weight of an expression. -/
def exprWeight : TExpr → Nat
  | .ident _ _ _ => 1
  | .intConst _ _ => 1
  | .strLit _ _ => 1
  | .generic e _ => 1 + exprWeight e
  | .subscript b i _ => 1 + exprWeight b + exprWeight i
  | .call c as _ _ => 1 + exprWeight c + exprListWeight as
  | .member b _ _ _ _ _ _ => 1 + exprWeight b
  | .memberPtr b _ _ _ _ _ _ => 1 + exprWeight b
  | .postIncr e _ => 1 + exprWeight e
  | .postDecr e _ => 1 + exprWeight e
  | .compound _ is => 1 + initListWeight is
  | .unary _ e _ => 1 + exprWeight e
  | .sizeofType _ => 1
  | .sizeofExpr e _ => 1 + exprWeight e
  | .cast _ e => 1 + exprWeight e
  | .binary _ a b _ => 1 + exprWeight a + exprWeight b
  | .cond c a b _ => 1 + exprWeight c + exprWeight a + exprWeight b
  | .condGNU c b _ => 1 + exprWeight c + exprWeight b
  | .assign _ l r _ => 1 + exprWeight l + exprWeight r
  | .comma a b _ => 1 + exprWeight a + exprWeight b
  | .stmtExpr body v _ =>
      1 + blockWeight body + (match v with | none => 0 | some e => exprWeight e)

/-- The syntax weight of an initializer list. -/
def initListWeight : List TInit → Nat
  | [] => 0
  | i :: rest => initWeight i + initListWeight rest

/-- The syntax weight of an initializer. -/
def initWeight : TInit → Nat
  | .expr e => 1 + exprWeight e
  | .list items => 1 + initListWeight items

/-- The syntax weight of a declaration list and its initializers. -/
def declWeight : List (String × CTy × Option TInit) → Nat
  | [] => 0
  | (_, _, init) :: rest =>
      1 + (match init with | none => 0 | some i => initWeight i) + declWeight rest

end

/-- A layout result: the highest frame offset any placement reaches from a
starting cursor, and the cursor when the construct completes. -/
structure FrameLayout where
  maxEnd : Nat
  cursor : Nat
deriving Repr

/-- A layout that places nothing, starting and ending at `c`. -/
def FrameLayout.at (c : Nat) : FrameLayout := { maxEnd := c, cursor := c }

mutual

/-- Lay out a declaration list from a cursor, aligning each object exactly as
the `.decl` instruction does and then laying out its initializer expressions at
the outgoing cursor. The fuel is the syntax size of the enclosing construct, so
every recursive step has fuel left. -/
def declLayoutWith (extent : CTy → Option TInit → Nat) (fuel c : Nat)
    (ds : List (String × CTy × Option TInit)) : FrameLayout :=
  match fuel with
  | 0 => .at c
  | fuel + 1 =>
    match ds with
    | [] => .at c
    | (_, ty, init) :: rest =>
        let off := alignTo c ty.alignOf
        let endOff := off + extent ty init
        let initMax := match init with
          | none => c
          | some i => initLayoutWith extent fuel endOff i
        let r := declLayoutWith extent fuel endOff rest
        { maxEnd := max (max endOff initMax) r.maxEnd, cursor := r.cursor }

/-- Lay out a statement list sequentially from a cursor. -/
def blockLayoutWith (extent : CTy → Option TInit → Nat) (fuel c : Nat)
    (ss : List TStmt) : FrameLayout :=
  match fuel with
  | 0 => .at c
  | fuel + 1 =>
    match ss with
    | [] => .at c
    | s :: rest =>
        let h := stmtLayoutWith extent fuel c s
        let t := blockLayoutWith extent fuel h.cursor rest
        { maxEnd := max h.maxEnd t.maxEnd, cursor := t.cursor }

/-- Lay out one statement from a cursor, following the cursor through scope
entry and exit and over the alignment padding of each placement. -/
def stmtLayoutWith (extent : CTy → Option TInit → Nat) (fuel c : Nat)
    (s : TStmt) : FrameLayout :=
  match fuel with
  | 0 => .at c
  | fuel + 1 =>
    match s with
    | .block ss =>
        let b := blockLayoutWith extent fuel c ss
        { maxEnd := max c b.maxEnd, cursor := c }
    | .decl ds => declLayoutWith extent fuel c ds
    | .expr e =>
        { maxEnd := max c (exprLayoutWith extent fuel c e), cursor := c }
    | .null => .at c
    | .ifThen cond t el =>
        let m0 := exprLayoutWith extent fuel c cond
        let ht := stmtLayoutWith extent fuel c t
        let he := match el with
          | none => FrameLayout.at c
          | some e => stmtLayoutWith extent fuel c e
        { maxEnd := max c (max m0 (max ht.maxEnd he.maxEnd)),
          cursor := max ht.cursor he.cursor }
    | .switch cond body =>
        let m0 := exprLayoutWith extent fuel c cond
        let hb := stmtLayoutWith extent fuel c body
        { maxEnd := max c (max m0 hb.maxEnd), cursor := hb.cursor }
    | .while cond body =>
        let m0 := exprLayoutWith extent fuel c cond
        let hb := stmtLayoutWith extent fuel c body
        { maxEnd := max c (max m0 hb.maxEnd), cursor := hb.cursor }
    | .doWhile body cond =>
        let hb := stmtLayoutWith extent fuel c body
        let m0 := exprLayoutWith extent fuel hb.cursor cond
        { maxEnd := max hb.maxEnd (max hb.cursor m0), cursor := hb.cursor }
    | .forLoop init cond post body =>
        let hi := match init with
          | none => FrameLayout.at c
          | some s => stmtLayoutWith extent fuel c s
        let c1 := hi.cursor
        let m0 := match cond with
          | none => c1
          | some e => exprLayoutWith extent fuel c1 e
        let hb := stmtLayoutWith extent fuel c1 body
        let m1 := match post with
          | none => hb.cursor
          | some e => exprLayoutWith extent fuel hb.cursor e
        { maxEnd := max hi.maxEnd (max m0 (max hb.maxEnd m1)), cursor := c }
    | .label _ b => stmtLayoutWith extent fuel c b
    | .case _ b => stmtLayoutWith extent fuel c b
    | .default b => stmtLayoutWith extent fuel c b
    | .goto _ => .at c
    | .continue => .at c
    | .break => .at c
    | .return e =>
        match e with
        | none => .at c
        | some e =>
            { maxEnd := max c (exprLayoutWith extent fuel c e), cursor := c }

/-- Lay out an expression's statement expressions from a cursor. Expressions do
not move the frame cursor. -/
def exprLayoutWith (extent : CTy → Option TInit → Nat) (fuel c : Nat)
    (e : TExpr) : Nat :=
  match fuel with
  | 0 => c
  | fuel + 1 =>
    match e with
    | .ident _ _ _ => c
    | .intConst _ _ => c
    | .strLit _ _ => c
    | .generic e _ => exprLayoutWith extent fuel c e
    | .subscript b i _ =>
        max (exprLayoutWith extent fuel c b) (exprLayoutWith extent fuel c i)
    | .call callee args _ _ =>
        max (exprLayoutWith extent fuel c callee)
          (argsLayoutWith extent fuel c args)
    | .member b _ _ _ _ _ _ => exprLayoutWith extent fuel c b
    | .memberPtr b _ _ _ _ _ _ => exprLayoutWith extent fuel c b
    | .postIncr e _ => exprLayoutWith extent fuel c e
    | .postDecr e _ => exprLayoutWith extent fuel c e
    | .compound _ inits => initsLayoutWith extent fuel c inits
    | .unary _ e _ => exprLayoutWith extent fuel c e
    | .sizeofType _ => c
    | .sizeofExpr _ _ => c
    | .cast _ e => exprLayoutWith extent fuel c e
    | .binary _ a b _ =>
        max (exprLayoutWith extent fuel c a) (exprLayoutWith extent fuel c b)
    | .cond cond a b _ =>
        max (exprLayoutWith extent fuel c cond)
          (max (exprLayoutWith extent fuel c a) (exprLayoutWith extent fuel c b))
    | .condGNU cond b _ =>
        max (exprLayoutWith extent fuel c cond) (exprLayoutWith extent fuel c b)
    | .assign _ l r _ =>
        max (exprLayoutWith extent fuel c l) (exprLayoutWith extent fuel c r)
    | .comma a b _ =>
        max (exprLayoutWith extent fuel c a) (exprLayoutWith extent fuel c b)
    | .stmtExpr body _ _ => (blockLayoutWith extent fuel c body).maxEnd

/-- The largest of a call's argument layouts from a cursor. -/
def argsLayoutWith (extent : CTy → Option TInit → Nat) (fuel c : Nat)
    (args : List TExpr) : Nat :=
  match fuel with
  | 0 => c
  | fuel + 1 =>
    match args with
    | [] => c
    | a :: rest =>
        max (exprLayoutWith extent fuel c a)
          (argsLayoutWith extent fuel c rest)

/-- The largest layout of an initializer's expressions from a cursor. -/
def initLayoutWith (extent : CTy → Option TInit → Nat) (fuel c : Nat)
    (i : TInit) : Nat :=
  match fuel with
  | 0 => c
  | fuel + 1 =>
    match i with
    | .expr e => exprLayoutWith extent fuel c e
    | .list items => initsLayoutWith extent fuel c items

/-- The largest of an initializer list's item layouts from a cursor. -/
def initsLayoutWith (extent : CTy → Option TInit → Nat) (fuel c : Nat)
    (items : List TInit) : Nat :=
  match fuel with
  | 0 => c
  | fuel + 1 =>
    match items with
    | [] => c
    | i :: rest =>
        max (initLayoutWith extent fuel c i)
          (initsLayoutWith extent fuel c rest)

end

/-- The fuel a body needs: its syntax weight bounds the nesting of every layout
recursion step. -/
def layoutFuel (body : TStmt) : Nat := stmtWeight body + 1

/-- The highest frame offset a function body's declarations reach from the
cursor after its parameters. -/
def frameMaxWith (extent : CTy → Option TInit → Nat) (start : Nat)
    (body : TStmt) : Nat :=
  max start (stmtLayoutWith extent (layoutFuel body) start body).maxEnd

/-- The frame size a function body needs: its return and parameter area and
every declaration placement on the body's cursor path. -/
def frameSizeWith (extent : CTy → Option TInit → Nat) (start : Nat)
    (body : TStmt) : Nat :=
  max 1 (frameMaxWith extent start body)

end Sealean.C.Source.Admission
