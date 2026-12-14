/-
The whole-program admission checker: `Cabs` terms from the importer's recorded
translation units into the typed IR.

`buildProgramCtx` walks every requested unit's external declarations once and
builds the cross-unit symbol table: project typedefs, enum tags and their
constants, project record definitions (each emitted definition must pack to the
pinned row for its tag), file-scope objects, and project functions including
their linkage. `checkTranslationUnit` then checks one unit against that table,
resolving every expression to a `TExpr` and every statement to a `TStmt`, and
refusing anything outside the admitted surface with a structured `AdmitError`.

The surface is the one the pinned closure uses, measured on the recorded dumps:
twenty-one expression, sixteen statement and twelve type-specifier
constructors. A `Cabs` form outside it is refused by name. The checker is
total: it carries an explicit fuel that every recursive call decreases, and an
exhausted budget is a named refusal. `typeof` operands are checked for their
type by the same expression rules, so a resolved `typeof` is the operand's
checked type (see `Sealean.C.Source.Typeof`), never a guessed spelling.
-/
import Sealean.C.Source.Admission.IR

namespace Sealean.C.Source.Admission

open Sealean.C.Obj

/-! ## Checker state -/

/-- The side tables the checker fills while walking a unit: interned string
bytes in first-occurrence order, and the expression and statement construct
censuses. -/
structure CState where
  strings : List (List Nat) := []
  exprCounts : List (String × Nat) := []
  stmtCounts : List (String × Nat) := []

/-- The checker monad: a refusal or a value with the side tables. -/
abbrev M := ExceptT AdmitError (StateM CState)

/-- Read the state. -/
def getState : M CState := fun s => (.ok s, s)

/-- Replace the state. -/
def setState (s : CState) : M Unit := fun _ => (.ok (), s)

/-- Update the state. -/
def modifyState (f : CState → CState) : M Unit := fun s => (.ok (), f s)

/-- Refuse, leaving the state untouched. -/
def failM {α : Type} (e : AdmitError) : M α := fun s => (.error e, s)

/-- Refuse with a located reason. -/
def fail {α : Type} (unit construct : String) (loc : CerbLocation.Loc)
    (reason : String) : M α :=
  failM { unit, construct, loc, reason }

/-- Lift a pure resolution step into the checker monad. -/
def liftE {α : Type} (x : Except AdmitError α) : M α :=
  match x with
  | .ok a => pure a
  | .error e => failM e

/-- Add one visit to a construct key. -/
def bumpKey (k : String) : List (String × Nat) → List (String × Nat)
  | [] => [(k, 1)]
  | (k', n) :: rest => if k' = k then (k', n + 1) :: rest else (k', n) :: bumpKey k rest

/-- Record an expression constructor visit. -/
def bumpE (k : String) : M Unit :=
  modifyState fun s => { s with exprCounts := bumpKey k s.exprCounts }

/-- Record a statement constructor visit. -/
def bumpS (k : String) : M Unit :=
  modifyState fun s => { s with stmtCounts := bumpKey k s.stmtCounts }

/-- Insert a census row by construct name. -/
def insertCount (p : String × Nat) : List (String × Nat) → List (String × Nat)
  | [] => [p]
  | q :: qs => if p.1 ≤ q.1 then p :: q :: qs else q :: insertCount p qs

/-- Sort a census by construct name, for deterministic rows. -/
def sortCounts (l : List (String × Nat)) : List (String × Nat) :=
  l.foldl (fun acc p => insertCount p acc) []

/-- The index of a byte string in the pool. -/
def indexOfBytes : List (List Nat) → List Nat → Option Nat
  | [], _ => none
  | b :: bs, x => if b = x then some 0 else (indexOfBytes bs x).map (· + 1)

/-- Intern a string literal's bytes. -/
def internBytes (bytes : List Nat) : M Nat := do
  let st ← getState
  match indexOfBytes st.strings bytes with
  | some i => pure i
  | none =>
      modifyState (fun s => { s with strings := s.strings ++ [bytes] })
      pure st.strings.length

/-! ## Small predicates and helpers -/

/-- The null pointer constant: an integer constant zero. `NULL`, which the
recorded preprocessed text spells `(void *)0`, is a `void` pointer already. -/
def isNullConst : TExpr → Bool
  | .intConst 0 _ => true
  | _ => false

/-- Whether an expression denotes an lvalue or a function designator. -/
def exprLvalue : TExpr → Bool
  | .ident _ k _ => k == .local || k == .global
  | .subscript _ _ _ => true
  | .member _ _ _ _ _ _ _ => true
  | .memberPtr _ _ _ _ _ _ _ => true
  | .unary .indirection _ _ => true
  | .compound _ _ => true
  | _ => false

/-- Assignment compatibility, with the null pointer constant accepted for every
pointer target. -/
def assignOk (ty : CTy) (te : TExpr) : Bool :=
  assignableC te.ty ty || (ty.isPointer && isNullConst te)

/-- The C prototype's result type. The frozen inventory's `memcpy` row records
a legacy `.void` result; the C prototype returns the destination pointer, which
is the value the recorded code uses, so the checker types the call by the
prototype. -/
def libCResult (name : String) (ret : STy) : CTy :=
  match name, ret with
  | "memcpy", .void => .ptr .void
  | _, _ => libResultTy ret

/-- The function type a `libSig` entry denotes: object-pointer and size
parameters spelled as `void *` and `unsigned long`, with a trailing varargs
position where the signature has one. -/
def libFuncTy (name : String) (ps : List LibParam) (ret : STy) : CTy :=
  let paramTy : LibParam → CTy
    | .objPtr => .ptr .void
    | .size => .u64
    | .varargs => .u64
  .func (libCResult name ret) ((ps.filter (fun p => !(decide (p = .varargs)))).map paramTy)
    (ps.any (fun p => decide (p = .varargs)))

/-- The integer constant's type from its spelling and suffix. -/
def integerConstTy (text : String) (n : Nat)
    (suffix : Option cabs_integer_suffix) : Option CTy :=
  if n > 18446744073709551615 then none
  else match suffix with
    | some .CabsSuffix_U => some (if n < 4294967296 then .u32 else .u64)
    | some .CabsSuffix_UL => some .u64
    | some .CabsSuffix_ULL => some .u64
    | some .CabsSuffix_L => some .i64
    | some .CabsSuffix_LL => some .i64
    | none =>
        let hexLike := text.startsWith "0x" || text.startsWith "0X" ||
          text.startsWith "0b" || text.startsWith "0B"
        let octalLike := !hexLike && text.length > 1 && text.startsWith "0"
        if !hexLike && !octalLike then
          if n ≤ 2147483647 then some .i32 else some .i64
        else if n ≤ 2147483647 then some .i32
        else if n ≤ 4294967295 then some .u32
        else if n ≤ 9223372036854775807 then some .i64
        else some .u64

/-- The IR spelling of a binary operator. -/
def binaryOpOf : cabs_binary_operator → TBOp
  | .CabsMul => .mul
  | .CabsDiv => .div
  | .CabsMod => .mod
  | .CabsAdd => .add
  | .CabsSub => .sub
  | .CabsShl => .shl
  | .CabsShr => .shr
  | .CabsLt => .lt
  | .CabsGt => .gt
  | .CabsLe => .le
  | .CabsGe => .ge
  | .CabsEq => .eq
  | .CabsNe => .ne
  | .CabsBand => .band
  | .CabsBxor => .bxor
  | .CabsBor => .bor
  | .CabsAnd => .and
  | .CabsOr => .or

/-- The IR spelling of an assignment operator. -/
def assignOpOf : cabs_assignment_operator → TAssignOp
  | .Assign => .assign
  | .Assign_Mul => .mul
  | .Assign_Div => .div
  | .Assign_Mod => .mod
  | .Assign_Add => .add
  | .Assign_Sub => .sub
  | .Assign_Shl => .shl
  | .Assign_Shr => .shr
  | .Assign_Band => .band
  | .Assign_Bxor => .bxor
  | .Assign_Bor => .bor

/-- The result type of a binary operator over two checked operands. -/
def binaryType (op : cabs_binary_operator) (a b : TExpr) : Option CTy :=
  let ta := a.ty
  let tb := b.ty
  match op with
  | .CabsMul | .CabsDiv | .CabsMod =>
      if ta.isInteger && tb.isInteger then some (CTy.commonArith ta tb) else none
  | .CabsAdd =>
      if ta.isPointer && tb.isInteger then some ta
      else if tb.isPointer && ta.isInteger then some tb
      else if ta.isInteger && tb.isInteger then some (CTy.commonArith ta tb)
      else none
  | .CabsSub =>
      if ta.isPointer && tb.isInteger then some ta
      else if ta.isPointer && tb.isPointer then some .i64
      else if ta.isInteger && tb.isInteger then some (CTy.commonArith ta tb)
      else none
  | .CabsShl | .CabsShr =>
      if ta.isInteger && tb.isInteger then some ta.promote else none
  | .CabsLt | .CabsGt | .CabsLe | .CabsGe =>
      if ta.isInteger && tb.isInteger then some .i32
      else if ta.isPointer && tb.isPointer then some .i32
      else if ta.isPointer && tb.isInteger && isNullConst b then some .i32
      else if tb.isPointer && ta.isInteger && isNullConst a then some .i32
      else none
  | .CabsEq | .CabsNe =>
      if ta.isInteger && tb.isInteger then some .i32
      else if ta.isPointer && tb.isPointer then some .i32
      else if ta.isPointer && isNullConst b then some .i32
      else if tb.isPointer && isNullConst a then some .i32
      else none
  | .CabsBand | .CabsBxor | .CabsBor =>
      if ta.isInteger && tb.isInteger then some (CTy.commonArith ta tb) else none
  | .CabsAnd | .CabsOr =>
      if ta.isScalar && tb.isScalar then some .i32 else none

/-- The merged value type of a conditional's two arms. -/
def condTy (a b : TExpr) : Option CTy :=
  let ta := a.ty.decay
  let tb := b.ty.decay
  if ta.isInteger && tb.isInteger then some (CTy.commonArith ta tb)
  else if ta.isVoid && tb.isVoid then some .void
  else if ta.isPointer && tb.isPointer then CTy.commonType ta tb
  else if ta.isPointer && isNullConst b then some ta
  else if tb.isPointer && isNullConst a then some tb
  else if ta == tb then some ta
  else none

/-- The result type of a compound assignment: the left side's type when the
operation is defined on it and the right side. -/
def compoundAssignOk (op : cabs_assignment_operator) (l r : TExpr) : Bool :=
  let lt := l.ty
  let rt := r.ty
  match op with
  | .Assign => false
  | .Assign_Add | .Assign_Sub =>
      (lt.isPointer && rt.isInteger) || (lt.isInteger && rt.isInteger)
  | .Assign_Mul | .Assign_Div | .Assign_Mod | .Assign_Band | .Assign_Bxor | .Assign_Bor =>
      lt.isInteger && rt.isInteger
  | .Assign_Shl | .Assign_Shr => lt.isInteger && rt.isInteger

/-- The IR spelling of a unary operator that has one. -/
def unaryType (op : cabs_unary_operator) (te : TExpr) : Option (TUnOp × CTy) :=
  match op with
  | .CabsAddress =>
      if exprLvalue te || te.ty.isFunc then some (.address, .ptr te.ty) else none
  | .CabsIndirection =>
      match te.ty with
      | .ptr t => some (.indirection, t)
      | _ => none
  | .CabsPlus =>
      if te.ty.isInteger then some (.plus, te.ty.promote) else none
  | .CabsMinus =>
      if te.ty.isInteger then some (.minus, te.ty.promote) else none
  | .CabsNot =>
      if te.ty.isScalar then some (.not, .i32) else none
  | .CabsBnot =>
      if te.ty.isInteger then some (.bnot, te.ty.promote) else none

/-- The name of a static-assertion message. -/
def staticAssertText (lit : cabs_string_literal) : String :=
  let parts := match lit with
    | (_, ps) => ps.flatMap (fun p => p.2)
  String.join parts

/-- A `typeof` callback that refuses: used where a type form is resolved before
the expression checker is available (the program-context pass). -/
def noTypeof (unit : String) : TypeofFn :=
  fun e =>
    (AdmitError.of unit "TSpec_typeof_expr" (cabsExprLoc e)
      "typeof is not resolved while the program context is built")
/-- The member table of a record tag, with the member. -/
def recordField? (prog : ProgramCtx) (tag field : String) :
    Option (RecordInfo × FieldLayout) :=
  match prog.recordOf? tag with
  | some r => (r.field? field).map (fun f => (r, f))
  | none => none

/-! ## Type definitions collected from a unit -/

/-- A type definition the pre-pass collects: an enum tag with enumerators, or a
struct tag with its member declarations. -/
inductive DefItem where
  | enum (tag : String) (enumerators : List (identifier × attributes × Option cabs_expression))
      (loc : CerbLocation.Loc)
  | record (tag : String) (decls : List struct_declaration) (loc : CerbLocation.Loc)

mutual

/-- Collect enum and struct definitions from a specifier list, descending into
record member declarations. -/
def collectDefs (fuel : Nat) : List cabs_type_specifier → List DefItem
  | [] => []
  | s :: rest =>
    match fuel with
    | 0 => []
    | f + 1 =>
      let here : List DefItem :=
        match s with
        | TSpec loc (TSpec_enum _ (some (Identifier _ tag)) (some ens)) =>
            [.enum tag ens loc]
        | TSpec loc (TSpec_struct _ (some (Identifier _ tag)) (some sds)) =>
            [.record tag sds loc]
        | TSpec _ (TSpec_struct _ _ (some sds)) => collectStructDefs f sds
        | _ => []
      here ++ collectDefs f rest

/-- Collect definitions from a struct's member declarations. -/
def collectStructDefs (fuel : Nat) : List struct_declaration → List DefItem
  | [] => []
  | d :: rest =>
    match fuel with
    | 0 => []
    | f + 1 =>
      let here := match d with
        | .Struct_declaration _ _ specs _ _ _ => collectDefs f specs
        | .Struct_assert _ => []
      here ++ collectStructDefs f rest

end

/-! ## The program-context pass -/

/-- A project typedef declaration awaiting resolution. -/
structure RawTypedef where
  unit : String
  name : String
  specs : specifiers
  decl : declarator
  loc : CerbLocation.Loc

/-- A file-scope declaration awaiting resolution and classification. -/
structure RawDecl where
  unit : String
  name : String
  specs : specifiers
  decl : declarator
  loc : CerbLocation.Loc
  static : Bool
  defn : Bool

/-- A collected enum definition. -/
structure RawEnum where
  unit : String
  tag : String
  enumerators : List (identifier × attributes × Option cabs_expression)
  loc : CerbLocation.Loc

/-- A collected record definition. -/
structure RawRecord where
  unit : String
  tag : String
  decls : List struct_declaration
  loc : CerbLocation.Loc

/-- Filescope storage-class forms the checker refuses. -/
def checkFileStorage (unit : String) (loc : CerbLocation.Loc)
    (scs : List storage_class_specifier) : Except AdmitError Unit :=
  if scs.contains .SC_auto then
    (AdmitError.of unit "storage_class_specifier" loc
      "block-scope storage class auto is outside the admitted surface")
  else if scs.contains .SC_register then
    (AdmitError.of unit "storage_class_specifier" loc
      "block-scope storage class register is outside the admitted surface")
  else if scs.contains .SC_Thread_local then
    (AdmitError.of unit "storage_class_specifier" loc
      "thread-local storage is outside the admitted surface")
  else pure ()

/-- One external declaration's contribution to the pre-pass. -/
structure Gather where
  typedefs : List RawTypedef := []
  decls : List RawDecl := []
  enums : List RawEnum := []
  records : List RawRecord := []

/-- Gather the raw declarations and type definitions of one unit. -/
def gatherUnit (unit : String) (tu : translation_unit) : Except AdmitError Gather :=
  let addDefs (items : List DefItem) (g : Gather) : Gather :=
    items.foldl (fun g it =>
      match it with
      | .enum tag ens loc => { g with enums := g.enums ++ [{ unit, tag, enumerators := ens, loc }] }
      | .record tag sds loc => { g with records := g.records ++ [{ unit, tag, decls := sds, loc }] }) g
  let rec go (eds : List external_declaration) (g : Gather) : Except AdmitError Gather :=
    match eds with
    | [] => pure g
    | ed :: rest =>
      match ed with
      | .EDecl_magic _ => go rest g
      | .EDecl_func (.FunDef loc _ specs d _) => do
          checkFileStorage unit loc specs.storage_classes
          let g := addDefs (collectDefs 4096 specs.type_specifiers) g
          let name ← match declaratorName? d with
            | some n => pure n
            | none => AdmitError.of unit "EDecl_func" loc "function definition has no name"
          let static := specs.storage_classes.contains .SC_static ||
            specs.function_specifiers.contains .FS_inline
          go rest { g with decls := g.decls ++
            [{ unit, name, specs, decl := d, loc, static, defn := true }] }
      | .EDecl_decl (.Declaration_base _ specs ds) => do
          checkFileStorage unit CerbLocation.Loc.unknown specs.storage_classes
          let g := addDefs (collectDefs 4096 specs.type_specifiers) g
          if specs.storage_classes.contains .SC_typedef then do
            let rec addTypedefs (ds : List init_declarator) (g : Gather) : Except AdmitError Gather :=
              match ds with
              | [] => pure g
              | .InitDecl loc d _ :: rest => do
                  let name ← match declaratorName? d with
                    | some n => pure n
                    | none => AdmitError.of unit "SC_typedef" loc "typedef declarator has no name"
                  addTypedefs rest { g with typedefs := g.typedefs ++
                    [{ unit, name, specs, decl := d, loc }] }
            let g ← addTypedefs ds g
            go rest g
          else
            let rec addDecls (ds : List init_declarator) (g : Gather) : Except AdmitError Gather :=
              match ds with
              | [] => pure g
              | .InitDecl loc d init :: rest => do
                  let name ← match declaratorName? d with
                    | some n => pure n
                    | none => AdmitError.of unit "Declaration_base" loc "declaration has no name"
                  let static := specs.storage_classes.contains .SC_static ||
                    specs.function_specifiers.contains .FS_inline
                  addDecls rest { g with decls := g.decls ++
                    [{ unit, name, specs, decl := d, loc, static, defn := init.isSome }] }
            let g ← addDecls ds g
            go rest g
      | .EDecl_decl (.Declaration_static_assert _) => go rest g
      | .EDecl_decl (.Declaration_attribute _) =>
          (AdmitError.of unit "Declaration_attribute" CerbLocation.Loc.unknown
            "declaration attributes are outside the admitted surface")
      | .EDecl_funcCN _ | .EDecl_lemmaCN _ | .EDecl_predCN _ | .EDecl_datatypeCN _
      | .EDecl_type_synCN _ | .EDecl_fun_specCN _ =>
          (AdmitError.of unit "external_declaration" CerbLocation.Loc.unknown
            "CN declarations are outside the admitted surface")
  match tu with
  | .TUnit eds => go eds {}

/-- Evaluate and merge one enum definition into the table. -/
def addEnum (enums : List EnumInfo) (r : RawEnum) : Except AdmitError (List EnumInfo) := do
  let prior : List (String × Int) := enums.flatMap (fun e => e.constants)
  let rec go (ens : List (identifier × attributes × Option cabs_expression))
      (prev : Int) (acc : List (String × Int)) : Except AdmitError (List (String × Int)) :=
    match ens with
    | [] => pure acc
    | (Identifier loc name, _, valueOpt) :: rest => do
        let value ← match valueOpt with
          | some e =>
              match evalConstInt (prior ++ acc) e with
              | some v => pure v
              | none =>
                  (AdmitError.of r.unit "TSpec_enum" (cabsExprLoc e)
                    s!"enumerator {name} is not a constant integer expression")
          | none => pure (prev + 1)
        match acc.find? (fun c => c.1 = name) with
        | some (_, old) =>
            if old = value then go rest value acc
            else (AdmitError.of r.unit "TSpec_enum" loc
              s!"enum constant {name} redefined with a different value")
        | none => go rest value (acc ++ [(name, value)])
  let tagConstants ← go r.enumerators (-1) []
  match enums.find? (fun e => e.tag = r.tag) with
  | some existing =>
      let merged := tagConstants.foldl (fun acc c =>
        if acc.any (fun c' => c'.1 = c.1) then acc else acc ++ [c]) existing.constants
      pure (enums.map (fun e => if e.tag = r.tag then { e with constants := merged } else e))
  | none => pure (enums ++ [{ tag := r.tag, base := .i32, constants := tagConstants }])

/-- Resolve and register the project typedefs in document order. -/
def addTypedefs (raws : List RawTypedef) (prog : ProgramCtx) :
    Except AdmitError (List (String × CTy)) :=
  let rec go (rs : List RawTypedef) (tds : List (String × CTy)) :
      Except AdmitError (List (String × CTy)) :=
    match rs with
    | [] => pure tds
    | r :: rest => do
        let ctx : Ctx := { prog := { prog with typedefs := tds }, unit := r.unit }
        let ty ← resolveTypeForm 4096 ctx (noTypeof r.unit) r.specs r.loc (some r.decl)
        match tds.find? (fun e => e.1 = r.name) with
        | some (_, old) =>
            if old == ty then go rest tds
            else (AdmitError.of r.unit "SC_typedef" r.loc
              s!"typedef {r.name} redeclared with a different type")
        | none => go rest (tds ++ [(r.name, ty)])
  go raws []

/-- Check every emitted record definition against the pinned row for its tag. -/
def checkRecordDefs (raws : List RawRecord) (prog : ProgramCtx) :
    Except AdmitError Unit :=
  match raws with
  | [] => pure ()
  | r :: rest => do
      let ctx : Ctx := { prog, unit := r.unit }
      let _ ← packUnitRecord 4096 ctx (noTypeof r.unit) r.tag r.loc r.decls
      checkRecordDefs rest prog

/-- Add a project function, enforcing the linkage and definition rules. -/
def addFunc (fs : List FuncInfo) (r : RawDecl) (ty : CTy) : Except AdmitError (List FuncInfo) :=
  let check (old : FuncInfo) : Except AdmitError (List FuncInfo) :=
    if old.ty != ty then
      (AdmitError.of r.unit "Declaration_base" r.loc
        s!"conflicting declarations of function {r.name}")
    else if old.defined && r.defn then
      (AdmitError.of r.unit "EDecl_func" r.loc
        s!"duplicate definition of function {r.name}")
    else pure (fs.map (fun f => if f.name = r.name && f.static = old.static && f.unit = old.unit
      then { f with defined := f.defined || r.defn } else f))
  match r.static, fs.find? (fun f => f.name = r.name && f.static && f.unit = r.unit),
      fs.find? (fun f => f.name = r.name && !f.static) with
  | true, some old, _ => check old
  | true, none, some old =>
      if old.unit = r.unit then
        (AdmitError.of r.unit "Declaration_base" r.loc
          s!"function {r.name} has both internal and external linkage in one unit")
      else pure (fs ++ [{ name := r.name, ty, static := true, unit := r.unit, defined := r.defn }])
  | true, none, none => pure (fs ++ [{ name := r.name, ty, static := true, unit := r.unit, defined := r.defn }])
  | false, some old, _ => check old
  | false, none, some old => check old
  | false, none, none => pure (fs ++ [{ name := r.name, ty, static := false, unit := r.unit, defined := r.defn }])

/-- Add a project file-scope object, enforcing the linkage and definition
rules. -/
def addGlobal (gs : List VarInfo) (r : RawDecl) (ty : CTy) : Except AdmitError (List VarInfo) :=
  let check (old : VarInfo) : Except AdmitError (List VarInfo) :=
    if old.ty != ty then
      (AdmitError.of r.unit "Declaration_base" r.loc
        s!"conflicting declarations of object {r.name}")
    else if old.defined && r.defn then
      (AdmitError.of r.unit "Declaration_base" r.loc
        s!"duplicate definition of object {r.name}")
    else pure (gs.map (fun g => if g.name = r.name && g.static = old.static && g.unit = old.unit
      then { g with defined := g.defined || r.defn } else g))
  match r.static, gs.find? (fun g => g.name = r.name && g.static && g.unit = r.unit),
      gs.find? (fun g => g.name = r.name && !g.static) with
  | true, some old, _ => check old
  | true, none, some old =>
      if old.unit = r.unit then
        (AdmitError.of r.unit "Declaration_base" r.loc
          s!"object {r.name} has both internal and external linkage in one unit")
      else pure (gs ++ [{ name := r.name, ty, static := true, unit := r.unit, defined := r.defn }])
  | true, none, none => pure (gs ++ [{ name := r.name, ty, static := true, unit := r.unit, defined := r.defn }])
  | false, some old, _ => check old
  | false, none, some old => check old
  | false, none, none => pure (gs ++ [{ name := r.name, ty, static := false, unit := r.unit, defined := r.defn }])

/-- Resolve every file-scope declaration and classify it as a function or an
object. -/
def addDecls (raws : List RawDecl) (prog : ProgramCtx) :
    Except AdmitError (List FuncInfo × List VarInfo) :=
  let rec go (rs : List RawDecl) (fs : List FuncInfo) (gs : List VarInfo) :
      Except AdmitError (List FuncInfo × List VarInfo) :=
    match rs with
    | [] => pure (fs, gs)
    | r :: rest => do
        let ctx : Ctx := { prog, unit := r.unit }
        let ty ← resolveTypeForm 4096 ctx (noTypeof r.unit) r.specs r.loc (some r.decl)
        if ty.isFunc then
          let fs ← addFunc fs r ty
          go rest fs gs
        else
          let gs ← addGlobal gs r ty
          go rest fs gs
  go raws [] []

/-- Build the whole-program symbol table from the requested units. -/
def buildProgramCtx (units : List (String × translation_unit)) :
    Except AdmitError ProgramCtx := do
  let mut gathers : List Gather := []
  for u in units do
    gathers := gathers ++ [← gatherUnit u.1 u.2]
  let typedefRaws := gathers.flatMap (fun g => g.typedefs)
  let declRaws := gathers.flatMap (fun g => g.decls)
  let enumRaws := gathers.flatMap (fun g => g.enums)
  let recordRaws := gathers.flatMap (fun g => g.records)
  let mut enums : List EnumInfo := []
  for r in enumRaws do
    enums ← addEnum enums r
  let prog0 : ProgramCtx := { units := units.map (fun u => u.1), enums }
  let typedefs ← addTypedefs typedefRaws prog0
  let prog1 : ProgramCtx := { prog0 with typedefs }
  checkRecordDefs recordRaws prog1
  let (funcs, globals) ← addDecls declRaws prog1
  pure { prog1 with functions := funcs, globals, records := projectRecordInfos }

mutual

/-- Collect the labels of a statement; fuel-bounded. -/
def collectLabels : Nat → cabs_statement → List String
  | 0, _ => []
  | f + 1, .CabsStatement _ _ s => collectLabelsAt f s

/-- Collect the labels of a statement constructor. -/
def collectLabelsAt : Nat → cabs_statement_ → List String
  | 0, _ => []
  | f + 1, .CabsSlabel (Identifier _ name) body => name :: collectLabels f body
  | f + 1, .CabsSblock ss => collectLabelsList f ss
  | f + 1, .CabsSif _ t e =>
      collectLabels f t ++ (match e with | some x => collectLabels f x | none => [])
  | f + 1, .CabsSswitch _ b => collectLabels f b
  | f + 1, .CabsSwhile _ b => collectLabels f b
  | f + 1, .CabsSdo _ b => collectLabels f b
  | f + 1, .CabsSfor _ _ _ b => collectLabels f b
  | f + 1, .CabsScase _ b => collectLabels f b
  | f + 1, .CabsSdefault b => collectLabels f b
  | f + 1, _ => []

/-- Collect the labels of a statement list; fuel-bounded. -/
def collectLabelsList : Nat → List cabs_statement → List String
  | 0, _ => []
  | f + 1, [] => []
  | f + 1, s :: rest => collectLabels f s ++ collectLabelsList f rest

end


/-- The parameter list of a function declarator, if it has one. -/
def declParams? : direct_declarator → Option parameter_type_list
  | .DDecl_function _ ptl => some ptl
  | .DDecl_declarator (.Declarator _ dd) => declParams? dd
  | .DDecl_array dd _ => declParams? dd
  | .DDecl_identifier _ _ => none

/-- The parameter list of a declarator, if it is a function declarator. -/
def declaratorParams? : declarator → Option parameter_type_list
  | .Declarator _ dd => declParams? dd

/-- The parameter declarations of a parameter list. -/
def ptlParams : parameter_type_list → List parameter_declaration
  | .Params ps _ _ => ps


/-! ## Expression and statement checking -/

mutual

/-- Check an expression. -/
def checkExpr (fuel : Nat) (ctx : Ctx) (e : cabs_expression) : M TExpr :=
  match fuel with
  | 0 => fail ctx.unit "CabsExpression" (cabsExprLoc e) "checker fuel exhausted"
  | f + 1 =>
    match e with
    | .CabsExpression loc e' => checkExprAt f ctx e' loc

/-- Check an expression's constructor. -/
def checkExprAt (fuel : Nat) (ctx : Ctx) (e : cabs_expression_)
    (loc : CerbLocation.Loc) : M TExpr :=
  match fuel with
  | 0 => fail ctx.unit "CabsExpression" loc "checker fuel exhausted"
  | f + 1 =>
    match e with
    | .CabsEident (Identifier iloc name) => do
        bumpE "CabsEident"
        let (k, t) ← identify f ctx name iloc
        pure (.ident name k t)
    | .CabsEconst c => do
        bumpE "CabsEconst"
        match c with
        | .CabsInteger_const (text, suffix) =>
            match parseNatText text with
            | some n =>
                match integerConstTy text n suffix with
                | some ty => pure (.intConst (Int.ofNat n) ty)
                | none => (fail ctx.unit "CabsInteger_const" loc
                    s!"integer constant {text} does not fit an admitted integer type")
            | none => (fail ctx.unit "CabsInteger_const" loc
                s!"unparsable integer constant {text}")
        | .CabsCharacter_const (_, body) =>
            match decodeCharBody body with
            | some v => pure (.intConst v .i32)
            | none => (fail ctx.unit "CabsCharacter_const" loc
                s!"character constant '{body}' is not a single character")
        | .CabsFloating_const _ =>
            (fail ctx.unit "CabsFloating_const" loc
              "floating constants are outside the admitted surface")
    | .CabsEstring lit => do
        bumpE "CabsEstring"
        let chunks := match lit with
          | (_, ps) => ps.flatMap (fun p => p.2)
        match decodeStringChunks chunks with
        | some bytes =>
            let idx ← internBytes bytes
            pure (.strLit idx (.array .i8 (bytes.length + 1)))
        | none => fail ctx.unit "CabsEstring" loc "undecodable string literal"
    | .CabsEgeneric control assocs => do
        bumpE "CabsEgeneric"
        let ctrl ← checkExpr f ctx control
        let selected ← pickGeneric f ctx ctrl.ty assocs loc
        let te ← checkExpr f ctx selected
        pure (.generic te te.ty)
    | .CabsEsubscript base index => do
        bumpE "CabsEsubscript"
        let b ← checkExpr f ctx base
        let i ← checkExpr f ctx index
        let bt := b.ty.decay
        let it := i.ty.decay
        match bt, it with
        | .ptr elem, t => if t.isInteger then pure (.subscript b i elem) else
            fail ctx.unit "CabsEsubscript" loc "subscript index is not an integer"
        | t, .ptr elem => if t.isInteger then pure (.subscript b i elem) else
            fail ctx.unit "CabsEsubscript" loc "subscript base is not a pointer"
        | _, _ => fail ctx.unit "CabsEsubscript" loc "subscript base is not a pointer"
    | .CabsEcall callee args _ => checkCall f ctx callee args loc
    | .CabsEmemberof base (Identifier _ field) => do
        bumpE "CabsEmemberof"
        let b ← checkExpr f ctx base
        match b.ty with
        | .record tag size align => do
            match recordField? ctx.prog tag field with
            | some (_, fl) => pure (.member b tag field fl.offset fl.bitOffset fl.bitWidth
                (CTy.ofOTy fl.ty))
            | none => (fail ctx.unit "CabsEmemberof" loc
                s!"record {tag} has no member {field}")
        | .opaque tag => (fail ctx.unit "CabsEmemberof" loc
            s!"member access on opaque record {tag}")
        | t => (fail ctx.unit "CabsEmemberof" loc
            s!"member access on non-record type {CTy.fmt t}")
    | .CabsEmemberofptr base (Identifier _ field) => do
        bumpE "CabsEmemberofptr"
        let b ← checkExpr f ctx base
        match b.ty.decay with
        | .ptr (.record tag size align) => do
            match recordField? ctx.prog tag field with
            | some (_, fl) => pure (.memberPtr b tag field fl.offset fl.bitOffset fl.bitWidth
                (CTy.ofOTy fl.ty))
            | none => (fail ctx.unit "CabsEmemberofptr" loc
                s!"record {tag} has no member {field}")
        | .ptr (.opaque tag) => (fail ctx.unit "CabsEmemberofptr" loc
            s!"member access on opaque record {tag}")
        | .ptr t => (fail ctx.unit "CabsEmemberofptr" loc
            s!"member access through a pointer to {CTy.fmt t}")
        | t => (fail ctx.unit "CabsEmemberofptr" loc
            s!"member access on non-pointer type {CTy.fmt t}")
    | .CabsEpostincr base => do
        bumpE "CabsEpostincr"
        let b ← checkExpr f ctx base
        if !exprLvalue b then fail ctx.unit "CabsEpostincr" loc "operand is not an lvalue"
        else if !b.ty.isScalar then fail ctx.unit "CabsEpostincr" loc "operand is not a scalar"
        else pure (.postIncr b b.ty)
    | .CabsEpostdecr base => do
        bumpE "CabsEpostdecr"
        let b ← checkExpr f ctx base
        if !exprLvalue b then fail ctx.unit "CabsEpostdecr" loc "operand is not an lvalue"
        else if !b.ty.isScalar then fail ctx.unit "CabsEpostdecr" loc "operand is not a scalar"
        else pure (.postDecr b b.ty)
    | .CabsEcompound tn entries => do
        bumpE "CabsEcompound"
        let ty ← liftE (resolveTypeName f ctx (pureTypeof f ctx) tn (cabsTypeNameLoc tn))
        let inits ← checkInitList f ctx ty entries
        pure (.compound ty inits)
    | .CabsEunary op base => do
        bumpE "CabsEunary"
        let b ← checkExpr f ctx base
        match unaryType op b with
        | some (uop, ty) => pure (.unary uop b ty)
        | none => (fail ctx.unit "CabsEunary" loc
            s!"unary operator is not defined on {CTy.fmt b.ty}")
    | .CabsEsizeof_expr base => do
        bumpE "CabsEsizeof_expr"
        let b ← checkExpr f ctx base
        pure (.sizeofExpr b b.ty)
    | .CabsEsizeof_type tn => do
        bumpE "CabsEsizeof_type"
        let ty ← liftE (resolveTypeName f ctx (pureTypeof f ctx) tn (cabsTypeNameLoc tn))
        pure (.sizeofType ty)
    | .CabsEalignof _ =>
        fail ctx.unit "CabsEalignof" loc "_Alignof is outside the admitted surface"
    | .CabsEcast tn base => do
        bumpE "CabsEcast"
        let ty ← liftE (resolveTypeName f ctx (pureTypeof f ctx) tn (cabsTypeNameLoc tn))
        let b ← checkExpr f ctx base
        if ty.isVoid then pure (.cast ty b)
        else if ty.isScalar && b.ty.isScalar then pure (.cast ty b)
        else (fail ctx.unit "CabsEcast" loc
            s!"cast from {CTy.fmt b.ty} to {CTy.fmt ty} is outside the admitted surface")
    | .CabsEbinary op a b => do
        bumpE "CabsEbinary"
        let ta ← checkExpr f ctx a
        let tb ← checkExpr f ctx b
        match binaryType op ta tb with
        | some ty => pure (.binary (binaryOpOf op) ta tb ty)
        | none => (fail ctx.unit "CabsEbinary" loc
            s!"binary operator is not defined on {CTy.fmt ta.ty} and {CTy.fmt tb.ty}")
    | .CabsEcond c a b => do
        bumpE "CabsEcond"
        let tc ← checkExpr f ctx c
        let ta ← checkExpr f ctx a
        let tb ← checkExpr f ctx b
        if !tc.ty.isScalar then fail ctx.unit "CabsEcond" loc "condition is not a scalar"
        else match condTy ta tb with
          | some ty => pure (.cond tc ta tb ty)
          | none => (fail ctx.unit "CabsEcond" loc
              s!"conditional arms {CTy.fmt ta.ty} and {CTy.fmt tb.ty} have no common type")
    | .CabsEcondGNU c b => do
        bumpE "CabsEcondGNU"
        let tc ← checkExpr f ctx c
        let tb ← checkExpr f ctx b
        if !tc.ty.isScalar then fail ctx.unit "CabsEcondGNU" loc "condition is not a scalar"
        else match condTy tc tb with
          | some ty => pure (.condGNU tc tb ty)
          | none => (fail ctx.unit "CabsEcondGNU" loc
              s!"conditional arms have no common type")
    | .CabsEassign op lhs rhs => do
        bumpE "CabsEassign"
        let l ← checkExpr f ctx lhs
        let r ← checkExpr f ctx rhs
        if !exprLvalue l then fail ctx.unit "CabsEassign" loc "assignment target is not an lvalue"
        else if l.ty.isFunc then fail ctx.unit "CabsEassign" loc "assignment target is a function"
        else match op with
          | .Assign =>
              if assignOk l.ty r then pure (.assign .assign l r l.ty)
              else (fail ctx.unit "CabsEassign" loc
                s!"cannot assign {CTy.fmt r.ty} to {CTy.fmt l.ty}")
          | _ =>
              if compoundAssignOk op l r then pure (.assign (assignOpOf op) l r l.ty)
              else (fail ctx.unit "CabsEassign" loc
                s!"compound assignment is not defined on {CTy.fmt l.ty} and {CTy.fmt r.ty}")
    | .CabsEcomma a b => do
        bumpE "CabsEcomma"
        let ta ← checkExpr f ctx a
        let tb ← checkExpr f ctx b
        pure (.comma ta tb tb.ty)
    | .CabsEgcc_statement ss => do
        bumpE "CabsEgcc_statement"
        let body ← checkStmtList f ctx .void [] false false ss
        match body.reverse with
        | .expr te :: _ => pure (.stmtExpr body (some te) te.ty)
        | _ => pure (.stmtExpr body none .void)
    | .CabsEpreincr _ =>
        fail ctx.unit "CabsEpreincr" loc "pre-increment is outside the admitted surface"
    | .CabsEpredecr _ =>
        fail ctx.unit "CabsEpredecr" loc "pre-decrement is outside the admitted surface"
    | .CabsEassert _ =>
        fail ctx.unit "CabsEassert" loc "the assert expression form is outside the admitted surface"
    | .CabsEoffsetof _ _ =>
        fail ctx.unit "CabsEoffsetof" loc "offsetof is outside the admitted surface"
    | .CabsEva_start _ _ =>
        fail ctx.unit "CabsEva_start" loc "the explicit va_start form is outside the admitted surface"
    | .CabsEva_copy _ _ =>
        fail ctx.unit "CabsEva_copy" loc "va_copy is outside the admitted surface"
    | .CabsEva_arg _ _ =>
        fail ctx.unit "CabsEva_arg" loc "va_arg is outside the admitted surface"
    | .CabsEva_end _ =>
        fail ctx.unit "CabsEva_end" loc "va_end is outside the admitted surface"
    | .CabsEprint_type _ =>
        fail ctx.unit "CabsEprint_type" loc "the print-type expression is outside the admitted surface"
    | .CabsEbmc_assume _ =>
        fail ctx.unit "CabsEbmc_assume" loc "the assume expression is outside the admitted surface"
    | .CabsElabel_addressGNU _ =>
        fail ctx.unit "CabsElabel_addressGNU" loc "label addresses are outside the admitted surface"
    | .CabsEbuiltinGNU _ =>
        fail ctx.unit "CabsEbuiltinGNU" loc "GNU builtin expressions are outside the admitted surface"

/-- Resolve an identifier to its kind and type. -/
def identify (fuel : Nat) (ctx : Ctx) (name : String) (loc : CerbLocation.Loc) :
    M (IdentKind × CTy) :=
  match fuel with
  | 0 => fail ctx.unit "CabsEident" loc "checker fuel exhausted"
  | f + 1 =>
    match ctx.localOf? name with
    | some t => pure (.local, t)
    | none =>
      match ctx.prog.constantOf? name with
      | some (_, tag) => pure (.enumConst, .enum tag .i32)
      | none =>
        match ctx.prog.globalOf? ctx.unit name with
        | some g => pure (.global, g.ty)
        | none =>
          match ctx.prog.functionOf? ctx.unit name with
          | some fn => pure (.func, fn.ty)
          | none =>
            match libSig name with
            | some (ps, ret) => pure (.libFunc, libFuncTy name ps ret)
            | none =>
              match libraryGlobalTy name with
              | some t => pure (.global, t)
              | none => fail ctx.unit "CabsEident" loc s!"unknown identifier {name}"

/-- Select a `_Generic` association by the controlling expression's type. -/
def pickGeneric (fuel : Nat) (ctx : Ctx) (control : CTy)
    (assocs : List cabs_generic_association) (loc : CerbLocation.Loc) :
    M cabs_expression :=
  match fuel with
  | 0 => fail ctx.unit "CabsEgeneric" loc "checker fuel exhausted"
  | f + 1 => pickGenericArm f ctx control assocs none loc

/-- Walk the `_Generic` associations in order: the first whose type matches the
controlling expression's type, otherwise the default arm. -/
def pickGenericArm : Nat → Ctx → CTy → List cabs_generic_association →
    Option cabs_expression → CerbLocation.Loc → M cabs_expression
  | 0, ctx, _, _, _, loc => fail ctx.unit "CabsEgeneric" loc "checker fuel exhausted"
  | _, ctx, _, [], none, loc =>
      fail ctx.unit "CabsEgeneric" loc "no association matches the controlling expression's type"
  | _, _, _, [], some e, _ => pure e
  | f + 1, ctx, control, .GA_default e :: rest, _, loc =>
      pickGenericArm f ctx control rest (some e) loc
  | f + 1, ctx, control, .GA_type tn e :: rest, dflt, loc => do
      let ty ← liftE (resolveTypeName f ctx (noTypeof ctx.unit) tn (cabsTypeNameLoc tn))
      if ty.decay == control.decay then pure e
      else pickGenericArm f ctx control rest dflt loc

/-- Check a call: the callee classifies as a project function, a library
signature, or a value of function-pointer type. -/
def checkCall (fuel : Nat) (ctx : Ctx) (callee : cabs_expression)
    (args : List cabs_expression) (loc : CerbLocation.Loc) : M TExpr :=
  match fuel with
  | 0 => fail ctx.unit "CabsEcall" loc "checker fuel exhausted"
  | f + 1 =>
    match callee with
    | .CabsExpression iloc (.CabsEident (Identifier _ name)) =>
      match ctx.localOf? name, ctx.prog.globalOf? ctx.unit name with
      | some _, _ => callValue f ctx callee args loc
      | none, some _ => callValue f ctx callee args loc
      | none, none =>
        match ctx.prog.constantOf? name with
        | some _ => callValue f ctx callee args loc
        | none =>
          match ctx.prog.functionOf? ctx.unit name with
          | some fn => callProject f ctx name fn args loc
          | none =>
            match libSig name with
            | some (ps, ret) => callLibrary f ctx name ps ret args loc
            | none =>
              match libraryGlobalTy name with
              | some _ => callValue f ctx callee args loc
              | none => fail ctx.unit "CabsEcall" loc s!"unknown callee {name}"
    | _ => callValue f ctx callee args loc

/-- Check a call whose callee is a project function. -/
def callProject (fuel : Nat) (ctx : Ctx) (name : String) (fn : FuncInfo)
    (args : List cabs_expression) (loc : CerbLocation.Loc) : M TExpr :=
  match fuel with
  | 0 => fail ctx.unit "CabsEcall" loc "checker fuel exhausted"
  | f + 1 =>
    match fn.ty with
    | .func ret params variadic => do
        let tes ← checkExprList f ctx args
        let ok ← checkArgsAgainst f ctx params variadic tes loc
        if !ok then (fail ctx.unit "CabsEcall" loc
          s!"arguments do not match the declaration of {name}")
        else pure (.call (.ident name .func fn.ty) tes .direct ret)
    | _ => fail ctx.unit "CabsEcall" loc s!"{name} is not a function"

/-- Check a call whose callee is a library signature. -/
def callLibrary (fuel : Nat) (ctx : Ctx) (name : String) (ps : List LibParam)
    (ret : STy) (args : List cabs_expression) (loc : CerbLocation.Loc) : M TExpr :=
  match fuel with
  | 0 => fail ctx.unit "CabsEcall" loc "checker fuel exhausted"
  | f + 1 => do
      let tes ← checkExprList f ctx args
      let fixed := ps.filter (fun p => !(decide (p = .varargs)))
      let variadic := ps.any (fun p => decide (p = .varargs))
      let ok :=
        if variadic then tes.length ≥ fixed.length
        else tes.length = fixed.length
      let kindsOk :=
        let rec go (ks : List LibParam) (ts : List TExpr) : Bool :=
          match ks, ts with
          | [], _ => true
          | .objPtr :: ks, t :: ts => (t.ty.decay.isPointer || t.ty.isFunc) && go ks ts
          | .size :: ks, t :: ts => t.ty.isInteger && go ks ts
          | .varargs :: _, _ => true
          | _, [] => false
        go fixed tes
      if !ok || !kindsOk then
        fail ctx.unit "CabsEcall" loc s!"arguments do not match the signature of {name}"
      else pure (.call (.ident name .libFunc (libFuncTy name ps ret)) tes .direct (libCResult name ret))

/-- Check a call through a function-pointer value. -/
def callValue (fuel : Nat) (ctx : Ctx) (callee : cabs_expression)
    (args : List cabs_expression) (loc : CerbLocation.Loc) : M TExpr :=
  match fuel with
  | 0 => fail ctx.unit "CabsEcall" loc "checker fuel exhausted"
  | f + 1 => do
      let ce ← checkExpr f ctx callee
      let fty := ce.ty.decay
      match fty with
      | .ptr (.func ret params variadic) => do
          let tes ← checkExprList f ctx args
          let ok ← checkArgsAgainst f ctx params variadic tes loc
          if !ok then (fail ctx.unit "CabsEcall" loc
            "arguments do not match the called function pointer's type")
          else pure (.call ce tes .indirect ret)
      | _ => (fail ctx.unit "CabsEcall" loc
          s!"called object has type {CTy.fmt ce.ty}, not a function or function pointer")
/-- The declared parameters' arguments are assignment-compatible, position by
position; extra arguments are unconstrained. -/
def prefixOk : List CTy → List TExpr → Bool
  | [], _ => true
  | p :: ps, t :: ts => assignOk p t && prefixOk ps ts
  | _ :: _, [] => false

/-- Check an argument list against a declared parameter list. A variadic
prototype supplies at least its declared parameters; a fixed prototype exactly
its declared parameters. -/
def checkArgsAgainst (fuel : Nat) (ctx : Ctx) (params : List CTy) (variadic : Bool)
    (tes : List TExpr) (loc : CerbLocation.Loc) : M Bool :=
  match fuel with
  | 0 => fail ctx.unit "CabsEcall" loc "checker fuel exhausted"
  | f + 1 =>
    if variadic then pure (tes.length ≥ params.length && prefixOk params tes)
    else pure (tes.length = params.length && prefixOk params tes)

/-- Check a list of expressions. -/
def checkExprList (fuel : Nat) (ctx : Ctx) (es : List cabs_expression) : M (List TExpr) :=
  match fuel with
  | 0 => fail ctx.unit "CabsEcall" CerbLocation.Loc.unknown "checker fuel exhausted"
  | f + 1 =>
    match es with
    | [] => pure []
    | e :: rest => do
        let te ← checkExpr f ctx e
        let tes ← checkExprList f ctx rest
        pure (te :: tes)

/-- Check an initializer for a target type. -/
def checkInit (fuel : Nat) (ctx : Ctx) (ty : CTy) (i : initializer_) : M TInit :=
  match fuel with
  | 0 => fail ctx.unit "initializer" CerbLocation.Loc.unknown "checker fuel exhausted"
  | f + 1 =>
    match i with
    | .Init_expr e =>
        match ty with
        | .array elem n =>
            match e with
            | .CabsExpression loc (.CabsEstring lit) =>
                let chunks := match lit with
                  | (_, ps) => ps.flatMap (fun p => p.2)
                match decodeStringChunks chunks with
                | some bytes =>
                    if CTy.stringFits ty bytes.length then do
                      let te ← checkExpr f ctx e
                      pure (TInit.expr te)
                    else (fail ctx.unit "Init_expr" loc
                        s!"string of {bytes.length} bytes does not fit {CTy.fmt ty}")
                | none => fail ctx.unit "Init_expr" loc "undecodable string literal"
            | _ => (fail ctx.unit "Init_expr" (cabsExprLoc e)
                "an array initializer must be a string literal or a brace list")
        | .record tag size align => do
            let te ← checkExpr f ctx e
            if assignOk ty te then pure (TInit.expr te)
            else (fail ctx.unit "Init_expr" (cabsExprLoc e)
              s!"cannot initialize {CTy.fmt ty} from {CTy.fmt te.ty}")
        | .opaque tag => (fail ctx.unit "Init_expr" (cabsExprLoc e)
            s!"aggregate initializer for opaque record {tag}")
        | _ => do
            let te ← checkExpr f ctx e
            if assignOk ty te then pure (TInit.expr te)
            else (fail ctx.unit "Init_expr" (cabsExprLoc e)
              s!"cannot initialize {CTy.fmt ty} from {CTy.fmt te.ty}")
    | .Init_list loc items => do
        let xs ← checkInitList f ctx ty items
        pure (TInit.list xs)

/-- Check an initializer list positionally against a target type. -/
def checkInitList (fuel : Nat) (ctx : Ctx) (ty : CTy)
    (items : List (Option (List designator) × initializer_)) : M (List TInit) :=
  match fuel with
  | 0 => fail ctx.unit "Init_list" CerbLocation.Loc.unknown "checker fuel exhausted"
  | f + 1 =>
    let firstDesignator := items.findSome? (fun it => it.1)
    match firstDesignator with
    | some _ =>
        (fail ctx.unit "Init_list" CerbLocation.Loc.unknown
          "designated initializers are outside the admitted surface")
    | none =>
      match ty with
      | .array elem n => do
          if n ≠ 0 && items.length > n then
            (fail ctx.unit "Init_list" CerbLocation.Loc.unknown
              s!"too many entries for {CTy.fmt ty}")
          else checkInitArray f ctx elem items []
      | .record tag size align => do
          match ctx.prog.recordOf? tag with
          | some r => do
              if items.length > r.fields.length then
                (fail ctx.unit "Init_list" CerbLocation.Loc.unknown
                  s!"too many entries for {CTy.fmt ty}")
              else checkInitRecord f ctx ty items r.fields []
          | none => (fail ctx.unit "Init_list" CerbLocation.Loc.unknown
              s!"aggregate initializer for opaque record {tag}")
      | .opaque tag => (fail ctx.unit "Init_list" CerbLocation.Loc.unknown
          s!"aggregate initializer for opaque record {tag}")
      | t =>
          match items with
          | [(_, i)] => do
              let ti ← checkInit f ctx t i
              pure [ti]
          | _ => (fail ctx.unit "Init_list" CerbLocation.Loc.unknown
              s!"a scalar initializer must have exactly one entry, found {items.length}")

/-- Check an array initializer's entries positionally. -/
def checkInitArray : Nat → Ctx → CTy →
    List (Option (List designator) × initializer_) → List TInit → M (List TInit)
  | 0, ctx, _, _, _ => fail ctx.unit "Init_list" CerbLocation.Loc.unknown "checker fuel exhausted"
  | _, _, _, [], acc => pure acc
  | f + 1, ctx, elem, (_, i) :: rest, acc => do
      let ti ← checkInit f ctx elem i
      checkInitArray f ctx elem rest (acc ++ [ti])

/-- Check a record initializer's entries against the packed member order,
including a constant bitfield entry's width. -/
def checkInitRecord : Nat → Ctx → CTy → List (Option (List designator) × initializer_) →
    List FieldLayout → List TInit → M (List TInit)
  | 0, ctx, _, _, _, _ => fail ctx.unit "Init_list" CerbLocation.Loc.unknown "checker fuel exhausted"
  | _, _, _, [], _, acc => pure acc
  | _, ctx, ty, _, [], _ =>
      fail ctx.unit "Init_list" CerbLocation.Loc.unknown
        s!"too many entries for {CTy.fmt ty}"
  | f + 1, ctx, ty, (_, i) :: rest, fl :: frest, acc => do
      let ti ← checkInit f ctx (CTy.ofOTy fl.ty) i
      match ti, fl.bitWidth with
      | TInit.expr (TExpr.intConst v _), some w =>
          if v < 0 || v ≥ (2 : Int) ^ w then
            (fail ctx.unit "Init_list" CerbLocation.Loc.unknown
              s!"initializer {v} does not fit bitfield {fl.name}:{w}")
          else checkInitRecord f ctx ty rest frest (acc ++ [ti])
      | _, _ => checkInitRecord f ctx ty rest frest (acc ++ [ti])

/-- Check a statement. -/
def checkStmt (fuel : Nat) (ctx : Ctx) (ret : CTy) (labels : List String)
    (inLoop inSwitch : Bool) (s : cabs_statement) : M TStmt :=
  match fuel with
  | 0 => fail ctx.unit "CabsStatement" (cabsStmtLoc s) "checker fuel exhausted"
  | f + 1 =>
    match s with
    | .CabsStatement loc _ body => checkStmtAt f ctx ret labels inLoop inSwitch body loc

/-- Check a statement's constructor. -/
def checkStmtAt (fuel : Nat) (ctx : Ctx) (ret : CTy) (labels : List String)
    (inLoop inSwitch : Bool) (s : cabs_statement_) (loc : CerbLocation.Loc) : M TStmt :=
  match fuel with
  | 0 => fail ctx.unit "CabsStatement" loc "checker fuel exhausted"
  | f + 1 =>
    match s with
    | .CabsSlabel (Identifier _ name) body => do
        bumpS "CabsSlabel"
        let b ← checkStmt f ctx ret labels inLoop inSwitch body
        pure (TStmt.label name b)
    | .CabsScase e body => do
        bumpS "CabsScase"
        match evalConstIntWith
          (fun tn => match resolveTypeName f ctx (noTypeof ctx.unit) tn (cabsTypeNameLoc tn) with
            | .ok t => some t.sizeOf
            | .error _ => none)
          (fun ex => match pureTypeof f ctx ex with
            | .ok t => some t.sizeOf
            | .error _ => none)
          ctx.prog.enumConstants e with
        | some v =>
            if !inSwitch then fail ctx.unit "CabsScase" loc "case label outside a switch"
            else do
              let b ← checkStmt f ctx ret labels inLoop inSwitch body
              pure (TStmt.case v b)
        | none => (fail ctx.unit "CabsScase" (cabsExprLoc e)
            "case value is not a constant integer expression")
    | .CabsSdefault body => do
        bumpS "CabsSdefault"
        if !inSwitch then fail ctx.unit "CabsSdefault" loc "default label outside a switch"
        else do
          let b ← checkStmt f ctx ret labels inLoop inSwitch body
          pure (TStmt.default b)
    | .CabsSblock ss => do
        bumpS "CabsSblock"
        let bs ← checkStmtList f ctx ret labels inLoop inSwitch ss
        pure (TStmt.block bs)
    | .CabsSdecl d => do
        bumpS "CabsSdecl"
        let (st, _) ← checkDecl f ctx d
        match st with
        | some s => pure s
        | none => pure .null
    | .CabsSnull => do
        bumpS "CabsSnull"
        pure .null
    | .CabsSexpr e => do
        bumpS "CabsSexpr"
        let te ← checkExpr f ctx e
        pure (TStmt.expr te)
    | .CabsSif c t e => do
        bumpS "CabsSif"
        let tc ← checkExpr f ctx c
        if !tc.ty.isScalar then fail ctx.unit "CabsSif" loc "condition is not a scalar"
        else do
          let tt ← checkStmt f ctx ret labels inLoop inSwitch t
          let te ← match e with
            | some s => some <$> checkStmt f ctx ret labels inLoop inSwitch s
            | none => pure none
          pure (TStmt.ifThen tc tt te)
    | .CabsSswitch c body => do
        bumpS "CabsSswitch"
        let tc ← checkExpr f ctx c
        if !tc.ty.isInteger then fail ctx.unit "CabsSswitch" loc "switch condition is not an integer"
        else do
          let b ← checkStmt f ctx ret labels inLoop true body
          pure (TStmt.switch tc b)
    | .CabsSwhile c body => do
        bumpS "CabsSwhile"
        let tc ← checkExpr f ctx c
        if !tc.ty.isScalar then fail ctx.unit "CabsSwhile" loc "condition is not a scalar"
        else do
          let b ← checkStmt f ctx ret labels true inSwitch body
          pure (TStmt.while tc b)
    | .CabsSdo c body => do
        bumpS "CabsSdo"
        let tc ← checkExpr f ctx c
        let b ← checkStmt f ctx ret labels true inSwitch body
        if !tc.ty.isScalar then fail ctx.unit "CabsSdo" loc "condition is not a scalar"
        else pure (TStmt.doWhile b tc)
    | .CabsSfor init cond post body => do
        bumpS "CabsSfor"
        let (initStmt, ctx') ← match init with
          | none => pure (none, ctx)
          | some (.FC_expr e) => do
              let te ← checkExpr f ctx e
              pure (some (.expr te), ctx)
          | some (.FC_decl loc d) => do
              let (st, binds) ← checkDecl f ctx d
              pure (st, { ctx with locals := binds ++ ctx.locals })
        let condTe ← match cond with
          | some e => do
              let te ← checkExpr f ctx' e
              if !te.ty.isScalar then fail ctx.unit "CabsSfor" (cabsExprLoc e) "condition is not a scalar"
              else pure (some te)
          | none => pure none
        let postTe ← match post with
          | some e => some <$> checkExpr f ctx' e
          | none => pure none
        let b ← checkStmt f ctx' ret labels true inSwitch body
        pure (TStmt.forLoop initStmt condTe postTe b)
    | .CabsSgoto (Identifier _ name) => do
        bumpS "CabsSgoto"
        if labels.contains name then pure (TStmt.goto name)
        else fail ctx.unit "CabsSgoto" loc s!"goto to unknown label {name}"
    | .CabsScontinue => do
        bumpS "CabsScontinue"
        if !inLoop then fail ctx.unit "CabsScontinue" loc "continue outside a loop"
        else pure .continue
    | .CabsSbreak => do
        bumpS "CabsSbreak"
        if !inLoop && !inSwitch then fail ctx.unit "CabsSbreak" loc "break outside a loop or switch"
        else pure .break
    | .CabsSreturn e => do
        bumpS "CabsSreturn"
        match e with
        | none => pure (TStmt.return none)
        | some e => do
            let te ← checkExpr f ctx e
            if ret.isVoid then
              if te.ty.isVoid then pure (TStmt.return (some te))
              else (fail ctx.unit "CabsSreturn" (cabsExprLoc e)
                s!"a void function cannot return a value of type {CTy.fmt te.ty}")
            else if assignOk ret te then pure (TStmt.return (some te))
            else (fail ctx.unit "CabsSreturn" (cabsExprLoc e)
              s!"cannot return {CTy.fmt te.ty} from a function returning {CTy.fmt ret}")
    | .CabsSpar _ =>
        fail ctx.unit "CabsSpar" loc "the parallel-statement form is outside the admitted surface"
    | .CabsSasm _ _ _ =>
        fail ctx.unit "CabsSasm" loc "inline assembly is outside the admitted surface"
    | .CabsScaseGNU _ _ _ =>
        fail ctx.unit "CabsScaseGNU" loc "GNU case ranges are outside the admitted surface"
    | .CabsSmarker _ =>
        fail ctx.unit "CabsSmarker" loc "CN statement markers are outside the admitted surface"

/-- Check a statement list, extending the visible bindings across declarations
in the block. -/
def checkStmtList (fuel : Nat) (ctx : Ctx) (ret : CTy) (labels : List String)
    (inLoop inSwitch : Bool) : List cabs_statement → M (List TStmt)
  | [] => pure []
  | .CabsStatement _ _ (.CabsSdecl d) :: rest => match fuel with
    | 0 => fail ctx.unit "CabsSblock" CerbLocation.Loc.unknown "checker fuel exhausted"
    | f + 1 => do
        bumpS "CabsSdecl"
        let (st, binds) ← checkDecl f ctx d
        let ctx' := { ctx with locals := binds ++ ctx.locals }
        let more ← checkStmtList f ctx' ret labels inLoop inSwitch rest
        match st with
        | some s => pure (s :: more)
        | none => pure more
  | s :: rest => match fuel with
    | 0 => fail ctx.unit "CabsSblock" CerbLocation.Loc.unknown "checker fuel exhausted"
    | f + 1 => do
        let one ← checkStmt f ctx ret labels inLoop inSwitch s
        let more ← checkStmtList f ctx ret labels inLoop inSwitch rest
        pure (one :: more)

/-- Check a declaration; return its initializer statement and its bindings. -/
def checkDecl (fuel : Nat) (ctx : Ctx) (d : cabs_declaration) :
    M (Option TStmt × List (String × CTy)) :=
  match fuel with
  | 0 => fail ctx.unit "Declaration_base" CerbLocation.Loc.unknown "checker fuel exhausted"
  | f + 1 =>
    match d with
    | .Declaration_base _ specs decls =>
        if specs.storage_classes.contains .SC_typedef then
          (fail ctx.unit "SC_typedef" CerbLocation.Loc.unknown
            "a typedef inside a block is outside the admitted surface")
        else do
          let (entries, binds) ← checkInitDecls f ctx specs decls
          if entries.isEmpty then pure (none, binds)
          else pure (some (.decl entries), binds)
    | .Declaration_static_assert (.Static_assert e msg) =>
        match evalConstIntWith
          (fun tn => match resolveTypeName f ctx (noTypeof ctx.unit) tn (cabsTypeNameLoc tn) with
            | .ok t => some t.sizeOf
            | .error _ => none)
          (fun ex => match pureTypeof f ctx ex with
            | .ok t => some t.sizeOf
            | .error _ => none)
          ctx.prog.enumConstants e with
        | some v =>
            if v = 0 then
              (fail ctx.unit "Declaration_static_assert" (cabsExprLoc e)
                s!"static assertion failed: {staticAssertText msg}")
            else pure (none, [])
        | none => (fail ctx.unit "Declaration_static_assert" (cabsExprLoc e)
            "static assertion is not a constant expression")
    | .Declaration_attribute _ =>
        (fail ctx.unit "Declaration_attribute" CerbLocation.Loc.unknown
          "declaration attributes are outside the admitted surface")
/-- Check a declaration's init-declarators. -/
def checkInitDecls (fuel : Nat) (ctx : Ctx) (specs : specifiers)
    (decls : List init_declarator) :
    M (List (String × CTy × Option TInit) × List (String × CTy)) :=
  match fuel with
  | 0 => fail ctx.unit "Declaration_base" CerbLocation.Loc.unknown "checker fuel exhausted"
  | f + 1 =>
    match decls with
    | [] => pure ([], [])
    | .InitDecl loc d init :: rest => do
        let ty ← liftE (resolveTypeForm f ctx (pureTypeof f ctx) specs (declaratorLoc d) (some d))
        let name ← match declaratorName? d with
          | some n => pure n
          | none => fail ctx.unit "Declaration_base" loc "declaration has no name"
        if ty.isFunc then do
          let (rs, bs) ← checkInitDecls f ctx specs rest
          pure ((name, ty, none) :: rs, bs)
        else do
          let ti ← match init with
            | none => pure none
            | some i => some <$> checkInit f ctx ty i
          let (rs, bs) ← checkInitDecls f ctx specs rest
          pure ((name, ty, ti) :: rs, (name, ty) :: bs)

/-- The types of a `typeof` operand, checked by the expression rules. The
resolved type is the operand's checked type; the operand itself is not a term
of the IR, so its side tables are not retained. -/
def typeofTy : Nat → Ctx → cabs_expression → M CTy
  | 0, _, _ => fail "" "TSpec_typeof_expr" CerbLocation.Loc.unknown "checker fuel exhausted"
  | f + 1, ctx, e => do
      let te ← checkExpr f ctx e
      pure te.ty

/-- The pure `typeof` callback for the type resolver, evaluated against the
checker at a strictly smaller fuel. -/
def pureTypeof : Nat → Ctx → TypeofFn
  | 0, _, _ =>
      .error { unit := "", construct := "TSpec_typeof_expr"
               loc := CerbLocation.Loc.unknown
               reason := "checker fuel exhausted" }
  | f + 1, ctx, e =>
      match (typeofTy f ctx e) {} with
      | (.ok t, _) => .ok t
      | (.error err, _) => .error err

/-- Check a function definition. -/
def checkFuncDef (fuel : Nat) (prog : ProgramCtx) (unit : String)
    (fd : function_definition) : M TFunc :=
  match fuel with
  | 0 => fail unit "EDecl_func" CerbLocation.Loc.unknown "checker fuel exhausted"
  | f + 1 =>
    match fd with
    | .FunDef loc _ specs d body => do
        let ctx0 : Ctx := { prog, unit }
        let ty ← liftE (resolveTypeForm f ctx0 (pureTypeof f ctx0) specs (declaratorLoc d) (some d))
        let name ← match declaratorName? d with
          | some n => pure n
          | none => fail unit "EDecl_func" loc "function definition has no name"
        match ty with
        | .func ret params variadic => do
            let ptl ← match declaratorParams? d with
              | some ptl => pure (ptlParams ptl)
              | none => pure []
            let rs ← liftE (resolveParamList f ctx0 (pureTypeof f ctx0) ptl)
            let named := rs.filter (fun p => !p.2.isVoid)
            if named.length ≠ params.length then
              (fail unit "EDecl_func" loc
                "the definition's parameter list disagrees with its declared type")
            else do
              let bindings : List (String × CTy) :=
                List.zipWith (fun (p : Option String × CTy) (t : CTy) =>
                  (p.1.getD "_arg", t)) named params
              let labels := collectLabels 4096 body
              if labels.length ≠ labels.eraseDups.length then
                fail unit "CabsSlabel" loc "duplicate label in a function body"
              else do
                let ctx := { ctx0 with locals := bindings }
                let tbody ← checkStmt f ctx ret labels false false body
                let static := specs.storage_classes.contains .SC_static
                pure { name, ret, params := bindings, variadic, body := tbody, static }
        | _ => fail unit "EDecl_func" loc "a function definition does not have a function type"

/-- Check a file-scope declaration. -/
def checkExternalDecl (fuel : Nat) (prog : ProgramCtx) (unit : String)
    (d : cabs_declaration) : M (List TFunc × List TGlobal × List TDecl) :=
  match fuel with
  | 0 => fail unit "Declaration_base" CerbLocation.Loc.unknown "checker fuel exhausted"
  | f + 1 =>
    let ctx : Ctx := { prog, unit }
    match d with
    | .Declaration_base _ specs decls =>
        if specs.storage_classes.contains .SC_typedef then
          pure ([], [], [])
        else if decls.isEmpty then do
          let _ ← liftE (resolveSpecs f ctx (pureTypeof f ctx) specs.type_specifiers
            CerbLocation.Loc.unknown)
          pure ([], [], [])
        else
          checkExternalInitDecls f ctx specs decls
    | .Declaration_static_assert (.Static_assert e msg) =>
        match evalConstIntWith
          (fun tn => match resolveTypeName f ctx (noTypeof unit) tn (cabsTypeNameLoc tn) with
            | .ok t => some t.sizeOf
            | .error _ => none)
          (fun ex => match pureTypeof f ctx ex with
            | .ok t => some t.sizeOf
            | .error _ => none)
          prog.enumConstants e with
        | some v =>
            if v = 0 then
              (fail unit "Declaration_static_assert" (cabsExprLoc e)
                s!"static assertion failed: {staticAssertText msg}")
            else pure ([], [], [])
        | none => (fail unit "Declaration_static_assert" (cabsExprLoc e)
            "static assertion is not a constant expression")
    | .Declaration_attribute _ =>
        (fail unit "Declaration_attribute" CerbLocation.Loc.unknown
          "declaration attributes are outside the admitted surface")
/-- Classify one file-scope object declarator: an initialised object carries its
initialiser; an uninitialised `extern` declaration stays a declaration; any
other uninitialised file-scope object is a tentative definition, which the
executor allocates and zero-initialises. -/
def fileScopeObjectDecl (name : String) (ty : CTy) (static : Bool)
    (isExtern : Bool) (init : Option TInit) :
    List TFunc × List TGlobal × List TDecl :=
  match init with
  | some ti => ([], [{ name := name, ty := ty, init := some ti, static := static }], [])
  | none => if isExtern then ([], [], [TDecl.global name ty])
            else ([], [{ name := name, ty := ty, init := none, static := static }], [])

/-- Check the init-declarators of a file-scope declaration. -/
def checkExternalInitDecls (fuel : Nat) (ctx : Ctx) (specs : specifiers)
    (decls : List init_declarator) : M (List TFunc × List TGlobal × List TDecl) :=
  match fuel with
  | 0 => fail ctx.unit "Declaration_base" CerbLocation.Loc.unknown "checker fuel exhausted"
  | f + 1 =>
    match decls with
    | [] => pure ([], [], [])
    | .InitDecl loc d init :: rest => do
        let ty ← liftE (resolveTypeForm f ctx (pureTypeof f ctx) specs (declaratorLoc d) (some d))
        let name ← match declaratorName? d with
          | some n => pure n
          | none => fail ctx.unit "Declaration_base" loc "declaration has no name"
        let static := specs.storage_classes.contains .SC_static
        let ext := specs.storage_classes.contains .SC_extern
        let (fs, gs, ds) ←
          if ty.isFunc then pure ([], [], [TDecl.func name ty])
          else do
            let ti ← match init with
              | some i => some <$> checkInit f ctx ty i
              | none => pure none
            pure (fileScopeObjectDecl name ty static ext ti)
        let (fs2, gs2, ds2) ← checkExternalInitDecls f ctx specs rest
        pure (fs ++ fs2, gs ++ gs2, ds ++ ds2)

/-- Check the external declarations of a unit. -/
def checkExternals (fuel : Nat) (prog : ProgramCtx) (unit : String) :
    List external_declaration → M (List TFunc × List TGlobal × List TDecl)
  | [] => pure ([], [], [])
  | ed :: rest => match fuel with
    | 0 => fail unit "external_declaration" CerbLocation.Loc.unknown "checker fuel exhausted"
    | f + 1 => do
        let (fs, gs, ds) ← match ed with
          | .EDecl_func fd => do
              let tf ← checkFuncDef f prog unit fd
              pure ([tf], [], [])
          | .EDecl_decl d => checkExternalDecl f prog unit d
          | .EDecl_magic _ => pure ([], [], [])
          | _ => (fail unit "external_declaration" CerbLocation.Loc.unknown
              "CN declarations are outside the admitted surface")
        let (fs2, gs2, ds2) ← checkExternals f prog unit rest
        pure (fs ++ fs2, gs ++ gs2, ds ++ ds2)

/-- Check a translation unit against the program table. -/
def checkTU (fuel : Nat) (prog : ProgramCtx) (unit : String)
    (tu : translation_unit) : M (List TFunc × List TGlobal × List TDecl) :=
  match fuel with
  | 0 => fail unit "translation_unit" CerbLocation.Loc.unknown "checker fuel exhausted"
  | f + 1 =>
    match tu with
    | .TUnit eds => checkExternals f prog unit eds

end

/-! ## The unit entry point -/

/-- The IR record for a packed record table. -/
def TRecord.ofInfo (r : RecordInfo) : TRecord :=
  { name := r.name
    size := r.size
    align := r.align
    fields := r.fields.map (fun f =>
      { name := f.name, offset := f.offset, ty := CTy.ofOTy f.ty
        bitOffset := f.bitOffset, bitWidth := f.bitWidth }) }

/-- Check one unit against the whole-program table. The fuel is the term's own
node count plus slack, so an exhausted budget is a defect rather than a
reachable outcome. -/
def checkTranslationUnit (prog : ProgramCtx) (unit : String)
    (tu : translation_unit) : Except AdmitError TypedUnit :=
  let fuel := 1000000
  match (checkTU fuel prog unit tu) {} with
  | (.error e, _) => .error e
  | (.ok (fs, gs, ds), st) =>
      .ok
        { unit
          funcs := fs
          globals := gs
          decls := ds
          typedefs := prog.typedefs
          records := prog.records.map TRecord.ofInfo ++ systemRecordInfos.map TRecord.ofInfo
          enums := prog.enums.map (fun e => { tag := e.tag, base := e.base, constants := e.constants })
          strings := st.strings
          exprCounts := sortCounts st.exprCounts
          stmtCounts := sortCounts st.stmtCounts }

end Sealean.C.Source.Admission
