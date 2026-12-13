/-
Whole-program linkage: the admitted units composed into one program.

A unit's typed IR carries its definitions (`TFunc`, `TGlobal`) and its
declaration-only list (`TDecl`). Linking builds one symbol table from them:

- a non-`static` definition is keyed by its C spelling;
- a `static` definition is unit-local and keyed by `unit ++ "." ++ name`, so a
  same-spelling non-`static` definition in another unit is a different symbol
  and a reference from inside the unit resolves to its own definition first;
- two definitions with one link name are a `duplicateDefinition` — the two
  namespaces share C's ordinary identifier namespace, so a function and an
  object with one external spelling collide too;
- a declaration of a project-side definition must agree with that definition's
  type (`signatureMismatch`);
- a declaration with no project-side definition names a library symbol and must
  be a spelling of `Sealean.Extern.rows`, the registered inventory, or the link
  reports `missingSymbol`;
- every function or object a body or a global initialiser names must resolve to
  a definition or a declaration, or the link reports `missingSymbol`;
- the program has one non-`static` `main`, or the link reports `noEntry`.

Unit names carry no `.`, so the qualified key of a `static` definition cannot
collide with a C spelling.

`WholeProgram` carries the resolved symbol table, the interned string pools in
link order and the entry definition. The projection into `ExecCtx` is the
execution state's own construction (`State.lean`): `ExecCtx` also carries the
units' record and enumerator tables and the function address table, which a link
does not produce, and it builds them from the units it links. The two
resolutions agree — `WholeProgram.funcOf?` prefers a definition in the calling
unit and then the non-`static` definition of the spelling, which is the rule
`ExecCtx.funcOf?` applies.

The two pinned tables are the closure constants: `closureUnits` is the eighteen
`kind=tu` subjects of `c/newuidmap/admission/closure.tsv`, and `targetUnits` is
the eighteen `tu`/`admit` subjects of `c/newuidmap/admission/target.tsv`. The
driver `tests/newuidmap/refinement/admission/ClosureRun.lean` compares both
against the committed files and exercises every link error on a small unit list.
-/
import Sealean.C.Source.Admission.IR
import Sealean.Semantics.ExternInventory

namespace Sealean.C.Source.Admission

/-! ## Units and the linked program -/

/-- One admitted unit as the link sees it: the unit's name, its source path and
its origin from the pinned closure table, and its typed IR.

`name` is the link name; `typed.unit` is the checker's spelling of the same
unit and is expected to agree with it. -/
structure Unit where
  name : String
  path : String
  origin : String
  typed : TypedUnit

/-- A linked function definition together with the unit that defines it. -/
structure FuncDef where
  unit : String
  func : TFunc

/-- A linked object definition together with the unit that defines it. -/
structure GlobalDef where
  unit : String
  global : TGlobal

/-- The linked program: the symbol table, the interned string pools in link
order, and the entry definition. -/
structure WholeProgram where
  /-- Every function definition under its link name. -/
  funcs : List (String × FuncDef)
  /-- Every object definition under its link name. -/
  globals : List (String × GlobalDef)
  /-- Each unit's interned string literal pool, in link order. -/
  strings : List (String × List (List Nat))
  /-- The entry definition named `main`. -/
  main : FuncDef

/-- A link failure, named for the rule it breaks. -/
inductive LinkError where
  /-- A name with neither a project-side definition nor a library
  registration. -/
  | missingSymbol (name where_ : String)
  /-- Two definitions with one link name: the spelling and both units. -/
  | duplicateDefinition (name firstUnit secondUnit : String)
  /-- A declaration that does not have its definition's type: the spelling,
  the declaring unit and the defining unit. -/
  | signatureMismatch (name declaredBy definedBy : String)
  /-- No non-`static` definition named `main`. -/
  | noEntry
deriving Repr, DecidableEq

namespace LinkError

/-- The failure as one line. -/
def render : LinkError → String
  | .missingSymbol n w => s!"missing symbol {n} (referenced by {w})"
  | .duplicateDefinition n a b => s!"duplicate definition {n} ({a}, {b})"
  | .signatureMismatch n a b =>
      s!"signature mismatch for {n} ({a} declares, {b} defines)"
  | .noEntry => "no entry point main"

end LinkError

/-- The link name of a definition: a `static` definition is unit-local and is
keyed by its unit, a non-`static` definition keeps its C spelling. -/
def linkName (unit : String) (static : Bool) (name : String) : String :=
  if static then unit ++ "." ++ name else name

/-! ## Resolution -/

/-- The function a spelling in `unit` resolves to: the unit's own `static`
definition first, then a non-`static` definition of that spelling. -/
def lookupFunc (funcs : List (String × FuncDef)) (unit name : String) :
    Option FuncDef :=
  match funcs.find? (fun e => e.1 = linkName unit true name) with
  | some e => some e.2
  | none => (funcs.find? (fun e => e.1 = name)).map (fun e => e.2)

/-- The object a spelling in `unit` resolves to, with the same rule. -/
def lookupGlobal (globals : List (String × GlobalDef)) (unit name : String) :
    Option GlobalDef :=
  match globals.find? (fun e => e.1 = linkName unit true name) with
  | some e => some e.2
  | none => (globals.find? (fun e => e.1 = name)).map (fun e => e.2)

namespace WholeProgram

/-- The function `name` in `unit` resolves to. -/
def funcOf? (p : WholeProgram) (unit name : String) : Option FuncDef :=
  lookupFunc p.funcs unit name

/-- The object `name` in `unit` resolves to. -/
def globalOf? (p : WholeProgram) (unit name : String) : Option GlobalDef :=
  lookupGlobal p.globals unit name

end WholeProgram

/-- The spellings of the registered external inventory. -/
def registered (name : String) : Bool :=
  Sealean.Extern.rows.any (fun r => r.sym.toString = name)

/-- Whether a declaration's type is the definition's function type. -/
def funcSignatureMatches (f : TFunc) (ty : CTy) : Bool :=
  ty == .func f.ret (f.params.map (fun p => p.2)) f.variadic

/-- Whether a unit declares `name` in the function (`func = true`) or the
object namespace. A declaration may live in any unit of the program: the same
library symbol is one declaration repeated. -/
def declaredBy (units : List Unit) (func : Bool) (name : String) : Bool :=
  units.any fun u =>
    u.typed.decls.any fun d =>
      match d, func with
      | .func n _, true => n = name
      | .global n _, false => n = name
      | _, _ => false

/-! ## References a body makes -/

mutual

/-- The `(spelling, is a function designator)` pairs an expression names. A
library designator is not a project symbol and contributes nothing. -/
def refsExpr : TExpr → List (String × Bool)
  | .ident n .func _ => [(n, true)]
  | .ident n .global _ => [(n, false)]
  | .ident _ _ _ => []
  | .intConst _ _ => []
  | .strLit _ _ => []
  | .generic e _ => refsExpr e
  | .subscript b i _ => refsExpr b ++ refsExpr i
  | .call c args _ _ => refsExpr c ++ refsExprs args
  | .member b _ _ _ _ _ _ => refsExpr b
  | .memberPtr b _ _ _ _ _ _ => refsExpr b
  | .postIncr e _ => refsExpr e
  | .postDecr e _ => refsExpr e
  | .compound _ inits => refsInits inits
  | .unary _ e _ => refsExpr e
  | .sizeofType _ => []
  | .sizeofExpr e _ => refsExpr e
  | .cast _ e => refsExpr e
  | .binary _ l r _ => refsExpr l ++ refsExpr r
  | .cond c a b _ => refsExpr c ++ refsExpr a ++ refsExpr b
  | .condGNU c b _ => refsExpr c ++ refsExpr b
  | .assign _ l r _ => refsExpr l ++ refsExpr r
  | .comma l r _ => refsExpr l ++ refsExpr r
  | .stmtExpr body value _ => refsStmts body ++ refsOptExpr value

/-- The pairs a list of expressions names. -/
def refsExprs : List TExpr → List (String × Bool)
  | [] => []
  | e :: es => refsExpr e ++ refsExprs es

/-- The pairs a statement names, including its nested declarations'
initialisers. -/
def refsStmt : TStmt → List (String × Bool)
  | .block ss => refsStmts ss
  | .decl ds => refsDecls ds
  | .expr e => refsExpr e
  | .null => []
  | .ifThen c t e => refsExpr c ++ refsStmt t ++ refsOptStmt e
  | .switch c body => refsExpr c ++ refsStmt body
  | .while c body => refsExpr c ++ refsStmt body
  | .doWhile body c => refsStmt body ++ refsExpr c
  | .forLoop init cond post body =>
      refsOptStmt init ++ refsOptExpr cond ++ refsOptExpr post ++ refsStmt body
  | .label _ body => refsStmt body
  | .case _ body => refsStmt body
  | .default body => refsStmt body
  | .goto _ => []
  | .continue => []
  | .break => []
  | .return e => refsOptExpr e

/-- The pairs a list of statements names. -/
def refsStmts : List TStmt → List (String × Bool)
  | [] => []
  | s :: ss => refsStmt s ++ refsStmts ss

/-- The pairs a statement's declarations' initialisers name. -/
def refsDecls : List (String × CTy × Option TInit) → List (String × Bool)
  | [] => []
  | (_, _, some i) :: ds => refsInit i ++ refsDecls ds
  | (_, _, none) :: ds => refsDecls ds

/-- The pairs an initialiser names. -/
def refsInit : TInit → List (String × Bool)
  | .expr e => refsExpr e
  | .list items => refsInits items

/-- The pairs a list of initialisers names. -/
def refsInits : List TInit → List (String × Bool)
  | [] => []
  | i :: is => refsInit i ++ refsInits is

/-- The pairs an optional expression names. -/
def refsOptExpr : Option TExpr → List (String × Bool)
  | some e => refsExpr e
  | none => []

/-- The pairs an optional statement names. -/
def refsOptStmt : Option TStmt → List (String × Bool)
  | some s => refsStmt s
  | none => []

end

/-- Every pair the unit's function bodies and global initialisers name. -/
def refsUnit (u : Unit) : List (String × Bool) :=
  u.typed.funcs.flatMap (fun f => refsStmt f.body) ++
    u.typed.globals.flatMap fun g =>
      match g.init with
      | some i => refsInit i
      | none => []

/-! ## The link -/

/-- Every definition's link name and defining unit, in link order. -/
def defNames (units : List Unit) : List (String × String) :=
  units.flatMap fun u =>
    u.typed.funcs.map (fun f => (linkName u.name f.static f.name, u.name)) ++
      u.typed.globals.map (fun g => (linkName u.name g.static g.name, u.name))

/-- The first link name defined twice: the spelling, the earlier defining unit
and the later one. -/
def findDuplicate : List (String × String) → Option (String × String × String)
  | [] => none
  | (n, u) :: rest =>
      match rest.find? (fun e => e.1 = n) with
      | some e => some (n, u, e.2)
      | none => findDuplicate rest

/-- The functions of the unit under their link names, in unit order. -/
def unitFuncs (u : Unit) : List (String × FuncDef) :=
  u.typed.funcs.map (fun f =>
    (linkName u.name f.static f.name, { unit := u.name, func := f }))

/-- The objects of the unit under their link names, in unit order. -/
def unitGlobals (u : Unit) : List (String × GlobalDef) :=
  u.typed.globals.map (fun g =>
    (linkName u.name g.static g.name, { unit := u.name, global := g }))

/-- The unit's first declaration that does not link: a declaration of a
project-side definition that disagrees with it, or a declaration with no
project-side definition whose spelling is not registered. -/
def declProblem (funcs : List (String × FuncDef))
    (globals : List (String × GlobalDef)) (u : Unit) : Option LinkError :=
  u.typed.decls.findSome? fun d =>
    match d with
    | .func n ty =>
        match lookupFunc funcs u.name n with
        | some f =>
            if funcSignatureMatches f.func ty then none
            else some (.signatureMismatch n u.name f.unit)
        | none =>
            if registered n then none else some (.missingSymbol n u.name)
    | .global n ty =>
        match lookupGlobal globals u.name n with
        | some g =>
            if g.global.ty == ty then none
            else some (.signatureMismatch n u.name g.unit)
        | none =>
            if registered n then none else some (.missingSymbol n u.name)

/-- The unit's first reference with neither a definition nor a declaration. -/
def refProblem (units : List Unit) (funcs : List (String × FuncDef))
    (globals : List (String × GlobalDef)) (u : Unit) : Option LinkError :=
  (refsUnit u).findSome? fun r =>
    match r.2 with
    | true =>
        if (lookupFunc funcs u.name r.1).isSome ||
            declaredBy units true r.1 then none
        else some (.missingSymbol r.1 u.name)
    | false =>
        if (lookupGlobal globals u.name r.1).isSome ||
            declaredBy units false r.1 then none
        else some (.missingSymbol r.1 u.name)

/-- Link the units into one program.

The first failure in link order is reported: a duplicated definition, then a
declaration that does not link, then a reference that does not resolve, then a
missing entry. -/
def link (units : List Unit) : Except LinkError WholeProgram :=
  let funcs := units.flatMap unitFuncs
  let globals := units.flatMap unitGlobals
  match findDuplicate (defNames units) with
  | some (n, a, b) => .error (.duplicateDefinition n a b)
  | none =>
      match units.findSome? (fun u => declProblem funcs globals u) with
      | some e => .error e
      | none =>
          match units.findSome? (fun u => refProblem units funcs globals u) with
          | some e => .error e
          | none =>
              match funcs.find? (fun e => e.1 = "main") with
              | some e =>
                  .ok { funcs := funcs
                        globals := globals
                        strings := units.map (fun u => (u.name, u.typed.strings))
                        main := e.2 }
              | none => .error .noEntry

/-! ## The pinned closure -/

/-- The eighteen admitted units of `c/newuidmap/admission/closure.tsv`, in that
file's row order. -/
def closureUnits : List String :=
  ["newuidmap", "get_pid", "getdef", "idmapping", "fprintf", "myname",
   "pwmem", "shadowlog", "seprintf", "stprintf", "subordinateio",
   "write_full", "xgetpwnam", "xgetpwuid", "commonio", "open", "nss",
   "aprintf"]

/-- The eighteen `tu`/`admit` subjects of `c/newuidmap/admission/target.tsv`, in
that file's row order. -/
def targetUnits : List String :=
  ["aprintf", "commonio", "fprintf", "get_pid", "getdef", "idmapping",
   "myname", "newuidmap", "nss", "open", "pwmem", "seprintf", "shadowlog",
   "stprintf", "subordinateio", "write_full", "xgetpwnam", "xgetpwuid"]

theorem closureUnits_length : closureUnits.length = 18 := rfl

theorem closureUnits_nodup : closureUnits.Nodup := by decide

/-- The link table, spelled out: the closure constant is exactly these
eighteen names. -/
theorem closureUnits_eq_pinned : closureUnits =
    ["newuidmap", "get_pid", "getdef", "idmapping", "fprintf", "myname",
     "pwmem", "shadowlog", "seprintf", "stprintf", "subordinateio",
     "write_full", "xgetpwnam", "xgetpwuid", "commonio", "open", "nss",
     "aprintf"] := rfl

/-- Every admitted unit of `target.tsv` is in the link table. -/
theorem targetUnits_subset :
    targetUnits.all (fun u => closureUnits.contains u) = true := by decide

/-- Every unit of the link table is an admitted unit of `target.tsv`: the two
tables name one set of eighteen units. -/
theorem closureUnits_subset :
    closureUnits.all (fun u => targetUnits.contains u) = true := by decide

#guard closureUnits.length == 18

#guard closureUnits.eraseDups.length == 18

#guard closureUnits ==
  ["newuidmap", "get_pid", "getdef", "idmapping", "fprintf", "myname",
   "pwmem", "shadowlog", "seprintf", "stprintf", "subordinateio",
   "write_full", "xgetpwnam", "xgetpwuid", "commonio", "open", "nss",
   "aprintf"]

#guard targetUnits.length == 18

#guard targetUnits.eraseDups.length == 18

#guard targetUnits.all (fun u => closureUnits.contains u)

#guard closureUnits.all (fun u => targetUnits.contains u)

/-! ## Axiom report -/

#print axioms closureUnits_length
#print axioms closureUnits_nodup
#print axioms closureUnits_eq_pinned
#print axioms targetUnits_subset
#print axioms closureUnits_subset

end Sealean.C.Source.Admission
