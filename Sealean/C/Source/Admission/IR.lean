/-
The typed intermediate representation of an admitted unit.

Every node carries its resolved `CTy`, so the execution and link slices can
walk the tree without re-checking `Cabs`. A member access carries the record
tag, the member name, its byte offset and, for a bitfield, the storage unit's
bit offset and width. A string literal carries its index into the unit's
interned byte pool. A call records whether its callee was a function designator
(direct) or a value of function-pointer type (indirect).

There is one constructor per admitted `Cabs` form and no generic escape hatch:
a form the checker does not admit has no IR node, because the checker refuses
it before a typed tree exists.
-/
import Sealean.C.Source.Admission.Types

namespace Sealean.C.Source.Admission

/-- What an identifier resolved to. -/
inductive IdentKind where
  | local
  | global
  | func
  | libFunc
  | enumConst
deriving Repr, DecidableEq, BEq

/-- The unary operators the checker admits. -/
inductive TUnOp where
  | address
  | indirection
  | plus
  | minus
  | not
  | bnot
deriving Repr, DecidableEq, BEq

/-- The binary operators the checker admits. -/
inductive TBOp where
  | mul | div | mod | add | sub | shl | shr
  | lt | gt | le | ge | eq | ne
  | band | bxor | bor | and | or
deriving Repr, DecidableEq, BEq

/-- The assignment forms the checker admits: plain and the compound forms the
closure uses. -/
inductive TAssignOp where
  | assign | add | sub | mul | div | mod | shl | shr | band | bxor | bor
deriving Repr, DecidableEq, BEq

/-- Whether a call's callee was a function designator or a function-pointer
value. -/
inductive CallKind where
  | direct
  | indirect
deriving Repr, DecidableEq, BEq

/- A typed expression. Every node's `CTy` is the type the C rules give it. -/
mutual

inductive TExpr where
  /-- A variable, function or library designator, or an enum constant's name. -/
  | ident (name : String) (kind : IdentKind) (ty : CTy)
  /-- An integer or character constant. -/
  | intConst (value : Int) (ty : CTy)
  /-- A string literal, by index into the unit's interned bytes. -/
  | strLit (index : Nat) (ty : CTy)
  /-- A `_Generic` selection, already resolved to its selected arm. -/
  | generic (selected : TExpr) (ty : CTy)
  /-- `base[index]`; the element type is `ty`. -/
  | subscript (base index : TExpr) (ty : CTy)
  /-- A call; `kind` records whether the callee was a designator. -/
  | call (callee : TExpr) (args : List TExpr) (kind : CallKind) (ty : CTy)
  /-- `base.field`, with the member's offset and bitfield geometry. -/
  | member (base : TExpr) (record field : String) (offset : Nat)
      (bitOffset : Option Nat) (bitWidth : Option Nat) (ty : CTy)
  /-- `base->field`. -/
  | memberPtr (base : TExpr) (record field : String) (offset : Nat)
      (bitOffset : Option Nat) (bitWidth : Option Nat) (ty : CTy)
  /-- Post-increment and post-decrement. -/
  | postIncr (e : TExpr) (ty : CTy)
  | postDecr (e : TExpr) (ty : CTy)
  /-- A compound literal of `ty` with its positional entries. -/
  | compound (ty : CTy) (inits : List TInit)
  /-- A unary operator; `ty` is the result type. -/
  | unary (op : TUnOp) (e : TExpr) (ty : CTy)
  /-- `sizeof` of a type, whose result type is the target's `size_t`. -/
  | sizeofType (operand : CTy)
  /-- `sizeof` of an expression, which is not evaluated. -/
  | sizeofExpr (e : TExpr) (operandTy : CTy)
  /-- A cast. -/
  | cast (to : CTy) (e : TExpr)
  /-- A binary operator. -/
  | binary (op : TBOp) (lhs rhs : TExpr) (ty : CTy)
  /-- `c ? a : b`. -/
  | cond (c a b : TExpr) (ty : CTy)
  /-- The GNU `c ?: b`. -/
  | condGNU (c b : TExpr) (ty : CTy)
  /-- An assignment. -/
  | assign (op : TAssignOp) (lhs rhs : TExpr) (ty : CTy)
  /-- The comma operator. -/
  | comma (lhs rhs : TExpr) (ty : CTy)
  /-- A GNU statement expression; `value` is the last expression statement's
  value when the block ends in one. -/
  | stmtExpr (body : List TStmt) (value : Option TExpr) (ty : CTy)

/-- A typed statement. Labels, cases and gotos keep their spellings and values
so a body's control flow stays inside the function. -/
inductive TStmt where
  | block (stmts : List TStmt)
  | decl (decls : List (String × CTy × Option TInit))
  | expr (e : TExpr)
  | null
  | ifThen (c : TExpr) (thenBr : TStmt) (elseBr : Option TStmt)
  | switch (c : TExpr) (body : TStmt)
  | while (c : TExpr) (body : TStmt)
  | doWhile (body : TStmt) (c : TExpr)
  | forLoop (init : Option TStmt) (cond : Option TExpr) (post : Option TExpr) (body : TStmt)
  | label (name : String) (body : TStmt)
  | case (value : Int) (body : TStmt)
  | default (body : TStmt)
  | goto (label : String)
  | continue
  | break
  | return (e : Option TExpr)

/-- A typed initializer: a single expression, or a positional aggregate list.
Designators are refused by the checker, so a list has no per-entry index. -/
inductive TInit where
  | expr (e : TExpr)
  | list (items : List TInit)

end

/-- A function definition. -/
structure TFunc where
  name : String
  ret : CTy
  params : List (String × CTy)
  variadic : Bool
  body : TStmt
  static : Bool

/-- A file-scope object definition. -/
structure TGlobal where
  name : String
  ty : CTy
  init : Option TInit
  static : Bool

/-- A declaration with no body: an extern function or an extern object. -/
inductive TDecl where
  | func (name : String) (ty : CTy)
  | global (name : String) (ty : CTy)

/-- A record's packed member as the IR records it. -/
structure TRecordField where
  name : String
  offset : Nat
  ty : CTy
  bitOffset : Option Nat
  bitWidth : Option Nat
deriving Repr

/-- A record definition with its packed member table. -/
structure TRecord where
  name : String
  size : Nat
  align : Nat
  fields : List TRecordField
deriving Repr

/-- An enum tag and its enumerators' values. -/
structure TEnum where
  tag : String
  base : CTy
  constants : List (String × Int)
deriving Repr

/-- One admitted unit: its definitions, declarations and symbol tables, with
the interned string pool and the construct census the driver prints. -/
structure TypedUnit where
  unit : String
  funcs : List TFunc
  globals : List TGlobal
  decls : List TDecl
  typedefs : List (String × CTy)
  records : List TRecord
  enums : List TEnum
  /-- Interned string literal bytes, in first-occurrence order. -/
  strings : List (List Nat)
  /-- Expression construct census, `(Cabs constructor, visits)`, sorted. -/
  exprCounts : List (String × Nat)
  /-- Statement construct census, `(Cabs constructor, visits)`, sorted. -/
  stmtCounts : List (String × Nat)

namespace TypedUnit

/-- The total of the expression census. -/
def exprTotal (u : TypedUnit) : Nat :=
  u.exprCounts.foldl (fun n p => n + p.2) 0

/-- The total of the statement census. -/
def stmtTotal (u : TypedUnit) : Nat :=
  u.stmtCounts.foldl (fun n p => n + p.2) 0

end TypedUnit

/-! Light projections the link and execution slices use. -/

namespace TExpr

/-- The expression's resolved type. -/
def ty : TExpr → CTy
  | .ident _ _ t => t
  | .intConst _ t => t
  | .strLit _ t => t
  | .generic _ t => t
  | .subscript _ _ t => t
  | .call _ _ _ t => t
  | .member _ _ _ _ _ _ t => t
  | .memberPtr _ _ _ _ _ _ t => t
  | .postIncr _ t => t
  | .postDecr _ t => t
  | .compound t _ => t
  | .unary _ _ t => t
  | .sizeofType _ => .u64
  | .sizeofExpr _ _ => .u64
  | .cast t _ => t
  | .binary _ _ _ t => t
  | .cond _ _ _ t => t
  | .condGNU _ _ t => t
  | .assign _ _ _ t => t
  | .comma _ _ t => t
  | .stmtExpr _ _ t => t

end TExpr

namespace TStmt

/-- Whether the statement is a jump or label, for a body census. -/
def isJump : TStmt → Bool
  | .goto _ | .continue | .break | .return _ => true
  | _ => false

end TStmt

end Sealean.C.Source.Admission
