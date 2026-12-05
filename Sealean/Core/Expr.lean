/-
The typed core expressions of the admitted C subset. Expressions are pure and
side-effect free, as in Clight: every effect is a statement, so the evaluation
order of an expression is fully determined by its syntax and the semantics.

An `LValue` names a storage location for reading (via `addrOf`, `deref`,
`index` or `field`) and writing (via `assign`). Locals are registers and cannot
have their address taken; an attempt faults.
-/

import Sealean.Core.Val
import Sealean.Core.Ty

namespace Sealean

mutual

/-- A storage location. `.local` names a register-like local; `.deref`,
`.index` and `.field` name bytes in the heap. A field carries the byte offset a
front end computed for it and the field's type. -/
inductive LValue where
  | local (x : VarName)
  | deref (p : Expr) (t : Ty)
  | index (arr : Expr) (idx : Expr) (t : Ty)
  | field (base : LValue) (off : Offset) (t : Ty)
deriving Repr

/-- A typed expression. `arith`/`unop` carry the C type the operation is
performed at; `cmp` produces a boolean. -/
inductive Expr where
  | const (v : Val) (t : Ty)
  | var (x : VarName) (t : Ty)
  | deref (p : Expr) (t : Ty)
  | addrOf (lv : LValue)
  | unop (op : Val.UnOp) (e : Expr) (t : Ty)
  | arith (op : Val.ArithOp) (a b : Expr) (t : Ty)
  | cmp (op : Val.CmpOp) (a b : Expr)
  | andThen (a b : Expr)
  | orElse (a b : Expr)
  | cast (e : Expr) (t : Ty)
  | sizeof (t : Ty)
  | alignof (t : Ty)
deriving Repr

end

namespace LValue

/-- The type of the stored value. A local's type is not tracked here because a
local has no address; `assign` to a local takes the value's own type. -/
def ty : LValue → Ty
  | .local _ => .void
  | .deref _ t => t
  | .index _ _ t => t
  | .field _ _ t => t

end LValue

namespace Expr

/-- The type an expression is classified at. -/
def ty : Expr → Ty
  | .const _ t => t
  | .var _ t => t
  | .deref _ t => t
  | .addrOf lv => .ptr lv.ty
  | .unop _ _ t => t
  | .arith _ _ _ t => t
  | .cmp _ _ _ => .bool
  | .andThen _ _ => .bool
  | .orElse _ _ => .bool
  | .cast _ t => t
  | .sizeof _ => .u64
  | .alignof _ => .u64

end Expr

end Sealean
