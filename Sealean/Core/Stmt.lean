/-
Typed core statements and functions: the Clight-shaped form the semantics
interprets and contracts are stated over.
-/

import Sealean.Core.Expr
import Sealean.Core.Ty

namespace Sealean

/-- A function parameter. -/
structure Param where
  name : String
  ty : Ty
deriving Repr, DecidableEq

mutual

/-- A statement. `while` is structured (unlike Clight's `Sloop`), with `break`
and `continue` defined against it. `block` scopes a nested statement. `call`
evaluates its arguments left to right, runs the callee, and binds the result
into `dest` when it names one. -/
inductive Stmt where
  | skip
  | seq (a b : Stmt)
  | assign (lv : LValue) (rhs : Expr)
  | ite (c : Expr) (then_ else_ : Stmt)
  | while (c : Expr) (body : Stmt)
  | block (s : Stmt)
  | ret (e : Option Expr)
  | break
  | continue
  | call (f : Func) (args : List Expr) (dest : Option VarName)
deriving Repr

/-- A function: name, parameters, result type, and body. Parameters are bound
in the local environment at entry; their addresses are not available. -/
structure Func where
  name : String
  params : List Param
  ret : Ty
  body : Stmt
deriving Repr

end

end Sealean
