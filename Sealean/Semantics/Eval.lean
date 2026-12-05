/-
Expression evaluation: pure, left-to-right, and total into `Except Fault`. The
operational semantics of statements calls these functions, so every expression
form has exactly one evaluation order.

An lvalue address is `(block, byte offset)`; index addresses are formed by
pointer addition, so they obey the same block and one-past rules.
-/

import Sealean.Core.Expr
import Sealean.Core.Stmt
import Sealean.Core.Mem

namespace Sealean

mutual

/-- Evaluate an expression. -/
def evalExpr (env : Env) (m : Mem) : Expr → Except Fault Val
  | .const v _ => .ok v
  | .var x _ =>
      match env x with
      | some v => .ok v
      | none => .error .unboundVariable
  | .deref p t =>
      match evalExpr env m p with
      | .error f => .error f
      | .ok v =>
          match Chunk.ofTy? t with
          | none => .error .badChunk
          | some c =>
              match v with
              | .ptr b o => m.load c b o
              | _ => .error .undefinedValue
  | .addrOf lv =>
      match evalAddr env m lv with
      | .ok (b, o) => .ok (.ptr b o)
      | .error f => .error f
  | .unop op e t =>
      match evalExpr env m e with
      | .error f => .error f
      | .ok v => Val.unary t op v
  | .arith op a b t =>
      match evalExpr env m a with
      | .error f => .error f
      | .ok va =>
          match evalExpr env m b with
          | .error f => .error f
          | .ok vb => Val.arith t op va vb
  | .cmp op a b =>
      match evalExpr env m a with
      | .error f => .error f
      | .ok va =>
          match evalExpr env m b with
          | .error f => .error f
          | .ok vb => Val.compare a.ty op va vb
  | .andThen a b =>
      match evalExpr env m a with
      | .error f => .error f
      | .ok va =>
          match Val.truthy va with
          | .error f => .error f
          | .ok false => .ok (.int 0)
          | .ok true =>
              match evalExpr env m b with
              | .error f => .error f
              | .ok vb =>
                  match Val.truthy vb with
                  | .error f => .error f
                  | .ok r => .ok (.int (if r then 1 else 0))
  | .orElse a b =>
      match evalExpr env m a with
      | .error f => .error f
      | .ok va =>
          match Val.truthy va with
          | .error f => .error f
          | .ok true => .ok (.int 1)
          | .ok false =>
              match evalExpr env m b with
              | .error f => .error f
              | .ok vb =>
                  match Val.truthy vb with
                  | .error f => .error f
                  | .ok r => .ok (.int (if r then 1 else 0))
  | .cast e t =>
      match evalExpr env m e with
      | .error f => .error f
      | .ok v => Val.cast e.ty t v
  | .sizeof t => .ok (.int (Ty.sizeOf t))
  | .alignof t => .ok (.int (Ty.alignOf t))

/-- Evaluate an lvalue to the address it names. -/
def evalAddr (env : Env) (m : Mem) : LValue → Except Fault (Block × Offset)
  | .local _ => .error .addressOfLocal
  | .deref p _ =>
      match evalExpr env m p with
      | .error f => .error f
      | .ok v =>
          match v with
          | .ptr b o => .ok (b, o)
          | _ => .error .undefinedValue
  | .index arr idx _ =>
      match evalExpr env m arr with
      | .error f => .error f
      | .ok av =>
          match evalExpr env m idx with
          | .error f => .error f
          | .ok iv =>
              match av with
              | .ptr b o =>
                  match iv with
                  | .int k =>
                      match m.ptrAdd (.ptr b o) (idx.ty.interpret k) with
                      | .ok (.ptr b' o') => .ok (b', o')
                      | .ok _ => .error .undefinedValue
                      | .error f => .error f
                  | _ => .error .undefinedValue
              | _ => .error .undefinedValue

end

/-- Evaluate a condition: a concrete integer or pointer, interpreted at C truth
values. -/
def evalCond (env : Env) (m : Mem) (e : Expr) : Except Fault Bool :=
  match evalExpr env m e with
  | .error f => .error f
  | .ok v => Val.truthy v

/-- Store a value through an lvalue. Local assignment is handled by the
statement semantics directly; this function covers heap locations. -/
def storeLValue (env : Env) (m : Mem) (lv : LValue) (v : Val) : Except Fault Mem :=
  match evalAddr env m lv with
  | .error f => .error f
  | .ok (b, o) =>
      match Chunk.ofTy? lv.ty with
      | none => .error .badChunk
      | some c => m.store c b o v

end Sealean
