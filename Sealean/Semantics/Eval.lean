/-
Expression evaluation: pure, left-to-right, and total into `Except Fault`. The
operational semantics of statements calls these functions, so every expression
form has exactly one evaluation order.

An lvalue address is `(block, byte offset)`; index addresses are formed by
scaled pointer addition, so they obey the same block and one-past rules. A field
address is its base object's address plus the field's byte offset.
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
  | .index arr idx t =>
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
                      match m.ptrAdd (.ptr b o)
                          (idx.ty.interpret k * (Ty.sizeOf t : Int)) with
                      | .ok (.ptr b' o') => .ok (b', o')
                      | .ok _ => .error .undefinedValue
                      | .error f => .error f
                  | _ => .error .undefinedValue
              | _ => .error .undefinedValue
  | .field base off _ =>
      match evalAddr env m base with
      | .error f => .error f
      | .ok (b, o) => .ok (b, o + off)

end

/-- Evaluate an argument list left to right, stopping at the first fault. -/
def evalExprs (env : Env) (m : Mem) : List Expr → Except Fault (List Val)
  | [] => .ok []
  | e :: es =>
      match evalExpr env m e with
      | .error f => .error f
      | .ok v =>
          match evalExprs env m es with
          | .error f => .error f
          | .ok vs => .ok (v :: vs)

private theorem except_bind_ok {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a : Except ε α).bind f = f a := rfl

private theorem except_bind_error {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e : Except ε α).bind f = Except.error e := rfl

private theorem except_map_ok {ε α β : Type} (a : α) (f : α → β) :
    (Except.ok a : Except ε α).map f = Except.ok (f a) := rfl

private theorem except_map_error {ε α β : Type} (e : ε) (f : α → β) :
    (Except.error e : Except ε α).map f = Except.error e := rfl

/-- Appending one expression evaluates the prefix first and the new expression
last: the value list is the prefix's values followed by the last value. -/
theorem evalExprs_append_singleton (env : Env) (m : Mem) (es : List Expr) (e : Expr) :
    evalExprs env m (es ++ [e]) =
      (evalExprs env m es).bind (fun vs => (evalExpr env m e).map (fun v => vs ++ [v])) := by
  induction es with
  | nil =>
      simp only [List.nil_append, evalExprs, except_bind_ok]
      cases evalExpr env m e with
      | error f => rfl
      | ok v => simp [except_map_ok]
  | cons a as ih =>
      simp only [List.cons_append, evalExprs]
      cases ha : evalExpr env m a with
      | error f => simp [except_bind_error]
      | ok v =>
          cases hs : evalExprs env m as with
          | error f => simp [hs, ih, except_bind_error]
          | ok vs =>
              simp only [hs, except_bind_ok, ih]
              cases he : evalExpr env m e with
              | error f => simp [except_map_error]
              | ok w => simp [except_map_ok, List.cons_append]

/-- Nested field access addresses the base object plus the sum of the offsets:
each field is a byte offset inside its base. -/
theorem evalAddr_field_field (env : Env) (m : Mem) (base : LValue) (off₁ : Offset)
    (t₁ : Ty) (off₂ : Offset) (t₂ : Ty) :
    evalAddr env m (.field (.field base off₁ t₁) off₂ t₂) =
      (evalAddr env m base).map (fun p => (p.1, p.2 + off₁ + off₂)) := by
  cases h : evalAddr env m base with
  | error f => simp [evalAddr, h, except_map_error]
  | ok p =>
      obtain ⟨b, o⟩ := p
      simp [evalAddr, h, except_map_ok, Nat.add_assoc]

/-- `a[i]` is `*(a + i)` in C's element units: the address is the base plus the
index value times the element size. -/
theorem evalAddr_index_scale (env : Env) (m : Mem) (arr idx : Expr) (t : Ty) (b : Block)
    (o : Offset) (i : Nat) (blk : Alloc)
    (harr : evalExpr env m arr = .ok (.ptr b o))
    (hidx : evalExpr env m idx = .ok (.int (i : Int)))
    (hint : idx.ty.interpret (i : Int) = (i : Int))
    (hblk : m.blocks b = some blk)
    (hin : o + i * Ty.sizeOf t ≤ blk.size) :
    evalAddr env m (.index arr idx t) = .ok (b, o + i * Ty.sizeOf t) := by
  have hcast : ((o + i * Ty.sizeOf t : Nat) : Int) =
      (o : Int) + idx.ty.interpret (i : Int) * (Ty.sizeOf t : Int) := by
    rw [hint]
    simp
  have hnonneg : ¬ ((o : Int) + idx.ty.interpret (i : Int) * (Ty.sizeOf t : Int)) < 0 := by
    rw [← hcast]
    exact Int.not_lt.2 (Int.natCast_nonneg _)
  have htoNat : ((o : Int) + idx.ty.interpret (i : Int) * (Ty.sizeOf t : Int)).toNat =
      o + i * Ty.sizeOf t := by
    rw [← hcast]
    exact Int.toNat_natCast _
  simp [evalAddr, harr, hidx, Mem.ptrAdd, hblk, hnonneg, htoNat, hin]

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

/-- An lvalue whose form is anything but a bare local name: a dereference, an
index, or a field, with any base. This predicate alone does not assert that
the lvalue has a heap address; a field of a local is admitted here and still
faults `addressOfLocal` through `evalAddr`. -/
inductive LValue.IsNonlocal : LValue → Prop
  | deref (p : Expr) (t : Ty) : IsNonlocal (.deref p t)
  | index (a i : Expr) (t : Ty) : IsNonlocal (.index a i t)
  | field (b : LValue) (o : Offset) (t : Ty) : IsNonlocal (.field b o t)

instance : DecidablePred LValue.IsNonlocal
  | .local _ => isFalse (fun h => by cases h)
  | .deref p t => isTrue (.deref p t)
  | .index a i t => isTrue (.index a i t)
  | .field b o t => isTrue (.field b o t)

theorem LValue.isNonlocal_local_iff (x : VarName) :
    LValue.IsNonlocal (.local x) ↔ False := by
  constructor
  · intro h
    cases h
  · intro h
    exact h.elim

end Sealean
