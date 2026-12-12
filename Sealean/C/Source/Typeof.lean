/-
The `typeof(expr)` type form and the local declaration that uses it.

The importer supplies the operand as an untyped source expression at a
`typeof` syntax node; this module resolves the operand with the existing
annotation algorithm `inferExpr` and requires the annotated expression to pass
`checkExpr`, so the resolved type is the operand's `ExprTyping` type rather
than a guessed spelling. A `typeof`-typed local carries the form and its
initializer; the check accepts only when the initializer's inferred expression
checks and its type is assignable to the resolved type, and refuses otherwise.
The resolved `STy` embeds in the object model through `ofSTy`.
-/

import Sealean.C.Source.Typing
import Sealean.C.Source.Abi

namespace Sealean.C.Source

open Sealean.C.Obj

/-- A type form: a named source type, or the type of an operand expression. -/
inductive TypeForm where
  /-- A type written by name in the source subset. -/
  | named (t : STy)
  /-- The type of an expression, `typeof e`. -/
  | typeof (e : UExpr)
deriving Repr, DecidableEq

/-- A local declaration whose declared type is a type form. -/
structure TypeofLocal where
  name : VarName
  form : TypeForm
  init : UExpr
deriving Repr

/-- The importer's interface: the local's name, the `typeof` operand the
syntax node carries, and the initializer. -/
structure TypeofImport where
  name : VarName
  operand : UExpr
  init : UExpr
deriving Repr

/-- The local declaration an importer entry denotes. -/
def TypeofImport.toLocal (i : TypeofImport) : TypeofLocal :=
  { name := i.name, form := .typeof i.operand, init := i.init }

/-- Resolve a type form in an environment. A named type is itself; a `typeof`
form infers the operand and accepts only an annotated expression that checks.
A failure is an error, never a guessed type. -/
def resolveType (Γ : EnvT) : TypeForm → Except String STy
  | .named t => .ok t
  | .typeof e =>
      match inferExpr Γ e with
      | .error msg => .error msg
      | .ok e' =>
          if checkExpr Γ e' then .ok e'.ty
          else .error "typeof operand does not type-check"

/-- Check a `typeof`-typed local: resolve its form, infer its initializer, and
accept only a checking initializer whose type is assignable to the resolved
type. A refusal is a check failure, never a guessed type. -/
def checkTypeofLocal (Γ : EnvT) (l : TypeofLocal) : Except String STy :=
  match resolveType Γ l.form with
  | .error msg => .error msg
  | .ok t =>
      match inferExpr Γ l.init with
      | .error msg => .error msg
      | .ok e =>
          if checkExpr Γ e && assignable e.ty t then .ok t
          else .error "initializer is not assignable to the resolved type"

/-! ## Approved statements

The statements below are the checked form of the typing rule above. -/

theorem resolveType_named (Γ : EnvT) (t : STy) : resolveType Γ (.named t) = .ok t := by
  rfl

theorem resolveType_typeof {Γ : EnvT} {e : UExpr} {e' : SExpr}
    (h : inferExpr Γ e = .ok e') (hc : checkExpr Γ e' = true) :
    resolveType Γ (.typeof e) = .ok e'.ty := by
  simp [resolveType, h, hc]

theorem resolveType_sound {Γ : EnvT} {e : UExpr} {t : STy}
    (h : resolveType Γ (.typeof e) = .ok t) :
    ∃ e', inferExpr Γ e = .ok e' ∧ t = e'.ty ∧ ExprTyping Γ e' e'.ty := by
  cases he : inferExpr Γ e with
  | error msg =>
      simp only [resolveType, he] at h
      cases h
  | ok e0 =>
      cases hc : checkExpr Γ e0 with
      | false =>
          simp only [resolveType, he, hc] at h
          cases h
      | true =>
          simp only [resolveType, he, hc] at h
          injection h with ht
          exact ⟨e0, rfl, ht.symm, checkExpr_sound Γ e0 hc⟩

theorem checkTypeofLocal_sound {Γ : EnvT} {l : TypeofLocal} {t : STy}
    (h : checkTypeofLocal Γ l = .ok t) :
    resolveType Γ l.form = .ok t ∧
      ∃ e, inferExpr Γ l.init = .ok e ∧ ExprTyping Γ e e.ty ∧ Assignable e.ty t := by
  cases hr : resolveType Γ l.form with
  | error msg =>
      simp only [checkTypeofLocal, hr] at h
      cases h
  | ok t0 =>
      cases hi : inferExpr Γ l.init with
      | error msg =>
          simp only [checkTypeofLocal, hr, hi] at h
          cases h
      | ok e0 =>
          cases hc : (checkExpr Γ e0 && assignable e0.ty t0) with
          | false =>
              simp only [checkTypeofLocal, hr, hi, hc] at h
              cases h
          | true =>
              simp only [checkTypeofLocal, hr, hi, hc] at h
              injection h with ht0
              have hc' : checkExpr Γ e0 = true ∧ assignable e0.ty t0 = true := by
                simpa only [Bool.and_eq_true] using hc
              refine ⟨congrArg Except.ok ht0, ⟨e0, rfl, checkExpr_sound Γ e0 hc'.1,
                ht0 ▸ assignable_sound hc'.2⟩⟩

theorem checkTypeofLocal_typeof {Γ : EnvT} {l : TypeofLocal} {e : UExpr} {t : STy}
    (hform : l.form = .typeof e) (h : checkTypeofLocal Γ l = .ok t) :
    ∃ e', inferExpr Γ e = .ok e' ∧ t = e'.ty ∧ ExprTyping Γ e' e'.ty := by
  cases hr : resolveType Γ l.form with
  | error msg =>
      simp only [checkTypeofLocal, hr] at h
      cases h
  | ok t0 =>
      cases hi : inferExpr Γ l.init with
      | error msg =>
          simp only [checkTypeofLocal, hr, hi] at h
          cases h
      | ok e0 =>
          cases hc : (checkExpr Γ e0 && assignable e0.ty t0) with
          | false =>
              simp only [checkTypeofLocal, hr, hi, hc] at h
              cases h
          | true =>
              simp only [checkTypeofLocal, hr, hi, hc] at h
              have ht0 : t0 = t := by simpa using h
              have hchar : resolveType Γ (.typeof e) = .ok t0 := by
                rw [← hform]
                exact hr
              obtain ⟨e', he', ht, hty⟩ := resolveType_sound hchar
              exact ⟨e', he', ht0.symm.trans ht, hty⟩

theorem checkTypeofImport_sound {Γ : EnvT} {i : TypeofImport} {t : STy}
    (h : checkTypeofLocal Γ i.toLocal = .ok t) :
    (∃ e, inferExpr Γ i.operand = .ok e ∧ t = e.ty ∧ ExprTyping Γ e e.ty) ∧
      ∃ e, inferExpr Γ i.init = .ok e ∧ ExprTyping Γ e e.ty ∧ Assignable e.ty t := by
  have hform : i.toLocal.form = .typeof i.operand := rfl
  exact ⟨checkTypeofLocal_typeof hform h, (checkTypeofLocal_sound h).2⟩

theorem checkTypeofLocal_objTy {Γ : EnvT} {l : TypeofLocal} {t : STy}
    (_h : checkTypeofLocal Γ l = .ok t) :
    Obj.sizeOf (ofSTy t) = STy.sizeOf t ∧ Obj.alignOf (ofSTy t) = STy.alignOf t :=
  ⟨ofSTy_size t, ofSTy_align t⟩

end Sealean.C.Source
