/-
The reachable source fragment: expression typing and execution agreement.

The admitted subset's typing judgment and evaluator agree on the forms the
translation unit reaches. Target types map to the LP64 core types with their
sizes, alignments and signedness; the integer promotion and the usual
arithmetic and conversion rules give the common type, and its operands are
assignable there, so a value converts to it. Literals type by value and
evaluate without touching the heap. Arithmetic, comparison, conditional,
`&&`, `||`, variable, `!` and index forms are related to their evaluation:
an index scales by the element type's size and accesses the element type's
chunk, and an eight-byte-aligned base with an eight-byte stride stays aligned,
so a `u64` element access is not misaligned. A store leaves every cell outside
the written chunk range unchanged. Early exits unwind `seq` and `loop`
continuations into the caller's frame, and a call statement is a real call, an
argument fault, or an unresolved-name fault. Concrete clauses instantiate each
family at the unit's values and at the excluded cases.
-/
import Sealean.C.Source.Syntax
import Sealean.C.Source.Typing
import Sealean.C.Source.Exec

namespace Sealean.C.Source.Fragment

def fragMem : Mem :=
  { blocks := fun b =>
      if b = 1 then
        some { size := 32,
               data := fun j => if j = 3 then .byte 7 else .undef,
               writable := fun _ => true }
      else none
    next := 2 }

example : fragMem.cell? 1 3 = some (.byte 7) := rfl

example : fragMem.cell? 1 16 = some .undef := rfl

theorem frag_target_facts :
    STy.void.target = Ty.void ∧
    STy.u8.target = Ty.u8 ∧
    STy.u64.target = Ty.u64 ∧
    STy.int.target = Ty.i32 ∧
    STy.long.target = Ty.i64 ∧
    (∀ t : STy, (STy.ptr t).target = Ty.ptr t.target) ∧
    Ty.sizeOf STy.void.target = 0 ∧ Ty.alignOf STy.void.target = 1 ∧
    Ty.sizeOf STy.u8.target = 1 ∧ Ty.alignOf STy.u8.target = 1 ∧
    Ty.sizeOf STy.u64.target = 8 ∧ Ty.alignOf STy.u64.target = 8 ∧
    Ty.sizeOf STy.int.target = 4 ∧ Ty.alignOf STy.int.target = 4 ∧
    Ty.sizeOf STy.long.target = 8 ∧ Ty.alignOf STy.long.target = 8 ∧
    (∀ t : STy, Ty.sizeOf (STy.ptr t).target = 8 ∧
      Ty.alignOf (STy.ptr t).target = 8) ∧
    Ty.isSigned STy.int.target = true ∧
    Ty.isSigned STy.long.target = true ∧
    Ty.isSigned STy.u8.target = false ∧
    Ty.isSigned STy.u64.target = false ∧
    Ty.isSigned (STy.ptr STy.void).target = false
    := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun t => rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, fun t => ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

example : STy.int.target ≠ STy.long.target := by decide

example : (STy.ptr STy.u8).target = Ty.ptr Ty.u8 := rfl

theorem frag_target_class_facts :
    (∀ t : STy, t.isIntegral = true → t.target.isInteger = true) ∧
    (∀ t : STy, t.isPointer = true → t.target.isPointer = true) ∧
    (∀ t : STy, t.isScalar = true → t.target.isScalar = true)
    := by
  refine ⟨?_, ?_, ?_⟩
  · intro t h
    cases t <;> simp_all [STy.isIntegral, STy.target, Ty.isInteger]
  · intro t h
    cases t <;> simp_all [STy.isPointer, STy.target, Ty.isPointer]
  · intro t h
    cases t <;>
      simp_all [STy.isScalar, STy.isIntegral, STy.isPointer, STy.target,
        Ty.isScalar, Ty.isInteger, Ty.isPointer]

example : STy.u64.isIntegral = true := rfl

example : STy.void.isScalar = false := rfl

theorem frag_chunk_ofTy_scalar :
    (∀ t : STy, t.isIntegral = true → ∃ c : Chunk, Chunk.ofTy? t.target = some c) ∧
    (∀ t : STy, t.isPointer = true → ∃ c : Chunk, Chunk.ofTy? t.target = some c)
    := by
  refine ⟨?_, ?_⟩
  · intro t h
    cases t with
    | void => simp [STy.isIntegral] at h
    | u8 => exact ⟨.u8, rfl⟩
    | u32 => exact ⟨.u32, rfl⟩
    | u64 => exact ⟨.u64, rfl⟩
    | int => exact ⟨.i32, rfl⟩
    | long => exact ⟨.i64, rfl⟩
    | ptr _ => simp [STy.isIntegral] at h
    | array _ _ => simp [STy.isIntegral] at h
    | struct _ _ _ => simp [STy.isIntegral] at h
  · intro t h
    cases t with
    | void => simp [STy.isPointer] at h
    | u8 => simp [STy.isPointer] at h
    | u32 => simp [STy.isPointer] at h
    | u64 => simp [STy.isPointer] at h
    | int => simp [STy.isPointer] at h
    | long => simp [STy.isPointer] at h
    | ptr _ => exact ⟨.ptr, rfl⟩
    | array _ _ => simp [STy.isPointer] at h
    | struct _ _ _ => simp [STy.isPointer] at h

example : Chunk.ofTy? STy.u64.target = some .u64 := rfl

example : Chunk.ofTy? STy.void.target = none := rfl

theorem frag_chunk_facts {t : STy} {c : Chunk}
    (h : Chunk.ofTy? t.target = some c) :
    c.size = Ty.sizeOf t.target ∧ c.align = Ty.sizeOf t.target
    := by
  cases t with
  | void => simp [STy.target, Chunk.ofTy?] at h
  | u8 => simp [STy.target, Chunk.ofTy?] at h; cases h; decide
  | u32 => simp [STy.target, Chunk.ofTy?] at h; cases h; decide
  | u64 => simp [STy.target, Chunk.ofTy?] at h; cases h; decide
  | int => simp [STy.target, Chunk.ofTy?] at h; cases h; decide
  | long => simp [STy.target, Chunk.ofTy?] at h; cases h; decide
  | ptr _ => simp [STy.target, Chunk.ofTy?] at h; cases h; simp [STy.target]
  | array _ _ => simp [STy.target, Chunk.ofTy?] at h
  | struct _ _ _ => simp [STy.target, Chunk.ofTy?] at h

example : Chunk.u64.size = Ty.sizeOf STy.u64.target := rfl

example : Chunk.u8.align = Ty.sizeOf STy.u8.target := rfl

theorem frag_promote_facts :
    STy.u8.promote = STy.int ∧
    STy.u64.promote = STy.u64 ∧
    STy.int.promote = STy.int ∧
    STy.long.promote = STy.long ∧
    STy.void.promote = STy.int ∧
    (∀ t : STy, (STy.ptr t).promote = STy.ptr t) ∧
    (∀ t : STy, t.isIntegral = true → t.promote.isIntegral = true) ∧
    (∀ t : STy, t.isIntegral = true → Promote t t.promote) ∧
    (∀ t : STy, t.isIntegral = true → Assignable t t.promote)
    := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    fun t => by simp [STy.promote, STy.rank], ?_, ?_, ?_⟩
  · intro t h
    cases t <;> simp_all [STy.isIntegral, STy.promote, STy.rank]
  · intro t h
    cases t with
    | void => simp [STy.isIntegral] at h
    | u8 => exact Promote.narrow _ (by decide)
    | u32 => exact Promote.wide _ (by decide)
    | u64 => exact Promote.wide _ (by decide)
    | int => exact Promote.wide _ (by decide)
    | long => exact Promote.wide _ (by decide)
    | ptr _ => simp [STy.isIntegral] at h
    | array _ _ => simp [STy.isIntegral] at h
    | struct _ _ _ => simp [STy.isIntegral] at h
  · intro t h
    cases t with
    | void => simp [STy.isIntegral] at h
    | u8 => exact Assignable.integral rfl rfl
    | u32 => exact Assignable.integral rfl rfl
    | u64 => exact Assignable.integral rfl rfl
    | int => exact Assignable.integral rfl rfl
    | long => exact Assignable.integral rfl rfl
    | ptr _ => simp [STy.isIntegral] at h
    | array _ _ => simp [STy.isIntegral] at h
    | struct _ _ _ => simp [STy.isIntegral] at h

example : STy.u8.promote = STy.int := rfl

example : STy.u8.promote ≠ STy.u8 := by decide

example : Promote STy.u8 STy.int := Promote.narrow STy.u8 (by decide)

example : Promote STy.int STy.int := Promote.wide STy.int (by decide)

example : Assignable STy.u8 STy.int := Assignable.integral rfl rfl

theorem frag_usualArith_facts :
    STy.usualArith STy.u64 STy.int = some STy.u64 ∧
    STy.usualArith STy.int STy.u64 = some STy.u64 ∧
    STy.usualArith STy.u8 STy.int = some STy.int ∧
    STy.usualArith STy.int STy.int = some STy.int ∧
    STy.usualArith STy.u64 STy.u64 = some STy.u64 ∧
    STy.usualArith STy.u64 STy.long = some STy.u64 ∧
    STy.usualArith STy.long STy.u64 = some STy.u64 ∧
    STy.usualArith STy.int STy.long = some STy.long ∧
    STy.usualArith STy.u8 STy.u8 = some STy.int ∧
    STy.usualArith STy.void STy.int = none ∧
    STy.usualArith STy.int (STy.ptr STy.u64) = none
    := by
  decide

example : STy.usualArith STy.u64 STy.int ≠ STy.usualArith STy.u8 STy.int := by
  decide

theorem frag_usualConversion_facts :
    STy.usualConversion STy.u8 STy.int = some STy.int ∧
    STy.usualConversion STy.u64 STy.int = some STy.u64 ∧
    STy.usualConversion STy.int STy.int = some STy.int ∧
    STy.usualConversion STy.u64 STy.u64 = some STy.u64 ∧
    STy.usualConversion (STy.ptr STy.u8) (STy.ptr STy.u8) =
      some (STy.ptr STy.u8) ∧
    STy.usualConversion STy.int (STy.ptr STy.u64) = none ∧
    STy.usualConversion (STy.ptr STy.u64) STy.u64 = none
    := by
  decide

example : STy.usualConversion (STy.ptr STy.u8) (STy.ptr STy.u8) =
    some (STy.ptr STy.u8) := by decide

theorem frag_usualArith_integral {a b t : STy}
    (h : STy.usualArith a b = some t) : t.isIntegral = true
    := by
  cases a <;> cases b <;> cases t <;>
    simp_all [STy.usualArith, STy.promote, STy.rank, STy.isIntegral, STy.isSigned]

example : STy.usualArith STy.u64 STy.int = some STy.u64 := by decide

theorem frag_usualConversion_scalar {a b t : STy}
    (h : STy.usualConversion a b = some t) :
    t.isIntegral = true ∨ t.isPointer = true
    := by
  unfold STy.usualConversion at h
  by_cases hboth : (a.isIntegral && b.isIntegral) = true
  · rw [ite_eq_left hboth] at h
    exact Or.inl (frag_usualArith_integral h)
  · rw [ite_eq_right hboth] at h
    by_cases hptr : (a = b && a.isPointer) = true
    · rw [ite_eq_left hptr] at h
      have hp : a.isPointer = true := by
        have h' := hptr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
        exact h'.2
      cases h
      exact Or.inr hp
    · rw [ite_eq_right hptr] at h
      cases h

example : STy.usualConversion STy.u8 STy.int = some STy.int := by decide

example : STy.usualConversion (STy.ptr STy.u8) (STy.ptr STy.u8) =
    some (STy.ptr STy.u8) := by decide

theorem frag_usualArith_assignable {a b t : STy}
    (h : STy.usualArith a b = some t) :
    Assignable a t ∧ Assignable b t
    := by
  have ha : a.isIntegral = true := by
    cases a <;> cases b <;> simp_all [STy.usualArith, STy.isIntegral]
  have hb : b.isIntegral = true := by
    cases b <;> cases a <;> simp_all [STy.usualArith, STy.isIntegral]
  exact ⟨Assignable.integral ha (frag_usualArith_integral h),
    Assignable.integral hb (frag_usualArith_integral h)⟩

example : Assignable STy.u64 STy.u64 ∧ Assignable STy.int STy.u64 :=
  ⟨Assignable.refl _, Assignable.integral rfl rfl⟩

theorem frag_usualConversion_assignable {a b t : STy}
    (h : STy.usualConversion a b = some t) :
    Assignable a t ∧ Assignable b t
    := by
  unfold STy.usualConversion at h
  by_cases hboth : (a.isIntegral && b.isIntegral) = true
  · rw [ite_eq_left hboth] at h
    exact frag_usualArith_assignable h
  · rw [ite_eq_right hboth] at h
    by_cases hptr : (a = b && a.isPointer) = true
    · rw [ite_eq_left hptr] at h
      have hab : a = b := by
        have h' := hptr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
        exact h'.1
      cases h
      rw [← hab]
      exact ⟨Assignable.refl _, Assignable.refl _⟩
    · rw [ite_eq_right hptr] at h
      cases h

example : Assignable (STy.ptr STy.u8) (STy.ptr STy.u8) := Assignable.refl _

example : Assignable STy.u8 STy.int := Assignable.integral rfl rfl

theorem frag_num_typing_eval :
    (∀ {Γ : EnvT} {n : Nat} {t : STy},
        ExprTyping Γ (.num n t) t → STy.numTy n = some t) ∧
    (∀ (env : Env) (m : Mem) (n : Nat) (t : STy),
        evalExpr env m (.num n t) = .ok (.int (n : Int)))
    := by
  refine ⟨?_, ?_⟩
  · intro Γ n t h
    cases h with
    | num hn => exact hn
  · intro env m n t
    rfl

example : ExprTyping [] (.num 16 STy.int) STy.int := ExprTyping.num (by decide)

example : evalExpr (fun _ => none) Mem.empty (.num 16 STy.int) = .ok (.int 16) := rfl

theorem frag_numTy_facts :
    (∀ n : Nat, n < 2 ^ 31 → STy.numTy n = some STy.int) ∧
    (∀ n : Nat, ¬ n < 2 ^ 31 → n < 2 ^ 63 → STy.numTy n = some STy.long) ∧
    (∀ n : Nat, 2 ^ 63 ≤ n → STy.numTy n = none) ∧
    STy.numTy 17179869184 = some STy.long ∧
    STy.numTy (2 ^ 63) = none
    := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · intro n hn
    simp [STy.numTy, hn]
  · intro n h1 h2
    simp [STy.numTy, h1, h2]
  · intro n h
    have h1 : ¬ n < 2 ^ 31 := by omega
    have h2 : ¬ n < 2 ^ 63 := by omega
    simp [STy.numTy, h1, h2]

example : STy.numTy 16 = some STy.int := by decide

example : STy.numTy 17179869184 ≠ STy.numTy 16 := by decide

theorem frag_typing_conversion_facts :
    (∀ {Γ : EnvT} {op : SArithOp} {a b : SExpr} {t : STy},
        ExprTyping Γ (.arith op a b t) t →
        STy.usualArith a.ty b.ty = some t ∧
          Assignable a.ty t ∧ Assignable b.ty t) ∧
    (∀ {Γ : EnvT} {op : SCmpOp} {a b : SExpr},
        ExprTyping Γ (.cmp op a b) STy.int →
        ∃ tc : STy, STy.usualConversion a.ty b.ty = some tc ∧
          Assignable a.ty tc ∧ Assignable b.ty tc) ∧
    (∀ {Γ : EnvT} {c a b : SExpr} {t : STy},
        ExprTyping Γ (.cond c a b t) t →
        STy.usualConversion a.ty b.ty = some t ∧
          Assignable a.ty t ∧ Assignable b.ty t)
    := by
  refine ⟨?_, ?_, ?_⟩
  · intro Γ op a b t h
    cases h with
    | arith ha hb ht =>
        exact ⟨ht, (frag_usualArith_assignable ht).1,
          (frag_usualArith_assignable ht).2⟩
  · intro Γ op a b h
    cases h with
    | cmp ha hb hc =>
        exact ⟨_, hc, (frag_usualConversion_assignable hc).1,
          (frag_usualConversion_assignable hc).2⟩
  · intro Γ c a b t h
    cases h with
    | cond hc hsc ha hb ht =>
        exact ⟨ht, (frag_usualConversion_assignable ht).1,
          (frag_usualConversion_assignable ht).2⟩

example : ExprTyping [] (.arith .add (.num 1 STy.int) (.num 2 STy.int) STy.int)
    STy.int :=
  ExprTyping.arith (ExprTyping.num (by decide)) (ExprTyping.num (by decide))
    (by decide)

theorem frag_castVal_facts :
    (∀ {src dst : STy}, Assignable src dst → dst.isIntegral = true →
        ∀ x : Int, ∃ v' : Val, castVal src dst (.int x) = .ok v') ∧
    (∀ (t : STy) (b : Block) (o : Offset),
        castVal (STy.ptr t) (STy.ptr t) (.ptr b o) = .ok (.ptr b o))
    := by
  refine ⟨?_, ?_⟩
  · intro src dst hA hd x
    refine ⟨.int (Val.normalize dst.target.bitWidth (Ty.interpret src.target x)), ?_⟩
    cases dst <;>
      simp_all [castVal, Val.cast, STy.isIntegral, STy.target, Ty.isInteger,
        Ty.bitWidth]
  · intro t b o
    cases t <;> rfl

example : castVal STy.int STy.u64 (.int 5) = .ok (.int 5) := rfl

example : castVal (STy.ptr STy.u8) (STy.ptr STy.u8) (.ptr 1 0) = .ok (.ptr 1 0) := rfl

theorem frag_evalExpr_arith {env : Env} {m : Mem} {op : SArithOp}
    {a b : SExpr} {t : STy} {va vb : Val}
    (ha : evalExpr env m a = .ok va) (hb : evalExpr env m b = .ok vb) :
    evalExpr env m (.arith op a b t) =
      (match castVal a.ty t va, castVal b.ty t vb with
       | .ok va', .ok vb' => Val.arith t.target (arithOpToVal op) va' vb'
       | .error f, _ => .error f
       | _, .error f => .error f)
    := by
  simp [evalExpr, ha, hb]
  rfl

example : evalExpr (Env.update (fun _ => none) "i" (.int 1)) Mem.empty
    (.arith .add (.var "i" STy.u64) (.num 5 STy.int) STy.u64) = .ok (.int 6) := rfl

theorem frag_evalExpr_arith_tu :
    evalExpr (Env.update (fun _ => none) "r" (.int 32)) Mem.empty
      (.arith .mul
        (.arith .div (.var "r" STy.u64) (.num 16 STy.int) STy.u64)
        (.num 17179869184 STy.long) STy.u64) = .ok (.int 34359738368) ∧
    evalExpr (Env.update (fun _ => none) "i" (.int 5)) Mem.empty
      (.arith .add (.var "i" STy.u64) (.num 1 STy.int) STy.u64) =
        .ok (.int 6) ∧
    evalExpr (Env.update (fun _ => none) "x" (.int 18446744073709551615)) Mem.empty
      (.arith .add (.var "x" STy.u64) (.num 1 STy.int) STy.u64) = .ok (.int 0)
    := by
  refine ⟨rfl, rfl, rfl⟩

example : (34359738368 : Int) ≠ 0 := by decide

theorem frag_evalExpr_arith_faults :
    evalExpr (Env.update (fun _ => none) "x" (.int 2147483647)) Mem.empty
      (.arith .add (.var "x" STy.int) (.num 1 STy.int) STy.int) =
        .error .signedOverflow ∧
    evalExpr (Env.update (fun _ => none) "x" (.int 7)) Mem.empty
      (.arith .div (.var "x" STy.int) (.num 0 STy.int) STy.int) =
        .error .divisionByZero
    := by
  refine ⟨rfl, rfl⟩

example : evalExpr (Env.update (fun _ => none) "i" (.int 5)) Mem.empty
    (.arith .add (.var "i" STy.u64) (.num 1 STy.int) STy.u64) = .ok (.int 6) := rfl

theorem frag_evalExpr_cmp {env : Env} {m : Mem} {op : SCmpOp}
    {a b : SExpr} {tc : STy} {va vb : Val}
    (hc : STy.usualConversion a.ty b.ty = some tc)
    (ha : evalExpr env m a = .ok va) (hb : evalExpr env m b = .ok vb) :
    evalExpr env m (.cmp op a b) =
      (match castVal a.ty tc va, castVal b.ty tc vb with
       | .ok va', .ok vb' => Val.compare tc.target (cmpOpToVal op) va' vb'
       | .error f, _ => .error f
       | _, .error f => .error f)
    := by
  simp [evalExpr, hc, ha, hb]
  rfl

example : evalExpr (Env.update (fun _ => none) "x" (.int 34)) Mem.empty
    (.cmp .eq (.var "x" STy.u64) (.num 34 STy.int)) = .ok (.int 1) := rfl

theorem frag_evalExpr_cmp_tu :
    evalExpr (Env.update (fun _ => none) "x" (.int 34)) Mem.empty
      (.cmp .eq (.var "x" STy.u64) (.num 34 STy.int)) = .ok (.int 1) ∧
    evalExpr
      (Env.update (Env.update (fun _ => none) "p" (.ptr 1 0)) "q" (.ptr 1 0))
      Mem.empty
      (.cmp .eq (.var "p" (STy.ptr STy.u8)) (.var "q" (STy.ptr STy.u8))) =
        .ok (.int 1)
    := by
  refine ⟨rfl, rfl⟩

theorem frag_evalExpr_land_false {env : Env} {m : Mem} {a b : SExpr} {va : Val}
    (ha : evalExpr env m a = .ok va)
    (ht : Val.truthy va = .ok false) :
    evalExpr env m (.land a b) = .ok (.int 0)
    := by
  simp [evalExpr, ha, ht]

example : evalExpr (fun _ => none) Mem.empty
    (.land (.cmp .eq (.num 0 STy.int) (.num 1 STy.int))
           (.arith .div (.num 1 STy.int) (.num 0 STy.int) STy.int)) =
  .ok (.int 0) := rfl

theorem frag_evalExpr_land_true {env : Env} {m : Mem} {a b : SExpr} {va : Val}
    (ha : evalExpr env m a = .ok va)
    (ht : Val.truthy va = .ok true) :
    evalExpr env m (.land a b) =
      (match evalExpr env m b with
       | .error f => .error f
       | .ok vb =>
           match Val.truthy vb with
           | .error f => .error f
           | .ok r => .ok (.int (if r then 1 else 0)))
    := by
  simp [evalExpr, ha, ht]
  rfl

example : evalExpr (Env.update (fun _ => none) "b" (.int 1)) Mem.empty
    (.land (.cmp .eq (.num 1 STy.int) (.num 1 STy.int))
           (.var "b" STy.u64)) = .ok (.int 1) := rfl

theorem frag_evalExpr_lor_true {env : Env} {m : Mem} {a b : SExpr} {va : Val}
    (ha : evalExpr env m a = .ok va)
    (ht : Val.truthy va = .ok true) :
    evalExpr env m (.lor a b) = .ok (.int 1)
    := by
  simp [evalExpr, ha, ht]

example : evalExpr (fun _ => none) Mem.empty
    (.lor (.cmp .eq (.num 1 STy.int) (.num 1 STy.int))
          (.arith .div (.num 1 STy.int) (.num 0 STy.int) STy.int)) =
  .ok (.int 1) := rfl

theorem frag_evalExpr_lor_false {env : Env} {m : Mem} {a b : SExpr} {va : Val}
    (ha : evalExpr env m a = .ok va)
    (ht : Val.truthy va = .ok false) :
    evalExpr env m (.lor a b) =
      (match evalExpr env m b with
       | .error f => .error f
       | .ok vb =>
           match Val.truthy vb with
           | .error f => .error f
           | .ok r => .ok (.int (if r then 1 else 0)))
    := by
  simp [evalExpr, ha, ht]
  rfl

example : evalExpr (fun _ => none) Mem.empty
    (.lor (.cmp .eq (.num 0 STy.int) (.num 1 STy.int))
          (.cmp .eq (.num 1 STy.int) (.num 1 STy.int))) =
  .ok (.int 1) := rfl

theorem frag_indexTyping_facts :
    (∀ {Γ : EnvT} {a i : SExpr} {t : STy},
        ExprTyping Γ (.index a i t) t → indexElemTy a.ty = some t ∧
          i.ty.isIntegral = true) ∧
    (∀ {Γ : EnvT} {a i : SExpr} {t : STy},
        LValueTyping Γ (.index a i t) t → indexElemTy a.ty = some t ∧
          i.ty.isIntegral = true)
    := by
  refine ⟨?_, ?_⟩
  · intro Γ a i t h
    cases h with
    | index ha hi hp hk => exact ⟨hp, hk⟩
  · intro Γ a i t h
    cases h with
    | index ha hi hp hk => exact ⟨hp, hk⟩

example : ExprTyping [("p", STy.ptr STy.u8)]
    (.index (.var "p" (STy.ptr STy.u8)) (.num 0 STy.int) STy.u8) STy.u8 :=
  ExprTyping.index (ExprTyping.var (by decide)) (ExprTyping.num (by decide)) rfl rfl

theorem frag_evalAddr_index {env : Env} {m : Mem} {a i : SExpr} {t : STy}
    {b : Block} {o : Offset} {k : Int}
    (ha : evalExpr env m a = .ok (.ptr b o))
    (hi : evalExpr env m i = .ok (.int k)) :
    evalAddr env m (.index a i t) =
      (match m.ptrAdd (.ptr b o)
          (Ty.interpret i.ty.target k * (Ty.sizeOf t.target : Int)) with
       | .ok (.ptr b' o') => .ok (b', o')
       | .ok _ => .error .undefinedValue
       | .error f => .error f)
    := by
  simp [evalAddr, ha, hi]
  rfl

example : evalAddr (Env.update (fun _ => none) "p" (.ptr 1 0)) fragMem
    (.index (.var "p" (STy.ptr STy.u8)) (.num 3 STy.int) STy.u8) = .ok (1, 3) := rfl

theorem frag_evalExpr_index {env : Env} {m : Mem} {a i : SExpr} {t : STy}
    {b : Block} {o : Offset} {k : Int}
    (ha : evalExpr env m a = .ok (.ptr b o))
    (hi : evalExpr env m i = .ok (.int k)) :
    evalExpr env m (.index a i t) =
      (match m.ptrAdd (.ptr b o)
          (Ty.interpret i.ty.target k * (Ty.sizeOf t.target : Int)) with
       | .ok (.ptr b' o') =>
           match Chunk.ofTy? t.target with
           | none => .error .badChunk
           | some c => m.load c b' o'
       | .ok _ => .error .undefinedValue
       | .error f => .error f)
    := by
  simp [evalExpr, ha, hi]
  rfl

example : evalExpr (Env.update (fun _ => none) "p" (.ptr 1 0)) fragMem
    (.index (.var "p" (STy.ptr STy.u8)) (.num 3 STy.int) STy.u8) = .ok (.int 7) := rfl

theorem frag_evalAddr_tu :
    evalAddr (Env.update (fun _ => none) "p" (.ptr 1 0)) fragMem
      (.index (.var "p" (STy.ptr STy.u8)) (.num 3 STy.int) STy.u8) =
        .ok (1, 3) ∧
    evalAddr (Env.update (fun _ => none) "tape" (.ptr 1 0)) fragMem
      (.index (.var "tape" (STy.ptr STy.u64)) (.num 2 STy.int) STy.u64) =
        .ok (1, 16) ∧
    evalAddr (Env.update (fun _ => none) "tape" (.ptr 1 0)) fragMem
      (.index (.var "tape" (STy.ptr STy.u64)) (.num 3 STy.int) STy.u64) =
        .ok (1, 24)
    := by
  refine ⟨rfl, rfl, rfl⟩

example : evalAddr (Env.update (fun _ => none) "tape" (.ptr 1 0)) fragMem
    (.index (.var "tape" (STy.ptr STy.u64)) (.num 2 STy.int) STy.u64) = .ok (1, 16) := rfl

theorem frag_evalExpr_index_tu :
    evalExpr (Env.update (fun _ => none) "p" (.ptr 1 0)) fragMem
      (.index (.var "p" (STy.ptr STy.u8)) (.num 3 STy.int) STy.u8) =
        .ok (.int 7)
    := by
  rfl

example : fragMem.cell? 1 3 = some (.byte 7) := rfl

theorem frag_aligned_stride :
    (∀ (o k : Nat), o % 8 = 0 → k % 8 = 0 → (o + k) % 8 = 0) ∧
    (∀ (o j : Nat), o % 8 = 0 → (o + j * 8) % 8 = 0)
    := by
  refine ⟨?_, ?_⟩
  · intro o k ho hk
    rw [Nat.add_mod, ho, hk]
  · intro o j ho
    have hk : (j * 8) % 8 = 0 := Nat.mod_eq_zero_of_dvd ⟨j, Nat.mul_comm j 8⟩
    rw [Nat.add_mod, ho, hk]

example : (0 + 2 * 8) % 8 = 0 := by decide

example : (4 + 1 * 8) % 8 = 4 := by decide

theorem frag_ptrAdd_offset :
    (∀ {m : Mem} {b : Block} {o : Offset} {k : Int} {p' : Val},
        m.ptrAdd (.ptr b o) k = .ok p' →
        p' = .ptr b ((o : Int) + k).toNat) ∧
    (∀ {m : Mem} {b : Block} {o : Offset} {j : Nat} {p' : Val},
        m.ptrAdd (.ptr b o) ((j * 8 : Nat) : Int) = .ok p' →
        p' = .ptr b (o + j * 8))
    := by
  have key : ∀ {m : Mem} {b : Block} {o : Offset} {k : Int} {p' : Val},
      m.ptrAdd (.ptr b o) k = .ok p' →
      p' = .ptr b ((o : Int) + k).toNat := by
    intro m b o k p' h
    unfold Mem.ptrAdd at h
    dsimp only at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · cases h
          rfl
        · simp at h
  refine ⟨key, ?_⟩
  · intro m b o j p' h
    have h1 := key h
    rw [h1]
    congr 1

example : fragMem.ptrAdd (.ptr 1 0) (16 : Int) = .ok (.ptr 1 16) := rfl

example : fragMem.ptrAdd (.ptr 1 0) ((2 * 8 : Nat) : Int) = .ok (.ptr 1 16) := rfl

theorem frag_ptrAdd_aligned {m : Mem} {b : Block} {o j : Nat}
    {b' : Block} {o' : Offset}
    (h : m.ptrAdd (.ptr b o) ((j * 8 : Nat) : Int) = .ok (.ptr b' o'))
    (ho : o % 8 = 0) : o' % 8 = 0
    := by
  have hp := frag_ptrAdd_offset.2 h
  injection hp with hb ho'
  rw [ho']
  exact frag_aligned_stride.2 o j ho

example : (16 : Nat) % 8 = 0 := by decide

theorem frag_u64_access_not_misaligned :
    (∀ {m : Mem} {b : Block} {o : Offset}, o % 8 = 0 →
        m.load .u64 b o ≠ .error .misaligned) ∧
    (∀ {m : Mem} {b : Block} {o : Offset} {v : Val}, o % 8 = 0 →
        m.store .u64 b o v ≠ .error .misaligned)
    := by
  refine ⟨?_, ?_⟩
  · intro m b o ho hbad
    cases hm : m.blocks b with
    | none =>
        simp only [Mem.load, hm] at hbad
        cases hbad
    | some blk =>
        simp only [Mem.load, hm] at hbad
        by_cases h1 : o + Chunk.u64.size > blk.size
        · rw [ite_eq_left h1] at hbad
          cases hbad
        · rw [ite_eq_right h1] at hbad
          by_cases h2 : o % Chunk.u64.align ≠ 0
          · rw [ite_eq_left h2] at hbad
            exact h2 (by simpa [Chunk.align] using ho)
          · rw [ite_eq_right h2] at hbad
            by_cases h3 : ((List.range Chunk.u64.size).map
                (fun i => blk.data (o + i))).any
                (fun cell => cell == MemVal.undef) = true
            · rw [ite_eq_left h3] at hbad
              cases hbad
            · rw [ite_eq_right h3] at hbad
              cases hbad
  · intro m b o v ho hbad
    cases hm : m.blocks b with
    | none =>
        simp only [Mem.store, hm] at hbad
        cases hbad
    | some blk =>
        simp only [Mem.store, hm] at hbad
        by_cases h1 : o + Chunk.u64.size > blk.size
        · rw [ite_eq_left h1] at hbad
          cases hbad
        · rw [ite_eq_right h1] at hbad
          by_cases h2 : o % Chunk.u64.align ≠ 0
          · rw [ite_eq_left h2] at hbad
            exact h2 (by simpa [Chunk.align] using ho)
          · rw [ite_eq_right h2] at hbad
            by_cases hc : (!blk.canWrite o Chunk.u64.size) = true
            · rw [ite_eq_left hc] at hbad
              cases hbad
            · rw [ite_eq_right hc] at hbad
              cases hbad

example : fragMem.load .u64 1 16 = .error .uninitializedRead := rfl

example : fragMem.store .u64 1 16 (.int 5) ≠ .error .misaligned := by
  intro h
  cases h

example : fragMem.load .u64 1 12 = .error .misaligned := rfl

theorem frag_store_tape_aligned :
    (∃ m' : Mem,
        storeLValue (Env.update (fun _ => none) "tape" (.ptr 1 0)) fragMem
          (.index (.var "tape" (STy.ptr STy.u64)) (.num 2 STy.int) STy.u64)
          STy.int (.int 5) = .ok m') ∧
    storeLValue (Env.update (fun _ => none) "tape" (.ptr 1 4)) fragMem
      (.index (.var "tape" (STy.ptr STy.u64)) (.num 1 STy.int) STy.u64)
      STy.int (.int 5) = .error .misaligned
    := by
  refine ⟨⟨_, rfl⟩, rfl⟩

example : storeLValue (Env.update (fun _ => none) "tape" (.ptr 1 4)) fragMem
    (.index (.var "tape" (STy.ptr STy.u64)) (.num 1 STy.int) STy.u64)
    STy.int (.int 5) = .error .misaligned := rfl

theorem frag_chunk_encode_length (c : Chunk) (v : Val) :
    (c.encode v).length = c.size
    := by
  cases c <;> cases v <;> simp [Chunk.encode, Chunk.encodeInt, Chunk.size]

example : (Chunk.u64.encode (.int 5)).length = 8 := rfl

example : (Chunk.u8.encode (.ptr 1 0)).length = 1 := rfl

theorem frag_mem_store_cell_other {m : Mem} {c : Chunk} {b : Block} {o : Offset}
    {v : Val} {m' : Mem} (h : m.store c b o v = .ok m')
    {b' : Block} (hne : b' ≠ b) {j : Offset} :
    m'.cell? b' j = m.cell? b' j
    := by
  unfold Mem.store at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · cases h
          simp [Mem.cell?, hne]

example (m' : Mem) (h : fragMem.store .u64 1 16 (.int 5) = .ok m') :
    m'.cell? 2 0 = fragMem.cell? 2 0 :=
  frag_mem_store_cell_other h (by decide)

theorem frag_mem_store_cell_same_out {m : Mem} {c : Chunk} {b : Block}
    {o : Offset} {v : Val} {m' : Mem} (h : m.store c b o v = .ok m')
    {j : Offset} (hj : ¬ (o ≤ j ∧ j < o + c.size)) :
    m'.cell? b j = m.cell? b j
    := by
  unfold Mem.store at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · cases h
          have hlen : (Chunk.encode c v).length = c.size :=
            frag_chunk_encode_length c v
          have hout : ¬ (o ≤ j ∧ j < o + (Chunk.encode c v).length) := by
            rw [hlen]
            exact hj
          simp_all [Mem.cell?, Alloc.writeRange_size, Alloc.writeRange_out]

example (m' : Mem) (h : fragMem.store .u64 1 16 (.int 5) = .ok m') :
    m'.cell? 1 0 = fragMem.cell? 1 0 :=
  frag_mem_store_cell_same_out h (by decide)

theorem frag_storeLValue_frame {env : Env} {m : Mem} {lv : SLValue} {src : STy}
    {v : Val} {m' : Mem} (h : storeLValue env m lv src v = .ok m')
    {b : Block} {o : Offset} {c : Chunk}
    (ha : evalAddr env m lv = .ok (b, o))
    (hc : Chunk.ofTy? lv.ty.target = some c) :
    (∀ b' j, b' ≠ b → m'.cell? b' j = m.cell? b' j) ∧
    (∀ j, ¬ (o ≤ j ∧ j < o + c.size) → m'.cell? b j = m.cell? b j)
    := by
  unfold storeLValue at h
  split at h
  · simp at h
  · rw [ha] at h
    dsimp only at h
    rw [hc] at h
    dsimp only at h
    exact ⟨fun b' j hne => frag_mem_store_cell_other h hne,
      fun j hj => frag_mem_store_cell_same_out h hj⟩

example (m' : Mem)
    (h : storeLValue (Env.update (fun _ => none) "tape" (.ptr 1 0)) fragMem
          (.index (.var "tape" (STy.ptr STy.u64)) (.num 2 STy.int) STy.u64)
          STy.int (.int 5) = .ok m') :
    ∀ b' j, b' ≠ 1 → m'.cell? b' j = fragMem.cell? b' j :=
  fun b' j hne =>
    (frag_storeLValue_frame (h := h) (b := 1) (o := 16) (c := .u64) rfl rfl).1 b' j hne

theorem frag_resumeRet_wrap {env : Env} {m : Mem} {p : Program} {retTy : STy}
    {b : SStmt} {c : SExpr} {body : SStmt} {k : SCont}
    {v : Val} {o : SOutcome}
    (h : SResumeRet env m p retTy k v o) :
    SResumeRet env m p retTy (.seq b (.loop c body k)) v o
    := by
  exact SResumeRet.seq (SResumeRet.loop h)

example : SResumeRet (fun _ => none) Mem.empty { funcs := [] } STy.u64
    (.seq .skip (.loop (.num 0 STy.int) .skip .stop)) (.int 1)
    (.ret (.int 1) Mem.empty) :=
  frag_resumeRet_wrap (b := .skip) (c := .num 0 STy.int) (body := .skip)
    (k := .stop) (SResumeRet.stop (.int 1))

theorem frag_retSome_through_seq_loop_frame {env : Env} {m : Mem} {p : Program}
    {retTy : STy} {e : SExpr} {b : SStmt} {c : SExpr} {body : SStmt}
    {env' : Env} {x : VarName} {t : STy} {retTy' : STy} {k : SCont}
    {v v1 v2 : Val} {o : SOutcome}
    (he : evalExpr env m e = .ok v)
    (hc : castVal e.ty retTy v = .ok v1)
    (hcf : castVal retTy t v1 = .ok v2)
    (h : SResume (Env.update env' x v2) m p retTy' k o) :
    SStep ⟨env, m, p, retTy, .ret (some e),
            .seq b (.loop c body (.frame env' (some (x, t)) retTy' k))⟩ o
    := by
  exact SStep.retSome he hc (SResumeRet.seq (SResumeRet.loop (SResumeRet.frameSome hcf h)))

example : SStep ⟨(fun _ => none), Mem.empty, { funcs := [] }, STy.u64,
    .ret (some (.num 0 STy.int)),
    .seq .skip (.loop (.num 0 STy.int) .skip
      (.frame (fun _ => none) (some ("x", STy.u64)) STy.u64 (.seq .skip .stop)))⟩
    (.step ⟨Env.update (fun _ => none) "x" (.int 0), Mem.empty, { funcs := [] },
            STy.u64, .skip, .stop⟩) :=
  frag_retSome_through_seq_loop_frame
    (e := .num 0 STy.int) (b := .skip) (c := .num 0 STy.int) (body := .skip)
    (env' := fun _ => none) (x := "x") (t := STy.u64) (retTy' := STy.u64)
    (k := .seq .skip .stop) (v := .int 0) (v1 := .int 0) (v2 := .int 0)
    rfl rfl rfl SResume.seq

theorem frag_SStep_call_cases {env : Env} {m : Mem} {p : Program} {retTy : STy}
    {fname : String} {args : List SExpr} {dest : Option (VarName × STy)}
    {k : SCont} {o : SOutcome}
    (h : SStep ⟨env, m, p, retTy, .call fname args dest, k⟩ o) :
    (∃ (fn : SFunc) (vs : List Val),
        p.lookup fname = some fn ∧
        evalArgs env m args (fn.params.map (·.2)) = .ok vs ∧
        o = .step ⟨bindParams fn.params vs, m, p, fn.ret, fn.body,
                   .frame env dest retTy k⟩) ∨
    (∃ (fn : SFunc) (f : Fault),
        p.lookup fname = some fn ∧
        evalArgs env m args (fn.params.map (·.2)) = .error f ∧ o = .fault f) ∨
    (p.lookup fname = none ∧ o = .fault .unboundVariable)
    := by
  cases h with
  | call hfn hargs => exact Or.inl ⟨_, _, hfn, hargs, rfl⟩
  | callFault hfn hargs => exact Or.inr (Or.inl ⟨_, _, hfn, hargs, rfl⟩)
  | callUnresolved hfn => exact Or.inr (Or.inr ⟨hfn, rfl⟩)

example : SStep ⟨fun _ => none, Mem.empty, { funcs := [] }, STy.u64,
    .call "absent" [] none, .stop⟩ (.fault .unboundVariable) :=
  SStep.callUnresolved (by decide)

example : SStep ⟨fun _ => none, Mem.empty,
    { funcs :=
        [{ name := "f", ret := STy.u64, params := [("x", STy.u64)],
           body := .skip }] },
    STy.u64, .call "f" [.var "missing" STy.u64] none, .stop⟩
    (.fault .unboundVariable) :=
  SStep.callFault
    (fn := { name := "f", ret := STy.u64, params := [("x", STy.u64)],
             body := .skip })
    (f := .unboundVariable) (by decide) rfl

theorem frag_discriminations :
    assignable STy.u64 (STy.ptr STy.u64) = false ∧
    assignable STy.int STy.u64 = true ∧
    STy.usualConversion (STy.ptr STy.u64) STy.int = none ∧
    STy.usualConversion STy.u64 STy.int = some STy.u64 ∧
    checkExpr [("p", STy.ptr STy.u8)]
      (.index (.num 0 STy.int) (.num 0 STy.int) STy.u8) = false ∧
    checkExpr [("p", STy.ptr STy.u8)]
      (.index (.var "p" (STy.ptr STy.u8)) (.num 0 STy.int) STy.u8) = true ∧
    STy.numTy (2 ^ 63) = none ∧
    STy.numTy 16 = some STy.int ∧
    checkStmt { funcs := [] } STy.u64 []
      (.call "absent" [] none) = none ∧
    checkStmt
      { funcs := [{ name := "f", ret := STy.u64, params := [], body := .skip }] }
      STy.u64 [] (.call "f" [] none) = some [] ∧
    wellFormed
      { funcs :=
        [{ name := "json_parse", ret := STy.u64, params := [],
           body := .call "f" [] none },
         { name := "f", ret := STy.u64, params := [], body := .skip }] } = true ∧
    wellFormed
      { funcs :=
        [{ name := "json_parse", ret := STy.u64, params := [],
           body := .call "absent" [] none }] } = false
    := by
  decide

theorem frag_typing_exclusions :
    (¬ Assignable (STy.ptr STy.u64) STy.u64) ∧
    Assignable STy.int STy.u64 ∧
    (¬ ∃ t : STy, ExprTyping [] (.num (2 ^ 63) t) t) ∧
    ExprTyping [] (.num 16 STy.int) STy.int ∧
    (¬ ExprTyping []
        (.index (.num 0 STy.int) (.num 0 STy.int) STy.u8) STy.u8) ∧
    ExprTyping [("p", STy.ptr STy.u8)]
      (.index (.var "p" (STy.ptr STy.u8)) (.num 0 STy.int) STy.u8) STy.u8
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    cases h with
    | integral hs hd => simp [STy.isIntegral] at hs
  · exact Assignable.integral rfl rfl
  · intro h
    obtain ⟨t, ht⟩ := h
    cases ht with
    | num hn =>
        have h0 : STy.numTy (2 ^ 63) = none := by decide
        rw [h0] at hn
        simp at hn
  · exact ExprTyping.num (by decide)
  · intro h
    cases h with
    | index ha hi hp hk => simp [SExpr.ty, indexElemTy] at hp
  · exact ExprTyping.index (ExprTyping.var (by decide))
      (ExprTyping.num (by decide)) rfl rfl

theorem frag_unresolved_call_faults :
    SStep ⟨fun _ => none, Mem.empty, { funcs := [] }, STy.u64,
            .call "absent" [] none, .stop⟩ (.fault .unboundVariable) ∧
    (∃ o : SOutcome,
        SStep ⟨fun _ => none, Mem.empty,
                { funcs :=
                    [{ name := "f", ret := STy.u64, params := [], body := .skip }] },
                STy.u64, .call "f" [] none, .stop⟩ o)
    := by
  refine ⟨?_, ?_⟩
  · exact SStep.callUnresolved (by decide)
  · exact ⟨_, SStep.call
      (fn := { name := "f", ret := STy.u64, params := [], body := .skip })
      (vs := []) (by decide) rfl⟩

theorem frag_evalExpr_var {env : Env} {m : Mem} {x : VarName} {t : STy} :
    evalExpr env m (.var x t) =
      (match env x with
       | some v => .ok v
       | none => .error .unboundVariable)
    := by
  rfl

example : evalExpr (Env.update (fun _ => none) "i" (.int 5))
    Mem.empty (.var "i" STy.u64) = .ok (.int 5) := rfl

example : evalExpr (fun _ => none) Mem.empty (.var "missing" STy.u64) =
    .error .unboundVariable := rfl

theorem frag_evalExpr_not {env : Env} {m : Mem} {a : SExpr} {va : Val}
    (ha : evalExpr env m a = .ok va) :
    evalExpr env m (.un .not a STy.int) = Val.unary .i32 .logicalNot va
    := by
  simp [evalExpr, ha]

example : evalExpr (fun _ => none) Mem.empty
    (.un .not (.cmp .eq (.num 0 STy.int) (.num 1 STy.int)) STy.int) =
      .ok (.int 1) := rfl

example : evalExpr (fun _ => none) Mem.empty
    (.un .not (.cmp .eq (.num 1 STy.int) (.num 1 STy.int)) STy.int) =
      .ok (.int 0) := rfl

theorem frag_evalExpr_cond :
    (∀ {env : Env} {m : Mem} {c a b : SExpr} {t : STy} {vc va : Val},
        evalExpr env m c = .ok vc → Val.truthy vc = .ok true →
        evalExpr env m a = .ok va →
        evalExpr env m (.cond c a b t) = castVal a.ty t va) ∧
    (∀ {env : Env} {m : Mem} {c a b : SExpr} {t : STy} {vc vb : Val},
        evalExpr env m c = .ok vc → Val.truthy vc = .ok false →
        evalExpr env m b = .ok vb →
        evalExpr env m (.cond c a b t) = castVal b.ty t vb)
    := by
  refine ⟨?_, ?_⟩
  · intro env m c a b t vc va hc ht ha
    simp [evalExpr, hc, ht, ha]
  · intro env m c a b t vc vb hc ht hb
    simp [evalExpr, hc, ht, hb]

example : evalExpr (Env.update (fun _ => none) "s" (.int 0)) Mem.empty
    (.cond (.cmp .eq (.var "s" STy.u64) (.num 0 STy.int))
      (.num 1 STy.int) (.num 2 STy.int) STy.int) = .ok (.int 1) := rfl

theorem frag_evalExpr_cond_tu :
    evalExpr
      (Env.update (Env.update (fun _ => none) "s" (.int 0)) "r" (.int 32))
      Mem.empty
      (.cond (.cmp .eq (.var "s" STy.u64) (.num 0 STy.int))
        (.arith .div (.var "r" STy.u64) (.num 16 STy.int) STy.u64)
        (.num 0 STy.int) STy.u64) = .ok (.int 2) ∧
    evalExpr
      (Env.update (Env.update (fun _ => none) "s" (.int 1)) "r" (.int 32))
      Mem.empty
      (.cond (.cmp .eq (.var "s" STy.u64) (.num 0 STy.int))
        (.arith .div (.var "r" STy.u64) (.num 16 STy.int) STy.u64)
        (.num 0 STy.int) STy.u64) = .ok (.int 0)
    := by
  refine ⟨rfl, rfl⟩

theorem frag_ite_ret_tu :
    SStep ⟨Env.update (fun _ => none) "s" (.int 0), Mem.empty,
            { funcs := [] }, STy.u64,
            .ite (.cmp .eq (.var "s" STy.u64) (.num 0 STy.int))
              (.ret (some (.num 1 STy.int))) .skip,
            .seq .skip .stop⟩
      (.step ⟨Env.update (fun _ => none) "s" (.int 0), Mem.empty,
              { funcs := [] }, STy.u64,
              .ret (some (.num 1 STy.int)), .seq .skip .stop⟩) ∧
    SStep ⟨Env.update (fun _ => none) "s" (.int 0), Mem.empty,
            { funcs := [] }, STy.u64,
            .ret (some (.num 1 STy.int)), .seq .skip .stop⟩
      (.ret (.int 1) Mem.empty) ∧
    SStep ⟨Env.update (fun _ => none) "i" (.int 0), Mem.empty,
            { funcs := [] }, STy.u64,
            .loop (.cmp .lt (.var "i" STy.u64) (.num 2 STy.int))
              (.ret (some (.var "i" STy.u64))), .seq .skip .stop⟩
      (.step ⟨Env.update (fun _ => none) "i" (.int 0), Mem.empty,
              { funcs := [] }, STy.u64,
              .ret (some (.var "i" STy.u64)),
              .loop (.cmp .lt (.var "i" STy.u64) (.num 2 STy.int))
                (.ret (some (.var "i" STy.u64))) (.seq .skip .stop)⟩) ∧
    SStep ⟨Env.update (fun _ => none) "i" (.int 0), Mem.empty,
            { funcs := [] }, STy.u64,
            .ret (some (.var "i" STy.u64)),
            .loop (.cmp .lt (.var "i" STy.u64) (.num 2 STy.int))
              (.ret (some (.var "i" STy.u64))) (.seq .skip .stop)⟩
      (.ret (.int 0) Mem.empty)
    := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact SStep.iteTrue rfl
  · exact SStep.retSome (v := .int 1) (v' := .int 1) rfl rfl
      (SResumeRet.seq (SResumeRet.stop (.int 1)))
  · exact SStep.loopEnter (SResume.loopTrue rfl)
  · exact SStep.retSome (v := .int 0) (v' := .int 0) rfl rfl
      (SResumeRet.loop (SResumeRet.seq (SResumeRet.stop (.int 0))))

theorem frag_stmt_forms_covered :
    checkStmt { funcs := [] } STy.u64 []
      (.decl "i" STy.u64 (.num 16 STy.int)) = some [("i", STy.u64)] ∧
    checkStmt { funcs := [] } STy.u64 [("i", STy.u64)]
      (.assign (.var "i" STy.u64) (.num 16 STy.int)) =
        some [("i", STy.u64)] ∧
    checkStmt { funcs := [] } STy.u64 [("tape", STy.ptr STy.u64)]
      (.assign (.index (.var "tape" (STy.ptr STy.u64)) (.num 2 STy.int) STy.u64)
        (.num 5 STy.int)) = some [("tape", STy.ptr STy.u64)] ∧
    checkStmt { funcs := [] } STy.u64 [("i", STy.u64)]
      (.ite (.cmp .lt (.var "i" STy.u64) (.num 2 STy.int))
        (.ret (some (.var "i" STy.u64))) .skip) = some [("i", STy.u64)] ∧
    checkStmt { funcs := [] } STy.u64 [("i", STy.u64)]
      (.loop (.cmp .lt (.var "i" STy.u64) (.num 2 STy.int))
        (.ret (some (.var "i" STy.u64)))) = some [("i", STy.u64)] ∧
    checkStmt { funcs := [] } STy.void [] (.ret none) = some [] ∧
    checkStmt { funcs := [] } STy.u64 [] (.ret none) = none ∧
    checkStmt { funcs := [] } STy.u64 [] (.seq .skip .skip) = some [] ∧
    checkStmt { funcs := [] } STy.u64 []
      (.ite (.cmp .eq (.num 0 STy.int) (.num 0 STy.int))
        (.decl "j" STy.u64 (.num 1 STy.int)) .skip) = none ∧
    checkStmt { funcs := [] } STy.u64 [] (.call "absent" [] none) = none ∧
    checkStmt
      { funcs := [{ name := "f", ret := STy.u64, params := [], body := .skip }] }
      STy.u64 [] (.call "f" [] none) = some []
    := by
  decide

def fragCallProg : Program :=
  { funcs :=
    [{ name := "scan_number", ret := STy.u64,
       params := [("data", STy.ptr STy.u8), ("n", STy.u64), ("i", STy.u64)],
       body := .skip },
     { name := "scan_string", ret := STy.u64,
       params := [("p", STy.ptr STy.u8), ("start", STy.u64), ("n", STy.u64)],
       body := .skip },
     { name := "scan_ptr", ret := STy.ptr STy.u8, params := [], body := .skip }] }

def fragCheckEnv : EnvT :=
  [("data", STy.ptr STy.u8), ("p", STy.ptr STy.u8), ("i", STy.u64),
   ("n", STy.u64), ("s", STy.u64), ("d", STy.u64), ("e", STy.u64),
   ("r", STy.u64), ("bad", STy.u64)]

theorem frag_dest_call_checker :
    checkStmt fragCallProg STy.u64 fragCheckEnv
      (.call "scan_number"
        [.var "data" (STy.ptr STy.u8), .var "n" STy.u64, .var "s" STy.u64]
        (some ("d", STy.u64))) = some fragCheckEnv ∧
    checkStmt fragCallProg STy.u64 fragCheckEnv
      (.call "scan_string"
        [.var "p" (STy.ptr STy.u8), .var "i" STy.u64, .var "n" STy.u64]
        (some ("r", STy.u64))) = some fragCheckEnv ∧
    checkStmt fragCallProg STy.u64 fragCheckEnv
      (.call "scan_number"
        [.var "data" (STy.ptr STy.u8), .var "n" STy.u64, .var "s" STy.u64]
        (some ("missing", STy.u64))) = none ∧
    checkStmt fragCallProg STy.u64 fragCheckEnv
      (.call "scan_ptr" [] (some ("d", STy.u64))) = none ∧
    checkExpr fragCheckEnv
      (.arith .add (.var "i" STy.u64) (.num 1 STy.int) STy.u64) = true ∧
    checkExpr fragCheckEnv
      (.land (.cmp .lt (.var "i" STy.u64) (.var "n" STy.u64))
        (.cmp .eq (.var "bad" STy.u64) (.num 0 STy.int))) = true ∧
    checkExpr fragCheckEnv
      (.lor (.cmp .eq (.var "s" STy.u64) (.num 0 STy.int))
        (.cmp .eq (.var "i" STy.u64) (.num 0 STy.int))) = true ∧
    checkExpr fragCheckEnv
      (.cond (.cmp .eq (.var "s" STy.u64) (.num 0 STy.int))
        (.arith .div (.var "r" STy.u64) (.num 16 STy.int) STy.u64)
        (.num 0 STy.int) STy.u64) = true ∧
    checkExpr fragCheckEnv
      (.un .not (.cmp .lt (.var "s" STy.u64) (.var "n" STy.u64)) STy.int) = true ∧
    checkExpr fragCheckEnv
      (.arith .add (.num 1 STy.int) (.var "p" (STy.ptr STy.u8)) STy.u64) = false
    := by
  decide

#print axioms frag_target_facts
#print axioms frag_target_class_facts
#print axioms frag_chunk_ofTy_scalar
#print axioms frag_chunk_facts
#print axioms frag_promote_facts
#print axioms frag_usualArith_facts
#print axioms frag_usualConversion_facts
#print axioms frag_usualArith_integral
#print axioms frag_usualConversion_scalar
#print axioms frag_usualArith_assignable
#print axioms frag_usualConversion_assignable
#print axioms frag_num_typing_eval
#print axioms frag_numTy_facts
#print axioms frag_typing_conversion_facts
#print axioms frag_castVal_facts
#print axioms frag_evalExpr_arith
#print axioms frag_evalExpr_arith_tu
#print axioms frag_evalExpr_arith_faults
#print axioms frag_evalExpr_cmp
#print axioms frag_evalExpr_cmp_tu
#print axioms frag_evalExpr_land_false
#print axioms frag_evalExpr_land_true
#print axioms frag_evalExpr_lor_true
#print axioms frag_evalExpr_lor_false
#print axioms frag_indexTyping_facts
#print axioms frag_evalAddr_index
#print axioms frag_evalExpr_index
#print axioms frag_evalAddr_tu
#print axioms frag_evalExpr_index_tu
#print axioms frag_aligned_stride
#print axioms frag_ptrAdd_offset
#print axioms frag_ptrAdd_aligned
#print axioms frag_u64_access_not_misaligned
#print axioms frag_store_tape_aligned
#print axioms frag_chunk_encode_length
#print axioms frag_mem_store_cell_other
#print axioms frag_mem_store_cell_same_out
#print axioms frag_storeLValue_frame
#print axioms frag_resumeRet_wrap
#print axioms frag_retSome_through_seq_loop_frame
#print axioms frag_SStep_call_cases
#print axioms frag_discriminations
#print axioms frag_typing_exclusions
#print axioms frag_unresolved_call_faults
#print axioms frag_evalExpr_var
#print axioms frag_evalExpr_not
#print axioms frag_evalExpr_cond
#print axioms frag_evalExpr_cond_tu
#print axioms frag_ite_ret_tu
#print axioms frag_stmt_forms_covered
#print axioms frag_dest_call_checker

end Sealean.C.Source.Fragment
