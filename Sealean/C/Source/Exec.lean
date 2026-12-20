/-
The relational execution of the admitted C source subset: a small-step
relation over `(locals, memory, program, return type, statement,
continuation)`, real calls with frames, and the run vocabulary a contract
talks about.

Expressions are evaluated by the total functions below, which read each node's
declared type: arithmetic converts its operands to the operation's type with
`Val.cast` and applies `Val.arith`, a comparison converts to the common operand
type and applies `Val.compare`, a pointer relational comparison orders two
offsets only when both values are pointers to the same live block and both
offsets lie in its extent, and faults `undefinedValue` otherwise, a
shift converts the left operand to the result type and the right only to its
own promotion, a cast converts with `castVal`, a conditional expression
evaluates one arm and converts it to the result type, indexing addresses
`base + index * sizeof element`, address-of an indexed lvalue evaluates that
same address without a load, a `sizeof`/`_Alignof`/`offsetof` expression is its
layout or registry value, an undefined value is `Val.undef`, and a load or
store uses the element type's chunk. Statements are
relational, so the semantics needs no termination proof and a derivation is
data a proof can recurse on. Every function here is a structural recursion over
the syntax, so the kernel can reduce the evaluator over a concrete program.

The statement forms added by the coverage expansion are the block, the local
array declaration and the `for` lowering. A `block` steps into its body with
the same continuation and does not restore the run-time environment; freshness
in the static scope makes the leftover binding unobservable. A `declArray`
allocates one block, stores the braced initializer's values at their element
offsets, zero-fills the unnamed elements and binds the name to the first
element's address; with no initializer the block stays undefined, so a read
faults `uninitializedRead`. `forLoop` is an exact lowering over `loop` and
`seq`, and a static assertion contributes no statement.

Every conversion the typing judgment promises is performed by the relation.
A declaration and a local assignment convert the initializer or right-hand
side from the expression's type to the target's type; a heap assignment
converts to the element type before the store; a `return` converts to the
enclosing function's return type, which the state carries and a call frame
restores for its caller; a call converts each argument from the argument
expression's own type to the parameter type; and a call destination converts
the callee's result to the destination local's declared type, which the call
statement carries. Each of those conversions has a fault rule for the value
the conversion rejects, so an unconvertible value faults instead of being
stored. The entry binder `initState` binds the caller's argument values
unchanged: those values are the ABI boundary's, not source expressions, and an
entry caller's conversions are outside the source judgment.

A call resolves its callee by name in the program and pushes a frame holding
the caller's locals, destination, return type and continuation; a `return`
unwinds to that frame, binds the converted value and resumes the caller. A call
whose name does not resolve faults `Fault.unboundVariable`; there is no summary
step, so "no summary is reached" is a syntactic property of this relation.
Reaching the end of a body without returning faults `Fault.fellOffEnd`, and a
value-less `return` has a step only in a `void` function.

The legacy statement relation is fixed here with its vocabulary; it defines no
computable step function and no determinism or termination theorem, adding the
non-emptiness instance `source_step_inhabited` to that relation.

The byte-copy and legacy library transition `copyBytes` and `externExec` are
declared in `Sealean/C/Source/ExternContract.lean` under this same
`Sealean.C.Source` namespace and imported through `Typing.lean`; their names
and definitions are unchanged, as is the legacy `externCallExec`/`SStep`
dispatch over `libSig`. This module adds the registry-aware dispatch:
`externExecWith` runs a modeled entry's transition, maps a modeled-partial
entry's returning transition to its result and its declared abort to
`.error .undefinedValue`, and returns `.error .undefinedValue` for an opaque or
absent entry, while
`externCallExecWith` resolves the call through `resolveTypedCall` before
evaluating arguments and running it, so absence faults `unboundVariable`
there.

`SStepWith` is relational and claims no determinism. A resolved opaque entry
has no computable transition: `externExecWith` yields `.error .undefinedValue`,
so without a witness the call takes the `SStepWith.externCallFault` refusal
fault. A successful opaque step exists only through `externOpaque` from an
explicit `AssumedCall` witness (with `externOpaque_step_under_realized` under
an explicit `ExternContract.Realized` hypothesis). When a witness exists both
derivations remain possible for the same state: the refusal fault through
`externCallFault` alongside the `externOpaque` witness step. An absent entry is
a resolution fault instead: `resolveTypedCall` fails and the call steps
through `externResolveFault`, yielding `.unboundVariable`. The core `Step`
relation and its determinism claims are unchanged. -/

import Sealean.C.Source.Syntax
import Sealean.C.Source.Typing
import Sealean.Core.Mem
import Sealean.Core.Val

namespace Sealean.C.Source

/-! ## Expression evaluation -/

/-- The conversion C applies from one source type to another. An integer-to-
integer conversion is `Val.cast` at the target type (modulo the target's width
for an unsigned target, sign-interpreted for a signed one); two identical
pointer types are the identity; an object-pointer-to-object-pointer conversion
(including `void *` to or from another pointer type) calls `Val.cast` at the
target type, whose pointer branch returns the same `.ptr b o`; an array decays
to a pointer to its element type, passing the runtime pointer through; the
integer constant zero converts to a pointer destination as the null pointer
`.ptr 0 0`, while a nonzero integer-to-pointer conversion is the cast the model
rejects and faults `invalidCast`. An undefined value stays undefined: a
declaration with no initializer binds `Val.undef`, and every later operation
that needs a concrete value faults `undefinedValue` at that operation. -/
def castVal (src dst : STy) (v : Val) : Except Fault Val :=
  match v with
  | .undef => .ok .undef
  | .ptr _ _ =>
      match src, dst with
      | .array _ _, .ptr _ => .ok v
      | _, _ => Val.cast src.target dst.target v
  | .int x =>
      match dst with
      | .ptr _ =>
          if x = 0 then .ok (.ptr 0 0) else .error .invalidCast
      | _ => Val.cast src.target dst.target v

/-- An integer source value reaching an integer result through `Val.cast` has a
non-pointer destination type. -/
private theorem val_cast_int_ok_notPointer {src dst : STy} {x v : Int}
    (h : Val.cast src.target dst.target (.int x) = .ok (.int v)) :
    dst.isPointer = false := by
  cases dst <;> simp [STy.isPointer, STy.target, Ty.isPointer, Val.cast,
    Ty.isInteger] at h ⊢

/-- On a non-pointer destination, an integer conversion through `castVal` is
the `Val.cast` conversion. -/
private theorem castVal_int_notPointer {src dst : STy} {x : Int}
    (hp : dst.isPointer = false) :
    castVal src dst (.int x) = Val.cast src.target dst.target (.int x) := by
  cases dst <;> simp [STy.isPointer, castVal] at hp ⊢

/-! ## Byte-level library operations -/

/-- The pinned `BYTESWAP32` result on the canonical 32-bit word: the bytes of
`x` in reverse order, with the masks and shifts of the macro. -/
def bswap32Word (x : Int) : Int :=
  let w := Val.normalize 32 x
  (w % 256) * 2 ^ 24 + ((w / 256) % 256) * 2 ^ 16 +
    ((w / 65536) % 256) * 2 ^ 8 + ((w / 16777216) % 256)

/-- Read `n` bytes as `u8` values, left to right. A dead block, an
out-of-bounds range or an uninitialized byte faults as the byte load does. -/
def loadBytes (m : Mem) (b : Block) (o : Offset) : Nat → Except Fault (List Val)
  | 0 => .ok []
  | n + 1 =>
      match m.load .u8 b o with
      | .error f => .error f
      | .ok v =>
          match loadBytes m b (o + 1) n with
          | .error f => .error f
          | .ok vs => .ok (v :: vs)

/-- Whether the two byte ranges are equal, reading all `n` bytes of each. A
fault on either side is the comparison's fault. -/
def bytesEqual (m : Mem) (a b : Block × Offset) (n : Nat) : Except Fault Bool :=
  match loadBytes m a.1 a.2 n with
  | .error f => .error f
  | .ok xs =>
      match loadBytes m b.1 b.2 n with
      | .error f => .error f
      | .ok ys => .ok (xs = ys)

/-- Bind a library call's result to its destination, converting to the
destination's declared type. A call without a destination leaves the
environment unchanged. -/
def externBind (env : Env) (dest : Option (VarName × STy)) (ret : STy) (v : Val) :
    Except Fault Env :=
  match dest with
  | none => .ok env
  | some (x, t) =>
      match castVal ret t v with
      | .error f => .error f
      | .ok v' => .ok (Env.update env x v')

/-- Relational comparison of two pointer values in the same live block, by
offset. The source layer's `ptrCmp` orders two pointers only when `m.block? b`
names a live allocation and both offsets lie in `[0, blk.size]` (one past the
end included); a dead block, an offset outside the extent, or a different block
faults `undefinedValue`. A non-pointer operand also faults. Equality and
inequality keep `Val.compare`'s pointer comparison. -/
def pointerOrder (m : Mem) (op : SCmpOp) (a b : Val) : Except Fault Val :=
  match op, a, b with
  | .lt, .ptr ba oa, .ptr bb ob =>
      if ba = bb then
        match m.block? ba with
        | some blk =>
            if oa ≤ blk.size ∧ ob ≤ blk.size then
              .ok (.int (if oa < ob then 1 else 0))
            else .error .undefinedValue
        | none => .error .undefinedValue
      else .error .undefinedValue
  | .le, .ptr ba oa, .ptr bb ob =>
      if ba = bb then
        match m.block? ba with
        | some blk =>
            if oa ≤ blk.size ∧ ob ≤ blk.size then
              .ok (.int (if oa ≤ ob then 1 else 0))
            else .error .undefinedValue
        | none => .error .undefinedValue
      else .error .undefinedValue
  | .gt, .ptr ba oa, .ptr bb ob =>
      if ba = bb then
        match m.block? ba with
        | some blk =>
            if oa ≤ blk.size ∧ ob ≤ blk.size then
              .ok (.int (if ob < oa then 1 else 0))
            else .error .undefinedValue
        | none => .error .undefinedValue
      else .error .undefinedValue
  | .ge, .ptr ba oa, .ptr bb ob =>
      if ba = bb then
        match m.block? ba with
        | some blk =>
            if oa ≤ blk.size ∧ ob ≤ blk.size then
              .ok (.int (if ob ≤ oa then 1 else 0))
            else .error .undefinedValue
        | none => .error .undefinedValue
      else .error .undefinedValue
  | _, _, _ => .error .undefinedValue

/-- Evaluate an expression at its annotated type. -/
def evalExpr (env : Env) (m : Mem) : SExpr → Except Fault Val
  | .num n _ => .ok (.int (n : Int))
  | .hexNum n _ => .ok (.int (n : Int))
  | .var x _ =>
      match env x with
      | some v => .ok v
      | none => .error .unboundVariable
  | .index a i t =>
      match evalExpr env m a with
      | .error f => .error f
      | .ok av =>
          match evalExpr env m i with
          | .error f => .error f
          | .ok iv =>
              match av, iv with
              | .ptr b o, .int k =>
                  match m.ptrAdd (.ptr b o)
                      (Ty.interpret i.ty.target k * (Ty.sizeOf t.target : Int)) with
                  | .ok (.ptr b' o') =>
                      match Chunk.ofTy? t.target with
                      | none => .error .badChunk
                      | some c => m.load c b' o'
                  | .ok _ => .error .undefinedValue
                  | .error f => .error f
              | _, _ => .error .undefinedValue
  | .un op a t =>
      match evalExpr env m a with
      | .error f => .error f
      | .ok v =>
          match op with
          | .not => Val.unary .i32 .logicalNot v
          | .neg =>
              match castVal a.ty t v with
              | .error f => .error f
              | .ok v' => Val.unary t.target .neg v'
  | .arith op a b t =>
      match evalExpr env m a with
      | .error f => .error f
      | .ok va =>
          match evalExpr env m b with
          | .error f => .error f
          | .ok vb =>
              match castVal a.ty t va, castVal b.ty t vb with
              | .ok va', .ok vb' => Val.arith t.target (arithOpToVal op) va' vb'
              | .error f, _ => .error f
              | _, .error f => .error f
  | .cmp op a b =>
      match STy.usualConversion a.ty b.ty with
      | none => .error .undefinedValue
      | some tc =>
          match evalExpr env m a with
          | .error f => .error f
          | .ok va =>
              match evalExpr env m b with
              | .error f => .error f
              | .ok vb =>
                  match castVal a.ty tc va, castVal b.ty tc vb with
                  | .ok va', .ok vb' => Val.compare tc.target (cmpOpToVal op) va' vb'
                  | .error f, _ => .error f
                  | _, .error f => .error f
  | .ptrCmp op a b =>
      match evalExpr env m a with
      | .error f => .error f
      | .ok va =>
          match evalExpr env m b with
          | .error f => .error f
          | .ok vb => pointerOrder m op va vb
  | .land a b =>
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
  | .lor a b =>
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
  | .cond c a b t =>
      match evalExpr env m c with
      | .error f => .error f
      | .ok vc =>
          match Val.truthy vc with
          | .error f => .error f
          | .ok true =>
              match evalExpr env m a with
              | .error f => .error f
              | .ok va => castVal a.ty t va
          | .ok false =>
              match evalExpr env m b with
              | .error f => .error f
              | .ok vb => castVal b.ty t vb
  | .shift op a b t =>
      match evalExpr env m a with
      | .error f => .error f
      | .ok va =>
          match evalExpr env m b with
          | .error f => .error f
          | .ok vb =>
              match castVal a.ty t va, castVal b.ty b.ty.promote vb with
              | .ok va', .ok vb' => Val.arith t.target (shiftOpToVal op) va' vb'
              | .error f, _ => .error f
              | _, .error f => .error f
  | .cast a t =>
      match evalExpr env m a with
      | .error f => .error f
      | .ok v => castVal a.ty t v
  | .addrOfIndex a i t =>
      match evalExpr env m a with
      | .error f => .error f
      | .ok av =>
          match evalExpr env m i with
          | .error f => .error f
          | .ok iv =>
              match t with
              | .ptr τ =>
                  match av, iv with
                  | .ptr b o, .int k =>
                      match m.ptrAdd (.ptr b o)
                          (Ty.interpret i.ty.target k * (Ty.sizeOf τ.target : Int)) with
                      | .ok (.ptr b' o') => .ok (.ptr b' o')
                      | .ok _ => .error .undefinedValue
                      | .error f => .error f
                  | _, _ => .error .undefinedValue
              | _ => .error .undefinedValue
  | .fieldLoad base _ off t =>
      match evalExpr env m base with
      | .error f => .error f
      | .ok v =>
          match v with
          | .ptr b o =>
              match Chunk.ofTy? t.target with
              | none => .error .badChunk
              | some c => m.load c b (o + off)
          | _ => .error .undefinedValue
  | .addrOfField base _ off _ =>
      match evalExpr env m base with
      | .error f => .error f
      | .ok v =>
          match v with
          | .ptr b o => .ok (.ptr b (o + off))
          | _ => .error .undefinedValue
  | .decay base _ off _ =>
      match evalExpr env m base with
      | .error f => .error f
      | .ok v =>
          match v with
          | .ptr b o => .ok (.ptr b (o + off))
          | _ => .error .undefinedValue
  | .memcmp a b n =>
      match evalExpr env m a with
      | .error f => .error f
      | .ok va =>
          match evalExpr env m b with
          | .error f => .error f
          | .ok vb =>
              match va, vb with
              | .ptr ba oa, .ptr bb ob =>
                  match bytesEqual m (ba, oa) (bb, ob) n with
                  | .error f => .error f
                  | .ok true => .ok (.int 0)
                  | .ok false => .ok (.int 1)
              | _, _ => .error .undefinedValue
  | .bswap32 a =>
      match evalExpr env m a with
      | .error f => .error f
      | .ok v =>
          match v with
          | .int x => .ok (.int (bswap32Word x))
          | _ => .error .undefinedValue
  | .sizeofType t => .ok (.int (STy.sizeOf t : Int))
  | .sizeofExpr e => .ok (.int (STy.sizeOf e.ty : Int))
  | .alignofType t => .ok (.int (STy.alignOf t : Int))
  | .offsetofField _ _ off => .ok (.int (off : Int))
  | .undef _ => .ok .undef

/-! ## Local array allocation -/

/-- Store an array initializer list left to right at consecutive element
offsets: each initializer is evaluated, converted to the element type and
stored at `k * sizeof element`. A first fault stops the list. -/
def storeArrayInits (env : Env) (m : Mem) (b : Block) (t : STy) (k : Nat) :
    List SExpr → Except Fault Mem
  | [] => .ok m
  | e :: es =>
      match evalExpr env m e with
      | .error f => .error f
      | .ok v =>
          match castVal e.ty t v with
          | .error f => .error f
          | .ok v' =>
              match Chunk.ofTy? t.target with
              | none => .error .badChunk
              | some c =>
                  match m.store c b (k * STy.sizeOf t) v' with
                  | .error f => .error f
                  | .ok m' => storeArrayInits env m' b t (k + 1) es

/-- Zero-fill `count` array elements starting at element `k`, with a converted
zero of the element type: C's initialization of the elements a braced
initializer does not name. -/
def zeroFillArray (m : Mem) (b : Block) (t : STy) (k : Nat) :
    Nat → Except Fault Mem
  | 0 => .ok m
  | c + 1 =>
      match castVal .int t (.int 0) with
      | .error f => .error f
      | .ok v =>
          match Chunk.ofTy? t.target with
          | none => .error .badChunk
          | some ch =>
              match m.store ch b (k * STy.sizeOf t) v with
              | .error f => .error f
              | .ok m' => zeroFillArray m' b t (k + 1) c

/-- A local array declaration: allocate `n` elements of type `t`, store the
braced initializer's values left to right, zero-fill the elements it does not
name, and bind `x` to the first element's address. With no initializer the
allocation stays wholly undefined, C's indeterminate automatic array. -/
def declArrayExec (env : Env) (m : Mem) (x : VarName) (t : STy) (n : Nat)
    (init : Option (List SExpr)) : Except Fault (Env × Mem) :=
  let r := Mem.alloc m (n * STy.sizeOf t)
  let b := r.2
  let m0 := r.1
  match init with
  | none => .ok (Env.update env x (.ptr b 0), m0)
  | some xs =>
      match storeArrayInits env m0 b t 0 xs with
      | .error f => .error f
      | .ok m1 =>
          match zeroFillArray m1 b t xs.length (n - xs.length) with
          | .error f => .error f
          | .ok m2 => .ok (Env.update env x (.ptr b 0), m2)

/-- `constEval` agrees with `evalExpr` on the constant fragment: whenever it
returns an integer, evaluation returns that integer in every environment and
memory. The static-assert checker rests on this: an accepted condition is the
one the runtime computes. -/
theorem constEval_sound : ∀ (e : SExpr) (n : Int), constEval e = some n →
    ∀ (env : Env) (m : Mem), evalExpr env m e = .ok (.int n) := by
  intro e
  induction e with
  | num k t =>
      intro n h env m
      simp only [constEval, Option.some.injEq] at h
      subst h
      rfl
  | hexNum k t =>
      intro n h env m
      simp only [constEval, Option.some.injEq] at h
      subst h
      rfl
  | var x t =>
      intro n h env m
      simp [constEval] at h
  | index a i t iha ihi =>
      intro n h env m
      simp [constEval] at h
  | un op a t iha =>
      intro n h env m
      cases op with
      | not =>
          simp only [constEval] at h
          split at h
          · simp at h
          · rename_i av hav
            simp only [Option.some.injEq] at h
            subst h
            by_cases h0 : av = 0
            · simp [evalExpr, iha av hav env m, Val.unary, Val.truthy, h0]
            · simp [evalExpr, iha av hav env m, Val.unary, Val.truthy, h0]
      | neg =>
          simp only [constEval] at h
          split at h
          · simp at h
          · rename_i av hav
            split at h
            · rename_i v hv
              split at h
              · rename_i r hr
                simp only [Option.some.injEq] at h
                subst h
                have hnp : t.isPointer = false := val_cast_int_ok_notPointer hv
                have hcast : castVal a.ty t (.int av) = .ok (.int v) := by
                  rw [castVal_int_notPointer hnp]
                  exact hv
                simp [evalExpr, iha av hav env m, hcast, hr]
              · simp at h
            · simp at h
  | arith op a b t iha ihb =>
      intro n h env m
      simp only [constEval] at h
      split at h
      · rename_i av bv hav hbv
        split at h
        · rename_i av' bv' hv hv'
          split at h
          · rename_i r hr
            simp only [Option.some.injEq] at h
            subst h
            have hnp : t.isPointer = false := val_cast_int_ok_notPointer hv
            have hcastA : castVal a.ty t (.int av) = .ok (.int av') := by
              rw [castVal_int_notPointer hnp]
              exact hv
            have hcastB : castVal b.ty t (.int bv) = .ok (.int bv') := by
              rw [castVal_int_notPointer hnp]
              exact hv'
            simp [evalExpr, iha av hav env m, ihb bv hbv env m, hcastA, hcastB, hr]
          · simp at h
        · simp at h
      · simp at h
  | cmp op a b iha ihb =>
      intro n h env m
      simp only [constEval] at h
      split at h
      · simp at h
      · rename_i tc htc
        split at h
        · rename_i av bv hav hbv
          split at h
          · rename_i av' bv' hv hv'
            split at h
            · rename_i r hr
              simp only [Option.some.injEq] at h
              subst h
              have hnp : tc.isPointer = false := val_cast_int_ok_notPointer hv
              have hcastA : castVal a.ty tc (.int av) = .ok (.int av') := by
                rw [castVal_int_notPointer hnp]
                exact hv
              have hcastB : castVal b.ty tc (.int bv) = .ok (.int bv') := by
                rw [castVal_int_notPointer hnp]
                exact hv'
              simp [evalExpr, htc, iha av hav env m, ihb bv hbv env m,
                hcastA, hcastB, hr]
            · simp at h
          · simp at h
        · simp at h
  | ptrCmp op a b iha ihb =>
      intro n h env m
      simp [constEval] at h
  | land a b iha ihb =>
      intro n h env m
      simp only [constEval] at h
      split at h
      · simp at h
      · rename_i av hav
        by_cases h0 : av = 0
        · rw [if_pos h0] at h
          simp only [Option.some.injEq] at h
          subst h
          simp [evalExpr, iha av hav env m, Val.truthy, h0]
        · rw [if_neg h0] at h
          split at h
          · rename_i bv hbv
            simp only [Option.some.injEq] at h
            subst h
            by_cases hb0 : bv = 0
            · simp [evalExpr, iha av hav env m, ihb bv hbv env m, Val.truthy, h0, hb0]
            · simp [evalExpr, iha av hav env m, ihb bv hbv env m, Val.truthy, h0, hb0]
          · simp at h
  | lor a b iha ihb =>
      intro n h env m
      simp only [constEval] at h
      split at h
      · simp at h
      · rename_i av hav
        by_cases h0 : av = 0
        · rw [if_neg (by simpa using h0)] at h
          split at h
          · rename_i bv hbv
            simp only [Option.some.injEq] at h
            subst h
            by_cases hb0 : bv = 0
            · simp [evalExpr, iha av hav env m, ihb bv hbv env m, Val.truthy, h0, hb0]
            · simp [evalExpr, iha av hav env m, ihb bv hbv env m, Val.truthy, h0, hb0]
          · simp at h
        · rw [if_pos (by simpa using h0)] at h
          simp only [Option.some.injEq] at h
          subst h
          simp [evalExpr, iha av hav env m, Val.truthy, h0]
  | cond c a b t ihc iha ihb =>
      intro n h env m
      simp [constEval] at h
  | shift op a b t iha ihb =>
      intro n h env m
      simp only [constEval] at h
      split at h
      · rename_i av bv hav hbv
        split at h
        · rename_i av' bv' hv hv'
          split at h
          · rename_i r hr
            simp only [Option.some.injEq] at h
            subst h
            have hnpt : t.isPointer = false := val_cast_int_ok_notPointer hv
            have hnpb : b.ty.promote.isPointer = false :=
              val_cast_int_ok_notPointer hv'
            have hcastA : castVal a.ty t (.int av) = .ok (.int av') := by
              rw [castVal_int_notPointer hnpt]
              exact hv
            have hcastB : castVal b.ty b.ty.promote (.int bv) = .ok (.int bv') := by
              rw [castVal_int_notPointer hnpb]
              exact hv'
            simp [evalExpr, iha av hav env m, ihb bv hbv env m, hcastA, hcastB, hr]
          · simp at h
        · simp at h
      · simp at h
  | cast a t iha =>
      intro n h env m
      simp only [constEval] at h
      split at h
      · simp at h
      · rename_i av hav
        split at h
        · rename_i r hr
          simp only [Option.some.injEq] at h
          subst h
          have hnp : t.isPointer = false := val_cast_int_ok_notPointer hr
          have hcast : castVal a.ty t (.int av) = .ok (.int r) := by
            rw [castVal_int_notPointer hnp]
            exact hr
          simp [evalExpr, iha av hav env m, hcast]
        · simp at h
  | addrOfIndex a i t iha ihi =>
      intro n h env m
      simp [constEval] at h
  | fieldLoad base fname off t ihb =>
      intro n h env m
      simp [constEval] at h
  | addrOfField base fname off t ihb =>
      intro n h env m
      simp [constEval] at h
  | decay base fname off t ihb =>
      intro n h env m
      simp [constEval] at h
  | memcmp a b n iha ihb =>
      intro n' h env m
      simp [constEval] at h
  | bswap32 a iha =>
      intro n h env m
      simp [constEval] at h
  | sizeofType t =>
      intro n h env m
      simp only [constEval, Option.some.injEq] at h
      subst h
      rfl
  | sizeofExpr e ih =>
      intro n h env m
      simp only [constEval, Option.some.injEq] at h
      subst h
      rfl
  | alignofType t =>
      intro n h env m
      simp only [constEval, Option.some.injEq] at h
      subst h
      rfl
  | offsetofField base fname off =>
      intro n h env m
      simp only [constEval, Option.some.injEq] at h
      subst h
      rfl
  | undef t =>
      intro n h env m
      simp [constEval] at h

/-- Evaluate a library call's argument list against its parameter kinds, left
to right. An object-pointer parameter passes a pointer value through, and
`Val.undef` as well: an uninitialised pointer argument is passed as `undef` and
faults only when a use of it needs a concrete value. A size parameter converts
the integral argument to `u64`, and a non-integral value there faults. A first
fault stops the list. -/
def evalLibArgs (env : Env) (m : Mem) : List SExpr → List LibParam → Except Fault (List Val)
  | [], [] => .ok []
  | a :: as, p :: ps =>
      match evalExpr env m a with
      | .error f => .error f
      | .ok v =>
          match p with
          | .objPtr =>
              match v with
              | .ptr _ _ => evalLibArgs env m as ps >>= fun vs => .ok (v :: vs)
              | .undef => evalLibArgs env m as ps >>= fun vs => .ok (v :: vs)
              | _ => .error .undefinedValue
          | .size =>
              match castVal a.ty .u64 v with
              | .error f => .error f
              | .ok v' => evalLibArgs env m as ps >>= fun vs => .ok (v' :: vs)
          | .varargs => evalLibArgs env m as [.varargs] >>= fun vs => .ok (v :: vs)
  | _, _ => .ok []

/-- A library call's heap outcome: the argument list evaluated against the
library's parameter kinds, then the library's transition. The result type the
signature names is bound by the caller. -/
def externCallExec (env : Env) (m : Mem) (name : String) (args : List SExpr) :
    Except Fault (Mem × Val) :=
  match libSig name with
  | none => .error .unboundVariable
  | some (ps, _) =>
      match evalLibArgs env m args ps with
      | .error f => .error f
      | .ok vs => externExec name m vs

/-- A registry-aware library call's heap transition over already-converted
argument values: a modeled entry runs its transition on the evaluated values;
a modeled-partial entry returns its returning branch or maps its declared
abort to `undefinedValue`; an opaque or absent entry has no executable
transition and faults `undefinedValue`. -/
def externExecWith (R : ExternRegistry) (name : String) (m : Mem) (vs : List Val) :
    Except Fault (Mem × Val) :=
  match R.lookup name with
  | some (.modeled _ _ exec _) => exec vs m
  | some (.modeledPartial _ _ exec _) =>
      match exec vs m with
      | .ok (.returns m' v) => .ok (m', v)
      | .ok .aborts => .error .undefinedValue
      | .error f => .error f
  | _ => .error .undefinedValue

/-- A registry-aware library call's heap outcome: resolve the call through
`resolveTypedCall`, evaluate the arguments against the resolved signature with
`evalLibArgs`, and run the resulting values through `externExecWith`. A
resolution failure faults `unboundVariable`. -/
def externCallExecWith (R : ExternRegistry) (env : Env) (m : Mem) (name : String)
    (args : List SExpr) : Except Fault (Mem × Val) :=
  match resolveTypedCall R name with
  | .error _ => .error .unboundVariable
  | .ok (ps, _) =>
      match evalLibArgs env m args ps with
      | .error f => .error f
      | .ok vs => externExecWith R name m vs

/-- Evaluate an lvalue to the address it names. A local is a register and has
no address, so it faults `addressOfLocal`; an index is scaled pointer
addition. -/
def evalAddr (env : Env) (m : Mem) : SLValue → Except Fault (Block × Offset)
  | .var _ _ => .error .addressOfLocal
  | .index a i t =>
      match evalExpr env m a with
      | .error f => .error f
      | .ok av =>
          match evalExpr env m i with
          | .error f => .error f
          | .ok iv =>
              match av, iv with
              | .ptr b o, .int k =>
                  match m.ptrAdd (.ptr b o)
                      (Ty.interpret i.ty.target k * (Ty.sizeOf t.target : Int)) with
                  | .ok (.ptr b' o') => .ok (b', o')
                  | .ok _ => .error .undefinedValue
                  | .error f => .error f
              | _, _ => .error .undefinedValue

/-- Evaluate a call's argument list against the parameter type list, left to
right, converting each value from its expression's type to the parameter type.
A first fault stops the list. A length disagreement binds no argument, which
leaves the parameters unbound: a read of one then faults `unboundVariable`. -/
def evalArgs (env : Env) (m : Mem) : List SExpr → List STy → Except Fault (List Val)
  | [], [] => .ok []
  | a :: as, p :: ps =>
      match evalExpr env m a with
      | .error f => .error f
      | .ok v =>
          match castVal a.ty p v with
          | .error f => .error f
          | .ok v' =>
              match evalArgs env m as ps with
              | .error f => .error f
              | .ok vs => .ok (v' :: vs)
  | _, _ => .ok []

/-- Evaluate a condition: a concrete integer or pointer at C's truth values. -/
def evalCond (env : Env) (m : Mem) (e : SExpr) : Except Fault Bool :=
  match evalExpr env m e with
  | .error f => .error f
  | .ok v => Val.truthy v

/-- Store a value through a heap lvalue: convert it from the assigned
expression's type to the element type, then store at that type's chunk. Local
assignment is the statement relation's own rule. -/
def storeLValue (env : Env) (m : Mem) (lv : SLValue) (src : STy) (v : Val) :
    Except Fault Mem :=
  match castVal src lv.ty v with
  | .error f => .error f
  | .ok v' =>
      match evalAddr env m lv with
      | .error f => .error f
      | .ok (b, o) =>
          match Chunk.ofTy? lv.ty.target with
          | none => .error .badChunk
          | some c => m.store c b o v'

/-- Bind a parameter list to an argument list. A missing argument leaves the
remaining parameters unbound, and a read of one faults `unboundVariable`. -/
def bindParams : List (String × STy) → List Val → Env
  | [], _ => fun _ => none
  | _ :: _, [] => fun _ => none
  | (x, _) :: ps, v :: vs => fun y => if y = x then some v else bindParams ps vs y

/-! ## States and continuations -/

/-- A continuation: what runs when the current statement finishes. A `frame`
is a call boundary and holds the caller's locals, the destination it binds
with that destination's declared type, the caller's return type and the
continuation to resume. -/
inductive SCont where
  /-- The function body's end. Falling off it faults. -/
  | stop
  /-- Run the following statement. -/
  | seq (b : SStmt) (k : SCont)
  /-- A loop: re-evaluate the condition after the body finishes. -/
  | loop (c : SExpr) (body : SStmt) (k : SCont)
  /-- A call boundary. -/
  | frame (env : Env) (dest : Option (VarName × STy)) (retTy : STy) (k : SCont)

/-- Every statement a continuation can execute declares no cell. -/
def SCont.cellFree : SCont → Bool
  | .stop => true
  | .seq b k => b.cellFree && k.cellFree
  | .loop _ body k => body.cellFree && k.cellFree
  | .frame _ _ _ k => k.cellFree

/-- A machine state: the visible locals, the heap, the program a call
resolves its callee in, the return type of the function whose body is running,
the statement being executed, and the continuation. -/
structure SState where
  env : Env
  mem : Mem
  prog : Program
  retTy : STy
  stmt : SStmt
  k : SCont

/-- The current statement and every statement the continuation can execute
declare no cell. -/
def SState.cellFree (s : SState) : Bool := s.stmt.cellFree && s.k.cellFree

/-- The result of one step or a finished execution. -/
inductive SOutcome where
  | step (s : SState)
  | ret (v : Val) (m : Mem)
  | fault (f : Fault)

/-! ## The step relation -/

mutual

/-- One step. -/
inductive SStep : SState → SOutcome → Prop where
  /-- The empty statement resumes its continuation. -/
  | skipStep {env : Env} {m : Mem} {p : Program} {retTy : STy} {k : SCont}
      {o : SOutcome} (h : SResume env m p retTy k o) :
      SStep ⟨env, m, p, retTy, .skip, k⟩ o
  /-- A sequence runs its first statement with the second as its
  continuation. -/
  | seqStep {env : Env} {m : Mem} {p : Program} {retTy : STy} {a b : SStmt}
      {k : SCont} :
      SStep ⟨env, m, p, retTy, .seq a b, k⟩
        (.step ⟨env, m, p, retTy, a, .seq b k⟩)
  /-- A block runs its body at the same continuation. Its declarations stay in
  the runtime environment, and freshness makes them unobservable to a
  well-typed continuation. -/
  | blockStep {env : Env} {m : Mem} {p : Program} {retTy : STy} {body : SStmt}
      {k : SCont} :
      SStep ⟨env, m, p, retTy, .block body, k⟩
        (.step ⟨env, m, p, retTy, body, k⟩)
  /-- A declaration binds its initializer's value converted to the declared
  type. -/
  | declOk {env : Env} {m : Mem} {p : Program} {retTy : STy} {x : VarName}
      {t : STy} {e : SExpr} {v v' : Val} {k : SCont} {o : SOutcome}
      (he : evalExpr env m e = .ok v)
      (hc : castVal e.ty t v = .ok v')
      (h : SResume (Env.update env x v') m p retTy k o) :
      SStep ⟨env, m, p, retTy, .decl x t e, k⟩ o
  /-- A declaration's initializer faulted. -/
  | declFault {env : Env} {m : Mem} {p : Program} {retTy : STy} {x : VarName}
      {t : STy} {e : SExpr} {f : Fault} {k : SCont}
      (he : evalExpr env m e = .error f) :
      SStep ⟨env, m, p, retTy, .decl x t e, k⟩ (.fault f)
  /-- A declaration's initializer has no conversion to the declared type. -/
  | declCastFault {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {x : VarName} {t : STy} {e : SExpr} {v : Val} {f : Fault} {k : SCont}
      (he : evalExpr env m e = .ok v) (hc : castVal e.ty t v = .error f) :
      SStep ⟨env, m, p, retTy, .decl x t e, k⟩ (.fault f)
  /-- An addressable local allocates a cell of its declared type and binds the
  name to the cell's address, at the pointer type. -/
  | declCell {env : Env} {m : Mem} {p : Program} {retTy : STy} {x : VarName}
      {t : STy} {m' : Mem} {b : Block} {k : SCont} {o : SOutcome}
      (ha : m.alloc (STy.sizeOf t) = (m', b))
      (h : SResume (Env.update env x (.ptr b 0)) m' p retTy k o) :
      SStep ⟨env, m, p, retTy, .declCell x t, k⟩ o
  /-- A local array declaration allocates its elements, stores the initializer,
  zero-fills the rest, and resumes with the name bound to the first element's
  address. -/
  | declArrayOk {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {x : VarName} {t : STy} {n : Nat} {init : Option (List SExpr)}
      {env' : Env} {m' : Mem} {k : SCont} {o : SOutcome}
      (hx : declArrayExec env m x t n init = .ok (env', m'))
      (h : SResume env' m' p retTy k o) :
      SStep ⟨env, m, p, retTy, .declArray x t n init, k⟩ o
  /-- A local array declaration's allocation, initializer evaluation, store or
  conversion faulted. -/
  | declArrayFault {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {x : VarName} {t : STy} {n : Nat} {init : Option (List SExpr)}
      {f : Fault} {k : SCont}
      (hx : declArrayExec env m x t n init = .error f) :
      SStep ⟨env, m, p, retTy, .declArray x t n init, k⟩ (.fault f)
  /-- A local assignment converts the right-hand side to the local's type and
  updates the environment. -/
  | assignLocal {env : Env} {m : Mem} {p : Program} {retTy : STy} {x : VarName}
      {t : STy} {e : SExpr} {v v' : Val} {k : SCont} {o : SOutcome}
      (he : evalExpr env m e = .ok v)
      (hc : castVal e.ty t v = .ok v')
      (h : SResume (Env.update env x v') m p retTy k o) :
      SStep ⟨env, m, p, retTy, .assign (.var x t) e, k⟩ o
  /-- A local assignment's expression faulted. -/
  | assignLocalFault {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {x : VarName} {t : STy} {e : SExpr} {f : Fault} {k : SCont}
      (he : evalExpr env m e = .error f) :
      SStep ⟨env, m, p, retTy, .assign (.var x t) e, k⟩ (.fault f)
  /-- A local assignment's value has no conversion to the local's type. -/
  | assignLocalCastFault {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {x : VarName} {t : STy} {e : SExpr} {v : Val} {f : Fault} {k : SCont}
      (he : evalExpr env m e = .ok v) (hc : castVal e.ty t v = .error f) :
      SStep ⟨env, m, p, retTy, .assign (.var x t) e, k⟩ (.fault f)
  /-- A heap assignment converts the right-hand side to the element type and
  stores through the lvalue. -/
  | assignHeap {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {a : SExpr} {i : SExpr} {t : STy}
      {e : SExpr} {v : Val} {m' : Mem} {k : SCont} {o : SOutcome}
      (he : evalExpr env m e = .ok v)
      (hs : storeLValue env m (.index a i t) e.ty v = .ok m')
      (h : SResume env m' p retTy k o) :
      SStep ⟨env, m, p, retTy, .assign (.index a i t) e, k⟩ o
  /-- A heap assignment's expression faulted. -/
  | assignHeapEvalFault {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {a : SExpr} {i : SExpr} {t : STy} {e : SExpr} {f : Fault} {k : SCont}
      (he : evalExpr env m e = .error f) :
      SStep ⟨env, m, p, retTy, .assign (.index a i t) e, k⟩ (.fault f)
  /-- A heap assignment's conversion or store faulted. -/
  | assignHeapStoreFault {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {a : SExpr} {i : SExpr} {t : STy} {e : SExpr} {v : Val} {f : Fault} {k : SCont}
      (he : evalExpr env m e = .ok v)
      (hs : storeLValue env m (.index a i t) e.ty v = .error f) :
      SStep ⟨env, m, p, retTy, .assign (.index a i t) e, k⟩ (.fault f)
  /-- `if` with a true condition enters the then-branch. -/
  | iteTrue {env : Env} {m : Mem} {p : Program} {retTy : STy} {c : SExpr}
      {t e : SStmt} {k : SCont} (h : evalCond env m c = .ok true) :
      SStep ⟨env, m, p, retTy, .ite c t e, k⟩ (.step ⟨env, m, p, retTy, t, k⟩)
  /-- `if` with a false condition enters the else-branch. -/
  | iteFalse {env : Env} {m : Mem} {p : Program} {retTy : STy} {c : SExpr}
      {t e : SStmt} {k : SCont} (h : evalCond env m c = .ok false) :
      SStep ⟨env, m, p, retTy, .ite c t e, k⟩ (.step ⟨env, m, p, retTy, e, k⟩)
  /-- A condition faulted. -/
  | iteFault {env : Env} {m : Mem} {p : Program} {retTy : STy} {c : SExpr}
      {t e : SStmt} {k : SCont} {f : Fault} (h : evalCond env m c = .error f) :
      SStep ⟨env, m, p, retTy, .ite c t e, k⟩ (.fault f)
  /-- A loop tests its condition through the loop continuation. -/
  | loopEnter {env : Env} {m : Mem} {p : Program} {retTy : STy} {c : SExpr}
      {body : SStmt} {k : SCont} {o : SOutcome}
      (h : SResume env m p retTy (.loop c body k) o) :
      SStep ⟨env, m, p, retTy, .loop c body, k⟩ o
  /-- A value-less return unwinds to the call frame, in a `void` function. -/
  | retNone {env : Env} {m : Mem} {p : Program} {retTy : STy} {k : SCont}
      {o : SOutcome} (hrt : retTy = .void)
      (h : SResumeRet env m p retTy k .undef o) :
      SStep ⟨env, m, p, retTy, .ret none, k⟩ o
  /-- A value return converts to the function's return type and unwinds to the
  call frame. -/
  | retSome {env : Env} {m : Mem} {p : Program} {retTy : STy} {e : SExpr}
      {v v' : Val} {k : SCont} {o : SOutcome}
      (he : evalExpr env m e = .ok v) (hc : castVal e.ty retTy v = .ok v')
      (h : SResumeRet env m p retTy k v' o) :
      SStep ⟨env, m, p, retTy, .ret (some e), k⟩ o
  /-- A return expression faulted. -/
  | retFault {env : Env} {m : Mem} {p : Program} {retTy : STy} {e : SExpr}
      {f : Fault} {k : SCont} (he : evalExpr env m e = .error f) :
      SStep ⟨env, m, p, retTy, .ret (some e), k⟩ (.fault f)
  /-- A return value has no conversion to the function's return type. -/
  | retCastFault {env : Env} {m : Mem} {p : Program} {retTy : STy} {e : SExpr}
      {v : Val} {f : Fault} {k : SCont}
      (he : evalExpr env m e = .ok v) (hc : castVal e.ty retTy v = .error f) :
      SStep ⟨env, m, p, retTy, .ret (some e), k⟩ (.fault f)
  /-- A call to a defined function converts its arguments to the parameter
  types, pushes a frame and enters its body at the callee's return type. -/
  | call {env : Env} {m : Mem} {p : Program} {retTy : STy} {fname : String}
      {args : List SExpr} {dest : Option (VarName × STy)} {fn : SFunc}
      {vs : List Val} {k : SCont}
      (hfn : p.lookup fname = some fn)
      (hargs : evalArgs env m args (fn.params.map (·.2)) = .ok vs) :
      SStep ⟨env, m, p, retTy, .call fname args dest, k⟩
        (.step ⟨bindParams fn.params vs, m, p, fn.ret, fn.body,
                .frame env dest retTy k⟩)
  /-- A call's argument list faulted. -/
  | callFault {env : Env} {m : Mem} {p : Program} {retTy : STy} {fname : String}
      {args : List SExpr} {dest : Option (VarName × STy)} {fn : SFunc}
      {k : SCont} {f : Fault} (hfn : p.lookup fname = some fn)
      (hargs : evalArgs env m args (fn.params.map (·.2)) = .error f) :
      SStep ⟨env, m, p, retTy, .call fname args dest, k⟩ (.fault f)
  /-- A call to a name the program does not define faults. -/
  | callUnresolved {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {fname : String} {args : List SExpr} {dest : Option (VarName × STy)}
      {k : SCont} (hfn : p.lookup fname = none) :
      SStep ⟨env, m, p, retTy, .call fname args dest, k⟩
        (.fault .unboundVariable)
  /-- A library call succeeds: its arguments evaluate and its transition
  produces the new heap, and the destination, when named, binds the result
  converted to its declared type before the continuation resumes. -/
  | externOk {env : Env} {m : Mem} {p : Program} {retTy : STy} {name : String}
      {args : List SExpr} {ps : List LibParam} {ret : STy}
      {dest : Option (VarName × STy)} {m' : Mem} {r : Val} {env' : Env}
      {k : SCont} {o : SOutcome}
      (hsig : libSig name = some (ps, ret))
      (hx : externCallExec env m name args = .ok (m', r))
      (hb : externBind env dest ret r = .ok env')
      (h : SResume env' m' p retTy k o) :
      SStep ⟨env, m, p, retTy, .externCall name args dest, k⟩ o
  /-- A library call's argument evaluation or transition faulted. -/
  | externCallFault {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {name : String} {args : List SExpr} {ps : List LibParam} {ret : STy}
      {dest : Option (VarName × STy)} {k : SCont} {f : Fault}
      (hsig : libSig name = some (ps, ret))
      (hx : externCallExec env m name args = .error f) :
      SStep ⟨env, m, p, retTy, .externCall name args dest, k⟩ (.fault f)
  /-- A library call's result has no conversion to the destination's type. -/
  | externDestCastFault {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {name : String} {args : List SExpr} {ps : List LibParam} {ret : STy}
      {dest : Option (VarName × STy)} {m' : Mem} {r : Val} {k : SCont} {f : Fault}
      (hsig : libSig name = some (ps, ret))
      (hx : externCallExec env m name args = .ok (m', r))
      (hb : externBind env dest ret r = .error f) :
      SStep ⟨env, m, p, retTy, .externCall name args dest, k⟩ (.fault f)
  /-- A library call to a name outside the signature table faults. -/
  | externUnresolved {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {name : String} {args : List SExpr} {dest : Option (VarName × STy)}
      {k : SCont} (hsig : libSig name = none) :
      SStep ⟨env, m, p, retTy, .externCall name args dest, k⟩
        (.fault .unboundVariable)

/-- What happens when a statement finishes. -/
inductive SResume : Env → Mem → Program → STy → SCont → SOutcome → Prop where
  /-- Falling off the end of a function body faults. -/
  | stop {env : Env} {m : Mem} {p : Program} {retTy : STy} :
      SResume env m p retTy .stop (.fault .fellOffEnd)
  /-- The following statement runs. -/
  | seq {env : Env} {m : Mem} {p : Program} {retTy : STy} {b : SStmt}
      {k : SCont} : SResume env m p retTy (.seq b k)
        (.step ⟨env, m, p, retTy, b, k⟩)
  /-- A true loop condition runs the body and re-tests. -/
  | loopTrue {env : Env} {m : Mem} {p : Program} {retTy : STy} {c : SExpr}
      {body : SStmt} {k : SCont} (h : evalCond env m c = .ok true) :
      SResume env m p retTy (.loop c body k)
        (.step ⟨env, m, p, retTy, body, .loop c body k⟩)
  /-- A false loop condition leaves the loop. -/
  | loopFalse {env : Env} {m : Mem} {p : Program} {retTy : STy} {c : SExpr}
      {body : SStmt} {k : SCont} {o : SOutcome}
      (h : evalCond env m c = .ok false) (hk : SResume env m p retTy k o) :
      SResume env m p retTy (.loop c body k) o
  /-- A loop condition faulted. -/
  | loopFault {env : Env} {m : Mem} {p : Program} {retTy : STy} {c : SExpr}
      {body : SStmt} {k : SCont} {f : Fault} (h : evalCond env m c = .error f) :
      SResume env m p retTy (.loop c body k) (.fault f)
  /-- Falling off the end of a callee body at a frame faults. -/
  | frame {env : Env} {m : Mem} {p : Program} {retTy : STy} {env' : Env}
      {dest : Option (VarName × STy)} {retTy' : STy} {k : SCont} :
      SResume env m p retTy (.frame env' dest retTy' k) (.fault .fellOffEnd)

/-- A return unwinds the callee's continuations, converts the result to the
caller's destination type, binds it at the call frame, and resumes the
caller. -/
inductive SResumeRet : Env → Mem → Program → STy → SCont → Val → SOutcome → Prop where
  /-- At the function body's end the return is the outcome. -/
  | stop {env : Env} {m : Mem} {p : Program} {retTy : STy} (v : Val) :
      SResumeRet env m p retTy .stop v (.ret v m)
  /-- A return passes through the following statement. -/
  | seq {env : Env} {m : Mem} {p : Program} {retTy : STy} {b : SStmt}
      {k : SCont} {v : Val} {o : SOutcome}
      (h : SResumeRet env m p retTy k v o) :
      SResumeRet env m p retTy (.seq b k) v o
  /-- A return passes out of a loop. -/
  | loop {env : Env} {m : Mem} {p : Program} {retTy : STy} {c : SExpr}
      {body : SStmt} {k : SCont} {v : Val} {o : SOutcome}
      (h : SResumeRet env m p retTy k v o) :
      SResumeRet env m p retTy (.loop c body k) v o
  /-- A return binds its value at a frame with a destination and resumes the
  caller: the callee's type is converted to the destination's declared type and
  the caller's return type is restored. -/
  | frameSome {env : Env} {m : Mem} {p : Program} {retTy : STy} {env' : Env}
      {x : VarName} {t : STy} {retTy' : STy} {k : SCont} {v v' : Val}
      {o : SOutcome} (hc : castVal retTy t v = .ok v')
      (h : SResume (Env.update env' x v') m p retTy' k o) :
      SResumeRet env m p retTy (.frame env' (some (x, t)) retTy' k) v o
  /-- The callee's result has no conversion to the destination's type. -/
  | frameCastFault {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {env' : Env} {x : VarName} {t : STy} {retTy' : STy} {k : SCont}
      {v : Val} {f : Fault} (hc : castVal retTy t v = .error f) :
      SResumeRet env m p retTy (.frame env' (some (x, t)) retTy' k) v (.fault f)
  /-- A return resumes the caller at a frame without a destination. -/
  | frameNone {env : Env} {m : Mem} {p : Program} {retTy : STy} {env' : Env}
      {retTy' : STy} {k : SCont} {v : Val} {o : SOutcome}
      (h : SResume env' m p retTy' k o) :
      SResumeRet env m p retTy (.frame env' none retTy' k) v o

end

/-! ## Registry-aware execution -/

/-- A call to an opaque registry entry: the entry has no transition, so the
call's heap and result are related only by the contract's postcondition at an
argument list meeting its precondition. -/
inductive AssumedCall (R : ExternRegistry) : String → List Val → Mem → Val → Mem → Prop where
  | mk {name : String} {c : ExternContract} {id : AssumptionId}
      {h : c.trust = .assumed id} {args : List Val} {m : Mem} {v : Val} {m' : Mem}
      (hlookup : R.lookup name = some (.opaque c id h))
      (hpre : c.pre args m = true)
      (hpost : c.post args m v m') :
      AssumedCall R name args m v m'

/-- One step over a contract registry. The rules mirror `SStep`, with library
calls resolved and run through the supplied registry. This relation is
relational and claims no determinism. A resolved opaque entry has no
computable transition: `externExecWith` yields `.error .undefinedValue` and
defeats `externOk`, so without a witness the call takes the `externCallFault`
refusal fault. A successful opaque step exists only as `externOpaque`, from an
explicit `AssumedCall` witness; when a witness exists both derivations remain
possible for the same state, the `externCallFault` refusal and the
`externOpaque` step. An absent entry fails `resolveTypedCall` and steps
through `externResolveFault` with `.unboundVariable`. -/
inductive SStepWith (R : ExternRegistry) : SState → SOutcome → Prop where
  /-- The empty statement resumes its continuation. -/
  | skipStep {env : Env} {m : Mem} {p : Program} {retTy : STy} {k : SCont}
      {o : SOutcome} (h : SResume env m p retTy k o) :
      SStepWith R ⟨env, m, p, retTy, .skip, k⟩ o
  /-- A sequence runs its first statement with the second as its
  continuation. -/
  | seqStep {env : Env} {m : Mem} {p : Program} {retTy : STy} {a b : SStmt}
      {k : SCont} :
      SStepWith R ⟨env, m, p, retTy, .seq a b, k⟩
        (.step ⟨env, m, p, retTy, a, .seq b k⟩)
  /-- A block runs its body at the same continuation. -/
  | blockStep {env : Env} {m : Mem} {p : Program} {retTy : STy} {body : SStmt}
      {k : SCont} :
      SStepWith R ⟨env, m, p, retTy, .block body, k⟩
        (.step ⟨env, m, p, retTy, body, k⟩)
  /-- A declaration binds its initializer's value converted to the declared
  type. -/
  | declOk {env : Env} {m : Mem} {p : Program} {retTy : STy} {x : VarName}
      {t : STy} {e : SExpr} {v v' : Val} {k : SCont} {o : SOutcome}
      (he : evalExpr env m e = .ok v)
      (hc : castVal e.ty t v = .ok v')
      (h : SResume (Env.update env x v') m p retTy k o) :
      SStepWith R ⟨env, m, p, retTy, .decl x t e, k⟩ o
  /-- A declaration's initializer faulted. -/
  | declFault {env : Env} {m : Mem} {p : Program} {retTy : STy} {x : VarName}
      {t : STy} {e : SExpr} {f : Fault} {k : SCont}
      (he : evalExpr env m e = .error f) :
      SStepWith R ⟨env, m, p, retTy, .decl x t e, k⟩ (.fault f)
  /-- A declaration's initializer has no conversion to the declared type. -/
  | declCastFault {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {x : VarName} {t : STy} {e : SExpr} {v : Val} {f : Fault} {k : SCont}
      (he : evalExpr env m e = .ok v) (hc : castVal e.ty t v = .error f) :
      SStepWith R ⟨env, m, p, retTy, .decl x t e, k⟩ (.fault f)
  /-- An addressable local allocates a cell of its declared type and binds the
  name to the cell's address, at the pointer type. -/
  | declCell {env : Env} {m : Mem} {p : Program} {retTy : STy} {x : VarName}
      {t : STy} {m' : Mem} {b : Block} {k : SCont} {o : SOutcome}
      (ha : m.alloc (STy.sizeOf t) = (m', b))
      (h : SResume (Env.update env x (.ptr b 0)) m' p retTy k o) :
      SStepWith R ⟨env, m, p, retTy, .declCell x t, k⟩ o
  /-- A local array declaration allocates its elements, stores the initializer,
  zero-fills the rest, and resumes with the name bound to the first element's
  address. -/
  | declArrayOk {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {x : VarName} {t : STy} {n : Nat} {init : Option (List SExpr)}
      {env' : Env} {m' : Mem} {k : SCont} {o : SOutcome}
      (hx : declArrayExec env m x t n init = .ok (env', m'))
      (h : SResume env' m' p retTy k o) :
      SStepWith R ⟨env, m, p, retTy, .declArray x t n init, k⟩ o
  /-- A local array declaration's allocation, initializer evaluation, store or
  conversion faulted. -/
  | declArrayFault {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {x : VarName} {t : STy} {n : Nat} {init : Option (List SExpr)}
      {f : Fault} {k : SCont}
      (hx : declArrayExec env m x t n init = .error f) :
      SStepWith R ⟨env, m, p, retTy, .declArray x t n init, k⟩ (.fault f)
  /-- A local assignment converts the right-hand side to the local's type and
  updates the environment. -/
  | assignLocal {env : Env} {m : Mem} {p : Program} {retTy : STy} {x : VarName}
      {t : STy} {e : SExpr} {v v' : Val} {k : SCont} {o : SOutcome}
      (he : evalExpr env m e = .ok v)
      (hc : castVal e.ty t v = .ok v')
      (h : SResume (Env.update env x v') m p retTy k o) :
      SStepWith R ⟨env, m, p, retTy, .assign (.var x t) e, k⟩ o
  /-- A local assignment's expression faulted. -/
  | assignLocalFault {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {x : VarName} {t : STy} {e : SExpr} {f : Fault} {k : SCont}
      (he : evalExpr env m e = .error f) :
      SStepWith R ⟨env, m, p, retTy, .assign (.var x t) e, k⟩ (.fault f)
  /-- A local assignment's value has no conversion to the local's type. -/
  | assignLocalCastFault {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {x : VarName} {t : STy} {e : SExpr} {v : Val} {f : Fault} {k : SCont}
      (he : evalExpr env m e = .ok v) (hc : castVal e.ty t v = .error f) :
      SStepWith R ⟨env, m, p, retTy, .assign (.var x t) e, k⟩ (.fault f)
  /-- A heap assignment converts the right-hand side to the element type and
  stores through the lvalue. -/
  | assignHeap {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {a : SExpr} {i : SExpr} {t : STy}
      {e : SExpr} {v : Val} {m' : Mem} {k : SCont} {o : SOutcome}
      (he : evalExpr env m e = .ok v)
      (hs : storeLValue env m (.index a i t) e.ty v = .ok m')
      (h : SResume env m' p retTy k o) :
      SStepWith R ⟨env, m, p, retTy, .assign (.index a i t) e, k⟩ o
  /-- A heap assignment's expression faulted. -/
  | assignHeapEvalFault {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {a : SExpr} {i : SExpr} {t : STy} {e : SExpr} {f : Fault} {k : SCont}
      (he : evalExpr env m e = .error f) :
      SStepWith R ⟨env, m, p, retTy, .assign (.index a i t) e, k⟩ (.fault f)
  /-- A heap assignment's conversion or store faulted. -/
  | assignHeapStoreFault {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {a : SExpr} {i : SExpr} {t : STy} {e : SExpr} {v : Val} {f : Fault} {k : SCont}
      (he : evalExpr env m e = .ok v)
      (hs : storeLValue env m (.index a i t) e.ty v = .error f) :
      SStepWith R ⟨env, m, p, retTy, .assign (.index a i t) e, k⟩ (.fault f)
  /-- `if` with a true condition enters the then-branch. -/
  | iteTrue {env : Env} {m : Mem} {p : Program} {retTy : STy} {c : SExpr}
      {t e : SStmt} {k : SCont} (h : evalCond env m c = .ok true) :
      SStepWith R ⟨env, m, p, retTy, .ite c t e, k⟩ (.step ⟨env, m, p, retTy, t, k⟩)
  /-- `if` with a false condition enters the else-branch. -/
  | iteFalse {env : Env} {m : Mem} {p : Program} {retTy : STy} {c : SExpr}
      {t e : SStmt} {k : SCont} (h : evalCond env m c = .ok false) :
      SStepWith R ⟨env, m, p, retTy, .ite c t e, k⟩ (.step ⟨env, m, p, retTy, e, k⟩)
  /-- A condition faulted. -/
  | iteFault {env : Env} {m : Mem} {p : Program} {retTy : STy} {c : SExpr}
      {t e : SStmt} {k : SCont} {f : Fault} (h : evalCond env m c = .error f) :
      SStepWith R ⟨env, m, p, retTy, .ite c t e, k⟩ (.fault f)
  /-- A loop tests its condition through the loop continuation. -/
  | loopEnter {env : Env} {m : Mem} {p : Program} {retTy : STy} {c : SExpr}
      {body : SStmt} {k : SCont} {o : SOutcome}
      (h : SResume env m p retTy (.loop c body k) o) :
      SStepWith R ⟨env, m, p, retTy, .loop c body, k⟩ o
  /-- A value-less return unwinds to the call frame, in a `void` function. -/
  | retNone {env : Env} {m : Mem} {p : Program} {retTy : STy} {k : SCont}
      {o : SOutcome} (hrt : retTy = .void)
      (h : SResumeRet env m p retTy k .undef o) :
      SStepWith R ⟨env, m, p, retTy, .ret none, k⟩ o
  /-- A value return converts to the function's return type. -/
  | retSome {env : Env} {m : Mem} {p : Program} {retTy : STy} {e : SExpr}
      {v v' : Val} {k : SCont} {o : SOutcome}
      (he : evalExpr env m e = .ok v) (hc : castVal e.ty retTy v = .ok v')
      (h : SResumeRet env m p retTy k v' o) :
      SStepWith R ⟨env, m, p, retTy, .ret (some e), k⟩ o
  /-- A return expression faulted. -/
  | retFault {env : Env} {m : Mem} {p : Program} {retTy : STy} {e : SExpr}
      {f : Fault} {k : SCont} (he : evalExpr env m e = .error f) :
      SStepWith R ⟨env, m, p, retTy, .ret (some e), k⟩ (.fault f)
  /-- A return value has no conversion to the function's return type. -/
  | retCastFault {env : Env} {m : Mem} {p : Program} {retTy : STy} {e : SExpr}
      {v : Val} {f : Fault} {k : SCont}
      (he : evalExpr env m e = .ok v) (hc : castVal e.ty retTy v = .error f) :
      SStepWith R ⟨env, m, p, retTy, .ret (some e), k⟩ (.fault f)
  /-- A call to a defined function converts its arguments, pushes a frame and
  enters its body at the callee's return type. -/
  | call {env : Env} {m : Mem} {p : Program} {retTy : STy} {fname : String}
      {args : List SExpr} {dest : Option (VarName × STy)} {fn : SFunc}
      {vs : List Val} {k : SCont}
      (hfn : p.lookup fname = some fn)
      (hargs : evalArgs env m args (fn.params.map (·.2)) = .ok vs) :
      SStepWith R ⟨env, m, p, retTy, .call fname args dest, k⟩
        (.step ⟨bindParams fn.params vs, m, p, fn.ret, fn.body,
                .frame env dest retTy k⟩)
  /-- A call's argument list faulted. -/
  | callFault {env : Env} {m : Mem} {p : Program} {retTy : STy} {fname : String}
      {args : List SExpr} {dest : Option (VarName × STy)} {fn : SFunc}
      {k : SCont} {f : Fault} (hfn : p.lookup fname = some fn)
      (hargs : evalArgs env m args (fn.params.map (·.2)) = .error f) :
      SStepWith R ⟨env, m, p, retTy, .call fname args dest, k⟩ (.fault f)
  /-- A call to a name the program does not define faults. -/
  | callUnresolved {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {fname : String} {args : List SExpr} {dest : Option (VarName × STy)}
      {k : SCont} (hfn : p.lookup fname = none) :
      SStepWith R ⟨env, m, p, retTy, .call fname args dest, k⟩
        (.fault .unboundVariable)
  /-- A registry library call whose signature resolves and whose modeled
  transition succeeds resumes with its destination bound. -/
  | externOk {env : Env} {m : Mem} {p : Program} {retTy : STy} {name : String}
      {args : List SExpr} {ps : List LibParam} {ret : STy}
      {dest : Option (VarName × STy)} {m' : Mem} {r : Val} {env' : Env}
      {k : SCont} {o : SOutcome}
      (hsig : resolveTypedCall R name = .ok (ps, ret))
      (hx : externCallExecWith R env m name args = .ok (m', r))
      (hb : externBind env dest ret r = .ok env')
      (h : SResume env' m' p retTy k o) :
      SStepWith R ⟨env, m, p, retTy, .externCall name args dest, k⟩ o
  /-- A registry library call's argument evaluation or transition faulted. A
resolved opaque entry has no computable transition: without an `AssumedCall`
witness, `externExecWith` yields `.error .undefinedValue` and the call takes
this refusal fault (even when a witness exists, this fault remains derivable
alongside `externOpaque` because `SStepWith` is relational and claims no
determinism). An absent entry never reaches this rule because `hsig` resolves
the call; it steps through `externResolveFault` with `.unboundVariable`. -/
  | externCallFault {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {name : String} {args : List SExpr} {ps : List LibParam} {ret : STy}
      {dest : Option (VarName × STy)} {k : SCont} {f : Fault}
      (hsig : resolveTypedCall R name = .ok (ps, ret))
      (hx : externCallExecWith R env m name args = .error f) :
      SStepWith R ⟨env, m, p, retTy, .externCall name args dest, k⟩ (.fault f)
  /-- A registry library call's result has no conversion to the destination's
  type. -/
  | externDestCastFault {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {name : String} {args : List SExpr} {ps : List LibParam} {ret : STy}
      {dest : Option (VarName × STy)} {m' : Mem} {r : Val} {k : SCont} {f : Fault}
      (hsig : resolveTypedCall R name = .ok (ps, ret))
      (hx : externCallExecWith R env m name args = .ok (m', r))
      (hb : externBind env dest ret r = .error f) :
      SStepWith R ⟨env, m, p, retTy, .externCall name args dest, k⟩ (.fault f)
  /-- A registry library call whose name does not resolve faults
  `unboundVariable`; the named diagnostic is produced by inference and
  checking before execution. -/
  | externResolveFault {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {name : String} {args : List SExpr} {dest : Option (VarName × STy)}
      {k : SCont} {e : ResolveError}
      (hsig : resolveTypedCall R name = .error e) :
      SStepWith R ⟨env, m, p, retTy, .externCall name args dest, k⟩
        (.fault .unboundVariable)
  /-- An opaque registry call steps from an explicit `AssumedCall` witness,
  evaluating its arguments against the resolved signature and binding the
  postcondition-satisfying result. -/
  | externOpaque {env : Env} {m : Mem} {p : Program} {retTy : STy}
      {name : String} {args : List SExpr} {ps : List LibParam} {ret : STy}
      {dest : Option (VarName × STy)} {vs : List Val} {m' : Mem} {r : Val}
      {env' : Env} {k : SCont} {o : SOutcome}
      (hsig : resolveTypedCall R name = .ok (ps, ret))
      (hargs : evalLibArgs env m args ps = .ok vs)
      (hassumed : AssumedCall R name vs m r m')
      (hb : externBind env dest ret r = .ok env')
      (h : SResume env' m' p retTy k o) :
      SStepWith R ⟨env, m, p, retTy, .externCall name args dest, k⟩ o

/-- A modeled registry call satisfying the contract's precondition and
returning a result satisfies the contract's postcondition. -/
theorem externExecWith_modeled_post {R : ExternRegistry} {name : String} {c : ExternContract} {h : c.trust = .modeled} {exec : List Val → Mem → Except Fault (Mem × Val)} {sound : ∀ args m, c.pre args m = true → ∃ v m', exec args m = .ok (m', v) ∧ c.post args m v m'} {vs : List Val} {m m' : Mem} {v : Val} (hlookup : R.lookup name = some (.modeled c h exec sound)) (hpre : c.pre vs m = true) (hexec : externExecWith R name m vs = .ok (m', v)) : c.post vs m v m' := by
  unfold externExecWith at hexec
  rw [hlookup] at hexec
  simp only at hexec
  obtain ⟨v0, m0, hexec0, hpost0⟩ := sound vs m hpre
  rw [hexec0] at hexec
  simp only [Except.ok.injEq, Prod.mk.injEq] at hexec
  obtain ⟨rfl, rfl⟩ := hexec
  exact hpost0

/-- A modeled-partial registry call satisfying the contract's precondition and
returning a result is not a declared abort and satisfies the contract's
postcondition. -/
theorem externExecWith_modeledPartial_post {R : ExternRegistry} {name : String} {c : ExternContract} {h : c.trust = .modeled} {exec : List Val → Mem → Except Fault ExternRun} {sound : ∀ args m, c.pre args m = true → (exec args m = .ok .aborts ∧ c.aborts args m ∧ ¬ ∃ v m', c.post args m v m') ∨ (∃ v m', exec args m = .ok (.returns m' v) ∧ ¬ c.aborts args m ∧ c.post args m v m')} {vs : List Val} {m m' : Mem} {v : Val} (hlookup : R.lookup name = some (.modeledPartial c h exec sound)) (hpre : c.pre vs m = true) (hexec : externExecWith R name m vs = .ok (m', v)) : ¬ c.aborts vs m ∧ c.post vs m v m' := by
  unfold externExecWith at hexec
  rw [hlookup] at hexec
  simp only at hexec
  rcases sound vs m hpre with ⟨hab, _, _⟩ | ⟨v0, m0, hret0, hnoab, hpost⟩
  · rw [hab] at hexec
    simp only at hexec
    cases hexec
  · rw [hret0] at hexec
    simp only [Except.ok.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl⟩ := hexec
    exact ⟨hnoab, hpost⟩

/-- An opaque registry call takes a successful step under an explicit
realization hypothesis of its contract, yielding the postcondition witness and
the step to the state after the call. -/
theorem externOpaque_step_under_realized {R : ExternRegistry} {c : ExternContract} {id : AssumptionId} {h : c.trust = .assumed id} {name : String} (hlookup : R.lookup name = some (.opaque c id h)) (hreal : c.Realized) {env : Env} {m : Mem} {p : Program} {retTy : STy} {args : List SExpr} {ps : List LibParam} {ret : STy} {vs : List Val} (hsig : resolveTypedCall R name = .ok (ps, ret)) (hargs : evalLibArgs env m args ps = .ok vs) (hpre : c.pre vs m = true) : ∃ v m', c.post vs m v m' ∧ SStepWith R ⟨env, m, p, retTy, .externCall name args none, .seq .skip .stop⟩ (.step ⟨env, m', p, retTy, .skip, .stop⟩) := by
  obtain ⟨v, m', hpost⟩ := hreal vs m hpre
  exact ⟨v, m', hpost,
    SStepWith.externOpaque hsig hargs (AssumedCall.mk hlookup hpre hpost) rfl SResume.seq⟩

/-! ## Runs -/

/-- `n` steps from `s` reach `o`. Fuel zero is the state itself, a one-step
return or fault is the corresponding step, and a continuing step composes with
the rest of the run. -/
inductive SRunN : SState → Nat → SOutcome → Prop where
  /-- Zero steps reach the state, encoded as a step outcome. -/
  | zero (s : SState) : SRunN s 0 (.step s)
  /-- A state that returns in one step. -/
  | ret {s : SState} {v : Val} {m : Mem} (h : SStep s (.ret v m)) :
      SRunN s 1 (.ret v m)
  /-- A state that faults in one step. -/
  | fault {s : SState} {f : Fault} (h : SStep s (.fault f)) : SRunN s 1 (.fault f)
  /-- One continuing step and the rest of the run. -/
  | step {s s' : SState} {o : SOutcome} {n : Nat} (h : SStep s (.step s'))
      (ht : SRunN s' n o) : SRunN s (n + 1) o

/-- A state halts at a scalar return or at a fault. -/
inductive SHaltsTo : SState → SOutcome → Prop where
  /-- The run ends in a return. -/
  | ret {s : SState} {v : Val} {m : Mem} {n : Nat} (h : SRunN s n (.ret v m)) :
      SHaltsTo s (.ret v m)
  /-- The run ends in a fault. -/
  | fault {s : SState} {f : Fault} {n : Nat} (h : SRunN s n (.fault f)) :
      SHaltsTo s (.fault f)

/-- A state diverges: after every positive step count there is a next state.
A halting state therefore does not diverge. -/
def SDiverges (s : SState) : Prop := ∀ n, ∃ s', SRunN s (n + 1) (.step s')

/-- The initial state of a call: the callee's body from its parameter
environment, at the callee's return type and at the function body's boundary.
The argument values are the caller's, bound at the parameter types unchanged:
their conversion belongs to the caller's side of the boundary, not to this
relation. -/
def initState (f : SFunc) (p : Program) (args : List Val) (m : Mem) : SState :=
  { env := bindParams f.params args, mem := m, prog := p,
    retTy := f.ret, stmt := f.body, k := .stop }

/-! ## The non-emptiness instance -/

/-- `uint64_t twoStmt(void) { uint64_t x = 0; x = 1; return x; }`: the local
declaration, the assignment and the return the shipped bodies combine. -/
def twoStmtFunc : SFunc where
  name := "twoStmt"
  ret := .u64
  params := []
  body := .seq (.decl "x" .u64 (.num 0 .int))
    (.seq (.assign (.var "x" .u64) (.num 1 .int))
      (.ret (some (.var "x" .u64))))

/-- The program of the two-statement witness. -/
def twoStmtProg : Program := { funcs := [twoStmtFunc] }

/-- The same body with `x = helper();` as the call statement `helper()` bound
to `x`; `helper` is defined nowhere in `unresolvedProg`. -/
def unresolvedFunc : SFunc where
  name := "unresolved"
  ret := .u64
  params := []
  body := .seq (.decl "x" .u64 (.num 0 .int))
    (.seq (.call "helper" [] (some ("x", .u64)))
      (.ret (some (.var "x" .u64))))

/-- The program that does not define the called name. -/
def unresolvedProg : Program := { funcs := [unresolvedFunc] }

/-- The step relation is inhabited and its unresolved-callee rule is
reachable: the two-statement function returns `.int 1` with the initial memory,
and the call to an absent name faults `unboundVariable`. -/
theorem source_step_inhabited :
    SHaltsTo (initState twoStmtFunc twoStmtProg [] Mem.empty) (.ret (.int 1) Mem.empty) ∧
      SHaltsTo (initState unresolvedFunc unresolvedProg [] Mem.empty)
        (.fault .unboundVariable) := by
  constructor
  · have h1 : SStep (initState twoStmtFunc twoStmtProg [] Mem.empty)
        (.step ⟨bindParams [] [], Mem.empty, twoStmtProg, .u64,
                .decl "x" .u64 (.num 0 .int),
                .seq (.seq (.assign (.var "x" .u64) (.num 1 .int))
                      (.ret (some (.var "x" .u64)))) SCont.stop⟩) :=
      SStep.seqStep
    have h2 : SStep ⟨bindParams [] [], Mem.empty, twoStmtProg, .u64,
                .decl "x" .u64 (.num 0 .int),
                .seq (.seq (.assign (.var "x" .u64) (.num 1 .int))
                      (.ret (some (.var "x" .u64)))) SCont.stop⟩
        (.step ⟨Env.update (bindParams [] []) "x" (.int 0), Mem.empty, twoStmtProg,
                .u64, .seq (.assign (.var "x" .u64) (.num 1 .int))
                      (.ret (some (.var "x" .u64))), SCont.stop⟩) :=
      SStep.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq
    have h3 : SStep ⟨Env.update (bindParams [] []) "x" (.int 0), Mem.empty,
                twoStmtProg, .u64,
                .seq (.assign (.var "x" .u64) (.num 1 .int))
                      (.ret (some (.var "x" .u64))), SCont.stop⟩
        (.step ⟨Env.update (bindParams [] []) "x" (.int 0), Mem.empty, twoStmtProg,
                .u64, .assign (.var "x" .u64) (.num 1 .int),
                .seq (.ret (some (.var "x" .u64))) SCont.stop⟩) :=
      SStep.seqStep
    have h4 : SStep ⟨Env.update (bindParams [] []) "x" (.int 0), Mem.empty,
                twoStmtProg, .u64, .assign (.var "x" .u64) (.num 1 .int),
                .seq (.ret (some (.var "x" .u64))) SCont.stop⟩
        (.step ⟨Env.update (Env.update (bindParams [] []) "x" (.int 0)) "x" (.int 1),
                Mem.empty, twoStmtProg, .u64, .ret (some (.var "x" .u64)),
                SCont.stop⟩) :=
      SStep.assignLocal (v := .int 1) (v' := .int 1) rfl rfl SResume.seq
    have h5 : SStep ⟨Env.update (Env.update (bindParams [] []) "x" (.int 0)) "x" (.int 1),
                Mem.empty, twoStmtProg, .u64, .ret (some (.var "x" .u64)),
                SCont.stop⟩ (.ret (.int 1) Mem.empty) :=
      SStep.retSome (v := .int 1) (v' := .int 1) rfl rfl
        (SResumeRet.stop (.int 1))
    exact SHaltsTo.ret
      (SRunN.step h1 (SRunN.step h2 (SRunN.step h3 (SRunN.step h4 (SRunN.ret h5)))))
  · have h1 : SStep (initState unresolvedFunc unresolvedProg [] Mem.empty)
        (.step ⟨bindParams [] [], Mem.empty, unresolvedProg, .u64,
                .decl "x" .u64 (.num 0 .int),
                .seq (.seq (.call "helper" [] (some ("x", .u64)))
                      (.ret (some (.var "x" .u64)))) SCont.stop⟩) :=
      SStep.seqStep
    have h2 : SStep ⟨bindParams [] [], Mem.empty, unresolvedProg, .u64,
                .decl "x" .u64 (.num 0 .int),
                .seq (.seq (.call "helper" [] (some ("x", .u64)))
                      (.ret (some (.var "x" .u64)))) SCont.stop⟩
        (.step ⟨Env.update (bindParams [] []) "x" (.int 0), Mem.empty,
                unresolvedProg, .u64,
                .seq (.call "helper" [] (some ("x", .u64)))
                  (.ret (some (.var "x" .u64))), SCont.stop⟩) :=
      SStep.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq
    have h3 : SStep ⟨Env.update (bindParams [] []) "x" (.int 0), Mem.empty,
                unresolvedProg, .u64,
                .seq (.call "helper" [] (some ("x", .u64)))
                  (.ret (some (.var "x" .u64))), SCont.stop⟩
        (.step ⟨Env.update (bindParams [] []) "x" (.int 0), Mem.empty,
                unresolvedProg, .u64, .call "helper" [] (some ("x", .u64)),
                .seq (.ret (some (.var "x" .u64))) SCont.stop⟩) :=
      SStep.seqStep
    have h4 : SStep ⟨Env.update (bindParams [] []) "x" (.int 0), Mem.empty,
                unresolvedProg, .u64, .call "helper" [] (some ("x", .u64)),
                .seq (.ret (some (.var "x" .u64))) SCont.stop⟩
        (.fault .unboundVariable) :=
      SStep.callUnresolved (by rfl)
    exact SHaltsTo.fault
      (SRunN.step h1 (SRunN.step h2 (SRunN.step h3 (SRunN.fault h4))))

#print axioms source_step_inhabited

end Sealean.C.Source
