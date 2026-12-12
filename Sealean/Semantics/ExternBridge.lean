/-
The bridge from the contract layer to the existing extern step rule: a concrete
`strlen` kernel over `Mem`, the generic world-preserving step theorem that
consumes `Step.extern` unchanged, the non-heap frame, and the concrete `strlen`
call.

No step rule is added. A world-preserving call is one whose contract post states
that the process world is unchanged outside the heap; the bridge turns such a
call into the existing `extern` step and carries the contract post into the
projected worlds.
-/

import Sealean.Semantics.ExternWorld
import Sealean.Semantics.ExternString
import Sealean.Semantics.Extern

namespace Sealean.Extern

open Sealean.Contracts

/-- A bounded scan for the first NUL at `(b, o)`: the number of bytes before it,
or the fault a bad cell produces. The scan is the concrete transition, not a
model of the library's instruction stream. -/
def strlenScan (m : Mem) (b : Block) (o : Offset) : Nat → Except Fault Nat
  | 0 => .error .outOfBounds
  | fuel + 1 =>
      match m.cell? b o with
      | some (.byte 0) => .ok 0
      | some (.byte _) =>
          match strlenScan m b (o + 1) fuel with
          | .ok k => .ok (k + 1)
          | .error f => .error f
      | _ => .error .uninitializedRead

/-- The scan's precondition: one string pointer and a successful scan within the
fuel. -/
def strlenScanPre (fuel : Nat) : List Val → Mem → Bool
  | [.ptr b o], m => (strlenScan m b o fuel).isOk
  | _, _ => false

/-- The scan's post: its result is the first-NUL index and the heap is
unchanged. -/
def strlenKernelPost (fuel : Nat) (args : List Val) (m : Mem) (v : Val)
    (m' : Mem) : Prop :=
  ∃ b : Block, ∃ o : Offset, ∃ k : Nat,
    args = [.ptr b o] ∧ strlenScan m b o fuel = .ok k ∧ v = .int (k : Int) ∧
      m' = m

/-- The concrete `strlen` kernel over the heap. -/
def strlenKernel : Kernel where
  name := "strlen"
  pre := strlenScanPre 6
  exec := fun args m =>
    match args with
    | [.ptr b o] =>
        match strlenScan m b o 6 with
        | .ok k => .ok (.int (k : Int)) m
        | .error f => .fault f
    | _ => .fault .undefinedValue
  post := strlenKernelPost 6

/-- The scan kernel satisfies its contract: whenever the precondition holds the
scan returns a length and the heap is unchanged. -/
theorem strlenKernel_satisfies : Kernel.Satisfies strlenKernel := by
  intro args m hpre
  match args with
  | [] => simp [strlenKernel, strlenScanPre] at hpre
  | [a] =>
      match a with
      | .ptr b o =>
          cases h : strlenScan m b o 6 with
          | ok k =>
              exact ⟨.int (k : Int), m, by simp [strlenKernel, h],
                b, o, k, rfl, h, rfl, rfl⟩
          | error f =>
              have hf : strlenKernel.pre [.ptr b o] m = false := by
                show (strlenScan m b o 6).isOk = false
                rw [h]
                rfl
              rw [hf] at hpre
              exact absurd hpre (by simp)
      | .undef => simp [strlenKernel, strlenScanPre] at hpre
      | .int _ => simp [strlenKernel, strlenScanPre] at hpre
  | _ :: _ :: _ => simp [strlenKernel, strlenScanPre] at hpre

/-- The scan kernel as a verified call target. -/
def strlenVerified : VerifiedKernel := ⟨strlenKernel, strlenKernel_satisfies⟩

/-- A world-preserving call steps under the existing `extern` rule: when the
kernel's post implies the contract's post on the projected worlds, the call
yields its value and heap, the contract post holds, and the caller's
continuation resumes. No step rule is added. -/
theorem worldPreserving_step {c : Contract} {kd : VerifiedKernel} {env : Env}
    {m : Mem} {args : List Expr} {dest : Option VarName} {k : Cont} {vs : List Val}
    (hargs : evalExprs env m args = .ok vs)
    (hpre : kd.kernel.pre vs m = true)
    (hwp : ∀ v m', kd.kernel.post vs m v m' →
      c.post (World.heapOnly m) vs (World.heapOnly m') v) :
    ∃ v m', kd.kernel.exec vs m = .ok v m' ∧
      c.post (World.heapOnly m) vs (World.heapOnly m') v ∧
      Step ⟨env, m, .extern kd args dest, k⟩ (finish (bindDest env dest v) m' k) := by
  obtain ⟨v, m', hexec, hpost⟩ := kd.sound vs m hpre
  exact ⟨v, m', hexec, hwp v m' hpost,
    Step.extern hargs hpre hexec (Resume_finish (bindDest env dest v) m' k)⟩

/-- A world-preserving call leaves every non-heap world field unchanged: the
`strlen` contract's post says the world is the same, so each process field is
equal. -/
theorem worldPreserving_worldFrame {w : World} {args : List Val} {w' : World}
    {v : Val} (h : strlenContract.post w args w' v) :
    w'.fds = w.fds ∧ w'.files = w.files ∧ w'.stats = w.stats ∧
      w'.errno = w.errno ∧ w'.passwd = w.passwd ∧ w'.group = w.group ∧
      w'.creds = w.creds ∧ w'.pid = w.pid ∧ w'.dlHandles = w.dlHandles ∧
      w'.log = w.log ∧ w'.lock = w.lock ∧ w'.exitHandlers = w.exitHandlers := by
  obtain ⟨-, -, -, -, -, -, hw⟩ := h
  rw [hw]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The concrete `strlen` step: a call whose argument is the `alice` fixture's
pointer and whose scan returns `5` steps under the extern rule and binds `5`. -/
theorem strlen_step {env : Env} {m : Mem} {args : List Expr}
    {dest : Option VarName} {k : Cont}
    (hargs : evalExprs env m args = .ok [.ptr 1 0])
    (hscan : strlenScan m 1 0 6 = .ok 5) :
    Step ⟨env, m, .extern strlenVerified args dest, k⟩
      (finish (bindDest env dest (.int 5)) m k) := by
  refine Step.extern hargs ?_ ?_ (Resume_finish _ _ _)
  · simp only [strlenVerified, strlenKernel, strlenScanPre]
    rw [hscan]
    rfl
  · simp only [strlenVerified, strlenKernel]
    rw [hscan]
    rfl

/-- The fixture: at block `1` the cells hold `alice` and a NUL, so the six-byte
scan returns `5`. -/
theorem strlenScan_alice :
    strlenScan (heapWithString [97, 108, 105, 99, 101]) 1 0 6 = .ok 5 := by
  rfl

/-- The `strlen` step exercised at the `alice` fixture. -/
theorem strlen_step_alice {env : Env} {dest : Option VarName} {k : Cont} :
    Step ⟨env, heapWithString [97, 108, 105, 99, 101],
      .extern strlenVerified [.const (.ptr 1 0) (.ptr .void)] dest, k⟩
      (finish (bindDest env dest (.int 5))
        (heapWithString [97, 108, 105, 99, 101]) k) :=
  strlen_step rfl strlenScan_alice

/-! ## Axiom report -/

#print axioms strlenKernel_satisfies
#print axioms worldPreserving_step
#print axioms worldPreserving_worldFrame
#print axioms strlen_step

end Sealean.Extern
