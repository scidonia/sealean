/-
Allocation and release as extern kernels: the allocator's freshness, extent
and undefined-writable contents, the release of a live block, and the step
rules a program uses to allocate and release through the kernel boundary.

Neither operation adds a statement form or a semantic rule: both are
`VerifiedKernel` values whose contracts are stated over the existing `Kernel`
descriptor and used through `extern_step_contract`.
-/

import Sealean.Semantics.Extern
import Sealean.Contracts.Contract

namespace Sealean

open Sealean.Contracts

/-! ## Heap discipline and argument shapes -/

/-- The heap's next identity is allocatable: it is not the null block and no
live block occupies it. `Mem.alloc` hands out `m.next`, so this is the heap
discipline under which the block it creates is fresh. -/
def Mem.nextFresh (m : Mem) : Bool :=
  decide (0 < m.next) && (m.blocks m.next).isNone

/-- The requested allocation size: exactly one argument, a non-negative
integer. -/
def allocSizeOf : List Val → Option Nat
  | [.int n] => if 0 ≤ n then some n.toNat else none
  | _ => none

/-- The block a release names: a base pointer whose block is not the null
block. A null pointer, an interior pointer and a non-pointer are rejected. -/
def freeTarget : Val → Option Block
  | .ptr 0 _ => none
  | .ptr b 0 => some b
  | _ => none

/-! ## Allocation -/

/-- Allocation's computable precondition: one non-negative integer size and an
allocatable next identity. -/
def allocPre (args : List Val) (m : Mem) : Bool :=
  (allocSizeOf args).isSome && Mem.nextFresh m

/-- Allocation's postcondition. Freshness: the created block is `m.next`, not
the null block, previously dead, the next identity advanced, and every other
block is unchanged. Extent: the block has the requested size, every cell below
the size is undefined and writable, and no cell exists at or beyond the size.
The result is the block's base pointer. -/
def allocPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ n : Nat, allocSizeOf args = some n ∧
    ∃ b : Block, b = m.next ∧ b ≠ 0 ∧ m.blocks b = none ∧ v = .ptr b 0 ∧
      m'.next = b + 1 ∧
      (∀ x : Block, x ≠ b → m'.blocks x = m.blocks x) ∧
      ∃ blk : Alloc, m'.blocks b = some blk ∧ blk.size = n ∧
        (∀ o : Offset, o < n → m'.cell? b o = some .undef) ∧
        (∀ o : Offset, n ≤ o → m'.cell? b o = none) ∧
        (∀ o : Offset, o < n → blk.writable o = true)

/-- Allocation as an extern kernel: `alloc(size)` returns the base pointer of a
fresh block of `size` undefined, writable bytes. -/
def allocKernel : Kernel where
  name := "alloc"
  pre := allocPre
  exec := fun args m =>
    match allocSizeOf args with
    | some n => .ok (.ptr m.next 0) (Mem.alloc m n).1
    | none => .fault .undefinedValue
  post := allocPost

/-- Allocation meets its named contract for every argument list and heap
meeting its precondition. -/
theorem allocKernel_satisfies : Kernel.Satisfies allocKernel := by
  intro args m hpre
  change allocPre args m = true at hpre
  unfold allocPre at hpre
  rw [Bool.and_eq_true] at hpre
  obtain ⟨hsome, hfresh⟩ := hpre
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hsome
  unfold Mem.nextFresh at hfresh
  rw [Bool.and_eq_true] at hfresh
  obtain ⟨hdec, hnone⟩ := hfresh
  have hpos : 0 < m.next := of_decide_eq_true hdec
  have hblk : m.blocks m.next = none := Option.isNone_iff_eq_none.mp hnone
  refine ⟨.ptr m.next 0, (Mem.alloc m n).1, ?_, ?_⟩
  · simp [allocKernel, hn]
  · change allocPost args m (.ptr m.next 0) (Mem.alloc m n).1
    unfold allocPost
    refine ⟨n, hn, m.next, rfl, Nat.pos_iff_ne_zero.mp hpos, hblk, rfl, ?_, ?_, Alloc.fresh n, ?_, rfl,
      ?_, ?_, ?_⟩
    · simp [Mem.alloc]
    · intro x hx
      simp [Mem.alloc, hx]
    · simp [Mem.alloc]
    · intro o ho
      simp [Mem.cell?, Mem.alloc]
      exact ⟨ho, rfl⟩
    · intro o ho
      simp [Mem.cell?, Mem.alloc]
      exact ho
    · intro o _
      rfl

/-- Allocation as a verified call target; its contract travels with it. -/
def allocVerified : VerifiedKernel :=
  ⟨allocKernel, allocKernel_satisfies⟩

/-! ## Release -/

/-- Release's computable precondition: one argument naming a live block at its
base. -/
def freePre (args : List Val) (m : Mem) : Bool :=
  match args with
  | [a] =>
      match freeTarget a with
      | some b => (m.blocks b).isSome
      | none => false
  | _ => false

/-- Release's postcondition: the target block was live and is dead afterwards,
every other block and the next identity are unchanged, and the call carries no
value. -/
def freePost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  match args with
  | [a] => ∃ b : Block, ∃ blk : Alloc,
      freeTarget a = some b ∧ m.blocks b = some blk ∧
        v = .undef ∧ m'.blocks b = none ∧
        (∀ x : Block, x ≠ b → m'.blocks x = m.blocks x) ∧
        m'.next = m.next
  | _ => False

/-- Release as an extern kernel: `free(p)` releases the live block whose base
`p` is. -/
def freeKernel : Kernel where
  name := "free"
  pre := freePre
  exec := fun args m =>
    match args with
    | [a] =>
        match freeTarget a with
        | some b =>
            match m.blocks b with
            | some _ => .ok .undef (Mem.free m b)
            | none => .fault .invalidPointer
        | none => .fault .invalidPointer
    | _ => .fault .undefinedValue
  post := freePost

/-- Release meets its named contract for every argument list and heap meeting
its precondition. -/
theorem freeKernel_satisfies : Kernel.Satisfies freeKernel := by
  intro args m hpre
  change freePre args m = true at hpre
  cases args with
  | nil => simp [freePre] at hpre
  | cons a as =>
      cases as with
      | nil =>
          unfold freePre at hpre
          cases ht : freeTarget a with
          | none => simp [ht] at hpre
          | some b =>
              simp only [ht] at hpre
              obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp hpre
              refine ⟨.undef, Mem.free m b, ?_, ?_⟩
              · simp [freeKernel, ht, hblk]
              · change freePost [a] m .undef (Mem.free m b)
                unfold freePost
                refine ⟨b, blk, ht, hblk, rfl, ?_, ?_, ?_⟩
                · simp [Mem.free]
                · intro x hx
                  simp [Mem.free, hx]
                · rfl
      | cons b rest => simp [freePre] at hpre

/-- Release as a verified call target; its contract travels with it. -/
def freeVerified : VerifiedKernel :=
  ⟨freeKernel, freeKernel_satisfies⟩

/-! ## Freshness, extent and release -/

/-- The freshness half of the allocation contract: the created block is the
heap's next identity, non-null, previously dead, the next identity advanced,
and every other block is unchanged; the result is its base pointer. -/
theorem allocPost_fresh {args : List Val} {m : Mem} {v : Val} {m' : Mem}
    (h : allocPost args m v m') :
    ∃ b : Block, b = m.next ∧ b ≠ 0 ∧ m.blocks b = none ∧ v = .ptr b 0 ∧
      m'.next = b + 1 ∧ (∀ x : Block, x ≠ b → m'.blocks x = m.blocks x) := by
  unfold allocPost at h
  obtain ⟨n, hn, b, hb, hb0, hblk, hv, hnext, hframe, blk, hblk', hsize, hc1, hc2, hw⟩ := h
  subst hb
  exact ⟨m.next, rfl, hb0, hblk, hv, hnext, hframe⟩

/-- The extent half of the allocation contract: the created block has exactly
the requested size, every cell below the size is undefined and writable, and no
cell exists at or beyond the size. -/
theorem allocPost_extent {args : List Val} {m : Mem} {v : Val} {m' : Mem}
    (h : allocPost args m v m') :
    ∃ n : Nat, ∃ blk : Alloc,
      allocSizeOf args = some n ∧ m'.blocks m.next = some blk ∧ blk.size = n ∧
        (∀ o : Offset, o < n → m'.cell? m.next o = some .undef) ∧
        (∀ o : Offset, n ≤ o → m'.cell? m.next o = none) ∧
        (∀ o : Offset, o < n → blk.writable o = true) := by
  unfold allocPost at h
  obtain ⟨n, hn, b, hb, hb0, hblk, hv, hnext, hframe, blk, hblk', hsize, hc1, hc2, hw⟩ := h
  subst hb
  exact ⟨n, blk, hn, hblk', hsize, hc1, hc2, hw⟩

/-- The release contract: the target block was live and is dead afterwards,
every other block and the next identity are unchanged, and the call carries no
value. -/
theorem freePost_release {a : Val} {m : Mem} {v : Val} {m' : Mem}
    (h : freePost [a] m v m') :
    ∃ b : Block, freeTarget a = some b ∧
      (∃ blk : Alloc, m.blocks b = some blk) ∧ v = .undef ∧
      m'.blocks b = none ∧
      (∀ x : Block, x ≠ b → m'.blocks x = m.blocks x) ∧
      m'.next = m.next := by
  unfold freePost at h
  obtain ⟨b, blk, ht, hblk, hv, hfree, hframe, hnext⟩ := h
  exact ⟨b, ht, ⟨blk, hblk⟩, hv, hfree, hframe, hnext⟩

/-! ## Step rules -/

/-- The allocation call rule: a call whose single argument evaluates and whose
size and heap meet the precondition steps to the base pointer of the fresh
block `Mem.alloc` creates, bound at the call's destination. -/
theorem alloc_step {env : Env} {m : Mem} {a : Val} {args : List Expr}
    {dest : Option VarName} {k : Cont}
    (hargs : evalExprs env m args = .ok [a])
    (hpre : allocPre [a] m = true) :
    ∃ n : Nat, allocSizeOf [a] = some n ∧
      Step ⟨env, m, .extern allocVerified args dest, k⟩
        (finish (bindDest env dest (.ptr m.next 0)) (Mem.alloc m n).1 k) := by
  have hsome : (allocSizeOf [a]).isSome = true := by
    have h := hpre
    unfold allocPre at h
    rw [Bool.and_eq_true] at h
    exact h.1
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨v, m', hexec, -, hstep⟩ :=
    extern_step_contract (kd := allocVerified) (vs := [a]) hargs (by
      simpa [allocVerified, allocKernel] using hpre)
  have hexec' : allocVerified.kernel.exec [a] m =
      .ok (.ptr m.next 0) (Mem.alloc m n).1 := by
    simp [allocVerified, allocKernel, hn]
  rw [hexec'] at hexec
  injection hexec with hv hm
  subst hv
  subst hm
  exact ⟨n, hn, hstep⟩

/-- The release call rule: a call whose single argument names a live block at
its base releases that block and binds no value. -/
theorem free_step {env : Env} {m : Mem} {a : Val} {args : List Expr}
    {dest : Option VarName} {k : Cont}
    (hargs : evalExprs env m args = .ok [a])
    (hpre : freePre [a] m = true) :
    ∃ b : Block, freeTarget a = some b ∧
      Step ⟨env, m, .extern freeVerified args dest, k⟩
        (finish (bindDest env dest .undef) (Mem.free m b) k) := by
  unfold freePre at hpre
  cases ht : freeTarget a with
  | none => simp [ht] at hpre
  | some b =>
      simp only [ht] at hpre
      obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp hpre
      obtain ⟨v, m', hexec, -, hstep⟩ :=
        extern_step_contract (kd := freeVerified) (vs := [a]) hargs (by
          simpa [freeVerified, freeKernel, freePre, ht] using hpre)
      have hexec' : freeVerified.kernel.exec [a] m =
          .ok .undef (Mem.free m b) := by
        simp [freeVerified, freeKernel, ht, hblk]
      rw [hexec'] at hexec
      injection hexec with hv hm
      subst hv
      subst hm
      exact ⟨b, rfl, hstep⟩

/-- A release of the null pointer is outside the precondition and its
transition faults `invalidPointer`: null is rejected, not released. -/
example :
    Step ⟨(fun _ => none), Mem.empty,
      .extern freeVerified [.const (.ptr 0 0) (.ptr .void)] (none : Option VarName),
      .stop⟩
      (.fault .invalidPointer) :=
  Step.externOutOfContractFault (kd := freeVerified)
    (args := [.const (.ptr 0 0) (.ptr .void)]) (dest := none) (k := .stop)
    rfl rfl rfl

/-! ## Non-triviality witnesses -/

/-- The allocation contract at `alloc(4)` on the empty heap: fresh block `1`,
extent `4`, undefined writable cells. -/
example :
    allocPost [.int 4] Mem.empty (.ptr 1 0) (Mem.alloc Mem.empty 4).1 := by
  obtain ⟨v, m', hexec, hpost⟩ :=
    allocKernel_satisfies [.int 4] Mem.empty (by decide)
  have hexec' : allocKernel.exec [.int 4] Mem.empty =
      .ok (.ptr 1 0) (Mem.alloc Mem.empty 4).1 := by
    simp [allocKernel, allocSizeOf, Mem.empty]
  rw [hexec'] at hexec
  injection hexec with hv hm
  subst hv
  subst hm
  exact hpost

/-- The release contract at `free(p)` for the live block `1`: block `1` is
dead afterwards, the next identity is kept, no value is carried. -/
example :
    freePost [.ptr 1 0] (Mem.alloc Mem.empty 4).1 .undef
      (Mem.free (Mem.alloc Mem.empty 4).1 1) := by
  obtain ⟨v, m', hexec, hpost⟩ :=
    freeKernel_satisfies [.ptr 1 0] (Mem.alloc Mem.empty 4).1 (by decide)
  have hexec' : freeKernel.exec [.ptr 1 0] (Mem.alloc Mem.empty 4).1 =
      .ok .undef (Mem.free (Mem.alloc Mem.empty 4).1 1) := by
    simp [freeKernel, freeTarget, Mem.alloc, Mem.empty]
  rw [hexec'] at hexec
  injection hexec with hv hm
  subst hv
  subst hm
  exact hpost

/-- The allocation step rule at `alloc(4)` from the empty heap. -/
example :
    ∃ n : Nat, allocSizeOf [.int 4] = some n ∧
      Step ⟨(fun _ => none), Mem.empty,
        .extern allocVerified [.const (.int 4) .u64] (some "p"), .stop⟩
        (finish (bindDest (fun _ => none) (some "p") (.ptr Mem.empty.next 0))
          (Mem.alloc Mem.empty n).1 .stop) :=
  alloc_step (env := fun _ => none) (m := Mem.empty) (a := .int 4)
    (args := [.const (.int 4) .u64]) (dest := some "p") (k := .stop)
    rfl (by decide)

/-- The release step rule at `free(p)` for the live block `1`. -/
example :
    ∃ b : Block, freeTarget (.ptr 1 0) = some b ∧
      Step ⟨(fun _ => none), (Mem.alloc Mem.empty 4).1,
        .extern freeVerified [.const (.ptr 1 0) (.ptr .void)]
          (none : Option VarName), .stop⟩
        (finish (bindDest (fun _ => none) none .undef)
          (Mem.free (Mem.alloc Mem.empty 4).1 b) .stop) :=
  free_step (env := fun _ => none) (m := (Mem.alloc Mem.empty 4).1) (a := .ptr 1 0)
    (args := [.const (.ptr 1 0) (.ptr .void)]) (dest := none) (k := .stop)
    rfl (by decide)

/-! ## Interpreter fixture -/

/-- A program that allocates four bytes, releases the block, allocates eight
bytes, and returns `0`. It allocates and releases only through the extern
kernel boundary; no statement form is added for either operation. -/
def allocFreeFunc : Func where
  name := "alloc_free"
  params := []
  ret := .u64
  body :=
    .seq (.extern allocVerified [.const (.int 4) .u64] (some "p"))
      (.seq (.extern freeVerified [.var "p" (.ptr .void)] none)
        (.seq (.extern allocVerified [.const (.int 8) .u64] (some "q"))
          (.ret (some (.const (.int 0) .u64)))))

/-- The fixture run: the first allocation binds block 1, the release leaves the
next identity untouched, the second allocation binds block 2, and the call
returns `0`. The heap facts determine the final heap at every block and at the
next identity. -/
theorem allocFree_run :
    ∃ m' : Mem,
      run 8 (initState allocFreeFunc [] Mem.empty) = some (.ret (.int 0) m') ∧
      m'.next = 3 ∧
      m'.blocks 1 = none ∧
      m'.blocks 2 = some (Alloc.fresh 8) ∧
      m'.cell? 2 7 = some .undef ∧
      m'.cell? 2 8 = none ∧
      (∀ b : Block, b ≠ 1 → b ≠ 2 → m'.blocks b = none) := by
  refine ⟨(Mem.alloc (Mem.free (Mem.alloc Mem.empty 4).1 1) 8).1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [run, stepFun, finish, finishRet, bindDest, allocFreeFunc, initState,
      bindArgs, allocVerified, allocKernel, freeVerified, freeKernel,
      allocSizeOf, freeTarget, evalExprs, evalExpr, Env.update,
      Mem.empty, Mem.alloc, Mem.free]
    rfl
  · simp [Mem.alloc, Mem.free, Mem.empty]
  · simp [Mem.alloc, Mem.free, Mem.empty]
  · simp [Mem.alloc, Mem.free, Mem.empty]
  · simp [Mem.cell?, Mem.alloc, Mem.free, Mem.empty, Alloc.fresh]
  · simp [Mem.cell?, Mem.alloc, Mem.free, Mem.empty, Alloc.fresh]
  · intro b hb1 hb2
    simp [Mem.alloc, Mem.free, Mem.empty, hb1, hb2]

/-! ## Axiom report -/

#print axioms allocKernel_satisfies
#print axioms freeKernel_satisfies
#print axioms allocPost_fresh
#print axioms allocPost_extent
#print axioms freePost_release
#print axioms alloc_step
#print axioms free_step
#print axioms allocFree_run

end Sealean
