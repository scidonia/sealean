/-
The typed-call contract registry for the concrete C source layer.

A registry entry separates three kinds of library call. A modeled entry pairs a
contract with a concrete returning transition over `Mem` and a proof that every
precondition-satisfying call returns a postcondition-satisfying result. A
modeled-partial entry pairs a contract with a concrete transition returning
either a value or taking the declared non-returning outcome, and a proof
partitioning every precondition-satisfying call into those two outcomes. An
opaque entry carries a contract and a caller-visible assumption id with a trust
label, and no transition; a caller consumes it only under an explicit
`ExternContract.Realized` hypothesis for returning contracts, or
`ExternContract.PartialRealized` / `ExternContract.NonReturning` evidence for
partial or non-returning contracts. The registry is a plain value, so a
downstream module extends the default registry without editing SeaLean source.
-/
import Sealean.C.Source.Syntax
import Sealean.Core.Stmt
import Sealean.Core.Mem
import Sealean.Contracts.Footprint
import Sealean.Semantics.Alloc

namespace Sealean.C.Source

open Sealean.Contracts

/-! ## Library parameter kinds -/

/-- A library parameter's kind: an object pointer (any pointer type), a size
value (any integral type), or a trailing varargs position (any number of
further arguments, none subject to a declared parameter conversion). -/
inductive LibParam where
  | objPtr
  | size
  /-- A trailing varargs position: any number of further arguments, each
  typed at its own type and subject to no declared parameter conversion. -/
  | varargs
deriving Repr, DecidableEq

/-! ## Contract metadata -/

/-- A caller-visible identifier for the trust boundary of an opaque contract. -/
abbrev AssumptionId := String

/-- Whether a contract names a transition SeaLean models and proves, or a
black-box assumption SeaLean accepts but does not implement. -/
inductive TrustLabel where
  | modeled
  | assumed (id : AssumptionId)
deriving Repr, DecidableEq

/-- The ownership effect a contract declares. -/
inductive OwnershipEffect where
  /-- Neither allocates nor releases a block. -/
  | none
  /-- The result is the base pointer of a fresh caller-owned block. -/
  | acquire
  /-- Argument `i` is the base pointer of a live caller-owned block released. -/
  | release (arg : Nat)
  /-- Argument `i` is released and the result owns a fresh block. -/
  | reallocate (arg : Nat)
deriving Repr, DecidableEq

/-- The failure effect a contract declares: whether the call may fault, which
faults it may report, and whether it may return a failure value (null). -/
structure FailureEffect where
  mayFault : Bool
  faults : List Fault
  nullOnFailure : Bool
deriving Repr, DecidableEq

/-- The interface's declared effects: static footprint annotations, buffer
writes, ownership and failure. Argument-dependent read and write extents live
in the contract's `pre`/`post`, not in these static fields. -/
structure ExternEffect where
  /-- A static footprint annotation naming blocks and offsets known
  independently of argument values; not a runtime read set. The default
  entries leave it empty because their read extents are argument-dependent,
  not because the calls read no memory; dynamic extents live in `pre`/`post`. -/
  reads : Footprint := Footprint.empty
  /-- A static footprint annotation naming blocks and offsets known
  independently of argument values; not a runtime write set. The default
  entries leave it empty because their write extents are argument-dependent,
  not because the calls write no memory; dynamic extents live in `pre`/`post`. -/
  writes : Footprint := Footprint.empty
  /-- Parameter indices whose pointed-to range the call may write. -/
  bufferWrites : List Nat := []
  /-- The ownership effect the contract declares. -/
  ownership : OwnershipEffect := .none
  /-- The failure effect the contract declares; out-of-precondition faults are
  outside it. -/
  failure : FailureEffect := ⟨false, [], false⟩
deriving Repr, DecidableEq

/-- A typed library-call contract. It carries argument/result types, a
computable precondition, a postcondition over `Mem`, its declared effects, and
its trust label. -/
structure ExternContract where
  name : String
  params : List LibParam
  result : STy
  pre : List Val → Mem → Bool
  post : List Val → Mem → Val → Mem → Prop
  effect : ExternEffect
  trust : TrustLabel
  /-- The declared non-returning outcome: a precondition-satisfying call for
  which `aborts args m` holds does not return a result. The default declares
  no aborting input. -/
  aborts : List Val → Mem → Prop := fun _ _ => False

/-- The assumption predicate for an opaque contract: every call meeting the
precondition has some result and heap satisfying the postcondition. This is a
predicate a caller assumes; SeaLean does not prove it for an opaque entry. -/
def ExternContract.Realized (c : ExternContract) : Prop :=
  ∀ args m, c.pre args m = true → ∃ v m', c.post args m v m'

/-- A modeled transition's observable outcome: either the result value and
final heap, or the declared non-returning outcome. -/
inductive ExternRun where
  | returns (m : Mem) (v : Val)
  | aborts

/-! ## Sound partial-realization and fail-stop predicates -/

namespace ExternContract

/-- Every precondition-satisfying call either returns a postcondition-satisfying
result without aborting, or declares the non-returning outcome and admits no
returning post witness. -/
def PartialRealized (c : ExternContract) : Prop :=
  ∀ args m, c.pre args m = true →
    (¬ c.aborts args m ∧ ∃ v m', c.post args m v m') ∨
    (c.aborts args m ∧ ¬ ∃ v m', c.post args m v m')

/-- Every precondition-satisfying call declares the non-returning outcome and
admits no returning post witness. -/
def NonReturning (c : ExternContract) : Prop :=
  ∀ args m, c.pre args m = true →
    c.aborts args m ∧ ¬ ∃ v m', c.post args m v m'

end ExternContract

/-- The caller-visible assumption id of a contract, if it is an assumption. -/
def ExternContract.assumptionId? (c : ExternContract) : Option AssumptionId :=
  match c.trust with
  | .assumed id => some id
  | .modeled => none

/-! ## Registry entries -/

/-- A contract registry entry. A `.modeled` entry pairs a contract with a
concrete returning transition and a proof it meets the contract. A
`.modeledPartial` entry pairs a contract with a concrete transition returning
a value or taking the declared non-returning outcome, and a proof partitioning
every precondition-satisfying call into those two outcomes. An `.opaque` entry
carries only the contract and its assumption id; it has no transition. -/
inductive ExternEntry where
  | modeled (c : ExternContract) (h : c.trust = .modeled)
      (exec : List Val → Mem → Except Fault (Mem × Val))
      (sound : ∀ args m, c.pre args m = true →
        ∃ v m', exec args m = .ok (m', v) ∧ c.post args m v m')
  | modeledPartial (c : ExternContract) (h : c.trust = .modeled)
      (exec : List Val → Mem → Except Fault ExternRun)
      (sound : ∀ args m, c.pre args m = true →
        (exec args m = .ok .aborts ∧ c.aborts args m ∧
          ¬ ∃ v m', c.post args m v m') ∨
        (∃ v m', exec args m = .ok (.returns m' v) ∧
          ¬ c.aborts args m ∧ c.post args m v m'))
  | opaque (c : ExternContract) (id : AssumptionId) (h : c.trust = .assumed id)

/-- The contract attached to an entry. -/
def ExternEntry.contract : ExternEntry → ExternContract
  | .modeled c _ _ _ => c
  | .modeledPartial c _ _ _ => c
  | .opaque c _ _ => c

/-- The concrete transition of an entry, if it has one; an opaque or partial
entry has none in the returning transition shape. -/
def ExternEntry.exec? : ExternEntry → Option (List Val → Mem → Except Fault (Mem × Val))
  | .modeled _ _ exec _ => some exec
  | .modeledPartial _ _ _ _ => none
  | .opaque _ _ _ => none

/-- The caller-visible assumption id of an entry, if it is opaque. -/
def ExternEntry.assumptionId? (e : ExternEntry) : Option AssumptionId := e.contract.assumptionId?

/-- Build a modeled entry. -/
def mkModeled (name : String) (params : List LibParam) (result : STy)
    (pre : List Val → Mem → Bool)
    (post : List Val → Mem → Val → Mem → Prop)
    (effect : ExternEffect)
    (exec : List Val → Mem → Except Fault (Mem × Val))
    (sound : ∀ args m, pre args m = true →
      ∃ v m', exec args m = .ok (m', v) ∧ post args m v m') :
    ExternEntry :=
  .modeled { name := name, params := params, result := result,
             pre := pre, post := post, effect := effect, trust := .modeled }
    rfl exec sound

/-- Build an opaque entry: no transition, only a contract and a visible
assumption id. -/
def mkOpaque (name : String) (params : List LibParam) (result : STy)
    (pre : List Val → Mem → Bool)
    (post : List Val → Mem → Val → Mem → Prop)
    (effect : ExternEffect) (id : AssumptionId) : ExternEntry :=
  .opaque { name := name, params := params, result := result,
            pre := pre, post := post, effect := effect, trust := .assumed id }
    id rfl

/-- Build a non-returning opaque entry: the contract declares every
precondition-satisfying call non-returning and has no returning post. -/
def mkNonReturningOpaque (name : String) (params : List LibParam) (result : STy)
    (pre : List Val → Mem → Bool) (effect : ExternEffect)
    (id : AssumptionId) : ExternEntry :=
  ExternEntry.opaque
    { name := name, params := params, result := result, pre := pre,
      post := fun _ _ _ _ => False, effect := effect,
      trust := .assumed id, aborts := fun args m => pre args m = true }
    id rfl

/-- Build a partial opaque entry from an exclusive returning-or-abort
partition proof. -/
def mkPartialOpaque (name : String) (params : List LibParam) (result : STy)
    (pre : List Val → Mem → Bool)
    (post : List Val → Mem → Val → Mem → Prop)
    (aborts : List Val → Mem → Prop)
    (effect : ExternEffect) (id : AssumptionId)
    (_hpartial : ∀ args m, pre args m = true →
      (¬ aborts args m ∧ ∃ v m', post args m v m') ∨
      (aborts args m ∧ ¬ ∃ v m', post args m v m')) :
    ExternEntry :=
  ExternEntry.opaque
    { name := name, params := params, result := result, pre := pre,
      post := post, effect := effect, trust := .assumed id, aborts := aborts }
    id rfl

/-- Build a modeled partial entry from a transition whose soundness proof
partitions each precondition-satisfying call into a returning post witness or
the declared non-returning outcome. -/
def mkPartialModeled (name : String) (params : List LibParam) (result : STy)
    (pre : List Val → Mem → Bool)
    (post : List Val → Mem → Val → Mem → Prop)
    (aborts : List Val → Mem → Prop)
    (effect : ExternEffect)
    (exec : List Val → Mem → Except Fault ExternRun)
    (sound : ∀ args m, pre args m = true →
      (exec args m = .ok .aborts ∧ aborts args m ∧
        ¬ ∃ v m', post args m v m') ∨
      (∃ v m', exec args m = .ok (.returns m' v) ∧
        ¬ aborts args m ∧ post args m v m')) :
    ExternEntry :=
  ExternEntry.modeledPartial
    { name := name, params := params, result := result, pre := pre,
      post := post, effect := effect, trust := .modeled, aborts := aborts }
    rfl exec sound

/-- Build a non-returning modeled entry from a transition that aborts on every
precondition-satisfying call; the contract has no returning post. -/
def mkNonReturningModeled (name : String) (params : List LibParam) (result : STy)
    (pre : List Val → Mem → Bool) (effect : ExternEffect)
    (exec : List Val → Mem → Except Fault ExternRun)
    (haborts : ∀ args m, pre args m = true → exec args m = .ok .aborts) :
    ExternEntry :=
  mkPartialModeled name params result pre (fun _ _ _ _ => False)
    (fun args m => pre args m = true) effect exec
    (by
      intro args m hpre
      exact Or.inl ⟨haborts args m hpre, hpre, fun ⟨v, m', h⟩ => h⟩)

/-! ## Reuse of the `Sealean.Semantics.Extern` kernel shape -/

/-- Adapt a `Kernel` transition back to the source layer's
`Except Fault (Mem × Val)` shape. -/
def execOfKernel (kd : Kernel) : List Val → Mem → Except Fault (Mem × Val) :=
  fun args m =>
    match kd.exec args m with
    | .ok v m' => .ok (m', v)
    | .fault f => .error f

/-- A satisfying kernel yields a satisfying source-layer transition. -/
theorem kernel_satisfies_exec {kd : Kernel} (h : Kernel.Satisfies kd) :
    ∀ args m, kd.pre args m = true →
      ∃ v m', execOfKernel kd args m = .ok (m', v) ∧ kd.post args m v m' := by
  intro args m hpre
  obtain ⟨v, m', hexec, hpost⟩ := h args m hpre
  refine ⟨v, m', ?_, hpost⟩
  simp [execOfKernel, hexec]

/-- A modeled entry yields a verified kernel in the existing semantics shape. -/
def ExternEntry.toKernel : ExternEntry → Option VerifiedKernel
  | .modeled c _ exec sound =>
      let kd : Kernel :=
        { name := c.name, pre := c.pre, post := c.post,
          exec := fun args m =>
            match exec args m with
            | .ok (m', v) => .ok v m'
            | .error f => .fault f }
      some ⟨kd, by
        intro args m hpre
        obtain ⟨v, m', hexec, hpost⟩ := sound args m hpre
        refine ⟨v, m', ?_, hpost⟩
        dsimp only [kd]
        rw [hexec]⟩
  | .modeledPartial _ _ _ _ => none
  | .opaque _ _ _ => none

/-- An opaque entry exposes its assumption id and has neither an executable
transition nor a `VerifiedKernel`. -/
theorem opaque_entry_shape (c : ExternContract) (id : AssumptionId) (h : c.trust = .assumed id) : (ExternEntry.opaque c id h).exec? = none ∧ (ExternEntry.opaque c id h).assumptionId? = some id ∧ (ExternEntry.opaque c id h).toKernel = none := by
  refine ⟨rfl, ?_, rfl⟩
  simp only [ExternEntry.assumptionId?, ExternContract.assumptionId?,
    ExternEntry.contract, h]

/-! ## Partial and non-returning contract theorems -/

/-- A contract with an always-false returning postcondition admits no
returning realization on any satisfiable precondition. -/
theorem not_realized_of_post_false {c : ExternContract}
    (hpost : ∀ args m v m', ¬ c.post args m v m')
    {args : List Val} {m : Mem} (hpre : c.pre args m = true) :
    ¬ c.Realized := by
  intro hreal
  obtain ⟨v, m', hp⟩ := hreal args m hpre
  exact hpost args m v m' hp

/-- A contract whose precondition-satisfying calls declare the non-returning
outcome has no returning realization. -/
theorem nonReturning_not_realized {c : ExternContract} (hnr : c.NonReturning)
    {args : List Val} {m : Mem} (hpre : c.pre args m = true) :
    ¬ c.Realized := by
  intro hreal
  obtain ⟨_, hno⟩ := hnr args m hpre
  obtain ⟨v, m', hp⟩ := hreal args m hpre
  exact hno ⟨v, m', hp⟩

/-- Every non-returning contract is partial-realized through its abort branch. -/
theorem partialRealized_of_nonReturning {c : ExternContract}
    (hnr : c.NonReturning) : c.PartialRealized := by
  intro args m hpre
  obtain ⟨hab, hno⟩ := hnr args m hpre
  exact Or.inr ⟨hab, hno⟩

/-- A modeled partial entry has no returning transition, no assumption id and
no verified returning kernel, while remaining a modeled entry. -/
theorem modeledPartial_shape (c : ExternContract) (h : c.trust = .modeled)
    (exec : List Val → Mem → Except Fault ExternRun)
    (sound : ∀ args m, c.pre args m = true →
      (exec args m = .ok .aborts ∧ c.aborts args m ∧
        ¬ ∃ v m', c.post args m v m') ∨
      (∃ v m', exec args m = .ok (.returns m' v) ∧
        ¬ c.aborts args m ∧ c.post args m v m')) :
    (ExternEntry.modeledPartial c h exec sound).exec? = none ∧
      (ExternEntry.modeledPartial c h exec sound).assumptionId? = none ∧
      (ExternEntry.modeledPartial c h exec sound).toKernel = none := by
  refine ⟨rfl, ?_, rfl⟩
  simp [ExternEntry.assumptionId?, ExternContract.assumptionId?,
    ExternEntry.contract, h]

/-- The soundness premise of a modeled partial transition is exactly a partial
realization of its contract. -/
theorem modeledPartial_partialRealized (c : ExternContract)
    (h : c.trust = .modeled)
    (exec : List Val → Mem → Except Fault ExternRun)
    (sound : ∀ args m, c.pre args m = true →
      (exec args m = .ok .aborts ∧ c.aborts args m ∧
        ¬ ∃ v m', c.post args m v m') ∨
      (∃ v m', exec args m = .ok (.returns m' v) ∧
        ¬ c.aborts args m ∧ c.post args m v m')) :
    c.PartialRealized := by
  intro args m hpre
  rcases sound args m hpre with ⟨_, hab, hno⟩ | ⟨v, m', _, hna, hp⟩
  · exact Or.inr ⟨hab, hno⟩
  · exact Or.inl ⟨hna, ⟨v, m', hp⟩⟩

/-- The non-returning opaque constructor declares every precondition-satisfying
call non-returning with no returning post. -/
theorem mkNonReturningOpaque_nonReturning (name : String) (params : List LibParam)
    (result : STy) (pre : List Val → Mem → Bool) (effect : ExternEffect)
    (id : AssumptionId) :
    (mkNonReturningOpaque name params result pre effect id).contract.NonReturning := by
  intro args m hpre
  exact ⟨hpre, fun ⟨v, m', h⟩ => h⟩

/-- A non-returning opaque entry with a satisfiable precondition is not
return-realizable. -/
theorem mkNonReturningOpaque_not_realized (name : String)
    (params : List LibParam) (result : STy) (pre : List Val → Mem → Bool)
    (effect : ExternEffect) (id : AssumptionId) {args : List Val} {m : Mem}
    (hpre : pre args m = true) :
    ¬ (mkNonReturningOpaque name params result pre effect id).contract.Realized :=
  nonReturning_not_realized
    (mkNonReturningOpaque_nonReturning name params result pre effect id) hpre

/-- The partial opaque constructor's contract is partial-realized from its
partition proof. -/
theorem mkPartialOpaque_partialRealized (name : String)
    (params : List LibParam) (result : STy) (pre : List Val → Mem → Bool)
    (post : List Val → Mem → Val → Mem → Prop)
    (aborts : List Val → Mem → Prop) (effect : ExternEffect)
    (id : AssumptionId)
    (hpartial : ∀ args m, pre args m = true →
      (¬ aborts args m ∧ ∃ v m', post args m v m') ∨
      (aborts args m ∧ ¬ ∃ v m', post args m v m')) :
    (mkPartialOpaque name params result pre post aborts effect id hpartial).contract.PartialRealized := by
  intro args m hpre
  exact hpartial args m hpre

/-- The partial modeled constructor's contract is partial-realized from its
transition soundness proof. -/
theorem mkPartialModeled_partialRealized (name : String)
    (params : List LibParam) (result : STy) (pre : List Val → Mem → Bool)
    (post : List Val → Mem → Val → Mem → Prop)
    (aborts : List Val → Mem → Prop) (effect : ExternEffect)
    (exec : List Val → Mem → Except Fault ExternRun)
    (sound : ∀ args m, pre args m = true →
      (exec args m = .ok .aborts ∧ aborts args m ∧
        ¬ ∃ v m', post args m v m') ∨
      (∃ v m', exec args m = .ok (.returns m' v) ∧
        ¬ aborts args m ∧ post args m v m')) :
    (mkPartialModeled name params result pre post aborts effect exec sound).contract.PartialRealized := by
  intro args m hpre
  rcases sound args m hpre with ⟨_, hab, hno⟩ | ⟨v, m', _, hna, hp⟩
  · exact Or.inr ⟨hab, hno⟩
  · exact Or.inl ⟨hna, ⟨v, m', hp⟩⟩

/-- The non-returning modeled constructor's contract is partial-realized. -/
theorem mkNonReturningModeled_partialRealized (name : String)
    (params : List LibParam) (result : STy) (pre : List Val → Mem → Bool)
    (effect : ExternEffect)
    (exec : List Val → Mem → Except Fault ExternRun)
    (haborts : ∀ args m, pre args m = true → exec args m = .ok .aborts) :
    (mkNonReturningModeled name params result pre effect exec haborts).contract.PartialRealized := by
  intro args m hpre
  exact Or.inr ⟨hpre, fun ⟨v, _, h⟩ => h⟩

/-- The non-returning modeled constructor's contract has no returning
realization on a satisfiable precondition. -/
theorem mkNonReturningModeled_not_realized (name : String)
    (params : List LibParam) (result : STy) (pre : List Val → Mem → Bool)
    (effect : ExternEffect)
    (exec : List Val → Mem → Except Fault ExternRun)
    (haborts : ∀ args m, pre args m = true → exec args m = .ok .aborts)
    {args : List Val} {m : Mem} (hpre : pre args m = true) :
    ¬ (mkNonReturningModeled name params result pre effect exec haborts).contract.Realized := by
  intro hreal
  obtain ⟨v, m', hp⟩ := hreal args m hpre
  exact hp

/-! ## Non-triviality witnesses -/

private def postFalseContract : ExternContract where
  name := "witness_post_false"
  params := []
  result := .void
  pre := fun _ _ => true
  post := fun _ _ _ _ => False
  effect := {}
  trust := .modeled

example : ¬ postFalseContract.Realized :=
  not_realized_of_post_false (fun _ _ _ _ h => h)
    (args := []) (m := Mem.empty) rfl

private def mixedPartialContract : ExternContract where
  name := "witness_partial"
  params := []
  result := .void
  pre := fun args _ => decide (args = [] ∨ args = [.int 0])
  post := fun args _ v m' => args = [] ∧ v = .undef ∧ m' = Mem.empty
  effect := {}
  trust := .modeled
  aborts := fun args _ => args = [.int 0]

private theorem mixedPartialContract_partialRealized :
    mixedPartialContract.PartialRealized := by
  intro args m hpre
  simp only [mixedPartialContract, decide_eq_true_eq] at hpre
  rcases hpre with h | h
  · subst h
    exact Or.inl ⟨by simp [mixedPartialContract],
      ⟨.undef, Mem.empty, by simp [mixedPartialContract]⟩⟩
  · subst h
    exact Or.inr ⟨by simp [mixedPartialContract], by
      rintro ⟨v, m', hp⟩
      simp [mixedPartialContract] at hp⟩

example : mixedPartialContract.PartialRealized :=
  mixedPartialContract_partialRealized

example :
    (mkNonReturningOpaque "witness_panic" [] .void (fun _ _ => true) {}
      "witness.panic").contract.NonReturning :=
  mkNonReturningOpaque_nonReturning "witness_panic" [] .void
    (fun _ _ => true) {} "witness.panic"

example :
    ¬ (mkNonReturningOpaque "witness_panic" [] .void (fun _ _ => true) {}
      "witness.panic").contract.Realized :=
  nonReturning_not_realized
    (mkNonReturningOpaque_nonReturning "witness_panic" [] .void
      (fun _ _ => true) {} "witness.panic")
    (args := []) (m := Mem.empty) rfl

example :
    (mkNonReturningOpaque "witness_panic" [] .void (fun _ _ => true) {}
      "witness.panic").contract.PartialRealized :=
  partialRealized_of_nonReturning
    (mkNonReturningOpaque_nonReturning "witness_panic" [] .void
      (fun _ _ => true) {} "witness.panic")

example :
    ¬ (mkNonReturningOpaque "witness_panic" [] .void (fun _ _ => true) {}
      "witness.panic").contract.Realized :=
  mkNonReturningOpaque_not_realized "witness_panic" [] .void
    (fun _ _ => true) {} "witness.panic" (args := []) (m := Mem.empty) rfl

example :
    (mkPartialOpaque "witness_partial" [] .void
      mixedPartialContract.pre mixedPartialContract.post
      mixedPartialContract.aborts {} "witness.partial"
      mixedPartialContract_partialRealized).contract.PartialRealized :=
  mkPartialOpaque_partialRealized "witness_partial" [] .void
    mixedPartialContract.pre mixedPartialContract.post
    mixedPartialContract.aborts {} "witness.partial"
    mixedPartialContract_partialRealized

private def mixedModeledPartialExec : List Val → Mem → Except Fault ExternRun :=
  fun args _ => if args = [] then .ok (.returns Mem.empty .undef) else .ok .aborts

private theorem mixedModeledPartialSound :
    ∀ args m, mixedPartialContract.pre args m = true →
      (mixedModeledPartialExec args m = .ok .aborts ∧
          mixedPartialContract.aborts args m ∧
          ¬ ∃ v m', mixedPartialContract.post args m v m') ∨
        (∃ v m', mixedModeledPartialExec args m = .ok (.returns m' v) ∧
          ¬ mixedPartialContract.aborts args m ∧
          mixedPartialContract.post args m v m') := by
  intro args m hpre
  simp only [mixedPartialContract, decide_eq_true_eq] at hpre
  rcases hpre with h | h
  · subst h
    refine Or.inr ⟨.undef, Mem.empty, ?_, ?_, ?_⟩
    · simp [mixedModeledPartialExec]
    · simp [mixedPartialContract]
    · simp [mixedPartialContract]
  · subst h
    refine Or.inl ⟨?_, ?_, ?_⟩
    · simp [mixedModeledPartialExec]
    · simp [mixedPartialContract]
    · rintro ⟨v, m', hp⟩
      simp [mixedPartialContract] at hp

example : mixedPartialContract.PartialRealized :=
  modeledPartial_partialRealized mixedPartialContract rfl
    mixedModeledPartialExec mixedModeledPartialSound

private def modeledPartialReturningWitness : ExternEntry :=
  ExternEntry.modeledPartial
    { name := "witness_mp", params := [], result := .void,
      pre := fun _ _ => true, post := fun _ _ v _ => v = .undef,
      effect := {}, trust := .modeled, aborts := fun _ _ => False }
    rfl (fun _ m => .ok (.returns m .undef))
    (by intro args m _; exact Or.inr ⟨.undef, m, rfl, fun h => h, rfl⟩)

example :
    modeledPartialReturningWitness.exec? = none ∧
      modeledPartialReturningWitness.assumptionId? = none ∧
      modeledPartialReturningWitness.toKernel = none := by
  unfold modeledPartialReturningWitness
  exact modeledPartial_shape _ rfl _ _

example :
    (mkPartialModeled "witness_mp_partial" [] .void
      mixedPartialContract.pre mixedPartialContract.post
      mixedPartialContract.aborts {} mixedModeledPartialExec
      mixedModeledPartialSound).contract.PartialRealized :=
  mkPartialModeled_partialRealized "witness_mp_partial" [] .void
    mixedPartialContract.pre mixedPartialContract.post
    mixedPartialContract.aborts {} mixedModeledPartialExec
    mixedModeledPartialSound

private def witnessPanicModeledEntry : ExternEntry :=
  mkNonReturningModeled "witness_panic_modeled" [] .void (fun _ _ => true) {}
    (fun _ _ => .ok .aborts) (fun _ _ _ => rfl)

example : witnessPanicModeledEntry.contract.PartialRealized := by
  unfold witnessPanicModeledEntry
  exact mkNonReturningModeled_partialRealized "witness_panic_modeled" [] .void
    (fun _ _ => true) {} (fun _ _ => .ok .aborts) (fun _ _ _ => rfl)

example : ¬ witnessPanicModeledEntry.contract.Realized := by
  unfold witnessPanicModeledEntry
  exact mkNonReturningModeled_not_realized "witness_panic_modeled" [] .void
    (fun _ _ => true) {} (fun _ _ => .ok .aborts) (fun _ _ _ => rfl)
    (args := []) (m := Mem.empty) rfl

/-! ## The registry -/

/-- A registry is a list of entries; earlier entries take precedence under
`extend`. -/
abbrev ExternRegistry := List ExternEntry

/-- Look up a symbol by its exact C spelling. -/
def ExternRegistry.lookup (reg : ExternRegistry) (name : String) : Option ExternEntry :=
  reg.find? (fun e => e.contract.name = name)

/-- Layer a registry over a base; entries in `extra` take precedence. -/
def ExternRegistry.extend (base extra : ExternRegistry) : ExternRegistry :=
  extra ++ base

/-- The caller-visible opaque assumptions a registry carries. -/
def ExternRegistry.assumptions (reg : ExternRegistry) : List (String × AssumptionId) :=
  reg.filterMap fun e =>
    match e.contract.trust with
    | .modeled => none
    | .assumed id => some (e.contract.name, id)

/-- An extension's entry takes precedence over the base registry's entry. -/
theorem ExternRegistry.lookup_extend (base extra : ExternRegistry) (name : String) :
    (base.extend extra).lookup name = (match extra.lookup name with | some e => some e | none => base.lookup name) := by
  unfold ExternRegistry.lookup ExternRegistry.extend
  induction extra with
  | nil => rfl
  | cons e es ih =>
      simp only [List.cons_append, List.find?_cons]
      by_cases h : e.contract.name = name <;> simp [h, ih]

/-- Extension concatenates the added entries' assumptions ahead of the base
registry's. -/
theorem ExternRegistry.assumptions_extend (base extra : ExternRegistry) :
    (base.extend extra).assumptions = extra.assumptions ++ base.assumptions := by
  unfold ExternRegistry.assumptions ExternRegistry.extend
  induction extra with
  | nil => rfl
  | cons e es ih =>
      simp only [List.cons_append, List.filterMap_cons, ih]
      cases h : e.contract.trust <;> rfl

/-! ## Resolution failures -/

/-- A named resolution failure; every constructor names the symbol. -/
inductive ResolveError where
  | unregistered (symbol : String)
  | signatureMismatch (symbol : String)
  | argCountMismatch (symbol : String) (expected actual : Nat)
  | argTypeMismatch (symbol : String) (index : Nat) (param : LibParam) (ty : STy)
  | resultMismatch (symbol : String) (ret dest : STy)
deriving Repr, DecidableEq

/-- The diagnostic message names the symbol and the fault. -/
def ResolveError.message : ResolveError → String
  | .unregistered s => s!"library call {s}: no contract registered for {s}"
  | .signatureMismatch s =>
      s!"library call {s}: contract signature mismatch for {s}"
  | .argCountMismatch s e a =>
      s!"library call {s}: contract for {s} expects {e} arguments, got {a}"
  | .argTypeMismatch s i p _ =>
      s!"library call {s}: argument {i} of {s} is not assignable to {repr p}"
  | .resultMismatch s _ _ =>
      s!"library call {s}: result of {s} is not assignable to the destination type"

/-- Every resolution diagnostic names the symbol and the fault. -/
theorem ResolveError.message_names_symbol : (∀ s : String, (ResolveError.unregistered s).message = s!"library call {s}: no contract registered for {s}") ∧ (∀ s : String, (ResolveError.signatureMismatch s).message = s!"library call {s}: contract signature mismatch for {s}") ∧ (∀ (s : String) (e a : Nat), (ResolveError.argCountMismatch s e a).message = s!"library call {s}: contract for {s} expects {e} arguments, got {a}") ∧ (∀ (s : String) (i : Nat) (p : LibParam) (t : STy), (ResolveError.argTypeMismatch s i p t).message = s!"library call {s}: argument {i} of {s} is not assignable to {repr p}") ∧ (∀ (s : String) (r d : STy), (ResolveError.resultMismatch s r d).message = s!"library call {s}: result of {s} is not assignable to the destination type") := by
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## Byte-level library operations -/

/-- Copy `n` bytes from `src` to `dst`, one `u8` load and store at a time. A
fault returns only the fault: the heap the copy reached so far is not carried
out of the function, so a failed copy leaves the caller's heap unchanged and no
partial copy is observable. -/
def copyBytes (m : Mem) (src dst : Block × Offset) : Nat → Except Fault Mem
  | 0 => .ok m
  | n + 1 =>
      match m.load .u8 src.1 src.2 with
      | .error f => .error f
      | .ok v =>
          match m.store .u8 dst.1 dst.2 v with
          | .error f => .error f
          | .ok m' =>
              copyBytes m' (src.1, src.2 + 1) (dst.1, dst.2 + 1) n

/-- A library call's abstract transition. `memcpy` copies its third argument's
byte count from the second argument to the first and returns `void`; a name or
argument shape outside the table faults. The negative-count branch is
defensive: a size argument is converted to `u64` before the call, so a
well-typed call never reaches it, and a malformed term faults rather than
copying a negative count. -/
def externExec (name : String) (m : Mem) (vs : List Val) : Except Fault (Mem × Val) :=
  match name, vs with
  | "memcpy", [.ptr db doff, .ptr sb soff, .int n] =>
      if n < 0 then .error .undefinedValue
      else
        match copyBytes m (sb, soff) (db, doff) n.toNat with
        | .error f => .error f
        | .ok m' => .ok (m', .undef)
  | _, _ => .error .undefinedValue

/-! ## Modeled transitions -/

/-- `malloc` as a modeled entry: `allocKernel`'s transition, reshaped for the
source executor; ownership is acquisition of the fresh block. -/
def mallocKernel : Kernel := { allocKernel with name := "malloc" }

theorem mallocKernel_satisfies : Kernel.Satisfies mallocKernel := by
  intro args m hpre
  exact allocKernel_satisfies args m hpre

def mallocEntry : ExternEntry :=
  mkModeled "malloc" [.size] (.ptr .void) allocPre allocPost
    { reads := Footprint.empty, writes := Footprint.empty,
      ownership := .acquire, failure := ⟨false, [], false⟩ }
    (execOfKernel mallocKernel)
    (fun args m hpre => kernel_satisfies_exec mallocKernel_satisfies args m hpre)

/-- `free` as a modeled entry: `freeKernel`'s transition, releasing the base
block named by argument 0. -/
def freeEntry : ExternEntry :=
  mkModeled "free" [.objPtr] .void freePre freePost
    { reads := Footprint.empty, writes := Footprint.empty,
      ownership := .release 0, failure := ⟨false, [], false⟩ }
    (execOfKernel freeKernel)
    (fun args m hpre => kernel_satisfies_exec freeKernel_satisfies args m hpre)

/-- `calloc`: two non-negative sizes, a fresh block of `n * s` zero bytes. -/
def callocSizeOf : List Val → Option (Nat × Nat)
  | [.int n, .int s] => if 0 ≤ n ∧ 0 ≤ s then some (n.toNat, s.toNat) else none
  | _ => none

def callocPre (args : List Val) (m : Mem) : Bool :=
  (callocSizeOf args).isSome && Mem.nextFresh m

def callocPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ (n s : Nat) (b : Block) (blk : Alloc),
    callocSizeOf args = some (n, s) ∧
    b = m.next ∧ b ≠ 0 ∧ m.blocks b = none ∧ v = .ptr b 0 ∧
    m'.next = b + 1 ∧
    (∀ x : Block, x ≠ b → m'.blocks x = m.blocks x) ∧
    m'.blocks b = some blk ∧ blk.size = n * s ∧
    (∀ o : Offset, o < n * s → m'.cell? b o = some (.byte 0)) ∧
    (∀ o : Offset, n * s ≤ o → m'.cell? b o = none) ∧
    (∀ o : Offset, o < n * s → blk.writable o = true)

def callocExec (args : List Val) (m : Mem) : Except Fault (Mem × Val) :=
  match callocSizeOf args with
  | some (n, s) =>
      let b := m.next
      let blk : Alloc :=
        { size := n * s, data := fun _ => .byte 0, writable := fun _ => true }
      .ok ({ blocks := fun x => if x = b then some blk else m.blocks x,
             next := b + 1 }, .ptr b 0)
  | none => .error .undefinedValue

theorem calloc_satisfies :
    ∀ args m, callocPre args m = true →
      ∃ v m', callocExec args m = .ok (m', v) ∧ callocPost args m v m' := by
  intro args m hpre
  unfold callocPre at hpre
  rw [Bool.and_eq_true] at hpre
  obtain ⟨hsome, hfresh⟩ := hpre
  obtain ⟨ns, hns⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨n, s⟩ := ns
  unfold Mem.nextFresh at hfresh
  rw [Bool.and_eq_true] at hfresh
  have hpos : 0 < m.next := of_decide_eq_true hfresh.1
  have hnone : m.blocks m.next = none := Option.isNone_iff_eq_none.mp hfresh.2
  let blk : Alloc :=
    { size := n * s, data := fun _ => .byte 0, writable := fun _ => true }
  let m' : Mem :=
    { blocks := fun x => if x = m.next then some blk else m.blocks x,
      next := m.next + 1 }
  refine ⟨.ptr m.next 0, m', ?_, ?_⟩
  · simp [callocExec, hns, m', blk]
  · refine ⟨n, s, m.next, blk, hns, rfl, Nat.pos_iff_ne_zero.mp hpos, hnone,
      rfl, rfl, ?_, ?_, rfl, ?_, ?_, ?_⟩
    · intro x hx
      simp [m', hx]
    · simp [m']
    · intro o ho
      simp [Mem.cell?, m', blk, ho]
    · intro o ho
      have hlt : ¬ o < n * s := Nat.not_lt.mpr ho
      simp [Mem.cell?, m', blk, hlt]
    · intro o ho
      simp [blk]

def callocEntry : ExternEntry :=
  mkModeled "calloc" [.size, .size] (.ptr .void) callocPre callocPost
    { reads := Footprint.empty, writes := Footprint.empty,
      ownership := .acquire, failure := ⟨false, [], false⟩ }
    callocExec calloc_satisfies

/-- `realloc`: release the old block and return a fresh block holding the
copied prefix (the two-argument C form; the frozen inventory has only
`reallocarray`). -/
def reallocSizeOf : List Val → Option (Block × Nat)
  | [.ptr b 0, .int n] => if b ≠ 0 ∧ 0 ≤ n then some (b, n.toNat) else none
  | _ => none

def reallocPre (args : List Val) (m : Mem) : Bool :=
  match reallocSizeOf args with
  | some (b, _) => Mem.nextFresh m && (m.blocks b).isSome
  | none => false

def reallocPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ (b : Block) (n : Nat) (old : Alloc) (nb : Block) (blk : Alloc),
    reallocSizeOf args = some (b, n) ∧
    m.blocks b = some old ∧
    nb = m.next ∧ nb ≠ 0 ∧ m.blocks nb = none ∧
    v = .ptr nb 0 ∧ m'.next = nb + 1 ∧
    m'.blocks nb = some blk ∧ blk.size = n ∧
    (∀ o : Offset, o < old.size → o < n → m'.cell? nb o = m.cell? b o) ∧
    m'.blocks b = none ∧
    (∀ x : Block, x ≠ b → x ≠ nb → m'.blocks x = m.blocks x) ∧
    (∀ o : Offset, n ≤ o → m'.cell? nb o = none)

def reallocExec (args : List Val) (m : Mem) : Except Fault (Mem × Val) :=
  match reallocSizeOf args with
  | some (b, n) =>
      match m.blocks b with
      | some old =>
          let nb := m.next
          let blk : Alloc :=
            { size := n,
              data := fun o => if o < old.size ∧ o < n then old.data o else .undef,
              writable := fun o => if o < old.size ∧ o < n then old.writable o else true }
          let m' : Mem :=
            { blocks := fun x =>
                if x = nb then some blk else if x = b then none else m.blocks x,
              next := nb + 1 }
          .ok (m', .ptr nb 0)
      | none => .error .invalidPointer
  | none => .error .undefinedValue

theorem realloc_satisfies :
    ∀ args m, reallocPre args m = true →
      ∃ v m', reallocExec args m = .ok (m', v) ∧ reallocPost args m v m' := by
  intro args m hpre
  unfold reallocPre at hpre
  split at hpre
  · rename_i b n hsz
    rw [Bool.and_eq_true] at hpre
    obtain ⟨hfresh, hsome⟩ := hpre
    unfold Mem.nextFresh at hfresh
    rw [Bool.and_eq_true] at hfresh
    have hpos : 0 < m.next := of_decide_eq_true hfresh.1
    have hnone : m.blocks m.next = none := Option.isNone_iff_eq_none.mp hfresh.2
    obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp hsome
    have hbne : b ≠ m.next := by
      intro hb
      rw [hb, hnone] at hold
      cases hold
    let nb : Block := m.next
    have hnbne : nb ≠ b := fun h => hbne h.symm
    let blk : Alloc :=
      { size := n,
        data := fun o => if o < old.size ∧ o < n then old.data o else .undef,
        writable := fun o => if o < old.size ∧ o < n then old.writable o else true }
    let m' : Mem :=
      { blocks := fun x =>
          if x = nb then some blk else if x = b then none else m.blocks x,
        next := nb + 1 }
    refine ⟨.ptr nb 0, m', ?_, ?_⟩
    · simp [reallocExec, hsz, hold, nb, m', blk]
    · refine ⟨b, n, old, nb, blk, hsz, hold, rfl,
        by simpa [nb] using Nat.pos_iff_ne_zero.mp hpos,
        by simpa [nb] using hnone, rfl, rfl, ?_, rfl, ?_, ?_, ?_, ?_⟩
      · simp [m']
      · intro o hoo hon
        simp [Mem.cell?, m', blk, hold, hoo, hon]
      · simp [m', Ne.symm hnbne]
      · intro x hxb hxnb
        simp [m', hxb, hxnb]
      · intro o ho
        have hlt : ¬ (o < n) := Nat.not_lt.mpr ho
        simp [Mem.cell?, m', blk, hlt]
  · simp at hpre

def reallocEntry : ExternEntry :=
  mkModeled "realloc" [.objPtr, .size] (.ptr .void) reallocPre reallocPost
    { reads := Footprint.empty, writes := Footprint.empty,
      ownership := .reallocate 0, failure := ⟨false, [], false⟩ }
    reallocExec realloc_satisfies

/-- `memcpy` as a modeled entry over the existing source transition: the
precondition is a non-negative length, disjoint source and destination ranges
and a successful byte copy; overlapping copies are outside the contract
pre-domain. The post records the copied heap and the void result, and dynamic
read/write extents are governed by this precondition and postcondition rather
than by the static `ExternEffect` footprints. -/
def memcpyPre (args : List Val) (m : Mem) : Bool :=
  match args with
  | [.ptr db doff, .ptr sb soff, .int n] =>
      decide (0 ≤ n) &&
        decide (Footprint.Disjoint (Footprint.range db doff n.toNat)
          (Footprint.range sb soff n.toNat)) &&
        (match copyBytes m (sb, soff) (db, doff) n.toNat with
         | .ok _ => true
         | .error _ => false)
  | _ => false

def memcpyPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ db doff sb soff n,
    args = [.ptr db doff, .ptr sb soff, .int n] ∧
    0 ≤ n ∧
    copyBytes m (sb, soff) (db, doff) n.toNat = .ok m' ∧
    v = .undef

def memcpyExec (args : List Val) (m : Mem) : Except Fault (Mem × Val) :=
  externExec "memcpy" m args

theorem memcpy_satisfies :
    ∀ args m, memcpyPre args m = true →
      ∃ v m', memcpyExec args m = .ok (m', v) ∧ memcpyPost args m v m' := by
  intro args m hpre
  rcases args with _ | ⟨a, as⟩
  · simp [memcpyPre] at hpre
  rcases as with _ | ⟨b, bs⟩
  · simp [memcpyPre] at hpre
  rcases bs with _ | ⟨c, cs⟩
  · simp [memcpyPre] at hpre
  rcases cs with _ | ⟨d, ds⟩
  · cases a with
    | undef => simp [memcpyPre] at hpre
    | int _ => simp [memcpyPre] at hpre
    | ptr db doff =>
      cases b with
      | undef => simp [memcpyPre] at hpre
      | int _ => simp [memcpyPre] at hpre
      | ptr sb soff =>
        cases c with
        | undef => simp [memcpyPre] at hpre
        | ptr _ _ => simp [memcpyPre] at hpre
        | int n =>
          simp only [memcpyPre, Bool.and_eq_true, decide_eq_true_eq] at hpre
          obtain ⟨⟨hn, _hdisj⟩, hcpy⟩ := hpre
          cases hcb : copyBytes m (sb, soff) (db, doff) n.toNat with
          | ok m' =>
              refine ⟨.undef, m', ?_, ?_⟩
              · simp [memcpyExec, externExec, Int.not_lt.mpr hn, hcb]
              · exact ⟨db, doff, sb, soff, n, rfl, hn, hcb, rfl⟩
          | error f =>
              simp [hcb] at hcpy
  · simp [memcpyPre] at hpre

def memcpyEntry : ExternEntry :=
  mkModeled "memcpy" [.objPtr, .objPtr, .size] .void memcpyPre memcpyPost
    { reads := Footprint.empty, writes := Footprint.empty,
      bufferWrites := [0], ownership := .none,
      failure := ⟨false, [], false⟩ }
    memcpyExec memcpy_satisfies

/-- `malloc`'s post yields ownership acquisition: the fresh block, advanced next
identity, and the frame on every other block. -/
theorem mallocPost_fresh {args : List Val} {m : Mem} {v : Val} {m' : Mem} (h : allocPost args m v m') : ∃ b : Block, b = m.next ∧ b ≠ 0 ∧ m.blocks b = none ∧ v = .ptr b 0 ∧ m'.next = b + 1 ∧ (∀ x : Block, x ≠ b → m'.blocks x = m.blocks x) := by
  exact allocPost_fresh h

/-- `free`'s post yields ownership release: the target block is dead, the next
identity is unchanged, and every other block is unchanged. -/
theorem freePost_release' {a : Val} {m : Mem} {v : Val} {m' : Mem} (h : freePost [a] m v m') : ∃ b : Block, freeTarget a = some b ∧ (∃ blk : Alloc, m.blocks b = some blk) ∧ v = .undef ∧ m'.blocks b = none ∧ (∀ x : Block, x ≠ b → m'.blocks x = m.blocks x) ∧ m'.next = m.next := by
  exact freePost_release h

/-- `calloc`'s post yields ownership acquisition: the fresh block's extent is
`n * s`, its bytes are zero, and every other block is unchanged. -/
theorem callocPost_ownership {args : List Val} {m : Mem} {v : Val} {m' : Mem} (h : callocPost args m v m') : ∃ (n s : Nat) (b : Block) (blk : Alloc), callocSizeOf args = some (n, s) ∧ b = m.next ∧ b ≠ 0 ∧ v = .ptr b 0 ∧ m'.next = b + 1 ∧ m'.blocks b = some blk ∧ blk.size = n * s ∧ (∀ x : Block, x ≠ b → m'.blocks x = m.blocks x) ∧ (∀ o : Offset, o < n * s → m'.cell? b o = some (.byte 0)) := by
  obtain ⟨n, s, b, blk, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨n, s, b, blk, h1, h2, h3, h5, h6, h8, h9, h7, h10⟩

/-- `realloc`'s post yields ownership replacement: the old block is dead, the
fresh block is live with the requested extent, and no other block changed. -/
theorem reallocPost_ownership {args : List Val} {m : Mem} {v : Val} {m' : Mem} (h : reallocPost args m v m') : ∃ (b : Block) (n : Nat) (old : Alloc) (nb : Block) (blk : Alloc), reallocSizeOf args = some (b, n) ∧ m.blocks b = some old ∧ nb = m.next ∧ nb ≠ 0 ∧ v = .ptr nb 0 ∧ m'.next = nb + 1 ∧ m'.blocks nb = some blk ∧ blk.size = n ∧ m'.blocks b = none ∧ (∀ x : Block, x ≠ b → x ≠ nb → m'.blocks x = m.blocks x) := by
  obtain ⟨b, n, old, nb, blk, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨b, n, old, nb, blk, h1, h2, h3, h4, h6, h7, h8, h9, h11, h12⟩

/-- `memcpy`'s post keeps the source layer's `void` result. -/
theorem memcpyPost_result {args : List Val} {m : Mem} {v : Val} {m' : Mem} (h : memcpyPost args m v m') : v = .undef := by
  obtain ⟨_, _, _, _, _, _, _, _, hv⟩ := h
  exact hv

/-- An opaque contract is usable by a caller only under its explicit
realization hypothesis; no theorem claims SeaLean implements it. -/
theorem opaque_call_under_assumption {c : ExternContract} (hreal : c.Realized) {args : List Val} {m : Mem} (hpre : c.pre args m = true) : ∃ v m', c.post args m v m' := by
  exact hreal args m hpre

/-- A concrete realization witness for a trivial contract: the assumption
predicate is inhabited for a contract whose precondition is vacuous and whose
postcondition holds for every result and heap. -/
example : ({
    name := "trivial",
    params := [],
    result := .void,
    pre := fun _ _ => true,
    post := fun _ _ _ _ => True,
    effect := {},
    trust := .modeled
  } : ExternContract).Realized := by
  intro args m _
  exact ⟨.undef, m, trivial⟩

/-- The shipped default registry for the concrete source executor. -/
def defaultExternRegistry : ExternRegistry :=
  [mallocEntry, callocEntry, freeEntry, reallocEntry, memcpyEntry]

/-- The shipped default registry carries no opaque assumptions. -/
theorem defaultExternRegistry_assumptions : defaultExternRegistry.assumptions = [] := by
  rfl

/-- Every shipped default registry entry is a modeled transition. -/
theorem defaultExternRegistry_all_modeled : defaultExternRegistry.all (fun e => e.contract.trust = .modeled) = true := by
  rfl

end Sealean.C.Source
