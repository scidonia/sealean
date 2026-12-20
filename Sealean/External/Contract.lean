/-
Opaque primitive declaration, trust-boundary metadata and named assumptions
for the stable downstream contract interface.

An opaque primitive is lowered to the existing `ExternContract.mkOpaque`
entry, so it carries an assumption id and no transition or verified kernel.
`addOpaque` layers it over a base registry through `ExternRegistry.extend`,
with the added entry taking precedence. `trustBoundary` derives the observable
metadata of an effective registry: the modeled entry names and every opaque
`(name, id)` pair, with proofs relating it to the existing registry surface and
distinguishing modeled transitions from opaque assumptions.
-/
import Sealean.C.Source.ExternContract

namespace Sealean.External

open Sealean.C.Source

/-! ## Opaque primitives -/

/-- A caller-supplied opaque primitive contract: its typed-call contract
fields and its visible assumption id. It is lowered to an opaque registry
entry with no modeled transition. -/
structure OpaquePrimitive where
  name : String
  params : List LibParam
  result : STy
  pre : List Val → Mem → Bool
  post : List Val → Mem → Val → Mem → Prop
  effect : ExternEffect
  assumptionId : AssumptionId

/-- Lower an opaque primitive to an opaque registry entry through the existing
`mkOpaque` constructor. -/
def declareOpaque (primitive : OpaquePrimitive) : ExternEntry :=
  mkOpaque primitive.name primitive.params primitive.result
    primitive.pre primitive.post primitive.effect primitive.assumptionId

/-- Layer a declared opaque primitive over a base registry; the added entry
takes precedence under `ExternRegistry.extend`. -/
def addOpaque (base : ExternRegistry) (primitive : OpaquePrimitive) :
    ExternRegistry :=
  base.extend [declareOpaque primitive]

/-- An opaque declaration has no executable transition, exposes its assumption
id and has no verified kernel. -/
theorem declareOpaque_shape (primitive : OpaquePrimitive) :
    (declareOpaque primitive).exec? = none ∧
      (declareOpaque primitive).assumptionId? = some primitive.assumptionId ∧
      (declareOpaque primitive).toKernel = none := by
  unfold declareOpaque
  exact opaque_entry_shape _ _ _

/-- Adding an opaque primitive places its `(name, id)` pair ahead of the base
registry's assumptions. -/
theorem addOpaque_assumptions (base : ExternRegistry)
    (primitive : OpaquePrimitive) :
    (addOpaque base primitive).assumptions =
      (primitive.name, primitive.assumptionId) :: base.assumptions := by
  unfold addOpaque
  rw [ExternRegistry.assumptions_extend]
  simp [declareOpaque, mkOpaque, ExternRegistry.assumptions,
    ExternEntry.contract]

/-- An added opaque primitive is the first lookup result for its own name. -/
theorem addOpaque_lookup (base : ExternRegistry) (primitive : OpaquePrimitive) :
    (addOpaque base primitive).lookup primitive.name =
      some (declareOpaque primitive) := by
  unfold addOpaque ExternRegistry.lookup ExternRegistry.extend
  simp [declareOpaque, mkOpaque, ExternEntry.contract]

/-! ## Trust boundary metadata -/

/-- The observable trust metadata of an effective registry: the names of its
modeled entries and every opaque `(name, assumption id)` pair. -/
structure TrustBoundary where
  modeled : List String
  assumptions : List (String × AssumptionId)

/-- Derive trust-boundary metadata from an effective registry. -/
def trustBoundary (registry : ExternRegistry) : TrustBoundary :=
  { modeled := registry.filterMap fun e =>
      match e.contract.trust with
      | .modeled => some e.contract.name
      | .assumed _ => none
    assumptions := ExternRegistry.assumptions registry }

/-- The boundary's assumptions are exactly the effective registry's opaque
assumptions. -/
theorem trustBoundary_assumptions (registry : ExternRegistry) :
    (trustBoundary registry).assumptions = registry.assumptions :=
  rfl

private theorem mem_filterMap_of {α β : Type} (f : α → Option β) (a : α)
    (b : β) (hf : f a = some b) {l : List α} (hm : a ∈ l) :
    b ∈ l.filterMap f := by
  induction l with
  | nil => simp at hm
  | cons x xs ih =>
      rw [List.mem_cons] at hm
      rcases hm with rfl | hxs
      · simp [hf]
      · have hrec := ih hxs
        simp only [List.filterMap_cons]
        cases hx : f x with
        | none => exact hrec
        | some y => exact List.mem_cons_of_mem y hrec

/-- Every opaque registry entry contributes its `(name, id)` pair to the
boundary assumptions and has no transition or verified kernel. -/
theorem trustBoundary_opaque_mem (registry : ExternRegistry) (c : ExternContract)
    (id : AssumptionId) (h : c.trust = .assumed id)
    (hmem : ExternEntry.opaque c id h ∈ registry) :
    (c.name, id) ∈ (trustBoundary registry).assumptions ∧
      (ExternEntry.opaque c id h).exec? = none ∧
      (ExternEntry.opaque c id h).toKernel = none := by
  refine ⟨?_, (opaque_entry_shape c id h).1, (opaque_entry_shape c id h).2.2⟩
  rw [trustBoundary_assumptions]
  unfold ExternRegistry.assumptions
  apply mem_filterMap_of _ (ExternEntry.opaque c id h) (c.name, id)
  · simp [ExternEntry.contract, h]
  · exact hmem

/-- A modeled entry carries no assumption id. -/
theorem modeled_entry_no_assumption (e : ExternEntry)
    (h : e.contract.trust = .modeled) : e.assumptionId? = none := by
  cases e with
  | modeled c hm exec sound =>
      simp [ExternEntry.assumptionId?, ExternContract.assumptionId?,
        ExternEntry.contract, hm]
  | modeledPartial c hm exec sound =>
      simp [ExternEntry.assumptionId?, ExternContract.assumptionId?,
        ExternEntry.contract, hm]
  | «opaque» c id ho =>
      simp [ExternEntry.contract] at h
      rw [ho] at h
      cases h

/-- An opaque entry has no executable transition and no verified kernel. -/
theorem opaque_entry_no_transition (e : ExternEntry) (id : AssumptionId)
    (h : e.contract.trust = .assumed id) :
    e.exec? = none ∧ e.toKernel = none := by
  cases e with
  | modeled c hm exec sound =>
      simp [ExternEntry.contract] at h
      rw [hm] at h
      cases h
  | modeledPartial c hm exec sound =>
      simp [ExternEntry.contract] at h
      rw [hm] at h
      cases h
  | «opaque» c id' ho =>
      simp only [ExternEntry.contract] at h
      have hid : id' = id := by
        rw [ho] at h
        cases h
        rfl
      subst hid
      exact ⟨rfl, rfl⟩

/-- Every modeled registry entry contributes its name to `boundary.modeled`
and has no assumption id. -/
theorem trustBoundary_modeled_mem (registry : ExternRegistry) (c : ExternContract)
    (h : c.trust = .modeled)
    (exec : List Val → Mem → Except Fault (Mem × Val))
    (sound : ∀ args m, c.pre args m = true →
      ∃ v m', exec args m = .ok (m', v) ∧ c.post args m v m')
    (hmem : ExternEntry.modeled c h exec sound ∈ registry) :
    c.name ∈ (trustBoundary registry).modeled ∧
      (ExternEntry.modeled c h exec sound).assumptionId? = none := by
  refine ⟨?_, modeled_entry_no_assumption _ (by simpa [ExternEntry.contract] using h)⟩
  unfold trustBoundary
  apply mem_filterMap_of
    (fun e : ExternEntry =>
      match e.contract.trust with
      | .modeled => some e.contract.name
      | .assumed _ => none)
    (ExternEntry.modeled c h exec sound) c.name
  · simp [ExternEntry.contract, h]
  · exact hmem

/-- Every modeled partial registry entry contributes its name to
`boundary.modeled` and has no assumption id. -/
theorem trustBoundary_modeledPartial_mem (registry : ExternRegistry)
    (c : ExternContract) (h : c.trust = .modeled)
    (exec : List Val → Mem → Except Fault ExternRun)
    (sound : ∀ args m, c.pre args m = true →
      (exec args m = .ok .aborts ∧ c.aborts args m ∧
        ¬ ∃ v m', c.post args m v m') ∨
      (∃ v m', exec args m = .ok (.returns m' v) ∧
        ¬ c.aborts args m ∧ c.post args m v m'))
    (hmem : ExternEntry.modeledPartial c h exec sound ∈ registry) :
    c.name ∈ (trustBoundary registry).modeled ∧
      (ExternEntry.modeledPartial c h exec sound).assumptionId? = none := by
  refine ⟨?_, ?_⟩
  · unfold trustBoundary
    apply mem_filterMap_of
      (fun e : ExternEntry =>
        match e.contract.trust with
        | .modeled => some e.contract.name
        | .assumed _ => none)
      (ExternEntry.modeledPartial c h exec sound) c.name
    · simp [ExternEntry.contract, h]
    · exact hmem
  · exact (modeledPartial_shape c h exec sound).2.1

private def modeledPartialContract : ExternContract where
  name := "witness_mp"
  params := []
  result := .void
  pre := fun _ _ => true
  post := fun _ _ v _ => v = .undef
  effect := {}
  trust := .modeled
  aborts := fun _ _ => False

private def modeledPartialExec : List Val → Mem → Except Fault ExternRun :=
  fun _ m => .ok (.returns m .undef)

private theorem modeledPartialSound :
    ∀ args m, modeledPartialContract.pre args m = true →
      (modeledPartialExec args m = .ok .aborts ∧
          modeledPartialContract.aborts args m ∧
          ¬ ∃ v m', modeledPartialContract.post args m v m') ∨
        (∃ v m', modeledPartialExec args m = .ok (.returns m' v) ∧
          ¬ modeledPartialContract.aborts args m ∧
          modeledPartialContract.post args m v m') := by
  intro args m _
  exact Or.inr ⟨.undef, m, rfl, fun h => h, rfl⟩

private def modeledPartialEntry : ExternEntry :=
  ExternEntry.modeledPartial modeledPartialContract rfl
    modeledPartialExec modeledPartialSound

example :
    modeledPartialContract.name ∈
        (trustBoundary [modeledPartialEntry]).modeled ∧
      (ExternEntry.modeledPartial modeledPartialContract rfl
        modeledPartialExec modeledPartialSound).assumptionId? = none := by
  have hmem : ExternEntry.modeledPartial modeledPartialContract rfl
      modeledPartialExec modeledPartialSound ∈ [modeledPartialEntry] := by
    simp [modeledPartialEntry]
  exact trustBoundary_modeledPartial_mem [modeledPartialEntry]
    modeledPartialContract rfl modeledPartialExec modeledPartialSound hmem

private def witnessPanicContract : ExternContract where
  name := "witness_panic"
  params := []
  result := .void
  pre := fun _ _ => true
  post := fun _ _ _ _ => False
  effect := {}
  trust := .assumed "witness.panic"
  aborts := fun args m => (fun _ _ => true) args m = true

example :
    ("witness_panic", "witness.panic") ∈
        (trustBoundary [mkNonReturningOpaque "witness_panic" [] .void
          (fun _ _ => true) {} "witness.panic"]).assumptions ∧
      (mkNonReturningOpaque "witness_panic" [] .void
        (fun _ _ => true) {} "witness.panic").exec? = none ∧
      (mkNonReturningOpaque "witness_panic" [] .void
        (fun _ _ => true) {} "witness.panic").toKernel = none := by
  have h := trustBoundary_opaque_mem
    [mkNonReturningOpaque "witness_panic" [] .void (fun _ _ => true) {}
      "witness.panic"]
    witnessPanicContract "witness.panic" rfl (by
      simp [witnessPanicContract, mkNonReturningOpaque])
  simpa [witnessPanicContract, mkNonReturningOpaque, ExternEntry.contract] using h

/-! ## Named assumptions -/

/-- A caller-visible named assumption: its visible name and assumption id, the
opaque contract it assumes, an explicit `Realized` hypothesis for that
contract, and the proof that the contract's trust label is `.assumed id`. -/
structure NamedAssumption where
  name : String
  id : AssumptionId
  contract : ExternContract
  realized : contract.Realized
  trust : contract.trust = .assumed id

namespace NamedAssumption

/-- The contract's trust label is the named assumption id. -/
theorem trust_label (a : NamedAssumption) :
    a.contract.trust = .assumed a.id :=
  a.trust

/-- The contract exposes the named assumption id. -/
theorem assumption_id? (a : NamedAssumption) :
    a.contract.assumptionId? = some a.id := by
  simp [ExternContract.assumptionId?, a.trust]

/-- A precondition-satisfying call yields the contract's postcondition under
the explicit realization hypothesis. -/
theorem post (a : NamedAssumption) {args : List Val} {m : Mem}
    (hpre : a.contract.pre args m = true) :
    ∃ v m', a.contract.post args m v m' :=
  opaque_call_under_assumption a.realized hpre

end NamedAssumption

/-! ## Non-returning primitives -/

/-- A caller-supplied non-returning primitive declaration: its typed-call
contract fields and its visible assumption id. It lowers to a non-returning
opaque registry entry whose postcondition is always false and which declares
every precondition-satisfying call as aborting. -/
structure NonReturningPrimitive where
  name : String
  params : List LibParam
  result : STy
  pre : List Val → Mem → Bool
  effect : ExternEffect
  assumptionId : AssumptionId

/-- Lower a non-returning primitive to a non-returning opaque registry entry
through `mkNonReturningOpaque`. -/
def declareNonReturning (primitive : NonReturningPrimitive) : ExternEntry :=
  mkNonReturningOpaque primitive.name primitive.params primitive.result
    primitive.pre primitive.effect primitive.assumptionId

/-- Layer a declared non-returning primitive over a base registry; the added
entry takes precedence under `ExternRegistry.extend`. -/
def addNonReturning (base : ExternRegistry) (primitive : NonReturningPrimitive) :
    ExternRegistry :=
  base.extend [declareNonReturning primitive]

/-- A declared non-returning primitive has no executable transition, exposes
its assumption id and has no verified kernel. -/
theorem declareNonReturning_shape (primitive : NonReturningPrimitive) :
    (declareNonReturning primitive).exec? = none ∧
      (declareNonReturning primitive).assumptionId? = some primitive.assumptionId ∧
      (declareNonReturning primitive).toKernel = none := by
  unfold declareNonReturning
  exact opaque_entry_shape _ _ _

/-- A declared non-returning primitive's contract declares every
precondition-satisfying call non-returning with no returning post. -/
theorem declareNonReturning_nonReturning (primitive : NonReturningPrimitive) :
    (declareNonReturning primitive).contract.NonReturning := by
  unfold declareNonReturning
  exact mkNonReturningOpaque_nonReturning primitive.name primitive.params
    primitive.result primitive.pre primitive.effect primitive.assumptionId

/-- A declared non-returning primitive with a satisfiable precondition has no
returning realization. -/
theorem declareNonReturning_not_realized (primitive : NonReturningPrimitive)
    {args : List Val} {m : Mem} (hpre : primitive.pre args m = true) :
    ¬ (declareNonReturning primitive).contract.Realized := by
  unfold declareNonReturning
  exact mkNonReturningOpaque_not_realized primitive.name primitive.params
    primitive.result primitive.pre primitive.effect primitive.assumptionId hpre

/-- A non-returning opaque entry is visible in the trust-boundary assumptions
and has no transition or verified kernel. -/
theorem declareNonReturning_trustBoundary_mem (registry : ExternRegistry)
    (primitive : NonReturningPrimitive)
    (hmem : declareNonReturning primitive ∈ registry) :
    (primitive.name, primitive.assumptionId) ∈ (trustBoundary registry).assumptions ∧
      (declareNonReturning primitive).exec? = none ∧
      (declareNonReturning primitive).toKernel = none := by
  unfold declareNonReturning mkNonReturningOpaque at hmem ⊢
  exact trustBoundary_opaque_mem registry
    { name := primitive.name, params := primitive.params, result := primitive.result,
      pre := primitive.pre, post := fun _ _ _ _ => False,
      effect := primitive.effect, trust := .assumed primitive.assumptionId,
      aborts := fun args m => primitive.pre args m = true }
    primitive.assumptionId rfl hmem

/-- Adding a non-returning primitive places its `(name, id)` pair ahead of the
base registry's assumptions. -/
theorem addNonReturning_assumptions (base : ExternRegistry)
    (primitive : NonReturningPrimitive) :
    (addNonReturning base primitive).assumptions =
      (primitive.name, primitive.assumptionId) :: base.assumptions := by
  unfold addNonReturning
  rw [ExternRegistry.assumptions_extend]
  simp [declareNonReturning, mkNonReturningOpaque, ExternRegistry.assumptions,
    ExternEntry.contract]

/-! ## Partial primitives -/

/-- A caller-supplied partial primitive contract: its typed-call contract
fields, its declared aborting-input predicate and its visible assumption id. It
lowers through `mkPartialOpaque` from an exclusive returning-or-abort partition
proof. -/
structure PartialPrimitive where
  name : String
  params : List LibParam
  result : STy
  pre : List Val → Mem → Bool
  post : List Val → Mem → Val → Mem → Prop
  aborts : List Val → Mem → Prop
  effect : ExternEffect
  assumptionId : AssumptionId

/-- Lower a partial primitive to an opaque registry entry through
`mkPartialOpaque`, carrying its exclusive returning-or-abort partition proof. -/
def declarePartial (primitive : PartialPrimitive)
    (hpartial : ∀ args m, primitive.pre args m = true →
      (¬ primitive.aborts args m ∧ ∃ v m', primitive.post args m v m') ∨
      (primitive.aborts args m ∧ ¬ ∃ v m', primitive.post args m v m')) :
    ExternEntry :=
  mkPartialOpaque primitive.name primitive.params primitive.result
    primitive.pre primitive.post primitive.aborts primitive.effect
    primitive.assumptionId hpartial

/-- Layer a declared partial primitive over a base registry; the added entry
takes precedence under `ExternRegistry.extend`. -/
def addPartial (base : ExternRegistry) (primitive : PartialPrimitive)
    (hpartial : ∀ args m, primitive.pre args m = true →
      (¬ primitive.aborts args m ∧ ∃ v m', primitive.post args m v m') ∨
      (primitive.aborts args m ∧ ¬ ∃ v m', primitive.post args m v m')) :
    ExternRegistry :=
  base.extend [declarePartial primitive hpartial]

/-- A declared partial primitive has no executable transition, exposes its
assumption id and has no verified kernel. -/
theorem declarePartial_shape (primitive : PartialPrimitive)
    (hpartial : ∀ args m, primitive.pre args m = true →
      (¬ primitive.aborts args m ∧ ∃ v m', primitive.post args m v m') ∨
      (primitive.aborts args m ∧ ¬ ∃ v m', primitive.post args m v m')) :
    (declarePartial primitive hpartial).exec? = none ∧
      (declarePartial primitive hpartial).assumptionId? = some primitive.assumptionId ∧
      (declarePartial primitive hpartial).toKernel = none := by
  unfold declarePartial
  exact opaque_entry_shape _ _ _

/-- The mixed partial partition proof carried by the declaration makes the
partial contract partial-realized by construction. -/
theorem declarePartial_partialRealized (primitive : PartialPrimitive)
    (hpartial : ∀ args m, primitive.pre args m = true →
      (¬ primitive.aborts args m ∧ ∃ v m', primitive.post args m v m') ∨
      (primitive.aborts args m ∧ ¬ ∃ v m', primitive.post args m v m')) :
    (declarePartial primitive hpartial).contract.PartialRealized := by
  unfold declarePartial
  exact mkPartialOpaque_partialRealized primitive.name primitive.params
    primitive.result primitive.pre primitive.post primitive.aborts
    primitive.effect primitive.assumptionId hpartial

/-- A partial opaque entry is visible in the trust-boundary assumptions with no
transition or verified kernel. -/
theorem declarePartial_trustBoundary_mem (registry : ExternRegistry)
    (primitive : PartialPrimitive)
    (hpartial : ∀ args m, primitive.pre args m = true →
      (¬ primitive.aborts args m ∧ ∃ v m', primitive.post args m v m') ∨
      (primitive.aborts args m ∧ ¬ ∃ v m', primitive.post args m v m'))
    (hmem : declarePartial primitive hpartial ∈ registry) :
    (primitive.name, primitive.assumptionId) ∈ (trustBoundary registry).assumptions ∧
      (declarePartial primitive hpartial).exec? = none ∧
      (declarePartial primitive hpartial).toKernel = none := by
  unfold declarePartial mkPartialOpaque at hmem ⊢
  exact trustBoundary_opaque_mem registry
    { name := primitive.name, params := primitive.params, result := primitive.result,
      pre := primitive.pre, post := primitive.post, effect := primitive.effect,
      trust := .assumed primitive.assumptionId, aborts := primitive.aborts }
    primitive.assumptionId rfl hmem

/-- Layering a partial primitive adds its assumption pair ahead of the base
assumptions. -/
theorem addPartial_assumptions (base : ExternRegistry)
    (primitive : PartialPrimitive)
    (hpartial : ∀ args m, primitive.pre args m = true →
      (¬ primitive.aborts args m ∧ ∃ v m', primitive.post args m v m') ∨
      (primitive.aborts args m ∧ ¬ ∃ v m', primitive.post args m v m')) :
    (addPartial base primitive hpartial).assumptions =
      (primitive.name, primitive.assumptionId) :: base.assumptions := by
  unfold addPartial
  rw [ExternRegistry.assumptions_extend]
  simp [declarePartial, mkPartialOpaque, ExternRegistry.assumptions,
    ExternEntry.contract]

/-! ## Partial named assumptions -/

/-- A caller-visible named partial assumption: its visible name and assumption
id, the opaque contract it assumes, an explicit `PartialRealized` hypothesis
for that contract, and the proof that the contract's trust label is
`.assumed id`. -/
structure PartialNamedAssumption where
  name : String
  id : AssumptionId
  contract : ExternContract
  partialRealized : contract.PartialRealized
  trust : contract.trust = .assumed id

namespace PartialNamedAssumption

/-- The contract's trust label is the named assumption id. -/
theorem trust_label (a : PartialNamedAssumption) :
    a.contract.trust = .assumed a.id :=
  a.trust

/-- The contract exposes the named assumption id. -/
theorem assumption_id? (a : PartialNamedAssumption) :
    a.contract.assumptionId? = some a.id := by
  simp [ExternContract.assumptionId?, a.trust]

/-- A precondition-satisfying call yields the contract's exclusive
returning-or-abort outcome under the explicit partial realization hypothesis. -/
theorem outcome (a : PartialNamedAssumption) {args : List Val} {m : Mem}
    (hpre : a.contract.pre args m = true) :
    (¬ a.contract.aborts args m ∧ ∃ v m', a.contract.post args m v m') ∨
      (a.contract.aborts args m ∧ ¬ ∃ v m', a.contract.post args m v m') :=
  a.partialRealized args m hpre

end PartialNamedAssumption

/-! ## Concrete witnesses -/

private def witnessPanicPrimitive : NonReturningPrimitive where
  name := "witness_panic"
  params := []
  result := .void
  pre := fun _ _ => true
  effect := {}
  assumptionId := "witness.panic"

private def witnessPartialPrimitive : PartialPrimitive where
  name := "witness_partial"
  params := []
  result := .void
  pre := fun args _ => decide (args = [] ∨ args = [.int 0])
  post := fun args _ v m' => args = [] ∧ v = .undef ∧ m' = Mem.empty
  aborts := fun args _ => args = [.int 0]
  effect := {}
  assumptionId := "witness.partial"

private theorem witnessPartialPrimitive_partial :
    ∀ args m, witnessPartialPrimitive.pre args m = true →
      (¬ witnessPartialPrimitive.aborts args m ∧
        ∃ v m', witnessPartialPrimitive.post args m v m') ∨
      (witnessPartialPrimitive.aborts args m ∧
        ¬ ∃ v m', witnessPartialPrimitive.post args m v m') := by
  intro args m hpre
  unfold witnessPartialPrimitive at hpre ⊢
  simp only [decide_eq_true_eq] at hpre
  rcases hpre with rfl | rfl
  · left
    refine ⟨?_, .undef, Mem.empty, ?_⟩
    · simp
    · simp
  · right
    refine ⟨rfl, ?_⟩
    rintro ⟨v, m', h⟩
    simp at h

private def witnessPartialNamedAssumption : PartialNamedAssumption where
  name := "witness_panic"
  id := "witness.panic"
  contract := (declareNonReturning witnessPanicPrimitive).contract
  partialRealized := partialRealized_of_nonReturning
    (declareNonReturning_nonReturning witnessPanicPrimitive)
  trust := rfl

example :
    (declareNonReturning witnessPanicPrimitive).exec? = none ∧
      (declareNonReturning witnessPanicPrimitive).assumptionId? =
        some witnessPanicPrimitive.assumptionId ∧
      (declareNonReturning witnessPanicPrimitive).toKernel = none :=
  declareNonReturning_shape witnessPanicPrimitive

example :
    (declareNonReturning witnessPanicPrimitive).contract.NonReturning :=
  declareNonReturning_nonReturning witnessPanicPrimitive

example :
    ¬ (declareNonReturning witnessPanicPrimitive).contract.Realized :=
  declareNonReturning_not_realized witnessPanicPrimitive
    (args := []) (m := Mem.empty) rfl

example :
    (witnessPanicPrimitive.name, witnessPanicPrimitive.assumptionId) ∈
        (trustBoundary [declareNonReturning witnessPanicPrimitive]).assumptions ∧
      (declareNonReturning witnessPanicPrimitive).exec? = none ∧
      (declareNonReturning witnessPanicPrimitive).toKernel = none :=
  declareNonReturning_trustBoundary_mem [declareNonReturning witnessPanicPrimitive]
    witnessPanicPrimitive (List.mem_cons_self ..)

example :
    (addNonReturning defaultExternRegistry witnessPanicPrimitive).assumptions =
      (witnessPanicPrimitive.name, witnessPanicPrimitive.assumptionId) ::
        defaultExternRegistry.assumptions :=
  addNonReturning_assumptions defaultExternRegistry witnessPanicPrimitive

example :
    (declarePartial witnessPartialPrimitive witnessPartialPrimitive_partial).exec? = none ∧
      (declarePartial witnessPartialPrimitive witnessPartialPrimitive_partial).assumptionId? =
        some witnessPartialPrimitive.assumptionId ∧
      (declarePartial witnessPartialPrimitive witnessPartialPrimitive_partial).toKernel =
        none :=
  declarePartial_shape witnessPartialPrimitive witnessPartialPrimitive_partial

example :
    (declarePartial witnessPartialPrimitive
      witnessPartialPrimitive_partial).contract.PartialRealized :=
  declarePartial_partialRealized witnessPartialPrimitive
    witnessPartialPrimitive_partial

example :
    (witnessPartialPrimitive.name, witnessPartialPrimitive.assumptionId) ∈
        (trustBoundary [declarePartial witnessPartialPrimitive
          witnessPartialPrimitive_partial]).assumptions ∧
      (declarePartial witnessPartialPrimitive
        witnessPartialPrimitive_partial).exec? = none ∧
      (declarePartial witnessPartialPrimitive
        witnessPartialPrimitive_partial).toKernel = none :=
  declarePartial_trustBoundary_mem
    [declarePartial witnessPartialPrimitive witnessPartialPrimitive_partial]
    witnessPartialPrimitive witnessPartialPrimitive_partial
    (List.mem_cons_self ..)

example :
    (addPartial defaultExternRegistry witnessPartialPrimitive
      witnessPartialPrimitive_partial).assumptions =
      (witnessPartialPrimitive.name, witnessPartialPrimitive.assumptionId) ::
        defaultExternRegistry.assumptions :=
  addPartial_assumptions defaultExternRegistry witnessPartialPrimitive
    witnessPartialPrimitive_partial

example :
    witnessPartialNamedAssumption.contract.trust =
      .assumed witnessPartialNamedAssumption.id :=
  PartialNamedAssumption.trust_label witnessPartialNamedAssumption

example :
    witnessPartialNamedAssumption.contract.assumptionId? =
      some witnessPartialNamedAssumption.id :=
  PartialNamedAssumption.assumption_id? witnessPartialNamedAssumption

example :
    (¬ witnessPartialNamedAssumption.contract.aborts [] Mem.empty ∧
        ∃ v m', witnessPartialNamedAssumption.contract.post [] Mem.empty v m') ∨
      (witnessPartialNamedAssumption.contract.aborts [] Mem.empty ∧
        ¬ ∃ v m', witnessPartialNamedAssumption.contract.post [] Mem.empty v m') :=
  PartialNamedAssumption.outcome witnessPartialNamedAssumption
    (args := []) (m := Mem.empty) rfl

end Sealean.External
