namespace Compare.CTT
universe u

structure PER (α : Type u) where
  rel : α → α → Prop
  symm : ∀ {x y : α}, rel x y → rel y x
  trans : ∀ {x y z : α}, rel x y → rel y z → rel x z

namespace PER

def member {α : Type u} (p : PER α) (x : α) : Prop := p.rel x x
instance {α : Type u} : Membership α (PER α) := ⟨fun p x => member p x⟩

def ElemEq {α : Type u} (p : PER α) (x y : α) : Prop := p.rel x y

theorem member_iff {α : Type u} (p : PER α) (x : α) : x ∈ p ↔ p.rel x x := Iff.rfl
theorem elemEq_iff {α : Type u} (p : PER α) (x y : α) :
    ElemEq p x y ↔ x ∈ p ∧ y ∈ p ∧ p.rel x y := by
  constructor
  · intro h
    exact ⟨p.trans h (p.symm h), p.trans (p.symm h) h, h⟩
  · intro h
    exact h.2.2
theorem elemEq_symm {α : Type u} {p : PER α} {x y : α}
    (h : ElemEq p x y) : ElemEq p y x := p.symm h
theorem elemEq_trans {α : Type u} {p : PER α} {x y z : α}
    (h₁ : ElemEq p x y) (h₂ : ElemEq p y z) : ElemEq p x z := p.trans h₁ h₂

theorem mem_of_rel {α : Type u} {p : PER α} {x y : α} (h : p.rel x y) :
    x ∈ p ∧ y ∈ p :=
  ⟨p.trans h (p.symm h), p.trans (p.symm h) h⟩
theorem mem_congr {α : Type u} {p : PER α} {x y : α} (h : p.rel x y) :
    x ∈ p ↔ y ∈ p :=
  ⟨fun _ => (mem_of_rel h).2, fun _ => (mem_of_rel h).1⟩

def Included {α : Type u} (p q : PER α) : Prop :=
  ∀ x y : α, p.rel x y → q.rel x y

theorem included_refl {α : Type u} (p : PER α) : Included p p := fun _ _ h => h
theorem included_trans {α : Type u} {p q r : PER α}
    (h₁ : Included p q) (h₂ : Included q r) : Included p r :=
  fun x y h => h₂ x y (h₁ x y h)
theorem included_member {α : Type u} {p q : PER α} (h : Included p q)
    {x : α} (hx : x ∈ p) : x ∈ q := h x x hx
theorem included_antisymm {α : Type u} {p q : PER α}
    (h₁ : Included p q) (h₂ : Included q p) : p = q := by
  cases p with
  | mk r₁ _ _ =>
    cases q with
    | mk r₂ _ _ =>
      have hr : r₁ = r₂ := funext fun x => funext fun y => propext ⟨h₁ x y, h₂ x y⟩
      subst hr
      rfl

def Equiv {α : Type u} (p q : PER α) : Prop :=
  ∀ x y : α, p.rel x y ↔ q.rel x y

theorem equiv_refl {α : Type u} (p : PER α) : Equiv p p := fun _ _ => Iff.rfl
theorem equiv_symm {α : Type u} {p q : PER α} (h : Equiv p q) : Equiv q p :=
  fun x y => (h x y).symm
theorem equiv_trans {α : Type u} {p q r : PER α}
    (h₁ : Equiv p q) (h₂ : Equiv q r) : Equiv p r :=
  fun x y => (h₁ x y).trans (h₂ x y)
theorem equiv_mem {α : Type u} {p q : PER α} (h : Equiv p q) {x : α} :
    x ∈ p ↔ x ∈ q := h x x
theorem equiv_iff_included {α : Type u} {p q : PER α} :
    Equiv p q ↔ Included p q ∧ Included q p := by
  constructor
  · intro h
    exact ⟨fun x y hxy => (h x y).mp hxy, fun x y hxy => (h x y).mpr hxy⟩
  · rintro ⟨h₁, h₂⟩ x y
    exact ⟨h₁ x y, h₂ x y⟩

def inter {α : Type u} (p q : PER α) : PER α :=
  { rel := fun x y => p.rel x y ∧ q.rel x y
    symm := fun h => ⟨p.symm h.1, q.symm h.2⟩
    trans := fun h₁ h₂ => ⟨p.trans h₁.1 h₂.1, q.trans h₁.2 h₂.2⟩ }

theorem inter_rel_iff {α : Type u} (p q : PER α) (x y : α) :
    (inter p q).rel x y ↔ p.rel x y ∧ q.rel x y := Iff.rfl
theorem inter_member_iff {α : Type u} (p q : PER α) (x : α) :
    x ∈ inter p q ↔ x ∈ p ∧ x ∈ q := Iff.rfl
theorem inter_included_iff {α : Type u} (r p q : PER α) :
    Included r (inter p q) ↔ Included r p ∧ Included r q := by
  constructor
  · intro h
    exact ⟨fun x y hr => (h x y hr).1, fun x y hr => (h x y hr).2⟩
  · intro h x y hr
    exact ⟨h.1 x y hr, h.2 x y hr⟩
theorem inter_included_left {α : Type u} (p q : PER α) :
    Included (inter p q) p := fun _ _ h => h.1
theorem inter_included_right {α : Type u} (p q : PER α) :
    Included (inter p q) q := fun _ _ h => h.2

def Respects {α : Type u} (p : PER α) (pred : α → Prop) : Prop :=
  ∀ {x y : α}, p.rel x y → (pred x ↔ pred y)

def restrict {α : Type u} (p : PER α) (pred : α → Prop)
    (h : p.Respects pred) : PER α :=
  { rel := fun x y => p.rel x y ∧ pred x
    symm := by
      intro x y hxy
      exact ⟨p.symm hxy.1, (h hxy.1).mp hxy.2⟩
    trans := by
      intro x y z h₁ h₂
      exact ⟨p.trans h₁.1 h₂.1, h₁.2⟩ }

theorem restrict_rel_iff {α : Type u} (p : PER α) (pred : α → Prop)
    (h : p.Respects pred) (x y : α) :
    (p.restrict pred h).rel x y ↔ p.rel x y ∧ pred x ∧ pred y := by
  constructor
  · intro hxy
    exact ⟨hxy.1, hxy.2, (h hxy.1).mp hxy.2⟩
  · intro hxy
    exact ⟨hxy.1, hxy.2.1⟩

theorem restrict_mem_iff {α : Type u} (p : PER α) (pred : α → Prop)
    (h : p.Respects pred) (x : α) :
    x ∈ p.restrict pred h ↔ x ∈ p ∧ pred x := Iff.rfl

theorem restrict_mem_sub {α : Type u} (p : PER α) (pred : α → Prop)
    (h : p.Respects pred) (x : α) (hx : x ∈ p.restrict pred h) : x ∈ p :=
  hx.1

theorem ext {α : Type u} {p q : PER α}
    (h : ∀ x y : α, p.rel x y ↔ q.rel x y) : p = q := by
  cases p with
  | mk r₁ _ _ =>
    cases q with
    | mk r₂ _ _ =>
      have hr : r₁ = r₂ := funext fun x => funext fun y => propext (h x y)
      subst hr
      rfl
theorem inter_idempotent {α : Type u} (p : PER α) : inter p p = p := by
  apply ext
  intro x y
  exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

def universal (α : Type u) : PER α :=
  { rel := fun _ _ => True, symm := fun _ => trivial, trans := fun _ _ => trivial }
def discrete (α : Type u) : PER α :=
  { rel := fun x y => x = y
    symm := fun h => h.symm
    trans := fun h₁ h₂ => h₁.trans h₂ }
def evenPER : PER Nat :=
  { rel := fun x y => x = y ∧ x % 2 = 0
    symm := by intro x y h; rcases h with ⟨rfl, hx⟩; exact ⟨rfl, hx⟩
    trans := by
      intro x y z h₁ h₂
      rcases h₁ with ⟨rfl, hx⟩
      rcases h₂ with ⟨he, _⟩
      exact ⟨he, hx⟩ }

theorem evenPER_member_iff (n : Nat) : n ∈ evenPER ↔ n % 2 = 0 := by
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨rfl, h⟩
theorem evenPER_witness : (2 : Nat) ∈ evenPER := by
  show (2 : Nat) = 2 ∧ 2 % 2 = 0
  decide
theorem evenPER_nonmember : ¬ (1 : Nat) ∈ evenPER := by
  show ¬ ((1 : Nat) = 1 ∧ 1 % 2 = 0)
  decide
theorem inter_witness : (2 : Nat) ∈ inter (universal Nat) evenPER :=
  ⟨trivial, evenPER_witness⟩
theorem universal_witness : (() : Unit) ∈ universal Unit := trivial
theorem discrete_witness : (true : Bool) ∈ discrete Bool := rfl
theorem evenPER_respects_mod : evenPER.Respects (fun n : Nat => n % 2 = 0) := by
  intro x y h
  rcases h with ⟨rfl, _⟩
  exact Iff.rfl
theorem evenRestrict_witness :
    (2 : Nat) ∈ restrict evenPER (fun n : Nat => n % 2 = 0) evenPER_respects_mod :=
  (restrict_mem_iff evenPER (fun n : Nat => n % 2 = 0) evenPER_respects_mod 2).mpr
    ⟨evenPER_witness, by decide⟩

end PER
end Compare.CTT
