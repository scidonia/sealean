/-
The source-independent authorization policy for `newuidmap`.

`newuidmap` authorizes a mapping request when the caller owns delegation rows
covering every uid outside the target interval, or when the request is the
singleton self-map. This module states that policy over `Nat` interval
endpoints, relates it to the C `struct map_range` view, and decides it from
interval endpoints without enumerating uids.
-/

import Init.Omega
import Init.Data.List.Lemmas
import Init.Data.Nat.Lemmas

namespace Sealean.Newuidmap

structure Principal where
  uid : Nat
  name : String
  deriving DecidableEq, Repr

structure Delegation where
  owner : Principal
  start : Nat
  count : Nat
  deriving DecidableEq, Repr

structure MapRange where
  inside : Nat
  outside : Nat
  count : Nat
  deriving DecidableEq, Repr

structure CMapRange where
  upper : Nat
  lower : Nat
  count : Nat
  deriving DecidableEq, Repr

def MapRange.toC (m : MapRange) : CMapRange := ⟨m.inside, m.outside, m.count⟩

def MapRange.ofC (r : CMapRange) : MapRange := ⟨r.upper, r.lower, r.count⟩

def InRange (start count u : Nat) : Prop := start ≤ u ∧ u - start < count
attribute [reducible] InRange

def MapRange.Mem (m : MapRange) (u : Nat) : Prop := InRange m.outside m.count u
attribute [reducible] MapRange.Mem

theorem mem_iff_sub {start count u : Nat} (h : start ≤ u) :
    (start ≤ u ∧ u < start + count) ↔ u - start < count := by
  constructor
  · rintro ⟨-, hlt⟩
    omega
  · intro hlt
    exact ⟨h, by omega⟩

theorem InRange.iff_add {start count u : Nat} (h : start ≤ u) :
    InRange start count u ↔ u < start + count := by
  unfold InRange
  constructor
  · rintro ⟨-, hlt⟩
    omega
  · intro hlt
    exact ⟨h, by omega⟩

theorem InRange.pos {start count u : Nat} (h : InRange start count u) : 0 < count := by
  obtain ⟨-, hlt⟩ := h
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) hlt

theorem InRange.start_mem {start count : Nat} (hc : 0 < count) :
    InRange start count start := by
  exact ⟨by omega, by simpa using hc⟩

theorem InRange.not_end (start count : Nat) : ¬ InRange start count (start + count) := by
  intro h
  obtain ⟨-, hlt⟩ := h
  rw [Nat.add_sub_cancel_left] at hlt
  exact Nat.lt_irrefl count hlt

theorem MapRange.mem_toC {m : MapRange} {u : Nat} (h : m.toC.lower ≤ u) :
    m.Mem u ↔ u < m.toC.lower + m.toC.count := by
  unfold MapRange.Mem InRange
  have hlower : m.toC.lower = m.outside := rfl
  have hcount : m.toC.count = m.count := rfl
  rw [hlower, hcount]
  have h' : m.outside ≤ u := h
  constructor
  · rintro ⟨-, hlt⟩
    omega
  · intro hlt
    exact ⟨h', by omega⟩

structure IdentitySnapshot where
  uid : Nat
  names : List String
  deriving DecidableEq, Repr

def OwnerResolves (snap : IdentitySnapshot) (d : Delegation) : Prop :=
  d.owner.uid = snap.uid ∧ d.owner.name ∈ snap.names
attribute [reducible] OwnerResolves

theorem ownerResolves_uid {snap : IdentitySnapshot} {d : Delegation}
    (h : OwnerResolves snap d) : d.owner.uid = snap.uid := h.1

theorem ownerResolves_name {snap : IdentitySnapshot} {d : Delegation}
    (h : OwnerResolves snap d) : d.owner.name ∈ snap.names := h.2

theorem not_ownerResolves_of_uid_ne {snap : IdentitySnapshot} {d : Delegation}
    (h : d.owner.uid ≠ snap.uid) : ¬ OwnerResolves snap d := fun hr => h hr.1

theorem not_ownerResolves_of_name_not_mem {snap : IdentitySnapshot} {d : Delegation}
    (h : d.owner.name ∉ snap.names) : ¬ OwnerResolves snap d := fun hr => h hr.2

def Covers (ds : List Delegation) (snap : IdentitySnapshot) (m : MapRange) : Prop :=
  ∀ u, m.Mem u → ∃ d ∈ ds, OwnerResolves snap d ∧ InRange d.start d.count u

theorem Covers.owner_uid {ds : List Delegation} {snap : IdentitySnapshot}
    {m : MapRange} (h : Covers ds snap m) {u : Nat} (hu : m.Mem u) :
    ∃ d ∈ ds, d.owner.uid = snap.uid ∧ InRange d.start d.count u := by
  obtain ⟨d, hd, hres, hin⟩ := h u hu
  exact ⟨d, hd, ownerResolves_uid hres, hin⟩

theorem Covers.mono {ds ds' : List Delegation} {snap : IdentitySnapshot}
    {m : MapRange} (hsub : ∀ d, d ∈ ds → d ∈ ds') (h : Covers ds snap m) :
    Covers ds' snap m := by
  intro u hu
  obtain ⟨d, hd, hres, hin⟩ := h u hu
  exact ⟨d, hsub d hd, hres, hin⟩

theorem not_covers_nil {snap : IdentitySnapshot} {m : MapRange} (hpos : 0 < m.count) :
    ¬ Covers [] snap m := by
  intro hcov
  obtain ⟨d, hd, _⟩ := hcov m.outside (InRange.start_mem hpos)
  simp at hd

def Authorized (ds : List Delegation) (snap : IdentitySnapshot) (m : MapRange) : Prop :=
  0 < m.count ∧ (Covers ds snap m ∨ (m.count = 1 ∧ m.outside = snap.uid))

theorem Authorized.count_pos {ds : List Delegation} {snap : IdentitySnapshot}
    {m : MapRange} (h : Authorized ds snap m) : 0 < m.count := h.1

theorem Authorized.of_covers {ds : List Delegation} {snap : IdentitySnapshot}
    {m : MapRange} (hpos : 0 < m.count) (h : Covers ds snap m) :
    Authorized ds snap m := ⟨hpos, Or.inl h⟩

theorem Authorized.selfMap {ds : List Delegation} {snap : IdentitySnapshot}
    {m : MapRange} (hcount : m.count = 1) (houtside : m.outside = snap.uid) :
    Authorized ds snap m := ⟨by omega, Or.inr ⟨hcount, houtside⟩⟩

def u64Max : Nat := 2 ^ 64 - 1

def EndpointRepresentable (start count : Nat) : Prop := start + count ≤ 2 ^ 64
attribute [reducible] EndpointRepresentable

def addULong (a b : Nat) : Nat := (a + b) % 2 ^ 64

def lastUid (start count : Nat) : Nat := start + count - 1

theorem lastUid_le_u64Max {start count : Nat} (h : EndpointRepresentable start count) :
    lastUid start count ≤ u64Max := by
  have h' : start + count ≤ 2 ^ 64 := h
  unfold lastUid u64Max
  omega

theorem lastUid_lt_two_pow {start count : Nat} (h : EndpointRepresentable start count) :
    lastUid start count < 2 ^ 64 := by
  have h' : start + count ≤ 2 ^ 64 := h
  have h2 : 0 < 2 ^ 64 := by decide
  unfold lastUid
  omega

theorem lastUid_mod64 {start count : Nat} (h : EndpointRepresentable start count) :
    lastUid start count % 2 ^ 64 = lastUid start count :=
  Nat.mod_eq_of_lt (lastUid_lt_two_pow h)

theorem lastUid_succ {start count : Nat} (hc : 0 < count) :
    lastUid start count + 1 = start + count := by
  unfold lastUid
  omega

def coversPoint (snap : IdentitySnapshot) (d : Delegation) (u : Nat) : Bool :=
  decide (OwnerResolves snap d ∧ InRange d.start d.count u)

def pointCovered (ds : List Delegation) (snap : IdentitySnapshot) (u : Nat) : Bool :=
  ds.any (fun d => coversPoint snap d u)

def inTarget (m : MapRange) (e : Nat) : Bool :=
  decide (m.outside ≤ e ∧ e < m.outside + m.count)

def candidates (ds : List Delegation) (m : MapRange) : List Nat :=
  (m.outside :: ds.map (fun d => d.start + d.count)).filter (inTarget m)

def coversDecision (ds : List Delegation) (snap : IdentitySnapshot) (m : MapRange) : Bool :=
  (candidates ds m).all (pointCovered ds snap)

theorem pointCovered_iff {ds : List Delegation} {snap : IdentitySnapshot} {u : Nat} :
    pointCovered ds snap u = true ↔
      ∃ d ∈ ds, OwnerResolves snap d ∧ InRange d.start d.count u := by
  simp only [pointCovered, coversPoint, List.any_eq_true, decide_eq_true_iff]

theorem mem_candidates_iff {ds : List Delegation} {m : MapRange} {e : Nat} :
    e ∈ candidates ds m ↔
      (e = m.outside ∨ ∃ d ∈ ds, d.start + d.count = e) ∧
        m.outside ≤ e ∧ e < m.outside + m.count := by
  simp only [candidates, inTarget, List.mem_filter, List.mem_cons, List.mem_map,
    decide_eq_true_iff]

theorem length_candidates_le (ds : List Delegation) (m : MapRange) :
    (candidates ds m).length ≤ ds.length + 1 := by
  unfold candidates
  have h := List.length_filter_le (inTarget m)
    (m.outside :: ds.map (fun d => d.start + d.count))
  simpa using h

theorem coversDecision_sound {ds : List Delegation} {snap : IdentitySnapshot}
    {m : MapRange} (h : coversDecision ds snap m = true) : Covers ds snap m := by
  have hall : ∀ e ∈ candidates ds m, pointCovered ds snap e = true :=
    List.all_eq_true.mp (by simpa [coversDecision] using h)
  have key : ∀ n, ∀ j, j < n → j < m.count →
      pointCovered ds snap (m.outside + j) = true := by
    intro n
    induction n with
    | zero =>
      intro j hj
      exact absurd hj (Nat.not_lt_zero j)
    | succ n ih =>
      intro j hj hjc
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
      · exact ih j hlt hjc
      · rw [heq] at hjc ⊢
        rcases n with _ | k
        · have hmem : m.outside ∈ candidates ds m := by
            rw [mem_candidates_iff]
            exact ⟨Or.inl rfl, by omega, by omega⟩
          simpa using hall m.outside hmem
        · have hpred : pointCovered ds snap (m.outside + k) = true :=
            ih k (Nat.lt_succ_self k) (by omega)
          obtain ⟨d, hdmem, hres, hin⟩ := pointCovered_iff.mp hpred
          have hpcu : pointCovered ds snap ((m.outside + k) + 1) = true := by
            by_cases hcov : InRange d.start d.count ((m.outside + k) + 1)
            · exact pointCovered_iff.mpr ⟨d, hdmem, hres, hcov⟩
            · have hle1 : d.start ≤ m.outside + k := hin.1
              have hlt1 : (m.outside + k) - d.start < d.count := hin.2
              have hle2 : d.start ≤ (m.outside + k) + 1 := by omega
              have hnlt : ¬ (((m.outside + k) + 1) - d.start < d.count) :=
                fun hlt2 => hcov ⟨hle2, hlt2⟩
              have hge : d.count ≤ ((m.outside + k) + 1) - d.start := by omega
              have hsub : ((m.outside + k) + 1) - d.start =
                  ((m.outside + k) - d.start) + 1 := by omega
              have heq' : d.start + d.count = (m.outside + k) + 1 := by omega
              have hmem : (m.outside + k) + 1 ∈ candidates ds m := by
                rw [mem_candidates_iff]
                exact ⟨Or.inr ⟨d, hdmem, heq'⟩, by omega, by omega⟩
              exact hall _ hmem
          simpa [Nat.add_assoc] using hpcu
  intro u hu
  have hk : u - m.outside < m.count := hu.2
  have hpc : pointCovered ds snap u = true := by
    have h' := key m.count (u - m.outside) hk hk
    rwa [Nat.add_sub_of_le hu.1] at h'
  exact pointCovered_iff.mp hpc

theorem coversDecision_complete {ds : List Delegation} {snap : IdentitySnapshot}
    {m : MapRange} (h : Covers ds snap m) : coversDecision ds snap m = true := by
  rw [coversDecision, List.all_eq_true]
  intro e he
  obtain ⟨-, hge, hlt⟩ := mem_candidates_iff.mp he
  have hmem : m.Mem e := ⟨hge, by omega⟩
  obtain ⟨d, hdmem, hres, hin⟩ := h e hmem
  exact pointCovered_iff.mpr ⟨d, hdmem, hres, hin⟩

theorem coversDecision_iff {ds : List Delegation} {snap : IdentitySnapshot}
    {m : MapRange} :
    coversDecision ds snap m = true ↔ Covers ds snap m :=
  ⟨coversDecision_sound, coversDecision_complete⟩

def selfMap (snap : IdentitySnapshot) (m : MapRange) : Prop :=
  m.count = 1 ∧ m.outside = snap.uid
attribute [reducible] selfMap

def authorizedDecision (ds : List Delegation) (snap : IdentitySnapshot) (m : MapRange) : Bool :=
  decide (0 < m.count) &&
    (coversDecision ds snap m || decide (selfMap snap m))

theorem authorizedDecision_sound {ds : List Delegation} {snap : IdentitySnapshot}
    {m : MapRange} (h : authorizedDecision ds snap m = true) : Authorized ds snap m := by
  have h' := h
  unfold authorizedDecision at h'
  rw [Bool.and_eq_true] at h'
  obtain ⟨hpos, hrest⟩ := h'
  rw [Bool.or_eq_true] at hrest
  refine ⟨of_decide_eq_true hpos, ?_⟩
  rcases hrest with hc | hs
  · exact Or.inl (coversDecision_sound hc)
  · exact Or.inr (of_decide_eq_true hs)

theorem authorizedDecision_complete {ds : List Delegation} {snap : IdentitySnapshot}
    {m : MapRange} (h : Authorized ds snap m) : authorizedDecision ds snap m = true := by
  obtain ⟨hpos, hcov | hself⟩ := h
  · unfold authorizedDecision
    have hp : decide (0 < m.count) = true := decide_eq_true_iff.mpr hpos
    have hc : coversDecision ds snap m = true := coversDecision_complete hcov
    simp [hp, hc]
  · obtain ⟨hcount, houtside⟩ := hself
    unfold authorizedDecision
    have hp : decide (0 < m.count) = true := by
      rw [decide_eq_true_iff]
      omega
    have hs : decide (selfMap snap m) = true := by
      rw [decide_eq_true_iff]
      exact ⟨hcount, houtside⟩
    simp [hp, hs]

theorem authorizedDecision_iff {ds : List Delegation} {snap : IdentitySnapshot}
    {m : MapRange} :
    authorizedDecision ds snap m = true ↔ Authorized ds snap m :=
  ⟨authorizedDecision_sound, authorizedDecision_complete⟩

theorem authorizedDecision_rejects_zero {ds : List Delegation} {snap : IdentitySnapshot}
    {m : MapRange} (h : m.count = 0) : authorizedDecision ds snap m = false := by
  unfold authorizedDecision
  have hp : decide (0 < m.count) = false := by
    rw [decide_eq_false_iff_not]
    omega
  simp [hp]

theorem authorizedDecision_rejects_uncovered {ds : List Delegation}
    {snap : IdentitySnapshot} {m : MapRange} (hpos : 0 < m.count)
    (hcov : coversDecision ds snap m = false) (hself : ¬ selfMap snap m) :
    authorizedDecision ds snap m = false := by
  unfold authorizedDecision
  have hp : decide (0 < m.count) = true := decide_eq_true_iff.mpr hpos
  have hs : decide (selfMap snap m) = false := by
    rw [decide_eq_false_iff_not]
    exact hself
  simp [hp, hcov, hs]

def alice : IdentitySnapshot := { uid := 1000, names := ["alice"] }

def aliceRow (start count : Nat) : Delegation :=
  { owner := { uid := 1000, name := "alice" }, start, count }

def adjacentMap : MapRange := { inside := 0, outside := 100, count := 2 }

def adjacentRows : List Delegation := [aliceRow 100 1, aliceRow 101 1]

example : coversDecision adjacentRows alice adjacentMap = true := by decide

example : Covers adjacentRows alice adjacentMap :=
  coversDecision_sound (by decide)

def threeRowMap : MapRange := { inside := 0, outside := 200, count := 3 }

def threeRowRows : List Delegation :=
  [aliceRow 200 1, aliceRow 201 1, aliceRow 202 1]

example : coversDecision threeRowRows alice threeRowMap = true := by decide

example : Authorized threeRowRows alice threeRowMap :=
  authorizedDecision_sound (by decide)

def gappedMap : MapRange := { inside := 0, outside := 300, count := 3 }

def gappedRows : List Delegation := [aliceRow 300 1, aliceRow 302 1]

example : gappedMap.Mem 301 := by decide

example : pointCovered gappedRows alice 301 = false := by decide

example : ¬ ∃ d ∈ gappedRows, OwnerResolves alice d ∧ InRange d.start d.count 301 := by
  intro h
  have hp : pointCovered gappedRows alice 301 = true := pointCovered_iff.mpr h
  have hf : pointCovered gappedRows alice 301 = false := by decide
  rw [hf] at hp
  exact Bool.noConfusion hp

example : coversDecision gappedRows alice gappedMap = false := by decide

example : ¬ Covers gappedRows alice gappedMap := by
  intro h
  have hd : coversDecision gappedRows alice gappedMap = true :=
    coversDecision_complete h
  have hf : coversDecision gappedRows alice gappedMap = false := by decide
  rw [hf] at hd
  exact Bool.noConfusion hd

def selfMapRange : MapRange := { inside := 1000, outside := 1000, count := 1 }

example : authorizedDecision [] alice selfMapRange = true := by decide

example : Authorized [] alice selfMapRange :=
  authorizedDecision_sound (by decide)

example : ¬ Covers [] alice selfMapRange :=
  not_covers_nil (m := selfMapRange) (snap := alice) (by decide)

def bob : IdentitySnapshot := { uid := 1001, names := ["bob"] }

def bobRow (start count : Nat) : Delegation :=
  { owner := { uid := 1001, name := "bob" }, start, count }

example : coversDecision [bobRow 100 2] alice adjacentMap = false := by decide

example : ¬ Covers [bobRow 100 2] alice adjacentMap := by
  intro h
  have hd : coversDecision [bobRow 100 2] alice adjacentMap = true :=
    coversDecision_complete h
  have hf : coversDecision [bobRow 100 2] alice adjacentMap = false := by decide
  rw [hf] at hd
  exact Bool.noConfusion hd

def impostorRow : Delegation :=
  { owner := { uid := 1000, name := "mallory" }, start := 100, count := 2 }

example : ¬ OwnerResolves alice impostorRow := by decide

example : coversDecision [impostorRow] alice adjacentMap = false := by decide

def zeroMapRange : MapRange := { inside := 0, outside := 100, count := 0 }

example : authorizedDecision [aliceRow 100 1] alice zeroMapRange = false :=
  authorizedDecision_rejects_zero (m := zeroMapRange) (snap := alice)
    (ds := [aliceRow 100 1]) (by decide)

def nearMax : Nat := 2 ^ 64 - 1

example : EndpointRepresentable nearMax 1 := by decide

example : ¬ EndpointRepresentable (2 ^ 64) 1 := by decide

example : addULong nearMax 1 = 0 := by decide

example : lastUid nearMax 1 = nearMax := by decide

end Sealean.Newuidmap
