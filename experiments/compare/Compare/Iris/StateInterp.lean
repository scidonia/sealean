import Compare.Iris.Language
import Compare.Shared.LowLevel
import Sealean.C.Source.SourceRun
import Sealean.Contracts.Footprint
import Sealean.Contracts.Assertion
import Sealean.Core.Mem
import Sealean.Core.Val
import Iris.ProofMode
import Iris.Algebra
import Iris.Algebra.IProp
import Iris.Algebra.Auth
import Iris.Algebra.LeibnizSet
import Iris.Algebra.HeapView
import Iris.Instances.IProp.Instance
import Iris.Instances.Lib.WSat
import Iris.Instances.Lib.LaterCredits
import Iris.Instances.Lib.FUpd
import Iris.Instances.Lib.GhostMap
import Iris.Std.HeapInstances
import Iris.Std.PartialMap
import Iris.ProgramLogic.Language
import Iris.ProgramLogic.WeakestPre

namespace Compare.Iris

open Sealean Sealean.C.Source Sealean.Contracts
open Compare
open _root_.Iris _root_.Iris.BI _root_.Iris.Std _root_.Iris.Std.PartialMap
  _root_.Auth _root_.FromMathlib

instance : Ord Loc where
  compare a b :=
    match compare a.block b.block with
    | .eq => compare a.off b.off
    | o => o

instance : Std.TransOrd Loc where
  eq_swap {a b} := by
    rcases a with ⟨ab, ao⟩
    rcases b with ⟨bb, bo⟩
    change
      (match compare ab bb with
        | .eq => compare ao bo
        | o => o) =
      (match compare bb ab with
        | .eq => compare bo ao
        | o => o).swap
    have hb : compare bb ab = (compare ab bb).swap :=
      Std.OrientedOrd.eq_swap (α := Nat) (a := bb) (b := ab)
    have ho : compare ao bo = (compare bo ao).swap :=
      Std.OrientedOrd.eq_swap (α := Nat) (a := ao) (b := bo)
    rw [hb]
    cases h : compare ab bb with
    | lt => simp
    | gt => simp
    | eq => simpa [h] using ho
  isLE_trans {a b c} hab hbc := by
    rcases a with ⟨ab, ao⟩
    rcases b with ⟨bb, bo⟩
    rcases c with ⟨cb, co⟩
    change
      (match compare ab bb with
        | .eq => compare ao bo
        | o => o).isLE at hab
    change
      (match compare bb cb with
        | .eq => compare bo co
        | o => o).isLE at hbc
    change
      (match compare ab cb with
        | .eq => compare ao co
        | o => o).isLE
    cases h1 : compare ab bb with
    | lt =>
      cases h2 : compare bb cb with
      | lt =>
        have hlt : compare ab cb = .lt :=
          Nat.compare_eq_lt.mpr
            (Nat.lt_trans (Nat.compare_eq_lt.mp h1) (Nat.compare_eq_lt.mp h2))
        rw [hlt]
        simp
      | eq =>
        have hlt : compare ab cb = .lt :=
          Nat.compare_eq_lt.mpr (by
            have h1' := Nat.compare_eq_lt.mp h1
            have h2' := Nat.compare_eq_eq.mp h2
            omega)
        rw [hlt]
        simp
      | gt => simp [h2] at hbc
    | eq =>
      cases h2 : compare bb cb with
      | lt =>
        have hlt : compare ab cb = .lt :=
          Nat.compare_eq_lt.mpr (by
            have h1' := Nat.compare_eq_eq.mp h1
            have h2' := Nat.compare_eq_lt.mp h2
            omega)
        rw [hlt]
        simp
      | eq =>
        have heq : compare ab cb = .eq :=
          Nat.compare_eq_eq.mpr (by
            have h1' := Nat.compare_eq_eq.mp h1
            have h2' := Nat.compare_eq_eq.mp h2
            omega)
        rw [heq]
        exact Std.TransOrd.isLE_trans (α := Nat)
          (by simpa [h1] using hab) (by simpa [h2] using hbc)
      | gt => simp [h2] at hbc
    | gt => simp [h1] at hab

instance : Std.LawfulEqOrd Loc where
  eq_of_compare {a b} h := by
    rcases a with ⟨ab, ao⟩
    rcases b with ⟨bb, bo⟩
    change
      (match compare ab bb with
        | .eq => compare ao bo
        | o => o) = .eq at h
    cases hb : compare ab bb with
    | lt => simp [hb] at h
    | gt => simp [hb] at h
    | eq =>
      have hab : ab = bb := Nat.compare_eq_eq.mp hb
      have hao : ao = bo := by
        simpa [hb] using h
      subst hab
      subst hao
      rfl

abbrev CellMapF := fun (V : Type _) => Std.ExtTreeMap Loc V compare

abbrev HeapMap := CellMapF MemVal

noncomputable def HeapGF : BundledGFunctors
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨constOF CoPsetDisjL⟩
  | 2 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 3 => ⟨AuthURF (constOF Credit)⟩
  | 4 => ⟨constOF (HeapView Loc (Agree (DiscreteO MemVal)) CellMapF)⟩
  | _ => ⟨constOF Unit⟩

instance : Iris.WsatGpreS HeapGF where
  inv := { τ := 0, transp := by unfold HeapGF; rfl }
  enabled := { τ := 1, transp := by unfold HeapGF; rfl }
  disabled := { τ := 2, transp := by unfold HeapGF; rfl }

instance : Iris.LcGpreS HeapGF where
  lc_elem := { τ := 3, transp := by unfold HeapGF; rfl }

instance : Iris.InvGpreS HeapGF where
  toWsatGpreS := inferInstance
  toLcGpreS := inferInstance

instance : Iris.GhostMapG HeapGF Loc MemVal CellMapF :=
  { elem := { τ := 4, transp := by unfold HeapGF; rfl } }

def CellContents (M : HeapMap) (m : Mem) : Prop :=
  ∀ l v, PartialMap.get? M l = some v → m.cell? l.block l.off = some v

def CellDomain (M : HeapMap) (fp : Footprint) : Prop :=
  fp.Closed ∧ ∀ l : Loc, l ∈ fp ↔ (PartialMap.get? M l).isSome

def CellInitialized (M : HeapMap) : Prop :=
  ∀ l v, PartialMap.get? M l = some v → v ≠ MemVal.undef

def BlockShapeAgree (snap σ : Mem) : Prop :=
  σ.next = snap.next ∧ ∀ b,
    match snap.block? b, σ.block? b with
    | none, none => True
    | some blk, some blk' =>
        blk.size = blk'.size ∧ ∀ o, blk.writable o = blk'.writable o
    | _, _ => False

def HeapShape (priv pub ext : Footprint) (snap σ : Mem) : Prop :=
  priv.Disjoint pub ∧ priv.Disjoint ext ∧ pub.Disjoint ext ∧
  BlockShapeAgree snap σ ∧
  (∀ b o, Loc.mk b o ∉ priv → Loc.mk b o ∉ pub → Loc.mk b o ∉ ext →
    σ.cell? b o = snap.cell? b o) ∧
  (∀ l ∈ pub, σ.cell? l.block l.off = snap.cell? l.block l.off)

abbrev HeapShape2 (priv pub : Footprint) (snap σ : Mem) : Prop :=
  HeapShape priv pub Footprint.empty snap σ

def CellInitializedOn (m : Mem) (fp : Footprint) : Prop :=
  ∀ l ∈ fp, ∃ v, m.cell? l.block l.off = some v ∧ v ≠ MemVal.undef

def CellInBounds (m : Mem) (fp : Footprint) : Prop :=
  ∀ l ∈ fp, ∃ blk, m.block? l.block = some blk ∧ l.off < blk.size

def CellWritable (m : Mem) (fp : Footprint) : Prop :=
  ∀ l ∈ fp, m.writable l.block l.off 1 = true

noncomputable def cellMapOf (m : Mem) (fp : Footprint) : HeapMap :=
  PartialMap.ofList
    (fp.locs.map (fun l : Loc => (l, (m.cell? l.block l.off).getD MemVal.undef)))

noncomputable def heapAuth (γ : GName) (M : HeapMap) : IProp HeapGF := γ ↪●MAP M

noncomputable def heapOwn (γ : GName) (M : HeapMap) : IProp HeapGF :=
  [∗map] l ↦ v ∈ M, γ ↪◯MAP[l] v

noncomputable def physInterp (γ : GName) (priv pub ext : Footprint)
    (snap σ : Mem) : IProp HeapGF :=
  iprop(∃ M : HeapMap, (γ ↪●MAP M) ∗
    ⌜CellContents M σ ∧ CellDomain M priv ∧ HeapShape priv pub ext snap σ⌝)

noncomputable abbrev physInterp2 (γ : GName) (priv pub : Footprint) (snap σ : Mem) : IProp HeapGF :=
  physInterp γ priv pub Footprint.empty snap σ

noncomputable def physStateI (γ : GName) (priv pub ext : Footprint) (snap : Mem) :
    Mem → Nat → List Empty → Nat → IProp HeapGF :=
  fun σ _ _ _ => physInterp γ priv pub ext snap σ

def StateIso {hlc : Iris.HasLC} (iG : Iris.IrisGS_gen hlc Expr HeapGF)
    (γ : GName) (priv pub : Footprint) (snap : Mem) : Prop :=
  ∀ (σ : Mem) (ns : Nat) (obs : List Empty) (nt : Nat),
    @Iris.stateInterp Mem Empty HeapGF
      (Iris.IrisGS_gen.toStateInterp (Expr := Expr) (Val := SourceResult) (self := iG))
      σ ns obs nt = physInterp2 γ priv pub snap σ

private theorem cellMapOf_nodupKeys (m : Mem) (fp : Footprint) (hclosed : fp.Closed) :
    NoDupKeys (fp.locs.map
      (fun l : Loc => (l, (m.cell? l.block l.off).getD MemVal.undef))) := by
  unfold NoDupKeys
  have hmap :
      (fp.locs.map
        (fun l : Loc => (l, (m.cell? l.block l.off).getD MemVal.undef))).map Prod.fst =
        fp.locs := by
    suffices ∀ L : List Loc,
        (L.map (fun l : Loc => (l, (m.cell? l.block l.off).getD MemVal.undef))).map
          Prod.fst = L from this fp.locs
    intro L
    induction L with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [hmap]
  exact hclosed

theorem cellMapOf_lookup_mem {m : Mem} {fp : Footprint} (hclosed : fp.Closed)
    {l : Loc} {v : MemVal} (hl : l ∈ fp) (hm : m.cell? l.block l.off = some v) :
    PartialMap.get? (cellMapOf m fp) l = some v := by
  unfold cellMapOf
  refine LawfulPartialMap.get?_ofList_some (M := CellMapF) (K := Loc) ?_
    (cellMapOf_nodupKeys m fp hclosed)
  refine List.mem_map.mpr ⟨l, hl, ?_⟩
  simp [hm]

theorem cellMapOf_lookup_none {m : Mem} {fp : Footprint} (hclosed : fp.Closed)
    {l : Loc} (hl : l ∉ fp) : PartialMap.get? (cellMapOf m fp) l = none := by
  unfold cellMapOf
  refine LawfulPartialMap.get?_ofList_none (M := CellMapF) (K := Loc) ?_
    (cellMapOf_nodupKeys m fp hclosed)
  rintro ⟨v, hv⟩
  obtain ⟨l', hl', hpair⟩ := List.mem_map.mp hv
  have h1 : l' = l := congrArg Prod.fst hpair
  subst h1
  exact hl hl'

theorem cellMapOf_domain {m : Mem} {fp : Footprint} (hclosed : fp.Closed)
    (hcell : ∀ l ∈ fp, ∃ v, m.cell? l.block l.off = some v) :
    CellContents (cellMapOf m fp) m ∧ CellDomain (cellMapOf m fp) fp := by
  constructor
  · intro l v hv
    unfold cellMapOf at hv
    have hmem : (l, v) ∈ fp.locs.map
        (fun l : Loc => (l, (m.cell? l.block l.off).getD MemVal.undef)) :=
      (LawfulFiniteMap.mem_ofList (M := CellMapF) (K := Loc)
        (cellMapOf_nodupKeys m fp hclosed)).mpr hv
    obtain ⟨l', hl', hpair⟩ := List.mem_map.mp hmem
    have hl_eq : l' = l := congrArg Prod.fst hpair
    have hv_eq : (m.cell? l'.block l'.off).getD MemVal.undef = v :=
      congrArg Prod.snd hpair
    subst hl_eq
    obtain ⟨w, hw⟩ := hcell l' hl'
    rw [hw] at hv_eq
    have hv_eq' : w = v := by simpa using hv_eq
    rw [hw, hv_eq']
  · constructor
    · exact hclosed
    · intro l
      constructor
      · intro hl
        obtain ⟨v, hv⟩ := hcell l hl
        rw [cellMapOf_lookup_mem hclosed hl hv]
        rfl
      · intro hsome
        by_cases hl : l ∈ fp
        · exact hl
        · rw [cellMapOf_lookup_none hclosed hl] at hsome
          simp at hsome

theorem heap_init {hlc : Iris.HasLC} [Iris.InvGS_gen hlc HeapGF]
    (m : Mem) (fp : Footprint) (hclosed : fp.Closed)
    (hcell : ∀ l ∈ fp, ∃ v, m.cell? l.block l.off = some v) :
    ⊢ |={⊤}=> ∃ (γ : GName) (M : HeapMap),
      heapAuth γ M ∗ heapOwn γ M ∗
        ⌜M = cellMapOf m fp ∧ CellContents M m ∧ CellDomain M fp⌝ := by
  have hd := cellMapOf_domain hclosed hcell
  imod (Iris.ghost_map_alloc (GF := HeapGF) (K := Loc) (V := MemVal)
    (H := CellMapF) (cellMapOf m fp)) with ⟨%γ, Hauth, Hown⟩
  iexists γ, cellMapOf m fp
  unfold heapAuth heapOwn
  iframe Hauth Hown
  ipureintro
  exact ⟨rfl, hd.1, hd.2⟩

theorem heapOwn_lookup_valid {γ : GName} {M : HeapMap} {l : Loc} {v : MemVal} :
    heapAuth γ M ∗ (γ ↪◯MAP[l] v) ⊢
      heapAuth γ M ∗ (γ ↪◯MAP[l] v) ∗ ⌜PartialMap.get? M l = some v⌝ := by
  unfold heapAuth at *
  iintro ⟨Hauth, Hfrag⟩
  ihave %Hget := Iris.ghost_map_lookup $$ Hauth Hfrag
  iframe Hauth Hfrag %Hget

theorem heapOwn_lookup_cell {γ : GName} {M : HeapMap} {m : Mem} {l : Loc}
    {v : MemVal} (hcont : CellContents M m) :
    heapAuth γ M ∗ (γ ↪◯MAP[l] v) ⊢
      heapAuth γ M ∗ (γ ↪◯MAP[l] v) ∗
        ⌜m.cell? l.block l.off = some v⌝ := by
  unfold heapAuth at *
  iintro ⟨Hauth, Hfrag⟩
  ihave %Hget := Iris.ghost_map_lookup $$ Hauth Hfrag
  have hcell : m.cell? l.block l.off = some v := hcont l v Hget
  iframe Hauth Hfrag
  ipureintro
  exact hcell

theorem heapOwn_exclusive {γ : GName} {l : Loc} {v w : MemVal} :
    ((γ ↪◯MAP[l] v) : IProp HeapGF) ∗ ((γ ↪◯MAP[l] w) : IProp HeapGF) ⊢ False := by
  have hcons := Iris.ghost_map_elem_valid_2 (GF := HeapGF) (K := Loc) (V := MemVal)
    (H := CellMapF) γ l (DFrac.own 1) (DFrac.own 1) v w
  have hnot : ¬ (✓ (DFrac.own 1 • DFrac.own 1)) := by
    intro hv
    have hlt := DFrac.valid_own_op hv
    have h1 : (1 : Qp).val = 1 := rfl
    grind
  have hfalse : ((✓ (DFrac.own 1 • DFrac.own 1) : IProp HeapGF)) ⊢ False :=
    (Iris.internalCmraValid_discrete (a := DFrac.own 1 • DFrac.own 1)).mp.trans
      (BI.pure_false hnot).1
  exact hcons.trans (BI.and_elim_left_trans hfalse)

theorem heapOwn_extract {γ : GName} {M : HeapMap} {l : Loc} {v : MemVal}
    (h : PartialMap.get? M l = some v) :
    heapOwn γ M ⊣⊢ (γ ↪◯MAP[l] v) ∗ heapOwn γ (PartialMap.delete M l) := by
  unfold heapOwn
  exact BigSepM.bigSepM_delete (Φ := fun k x => (γ ↪◯MAP[k] x : IProp HeapGF)) h

private theorem union_eq_partialUnion {M₁ M₂ : HeapMap} (hd : M₁ ##ₘ M₂) :
    M₁ ∪ M₂ = PartialMap.union M₁ M₂ := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro k
  change (M₁ ∪ M₂)[k]? = PartialMap.get? (PartialMap.merge (fun _ v _ => v) M₁ M₂) k
  rw [Std.ExtTreeMap.getElem?_union, LawfulPartialMap.get?_merge]
  have hget1 : PartialMap.get? M₁ k = M₁[k]? := rfl
  have hget2 : PartialMap.get? M₂ k = M₂[k]? := rfl
  rw [hget1, hget2]
  rcases h2 : M₂[k]? with _ | v2 <;> rcases h1 : M₁[k]? with _ | v1
  · rfl
  · rfl
  · rfl
  · exfalso
    apply hd k
    constructor
    · show (PartialMap.get? M₁ k).isSome = true
      rw [hget1, h1]
      rfl
    · show (PartialMap.get? M₂ k).isSome = true
      rw [hget2, h2]
      rfl

theorem heapOwn_union_iff {γ : GName} {M₁ M₂ : HeapMap} (hd : M₁ ##ₘ M₂) :
    heapOwn γ (M₁ ∪ M₂) ⊣⊢ heapOwn γ M₁ ∗ heapOwn γ M₂ := by
  unfold heapOwn
  rw [union_eq_partialUnion hd]
  exact BigSepM.bigSepM_union (Φ := fun k x => (γ ↪◯MAP[k] x : IProp HeapGF)) hd

theorem heapOwn_union_intro {γ : GName} {M₁ M₂ : HeapMap} (hd : M₁ ##ₘ M₂) :
    heapOwn γ M₁ ∗ heapOwn γ M₂ ⊢ heapOwn γ (M₁ ∪ M₂) := by
  unfold heapOwn
  rw [union_eq_partialUnion hd]
  exact (BigSepM.bigSepM_union (Φ := fun k x => (γ ↪◯MAP[k] x : IProp HeapGF)) hd).mpr

theorem heapOwn_update_at {γ : GName} {M : HeapMap} {l : Loc}
    {v w : MemVal} :
    heapAuth γ M ∗ (γ ↪◯MAP[l] v) ⊢
      |==> (heapAuth γ (PartialMap.insert M l w) ∗ (γ ↪◯MAP[l] w)) := by
  have hup := Iris.ghost_map_update (GF := HeapGF) (K := Loc) (V := MemVal)
    (H := CellMapF) (γ := γ) (m := M) (k := l) (v := v) w
  unfold heapAuth
  have h1 : (γ ↪●MAP M) ⊢ (γ ↪◯MAP[l] v) -∗
      |==> ((γ ↪●MAP PartialMap.insert M l w) ∗ (γ ↪◯MAP[l] w)) :=
    BI.wand_entails hup
  exact (BI.sep_mono_left h1).trans BI.wand_elim_left

private theorem partialUnion_eq_left_of_dom_eq {M M' : HeapMap}
    (hdom : PartialMap.dom M = PartialMap.dom M') :
    PartialMap.union M' M = M' := by
  apply LawfulPartialMap.equiv_iff_eq.mp
  intro k
  change PartialMap.get? (PartialMap.merge (fun _ v _ => v) M' M) k = PartialMap.get? M' k
  rw [LawfulPartialMap.get?_merge]
  have hk : (PartialMap.get? M' k).isSome = (PartialMap.get? M k).isSome := by
    simpa [PartialMap.dom] using (congrFun hdom k).symm
  cases hm' : PartialMap.get? M' k with
  | none =>
    have hm : PartialMap.get? M k = none := by
      cases hm : PartialMap.get? M k with
      | none => rfl
      | some v =>
        rw [hm, hm'] at hk
        simp at hk
    simp [hm]
  | some v' =>
    cases PartialMap.get? M k <;> rfl

theorem heapOwn_replace {γ : GName} {M M' : HeapMap}
    (hdom : PartialMap.dom M = PartialMap.dom M') :
    heapAuth γ M ∗ heapOwn γ M ⊢
      |==> (heapAuth γ M' ∗ heapOwn γ M') := by
  have hup := Iris.ghost_map_update_big (GF := HeapGF) (K := Loc) (V := MemVal)
    (H := CellMapF) (γ := γ) (m := M) M M' hdom
  have h1 : (γ ↪●MAP M) ⊢ ([∗map] k ↦ v ∈ M, γ ↪◯MAP[k] v) -∗
      |==> ((γ ↪●MAP (PartialMap.union M' M)) ∗
        ([∗map] k ↦ v ∈ M', γ ↪◯MAP[k] v)) :=
    BI.wand_entails hup
  have h2 : (γ ↪●MAP M) ∗ ([∗map] k ↦ v ∈ M, γ ↪◯MAP[k] v) ⊢
      |==> ((γ ↪●MAP (PartialMap.union M' M)) ∗
        ([∗map] k ↦ v ∈ M', γ ↪◯MAP[k] v)) :=
    (BI.sep_mono_left h1).trans BI.wand_elim_left
  have hunion : PartialMap.union M' M = M' := partialUnion_eq_left_of_dom_eq hdom
  have h3 := h2.trans (BIUpdate.mono (BIBase.Entails.of_eq (by rw [hunion])))
  show (γ ↪●MAP M) ∗ ([∗map] k ↦ v ∈ M, γ ↪◯MAP[k] v) ⊢
    |==> ((γ ↪●MAP M') ∗ ([∗map] k ↦ v ∈ M', γ ↪◯MAP[k] v))
  exact h3

private theorem BlockShapeAgree.symm {a b : Mem} (h : BlockShapeAgree a b) :
    BlockShapeAgree b a := by
  obtain ⟨hnext, hblk⟩ := h
  refine ⟨hnext.symm, ?_⟩
  intro blk
  have h' := hblk blk
  cases hb : b.block? blk with
  | none =>
    cases ha : a.block? blk with
    | none => trivial
    | some _ => simp [ha, hb] at h'
  | some bb =>
    cases ha : a.block? blk with
    | none => simp [ha, hb] at h'
    | some ba =>
      simp only [ha, hb] at h' ⊢
      exact ⟨h'.1.symm, fun o => (h'.2 o).symm⟩

private theorem BlockShapeAgree.trans {a b c : Mem}
    (h1 : BlockShapeAgree a b) (h2 : BlockShapeAgree b c) :
    BlockShapeAgree a c := by
  obtain ⟨hn1, hb1⟩ := h1
  obtain ⟨hn2, hb2⟩ := h2
  refine ⟨hn2.trans hn1, ?_⟩
  intro blk
  have h1' := hb1 blk
  have h2' := hb2 blk
  cases ha : a.block? blk with
  | none =>
    cases hb : b.block? blk with
    | none =>
      cases hc : c.block? blk with
      | none => trivial
      | some _ => simp [hb, hc] at h2'
    | some _ => simp [ha, hb] at h1'
  | some ba =>
    cases hb : b.block? blk with
    | none => simp [ha, hb] at h1'
    | some bb =>
      cases hc : c.block? blk with
      | none => simp [hb, hc] at h2'
      | some bc =>
        simp only [ha, hb] at h1'
        simp only [hb, hc] at h2'
        exact ⟨h1'.1.trans h2'.1, fun o => (h1'.2 o).trans (h2'.2 o)⟩

theorem physInterp2_own_agrees {γ : GName} {priv pub : Footprint} {snap σ sMem : Mem}
    {M : HeapMap} (hshape : HeapShape2 priv pub snap sMem)
    (hdom : CellDomain M priv) (hcont : CellContents M sMem) :
    physInterp2 γ priv pub snap σ ∗ heapOwn γ M ⊢
      physInterp2 γ priv pub snap σ ∗ heapOwn γ M ∗
        ⌜HeapAgreesOutside sMem σ Footprint.empty⌝ := by
  iintro ⟨Hphys, Hown⟩
  iunfold physInterp2 at Hphys
  iunfold physInterp at Hphys
  iunfold heapOwn at Hown
  icases Hphys with ⟨%Ma, Hauth_a, %hfacts_a⟩
  have hcont_a := hfacts_a.1
  have hshape_a := hfacts_a.2.2
  ihave %hsub := Iris.ghost_map_lookup_big (GF := HeapGF) (K := Loc)
    (V := MemVal) (H := CellMapF) (γ := γ) (dq := DFrac.own 1)
    (m := Ma) (dq' := DFrac.own 1) (m0 := M) $$ Hauth_a Hown
  have hcells : ∀ b o, sMem.cell? b o = σ.cell? b o := by
    intro b o
    let l : Loc := ⟨b, o⟩
    by_cases hpriv : l ∈ priv
    · have hsome : (PartialMap.get? M l).isSome = true := (hdom.2 l).mp hpriv
      cases hv : PartialMap.get? M l with
      | none => simp [hv] at hsome
      | some v =>
        have hMa : PartialMap.get? Ma l = some v := hsub l v hv
        have hσ : σ.cell? b o = some v := by
          have := hcont_a l v hMa
          simpa [l] using this
        have hs : sMem.cell? b o = some v := by
          have := hcont l v hv
          simpa [l] using this
        exact hs.trans hσ.symm
    · by_cases hpub : l ∈ pub
      · have hs := hshape.2.2.2.2.2 l hpub
        have hσ := hshape_a.2.2.2.2.2 l hpub
        have hs' : sMem.cell? b o = snap.cell? b o := by simpa [l] using hs
        have hσ' : σ.cell? b o = snap.cell? b o := by simpa [l] using hσ
        exact hs'.trans hσ'.symm
      · have hs := hshape.2.2.2.2.1 b o hpriv hpub
          (Footprint.mem_empty (Loc.mk b o))
        have hσ := hshape_a.2.2.2.2.1 b o hpriv hpub
          (Footprint.mem_empty (Loc.mk b o))
        exact hs.trans hσ.symm
  have hbsa : BlockShapeAgree sMem σ :=
    (hshape.2.2.2.1).symm.trans hshape_a.2.2.2.1
  have hagree : HeapAgreesOutside sMem σ Footprint.empty :=
    ⟨fun b o _ => hcells b o, hbsa.1, hbsa.2⟩
  iunfold physInterp2
  iunfold physInterp
  iunfold heapOwn
  iframe Hown %hagree
  iexists Ma
  iframe Hauth_a %hfacts_a

theorem final_agreement {priv pub ext : Footprint} {snap σ : Mem} {M : HeapMap}
    (hshape : HeapShape priv pub ext snap σ) (hcont : CellContents M σ)
    (hdom : CellDomain M priv) :
    Compare.WithinFootprint snap σ (priv.union ext) ∧
      (∀ l ∈ pub, σ.cell? l.block l.off = snap.cell? l.block l.off) ∧
      σ.next = snap.next ∧
      (∀ l v, PartialMap.get? M l = some v →
        σ.cell? l.block l.off = some v ∧ l ∈ priv) := by
  obtain ⟨hdisj_priv_pub, hdisj_priv_ext, hdisj_pub_ext, hbsa, hout, hpub⟩ := hshape
  have hnext : σ.next = snap.next := hbsa.1
  have hblock := hbsa.2
  have hcell_eq : ∀ b o, Loc.mk b o ∉ priv.union ext →
      snap.cell? b o = σ.cell? b o := by
    intro b o hnot
    have hnp : Loc.mk b o ∉ priv := by
      intro hp
      exact hnot ((Footprint.mem_union priv ext (Loc.mk b o)).mpr (Or.inl hp))
    have hne : Loc.mk b o ∉ ext := by
      intro he
      exact hnot ((Footprint.mem_union priv ext (Loc.mk b o)).mpr (Or.inr he))
    by_cases hp : Loc.mk b o ∈ pub
    · exact (hpub (Loc.mk b o) hp).symm
    · exact (hout b o hnp hp hne).symm
  have hwfp : Compare.WithinFootprint snap σ (priv.union ext) := by
    refine ⟨?_, ?_⟩
    · refine ⟨?_, hnext, hblock⟩
      intro b o hnot
      exact hcell_eq b o hnot
    · intro b o hne
      by_cases h : Loc.mk b o ∈ priv.union ext
      · exact h
      · exact absurd (hcell_eq b o h) hne
  have hcont_priv : ∀ l v, PartialMap.get? M l = some v →
      σ.cell? l.block l.off = some v ∧ l ∈ priv := by
    intro l v hv
    refine ⟨hcont l v hv, ?_⟩
    apply (hdom.2 l).mpr
    show (PartialMap.get? M l).isSome = true
    rw [hv]
    rfl
  exact ⟨hwfp, hpub, hnext, hcont_priv⟩

def AgreesOn (m m' : Mem) (fp : Footprint) : Prop :=
  m.next = m'.next ∧ BlockShapeAgree m m' ∧
    ∀ l ∈ fp, m.cell? l.block l.off = m'.cell? l.block l.off

def ExprReads (env : Env) (m : Mem) (e : SExpr) (R : Footprint) : Prop :=
  ∀ m' : Mem, AgreesOn m m' R → evalExpr env m' e = evalExpr env m e

def AddrReads (env : Env) (m : Mem) (lv : SLValue) (R : Footprint) : Prop :=
  ∀ m' : Mem, AgreesOn m m' R → evalAddr env m' lv = evalAddr env m lv

def CondReads (env : Env) (m : Mem) (c : SExpr) (R : Footprint) : Prop :=
  ∀ m' : Mem, AgreesOn m m' R → evalCond env m' c = evalCond env m c

def ArgsReads (env : Env) (m : Mem) (args : List SExpr) (ts : List STy)
    (R : Footprint) : Prop :=
  ∀ m' : Mem, AgreesOn m m' R → evalArgs env m' args ts = evalArgs env m args ts

def StoreWrite (env : Env) (m m' : Mem) (lv : SLValue) (src : STy) (v : Val)
    (R W : Footprint) : Prop :=
  storeLValue env m lv src v = .ok m' ∧
  (∃ (b : Block) (o : Offset) (c : Chunk) (v' : Val),
    evalAddr env m lv = .ok (b, o) ∧ Chunk.ofTy? lv.ty.target = some c ∧
    castVal src lv.ty v = .ok v' ∧ m.store c b o v' = .ok m' ∧
    W = Footprint.range b o c.size) ∧
  (∀ m'', AgreesOn m m'' R →
    ∃ m''', storeLValue env m'' lv src v = .ok m''' ∧
      AgreesOn m' m''' W ∧
      (∀ l ∈ W, m'''.cell? l.block l.off = m'.cell? l.block l.off) ∧
      (∀ l, l ∉ W → m'''.cell? l.block l.off = m''.cell? l.block l.off))

def OutcomeTransport (s : SState) (o : SOutcome) (m : Mem) (o' : SOutcome)
    (W : Footprint) : Prop :=
  match o, o' with
  | .step a, .step b =>
      b.env = a.env ∧ b.prog = a.prog ∧ b.retTy = a.retTy ∧
      b.stmt = a.stmt ∧ b.k = a.k ∧ b.mem.next = a.mem.next ∧
      BlockShapeAgree a.mem b.mem ∧
      (∀ l : Loc, l ∉ W → a.mem.cell? l.block l.off = s.mem.cell? l.block l.off) ∧
      (∀ l : Loc, l ∉ W → b.mem.cell? l.block l.off = m.cell? l.block l.off) ∧
      (∀ l : Loc, l ∈ W → b.mem.cell? l.block l.off = a.mem.cell? l.block l.off)
  | .ret v _, .ret v' _ => v' = v
  | .fault f, .fault f' => f' = f
  | _, _ => False

structure StepAccess (s : SState) (o : SOutcome) where
  reads : Footprint
  writes : Footprint
  step : SStep s o
  read_step : ∀ m : Mem, AgreesOn s.mem m (reads.union writes) →
    ∃ o' : SOutcome, SStep { s with mem := m } o' ∧
      OutcomeTransport s o m o' writes

def FramedOn (P : Mem → Prop) (F : Footprint) : Prop :=
  ∀ m m', (∀ l ∈ F, m.cell? l.block l.off = m'.cell? l.block l.off) →
    m.next = m'.next → BlockShapeAgree m m' → (P m ↔ P m')

theorem third_resource_preserved {priv pub : Footprint} {snap σ : Mem}
    (hshape : HeapShape2 priv pub snap σ) {F : Footprint} {P : Mem → Prop}
    (hF : F.Disjoint priv) (hFpub : F.Disjoint pub) (hP : FramedOn P F) :
    P snap → P σ := by
  intro hPsnap
  obtain ⟨_, _, _, hbsa, hout, _⟩ := hshape
  have hcells : ∀ l ∈ F, snap.cell? l.block l.off = σ.cell? l.block l.off := by
    intro l hl
    have hnp : l ∉ priv := hF l hl
    have hnpub : l ∉ pub := hFpub l hl
    have hne : l ∉ Footprint.empty := Footprint.mem_empty l
    exact (hout l.block l.off hnp hnpub hne).symm
  exact (hP snap σ hcells hbsa.1.symm hbsa).mp hPsnap

theorem third_resource_preserved_pair {priv₁ pub₁ priv₂ pub₂ : Footprint}
    {snap₁ σ₁ snap₂ σ₂ : Mem} {F : Footprint} {P₁ P₂ : Mem → Prop}
    (hshape₁ : HeapShape2 priv₁ pub₁ snap₁ σ₁)
    (hshape₂ : HeapShape2 priv₂ pub₂ snap₂ σ₂)
    (hF₁ : F.Disjoint priv₁) (hF₁pub : F.Disjoint pub₁)
    (hF₂ : F.Disjoint priv₂) (hF₂pub : F.Disjoint pub₂)
    (hP₁ : FramedOn P₁ F) (hP₂ : FramedOn P₂ F) :
    (P₁ snap₁ ∧ P₂ snap₂) → (P₁ σ₁ ∧ P₂ σ₂) := by
  intro hp
  exact ⟨third_resource_preserved hshape₁ hF₁ hF₁pub hP₁ hp.1,
    third_resource_preserved hshape₂ hF₂ hF₂pub hP₂ hp.2⟩

theorem StepAccess.erase {s : SState} {o : SOutcome} (h : StepAccess s o) :
    SStep s o := h.step

end Compare.Iris
