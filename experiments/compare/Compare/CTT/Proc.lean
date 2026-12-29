import Compare.CTT.PER
import Compare.Shared.Statements
import Compare.Shared.LowLevel
import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun
import Sealean.Contracts.Footprint
import Sealean.External.Compose

namespace Compare.CTT
open Compare Sealean Sealean.C.Source Sealean.Contracts Sealean.External
universe u v

structure Procedure where
  prog : Program
  entry : String

namespace Procedure

def Run (P : Procedure) (args : List Val) (m : Mem) (r : SourceResult) : Prop :=
  Compare.Run P.prog P.entry args m r

theorem run_deterministic {P : Procedure} {args : List Val} {m : Mem}
    {r t : SourceResult} (hr : P.Run args m r) (ht : P.Run args m t) : r = t := by
  obtain ⟨⟨f, hf, hhal⟩, _⟩ := hr
  obtain ⟨⟨g, hg, hhalt⟩, _⟩ := ht
  have hfg : f = g := Option.some.inj (hf.symm.trans hg)
  subst g
  have heq := SHaltsTo_deterministic hhal hhalt
  injection heq with hv hm
  cases r
  cases t
  dsimp only at hv hm
  cases hv
  cases hm
  rfl

def Verified (P : Procedure) (c : SequentialContract) : Prop :=
  Compare.Verified P.prog P.entry c

theorem verified_single_thread {P : Procedure} {c : SequentialContract}
    (h : P.Verified c) : SingleThreadTheorem P.prog P.entry c.pre :=
  Compare.Verified.toSingleThreadTheorem h

theorem verified_run {P : Procedure} {c : SequentialContract}
    (h : P.Verified c) {args : List Val} {m : Mem} (hpre : c.pre args m) :
    ∃ r : SourceResult, P.Run args m r := by
  exact (Compare.SingleThreadTheorem.iff_run.mp
    (Procedure.verified_single_thread h)) args m hpre

end Procedure

structure ObservationPolicy (α : Type u) (Obs : Type v) where
  observe : α → Obs

structure OutputSpec (Obs : Type) where
  rel : List Val → Mem → Val → Mem → Prop
  writeFootprint : Footprint
  policy : ObservationPolicy SourceResult Obs

namespace OutputSpec
def observe {Obs : Type} (Out : OutputSpec Obs) (r : SourceResult) : Obs :=
  Out.policy.observe r
end OutputSpec

structure Config where
  args : List Val
  mem : Mem
  frame : Footprint

def Restores {Obs : Type} (Out : OutputSpec Obs) (m : Mem) (r : SourceResult) : Prop :=
  WithinFootprint m r.mem Out.writeFootprint

def ProcRel {Obs : Type} (P : Procedure) (Out : OutputSpec Obs)
    (x y : Config) : Prop :=
  x.frame.Disjoint Out.writeFootprint ∧
  y.frame.Disjoint Out.writeFootprint ∧
  ∃ r t : SourceResult,
    P.Run x.args x.mem r ∧ P.Run y.args y.mem t ∧
    Out.rel x.args x.mem r.v r.mem ∧
    Out.rel y.args y.mem t.v t.mem ∧
    Out.observe r = Out.observe t ∧
    Restores Out x.mem r ∧ Restores Out y.mem t

def ProcPairRel {Obs : Type} (P Q : Procedure) (Out : OutputSpec Obs)
    (x y : Config) : Prop :=
  x.frame.Disjoint Out.writeFootprint ∧
  y.frame.Disjoint Out.writeFootprint ∧
  ∃ r t : SourceResult,
    P.Run x.args x.mem r ∧ Q.Run y.args y.mem t ∧
    Out.rel x.args x.mem r.v r.mem ∧
    Out.rel y.args y.mem t.v t.mem ∧
    Out.observe r = Out.observe t ∧
    Restores Out x.mem r ∧ Restores Out y.mem t

theorem ProcPairRel_self {Obs : Type} {P : Procedure} {Out : OutputSpec Obs}
    {x y : Config} : ProcPairRel P P Out x y ↔ ProcRel P Out x y := Iff.rfl

def Proc {Obs : Type} (P : Procedure) (Out : OutputSpec Obs) : PER Config :=
  { rel := ProcRel P Out
    symm := by
      intro x y h
      rcases h with ⟨hx, hy, r, t, hr, ht, hox, hoy, hobs, hfx, hfy⟩
      exact ⟨hy, hx, t, r, ht, hr, hoy, hox, hobs.symm, hfy, hfx⟩
    trans := by
      intro x y z hxy hyz
      rcases hxy with ⟨hx, hy, r₁, t₁, hr1, ht1, hox, hoy1, hobs1, hfx1, hft1⟩
      rcases hyz with ⟨_, hz, t₂, u, ht2, hu, _, hou, hobs2, _, hfu⟩
      have hts : t₁ = t₂ := Procedure.run_deterministic ht1 ht2
      subst t₁
      exact ⟨hx, hz, r₁, u, hr1, hu, hox, hou, hobs1.trans hobs2, hfx1, hfu⟩ }

theorem Proc.symm {Obs : Type} {P : Procedure} {Out : OutputSpec Obs}
    {x y : Config} (h : (Proc P Out).rel x y) : (Proc P Out).rel y x :=
  (Proc P Out).symm h

theorem Proc.trans {Obs : Type} {P : Procedure} {Out : OutputSpec Obs}
    {x y z : Config} (h₁ : (Proc P Out).rel x y) (h₂ : (Proc P Out).rel y z) :
    (Proc P Out).rel x z :=
  (Proc P Out).trans h₁ h₂

theorem Proc.member_iff {Obs : Type} {P : Procedure} {Out : OutputSpec Obs}
    {x : Config} :
    x ∈ Proc P Out ↔
      x.frame.Disjoint Out.writeFootprint ∧
      ∃ r : SourceResult, P.Run x.args x.mem r ∧
        Out.rel x.args x.mem r.v r.mem ∧ Restores Out x.mem r := by
  rw [PER.member_iff]
  unfold Proc
  dsimp only
  unfold ProcRel
  constructor
  · rintro ⟨hx, _, r, t, hr, ht, hrel, _, _, hrest, _⟩
    have hrt : r = t := Procedure.run_deterministic hr ht
    subst t
    exact ⟨hx, r, hr, hrel, hrest⟩
  · rintro ⟨hx, r, hr, hrel, hrest⟩
    exact ⟨hx, hx, r, r, hr, hr, hrel, hrel, rfl, hrest, hrest⟩

theorem Proc.restores {Obs : Type} {P : Procedure} {Out : OutputSpec Obs}
    {x : Config} (hmem : x ∈ Proc P Out) :
    ∃ r : SourceResult, P.Run x.args x.mem r ∧
      Out.rel x.args x.mem r.v r.mem ∧ Restores Out x.mem r :=
  (Proc.member_iff.mp hmem).2

theorem Proc.outcomeWithin {Obs : Type} {P : Procedure} {Out : OutputSpec Obs}
    {x : Config} (hmem : x ∈ Proc P Out) :
    ∃ (f : SFunc) (r : SourceResult),
      P.prog.lookup P.entry = some f ∧ P.Run x.args x.mem r ∧
      Out.rel x.args x.mem r.v r.mem ∧
      Compare.OutcomeWithin Out.writeFootprint
        (initState f P.prog x.args x.mem) (.ret r.v r.mem) := by
  obtain ⟨_, r, hr, hrel, hrest⟩ := Proc.member_iff.mp hmem
  have hcr := hr.1
  obtain ⟨f, hf, _⟩ := hcr
  exact ⟨f, r, hf, hr, hrel, hrest⟩

theorem Proc.frame {Obs : Type} {P : Procedure} {Out : OutputSpec Obs}
    {x : Config} (hmem : x ∈ Proc P Out) :
    ∃ r : SourceResult, P.Run x.args x.mem r ∧
      ∀ F : Footprint, F.Disjoint Out.writeFootprint →
        WithinFootprint x.mem r.mem (Out.writeFootprint.union F) := by
  obtain ⟨r, hr, _, hrest⟩ := Proc.restores hmem
  refine ⟨r, hr, ?_⟩
  intro F _hF
  exact WithinFootprint.mono hrest (FootprintSubset.union_left Out.writeFootprint F)

theorem Proc.locality {Obs : Type} {P : Procedure} {Out : OutputSpec Obs}
    {x y : Config} (h : (Proc P Out).rel x y)
    {f₁ f₂ : Footprint}
    (h₁ : f₁.Disjoint Out.writeFootprint) (h₂ : f₂.Disjoint Out.writeFootprint) :
    (Proc P Out).rel ⟨x.args, x.mem, f₁⟩ ⟨y.args, y.mem, f₂⟩ := by
  rcases h with ⟨_, _, r, t, hr, ht, hox, hoy, hobs, hfx, hfy⟩
  exact ⟨h₁, h₂, r, t, hr, ht, hox, hoy, hobs, hfx, hfy⟩

def twoStmtProcedure : Procedure := { prog := twoStmtProg, entry := "twoStmt" }

def twoStmtOut : OutputSpec Val where
  rel := fun _ _ v _ => v = .int 1
  writeFootprint := Footprint.empty
  policy := { observe := fun r => r.v }

def twoStmtConfig : Config :=
  { args := [], mem := Mem.empty, frame := Footprint.empty }

def twoStmtConfig₂ : Config :=
  { args := [.int 7], mem := Mem.empty, frame := Footprint.empty }

def twoStmtContract : SequentialContract :=
  { pre := fun args m => args = [] ∧ m = Mem.empty
    post := fun _ _ _ _ => True
    footprint := Footprint.empty
    faults := []
    assumptions := [] }

theorem twoStmtProcedure_verified :
    twoStmtProcedure.Verified twoStmtContract :=
  Compare.twoStmtVerified

theorem twoStmt_verified_run :
    ∃ r : SourceResult, twoStmtProcedure.Run [] Mem.empty r :=
  Procedure.verified_run twoStmtProcedure_verified (by exact ⟨rfl, rfl⟩)

theorem twoStmt_member_any (x : Config) (hframe : x.frame = Footprint.empty) :
    x ∈ Proc twoStmtProcedure twoStmtOut := by
  rw [Proc.member_iff]
  refine ⟨?_, ?_⟩
  · rw [hframe]
    intro l hl
    exact False.elim (Footprint.mem_empty l hl)
  · exact ⟨⟨.int 1, x.mem⟩, Compare.twoStmtRun_any x.args x.mem,
      rfl, WithinFootprint.refl x.mem Footprint.empty⟩

theorem twoStmt_member : twoStmtConfig ∈ Proc twoStmtProcedure twoStmtOut :=
  twoStmt_member_any twoStmtConfig rfl

theorem twoStmt_rel :
    (Proc twoStmtProcedure twoStmtOut).rel twoStmtConfig twoStmtConfig₂ := by
  unfold Proc
  dsimp only
  unfold ProcRel
  refine ⟨?_, ?_, ⟨.int 1, Mem.empty⟩, ⟨.int 1, Mem.empty⟩,
    Compare.twoStmtRun_any [] Mem.empty,
    Compare.twoStmtRun_any [.int 7] Mem.empty, rfl, rfl, rfl, ?_, ?_⟩
  · intro l hl
    exact False.elim (Footprint.mem_empty l hl)
  · intro l hl
    exact False.elim (Footprint.mem_empty l hl)
  · exact WithinFootprint.refl Mem.empty Footprint.empty
  · exact WithinFootprint.refl Mem.empty Footprint.empty

theorem twoStmt_restores :
    ∃ r : SourceResult, twoStmtProcedure.Run [] Mem.empty r ∧
      twoStmtOut.rel [] Mem.empty r.v r.mem ∧ Restores twoStmtOut Mem.empty r :=
  Proc.restores twoStmt_member

theorem twoStmt_outcomeWithin :
    ∃ (f : SFunc) (r : SourceResult),
      twoStmtProcedure.prog.lookup twoStmtProcedure.entry = some f ∧
      twoStmtProcedure.Run [] Mem.empty r ∧
      twoStmtOut.rel [] Mem.empty r.v r.mem ∧
      Compare.OutcomeWithin twoStmtOut.writeFootprint
        (initState f twoStmtProcedure.prog [] Mem.empty) (.ret r.v r.mem) :=
  Proc.outcomeWithin twoStmt_member

theorem twoStmt_frame :
    ∃ r : SourceResult, twoStmtProcedure.Run [] Mem.empty r ∧
      ∀ F : Footprint, F.Disjoint twoStmtOut.writeFootprint →
        WithinFootprint Mem.empty r.mem (twoStmtOut.writeFootprint.union F) :=
  Proc.frame twoStmt_member

theorem twoStmt_locality :
    (Proc twoStmtProcedure twoStmtOut).rel
      ⟨twoStmtConfig.args, twoStmtConfig.mem, Footprint.empty⟩
      ⟨twoStmtConfig₂.args, twoStmtConfig₂.mem, Footprint.empty⟩ := by
  refine Proc.locality twoStmt_rel ?_ ?_ <;>
    intro l hl <;> exact False.elim (Footprint.mem_empty l hl)

structure Package (ι : Type) where
  proc : ι → Procedure

namespace Package

def Realises {ι : Type} {Obs : Type} (OutOf : ι → OutputSpec Obs)
    (Pkg : Package ι) : Prop :=
  ∀ i : ι, ∃ x : Config, x ∈ Proc (Pkg.proc i) (OutOf i)

def Valid {ι : Type} {Obs : Type} (OutOf : ι → OutputSpec Obs)
    (D : ι → Placement) (Pkg : Package ι) : Prop :=
  (∀ i : ι, ∃ m : Mem, (D i).Valid m) ∧
  (∀ i : ι, ∃ f : SFunc,
    (Pkg.proc i).prog.lookup (Pkg.proc i).entry = some f) ∧
  Realises OutOf Pkg

def Rel {ι : Type} {Obs : Type} (InOf : ι → PER Config)
    (OutOf : ι → OutputSpec Obs) (P Q : Package ι) : Prop :=
  (∀ i : ι, (∃ f : SFunc,
      (P.proc i).prog.lookup (P.proc i).entry = some f) ↔
      ∃ f : SFunc, (Q.proc i).prog.lookup (Q.proc i).entry = some f) ∧
  (∀ i : ι, ∀ x y : Config, (InOf i).rel x y →
      ProcPairRel (P.proc i) (Q.proc i) (OutOf i) x y) ∧
  (∀ i : ι, ∀ x : Config,
    x ∈ Proc (P.proc i) (OutOf i) ↔ x ∈ Proc (Q.proc i) (OutOf i))

theorem rel_symm {ι : Type} {Obs : Type} {InOf : ι → PER Config}
    {OutOf : ι → OutputSpec Obs} {P Q : Package ι}
    (h : Rel InOf OutOf P Q) : Rel InOf OutOf Q P := by
  rcases h with ⟨hentry, hpair, hmem⟩
  refine ⟨fun i => (hentry i).symm, ?_, fun i x => (hmem i x).symm⟩
  intro i x y hxy
  rcases hpair i y x ((InOf i).symm hxy) with
    ⟨hy, hx, r, t, hr, ht, hor, hot, hobs, hrestY, hrestX⟩
  exact ⟨hx, hy, t, r, ht, hr, hot, hor, hobs.symm, hrestX, hrestY⟩
theorem rel_trans {ι : Type} {Obs : Type} {InOf : ι → PER Config}
    {OutOf : ι → OutputSpec Obs} {P Q R : Package ι}
    (h₁ : Rel InOf OutOf P Q) (h₂ : Rel InOf OutOf Q R) :
    Rel InOf OutOf P R := by
  rcases h₁ with ⟨he₁, hp₁, hm₁⟩
  rcases h₂ with ⟨he₂, hp₂, hm₂⟩
  refine ⟨fun i => (he₁ i).trans (he₂ i), ?_, fun i x => (hm₁ i x).trans (hm₂ i x)⟩
  intro i x y hxy
  rcases hp₁ i x y hxy with
    ⟨hx, hy, r₁, t₁, hr₁, ht₁, hor₁, _, hobs₁, hrest₁, _⟩
  have hyy : y ∈ InOf i := (PER.mem_of_rel (p := InOf i) hxy).2
  rcases hp₂ i y y hyy with
    ⟨_, _, r₂, t₂, hr₂, ht₂, _, hot₂, hobs₂, _, hrest₂⟩
  have hmid : t₁ = r₂ := Procedure.run_deterministic ht₁ hr₂
  subst r₂
  exact ⟨hx, hy, r₁, t₂, hr₁, ht₂, hor₁, hot₂, hobs₁.trans hobs₂, hrest₁, hrest₂⟩
theorem rel_self {ι : Type} {Obs : Type} (InOf : ι → PER Config)
    (OutOf : ι → OutputSpec Obs) (P : Package ι)
    (hIn : ∀ i : ι, PER.Included (InOf i) (Proc (P.proc i) (OutOf i))) :
    Rel InOf OutOf P P := by
  refine ⟨fun _ => Iff.rfl, ?_, fun _ _ => Iff.rfl⟩
  intro i x y hxy
  exact ProcPairRel_self.mpr (hIn i x y hxy)

def PER {ι : Type} {Obs : Type} (InOf : ι → PER Config)
    (OutOf : ι → OutputSpec Obs) : PER (Package ι) :=
  { rel := Rel InOf OutOf
    symm := rel_symm
    trans := rel_trans }

theorem valid_iff_of_rel {ι : Type} {Obs : Type}
    {InOf : ι → _root_.Compare.CTT.PER Config} {OutOf : ι → OutputSpec Obs}
    {D : ι → Placement} {P Q : Package ι} (h : Rel InOf OutOf P Q) :
    Valid OutOf D P ↔ Valid OutOf D Q := by
  constructor
  · intro hP
    refine ⟨hP.1, ?_, ?_⟩
    · intro i
      exact (h.1 i).mp (hP.2.1 i)
    · intro i
      obtain ⟨x, hx⟩ := hP.2.2 i
      exact ⟨x, (h.2.2 i x).mp hx⟩
  · intro hQ
    refine ⟨hQ.1, ?_, ?_⟩
    · intro i
      exact (h.1 i).mpr (hQ.2.1 i)
    · intro i
      obtain ⟨x, hx⟩ := hQ.2.2 i
      exact ⟨x, (h.2.2 i x).mpr hx⟩
theorem realises_iff_of_rel {ι : Type} {Obs : Type}
    {InOf : ι → _root_.Compare.CTT.PER Config} {OutOf : ι → OutputSpec Obs}
    {P Q : Package ι} (h : Rel InOf OutOf P Q) :
    Realises OutOf P ↔ Realises OutOf Q := by
  constructor
  · intro hP i
    obtain ⟨x, hx⟩ := hP i
    exact ⟨x, (h.2.2 i x).mp hx⟩
  · intro hQ i
    obtain ⟨x, hx⟩ := hQ i
    exact ⟨x, (h.2.2 i x).mpr hx⟩

end Package

def twoStmtPackage : Package Unit := { proc := fun _ => twoStmtProcedure }
def twoStmtOutOf : Unit → OutputSpec Val := fun _ => twoStmtOut
def twoStmtInOf : Unit → PER Config := fun _ => Proc twoStmtProcedure twoStmtOut
def twoStmtPlacement : Unit → Placement := fun _ => Placement.empty

theorem twoStmtPackage_valid :
    Package.Valid twoStmtOutOf twoStmtPlacement twoStmtPackage := by
  unfold Package.Valid
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases i
    exact ⟨Mem.empty, by
      simp [twoStmtPlacement, Placement.Valid, Placement.WellFormed,
        Placement.allRegions, Placement.empty, RegionsDisjoint]⟩
  · intro i
    cases i
    exact ⟨twoStmtFunc, rfl⟩
  · intro i
    cases i
    exact ⟨twoStmtConfig, twoStmt_member⟩
theorem twoStmtPackage_realises :
    Package.Realises twoStmtOutOf twoStmtPackage := by
  intro i
  cases i
  exact ⟨twoStmtConfig, twoStmt_member⟩
theorem twoStmtPackage_rel :
    Package.Rel twoStmtInOf twoStmtOutOf twoStmtPackage twoStmtPackage :=
  Package.rel_self twoStmtInOf twoStmtOutOf twoStmtPackage
    (fun _ => PER.included_refl (Proc twoStmtProcedure twoStmtOut))

structure AbstractTransition (α : Type u) (Obs : Type v) where
  step : α → α
  policy : ObservationPolicy α Obs

namespace AbstractTransition
def observe {α : Type u} {Obs : Type v} (F : AbstractTransition α Obs) (x : α) : Obs :=
  F.policy.observe (F.step x)
end AbstractTransition

def Realises {α : Type u} {Obs : Type v} (F : AbstractTransition α Obs) : PER α :=
  { rel := fun x y => F.observe x = F.observe y
    symm := Eq.symm
    trans := Eq.trans }

theorem Realises.rel_iff {α : Type u} {Obs : Type v} (F : AbstractTransition α Obs)
    (x y : α) :
    (Realises F).rel x y ↔ F.observe x = F.observe y :=
  Iff.rfl

theorem Realises.eq_of_observe_eq {α : Type u} {Obs : Type v}
    {F G : AbstractTransition α Obs}
    (h : ∀ x : α, F.observe x = G.observe x) :
    Realises F = Realises G := by
  apply PER.ext
  intro x y
  exact ⟨fun hxy => (h x).symm.trans (hxy.trans (h y)),
    fun hxy => (h x).trans (hxy.trans (h y).symm)⟩

def unitPolicy : ObservationPolicy Unit Unit := { observe := fun _ => () }
def unitTransition : AbstractTransition Unit Unit :=
  { step := fun x => x, policy := unitPolicy }
def natPolicy : ObservationPolicy Nat Unit := { observe := fun _ => () }
def natIdTransition : AbstractTransition Nat Unit :=
  { step := fun n => n, policy := natPolicy }
def natSuccTransition : AbstractTransition Nat Unit :=
  { step := fun n => n + 1, policy := natPolicy }

theorem unitRealises_member : (() : Unit) ∈ Realises unitTransition :=
  rfl
theorem natTransitions_ne : natIdTransition ≠ natSuccTransition := by
  intro h
  have hstep := congrArg (fun T : AbstractTransition Nat Unit => T.step 0) h
  simp [natIdTransition, natSuccTransition] at hstep

theorem natRealises_eq :
    Realises natIdTransition = Realises natSuccTransition :=
  Realises.eq_of_observe_eq (fun _ => rfl)

end Compare.CTT
