import Compare.Shared.LowLevel
import Sealean.C.Source.SourceRun
import Sealean.External.Compose
import Sealean.Contracts.Assertion
import Sealean.Contracts.Footprint

namespace Compare

open Sealean Sealean.C.Source Sealean.Contracts Sealean.External

/-- Full memory promise of a contract: every returning run preserves block
metadata, permissions, `next` and cells outside the footprint and changes only
bytes inside the footprint, and every permitted fault is in `c.faults`. -/
def ContractFrame (p : Program) (entry : String) (c : SequentialContract) : Prop :=
  (∀ args m, c.pre args m → ∀ r, CReturns p entry args m r →
    WithinFootprint m r.mem c.footprint) ∧
  (∀ args m, c.pre args m → ∀ fl, CFaults p entry args m fl → fl ∈ c.faults)

/-- Frozen verified target: a fault-free, assumption-free sequential contract
satisfied by the program under the empty registry, with the full frame. The
single-thread theorem is derived (`Compare.Verified.toSingleThreadTheorem`),
not an additional conjunct. -/
def Verified (p : Program) (entry : String) (c : SequentialContract) : Prop :=
  c.faults = [] ∧ c.assumptions = [] ∧ c.Satisfies [] p entry ∧
    ContractFrame p entry c

/-- Frozen source-run target: every maximal run returns `r`, with the
returning run retained as the explicit `CReturns` conjunct. The conjunct is
redundant; `Compare.Run.iff_allMaximal` records the equivalence. -/
def Run (p : Program) (entry : String) (args : List Val) (m : Mem)
    (r : SourceResult) : Prop :=
  CReturns p entry args m r ∧ AllMaximalSourceRunsReturn p entry args m r

/-- Related admitted inputs: each placement is valid in its own heap and the
public input relation holds; private block identities, offsets and layouts may
differ. -/
def RelatedInputs (D₁ D₂ : Placement)
    (R : List Val → Mem → List Val → Mem → Prop)
    (a : List Val) (m₁ : Mem) (b : List Val) (m₂ : Mem) : Prop :=
  D₁.Valid m₁ ∧ D₂.Valid m₂ ∧ R a m₁ b m₂

/-- Related public results: same decoded abstract result, public output
relation, and each side's heap confined to its own placement write footprint
with metadata, permissions and `next` preserved. -/
def RelatedOutputs (D₁ D₂ : Placement)
    (S : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop)
    (decode : Val → Option Nat)
    (a : List Val) (m₁ : Mem) (r : SourceResult)
    (b : List Val) (m₂ : Mem) (t : SourceResult) : Prop :=
  decode r.v = decode t.v ∧ S a m₁ b m₂ r t ∧
    WithinFootprint m₁ r.mem D₁.writeFootprint ∧
    WithinFootprint m₂ t.mem D₂.writeFootprint

/-- Frozen relational target: for every pair of placement descriptors, every
disjoint frame `F` and every related input, both sides have `Compare.Run`
witnesses satisfying `Compare.RelatedOutputs`, and each side also agrees outside its own write
footprint together with the frame `F`. Quantification is over all placements,
layouts and frames, not a fixed witness. -/
def RelatedRuns (p q : Program) (left right : String)
    (R : List Val → Mem → List Val → Mem → Prop)
    (S : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop)
    (decode : Val → Option Nat) : Prop :=
  ∀ D₁ D₂ : Placement, ∀ F : Footprint,
    (∀ l, l ∈ F → l ∉ D₁.writeFootprint ∧ l ∉ D₂.writeFootprint) →
    ∀ a m₁ b m₂,
      RelatedInputs D₁ D₂ R a m₁ b m₂ →
        ∃ r t,
          Run p left a m₁ r ∧ Run q right b m₂ t ∧
          RelatedOutputs D₁ D₂ S decode a m₁ r b m₂ t ∧
          WithinFootprint m₁ r.mem (D₁.writeFootprint.union F) ∧
          WithinFootprint m₂ t.mem (D₂.writeFootprint.union F)

theorem Verified.satisfies {p : Program} {entry : String}
    {c : SequentialContract} (h : Verified p entry c) :
    c.Satisfies [] p entry :=
  h.2.2.1

theorem Verified.toSingleThreadTheorem {p : Program} {entry : String}
    {c : SequentialContract} (h : Verified p entry c) :
    SingleThreadTheorem p entry c.pre :=
  SequentialContract.toSingleThreadTheorem (Verified.satisfies h) h.1

theorem verified_iff_conjunction {p : Program} {entry : String}
    {c : SequentialContract} :
    Verified p entry c ↔
      c.faults = [] ∧ c.assumptions = [] ∧ c.Satisfies [] p entry ∧
        ContractFrame p entry c ∧ SingleThreadTheorem p entry c.pre := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, Verified.toSingleThreadTheorem h⟩
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem Run.iff_allMaximal {p : Program} {entry : String} {args : List Val}
    {m : Mem} {r : SourceResult} :
    Run p entry args m r ↔ AllMaximalSourceRunsReturn p entry args m r := by
  constructor
  · exact fun h => h.2
  · intro h
    have h' := h
    obtain ⟨f, hlookup, hhalts, _huniq, _hnofault, _hnodiv⟩ := h
    exact ⟨⟨f, hlookup, hhalts⟩, h'⟩

theorem SingleThreadTheorem.iff_run {p : Program} {entry : String}
    {Admits : List Val → Mem → Prop} :
    SingleThreadTheorem p entry Admits ↔
      ∀ args m, Admits args m → ∃ r : SourceResult, Run p entry args m r :=
  Iff.rfl

private theorem twoStmt_lookup :
    twoStmtProg.lookup "twoStmt" = some twoStmtFunc :=
  rfl

private theorem twoStmt_halts (args : List Val) (m : Mem) :
    SHaltsTo (initState twoStmtFunc twoStmtProg args m) (.ret (.int 1) m) := by
  have h1 : SStep (initState twoStmtFunc twoStmtProg args m)
      (.step ⟨Sealean.C.Source.bindParams [] args, m, twoStmtProg, .u64,
              .decl "x" .u64 (.num 0 .int),
              .seq (.seq (.assign (.var "x" .u64) (.num 1 .int))
                    (.ret (some (.var "x" .u64)))) SCont.stop⟩) :=
    SStep.seqStep
  have h2 : SStep ⟨Sealean.C.Source.bindParams [] args, m, twoStmtProg, .u64,
              .decl "x" .u64 (.num 0 .int),
              .seq (.seq (.assign (.var "x" .u64) (.num 1 .int))
                    (.ret (some (.var "x" .u64)))) SCont.stop⟩
      (.step ⟨Env.update (Sealean.C.Source.bindParams [] args) "x" (.int 0), m,
              twoStmtProg,
              .u64, .seq (.assign (.var "x" .u64) (.num 1 .int))
                    (.ret (some (.var "x" .u64))), SCont.stop⟩) :=
    SStep.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq
  have h3 : SStep ⟨Env.update (Sealean.C.Source.bindParams [] args) "x" (.int 0), m,
              twoStmtProg, .u64,
              .seq (.assign (.var "x" .u64) (.num 1 .int))
                    (.ret (some (.var "x" .u64))), SCont.stop⟩
      (.step ⟨Env.update (Sealean.C.Source.bindParams [] args) "x" (.int 0), m,
              twoStmtProg,
              .u64, .assign (.var "x" .u64) (.num 1 .int),
              .seq (.ret (some (.var "x" .u64))) SCont.stop⟩) :=
    SStep.seqStep
  have h4 : SStep ⟨Env.update (Sealean.C.Source.bindParams [] args) "x" (.int 0), m,
              twoStmtProg, .u64, .assign (.var "x" .u64) (.num 1 .int),
              .seq (.ret (some (.var "x" .u64))) SCont.stop⟩
      (.step ⟨Env.update
                (Env.update (Sealean.C.Source.bindParams [] args) "x" (.int 0))
                "x" (.int 1),
              m, twoStmtProg, .u64, .ret (some (.var "x" .u64)),
              SCont.stop⟩) :=
    SStep.assignLocal (v := .int 1) (v' := .int 1) rfl rfl SResume.seq
  have h5 : SStep ⟨Env.update
                (Env.update (Sealean.C.Source.bindParams [] args) "x" (.int 0))
                "x" (.int 1),
              m, twoStmtProg, .u64, .ret (some (.var "x" .u64)),
              SCont.stop⟩ (.ret (.int 1) m) :=
    SStep.retSome (v := .int 1) (v' := .int 1) rfl rfl
      (SResumeRet.stop (.int 1))
  exact SHaltsTo.ret
    (SRunN.step h1 (SRunN.step h2 (SRunN.step h3 (SRunN.step h4 (SRunN.ret h5)))))

private theorem twoStmt_run_unique {args : List Val} {m : Mem} {v : Val}
    {m' : Mem} (h : SHaltsTo (initState twoStmtFunc twoStmtProg args m)
      (.ret v m')) :
    v = .int 1 ∧ m' = m := by
  have heq := SHaltsTo_deterministic h (twoStmt_halts args m)
  cases heq
  exact ⟨rfl, rfl⟩

private theorem twoStmt_CReturns_unique {args : List Val} {m : Mem}
    {r : SourceResult} (h : CReturns twoStmtProg "twoStmt" args m r) :
    r.v = .int 1 ∧ r.mem = m := by
  obtain ⟨f, hf, hhalts⟩ := h
  rw [twoStmt_lookup] at hf
  injection hf with hff
  rw [← hff] at hhalts
  exact twoStmt_run_unique hhalts

private theorem twoStmt_noFault {args : List Val} {m : Mem} {fl : Fault} :
    ¬ CFaults twoStmtProg "twoStmt" args m fl := by
  rintro ⟨f, hf, hhalts⟩
  rw [twoStmt_lookup] at hf
  injection hf with hff
  rw [← hff] at hhalts
  have heq := SHaltsTo_deterministic hhalts (twoStmt_halts args m)
  cases heq

private theorem twoStmt_allMaximal (args : List Val) (m : Mem) :
    AllMaximalSourceRunsReturn twoStmtProg "twoStmt" args m ⟨.int 1, m⟩ := by
  refine ⟨twoStmtFunc, twoStmt_lookup, twoStmt_halts args m, ?_, ?_, ?_⟩
  · intro v' m' h'
    have heq := SHaltsTo_deterministic h' (twoStmt_halts args m)
    cases heq
    exact ⟨rfl, rfl⟩
  · intro fl hfl
    have heq := SHaltsTo_deterministic hfl (twoStmt_halts args m)
    cases heq
  · intro hdiv
    exact SDiverges_not_halts hdiv (twoStmt_halts args m)

theorem twoStmtRun_any (args : List Val) (m : Mem) :
    Run twoStmtProg "twoStmt" args m ⟨.int 1, m⟩ :=
  ⟨⟨twoStmtFunc, twoStmt_lookup, twoStmt_halts args m⟩,
    twoStmt_allMaximal args m⟩

/-- Non-vacuity witness on the existing two-statement source program. -/
theorem twoStmtRun : Run twoStmtProg "twoStmt" [] Mem.empty ⟨.int 1, Mem.empty⟩ :=
  twoStmtRun_any [] Mem.empty

theorem twoStmtVerified :
    Verified twoStmtProg "twoStmt"
      { pre := fun args m => args = [] ∧ m = Mem.empty
        post := fun _ _ _ _ => True
        footprint := Footprint.empty
        faults := []
        assumptions := [] } := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro args m _hpre
    refine ⟨⟨.int 1, m⟩,
      ⟨twoStmtFunc, twoStmt_lookup, twoStmt_halts args m⟩,
      trivial, ?_, ?_, ?_⟩
    · intro b o _; rfl
    · intro fl hfl; exfalso; exact twoStmt_noFault hfl
    · intro pair hpair; cases hpair
  · refine ⟨?_, ?_⟩
    · intro args m _hpre r hcr
      obtain ⟨_, hmem⟩ := twoStmt_CReturns_unique hcr
      rw [hmem]
      exact WithinFootprint.refl m Footprint.empty
    · intro args m _hpre fl hfl
      exfalso
      exact twoStmt_noFault hfl

theorem relatedInputs_empty :
    RelatedInputs Placement.empty Placement.empty
      (fun _ _ _ _ => True) [] Mem.empty [] Mem.empty := by
  refine ⟨?_, ?_, trivial⟩
  · simp [Placement.Valid, Placement.WellFormed, Placement.allRegions,
      Placement.empty, RegionsDisjoint]
  · simp [Placement.Valid, Placement.WellFormed, Placement.allRegions,
      Placement.empty, RegionsDisjoint]

theorem relatedOutputs_empty :
    RelatedOutputs Placement.empty Placement.empty
      (fun _ _ _ _ _ _ => True)
      (fun v => match v with | .int x => some x.toNat | _ => none)
      [] Mem.empty ⟨.int 0, Mem.empty⟩ [] Mem.empty ⟨.int 0, Mem.empty⟩ :=
  ⟨rfl, trivial, WithinFootprint.refl _ _, WithinFootprint.refl _ _⟩

theorem relatedRuns_twoStmt :
    RelatedRuns twoStmtProg twoStmtProg "twoStmt" "twoStmt"
      (fun a m b n => a = [] ∧ b = [] ∧ m = Mem.empty ∧ n = Mem.empty)
      (fun _ _ _ _ _ _ => True)
      (fun v => match v with | .int x => some x.toNat | _ => none) := by
  intro D₁ D₂ F _hF a m₁ b m₂ hrel
  unfold RelatedInputs at hrel
  obtain ⟨_, _, hR⟩ := hrel
  obtain ⟨ha, hb, hm₁, hm₂⟩ := hR
  rw [ha, hb, hm₁, hm₂]
  refine ⟨⟨.int 1, Mem.empty⟩, ⟨.int 1, Mem.empty⟩, twoStmtRun, twoStmtRun,
    ?_, ?_, ?_⟩
  · exact ⟨rfl, trivial, WithinFootprint.refl _ _, WithinFootprint.refl _ _⟩
  · exact WithinFootprint.refl _ _
  · exact WithinFootprint.refl _ _

end Compare
