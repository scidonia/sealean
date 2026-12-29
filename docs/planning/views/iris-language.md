# Iris language instance and adequacy bridge

`Compare/Iris/Language.lean` and `Compare/Iris/Adequacy.lean` are the Iris
language layer for Arm B of the comparison described in
[the comparison roadmap](../ROADMAP.md). This page records the proved instance,
both directions of the source-to-Iris correspondence, the no-fork adequacy
adapter, the bridge to the frozen shared targets, the non-vacuity witness and
controls, and the observed build and axiom evidence. It describes proved
declarations only; it introduces no executable language, state model or
evaluation relation, and makes no compiler or runtime claim.

The layer consumes unchanged the source semantics in `Sealean.C.Source`, the
sequential contract vocabulary in `Sealean.External.Compose`, the footprint
vocabulary in `Sealean.Contracts.Footprint`, the frozen targets in
`Compare.Shared` recorded in
[the shared statements page](statements.md), and the pinned `iris-lean`
v4.35.0 dependency recorded in
[the comparison package record](package.md). It resolves the language-instance
and adequacy obligations of
[the Iris and sequential ReLoC theory contract](iris-reloc-contract.md)
(sections 4.1 and 4.2, and the adequacy-route, continuation-handling and
resolved-declaration choices of section 13).

Every declaration in both modules is in namespace `Compare.Iris`; names below
are unqualified in that namespace while module paths remain `Compare.Iris.*`.

## 1. Language instance (`Compare.Iris.Language`)

`Language.lean` imports `Sealean.C.Source.Exec`,
`Sealean.C.Source.SourceRun`, `Iris.Std.Relation` and
`Iris.ProgramLogic.Language`. The language is instantiated with `Obs := Empty`,
`State := Mem` (the physical source heap) and `Val := SourceResult` (the source
return value together with its terminal memory), with no wrapper type.

### Types, state reconstruction and values

The expression type puts the running state's components in a running
expression, keeps finished and faulted expressions distinct, and omits the
physical memory from the expression because it is the language `State`:

```lean
abbrev Obs := Empty

inductive Expr where
  | running (env : Env) (prog : Program) (retTy : STy) (stmt : SStmt) (k : SCont)
  | done (r : SourceResult)
  | faulted (f : Fault)

def Expr.runningExpr (s : SState) : Expr :=
  .running s.env s.prog s.retTy s.stmt s.k

def Expr.toSState : Expr → Mem → Option SState
  | .running env prog retTy stmt k, m => some ⟨env, m, prog, retTy, stmt, k⟩
  | _, _ => none

def Expr.initExpr (f : SFunc) (p : Program) (args : List Val) : Expr :=
  .running (Sealean.C.Source.bindParams f.params args) p f.ret f.body .stop
```

`Expr.toSState_eq_some_iff` states
`Expr.toSState e m = some s ↔ e = Expr.runningExpr s ∧ m = s.mem`, so a
running expression and the physical memory reconstruct the source state
`SState` uniquely. `Expr.toSState_initExpr` and `Expr.initExpr_eq_runningExpr`
connect `Expr.initExpr f p args` to `initState f p args m` for every physical
memory `m`.

The `Iris.ProgramLogic.ToVal Expr SourceResult` instance maps only finished
expressions to values: `toVal (.done r) = some r`,
`toVal (.running ..) = none`, `toVal (.faulted _) = none`, and
`ofVal := Expr.done`. `Expr.toVal_eq_some_iff` states
`Iris.ProgramLogic.ToVal.toVal e = some r ↔ e = Expr.done r`. A faulted
expression is therefore a non-value and can never be returned as a result.

### Primitive step, faults and stuckness

`PrimStepRel` models the three `SState`/`SStep` outcomes from a running
expression at the physical memory, with empty observations and no forked
threads:

```lean
inductive PrimStepRel : Expr × Mem → List Empty → Expr × Mem → List Expr → Prop where
  | step {s s' : SState} (h : SStep s (.step s')) :
      PrimStepRel (Expr.runningExpr s, s.mem) [] (Expr.runningExpr s', s'.mem) []
  | ret {s : SState} {v : Val} {m' : Mem} (h : SStep s (.ret v m')) :
      PrimStepRel (Expr.runningExpr s, s.mem) [] (Expr.done ⟨v, m'⟩, m') []
  | fault {s : SState} {f : Fault} (h : SStep s (.fault f)) :
      PrimStepRel (Expr.runningExpr s, s.mem) [] (Expr.faulted f, s.mem) []
```

A continuing step moves to the successor running expression at `s'.mem`; a
return step carries the source return memory `m'` into both the `.done`
`SourceResult` and the physical state; a fault step lands in `.faulted f` and
preserves the pre-step physical memory `s.mem`. The `PrimStep` instance is the
same relation with the result pair regrouped:
`primStep conf obs res := PrimStepRel conf obs (res.1, res.2.1) res.2.2`.
`PrimStepRel_iff` characterizes the relation as `obs = []`, `efs = []`, a
source state reconstructed by `Expr.toSState`, and one of the three source
outcomes. `PrimStepRel_obs_nil` and `PrimStepRel_efs_nil` project the empty
observation and forked-thread lists.

No constructor applies to `.done` or `.faulted` (`not_primStep_done`,
`not_primStep_faulted`), so finished expressions are irreducible values and
faulted expressions are irreducible non-values. If a running expression's
source state has no `SStep` successor, no `PrimStepRel` transition exists and
the configuration is stuck.

The `Iris.ProgramLogic.Language Expr Mem Empty SourceResult` instance takes
`toPrimStep := inferInstance`, `toToVal := inferInstance` and
`val_stuck` from the fact that every stepping expression is a running
expression. The classification of states is:

- `done_notStuck` and `done_irreducible`: a finished expression at any memory
  is `NotStuck` and has no transition;
- `faulted_stuck` and `faulted_notStuck`: a faulted expression at any memory
  is `Stuck` and not `NotStuck`;
- `running_stuck_iff_no_ssStep`: a running expression is `Stuck` exactly when
  its reconstructed source state has no `SStep` outcome (`∀ o, ¬ SStep s o`);
- `running_notStuck_iff_ssStep`: a running expression is `NotStuck` exactly
  when its reconstructed source state has an `SStep` outcome.

`Language.Context` is the built-in identity context
`Iris.ProgramLogic.Language.instContext_id`; no non-identity `Context` is
declared. Source sequencing, blocks, loops and calls are whole-state `SStep`
transitions through `SResume` and `SResumeRet`, expressed directly by
`PrimStepRel`, not by an invented Iris evaluation context. `twp.bind` is
available under the identity context but is not used to decompose source
statements.

## 2. Step, run, halting and divergence correspondence

The correspondence theorems relate the unchanged source relations
`SStep`/`SRunN`/`SHaltsTo`/`SDiverges` in `Sealean.C.Source` to the Iris
`Language.Step`, `NSteps` and `ErasedStep` relations, in both directions.

### Single steps and finite runs

`step_singleton_iff` gives the singleton-pool single-step correspondence:

```lean
theorem step_singleton_iff (e : Expr) (m : Mem) (obs : List Empty) (e' : Expr)
    (m' : Mem) :
    Iris.ProgramLogic.Language.Step ([e], m) obs ([e'], m') ↔
      obs = [] ∧ PrimStepRel (e, m) [] (e', m') []
```

`step_obs_nil` projects `obs = []` for any `Language.Step`, and
`nSteps_singleton_inv` shows that every `NSteps` run from a singleton pool
`([e], m)` has empty observations and remains a singleton pool
`([e'], m')`. The source-to-Iris run correspondence is `nSteps_iff_sRunN`:

```lean
theorem nSteps_iff_sRunN (s : SState) (n : Nat) (o : SOutcome) :
    SRunN s n o ↔
      match o with
      | .step s' =>
          Iris.ProgramLogic.Language.NSteps n ([Expr.runningExpr s], s.mem) []
            ([Expr.runningExpr s'], s'.mem)
      | .ret v m' =>
          Iris.ProgramLogic.Language.NSteps n ([Expr.runningExpr s], s.mem) []
            ([Expr.done ⟨v, m'⟩], m')
      | .fault f =>
          ∃ m' : Mem, Iris.ProgramLogic.Language.NSteps n
            ([Expr.runningExpr s], s.mem) [] ([Expr.faulted f], m')
```

The reverse direction from an arbitrary final pool is
`nSteps_iff_exists_sRunN`:

```lean
theorem nSteps_iff_exists_sRunN (s : SState) (n : Nat) (obs : List Empty)
    (es : List Expr) (m' : Mem) :
    Iris.ProgramLogic.Language.NSteps n ([Expr.runningExpr s], s.mem) obs (es, m') ↔
      obs = [] ∧
        ((∃ s' : SState, SRunN s n (.step s') ∧ es = [Expr.runningExpr s'] ∧
            m' = s'.mem) ∨
         (∃ v : Val, ∃ mret : Mem, SRunN s n (.ret v mret) ∧
           es = [Expr.done ⟨v, mret⟩] ∧ m' = mret) ∨
         (∃ f : Fault, ∃ q : SState, ∃ k : Nat,
           n = k + 1 ∧ SRunN s k (.step q) ∧ SStep q (.fault f) ∧
           es = [Expr.faulted f] ∧ m' = q.mem))
```

The `.step` and `.ret` branches pin the exact target state and memory: a
continuing run ends at `runningExpr s'` with `s'.mem`, and a returning run ends
at `.done ⟨v, mret⟩` with the carried return memory `mret`.

The `.fault` branch is existential over the final memory. `SOutcome.fault`
carries no memory in the source semantics, while a fault step preserves the
pre-fault state's memory and that memory can differ from the initial memory
(for example after `declCell` allocates or a store writes before a fault).
`PrimStepRel.fault` therefore lands at `s.mem` of the faulting state, not at
the initial memory. `nSteps_iff_sRunN` exposes the final fault memory
existentially, and `nSteps_iff_exists_sRunN` additionally exposes the
pre-fault state `q`, its memory `m' = q.mem`, the fault step
`SStep q (.fault f)`, and `n = k + 1` continuing steps `SRunN s k (.step q)`.
There is no initial-memory pin on a fault.

### Halting and the no-fork invariant

`haltsTo_iff_erasedStepStar` relates source halting to finite Iris reduction:

```lean
theorem haltsTo_iff_erasedStepStar (s : SState) (o : SOutcome) :
    SHaltsTo s o ↔
      match o with
      | .ret v m' =>
          Relation.ReflTransGen Iris.ProgramLogic.Language.ErasedStep
            ([Expr.runningExpr s], s.mem) ([Expr.done ⟨v, m'⟩], m')
      | .fault f =>
          ∃ m' : Mem, Relation.ReflTransGen Iris.ProgramLogic.Language.ErasedStep
            ([Expr.runningExpr s], s.mem) ([Expr.faulted f], m')
      | .step _ => False
```

A returning halt ends at `Expr.done ⟨v, m'⟩` at the exact return memory `m'`.
A faulting halt ends at `Expr.faulted f` at some memory `m'` because
`SHaltsTo` and `SOutcome.fault` carry no terminal memory; the existential is
the lift of the fault-final-memory treatment above. A continuing outcome is
not a halting outcome.

Every reachable configuration from a singleton running state remains a
singleton pool, which is the no-fork invariant:

```lean
theorem erasedStepStar_singleton_inv (e : Expr) (m : Mem) (es : List Expr)
    (m' : Mem)
    (h : Relation.ReflTransGen Iris.ProgramLogic.Language.ErasedStep
      ([e], m) (es, m')) : ∃ e', es = [e']
```

The exact return-memory invariant is carried by `ConfigOK`:

```lean
def ConfigOK : List Expr × Mem → Prop
  | ([Expr.done r], m) => m = r.mem
  | ([Expr.running _ _ _ _ _], _) => True
  | ([Expr.faulted _], _) => True
  | _ => False
```

`reachable_configOK` preserves `ConfigOK` along any finite `ErasedStep`
reduction from `([Expr.runningExpr s], s.mem)`; `reachable_singleton` restates
the singleton-pool invariant for source starts; and `reachable_done_mem` states
that a reduction from a source state to `([Expr.done r], m')` forces
`m' = r.mem`. Together these facts make the physical terminal memory equal the
memory component of the returned `SourceResult` at every reachable return,
while a faulted configuration carries no `SourceResult` value.

### Divergence and strong-normalization bounds

`SDiverges` corresponds in both directions to unbounded finite reductions and
to running forever in the Iris language:

```lean
theorem sDiverges_iff_nSteps_infinite (s : SState) :
    SDiverges s ↔ ∀ n : Nat, ∃ e' : Expr, ∃ m' : Mem,
      Iris.ProgramLogic.Language.NSteps n ([Expr.runningExpr s], s.mem) []
        ([e'], m')

theorem sDiverges_iff_running_forever (s : SState) :
    SDiverges s ↔ ∀ n : Nat, ∃ env prog retTy stmt k m',
      Iris.ProgramLogic.Language.NSteps (n + 1) ([Expr.runningExpr s], s.mem) []
        ([Expr.running env prog retTy stmt k], m')
```

`nSteps_length_bounded_of_sn` bounds every finite Iris `NSteps` run from an
expression `e` at memory `m` by a single `N : Nat` when
`([e], m)` is strongly normalizing for `ErasedStep`; `not_sDiverges_of_sn`
then rules out `SDiverges` for a source state whose running configuration is
strongly normalizing. The Iris library lemma
`Iris.ProgramLogic.Language.erasedStep_nSteps` converts between
`Relation.ReflTransGen ErasedStep` and existence of an `NSteps` run, and is
used in the adequacy proofs.

## 3. No-fork adapter, `TWPFor` and the adequacy bridge (`Compare.Iris.Adequacy`)

`Adequacy.lean` imports `Compare.Iris.Language` and `Compare.Shared.Statements`
together with the source and footprint modules and the pinned Iris
`ProofMode`, algebra, instance and `ProgramLogic` modules. Its subject is the
adaptation from a total weakest-precondition derivation over `Expr`/`Mem` to
the frozen `Compare.Run` and `Compare.Verified` targets without redefining
them.

### Proof functors and the total-WP premise

The closed proof-functor bundle carries an invariant map, the disjoint-union
`CoPset` and `PosSet` enabled/disabled functors, later credits, and a default
unit functor:

```lean
noncomputable def IrisGF : BundledGFunctors
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨constOF CoPsetDisjL⟩
  | 2 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 3 => ⟨AuthURF (constOF Credit)⟩
  | _ => ⟨constOF Unit⟩
```

`Iris.WsatGpreS IrisGF` assigns invariant slot `0`, enabled slot `1` and
disabled slot `2`; `Iris.LcGpreS IrisGF` assigns the later-credit element to
slot `3`; `Iris.InvGpreS IrisGF` is derived from the two.

`TWPFor` is the total weakest-precondition premise used by the bridge:

```lean
def TWPFor (GF : BundledGFunctors) (e : Expr) (m : Mem)
    (φ : SourceResult → Prop) : Prop :=
  ∀ (hlc : Iris.HasLC) [Iris.InvGS_gen hlc GF],
    ⊢ |={⊤}=> ∃ (stateI : Mem → Nat → List Empty → Nat → Iris.IProp GF)
      (forkPost : SourceResult → Iris.IProp GF)
      (mono : ∀ σ ns obs nt, stateI σ ns obs nt ⊢ |={∅}=> stateI σ (ns + 1) obs nt),
      let _ : Iris.IrisGS_gen hlc Expr GF :=
        .mk (toStateInterp := ⟨stateI⟩) (fun _ => 0) forkPost mono;
      iprop(stateI m 0 [] 0 ∗ WP e @ Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }])
```

The state interpretation `stateI`, non-fork postcondition `forkPost` and
later-credit monotonicity proof `mono` are existential and remain abstract;
no invariant or ghost resource is assumed. The number-of-laters function is
pinned to `fun _ => 0` inside the `IrisGS_gen` witness. This pin is required
to combine the two pinned Iris laws: `wp_strong_adequacy_gen` takes
`numLaters : Nat → Nat` as a parameter outside its `Hwp` premise, whereas
`twp_total` binds `numLatersPerStep` existentially inside its premise.
Pinning `numLatersPerStep := fun _ => 0` lets the same `IrisGS_gen` witness
serve both `twp_total` and `wp_strong_adequacy_gen`. The selected adequacy
route is the no-fork adapter with the `SourceResult`-bearing value
`Val := SourceResult` and strong adequacy (`wp_strong_adequacy_gen` /
`adequate`), rather than a separate adapter record.

### Adequacy and strong normalization from `TWPFor`

- `adequate_of_TWPFor`: under `[Iris.InvGpreS GF]`,
  `TWPFor GF e m φ` yields
  `Iris.ProgramLogic.adequate Iris.Stuckness.NotStuck e m (fun r _ => φ r)`.
  The proof applies `wp_strong_adequacy_gen` with the pinned
  `numLaters := fun _ => 0` to any `NSteps` run from `([e], m)`, converts the
  total `WP` inside `TWPFor` to an ordinary `WP` with `Iris.twp.to_wp`, and
  discharges the adequacy conclusion.
- `adequate_running_of_TWPFor`: for a source state `s` and
  `TWPFor GF (Expr.runningExpr s) s.mem φ`, the conclusion strengthens the
  postcondition to `fun r σ => φ r ∧ σ = r.mem`. The conjunct `σ = r.mem` is
  proved from `erasedStepStar_singleton_inv` and `reachable_done_mem`.
- `adequate_noFork_of_adequate`: any `Iris.ProgramLogic.adequate s e m Q`
  transfers to `Iris.ProgramLogic.AdequateNoFork s e m Q`; the proof supplies
  the singleton-pool reachable invariant through
  `erasedStepStar_singleton_inv`, together with the result and not-stuck
  projections of adequacy.
- `stronglyNormalizing_of_TWPFor`: under `[Iris.InvGpreS GF]`,
  `TWPFor GF e m φ` yields
  `Relation.StronglyNormalizing Iris.ProgramLogic.Language.ErasedStep ([e], m)`.
  The proof instantiates `Iris.ProgramLogic.twp_total` with `NotStuck`, credit
  zero, `numLatersPerStep := fun _ => 0`, and supplies the total-WP premise
  directly from `TWPFor`, which absorbs the credit precondition `£ 0 -∗ WP`.

### Terminal extraction and frozen targets

`exists_done_of_adequateNoFork_sn` extracts a completed value by `Acc`
induction on strong normalization: given
`StronglyNormalizing ErasedStep ([e], m)`, `ConfigOK ([e], m)` and
`AdequateNoFork NotStuck e m Q`, it produces a `SourceResult` `r` with

```lean
Relation.ReflTransGen Iris.ProgramLogic.Language.ErasedStep
  ([e], m) ([Expr.done r], r.mem) ∧ Q r r.mem
```

The faulted and stuck cases are eliminated by `faulted_notStuck` and the
not-stuck obligation; a done configuration uses `ConfigOK` to identify the
physical memory with `r.mem`. `haltsTo_of_reachable_done` converts a reachable
`([Expr.done r], r.mem)` from a source state `s` into
`SHaltsTo s (.ret r.v r.mem)` through `haltsTo_iff_erasedStepStar`.

`run_of_TWPFor` takes `hfn : p.lookup entry = some f` and
`TWPFor GF (Expr.initExpr f p args) m φ`, and produces
`∃ r : SourceResult, Compare.Run p entry args m r ∧ φ r`. It derives
`adequate`, strong normalization and `AdequateNoFork` at the initial running
state, uses `ConfigOK`'s trivial running case, extracts the reachable done
result, and packages `Compare.Run`, which is the unchanged frozen definition
from `Compare.Shared.Statements`:

```lean
def Run (p : Program) (entry : String) (args : List Val) (m : Mem)
    (r : SourceResult) : Prop :=
  CReturns p entry args m r ∧ AllMaximalSourceRunsReturn p entry args m r
```

The `CReturns` conjunct is the returning run from `haltsTo_of_reachable_done`;
terminal uniqueness is `SHaltsTo_deterministic`, fault freedom comes from the
done outcome, and non-divergence is `SDiverges_not_halts`.

`verified_of_TWPFor` bridges a whole `SequentialContract` to the unchanged
frozen `Compare.Verified`:

```lean
theorem verified_of_TWPFor {GF : BundledGFunctors} [Iris.InvGpreS GF]
    {p : Program} {entry : String} {f : SFunc} {c : SequentialContract}
    (hfn : p.lookup entry = some f) (hfaults : c.faults = [])
    (hassumptions : c.assumptions = [])
    (h : ∀ args m, c.pre args m → TWPFor GF (Expr.initExpr f p args) m
      (fun r => c.post args m r.v r.mem ∧
        Compare.WithinFootprint m r.mem c.footprint)) :
    Compare.Verified p entry c
```

It proves `SequentialContract.Satisfies [] p entry` by giving, for every
precondition-satisfying input, the `CReturns` conjunct of the `Compare.Run`
witness (not the whole `Run`), the postcondition,
`Sealean.Contracts.agreesOutside m r.mem c.footprint` (the first conjunct of
`Compare.HeapAgreesOutside`, hence nested in `Compare.WithinFootprint`), fault
containment in `c.faults = []`, and visibility of every contract assumption in
the empty list `c.assumptions = []`. It proves `Compare.ContractFrame` by
transferring `Compare.WithinFootprint` to every returning run through
`SHaltsTo_deterministic` and by ruling out source faults through the
`AllMaximalSourceRunsReturn` conjunct. `Compare.Verified` is the unchanged frozen
target:

```lean
def Verified (p : Program) (entry : String) (c : SequentialContract) : Prop :=
  c.faults = [] ∧ c.assumptions = [] ∧ c.Satisfies [] p entry ∧
    ContractFrame p entry c
```

The single-thread statement is derived by
`Compare.Verified.toSingleThreadTheorem`, not added as a second target.
`TWPFor.mono` weakens the postcondition `φ` to `ψ` while preserving the
existential state interpretation and the pinned number-of-laters function.

## 4. Non-vacuity witness and controls

### Positive witness: `twoStmtProg` at entry `"twoStmt"`

The existing source program `twoStmtProg` (`twoStmtFunc` in
`Sealean.C.Source.Exec`, entry `"twoStmt"`) has a complete total-WP proof
under the singleton-memory state interpretation
`stateI σ _ _ _ := iprop(⌜σ = m⌝)`, with `forkPost := fun _ =>
iprop(True)` and `mono` from `Iris.fupd_intro`:

```lean
theorem twoStmt_TWPFor (args : List Val) (m : Mem) :
    TWPFor IrisGF (Expr.initExpr twoStmtFunc twoStmtProg args) m
      (fun r => r = ⟨.int 1, m⟩)
```

The proof unfolds the five memory-preserving source steps of `twoStmtFunc`
(first sequencing step, local declaration, second sequencing step, assignment
and return) through `SStep` rules and the private singleton-step
weakest-precondition helpers.
The two bridge theorems instantiate the adequacy route with the exact final
memory:

```lean
theorem twoStmt_Run_from_bridge (args : List Val) (m : Mem) :
    Compare.Run twoStmtProg "twoStmt" args m ⟨.int 1, m⟩

theorem twoStmt_Verified_from_bridge :
    Compare.Verified twoStmtProg "twoStmt"
      { pre := fun args m => args = [] ∧ m = Mem.empty
        post := fun _ _ _ _ => True
        footprint := Sealean.Contracts.Footprint.empty
        faults := []
        assumptions := [] }
```

`twoStmt_Run_from_bridge` yields the exact result `⟨.int 1, m⟩` for arbitrary
arguments and memory, and `twoStmt_Verified_from_bridge` discharges the
inline contract with empty footprint, faults and assumptions through
`verified_of_TWPFor` and `TWPFor.mono`, using `Compare.WithinFootprint.refl`
for the empty footprint.

### Fault control: `unresolvedProg`

`unresolvedFunc`/`unresolvedProg` from `Sealean.C.Source.Exec` supplies the
fault endpoint. `unresolved_faulted_star` records a finite `ErasedStep`
reduction from the running initial state at `Mem.empty` to
`([Expr.faulted .unboundVariable], Mem.empty)`, and `unresolved_faulted_reach`
records the same endpoint as an `NSteps 4` run. Because a faulted expression
is stuck and not a value, all three exclusions hold:

- `unresolved_not_adequate`: no `Q : SourceResult → Mem → Prop` satisfies
  `Iris.ProgramLogic.adequate Iris.Stuckness.NotStuck` at the initial
  expression and memory;
- `unresolved_not_TWPFor`: no `TWPFor` postcondition is provable at the
  initial expression and memory, for any `GF` with `[Iris.InvGpreS GF]`;
- `unresolved_no_Run`: no `r : SourceResult` satisfies
  `Compare.Run unresolvedProg "unresolved" [] Mem.empty r`, since
  `Compare.Run` requires fault freedom and `source_step_inhabited.2` gives the
  source fault.

### Stuck control: `stuckRetProg`

`stuckRetProg` is the single-function program of `stuckRetFunc`
(`name := "stuckRet"`, `ret := .u64`, `params := []`, `body := .ret none`);
returning `none` from a non-void return type has no `SStep`. The language
lemmas are `stuckRet_no_ssStep` (`∀ o, ¬ SStep (initState stuckRetFunc
stuckRetProg [] m) o`), `stuckRet_stuck` (the running configuration is
`Iris.ProgramLogic.PrimStep.Stuck`) and `stuckRet_not_halts` (no `SHaltsTo`
outcome). The adequacy controls are `stuckRet_not_adequate`,
`stuckRet_not_TWPFor` and `stuckRet_no_Run`: a non-void value-less return is
stuck, so it fails `NotStuck` adequacy, fails `TWPFor`, and is not a
`Compare.Run` for `"stuckRet"`.

### Divergence control: `spinProg`

`spinProg` (`spinFunc` in `Sealean.C.Source.SourceRun`, entry `"spin"`) has
the explicit self-loop state `spinLoopState`. `spin_first_step` reduces the
initial state to `spinLoopState` in one `ErasedStep`; `spin_loop_step` is the
self-loop `spinLoopState → spinLoopState`; `spin_infinite_chain` exhibits an
infinite `ErasedStep` chain from the initial configuration; and
`spin_not_stronglyNormalizing` rules out
`Relation.StronglyNormalizing ErasedStep` for that configuration. The
adequacy controls are `spin_not_TWPFor` (contradicting
`stronglyNormalizing_of_TWPFor`) and `spin_no_Run` (ruling out
`Compare.Run spinProg "spin" [] Mem.empty r` through `spin_not_halts`).

## 5. Resolved choices and scope limits

### Resolved choices

- **State and expression representation.** `State` is the physical `Mem`; a
  running `Expr` carries `env`, `prog`, `retTy`, `stmt` and `k` only, and
  `Expr.toSState` reconstructs `SState` together with the physical memory. No
  memory field is duplicated in `Expr`, and no second state type is
  introduced.
- **Value and adapter shape.** `Val` is `SourceResult` itself. Only `.done r`
  is a value; `.running` and `.faulted` are not. The adapter therefore carries
  the exact source return value and memory in the returned value, and its
  memory component equals the physical terminal memory by
  `reachable_done_mem` / `ConfigOK`.
- **Continuation handling.** Only the identity `Language.Context` is used.
  Source continuation steps are existing `SStep` rules, not instances of an
  invented expression-fill context.
- **Adequacy route.** The no-fork adapter with `SourceResult`-bearing value and
  strong adequacy is used; `TWPFor` pins `numLatersPerStep := fun _ => 0` and
  keeps `stateI`, `forkPost` and `mono` existential so the same `IrisGS_gen`
  witness satisfies both `twp_total` and `wp_strong_adequacy_gen`.
- **Fault final memory.** Because `SOutcome.fault` carries no memory and faults
  can follow allocation or writes, fault correspondence exposes the pre-fault
  memory existentially while return correspondence pins the carried return
  memory exactly.
- **Non-vacuity state interpretation.** For `twoStmt`, the existential
  `stateI` is the singleton-memory predicate `σ = m`; this ties the weakest
  precondition to the initial memory so the exact final memory and empty
  footprint obligations are provable, while the generic bridge keeps `stateI`
  abstract.

### Scope limits

- No heap interpretation is defined here. `StateInterp` remains abstract
  inside `TWPFor`; the physical heap interpretation, owned fragments and
  concrete TWP rules belong to the planned next comparison modules
  `Compare.Iris.StateInterp` and `Compare.Iris.TWP`.
- No new executable language, state model or evaluation relation is
  introduced. `SState`, `SOutcome`, `SStep`, `SResume`, `SResumeRet`,
  `SRunN`, `SHaltsTo`, `SDiverges`, `initState` and `SourceResult` are reused
  from `Sealean.C.Source`.
- The instance adds no `externCall`, address-allocation, concurrency, forked
  thread, observation or callback semantics beyond what
  `Sealean.C.Source.Exec` already defines; observations are `List Empty` and
  every `PrimStepRel` transition produces an empty forked-thread list.
- No compiler, lowering or runtime claim is made, and the separate compiled
  execution and C source-binding trust boundaries of the comparison are
  unchanged.

## 6. Allowed-axiom report and observed evidence

### Axioms and forbidden constructs

The axiom census reports `#print axioms` for 58 theorems: 38 in
`Language.lean` and 20 in `Adequacy.lean`. Every reported dependency is a
subset of `{propext, Classical.choice, Quot.sound}`, with no `sorryAx`:

- in `Language.lean`, `Expr.initExpr_eq_runningExpr` depends on no axioms,
  `Expr.toSState_eq_some_iff`, `Expr.toSState_initExpr` and
  `Expr.toVal_eq_some_iff` depend only on `propext`, and the remaining 34
  theorems depend on `[propext, Classical.choice, Quot.sound]`;
- in `Adequacy.lean`, all 20 theorems depend on
  `[propext, Classical.choice, Quot.sound]`.

Neither module contains `sorry`, `admit`, `native_decide` or an `axiom`
declaration. The build and axiom reports contain no `sorry` or `sorryAx`
warning or dependency.

### Source digests and toolchain pins

Both proof receipts bind the current module bytes, with `target := compare`
and toolchain `leanprover/lean4:v4.35.0` (the same Lean version as the root
`lean-toolchain` and the pinned `iris-lean` v4.35.0 dependency at commit
`9a4ae0df7ea421267d6cbed9496a3845dd14e1e1`):

| Module | SHA-256 | Receipt build completion |
| --- | --- | --- |
| `experiments/compare/Compare/Iris/Language.lean` | `021251816db51a130e30d3fe29a2a5f8cc6b807f2b3021038922765dc729efdf` | `Build completed successfully (230 jobs).` |
| `experiments/compare/Compare/Iris/Adequacy.lean` | `f21127c0c3d449320d69686d5f31314e2e04ccc7a7ffe28793816b6ef2bff040` | `Build completed successfully (256 jobs).` |

Both receipts record fresh completed build provenance with 38 and 20
`#print axioms` assumptions respectively.

### Observed build and probe results

The comparison package builds the two modules from `experiments/compare`
under the repository's pinned dev shell:

```sh
nix develop "path:$PWD" -c bash -c 'cd experiments/compare && lake build Compare.Iris.Language Compare.Iris.Adequacy'
```

The recorded build of both modules reports `Built Compare.Iris.Language (1.7s)`,
`Built Compare.Iris.Adequacy (1.6s)` and
`Build completed successfully (256 jobs).` Neither module produces a `sorry`
or `sorryAx` diagnostic.

A compile probe over the pinned `iris-lean` v4.35.0 package recorded exact
types and axiom dependencies for the selected Iris declarations used by the
instance and the bridge: `ToVal`, `PrimStep`, `Language`,
`Language.Step`, `Language.NSteps`, `Language.ErasedStep`,
`Language.erasedStep_nSteps`, `Language.Context`,
`Language.instContext_id`, `StateInterp`, `IrisGS_gen`, `wp_unfold`,
`twp.unfold`, `twp.induction`, `twp.value_fupd'`, `twp.strong_mono`,
`twp.bind`, `twp.to_wp`, `twp_total`, `wp_not_stuck`,
`wp_strong_adequacy_gen`, `wp_adequacy_gen`, `adequate`, `AdequateNoFork`,
`adequateNoFork_step`, `Stuckness`, `Relation.StronglyNormalizing`,
`InvGpreS`, `InvGS_gen`, `WsatGpreS` and `LcGpreS`. Every probed axiom report
is within `{propext, Classical.choice, Quot.sound}` and contains no
`sorryAx`; `adequateNoFork_step` depends on no axioms. The 58-theorem axiom
probe reports no excess axiom and no `sorryAx`.

No root package, `Sealean/**`, `Compare/Shared/**`, package-pin or root
build-and-axiom-gate change accompanies the two modules and this page.
