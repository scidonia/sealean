# Correspondence, falsification and final type checks

This page records the correspondence layer outside the two comparison arms,
the counterexamples that refute the unrestricted unary converse and the safety
failures, and the final type-check module that ascribes both arms to the same
frozen statements, exercises the W2 Ring controls and reports assumptions in:

- [`experiments/compare/Compare/Results/Correspondence.lean`](../../../experiments/compare/Compare/Results/Correspondence.lean);
- [`experiments/compare/Compare/Results/Counterexamples.lean`](../../../experiments/compare/Compare/Results/Counterexamples.lean);
- [`experiments/compare/Compare/Checks.lean`](../../../experiments/compare/Compare/Checks.lean).

The three modules form a layer outside both arms over SeaLean's existing C
source semantics, the frozen shared comparison foundation and the two existing
arm modules. They introduce no second executable language, state model,
evaluation relation, heap, contract semantics or `TWPFor` instantiation, and
they add no C fixture. Every declaration described here is in namespace
`Compare.Results` for the two Results modules or namespace `Compare.Checks`
for `Compare/Checks.lean`; names are unqualified in their namespace while
module paths remain `Compare.Results.*` and `Compare.Checks`.

The page consumes unchanged the CTT procedure and rule vocabulary of
`Compare.CTT.Proc`, `Compare.CTT.Rules`, `Compare.CTT.Loop`,
`Compare.CTT.Fifo.Abstract`, `Compare.CTT.Fifo.Client`, `Compare.CTT.Fifo.Replace`
and the frozen CTT examples; the Iris adequacy, state-interpretation,
relational, loop and FIFO vocabulary of `Compare.Iris.Adequacy`,
`Compare.Iris.StateInterp`, `Compare.Iris.SpecMachine`, `Compare.Iris.TWP`,
`Compare.Iris.Rel`, `Compare.Iris.Loop`, `Compare.Iris.Fifo.Abstract`,
`Compare.Iris.Fifo.Client`, `Compare.Iris.Fifo.Replace` and the frozen Iris
examples; and the shared statements, low-level memory vocabulary, workload
descriptors, source bindings and emitted-program pins of `Compare.Shared`.
The shared foundation is recorded in
[the frozen shared statements and source bindings page](statements.md), the
two arms in [the CTT Ring page](w2-ring-ctt.md),
[the Iris Ring page](w2-ring-iris.md), [the W0 CTT page](w0-ctt.md),
[the W0 Iris page](w0-iris.md), [the W1 CTT page](w1-ctt.md),
[the W1 Iris page](w1-iris.md), [the W2 Shift CTT page](w2-shift-ctt.md) and
[the W2 Shift Iris page](w2-shift-iris.md); the Iris theory is recorded in
[the Iris language page](iris-language.md) and
[the sequential ReLoC adaptation page](relo-adaptation.md). The layer belongs
to the correspondence, falsification and final type-check entry of the
[comparison roadmap](../ROADMAP.md).

## 1. Purpose, scope, trust boundaries and exact imports

### Modules, namespaces and roles

`Compare.Results.Correspondence` in
`experiments/compare/Compare/Results/Correspondence.lean` defines the two
public statement shapes `UnaryPublic` and `CommonObservation`, proves the
unary correspondence theorems for both arms and the frozen `Compare.Verified`
target, proves the common observational theorems from both binary judgments,
states and derives sufficient conditions for equality from unary proofs, and
checks framing with dependent sequencing and iteration. It is outside both
arms and imports both.

`Compare.Results.Counterexamples` in
`experiments/compare/Compare/Results/Counterexamples.lean` proves the unary
converse refutation, rejects overlapping ownership, hidden reads,
restoration-only writes and forged tokens, and refutes total correctness on
the admitted diverging call `spin`. It imports `Compare.Results.Correspondence`
plus arm and shared foundations.

`Compare.Checks` in `experiments/compare/Compare/Checks.lean` defines the
frozen contracts and conclusions shared by both arms, ascribes both arms'
results to identical frozen statements, exercises the N=3 wrong-tail mutation
and the full-push and empty-pop controls for both arms, ascribes the
correspondence, framing and falsification results, separates syntactic
rejection from semantic counterexamples and from unbounded divergence, and
contains the `#print axioms` report.

All three modules open `Compare`, `Sealean`, `Sealean.C.Source`,
`Sealean.Contracts` and `Sealean.External`; `_root_.Iris` qualification appears
only where needed.

### Exact written imports

`Compare.Results.Correspondence` imports:

```lean
import Compare.CTT.Proc
import Compare.CTT.Rules
import Compare.CTT.Loop
import Compare.CTT.Fifo.Abstract
import Compare.CTT.Fifo.Client
import Compare.CTT.Fifo.Replace
import Compare.CTT.Examples.W0
import Compare.CTT.Examples.W1
import Compare.Iris.Adequacy
import Compare.Iris.StateInterp
import Compare.Iris.Loop
import Compare.Iris.Rel
import Compare.Iris.Fifo.Abstract
import Compare.Iris.Fifo.Client
import Compare.Iris.Fifo.Replace
import Compare.Iris.Examples.W0
import Compare.Iris.Examples.W1
import Compare.Shared.Statements
import Compare.Shared.LowLevel
import Compare.Shared.Workloads
import Compare.Shared.SourceBinding
import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun
import Sealean.C.Source.Compose
import Sealean.Contracts.Footprint
import Sealean.Contracts.Assertion
import Sealean.External.Compose
```

`Compare.Results.Counterexamples` imports:

```lean
import Compare.Results.Correspondence
import Compare.CTT.Rules
import Compare.Iris.StateInterp
import Compare.Iris.SpecMachine
import Compare.Iris.TWP
import Compare.Iris.Rel
import Compare.Iris.Adequacy
import Compare.Shared.Statements
import Compare.Shared.LowLevel
import Compare.Shared.Workloads
import Compare.Shared.SourceBinding
import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun
import Sealean.C.Source.Progress
import Sealean.Contracts.Footprint
import Sealean.Contracts.Assertion
import Sealean.External.Compose
```

`Compare.Checks` imports:

```lean
import Compare.Results.Correspondence
import Compare.Results.Counterexamples
import Compare.CTT.Checks
import Compare.Iris.Checks
import Compare.CTT.Fifo.Abstract
import Compare.CTT.Fifo.Ring
import Compare.CTT.Fifo.Replace
import Compare.Iris.Fifo.Abstract
import Compare.Iris.Fifo.Ring
import Compare.Iris.Fifo.Replace
import Compare.CTT.Examples.W0
import Compare.CTT.Examples.W1
import Compare.Iris.Examples.W0
import Compare.Iris.Examples.W1
import Compare.Shared.Statements
import Compare.Shared.LowLevel
import Compare.Shared.Workloads
import Compare.Shared.SourceBinding
import Compare.Shared.Coverage
import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun
import Sealean.C.Source.Progress
import Sealean.Contracts.Footprint
import Sealean.Contracts.Assertion
import Sealean.External.Compose
```

Imports are transitive in Lean. The import direction preserves arm
independence: no CTT or Iris arm module imports `Compare.Results`,
`Compare.Checks` or the other arm, and no Iris arm module imports
`Compare.CTT`. Only the Results and Checks modules cross the arm boundary.

### Scope and trust boundaries

- **Source semantics are consumed, not redefined.** Every statement is over
  `Sealean.C.Source`, `Sealean.Contracts`, `Sealean.External` and the frozen
  `Compare.Shared` vocabulary: `Program`, `SFunc`, `SStmt`, `SCont`, `SState`,
  `SOutcome`, `SStep`, `SResume`, `SResumeRet`, `SRunN`, `SHaltsTo`,
  `SDiverges`, `initState`, `evalExpr`, `evalCond`, `storeLValue`, `Env`,
  `Mem`, `Val`, `Footprint`, `WithinFootprint`, `Compare.Run`,
  `Compare.Verified`, `Compare.RelatedInputs`, `Compare.RelatedOutputs`,
  `Compare.RelatedRuns`, `AdmissionWitness`, `Placement`, `Region`,
  `Placement.WellFormed` and `Placement.Valid`.
- **Arm vocabulary is consumed, not redeclared.** The CTT `Procedure`,
  `ContractTyping`, `CType.Member`, `ProcPairRel`, `Package.Rel`,
  `rule_frame`, `bindDepType`/`bindDepFunc`/`bindDepProg`,
  `bind_dependent_example`, `countdownType`/`countdownEnv`/`countdownCond`/
  `countdownBody`, `countdown_loop_member`, `ringWrongTailIndex`,
  `ringWrongTailMem`, `ringWitnessMem`, `ringFifoRep`, `w2SlotWord`,
  `ring_wrong_tail_mutation_rejected`, `ring_full_push_control` and
  `ring_empty_pop_control` come unchanged from the CTT modules. The Iris
  `Expr`, `TWPFor`, `Refines`, `RefinesBoth`, `UnarySpec`, `RelTrace`,
  `RelTraceF`, `RelIterSim`, `StepAccess`, `ExprReads`, `CondReads`,
  `AgreesOn`, `BlockShapeAgree`, `FramedOn`, `RightToken`, `RightTerminal`,
  `retOnlyMachine`, `forged_right_token_rejected`,
  `forged_right_config_no_refines_terminal`, `relTrace_seq_left`,
  `relTraceF_frame`, `relIterSim_adequacy`, `stepAccess_loop_true`,
  `ring_wrong_tail_mutation_rejected`, `ring_full_push_control` and
  `ring_empty_pop_control` come unchanged from the Iris modules.
- **No second semantics or new object language.** No second executable
  language, state model, heap, evaluation relation, resource PCM or `TWPFor`
  instantiation is introduced. No new C fixture is added and no
  `candidateProgram` invocation is introduced.
- **No compiler, lowering or full C type system claim.** No compiler, loader,
  LLVM, ABI, lowering, runtime or performance correspondence is asserted. The
  shared source-binding trust boundary in
  [the shared statements page](statements.md) applies unchanged: emitted
  programs are kernel-checked source terms, and separate compiled execution is
  outside this claim. The CTT memberships are semantic implications for named
  source functions and statement shapes, not a complete syntactic C type
  system.
- **No concurrency or contextual refinement.** No concurrency, weak memory,
  dynamic allocation, callback or general contextual refinement claim is made.
- **Frozen-file boundary.** The three modules and this page are the only
  files added by this layer. `Compare.Shared`, `Compare/CTT`, `Compare/Iris`,
  the G3 and G4 freeze manifests, the C fixtures, the comparison scripts, the
  root Lake files, the toolchain file and the root sources remain unchanged.
- **Axiom policy.** Only `propext`, `Classical.choice` and `Quot.sound` are
  permitted; `sorryAx` is forbidden, and the three modules contain no `sorry`,
  `admit`, `native_decide` or new `axiom`.

## 2. Unary correspondence

### The unary public statement

```lean
def UnaryPublic (p : Program) (entry : String) (pre : List Val → Mem → Prop)
    (post : List Val → Mem → Val → Mem → Prop) (fp : Footprint) : Prop :=
  ∀ args m, pre args m →
    ∃ r : SourceResult, Compare.Run p entry args m r ∧
      post args m r.v r.mem ∧ WithinFootprint m r.mem fp
```

`UnaryPublic p entry pre post fp` says every call satisfying the precondition
has a returning `Compare.Run` witness whose result meets the postcondition and
whose ending memory lies inside `fp`. It is the common unary statement shared
by the CTT and Iris correspondence theorems; it introduces no contract
semantics beyond `Compare.Run` and `WithinFootprint`.

### Bridge from the frozen verified target

```lean
theorem verified_unary {p : Program} {entry : String} {c : SequentialContract}
    (h : Compare.Verified p entry c) :
    UnaryPublic p entry c.pre c.post c.footprint
```

`verified_unary` turns the frozen `Compare.Verified` target into the unary
public statement. The proof obtains the returning run and postcondition from
`Compare.Verified.satisfies`, derives the `Compare.Run` witness through
`Compare.Verified.toSingleThreadTheorem` and `SingleThreadTheorem.iff_run`,
identifies the two results by deterministic halting (`SHaltsTo_deterministic`),
and discharges `WithinFootprint` from the `ContractFrame` conjunct of
`Compare.Verified`. Both arms' frozen `Compare.Verified` targets therefore
already imply their matching unary public statement; the two arm-specific
implication theorems below are stated over the arm judgments.

### CTT membership implications

```lean
theorem ctt_membership_unary {P : Compare.CTT.Procedure}
    {c : SequentialContract} (h : Compare.CTT.ContractTyping P c) :
    UnaryPublic P.prog P.entry c.pre c.post c.footprint
```

`ctt_membership_unary` follows from
`Compare.CTT.membership_implies_verified` and `verified_unary`: CTT
`ContractTyping` for a `Procedure` implies its unary public statement.

```lean
theorem ctt_member_unary_at {p : Program} {entry : String} {f : SFunc}
    {T : Compare.CTT.CType} {args : List Val} {m : Mem}
    (hlookup : p.lookup entry = some f) (h : T.Member (initState f p args m)) :
    ∃ r : SourceResult, Compare.Run p entry args m r ∧
      T.post (initState f p args m) r.v r.mem ∧ WithinFootprint m r.mem T.fp
```

`ctt_member_unary_at` is the pointwise form over a single `CType.Member`
judgment at an initial state. From the `CType.Member` fields it extracts the
halting run, postcondition and footprint, and `Compare.CTT.run_of_halts`
converts the halting run into `Compare.Run`. It does not require a
`Procedure` or a `ContractTyping` derivation.

### Iris total-verification implication

```lean
theorem iris_total_verification_unary {GF : _root_.Iris.BundledGFunctors}
    [_root_.Iris.InvGpreS GF] {p : Program} {entry : String} {f : SFunc}
    {c : SequentialContract} (hfn : p.lookup entry = some f)
    (h : ∀ args m, c.pre args m →
      Compare.Iris.TWPFor GF (Compare.Iris.Expr.initExpr f p args) m
        (fun r => c.post args m r.v r.mem ∧ WithinFootprint m r.mem c.footprint)) :
    UnaryPublic p entry c.pre c.post c.footprint
```

`iris_total_verification_unary` applies `Compare.Iris.run_of_TWPFor` adequacy
to a `TWPFor` total verification of the initialised entry expression for every
precondition-satisfying input, producing the `Compare.Run` witness together
with the postcondition and footprint. It is parameterised over a bundled
goal functor `GF` with `InvGpreS GF`; no arm-specific goal functor
instantiation is introduced in this module.

## 3. Common observational theorem and binary judgments

### The common observational statement

```lean
def CommonObservation (L R : Program) (left right : String)
    (Rin : List Val → Mem → List Val → Mem → Prop)
    (decode : Val → Option Nat) : Prop :=
  ∀ a m b n, Rin a m b n →
    ∃ r t : SourceResult, Compare.Run L left a m r ∧ Compare.Run R right b n t ∧
      decode r.v = decode t.v
```

`CommonObservation L R left right Rin decode` says every `Rin`-related pair of
inputs has paired `Compare.Run` witnesses on the left and right programs whose
return values agree after decoding. The input relation `Rin` and the decoder
`decode` are parameters, matching `Compare.RelatedOutputs`'s `decode` component
and `Compare.Iris.refines_decoded_eq`. The predicate does not by itself claim
`Compare.RelatedRuns` or any footprint or output relation beyond the hypotheses
used to derive it.

### CTT binary judgment

`common_observation_ctt_pair` unpacks the CTT pair relation:

```lean
theorem common_observation_ctt_pair {Obs : Type}
    {P Q : Compare.CTT.Procedure} {Out : Compare.CTT.OutputSpec Obs}
    {x y : Compare.CTT.Config} (h : Compare.CTT.ProcPairRel P Q Out x y) :
    ∃ r t : SourceResult, P.Run x.args x.mem r ∧ Q.Run y.args y.mem t ∧
      Out.rel x.args x.mem r.v r.mem ∧ Out.rel y.args y.mem t.v t.mem ∧
      Out.observe r = Out.observe t
```

It exposes the paired runs (with `P.Run` and `Q.Run` definitionally
`Compare.Run`), the output relation on both sides and equal public observation
`Out.observe r = Out.observe t`. No admission hypothesis is needed at this
pair level because the judgment is already over two `Procedure` runs.

`ctt_binary_common_observation` derives `CommonObservation` from the package
relation:

```lean
theorem ctt_binary_common_observation {ι : Type}
    {InOf : ι → Compare.CTT.PER Compare.CTT.Config}
    {OutOf : ι → Compare.CTT.OutputSpec (Option Nat)}
    {P Q : Compare.CTT.Package ι}
    (h : Compare.CTT.Package.Rel InOf OutOf P Q) (i : ι)
    {L R : Program} {left right : String} {sigL sigR : List STy × STy}
    (hL : (P.proc i).prog = L) (hle : (P.proc i).entry = left)
    (hR : (Q.proc i).prog = R) (hre : (Q.proc i).entry = right)
    (hAdmL : AdmissionWitness L left sigL) (hAdmR : AdmissionWitness R right sigR)
    (Rin : List Val → Mem → List Val → Mem → Prop)
    (hRin : ∀ a m b n, Rin a m b n →
      (InOf i).rel ⟨a, m, Footprint.empty⟩ ⟨b, n, Footprint.empty⟩)
    (decode : Val → Option Nat) (hObs : ∀ r : SourceResult, (OutOf i).observe r = decode r.v) :
    CommonObservation L R left right Rin decode
```

The proof applies the package relation at index `i` to empty config frames,
re-indexes the paired runs to `L`, `left` and `R`, `right` using the program
and entry equalities, and replaces `OutOf i` observation equality by decode
equality using `hObs` on both results. The admitted-program hypotheses are
stated as `AdmissionWitness` arguments.

### Iris binary judgment

```lean
theorem iris_binary_common_observation {L R : Program} {left right : String}
    {sigL sigR : List STy × STy} (hAdmL : AdmissionWitness L left sigL)
    (hAdmR : AdmissionWitness R right sigR)
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop}
    (h : Compare.Iris.Refines L R left right Rin Ψ)
    (decode : Val → Option Nat)
    (hΨ : ∀ a m b n r t, Rin a m b n → Ψ a m b n r t → decode r.v = decode t.v) :
    CommonObservation L R left right Rin decode
```

`iris_binary_common_observation` applies `Compare.Iris.refines_decoded_eq` to
`Refines L R left right Rin Ψ` under `hΨ`, which makes the output relation
imply equal decoded return values. The admitted-program hypotheses are stated
as `AdmissionWitness` arguments.

### Non-vacuity witness

```lean
theorem common_observation_twoStmt :
    CommonObservation twoStmtProg twoStmtProg "twoStmt" "twoStmt"
      (fun _ _ _ _ => True)
      (fun v => match v with | .int x => some x.toNat | _ => none)
```

`common_observation_twoStmt` instantiates `CommonObservation` on the existing
tiny program `twoStmtProg` with entry `"twoStmt"` on both sides, the true
input relation and the integer-decoding function. The witnesses are
`⟨.int 1, m⟩` and `⟨.int 1, n⟩` from `Compare.twoStmtRun_any`, whose decoded
values agree by reflexivity. It is a non-benchmark witness for the predicate,
not an additional verification result over a benchmark program.

## 4. Unary converse and sufficient conditions for equality

### The counterexample pair

The second program is a literal source term returning `.int 2` without memory
writes:

```lean
def constTwoFunc : SFunc :=
  { name := "const2", ret := STy.u32, params := [],
    body := SStmt.ret (some (SExpr.num 2 STy.int)) }

def constTwoProg : Program := { funcs := [constTwoFunc] }
```

`constTwo_halts` proves `SHaltsTo` from
`initState constTwoFunc constTwoProg args m` to `(.ret (.int 2) m)` for every
argument list and memory, and `constTwo_run_any`
converts it through `Compare.CTT.run_of_halts` into
`Compare.Run constTwoProg "const2" args m ⟨.int 2, m⟩`. The existing
`twoStmtProg` returns `.int 1` for arbitrary inputs via
`Compare.twoStmtRun_any`.

Both programs satisfy the same trivial unary public statement:

```lean
theorem twoStmt_unary :
    UnaryPublic twoStmtProg "twoStmt" (fun _ _ => True)
      (fun _ _ _ _ => True) Footprint.empty

theorem constTwo_unary :
    UnaryPublic constTwoProg "const2" (fun _ _ => True)
      (fun _ _ _ _ => True) Footprint.empty
```

### Unrestricted unary converse refuted

```lean
theorem unary_converse_refuted :
    UnaryPublic twoStmtProg "twoStmt" (fun _ _ => True) (fun _ _ _ _ => True)
      Footprint.empty ∧
    UnaryPublic constTwoProg "const2" (fun _ _ => True) (fun _ _ _ _ => True)
      Footprint.empty ∧
    ¬ CommonObservation twoStmtProg constTwoProg "twoStmt" "const2"
      (fun _ _ _ _ => True)
      (fun v => match v with | .int x => some x.toNat | _ => none)
```

`unary_converse_refuted` assumes `CommonObservation ...` and applies it to
`[]`, `Mem.empty`, `[]`, `Mem.empty`. Determinism of halting runs
(`SHaltsTo_deterministic`) forces the left result to be `⟨.int 1, Mem.empty⟩`
and the right result to be `⟨.int 2, Mem.empty⟩`, whose decoded values
`some 1` and `some 2` are different. The trivial postcondition `True` and
empty footprint hold on both sides, so the unrestricted unary converse
"unary proofs on both sides imply the common observational theorem" is false
without additional matching conditions.

### Sufficient conditions for equality from unary proofs

```lean
theorem unary_equality_sufficient {L R : Program} {left right : String}
    {sigL sigR : List STy × STy} (hAdmL : AdmissionWitness L left sigL)
    (hAdmR : AdmissionWitness R right sigR)
    {preL preR : List Val → Mem → Prop}
    {postL postR : List Val → Mem → Val → Mem → Prop}
    {fpL fpR : Footprint}
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {decode : Val → Option Nat}
    (hL : UnaryPublic L left preL postL fpL)
    (hR : UnaryPublic R right preR postR fpR)
    (hPre : ∀ a m b n, Rin a m b n → preL a m ∧ preR b n)
    (hPost : ∀ a m b n (r t : SourceResult), Rin a m b n → postL a m r.v r.mem →
      postR b n t.v t.mem → decode r.v = decode t.v) :
    CommonObservation L R left right Rin decode
```

`unary_equality_sufficient` states the sufficient conditions directly on
`UnaryPublic`: the input relation must imply both preconditions (`hPre`), and
under a related input pair, both postconditions must imply equal decoded
return values (`hPost`). The proof uses `hL` and `hR` to obtain the runs and
`hPost` to obtain decode agreement. The negative example above violates
`hPost`: `post := True` on both sides cannot imply equal decoding.

Two Iris corollaries derive the same conclusion from Iris unary
realizations and two-sided refinement:

```lean
theorem iris_unary_lifting_common {L R : Program} {left right : String}
    {sigL sigR : List STy × STy} (hAdmL : AdmissionWitness L left sigL)
    (hAdmR : AdmissionWitness R right sigR)
    {SL SR : Compare.Iris.UnarySpec}
    (hL : SL.RealizedBy L left) (hR : SR.RealizedBy R right)
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {decode : Val → Option Nat}
    (hPre : ∀ a m b n, Rin a m b n → SL.pre a m ∧ SR.pre b n)
    (hPost : ∀ a m b n r t, SL.post a m r → SR.post b n t → decode r.v = decode t.v) :
    CommonObservation L R left right Rin decode

theorem iris_refines_both_common_observation {L R : Program} {left right : String}
    {Rin : List Val → Mem → List Val → Mem → Prop}
    {Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop}
    (h : Compare.Iris.RefinesBoth L R left right Rin Ψ)
    {decode : Val → Option Nat}
    (hΨ : ∀ a m b n r t, Rin a m b n → Ψ a m b n r t → decode r.v = decode t.v) :
    CommonObservation L R left right Rin decode ∧
      CommonObservation R L right left (fun b n a m => Rin a m b n) decode
```

`iris_unary_lifting_common` calls `Compare.Iris.unary_lifting_compare` with
`Ψ := fun _ _ _ _ r t => decode r.v = decode t.v`, taking the two
`UnarySpec.RealizedBy` realizations and matching `hPre`/`hPost`.
`iris_refines_both_common_observation` uses `RefinesBoth` and
`Compare.Iris.refines_adequate` in each direction, producing the forward
`CommonObservation` and the reverse relation `fun b n a m => Rin a m b n`.
The negative counterexample and the positive sufficient conditions are
complementary; none of these theorems claims that unary proofs alone imply
relational equality.

## 5. Framing with dependent sequencing and iteration

### CTT framing checks

```lean
theorem ctt_frame_dependent_sequence (n : Nat) (hn : n < 2 ^ 31) (F : Footprint) :
    ({ (Compare.CTT.bindDepType n) with
        fp := (Compare.CTT.bindDepType n).fp.union F }).Member
      (initState (Compare.CTT.bindDepFunc n) (Compare.CTT.bindDepProg n) [] Mem.empty)

theorem ctt_frame_iteration (start : Nat) (F : Footprint) :
    ({ (Compare.CTT.countdownType) with
        fp := Compare.CTT.countdownType.fp.union F }).Member
      ⟨Compare.CTT.countdownEnv start, Mem.empty, { funcs := [] }, STy.void,
        .loop Compare.CTT.countdownCond Compare.CTT.countdownBody,
        .seq (.ret none) .stop⟩
```

`ctt_frame_dependent_sequence` applies `Compare.CTT.rule_frame` to
`Compare.CTT.bind_dependent_example n hn`, whose program is the dependent
sequence `decl x := n; decl y := x + 1; ret y` under `bindDepType n`. It
checks that extending the type footprint by an arbitrary `F` via union is
preserved. `ctt_frame_iteration` applies `Compare.CTT.rule_frame` to
`Compare.CTT.countdown_loop_member start` with the ghost-ranked loop
`countdownType`/`countdownCond`/`countdownBody`, checking the same frame
extension for iteration. Both are checks of the existing sound `rule_frame`,
`rule_let` and loop rule; no new rule is introduced.

### Iris framing checks

```lean
theorem iris_frame_dependent_sequence {M : Compare.Iris.SpecMachine}
    {Ψ : SourceResult → SourceResult → Prop}
    {env : Env} {m : Mem} {p : Program} {retTy : STy}
    {a b : SStmt} {k : SCont} {tok : Compare.Iris.RightToken M}
    (h : Compare.Iris.RelTrace M Ψ ⟨env, m, p, retTy, a, .seq b k⟩ tok) :
    Compare.Iris.RelTrace M Ψ ⟨env, m, p, retTy, .seq a b, k⟩ tok

theorem iris_frame_third_resource {M : Compare.Iris.SpecMachine}
    {F : Footprint} {Ψ : SourceResult → SourceResult → Prop}
    {sL : SState} {tok : Compare.Iris.RightToken M} {P : Mem → Prop}
    (h : Compare.Iris.RelTraceF M F Ψ sL tok) (hP : Compare.Iris.FramedOn P F)
    (hpre : P sL.mem ∧ P tok.config.state.mem) :
    Compare.Iris.RelTrace M (fun rL rR => Ψ rL rR ∧ P rL.mem ∧ P rR.mem) sL tok

theorem iris_frame_iteration {M : Compare.Iris.SpecMachine}
    {Ψ : SourceResult → SourceResult → Prop}
    {μ : SState → Compare.Iris.RightToken M → Nat}
    {sL : SState} {tok : Compare.Iris.RightToken M}
    (h : Compare.Iris.RelIterSim M Ψ μ sL tok) :
    ∃ rL rR : SourceResult, SHaltsTo sL (.ret rL.v rL.mem) ∧
      Compare.Iris.RightTerminal tok rR ∧ Ψ rL rR
```

`iris_frame_dependent_sequence` exposes `Compare.Iris.relTrace_seq_left`: a
dependent sequencing step through a source continuation `k` is preserved when
the left statement is joined as `.seq a b` under the same continuation.
`iris_frame_third_resource` exposes `Compare.Iris.relTraceF_frame`: a framed
relational trace `RelTraceF M F Ψ sL tok` with a `FramedOn P F` predicate and
initial framing of both memories yields `RelTrace` whose relation conjoins
`Ψ` with `P` on both final memories. `iris_frame_iteration` exposes
`Compare.Iris.relIterSim_adequacy`: a relational iteration simulation yields
paired halting results `rL`, `rR` with a `RightTerminal` right token and the
related outcome `Ψ rL rR`.

The loop-guard access check is Type-valued:

```lean
def iris_loop_access {p : Program} {retTy : STy} {c : SExpr}
    {body : SStmt} {k : SCont} {env : Env} {m : Mem} {R : Footprint}
    (h : evalCond env m c = .ok true) (hreads : Compare.Iris.CondReads env m c R) :
    Compare.Iris.StepAccess (Compare.Iris.loopHeadState p retTy c body k env m)
      (.step (Compare.Iris.loopBodyState p retTy c body k env m))
```

`iris_loop_access` wraps `Compare.Iris.stepAccess_loop_true`, giving the
read-confinement `StepAccess` certificate for entering a loop body when the
guard evaluates to `.ok true` under `CondReads env m c R`. It is declared with
`def`, not `theorem`, because `Compare.Iris.StepAccess` is a Type-valued
structure whose `reads` and `writes` fields are `Footprint` values, so the
conclusion is not a proposition; the type and proof term are otherwise the
intended statement.

### Checks ascriptions

`Compare.Checks` ascribes each check at the same type:

- `check_ctt_bind_dependent` (`Compare.CTT.bind_dependent_example`);
- `check_ctt_countdown_loop` (`Compare.CTT.countdown_loop_member`);
- `check_ctt_frame_dependent_sequence` and `check_ctt_frame_iteration`
  (Results CTT frame checks);
- `check_iris_frame_dependent_sequence`, `check_iris_frame_third_resource`,
  `check_iris_frame_iteration` (Results Iris frame checks);
- `def check_iris_loop_access` (Results `iris_loop_access`, the matching
  Type-valued `def`).

## 6. Falsification and safety counterexamples

### Overlapping ownership

```lean
def overlapPlacement : Placement :=
  { writable := [⟨1, 0, 4⟩, ⟨1, 2, 4⟩], readable := [], scratch := [] }

theorem overlap_rejected :
    ¬ overlapPlacement.WellFormed ∧ ∀ m : Mem, ¬ overlapPlacement.Valid m
```

The two writable regions `⟨1, 0, 4⟩` and `⟨1, 2, 4⟩` both cover block 1
offsets 2 and 3. `overlap_rejected` proves `¬ overlapPlacement.WellFormed`
because `Placement.WellFormed` requires pairwise region disjointness and
`Loc.mk 1 2` belongs to both footprints (via `Footprint.mem_range_iff`); it
then proves `¬ overlapPlacement.Valid m` for every memory because validity
requires well-formedness. Overlapping ownership is rejected before any
contract semantics, not by a contract postcondition.

### Hidden reads

```lean
def readWordExpr : SExpr :=
  SExpr.index (SExpr.var "word" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32

theorem hidden_read_rejected :
    ¬ Compare.Iris.ExprReads Compare.CTT.wordEnv (Compare.CTT.wordMemWith 0)
      readWordExpr Footprint.empty
```

`readWordExpr` loads word 0 of block 1. `hidden_read_rejected` assumes that
`Compare.Iris.ExprReads` holds for `Compare.CTT.wordEnv`,
`Compare.CTT.wordMemWith 0`, `readWordExpr` and `Footprint.empty`, and builds
the competing memory `Compare.CTT.wordMemWith 1`. The two memories
satisfy `BlockShapeAgree` and `AgreesOn ... Footprint.empty` (they agree on
every cell of the empty footprint), yet `evalExpr` returns `.ok (.int 0)` and
`.ok (.int 1)` respectively. `ExprReads` would force equal evaluation on
agreeing memories for a read confined to its read footprint, so the
contradiction shows a hidden read outside the declared read footprint is
rejected by the access-confinement predicate.

### Restoration-only writes

```lean
def wordStoreMem : Mem :=
  match (Compare.CTT.wordMemWith 0).store .u32 1 0 (.int 7) with
  | .ok m' => m'
  | .error _ => Compare.CTT.wordMemWith 0

def wordStoreState : SState :=
  ⟨Compare.CTT.wordEnv, Compare.CTT.wordMemWith 0, { funcs := [] }, STy.u32,
    SStmt.assign
      (SLValue.index (SExpr.var "word" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32)
      (SExpr.num 7 STy.int),
    SCont.seq (SStmt.ret none) SCont.stop⟩

def wordStoreNextState : SState :=
  ⟨Compare.CTT.wordEnv, wordStoreMem, { funcs := [] }, STy.u32,
    SStmt.ret none, SCont.stop⟩
```

`wordStore_step` proves `SStep wordStoreState (.step wordStoreNextState)`,
built by `SStep.assignHeap` for storing `.int 7` into word 0 with continuation
`SResume.seq`. The generic theorem

```lean
theorem stepAccess_writes_covers_change {s s' : SState}
    {hacc : Compare.Iris.StepAccess s (.step s')} {l : Loc}
    (hne : s.mem.cell? l.block l.off ≠ s'.mem.cell? l.block l.off) :
    l ∈ hacc.writes
```

shows that any single-step access certificate must include every changed cell
in its write footprint. The proof runs `hacc.read_step` at the identical memory
`s.mem` under reflexivity of agreement on `hacc.reads ∪ hacc.writes`, uses
`SStep_unique` to identify the successor step, and applies
`OutcomeTransport` to the `.step` outcome, forcing a changed cell outside
`writes` to be equal in the two memories. The counterexample theorem is

```lean
theorem restoration_write_rejected :
    SStep wordStoreState (.step wordStoreNextState) ∧
    (∀ hacc : Compare.Iris.StepAccess wordStoreState (.step wordStoreNextState),
      Loc.mk 1 0 ∈ hacc.writes) ∧
    wordStoreMem.cell? 1 0 ≠ (Compare.CTT.wordMemWith 0).cell? 1 0
```

A write followed by restoration to the original value cannot evade the
step-level write check: the store step changes cell `⟨1, 0⟩`, so every
`StepAccess` for that step has `⟨1, 0⟩` in `hacc.writes`, and the endpoint
memories differ at that cell. Endpoint-only frame blindness is the reason for
the step-level obligation: this example does not claim a refutation of the
final-state `WithinFootprint` frame alone, since a later write could restore
the cell; it records that the step-level `StepAccess` write footprint still
covers the intermediate change.

### Forged tokens

```lean
theorem forged_token_rejected :
    (¬ ∃ tok : Compare.Iris.RightToken Compare.Iris.retOnlyMachine,
      tok.initial = Compare.Iris.retOnlyInit ∧
        tok.config.state = Compare.Iris.retOnlyForged) ∧
    (¬ ∃ tok : Compare.Iris.RightToken Compare.Iris.retOnlyMachine,
      tok.initial = Compare.Iris.retOnlyInit ∧
        tok.config.state = Compare.Iris.retOnlyForged ∧
        ∃ r : SourceResult, Compare.Iris.RightTerminal tok r)
```

`forged_token_rejected` composes the existing Iris results
`Compare.Iris.forged_right_token_rejected` and
`Compare.Iris.forged_right_config_no_refines_terminal` into a Results-level
anti-forgery statement for `retOnlyMachine`, `retOnlyInit` and
`retOnlyForged`: no right token can start at `retOnlyInit` and reach the
forged configuration, and none can reach it and carry a `RightTerminal`
result. No token model is redeclared.

### Divergence refuting total correctness

```lean
def spinTotalContract : SequentialContract :=
  { pre := fun _ _ => True
    post := fun _ _ _ _ => True
    footprint := Footprint.empty
    faults := []
    assumptions := [] }
```

The contract admits `[]` at `Mem.empty` with a trivial postcondition and empty
footprint. `spin_total_correctness_refuted` proves:

```lean
theorem spin_total_correctness_refuted :
    Sealean.C.Source.checkProgram Sealean.C.Source.spinProg = true ∧
    Sealean.C.Source.AdmittedEntryState "spin"
      (initState Sealean.C.Source.spinFunc Sealean.C.Source.spinProg [] Mem.empty) ∧
    Sealean.C.Source.SDiverges
      (initState Sealean.C.Source.spinFunc Sealean.C.Source.spinProg [] Mem.empty) ∧
    ¬ Compare.Verified Sealean.C.Source.spinProg "spin" spinTotalContract ∧
    ¬ Compare.CTT.ContractTyping
      { prog := Sealean.C.Source.spinProg, entry := "spin" } spinTotalContract ∧
    ¬ Compare.Iris.TWPFor Compare.Iris.IrisGF
      (Compare.Iris.Expr.initExpr Sealean.C.Source.spinFunc
        Sealean.C.Source.spinProg []) Mem.empty (fun _ => True)
```

The first three conjuncts record that `spinProg` passes `checkProgram`, that
`"spin"` is an admitted entry state, and that the call diverges semantically
(`Sealean.C.Source.spin_diverges`). The `Compare.Verified` refutation uses
`Compare.Iris.verified_run` and `Compare.Iris.spin_no_Run`; the CTT refutation
uses `Compare.CTT.membership_implies_verified`; the `TWPFor` refutation uses
`Compare.Iris.spin_not_TWPFor` for `IrisGF`. Total correctness of a contract
that admits this diverging call is therefore false in all three judgments. No
wall-clock timeout is used anywhere in the refutation.

### Separation of semantic counterexamples, syntactic rejection and divergence

The semantic counterexample ascriptions in `Compare.Checks` are
`check_semantic_unary_converse`,
`check_semantic_overlap_rejected`, `check_semantic_hidden_read_rejected`,
`check_semantic_restoration_write_rejected`,
`check_semantic_forged_token_rejected` and
`check_semantic_spin_total_correctness_refuted`; each re-states the
corresponding Counterexamples theorem.

Syntactic and admission rejection is recorded separately:

```lean
theorem check_syntactic_rejection :
    Sealean.C.Source.checkProgram Sealean.C.Source.callStuckProg = false ∧
    Sealean.C.Source.checkProgram Sealean.C.Source.unresolvedProg = false ∧
    Compare.CTT.w2HeadClientBody ≠ Compare.w2ClientExpectedBody ∧
    Compare.Iris.w2HeadClientBody ≠ Compare.w2ClientExpectedBody
```

The first two conjuncts record program-level `checkProgram` refusal
(`callStuck_unadmitted` and `unresolvedProg_not_check`); the last two record
the frozen client-AST mismatch from each arm's
`head_reading_client_violates_premise`. These are syntactic or admission
rejections, not semantic counterexamples.

Unbounded semantic divergence is recorded separately from any timeout:

```lean
theorem check_divergence_separation :
    Sealean.C.Source.checkProgram Sealean.C.Source.spinProg = true ∧
    Sealean.C.Source.SDiverges
      (initState Sealean.C.Source.spinFunc Sealean.C.Source.spinProg [] Mem.empty) ∧
    ∀ o : SOutcome, ¬ SHaltsTo
      (initState Sealean.C.Source.spinFunc Sealean.C.Source.spinProg [] Mem.empty) o
```

`check_divergence_separation` shows a syntactically accepted program whose
call diverges (`SDiverges`) and has no halting outcome, using
`Sealean.C.Source.spinProg_check`, `spin_diverges` and `spin_not_halts`. A
timeout observation is neither used as proof evidence nor claimed as a
counterexample; the three categories (semantic counterexample, syntactic
rejection, unbounded divergence) are distinct.

## 7. Checks and axiom report

### Frozen statements shared by both arms

`Compare.Checks` defines:

```lean
def twoStmtFrozenContract : SequentialContract :=
  { pre := fun args m => args = [] ∧ m = Mem.empty
    post := fun _ _ _ _ => True
    footprint := Footprint.empty
    faults := []
    assumptions := [] }

def frozenDecodeUndef : Val → Option Nat := fun v =>
  match v with
  | .undef => some 0
  | _ => none

def w1FrozenConclusion (D₁ D₂ : W1Placement) (F : Footprint) (a : List Val)
    (m₁ : Mem) (b : List Val) (m₂ : Mem) : Prop :=
  ∃ r t : SourceResult,
    Compare.Run w1Prog "transfer_one" a m₁ r ∧
    Compare.Run w1Prog "transfer_two" b m₂ t ∧
    Compare.RelatedOutputs D₁.toPlacement D₂.toPlacement
      (fun a m₁ b m₂ r t => (w1Contract D₁).post a m₁ r.v r.mem ∧
        (w1Contract D₂).post b m₂ t.v t.mem ∧ r.v = t.v)
      frozenDecodeUndef a m₁ r b m₂ t ∧
    WithinFootprint m₁ r.mem (D₁.toPlacement.writeFootprint.union F) ∧
    WithinFootprint m₂ t.mem (D₂.toPlacement.writeFootprint.union F)
```

Both arms are ascribed to the same frozen `Compare.Verified` statements:

- `check_ctt_twoStmt_verified` and `check_iris_twoStmt_verified` both prove
  `Compare.Verified twoStmtProg "twoStmt" twoStmtFrozenContract` (from
  `Compare.CTT.twoStmtProcedure_verified` and
  `Compare.Iris.twoStmt_Verified_from_bridge`);
- `check_ctt_w0_verified` and `check_iris_w0_verified` both prove
  `Compare.Verified w0Prog "w0" (w0Contract D)` for arbitrary
  `D : W0Placement`;
- `check_ctt_w1_one_verified` and `check_iris_w1_one_verified` both prove
  `Compare.Verified w1Prog "transfer_one" (w1Contract D)` for arbitrary
  `D : W1Placement`;
- `check_ctt_w1_two_verified` and `check_iris_w1_two_verified` both prove
  `Compare.Verified w1Prog "transfer_two" (w1Contract D)` for arbitrary
  `D : W1Placement`.

The W1 replacement results are ascribed to one frozen conclusion:
`check_ctt_w1_replacement` and `check_iris_w1_replacement` take
`D₁ D₂ : W1Placement`, a frame `F` disjoint from both placement write
footprints, related inputs under `Compare.RelatedInputs` with the conjunction
of the two W1 preconditions, and conclude
`w1FrozenConclusion D₁ D₂ F a m₁ b m₂`. The conclusion mentions only
`Compare.Run`, `Compare.RelatedOutputs`,
`Compare.RelatedInputs`, `WithinFootprint`, `w1Prog` and
`frozenDecodeUndef`; no arm-local representation or decoder name appears in
the conclusion.

### W2 controls at N=3

Both arms' N=3 wrong-tail mutation, full-push and empty-pop controls are
ascribed against the same concrete instances:

- `check_ctt_ring_wrong_tail_mutation` and
  `check_iris_ring_wrong_tail_mutation` state
  `FifoLayout.slotIndex .ring 2 1 3 = 0`, wrong-tail index
  `ringWrongTailIndex 2 1 3 = 1 < 3`, the correct representation
  `ringFifoRep w2PlacementWitness 3 [7, 9] (ringWitnessMem 2 [7, 9] 99)`, the
  wrong-tail slot words `99`, `9`, `7` at slots `0`, `1`, `2`, the correct
  witness slot 0 word `9`, and the rejection
  `¬ ringFifoRep w2PlacementWitness 3 [7, 9] ringWrongTailMem`.
- `check_ctt_ring_full_push_control` and
  `check_iris_ring_full_push_control` state a `Compare.Run` on
  `w2RingProg` entry `"fifo_push"` from `ringWitnessMem 2 [7, 8, 9] 99` with
  push arguments for capacity 3 and value 10 returning `res.v = .int 1`
  (status 1), memory unchanged (`res.mem` equal to the initial witness) and
  `ringFifoRep` preserved.
- `check_ctt_ring_empty_pop_control` and
  `check_iris_ring_empty_pop_control` state a `Compare.Run` on
  `w2RingProg` entry `"fifo_pop"` from `ringWitnessMem 2 [] 99` with pop
  arguments for capacity 3 returning `res.v = .int 2` (status 2), memory
  unchanged and `ringFifoRep` preserved.

### Correspondence and framing ascriptions

`Compare.Checks` ascribes every Results theorem at the identical type:
`check_verified_unary`, `check_ctt_membership_unary`,
`check_ctt_member_unary_at`, `check_iris_total_verification_unary`,
`check_ctt_binary_common_observation`,
`check_iris_binary_common_observation`,
`check_unary_equality_sufficient`, `check_iris_unary_lifting_common`,
`check_iris_refines_both_common_observation` and
`check_common_observation_twoStmt`, together with the framing ascriptions
listed in section 5. Each ascription is a direct application of the Results
theorem or arm theorem, so a signature drift would fail elaboration.

### Axiom policy, report and source hashes

The allowed axiom set is `{propext, Classical.choice, Quot.sound}`;
`sorryAx` is forbidden. The three modules contain no `sorry`, `admit`,
`native_decide` or new `axiom`. `Compare.Checks` contains `98`
`#print axioms` reports: `84` cover every public declaration in the three
modules (`19` in Correspondence, `20` in Counterexamples, `45` in Checks), and
`14` cover the arm targets `Compare.CTT.w0_verified`,
`Compare.Iris.w0_verified`,
`Compare.CTT.w1_one_verified`, `Compare.Iris.w1_one_verified`,
`Compare.CTT.w1_two_verified`, `Compare.Iris.w1_two_verified`,
`Compare.CTT.w2_fifo_replacement_all`,
`Compare.Iris.w2_fifo_replacement_all`,
`Compare.CTT.ring_wrong_tail_mutation_rejected`,
`Compare.Iris.ring_wrong_tail_mutation_rejected`,
`Compare.CTT.ring_full_push_control`, `Compare.Iris.ring_full_push_control`,
`Compare.CTT.ring_empty_pop_control` and
`Compare.Iris.ring_empty_pop_control`. Every report lies within the allowed
set and none contains `sorryAx`. The observed breakdown of the `98` reports
is: `6` depend on no axioms (`constTwoFunc`, `constTwoProg`,
`overlapPlacement`, `readWordExpr`, `spinTotalContract`,
`twoStmtFrozenContract`); `4` depend on `[propext]` (`wordStoreMem`,
`wordStoreState`, `wordStoreNextState`, `frozenDecodeUndef`); `2` depend on
`[propext, Quot.sound]` (`overlap_rejected` and
`check_semantic_overlap_rejected`); and the remaining `86` depend on
`[propext, Classical.choice, Quot.sound]`. The per-module assumption reports
cover all `19`, `20` and `45` declarations with zero excess and no `sorryAx`.

On the pinned Lean `4.35.0` toolchain, from `experiments/compare`:

```sh
lake build --verbose Compare.Results.Correspondence Compare.Results.Counterexamples Compare.Checks
lake build Compare
```

completed successfully with `323` jobs (fresh build of the three target
modules) and `330` jobs respectively; the external evidence records
`final/targets-verbose.log` and `final/compare.log`. The per-module proof
receipts carry the same source SHA-256 values as the final module bytes and
the pinned toolchain `leanprover/lean4:v4.35.0`; the axiom check reports zero
excess. The witness check recorded at `evidence/x1/witness-checks.log`
records the exact command header on the pinned Lean `4.35.0` toolchain, the
witness-file SHA-256
`968a33dd83e0b7141f9cec4025abba1c61a8b1f6c26529f243696f372e2684de`, the
concrete instance `#check` outputs and check ascriptions, and the observed
exit status `WITNESS_RC=0`.

| Module | Lines | SHA-256 |
| --- | ---: | --- |
| `Correspondence.lean` | 263 | `a43faf35c40932ba358825e79f8b7c38cb1a51a90131bfde1335249fca7d9a34` |
| `Counterexamples.lean` | 245 | `b516928f6984c183ca174ee2f0199037a8c1a7b6e04e832718fe19cfcd3133f9` |
| `Checks.lean` | 521 | `df03f4b99a31d765c6cddb7ae839110e6d7898948055db45edbacc5557bc6083` |

The digest of this page is recorded with the external evidence record rather
than inside its own text.

## 8. Evidence, public surface and non-claims

### Public declaration census

The three modules contain `84` declarations: `13` ordinary definitions, `2`
Type-valued definitions and `69` theorems.

- **`Compare.Results.Correspondence` (`19` declarations):** `2` definitions
  (`UnaryPublic`, `CommonObservation`), `1` Type-valued def
  (`iris_loop_access`) and `16` theorems:
  `verified_unary`, `ctt_membership_unary`, `ctt_member_unary_at`,
  `iris_total_verification_unary`, `common_observation_ctt_pair`,
  `ctt_binary_common_observation`, `iris_binary_common_observation`,
  `iris_unary_lifting_common`, `unary_equality_sufficient`,
  `iris_refines_both_common_observation`, `ctt_frame_dependent_sequence`,
  `ctt_frame_iteration`, `iris_frame_dependent_sequence`,
  `iris_frame_third_resource`, `iris_frame_iteration` and
  `common_observation_twoStmt`.
- **`Compare.Results.Counterexamples` (`20` declarations):** `8` definitions
  (`constTwoFunc`, `constTwoProg`, `overlapPlacement`, `readWordExpr`,
  `wordStoreMem`, `wordStoreState`, `wordStoreNextState`,
  `spinTotalContract`) and `12` theorems: `constTwo_halts`,
  `constTwo_run_any`, `twoStmt_unary`, `constTwo_unary`,
  `unary_converse_refuted`, `overlap_rejected`, `hidden_read_rejected`,
  `stepAccess_writes_covers_change`, `wordStore_step`,
  `restoration_write_rejected`, `forged_token_rejected` and
  `spin_total_correctness_refuted`.
- **`Compare.Checks` (`45` declarations):** `3` definitions
  (`twoStmtFrozenContract`, `frozenDecodeUndef`, `w1FrozenConclusion`), `1`
  Type-valued def (`check_iris_loop_access`) and `41` theorems:
  - frozen statements: `check_ctt_twoStmt_verified`,
    `check_iris_twoStmt_verified`, `check_ctt_w0_verified`,
    `check_iris_w0_verified`, `check_ctt_w1_one_verified`,
    `check_iris_w1_one_verified`, `check_ctt_w1_two_verified`,
    `check_iris_w1_two_verified`, `check_ctt_w1_replacement`,
    `check_iris_w1_replacement`;
  - W2 controls: `check_ctt_ring_wrong_tail_mutation`,
    `check_iris_ring_wrong_tail_mutation`,
    `check_ctt_ring_full_push_control`,
    `check_iris_ring_full_push_control`,
    `check_ctt_ring_empty_pop_control`,
    `check_iris_ring_empty_pop_control`;
  - framing: `check_ctt_bind_dependent`, `check_ctt_countdown_loop`,
    `check_ctt_frame_dependent_sequence`, `check_ctt_frame_iteration`,
    `check_iris_frame_dependent_sequence`,
    `check_iris_frame_third_resource`, `check_iris_frame_iteration`;
  - correspondence: `check_verified_unary`,
    `check_ctt_membership_unary`, `check_ctt_member_unary_at`,
    `check_iris_total_verification_unary`,
    `check_ctt_binary_common_observation`,
    `check_iris_binary_common_observation`,
    `check_unary_equality_sufficient`,
    `check_iris_unary_lifting_common`,
    `check_iris_refines_both_common_observation`,
    `check_common_observation_twoStmt`;
  - falsification: `check_semantic_unary_converse`,
    `check_semantic_overlap_rejected`,
    `check_semantic_hidden_read_rejected`,
    `check_semantic_restoration_write_rejected`,
    `check_semantic_forged_token_rejected`,
    `check_semantic_spin_total_correctness_refuted`;
  - separation: `check_syntactic_rejection`,
    `check_divergence_separation`.

### Evidence record and frozen-file audit

The observed evidence in section 7 records the final build commands and
results, the `98`-report axiom census with no `sorryAx`, the per-module
receipts, the zero-excess axiom checks, and the three module source SHA-256
values. The witness check at `evidence/x1/witness-checks.log` records the
command header, the witness-file digest
`968a33dd83e0b7141f9cec4025abba1c61a8b1f6c26529f243696f372e2684de`, the
concrete instance `#check` outputs and check ascriptions, and the observed
exit status `WITNESS_RC=0`. The receipt-bound build log and receipt artifact
paths reflect the warm mirrored comparison-lane path rather than the separate
X1 lane; the three module source SHA-256 values match the final worktree
bytes and the `323`-job target build is fresh. The full path detail and this
deviation are recorded in the external evidence notes and deviation log. The
audit of the tree records that the three modules and this page are the only
added files; `Compare.Shared`, both arm trees, the G3 and G4 freeze manifests,
the C fixture bytes, the comparison scripts and the root Lake, toolchain and
source files are unchanged from the frozen base. Arm B has no `Compare.CTT`
import, and no arm module imports `Compare.Results` or `Compare.Checks`.

### Explicit non-claims

- **No compiler, loader, LLVM, ABI, lowering, runtime or performance claim.**
  No compiled-execution correspondence or performance claim is made, and the
  shared source-binding trust boundary in
  [the shared statements page](statements.md) applies unchanged.
- **No full C type system.** The CTT membership and Iris verification
  statements are semantic implications for named source functions and
  statement shapes, not a syntactic typing derivation, completeness theorem or
  full C type system.
- **No second semantics or contextual refinement.** No second operational
  semantics, heap, resource PCM, `TWPFor` instantiation, concurrency, weak
  memory, dynamic allocation or general contextual refinement is claimed.
- **No unary-to-binary implication without conditions.** Unary proofs alone
  do not imply the common observational theorem; `unary_converse_refuted`
  refutes the unrestricted converse, and equality requires the stated
  sufficient conditions of `unary_equality_sufficient`,
  `iris_unary_lifting_common` and `iris_refines_both_common_observation`.
- **No claim of `Compare.RelatedRuns` beyond hypotheses.** `CommonObservation`
  is derived from the binary judgments under their stated hypotheses; it does
  not assert the universal `Compare.RelatedRuns` target independently.
- **No timeout as counterexample and no mixing of rejection categories.**
  Syntactic/admission rejection, semantic counterexamples and unbounded
  divergence are recorded separately; no wall-clock timeout is used as proof
  evidence or claimed as a semantic counterexample.
- **No final-state frame refutation from the restoration example.**
  `restoration_write_rejected` records the step-level write-footprint
  obligation and the changed cell; it does not claim a refutation of the
  endpoint-only `WithinFootprint` frame alone, since a later write could
  restore a cell.
- **No shared, arm or manifest edit.** No change is made to `Compare.Shared`,
  either arm tree, the G3 or G4 freeze manifests, the C fixtures, the
  scripts, the root Lake or toolchain files, or documentation pages outside
  this page. No new C fixture or `candidateProgram` invocation is introduced.
