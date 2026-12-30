# Iris and sequential ReLoC theory contract for SeaLean C

This page is the Arm B theory contract for the comparison views over SeaLean
source programs described in `docs/planning/ROADMAP.md`. It fixes the Iris base,
the sequential ReLoC-style relational variant, the judgments, the rule schemas,
the pinned dependency and import surface, the trusted assumptions, the
formalization route, the departures from upstream ReLoC, the scope limits and
the unresolved theory choices before proof work begins. It states obligations
and planned module locations; it does not present any proof as completed and
does not make a runtime claim.

## 1. Purpose, scope and normative status

This document is the Arm B theory contract over SeaLean C source programs:
Iris through the pinned `iris-lean` library, plus a sequential ReLoC-style
specification-side relational fragment over the existing `Sealean.C.Source`
semantics. It is normative for the judgments and rule schemas of the Arm B
derivation, the exact dependency pin and import surface, the trusted assumptions
and the scope limits. It is not a proof, it introduces no executable surface,
and it does not assert that the Iris language instance, heap resources, loop
rule, sequential ReLoC fragment, W0/W1/W2 proofs or linked replacement proofs
already exist.

The contract governs the existing admitted source fragment and comparison
restrictions:

- deterministic sequential source execution under `Sealean.C.Source`, with
  named entry points, typed arguments, explicit returns, preallocated disjoint
  storage, and unsigned fixed-width arithmetic carrying explicit range proofs;
- no `externCall` execution in the first comparison (the registry-aware
  `With` semantics is left outside this first comparison; see section 3);
- addressable locals (`declCell`), dynamic allocation (`declArray` and
  allocation kernels), concurrency, volatile observations and callbacks are
  excluded from the first comparison.

SeaLean's source semantics and contract vocabulary are reused directly. In
particular, the contract uses `Program`, `SStmt`, `SCont`, `SState`, `SOutcome`,
`SStep`, `SResume`, `SResumeRet`, `SRunN`, `SHaltsTo`, `SDiverges`,
`initState`, `SourceResult`, `CReturns`, `CFaults` and
`AllMaximalSourceRunsReturn` from `Sealean.C.Source`, together with
`Sealean.External` / `Sealean.External.Compose` and `Sealean.Contracts`. It adds
no second executable language, state model or evaluation relation.

Arm A (resource-sensitive computational type theory / Semantic Type Theory) is
an independent proof arm. Arm B does not import Arm A; Arm A does not import
Iris or Arm B. Both arms consume the same frozen statements under
`Compare/Shared` owned by S2 and ascribe to those same targets. Their costs are
kept separate. The optional thin CTT interface over Arm B is deferred and is not
a blocking item.

Terminology note: SeaLean's `Mem` (the heap model in `Sealean.Mem` and
`Sealean.Core.Mem`, with `Mem.cell?`, block sizes, permissions and `Mem.next`)
is distinct from any type-theoretic membership notation. Where CTT terminology
mentions membership, membership is written `∈` or through a `Membership`
instance, never as `Mem`. `Footprint.Mem` names the finite location-membership
predicate of `Sealean.Contracts.Footprint`, not the heap.

## 2. Formulation choice and justification

The selected base formulation is **Iris (pinned `iris-lean`) with the sequential
ReLoC-style specification-side refinement layer**. The alternatives compared
here are:

- **pure Iris**: Iris unary weakest preconditions and adequacy without a
  relational layer;
- **Semantic Type Theory / resource-sensitive CTT**: Arm A, with operational
  partial equivalence relations and semantic type rules over source procedures;
- **upstream ReLoC on Rocq/HeapLang**: the Reloaded ReLoC development and its
  specification-side symbolic execution technique on HeapLang.

Justification and rationale for the selection:

1. **Iris TWP and adequacy are the base for unary source facts.** The frozen
   `Run` and `Verified` targets range over the existing deterministic source
   semantics. Total weakest preconditions (`twp_total` for strong
   normalization, `twp.to_wp` for the ordinary weakest-precondition view and
   the adequacy theorems) are the right Iris layer to establish returning
   executions and to account explicitly for fault, stuck-state and divergence
   cases. Ordinary weakest preconditions alone permit divergence, while strong
   normalization alone permits stuck executions; the combination with adequacy
   covers both, provided the language instance and adapter preserve faults and
   terminal memories.
2. **A relational layer is required for replacement and client observations.**
   Unary contracts alone do not express that two implementations are
   observationally interchangeable at a public interface, nor that a client
   proof imports unchanged across a representation change. A sequential
   ReLoC-style specification-side execution relation supplies the replacement
   judgment over paired executions and the shared `RelatedInputs` /
   `RelatedOutputs` / `RelatedRuns` statements.
3. **A sequential adaptation is appropriate for the admitted fragment.** The
   source semantics is deterministic and single-threaded, with no concurrency,
   no fork and no interleaving, and the first comparison excludes dynamic
   allocation and extern calls. The relational fragment therefore restricts
   itself to left symbolic steps and zero or more checked right steps in a
   total, sequential setting rather than importing concurrency or weak-memory
   machinery that the source model does not have.
4. **CTT remains Arm A rather than being mixed into Arm B.** CTT uses different
   judgments (partial equivalence relations and membership as self-equality),
   a different cost profile and a separate build closure. Mixing it into Arm B
   would erase the controlled comparison. The two arms share only the frozen
   public statements and source evaluation facts, and an optional CTT-over-Iris
   interface is deferred.
5. **Upstream ReLoC is a design reference only.** Upstream ReLoC is stated on
   Rocq and HeapLang. HeapLang and Rocq do not directly prove SeaLean C
   programs, and this contract claims no unproved port or semantics connection
   between HeapLang and `Sealean.C.Source`. The upstream Rocq reference arm is
   excluded from this roadmap. The sequential adaptation needs its own adequacy
   proof and its own soundness checks.

Equal cost is not a success condition for the comparison. The roadmap measures
both arms' costs and reports differences as observed findings; a cost difference
is a valid feasibility result.

The relational claim is limited to the sequential, total, deterministic,
bounded-interface fragment actually formalized here. This contract makes no
general concurrent contextual refinement claim and no claim about programs
outside the admitted fragment.

## 3. Source semantics interface and shared frozen statements

The reused modules and vocabulary are:

- `Sealean.C.Source` (`Sealean/C/Source/Syntax.lean`, `Exec.lean`,
  `SourceRun.lean`, `Program.lean`, `Candidate.lean`, `PinnedSlice.lean`,
  `Compose.lean`, `Fragment.lean`, `Progress.lean`): `Program`, `SStmt`,
  `SCont`, `SState`, `SOutcome`, `SStep`, `SResume`, `SResumeRet`, `SRunN`,
  `SHaltsTo`, `SDiverges`, `initState`, `SourceResult`, `CReturns`, `CFaults`,
  `AllMaximalSourceRunsReturn`, and the deterministic runner facts
  `SStep_iff_sStepFun`, `SHaltsTo_deterministic`, `SDiverges_not_halts`,
  `spinFunc`, `spinProg`, `spin_diverges` and `spin_not_halts`.
- `Sealean.External` and `Sealean.External.Compose`: `SingleThreadTheorem`,
  `SequentialContract`, `SequentialContract.Satisfies`,
  `SequentialContract.toSingleThreadTheorem`, and their registry-aware
  counterparts. `SequentialContract` has the fixed fields `pre`, `post`,
  `footprint : Sealean.Contracts.Footprint`, `faults` and `assumptions`.
  `SequentialContract.Satisfies` takes a registry argument and states, for each
  precondition-satisfying call, a returning run meeting the postcondition,
  `agreesOutside` for the footprint, fault containment in `c.faults` and
  assumption visibility. `SequentialContract.toSingleThreadTheorem` takes
  `c.Satisfies R p entry` and `c.faults = []` and yields
  `SingleThreadTheorem p entry c.pre`.
- `Sealean.Contracts` (`Assertion`, `Contract`, `Footprint`, `Frame`,
  `Safety`): assertions, `Footprint` and `Footprint.Mem`, `agreesOutside`,
  frame lemmas, `WriteExtent`, `WritesWithin` and the safety lemmas over source
  steps. `Sealean.Core.Mem` supplies `Mem`, its contents, block metadata,
  permissions, `Mem.next` and cell access; `Sealean.Core.Val` supplies `Val`.

### 3.1 Shared frozen targets owned by S2

The shared frozen statements are owned by S2 in
`experiments/compare/Compare/Shared/Statements.lean` (with source bindings in
`SourceBinding.lean`, low-level facts in `LowLevel.lean` and workloads in
`Workloads.lean`). IR1 consumes these statements and does not redefine them;
the final bytes, exact names and namespace resolution are fixed by S2.

The proposed schematic shapes, to be confirmed and frozen by S2, are:

```lean
def Verified (p : Program) (entry : String) (c : SequentialContract) : Prop :=
  c.faults = [] ∧ c.assumptions = [] ∧
  c.Satisfies [] p entry ∧ SingleThreadTheorem p entry c.pre

def Run (p : Program) (entry : String) (args : List Val)
    (m : Mem) (r : SourceResult) : Prop :=
  CReturns p entry args m r ∧ AllMaximalSourceRunsReturn p entry args m r

def RelatedRuns (p q : Program) (left right : String)
    (R : List Val → Mem → List Val → Mem → Prop)
    (S : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop) :
    Prop :=
  ∀ a m b n, R a m b n →
    ∃ r t, Run p left a m r ∧ Run q right b n t ∧ S a m b n r t
```

The qualifications fixed before implementation are:

- **Single canonical `Verified`.** The same frozen target must tie
  `SequentialContract.Satisfies [] p entry` (the source contract with the
  empty registry) to `SingleThreadTheorem` through
  `SequentialContract.toSingleThreadTheorem` and the empty-faults and
  empty-assumptions conditions. The shared module must keep one canonical
  definition (or prove the conjunction equivalent once), so the two arms cannot
  silently prove different targets. `toSingleThreadTheorem` projects away
  postcondition and footprint facts; both the contract and the single-thread
  statement must be retained where the comparison needs them.
- **`Run`'s extra conjunct.** `AllMaximalSourceRunsReturn` already includes a
  returning run, terminal uniqueness, fault freedom and non-divergence, so the
  `CReturns` conjunct in `Run` is redundant. The frozen target carries it only
  where the exact source statement needs the explicit returning run; the
  redundancy must be documented in the frozen module, not hidden.
- **Footprint parameterization.** `SequentialContract.footprint` is a fixed
  field of type `Footprint`. Contracts are parameterized by a placement
  descriptor `D` (block IDs, offsets and capacities) with preconditions tying
  the arguments to `D`; quantification is over all valid `D`. An all-memory
  footprint is forbidden. Readable and writable regions are split explicitly.
- **`agreesOutside` is cell-only.** `Sealean.Contracts.agreesOutside` compares
  `Mem.cell?` only (`∀ b o, ⟨b, o⟩ ∉ fp → m.cell? b o = m'.cell? b o`).
  The frozen statements and contracts must add preservation of `Mem.next`, live
  block layout, block sizes and permissions, and unchanged input-only regions,
  and must state the actual write envelope even on failure.
- **Locality.** Locality requires a frame theorem for arbitrary disjoint owned
  resources, including a relational version, plus stability of framed
  assertions under the relevant agreement, and an access/read-write footprint
  obligation or an instrumented relation proved to erase to `SStep`. A
  final-state or final-byte frame alone is not sufficient: it permits an
  unrelated read or a write followed by restoration.
- **Source binding.** The model keeps three separate trust boundaries: the
  trusted frontend (`Sealean/C/Frontend/Translate.lean`,
  `Sealean/C/Source/Candidate.lean`, `Sealean/C/Source/PinnedSlice.lean`), the
  kernel-checked emitted program, and separate compiled execution. After any C
  change the reader is re-elaborated on a clean build. A parser mutation check
  alone shows that the term changed and is not behavioural evidence; a mutant's
  promised behaviour must also be refuted on an admitted input.
- **Registry-aware `With` semantics.** `SequentialContract.SatisfiesWith`,
  `SingleThreadTheoremWith` and the `SStepWith`/`SRunWith`/`SHaltsToWith`
  family have different admissibility obligations (`CallStepAdmissible`) and
  are left out of the first comparison. The first comparison uses the legacy
  `SStep`/`SRunN`/`SHaltsTo` surface with no `externCall`.

The theory's correctness and finality connect to these frozen targets, not to
any new benchmark-specific statement.

## 4. Iris base judgments: language, TWP, heap interpretation and adequacy

### 4.1 Language instance (IR2)

IR2 constructs a `Language Expr State Obs Val` instance (the class in
`Iris.ProgramLogic.Language`, which extends `PrimStep Expr State (List Obs)` and
`ToVal Expr Val`) with:

- `Expr` carrying the running state components `env`, `prog`, `retTy`, `stmt`
  and `k` together with the physical `Mem`, reconstructing the `SState` from
  `Sealean.C.Source`; `State` is the physical `Mem` (or the state carrying the
  physical `Mem`);
- `ToVal` mapping only distinguished finished expressions to values, with
  faulted expressions irreducible non-values;
- `PrimStep` implementing source steps `SStep`, with `Language.Step` and
  `NSteps` accounting for threaded contexts and step sequences; observations are
  the empty observation list and no forked threads are produced;
- absent source transitions remain stuck, and faults remain a distinguished
  irreducible outcome rather than reducing to a value;
- `Stuckness` (`Iris.Stuckness`, with `.NotStuck` and `.MaybeStuck`) and
  `NotStuck` from `PrimStep.NotStuck` classify reducibility; `Language.Context`
  is proved where `twp.bind` is used;
- both directions of step correspondence between the source semantics and the
  Iris language: source `SStep`/`SRunN`/`SHaltsTo`/`SDiverges` versus Iris
  primitive steps and reduction, including terminal returns, faults, finite
  runs and the relationship between source divergence and infinite reduction.

### 4.2 Adequacy adapter (IR2)

The adapter supplies a no-fork or strong-adequacy bridge from the Iris language
to `SourceResult`. Two admissible formulations are specified:

- **No-fork adapter with `SourceResult`-bearing return value.** The internal
  return value carries the exact `SourceResult` (returned value and terminal
  memory); the proof establishes that its memory equals the physical terminal
  memory for reachable returns, while that extra memory component is kept
  inaccessible to source clients. A value-only predicate on `Val` cannot export
  a heap postcondition by itself.
- **Strong adequacy route.** `wp_strong_adequacy_gen` / strong adequacy is used
  to recover the final physical state directly, with the same memory-equality
  obligation for reachable returns.

IR2 selects and records the exact route, its types and its proof. The public
fragment never exposes the adapter's extra heap field to source clients.

### 4.3 Physical state interpretation (IR3)

IR3 defines `StateInterp` (`Iris.StateInterp`, an instance for the physical
`Mem` and empty observations) using authoritative contents and exclusive owned
fragments for the admitted C heap. It records explicit layout, permission and
initialization facts and proves:

- initial-state construction from arbitrary admitted memory;
- fragment validity;
- disjoint combination of fragments;
- owned update;
- final agreement with the physical terminal memory, preserving `Mem.next`,
  block metadata, sizes and permissions and keeping an explicit unchanged
  complement.

The resource model starts with whole blocks when placements are block-disjoint,
and refines to byte ranges if sibling ranges within one block are admitted.
Whole-state ownership is acceptable only as a first import probe, not as the
final theory. The framing account includes the third framed resource obligation
used by the client and relational layers: a resource disjoint from both the
private state and the public non-owned state, preserved through execution and
related independently on each side where required. The interpretation also
provides the access/read-write footprint or instrumented-relation obligation for
locality described in section 3.

`IrisGS_gen` (`Iris.IrisGS_gen`, with the state interpretation, `InvGS_gen`,
`numLatersPerStep` and non-fork `forkPost`) is instantiated for this language
and state interpretation. The no-fork / one-thread condition is part of the
adequacy obligation.

### 4.4 TWP and adequacy judgments

The theory uses the Iris total weakest precondition

```text
WP e @ s ; E [{ Φ }]
```

and the ordinary weakest precondition

```text
WP e @ s ; E {{ Φ }}
```

together with the total and adequacy laws, resolved through the import surface
in section 8:

- `twp_total` (`Iris.ProgramLogic.twp_total`): strong normalization for a
  supplied state interpretation and `twp`;
- `twp.to_wp` (`Iris.twp.to_wp`): total WP entails ordinary WP;
- `twp.bind` (`Iris.twp.bind`): sequencing only with a proved
  `Language.Context` instance; continuation-specific lemmas are permitted and
  expected where the source continuation is not an Iris context;
- `twp.atomic` (`Iris.twp.atomic`);
- `twp.strong_mono` (`Iris.twp.strong_mono`);
- `adequate` (`Iris.ProgramLogic.adequate`), `AdequateNoFork`
  (`Iris.ProgramLogic.AdequateNoFork`), `wp_adequacy_gen`
  (`Iris.ProgramLogic.wp_adequacy_gen`) and `wp_strong_adequacy_gen`
  (`Iris.ProgramLogic.wp_strong_adequacy_gen`).

The exact resolved declaration names, namespaces, aliases and axiom reports must
be recorded by the S1/IR2 compile probe; the names above are the planned probe
targets at the pinned revision. `Iris.ProgramLogic.*` and `Iris.twp.*` names are
distinguished where the source modules place them.

Combining `twp_total` (strong normalization), `twp.to_wp` (ordinary WP) and
adequacy yields the frozen `Run` and `Verified` statements. The argument must
cover: a fault successor (a fault is not admitted as a returning success), a
stuck initial or intermediate state (strong normalization alone does not rule
it out), and divergence (ordinary WP alone does not rule it out, and
`SDiverges_not_halts` relates source divergence to non-halting).

### 4.5 Unary contract and adequacy rule schemas

The unary derivation has the following schematic rules, discharged in
`Compare/Iris/Adequacy.lean`, `Compare/Iris/TWP.lean` and the workload modules:

- **TWP-to-Run adequacy schema.** Given a state interpretation, the initial
  physical memory satisfying the precondition, a TWP derivation for the entry
  state under `NotStuck`, and the extraction of the final memory from the
  adapter, conclude a `SourceResult` witness and `Run p entry args m r` at the
  frozen target.
- **Run-to-Verified contract schema.** Given the `Run` statement for every
  admitted `(args, m)`, the postcondition, the exact `agreesOutside` footprint
  preservation with block metadata preservation, empty faults and empty
  assumptions, derive `Verified p entry c` using the canonical
  `SequentialContract.Satisfies` and `SequentialContract.toSingleThreadTheorem`
  route.
- **Exact final-memory extraction.** The final physical `Mem` recovered by
  adequacy equals `r.mem` for reachable returns, and the memory component
  inaccessible to source clients is proved equal to the terminal physical state;
  this is what lets the postcondition state facts about the heap and not only
  about `r.v`.
- **Separation of unary totality from the relational fragment.** Unary
  totality is proved for each program and entry independently; the relational
  judgment in section 5 consumes those unary totality facts and does not
  replace them.

## 5. Sequential ReLoC variant: Refines, specification machine and rules

### 5.1 The relational judgment

The relational judgment is `Refines` over an implementation program `L` at its
entry (left) and a specification or alternative implementation program `R` at
its entry (right), with a result/resource relation `Ψ`. Schematically:

```text
Refines L R Ψ
```

is an assertion that, starting from the related initial right input, with the
right specification machine initialized only at that input, and with paired
ownership and state interpretations on the two sides, the left side admits a
total TWP derivation whose return `v_L` can be matched by a checked right-side
return `v_R` reachable from the current right machine state, with updated right
token and `Ψ` relating both results and their owned resources. `Refines` is the
internal relational judgment for public replacement and client observations; it
is not a general concurrent contextual refinement claim. It is total,
deterministic, sequential and restricted to the bounded interface.

### 5.2 Specification machine and ghost state (`SpecMachine`, IR5)

The specification machine defined in `Compare/Iris/SpecMachine.lean` carries:

- ghost authority over the right configuration;
- a linear token for the right control state and its owned heap;
- a reachable-from-initial witness for the right configuration;
- distinct memory identity for the left and right configurations (different
  block IDs, contents and numbers of steps are allowed);
- a record that every right advance is justified by a checked source step
  `SStep` or a finite `SRunN` segment, threaded through a sealed invariant or
  an explicit proof-relevant execution witness carried with the token. A freely
  writable ghost token is rejected, and every exported rule and the adequacy
  theorem must prevent forging an unreached right configuration.

### 5.3 Rule schemas and obligations

The sequential ReLoC fragment in `Compare/Iris/Rel.lean` and
`Compare/Iris/SpecMachine.lean` provides and proves sound:

1. **Initialization**: only at the related right input, establishing the right
   token, paired ownership and the right state interpretation.
2. **Left symbolic step**: a step on the left advances the left configuration
   while the right token is retained.
3. **Zero or more right steps**: a checked `SStep` or finite `SRunN` segment on
   the right updates the right configuration and token; zero steps are allowed
   when no right advance is requested, and every advance is checked.
4. **Return**: matching left and right terminal returns in `Ψ`.
5. **Sequencing**: composition of related steps across continuation and
   `SResume`/`SResumeRet` boundaries.
6. **Independent frame**: a relational frame rule preserving a disjoint
   resource on both sides, including a third framed resource, with stability
   under the relevant agreement.
7. **Abstract operation call**: a call to an abstract operation satisfies its
   abstract specification through the relational layer.
8. **Client compatibility**: a permitted client built from interface laws
   lifts through the relation; private bytes, layout, raw handle identity,
   costs and intermediate private writes stay hidden.
9. **Right terminal witness extraction and both postconditions**: adequacy
   extracts a right terminal witness and both postconditions.
10. **Unary totality on both sides**, directed refinements retained separately,
    and equality where claimed only under stated sufficient conditions.
11. **Sequential adequacy proof** for this adaptation, proving the relational
    judgment sound with respect to the frozen relational statements.

The judgment connects to the shared frozen `RelatedInputs`, `RelatedOutputs`
and `RelatedRuns`:

- `RelatedInputs D₁ D₂` relates two admitted inputs with possibly distinct
  private placements and layouts;
- `RelatedOutputs D₁ D₂` relates the public results and resources;
- `RelatedRuns` requires two actual `Run` witnesses for every related pair,
  with the specified return relation, the same decoded abstract result,
  preservation of each side's own frame and the relation between them, coverage
  of all legal abstract inputs and frames, and hiding of private bytes, layout,
  handle identity, costs and intermediate private writes.

The exported relational package includes well-typedness, admission and both
unary contracts. `RelatedRuns` must be proved for every related pair and must
quantify over permitted frames and layouts, not only a fixed witness.

### 5.4 Status of the relational claim

`Refines` is explicitly restricted to total, deterministic, sequential programs
with a bounded interface. It does not claim concurrent contextual refinement,
does not cover forked threads, and does not cover observations outside the
agreed public relation.

## 6. Loop rule schema

### 6.1 Unary loop rule

The schematic loop rule, proved in `Compare/Iris/Loop.lean` (IR4), uses ghost
state `s`, an owned invariant `I(s)`, a natural rank `μ(s)` and an exit
postcondition `Q`:

```text
entry establishes I(s₀)
I(s)                   ⇒ guard evaluates safely and preserves the resource
I(s) ∧ guard           ⇒ body terminates safely and produces some t
                         with I(t) and μ(t) < μ(s)
I(s) ∧ ¬guard          ⇒ the exit continuation establishes Q
──────────────────────────────────────────────────────────────────────
loop followed by that continuation establishes Q, totally
```

The schema is bound to the actual source semantics:

- at source level `SStep.loopEnter` invokes `SResume` on
  `SCont.loop c body k`;
- the true branch enters the body with continuation `.loop c body k`, so after
  the last body statement the guard may be re-tested immediately;
- the false branch resumes `k`, which can execute further control logic and
  must be captured by the exit continuation obligation;
- `loopFault` covers a guard evaluation that faults, and is accounted for in
  both the guard-safety and body/exit obligations;
- the proof uses a cut at body entry with a continuation-passing exit
  obligation, or a proved resumption lemma; it does not invent an intermediate
  state with a free-standing guard step.

The obligations must include zero, one and several iterations, faulting or
diverging executions, and a real spinning program for the negative and limit
justification (using the admitted source spin program and
`spin_diverges`/`spin_not_halts`).

### 6.2 Relational iteration schema

The relational iteration schema in the sequential ReLoC fragment uses a common
abstract progress index or a weak simulation allowing finite stretches of steps
on either side, with a progress or decreasing measure for unmatched work. It
handles the odd/cleanup case (for example one side taking two steps where the
other takes one), and notes the functional-specification lifting route in which
separate total unary loop proofs are followed by the generic realisation
lifting. A unary invariant alone does not establish extensionality; the
relational layer must establish the related result equality.

## 7. Operation, framing, call and client rule schemas

Each schema states its premises, conclusion, side conditions and soundness
obligation, and the planned module that discharges it. The source operations
are the `SStmt` forms in `Sealean.C.Source.Syntax` and the source evaluation in
`Sealean.C.Source.Exec`; the TWP rules are proved against the IR2 language
instance and IR3 state interpretation, and the relational rules against IR5's
`Refines` and `SpecMachine`.

1. **Return** (`SStmt.ret`, `SResumeRet`, the `SCont.frame` continuation, and
   the constructors `SResumeRet.frameSome`, `SResumeRet.frameNone` and
   `SResumeRet.frameCastFault`). Premises: the returned expression evaluates
   safely to a value matching the return type, the continuation unwinds through
   call frames and resume-frames with the appropriate casts, and the
   postcondition holds of the returned value and the updated heap. Conclusion:
   TWP at the return/continuation state and the corresponding relational return
   match. Side conditions: return type and cast obligations, fault-free
   evaluation under the invariant. Discharged by IR2/IR3
   (`Compare/Iris/Language.lean`, `Compare/Iris/TWP.lean`), used by IR4/IR5.
2. **Load** (`SExpr` load / `Mem.load` through `evalExpr`/`SLValue`). Premises:
   the address is valid for the accessed chunk (live block, in bounds, aligned,
   initialized), the owned fragment covers the bytes, and the loaded value
   satisfies the postcondition. Conclusion: TWP for a load step with the
   fragment updated/returned unchanged. Side conditions: permission and
   initialization facts from `StateInterp`, byte-level agreement. Discharged by
   `Compare/Iris/TWP.lean` (IR3).
3. **Store** (`assign` / `storeLValue` / `Mem.store`). Premises: the address is
   valid and writable for the chunk, in bounds and aligned, the owned fragment
   holds the write permission, and the postcondition holds of the updated
   memory. Conclusion: TWP for the store step with the owned fragment updated
   and the unchanged complement preserved. Side conditions: no out-of-footprint
   write, actual write envelope recorded, permissions preserved. Discharged by
   `Compare/Iris/TWP.lean` (IR3).
4. **Let/bind** (sequencing/`seqStep` and value passing). Premises: the first
   effect executes exactly once and terminates safely producing a value; the
   continuation assertion is instantiated with that result. Include one
   dependent example where the result determines the next footprint or the
   postcondition. Conclusion: TWP for the sequencing form, using `twp.bind`
   only under a proved `Language.Context` instance or a continuation-specific
   lemma. Side conditions: no duplicated execution of the first effect, no
   invented intermediate continuation state. Discharged by IR2/IR3
   (`Compare/Iris/Adequacy.lean`, `Compare/Iris/TWP.lean`). A dependent
   example: the first effect loads a length word into `n` and the subsequent
   effect writes or promises a byte range whose extent is `n`, so the
   instantiated continuation assert and the next footprint depend on the
   returned value; the FIFO transfer count is the analogous client-level
   example, where the returned count determines the counter postcondition.
5. **Consequence** (precondition strengthening and postcondition weakening).
   Premises: the pre/post entailments under the state interpretation and
   agreement, with the same footprint ownership. Conclusion: TWP consequence
   rule; relational consequence. Side conditions: entailments stable under the
   relevant agreement; no change of owned resources. Discharged by IR3/IR5.
6. **Frame** (unary and relational). Premises: the owned resource is disjoint
   from the framed assertion's resource, framed assertions are stable under the
   relevant agreement, and the third resource is disjoint from both. Conclusion:
   TWP frame and relational frame preserving the disjoint resource. Side
   conditions: reject hidden reads, an unrelated write followed by restoration,
   and overlapping exclusive ownership; the frame is derived from an access/
   read-write footprint or an instrumented relation, not merely a final-state
   oracle. Discharged by IR3 (`Compare/Iris/StateInterp.lean`,
   `Compare/Iris/TWP.lean`) and IR5 (`Compare/Iris/Rel.lean`).
7. **Call** (source `SStmt.call`, `SResumeRet`, casts, helper lookups,
   `BodyRun`, `RetPass`, `sStep_call_body_run_some` and `plugK_retpass` from
   `Sealean/C/Source/Compose.lean`; fragment facts from
   `Sealean/C/Source/Fragment.lean` such as `frag_storeLValue_frame`; progress
   facts from `Sealean/C/Source/Progress.lean`). Premises: the callee lookup resolves the
   verified body, the call-site signature and argument types match, casts at
   the boundary are valid, and the callee summary is continuation-polymorphic
   or the call is discharged by a checked lifting lemma over the actual
   `SResumeRet` and body-run machinery. Conclusion: TWP for the call step in an
   arbitrary caller continuation. Side conditions: no invented summary
   transition, no assumed helper call, the generated multi-function program
   really calls the verified bodies, and a freestanding body theorem at `.stop`
   is not treated as a callee summary without the lifting check. Discharged by
   IR3/IR4/IR5 and IR6 (`Compare/Iris/Fifo/Client.lean`).
8. **Iteration** (`SStmt.loop`, `SStep.loopEnter`, `SResume.loopTrue`,
   `SResume.loopFalse`, `SResume.loopFault`, and `SResumeRet.loop`).
   Premises and conclusion as in section 6; side
   conditions include guard safety, body rank decrease, exit continuation and
   fault/divergence cases. Discharged by `Compare/Iris/Loop.lean` (IR4) and
   lifted relationally in IR5.
9. **Typed client congruence**. Premises: the client is well-typed against the
   abstract interface, uses the actual linked source calls, preserves its own
   invariant, rank and failure branches, and its AST is identical across
   layouts. Conclusion: the client preserves public observations under the
   relation and can be instantiated over any implementation satisfying the
   interface. Side conditions: no function pointers, no opaque helper
   summaries, no dependence on private representation details. Discharged by
   IR6 (`Compare/Iris/Fifo/Client.lean`) and checked in IR7.
10. **Abstract operation call**. Premises: the operation's abstract
    specification and effect laws, the paired ownership and frame for the
    operation's arguments and outputs, and the layout relation. Conclusion: the
    relational judgment for the operation call, with status and abstract result
    related. Side conditions: on failure the state and output are unchanged as
    stated by the abstract law. Discharged by IR6.
11. **Client compatibility / lifting from unary functional specifications**.
    Premises: unary total functional contracts for each side, the common
    abstract operations, the representation relation, totality and local
    framing. Conclusion: either the internal relational judgment or the external
    comparison theorem (the exact route is an unresolved choice in section 13),
    without requiring the loop to be re-proved per client. Side conditions:
    the lifting theorem must state whether it lands internally in `Refines` or
    only at the external theorem, and must preserve the client's invariant,
    rank and failure branches. Discharged by IR5/IR6.

Semantic equality does not imply Lean propositional equality of program syntax.
The client proof must use the actual linked source calls and preserve the
client invariant, rank and failure branches; the client AST is identical across
layouts, and syntax equality is asserted only of that frozen client syntax.

## 8. Pin, import surface and compile-probe obligations

All pin facts below are exact and are recorded without silent upgrade.

### 8.1 Repository and iris-lean pin

- **Repository pin:** Lean `4.35.0` in `lean-toolchain`; the root package has
  no Lake dependencies (`lakefile.toml` has no `[[require]]` entries). This is
  the no-root-dependency constraint: all comparison work stays in the isolated
  downstream package under `experiments/compare/`, which is built explicitly;
  the root gate remains `lake build SealeanAll` plus
  `tests/checks/axioms.sh`.
- **iris-lean dependency:** git URL
  `https://github.com/leanprover-community/iris-lean`, `git.subDir = "Iris"`,
  revision `9a4ae0df7ea421267d6cbed9496a3845dd14e1e1`, tag/ref `v4.35.0`.
  The repository at that commit resolves as `refs/tags/v4.35.0`.
- **Its toolchain:** `Iris/lean-toolchain` is `leanprover/lean4:v4.35.0`.
- **Transitive closure:** `Iris/lakefile.toml` requires `Qq` rev `v4.35.0` and
  `batteries` rev `v4.35.0`. The committed manifest
  `Iris/lake-manifest.json` pins `Qq` at
  `dce0ad79c486cb1fb504af04f953c3466b0c6db8` (repository
  `https://github.com/leanprover-community/quote4`) and `batteries` at
  `66e469188fe07963e5cf666c7d4433f45b8131c5` (repository
  `https://github.com/leanprover-community/batteries`). S1 commits the
  downstream manifest; IR1 records that this closure and manifest are part of
  the pin.

### 8.2 ProgramLogic import surface

The pinned package's `Iris/Iris/ProgramLogic.lean` re-exports every module under
`Iris/Iris/ProgramLogic/`. The modules present at the pin are:
`AbstractEctxLangCompleteness`, `AbstractLangCompleteness`, `AbstractWeakestPre`,
`Adequacy`, `Atomic`, `EctxiLanguage`, `EctxLanguage`, `EctxLifting`,
`Language`, `Lifting`, `OwnP`, `ThreadPool`, `TotalAdequacy`,
`TotalEctxLifting`, `TotalLifting`, `TotalWeakestPre`, `WeakestPre`.

The selected import surface and probe targets are:

- `Iris.ProgramLogic` (re-exports all ProgramLogic modules) and the selected
  modules `Language`, `WeakestPre`, `TotalWeakestPre`, `Adequacy`,
  `TotalAdequacy`, `ThreadPool`, `EctxLanguage`, `TotalLifting`,
  `TotalEctxLifting`, `OwnP`, `Atomic`, `Lifting`, `EctxLifting`,
  `AbstractWeakestPre`, `AbstractLangCompleteness`,
  `AbstractEctxLangCompleteness`, `EctxiLanguage`;
- declarations to probe: `Iris.ProgramLogic.Language` (`PrimStep`, `ToVal`,
  `Language`, `Language.Step`, `NSteps`, `Language.Context`),
  `Iris.ProgramLogic.wp_adequacy_gen`,
  `Iris.ProgramLogic.wp_strong_adequacy_gen`,
  `Iris.ProgramLogic.adequate`, `Iris.ProgramLogic.AdequateNoFork`,
  `Iris.ProgramLogic.twp_total`, `Iris.twp.to_wp`, `Iris.twp.bind`,
  `Iris.twp.atomic`, `Iris.twp.strong_mono`, `Iris.StateInterp`,
  `Iris.IrisGS_gen`, and `Iris.Stuckness` (declared in `Iris.BI.WeakestPre`
  at line 17 and used through the ProgramLogic imports).

The probe must record exact resolved names and types and `#print axioms` for
each selected declaration, and verify that no `sorryAx` occurs, including
through transitive imports. At the pinned revision the module inspection places
`Language` in `Iris.ProgramLogic.Language`; `StateInterp` and `IrisGS_gen` in
`WeakestPre.lean` under namespace `Iris`; `twp.to_wp`, `twp.bind`, `twp.atomic`
and `twp.strong_mono` under `Iris.twp` in `TotalWeakestPre.lean`; `twp_total`,
`adequate`, `AdequateNoFork`, `wp_adequacy_gen` and `wp_strong_adequacy_gen`
under `Iris.ProgramLogic`; and `Stuckness` in `Iris.BI.WeakestPre` under
namespace `Iris`, used through the ProgramLogic imports. The probe resolves and
records the actual names rather than trusting this summary.

### 8.3 Probe status and namespace/import audit

The pin resolves as `refs/tags/v4.35.0`. A grep pass over the pinned
`Iris/Iris/ProgramLogic` directory finds no active `sorry` or `axiom`; the
upstream `Iris/Iris/BI/Sbi.lean` (line 644) contains a commented-out `sorry`
inside a block comment. This is not a substitute for the compile probe and axiom
reports, which are obligatory before proof work (handoff-review item 7).

The namespace and import audit must record:

- namespace conflicts between `Sealean` and `Iris` (and any open namespaces),
  with explicit qualification of SeaLean and Iris values, states and
  expressions;
- the complete import closure including `Qq`, `batteries`, and any SeaLean
  parser-target draw-in from `Sealean/C/Source/Compose.lean`,
  `Sealean/C/Source/Fragment.lean` and `Sealean/C/Source/Progress.lean` (which
  draw in the parser target); S1's `experiments/compare/scripts/import_audit.sh`
  records the closure;
- the comparison package's Lake dependency on SeaLean and iris-lean, and the
  fact that the root package has no Lake dependencies and its build is
  unchanged.

## 9. Trusted assumptions and axiom policy

Every trusted assumption is explicit and carried at its boundary. The trusted
assumption inventory is:

1. **Lean kernel and pinned toolchain.** Lean `4.35.0` (`lean-toolchain`). The
   kernel checks terms and proofs; no stronger logic is assumed.
2. **iris-lean external dependency.** The exact commit
   `9a4ae0df7ea421267d6cbed9496a3845dd14e1e1`, tag `v4.35.0`, `Iris` subdir,
   committed manifest, and `Qq`/`batteries` pins in section 8. Upstream modules
   are used as a pinned external library; the compile probe records exact types
   and axiom dependencies. No silent upgrade or unexamined axiom is allowed.
3. **SeaLean frontend and source-binding trust.** The C reader, parser and
   lowerer are trusted; the kernel checks the emitted term equality and shape
   controls. Source binding is re-elaborated on a clean build after any C
   change; a parser mutation alone is not behavioural evidence. Compiled
   execution remains a separate trust boundary; no compiler, lowering, LLVM or
   Clang correspondence is claimed.
4. **Shared frozen statements.** `Verified`, `Run`, `RelatedRuns`,
   `RelatedInputs` and `RelatedOutputs` are owned by S2 and consumed unchanged;
   both arms ascribe to the same target. The canonical `Verified` form and the
   `Run` extra-conjunct rationale are as stated in section 3.
5. **Existing source semantics and contract vocabulary.**
   `Sealean.C.Source`, `Sealean.External` and `Sealean.Contracts` are reused;
   no duplicate state or evaluation layer is added. The projection
   `SequentialContract.toSingleThreadTheorem` drops functional postconditions
   and the footprint, so both statements are retained where needed.
6. **Axiom policy.** Every theorem reaching a contract may depend only on
   `propext`, `Classical.choice` and `Quot.sound`. No `sorryAx`, no extra
   `axiom`, and no `native_decide` proof escapes are allowed. Every
   contract-resting theorem gets `#print axioms` evidence; the root
   `tests/checks/axioms.sh` remains the root gate. Any further axiom must be
   recorded before use; none is planned.
7. **Scope and trust assumptions.** Deterministic sequential source execution,
   named entries, typed arguments, preallocated disjoint storage, no extern
   calls in the first comparison, and no addressable locals, dynamic
   allocation, concurrency, volatile observations or callbacks in the first
   comparison. No upstream Rocq/ReLoC result is assumed as proved for SeaLean C.
8. **Trust-boundary metadata.** Assumptions carried through `Sealean.External`
   are explicit and visible; no hidden or freely assumed helper contract is
   permitted.

## 10. Formalization route (IR2-IR7, G0-G4) and module map

The route is implemented through G4 for the CTT arm, IR2–IR7 and the X1 G4
Results/Checks modules; EV1 is implemented as the G5 evaluation record and the G5 report item A1 is implemented as well. The module paths below are the
locations under `experiments/compare/`; several items also record
notes in `docs/planning/views/`. The gate stop conditions are those of
`docs/planning/ROADMAP.md`.

| Gate | Items and modules | Required obligations | Stop or repair condition |
| --- | --- | --- | --- |
| G0 | S1: `experiments/compare/{lean-toolchain,lakefile.toml,lake-manifest.json}`, `Compare/Shared/PackageProbe.lean`, `scripts/{probe.sh,import_audit.sh}`, `docs/planning/views/package.md`. S2: `Compare/Shared/{Statements,SourceBinding,LowLevel,Workloads}.lean` and source fixtures. S3: `Compare/Shared/{Coverage,Differential}.lean`, `scripts/differential.sh`. IR1: `docs/planning/views/iris-reloc-contract.md` (this document). | Pins, compile probe, import audit, frozen common statements, exact C binding and nonempty admissions; identical frozen targets. | Toolchain mismatch, missing source path, unequal frozen targets, or untested import closure. |
| G1 | IR2: `Compare/Iris/Language.lean`, `Compare/Iris/Adequacy.lean`. IR3: `Compare/Iris/StateInterp.lean`, `Compare/Iris/TWP.lean`, `Compare/Iris/Examples/W0.lean`. | W0 in both arms, Iris language instance and adequacy, total verification of `Run`/`Verified`, physical heap interpretation, local frames, sentinel, wrong-store and real-fault controls. | Any axiom gap, a fault admitted as success, or only an end-state oracle. |
| G2 | IR4: `Compare/Iris/Loop.lean`, `Compare/Iris/Examples/W1.lean`. | W1 unary loop proofs, one-at-a-time and batched transfer, loop rule, replacement and direct relational exercise, odd cleanup, missing-cleanup mutant, intermediate-write limit, direct stuttering exercise. No separate Rocq reference arm is scheduled. | Missing totality or unsound right-side execution. |
| G3 | IR5: `Compare/Iris/Rel.lean`, `Compare/Iris/SpecMachine.lean`, `docs/planning/views/relo-adaptation.md`. IR6: `Compare/Iris/Fifo/Abstract.lean`, `Compare/Iris/Fifo/Shift.lean`, `Compare/Iris/Fifo/Client.lean`. | Sequential ReLoC fragment, abstract clients, Shift proofs, real source calls, client AST identity, linked source calls, continuation/body-run obligations, G3 freeze manifest. | A client reads representation details or helper calls remain assumptions. |
| G4 | IR7: `Compare/Iris/Fifo/Ring.lean`, `Compare/Iris/Fifo/Replace.lean`, `Compare/Iris/Checks.lean`. X1: `Compare/Results/Correspondence.lean`, `Compare/Results/Counterexamples.lean`, `Compare/Checks.lean`. | Ring trials, all four linked proofs (shift/shift, shift/ring, ring/shift, ring/ring via the same theorem), mutation results, correspondence and counterexamples, third-resource framing, distinguishing-head client counterexample, N=3 wrong-tail/full-push/empty-pop controls. | Record a failed trial if frozen files change. |
| G5 (report, outside the Arm B proof path) | EV1 (implemented): `experiments/compare/scripts/replay.sh`, `scripts/trial.sh`, `results/raw/`, `results/environment/`, `docs/planning/views/evaluation.md`. A1 (implemented): [docs/planning/views/account.md](account.md), [experiments/compare/results/report.md](../../../experiments/compare/results/report.md), [experiments/compare/scripts/account_check.sh](../../../experiments/compare/scripts/account_check.sh). | Replay and trial harness, raw costs, limits, failures and recommendation; cost equality is an observed finding, never a required outcome. | If only unary reuse works, restrict the conclusion to unary reuse. |

Dependencies and exclusions:

- S1 and IR1 start independently. S2 consumes S1. S3, CT1 and IR2 consume S2.
  IR2 consumes IR1, S1 and S2. IR3 consumes IR2, S2 and S3. IR4 consumes IR3.
  IR5 consumes IR2, IR3 and IR4. IR6 consumes IR5 and S2. IR7 consumes IR6.
  X1, EV1 and A1 consume the listed items as recorded in the roadmap.
- Arm B does not import Arm A; both may import `Compare/Shared`, and
  `Compare/Results` is outside both proof paths and may import both arms.
- The optional thin CTT interface over Arm B is deferred and not a blocking
  roadmap item.

Status honesty: the CTT arm, IR2–IR7 and the X1 G4 Results/Checks modules are
implemented; EV1 is implemented as the G5 evaluation record, and the G5 report item A1 is implemented as well.

## 11. Departures from upstream ReLoC

Every departure from upstream ReLoC is fixed here before implementation. IR5's
later `docs/planning/views/relo-adaptation.md` may elaborate these points but
must not contradict them without revising this contract.

- **Sequential setting.** Upstream ReLoC is a concurrent relational logic with
  fork and interleaving. Arm B has no concurrency, no forked threads and no
  interleavings; the language adapter
  uses empty observations and no forked threads, and adequacy is proved for the
  sequential fragment only. Reason and consequence: the SeaLean source
  semantics is deterministic and single-threaded, and the comparison restricts
  to that admitted fragment.
- **Target language and semantics.** Upstream ReLoC targets HeapLang. Arm B
  targets the SeaLean C source semantics (`SState`, `SStep`, `SCont`,
  `SResume`, `SResumeRet`, `SStep.loopEnter`, `loopFault`) with its block/byte
  heap model, permissions, initialization and fault vocabulary. No new
  executable language is introduced; the language instance closely follows the
  existing source semantics rather than translating it into HeapLang.
- **Memory identity.** Upstream ReLoC is stated over HeapLang
  configurations/heaps. SeaLean's physical `Mem` has explicit block identities,
  so here the left and right configurations have distinct memory identities
  (different block IDs, contents and step counts are allowed), paired ownership
  and a physical heap interpretation on each side; the right side may take a
  different number of steps. Consequence: representation changes with different
  private layouts and block IDs are supported.
- **Specification-side execution and right-side authority.** Upstream ReLoC
  uses a specification thread with an invariant over the right execution. Arm B
  uses a linear token for the right control state and its owned heap plus a
  reachable-from-initial witness. Every right advance requires a checked
  `SStep` or finite `SRunN` segment, threaded through a sealed invariant or a
  proof-relevant execution witness carried with the token; a freely writable
  ghost token is rejected, and no rule may forge an unreached right
  configuration. Reason: the sequential adaptation must make reachability
  explicit without an upstream concurrent specification-thread adequacy theorem.
- **Adequacy.** The sequential adaptation requires its own adequacy proof; an
  upstream ReLoC adequacy theorem does not automatically apply. No claim is
  made that upstream ReLoC verifies SeaLean C, and no unproved semantics
  connection to HeapLang is claimed. The frozen targets are discharged by the
  Iris adequacy bridge plus the relational adequacy theorem.
- **Asynchronous or different step counts.** Arm B's left symbolic steps and
  zero or more right steps allow the two sides to take different numbers of
  steps (one side may take two steps where the other takes one). Relational
  iteration uses a common abstract index or a weak simulation with finite
  stretches on either side and a progress measure for unmatched work; the odd
  and cleanup case is handled explicitly.
- **Totality and direction.** Arm B requires unary totality on both sides,
  retains directed refinements separately, and claims equality only under
  stated sufficient conditions. The sequential total bounded-interface relation
  is narrower than general concurrent contextual refinement.
- **Framing, third resource and representation independence.** Arm B has an
  independent frame rule, a third framed resource and hidden private state;
  public observations are limited to return/status, abstract contents and
  client-owned memory through the agreed relation. Abstract operation calls and
  client compatibility are explicit rules. Final-state agreement alone is not
  an oracle; hidden reads, restoration-only writes and overlapping ownership
  are rejected.
- **Source-call and helper treatment.** Helper calls are actual linked source
  calls using the source continuation and body-run machinery (`SResumeRet`,
  casts and helper lookups). Continuation-polymorphic summaries or a checked
  lifting lemma are required; there are no function pointers, no opaque helper
  summaries and no invented summary transitions. A proof about a freestanding
  function at `.stop` does not automatically describe a callee in a caller
  frame.
- **Client and functional lifting.** Arm B must state whether a generic lifting
  from unary functional specifications yields the internal relational judgment
  of `Refines` or only the external comparison theorem (an unresolved choice in
  section 13). It must not require re-proving the loop per client.
- **Inherited design ideas versus changes.** From upstream ReLoC, Arm B
  inherits the design idea of specification-side symbolic execution with ghost
  state, a distinguished right configuration and a public relation over
  observations. It changes the language, concurrency model, adequacy proof,
  reachability mechanism, memory identity discipline, framing account,
  fault/stuck/divergence handling and client presentation as stated above. The
  exact anti-forgery argument for the right token and the representation of
  reachability are resolved in IR5.

## 12. Non-goals and scope limits

- No root Lake dependency, root source/Lean change, new package, script, test
  or other repository file in IR1; IR1 adds only this contract page.
- No second executable language, state/evaluation relation or duplicate source
  semantics.
- No compiler, lowering, LLVM or Clang correspondence claim, and no generated
  code correctness claim.
- No concurrency, weak memory, scheduling, threads, callbacks or volatile
  observations.
- No addressable locals, dynamic allocation or `externCall` execution in the
  first comparison; only preallocated disjoint storage and deterministic
  sequential source execution.
- No upstream Rocq/ReLoC reference arm in this roadmap; upstream ReLoC is a
  design reference, not a proved SeaLean C verifier.
- No equal-cost success condition; cost differences are valid findings.
- No optional CTT-over-Iris control unless run later and marked optional.
- No claim that IR2–IR7 proofs, benchmarks or clients are already implemented
  or verified.
- No changes to `experiments/parquet`, `experiments/json-bench` or existing
  docs outside this contract page.

## 13. Unresolved theory choices

The following choices remain open. Each is unresolved, not an implicit
assumption; a later item decides it and must update this contract if the chosen
representation changes a judgment or rule schema.

- **Adequacy route.** Options: `wp_adequacy_gen`/`wp_strong_adequacy_gen` versus
  a no-fork adapter with a `SourceResult`-bearing return and proved
  final-memory equality (or strong adequacy for final-state recovery). Obligation:
  prove final-memory equality for reachable returns and keep the adapter's
  memory component inaccessible to source clients. Decided and recorded by IR2.
- **Heap interpretation granularity.** Options: whole blocks versus byte ranges;
  a fixed finite map for the owned region plus an explicit unchanged complement
  versus arbitrary `Mem.blocks`. Obligation: satisfy section 4.3 while
  preserving `Mem.next`, layout, sizes and permissions. Decided by IR3; whole
  state ownership is only for the first import probe.
- **Continuation handling.** Options: `twp.bind` with a proved
  `Language.Context` instance versus continuation-specific lemmas. Obligation:
  prove the sequencing/call rules against actual source continuations without an
  invented step. Decided and recorded by IR2/IR3.
- **Sequential ReLoC reachability representation.** Options: a sealed invariant
  over the right configuration versus a proof-relevant execution witness
  threaded with the token. Obligation: prove the exact anti-forgery argument so
  no exported rule or adequacy theorem can forge an unreached right
  configuration. Decided and recorded by IR5.
- **Relational iteration progress.** Options: common abstract index versus weak
  simulation with finite step stretches and a decreasing measure for unmatched
  work. Obligation: cover the odd/cleanup case and matched public observations.
  Decided by IR4/IR5.
- **Generic lifting from unary functional specifications.** Options: produce the
  internal relational judgment of `Refines` versus only the external comparison
  theorem. Obligation: state and prove which one, and preserve client invariant,
  rank and failure branches without re-proving the loop per client. Decided by
  IR5/IR6.
- **Physical heap interpretation access/read-write footprint and access
  confinement.** Options: a checked read/write footprint judgment over
  `evalExpr`, `evalAddr`, `storeLValue`, guards and calls versus an instrumented
  relation proved to erase to `SStep`. Obligation: establish locality and access
  confinement, not only a final byte frame. Decided by IR3.
- **`Verified` canonical form and `Run` redundant conjunct finalization.**
  Options: retain the conjunction with the equivalence proof once, or freeze the
  canonical definition. Obligation: S2 owns the frozen bytes; IR1 records the
  canonicalization and `Run` rationale. Decided and frozen by S2.
- **Exact resolved Iris declaration names, namespaces and aliases, and axiom
  reports.** Obligation: S1/IR2 compile probe records them, including
  `StateInterp`, `IrisGS_gen`, `Stuckness`, `twp.*` and the ProgramLogic
  adequacy and TWP declarations, before proof work. Decided by S1/IR2.
- **`native_decide`/kernel reduction route and any tolerated upstream axioms.**
  Policy: no `native_decide`, no `sorryAx`, allowed axioms only (`propext`,
  `Classical.choice`, `Quot.sound`). Any future exception must be recorded
  before use; none is planned. Decided at the point of any proposed exception
  and recorded in the axiom evidence.
- **W2 representation/client lifting details, third resource and
  distinguishing-client counterexample.** Obligation: settle the third-resource
  framing and the distinguishing-head client counterexample and identify the
  client premise it violates. Decided by IR6/IR7/X1.
- **Optional CTT-over-Iris interface.** Status: deferred and optional; if run
  after G5 it is recorded separately and marked optional. Not a blocking item.

## 14. References

Repository and verified upstream references (checked in this repository or the
pinned checkout):

- `docs/planning/ROADMAP.md`: IR1–IR7, S1–S3, X1, EV1, A1, the workload ladder
  and gates G0–G5.
- `docs/planning/views-handoff-review.md`: adopted points and corrections 1–11.
- `docs/contract-interface.md`: the stable `Sealean.External` surface,
  `SingleThreadTheorem`, `SequentialContract`, `SequentialContract.Satisfies`,
  `SequentialContract.toSingleThreadTheorem`, and the JSON-free `SourceRun`
  vocabulary.
- `docs/c-semantics.md`: the source semantics, values, memory model, faults,
  contracts, limits and trust boundaries (including CompCert/Clight and
  CertiRocq background references).
- `AGENTS.md`: pins (Lean `4.35.0`), the no-root-dependency constraint, allowed
  axioms, and build/check commands.
- `Sealean/C/Source/{Syntax,Exec,SourceRun,Program,Candidate,PinnedSlice,Compose,Fragment,Progress}.lean`,
  `Sealean/External.lean`, `Sealean/External/Compose.lean`,
  `Sealean/Contracts/{Assertion,Contract,Footprint,Frame,Safety}.lean`,
  `Sealean/Core/{Val,Mem,Basic}.lean`, and `Sealean/C/Frontend/Translate.lean`.
- Upstream iris-lean pinned dependency: repository
  `https://github.com/leanprover-community/iris-lean`, commit
  `9a4ae0df7ea421267d6cbed9496a3845dd14e1e1` (tag `v4.35.0`), subdirectory
  `Iris/`; the pinned `Iris/lean-toolchain`, `Iris/lakefile.toml`,
  `Iris/lake-manifest.json`, `Iris/Iris/ProgramLogic.lean` and
  `Iris/Iris/ProgramLogic/*.lean` modules listed in section 8.
- Upstream porting index: `https://leanprover-community.github.io/iris-lean/`
  (standard upstream reference; not fetched as part of the contract).

Literature and standard citations (standard bibliographic references, not
verified repository artifacts):

- ReLoC project: `https://iris-project.org/reloc/` (standard).
- Frumin, Krebbers and Birkedal, *ReLoC Reloaded: A Mechanized Relational
  Logic for Fine-Grained Concurrency and Logical Atomicity*,
  `https://lmcs.episciences.org/7708` (standard citation), for the logical
  relation and specification-side symbolic execution.
- R. Jung, D. Swasey, F. Sieczkowski, K. Svendsen, A. Turon, L. Birkedal and
  D. Dreyer, "Iris: Monoids and Invariants as an Orthogonal Basis for
  Concurrent Reasoning", POPL 2015 (standard citation).
- R. Jung, R. Krebbers, J.-H. Jourdan, A. Bizjak, L. Birkedal and D. Dreyer,
  "Iris from the ground up: A modular foundation for higher-order concurrent
  separation logic", Journal of Functional Programming 28 (2018), e20
  (standard citation).
- D. Frumin, R. Krebbers and L. Birkedal, "ReLoC: A Mechanised Relational
  Logic for Fine-Grained Concurrency", LICS 2018 (standard citation).
- Iris total weakest precondition documentation on Rocq:
  `https://plv.mpi-sws.org/rocqdoc/iris/iris.program_logic.total_weakestpre.html`
  and total adequacy:
  `https://plv.mpi-sws.org/coqdoc/iris/iris.program_logic.total_adequacy.html`
  (standard upstream documentation references).
- Nuprl equality and membership:
  `https://nuprl-web.cs.cornell.edu/sfa/Nuprl/NuprlPrimitives/Xequality_doc.html`
  (standard), for the CTT judgemental starting point.
- Birkedal, Torp-Smith and Yang (2006), §§4–5,
  `https://lmcs.episciences.org/2232` (standard), and Birkedal and Yang (2008),
  `https://lmcs.episciences.org/825` (standard), for indexed PERs, framing and
  relational parametricity.
- Background/standard citations for the memory and value model, as listed in
  `docs/c-semantics.md`: Zoë Paraskevopoulou, *The CertiRocq Verified Compiler*,
  `https://zoep.github.io/blog/2026/12/04/certirocq-verified-compiler/`;
  CertiRocq's `theories/Codegen/pipeline_correctness_C.v`
  (`https://github.com/CertiRocq/certirocq/blob/main/theories/Codegen/pipeline_correctness_C.v`);
  and CompCert's `cfrontend/Clight.v`
  (`https://github.com/AbsInt/CompCert/blob/master/cfrontend/Clight.v`),
  `common/Values.v`
  (`https://github.com/AbsInt/CompCert/blob/master/common/Values.v`),
  `common/Memdata.v`
  (`https://github.com/AbsInt/CompCert/blob/master/common/Memdata.v`) and
  `common/Memory.v`
  (`https://github.com/AbsInt/CompCert/blob/master/common/Memory.v`). These
  are background citations, not a new semantics import of this contract.
