# Iris loop rule and the W1 replacement

This page records the Iris loop rule in
[`experiments/compare/Compare/Iris/Loop.lean`](../../../experiments/compare/Compare/Iris/Loop.lean)
and the W1 replay, unary contracts, replacement, relational exercise, controls
and cost rows in
[`experiments/compare/Compare/Iris/Examples/W1.lean`](../../../experiments/compare/Compare/Iris/Examples/W1.lean).
The two modules are an isolated layer over SeaLean's existing C source
semantics, the Iris language instance, adequacy adapter, physical state
interpretation and TWP rules of
[the W0 Iris page](w0-iris.md), and the frozen shared comparison foundation:
they introduce no second executable language, state model, memory model or
operational semantics, and they import no CTT module. Every declaration
described here is in namespace `Compare.Iris`; names are unqualified in that
namespace while module paths remain `Compare.Iris.*`.

The page records proved declarations and their stated assumptions only. It
consumes unchanged the frozen shared targets, low-level memory vocabulary,
workload descriptors, source bindings and coverage map in
[the shared statements page](statements.md), the Iris language and adequacy
bridge in [the Iris language page](iris-language.md), the heap-resource,
state-interpretation and TWP layer in [the W0 Iris page](w0-iris.md), and the
pinned `iris-lean` v4.35.0 dependency of
[the comparison package record](package.md). The loop-rule and W1 choices
recorded below resolve the open loop-rule and relational-iteration choices
listed in [the Iris and sequential ReLoC theory contract](iris-reloc-contract.md)
(sections 6.1, 6.2 and 13); the physical-access footprint and access-confinement
layer in [the W0 Iris page](w0-iris.md) is consumed unchanged. The frozen W1
fixture bytes are recorded in
[the comparison C fixtures](../../../experiments/compare/c/README.md).

## 1. Purpose, scope and trust boundaries

### Owned modules and exact imports

`Compare.Iris.Loop` in `experiments/compare/Compare/Iris/Loop.lean` defines
the ghost-indexed loop vocabulary, source loop-step and `StepAccess` binding
lemmas, the main TWP loop rule, its `TWPFor` packaging, the total-normalisation
and return corollary, guard-fault derivation and rejection, the countdown loop
witnesses and the `spin` divergence rejection. Its exact imports are:

```lean
import Compare.Iris.Language
import Compare.Iris.Adequacy
import Compare.Iris.StateInterp
import Compare.Iris.TWP
import Iris.ProofMode
import Iris.ProgramLogic.TotalAdequacy
import Sealean.C.Source.Exec
import Sealean.C.Source.Fragment
import Sealean.C.Source.SourceRun
import Sealean.Contracts.Footprint
import Sealean.External.Compose
```

`Compare.Iris.Examples.W1` in
`experiments/compare/Compare/Iris/Examples/W1.lean` defines the W1 function
terms, loop conditions, iteration bodies, cleanup statement, loop-head
invariants, ghost states, unary TWP contracts, frozen `Compare.Verified`
targets, concrete witnesses, placement-explicit replacement, direct relational
exercise, incremental equality, intermediate-write observation and
missing-cleanup mutant. Its exact imports are:

```lean
import Compare.Iris.Loop
import Compare.Iris.TWP
import Compare.Iris.StateInterp
import Compare.Iris.Adequacy
import Compare.Shared.Statements
import Compare.Shared.LowLevel
import Compare.Shared.Workloads
import Compare.Shared.SourceBinding
import Sealean.C.Source.Candidate
import Sealean.C.Source.Exec
import Sealean.C.Source.Fragment
import Sealean.C.Source.SourceRun
import Sealean.Contracts.Footprint
import Sealean.Contracts.Assertion
import Sealean.External.Compose
```

Neither module imports `Compare.CTT` or mentions any CTT declaration. The root
`Sealean` package, root Lake files, toolchain file, the pinned shared
comparison modules, the Iris modules `Language`, `Adequacy`, `StateInterp`,
`TWP` and `Examples/W0`, and the CTT modules are not modified; the two modules
belong only to the isolated package under `experiments/compare/`.

### Scope and trust boundaries

- **Source semantics are consumed, not redefined.** Every rule, witness and
  W1 proof is stated over `Sealean.C.Source` definitions: `SState`, `SOutcome`,
  `SStep` (including `SStep.loopEnter`, `SStep.seqStep`,
  `SStep.assignLocal`, `SStep.assignHeap`, `SStep.iteTrue`/`iteFalse`,
  `SStep.retNone`/`retSome`, `SStep.skipStep`, `SStep.declOk`), `SCont`
  (including `.loop`, `.seq`, `.stop`), `SResume` (`loopTrue`, `loopFalse`,
  `loopFault`, `seq`) and `SResumeRet` from `Sealean.C.Source.Exec`, `SRunN`, `SHaltsTo`,
  `SDiverges`, `initState`, `evalExpr`, `evalCond`, `evalAddr`,
  `storeLValue`, `castVal`, `bindParams`, `Env`, `Mem`, `Chunk`, `Fault` and
  `RetPass`. The Iris side consumes `Expr`, `Expr.runningExpr`,
  `Expr.initExpr`, `SourceResult`, `IrisGS_gen`, `StateIso`, `HeapGF`,
  `CellMapF`, `HeapMap`, `cellMapOf`, `heapAuth`, `heapOwn`, `physInterp2`,
  `physStateI`, `HeapShape2`, `CellDomain`, `CellContents`, `AgreesOn`,
  `CondReads`, `ExprReads`, `StepAccess`, `OutcomeTransport`, `TWPFor` and
  `WP ... @ Iris.Stuckness.NotStuck` from `Compare.Iris`.
- **The W1 program comes from the frozen shared fixture.** `Compare.w1Prog` is
  generated by `candidateProgram` in `Compare.Shared.SourceBinding` from the
  frozen C bytes
  [`experiments/compare/c/w1/w1.c`](../../../experiments/compare/c/w1/w1.c),
  with entries `"transfer_one"` and `"transfer_two"`, signature
  `([.ptr .u32, .ptr .u32, .u32], .void)`, admission witnesses `w1_admission`
  and `w1_two_admission`, body pins `w1_one_body` and `w1_two_body`, and the
  shape census `w1_census`. The shared contract is `Compare.w1Contract D` for
  placements `D : W1Placement`; `w1PlacementWitness` and
  `w1Placement_witness` provide the concrete well-formed placement. For the
  frozen program, the W1 module supplies only the matching function terms
  `w1OneFunc`/`w1TwoFunc` and proves lookup equalities to them.
- **The missing-cleanup mutant is inline C in the owned module.** It is
  generated by `candidateProgram` from a string literal in `Examples/W1.lean`,
  not from a fixture file. It uses the frozen `"transfer_two"` entry and
  signature `([.ptr .u32, .ptr .u32, .u32], .void)`.
- **No compiler or lowering claim.** No statement here asserts a C compiler,
  loader, LLVM, ABI or lowering correspondence. The shared source-binding trust
  boundary in [the shared statements page](statements.md) applies unchanged.
- **No full C type system.** The loop rule is a semantic TWP rule for the named
  statement and continuation shapes; it is not a syntactic typing derivation
  system or completeness theorem. The W1 contracts are semantic total
  correctness statements over `Sealean.C.Source`.
- **No CTT rule is replaced or re-exported.** `rule_loop` in
  `Compare.CTT.Loop` and `rule_iteration` in `Compare.CTT.Rules` are unchanged
  and not imported. `rule_loop` in `Compare.Iris.Loop` is a separate
  coexisting Iris TWP loop rule.
  The structural step rules `twp_loop_true` and `twp_loop_false` in
  `Compare.Iris.TWP` remain unchanged; they carry no invariant, rank or exit
  postcondition and are not replaced.

## 2. Iris loop rule

### Ghost state and source loop states

`Loop.lean` defines the ghost bundle for a loop with ghost type `G`:

```lean
structure LoopGhost (G : Type) where
  inv : G → Env → Mem → Prop
  rank : G → Env → Mem → Nat
```

`inv` is the ghost-indexed invariant and `rank` is a natural-number measure.
There is no owned-footprint field: ownership is the Iris private heap map
`heapOwn γ M` over the private footprint `priv` under `HeapShape2 priv pub
snap`, with invariant states carrying `CellDomain M priv` and `CellContents M m`
facts.

The two source loop states are the loop head (the entry/test point) and the
body entry (after the true-guard `SStep.loopEnter` resumption):

```lean
def loopHeadState (p : Program) (retTy : STy) (c : SExpr) (body : SStmt)
    (k : SCont) (env : Env) (m : Mem) : SState :=
  ⟨env, m, p, retTy, .loop c body, k⟩

def loopBodyState (p : Program) (retTy : STy) (c : SExpr) (body : SStmt)
    (k : SCont) (env : Env) (m : Mem) : SState :=
  ⟨env, m, p, retTy, body, .loop c body k⟩
```

In `loopBodyState` the continuation is `.loop c body k`, so after the last body
statement the guard is re-tested immediately; `loopHeadState` carries the outer
continuation `k`, which is resumed when the guard is false.

### Source loop-step and access-binding lemmas

The module binds the rule to the actual `SStep.loopEnter`,
`SResume.loopTrue`, `SResume.loopFalse` and `SResume.loopFault` constructors:

```lean
theorem loop_true_step {p : Program} {retTy : STy} {c : SExpr} {body : SStmt}
    {k : SCont} {env : Env} {m : Mem} (h : evalCond env m c = .ok true) :
    SStep (loopHeadState p retTy c body k env m)
      (.step (loopBodyState p retTy c body k env m))

theorem loop_false_seq_step {p : Program} {retTy : STy} {c : SExpr}
    {body rest : SStmt} {k : SCont} {env : Env} {m : Mem}
    (h : evalCond env m c = .ok false) :
    SStep (loopHeadState p retTy c body (.seq rest k) env m)
      (.step ⟨env, m, p, retTy, rest, k⟩)

theorem loop_fault_step {p : Program} {retTy : STy} {c : SExpr} {body : SStmt}
    {k : SCont} {env : Env} {m : Mem} {f : Fault}
    (h : evalCond env m c = .error f) :
    SStep (loopHeadState p retTy c body k env m) (.fault f)
```

`loop_true_step` is `SStep.loopEnter (SResume.loopTrue h)`;
`loop_false_seq_step` is `SStep.loopEnter (SResume.loopFalse h SResume.seq)`;
`loop_fault_step` is `SStep.loopEnter (SResume.loopFault h)`.

`StepAccess` is the type-valued transport witness of `Compare.Iris.StateInterp`
(a step, its read and write footprints, and a `read_step` transport under
`AgreesOn`). Because `StepAccess` is a `Type`-valued structure, the two access
constructors are definitions:

```lean
def stepAccess_loop_true {p : Program} {retTy : STy} {c : SExpr}
    {body : SStmt} {k : SCont} {env : Env} {m : Mem} {R : Footprint}
    (h : evalCond env m c = .ok true) (hreads : CondReads env m c R) :
    StepAccess (loopHeadState p retTy c body k env m)
      (.step (loopBodyState p retTy c body k env m))

def stepAccess_loop_false_seq {p : Program} {retTy : STy} {c : SExpr}
    {body rest : SStmt} {k : SCont} {env : Env} {m : Mem} {R : Footprint}
    (h : evalCond env m c = .ok false) (hreads : CondReads env m c R) :
    StepAccess (loopHeadState p retTy c body (.seq rest k) env m)
      (.step ⟨env, m, p, retTy, rest, k⟩)
```

Each builds a `StepAccess` with read footprint `R`, empty write footprint and
the actual `SStep.loopEnter` step, transporting the guard evaluation under
`AgreesOn` through `CondReads` and the monotonicity of `AgreesOn` in its
footprint argument. No standalone guard state or invented transition is
introduced.

### Main TWP loop rule

The loop rule is:

```lean
theorem rule_loop {hlc : Iris.HasLC}
    [iG : Iris.IrisGS_gen hlc Expr HeapGF] {γ : GName}
    {priv pub : Footprint} {snap : Mem} {M0 : HeapMap}
    {p : Program} {retTy : STy} {c : SExpr} {body : SStmt} {k : SCont}
    {G : Type} {g0 : G} {env0 : Env} {m0 : Mem} (L : LoopGhost G)
    {φ : SourceResult → Prop}
    (hSI : StateIso iG γ priv pub snap)
    (hshape0 : HeapShape2 priv pub snap m0)
    (hdom0 : CellDomain M0 priv) (hcont0 : CellContents M0 m0)
    (hInit : L.inv g0 env0 m0)
    (hGuard : ∀ g env m, L.inv g env m → ∃ b : Bool, evalCond env m c = .ok b)
    (hTrueAccess : ∀ g env m, L.inv g env m → evalCond env m c = .ok true →
      StepAccess (loopHeadState p retTy c body k env m)
        (.step (loopBodyState p retTy c body k env m)))
    (hFalse : ∀ g env m M, L.inv g env m → HeapShape2 priv pub snap m →
      CellDomain M priv → CellContents M m → evalCond env m c = .ok false →
      ∃ s' : SState, SResume env m p retTy k (.step s') ∧
        HeapShape2 priv pub snap s'.mem ∧ CellDomain M priv ∧
        CellContents M s'.mem ∧
        Nonempty (StepAccess (loopHeadState p retTy c body k env m) (.step s')) ∧
        (heapOwn γ M -∗ WP (Expr.runningExpr s') @ Iris.Stuckness.NotStuck ;
          ⊤ [{ r, iprop(⌜φ r⌝) }]))
    (hBody : ∀ g env m M, L.inv g env m → HeapShape2 priv pub snap m →
      CellDomain M priv → CellContents M m → evalCond env m c = .ok true →
      (∀ g' env' m' M', L.inv g' env' m' → L.rank g' env' m' < L.rank g env m →
        HeapShape2 priv pub snap m' → CellDomain M' priv → CellContents M' m' →
        evalCond env' m' c = .ok true →
        heapOwn γ M' -∗ WP (Expr.runningExpr (loopBodyState p retTy c body k env' m')) @
          Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]) →
      heapOwn γ M -∗ WP (Expr.runningExpr (loopBodyState p retTy c body k env m)) @
        Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]) :
    heapOwn γ M0 -∗ WP (Expr.runningExpr (loopHeadState p retTy c body k env0 m0)) @
      Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]
```

The conclusion is a total weakest-precondition under `Iris.Stuckness.NotStuck`
at the loop-head state, with pure postcondition `φ` and the owned heap map
precondition `heapOwn γ M0`. The premises are:

- `hSI`, `hshape0`, `hdom0` and `hcont0`: the fixed state isomorphism, initial
  memory shape, private domain and private contents facts;
- `hInit`: the initial ghost state `g0` satisfies the invariant at
  `(env0, m0)`;
- `hGuard`: total guard evaluation to some boolean at every invariant
  state (no guard error);
- `hTrueAccess`: a `StepAccess` from the loop head to the body entry under
  the true guard;
- `hFalse`: for a false guard, an actual continuation resumption
  `SResume env m p retTy k (.step s')`, post-resumption memory shape/domain/
  contents facts, a `StepAccess` from the loop head to that step, and a `WP` for
  `s'` from the same owned map `M`;
- `hBody`: for a true guard, a `WP` for the body entry under `heapOwn γ M`,
  given as a hypothesis the inductive `WP` obligation for every invariant body
  state of strictly smaller natural rank with the same private/public/snapshot
  and map-shape context.

No premise is hypothesis-free: the proof constructs the loop-head `WP` from
actual source steps and continuation resumptions.

### Strong-induction derivation

The proof first establishes a body-run lemma by strong induction on
`L.rank g env m` (`Nat.strongRecOn`): for every body state whose invariant holds,
whose guard is `true`, and whose rank equals `n`, the induction hypothesis is
passed to `hBody` for every strictly smaller rank state `(g', env', m', M')`.
The induction step calls `hBody` on the current state and instantiates the
supplied hypothesis with the recursive call at `L.rank g' env' m'`.

The loop-head `WP` then splits on the total guard `hGuard`:

- **False guard.** `hFalse` supplies the actual resumption step `s'`, its memory
  shape/domain/contents facts, the `Nonempty (StepAccess ...)` witness (chosen
  with `Classical.choice`) and the `WP` for `s'`. The rule applies
  `twp_step_continue` with `M' = M` and the state-isomorphism premise `hSI` to
  move from the loop head to `s'` and discharge the continuation `WP`. The
  resumption comes from `SResume.loopFalse` and the source continuation `k`
  (for the W1 and countdown loops, `k` begins with `.seq (.ret none) .stop` or
  `.seq (.seq cleanup (.ret none)) .stop`); no guard-only state is invented.
- **True guard.** The rule applies `twp_step_continue` with
  `M' = M` and `loopHeadState → loopBodyState` through `hTrueAccess`; the
  continuation `WP` is the strong-induction body lemma at `L.rank g env m`.
  Because `SResume` constructors only produce `.step` or `.fault` and never
  `.ret`, requiring the false-guard resumption to produce a `.step s'` is
  complete for non-faulting continuations.

The rule itself assumes only total guard evaluation; guard faults are handled
by the separate fault derivation and rejection theorems below.

### TWPFor packaging and total-normalisation corollary

`rule_loop_TWPFor` packages the rule into the frozen `TWPFor` interface without
a new state interpretation. Its conclusion is:

```lean
TWPFor HeapGF (Expr.runningExpr (loopHeadState p retTy c body k env0 m0)) m0 φ
```

Its premises include `hclosed : priv.Closed`,
`hcell : ∀ l ∈ priv, ∃ v, m0.cell? l.block l.off = some v`,
`hshape0 : HeapShape2 priv pub m0 m0`, `hInit`, `hGuard`, `hTrueAccess`,
`hFalse` and `hBody`. The `hFalse` and `hBody` premises universally quantify
their own `{hlc' : Iris.HasLC}` and `[iG' : Iris.IrisGS_gen hlc' Expr HeapGF]`
with a `StateIso iG' γ priv pub m0 →` premise, so the `WP` notation has its
`TotalWp` instance and state interpretation for the ghost index introduced
inside the `TWPFor` proof.

The proof allocates `γ` and `M0 = cellMapOf m0 priv` with `heap_init` from the
`hclosed`/`hcell` facts; chooses the state interpretation
`physStateI γ priv pub Footprint.empty m0`, fork postcondition
`fun _ => iprop(True)`, and monotonicity via `Iris.fupd_intro`; proves the
`StateIso` obligation by `rfl`; splits `heapAuth γ M0` into the state
interpretation and `heapOwn γ M0` into the weakest precondition; and applies
`rule_loop` to the allocated map and interpretation.

The total-normalisation and return corollary is:

```lean
theorem rule_loop_normalizes {p : Program} {retTy : STy} {c : SExpr}
    {body : SStmt} {k : SCont} {env : Env} {m : Mem} {φ : SourceResult → Prop}
    (h : TWPFor HeapGF (Expr.runningExpr (loopHeadState p retTy c body k env m)) m φ) :
    Relation.StronglyNormalizing Iris.ProgramLogic.Language.ErasedStep
        ([Expr.runningExpr (loopHeadState p retTy c body k env m)], m) ∧
      ∃ r : SourceResult,
        SHaltsTo (loopHeadState p retTy c body k env m) (.ret r.v r.mem) ∧ φ r
```

It uses `stronglyNormalizing_of_TWPFor`, `adequate_running_of_TWPFor`,
`adequate_noFork_of_adequate`, `exists_done_of_adequateNoFork_sn` and
`haltsTo_of_reachable_done` from the adequacy layer to turn a loop-head
`TWPFor` into strong normalization of the erased running configuration and an
actual returning `SHaltsTo` run satisfying `φ`. No divergence, stuck or fault
escape is possible under a `TWPFor` hypothesis.

### Guard-fault derivation, rejection and witness

Three theorems handle guard faults:

```lean
theorem rule_loop_guard_fault {p : Program} {retTy : STy} {c : SExpr}
    {body : SStmt} {k : SCont} {env : Env} {m : Mem} {f : Fault}
    (h : evalCond env m c = .error f) :
    SStep (loopHeadState p retTy c body k env m) (.fault f) ∧
      SHaltsTo (loopHeadState p retTy c body k env m) (.fault f)

theorem rule_loop_guard_fault_not_TWPFor {p : Program} {retTy : STy} {c : SExpr}
    {body : SStmt} {k : SCont} {env : Env} {m : Mem} {f : Fault}
    {φ : SourceResult → Prop} (h : evalCond env m c = .error f) :
    ¬ TWPFor HeapGF (Expr.runningExpr (loopHeadState p retTy c body k env m)) m φ
```

`rule_loop_guard_fault` uses `loop_fault_step` and `SHaltsTo.fault
(SRunN.fault ...)`. `rule_loop_guard_fault_not_TWPFor` assumes a `TWPFor`,
applies `rule_loop_normalizes` to obtain a returning `SHaltsTo` result and
contradicts it with the faulting run via `SHaltsTo_deterministic`. Because
faults are terminal non-returning outcomes, a faulting guard can never satisfy
the total returning target; guard totality is therefore a genuine premise.

The concrete witness `rule_loop_guard_fault_witness` uses the unbound variable
guard `.var "missing" STy.u32` in the empty environment and empty memory:

```lean
theorem rule_loop_guard_fault_witness :
    evalCond (fun _ => none) Mem.empty (.var "missing" STy.u32) =
        .error .unboundVariable ∧
      SStep (loopHeadState { funcs := [] } STy.void (.var "missing" STy.u32)
          .skip .stop (fun _ => none) Mem.empty) (.fault .unboundVariable) ∧
      ¬ TWPFor HeapGF
          (Expr.runningExpr (loopHeadState { funcs := [] } STy.void
            (.var "missing" STy.u32) .skip .stop (fun _ => none) Mem.empty))
          Mem.empty (fun _ => True)
```

### Countdown witnesses for zero, one and several iterations

`Loop.lean` defines a real source countdown loop and goal:

```lean
def countdownCond : SExpr :=
  SExpr.cmp SCmpOp.ne (SExpr.var "i" STy.u32) (SExpr.num 0 STy.int)

def countdownBody : SStmt :=
  SStmt.assign (SLValue.var "i" STy.u32)
    (SExpr.arith SArithOp.sub (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32)

def countdownEnv (n : Nat) : Env :=
  fun x => if x = "i" then some (.int (n : Int)) else none

def countdownGoal : SourceResult → Prop :=
  fun r => r.v = .undef ∧ r.mem = Mem.empty

def countdownLoopState (start : Nat) : SState :=
  loopHeadState { funcs := [] } STy.void countdownCond countdownBody
    (.seq (.ret none) .stop) (countdownEnv start) Mem.empty
```

The private ghost bundle is `countdownGhost : LoopGhost Nat`, with

```lean
private def countdownInv (g : Nat) (env : Env) (m : Mem) : Prop :=
  g < 2 ^ 32 ∧
    (∃ x : Int, env "i" = some (.int x) ∧ countdownWord x = g) ∧
    m = Mem.empty

private def countdownRank (g : Nat) (_env : Env) (_m : Mem) : Nat := g
```

where `countdownWord (x : Int) : Nat := (Val.normalize 32 x).toNat`. The
public theorem is:

```lean
theorem countdown_loop_TWPFor (start : Nat) :
    TWPFor HeapGF (Expr.runningExpr (countdownLoopState start)) Mem.empty countdownGoal
```

It applies `rule_loop_TWPFor` with private/public footprints both
`Footprint.empty`, `m0 = Mem.empty`, `G = Nat`,
`g0 = countdownWord (start : Int)`, `env0 = countdownEnv start`, exit
continuation `.seq (.ret none) .stop`, and the private ghost above. The guard
`i != 0` is evaluated at `u32`; the body subtracts one under `u32`
normalization; the start count is normalized modulo `2^32` through
`Val.normalize 32`, so a start at or above `2^32` runs the normalized number
of iterations. Each body iteration is one `assignLocal` source step with
`SResume.loopTrue` (continuing, smaller rank) or `SResume.loopFalse` (false
re-test, resuming the return continuation); the exit step reaches `sExit`
with `.ret none` and continuation `.stop`, and `twp_step_return` returns
`.ret .undef Mem.empty`.

The concrete witnesses instantiate the arbitrary-start theorem:

```lean
theorem rule_loop_witness_zero :
    TWPFor HeapGF (Expr.runningExpr (countdownLoopState 0)) Mem.empty countdownGoal

theorem rule_loop_witness_one :
    TWPFor HeapGF (Expr.runningExpr (countdownLoopState 1)) Mem.empty countdownGoal

theorem rule_loop_witness_several :
    TWPFor HeapGF (Expr.runningExpr (countdownLoopState 3)) Mem.empty countdownGoal
```

Zero exits immediately with the false guard; one runs one body iteration; three
runs three body iterations, each followed by the exit `.ret .undef Mem.empty`.
Each witness is a checked `TWPFor` instance, not a hypothesis-free schema.

### Divergence on `spin` and totality-premise failure

The module imports the admitted source program `spinFunc`/`spinProg` and
`spin_not_halts` from `Sealean.C.Source.SourceRun`. It proves:

```lean
theorem spin_loop_guard_true :
    evalCond (Sealean.C.Source.bindParams [] []) Mem.empty (.num 1 STy.int) = .ok true

theorem spin_loop_step_repeats :
    SStep ⟨Sealean.C.Source.bindParams [] [], Mem.empty, spinProg, STy.u64, .skip,
        .loop (.num 1 STy.int) .skip .stop⟩
      (.step ⟨Sealean.C.Source.bindParams [] [], Mem.empty, spinProg, STy.u64, .skip,
        .loop (.num 1 STy.int) .skip .stop⟩)

theorem spin_loop_not_TWPFor :
    ¬ TWPFor HeapGF (Expr.runningExpr (initState spinFunc spinProg [] Mem.empty))
      Mem.empty (fun _ => True)
```

`spin_loop_guard_true` is definitional; `spin_loop_step_repeats` is
`SStep.skipStep (SResume.loopTrue spin_loop_guard_true)`, so the `.skip` body
of `spinProg` under the loop continuation
`.loop (.num 1 STy.int) .skip .stop` takes one `SStep` back to exactly the same
state. `spin_loop_not_TWPFor` assumes a `TWPFor` for the initial state, obtains
a returning `SHaltsTo` outcome from `rule_loop_normalizes`, and contradicts
`spin_not_halts`.

The guard of `spin` is total and always `true`; what fails is the loop rule's
rank-decreasing and exit totality. The body repeats the same state, so no
strictly smaller rank, returning outcome or false-guard exit can discharge the
loop premises. The witness is the admitted source program
`spinFunc`/`spinProg`, not a new machine.

### Relationship to the existing structural loop rules

`twp_loop_true` and `twp_loop_false` in `Compare.Iris.TWP` are single-step
structural entries: they follow `SStep.loopEnter` on a known guard value with
no invariant, ghost state, rank, body obligation or exit postcondition, and
`TWP.lean` has no invariant-carrying loop rule. `rule_loop` in `Loop.lean` adds those
obligations for a total loop contract while reusing the existing TWP step
context (`StateIso`, `HeapShape2`, `CellDomain`, `CellContents`, `StepAccess`,
`twp_step_continue`, `twp_step_return`). It keeps the existing structural
rules unchanged; it does not introduce `twp.bind`, a `Language.Context`
decomposition or a new guard-step state.

## 3. W1 unary contracts

### Frozen program, source bodies and function terms

The frozen fixture [`experiments/compare/c/w1/w1.c`](../../../experiments/compare/c/w1/w1.c)
is:

```c
typedef unsigned int uint32_t;

void transfer_one(uint32_t *a, uint32_t *b, uint32_t n) {
  uint32_t i = 0;
  while (i < n) {
    a[0] = a[0] - 1;
    b[0] = b[0] + 1;
    i = i + 1;
  }
  return;
}

void transfer_two(uint32_t *a, uint32_t *b, uint32_t n) {
  uint32_t i = 0;
  while (i + 1 < n) {
    a[0] = a[0] - 2;
    b[0] = b[0] + 2;
    i = i + 2;
  }
  if (i < n) {
    a[0] = a[0] - 1;
    b[0] = b[0] + 1;
    i = i + 1;
  }
  return;
}
```

The shared declarations pin `Compare.w1Prog` on entry `"transfer_one"` and
also check `"transfer_two"` with a separate admission witness
(`w1_admission` and `w1_two_admission`). Both entries have signature
`([.ptr .u32, .ptr .u32, .u32], .void)`. The body pins are
`w1_one_body : bodyOf w1Prog "transfer_one" = w1OneExpectedBody` and
`w1_two_body : bodyOf w1Prog "transfer_two" = w1TwoExpectedBody`; `w1_census`
pins both entries have no call sites, both contain a loop, only
`transfer_two` contains an `if`, and `"transfer_two"` writes through `a` and
`b` by indexed assignment (the indexed assignments through `a` and `b` in
`transfer_one` are pinned by the golden body `w1OneExpectedBody` through
`w1_one_body`). `Compare.w1Contract D` is the shared contract for
`D : W1Placement`, whose regions `D.a` and `D.b` are 4-byte, 4-byte-aligned
and disjoint (`W1Placement.WellFormed`); `D.toPlacement` puts `a` and `b` in
`writable` with empty `readable` and `scratch`.

`Examples/W1.lean` defines the matching function terms and proves the frozen
lookup equalities by `rfl`:

```lean
def w1OneFunc : SFunc :=
  { name := "transfer_one", ret := .void,
    params := [("a", .ptr .u32), ("b", .ptr .u32), ("n", .u32)],
    body := w1OneExpectedBody }

def w1TwoFunc : SFunc :=
  { name := "transfer_two", ret := .void,
    params := [("a", .ptr .u32), ("b", .ptr .u32), ("n", .u32)],
    body := w1TwoExpectedBody }

theorem w1_one_lookup : w1Prog.lookup "transfer_one" = some w1OneFunc := rfl

theorem w1_two_lookup : w1Prog.lookup "transfer_two" = some w1TwoFunc := rfl
```

The loop conditions, iteration bodies and cleanup statement are exact
transcriptions of the frozen emitted bodies:

```lean
def w1OneCond : SExpr :=
  SExpr.cmp SCmpOp.lt (SExpr.var "i" STy.u32) (SExpr.var "n" STy.u32)

def w1TwoCond : SExpr :=
  SExpr.cmp SCmpOp.lt
    (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32)
    (SExpr.var "n" STy.u32)

def w1OneIterBody : SStmt :=
  SStmt.seq
    (SStmt.assign
      (SLValue.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
      (SExpr.arith SArithOp.sub
        (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num 1 STy.int) STy.u32))
    (SStmt.seq
      (SStmt.assign
        (SLValue.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.arith SArithOp.add
          (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.num 1 STy.int) STy.u32))
      (SStmt.assign (SLValue.var "i" STy.u32)
        (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32)))

def w1TwoIterBody : SStmt :=
  SStmt.seq
    (SStmt.assign
      (SLValue.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
      (SExpr.arith SArithOp.sub
        (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num 2 STy.int) STy.u32))
    (SStmt.seq
      (SStmt.assign
        (SLValue.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.arith SArithOp.add
          (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.num 2 STy.int) STy.u32))
      (SStmt.assign (SLValue.var "i" STy.u32)
        (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 2 STy.int) STy.u32)))

def w1TwoCleanupBody : SStmt :=
  SStmt.ite
    (SExpr.cmp SCmpOp.lt (SExpr.var "i" STy.u32) (SExpr.var "n" STy.u32))
    (SStmt.seq
      (SStmt.assign
        (SLValue.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.arith SArithOp.sub
          (SExpr.index (SExpr.var "a" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.num 1 STy.int) STy.u32))
      (SStmt.seq
        (SStmt.assign
          (SLValue.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
          (SExpr.arith SArithOp.add
            (SExpr.index (SExpr.var "b" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
            (SExpr.num 1 STy.int) STy.u32))
        (SStmt.assign (SLValue.var "i" STy.u32)
          (SExpr.arith SArithOp.add (SExpr.var "i" STy.u32) (SExpr.num 1 STy.int) STy.u32))))
    SStmt.skip
```

After the entry declaration `uint32_t i = 0`, the source body of
`transfer_one` is `.seq (.loop w1OneCond w1OneIterBody) (.ret none)` with loop
continuation rest `.ret none`, and the source body of `transfer_two` is
`.seq (.loop w1TwoCond w1TwoIterBody) (.seq w1TwoCleanupBody (.ret none))`
with loop continuation rest `.seq w1TwoCleanupBody (.ret none)`.

The shared contract `w1Contract D` has:

- precondition `D.WellFormed ∧ D.toPlacement.Valid m` and arguments
  `[.ptr ab ao, .ptr bb bo, .int n]` matching `D.a` and `D.b`, with
  `0 ≤ n < 2^32`, existing words `x` at `D.a` and `y` at `D.b`,
  `x + y < 2^32` and `n.toNat ≤ x`;
- postcondition that the returning value is `.undef` and some original words
  `(x, y)` at `(D.a, D.b)` become `(x - n.toNat, y + n.toNat)`;
- footprint `D.a.footprint.union D.b.footprint`, with `faults = []` and
  `assumptions = []`.

### Loop-head invariants, ghost state and ranks

For a placement `D`, initial words `x` at `D.a`, `y` at `D.b`, loop-entry
memory `m0` and counter `i`, the loop-head invariants are:

```lean
def w1OneInv (D : W1Placement) (x y n : Nat) (m0 : Mem) (i : Nat) (env : Env)
    (m : Mem) : Prop :=
  D.WellFormed ∧ D.toPlacement.Valid m ∧
  env "a" = some (.ptr D.a.block D.a.off) ∧ env "b" = some (.ptr D.b.block D.b.off) ∧
  env "n" = some (.int (n : Int)) ∧ env "i" = some (.int (i : Int)) ∧
  i ≤ n ∧ n ≤ x ∧ n < 2 ^ 32 ∧ x < 2 ^ 32 ∧ y < 2 ^ 32 ∧ y + n < 2 ^ 32 ∧
  wordAt m D.a = some (x - i) ∧ wordAt m D.b = some (y + i) ∧
  WithinFootprint m0 m (w1Contract D).footprint

def w1TwoInv (D : W1Placement) (x y n : Nat) (m0 : Mem) (i : Nat) (env : Env)
    (m : Mem) : Prop :=
  D.WellFormed ∧ D.toPlacement.Valid m ∧
  env "a" = some (.ptr D.a.block D.a.off) ∧ env "b" = some (.ptr D.b.block D.b.off) ∧
  env "n" = some (.int (n : Int)) ∧ env "i" = some (.int (i : Int)) ∧
  i % 2 = 0 ∧ i ≤ n ∧ n ≤ x ∧ n < 2 ^ 32 ∧ x < 2 ^ 32 ∧ y < 2 ^ 32 ∧ y + n < 2 ^ 32 ∧
  wordAt m D.a = some (x - i) ∧ wordAt m D.b = some (y + i) ∧
  WithinFootprint m0 m (w1Contract D).footprint
```

`w1TwoInv` adds the even-counter fact `i % 2 = 0` to the same state,
placement, range and word conditions. The even-counter convention keeps the
two-at-a-time loop's `i + 1` guard addition inside the `u32` range: with
`i % 2 = 0` and `i ≤ n < 2^32`, one has `i ≤ 2^32 - 2`, so `i + 1 < 2^32` and
no wrap occurs at `i = 2^32 - 1`; a true guard `i + 1 < n` also gives
`i + 2 ≤ n ≤ x`, keeping both `a` subtraction and `i + 2` in range.

The ghost bundles used in the two `rule_loop` applications are:

```lean
private def w1OneGhost (D : W1Placement) (x y n : Nat) (m0 : Mem) : LoopGhost Nat :=
  { inv := fun g env m => w1OneInv D x y n m0 g env m
    rank := fun g _ _ => n - g }

private def w1TwoGhost (D : W1Placement) (x y n : Nat) (m0 : Mem) : LoopGhost Nat :=
  { inv := fun g env m => w1TwoInv D x y n m0 g env m
    rank := fun g _ _ => n - g }
```

Both applications use ghost type `Nat`, initial ghost `0`, invariant
`w1OneInv`/`w1TwoInv` at counter `g`, natural rank `n - g`, private footprint
`priv = (w1Contract D).footprint`, public footprint `pub = Footprint.empty`
and snapshot `m` (the loop-entry memory after the `i = 0` declaration step).
The private heap map is `M0 = cellMapOf m priv`, and each body store updates
the map to `cellMapOf m1 priv`/`cellMapOf m2 priv` with `CellDomain`/
`CellContents` facts from `cellMapOf_domain`. The invariant's final
`WithinFootprint m0 m (w1Contract D).footprint` conjunct supplies the physical
confinement side of ownership. One main-loop iteration decreases the rank by
one for `transfer_one` and by two for `transfer_two`; the odd cleanup handles
the remaining zero or one unit without a further loop iteration.

### Guard totality, body runs and exit/cleanup theorems

- **Guard totality.** The private lemmas `w1_evalCond_one` and
  `w1_evalCond_two` prove `evalCond env m w1OneCond = .ok (decide (i < n))`
  and `evalCond env m w1TwoCond = .ok (decide (i + 1 < n))` under the
  environment bindings `env "i" = some (.int (i : Int))`,
  `env "n" = some (.int (n : Int))` and the bounds `i < 2^32`, `n < 2^32`
  (plus `i % 2 = 0` for the second). The public `rule_loop` guard-total
  obligations use them with the private read witnesses
  `w1i_condReads_one`/`w1i_condReads_two` for the `StepAccess` guard steps.
- **Body runs.** The private body-run lemmas (`w1_one_body_prefix`,
  `w1_one_body_run_true`, `w1_one_body_run_false`, `w1_two_body_prefix`,
  `w1_two_body_run_true`) show that every main-loop iteration is a five-`SStep`
  `SRunN`: a sequence step, an `assignHeap` store through `a`, a second
  sequence step, an `assignHeap` store through `b`, and a final `assignLocal`
  updating `i` with the immediate loop re-test. For `transfer_one`, the stores
  write `a = x - (i + 1)` and `b = y + (i + 1)`; if `i + 1 < n`, the loop
  continues to the next body-entry state with invariant at `i + 1`, true guard
  and smaller rank, and if `i + 1 = n`, it steps to `rest = .ret none` with
  false guard and invariant at `i + 1`. For `transfer_two`, guard true gives
  `i + 2 ≤ n`; the stores write `a = x - (i + 2)` and `b = y + (i + 2)`, and
  the re-test is `i + 3 < n`, yielding either the next body-entry state at
  `i + 2` with smaller rank or the exit step to `rest` with false guard.
  Underflow is excluded by `i + 1 < n ≤ x` (one) or `i + 2 ≤ n ≤ x` (two);
  overflow is excluded by `y + n < 2^32`. Word update, placement validity
  preservation and footprint confinement are discharged by private load, store,
  pointer, range and cast helpers.
- **`w1_one_exit`.** From `w1OneInv D x y n m0 i env m` and guard
  `evalCond env m w1OneCond = .ok false`, it proves `i = n`, the rest state
  `⟨env, m, w1Prog, STy.void, .ret none, .stop⟩` halts to `.ret .undef m`,
  `wordAt m D.a = some (x - n)`, `wordAt m D.b = some (y + n)`, and
  `WithinFootprint m m (w1Contract D).footprint` (`WithinFootprint.refl`).
- **`w1_two_cleanup`.** From `w1TwoInv D x y n m0 i env m` and guard
  `evalCond env m w1TwoCond = .ok false`, it proves there exist `v m'` such
  that the cleanup state `⟨env, m, w1Prog, STy.void, .seq w1TwoCleanupBody
  (.ret none), .stop⟩` halts to `.ret v m'` with `v = .undef`,
  `wordAt m' D.a = some (x - n)`, `wordAt m' D.b = some (y + n)` and
  `WithinFootprint m m' (w1Contract D).footprint`. Because the loop guard
  `i + 1 < n` is false with even `i ≤ n`, the exit counter is `i = n - 1`
  (one remaining unit) or `i = n` (no remaining unit). The cleanup is the
  source `ite (i < n)`: in the `i < n` branch it performs the single transfer
  `a -= 1`, `b += 1`, `i += 1` and returns; in the other branch it executes
  `skip` and returns. Both branches are proved by actual `SStep.iteTrue`/
  `iteFalse` source steps, not a meta-level branch.

### Unary TWP contracts and the frozen `Compare.Verified` targets

The two unary contracts are:

```lean
theorem w1_one_TWPFor (D : W1Placement) (args : List Val) (m : Mem)
    (hpre : (w1Contract D).pre args m) :
    TWPFor Compare.Iris.HeapGF (Expr.initExpr w1OneFunc w1Prog args) m
      (fun r => (w1Contract D).post args m r.v r.mem ∧
        Compare.WithinFootprint m r.mem (w1Contract D).footprint)

theorem w1_two_TWPFor (D : W1Placement) (args : List Val) (m : Mem)
    (hpre : (w1Contract D).pre args m) :
    TWPFor Compare.Iris.HeapGF (Expr.initExpr w1TwoFunc w1Prog args) m
      (fun r => (w1Contract D).post args m r.v r.mem ∧
        Compare.WithinFootprint m r.mem (w1Contract D).footprint)
```

Each proof unpacks the precondition with the private `w1_pre_decomp` (giving
`D.WellFormed`, `D.toPlacement.Valid m`, argument pointer equalities,
`0 ≤ n < 2^32`, words `x`/`y`, `x + y < 2^32` and `n.toNat ≤ x`), sets
`priv = (w1Contract D).footprint`, `pub = Footprint.empty`, `snap = m`,
allocates `γ` and `M0 = cellMapOf m priv` with `heap_init`, chooses
`stateI := physStateI γ priv pub Footprint.empty m`, and proves `StateIso` by
`rfl`. It builds the three initial source steps from `initState` into the loop
head — sequence step, declaration `i = 0` with the `int`-to-`u32` conversion,
and sequence step — as `StepAccess` values using the private
`w1i_stepAccess_seq` and `w1i_stepAccess_decl_i0` helpers and
`twp_step_continue`; then applies `rule_loop` with `w1OneGhost`/`w1TwoGhost`,
the `w1i_condReads_one`/`w1i_condReads_two` guard access witnesses and the
`w1_evalCond_one`/`w1_evalCond_two` total guard lemmas.

The body obligation `hBody` builds the five-step TWP chain `B0 → B1 → B2 → B3
→ B4` with `twp_step_continue` and private `StepAccess` helpers
(`w1i_stepAccess_seq`, `w1i_stepAccess_assignHeap_region`,
`w1i_stepAccess_assignLocal_loopTrue`/`_loopFalse`); the heap stores update
the owned map to `M1 = cellMapOf m1 priv` and `M2 = cellMapOf m2 priv`, and
the final local assign either applies the induction hypothesis at the next
body entry (`i + 1 < n` for one, `i + 3 < n` for two) or takes the false re-test
to the return state. `w1_one_TWPFor` uses the public `w1_one_exit` theorem for
its false-guard exit facts and `twp_step_return` at the `.ret none` step.
`w1_two_TWPFor` replays both branches of the source cleanup `ite` as TWP step
chains (`w1i_stepAccess_ite_oneCond_true`/`_false`, `w1i_stepAccess_seq`,
`w1i_stepAccess_assignHeap_region`, `w1i_stepAccess_assignLocal_seq`,
`w1i_stepAccess_skip_seq`) and returns `.ret .undef m'` with the final word
and `WithinFootprint` facts. Both proofs finish with
`Expr.initExpr_eq_runningExpr` to rewrite the initial expression to the
running initial state, then split `heapAuth γ M0` into the state interpretation
and `heapOwn γ M0` into the WP precondition.

The frozen `Compare.Verified` targets are established from the contracts:

```lean
theorem w1_one_verified (D : W1Placement) :
    Compare.Verified w1Prog "transfer_one" (w1Contract D)

theorem w1_two_verified (D : W1Placement) :
    Compare.Verified w1Prog "transfer_two" (w1Contract D)
```

Each applies `verified_of_TWPFor (GF := HeapGF)` with the matching lookup
equality `w1_one_lookup`/`w1_two_lookup`, the definitional `faults = []` and
`assumptions = []` conjuncts, and the corresponding `TWPFor` contract. No new
contract target is introduced.

### Concrete witnesses

The witness vocabulary is:

```lean
def w1EnvFor (D : W1Placement) (n i : Nat) : Env :=
  fun x => if x = "a" then some (.ptr D.a.block D.a.off) else
    if x = "b" then some (.ptr D.b.block D.b.off) else
    if x = "n" then some (.int (n : Int)) else
    if x = "i" then some (.int (i : Int)) else none

def w1WitnessArgs (n : Nat) : List Val :=
  [.ptr w1PlacementWitness.a.block w1PlacementWitness.a.off,
   .ptr w1PlacementWitness.b.block w1PlacementWitness.b.off, .int (n : Int)]

def w1WordMem (x y : Nat) : Mem :=
  { blocks := fun b =>
      if b = 1 then
        some { size := 8,
               data := fun j =>
                 if j < 4 then (Chunk.encode .u32 (.int (x : Int))).getD j .undef
                 else if j < 8 then (Chunk.encode .u32 (.int (y : Int))).getD (j - 4) .undef
                 else .undef,
               writable := fun _ => true }
      else none
    next := 2 }
```

With `w1PlacementWitness = { a := ⟨1, 0, 4⟩, b := ⟨1, 4, 4⟩ }`,
`w1WitnessArgs n` is `[.ptr 1 0, .ptr 1 4, .int (n : Int)]`, and `w1WordMem x y`
is one block `1` of size `8`, all bytes writable, with block `1` encoding `x`
at offset `0` and `y` at offset `4` as `u32` chunks and `next := 2`.

`w1_one_witnesses` and `w1_two_witnesses` assert `Compare.Run` witnesses for
both entries at the same placement and words:

- for `x = 10`, `y = 20` and `n = 0, 1, 2, 3`, the final words are
  `(10 - n, 20 + n)` (that is `(10, 20)`, `(9, 21)`, `(8, 22)`, `(7, 23)`),
  covering zero, one, two and three single units and both the odd and even
  splits of `transfer_two`;
- at the boundary `x = 4294967295 = 2^32 - 1`, `y = 0`,
  `n = 4294967295` (so `x + y = 2^32 - 1 < 2^32`, `n ≤ x`,
  `n < 2^32`), the final words are `(0, 4294967295)` for both entries.

The witness runs are derived symbolically from the TWP contracts through the
private `w1_witness_pre` and run-at lemmas (`w1_one_run_at`/`w1_two_run_at`,
using `run_of_TWPFor` and unfolding the frozen postcondition); the boundary
case does not enumerate billions of iterations. The stated final words are
`(x - n, y + n)` for the witness inputs.

## 4. Replacement, direct relational exercise and mutant controls

### Placement-explicit replacement over frozen statements

The replacement theorem is stated over the frozen
`Compare.RelatedInputs`, `Compare.RelatedOutputs` and `Compare.Run`
vocabulary, with both placements explicit:

```lean
def w1Decode : Val → Option Nat :=
  fun v => match v with | .undef => some 0 | _ => none

theorem w1_replacement (D₁ D₂ : W1Placement) (F : Footprint)
    (hF : ∀ l, l ∈ F → l ∉ D₁.toPlacement.writeFootprint ∧ l ∉ D₂.toPlacement.writeFootprint)
    (a : List Val) (m₁ : Mem) (b : List Val) (m₂ : Mem)
    (hrel : Compare.RelatedInputs D₁.toPlacement D₂.toPlacement
      (fun a m₁ b m₂ => (w1Contract D₁).pre a m₁ ∧ (w1Contract D₂).pre b m₂) a m₁ b m₂) :
    ∃ r t : SourceResult,
      Compare.Run w1Prog "transfer_one" a m₁ r ∧
      Compare.Run w1Prog "transfer_two" b m₂ t ∧
      Compare.RelatedOutputs D₁.toPlacement D₂.toPlacement
        (fun a m₁ b m₂ r t => (w1Contract D₁).post a m₁ r.v r.mem ∧
          (w1Contract D₂).post b m₂ t.v t.mem ∧ r.v = t.v) w1Decode a m₁ r b m₂ t ∧
      WithinFootprint m₁ r.mem (D₁.toPlacement.writeFootprint.union F) ∧
      WithinFootprint m₂ t.mem (D₂.toPlacement.writeFootprint.union F)
```

The premise `hF` makes the frame `F` disjoint from both placements' write
footprints. The input relation combined with `Compare.RelatedInputs` requires
both placements valid in their own heaps and both contract preconditions at
`(a, m₁)` and `(b, m₂)`. The conclusion gives both `Compare.Run` witnesses,
`Compare.RelatedOutputs` with each placement's own contract postcondition and
equal returned values (`r.v = t.v`), equal decoded results under `w1Decode`,
and confinement of each side to its own `writeFootprint.union F`. The proof
obtains both runs from `w1_one_TWPFor`/`w1_two_TWPFor` through `run_of_TWPFor`,
uses the equal `.undef` return values, and replaces the contract footprint by
the placement write footprint with the private `w1_writeFootprint_eq`
(`(w1Contract D).footprint = D.toPlacement.writeFootprint`), lifting the result
by `WithinFootprint.mono` and `FootprintSubset.union_left`.

The placement-explicit shape is necessary. `Compare.RelatedRuns` quantifies
universally over arbitrary placement pairs `D₁ D₂` and frames `F` without any
premise tying the argument pointers to the placements. But `w1Contract D.pre`
requires the argument pointers to equal `D.a`/`D.b` and requires
`D.WellFormed` and `D.toPlacement.Valid`; for an unrelated placement pair that
precondition cannot be discharged. A universal `RelatedRuns` over arbitrary
placements is therefore not the derivable shape. `w1_replacement` keeps the
frozen `RelatedInputs`/`RelatedOutputs`/`Run` components and the same frame
obligations while quantifying over the placement pair for which the contract
preconditions hold. It is non-vacuous at `D₁ = D₂ = w1PlacementWitness`,
`F = Footprint.empty` and equal arguments/memories via the concrete witness
runs.

### Direct stuttering exercise

The direct relational exercise is a paired-state relation over actual
loop-body runs of the two frozen entries at the same placement and words.
It is a concrete paired-execution exercise, not a general `RelatedRuns` over
unrelated placements and not a second operational semantics. The roles are:

- **left = `transfer_two`**, the batched loop taking two units per main
  iteration;
- **right = `transfer_one`**, the unary loop taking one unit per iteration.

Thus one left iteration is aligned with two right iterations. The vocabulary
is:

```lean
noncomputable def W1BodyState (env : Env) (m : Mem) (body : SStmt) (cond : SExpr)
    (rest : SStmt) : SState :=
  ⟨env, m, w1Prog, STy.void, body, .loop cond body (.seq rest .stop)⟩

def w1Sync (D : W1Placement) (x y n i : Nat) (m0 : Mem)
    (envL : Env) (mL : Mem) (envR : Env) (mR : Mem) : Prop :=
  w1TwoInv D x y n m0 i envL mL ∧ w1OneInv D x y n m0 i envR mR

def w1LeftAhead (D : W1Placement) (x y n i : Nat) (m0 : Mem)
    (envL : Env) (mL : Mem) (envR : Env) (mR : Mem) : Prop :=
  w1TwoInv D x y n m0 (i + 2) envL mL ∧ w1OneInv D x y n m0 i envR mR
```

`W1BodyState` is a loop-body entry state of `w1Prog` with the given body,
condition and loop continuation `.loop cond body (.seq rest .stop)`. `w1Sync`
aligns both sides at the same even counter `i` and words `(x - i, y + i)`
(with `i % 2 = 0` on the batched left side); `w1LeftAhead` has the batched
left side at `i + 2` while the unary right side is at `i`.

The four relational theorems are:

- `w1_direct_relational_left`: from `w1Sync D x y n i m0 envL mL envR mR` and
  `i + 3 < n`, one five-step `w1TwoIterBody` run on the left from
  `W1BodyState envL mL w1TwoIterBody w1TwoCond
  (.seq w1TwoCleanupBody (.ret none))` reaches a new body-entry state and
  establishes `w1LeftAhead D x y n i m0 envL' mL' envR mR`; the right side is
  unchanged. The `SRunN` index is the explicit `5`.
- `w1_direct_relational_right`: from `w1LeftAhead ...` and `i + 3 < n`, two
  five-step `w1OneIterBody` runs on the right from `W1BodyState envR mR
  w1OneIterBody w1OneCond (.ret none)` reach next body-entry states and
  establish `w1Sync D x y n (i + 2) m0 envL mL envR2 mR2`.
- `w1_direct_stuttering`: from `w1Sync ...` and `i + 3 < n`, states both sides
  in one existential: one five-step left batched run, two five-step right unary
  runs, and `w1Sync D x y n (i + 2) m0 envL' mL' envR2 mR2`. All three
  `SRunN` runs carry the explicit index `5`.
- `w1_direct_relational_odd`: handles the odd case (`n = 2 * j + 1`), stated
  next.

The alignment is sync → one left batched iteration (5 steps) → left-ahead →
two right unary iterations (5 + 5 steps) → sync at `i + 2`; no general
stuttering relation or new operational state is introduced.

### Odd-case cleanup discharge

`w1_direct_relational_odd` is stated for `n = 2 * j + 1` at sync `i = 2 * j`:

```lean
theorem w1_direct_relational_odd (D : W1Placement) (x y j : Nat) (m0 : Mem)
    (envL : Env) (mL : Mem) (envR : Env) (mR : Mem)
    (hSync : w1Sync D x y (2 * j + 1) (2 * j) m0 envL mL envR mR) :
    ∃ (vL : Val) (mL' : Mem) (vR : Val) (mR' : Mem),
      SHaltsTo ⟨envL, mL, w1Prog, STy.void,
          .loop w1TwoCond w1TwoIterBody, .seq (.seq w1TwoCleanupBody (.ret none)) .stop⟩
        (.ret vL mL') ∧
      SHaltsTo ⟨envR, mR, w1Prog, STy.void,
          .loop w1OneCond w1OneIterBody, .seq (.ret none) .stop⟩
        (.ret vR mR') ∧
      vL = .undef ∧ vR = .undef ∧
      wordAt mL' D.a = some (x - (2 * j + 1)) ∧
      wordAt mL' D.b = some (y + (2 * j + 1)) ∧
      wordAt mR' D.a = some (x - (2 * j + 1)) ∧
      wordAt mR' D.b = some (y + (2 * j + 1)) ∧
      WithinFootprint mL mL' (w1Contract D).footprint ∧
      WithinFootprint mR mR' (w1Contract D).footprint
```

At `i = 2 * j` with `n = 2 * j + 1`, the left batched loop guard
`2 * j + 1 < 2 * j + 1` is false, so the loop exits and its cleanup `ite`
runs the `i < n` branch for one remaining unit; the right unary loop guard
`2 * j < 2 * j + 1` is true, so it runs one remaining five-step iteration.
Both sides halt with `.undef` and final words
`(x - (2 * j + 1), y + (2 * j + 1))`, each within
`(w1Contract D).footprint`. The left proof composes the false-guard
`SStep.loopEnter (SResume.loopFalse ... SResume.seq)` with the cleanup
halting theorem `w1_two_cleanup`; the right proof composes the true-guard loop
entry with the remaining unary body run and the `.ret none` step.

### Incremental equality

Incremental equality is equality of one batched iteration's final observable
state with two consecutive unary iterations' final observable state, starting
from common valid loop-head states. It is final-state equality of increments
and deliberately does not claim step-level or intermediate-write equality.

```lean
theorem w1_incremental_eq (D : W1Placement) {x y n i : Nat} {m0 : Mem} {env : Env} {m : Mem}
    (hTwo : w1TwoInv D x y n m0 i env m) (hOne : w1OneInv D x y n m0 i env m)
    (hNext : i + 3 < n) :
    ∃ (envR1 : Env) (mR1 : Mem) (envR2 : Env) (mR2 : Mem) (envL : Env) (mL : Mem),
      SRunN (W1BodyState env m w1OneIterBody w1OneCond (.ret none)) 5
        (.step (W1BodyState envR1 mR1 w1OneIterBody w1OneCond (.ret none))) ∧
      SRunN (W1BodyState envR1 mR1 w1OneIterBody w1OneCond (.ret none)) 5
        (.step (W1BodyState envR2 mR2 w1OneIterBody w1OneCond (.ret none))) ∧
      SRunN (W1BodyState env m w1TwoIterBody w1TwoCond (.seq w1TwoCleanupBody (.ret none))) 5
        (.step (W1BodyState envL mL w1TwoIterBody w1TwoCond (.seq w1TwoCleanupBody (.ret none)))) ∧
      envR2 = envL ∧
      wordAt mR2 D.a = wordAt mL D.a ∧
      wordAt mR2 D.b = wordAt mL D.b
```

Given `w1TwoInv` and `w1OneInv` at the same environment, memory and even
counter `i` (the `hTwo` invariant supplies `i % 2 = 0`) with `i + 3 < n`, the
theorem states the three five-step body runs and concludes equality of the
final environments (`envR2 = envL`, which includes the `"i"` binding) and
equality of the final `wordAt D.a` and `wordAt D.b` values. The intermediate
states are not claimed equal: two single iterations perform four heap stores in
total while one double iteration performs two, which the intermediate-write
observation records separately.

### Intermediate-write observation

`w1_intermediate_write_observed` makes the intermediate writes observable on
the concrete loop-head state `w1EnvFor w1PlacementWitness 5 0` and
`w1WordMem 5 7` (initial words `(5, 7)`, `n = 5`, `i = 0`). It asserts two
conjuncts:

- the single-iteration body `w1OneIterBody` from `W1BodyState
  (w1EnvFor w1PlacementWitness 5 0) (w1WordMem 5 7) w1OneIterBody w1OneCond
  (.ret none)` splits its five steps into `2 + 2 + 1`:
  `SRunN ... 2 (.step sA)`, `SRunN sA 2 (.step sB)`, `SRunN sB 1 (.step
  sEnd)`; after the first two steps `wordAt sA.mem w1PlacementWitness.a = some
  4` and `wordAt sA.mem w1PlacementWitness.b = some 7` (the store through `a`
  has happened, `b` is unchanged); after the next two steps `sB` has words
  `(4, 8)`; after the final counter update `sEnd.env "i" = some (.int 1)` and
  words `(4, 8)`;
- the double-iteration body `w1TwoIterBody` with continuation
  `.seq w1TwoCleanupBody (.ret none)` from the same starting state has the
  same `2 + 2 + 1` split: `tA` has words `(3, 7)` (`a` changed by 2, `b`
  unchanged), `tB` has `(3, 9)`, and `tEnd` has
  `tEnd.env "i" = some (.int 2)` and words `(3, 9)`.

Every iteration writes `a` and then `b`; the intermediate memory after the
first store changes `a` while leaving `b` unchanged, and after the second store
both have changed. The write envelope is `D.a.footprint ∪ D.b.footprint`
(`a ∪ b`), not only the final bytes; the observation shows that a
final-state-only account hides the intermediate writes.

### Missing-cleanup mutant control

The mutant is defined by the source statement and function term:

```lean
def w1NoCleanupBody : SStmt :=
  SStmt.seq (SStmt.decl "i" STy.u32 (SExpr.num 0 STy.int))
    (SStmt.seq (SStmt.loop w1TwoCond w1TwoIterBody) (SStmt.ret none))

def w1NoCleanupFunc : SFunc :=
  { name := "transfer_two", ret := .void,
    params := [("a", .ptr .u32), ("b", .ptr .u32), ("n", .u32)],
    body := w1NoCleanupBody }
```

and generated by `candidateProgram w1NoCleanupProg` with entry
`"transfer_two"`, signature `([.ptr .u32, .ptr .u32, .u32], .void)` and the
inline C source literal inside `Examples/W1.lean`:

```c
typedef unsigned int uint32_t;

void transfer_one(uint32_t *a, uint32_t *b, uint32_t n) {
  uint32_t i = 0;
  while (i < n) {
    a[0] = a[0] - 1;
    b[0] = b[0] + 1;
    i = i + 1;
  }
  return;
}

void transfer_two(uint32_t *a, uint32_t *b, uint32_t n) {
  uint32_t i = 0;
  while (i + 1 < n) {
    a[0] = a[0] - 2;
    b[0] = b[0] + 2;
    i = i + 2;
  }
  return;
}
```

The command emits the reducible program definition `w1NoCleanupProg`, plus the
kernel-checked `w1NoCleanupProg_check : checkProgram w1NoCleanupProg = true`
and `w1NoCleanupProg_typed : ProgramTyping w1NoCleanupProg`. A private lookup
lemma `w1_noCleanup_lookup` equates `w1NoCleanupProg.lookup "transfer_two"`
with `some w1NoCleanupFunc` by `rfl`. The mutant is typed and admitted, so its
rejection is semantic, not a front-end refusal.

At the odd witness `n = 1`, placement `w1PlacementWitness`, arguments
`w1WitnessArgs 1` and memory `w1WordMem 5 7`:

- `w1Mutant_pre` proves `(w1Contract w1PlacementWitness).pre (w1WitnessArgs 1)
  (w1WordMem 5 7)`;
- `w1Mutant_differs` proves the precondition holds and there exists `m'` such
  that `SHaltsTo (initState w1NoCleanupFunc w1NoCleanupProg (w1WitnessArgs 1)
  (w1WordMem 5 7)) (.ret .undef m')`, `wordAt m' w1PlacementWitness.a = some
  5`, `wordAt m' w1PlacementWitness.b = some 7`, and the contract
  postcondition does not hold for that input and result. The five-step run is
  sequence, declaration `i = 0`, sequence, loop entry with guard
  `0 + 1 < 1` false, and `.ret none`; no double iteration and no cleanup run,
  so the words remain `(5, 7)` instead of the required `(4, 8)`;
- `w1Mutant_rejected` proves
  `¬ Compare.Verified w1NoCleanupProg "transfer_two" (w1Contract
  w1PlacementWitness)`. The proof extracts the `Satisfies` returning run from
  `Compare.Verified` (`Verified.satisfies`), identifies it with the mutant
  trace using `SHaltsTo_deterministic`, and contradicts the postcondition
  failure.

The missing cleanup affects odd `n`; `n = 1` is the smallest witness. The
rejection is a postcondition failure, not a fault.

## 5. Cost rows

The three rows below are **derivation-profile rows**: they record routes,
proof-unit counts, source-line census counts and semantic step/store counts
from the kernel-checked statements. They are not wall-clock, runtime or token
benchmarks, and no timing claim is made. Two terms used in the table are
defined in section 4:

- **Direct relational** means the paired-state relation over actual loop-body
  runs of the two frozen W1 entries at the same placement and words, matching
  one left batched iteration against two right unary iterations, with explicit
  left-ahead and odd-cleanup relations; it is not a general `RelatedRuns` over
  unrelated placements and not a second operational semantics.
- **Incremental equality** means equality of one batched iteration's final
  observable state (final environment and `wordAt D.a`, `wordAt D.b`) with two
  consecutive unary iterations' final observable state from common valid
  loop-head states; it deliberately does not claim step-level or
  intermediate-write equality.

| Row | Route and counted proof units | Source census | Semantic units and verifying declarations |
| --- | --- | --- | --- |
| Unary | Route: two `rule_loop` applications through `w1OneInv`/`w1TwoInv` with ranks `n - i` (`n - g` in `w1OneGhost`/`w1TwoGhost`). Counted proof units: `rule_loop` applications in `W1.lean` (2); loop invariants `w1OneInv`/`w1TwoInv` (2); rank-bearing ghost definitions `w1OneGhost`/`w1TwoGhost` (2); exit/cleanup theorems `w1_one_exit`/`w1_two_cleanup` (2); public TWP contract declarations `w1_one_TWPFor`/`w1_two_TWPFor` (2); frozen targets `w1_one_verified`/`w1_two_verified` (2). | `4552` lines, the `22,4573` line span of `W1.lean`: 22 public declarations (12 definitions, 10 theorems) and the unary private helpers; `rule_loop` appears `2` times. | Each main-loop body iteration is `5` `SStep`s (2 heap stores, 1 local assign, 2 sequence steps). `transfer_one` takes `n` loop iterations; `transfer_two` takes `⌊n/2⌋` main iterations plus one cleanup branch when `n` is odd; verified by `w1_one_TWPFor`, `w1_two_TWPFor`, `w1_one_verified`, `w1_two_verified`, `w1_one_exit`, `w1_two_cleanup`. |
| Incremental equality | Route: `w1_incremental_eq` (two single iterations versus one double iteration). Counted proof units: equality theorem (1); equality fragments (3: two single runs and one double run). | `51` lines, the `4780,4830` line span of `W1.lean`: 1 public theorem. Supporting body-run helpers are in the unary span. | `2 × 5 = 10` `SStep`s / `4` heap stores on the single side versus `5` `SStep`s / `2` heap stores on the double side; equal final environment (`envR2 = envL`) and equal `wordAt D.a`, `wordAt D.b`; intermediate writes differ. Verified by `w1_incremental_eq` and `w1_intermediate_write_observed`. |
| Direct relational | Route: `w1Sync`/`w1LeftAhead`, `w1_direct_relational_left` (one left batched iteration), `w1_direct_relational_right` (two right unary iterations), `w1_direct_stuttering` (one left 5-step run with two right 5-step runs), `w1_direct_relational_odd` (odd single versus cleanup). Counted proof units: 4 relational theorems; 1 body-entry state constructor (`W1BodyState`); 2 paired-state relations (`w1Sync`, `w1LeftAhead`). | `143` lines, the `4637,4779` line span of `W1.lean`: 7 public declarations (3 definitions, 4 theorems). | One left batched iteration is `5` `SStep`s (2 heap stores) aligned with two right unary iterations of `5` `SStep`s each (4 heap stores); one odd-case alignment: left loop exits guard false and runs the cleanup branch for one remaining unit while the right loop runs one remaining 5-step unary iteration; write envelope `D.a.footprint ∪ D.b.footprint` (`a ∪ b`) includes intermediate writes. |

The source-census commands and observed outputs over the two owned modules are:

```text
wc -l experiments/compare/Compare/Iris/Loop.lean experiments/compare/Compare/Iris/Examples/W1.lean
  852 experiments/compare/Compare/Iris/Loop.lean
  5393 experiments/compare/Compare/Iris/Examples/W1.lean
  6245 total

grep -cE '^(noncomputable )?(theorem|def|structure|inductive|abbrev|lemma|instance|opaque) ' experiments/compare/Compare/Iris/Loop.lean
  26

grep -cE '^(noncomputable )?(theorem|def|structure|inductive|abbrev|lemma|instance|opaque) ' experiments/compare/Compare/Iris/Examples/W1.lean
  38

sed -n '22,4573p' experiments/compare/Compare/Iris/Examples/W1.lean | wc -l
  4552

sed -n '4780,4830p' experiments/compare/Compare/Iris/Examples/W1.lean | wc -l
  51

sed -n '4637,4779p' experiments/compare/Compare/Iris/Examples/W1.lean | wc -l
  143

grep -c 'rule_loop' experiments/compare/Compare/Iris/Examples/W1.lean
  2

grep -cE '^private ' experiments/compare/Compare/Iris/Loop.lean
  27

grep -cE '^private ' experiments/compare/Compare/Iris/Examples/W1.lean
  141
```

The unary line span is `22` through `4573` of `W1.lean`, covering the
vocabulary, exit/cleanup, unary TWP contracts, frozen `Verified` targets and
witnesses, ending just before the replacement section header at line `4574`.
The incremental-equality span is `4780` through `4830`. The direct-relational
span is `4637` through `4779`; the intervening incremental-equality theorem
and the later replacement and mutant sections are counted separately. The
source-count figures are line counts from these commands, not a measure of
proof difficulty. Semantic counts are read from the kernel-checked theorem
statements: the explicit `5` step indices in `SRunN`, the `2 + 2 + 1` splits
in `w1_intermediate_write_observed`, and the equality of final environment and
`wordAt` values in `w1_incremental_eq`. Re-measurement trigger: any change to
either Lean module or this page re-runs the census commands above.

## 6. Comparison with the CTT sibling and deliberate SeaLean/Iris differences

The CTT W1 layer recorded in [the W1 CTT page](w1-ctt.md) and
[the W0 CTT page](w0-ctt.md) is not imported, required or depended on by either
module; rule shapes and obligations are compared here in prose only.

### Adopted rule and evidence patterns

- **Ghost-indexed total loop rule.** The CTT sibling's loop rule carries ghost
  state, invariant, natural rank, guard totality, body progress or early exit,
  and false-guard exit continuation, proved by strong induction on the rank.
  `rule_loop` in `Loop.lean` carries the same ghost/invariant/natural-rank
  structure, with explicit owned-heap closure through `heapOwn γ M`, `HeapShape2` and
  `StepAccess`, and a split of guard-fault framing.
- **Relational shape and divergence control.** The CTT sibling separates rule
  soundness from failure of totality premises with a spinning program control.
  `spin_loop_not_TWPFor`, `spin_loop_step_repeats` and `spin_loop_guard_true`
  play the divergence-control role over SeaLean's admitted `spin` source.
- **Semantic targets, negative controls and cost records.** Iris W1 membership
  is semantic (`TWPFor`, `Compare.Verified`, `Compare.Run`), each rule is
  paired with concrete witness and rejection theorems, and cost records state
  their metric boundary explicitly. The cost rows in section 5 follow that
  discipline with source-line census counts and semantic step/store units.

### Deliberate SeaLean/Iris differences

- **Ghost bundle has no owned-footprint field.** `LoopGhost` carries only
  `inv` and `rank`. Ownership is the Iris private heap map `heapOwn γ M` over
  `priv` with `HeapShape2 priv pub snap`; invariant bodies receive
  `CellDomain M priv` and `CellContents M m` facts. The CTT
  `hOwn`/`hOwned`/`hpre`/`CType.Member` footprint-confinement premises are
  replaced by the TWP state-interpretation and ownership context.
- **Source `SRunN` classification is not the rule premise.** A source `SRunN`
  at one memory does not prove Iris TWP, whose step rules require an
  `AgreesOn` transport witness (`StepAccess.read_step`) at every reached
  state; the missing transport is not recoverable from `SRunN` alone. The
  selected body premise is an actual TWP obligation parameterised by the
  strong-induction hypothesis.
- **Conclusion is TWP total normalisation, not `CType.Member`.** `rule_loop`
  concludes `heapOwn γ M0 -∗ WP (Expr.runningExpr (loopHeadState ...)) @
  Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]`. `rule_loop_TWPFor`
  packages that as `TWPFor`, and `rule_loop_normalizes` derives strong
  normalization of the erased running configuration plus a returning
  `SHaltsTo` satisfying `φ`. W1 proves `TWPFor` contracts and derives
  `Compare.Verified` through `verified_of_TWPFor`, rather than proving
  `CType.Member`. No CTT `CType` vocabulary is imported or used.
- **Recurring state and induction hypothesis.** The recurring source state is
  `loopBodyState` (after `SStep.loopEnter (SResume.loopTrue ...)` enters the
  body with continuation `.loop c body k`); `loopHeadState` is the entry/test
  point. The induction hypothesis is for body states at strictly smaller
  rank, not for a synthetic loop-head state per iteration. Guard false resumes
  `k` via `SResume.loopFalse`, and `hFalse` explicitly requires the failed
  guard's `StepAccess` and the resumption's successor `.step s'`, so no
  guard-only state is invented.
- **Guard faults and totality.** SeaLean C has no `raise`/`try`; faults are
  terminal non-returning `Fault` outcomes in `SHaltsTo`. `SResume.loopFault`
  produces `.fault f`; the loop rule requires total guard evaluation and
  `rule_loop_guard_fault`/`rule_loop_guard_fault_not_TWPFor` record fault
  derivation and TWP rejection rather than treating faults as exceptional
  normal outcomes. `SResume` never produces `.ret`, so requiring a `.step`
  exit from `hFalse` is complete for non-faulting continuations.
- **Divergence exclusion.** Divergence is excluded by TWP total normalisation
  and the decreasing natural rank, not by a separate evaluation relation. The
  `spin` witness is a `TWPFor` rejection using the admitted source program and
  `spin_not_halts`.
- **Dynamic memory shape and cell-map updates.** Iris TWP tracks the physical
  memory shape (`HeapShape2`), per-footprint private domain and contents
  (`CellDomain`, `CellContents`), and the owned cell map (`cellMapOf`,
  `heapOwn_replace`) with read/write footprints and `AgreesOn` transport,
  replacing a `WithinFootprint`-only execution account. W1's private footprint
  is the contract footprint `D.a.footprint ∪ D.b.footprint`, and each
  iteration writes `a` then `b`, so the intermediate write envelope is `a ∪ b`,
  not only the final bytes.
- **Relational exercise orientation and scope.** In this page's direct
  stuttering exercise, left is the batched `transfer_two` (two units per main
  iteration) and right is the unary `transfer_one` (one unit per iteration):
  one left iteration is aligned with two right iterations, matching the
  "one left iteration with two right iterations" orientation. The CTT sibling
  used a one-at-a-time-left naming; the orientation here is the deliberate
  difference. The exercise is W1-specific over existing source states and
  `SRunN`, not a general relational specification language.
- **Loops and cleanup as source statements.** Loops are `SStmt.loop` plus
  `seq`/`ite`; the two-at-a-time odd cleanup is an actual `ite` statement in
  the frozen body, replayed by source/TWP steps in both the unary contract and
  the odd relational theorem.
- **No sibling import.** No CTT code or syntax is imported; no general
  relational specification language is introduced. The Iris modules use the
  SeaLean continuation machine (`SState`/`SCont`, `SStep.loopEnter`,
  `SResume.loopTrue`/`loopFalse`/`loopFault`) and source fault/divergence
  conventions unchanged.

## 7. Evidence and limits

### Build targets and public surface

The two modules build in the isolated Lake package `experiments/compare`
under the pinned toolchain `leanprover/lean4:v4.35.0` recorded in
[the comparison package record](package.md). The build commands are:

```text
lake build Compare.Iris.Loop Compare.Iris.Examples.W1
lake build --verbose Compare
```

The final whole-project verbose build from `experiments/compare` completed
successfully with 312 jobs and exit status 0. In that run
`Compare.Iris.Loop` and `Compare.Iris.Examples.W1` were freshly built from the
final source bytes (`Built Compare.Iris.Loop (1.1s)` and `Built
Compare.Iris.Examples.W1 (3.6s)`), while the remaining compare modules were
replayed from the existing `.lake` build state. No error diagnostic and no
`declaration uses sorry`/`sorryAx` diagnostic appears; linter warnings for
unused simp arguments, deprecated identifier names and unused variables are
present. Building them changes no root `Sealean` file, root Lake file,
manifest or toolchain file.

The final module digests are:

| Module | Lines | SHA-256 |
| --- | --- | --- |
| `experiments/compare/Compare/Iris/Loop.lean` | `852` | `ad1feb4d39512d93f6652b4a01151691f96135f4e7b7123c735981372e4078d4` |
| `experiments/compare/Compare/Iris/Examples/W1.lean` | `5393` | `e3701ba5a15ba4a1479d99bf22fc22e6f018c99b4395aefe832aa4fdf110219b` |

The source census of section 5 gives `26` public declarations in `Loop.lean`
(10 definitions/type and 16 theorems) and `38` source-level public declarations
in `W1.lean` (18 definitions and 20 theorems), plus the three declarations
emitted by `candidateProgram w1NoCleanupProg` (`w1NoCleanupProg`,
`w1NoCleanupProg_check`, `w1NoCleanupProg_typed`).

The public surface of `Compare.Iris.Loop` is:

- definitions and type: `LoopGhost`, `loopHeadState`, `loopBodyState`,
  `stepAccess_loop_true` (a `def`), `stepAccess_loop_false_seq` (a `def`),
  `countdownCond`, `countdownBody`, `countdownEnv`, `countdownGoal`,
  `countdownLoopState`;
- 16 public theorems: `loop_true_step`, `loop_false_seq_step`,
  `loop_fault_step`, `rule_loop`, `rule_loop_TWPFor`,
  `rule_loop_normalizes`, `rule_loop_guard_fault`,
  `rule_loop_guard_fault_not_TWPFor`, `rule_loop_guard_fault_witness`,
  `countdown_loop_TWPFor`, `rule_loop_witness_zero`,
  `rule_loop_witness_one`, `rule_loop_witness_several`,
  `spin_loop_guard_true`, `spin_loop_step_repeats`,
  `spin_loop_not_TWPFor`.

The public surface of `Compare.Iris.Examples.W1` is:

- definitions and type: `w1OneFunc`, `w1TwoFunc`, `w1OneCond`, `w1TwoCond`,
  `w1OneIterBody`, `w1TwoIterBody`, `w1TwoCleanupBody`, `w1OneInv`,
  `w1TwoInv`, `w1EnvFor`, `w1WitnessArgs`, `w1WordMem`, `w1Decode`,
  `W1BodyState`, `w1Sync`, `w1LeftAhead`, `w1NoCleanupBody`,
  `w1NoCleanupFunc`;
- 20 public theorems in the declaration census: `w1_one_lookup`,
  `w1_two_lookup`, `w1_one_exit`, `w1_two_cleanup`, `w1_one_TWPFor`,
  `w1_two_TWPFor`, `w1_one_verified`, `w1_two_verified`, `w1_one_witnesses`,
  `w1_two_witnesses`, `w1_replacement`, `w1_direct_relational_left`,
  `w1_direct_relational_right`, `w1_direct_stuttering`,
  `w1_direct_relational_odd`, `w1_incremental_eq`,
  `w1_intermediate_write_observed`, `w1Mutant_pre`, `w1Mutant_differs`,
  `w1Mutant_rejected`;
- generated declarations: `w1NoCleanupProg`, `w1NoCleanupProg_check`,
  `w1NoCleanupProg_typed`.

Every other declaration in both modules is `private`: `27` in `Loop.lean` and
`141` in `W1.lean` by the source-census commands. Private helpers add no public
surface; their axiom dependencies propagate into their public callers.

### Axioms, private audit, receipts and scans

All public declarations in both modules have axiom reports within the allowed
set `{propext, Classical.choice, Quot.sound}` with no `sorryAx`. The axiom
census reports `28` entries for `Compare.Iris.Loop` (26 public declarations
plus the `LoopGhost` projection constants `LoopGhost.inv`/`LoopGhost.rank`):
`10` depend on no axioms and `18` on `[propext, Classical.choice,
Quot.sound]`. For `Compare.Iris.Examples.W1` it reports `41` entries (the 38
source-level public declarations plus the three generated declarations): `15`
depend on no axioms (including `w1_one_lookup` and `w1_two_lookup`), `3` on
`[propext]` (`w1Decode`, `w1WordMem`, `w1NoCleanupProg_check`), `1` on
`[propext, Quot.sound]` (`w1NoCleanupProg_typed`), and `22` on `[propext,
Classical.choice, Quot.sound]`. Zero entries carry an excess axiom.

The private-theorem audit runs `Lean.collectAxioms` over every `.thm` constant
declared in the two modules, public and private, and records:

| Module | Total theorem constants | Public | Private | Excess axiom or `sorryAx` |
| --- | --- | --- | --- | --- |
| `Compare/Iris/Loop.lean` | 131 | 58 | 73 | 0 |
| `Compare/Iris/Examples/W1.lean` | 363 | 150 | 213 | 0 |
| Total | 494 | 208 | 286 | 0 |

The proof receipts for both modules record `kind = fresh`, `status =
completed`, target `compare`, toolchain `leanprover/lean4:v4.35.0` and a
source digest matching the final module bytes (`ad1feb4d...` for `Loop.lean`,
`e3701ba5...` for `W1.lean`), with a build log whose completion line is
`Build completed successfully (312 jobs).`.

The forbidden-device scan over both modules matches no `sorry`, `admit`,
`native_decide`, `axiom` or `set_option`; the per-module source scan reports
`sorry=0 admit=0 native_decide=0 top_axiom=0 set_option=0` for both files. The
CTT import and reference scan finds no `Compare.CTT` import or occurrence in
either module; the CTT modules and the earlier Iris and shared modules are
byte-unchanged, and neither CTT module imports the new loop module.

### Explicit non-claims and limits

- **No compiler or complete C typing claim.** No compiler, loader, LLVM, ABI,
  lowering or runtime correspondence is asserted, and the rules are not a
  complete syntactic C type system. The shared source-binding trust boundary
  applies. No new executable language, state model, memory model or operational
  semantics is introduced.
- **Replacement is placement-explicit.** `w1_replacement` is not the universal
  arbitrary-placement `Compare.RelatedRuns` statement; its `RelatedInputs`
  premise ties the argument pointers to the explicit placements `D₁` and `D₂`
  and requires both contract preconditions.
- **Direct relational scope.** The direct stuttering exercise is scoped to the
  two W1 entries, a shared W1 placement, explicit `w1Sync`/`w1LeftAhead`
  states and stated `i + 3 < n`/odd conditions; it is not a general relational
  specification language or a theorem over arbitrary unrelated placements.
- **Cost rows are profile counts.** Section 5 records source-line census
  counts, theorem counts and semantic step/store counts from kernel-checked
  statements. It records no wall-clock time, token usage, runtime measurement
  or benchmark result.
- **Intermediate-write limit.** Final-state equality in `w1_incremental_eq`
  does not claim step-level or intermediate-write equality.
  `w1_intermediate_write_observed` shows the differing intermediate states,
  and the write envelope is `a ∪ b`.
- **Mutant scope.** The missing-cleanup mutant is admitted and typed, and is
  rejected at the odd witness `n = 1` by postcondition failure, not by a
  fault; the concrete rejection is stated at that witness.
- **Witness scope.** `w1_one_witnesses` and `w1_two_witnesses` use the fixed
  witness placement `w1PlacementWitness` and witness memories, and cover
  `n = 0, 1, 2, 3` and the boundary sum. The contract and verified theorems
  quantify over all well-formed placements and precondition-satisfying inputs,
  while placements failing the precondition are vacuous. The countdown witness
  theorem quantifies over every `start : Nat`, with the start count normalized
  modulo `2^32`.
- **No cross-import and no CTT replacement.** Neither Iris module imports
  `Compare.CTT` or any CTT declaration, and no CTT module imports the Iris
  loop module. The existing structural TWP loop steps and CTT rules remain
  unchanged.
- **No relational refinement or client claim.** The sequential ReLoC
  refinement judgment, specification machine, FIFO client, external calls,
  concurrency, fork and compiler/lowering claims are outside this layer.
