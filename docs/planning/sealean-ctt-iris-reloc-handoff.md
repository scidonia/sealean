# SeaLean agent handoff | Resource-sensitive CTT and Iris + ReLoC

**29 December 2026 · Implementation and evaluation plan · No experimental results yet**

## Assignment

Find out what it costs an LLM to replace a verified C implementation while keeping the public specification, safety guarantees and client proof fixed. Implement both proof interfaces over the same SeaLean source programs. Start with a heap-writing loop. The decisive test is a FIFO whose private layout changes from a shifting array to a circular buffer. A successful outcome includes finding that the two approaches cost the same.

Work from [scidonia/sealean at 68cae87](https://github.com/scidonia/sealean/tree/68cae87f3ee5b70c1496496353f733e78c56fa70), the inspected main snapshot, version 0.3.0. If the assigned branch is newer, inventory it first. Record HEAD, uncommitted changes, local instructions, relevant work in progress and any API differences. Preserve local experiments. Reuse an existing comparison package if present. All new names and paths below are proposals. The repository and upstream APIs were inspected, but the integration has not been built.

**First deliverable** — A clean replay on one C function which reads and updates an owned word while preserving a disjoint sentinel. Show both proofs conclude exactly the same Lean proposition. Demonstrate rejection of a wrong store and a fault. Then prove replacement of a one-at-a-time transfer loop by a batched loop before spending time on queues.

## 1. What counts as a comparison

| Arm | Implementation | Evidence required |
|---|---|---|
| A · CTT | Lean, operational PERs on SeaLean procedures. Membership is self-equality. | Derive total execution, locality and replacement from the semantic type rules. |
| B · Iris + SeaLean relational refinement | Actual `iris-lean` over SeaLean, with a sequential adaptation of ReLoC's specification-side execution technique. | Derive the same public facts by Iris adequacy and prove the relational rules sound. Document every departure from upstream ReLoC. |
| R · Upstream reference | Actual Rocq Iris + ReLoC on HeapLang for the small replacement example. | Replay a real refinement proof, check both directions and record semantic and tooling differences. Keep these numbers separate. |
| Optional control | A thin CTT interface on top of B, after both primary arms work. | Isolate the value of the interface from the cost of the semantic implementation. |

A and B support a controlled same-language comparison. R checks fidelity to ReLoC. A pure Lean predicate named WP, two unrelated unary proofs, or a terminal-output comparison alone cannot stand in for B. Upstream ReLoC uses HeapLang. A claim that upstream ReLoC verifies SeaLean C would require an additional proved semantics connection or a validated port. If only a simpler baseline works, publish it under its actual name and mark B incomplete.

Separate **contract reuse** (a client theorem holds for any implementation satisfying its premises) from **observational replacement** (the permitted client observations agree in two executions). Require both in A and B. Use the same frozen comparison statement in each arm. Record distinct costs. Both arms may exploit sufficiently precise abstract specifications to avoid pairwise simulations. Never force one arm to synchronise iterations or unfold the other's implementation.

## 2. Package, pins and boundaries

Read `AGENTS.md`, `lakefile.toml`, `docs/c-semantics.md` and `docs/contract-interface.md`. The root package has no Lake dependencies. Keep it that way for the experiment. Use an isolated downstream package under `experiments/compare/`, or the existing equivalent. Give it the same Lean toolchain and a path dependency on SeaLean. Keep the upstream Rocq replay in its own pinned environment.

Suggested Lake dependency entries for the downstream package, relative to that location:

```toml
[[require]]
name = "Sealean"
path = "../.."

[[require]]
name = "iris"
git.url = "https://github.com/leanprover-community/iris-lean.git"
git.subDir = "Iris"
rev = "9a4ae0df7ea421267d6cbed9496a3845dd14e1e1"
```

This Iris revision is the inspected v4.35.0 tag. Check the resolution, including Qq and batteries, and commit the downstream manifest. Probe import conflicts before changing any upstream file. Use explicit namespaces for SeaLean and Iris values, states and expressions. Do not silently upgrade SeaLean.

Suggested organisation:

```text
experiments/compare/
  lean-toolchain  lakefile.toml  lake-manifest.json
  c/                         # pinned fixtures and mutations
  Compare/Shared/             # source bindings, statement of targets, low-level facts
  Compare/CTT/                # PER, Proc, rules, adequacy, workload proofs
  Compare/Iris/               # Language, StateInterp, TWP, SpecMachine, Refines, adequacy, proofs
  Compare/Clients/            # abstract interfaces and frozen client proofs by arm
  Compare/Results/            # bridge theorems, concrete instantiations and controls
  Compare/Checks.lean         # type ascriptions and axiom checks
  scripts/                    # replay, freeze, import audit, mutations, measurements
  upstream-reloc/             # independent Rocq project and lock information
  results/                    # environment, manifests, per-attempt data, report
```

The dependency graph is Shared → each arm independently → Results. A client may depend on its arm's abstract laws and shared client syntax. Enforce an import audit including transitive dependencies. Keep all concrete representations out of client proof modules. A must build without importing Iris. B must build without importing A. Share source evaluation facts, list and arithmetic lemmas, checkers and public propositions. Keep each arm's derivation of the loop, framing, call, refinement and substitution rules visible. Avoid a shared theorem that already verifies a benchmark.

### SeaLean map at the inspected revision

| File under `Sealean/` | Use |
|---|---|
| `C/Source/Syntax.lean`, `Exec.lean` | `Program`, `SStmt`, `SCont`, `SState`, `SStep`, `SResume`, `SResumeRet`, `SRunN`, `SHaltsTo`, `SDiverges`, `initState`. |
| `C/Source/SourceRun.lean` | `SourceResult`, `CReturns`, `CFaults`, `AllMaximalSourceRunsReturn`, `SStep_iff_sStepFun`, `SHaltsTo_deterministic`, `SDiverges_not_halts`, `spin_diverges`. |
| `External/Compose.lean` | `SequentialContract.Satisfies` and `SequentialContract.toSingleThreadTheorem`. The projection to `SingleThreadTheorem` drops functional postconditions and the footprint. Keep both statements. |
| `Contracts/Assertion.lean`, `Contracts/Footprint.lean`, `Core/Mem.lean` | Assertions, disjoint ranges, byte agreement, block permissions, chunk loads and stores. |
| `C/Source/Candidate.lean`, `PinnedSlice.lean`, `C/Frontend/Translate.lean` | Bind C text to a checked program. Use `candidateProgram` or `pinnedSliceProgram` when appropriate. For multiple functions check `translateUnitWith` and the actual emitted lookups. |
| `C/Source/Compose.lean`, `Fragment.lean`, `Progress.lean` | Inspect `BodyRun`, `RetPass`, `SRunN_plug_step`, `plugK_retpass`, `sStep_call_body_run_some`, `frag_storeLValue_frame` and progress lemmas. These modules draw in the parser target. Record that cost or isolate the generic lemmas. |
| `Proofs/While.lean`, `Proofs/Hoare.lean` | Use as design references. Their core `Stmt` and `Triple` differ from source `SStmt` and `SStep`. No implicit transfer of proofs. |

## 3. Freeze the common statement first

Use ordinary deterministic source execution, named entry points, typed arguments, explicit returns, preallocated disjoint storage and no extern calls. Exclude addressable locals, dynamic allocation, concurrency, volatile observations and callbacks from this first comparison. Use unsigned fixed-width arithmetic with explicit range proofs. Include a witness for every important admission class. Keep execution independent of the two logics.

Start with these shared Lean targets. Confirm namespace resolution and elaborate them in the first commit.

```lean
import Sealean.External
import Sealean.C.Source.SourceRun

namespace Compare
open Sealean Sealean.C.Source Sealean.External

def Verified (p : Program) (entry : String) (c : SequentialContract) : Prop :=
  c.faults = [] ∧ c.assumptions = [] ∧
  c.Satisfies [] p entry ∧ SingleThreadTheorem p entry c.pre

def Run (p : Program) (entry : String) (args : List Val)
    (m : Mem) (r : SourceResult) : Prop :=
  CReturns p entry args m r ∧ AllMaximalSourceRunsReturn p entry args m r

-- The input relation must imply both sides’ actual admissions.
def RelatedRuns (p q : Program) (left right : String)
    (R : List Val → Mem → List Val → Mem → Prop)
    (S : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop) :
    Prop :=
  ∀ a m b n, R a m b n →
    ∃ r t, Run p left a m r ∧ Run q right b n t ∧ S a m b n r t

end Compare
```

Use `SequentialContract.toSingleThreadTheorem hs hf` to derive the final conjunct. Its determinism argument applies on this ordinary route. The registry-aware `With` semantics has different admissibility obligations. Leave it out.

**Footprint trap.** `SequentialContract.footprint` is a fixed field. Parameterise contracts by a placement descriptor D (block IDs, offsets, capacities) with preconditions tying the arguments to D. Quantify over all valid D. Do not choose an all-memory footprint. Split readable and writable regions explicitly. `agreesOutside` compares `cell?` only. Add preservation of `Mem.next`, live block layout, sizes and permissions, plus unchanged input-only regions. State the actual allowed write envelope, even on failures.

**Locality.** Require a frame theorem for arbitrary disjoint owned resources, including a relational version. Prove stability of framed assertions under the relevant agreement. A convenient first model uses disjoint byte ranges with fixed block metadata. Prove that varying unrelated bytes while keeping the owned inputs and required metadata fixed preserves the public result and owned output. A final byte frame alone permits an unrelated read or a write followed by restoration. For access-safety claims derive a read/write footprint judgement through `evalExpr`, `evalAddr`, `storeLValue`, guards and calls, or an instrumented relation proved to erase to `SStep`. Record this as a separate checked obligation. Final states alone cannot establish it.

**Replacement.** Freeze `RelatedInputs D₁ D₂` and `RelatedOutputs D₁ D₂` independently of either logic. Prove coverage of R for every legal abstract input and frame, including distinct private layouts. For every related pair, require two actual `Run` witnesses, the specified return relation, the same decoded abstract result and preservation of each side's own frame and their relation. Include well-typedness, admission, and the unary contracts in the exported package. Public observations are return/status, abstract queue contents and client-owned memory through its agreed relation. Hide private bytes, layout, raw handle identity, costs and intermediate private writes. Quantify over permitted clients built from the interface laws. A client that reads hidden fields is outside that theorem. Avoid claims about arbitrary C contexts.

**Source binding.** Pin the fixture bytes, signature, layout, emitted body shapes and helper lookups. Re-elaborate the reader on a clean build after every C change. A successful parser mutation check only shows that the term changed. Also refute the mutant's promised behaviour on an admitted input. Preserve the distinction between trusted frontend, kernel-checked emitted program and compiled execution.

## 4. Arm A — computational type theory

Build a small extrinsic semantic type theory over existing source programs. Use Lean as the metalanguage. Do not introduce a new executable language.

1. Define a PER with symmetry and transitivity, `Mem_T x := T.rel x x`, equality at T, inclusion of relations and intersections. Prove domains, equality preservation under inclusion and extensional reindexing. Distinguish the name for membership from SeaLean's `Mem`.
2. Take a procedure to be a program plus entry symbol. For varying representations, use a tagged sum of admitted calls and a family of operations indexed by representation. Compare via a **common abstract index** (for example the initial list and capacity). Do not demand that a shifting implementation run on a ring heap. One route is a PER on packages carrying their own representation predicate and operations, interpreted by their common public behaviour on every abstract input. Require validity and realisability of each package for every legal index.
3. Define `Proc(P, Out)` by related execution. For every admitted related pair of initial calls, both executions satisfy `Run`, return related results, restore the required related resource and preserve the frame. Include locality. Allow the output relation to depend on the input class and returned abstract value. Prove respect for changing representatives. Make the frame quantification explicit in the semantics and discharge it through reusable rules.
4. Prove symmetry and transitivity. For a fixed carrier use a self-related intermediate call and `SHaltsTo_deterministic` to identify the two middle executions. Across packages provide a middle representation witness at the common index, with compatible frame and output transport. If witness selection depends on the endpoints, prove coherence or restrict the construction. Keep heterogeneous simulations as separate relations until the PER laws hold.
5. Derive return, load, store, let/bind, consequence, frame, call, iteration and typed client congruence. Bind executes the first effect once and passes its result. Prove one dependent example where that result determines the next footprint or the postcondition. Prove `membership → Verified` for the chosen contract interpretation, and a binary adequacy theorem to the frozen replacement statement.
6. Define `Realises F` for a total deterministic abstract transition F with a fixed observation policy. Derive equality of two realisers from functionality, the representation laws and locality. A general procedure type with several permitted observable results cannot use this rule. Give B the same abstract-function lemma. Prove substitution through an admissible typed client using the client's preservation of equality. Semantic equality does not give Lean propositional equality of program syntax.

### Loop rule to derive

Use a ghost state s, an owned invariant I(s), a natural rank μ(s), and an exit postcondition Q. The schematic rule across both arms is:

```text
entry establishes I(s₀)
I(s)              ⇒ guard evaluates safely and preserves the resource
I(s) ∧ guard      ⇒ body terminates safely and produces some t
                    with I(t) and μ(t) < μ(s)
I(s) ∧ ¬guard     ⇒ the exit continuation establishes Q
────────────────────────────────────────────────────────────────
loop followed by that continuation establishes Q, totally
```

Derive this rule separately in A and B. In A the conclusion is membership at a procedure type and requires functionality on related inputs. Obtain it via an explicit relational invariant, or by proving each execution realises the same functional abstract transition. A unary invariant alone does not establish extensionality.

At source level `SStep.loopEnter` invokes `SResume`. The true case enters the body with `.loop c body k`, and the last body statement may re-test the guard immediately. The false case resumes k, which can run further control logic. Account for `loopFault`. Use a cut at body entry with a continuation-passing exit obligation or a proved resumption lemma. Avoid inventing an intermediate state with a free-standing guard step. Instrumented rank and abstract indices are ghost data. Prove zero, one and several iterations, plus failure to justify an actual spinning program.

For relational iteration use a common abstract progress index or weak simulation with finite stretches of steps on either side. Require progress or a decreasing measure for unmatched work. One implementation can take two items while the other takes one. For a functional specification, allow separate total loop proofs followed by the generic realisation theorem.

## 5. Arm B — Iris and relational refinement over SeaLean

### B1. Establish the language instance and adequacy first

Inspect the pinned sources under [Iris/Iris/ProgramLogic](https://github.com/leanprover-community/iris-lean/tree/9a4ae0df7ea421267d6cbed9496a3845dd14e1e1/Iris/Iris/ProgramLogic). Begin with `Language.lean`, `TotalWeakestPre.lean`, `TotalAdequacy.lean` and `Adequacy.lean`. Add a compile-only probe for `Iris.ProgramLogic.Language`, `Iris.twp.to_wp`, `Iris.ProgramLogic.twp_total`, `Iris.ProgramLogic.wp_adequacy_gen` and `Iris.ProgramLogic.wp_strong_adequacy_gen`. Record exact types and axiom dependencies.

- Use Iris physical state `Mem`. Put `env, prog, retTy, stmt, k` in a running expression and reconstruct `SState` with that memory. Add distinguished finished and faulted expressions. Only finished expressions are values. Faults are irreducible non-values. Absent source transitions stay stuck. Use empty observations and no forked threads. Prove both directions of step correspondence, including terminal and fault cases, finite runs and the relationship between divergence and infinite reduction.
- For an economical adequacy proof, let the adapter's internal return value carry `SourceResult` with the exact returned memory, and prove that its memory equals the physical terminal state for reachable returns. Keep that extra memory inaccessible to source clients. Alternatively use strong adequacy to recover the final state. A value-only predicate on `Val` cannot export a heap postcondition by itself.
- Implement a physical state interpretation using authoritative contents and exclusive fragments for owned resources. Start with whole blocks for the first proof if placements are block-disjoint in both arms. Refine to byte ranges if siblings in one block are admitted. Model immutable layout and permission facts explicitly. Prove initialisation from arbitrary admitted memory, fragment validity, disjoint combination, owned update and final agreement. A fixed finite map for the owned region plus an explicit unchanged complement can avoid assuming finiteness of arbitrary `Mem.blocks`. Whole-state ownership is acceptable for the first import probe only.
- Prove TWP rules at `NotStuck` for the source operations, continuation resumption, conditional, store, framed call and loop. Use the actual source continuations. Apply `twp.bind` only with a proved `Language.Context` instance. A continuation-specific lemma is often easier.
- Combine `twp_total` (strong normalisation) with `twp.to_wp` and adequacy (non-stuckness and result). Use the no-fork adapter to obtain a terminating return, recover the final heap, and translate back to `Run` and `Verified`. Show the reasoning handles a fault successor, a stuck initial state and divergence correctly. Strong normalisation alone allows stuck executions. Ordinary WP alone allows divergence.

### B2. Implement the sequential ReLoC fragment

Take implementation L on the left and specification R on the right. Maintain ghost authority over the right configuration with a linear token for its current control state and ownership of its heap. Maintain a reachable-from-initial witness. Initialise it only at the given related R input. Give each memory its own identity. The right side must be able to use different block IDs, contents and numbers of steps.

```text
Refines L R Ψ  (schematic)
  from the initial right token, the right state interpretation
  and paired ownership, prove left TWP such that on return vL
  one can reach a right return vR with the updated right token
  and Ψ relating both results and resources.
```

Design the right-side update so that a proof cannot forge a new configuration. Require a checked right `SStep` or finite `SRunN` segment for every advance. A freely updatable exclusive ghost token alone does not enforce reachability. Keep the transition history fact in a sealed invariant or carry an explicit reachability proof through the judgement. For the sequential case a proof-relevant right execution witness threaded with the token suffices if the exported rules and adequacy enforce it. Explain differences from ReLoC's invariant and specification thread.

Prove initialisation, left symbolic step, zero or more right steps, return, sequencing, independent frame, abstract operation call and client compatibility. Extract a right terminal witness and both postconditions using adequacy. Also deliver unary totality for both sides. Prove both directions where equality is claimed. Keep directed refinements available separately. A total, deterministic, bounded-interface relation is narrower than general concurrent contextual refinement.

**Two checks prevent a weak comparison.** Demonstrate one genuine asynchronous right-side proof for the unrolled loop, with a matching direct relational exercise in A. For the priced replacement task let both arms choose the cheapest valid proof, including a generic lifting from unary functional specifications. Show in B how that lifting establishes its relational judgement or document if it yields only the external comparison theorem. Never require re-proving the loop per client.

### R. Upstream reference

Use the [ReLoC project](https://iris-project.org/reloc/) and [ReLoC Reloaded](https://lmcs.episciences.org/7708). Target a sealed pair of operations to initialise and run a transfer and observe its result without exposing either internal reference. Prove a one-step-to-two-step simulation at a loop head, use the right-side stepping rules for unmatched work, and repeat in reverse. Pin a working Rocq, Iris and ReLoC combination from the upstream project metadata. First replay its representation-independence example (`examples/bit.v` at the documented layout, or the corresponding current example). Then implement the two transfer loops in HeapLang, prove both refinements at a sealed interface and give termination evidence separately. Match natural-number bounds, disjoint refs and observations explicitly. Record differences in arithmetic, C faults, bytes and allocation. If the stack fails to build, preserve the first failing command and exact dependency conflict. Continue A/B and mark the upstream control missing. Do not treat successful upstream examples as proofs of the C fixtures.

## 6. Workloads, in order

### W0. One owned word and a sentinel

Use a pointer to a writable aligned `uint32_t` in a live block and a disjoint sentinel. Read the word, add one, store and return the new value. Start with `n < 2^32 - 1`. Freeze this bound for both sides. Check 0 and the largest admitted input. Require correctness for arbitrary valid placements and arbitrary unrelated memory. Vary the sentinel across two runs. Include the same input fed to both arms, a typed wrong-store mutant and an invalid-access case. A fault example must actually fault according to SeaLean. A call excluded by the precondition does not refute the theorem.

**Gate** — Both proofs typecheck against the shared `Verified` target with the same contract term. Prove the sentinel theorem and one non-vacuity witness. Inspect the axioms now. If the TWP-to-source bridge fails, isolate its smallest failing instance before scaling.

### W1. Loop replacement on two words

Use pointers to disjoint writable words with values a and b and mathematical `a+b ≤ 2^32-1`. Return the final second word. The first implementation transfers one unit per iteration. The second transfers two while at least two remain, then performs one conditional cleanup. Avoid relying on implicit narrowing. Freeze normalised unsigned syntax after checking what the frontend accepts.

```text
invariant    x ↦ u * y ↦ v  ∧  u + v = a + b  ∧  0 ≤ u ≤ a
rank         u
exit         x ↦ 0 * y ↦ (a+b), result = a+b
```

Show the invariant at loop heads, including all arithmetic side conditions. On the batched path the loop exits with u in {0,1}. Prove the cleanup separately. For the direct relational exercise, align two single iterations with one double iteration and discharge the odd case. Include inputs 0, 1, 2, 3 and a boundary sum. Check a mutant dropping the odd cleanup at a=1. Distinguish two implementations by an intermediate-write observation on a=2 to show the limit of boundary equality.

Record three numbers for each arm — cost of unary totality, incremental cost of public equality from the common specification, and separate cost of the direct relational exercise. If both get equality cheaply, keep that result.

### W2. Bounded FIFO and one transfer client

Use positive capacity N, fixed-width payloads, and preallocated storage. A practical common C ABI uses a word-array handle with metadata for length and head plus N slots. Shift can reserve the head word. This first test changes the logical-to-physical mapping while fixing the storage envelope. Say so in the report. Require different placements in the related runs. For a stronger follow-up change the hidden storage envelope as well.

Freeze the abstract list laws, including the status and failure conventions. Suggested API uses a return status 1 for success and 0 for failure. `pop(q,out)` writes to an independently owned output word only on success. Pass capacity explicitly or prove the stored capacity immutable.

| Operation | Exact abstract effect |
|---|---|
| init | Own an empty FIFO from valid workspace, without reading uninitialised slots. |
| size | Return the list length, preserve the FIFO. |
| push(v) | Append v if space exists. On full, fail and leave state unchanged. |
| pop(out) | Remove and return the head through out. On empty, fail and leave FIFO and out unchanged. |
| transfer(src,dst,tmp) | Under sufficient space, empty src and append the old src list to dst in order. Return the number moved. tmp is caller-supplied scratch. |

Give tmp a precise final observation. For example initialise it at entry to a supplied value, preserve that value when src is empty, otherwise leave the last item there. Require source, destination, tmp and a third framed resource to be disjoint. Verify alignment, permissions, extent of metadata and slots, byte scaling and representability of all index arithmetic. Bound capacity so head + length and metadata offsets cannot wrap. Justify the bound in SeaLean's actual arithmetic and pointer model.

- **Shift** stores the list in an occupied prefix. Its pop loop moves remaining items left. Use the already copied prefix and untouched suffix as the invariant. Exclude stale unoccupied slots from the abstract value.
- **Ring** interprets index i at `(head+i) mod N`. Prove range, injectivity on occupied indices, safe tail insertion, logical order after pop, and wrap-around. Require capacity 1, nonzero head, full, empty, stale slots and multiple wraps as witnesses.
- **Client** takes two abstract operation families. At a loop head the original source X equals `done ++ rest`, src holds rest, dst holds `Y ++ done`, and the counter is `length done`. The rank is `length rest`. Between pop and push the client owns the removed item in tmp. Re-establish the invariant only after push. Prove the failure branches unreachable on the admitted transfer domain.

Use distinct static names such as `src_pop` and `dst_push`. Bind the same client body to different helper definitions in each program. Check the client AST is identical in all four, and prove lookup, signature and call-site obligations for each linked program. No function pointers or opaque summaries are needed. A proof about a freestanding function at `.stop` does not automatically describe a callee in a caller frame. Supply continuation-polymorphic summaries or a checked lifting lemma using the actual `SResumeRet`, casts and body-run machinery. Do not rely on an invented summary transition. Check that the generated multi-function program really calls the verified bodies.

**Freeze point** — Build the abstract client proof in each arm with Shift only. Hash public propositions, admission, representation-independent operation laws, client C bytes and AST, client proofs, comparison harness, toolchains and existing automation. Tag this state. Then introduce Ring in fresh worktrees. Permit new implementation files, local proofs and mechanical linking/instantiation. Record any other changes as a failed frozen run. Version a corrected interface separately if needed.

**Acceptance** — Instantiate shift/shift, shift/ring, ring/shift and ring/ring via the same theorem in each arm. Prove pairwise public replacement via a common abstract result or direct relation and its composition laws. Preserve a disjoint third resource that can itself be related differently on each side. Demonstrate a client that reads `head` can distinguish two valid layouts, and show precisely which client premise it violates. The final theorem must be over the actual linked source entry.

## 7. Correspondence, falsification and decisions

Build `Results/Correspondence.lean` outside the two proof paths. Work in a stated deterministic, total, exclusive-ownership fragment. Prove or delimit the following.

1. CTT membership implies the matching unary public statement. Iris total verification implies that same statement. Both binary judgements imply the common observational theorem for the admitted client language.
2. Refute the unrestricted unary converse. Relate two private states with the same abstract list but different head positions. A function returning the head index can satisfy a weak range postcondition on each while violating related-result equality. A second simple check uses two constant routines returning different permitted bits.
3. State sufficient conditions for equality from unary proofs. Require abstract inputs realised on both sides, a unique output up to the public relation, totality, local frames and a client-respect theorem. Derive this independently in A and B. State whether the conclusion holds internally or just after adequacy. Never infer completeness of an Iris proof calculus from semantic validity.
4. Check compatibility of framing with dependent sequencing and iteration. Reject overlapping exclusive ownership, hidden reads, an unrelated write followed by restoration, and a forged right-side token. Use `spin_diverges` to refute total correctness on a real admitted call. Separate semantic counterexamples from syntactic rejection and timeout. Avoid unrestricted higher-order conjunction rules without the required hypotheses.
5. Include a mutation that compiles and preserves typing but changes FIFO order after wrap. A useful test at N=3 pushes 1,2,3 then pops 1, pushes 4 and drains 2,3,4. A wrong tail index must fail the functional check. Test a full push and empty pop separately.

A result showing equivalent obligations is valuable. If the only saving comes from a reusable abstraction lemma, port it to the other arm before attributing the difference to CTT. If an Iris-backed CTT interface retains the gain, prefer that smaller implementation for the next pilot.

## 8. Replay and measurement

From the repository root follow `AGENTS.md`. These are planned invocations. Create the downstream targets and scripts first. Use the documented pinned-toolchain fallback only if the flake cannot run and record which path ran.

```bash
git rev-parse HEAD
git status --short
nix develop "path:$PWD" -c lake build SealeanCore
nix develop "path:$PWD" -c bash -c 'cd experiments/compare && lake update'
nix develop "path:$PWD" -c bash -c 'cd experiments/compare && lake build Compare.Checks'
nix develop "path:$PWD" -c bash experiments/compare/scripts/replay.sh
nix develop "path:$PWD" -c lake build SealeanAll
nix develop "path:$PWD" -c bash tests/checks/axioms.sh
```

Run `lake update` during initial resolution only. For replay use the pinned manifests. Check imports of parser-target modules in the downstream build. The downstream package is outside the root default globs. Run its checks explicitly. If a contract lands in SeaLean itself add the required `#print axioms` evidence to `Sealean/Checks.lean`. Never weaken the root checks. Audit proof dependencies including imported Iris lemmas for the allowed set `propext`, `Classical.choice`, `Quot.sound`. Reject `sorryAx`, extra axioms, unsafe proof escapes and reliance on unreviewed assumptions. Record any upstream conflict separately. Run a Rocq assumption census for R.

Require the replay script to print versions, verify digests, cleanly re-elaborate the C bindings, check imports and theorem types, run positive and negative tests and emit a machine-readable verdict. Include type ascriptions such as `example : Frozen.W1Target := CTT.w1` and the corresponding Iris declaration. A pair of similarly named theorems with different hypotheses fails. Reject empty benchmark sets, missing checks, stale generated programs and missing output. Distinguish skipped optional items from passes.

### Controlled LLM comparison

- Freeze the same algorithm, source bytes, mathematical facts, statement and invariant guidance for proof-only trials. Separate authoring the C or discovering invariants into different trials. Use the same model version, harness, warm-cache policy, time, token and intervention budgets. Record actual limits before starting.
- Run at least three independent paired attempts per held-out change as a pilot if budget allows. Alternate arm order. Start each from its frozen snapshot without peer solutions, prior transcripts or accidental access to the completed replacement. Allow idiomatic automation on both sides. Charge new tactics and interface repair to the attempt. Ring is a known design. Reserve a further unseen change, such as a reversed physical layout, before making general LLM claims.
- Capture one row per attempt, including failures. Store the source and proof diff, failed invocations and the final check log. Do not use proof lines as the primary endpoint.

```text
task,arm,attempt,base_sha,spec_digest,source_digest,model,budget,
verified,frozen_ok,negative_ok,axioms_ok,client_edits,interface_edits,
input_tokens,output_tokens,cost,elapsed_s,build_s,check_attempts,
new_lemmas,helper_edits,human_interventions,failure_reason
```

Primary endpoint is checked completion under budget with zero client/interface edits and all controls passing. Report setup costs separately for shared infrastructure, A, B and R. Report marginal cost as total expenditure across all attempts divided by verified frozen successes. If none succeed, give the failure rate and expenditure. Report paired raw results and differences. Do not discard failed runs, hide extra automation, mix Rocq costs into Lean figures or announce a winner from a small pilot.

### Ordered delivery gates

| Gate | Commit or report | Stop or repair condition |
|---|---|---|
| G0 | Pins, probe, common statements, exact C binding, nonempty admissions. | Toolchain mismatch, missing source path or unequal targets. |
| G1 | W0 both ways, Iris adequacy, local frames, sentinel, negative controls. | Any axiom gap, fault admitted as success, or only an end-state oracle. |
| G2 | W1 unary loop proofs, replacement, independent stuttering exercise, upstream replay report. | Missing totality or unsound right-side execution. Record R failure separately. |
| G3 | Both abstract clients, Shift, real source calls and frozen hashes. | A client reads representation details or helper calls remain assumptions. |
| G4 | Ring trials and all four linked proofs, mutation results, correspondence and counterexamples. | Record a failed trial if frozen files change. |
| G5 | Reproducible report with raw costs, limits and recommendation. | If only unary reuse works, restrict the conclusion to unary reuse. |

At each gate return the commit, exact replay command, exported theorem names and types, assumption census, successful and failed controls, remaining gaps and next smallest proof obligation. Prioritise G1 and G2 before expanding the language, adding Kripke worlds for higher-order store, or porting more of ReLoC.

## Reference points

- [SeaLean contract interface at the inspected commit](https://github.com/scidonia/sealean/blob/68cae87f3ee5b70c1496496353f733e78c56fa70/docs/contract-interface.md) and [repository instructions](https://github.com/scidonia/sealean/blob/68cae87f3ee5b70c1496496353f733e78c56fa70/AGENTS.md).
- [Nuprl equality and membership](https://nuprl-web.cs.cornell.edu/sfa/Nuprl/NuprlPrimitives/Xequality_doc.html) for the judgemental starting point.
- [Birkedal, Torp-Smith and Yang, 2006, §§4–5](https://lmcs.episciences.org/2232) for indexed PERs, framing and conjunction. [Birkedal and Yang, 2008](https://lmcs.episciences.org/825) for relational parametricity and frames.
- [Iris-Lean pinned library](https://github.com/leanprover-community/iris-lean/tree/9a4ae0df7ea421267d6cbed9496a3845dd14e1e1/Iris), [porting index](https://leanprover-community.github.io/iris-lean/), [Rocq TWP](https://plv.mpi-sws.org/rocqdoc/iris/iris.program_logic.total_weakestpre.html) and [Rocq total adequacy](https://plv.mpi-sws.org/coqdoc/iris/iris.program_logic.total_adequacy.html).
- [Frumin, Krebbers and Birkedal, ReLoC Reloaded](https://lmcs.episciences.org/7708) for the logical relation and specification-side symbolic execution. The sequential SeaLean adaptation proposed here needs its own adequacy proof.

