# Sealean CTT and Iris/ReLoC comparison views

This roadmap builds two selectable proof interfaces over the same admitted C
source programs in SeaLean. It reuses `Sealean.C.Source` and its existing
state, evaluation and contract vocabulary; it does not introduce a second
executable language or redefine the source semantics. Both arms are developed
in an isolated downstream Lake package under `experiments/compare/`, so the
root package keeps no Lake dependencies and its build remains unchanged.

The comparison has four parts:

- **Arm A, CTT:** Lean, operational partial equivalence relations over SeaLean
  source procedures; membership is self-equality and the public facts derive
  from the semantic type rules.
- **Arm B, Iris plus ReLoc:** Iris with a SeaLean C language instance and a
  sequential adaptation of ReLoC's specification-side execution technique;
  arm B imports arms A's files not at all and derives the same public facts
  through Iris adequacy and relational rules.
- **Arm R, upstream reference:** an independent Rocq Iris plus ReLoC replay in
  HeapLang, kept separate from the Lean comparison and used to check fidelity
  to ReLoC and record semantic and tooling differences.
- **Common results:** the same frozen `Verified`, `Run` and replacement
  statements, independent local-frame and footprint obligations, source
  binding, compiler differential evidence, correspondence and falsification
  checks, and a controlled cost comparison.

A must build without importing Iris. B must build without importing A. Both
arms may import `Compare/Shared` and use the shared source evaluation facts,
list and arithmetic lemmas, checkers and public propositions, but no shared
module may already verify a benchmark or require one arm's semantic
representation. `Compare/Results` is outside the two proof paths and may
import both. The final account records both theories and their feasibility on
the shared axes for downstream comparison.

The shared foundation also carries a pinned gcc and clang differential
harness over the admitted fragment, with a positive control and a failing
mutation control, and a coverage map over admitted source syntax and every
`Fault` constructor with excluded C forms and extension obligations.

## Workload ladder

| Workload | Shared subject | Public outcome |
| --- | --- | --- |
| W0 | One owned aligned word plus a disjoint sentinel. | Read, add, store and return the new value; preserve the sentinel for arbitrary valid placements and unrelated memory; reject a wrong store and a real fault. |
| W1 | Two disjoint words; one-at-a-time transfer versus two-at-a-time with odd cleanup. | Prove both unary contracts and the direct relational exercise; include 0, 1, 2, 3 and a boundary sum; reject a missing odd cleanup and expose the intermediate-write limit. |
| W2 | Bounded FIFO with the same abstract list laws; Shift layout first, then Ring layout and a transfer client. | Freeze the abstract client with Shift, then prove shift/shift, shift/ring, ring/shift and ring/ring through the same frozen theorem over the actual linked source entry. |

## Gates

| Gate | Required evidence | Stop or repair condition |
| --- | --- | --- |
| G0 | Pins, import probe, common statements, exact C binding and nonempty admissions. | Toolchain mismatch, missing source path, unequal frozen targets or untested import closure. |
| G1 | W0 proofs in both arms, Iris adequacy, local frames, sentinel, and negative controls. | Any axiom gap, a fault admitted as success, or only an end-state oracle. |
| G2 | W1 unary loop proofs, replacement, direct relational exercise, and upstream replay report. | Missing totality or unsound right-side execution; record an R failure separately. |
| G3 | Abstract clients, Shift proofs, real source calls and frozen hashes. | A client reads representation details or helper calls remain assumptions. |
| G4 | Ring trials, all four linked proofs, mutation results, correspondence and counterexamples. | Record a failed trial if frozen files change. |
| G5 | Reproducible report with raw costs, limits and recommendation. | If only unary reuse works, restrict the conclusion to unary reuse. |

## Items

| Group | Items |
| --- | --- |
| Shared foundation | `S1` package and pins; `S2` frozen statements and source/workload bindings; `S3` differential harness and coverage |
| Arm A, CTT | `CT1` PER and procedure semantics; `CT2` rules and W0; `CT3` loop rule and W1; `CT4` representation packages and W2 Shift client; `CT5` W2 Ring replacement and mutations |
| Arm B, Iris/ReLoC | `IR1` theory contract; `IR2` language instance and adequacy; `IR3` heap resources, TWP and W0; `IR4` loop rule and W1; `IR5` sequential ReLoC fragment; `IR6` W2 Shift client and freeze; `IR7` W2 Ring replacement and mutations |
| Reference | `R1` upstream Rocq Iris plus ReLoC replay |
| Correspondence and evaluation | `X1` correspondence, falsification and type checks; `EV1` freeze, replay and controlled comparison; `A1` complete accounting and feasibility dossier |

`S1`, `IR1` and `R1` start independently. `S2` consumes the package; `S3`,
`CT1` and `IR2` consume the frozen statements. `CT2` and `IR3` establish W0 in
parallel; `CT3` and `IR4` establish W1; `CT4`, `IR5` and `IR6` build the
representation packages, sequential ReLoC layer and W2 Shift client; `CT5`
and `IR7` introduce Ring and finish all linked replacements. `X1` compares the
two arms and records counterexamples, `EV1` runs the frozen replay and paired
comparison, and `A1` records the complete accounting. The optional thin CTT
interface over arm B is not a blocking roadmap item; if it is run after G5, it
is recorded separately and marked optional.

```json
{
  "version": 2,
  "collector": "dag/sealean-views",
  "base": "68cae87f3ee5b70c1496496353f733e78c56fa70",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "nix develop \"path:$PWD\" -c bash -c 'lake build SealeanAll && bash tests/checks/axioms.sh'",
  "interfaces": [
    {
      "id": "SHARED-STATEMENTS",
      "name": "frozen common statements, source bindings and shared workload fixtures",
      "owner": "S2",
      "surface": [
        "experiments/compare/Compare/Shared/Statements.lean",
        "experiments/compare/Compare/Shared/SourceBinding.lean",
        "experiments/compare/Compare/Shared/LowLevel.lean",
        "experiments/compare/Compare/Shared/Workloads.lean"
      ]
    },
    {
      "id": "SHARED-COVERAGE",
      "name": "shared admitted-C coverage and fault map",
      "owner": "S3",
      "surface": [
        "experiments/compare/Compare/Shared/Coverage.lean"
      ]
    },
    {
      "id": "CTT-PROC",
      "name": "CTT PER and related procedure semantics",
      "owner": "CT1",
      "surface": [
        "experiments/compare/Compare/CTT/PER.lean",
        "experiments/compare/Compare/CTT/Proc.lean"
      ]
    },
    {
      "id": "CTT-RULES",
      "name": "CTT specification rules and W0 replay",
      "owner": "CT2",
      "surface": [
        "experiments/compare/Compare/CTT/Rules.lean"
      ]
    },
    {
      "id": "CTT-LOOP",
      "name": "CTT loop rule and W1 replacement",
      "owner": "CT3",
      "surface": [
        "experiments/compare/Compare/CTT/Loop.lean"
      ]
    },
    {
      "id": "CTT-FIFO",
      "name": "CTT abstract FIFO, Shift client and representation packages",
      "owner": "CT4",
      "surface": [
        "experiments/compare/Compare/CTT/Fifo/Abstract.lean",
        "experiments/compare/Compare/CTT/Fifo/Shift.lean",
        "experiments/compare/Compare/CTT/Fifo/Client.lean"
      ]
    },
    {
      "id": "IR-LANG",
      "name": "Iris language instance and adequacy bridge",
      "owner": "IR2",
      "surface": [
        "experiments/compare/Compare/Iris/Language.lean",
        "experiments/compare/Compare/Iris/Adequacy.lean"
      ]
    },
    {
      "id": "IR-WP",
      "name": "Iris C heap resources and exception-aware TWP",
      "owner": "IR3",
      "surface": [
        "experiments/compare/Compare/Iris/StateInterp.lean",
        "experiments/compare/Compare/Iris/TWP.lean"
      ]
    },
    {
      "id": "IR-LOOP",
      "name": "Iris loop rule and W1 replacement",
      "owner": "IR4",
      "surface": [
        "experiments/compare/Compare/Iris/Loop.lean"
      ]
    },
    {
      "id": "IR-REL",
      "name": "sequential ReLoC refinement and specification machine",
      "owner": "IR5",
      "surface": [
        "experiments/compare/Compare/Iris/Rel.lean",
        "experiments/compare/Compare/Iris/SpecMachine.lean"
      ]
    },
    {
      "id": "IR-FIFO",
      "name": "Iris abstract FIFO, Shift client and representation packages",
      "owner": "IR6",
      "surface": [
        "experiments/compare/Compare/Iris/Fifo/Abstract.lean",
        "experiments/compare/Compare/Iris/Fifo/Shift.lean",
        "experiments/compare/Compare/Iris/Fifo/Client.lean"
      ]
    }
  ],
  "settlements": [],
  "items": [
    {
      "id": "S1",
      "title": "Downstream comparison package and pinned dependencies",
      "outcome": "An isolated downstream Lake package under `experiments/compare/` with the pinned Lean toolchain, a path dependency on SeaLean, a committed manifest and the pinned iris-lean dependency at its v4.35.0 tag; a compile probe checks the selected Iris ProgramLogic modules and records their exact types and axiom dependencies; a namespace and import audit records the complete closure; root `lake build SealeanAll` remains dependency-free and unchanged.",
      "dependsOn": [],
      "ownedPaths": [
        "experiments/compare/lean-toolchain",
        "experiments/compare/lakefile.toml",
        "experiments/compare/lake-manifest.json",
        "experiments/compare/Compare/Shared/PackageProbe.lean",
        "experiments/compare/scripts/probe.sh",
        "experiments/compare/scripts/import_audit.sh",
        "docs/planning/views/package.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "`experiments/compare/lakefile.toml` and `lake-manifest.json` resolve against the pinned toolchain and the pinned iris-lean revision",
        "the compile probe records exact types and axiom dependencies for the Iris ProgramLogic imports",
        "`scripts/import_audit.sh` reports the complete import closure including Qq and batteries",
        "root `lake build SealeanAll` succeeds with no new dependency and `scripts/probe.sh` emits a machine-readable environment record"
      ],
      "commit": "views: add downstream comparison package and pins"
    },
    {
      "id": "S2",
      "title": "Frozen common statements and source bindings",
      "outcome": "The frozen comparison statements `Verified`, `Run`, `RelatedRuns`, `RelatedInputs` and `RelatedOutputs` elaborate in `Compare/Shared`; exact C fixture bytes, signatures, layouts, emitted body shapes and helper lookups are pinned for W0, W1, W2 Shift, W2 Ring and the shared transfer client; each workload has nonempty admission witnesses and a clean re-elaboration of its source binding; the generated multi-function programs are checked to call the verified bodies and the client AST is identical across layouts.",
      "dependsOn": [
        "S1"
      ],
      "ownedPaths": [
        "experiments/compare/Compare/Shared/Statements.lean",
        "experiments/compare/Compare/Shared/SourceBinding.lean",
        "experiments/compare/Compare/Shared/LowLevel.lean",
        "experiments/compare/Compare/Shared/Workloads.lean",
        "experiments/compare/c/w0/",
        "experiments/compare/c/w1/",
        "experiments/compare/c/w2/",
        "experiments/compare/c/README.md",
        "docs/planning/views/statements.md"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "`lake build Compare.Shared` succeeds under the pinned toolchain",
        "`Verified` is tied to `SequentialContract.toSingleThreadTheorem` and `Run` to the source-run predicates",
        "every workload binding has a nonempty admission witness and clean re-elaboration",
        "the pinned fixture digests and emitted program lookups are recorded",
        "a clean build after a C change re-elaborates the reader; a parser mutation alone is not accepted as behavioral evidence"
      ],
      "commit": "views: freeze shared statements and source bindings"
    },
    {
      "id": "S3",
      "title": "Shared compiler differential harness and coverage",
      "outcome": "A pinned gcc and clang differential harness compiles and runs a shared corpus against the Lean source evaluator, comparing normal returns, owned-memory effects and fault classes with a closed divergence vocabulary; a positive control passes and a negative mutation control fails at the recorded row; a coverage map over admitted source syntax and `Fault` constructors records every covered form and every excluded C form with its extension obligation.",
      "dependsOn": [
        "S1",
        "S2"
      ],
      "consumes": [
        "SHARED-STATEMENTS"
      ],
      "ownedPaths": [
        "experiments/compare/Compare/Shared/Differential.lean",
        "experiments/compare/Compare/Shared/Coverage.lean",
        "experiments/compare/scripts/differential.sh",
        "experiments/compare/c/differential/",
        "docs/planning/views/differential.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "the harness records pinned gcc and clang invocations, flags and versions",
        "per-row comparison results cover normal returns, memory effects and every admitted fault class",
        "the positive control passes and the negative mutation control fails at the named row",
        "the coverage map is kernel-checked over the admitted syntax and `Fault` enum and lists excluded forms with extension obligations"
      ],
      "commit": "views: add shared compiler differential harness and coverage"
    },
    {
      "id": "CT1",
      "title": "CTT PER and procedure semantics",
      "outcome": "The abstract CTT core over existing source programs: partial equivalence relations with symmetry, transitivity, membership, equality, inclusion and intersections; a procedure is a program plus entry symbol; `Proc(P,Out)` is related execution over `Run` with an input-indexed output relation, resource restoration and explicit frame and locality; PER laws follow for a fixed carrier using `SHaltsTo_deterministic`, and across packages through a common abstract index with validity and realisability; `Realises F` is defined for a total deterministic abstract transition with a fixed observation policy.",
      "dependsOn": [
        "S2"
      ],
      "consumes": [
        "SHARED-STATEMENTS"
      ],
      "ownedPaths": [
        "experiments/compare/Compare/CTT/PER.lean",
        "experiments/compare/Compare/CTT/Proc.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "`lake build Compare.CTT.PER Compare.CTT.Proc` succeeds",
        "kernel-checked symmetry and transitivity for `Proc` and package relations",
        "common-index package validity and realisability theorems",
        "`Realises F` equality theorem under its stated hypotheses",
        "`#print axioms` report within propext, Classical.choice, Quot.sound with no sorry"
      ],
      "commit": "views: add CTT PER and procedure semantics"
    },
    {
      "id": "CT2",
      "title": "CTT rules and W0 replay",
      "outcome": "C-specific CTT rules for return, load, store, let and bind, consequence, frame, call, iteration and typed-client congruence, with bind executing the first effect once and a dependent example; membership implies the chosen contract `Verified` interpretation; the W0 owned-word-plus-sentinel program is proved against the shared `Verified` target with its sentinel theorem and non-vacuity witness; typed wrong-store and invalid-access mutants are rejected and the fault case genuinely faults according to SeaLean.",
      "dependsOn": [
        "CT1",
        "S2",
        "S3"
      ],
      "consumes": [
        "CTT-PROC",
        "SHARED-STATEMENTS",
        "SHARED-COVERAGE"
      ],
      "ownedPaths": [
        "experiments/compare/Compare/CTT/Rules.lean",
        "experiments/compare/Compare/CTT/Examples/W0.lean",
        "docs/planning/views/w0-ctt.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "`lake build Compare.CTT.Rules Compare.CTT.Examples.W0` succeeds",
        "kernel-checked soundness of each rule and the dependent-bind example",
        "W0 theorem has the frozen `Verified` type and a non-vacuity witness",
        "wrong-store and fault mutants fail at the recorded control",
        "`#print axioms` report within propext, Classical.choice, Quot.sound with no sorry"
      ],
      "commit": "views: prove CTT rules and the W0 replay"
    },
    {
      "id": "CT3",
      "title": "CTT loop rule and W1 replacement",
      "outcome": "The CTT loop rule with ghost state, owned invariant, natural rank and exit postcondition is derived against the source `SStep.loopEnter`, continuation and `loopFault` cases, including zero, one and several iterations and an actual divergence; W1 proves the one-at-a-time and two-at-a-time transfer loops, the batched cleanup, the invariant at loop heads and the exit relation; the direct relational exercise aligns one single iteration with one double iteration and discharges the odd case, including the intermediate-write observation and the missing-cleanup mutant.",
      "dependsOn": [
        "CT2"
      ],
      "consumes": [
        "CTT-RULES"
      ],
      "ownedPaths": [
        "experiments/compare/Compare/CTT/Loop.lean",
        "experiments/compare/Compare/CTT/Examples/W1.lean",
        "docs/planning/views/w1-ctt.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "`lake build Compare.CTT.Loop Compare.CTT.Examples.W1` succeeds",
        "kernel-checked loop rule for zero, several and faulting or diverging executions",
        "both W1 unary contracts and the replacement theorem over the frozen statements",
        "direct relational exercise and missing-cleanup mutant control",
        "recorded unary, incremental equality and direct relational cost rows",
        "`#print axioms` report within propext, Classical.choice, Quot.sound with no sorry"
      ],
      "commit": "views: prove the CTT loop rule and W1 replacement"
    },
    {
      "id": "CT4",
      "title": "CTT representation packages and W2 Shift client",
      "outcome": "The FIFO abstract list laws, status and failure conventions, storage envelope and exact operation effects are represented in CTT; the Shift layout and its transfer client are proved through the same frozen theorem, with the client invariant, rank, failure branches and source-linked helper calls discharged using the actual continuation and body-run machinery; the client AST is identical across layouts; the G3 freeze hash covers the public propositions, admission, client bytes and proofs, comparison harness and toolchains, and Shift-only linked proofs pass.",
      "dependsOn": [
        "CT3",
        "S2"
      ],
      "consumes": [
        "CTT-LOOP",
        "SHARED-STATEMENTS"
      ],
      "ownedPaths": [
        "experiments/compare/Compare/CTT/Fifo/Abstract.lean",
        "experiments/compare/Compare/CTT/Fifo/Shift.lean",
        "experiments/compare/Compare/CTT/Fifo/Client.lean",
        "docs/planning/views/w2-shift-ctt.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "`lake build Compare.CTT.Fifo.Abstract Compare.CTT.Fifo.Shift Compare.CTT.Fifo.Client` succeeds",
        "abstract FIFO laws, operation contracts and the Shift representation proof",
        "the client proof closes over actual linked source calls and its AST identity check",
        "the G3 freeze manifest records every required digest and the Shift-only linked check passes",
        "`#print axioms` report within propext, Classical.choice, Quot.sound with no sorry"
      ],
      "commit": "views: prove the CTT FIFO Shift client and freeze it"
    },
    {
      "id": "CT5",
      "title": "CTT W2 Ring replacement, mutations and checks",
      "outcome": "The Ring layout proof (range, injective occupied indices, safe tail insertion, logical order after pop, wrap-around and stale slots) is completed; shift/shift, shift/ring, ring/shift and ring/ring are proved through the same frozen theorem over their actual linked source entries; pairwise public replacement and a third framed resource are preserved; a client reading `head` is shown to distinguish two valid layouts and the client premise it violates is identified; the wrong-tail-index mutation at N=3, full push and empty pop are rejected.",
      "dependsOn": [
        "CT4"
      ],
      "consumes": [
        "CTT-FIFO"
      ],
      "ownedPaths": [
        "experiments/compare/Compare/CTT/Fifo/Ring.lean",
        "experiments/compare/Compare/CTT/Fifo/Replace.lean",
        "experiments/compare/Compare/CTT/Checks.lean",
        "docs/planning/views/w2-ring-ctt.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "`lake build Compare.CTT.Fifo.Ring Compare.CTT.Fifo.Replace Compare.CTT.Checks` succeeds",
        "all four linked replacements and their pairwise composition laws",
        "third-resource framing and the distinguishing-client counterexample",
        "N=3 wrong-tail mutation, full push and empty pop controls",
        "arm-local type ascriptions match the frozen statements and axiom reports are within the allowed set"
      ],
      "commit": "views: prove CTT Ring replacement and mutation controls"
    },
    {
      "id": "IR1",
      "title": "Iris or Semantic Type Theory plus ReLoc theory contract",
      "outcome": "A written theory contract fixes the Iris or Semantic Type Theory base, the sequential ReLoC relational variant, the judgment and rule schemas, the exact iris-lean pin and ProgramLogic import surface, trusted assumptions, formalization route, literature references and scope limits; every departure from upstream ReLoC is stated before implementation.",
      "dependsOn": [],
      "ownedPaths": [
        "docs/planning/views/iris-reloc-contract.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "the contract names each judgment, rule schema, trusted assumption and upstream reference",
        "the selected formulation is justified against the Iris, Semantic Type Theory and ReLoC alternatives",
        "the exact iris-lean revision, import surface and no-root-dependency constraint are recorded",
        "non-goals and unresolved theory choices are listed"
      ],
      "commit": "views: fix the Iris-ReLoC theory contract"
    },
    {
      "id": "IR2",
      "title": "Iris language instance and adequacy bridge",
      "outcome": "A verified Iris language instance over the existing source semantics puts `env, prog, retTy, stmt, k` in a running expression, reconstructs `SState` with the physical `Mem`, distinguishes finished and faulted expressions with only finished expressions as values, keeps faults irreducible and absent source transitions stuck, uses empty observations and no forked threads, and proves both directions of step correspondence including terminal, fault, finite and infinite runs; the no-fork adapter carries the exact `SourceResult` memory, and `twp_total` with `twp.to_wp` and adequacy yields `Run` and `Verified`, handling faults, stuck states and divergence.",
      "dependsOn": [
        "IR1",
        "S1",
        "S2"
      ],
      "consumes": [
        "SHARED-STATEMENTS"
      ],
      "ownedPaths": [
        "experiments/compare/Compare/Iris/Language.lean",
        "experiments/compare/Compare/Iris/Adequacy.lean",
        "docs/planning/views/iris-language.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "`lake build Compare.Iris.Language Compare.Iris.Adequacy` succeeds",
        "compile probe records exact types and axiom dependencies for the selected Iris imports",
        "both directions of the source-to-Iris step correspondence and the terminal/fault/infinite cases",
        "the adapter and adequacy bridge prove `Run` and `Verified` with the exact final memory",
        "fault, stuck and divergence controls and an allowed-axiom report with no sorry"
      ],
      "commit": "views: add the Iris language instance and adequacy bridge"
    },
    {
      "id": "IR3",
      "title": "Iris heap resources, TWP rules and W0 replay",
      "outcome": "A physical state interpretation uses authoritative contents and exclusive owned fragments for the admitted C heap, with layout, permissions and initialization facts and a proved initial-state, fragment-validity, disjoint-combination, owned-update and final-agreement account; `NotStuck` TWP rules cover source operations, continuation resumption, conditional, store, framed call and loop; the W0 owned-word-plus-sentinel replay proves the same frozen `Verified` target as arm A, with sentinel, wrong-store and real-fault controls.",
      "dependsOn": [
        "IR2",
        "S2",
        "S3"
      ],
      "consumes": [
        "IR-LANG",
        "SHARED-STATEMENTS",
        "SHARED-COVERAGE"
      ],
      "ownedPaths": [
        "experiments/compare/Compare/Iris/StateInterp.lean",
        "experiments/compare/Compare/Iris/TWP.lean",
        "experiments/compare/Compare/Iris/Examples/W0.lean",
        "docs/planning/views/w0-iris.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "`lake build Compare.Iris.StateInterp Compare.Iris.TWP Compare.Iris.Examples.W0` succeeds",
        "kernel-checked resource validity, combination, update and final-agreement laws",
        "TWP rules use the actual source continuations and the proved language instance",
        "W0 theorem has the frozen `Verified` type and the negative controls fail as required",
        "`#print axioms` report within propext, Classical.choice, Quot.sound with no sorry"
      ],
      "commit": "views: add Iris heap resources, TWP rules and W0 replay"
    },
    {
      "id": "IR4",
      "title": "Iris loop rule and W1 replacement",
      "outcome": "The Iris loop rule with ghost invariant, progress rank and exit postcondition is derived through TWP total normalisation, guard safety, body preservation and continuation resumption; W1 proves the one-at-a-time and batched transfer loops and cleanup against the frozen statements; the direct stuttering exercise aligns one left iteration with two right iterations and discharges the odd case; the missing-cleanup mutant and intermediate-write observation are recorded.",
      "dependsOn": [
        "IR3"
      ],
      "consumes": [
        "IR-WP"
      ],
      "ownedPaths": [
        "experiments/compare/Compare/Iris/Loop.lean",
        "experiments/compare/Compare/Iris/Examples/W1.lean",
        "docs/planning/views/w1-iris.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "`lake build Compare.Iris.Loop Compare.Iris.Examples.W1` succeeds",
        "kernel-checked loop rule including total normalisation, fault and divergence cases",
        "both W1 unary contracts, replacement and direct stuttering exercise",
        "missing-cleanup mutation and intermediate-write observation",
        "recorded unary, incremental equality and direct relational cost rows",
        "`#print axioms` report within propext, Classical.choice, Quot.sound with no sorry"
      ],
      "commit": "views: prove the Iris loop rule and W1 replacement"
    },
    {
      "id": "IR5",
      "title": "Sequential ReLoC refinement fragment",
      "outcome": "The sequential ReLoC fragment defines `Refines L R Ψ` with ghost authority over the right configuration, a linear token for its control state and owned heap, a reachable-from-initial witness and distinct memory identity; every right advance requires a checked `SStep` or finite `SRunN` segment threaded through a sealed invariant or explicit reachability proof; initialization, left symbolic step, zero or more right steps, return, sequencing, framing, abstract operation call and client compatibility are proved, with extraction of a right terminal witness, unary totality on both sides and adequacy; departures from upstream ReLoC are documented.",
      "dependsOn": [
        "IR2",
        "IR3",
        "IR4"
      ],
      "consumes": [
        "IR-LANG",
        "IR-WP",
        "IR-LOOP"
      ],
      "ownedPaths": [
        "experiments/compare/Compare/Iris/Rel.lean",
        "experiments/compare/Compare/Iris/SpecMachine.lean",
        "docs/planning/views/relo-adaptation.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "`lake build Compare.Iris.Rel Compare.Iris.SpecMachine` succeeds",
        "kernel-checked reachability, left/right step, return, sequencing, framing and call rules",
        "adequacy theorem yields the right terminal witness and both postconditions",
        "both refinement directions and unary totality are available",
        "a negative control rejects a forged right-side token or unreached configuration",
        "`#print axioms` report within propext, Classical.choice, Quot.sound with no sorry"
      ],
      "commit": "views: add the sequential ReLoC refinement fragment"
    },
    {
      "id": "IR6",
      "title": "Iris W2 Shift client and freeze point",
      "outcome": "The Iris FIFO abstract list laws, status and failure conventions and storage envelope are represented; the Shift implementation and the shared transfer client are proved through the Iris relational layer over actual linked source calls using the source continuation and body-run machinery; the client AST is identical across layouts; the G3 freeze manifest records the same public propositions, admission, client bytes, proofs, harness and toolchains as arm A, and the Shift-only linked proofs pass.",
      "dependsOn": [
        "IR5",
        "S2"
      ],
      "consumes": [
        "IR-REL",
        "SHARED-STATEMENTS"
      ],
      "ownedPaths": [
        "experiments/compare/Compare/Iris/Fifo/Abstract.lean",
        "experiments/compare/Compare/Iris/Fifo/Shift.lean",
        "experiments/compare/Compare/Iris/Fifo/Client.lean",
        "docs/planning/views/w2-shift-iris.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "`lake build Compare.Iris.Fifo.Abstract Compare.Iris.Fifo.Shift Compare.Iris.Fifo.Client` succeeds",
        "abstract FIFO laws, Shift representation proof and linked client proof",
        "the G3 freeze manifest matches arm A and the Shift-only linked check passes",
        "the client proof meets the same frozen public proposition as arm A",
        "`#print axioms` report within propext, Classical.choice, Quot.sound with no sorry"
      ],
      "commit": "views: prove the Iris FIFO Shift client and freeze it"
    },
    {
      "id": "IR7",
      "title": "Iris W2 Ring replacement, mutations and checks",
      "outcome": "The Iris Ring layout proof and all four linked replacements (shift/shift, shift/ring, ring/shift and ring/ring) are proved through the same frozen theorem over their actual source entries; pairwise public replacement, third-resource framing and the distinguishing-head client counterexample are recorded; the N=3 wrong-tail mutation, full push and empty pop fail at their controls; the IR arm checks match the frozen statements and the allowed-axiom boundary.",
      "dependsOn": [
        "IR6"
      ],
      "consumes": [
        "IR-FIFO"
      ],
      "ownedPaths": [
        "experiments/compare/Compare/Iris/Fifo/Ring.lean",
        "experiments/compare/Compare/Iris/Fifo/Replace.lean",
        "experiments/compare/Compare/Iris/Checks.lean",
        "docs/planning/views/w2-ring-iris.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "`lake build Compare.Iris.Fifo.Ring Compare.Iris.Fifo.Replace Compare.Iris.Checks` succeeds",
        "all four linked replacements and their pairwise composition laws",
        "third-resource framing and distinguishing-client counterexample",
        "N=3 wrong-tail mutation, full push and empty pop controls",
        "arm-local type ascriptions match the frozen statements and axiom reports are within the allowed set"
      ],
      "commit": "views: prove Iris Ring replacement and mutation controls"
    },
    {
      "id": "R1",
      "title": "Upstream Rocq Iris plus ReLoC replay",
      "outcome": "An independent pinned Rocq Iris plus ReLoC environment replays the representation-independence example and implements the one-step and two-step transfer loops in HeapLang, proving both refinements at a sealed interface with separate termination evidence; a Rocq assumption census is recorded and the semantic and tooling differences from the Lean arms are documented without mixing their costs or claiming upstream ReLoC verifies SeaLean C.",
      "dependsOn": [],
      "ownedPaths": [
        "experiments/compare/upstream-reloc/",
        "docs/planning/views/upstream-reloc.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "the Rocq, Iris and ReLoC revisions and lock information are pinned from upstream metadata",
        "the upstream representation-independence example replays",
        "both HeapLang loop refinements and separate termination evidence check",
        "the assumption census and semantic/tooling difference report are recorded separately from Lean costs"
      ],
      "commit": "views: replay upstream Rocq Iris and ReLoC"
    },
    {
      "id": "X1",
      "title": "Correspondence, falsification and final type checks",
      "outcome": "`Compare/Results/Correspondence` is outside the two arms and proves that CTT membership and Iris total verification imply the matching unary public statement and that both binary judgements imply the common observational theorem for the admitted client language; it refutes the unrestricted unary converse, states and derives sufficient conditions for equality from unary proofs, checks framing with dependent sequencing and iteration, rejects overlapping ownership, hidden reads, restoration-only writes and forged tokens, and uses `spin_diverges` to refute total correctness on a real admitted call; `Compare/Checks` asserts both arms against the same frozen statements and reports axioms; the N=3 order mutation, full push and empty pop controls are exercised.",
      "dependsOn": [
        "S2",
        "S3",
        "CT1",
        "CT2",
        "CT3",
        "CT4",
        "CT5",
        "IR2",
        "IR3",
        "IR4",
        "IR5",
        "IR6",
        "IR7"
      ],
      "consumes": [
        "SHARED-STATEMENTS",
        "SHARED-COVERAGE",
        "CTT-PROC",
        "CTT-RULES",
        "CTT-LOOP",
        "CTT-FIFO",
        "IR-LANG",
        "IR-WP",
        "IR-LOOP",
        "IR-REL",
        "IR-FIFO"
      ],
      "ownedPaths": [
        "experiments/compare/Compare/Results/Correspondence.lean",
        "experiments/compare/Compare/Results/Counterexamples.lean",
        "experiments/compare/Compare/Checks.lean",
        "docs/planning/views/correspondence.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "`lake build Compare.Results.Correspondence Compare.Results.Counterexamples Compare.Checks` succeeds",
        "implication and adequacy theorems for both arms and the common observational theorem",
        "counterexamples refuting the unary converse and the framing/token/safety cases",
        "both arm checks ascribe to the same frozen statement and report allowed axioms",
        "semantic counterexamples are separated from syntactic rejection and timeout"
      ],
      "commit": "views: prove correspondence and falsification controls"
    },
    {
      "id": "EV1",
      "title": "Freeze, replay and controlled comparison harness",
      "outcome": "The replay and trial scripts print versions, verify digests, cleanly re-elaborate C bindings, audit imports, check theorem types, run positive and negative controls and emit a machine-readable verdict; the frozen Shift baseline is hashed before Ring work, fresh worktrees receive only permitted new implementation, local proof and mechanical linking files, and paired controlled attempts use the same model, harness, budget, warm-cache policy and statement guidance with alternating order; raw per-attempt rows include failures, costs, token counts, build time, edits and intervention counts, with marginal cost computed from total expenditure and checked successes separately from setup costs.",
      "dependsOn": [
        "S1",
        "S2",
        "X1",
        "CT5",
        "IR7",
        "R1"
      ],
      "consumes": [
        "SHARED-STATEMENTS"
      ],
      "ownedPaths": [
        "experiments/compare/scripts/replay.sh",
        "experiments/compare/scripts/trial.sh",
        "experiments/compare/results/raw/",
        "experiments/compare/results/environment/",
        "docs/planning/views/evaluation.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "`scripts/replay.sh` emits a machine-readable verdict with versions, digests, import audit, theorem types, controls and axiom audit",
        "the freeze manifest rejects any changed frozen file and records skipped optional items distinctly from passes",
        "paired raw rows contain every required field including failures and separate setup and marginal costs",
        "the trial protocol records at least three paired attempts where budget permits and never announces a winner from a small pilot"
      ],
      "commit": "views: add freeze, replay and controlled comparison harness"
    },
    {
      "id": "A1",
      "title": "Complete accounting and feasibility dossier",
      "outcome": "A complete accounting of both views on the shared comparison axes: shared C semantics, coverage and differential results; CTT definitions, rules, theorem and axiom commitments; Iris or Semantic Type Theory plus ReLoC definitions, rules, theorem and axiom commitments; W0, W1 and W2 proof and cost records; the upstream Rocq reference and its differences; correspondence and falsification results; selection and frozen-baseline evidence; mechanized footprint; known gaps, risks and the optional control status; and a feasibility comparison for downstream projects with raw costs and limits kept separate.",
      "dependsOn": [
        "S1",
        "S2",
        "S3",
        "CT1",
        "CT2",
        "CT3",
        "CT4",
        "CT5",
        "IR1",
        "IR2",
        "IR3",
        "IR4",
        "IR5",
        "IR6",
        "IR7",
        "R1",
        "X1",
        "EV1"
      ],
      "consumes": [
        "SHARED-STATEMENTS",
        "SHARED-COVERAGE",
        "CTT-PROC",
        "CTT-RULES",
        "CTT-LOOP",
        "CTT-FIFO",
        "IR-LANG",
        "IR-WP",
        "IR-LOOP",
        "IR-REL",
        "IR-FIFO"
      ],
      "ownedPaths": [
        "docs/planning/views/account.md",
        "experiments/compare/results/report.md",
        "experiments/compare/scripts/account_check.sh"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "the account lists every declaration and theorem for both views with module, statement and axiom report",
        "`scripts/account_check.sh` cross-references the account inventory against the compiled modules and fails on an omitted or stale entry",
        "the comparison axes contain measured module, line, theorem, axiom, corpus and example counts",
        "raw costs, limits, known gaps and the separate upstream reference are complete",
        "the report states whether the two approaches cost the same only as an observed finding, never as a required outcome"
      ],
      "commit": "views: record the complete comparison accounting and feasibility"
    }
  ]
}
```
