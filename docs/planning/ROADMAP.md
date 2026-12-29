# Sealean specification views: CTT state-PER and Iris/ReLoc

This roadmap develops two selectable specification views over one shared C
semantics in Sealean. Both views use the same state model (heap plus current
program value and control), the same exception-complete deterministic
evaluation relation, the same C syntax and fault coverage, and the same
compiler differential evidence. They differ in the semantic specification
layer: a CTT view whose types are partial equivalence relations over states,
and an Iris (or Semantic Type Theory) plus ReLoc view. A common `View`
interface and a selection layer expose either view to downstream code, so
feasibility can be compared within one tree without separate branches or
divergent semantics.

The work reuses the existing source vocabulary in `Sealean.Core` and
`Sealean.C.Source` and defines the shared view foundation and both views in new
modules under `Sealean/Views/`. It makes no compiler, lowering, or machine-code
claim, does not alter the existing `Sealean.Contracts` layer, and adds no Lake
dependency. The shared evaluation relation accounts for the whole admitted C
source syntax and every `Fault` constructor, and records a concrete extension
obligation for each excluded C form.

Compiler fidelity is evidence, not an assumption. The shared differential
harness compiles a pinned C corpus with gcc and clang under recorded flags,
executes the native programs and the Lean evaluator, and compares normal
results, memory effects, and exception or fault classes using a closed
divergence vocabulary. A positive control must pass and a negative mutation
control must fail. A mismatch is recorded as a finding and repaired in the
shared evaluation relation before either view's accounting is closed.

Every accounting artifact reports the same axes used for downstream
comparison: shared state and evaluation model; semantic base and resource
theory; specification or relational judgment and compositionality; exception
and divergence treatment; C syntax and fault coverage with excluded forms;
compiler differential corpus and results; worked specifications; mechanized
footprint (modules, lines, theorems, axioms, remaining proof debt); automation
and ergonomics; dependency and toolchain cost; and known gaps or open risks.

## Shared foundation

| Item | Outcome |
| --- | --- |
| S1 | Shared state model over heap plus current program value and control, and a deterministic evaluation relation covering normal return, every defined fault or exception, and divergence, linked to the existing source semantics. |
| S2 | Pinned gcc and clang differential harness comparing the shared Lean evaluation relation with compiled C on a fixed corpus, with a closed divergence vocabulary and a failing mutation control. |
| S3 | Exhaustive shared C syntax and `Fault` coverage map with a coverage theorem and a closed excluded-form boundary. |
| S4 | Common `View` interface over the shared state and evaluation relation, with the specification surface and obligations each view must discharge. |

## CTT state-PER view

| Item | Outcome |
| --- | --- |
| CT1 | Abstract CTT core: PERs over a state space, membership and equality, subtyping, and type formers including sums with exceptions, functions, refinement, and guarded recursive types. |
| CT2 | CTT view instantiation: concrete state-PER model, heap assertions, exception-aware specification types, membership judgment, and a `View` instance sharing the S1 state and evaluation relation. |
| CT3 | Compositional CTT specification rules for every admitted C construct, call, loop, allocation, extern and exception path, proved sound against the shared evaluation relation. |
| CT4 | CTT adequacy connecting membership to `SatisfiesTotal`, `SatisfiesPartial` and `FaultFree`, plus the embedding and exact limits of the existing assertion and contract vocabulary. |
| CT5 | Two kernel-checked basic CTT specifications, including a faulting out-of-contract execution. |
| CT6 | JSON parser ABI case study in the CTT view, with either a transferred membership proof or the exact residual obligation recorded as the feasibility finding. |

## Iris or Semantic Type Theory plus ReLoc view

| Item | Outcome |
| --- | --- |
| IR1 | Written theory contract fixing the Iris or Semantic Type Theory base, the ReLoc relational variant, definitions, judgments, references, trusted assumptions, and formalization route. |
| IR2 | Step-indexed domain, later modality, guarded recursion with the Loeb rule, resource algebras, and separation-logic connectives. |
| IR3 | C heap resource model with per-byte ownership, permissions, allocation tokens, points-to and separating assertions, and frame plus lifetime rules. |
| IR4 | Exception-aware weakest precondition with normal and exceptional postconditions, structural rules, and adequacy for safety and partial correctness. |
| IR5 | C-specific logical rules for every admitted construct and fault, with a coverage congruence to the shared coverage map. |
| IR6 | Selected ReLoc relational or Semantic Type Theory layer with compatibility, framing, transitivity, fundamental theorem, observable adequacy, and a `View` instance sharing the S1 state and evaluation relation. |
| IR7 | Two kernel-checked basic Iris-ReLoc specifications, including a faulting out-of-contract execution. |
| IR8 | JSON parser ABI case study in the Iris-ReLoc view, with either a transferred membership or refinement proof or the exact residual obligation recorded as the feasibility finding. |

## Selection and accounting

| Item | Outcome |
| --- | --- |
| SEL1 | `ViewKind` selection between the CTT and Iris-ReLoc views, a selector returning the chosen view, kernel-checked coherence that both share the same state, evaluation relation and exception vocabulary, and a consumer example that selects either view. |
| A1 | Complete joint accounting of both views on the shared comparison axes, including definitions, rules, theorems, axioms, coverage, differential results, example sizes, mechanized footprint, known gaps, and a side-by-side feasibility assessment for downstream choice. |

`S1` fixes the shared state and evaluation relation, `CT1` fixes the abstract PER core, and `IR1` fixes the Iris-ReLoc theory contract independently; they form the first parallel wave. `S2`, `S3`, `S4` and `IR2` consume those results in parallel. `CT2`, `IR3` and `IR4` build the CTT view instance and the Iris resource and precondition layers in parallel; `CT3`, `CT4`, `IR5` and `IR6` then prove the CTT rules, CTT adequacy, C logical rules and the relational or typing layer. `CT5`, `CT6`, `IR7`, `IR8` and `SEL1` apply and select the views, and `A1` records the complete joint accounting. Owned paths are disjoint; each dependency is a consumed artifact, interface, or decision.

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
      "id": "VIEW-STATE",
      "name": "shared C state and exception-complete evaluation relation",
      "owner": "S1",
      "surface": [
        "Sealean/Views/Common/State.lean",
        "Sealean/Views/Common/Eval.lean"
      ]
    },
    {
      "id": "VIEW-COVERAGE",
      "name": "shared C syntax and fault coverage map",
      "owner": "S3",
      "surface": [
        "Sealean/Views/Common/Coverage.lean"
      ]
    },
    {
      "id": "VIEW-IFACE",
      "name": "common selectable view interface",
      "owner": "S4",
      "surface": [
        "Sealean/Views/View.lean"
      ]
    },
    {
      "id": "CTT-PER",
      "name": "CTT PER and type-former core",
      "owner": "CT1",
      "surface": [
        "Sealean/Views/CTT/PER.lean",
        "Sealean/Views/CTT/Types.lean"
      ]
    },
    {
      "id": "CTT-SPEC",
      "name": "concrete CTT state-PER specification model",
      "owner": "CT2",
      "surface": [
        "Sealean/Views/CTT/Model.lean",
        "Sealean/Views/CTT/Spec.lean"
      ]
    },
    {
      "id": "CTT-VIEW",
      "name": "CTT view instance",
      "owner": "CT2",
      "surface": [
        "Sealean/Views/CTT/View.lean"
      ]
    },
    {
      "id": "CTT-RULES",
      "name": "CTT specification rules and soundness",
      "owner": "CT3",
      "surface": [
        "Sealean/Views/CTT/Rules.lean"
      ]
    },
    {
      "id": "CTT-ADEQ",
      "name": "CTT adequacy and existing-contract embedding",
      "owner": "CT4",
      "surface": [
        "Sealean/Views/CTT/Adequacy.lean"
      ]
    },
    {
      "id": "IR-LOGIC",
      "name": "step-indexed logic, guards, and resource algebras",
      "owner": "IR2",
      "surface": [
        "Sealean/Views/IrisReloc/Later.lean",
        "Sealean/Views/IrisReloc/Resource.lean"
      ]
    },
    {
      "id": "IR-HEAP",
      "name": "C heap resource model and separating assertions",
      "owner": "IR3",
      "surface": [
        "Sealean/Views/IrisReloc/Heap.lean",
        "Sealean/Views/IrisReloc/Assertions.lean"
      ]
    },
    {
      "id": "IR-WP",
      "name": "exception-aware weakest precondition and adequacy",
      "owner": "IR4",
      "surface": [
        "Sealean/Views/IrisReloc/WP.lean"
      ]
    },
    {
      "id": "IR-RULES",
      "name": "C-specific logical rules and exception coverage",
      "owner": "IR5",
      "surface": [
        "Sealean/Views/IrisReloc/CRules.lean"
      ]
    },
    {
      "id": "IR-REL",
      "name": "ReLoc relational layer and semantic typing",
      "owner": "IR6",
      "surface": [
        "Sealean/Views/IrisReloc/Rel.lean",
        "Sealean/Views/IrisReloc/SemTyping.lean"
      ]
    },
    {
      "id": "IR-VIEW",
      "name": "Iris-ReLoc view instance",
      "owner": "IR6",
      "surface": [
        "Sealean/Views/IrisReloc/View.lean"
      ]
    },
    {
      "id": "VIEW-SELECT",
      "name": "selectable view surface and coherence",
      "owner": "SEL1",
      "surface": [
        "Sealean/Views/Select.lean"
      ]
    }
  ],
  "settlements": [],
  "items": [
    {
      "id": "S1",
      "title": "Shared C state and exception-complete evaluation relation",
      "outcome": "A shared state model over heap plus current program value and control, and a deterministic evaluation relation whose outcomes are normal return, every defined C fault or exception, and divergence; the relation defines a case for every admitted source form and fault constructor, is proved equivalent to the existing source semantics on shared inputs, and is the sole state and evaluation model for both views.",
      "dependsOn": [],
      "ownedPaths": [
        "Sealean/Views/Common/State.lean",
        "Sealean/Views/Common/Eval.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "Lake build of State and Eval under the pinned Lean toolchain",
        "kernel-checked determinism and single-outcome theorems",
        "equivalence theorem from Sealean.C.Source.Exec derivations into EvalRel",
        "`#print axioms` report within propext, Classical.choice, Quot.sound with no sorry"
      ],
      "commit": "views: add shared C state and evaluation relation"
    },
    {
      "id": "S2",
      "title": "Shared compiler differential harness",
      "outcome": "A pinned corpus of C programs and a harness that compiles each program with gcc and clang under recorded flags, executes the native binaries and the Lean evaluator, and compares normal returns, memory effects, and exception or fault classifications using a closed divergence vocabulary; a positive control passes and a negative mutation control fails at the recorded row.",
      "dependsOn": [
        "S1"
      ],
      "consumes": [
        "VIEW-STATE"
      ],
      "ownedPaths": [
        "tests/views/differential/",
        "tools/views_differential.sh",
        "docs/planning/views/differential.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "pinned gcc and clang invocations and flags for the C corpus",
        "comparison rows for normal returns, memory effects, and each fault or exception class",
        "positive control passes and negative mutation control fails at the recorded row",
        "documented divergence vocabulary and per-row classifications",
        "recorded command output showing the corpus run"
      ],
      "commit": "views: add shared compiler differential harness"
    },
    {
      "id": "S3",
      "title": "Shared C coverage and exception accounting",
      "outcome": "A kernel-checked exhaustive map from every admitted C expression, statement, call, extern and Fault or exception constructor to its case in EvalRel, with a coverage theorem that rejects any omitted form or exception and a documented closed list of excluded C forms with their extension obligations; both views consume this same map.",
      "dependsOn": [
        "S1"
      ],
      "consumes": [
        "VIEW-STATE"
      ],
      "ownedPaths": [
        "Sealean/Views/Common/Coverage.lean",
        "docs/planning/views/c-coverage.md"
      ],
      "profile": "Standard",
      "workflow": "lean-proof",
      "evidence": [
        "Lake build of Coverage under the pinned Lean toolchain",
        "coverage theorem over the admitted source syntax and Fault enum",
        "documented excluded-form boundary with per-feature extension obligation",
        "`#print axioms` report within propext, Classical.choice, Quot.sound with no sorry"
      ],
      "commit": "views: account for shared C syntax and exceptions"
    },
    {
      "id": "S4",
      "title": "Common selectable View interface",
      "outcome": "A common `View` interface over the shared state and evaluation relation, exposing a view's specification type, membership or satisfaction judgment, exception and divergence postcondition vocabulary, and declared composition and adequacy obligations, together with a written interface contract and an inhabited instance witness; a view chooses its semantic theory without redefining the shared state or evaluation relation.",
      "dependsOn": [
        "S1"
      ],
      "consumes": [
        "VIEW-STATE"
      ],
      "ownedPaths": [
        "Sealean/Views/View.lean",
        "docs/planning/views/view-interface.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "Lake build of View under the pinned Lean toolchain",
        "interface contract lists every field and obligation",
        "a witness instance compiles against the shared state and evaluation relation",
        "`#print axioms` report within propext, Classical.choice, Quot.sound with no sorry"
      ],
      "commit": "views: define the common view interface"
    },
    {
      "id": "CT1",
      "title": "Abstract PER and type-former core",
      "outcome": "The abstract CTT semantic core: types are partial equivalence relations over a state space, with membership and equality judgments, composition and inverse, subtyping as PER inclusion, and type formers for unit, void, sums including exception outcomes, products, function and state-transformer types, refinement, and guarded recursive types; each former is proved a PER and the constructive logic and allowed-axiom boundary are recorded.",
      "dependsOn": [],
      "ownedPaths": [
        "Sealean/Views/CTT/PER.lean",
        "Sealean/Views/CTT/Types.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "Lake build of PER and Types under the pinned Lean toolchain",
        "kernel-checked symmetry, transitivity, and PER closure for every type former",
        "subtyping or inclusion and recursive-type admissibility theorems",
        "`#print axioms` report within propext, Classical.choice, Quot.sound with no sorry"
      ],
      "commit": "views: add the CTT PER and type-former core"
    },
    {
      "id": "CT2",
      "title": "CTT view model and specification instance",
      "outcome": "The abstract PER core is instantiated at the shared C state space: value and heap assertions, exception-aware postcondition types, specification types for C functions and statements, the membership judgment, the theorem that every specification type is a PER and equality is congruent with respect to evaluation outcomes, and a `View` instance that uses the shared state and evaluation relation unchanged.",
      "dependsOn": [
        "S1",
        "S4",
        "CT1"
      ],
      "consumes": [
        "VIEW-STATE",
        "VIEW-IFACE",
        "CTT-PER"
      ],
      "ownedPaths": [
        "Sealean/Views/CTT/Model.lean",
        "Sealean/Views/CTT/Spec.lean",
        "Sealean/Views/CTT/View.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "Lake build of Model, Spec and View under the pinned Lean toolchain",
        "instantiation of PER over the S1 state space",
        "kernel-checked PER laws and outcome congruence for specification types",
        "the CTT View instance exposes exactly the shared state and evaluation relation",
        "`#print axioms` report within propext, Classical.choice, Quot.sound with no sorry"
      ],
      "commit": "views: instantiate the CTT view specification model"
    },
    {
      "id": "CT3",
      "title": "Compositional CTT specification rules and soundness",
      "outcome": "CTT specification rules for every admitted C expression, statement, call, loop, allocation, free, extern operation and exception path, including divergence, with kernel-checked soundness against the shared EvalRel; sequential composition, framing, loop invariants or fixed points, call and return, and exception handling compose.",
      "dependsOn": [
        "CT2"
      ],
      "consumes": [
        "CTT-SPEC"
      ],
      "ownedPaths": [
        "Sealean/Views/CTT/Rules.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "Lake build of Rules under the pinned Lean toolchain",
        "kernel-checked soundness theorem for each C construct and rule",
        "loop or recursion, call and return, framing, allocation, free, extern, and exception-propagation rules",
        "`#print axioms` report within propext, Classical.choice, Quot.sound with no sorry"
      ],
      "commit": "views: prove CTT specification rules sound"
    },
    {
      "id": "CT4",
      "title": "CTT adequacy and existing-contract embedding",
      "outcome": "Adequacy theorems connect CTT specification membership to the existing `SatisfiesTotal`, `SatisfiesPartial` and `FaultFree` predicates, the existing assertion and contract vocabulary embeds into CTT specification types, the exact converse and expressiveness limits of the embedding are stated, and the View interface adequacy obligation is discharged.",
      "dependsOn": [
        "CT2"
      ],
      "consumes": [
        "CTT-SPEC"
      ],
      "ownedPaths": [
        "Sealean/Views/CTT/Adequacy.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "kernel-checked adequacy implications for total, partial, fault-free, and exception-aware specifications",
        "embedding of Sealean.Contracts.Assertion and Contract into CTT specification types",
        "stated and checked boundary for the converse and every non-embeddable feature",
        "`#print axioms` report within propext, Classical.choice, Quot.sound with no sorry"
      ],
      "commit": "views: prove CTT adequacy and embed existing contracts"
    },
    {
      "id": "CT5",
      "title": "Worked basic CTT specifications",
      "outcome": "Two representative C specifications are encoded as CTT specification types and kernel-checked for membership: a byte-store, load or memcpy-style specification with frame, and a signed-arithmetic or pointer example whose out-of-contract execution faults with the named exception; each report exhibits the specification expression, the proof, and the exception outcome.",
      "dependsOn": [
        "CT3",
        "CT4"
      ],
      "consumes": [
        "CTT-RULES",
        "CTT-ADEQ"
      ],
      "ownedPaths": [
        "Sealean/Views/CTT/Examples/Basic.lean",
        "docs/planning/views/examples-ctt-basic.md"
      ],
      "profile": "Standard",
      "workflow": "lean-proof",
      "evidence": [
        "Lake build of CTT Examples.Basic under the pinned Lean toolchain",
        "kernel-checked membership proofs for both specifications",
        "exception outcome derivation for the out-of-contract case",
        "specification text and comparison with the existing contract proof",
        "`#print axioms` report within propext, Classical.choice, Quot.sound with no sorry"
      ],
      "commit": "views: prove worked basic CTT specifications"
    },
    {
      "id": "CT6",
      "title": "JSON parser ABI case study in CTT",
      "outcome": "The shipped JSON parser's public ABI specification is represented as a CTT specification type over the shared C state space, including its refusal and exception policy and caller-visible footprint; the existing source-entry result is transported to membership, or the exact residual proof obligation and its blocked module site are recorded while the unproved claim is kept out of the accounting as an established result.",
      "dependsOn": [
        "CT3",
        "CT4"
      ],
      "consumes": [
        "CTT-RULES",
        "CTT-ADEQ"
      ],
      "ownedPaths": [
        "Sealean/Views/CTT/Examples/Json.lean",
        "docs/planning/views/examples-ctt-json.md"
      ],
      "profile": "Standard",
      "workflow": "lean-proof",
      "evidence": [
        "Lake build of CTT Examples.Json under the pinned Lean toolchain",
        "CTT encoding of the ABI pre/postcondition, refusal policy, and footprint",
        "kernel-checked membership transfer or the exact named residual obligation and failed derivation site",
        "`#print axioms` report within propext, Classical.choice, Quot.sound with no sorry for every established theorem"
      ],
      "commit": "views: encode the JSON parser ABI as a CTT specification"
    },
    {
      "id": "IR1",
      "title": "Iris or Semantic Type Theory plus ReLoc theory contract",
      "outcome": "The selected formulation of the Iris or Semantic Type Theory base and the ReLoc relational layer is fixed in a written theory contract: definitions, judgments, grammar of specification types, resource and state model, exception and divergence account, trusted assumptions, formalization route in Lean without new dependencies, exact literature references, and scope limits.",
      "dependsOn": [],
      "ownedPaths": [
        "docs/planning/views/iris-reloc-contract.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "theory contract fixes every judgment and rule schema and names the exact references",
        "alternatives compare Iris with Semantic Type Theory and the ReLoc variants, with the reason for the selected one recorded",
        "formalization route and no-new-dependency constraint stated",
        "non-goals and unresolved theory choices listed"
      ],
      "commit": "views: fix the Iris-ReLoc theory contract"
    },
    {
      "id": "IR2",
      "title": "Step-indexed logic, guards, and resource algebras",
      "outcome": "The Iris-ReLoc semantic base: a finite step-indexed domain, later modality and guarded recursion with the Loeb rule, a resource algebra with composition, validity, core and step-indexed equivalence, ghost-state operations, and separation-logic connectives; every algebra law and guarded fixed-point existence theorem is kernel-checked and no new axiom is introduced.",
      "dependsOn": [
        "IR1"
      ],
      "ownedPaths": [
        "Sealean/Views/IrisReloc/Later.lean",
        "Sealean/Views/IrisReloc/Resource.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "Lake build of Later and Resource under the pinned Lean toolchain",
        "kernel-checked resource-algebra laws and step-indexed equivalence lemmas",
        "guarded recursion existence and Loeb rule proofs within the allowed axiom boundary",
        "`#print axioms` report within propext, Classical.choice, Quot.sound with no sorry"
      ],
      "commit": "views: add step-indexed logic and resource algebras"
    },
    {
      "id": "IR3",
      "title": "C heap resource model and separating assertions",
      "outcome": "C memory is represented as a resource algebra with per-byte cell ownership, pointer fragments, write permissions, and live-block and allocation tokens distinct from the null block; points-to, initialized, writable, bytes, allocation and separating-conjunction assertions are defined, and frame, allocation, free, alignment, out-of-bounds and dead-block rules are proved against the resource algebra over the shared state model.",
      "dependsOn": [
        "S1",
        "IR2"
      ],
      "consumes": [
        "VIEW-STATE",
        "IR-LOGIC"
      ],
      "ownedPaths": [
        "Sealean/Views/IrisReloc/Heap.lean",
        "Sealean/Views/IrisReloc/Assertions.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "Lake build of Heap and Assertions under the pinned Lean toolchain",
        "kernel-checked resource-algebra axioms for the C heap and assertions",
        "frame, allocation, free, permission, alignment and lifetime rules",
        "`#print axioms` report within propext, Classical.choice, Quot.sound with no sorry"
      ],
      "commit": "views: add the Iris-ReLoc C heap resource model"
    },
    {
      "id": "IR4",
      "title": "Exception-aware weakest precondition and adequacy",
      "outcome": "A weakest-precondition judgment over the shared EvalRel with normal and exceptional or fault postconditions, later and guarded recursion, and bind, sequence, frame, loop or recursion and exception-propagation rules; an adequacy theorem derives safety, partial correctness and exception bounds at the initial state, and the account states exactly what termination or total-correctness obligation remains outside it.",
      "dependsOn": [
        "S1",
        "IR2"
      ],
      "consumes": [
        "VIEW-STATE",
        "IR-LOGIC"
      ],
      "ownedPaths": [
        "Sealean/Views/IrisReloc/WP.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "Lake build of WP under the pinned Lean toolchain",
        "kernel-checked weakest-precondition structural rules and adequacy theorem",
        "normal, exceptional and divergent outcome cases accounted for",
        "`#print axioms` report within propext, Classical.choice, Quot.sound with no sorry"
      ],
      "commit": "views: prove exception-aware weakest-precondition adequacy"
    },
    {
      "id": "IR5",
      "title": "C-specific logical rules and exception coverage",
      "outcome": "Weakest-precondition and heap rules for every admitted C expression, statement, call, loop, allocation, free, extern and memory operation, including every fault and exception outcome, with kernel-checked soundness against the shared evaluation relation; a congruence to the shared coverage map rejects any source form or exception without a rule, and excluded C forms keep the recorded extension obligations.",
      "dependsOn": [
        "S1",
        "S3",
        "IR3",
        "IR4"
      ],
      "consumes": [
        "VIEW-STATE",
        "VIEW-COVERAGE",
        "IR-HEAP",
        "IR-WP"
      ],
      "ownedPaths": [
        "Sealean/Views/IrisReloc/CRules.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "Lake build of CRules under the pinned Lean toolchain",
        "kernel-checked soundness for each C construct and fault or exception rule",
        "coverage congruence to the shared Coverage map",
        "`#print axioms` report within propext, Classical.choice, Quot.sound with no sorry"
      ],
      "commit": "views: prove Iris-ReLoc rules for the shared C fragment"
    },
    {
      "id": "IR6",
      "title": "ReLoc relational layer, semantic typing, and Iris view instance",
      "outcome": "The selected relational or semantic-typing layer is defined over the Iris base: contextual-refinement, equivalence or semantic typing judgments with heap, value, exception and divergence observations, compatibility rules for every C construct, transitivity, framing, and the fundamental theorem plus adequacy theorem to observable outcomes; the Iris-ReLoc `View` instance uses the shared state and evaluation relation unchanged.",
      "dependsOn": [
        "IR1",
        "IR3",
        "IR4",
        "S4"
      ],
      "consumes": [
        "IR-HEAP",
        "IR-WP",
        "VIEW-IFACE"
      ],
      "ownedPaths": [
        "Sealean/Views/IrisReloc/Rel.lean",
        "Sealean/Views/IrisReloc/SemTyping.lean",
        "Sealean/Views/IrisReloc/View.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "Lake build of Rel, SemTyping and View under the pinned Lean toolchain",
        "kernel-checked fundamental theorem or logical-relation adequacy",
        "compatibility rules for every admitted C construct and exception observation",
        "transitivity, framing and contextual composition rules",
        "the Iris-ReLoc View instance exposes exactly the shared state and evaluation relation",
        "`#print axioms` report within propext, Classical.choice, Quot.sound with no sorry"
      ],
      "commit": "views: add the ReLoc layer and Iris view instance"
    },
    {
      "id": "IR7",
      "title": "Worked basic Iris-ReLoc specifications",
      "outcome": "Two representative C specifications are kernel-checked in the selected logic: a byte-store, load or memcpy-style specification with heap frame, and a signed-arithmetic or pointer example whose out-of-contract execution takes the named exception; each report states the specification in the theory's own language and compares it with the existing contract proof.",
      "dependsOn": [
        "IR5",
        "IR6"
      ],
      "consumes": [
        "IR-RULES",
        "IR-REL"
      ],
      "ownedPaths": [
        "Sealean/Views/IrisReloc/Examples/Basic.lean",
        "docs/planning/views/examples-iris-basic.md"
      ],
      "profile": "Standard",
      "workflow": "lean-proof",
      "evidence": [
        "Lake build of IrisReloc Examples.Basic under the pinned Lean toolchain",
        "kernel-checked specification proofs for both examples",
        "exception derivation for the out-of-contract case",
        "specification text and comparison with the existing contract proof",
        "`#print axioms` report within propext, Classical.choice, Quot.sound with no sorry"
      ],
      "commit": "views: prove worked basic Iris-ReLoc specifications"
    },
    {
      "id": "IR8",
      "title": "JSON parser ABI case study in Iris-ReLoc",
      "outcome": "The shipped JSON parser's public ABI specification is represented in the selected Iris-ReLoc language over the shared C state space, including its refusal and exception policy and caller-visible footprint; the existing source-entry result is transported to membership or refinement, or the exact residual proof obligation and its blocked module site are recorded while the unproved claim is kept out of the accounting as an established result.",
      "dependsOn": [
        "IR5",
        "IR6"
      ],
      "consumes": [
        "IR-RULES",
        "IR-REL"
      ],
      "ownedPaths": [
        "Sealean/Views/IrisReloc/Examples/Json.lean",
        "docs/planning/views/examples-iris-json.md"
      ],
      "profile": "Standard",
      "workflow": "lean-proof",
      "evidence": [
        "Lake build of IrisReloc Examples.Json under the pinned Lean toolchain",
        "specification encoding of the ABI pre/postcondition, refusal policy, and footprint",
        "kernel-checked membership or refinement transfer, or the exact residual obligation and blocked site",
        "`#print axioms` report within propext, Classical.choice, Quot.sound with no sorry for every established theorem"
      ],
      "commit": "views: encode the JSON parser ABI in Iris-ReLoc"
    },
    {
      "id": "SEL1",
      "title": "Selectable view surface and coherence",
      "outcome": "A `ViewKind` selector with choices `ctt` and `irisReloc` returns the corresponding `View` instance from the common interface; both choices are proved to share the same state, evaluation relation, exception vocabulary and coverage map, and a worked consumer selects either view for the same C program through one entry point.",
      "dependsOn": [
        "S1",
        "S4",
        "CT2",
        "IR6"
      ],
      "consumes": [
        "VIEW-STATE",
        "VIEW-IFACE",
        "CTT-VIEW",
        "IR-VIEW"
      ],
      "ownedPaths": [
        "Sealean/Views/Select.lean",
        "docs/planning/views/selection.md"
      ],
      "profile": "Standard",
      "workflow": "lean-proof",
      "evidence": [
        "Lake build of Select under the pinned Lean toolchain",
        "kernel-checked coherence theorem that both view instances share the same state and evaluation relation",
        "worked consumer that selects either view through the entry point",
        "`#print axioms` report within propext, Classical.choice, Quot.sound with no sorry"
      ],
      "commit": "views: expose selectable CTT and Iris-ReLoc views"
    },
    {
      "id": "A1",
      "title": "Joint view accounting and feasibility comparison",
      "outcome": "A complete joint accounting of both views on the shared comparison axes: shared semantics, coverage and differential results; CTT definitions, rules, theorems, axioms and examples; Iris or Semantic Type Theory plus ReLoc definitions, rules, theorems, axioms and examples; selection coherence; proof status; mechanization footprint; dependency and toolchain cost; known gaps and risks; and a side-by-side feasibility assessment for downstream choice.",
      "dependsOn": [
        "S1",
        "S2",
        "S3",
        "S4",
        "CT1",
        "CT2",
        "CT3",
        "CT4",
        "CT5",
        "CT6",
        "IR1",
        "IR2",
        "IR3",
        "IR4",
        "IR5",
        "IR6",
        "IR7",
        "IR8",
        "SEL1"
      ],
      "consumes": [
        "VIEW-STATE",
        "VIEW-COVERAGE",
        "VIEW-IFACE",
        "CTT-PER",
        "CTT-SPEC",
        "CTT-VIEW",
        "CTT-RULES",
        "CTT-ADEQ",
        "IR-LOGIC",
        "IR-HEAP",
        "IR-WP",
        "IR-RULES",
        "IR-REL",
        "IR-VIEW",
        "VIEW-SELECT"
      ],
      "ownedPaths": [
        "docs/planning/views-account.md",
        "tests/views/account/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "account document lists every declaration and theorem of both views with its module, statement, and axiom report",
        "machine check cross-references the document inventory against the compiled view modules and fails on an omitted or stale entry",
        "comparison axes filled with measured module, line, theorem, axiom, corpus, and example counts",
        "known-gaps list matches the coverage and residual-obligation records",
        "selection coherence evidence is cited from the compiled selector"
      ],
      "commit": "views: record the joint accounting and feasibility comparison"
    }
  ]
}
```
