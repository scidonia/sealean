# newuidmap C-semantics bridge

The delivered refinement ([ROADMAP.newuidmap-refinement.md](ROADMAP.newuidmap-refinement.md),
record [../newuidmap.md](../newuidmap.md)) states the all-input theorem at a
trusted-transcription boundary: the agreement between each Lean transcription and
its admitted typed IR body is a named premise. This programme replaces that
premise with proofs over the toolkit's C operational semantics, so the source-level
reading holds by theorem rather than by premise. The scope decision is recorded
in [ROADMAP.md](ROADMAP.md).

## Reference semantics

- **C side.** The toolkit's C execution: the `Sealean.C.Source` typed terms and
  executor, and the relational `Sealean.Semantics` execution (`Eval`, `Step`,
  `Run`). S0 fixes and records which reference semantics the bridges use and how
  the admission's separate IR/executor relates to it (unified, or proved a
  refinement).
- **Admitted program.** The whole link closure admitted by R4 (18 units), in the
  toolkit's term form; S1 establishes its execution on the reference semantics.
- **Observable.** The same boundary as the refinement: the accepted rows, the
  `Covers` decision, the request bytes, the `write_full` `Step`, the flow
  decision.
- **Trusted.** The extern contracts enumerated in the record, the semantics' own
  machine model, and Clang as a trusted parser.
- **Excluded, unchanged.** Compiler, binary, ABI, linker and machine-code
  correspondence; kernel application; the NSS plugin; live and `commonio` store
  equality; the numeric-login-name grant/refusal correspondence (bounded by the
  proved two-sided counterexample).

## Technique

A bridge is a theorem of the form: for every admitted input, the reference
semantics' execution of the unit's program, under the extern contracts, has the
same observable as the transcription (or the theory's function). The proof is a
forward simulation over the semantics' execution: per admitted construct, per
extern call, per loop. Once the bridges hold, the per-unit and flow refinements
compose with them; a retained transcription becomes a proof device proved equal
to the semantics at the observable, and the census becomes a regression check
rather than soundness evidence.

## Wavefronts

- **A (S0):** reference semantics, bridge interface and observable, and the
  conversion function as the pilot bridge.
- **B (S1):** the C-semantics execution of the whole admitted closure.
- **C (S2-S5):** authorization, serialization, write request and environment
  bridges, in parallel after S1.
- **D (S6):** the pilot flow bridge, after the per-unit bridges.
- **E (S7):** the record and boundary revision.

## Acceptance for this DAG

The DAG is complete when the record states, and the tree exhibits, kernel-checked
all-input bridge theorems for every admitted function and for the flow, so the
refinement `newuidmap` source → theory up to the model's `write_full` Step is
stated over the toolkit's C semantics with the transcription premise removed (or
demoted to a proved lemma); the whole closure executes on that semantics or its
unsupported list is explicit and scoped; the trusted contracts and assumptions
are enumerated; and the corpus remains regression fixtures.

```json
{
  "version": 2,
  "collector": "dag/newuidmap-semantics",
  "base": "60ae5cb",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "~/.elan/bin/lake build && bash tests/checks/axioms.sh && bash tools/check_parser_source.sh --gate",
  "interfaces": [],
  "items": [
    {
      "id": "S0",
      "title": "Reference semantics, bridge interface and the conversion pilot",
      "outcome": "The C-side reference semantics is fixed and recorded (the toolkit's C source execution and its relation to the relational semantics); the bridge interface and observable are stated; the conversion function's bridge over that execution is proved and receipted, or the exact semantics gap blocking it is measured, scoped and recorded. The admission executor's role (unify, or prove a refinement) is decided.",
      "dependsOn": [],
      "ownedPaths": [
        "Sealean/Newuidmap/Bridge",
        "tests/newuidmap/bridge/conversion",
        "docs/planning/newuidmap-semantics.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the reference-semantics decision",
        "the conversion bridge theorem over the C semantics",
        "kernel receipt",
        "the measured semantics gap (if any)"
      ],
      "commit": "semantics: bridge the conversion to the C semantics"
    },
    {
      "id": "S1",
      "title": "C-semantics execution of the admitted closure",
      "outcome": "The toolkit's C semantics executes the whole admitted link closure (18 units): the frontend typing and translation and the semantics cover the admitted constructs, or the admission executor is proved a refinement of the semantics; the admission IR is retired, unified or proved equivalent; the execution gate reproduces deterministically; the unsupported list is empty or explicitly scoped.",
      "dependsOn": [
        "S0"
      ],
      "ownedPaths": [
        "Sealean/C/Source",
        "Sealean/C/Frontend",
        "Sealean/Semantics",
        "tests/frontend/semantics-coverage",
        "docs/planning/newuidmap-semantics-coverage.md"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the whole-closure execution on the C semantics",
        "the admission decision and its evidence",
        "the deterministic execution gate",
        "the unsupported or off-profile list"
      ],
      "commit": "semantics: execute the admitted closure on the C semantics"
    },
    {
      "id": "S2",
      "title": "Authorization bridge",
      "outcome": "The C semantics' execution of the authorization functions (`have_sub_uids`, `have_range`, `verify_range`) has the same observable as the transcription and the `Covers`/`Verify` decision for all admitted inputs under the backend-agreement interface (`BackendAgrees` + `Verifier.sound`), including the rejection cases; the raw executor's former frame fault was repaired by D1's cursor-aligned layout and D2a's tentative-global allocation, while the raw all-input executor decision theorem remains open; kernel receipt.",
      "dependsOn": [
        "S1"
      ],
      "ownedPaths": [
        "Sealean/Newuidmap/Bridge/Authorization.lean",
        "tests/newuidmap/bridge/authorization",
        "docs/planning/newuidmap-semantics-authorization.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "kernel receipt",
        "the interface-conditioned all-input authorization bridge, with the repaired frame-fault history and obstruction facts",
        "the rejection cases"
      ],
      "commit": "semantics: bridge the authorization to the C semantics"
    },
    {
      "id": "S3",
      "title": "Serialization bridge",
      "outcome": "The C semantics' execution of the formatting loop has the same observable as the transcription and the request bytes for all admitted ranges and digit counts under the conditional transfer (`sourceRequestBytes_of_executor` with `hval`/`hpayload`/`hagree`); the unconditional loop bridge awaits the source transition, the frozen row and the committed body (execution successor); the length arithmetic matches; kernel receipt.",
      "dependsOn": [
        "S1"
      ],
      "ownedPaths": [
        "Sealean/Newuidmap/Bridge/Serialization.lean",
        "tests/newuidmap/bridge/serialization",
        "docs/planning/newuidmap-semantics-serialization.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "kernel receipt",
        "the conditional serialization transfer and its measured loop-bridge gap"
      ],
      "commit": "semantics: bridge the serialization to the C semantics"
    },
    {
      "id": "S4",
      "title": "Write-request bridge",
      "outcome": "The C semantics' execution of `write_full` has the same observable as the transcription and the model's write-full boundary at the composition boundary for all admitted inputs, including the write error and the allocation-failure path; the whole-body C execution is the measured G1-G3 gap (execution successor); kernel receipt.",
      "dependsOn": [
        "S1"
      ],
      "ownedPaths": [
        "Sealean/Newuidmap/Bridge/Write.lean",
        "tests/newuidmap/bridge/write",
        "docs/planning/newuidmap-semantics-write.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "kernel receipt",
        "the composition at the write boundary and the measured G1-G3 gap",
        "the failure paths"
      ],
      "commit": "semantics: bridge the write request to the C semantics"
    },
    {
      "id": "S5",
      "title": "Environment bridge",
      "outcome": "The C semantics' execution of the `/etc/subuid` parse, load and owner resolution has the same observable as the transcription and the environment layer for all admitted inputs, under S1's `ExecutorRefines`, the environment-observable interface (`EnvObs`: the loaded rows, the owner resolution and the covering decision) and the named heap agreement; the numeric-login-name disposition is restated consistently with the proved two-sided counterexample; kernel receipt.",
      "dependsOn": [
        "S1"
      ],
      "ownedPaths": [
        "Sealean/Newuidmap/Bridge/Environment.lean",
        "tests/newuidmap/bridge/environment",
        "docs/planning/newuidmap-semantics-environment.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "kernel receipt",
        "the all-input environment bridge, conditioned on the environment-observable interface and the named heap agreement",
        "the numeric-name disposition"
      ],
      "commit": "semantics: bridge the environment to the C semantics"
    },
    {
      "id": "S6",
      "title": "Pilot flow bridge",
      "outcome": "The C semantics' execution of the actual `newuidmap` flow (argv and the snapshot through the verifier and serializer to the model's `write_full` `Step`) has the same observable as `pilot_compose` at the composition boundary, including rejection and allocation failure; a single raw all-input execution of `main` is measured as obstructed (S0's parse gap, S2's former frame fault (repaired by D1/D2a; raw all-input decision open), S3's conditional transfer, S4's G1-G3) and recorded for the execution successor; kernel receipt.",
      "dependsOn": [
        "S2",
        "S3",
        "S4"
      ],
      "ownedPaths": [
        "Sealean/Newuidmap/Bridge/Pilot.lean",
        "tests/newuidmap/bridge/pilot",
        "docs/planning/newuidmap-semantics-pilot.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "kernel receipt",
        "the flow composition and the measured obstruction",
        "the failure and rejection paths"
      ],
      "commit": "semantics: bridge the pilot flow to the C semantics"
    },
    {
      "id": "S7",
      "title": "Record and boundary revision",
      "outcome": "The record states the refinement over the toolkit's C semantics with the transcription premise removed or demoted to a proved lemma, the bridge theorems and their axioms, the whole-closure execution and its gate, the trusted contracts, the corpus as fixtures and the revised exclusions; README, AGENTS and ROADMAP carry the programme.",
      "dependsOn": [
        "S0",
        "S1",
        "S2",
        "S3",
        "S4",
        "S5",
        "S6"
      ],
      "ownedPaths": [
        "docs/newuidmap.md",
        "README.md",
        "AGENTS.md",
        "docs/planning/ROADMAP.md"
      ],
      "profile": "Focused",
      "workflow": "build-first",
      "evidence": [
        "the bridge theorems and axioms",
        "the whole-closure execution reproduction",
        "the trusted-contract and exclusion lists",
        "the corpus-as-fixtures statement"
      ],
      "commit": "semantics: record the C-semantics refinement"
    }
  ]
}
```
