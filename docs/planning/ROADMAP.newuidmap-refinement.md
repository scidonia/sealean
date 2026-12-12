# newuidmap C-to-model refinement

The model-level newuidmap theory ([ROADMAP.newuidmap.md](ROADMAP.newuidmap.md),
record [../newuidmap.md](../newuidmap.md)) is extended to a refinement of the
pinned C source: for every admitted input, the pinned shadow-utils source
(`038dee1d`) executed under SeaLean's C semantics yields the theory's observable
at the model's `write_full` Step. The scope decision is recorded in
[ROADMAP.md](ROADMAP.md).

## Technique

- **Frontend.** Real C is admitted through Clang used as a trusted parser. The
  preprocessed units' Clang AST is imported into SeaLean's C syntax; the
  typing, execution and kernel remain SeaLean's. The hand parser stays for the
  existing fragment tests and is not the whole-program path.
- **Object model.** Borrow Cerberus's LP64 ABI/object-model design: unions,
  bitfields, `typedef`s, attributes, `typeof`, pointer provenance, alignment,
  and the one-past conventions the program uses.
- **libc and syscalls.** A trusted contract layer with pre/post and effects for
  the calls the link closure makes: the fd/file state (`open`, `read`, `write`,
  `fstat`, `close`), `errno`, `getpwuid_r`/`getgrnam_r`, `getopt`, the
  allocation family, `snprintf`/`sscanf`, and the string helpers. The style is
  the Cerberus/RefinedC/CN contract layer; the contracts are enumerated and
  trusted, not proved.
- **Profile.** The declared configuration in
  [newuidmap-source-pin.md](newuidmap-source-pin.md) is realised as a configured
  build so `config.h` and the actual link map exist. The optional features
  (SELinux, audit, TCB, PAM, NLS) stay off; SUBIDS, SHADOWGRP and SYSLOG stay on;
  the compiler branches use `typeof` and `[[gnu::malloc]]`.
- **Evidence.** The refinement is quantified over all admitted inputs. The
  existing 41/23-row differential corpus is regression fixtures; it is not the
  evidence.

## Wavefronts

- **A (admission, R0-R4):** study, importer, ABI/objects, extern contracts, and
  the whole-program admission. R2, R3 and R1 start after R0; R4 joins them.
- **B (refinement, R5-R7):** per-unit refinements, the pilot flow, and the
  environment layer; each depends on the previous.
- **C (record, R8):** the final record and boundary revision.

## Acceptance for this DAG

The DAG is complete when the record states, and the tree exhibits, a
kernel-checked all-input refinement `newuidmap` source → theory up to the model's
`write_full` Step, with the trusted contracts, assumptions and exclusions
enumerated; the whole link closure admitted or its unsupported list explicit and
scoped; and the corpus demoted to fixtures. Compiler, binary, ABI, linker,
machine-code and kernel-application correspondence remain excluded.

```json
{
  "version": 2,
  "collector": "dag/newuidmap-refinement",
  "base": "bea3e69",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "~/.elan/bin/lake build && bash tests/checks/axioms.sh && bash tools/check_parser_source.sh --gate",
  "interfaces": [],
  "items": [
    {
      "id": "R0",
      "title": "Whole-program admission study",
      "outcome": "The pinned link closure is built under the declared profile; the Clang AST construct and call inventory and the SeaLean syntax/typing/execution gap list cover the whole `newuidmap` link (newuidmap.c plus libshadow), with the importer architecture, the extern-call inventory, and an explicit unsupported or off-profile list; the R4 admission target is fixed.",
      "dependsOn": [],
      "ownedPaths": [
        "docs/planning/newuidmap-refinement-admission.md",
        "c/newuidmap"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the configured build and config.h from the declared profile",
        "the actual newuidmap link map (units and libraries)",
        "the Clang AST construct and libc/syscall call inventory",
        "the SeaLean parser/typing/execution gap list",
        "the importer architecture decision and the unsupported/off-profile list"
      ],
      "commit": "refinement: study whole-program C admission"
    },
    {
      "id": "R1",
      "title": "Clang AST importer",
      "outcome": "The preprocessed units' Clang AST maps into SeaLean's C syntax for the whole link closure, with the mapping conventions (implicit conversions, array/function decay, attributes, typedefs, initializers) documented and a fixture corpus that round-trips.",
      "dependsOn": ["R0"],
      "ownedPaths": [
        "Sealean/C/Frontend",
        "tests/frontend/clang-import",
        "docs/planning/newuidmap-refinement-importer.md"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the imported AST for the pinned units",
        "the round-trip fixtures",
        "the convention inventory",
        "the unsupported Clang node list"
      ],
      "commit": "refinement: import the Clang AST"
    },
    {
      "id": "R2",
      "title": "Program ABI and object model",
      "outcome": "The real program's types and layout are supported by the source typing and execution: unions, bitfields, typedefs, GNU attributes, `typeof`, pointer provenance, alignment and the one-past conventions; the LP64 layout is pinned.",
      "dependsOn": ["R0"],
      "ownedPaths": [
        "Sealean/C/Source",
        "Sealean/Core",
        "tests/frontend/abi",
        "docs/planning/newuidmap-refinement-abi.md"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the layout and object-model laws",
        "positive and negative checks for the admission of each construct",
        "the existing gates still green"
      ],
      "commit": "refinement: model the program ABI and objects"
    },
    {
      "id": "R3",
      "title": "libc and syscall contracts",
      "outcome": "The link closure's libc and syscall calls are admitted through a contract layer with pre/post and effects: the fd/file state, errno, the passwd/group lookups, getopt, the allocation family, and the string/format helpers; every call used by the admission target has a named contract.",
      "dependsOn": ["R0"],
      "ownedPaths": [
        "Sealean/Semantics",
        "tests/newuidmap/refinement/extern",
        "docs/planning/newuidmap-refinement-extern.md"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the invocation inventory",
        "each contract's pre/post and effect",
        "the fail-stop and error observations",
        "the trusted list named in the record"
      ],
      "commit": "refinement: contract the libc and syscall interface"
    },
    {
      "id": "R4",
      "title": "Whole-program admission",
      "outcome": "The whole link closure parses through the importer, types and executes under SeaLean with the unsupported list empty or explicitly scoped, and the admission gate reproduces the pinned closure deterministically.",
      "dependsOn": ["R1", "R2", "R3"],
      "ownedPaths": [
        "Sealean/C/Source",
        "tests/newuidmap/refinement",
        "docs/planning/newuidmap-refinement-admission.md"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the whole link closure admitted",
        "the admission gate command and its deterministic output",
        "the unsupported/off-profile list",
        "the machine-checked observation that no admitted unit is missing"
      ],
      "commit": "refinement: admit the whole program"
    },
    {
      "id": "R5",
      "title": "Per-unit refinements",
      "outcome": "The C functions for conversion, authorization, serialization and the write request refine the theory's definitions for all admitted inputs: the accepted rows, the `Covers` decision, the bytes and the write_full boundary.",
      "dependsOn": ["R4"],
      "ownedPaths": [
        "Sealean/Newuidmap/Refinement.lean",
        "tests/newuidmap/refinement/units",
        "docs/planning/newuidmap-refinement-units.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "kernel receipt",
        "the all-input refinement theorems",
        "the compatibility of the statements with the model-level record",
        "the failure and rejection cases"
      ],
      "commit": "refinement: prove the per-unit refinements"
    },
    {
      "id": "R6",
      "title": "Pilot flow refinement",
      "outcome": "The actual `newuidmap` flow refines `pilot_compose` for all admitted inputs, from argv and the snapshot through the verifier and serializer to the model's `write_full` Step, including the rejection and allocation-failure paths.",
      "dependsOn": ["R5"],
      "ownedPaths": [
        "Sealean/Newuidmap/RefinementPilot.lean",
        "tests/newuidmap/refinement/pilot",
        "docs/planning/newuidmap-refinement-pilot.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "kernel receipt",
        "the all-input pilot refinement",
        "the three witnesses refined",
        "the boundary statement"
      ],
      "commit": "refinement: refine the pilot flow"
    },
    {
      "id": "R7",
      "title": "Environment refinement",
      "outcome": "The `/etc/subuid` parse and owner resolution refine the theory for all admitted inputs; the numeric-login-name two-sided gap is closed or narrowed by an explicitly proved statement.",
      "dependsOn": ["R6"],
      "ownedPaths": [
        "Sealean/Newuidmap/RefinementEnv.lean",
        "tests/newuidmap/refinement/env",
        "docs/planning/newuidmap-refinement-env.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "kernel receipt",
        "the all-input environment refinement",
        "the numeric-name disposition",
        "the assumption inventory"
      ],
      "commit": "refinement: refine the environment layer"
    },
    {
      "id": "R8",
      "title": "Refinement record and boundary",
      "outcome": "The record states the refinement theorem and its axioms, the admission gate reproduction, the trusted contracts and assumptions, the corpus demoted to fixtures, and the revised exclusions; the README/AGENTS/ROADMAP carry the programme.",
      "dependsOn": ["R0", "R1", "R2", "R3", "R4", "R5", "R6", "R7"],
      "ownedPaths": [
        "docs/newuidmap.md",
        "README.md",
        "AGENTS.md",
        "docs/planning/ROADMAP.md"
      ],
      "profile": "Focused",
      "workflow": "build-first",
      "evidence": [
        "the refinement theorem and axioms",
        "the admission gate reproduction",
        "the trusted-contract and exclusion list",
        "the corpus-as-fixtures statement"
      ],
      "commit": "refinement: record the refinement and boundary"
    }
  ]
}
```
