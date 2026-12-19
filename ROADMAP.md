# Roadmap: 0.2.0 — candidate programs and downstream source interface

SeaLean 0.2.0 makes the single-thread C source layer usable by candidate translation units and by an external proof layer. It parameterizes the public source contract over a program, classifies progress and stuck states over reachable admitted entries, adds a named candidate importer, admits field-address lvalues and stores through an extensible struct layout registry, gives typed library calls named transition and black-box assumption contracts with an extensible signature registry, exposes a reusable source-pinned slice reader with a mutation control, accepts inert preprocessed directives, and publishes a stable downstream contract interface with a minimal external example. The release metadata item records the version and release boundary after the dependent items land.

The change stays single-thread and sequential. It adds no concurrency, thread-interleaving, weak-memory, OS, libuv or Lean-runtime semantics; external primitives are stated as named contracts with visible assumptions and trust boundaries. The typing, frontend and documentation surfaces are shared and serialize layout, field, extern and directive edits in that order. P9 also carries the behavior-preserving cases in the WAL program reader required by the new untyped forms and updates the C frontend page for the admitted field forms. P13 also updates the parser and candidate refusal fixtures and documentation that pinned `#pragma`/line directives as lexical refusals and refreshes the coverage page pin. Candidate and slice imports use their own modules over the existing program reader, and the downstream interface consumes the public contract, layout, field, extern, directive, candidate and slice surfaces and lands after its providers.

```json
{
  "version": 2,
  "amendments": [
    {
      "revision": 2,
      "source": "#proposal",
      "reason": "P9's new untyped forms break exhaustive matches in Sealean/Sqlite/Wal/Program.lean and the c-frontend page must record the newly admitted field forms",
      "changes": [
        {
          "item": "P9",
          "field": "ownedPaths",
          "kind": "scope",
          "from": [
            "Sealean/C/Source/Typing.lean",
            "Sealean/C/Frontend/Translate.lean",
            "docs/c-semantics.md",
            "docs/planning/c-coverage.md",
            "tests/frontend"
          ],
          "to": [
            "Sealean/C/Source/Typing.lean",
            "Sealean/C/Frontend/Translate.lean",
            "docs/c-semantics.md",
            "docs/planning/c-coverage.md",
            "tests/frontend",
            "Sealean/Sqlite/Wal/Program.lean",
            "docs/planning/c-frontend.md"
          ]
        }
      ]
    },
    {
      "revision": 3,
      "source": "#proposal",
      "reason": "P13's directive acceptance invalidates existing parser and candidate refusal fixtures and docs, and the coverage page pin must track the edited page",
      "changes": [
        {
          "item": "P13",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "Sealean/C/Frontend/Lexer.lean",
            "Sealean/C/Frontend/Parser.lean",
            "docs/planning/c-coverage.md",
            "tests/frontend"
          ],
          "to": [
            "Sealean/C/Frontend/Lexer.lean",
            "Sealean/C/Frontend/Parser.lean",
            "docs/planning/c-coverage.md",
            "docs/planning/lean-c-parser.md",
            "tests/frontend",
            "tests/parser",
            "tests/candidate/fixtures/parse_refusal.c.i",
            "tests/candidate/CandidateRun.lean",
            "tests/candidate/check.sh",
            "tests/candidate/candidate.contract.md",
            "tests/coverage-c/coverage.contract.md"
          ],
          "basis": "shared-surface"
        }
      ]
    },
    {
      "revision": 4,
      "source": "#proposal",
      "reason": "P4's generalized theorem requires documenting entryCompositionShape_shipped beside sourceHelperRuns_shipped on the json correctness page",
      "changes": [
        {
          "item": "P4",
          "field": "ownedPaths",
          "kind": "scope",
          "from": [
            "Sealean/C/Source/Compose.lean",
            "Sealean/C/Source/Theorem.lean",
            "Sealean/C/Source/Public.lean",
            "docs/c-json-parser.md",
            "tests/public-contract"
          ],
          "to": [
            "Sealean/C/Source/Compose.lean",
            "Sealean/C/Source/Theorem.lean",
            "Sealean/C/Source/Public.lean",
            "docs/c-json-parser.md",
            "docs/json-correctness.md",
            "tests/public-contract"
          ]
        }
      ]
    }
  ],
  "collector": "dag/0.2.0",
  "base": "66002a80460f6010f94344066cd6a5337589dd0c",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "nix develop \"path:$PWD\" -c bash -c 'lake build && bash tests/checks/axioms.sh && bash tools/check_parser_source.sh --gate'",
  "interfaces": [
    {
      "id": "PUBLIC",
      "name": "program-general source contract and summary",
      "owner": "P4",
      "surface": [
        "Sealean/C/Source/Compose.lean",
        "Sealean/C/Source/Theorem.lean"
      ]
    },
    {
      "id": "CANDIDATE",
      "name": "named candidate program importer",
      "owner": "P6",
      "surface": [
        "Sealean/C/Source/Candidate.lean"
      ]
    },
    {
      "id": "LAYOUT",
      "name": "extensible struct layout registry",
      "owner": "P10",
      "surface": [
        "Sealean/C/Source/Typing.lean",
        "Sealean/C/Frontend/Translate.lean"
      ]
    },
    {
      "id": "FIELD",
      "name": "untyped field-address lvalue and field store",
      "owner": "P9",
      "surface": [
        "Sealean/C/Source/Typing.lean",
        "Sealean/C/Frontend/Translate.lean"
      ]
    },
    {
      "id": "EXTERN",
      "name": "extern transition and black-box assumption contract registry",
      "owner": "P11",
      "surface": [
        "Sealean/C/Source/Typing.lean",
        "Sealean/C/Source/Exec.lean"
      ]
    },
    {
      "id": "DIRECTIVES",
      "name": "preprocessed directive and line-marker frontend boundary",
      "owner": "P13",
      "surface": [
        "Sealean/C/Frontend/Lexer.lean",
        "Sealean/C/Frontend/Parser.lean"
      ]
    },
    {
      "id": "SLICE",
      "name": "source-pinned slice reader and mutation control",
      "owner": "P12",
      "surface": [
        "Sealean/C/Source/PinnedSlice.lean"
      ]
    }
  ],
  "settlements": [],
  "items": [
    {
      "id": "P4",
      "title": "Parameterize the public source contract and helper summary over the program",
      "outcome": "SourceSummarySteps, the entry summary theorem, PublicContract and the shipped theorem are stated over an arbitrary Program p, with the shipped JSON parser as a corollary; a candidate program with one changed helper body instantiates the generic summary and reaches PublicContract p without duplicating the composition proof.",
      "dependsOn": [
        "P11"
      ],
      "consumes": [
        "EXTERN"
      ],
      "ownedPaths": [
        "Sealean/C/Source/Compose.lean",
        "Sealean/C/Source/Theorem.lean",
        "Sealean/C/Source/Public.lean",
        "docs/c-json-parser.md",
        "docs/json-correctness.md",
        "tests/public-contract"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "lake build and the shipped source gate green",
        "shipped_json_parse_c_correct kernel-checks with the existing axiom census",
        "kernel-checked candidate PublicContract p instance from SourceHelperRuns p with one altered helper body",
        "no new axioms outside propext, Classical.choice and Quot.sound; no sorryAx"
      ],
      "commit": "source: parameterize the public contract over the program"
    },
    {
      "id": "P5",
      "title": "Classify stuck states and progress over reachable admitted entries",
      "outcome": "Reachability and the admitted-entry predicate are defined over SState; every reachable state of an admitted entry is terminal or has an SStep successor; progress is preserved at call boundaries and returns; the stuck, faulting, returning and diverging classifications have distinct kernel-checked witnesses and are reusable for an arbitrary program.",
      "dependsOn": [
        "P4",
        "P11"
      ],
      "consumes": [
        "PUBLIC",
        "EXTERN"
      ],
      "ownedPaths": [
        "Sealean/C/Source/Progress.lean",
        "tests/progress/"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "lake build and axiom gate green",
        "kernel-checked progress theorem over reachable admitted entries, with call/return preservation",
        "distinct stuck (.ret none at non-void), fault, return and divergence (spin) witnesses",
        "no shippedProgram hard-coding in the classification or theorem; no sorryAx"
      ],
      "commit": "source: classify reachable progress and stuck states"
    },
    {
      "id": "P6",
      "title": "Expose a named candidate program importer without shipped controls",
      "outcome": "A general command/API parses and types an admitted candidate translation unit, emits a named reducible Program definition and a kernel-checked checkProgram verdict without the shipped json_parse prototype or mutation controls, refuses a missing or wrong-signature entry by name, and preserves the shipped sourceProgram command and its gate.",
      "dependsOn": [
        "P10"
      ],
      "consumes": [
        "LAYOUT"
      ],
      "ownedPaths": [
        "Sealean/C/Source/Candidate.lean",
        "tests/candidate/",
        "docs/candidate-importer.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "tests/candidate/check.sh: two named candidates import in one environment without name collision",
        "a candidate editing the formerly pinned line imports and passes checkProgram",
        "missing entry and wrong-signature fixtures fail with named reasons",
        "shipped sourceProgram gate and negative tests remain green"
      ],
      "commit": "source: add the named candidate program importer"
    },
    {
      "id": "P10",
      "title": "Make the struct layout registry extensible for pinned source units",
      "outcome": "The source typing, checking, inference, frontend struct-tag and offsetof paths consult a supplied layout registry with the shipped registry as default; layoutOK rejects inconsistent entries; a supplied sync_sem_t layout lets a field-accessing slice typecheck without editing Sealean's shipped layout table.",
      "dependsOn": [],
      "ownedPaths": [
        "Sealean/C/Source/Typing.lean",
        "Sealean/C/Frontend/Translate.lean",
        "docs/c-semantics.md",
        "tests/layout/"
      ],
      "overlap": "serialize",
      "order": 10,
      "overlapNote": "Typing.lean, Translate.lean and docs/c-semantics.md are shared with P9 and P11; the registry interface lands first so the field and extern edits build on it, and splitting the typing rules from the registry is a larger refactor outside this item.",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "lake build and axiom gate green",
        "two independent layout registries coexist; shipped registry and its theorems remain green",
        "layoutOK rejects out-of-bounds, misaligned and non-multiple layouts; sync_sem_t layout is accepted",
        "a pinned slice using sem->limbs[i] and sem->len checks with a supplied sync_sem_t registry; wrong offset/size is refused by name",
        "no sorryAx and only the allowed axioms"
      ],
      "commit": "source: make the struct layout registry extensible"
    },
    {
      "id": "P9",
      "title": "Admit field-address lvalues and field stores in the C source layer",
      "outcome": "UExpr and ULValue accept a field-address form and field-lvalue lowering for base->f stores; the frontend accepts &base->f and field stores when the field resolves through the layout registry; emitted terms pass checkProgram and the typing soundness theorems; a pinned field-store slice elaborates with a mutation control and an unknown-field refusal is named.",
      "dependsOn": [
        "P10"
      ],
      "consumes": [
        "LAYOUT"
      ],
      "ownedPaths": [
        "Sealean/C/Source/Typing.lean",
        "Sealean/C/Frontend/Translate.lean",
        "docs/c-semantics.md",
        "docs/planning/c-coverage.md",
        "tests/frontend",
        "Sealean/Sqlite/Wal/Program.lean",
        "docs/planning/c-frontend.md"
      ],
      "overlap": "serialize",
      "order": 20,
      "overlapNote": "Typing.lean, Translate.lean and docs/c-semantics.md are shared with P10/P11, docs/planning/c-coverage.md and tests/frontend/ with P13; P9 consumes the P10 layout registry and lands first among the field and directive edits.",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "lake build and axiom gate green",
        "field store and &base->f positive fixtures pass; unknown-field refusal names the field or registry entry",
        "pinned field-store slice with sync_sem_t layout elaborates and its mutation control changes the emitted term",
        "existing source units keep their theorems and axioms; no sorryAx"
      ],
      "commit": "source: admit field-address lvalues and field stores"
    },
    {
      "id": "P11",
      "title": "Concrete C source semantics: named transition and black-box assumption contracts for typed library calls",
      "outcome": "Typed library calls resolve through an extensible contract registry with modeled transitions for allocation/release and memcpy and opaque assumption contracts carrying argument/result types, pre/post, footprint/ownership/failure effects and trust labels; a downstream can register a new opaque primitive name, signature and contract without editing Sealean; a typed call with no contract fails loudly by symbol name.",
      "dependsOn": [],
      "ownedPaths": [
        "Sealean/C/Source/Typing.lean",
        "Sealean/C/Source/Exec.lean",
        "Sealean/C/Source/ExternSig.lean",
        "Sealean/C/Source/ExternStep.lean",
        "Sealean/C/Source/ExternContract.lean",
        "docs/c-semantics.md",
        "tests/extern/"
      ],
      "overlap": "serialize",
      "order": 30,
      "overlapNote": "Typing.lean and docs/c-semantics.md are shared with P10/P9; the extern registry lands after those edits; Exec, ExternSig, ExternStep and the new contract module are this item's alone.",
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "lake build and axiom gate green",
        "modeled malloc/calloc/free/realloc and memcpy transitions satisfy their stated postconditions/footprints",
        "opaque assumption contract is usable by a caller without claiming Sealean implements it",
        "downstream registration of an opaque primitive succeeds without editing Sealean source; unregistered/mismatched call fails by name",
        "negative fixture covers missing/mismatched contract; no sorryAx"
      ],
      "commit": "source: add extern transition and assumption contracts"
    },
    {
      "id": "P13",
      "title": "Accept preprocessed #pragma and line directives in the C frontend",
      "outcome": "The lexer/parser accepts inert preprocessed #pragma and line markers, preserves line provenance where practical, refuses unknown or semantically significant directives with spelling and location, and keeps all existing frontend fixtures and differential tests green without adding macro expansion or conditional compilation.",
      "dependsOn": [
        "P9"
      ],
      "consumes": [
        "FIELD",
        "LAYOUT"
      ],
      "ownedPaths": [
        "Sealean/C/Frontend/Lexer.lean",
        "Sealean/C/Frontend/Parser.lean",
        "docs/planning/c-coverage.md",
        "docs/planning/lean-c-parser.md",
        "tests/frontend",
        "tests/parser",
        "tests/candidate/fixtures/parse_refusal.c.i",
        "tests/candidate/CandidateRun.lean",
        "tests/candidate/check.sh",
        "tests/candidate/candidate.contract.md",
        "tests/coverage-c/coverage.contract.md"
      ],
      "overlap": "serialize",
      "order": 40,
      "overlapNote": "docs/planning/c-coverage.md and tests/frontend/ were shared with P9; the directive boundary edit lands after those field fixtures. P13 also owns the parser/candidate refusal fixtures and docs that pinned directives as refusals, plus the coverage page pin; the lexer/parser files are this item's alone.",
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "tests/frontend/check.sh (all groups) green",
        "positive preprocessed fixture with #pragma and line markers reaches its next admitted/refused construct",
        "unknown directive refused with spelling and location; negative fixture covers it",
        "no macro expansion or conditional compilation claimed"
      ],
      "commit": "source: accept preprocessed pragma and line directives"
    },
    {
      "id": "P12",
      "title": "Expose a reusable source-pinned slice reader and mutation-control API",
      "outcome": "A reusable source-pinned slice command/API reads a pinned projection with explicit prelude/type/macro/layout inputs, parses/translates through the existing frontend, emits a named Program and kernel checkProgram verdict, requires a one-line mutation control that changes the term, and is demonstrated on one existing pinned unit without losing its source-map and mutation guarantees.",
      "dependsOn": [
        "P6",
        "P10",
        "P13"
      ],
      "consumes": [
        "CANDIDATE",
        "LAYOUT",
        "DIRECTIVES"
      ],
      "ownedPaths": [
        "Sealean/C/Source/PinnedSlice.lean",
        "tools/source_pin_common.sh",
        "tests/source-slice/",
        "docs/pinned-slice.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "two independent functions import under distinct program names",
        "missing function/type/macro/layout refuses with a named reason; changed source line changes the term",
        "one existing pinned unit is expressed through the reusable API with source-map and mutation checks",
        "shipped sourceProgram tests/axioms remain green; docs state the reader trust boundary"
      ],
      "commit": "source: add the reusable source-pinned slice reader"
    },
    {
      "id": "P14",
      "title": "Expose a stable downstream contract interface for external proof layers",
      "outcome": "A documented downstream contract interface lets a minimal external Lean library supply layouts/prelude, declare an opaque primitive contract, import a small admitted body and consume and compose its SeaLean single-thread theorem with named assumptions and trust-boundary metadata, without editing SeaLean source; SeaLean adds no concurrency semantics.",
      "dependsOn": [
        "P4",
        "P6",
        "P9",
        "P10",
        "P11",
        "P12"
      ],
      "consumes": [
        "PUBLIC",
        "CANDIDATE",
        "FIELD",
        "LAYOUT",
        "EXTERN",
        "DIRECTIVES",
        "SLICE"
      ],
      "ownedPaths": [
        "Sealean/External.lean",
        "Sealean/External/",
        "tests/external/",
        "README.md",
        "docs/contract-interface.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "minimal external Lean fixture depends on Sealean, declares an opaque contract and layout/prelude inputs, imports a small body and consumes its single-thread theorem without editing Sealean source",
        "modeled transitions and opaque assumptions are distinguishable; assumptions remain visible in the result",
        "lake build, axiom gate and shipped units remain green; no concurrency, thread, weak-memory or runtime dependency added",
        "README and docs/contract-interface.md document stable API and non-claims"
      ],
      "commit": "source: expose the downstream contract interface"
    },
    {
      "id": "REL",
      "title": "Prepare Sealean 0.2.0 release metadata",
      "outcome": "lakefile.toml declares version 0.2.0 and docs/releases/0.2.0.md records the release's included items, theorem/axiom boundaries and gate status; the collector is ready to tag v0.2.0 after merge.",
      "dependsOn": [
        "P4",
        "P5",
        "P6",
        "P9",
        "P10",
        "P11",
        "P12",
        "P13",
        "P14"
      ],
      "ownedPaths": [
        "lakefile.toml",
        "docs/releases/0.2.0.md"
      ],
      "profile": "Focused",
      "workflow": "build-first",
      "evidence": [
        "lakefile.toml version is 0.2.0",
        "docs/releases/0.2.0.md names included items, axioms/trust boundaries and gate result",
        "full gate green on the release candidate"
      ],
      "commit": "release: prepare Sealean 0.2.0 metadata"
    }
  ]
}
```
