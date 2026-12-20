# Roadmap: 0.3.0 — core SeaLean boundary and build split

SeaLean 0.3.0 extracts the single-thread core from the shipped JSON proof and
the independent verification pilots, then gives Lake separate build targets for
the core, the parser/JSON proof layer, independent pilots, worked examples and
executable checks.

The core target is the downstream contract boundary: the single-thread C source
semantics, typing and checking, pinned-slice/candidate import, extern contracts
and `Sealean.External`. It must not pull in the shipped JSON parser proof or the
independent Newuidmap, SQLite and Pillow projects.

The 0.2.0 tree has 133 modules, and `Sealean.External` reached 57 of them only
because `C.Source.Theorem` mixed generic source-run definitions with JSON
specific definitions and imported `Json.CBoundary`. CORE separates the generic
source-run definitions into `Sealean.C.Source.SourceRun`; the downstream
closure is then 29 modules without `Sealean.Json` or the parser/grammar modules
under `Sealean.Examples`. The parser/grammar modules stay at their current
paths in 0.3.0; they belong to the parser/JSON target rather than the core
target.

`Sealean.Contracts.Safety` also imports `Sealean.Pillow.Jpeg.Contract` for the
Pillow scanline instance; that instance moves to the Pillow project so the
generic contract layer does not depend on a pilot. PILOT updates
`docs/safety.md` and `docs/c-semantics.md` where the moved attribution and
renamed symbols are recorded.

SPLIT owns the build-route contract fixture under `tests/build/` for the
documented `SealeanCore` and `SealeanAll` commands.

The LeanIn #277 readiness findings extend the downstream sequential-helper
route in this release. EXTC adds a C-text route for declared opaque externs and
consumes registry-aware source semantics through `Sealean.External`.
CONTRACT exposes a postcondition-bearing sequential contract with public
source-run and determinism lemmas. PARTIAL supports sound partial and
non-returning extern contracts for panic/abort paths. SUBSET extends the
admitted C subset for representative explicit-layout helpers and documents
mechanical normalization for excluded structural forms. ABI adds a
compiler-checked layout conformance harness for `LayoutRegistry` tables.
These items remain single-thread; they add no concurrency, weak-memory,
libuv, OS or Lean-runtime semantics.

No theorem statements or runtime behavior change. The release metadata item
records version 0.3.0 and the new core/full build commands after the split.

```json
{
  "version": 2,
  "amendments": [
    {
      "revision": 2,
      "source": "#proposal",
      "reason": "Moving the Pillow scanline safety instance makes docs/safety.md and docs/c-semantics.md inaccurate; PILOT needs the two reader-facing pages for minimal attribution and renamed-symbol updates",
      "changes": [
        {
          "item": "PILOT",
          "field": "ownedPaths",
          "kind": "scope",
          "from": [
            "Sealean/Contracts/Safety.lean",
            "Sealean/Pillow/Jpeg/Safety.lean",
            "Sealean/Checks.lean",
            "docs/planning/pillow-source-pin.md"
          ],
          "to": [
            "Sealean/Contracts/Safety.lean",
            "Sealean/Pillow/Jpeg/Safety.lean",
            "Sealean/Checks.lean",
            "docs/planning/pillow-source-pin.md",
            "docs/safety.md",
            "docs/c-semantics.md"
          ]
        }
      ]
    },
    {
      "revision": 3,
      "source": "#proposal",
      "reason": "SPLIT review E1 requires advertised-route contracts for the documented SealeanCore and SealeanAll builds; SPLIT needs tests/build/targets.contract.md and tests/build/check.sh",
      "changes": [
        {
          "item": "SPLIT",
          "field": "ownedPaths",
          "kind": "scope",
          "from": [
            "lakefile.toml",
            "AGENTS.md",
            "README.md",
            "tests/checks/axioms.sh",
            "tools/check_parser_source.sh"
          ],
          "to": [
            "lakefile.toml",
            "AGENTS.md",
            "README.md",
            "tests/checks/axioms.sh",
            "tools/check_parser_source.sh",
            "tests/build/targets.contract.md",
            "tests/build/check.sh"
          ]
        }
      ]
    },
    {
      "revision": 4,
      "source": "#steering",
      "reason": "SUBSET needs null-pointer execution cast, the unowned newuidmap grammar consumer/test rows for return-call and void fall-off, and companion docs to meet its outcome",
      "changes": [
        {
          "item": "SUBSET",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "Sealean/C/Frontend/Cabs.lean",
            "Sealean/C/Frontend/Lexer.lean",
            "Sealean/C/Frontend/Parser.lean",
            "Sealean/C/Frontend/Translate.lean",
            "Sealean/C/Source/Typing.lean",
            "tests/frontend",
            "tests/parser",
            "tests/candidate",
            "tests/coverage-c",
            "docs/planning/c-frontend.md",
            "docs/planning/c-coverage.md",
            "docs/c-work.md"
          ],
          "to": [
            "Sealean/C/Frontend/Cabs.lean",
            "Sealean/C/Frontend/Lexer.lean",
            "Sealean/C/Frontend/Parser.lean",
            "Sealean/C/Frontend/Translate.lean",
            "Sealean/C/Source/Typing.lean",
            "tests/frontend",
            "tests/parser",
            "tests/candidate",
            "tests/coverage-c",
            "docs/planning/c-frontend.md",
            "docs/planning/c-coverage.md",
            "docs/c-work.md",
            "Sealean/C/Source/Exec.lean",
            "docs/c-semantics.md",
            "tests/newuidmap/grammar/GrammarRun.lean",
            "tests/newuidmap/grammar/refusal/manifest.tsv",
            "tests/newuidmap/grammar/refusal/call-in-return.c.i",
            "docs/planning/newuidmap-grammar.md",
            "docs/planning/newuidmap-refinement-importer.md"
          ],
          "basis": "shared-surface"
        }
      ]
    }
  ],
  "collector": "dag/0.3.0",
  "base": "4a202c43481a7cae135a27a085847924861aec5b",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "nix develop \"path:$PWD\" -c bash -c 'for t in SealeanCore SealeanParserJson SealeanNewuidmap SealeanSqlite SealeanPillow SealeanExamples SealeanChecks; do echo \"=== build $t ===\"; lake build \"$t\" || exit 1; done; echo \"=== axioms ===\"; bash tests/checks/axioms.sh && echo \"=== parser gate ===\"; bash tools/check_parser_source.sh --gate'",
  "interfaces": [
    {
      "id": "RUN",
      "name": "JSON-free source-run contract",
      "owner": "CORE",
      "surface": [
        "Sealean/C/Source/SourceRun.lean"
      ]
    }
  ],
  "settlements": [],
  "items": [
    {
      "id": "CORE",
      "title": "Extract the JSON-free source-run contract from the shipped JSON theorem module",
      "outcome": "SourceResult, CReturns and AllMaximalSourceRunsReturn are defined in a JSON-free Sealean.C.Source.SourceRun module; Sealean.C.Source.Theorem imports it and retains only JSON-specific definitions; Sealean.External.Compose imports the generic module; building Sealean.External no longer compiles Sealean.Json or parser/grammar modules under Sealean.Examples; existing theorem names and statements are unchanged.",
      "dependsOn": [],
      "ownedPaths": [
        "Sealean/C/Source/SourceRun.lean",
        "Sealean/C/Source/Theorem.lean",
        "Sealean/External/Compose.lean",
        "docs/contract-interface.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "targeted build of Sealean.C.Source.SourceRun, Sealean.C.Source.Theorem and Sealean.External succeeds",
        "import-closure check over Sealean.External excludes Sealean.Json and Sealean.Examples",
        "tests/external/check.sh and tests/public-contract/check.sh targeted checks remain green",
        "no theorem statement or compiled declaration changes"
      ],
      "commit": "source: separate source-run contract from shipped JSON theorem"
    },
    {
      "id": "PILOT",
      "title": "Remove the Pillow dependency from generic contract safety",
      "outcome": "Sealean.Contracts.Safety no longer imports Sealean.Pillow.Jpeg.Contract; the Pillow scanline safety instance lives in the Pillow project; Sealean.Checks imports the moved module for its axiom reports; generic safety laws and existing theorem statements are unchanged.",
      "dependsOn": [],
      "ownedPaths": [
        "Sealean/Contracts/Safety.lean",
        "Sealean/Pillow/Jpeg/Safety.lean",
        "Sealean/Checks.lean",
        "docs/planning/pillow-source-pin.md",
        "docs/safety.md",
        "docs/c-semantics.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "targeted build of Sealean.Contracts.Safety, Sealean.Pillow.Jpeg.Safety and Sealean.Checks succeeds",
        "import-closure check over Sealean.Contracts.Safety excludes Sealean.Pillow",
        "the Pillow scanline axiom reports still appear in tests/checks/axioms.sh output",
        "no theorem statement changes"
      ],
      "commit": "contracts: move Pillow scanline safety instance into the Pillow project"
    },
    {
      "id": "SPLIT",
      "title": "Split the Lake build into core, parser/JSON, pilot, example and check targets",
      "outcome": "lakefile.toml defines disjoint Lake targets for the core library, parser/JSON proof layer, independent pilots (Newuidmap, SQLite, Pillow), examples and executable checks, plus an aggregate SealeanAll target; building the core target or Sealean.External does not compile pilot, example, check or parser/JSON modules; the full aggregate build and existing test gates still pass; AGENTS.md and README.md document the core versus full build commands.",
      "dependsOn": [
        "CORE",
        "PILOT"
      ],
      "consumes": [
        "RUN"
      ],
      "ownedPaths": [
        "lakefile.toml",
        "AGENTS.md",
        "README.md",
        "tests/checks/axioms.sh",
        "tools/check_parser_source.sh",
        "tests/build/targets.contract.md",
        "tests/build/check.sh"
      ],
      "overlap": "serialize",
      "order": 10,
      "overlapNote": "lakefile.toml and README.md are shared with REL, which lands after the split and changes the version and README release link; the edits touch the same file and must serialize.",
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "lake build on the core target prints a job list without pilot, example, check or parser/JSON modules",
        "lake build SealeanAll compiles the full tree and the release gate passes",
        "existing targeted checks still resolve their modules after the split",
        "AGENTS.md and README.md record core and full build commands"
      ],
      "commit": "build: split the Lake targets into core and project layers"
    },
    {
      "id": "EXTC",
      "title": "Expose a C-text route for opaque extern contracts and registry-aware theorem consumption",
      "outcome": "A source-pinned or candidate C helper containing calls to declared opaque primitives translates through Sealean.External without manually constructed `.externCall` AST nodes; the external theorem/composition surface consumes the registry-aware semantics and preserves named assumptions and the trust boundary, while existing #11/#14 interfaces remain usable.",
      "dependsOn": [],
      "ownedPaths": [
        "Sealean/C/Frontend/Translate.lean",
        "Sealean/C/Source/PinnedSlice.lean",
        "Sealean/C/Source/Candidate.lean",
        "Sealean/C/Source/SourceRun.lean",
        "Sealean/External/",
        "tests/external/",
        "docs/contract-interface.md",
        "docs/pinned-slice.md",
        "docs/candidate-importer.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "external-only fixture translates a C helper calling a declared opaque primitive through the C-text route with no manual externCall construction",
        "consumed theorem and composeExternal output list the named assumption in the trust boundary; no path silently drops it",
        "existing tests/external/check.sh, tests/candidate/check.sh and tests/public-contract/check.sh remain green",
        "no concurrency, weak-memory or runtime semantics added"
      ],
      "commit": "source: add a C-text route for opaque extern contracts"
    },
    {
      "id": "CONTRACT",
      "title": "Expose a postcondition-bearing sequential contract and source-run lemmas through Sealean.External",
      "outcome": "Sealean.External exposes a stable sequential contract carrying pre-state, post-state/result, heap footprint, fault and assumption clauses, plus public source-run and determinism lemmas needed to normalize it; an external-only fixture proves a functional postcondition for a helper slice without importing internal Compose modules and preserves postcondition and footprint through composition.",
      "dependsOn": [
        "EXTC"
      ],
      "ownedPaths": [
        "Sealean/C/Source/SourceRun.lean",
        "Sealean/C/Source/Compose.lean",
        "Sealean/External/",
        "tests/external/",
        "docs/contract-interface.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "external-only fixture proves a helper slice's heap/functional postcondition with axioms in the allowed set and imports no internal module",
        "public source-run/determinism lemmas normalize the contract through Sealean.External",
        "composeExternal retains postcondition and footprint metadata",
        "existing external checks remain green"
      ],
      "commit": "source: expose postcondition-bearing sequential contracts"
    },
    {
      "id": "PARTIAL",
      "title": "Support partial and non-returning extern contracts for panic and abort paths",
      "outcome": "Opaque and modeled extern contracts support sound partial/non-returning outcomes without a false returning realization; a downstream helper can declare a non-returning panic/abort primitive and either prove its branch unreachable under the admitted precondition or obtain a sound partial outcome, with trust-boundary assumptions preserved.",
      "dependsOn": [
        "EXTC",
        "CONTRACT"
      ],
      "ownedPaths": [
        "Sealean/C/Source/ExternContract.lean",
        "Sealean/C/Source/Exec.lean",
        "Sealean/C/Source/Typing.lean",
        "Sealean/C/Source/SourceRun.lean",
        "Sealean/External/",
        "tests/external/",
        "docs/contract-interface.md",
        "docs/c-semantics.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "sound non-returning and partial extern contract constructors; `post := False` is not realizable by a returning witness",
        "downstream fixture declares panic/abort primitive and proves unreachability or sound partial outcome",
        "trust-boundary assumption list and allowed-axiom checks remain enforced",
        "existing realizable contracts and tests/external/check.sh remain green"
      ],
      "commit": "source: support partial and non-returning extern contracts"
    },
    {
      "id": "SUBSET",
      "title": "Extend the admitted C subset for real explicit-layout helpers",
      "outcome": "Representative explicit-layout helper slices import with no source edits or a documented mechanical normalization: null-pointer constants/assignment, void fall-off or its normalized form, expression-position post-increment, return of a call, string arguments to unresolved calls where sound, and the allocator extern route are handled; structural forms such as struct definitions, `_Atomic`, pointer depth two and dot member access are clearly documented with stable named diagnostics and a normalization rule.",
      "dependsOn": [
        "PARTIAL"
      ],
      "ownedPaths": [
        "Sealean/C/Frontend/Cabs.lean",
        "Sealean/C/Frontend/Lexer.lean",
        "Sealean/C/Frontend/Parser.lean",
        "Sealean/C/Frontend/Translate.lean",
        "Sealean/C/Source/Typing.lean",
        "tests/frontend",
        "tests/parser",
        "tests/candidate",
        "tests/coverage-c",
        "docs/planning/c-frontend.md",
        "docs/planning/c-coverage.md",
        "docs/c-work.md",
        "Sealean/C/Source/Exec.lean",
        "docs/c-semantics.md",
        "tests/newuidmap/grammar/GrammarRun.lean",
        "tests/newuidmap/grammar/refusal/manifest.tsv",
        "tests/newuidmap/grammar/refusal/call-in-return.c.i",
        "docs/planning/newuidmap-grammar.md",
        "docs/planning/newuidmap-refinement-importer.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "positive fixtures cover the admitted small forms and representative explicit-layout helper patterns including a member address/store and allocation route",
        "each deliberately excluded structural form has a stable named diagnostic and a documented mechanical normalization rule",
        "targeted frontend, parser, candidate and coverage checks remain green",
        "no claim that the frontend adapter is proved"
      ],
      "commit": "source: extend the admitted C subset for explicit-layout helpers"
    },
    {
      "id": "ABI",
      "title": "Add a compiler-checked ABI layout conformance harness",
      "outcome": "A checkable harness compiles a target C probe for a supplied layout table and compares sizeof/offsetof results, rejecting a wrong size or offset with a named mismatch and recording the compiler/target identity; a downstream fixture demonstrates checking a sync_sem_t-like layout against a compiler and documenting the resulting ABI assumption in its trust boundary.",
      "dependsOn": [],
      "ownedPaths": [
        "tools/layout_abi.sh",
        "tests/layout-abi/",
        "docs/planning/layout-abi.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "harness accepts a matching layout and rejects a deliberately wrong size/offset with a named diagnostic",
        "fixture records compiler target and flags and checks a sync_sem_t-like table",
        "documentation states the ABI assumption and that Lean layout tables remain trusted inputs",
        "no change to Lean semantics or core behavior"
      ],
      "commit": "tools: add a compiler-checked ABI layout harness"
    },
    {
      "id": "REL",
      "title": "Prepare Sealean 0.3.0 release metadata",
      "outcome": "lakefile.toml declares version 0.3.0 and docs/releases/0.3.0.md records the core boundary, build targets, included items, theorem and axiom boundaries, and full gate status; README links the release record; the collector is ready to tag v0.3.0 after merge.",
      "dependsOn": [
        "CORE",
        "PILOT",
        "SPLIT",
        "EXTC",
        "CONTRACT",
        "PARTIAL",
        "SUBSET",
        "ABI"
      ],
      "ownedPaths": [
        "lakefile.toml",
        "docs/releases/0.3.0.md",
        "README.md"
      ],
      "overlap": "serialize",
      "order": 50,
      "overlapNote": "lakefile.toml and README.md are shared with SPLIT; the release metadata lands after the target split and changes the version and README release link in the same files.",
      "profile": "Focused",
      "workflow": "build-first",
      "evidence": [
        "lakefile.toml version is 0.3.0",
        "docs/releases/0.3.0.md names the core target, full target, included items, axioms and gate result",
        "full gate green on the release candidate"
      ],
      "commit": "release: prepare Sealean 0.3.0 metadata"
    }
  ]
}
```
