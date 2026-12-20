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
    }
  ],
  "collector": "dag/0.3.0",
  "base": "4a202c43481a7cae135a27a085847924861aec5b",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "nix develop \"path:$PWD\" -c bash -c 'lake build SealeanAll && bash tests/checks/axioms.sh && bash tools/check_parser_source.sh --gate'",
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
      "id": "REL",
      "title": "Prepare Sealean 0.3.0 release metadata",
      "outcome": "lakefile.toml declares version 0.3.0 and docs/releases/0.3.0.md records the core boundary, build targets, included items, theorem and axiom boundaries, and full gate status; README links the release record; the collector is ready to tag v0.3.0 after merge.",
      "dependsOn": [
        "CORE",
        "PILOT",
        "SPLIT"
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
