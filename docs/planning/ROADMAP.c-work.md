# C work - semantics fidelity, front end and oracle

The safety-law programme closed with S1-S7. The C work has two independent
tracks:

1. **Semantics fidelity.** The btree `DecodeSafetyClaim` was proved over a model
   whose varint, read set and four-byte cell-size clamp were the identified gaps.
   C1 closes them: big-endian varints, the lookahead/pager slack in the read set,
   and the four-byte clamp; the claim is re-proved and the native route/contract
   re-run. The native pager-shaped allocation is clean; the exact-512 ASan
   observation is the model's read-set gap.
2. **Front end and oracle.** At the start of this work the cerberus-lean port
   had no Lean C parser of its own: the OCaml Menhir/ocamllex parser produced
   Cabs JSON, and the Lean `CabsImport` and the Cabs-to-Core pipeline consumed
   it. C2 pinned and packaged the offline Cabs bridge as the reference. C3
   vendored the fork's generated Cabs types and built the Lean lexer/parser for
   the admitted subset, C4 added the adapter to `Sealean.C.Source`, C5 added
   the differential oracle for the existing units, and C6 expanded coverage as
   the reference and the adapter justified it. The oracle remains a development
   reference.

**Trust boundaries, stated up front.** The OCaml parser/oracle is a development
reference, not a kernel component; the Lean parser/adapter is the delivery; the
SeaLean reader/semantics and the oracle remain trusted/tested, not proved. No
compiler/binary/ABI or exploit/reachability claim is made. The Cabs AST must be
the real generated types, not a hand-transcribed parallel AST. The `cpp`/`#line`
boundary stays explicit.

The first wave is C1 (right) and C2 (left): they are independent. C3 needs C2's
fixtures; C4 needs C3; C5 needs C2; C6 needs C3/C4; C7 records the programme.

| Wave | Items |
| --- | --- |
| 1 | C1 btree model fidelity; C2 Cabs oracle bridge |
| 2 | C3 Lean admitted-subset parser; C5 differential oracle for the units |
| 3 | C4 Cabs→Source adapter |
| 4 | C6 coverage expansion |
| 5 | C7 record |

### Delivered state and residuals

Waves 1-4 are delivered; wave 5 is this record. The merge commits are C1
`d569b4c04fd5f4b415c84194cd79a860f8fc3d16`, C2
`d7c0b6e9c97dc0773117253f00bd9acf8f724b3c`, C3
`9f1930f7cca9a2865242f9c5b15f846cd992b8f5`, C4
`f12b7c4693212b22a0a47f95ce39f805c686b8f4`, C5
`999ac2a9a44ff2337ab6bb9350635bd4ae065114` and C6
`e5d4e29287395f5f4be82385be6e395998c32a3c`. `docs/c-work.md` is the
programme record. The `units/admitted.c.i` pin is recorded both in
`tests/frontend/README.md` and in the §8.7 table of
`docs/planning/c-frontend.md`.

Residuals:

- **Pointer `+=`.** `p += k` on a pointer variable with a literal index is
  admitted by the source typing at `Sealean/C/Source/Typing.lean:1494-1499`
  (the `.add` pointer arm; `.sub` mirrors it at `1508-1516`), translated by the
  adapter at `Sealean/C/Frontend/Translate.lean:831-834`, and stated at
  `docs/c-semantics.md:432-434`. Only `-=` is pinned, by `admit-pointer-sub` in
  `tests/coverage-c/CoverageRun.lean:886`; the `+=` form is an open coverage
  gap with no row.
- **C3 parenthetical.** The C3 outcome above says "initializers and literals".
  The Lean parser admits initializers, while the adapter refuses a `for`
  declaration initializer (`refuse-for-decl`). C3's operative outcome is met;
  the parenthetical is broader than the adapter and is recorded here as a note,
  not by rewriting the outcome.

```json
{
  "version": 2,
  "amendments": [
    {
      "revision": 2,
      "source": "#proposal",
      "reason": "C1 closes the documented model gaps, so its closure must correct the root README's stale domain/theorem names/caveat; add README to C1",
      "changes": [
        {
          "item": "C1",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "Sealean/Sqlite/Btree/Safety.lean",
            "Sealean/Sqlite/Btree/SafetyProof.lean",
            "Sealean/Checks.lean",
            "tests/btree",
            "tools/btree_native.sh",
            "docs/safety.md",
            "docs/planning/btree-source-pin.md"
          ],
          "to": [
            "Sealean/Sqlite/Btree/Safety.lean",
            "Sealean/Sqlite/Btree/SafetyProof.lean",
            "Sealean/Checks.lean",
            "tests/btree",
            "tools/btree_native.sh",
            "docs/safety.md",
            "docs/planning/btree-source-pin.md",
            "README.md"
          ],
          "basis": "shared-surface"
        }
      ]
    },
    {
      "revision": 3,
      "source": "#proposal",
      "reason": "C7 is the programme record and must reconcile the C2 outcome (fixtures now, compiled consumption in C3) and the oracle bridge's root routing; add the collector roadmap to its scope",
      "changes": [
        {
          "item": "C7",
          "field": "ownedPaths",
          "kind": "scope",
          "from": [
            "README.md",
            "AGENTS.md",
            "docs/planning/ROADMAP.md",
            "docs/c-work.md"
          ],
          "to": [
            "README.md",
            "AGENTS.md",
            "docs/planning/ROADMAP.md",
            "docs/c-work.md",
            "docs/planning/ROADMAP.c-work.md"
          ]
        }
      ]
    },
    {
      "revision": 4,
      "source": "#proposal",
      "reason": "C3's vendored Cabs closes the 'unavailable offline' premise, so the C2 oracle page's historical 'no Cabs import' sentence must be corrected by the programme record; add the C2 page to C7's scope",
      "changes": [
        {
          "item": "C7",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "README.md",
            "AGENTS.md",
            "docs/planning/ROADMAP.md",
            "docs/c-work.md",
            "docs/planning/ROADMAP.c-work.md"
          ],
          "to": [
            "README.md",
            "AGENTS.md",
            "docs/planning/ROADMAP.md",
            "docs/c-work.md",
            "docs/planning/ROADMAP.c-work.md",
            "docs/planning/cerberus-oracle.md"
          ],
          "basis": "shared-surface"
        }
      ]
    },
    {
      "revision": 5,
      "source": "#proposal",
      "reason": "C6's constructs reach Sealean.C.Source only through the C4 adapter; the additive adapter extension and the adapter's page/F5 page pin are the shared surfaces the coverage item must update, so add them to C6's scope (C4 is merged)",
      "changes": [
        {
          "item": "C6",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "Sealean/C/Source/Syntax.lean",
            "Sealean/C/Source/Typing.lean",
            "Sealean/C/Source/Exec.lean",
            "tests/coverage-c",
            "docs/planning/c-coverage.md"
          ],
          "to": [
            "Sealean/C/Source/Syntax.lean",
            "Sealean/C/Source/Typing.lean",
            "Sealean/C/Source/Exec.lean",
            "tests/coverage-c",
            "docs/planning/c-coverage.md",
            "Sealean/C/Frontend/Translate.lean",
            "docs/planning/c-frontend.md",
            "tests/frontend/frontend.contract.md"
          ],
          "basis": "shared-surface"
        }
      ]
    },
    {
      "revision": 6,
      "source": "#proposal",
      "reason": "Option A for C6: the typed constructors for array braced init, block-scoped for-init and sizeof/alignof/offsetof/char nodes break exhaustive matches in these merged surfaces; the coverage item must update them with the semantics and proofs, so authorize them as shared surfaces",
      "changes": [
        {
          "item": "C6",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "Sealean/C/Source/Syntax.lean",
            "Sealean/C/Source/Typing.lean",
            "Sealean/C/Source/Exec.lean",
            "tests/coverage-c",
            "docs/planning/c-coverage.md",
            "Sealean/C/Frontend/Translate.lean",
            "docs/planning/c-frontend.md",
            "tests/frontend/frontend.contract.md"
          ],
          "to": [
            "Sealean/C/Source/Syntax.lean",
            "Sealean/C/Source/Typing.lean",
            "Sealean/C/Source/Exec.lean",
            "tests/coverage-c",
            "docs/planning/c-coverage.md",
            "Sealean/C/Frontend/Translate.lean",
            "docs/planning/c-frontend.md",
            "tests/frontend/frontend.contract.md",
            "Sealean/C/Source/Program.lean",
            "Sealean/C/Source/Compose.lean",
            "Sealean/Contracts/Frame.lean",
            "Sealean/Checks.lean",
            "Sealean/Sqlite/Wal/Decoder.lean",
            "Sealean/Sqlite/Wal/DecoderProof.lean",
            "Sealean/Sqlite/Wal/Program.lean",
            "docs/c-semantics.md"
          ],
          "basis": "shared-surface"
        }
      ]
    },
    {
      "revision": 7,
      "source": "#proposal",
      "reason": "C6's typed constructors/indexElemTy change the source typing fragment and the Pillow guard proof's source terms, and its coverage rows extend the C4 frontend driver; the plan's Slice 2 names these, so align the owned paths (Fragment is the out-of-plan path the supervisor found)",
      "changes": [
        {
          "item": "C6",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "Sealean/C/Source/Syntax.lean",
            "Sealean/C/Source/Typing.lean",
            "Sealean/C/Source/Exec.lean",
            "tests/coverage-c",
            "docs/planning/c-coverage.md",
            "Sealean/C/Frontend/Translate.lean",
            "docs/planning/c-frontend.md",
            "tests/frontend/frontend.contract.md",
            "Sealean/C/Source/Program.lean",
            "Sealean/C/Source/Compose.lean",
            "Sealean/Contracts/Frame.lean",
            "Sealean/Checks.lean",
            "Sealean/Sqlite/Wal/Decoder.lean",
            "Sealean/Sqlite/Wal/DecoderProof.lean",
            "Sealean/Sqlite/Wal/Program.lean",
            "docs/c-semantics.md"
          ],
          "to": [
            "Sealean/C/Source/Syntax.lean",
            "Sealean/C/Source/Typing.lean",
            "Sealean/C/Source/Exec.lean",
            "tests/coverage-c",
            "docs/planning/c-coverage.md",
            "Sealean/C/Frontend/Translate.lean",
            "docs/planning/c-frontend.md",
            "tests/frontend/frontend.contract.md",
            "Sealean/C/Source/Program.lean",
            "Sealean/C/Source/Compose.lean",
            "Sealean/Contracts/Frame.lean",
            "Sealean/Checks.lean",
            "Sealean/Sqlite/Wal/Decoder.lean",
            "Sealean/Sqlite/Wal/DecoderProof.lean",
            "Sealean/Sqlite/Wal/Program.lean",
            "docs/c-semantics.md",
            "Sealean/C/Source/Fragment.lean",
            "tests/frontend/TranslateRun.lean",
            "Sealean/Pillow/Jpeg/GuardProof.lean"
          ],
          "basis": "shared-surface"
        }
      ]
    },
    {
      "revision": 8,
      "source": "#proposal",
      "reason": "the C4 README's admitted-unit pin wording is inaccurate and the programme record must correct it at the file the reader sees; C4 is merged, so add the README to C7's shared surfaces",
      "changes": [
        {
          "item": "C7",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "README.md",
            "AGENTS.md",
            "docs/planning/ROADMAP.md",
            "docs/c-work.md",
            "docs/planning/ROADMAP.c-work.md",
            "docs/planning/cerberus-oracle.md"
          ],
          "to": [
            "README.md",
            "AGENTS.md",
            "docs/planning/ROADMAP.md",
            "docs/c-work.md",
            "docs/planning/ROADMAP.c-work.md",
            "docs/planning/cerberus-oracle.md",
            "tests/frontend/README.md"
          ],
          "basis": "shared-surface"
        }
      ]
    }
  ],
  "collector": "dag/c-work",
  "base": "296cbdf1f9d5cf4635b32db45940f80fa9974273",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "~/.elan/bin/lake build && bash tests/checks/axioms.sh",
  "interfaces": [],
  "items": [
    {
      "id": "C1",
      "title": "Close the btree model-fidelity gaps",
      "outcome": "The btree model is faithful to the pinned reader: big-endian varints, the lookahead/read set recorded (including the pager's extra byte), and the four-byte clamp modelled or explicitly bounded. DecodeSafetyClaim is re-proved over the corrected model, the native route/contract and the axiom gate are re-run, and docs/safety.md and the pin page state the corrected result and boundary.",
      "dependsOn": [],
      "ownedPaths": [
        "Sealean/Sqlite/Btree/Safety.lean",
        "Sealean/Sqlite/Btree/SafetyProof.lean",
        "Sealean/Checks.lean",
        "tests/btree",
        "tools/btree_native.sh",
        "docs/safety.md",
        "docs/planning/btree-source-pin.md",
        "README.md"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the corrected model statements and the re-proved claim",
        "the native route/contract and the pager-shaped allocation",
        "the C-vs-model divergences closed or bounded",
        "docs and the model-level boundary"
      ],
      "commit": "btree: align the model with the pinned reader"
    },
    {
      "id": "C2",
      "title": "Package the Cerberus Cabs oracle bridge",
      "outcome": "A reproducible offline OCaml Cerberus C→Cabs JSON producer (pinned versions; the scratch build recipe and its trust boundary documented) feeds the existing Lean CabsImport and runs the pinned WAL/btree units, producing the Cabs fixtures the parser differential uses. It is never part of lake build.",
      "dependsOn": [],
      "ownedPaths": [
        "tools/cerberus_oracle",
        "tests/oracle/cabs",
        "docs/planning/cerberus-oracle.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "the pinned OCaml frontend build recipe and versions",
        "Cabs JSON fixtures for the admitted units",
        "the Lean CabsImport path consuming them",
        "the bridge's trust boundary and non-gate status"
      ],
      "commit": "oracle: package the Cabs bridge"
    },
    {
      "id": "C3",
      "title": "Lean C parser for the admitted subset",
      "outcome": "A Lean lexer/parser constructing the real Lean Cabs AST for the admitted constructs (the units' subset plus for, static assertions, alignof/offsetof, initializers and literals), with cpp/#line handling, loud refusal outside the subset, and a construct-by-construct Cabs differential against the C2 fixtures.",
      "dependsOn": [
        "C2"
      ],
      "ownedPaths": [
        "Sealean/C/Frontend/Cabs.lean",
        "Sealean/C/Frontend/Lexer.lean",
        "Sealean/C/Frontend/Parser.lean",
        "tests/parser",
        "tools/parser_differential.sh",
        "docs/planning/lean-c-parser.md"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the real Cabs types, not a parallel AST",
        "the admitted construct list and loud refusals",
        "the Cabs differential against the oracle",
        "the cpp/#line boundary"
      ],
      "commit": "c: parse the admitted subset in Lean"
    },
    {
      "id": "C4",
      "title": "Cabs to SeaLean source adapter",
      "outcome": "The parsed Cabs is translated to Sealean.C.Source for the admitted subset, refusing unsupported forms loudly; the existing contract/proof layer consumes the adapter's output, and the translation's trust boundary and differential fixtures are recorded.",
      "dependsOn": [
        "C3"
      ],
      "ownedPaths": [
        "Sealean/C/Frontend/Translate.lean",
        "tests/frontend",
        "docs/planning/c-frontend.md"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the translated Source terms and their typing",
        "the refusal boundary",
        "the differential against the oracle",
        "the trust boundary of the translation"
      ],
      "commit": "c: translate the parsed AST into the source semantics"
    },
    {
      "id": "C5",
      "title": "Differential oracle for the admitted units",
      "outcome": "WAL checksum/decoder and btree harnesses run in cerberus-lean and SeaLean's concrete semantics on the same adversarial inputs; the comparison layer, corpus and triage are documented, and divergences are classified (C bug, model/reader gap, oracle bug). The harness is an optional development gate, never part of lake build.",
      "dependsOn": [
        "C2"
      ],
      "ownedPaths": [
        "tests/oracle/units",
        "tools/oracle_differential.sh"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "the same-input harnesses for the units",
        "the outcome/UB comparison and triage",
        "divergences classified with native controls",
        "the non-gate status"
      ],
      "commit": "oracle: differential-test the admitted units"
    },
    {
      "id": "C6",
      "title": "Admitted-subset coverage expansion",
      "outcome": "The constructs the units need beyond the current reader/parser (for, static assertions, alignof/offsetof, initializers, string/character literals, the preprocessor boundary) are supported in the source semantics and typing and differentially tested against the Cabs oracle; the subset boundary is explicit and recorded.",
      "dependsOn": [
        "C3",
        "C4"
      ],
      "ownedPaths": [
        "Sealean/C/Source/Syntax.lean",
        "Sealean/C/Source/Typing.lean",
        "Sealean/C/Source/Exec.lean",
        "tests/coverage-c",
        "docs/planning/c-coverage.md",
        "Sealean/C/Frontend/Translate.lean",
        "docs/planning/c-frontend.md",
        "tests/frontend/frontend.contract.md",
        "Sealean/C/Source/Program.lean",
        "Sealean/C/Source/Compose.lean",
        "Sealean/Contracts/Frame.lean",
        "Sealean/Checks.lean",
        "Sealean/Sqlite/Wal/Decoder.lean",
        "Sealean/Sqlite/Wal/DecoderProof.lean",
        "Sealean/Sqlite/Wal/Program.lean",
        "docs/c-semantics.md",
        "Sealean/C/Source/Fragment.lean",
        "tests/frontend/TranslateRun.lean",
        "Sealean/Pillow/Jpeg/GuardProof.lean"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the construct list and semantics",
        "the typing and execution rules",
        "the Cabs/behaviour differential",
        "the explicit subset boundary"
      ],
      "commit": "c: extend the admitted subset and its evidence"
    },
    {
      "id": "C7",
      "title": "Record the C-work programme",
      "outcome": "A tracked record states the oracle bridge, the Lean parser/adapter, the coverage, the btree model-fidelity result, the trust boundaries and the exclusions; README, AGENTS and the scope ROADMAP carry the C-work boundary.",
      "dependsOn": [
        "C1",
        "C2",
        "C3",
        "C4",
        "C5",
        "C6"
      ],
      "ownedPaths": [
        "README.md",
        "AGENTS.md",
        "docs/planning/ROADMAP.md",
        "docs/c-work.md",
        "docs/planning/ROADMAP.c-work.md",
        "docs/planning/cerberus-oracle.md",
        "tests/frontend/README.md"
      ],
      "profile": "Focused",
      "workflow": "build-first",
      "evidence": [
        "the bridge/parser/adapter/coverage record",
        "the btree model-fidelity result",
        "the trust boundaries and exclusions",
        "link/prose checks"
      ],
      "commit": "docs: record the C work and its boundary"
    }
  ]
}
```
