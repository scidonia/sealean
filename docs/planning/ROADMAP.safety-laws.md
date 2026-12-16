# Safety-law programme - proving non-exploitability of the modeled fragment

The question is whether SeaLean can state and prove the *kinds* of laws that
exclude memory-corruption bugs, not just verify a known fix. Yes, within the
model: the laws below are statements about the admitted C execution under its
admissions and named trust boundaries (reader, extern contracts, target profile).
They are **not** a claim that a deployed binary has no exploits: compiler/ABI
correspondence, the OS/allocator/Python runtime, concurrency/IO/crash, attacker
reachability and logic/auth properties are outside the model. The record item
states that boundary explicitly.

The laws to prove, and their use:
- a guarded-extern **write-extent/capacity** law (a passing `n ≤ capacity` guard
  implies every written byte is within the buffer; a failing guard implies no
  write), with loop/prefix induction;
- **bounds/freshness algebra** and disjoint-frame composition;
- **overflow-checked length arithmetic** (the size/offset products and sums used
  by guards and allocations);
- the **Verified/SatisfiesTotal soundness** link: no modeled fault for every
  admitted call, and the postcondition's safety predicate;
- instantiation for the existing externs (`memcpy`, `jpeg_read_scanlines`).

The first adversarial case is SQLite's btree page/record decoding: untrusted
database bytes, a classic memory-corruption surface, and a target where the
properties can be false. A failed proof with a witness is the bug-search result;
a proof is the conditional safety result.

```json
{
  "version": 2,
  "amendments": [
    {
      "revision": 2,
      "source": "#proposal",
      "reason": "S4 carries the btree boundary record and the S3 proof, so it must correct the predecessor pin page's stated-not-proved claim and the frozen Safety.lean docstrings; both are S2-owned merged surfaces, added as shared surfaces",
      "changes": [
        {
          "item": "S4",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "README.md",
            "AGENTS.md",
            "ROADMAP.md",
            "docs/safety.md"
          ],
          "to": [
            "README.md",
            "AGENTS.md",
            "ROADMAP.md",
            "docs/safety.md",
            "docs/planning/btree-source-pin.md",
            "Sealean/Sqlite/Btree/Safety.lean"
          ],
          "basis": "shared-surface"
        }
      ]
    },
    {
      "revision": 3,
      "source": "#proposal",
      "reason": "the scope-decision record moved to docs/planning/ROADMAP.md at e942db4; S4's root ROADMAP.md path does not exist, so the scope note belongs to the real tracked file",
      "changes": [
        {
          "item": "S4",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "README.md",
            "AGENTS.md",
            "ROADMAP.md",
            "docs/safety.md",
            "docs/planning/btree-source-pin.md",
            "Sealean/Sqlite/Btree/Safety.lean"
          ],
          "to": [
            "README.md",
            "AGENTS.md",
            "docs/safety.md",
            "docs/planning/btree-source-pin.md",
            "Sealean/Sqlite/Btree/Safety.lean",
            "docs/planning/ROADMAP.md"
          ],
          "basis": "boundary"
        }
      ]
    },
    {
      "revision": 4,
      "source": "#proposal",
      "reason": "S4's record must link the measured btree provenance and the laws both ways; the triage record and the c-semantics Safety-laws section are merged surfaces, added for link-only corrections",
      "changes": [
        {
          "item": "S4",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "README.md",
            "AGENTS.md",
            "docs/safety.md",
            "docs/planning/btree-source-pin.md",
            "Sealean/Sqlite/Btree/Safety.lean",
            "docs/planning/ROADMAP.md"
          ],
          "to": [
            "README.md",
            "AGENTS.md",
            "docs/safety.md",
            "docs/planning/btree-source-pin.md",
            "Sealean/Sqlite/Btree/Safety.lean",
            "docs/planning/ROADMAP.md",
            "tests/btree/triage.md",
            "docs/c-semantics.md"
          ],
          "basis": "shared-surface"
        }
      ]
    }
  ],
  "collector": "dag/safety-laws",
  "base": "e8dd3cb",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "~/.elan/bin/lake build && bash tests/checks/axioms.sh",
  "interfaces": [],
  "items": [
    {
      "id": "S1",
      "title": "Generic safety-law module",
      "outcome": "Sealean/Contracts/Safety.lean states and proves the guarded write-extent/capacity law, the loop/prefix induction, the disjoint-frame composition, the overflow-checked length bounds, and the Verified/SatisfiesTotal no-fault link; memcpy and the Pillow ScanlineRead contract are instances; no sorry, allowed axioms, Checks prints.",
      "dependsOn": [],
      "ownedPaths": [
        "Sealean/Contracts/Safety.lean",
        "Sealean/Checks.lean",
        "docs/c-semantics.md"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the guard/extent/within statements and their proofs",
        "the loop/prefix and frame laws",
        "the overflow bounds and the Verified link",
        "the memcpy/ScanlineRead instances; build and axiom gate"
      ],
      "commit": "contracts: prove the safety laws"
    },
    {
      "id": "S2",
      "title": "Pin the btree decoder and state the adversarial safety property",
      "outcome": "SQLite 3.55.0's btree page/record decoding is pinned and projected with layout/span evidence; the adversarial input domain (page bytes, cell offsets, payload lengths, varints) and the safety property (no out-of-bounds/invalid access, no size/offset overflow, every length checked) are stated in Sealean/Sqlite/Btree/Safety.lean, ready for proof or refutation.",
      "dependsOn": [
        "S1"
      ],
      "ownedPaths": [
        "c/sqlite-btree",
        "tools/btree_source_pin.sh",
        "docs/planning/btree-source-pin.md",
        "Sealean/Sqlite/Btree/Safety.lean"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "reproduced source hashes and projection spans",
        "the layout record for the page/record fields",
        "the adversarial domain and safety property statements"
      ],
      "commit": "btree: pin the page/record decoder and state safety"
    },
    {
      "id": "S3",
      "title": "Prove or refute the btree safety property",
      "outcome": "The admitted page/record slices are emitted and typed; the safety property is proved for every input in the adversarial domain, or a concrete counterexample is extracted, shrunk and reproduced natively under ASan/UBSan; the triage distinguishes a C bug from a model/reader gap.",
      "dependsOn": [
        "S2"
      ],
      "ownedPaths": [
        "Sealean/Sqlite/Btree/SafetyProof.lean",
        "Sealean/Checks.lean",
        "tests/btree",
        "tools/btree_native.sh"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the theorem or the witness",
        "the native red/green and the triage record",
        "build, axiom and source gates"
      ],
      "commit": "btree: prove or refute the safety property"
    },
    {
      "id": "S4",
      "title": "Record the safety laws and the claim boundary",
      "outcome": "A tracked record states the laws, the btree result, and the exact claim: model-level memory-safety/UB-freedom/policy conformance under the named admissions and trust boundaries, with no compiler/binary/exploit/reachability claim; README/AGENTS/ROADMAP scope notes carry the boundary.",
      "dependsOn": [
        "S1",
        "S3"
      ],
      "ownedPaths": [
        "README.md",
        "AGENTS.md",
        "docs/safety.md",
        "docs/planning/btree-source-pin.md",
        "Sealean/Sqlite/Btree/Safety.lean",
        "docs/planning/ROADMAP.md",
        "tests/btree/triage.md",
        "docs/c-semantics.md"
      ],
      "profile": "Focused",
      "workflow": "build-first",
      "evidence": [
        "the three questions answered for the laws and the btree case",
        "the claim's boundaries and excluded exploit classes",
        "link/prose checks"
      ],
      "commit": "docs: record the safety laws and claim boundary"
    }
  ]
}
```
