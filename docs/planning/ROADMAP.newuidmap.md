# Newuidmap authorization - theory DAG

The deliverable is a Lean theory of UID-map authorization with an executable reference model,
plus source-execution theorems for the pinned shadow-utils slice showing that a write request
to the modeled `uid_map` carries exactly the verified rows and every decoded row is authorized
for the bound caller and delegation snapshot.

Baseline: shadow-utils `038dee1d`. The source is pinned under `c/newuidmap/` with the LP64
profile, the selected helper implementations and the C grammar/feature inventory. The policy
predicate is `Covers` (every requested UID covered by some caller delegation), conjoined with
`count > 0`, or the singleton self-map; not a single-row containment.

Every gap in C syntax, semantics or extern support that the proof path consumes is admitted
in the same ledger as a prerequisite item, with a positive and a negative check. No gap is
closed by narrowing the claim.

## Wavefronts

- **W0** N0 source pin and N1 policy - the policy is source-independent, so both start together.
- **W1** after N0, six parallel items: N2 conversion, N3 allocation,
  N4 grammar/semantics, N5 extern contracts, N6 serializer, N7 differential harness scaffold.
- **W2** N8 file-backend soundness (needs N1, N5) and N9 verifier composition
  (needs N1, N2, N4, N5).
- **W3** N10 write request (needs N9, N6, N3).
- **W4** N11 pilot composition (needs N8, N9, N10).
- **W5** N12 full differential (needs N7, N11).
- **W6** N13 environment follow-up (needs N11, N12).
- **W7** N14 record and release evidence (all).

Critical path: N0 -> N1 -> N9 -> N10 -> N11 -> N12 -> N13 -> N14. The conversion,
allocation, grammar, extern-contract, serializer and harness items run in W1/W2 beside the
critical path; N8 also runs beside N9.

First merge: the corrected policy (N1), the verifier composition (N9) and the write request
(N10). Pilot close: N11, the local-file authority and the write request at the `write_full`
boundary. Release: N14.

```json
{
  "version": 2,
  "collector": "dag/newuidmap",
  "delivery": "branch",
  "gate": "~/.elan/bin/lake build && bash tests/checks/axioms.sh",
  "items": [
    {
      "id": "N0",
      "title": "Pin the source closure, LP64 profile and C inventory",
      "outcome": "The shadow-utils source closure for the proof path is pinned with digests, the LP64 widths, the selected helper implementations (a2i/strtou_noneg, calloc_T/xmalloc_T/free/reallocf_T, the subid/NSS lookup) and the C grammar/feature inventory that feeds N4.",
      "dependsOn": [],
      "ownedPaths": ["c/newuidmap", "tools/newuidmap_source_pin.sh", "docs/planning/newuidmap-source-pin.md"],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": ["source digests and source map", "LP64 and helper-provider profile", "C grammar/feature inventory", "reproducible pin check"],
      "commit": "source: pin the newuidmap closure and profile"
    },
    {
      "id": "N1",
      "title": "Policy: Covers/Authorized and the executable decision",
      "outcome": "The interval vocabulary, the owner-resolution relation, Covers and Authorized, and a sound and complete decision procedure over interval endpoints, with the adjacent/gapped/self-map fixtures.",
      "dependsOn": [],
      "ownedPaths": ["Sealean/Newuidmap/Policy.lean", "tests/newuidmap/policy", "docs/planning/newuidmap-policy.md"],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": ["kernel receipt", "axiom footprint", "soundness and completeness", "witnesses for covered, gapped and self-map"],
      "commit": "newuidmap: prove the coverage policy"
    },
    {
      "id": "N2",
      "title": "Conversion helper: a2i/strtou_noneg reference and contract",
      "outcome": "The accepted language, value function, min/max bounds and failure of the pinned unsigned conversion, with a Lean reference and the ghost string/value contract used by the parser.",
      "dependsOn": ["N0"],
      "ownedPaths": ["Sealean/Newuidmap/Conversion.lean", "tests/newuidmap/conversion", "docs/planning/newuidmap-conversion.md"],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": ["kernel receipt", "accepted/sign/prefix/whitespace/overflow cases", "reference-vs-C differential rows"],
      "commit": "newuidmap: model the checked conversion"
    },
    {
      "id": "N3",
      "title": "Allocation, reallocation and ownership contracts",
      "outcome": "The calloc_T/xmalloc_T/free/reallocf_T contracts over Sealean/Semantics/Alloc.lean, the initialized-prefix invariant, the buffer-size-before-call obligation and the failure outcome.",
      "dependsOn": ["N0"],
      "ownedPaths": ["Sealean/Newuidmap/Alloc.lean", "tests/newuidmap/alloc", "docs/planning/newuidmap-alloc.md"],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": ["kernel receipt", "freshness/initialization/failure lemmas", "allocation-failure witness"],
      "commit": "newuidmap: bind the allocation contracts"
    },
    {
      "id": "N4",
      "title": "Admit the C syntax and semantics the proof path consumes",
      "outcome": "The smallest real check-and-format path is admitted: the parser/adapter/typing/execution extensions demanded by the inventory, each with a positive and a negative check; no speculative surface.",
      "dependsOn": ["N0"],
      "ownedPaths": ["Sealean/C/Frontend", "Sealean/C/Source", "tests/newuidmap/grammar", "docs/planning/newuidmap-grammar.md", "tests/parser/refusal", "tests/frontend/refusal", "docs/planning/c-frontend.md", "docs/c-semantics.md", "docs/planning/lean-c-parser.md", "docs/planning/c-coverage.md", "tests/frontend/frontend.contract.md", "Sealean/Sqlite/Wal/Program.lean", "tests/coverage-c/coverage.contract.md"],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": ["admitted constructs and refusal twins", "existing gates still green", "the slice builds on the pinned source"],
      "commit": "newuidmap: admit the consumed C surface"
    },
    {
      "id": "N5",
      "title": "Extern contracts: DB/NSS, credentials, target, IO, logging",
      "outcome": "Named exact contracts for have_sub_uids/has_range, getuid/getgid/get_my_pwent, the target stat, the file IO and logging, with read/write/failure effects and the effectful call rule.",
      "dependsOn": ["N0"],
      "ownedPaths": ["Sealean/Newuidmap/Extern.lean", "Sealean/Semantics/Extern.lean", "tests/newuidmap/extern", "docs/planning/newuidmap-extern.md"],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": ["kernel receipt", "contract inventory", "positive has_range implies permission for the interval"],
      "commit": "newuidmap: name the extern contracts"
    },
    {
      "id": "N6",
      "title": "Serializer: three-field decimal encoder/decoder",
      "outcome": "An independent decoder and the exact encode/decode round trip for the uid_map text, with the buffer extent, advancing position, byte count and distinct inside/outside columns.",
      "dependsOn": ["N0"],
      "ownedPaths": ["Sealean/Newuidmap/Serialize.lean", "tests/newuidmap/serialize", "docs/planning/newuidmap-serialize.md"],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": ["kernel receipt", "round-trip theorem", "swapped-column observability"],
      "commit": "newuidmap: prove the map serializer"
    },
    {
      "id": "N7",
      "title": "Differential harness scaffold",
      "outcome": "The local unprivileged harness scaffolding: conversion and formatting comparisons against the Lean references, deterministic fixtures and the mutation controls.",
      "dependsOn": ["N0"],
      "ownedPaths": ["tools/newuidmap_differential.sh", "tests/newuidmap/differential", "docs/planning/newuidmap-differential.md"],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": ["conversion/formatting rows", "mutation controls", "reproducible commands"],
      "commit": "newuidmap: add the differential scaffold"
    },
    {
      "id": "N8",
      "title": "File-backend soundness: have_range implies Covers",
      "outcome": "The concrete multi-row scan is proved to imply Covers over the admitted snapshot, with the owner matching, the strictly advancing frontier and the stated lookup assumptions; the NSS result is a separate contract.",
      "dependsOn": ["N1", "N5"],
      "ownedPaths": ["Sealean/Newuidmap/File.lean", "tests/newuidmap/file", "docs/planning/newuidmap-file.md"],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": ["kernel receipt", "scan-invariant proof", "completeness conditional on the lookup"],
      "commit": "newuidmap: prove the file-backend soundness"
    },
    {
      "id": "N9",
      "title": "Verifier composition: parse + check imply every row Authorized",
      "outcome": "The parser's triples and bounds (N2) and the authorization check (N1, N4, N5) compose: if the verifier accepts, every committed row is Authorized for the bound caller and snapshot.",
      "dependsOn": ["N1", "N2", "N4", "N5"],
      "ownedPaths": ["Sealean/Newuidmap/Verify.lean", "tests/newuidmap/verify", "docs/planning/newuidmap-verify.md"],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": ["kernel receipt", "the verifier implication", "the fail-stop and list traversal"],
      "commit": "newuidmap: compose the verifier"
    },
    {
      "id": "N10",
      "title": "Write request: bytes = verified rows, every row Authorized",
      "outcome": "The serialized bytes decode to exactly the list the verifier accepted, and every decoded row is Authorized at the write_full boundary, including reachable allocation failure and a write error.",
      "dependsOn": ["N9", "N6", "N3"],
      "ownedPaths": ["Sealean/Newuidmap/Write.lean", "tests/newuidmap/write", "docs/planning/newuidmap-write.md"],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": ["kernel receipt", "write-request theorem", "rejection corollary", "allocation-failure case"],
      "commit": "newuidmap: prove the write request"
    },
    {
      "id": "N11",
      "title": "Pilot composition: local-file authority and write request",
      "outcome": "The first public theorem: the local-file backend's authority and the write request compose, with witnesses for a write, the self-map and a rejection.",
      "dependsOn": ["N8", "N9", "N10"],
      "ownedPaths": ["Sealean/Newuidmap/Pilot.lean", "tests/newuidmap/pilot", "docs/planning/newuidmap-pilot.md"],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": ["kernel receipt", "the pilot theorem", "the three witnesses"],
      "commit": "newuidmap: compose the pilot theorem"
    },
    {
      "id": "N12",
      "title": "Full differential: end-to-end slice, mutations, failure modes",
      "outcome": "The end-to-end C slice is compared against the Lean trace at the byte boundary, with the swapped-column/weakened-predicate/altered-bound mutations and the allocation-failure injection.",
      "dependsOn": ["N7", "N11"],
      "ownedPaths": ["tools/newuidmap_differential.sh", "tests/newuidmap/differential", "docs/planning/newuidmap-differential.md"],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": ["end-to-end rows", "mutation discrimination", "allocation-failure and write-error outcomes"],
      "commit": "newuidmap: complete the differential harness"
    },
    {
      "id": "N13",
      "title": "One environment follow-up",
      "outcome": "One chosen environment theorem - the /etc/subuid parse and owner resolution, an NSS plugin, or the target/kernel boundary - with its assumptions stated and the kernel application kept separate.",
      "dependsOn": ["N11", "N12"],
      "ownedPaths": ["Sealean/Newuidmap/Env.lean", "tests/newuidmap/env", "docs/planning/newuidmap-env.md"],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": ["kernel receipt", "the chosen environment theorem", "assumption inventory"],
      "commit": "newuidmap: prove one environment component"
    },
    {
      "id": "N14",
      "title": "Record and release evidence",
      "outcome": "The programme record: the theorem and transitive axioms, the source gate from clean pins, the build and differential results, the covered parts of main/file backend/OS, the trusted contracts and the exclusions.",
      "dependsOn": ["N0", "N1", "N2", "N3", "N4", "N5", "N6", "N7", "N8", "N9", "N10", "N11", "N12", "N13"],
      "ownedPaths": ["docs/newuidmap.md", "README.md", "AGENTS.md", "docs/planning/ROADMAP.md"],
      "profile": "Focused",
      "workflow": "build-first",
      "evidence": ["theorem/axioms", "source gate reproduction", "build/differential results", "trusted-contract and exclusion list"],
      "commit": "docs: record the newuidmap theory and boundary"
    }
  ]
}
```
