# Newuidmap authorization - theory DAG

The deliverable is a Lean theory of UID-map authorization with an executable reference model, plus source-execution theorems for the pinned shadow-utils slice showing that a write request to the modeled `uid_map` carries exactly the verified rows and every row is `Authorized` for the bound caller and delegation snapshot. Source: shadow-utils `038dee1d`; base `e34f407` (the handoff and allocation obligations). The trust boundary is explicit: the DB/NSS authority, the caller/target identity, file IO, libc allocator internals, capability transitions and the kernel are named contracts; the write-request theorem is about the requested bytes, not the bytes installed; no compiler/binary/kernel-correspondence claim.

Work order: N0 pins the source and profile; N1 the policy and executable coverage; N2 the smallest C slice with the extern and allocator contracts; N3 the file-backend soundness and verifier composition; N4 the representation, write request and pilot theorem; N5 the differential harness; N6 one environment follow-up; N7 the record. The first merge is N0+N1+N2 (the corrected policy plus one real C-to-bytes path); the pilot closes at N4. C syntax/semantics gaps are prerequisite items inside the item that consumes them, each with a positive and negative check - no gap is closed by narrowing newuidmap's claim.

```json
{
  "version": 2,
  "collector": "dag/newuidmap",
  "delivery": "branch",
  "gate": "~/.elan/bin/lake build && bash tests/checks/axioms.sh",
  "items": [
    {
      "id": "N0",
      "title": "Pin the newuidmap source closure and build profile",
      "outcome": "The shadow-utils 038dee1d source closure for the proof path (newuidmap.c, idmapping.c/.h, subordinateio.c, libsubid/api.c, the a2i/strtou_noneg conversion helpers, the calloc/malloc/reallocf alloc wrappers) is pinned with digests and a source map under c/newuidmap/, one Linux x86_64 LP64 build profile records the configured helper providers and the widths of unsigned int, unsigned long, size_t, ptrdiff_t, uid_t and gid_t, and the C grammar/feature inventory for the path is recorded.",
      "dependsOn": [],
      "ownedPaths": ["c/newuidmap", "tools/newuidmap_source_pin.sh", "docs/planning/newuidmap-source-pin.md"],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": ["full commit and source digests", "LP64 widths and helper providers", "C grammar/feature inventory", "source-pin check and refusal"],
      "commit": "newuidmap: pin the source closure and profile"
    },
    {
      "id": "N1",
      "title": "Policy: interval cover, Authorized and the executable decision",
      "outcome": "A Lean policy defines Principal, Delegation, Mapping (inside/outside/count related to C's upper/lower/count), the owner-resolution relation, Covers and Authorized, and a finite interval-endpoint decision procedure with proved soundness and completeness, with adjacent, gapped, other-principal and self-map fixtures.",
      "dependsOn": ["N0"],
      "ownedPaths": ["Sealean/Newuidmap/Policy.lean", "tests/newuidmap/policy", "docs/planning/newuidmap-policy.md"],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": ["kernel-checked policy and decision procedure", "coverage soundness/completeness", "adjacent/gapped/self-map witnesses"],
      "commit": "newuidmap: define the policy and coverage decision"
    },
    {
      "id": "N2",
      "title": "Admit and prove the smallest C slice",
      "outcome": "The source reader admits one real check-and-format path of the pinned C (get_map_ranges, verify_range(s), write_mapping) under SeaLean's source semantics, with each consumed syntax/semantics extension carrying a positive and negative check, exact named extern contracts (conversion, subid authority, credentials/target, IO, allocation, logging) recording read/write and failure effects, and the allocator calls bound to the Sealean/Semantics/Alloc.lean contracts.",
      "dependsOn": ["N0", "N1"],
      "ownedPaths": ["Sealean/C/Frontend", "Sealean/C/Source", "Sealean/Newuidmap/C.lean", "Sealean/Newuidmap/Extern.lean", "tests/newuidmap/c", "docs/planning/newuidmap-c.md"],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": ["the admitted slice builds and runs", "each extension with positive and negative checks", "extern/allocator contract inventory", "source-execution theorem"],
      "commit": "newuidmap: admit and execute the C slice"
    },
    {
      "id": "N3",
      "title": "File-backend soundness and verifier composition",
      "outcome": "The concrete have_range scan is proved to imply Covers over the admitted snapshot with a covered-prefix invariant and a strictly advancing frontier, the owner matching and lookup/database assumptions are stated, the verifier composition is proved (accepted list implies every row Authorized and preserves the list), and the NSS contract (a positive has_range for the selected principal and interval entails permission for every UID) is specified as its own backend obligation.",
      "dependsOn": ["N1", "N2"],
      "ownedPaths": ["Sealean/Newuidmap/File.lean", "tests/newuidmap/file", "docs/planning/newuidmap-file.md"],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": ["have_range implies Covers", "verifier composition", "NSS contract statement", "owner/lookup assumptions recorded"],
      "commit": "newuidmap: prove the file backend and verifier composition"
    },
    {
      "id": "N4",
      "title": "Representation, write request and pilot theorem",
      "outcome": "The parser bounds and no-overflow (from the actual a2i calls), the exact encoder/decoder round trip with distinct inside/outside, the same-live-array and initialized-prefix invariants, the buffer-size representability before the allocation, and the write-request theorem at write_full (the bytes decode to exactly the verified rows, every row Authorized, even when the write errors) are proved, with a rejection corollary and witnesses for a write, the self-map and a rejection; the theorem covers reachable allocation failure.",
      "dependsOn": ["N1", "N2", "N3"],
      "ownedPaths": ["Sealean/Newuidmap/Write.lean", "tests/newuidmap/write", "docs/planning/newuidmap-write.md"],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": ["parser bounds", "encoder/decoder round trip", "write-request theorem and rejection corollary", "allocation-failure coverage", "witnesses"],
      "commit": "newuidmap: prove the write request and pilot theorem"
    },
    {
      "id": "N5",
      "title": "Differential and property harness",
      "outcome": "A local unprivileged harness compares the pinned C helpers with the Lean reference on conversion/formatting, the loaded file backend with Lean coverage, and the selected end-to-end slice with the Lean trace model - with deterministic fixtures near interval boundaries, separate parser/authorization/serialization checks, allocation-failure injection, and mutation controls (swapped columns, weakened coverage, altered bounds) that the tests distinguish.",
      "dependsOn": ["N0", "N1"],
      "ownedPaths": ["tools/newuidmap_differential.sh", "tests/newuidmap/differential", "docs/planning/newuidmap-differential.md"],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": ["conversion/formatting agreement", "file backend coverage agreement", "end-to-end slice comparison", "mutation controls", "allocation-failure observations"],
      "commit": "newuidmap: add the differential harness"
    },
    {
      "id": "N6",
      "title": "Environment follow-up",
      "outcome": "One follow-up environment claim is chosen and proved: the actual /etc/subuid parse and owner resolution, a concrete NSS plugin, or a stronger target-handle/kernel boundary; the exact additional theorem and assumptions are published, and the kernel installation claim remains separate.",
      "dependsOn": ["N4", "N5"],
      "ownedPaths": ["Sealean/Newuidmap/Env.lean", "tests/newuidmap/env", "docs/planning/newuidmap-env.md"],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": ["the chosen environment theorem", "its assumptions", "the differential check", "the kernel boundary stated"],
      "commit": "newuidmap: prove the chosen environment claim"
    },
    {
      "id": "N7",
      "title": "Programme record and release evidence",
      "outcome": "One tracked record states the theorem and its transitive axiom footprint, the source gate reproduction from clean pins, the full build and differential results, the coverage of main/the file backend/the OS by each definition, the remaining trusted contracts, and the exclusions; README/AGENTS/ROADMAP carry the boundary.",
      "dependsOn": ["N0", "N1", "N2", "N3", "N4", "N5", "N6"],
      "ownedPaths": ["docs/newuidmap.md", "README.md", "AGENTS.md", "docs/planning/ROADMAP.md"],
      "profile": "Focused",
      "workflow": "build-first",
      "evidence": ["the theorem and axiom footprint", "source gate reproduction", "build/differential results", "trusted-contract and exclusion list"],
      "commit": "docs: record the newuidmap theory and boundary"
    }
  ]
}
```
