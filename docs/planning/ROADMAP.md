# C source-semantics closure

The source-level result at `78a9385` proves `json_parse_c_total_correct` over the
elaborated, summary-backed semantics. This roadmap closes the remaining semantics
gap: execute the shipped C translation unit in an independently specified C
semantics and transport the public ABI theorem. The handoff is
`docs/planning/sealean-c-semantics-closure-handoff-78a9385.md`.

Retained contract: ABI revision 2, input `< 2^30` bytes, nesting depth 8,
caller-owned tape with capacity at least two words and disjoint input/tape,
committed count/prefix, input and caller-frame preservation, SeaLean's canonical
`cReference` policy. The front end may remain trusted if named precisely. No
Lean-LLVM or compiled-binary claim is included.

The header/ABI cleanup lands first so the source artifact is cut against the
final header. S1 then fixes the independent source semantics and theorem type.
S2 and S3 prove the first source call path and the reachable fragment; S4
composes the eight helper transitions; S5 transports the public theorem; S7
publishes the reproducible record. S4's lexer conjunct takes `jsonLexPreTape`,
the prepared-tape precondition: `jsonLexPre` alone admits a tape whose header
words are read-only, and a store cannot make them writable, so S4b carries the
`Compose.lean` correction.

The per-item `commit` fields in the block below are planned squash subjects.
This run delivered each item's own reviewed commits on a branch, so the history
carries those subjects rather than the planned ones.

After the closure, the proof surface is factored. A1 records the repeated proof
idioms and centralises the exact duplicate facts; A2 extracts the memory-frame
and writability/in-bounds invariance layer; A3 adds statement-level triples and
a measure-indexed loop rule and adopts them in the worked contracts. The
verified assessment in `docs/proof-reuse-assessment.md` measures 59 files /
78,415 lines, 103 theorem-kind duplicate groups (206 declarations), 175 `Frame`
occurrences (43 `jsonFrame_`), 226 `inBounds` occurrences over 219 lines, 447
`HaltsTo.step` occurrences over 244 lines, 15 `strongRecOn` sites, 14
`while_rule` occurrences, and `star`/`pointsTo` consumed by
`Sealean/Proofs/Hoare.lean`'s store frame rule.

| Item | Outcome |
| --- | --- |
| S6 | Remove the unused `JSON_MAX_TOKENS` macro, re-pin the source gate, and keep the C ABI/regressions green. |
| S1 | Fix the independent C source semantics (Clight or a restricted semantics) and the final theorem type, source artifact, target model and trust boundary. |
| S2 | Prove the first real source call-and-return path (leading whitespace + `null`) through the source semantics. |
| S3 | Prove the reachable source fragment semantics: types, promotions, literals, arithmetic, short-circuit, indexing, alignment and frame. |
| S4 | Compose the eight helper transitions into source executions with matching returns and caller resumption. |
| S5 | Transport `json_parse_c_total_correct` to the concrete source entry as `shipped_json_parse_c_correct`. |
| S7 | Publish the final theorem, axioms, source/header identity, limits, reference boundary and trusted assumptions. |
| V1 | Re-elaborate the independent reader in the source gate so a cached `Program.olean` cannot stand in for the pinned bytes. |
| V2 | Add a tracked native ABI harness for the ten smoke cases at the closure header, with a failing mutation control. |
| V3 | Reconcile the record and the 9 December north-star review with the closure revision and the new verification coverage. |
| A1 | Record the repeated proof idioms and centralise the duplicated numeric, interpretation, load, run-composition and resume facts. |
| A2 | Extract a memory-frame and writability/in-bounds invariance layer and replace the per-predicate and per-helper instances. |
| A3 | Add statement-level total-correctness triples and a measure-indexed loop rule, and adopt them in the worked contracts. |

```json
{
  "version": 2,
  "amendments": [
    {
      "revision": 2,
      "source": "#proposal",
      "reason": "The lexer call's source precondition must carry the prepared tape, so the interface correction lives in Compose.lean beside HelperRuns.lean",
      "changes": [
        {
          "item": "S4b",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "Sealean/C/Source/HelperRuns.lean"
          ],
          "to": [
            "Sealean/C/Source/HelperRuns.lean",
            "Sealean/C/Source/Compose.lean"
          ],
          "basis": "boundary"
        }
      ]
    },
    {
      "revision": 3,
      "source": "#proposal",
      "reason": "The new gate command must appear in the agent instruction surface, so V3 owns AGENTS.md as well as the record",
      "changes": [
        {
          "item": "V3",
          "field": "ownedPaths",
          "kind": "scope",
          "from": [
            "README.md",
            "docs"
          ],
          "to": [
            "README.md",
            "docs",
            "AGENTS.md"
          ]
        }
      ]
    },
    {
      "revision": 4,
      "source": "#proposal",
      "reason": "The gate coverage is recited in two source-module headers, so the record item owns those comments as well",
      "changes": [
        {
          "item": "V3",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "README.md",
            "docs",
            "AGENTS.md"
          ],
          "to": [
            "README.md",
            "docs",
            "AGENTS.md",
            "Sealean/C/SourceSemantics.lean",
            "Sealean/C/Source/Program.lean"
          ],
          "basis": "boundary"
        }
      ]
    },
    {
      "revision": 5,
      "source": "#proposal",
      "reason": "The remaining duplicated facts in the large JSON modules belong in the shared Facts module, so A2 owns it as well",
      "changes": [
        {
          "item": "A2",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "Sealean/Contracts/Frame.lean",
            "Sealean/C/Source/Compose.lean",
            "Sealean/C/Source/HelperRuns.lean",
            "Sealean/Examples/ParserFull.lean",
            "Sealean/Examples/ParserSlice.lean",
            "Sealean/Examples/ParserScalars.lean",
            "Sealean/Json/CBoundary.lean",
            "Sealean/Examples/Grammar.lean"
          ],
          "to": [
            "Sealean/Contracts/Frame.lean",
            "Sealean/C/Source/Compose.lean",
            "Sealean/C/Source/HelperRuns.lean",
            "Sealean/Examples/ParserFull.lean",
            "Sealean/Examples/ParserSlice.lean",
            "Sealean/Examples/ParserScalars.lean",
            "Sealean/Json/CBoundary.lean",
            "Sealean/Examples/Grammar.lean",
            "Sealean/Proofs/Facts.lean"
          ],
          "basis": "boundary"
        }
      ]
    }
  ],
  "collector": "dag/c-semantics-closure",
  "base": "78a9385",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "~/.elan/bin/lake build && bash tests/checks/axioms.sh && bash tools/check_parser_source.sh --gate && bash tests/checks/abi.sh",
  "interfaces": [
    {
      "id": "SRCSEM",
      "name": "independent source semantics",
      "owner": "S1",
      "surface": [
        "Sealean/C/Source/Program.lean",
        "Sealean/C/Source/Theorem.lean"
      ],
      "consumers": [
        "S2",
        "S3",
        "S4",
        "S5"
      ]
    },
    {
      "id": "FINAL",
      "name": "concrete source entry theorem",
      "owner": "S5",
      "surface": [
        "Sealean/C/Source/Public.lean"
      ],
      "consumers": [
        "S7"
      ]
    }
  ],
  "items": [
    {
      "id": "S6",
      "title": "Header macro and ABI regression cleanup",
      "outcome": "The unused JSON_MAX_TOKENS macro is removed from the public header, the source pins and source gate are re-pinned, and the C API/regression checks stay green.",
      "dependsOn": [],
      "ownedPaths": [
        "c/json_parser.h",
        "Sealean/Examples/ParserFull.lean",
        "Sealean/Examples/ParserSlice.lean",
        "Sealean/Examples/ParserScalars.lean",
        "tools/check_parser_source.sh",
        "docs/c-json-parser.md",
        "docs/json-correctness.md"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "JSON_MAX_TOKENS removed and JSON_MAX_DEPTH/INPUT documented as the ABI",
        "source pins and source gate re-pinned to the final header",
        "C API success/malformed/depth/capacity/boundary regressions",
        "remote lake build, axiom gate and source gate"
      ],
      "commit": "c: remove the unused token macro and re-pin the source gate"
    },
    {
      "id": "S1",
      "title": "Independent source semantics and theorem contract",
      "outcome": "An independent C source semantics (Clight or a restricted semantics defined without Frontend.lowerFunc), the concrete shipped source program, the source judgment, and the final theorem type are fixed with the target model, source/header and trust boundary stated.",
      "dependsOn": [
        "S6"
      ],
      "ownedPaths": [
        "Sealean/C/Source/Syntax.lean",
        "Sealean/C/Source/Typing.lean",
        "Sealean/C/Source/Exec.lean",
        "Sealean/C/Source/Program.lean",
        "Sealean/C/Source/Theorem.lean",
        "docs/c-json-parser.md",
        "docs/json-correctness.md"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "independent source syntax, typing and execution",
        "concrete shipped program and source judgment",
        "final theorem type and source-to-model relation",
        "target data model, source/header, entry and trust boundary"
      ],
      "commit": "c: fix the independent source semantics and theorem contract"
    },
    {
      "id": "S2",
      "title": "First source call-and-return path",
      "outcome": "A real admitted call returns through the source semantics for leading whitespace + null, through both header stores, with the public decode and caller memory relation checked.",
      "dependsOn": [
        "S1"
      ],
      "ownedPaths": [
        "Sealean/C/Source/CallPath.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "source run for a real admitted call",
        "argument bindings, return value, frame and public decode",
        "source-to-core state relation and caller resumption"
      ],
      "commit": "c: prove the first source call path"
    },
    {
      "id": "S3",
      "title": "Reachable source fragment semantics",
      "outcome": "Every reachable source expression and statement form has its target type, promotion, literal, arithmetic, short-circuit, indexing, alignment and frame obligation proved for this translation unit, including early exits.",
      "dependsOn": [
        "S1"
      ],
      "ownedPaths": [
        "Sealean/C/Source/Fragment.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "target types and promotions",
        "literal/arithmetic/short-circuit/index/alignment/frame obligations",
        "every reachable source form and early exit covered"
      ],
      "commit": "c: prove the reachable source fragment"
    },
    {
      "id": "S4",
      "title": "Compose the eight source helper transitions",
      "outcome": "The generic call-site composition, source summary relation, the four deferred metatheorems/step-run infrastructure and witness-level finite helper runs are proved; the universal eight runs are the named residual SourceHelperRuns, discharged by S4b.",
      "dependsOn": [
        "S2",
        "S3"
      ],
      "ownedPaths": [
        "Sealean/C/Source/Compose.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "generic call-site composition consuming a body run",
        "source summary relation and entry CReturns relation",
        "witness-level finite runs for the eight targets and the three non-null site transitions",
        "conditional sourceEntry_halts_of_helper_runs with the named SourceHelperRuns interface"
      ],
      "commit": "c: compose the source helper transitions"
    },
    {
      "id": "S4b",
      "title": "Universal source helper runs",
      "outcome": "SourceHelperRuns is proved universally for the eight reachable helper targets, discharging S4's conditional bridge: every admitted helper call has a finite defined source run returning to its caller with the related state.",
      "dependsOn": [
        "S4"
      ],
      "ownedPaths": [
        "Sealean/C/Source/HelperRuns.lean",
        "Sealean/C/Source/Compose.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "universal finite source runs for the eight helper targets",
        "return/resume, termination and absence of undefined/stuck/divergent runs",
        "discharge of the SourceHelperRuns interface",
        "remote build, axiom and source gates on the final bytes"
      ],
      "commit": "c: prove the universal source helper runs"
    },
    {
      "id": "S5",
      "title": "Transport the public ABI theorem",
      "outcome": "The concrete source entry satisfies shipped_json_parse_c_correct: universal terminated defined returns, frame, returned count and decoded tape, and cReference success/refusal agreement for every admitted call.",
      "dependsOn": [
        "S4",
        "S4b"
      ],
      "ownedPaths": [
        "Sealean/C/Source/Public.lean",
        "Sealean/Json/CBoundary.lean",
        "Sealean/Checks.lean",
        "docs/c-json-parser.md",
        "docs/json-correctness.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "shipped_json_parse_c_correct over the concrete source program",
        "public decoder count/status/tape agreement",
        "cReference success and refusal agreement",
        "final source mutation/negative gate"
      ],
      "commit": "c: transport the public source ABI theorem"
    },
    {
      "id": "S7",
      "title": "Final source-semantics report",
      "outcome": "One reproducible record states the exact source semantics, theorem/type, axioms, source and header, target model, limits, reference boundary and every remaining trusted assumption.",
      "dependsOn": [
        "S5"
      ],
      "ownedPaths": [
        "README.md",
        "docs"
      ],
      "profile": "Focused",
      "workflow": "build-first",
      "evidence": [
        "theorem, axioms and source identity",
        "limits and reference boundary",
        "trusted parser/runtime/compiler assumptions stated separately",
        "reproduction commands and final gate"
      ],
      "commit": "docs: report the source-semantics closure"
    },
    {
      "id": "V1",
      "title": "Gate the independent reader",
      "outcome": "The source gate re-elaborates Sealean/C/Source/Program.lean on the pinned C and header bytes, so a cached elaboration cannot stand in for the emitted program; a C-body mutation with updated digest pins fails the gate through the reader's controls.",
      "dependsOn": [],
      "ownedPaths": [
        "tools/check_parser_source.sh"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "gate and negative modes name and re-elaborate Sealean/C/Source/Program.lean",
        "a mutated C body with updated digest pins is rejected from the reader, not a cache",
        "green gate at the closure header"
      ],
      "commit": "tools: re-elaborate the independent reader in the source gate"
    },
    {
      "id": "V2",
      "title": "Tracked native ABI smoke harness",
      "outcome": "A tracked harness compiles the pinned C with a stock C compiler and runs the success, malformed, invalid-UTF-8, empty, exact-capacity, insufficient-capacity and depth-limit cases, asserting the returned status, both header words, committed-prefix initialization, input preservation and out-of-tape sentinels.",
      "dependsOn": [],
      "ownedPaths": [
        "tests/abi/",
        "tests/checks/abi.sh"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "ten cases pass at the closure header under -O2 -Wall -Wextra -Werror",
        "a deliberate ABI mutation fails the harness",
        "the command is reproducible from the repository"
      ],
      "commit": "tests: run the shipped C ABI smoke harness"
    },
    {
      "id": "V3",
      "title": "Reconcile the closure record and north-star review",
      "outcome": "The record states the gate's reader coverage and the tracked ABI harness, and the 9 December north-star review carries a dated status note naming the closure revision and the two verification facts it predated.",
      "dependsOn": [
        "V1",
        "V2"
      ],
      "ownedPaths": [
        "README.md",
        "docs",
        "AGENTS.md",
        "Sealean/C/SourceSemantics.lean",
        "Sealean/C/Source/Program.lean"
      ],
      "profile": "Focused",
      "workflow": "build-first",
      "evidence": [
        "reproduction and gate coverage stated accurately",
        "north-star review carries its dated status note",
        "final gate including the ABI harness"
      ],
      "commit": "docs: record the gate coverage and native ABI harness"
    },
    {
      "id": "A1",
      "title": "Proof-reuse assessment and shared facts",
      "outcome": "A tracked assessment records the repeated proof idioms with counts and anchors, and the duplicated numeric, interpretation, load, run-composition and resume facts live once in Sealean/Proofs/Facts.lean with their call sites migrated.",
      "dependsOn": [],
      "ownedPaths": [
        "Sealean/Proofs/Facts.lean",
        "docs/proof-reuse-assessment.md",
        "Sealean/Proofs/While.lean",
        "Sealean/Examples/Skip.lean",
        "Sealean/Examples/Number.lean",
        "Sealean/Examples/String.lean",
        "Sealean/Examples/Literal.lean",
        "Sealean/Examples/Grammar.lean",
        "Sealean/Examples/ParserScalars.lean",
        "Sealean/C/Lex.lean",
        "Sealean/C/String.lean",
        "Sealean/C/SourceSemantics.lean"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "assessment page with the duplicate groups, frame/inBounds counts and anchors",
        "Facts module with the shared declarations",
        "migrated call sites and no local copy left in the owned files",
        "remote build, axiom gate and source gate"
      ],
      "commit": "proofs: share the repeated facts and record the reuse assessment"
    },
    {
      "id": "A2",
      "title": "Frame and invariance layer",
      "outcome": "Sealean/Contracts/Frame.lean states memory agreement outside a region and proves preservation for store, step, run and halt, plus writability and in-bounds invariance; the jsonFrame_* and per-helper invariance lemmas that are instances are replaced, and the remaining duplicated facts in the large JSON modules are migrated.",
      "dependsOn": [
        "A1"
      ],
      "ownedPaths": [
        "Sealean/Contracts/Frame.lean",
        "Sealean/C/Source/Compose.lean",
        "Sealean/C/Source/HelperRuns.lean",
        "Sealean/Examples/ParserFull.lean",
        "Sealean/Examples/ParserSlice.lean",
        "Sealean/Examples/ParserScalars.lean",
        "Sealean/Json/CBoundary.lean",
        "Sealean/Examples/Grammar.lean",
        "Sealean/Proofs/Facts.lean"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "generic frame relation and preservation lemmas",
        "replaced per-predicate and per-helper instances",
        "no public contract statement changed",
        "remote build, axiom gate and source gate"
      ],
      "commit": "proofs: extract the frame and invariance layer"
    },
    {
      "id": "A3",
      "title": "Statement triples and loop rule",
      "outcome": "A statement-level total-correctness triple over HaltsTo with skip, sequence, assignment/store and frame rules absorbs the manual step chains, a measure-indexed loop rule generalises the existing while rule, and the worked contracts adopt both.",
      "dependsOn": [
        "A2"
      ],
      "ownedPaths": [
        "Sealean/Proofs/Hoare.lean",
        "Sealean/Proofs/While.lean",
        "Sealean/Examples/StoreByte.lean",
        "docs/c-semantics.md"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "triple definition and statement rules including the frame rule",
        "StoreByte re-proved through the triple",
        "loop rule adopted by one existing loop proof",
        "remote build, axiom gate and source gate"
      ],
      "commit": "proofs: add statement triples and a loop rule"
    }
  ]
}
```

## Safety-law programme

The safety-law programme asks whether the model can state and prove the kinds
of laws that exclude memory-corruption bugs, rather than verify a known fix.
Its laws are model-level statements about the admitted C execution under its
admissions and named trust boundaries; `docs/safety.md` is their record and the
record of the SQLite btree case.

The claim is bounded. Compiler and ABI correspondence, binary behaviour, the
OS, allocator and Python runtime, concurrency, I/O and crash behaviour,
attacker reachability, exploit construction, and logic or authentication
properties are outside the model and are not claimed. The btree case's theorem
`decodeSafetyClaim` is over the model's page domain, and its native route is an
access-level observation under the recorded allocation shapes rather than a
claim about a binary or an exploit.

## C work - semantics fidelity, front end and oracle

The C-work programme followed the safety-law programme. Items C1-C6 are
delivered and merged, and C7 records the programme; see
[ROADMAP.c-work.md](ROADMAP.c-work.md) for the work breakdown and
[../c-work.md](../c-work.md) for the record and its residuals. C1 closes the
btree model gaps and re-proves `DecodeSafetyClaim` over big-endian varints, the
recorded read set and the four-byte cell-size clamp. C2 packs the OCaml
Cerberus Cabs bridge, C3 vendors the fork's generated Cabs types and builds the
Lean lexer/parser, C4 translates the parsed Cabs into `Sealean.C.Source`, C5
differentially tests the admitted units, and C6 expands the admitted subset and
its coverage.

The boundary is that the admitted subset is translated into the source
semantics and tested, not proved: the kernel theorems are about the emitted
`Sealean.C.Source` terms, the translation is tested, and no compiler, binary,
ABI, exploit or reachability correspondence is claimed. The component records
are [c-frontend.md](c-frontend.md), [lean-c-parser.md](lean-c-parser.md),
[c-coverage.md](c-coverage.md), [cerberus-oracle.md](cerberus-oracle.md) and
[../safety.md](../safety.md).

## newuidmap authorization theory

The newuidmap programme (N0–N14, [ROADMAP.newuidmap.md](ROADMAP.newuidmap.md))
delivered a model-level theory of UID-map authorization: the `Covers`/`Authorized`
policy, the pinned conversion and serializer, the allocation and extern contracts,
the file-backend scan, the verifier and write request at the model's `write_full`
step, the pilot composition, and the `/etc/subuid` parse and owner resolution. The
pinned source is shadow-utils `038dee1d`; the record is
[../newuidmap.md](../newuidmap.md). The model chain is Lean over the model's
definitions; the refinement below holds at its trusted-transcription boundary, and
compiler, binary, ABI, linker, kernel and NSS correspondence stays excluded.

## newuidmap refinement programme (scope decision)

The model-level theory above is extended, by this explicit scope decision, to a
C-to-model refinement of the pinned `newuidmap` binary's source closure. For
every admitted input, the pinned shadow-utils source (`038dee1d`), executed
under SeaLean's C semantics, must yield the theory's observable at the model's
`write_full` Step: the accepted row list, the serialized bytes, and the
accept/reject decision (no write request on rejection or on a reachable
allocation failure). The quantification is over all admitted inputs; the
existing 41/23-row differential corpus is regression fixtures only and is not
the evidence.

The refinement admits real C through a Clang frontend used as a trusted parser:
the preprocessed units' Clang AST is imported into SeaLean's C syntax, and the
typing, execution and kernel remain SeaLean's. The configuration is the declared
profile in [newuidmap-source-pin.md](newuidmap-source-pin.md); the link closure
is the actual `newuidmap` link (`newuidmap.c` plus the libshadow units), not the
theory's helper closure.

Explicitly excluded, and unchanged by this decision: compiler, binary, ABI,
machine-code and linker correspondence; kernel application of a mapping; the
NSS plugin; live/`commonio` store equality; and the numeric-login-name
grant/refusal correspondence unless a later item closes it. The libc and syscall
interface is a trusted contract layer enumerated in the record. This paragraph
is the scope decision this file requires for a correspondence claim; the
programme is [ROADMAP.newuidmap-refinement.md](ROADMAP.newuidmap-refinement.md).

### Delivery status

The refinement programme is delivered (R0–R8). Sections 13–19 of
[../newuidmap.md](../newuidmap.md) state the all-input refinement theorem at its
trusted-transcription boundary — the agreement between each Lean transcription and
its admitted typed IR body is a named premise, not a theorem, so the source-level
reading, including this section's "executed under SeaLean's C semantics", holds
only through that premise — and its axioms, the admission gate reproduction, the
trusted contracts and assumptions,
the corpus demoted to regression fixtures, and the revised exclusions; the item
pages [newuidmap-refinement-admission.md](newuidmap-refinement-admission.md) and
its sibling item pages under `docs/planning/newuidmap-refinement-*.md` are
normative for their own statements. The gates are
`tests/newuidmap/refinement/admission/run.sh` (modes `--closure`, `--registry`,
`--negative`, `--witness`, `--import`, `--docs`),
`tests/newuidmap/refinement/units/run.sh`,
`tests/newuidmap/refinement/pilot/run.sh` and
`tests/newuidmap/refinement/env/run.sh`; none is part of `lake build`. The
numeric-login-name correspondence stays excluded: the environment refinement
narrows it to the non-numeric regime with a proved two-sided counterexample
(record section 14.3), so it is bounded rather than closed. This status adds no correspondence class and does not change the scope decision above.

## newuidmap C-semantics bridge (scope decision)

The delivered refinement states its all-input theorem at a trusted-transcription
boundary: the agreement between each Lean transcription and its admitted typed IR
body is a premise, so the source-level reading - "executed under SeaLean's C
semantics" - holds only through that premise (see the delivery status above).

This decision authorises the next programme: re-state the refinement over the
toolkit's C operational semantics. For every admitted input, the C source
executed by SeaLean's C semantics (`Sealean.C.Source` terms and executor, and the
relational `Sealean.Semantics` execution) must yield the model's observable at
the same boundary (the accepted rows, the `Covers` decision, the request bytes,
the `write_full` `Step`, the flow decision). The admission's separate IR executor
is unified with that semantics or proved a refinement of it; the transcription
premise is replaced by proved bridges, and any retained transcription is a proof
device proved equal to the semantics at the observable.

The trusted layer remains: the extern contracts enumerated in the record, the
semantics' own machine model, and Clang as a trusted parser. Explicitly excluded
and unchanged: compiler, binary, ABI, machine-code and linker correspondence;
kernel application of a mapping; the NSS plugin; live and `commonio` store
equality; and the numeric-login-name grant/refusal correspondence, which stays
bounded by the proved two-sided counterexample. This paragraph is the scope
decision this file requires for the stronger correspondence claim; the programme
is [ROADMAP.newuidmap-semantics.md](ROADMAP.newuidmap-semantics.md).

### Delivery status

The programme's S0–S6 items and the D1–D5 execution and publication items are
delivered, and sections 13–19 of [../newuidmap.md](../newuidmap.md) record them;
the item pages [newuidmap-semantics.md](newuidmap-semantics.md) and its sibling
item pages under `docs/planning/newuidmap-semantics-*.md` are normative for their
own statements. The delivered result is the reference
decision (execution over the source relation `SStep`), S1's executor-refinement
branch — the admitted typed IR retained as the executable, with the
executor-refinement predicate `ExecutorRefines` (returned value only) stated and
inhabited at its witness `executorRefines_witness`, not unified with the
relation — the whole-closure replay
gate and the 27-kind coverage ladder with 11 `executed`, 15 `frontend-gap` and
one `residual` (`atomic-expr`), the conditional per-unit bridges S2–S5 under
T9–T13, S6's per-unit-boundary flow composition with its obstructions O1–O3, and
this record.

The transcription premise is not replaced. It stands at T3 and is narrowed at
those boundaries under the enumerated interface and heap premises — S2's backend
interface, S3's transfer premises, S5's projection and S1's value-only
observable — and the remaining gaps of §18.1 (X2–X6, with X1 recorded as
repaired history), including the narrowed typed census, remain the execution
successor's: no whole-body execution of a closure function and no raw execution
of `main` is proved. The exclusions above are unchanged. The published direct
typed-semantics write-request boundary is D5's
(`Sealean/Newuidmap/Bridge/Publication.lean`), recorded in
[newuidmap-semantics-final.md](newuidmap-semantics-final.md); no consumer
required relational reconciliation, so it is not claimed.

The gates are `tests/newuidmap/bridge/*/run.sh` (nine harnesses),
`tests/frontend/semantics-coverage/run.sh` (its `--ladder`, `--replay`,
`--docs` and `--axioms` modes), and the refinement gates
`tests/newuidmap/refinement/admission/run.sh` with
`tests/newuidmap/refinement/{units,pilot,env}/run.sh`; none is part of
`lake build`. This status adds no correspondence class and does not change the
scope decision above.
