# C JSON parser correctness DAG

The deliverable is a scalar JSON parser written in C, with a Lean theorem about
execution of the exact shipped C entry point. For every call admitted by the C
buffer contract, the call terminates, is fault-free, respects caller memory, and
produces the specified result. On success the source-backed tape decodes and its
token spans agree with the reference; refusal and limit outcomes follow the
reference policy. The starting point is the completed model-side JSON work at
`bbd6d89` plus the handoff in
`docs/sealean-c-json-parser-handoff-09d80ca.md`.

The work is split by the real proof boundary:

- **Semantics.** Repair assignment scope and prove the step relation is exactly
  the computable step function, with terminal determinism and a
  `SatisfiesTotal → Verified` package.
- **First source-linked slice.** Check in the parser translation unit, bind the
  proof to the shipped entry, and prove whitespace plus `null` from entry to
  returned observation, including a tape record, extent, invalid input and a
  limit return.
- **Scalar values.** Strings and escapes, UTF-8/Unicode policy, numbers and
  literals, over the same bounded cursor.
- **Containers.** Arrays, objects, the explicit nesting stack, trailing input,
  limits and precedence, and the full parser.
- **C call boundary.** The final theorem names the shipped entry, starts from its
  actual arguments and initial heap, and composes the execution theorem with the
  reference contract. Lean-LLVM field equalities are named premises, not
  invented facts.
- **Report.** Exact theorem, transitive axioms, source revision, data model and
  the trusted boundary.

The parser source is one translation unit shared by the three proof slices; the
chain is intentionally serial, because each proof slice supplies the premise the
next one consumes. Later items extend the source only after the previous slice
has landed and re-check the earlier slice's source binding.

```json
{
  "version": 2,
  "amendments": [
    {
      "revision": 2,
      "source": "#proposal",
      "reason": "C2 must re-elaborate C1's source-length binding after extending the C unit; ParserSlice is shared only for the heartbeat bound",
      "changes": [
        {
          "item": "C2",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "c/json_parser.c",
            "Sealean/Examples/ParserScalars.lean",
            "tools/check_parser_source.sh"
          ],
          "to": [
            "c/json_parser.c",
            "Sealean/Examples/ParserScalars.lean",
            "tools/check_parser_source.sh",
            "Sealean/Examples/ParserSlice.lean"
          ],
          "basis": "shared-surface"
        }
      ]
    },
    {
      "revision": 3,
      "source": "#proposal",
      "reason": "the full parser extends the C unit; the earlier source-bound slices must be rebound inside this item",
      "changes": [
        {
          "item": "C3",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "c/json_parser.c",
            "Sealean/Examples/ParserFull.lean",
            "tools/check_parser_source.sh"
          ],
          "to": [
            "c/json_parser.c",
            "Sealean/Examples/ParserFull.lean",
            "tools/check_parser_source.sh",
            "Sealean/Examples/ParserSlice.lean",
            "Sealean/Examples/ParserScalars.lean"
          ],
          "basis": "shared-surface"
        }
      ]
    }
  ],
  "collector": "dag/c-json-parser",
  "base": "bbd6d89",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "~/.elan/bin/lake build && bash tests/checks/axioms.sh",
  "interfaces": [
    {
      "id": "DET",
      "name": "deterministic step relation",
      "owner": "S1",
      "surface": [
        "Sealean/Semantics/Step.lean",
        "Sealean/Semantics/Run.lean"
      ]
    },
    {
      "id": "CABI",
      "name": "shipped C parser entry and buffer contract",
      "owner": "C1",
      "surface": [
        "c/json_parser.c",
        "Sealean/Examples/ParserSlice.lean"
      ]
    },
    {
      "id": "CBOUND",
      "name": "C call-boundary theorem and reference premise",
      "owner": "C4",
      "surface": [
        "Sealean/Json/CBoundary.lean"
      ]
    }
  ],
  "settlements": [
    {
      "interface": "DET",
      "commit": "a771a3c",
      "reason": "deterministic semantics landed"
    },
    {
      "interface": "CABI",
      "commit": "0b67cae",
      "reason": "source-bound parser slice landed"
    },
    {
      "interface": "CBOUND",
      "commit": "c384468",
      "reason": "final C entry boundary landed"
    }
  ],
  "items": [
    {
      "id": "S1",
      "title": "Deterministic semantics and assignment scope",
      "outcome": "Heap assignment is admitted only through nonlocal lvalues, the relational step is exactly the computable step function including continuation unwinding, terminal outcomes are determined, and a total-correctness proof packages as Verified. The scanner regression cannot reach addressOfLocal.",
      "dependsOn": [],
      "ownedPaths": [
        "Sealean/Semantics/Step.lean",
        "Sealean/Semantics/Run.lean",
        "Sealean/Semantics/Eval.lean",
        "Sealean/Examples/Skip.lean"
      ],
      "overlap": "serialize",
      "order": 1,
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "Step s o iff stepFun s = o, including continuation unwinding",
        "terminal-outcome determinism",
        "SatisfiesTotal to Verified package",
        "scanner fault-free regression over the fixed assignment rules",
        "axiom report"
      ],
      "commit": "semantics: restrict heap assignment and prove determinism"
    },
    {
      "id": "C1",
      "title": "Parser source and first source-linked slice",
      "outcome": "The shipped scalar parser translation unit and its entry contract are checked in, the proof is bound to that exact source by a reproducible source check, and whitespace followed by null is proved from entry to a returned observation with a tape record and output extent, plus one invalid return and one limit return. A source edit that invalidates the binding fails the check.",
      "dependsOn": [
        "S1"
      ],
      "consumes": [
        "DET"
      ],
      "ownedPaths": [
        "c/json_parser.c",
        "c/json_parser.h",
        "Sealean/Examples/ParserSlice.lean",
        "tools/check_parser_source.sh"
      ],
      "overlap": "serialize",
      "order": 1,
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "source hash and entry identity check",
        "entry-to-return whitespace/null theorem",
        "tape record and output extent",
        "invalid input and limit return",
        "negative source-change check",
        "axiom report"
      ],
      "commit": "c: prove the first parser slice from the shipped source"
    },
    {
      "id": "C2",
      "title": "Scalar values",
      "outcome": "The parser consumes strings with escapes and strict UTF-8/Unicode policy, numbers and literals over the bounded cursor, matches the reference grammar on those arms, and stays within the input and output extents.",
      "dependsOn": [
        "C1"
      ],
      "consumes": [
        "DET",
        "CABI"
      ],
      "ownedPaths": [
        "c/json_parser.c",
        "Sealean/Examples/ParserScalars.lean",
        "tools/check_parser_source.sh",
        "Sealean/Examples/ParserSlice.lean"
      ],
      "overlap": "serialize",
      "order": 2,
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "string, escape and UTF-8 arms",
        "number and literal arms",
        "grammar agreement on scalar values",
        "earlier slice source binding re-checked",
        "extent and frame preservation",
        "axiom report"
      ],
      "commit": "c: prove scalar JSON values"
    },
    {
      "id": "C3",
      "title": "Containers and full parser",
      "outcome": "The parser consumes arrays and objects with an explicit bounded nesting stack and rejects trailing input, with limits and precedence following the reference policy. The full scalar parser is total, fault-free and returns the reference observation on every admitted input.",
      "dependsOn": [
        "C2"
      ],
      "consumes": [
        "DET",
        "CABI"
      ],
      "ownedPaths": [
        "c/json_parser.c",
        "Sealean/Examples/ParserFull.lean",
        "tools/check_parser_source.sh",
        "Sealean/Examples/ParserSlice.lean",
        "Sealean/Examples/ParserScalars.lean"
      ],
      "overlap": "serialize",
      "order": 3,
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "array and object arms with a nesting-stack invariant",
        "trailing-input refusal",
        "limit and precedence policy",
        "full-parser total correctness",
        "earlier slice source bindings re-checked",
        "writes remain in the output and scratch regions",
        "axiom report"
      ],
      "commit": "c: prove the full scalar JSON parser"
    },
    {
      "id": "C4",
      "title": "C call boundary and reference agreement",
      "outcome": "The final theorem names the shipped C entry and starts from its actual arguments and initial heap; every admitted call terminates, is fault-free and returns consistently. On success the decoded tape and ordered token spans agree with the reference, and refusal status and public error fields follow the reference contract. Lean-LLVM field equalities enter only as named premises.",
      "dependsOn": [
        "C3"
      ],
      "consumes": [
        "CABI"
      ],
      "ownedPaths": [
        "Sealean/Json/CBoundary.lean",
        "Sealean/Json/CReference.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "entry-to-return theorem over the shipped arguments and heap",
        "fault-freedom and terminal consistency",
        "decoded tape and token-span agreement under the named reference premise",
        "refusal status and payload agreement",
        "axiom report"
      ],
      "commit": "json: compose the C parser at the call boundary"
    },
    {
      "id": "C5",
      "title": "Final artifact and report",
      "outcome": "The final report names the exact theorem, source revision, data model, transitive axiom set and trusted boundary; the repository gate covers the new theorems, and a clean build reproduces the checked source-to-model link.",
      "dependsOn": [
        "C4"
      ],
      "consumes": [
        "CBOUND"
      ],
      "ownedPaths": [
        "docs/c-json-parser.md",
        "Sealean/Checks.lean",
        "README.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "clean build and consolidated axiom report",
        "source and artifact identity",
        "documented trusted assumptions",
        "one evidence row per item"
      ],
      "commit": "docs: report the C JSON parser proof"
    }
  ]
}
```
