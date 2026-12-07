# C JSON parser: arbitrary input length

The shipped C parser proves the reference parser at a pinned depth and capacity,
but it still refuses every input longer than eight bytes with `inputTooLong`.
That refusal is a compile-time guard, not a property of the lexer or the
structural machine. This roadmap removes the input-length cap while keeping the
public depth and capacity policy explicit, then composes the general result at
the shipped entry and records the final trust boundary.

## Decisions

- The public contract covers every input length admitted by the caller's
  buffer and tape capacity.
- The nine-level nesting stack stays a public depth limit of 8, stated in the
  theorem and the ABI; it is not silently removed.
- Capacity remains the caller's `cap`; the record budget is `cap - 2`.
- The reference is the JSON tokenizer and structural machine over the SeaLean C
  semantics, not Lean-LLVM. No Lean-LLVM equality is assumed.
- The C source remains a checked, source-bound artifact; this roadmap does not
  claim a compiled binary or a compiler frontend.

## Work

The chain is intentionally serial: C7 composes the theorem C6 proves, and C8
reports the accepted result. C6 and C7 do not share a live proof module at the
same time.

| Item | Outcome |
| --- | --- |
| C6 | The eight-byte input refusal is gone; the C lexer and machine are proved for arbitrary input lengths at depth 8 and caller capacity. |
| C7 | The arbitrary-input theorem is composed at the shipped `json_parse`, with status, tape and refusal policy stated for every admitted call. |
| C8 | The final report states the theorem, axiom set, limits, source identity and trusted boundary, and the final gate is green. |

```json
{
  "version": 2,
  "collector": "dag/c-json-unbounded",
  "base": "3111f4c",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "~/.elan/bin/lake build && bash tests/checks/axioms.sh",
  "interfaces": [
    {
      "id": "CJSON",
      "name": "C JSON parser entry contract",
      "owner": "C6",
      "surface": ["Sealean/Json/CBoundary.lean"]
    }
  ],
  "items": [
    {
      "id": "C6",
      "title": "Arbitrary input length",
      "outcome": "The shipped C lexer and machine accept every input length admitted by the caller's tape capacity at depth 8; no length alone returns inputTooLong; the reference status and token prefix are proved for arbitrary byte arrays.",
      "dependsOn": [],
      "ownedPaths": [
        "c/json_parser.c",
        "c/json_parser.h",
        "Sealean/Examples/ParserFull.lean",
        "Sealean/Examples/ParserSlice.lean",
        "Sealean/Examples/ParserScalars.lean",
        "Sealean/Examples/Grammar.lean",
        "Sealean/Examples/FullGrammar.lean",
        "Sealean/Checks.lean",
        "docs/c-json-parser.md",
        "docs/json-correctness.md",
        "tools/check_parser_source.sh"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "remote lake build and tests/checks/axioms.sh",
        "theorem over arbitrary bs.length at depth 8 and caller cap",
        "C source check binds the guard removal to the proof",
        "regression: an input longer than 8 bytes no longer returns inputTooLong"
      ],
      "commit": "c: remove the input-length refusal and prove arbitrary input"
    },
    {
      "id": "C7",
      "title": "Entry composition for all input lengths",
      "outcome": "The shipped entry theorem starts from the actual arguments and initial heap and covers every admitted input length; success, invalidity, capacity and depth outcomes match the reference policy, and the C-specific premise is discharged at cReference.",
      "dependsOn": ["C6"],
      "consumes": ["CJSON"],
      "ownedPaths": [
        "Sealean/Json/CBoundary.lean",
        "Sealean/Json/CReference.lean",
        "Sealean/Examples/ParserFull.lean",
        "Sealean/Checks.lean",
        "docs/c-json-parser.md",
        "docs/json-correctness.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "remote lake build and tests/checks/axioms.sh",
        "jsonParse_entry_correct is unconditional at cReference",
        "invalid JSON, capacity, depth and arbitrary-length success cases",
        "the final theorem names the shipped json_parse"
      ],
      "commit": "json: compose the arbitrary-length C parser at its entry"
    },
    {
      "id": "C8",
      "title": "Final C proof report",
      "outcome": "A reader can reproduce the theorem, its axiom report, the exact C source and limits, the reference boundary and the trusted assumptions; the final gate is green.",
      "dependsOn": ["C6", "C7"],
      "ownedPaths": ["README.md", "docs/"],
      "profile": "Focused",
      "workflow": "build-first",
      "evidence": [
        "documented theorem, axioms, limits and trust boundary",
        "source check and remote final gate recorded",
        "no unresolved gap claimed as proved"
      ],
      "commit": "docs: report the arbitrary-input C JSON parser proof"
    }
  ]
}
```
