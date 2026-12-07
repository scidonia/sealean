# C source-level JSON parser correctness

The published model-level result at `f901ec9` proves the shipped `json_parse`
against SeaLean's canonical reference by a textual C binding. This roadmap moves
the claim to the actual C translation unit: a source semantics, source-linked
helper bodies, the public entry, and one reproducible evidence record.

The handoff names a local review commit `09494ff` on `review/c-source-proof`
with the C frontend and source checks. That commit is not present in this
checkout or any local object database, so item D reconstructs the checked
frontend and records the missing commit as a prerequisite note. The first
integration merge is the final theorem type and ABI plus one source-linked
`scan_string`/`literal` call.

## Limits and boundary

- Keep the scalar parser, the 30-bit span format, the input bound `n < 2^30`,
  depth 8 and caller tape capacity.
- Make the tape region fully disjoint from the input, including both header
  words, and make the success count observable in the ABI.
- The reference is the existing SeaLean grammar/tokenizer relation; Lean-LLVM
  compatibility is a separate claim unless explicitly proved.
- Stock compilation of the verified C is a separately stated trust assumption;
  no compiled binary correspondence is claimed here.

## Work

| Item | Outcome |
| --- | --- |
| A | Final theorem type and ABI: disjoint input/tape, observable success count, decoder over the returned prefix. |
| D | Checked C frontend/source semantics for the actual translation unit; the five required definitions kernel-check against their models; a changed C store fails. |
| B1 | Source-body theorems for `scan_string` and `literal`. |
| B2 | Source-body theorems for the digit scanner and grammar table. |
| C | `rfc_number` and `scan_token` against their lexical contracts; every accepted lexer path connected. |
| E | Public entry composition: termination, defined behavior, frame, returned count and reference agreement for all admitted inputs. |
| F | Final source-level report and reproducible evidence. |

The chain is serial at the source-semantics foundation: A fixes the ABI, D
builds the checked frontend and source semantics, B1 and B2 are the independent
source-body branches, then C, E and F compose and report.

```json
{
  "version": 2,
  "collector": "dag/c-source-correctness",
  "base": "f901ec9",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "~/.elan/bin/lake build && bash tests/checks/axioms.sh",
  "interfaces": [
    {
      "id": "CABI",
      "name": "shipped C entry and ABI",
      "owner": "A",
      "surface": ["c/json_parser.c", "c/json_parser.h"]
    },
    {
      "id": "SRC",
      "name": "checked C source frontend",
      "owner": "D",
      "surface": ["Sealean/C/Frontend.lean", "Sealean/C/SourceSemantics.lean"]
    },
    {
      "id": "ENTRY",
      "name": "source-level public entry theorem",
      "owner": "E",
      "surface": ["Sealean/Json/CBoundary.lean"]
    }
  ],
  "items": [
    {
      "id": "A",
      "title": "Final contract and ABI",
      "outcome": "The final source-level theorem type and ABI are fixed: input and tape are fully disjoint including both header words, the success count is observable, and the decoder consumes exactly the returned count and initialized prefix.",
      "dependsOn": [],
      "ownedPaths": [
        "c/json_parser.c",
        "c/json_parser.h",
        "Sealean/Examples/ParserFull.lean",
        "Sealean/Examples/ParserSlice.lean",
        "Sealean/Examples/ParserScalars.lean",
        "Sealean/Json/CBoundary.lean",
        "Sealean/Json/CReference.lean",
        "Sealean/Checks.lean",
        "docs/c-json-parser.md",
        "docs/json-correctness.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "remote lake build and tests/checks/axioms.sh",
        "final theorem type and ABI decision recorded",
        "full input/tape disjointness, header, count and decoder theorem",
        "changed C status-store regression and overlap witness"
      ],
      "commit": "c: fix the parser ABI and final theorem type"
    },
    {
      "id": "D",
      "title": "C source frontend and semantics",
      "outcome": "The actual C translation unit and header are elaborated through a checked source-semantics boundary; json_parse, json_lex, json_machine, grammar_step and scan_number kernel-check against their proved models; a changed C branch or store invalidates the source gate.",
      "dependsOn": ["A"],
      "consumes": ["CABI"],
      "ownedPaths": [
        "Sealean/C/Frontend.lean",
        "Sealean/C/SourceSemantics.lean",
        "tools/"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "actual translation unit and header elaboration",
        "kernel equality for the five required definitions",
        "negative changed-store and changed-branch source gates",
        "C target, header expansion, widths, promotions and short-circuit assumptions recorded",
        "missing review commit 09494ff recorded and reconstructed"
      ],
      "commit": "c: check the translation unit against its source semantics"
    },
    {
      "id": "B1",
      "title": "String and literal source bodies",
      "outcome": "scan_string and literal have source-body theorems starting from actual arguments and memory and giving termination, the exact result and frame on the admitted domains.",
      "dependsOn": ["A", "D"],
      "consumes": ["CABI", "SRC"],
      "ownedPaths": [
        "Sealean/C/String.lean",
        "Sealean/C/Literal.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "source-body theorem for scan_string",
        "source-body theorem for literal",
        "invalid, escape and end-of-input cases",
        "remote gate on the final bytes"
      ],
      "commit": "c: prove the string and literal source bodies"
    },
    {
      "id": "B2",
      "title": "Digit scanner and grammar table",
      "outcome": "The digit scanner and grammar table have source-body and modeled-call theorems on their admitted domains, including malformed and boundary cases.",
      "dependsOn": ["A", "D"],
      "consumes": ["CABI", "SRC"],
      "ownedPaths": [
        "Sealean/C/Digit.lean",
        "Sealean/C/GrammarTable.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "digit-scanner source-body theorem",
        "grammar-table source-body theorem",
        "malformed and boundary cases",
        "remote gate on the final bytes"
      ],
      "commit": "c: prove the digit scanner and grammar table"
    },
    {
      "id": "C",
      "title": "Lexical calls",
      "outcome": "rfc_number is proved against its end-index contract and scan_token against its lexical contract; every accepted lexer-kernel use is connected to the checked C calls, including invalid strings, malformed numbers and end of input.",
      "dependsOn": ["B1", "B2"],
      "consumes": ["SRC"],
      "ownedPaths": ["Sealean/C/Lex.lean"],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "rfc_number end-index theorem",
        "scan_token lexical theorem",
        "accepted lexer-kernel path connection",
        "invalid strings, malformed numbers and end-of-input cases",
        "remote gate on the final bytes"
      ],
      "commit": "c: prove the lexical calls"
    },
    {
      "id": "E",
      "title": "Public source entry",
      "outcome": "Every reachable summary step is replaced by a source-semantics call and return; the public theorem starts from the actual C entry, arguments and initial heap and gives termination, defined behavior, frame, returned count, decoded tape and reference agreement for every admitted input, malformed included.",
      "dependsOn": ["A", "C"],
      "consumes": ["CABI", "SRC"],
      "ownedPaths": [
        "Sealean/Json/CBoundary.lean",
        "Sealean/Json/CReference.lean",
        "Sealean/Checks.lean",
        "docs/c-json-parser.md",
        "docs/json-correctness.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "source-level composition theorem at the public entry",
        "universal returning, non-faulting and non-stuck execution clause",
        "input and unrelated caller frame preservation",
        "returned count and decoded tape agreement",
        "invalid, capacity, depth and boundary-offset cases",
        "remote clean gate on the final bytes"
      ],
      "commit": "c: compose the source-level total-correctness theorem"
    },
    {
      "id": "F",
      "title": "Final source-level report",
      "outcome": "One reproducible record names the theorem and type, the exact C/header/target, limits, reference boundary, axioms, compiler/runtime trust, regressions and evidence.",
      "dependsOn": ["E"],
      "consumes": ["ENTRY"],
      "ownedPaths": ["README.md", "docs/"],
      "profile": "Focused",
      "workflow": "build-first",
      "evidence": [
        "theorem, type and axiom report",
        "source and header revision, target data model and limits",
        "reference boundary and compiler trust stated separately",
        "success, invalid, capacity, depth and overlap regressions",
        "reproducible evidence record and final gate"
      ],
      "commit": "docs: report the source-level C JSON parser proof"
    }
  ]
}
```
