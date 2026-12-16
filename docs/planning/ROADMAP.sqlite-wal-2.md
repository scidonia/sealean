# SQLite WAL verification — phase 2

Phase 1 (A, B, C) is the pin, the independent specification and the semantics
audit; C's verdict is in `docs/planning/wal-semantics-audit.md`. Phase 1 prerequisites are prose, not edges: D and E need A's landed pin
and C's audit; F needs A and B; G needs B and D. Phase 2 admits
the two bodies and proves P1, P2 and P3. Every missing C language surface is
closed by extending `Sealean/C/Source/{Syntax,Typing,Exec}` (and `Core` where
the normative statement surface needs it), with `docs/c-semantics.md` updated;
no construct is narrowed away. Target/ABI and libc/builtin facts stay in the
trust ledger.

| Item | Outcome |
| --- | --- |
| D | Emit and typecheck the checksum body; the first pair keeps its read address, cursor increment and updated word; all three loop paths admitted. |
| E | Emit and typecheck the decoder and its helper closure: struct/arrow lvalues, address-of, deref stores, expression calls, memcpy/bswap/memcmp. |
| F | Native reference checks over the pinned static functions, compared with B's vectors. |
| G | Prove P1: the checksum helper's total correctness, output words and frame. |
| H | Prove P2: the decoder's exit table, exact outputs and frame. |
| I | Prove P3: the accepted-prefix corollary over complete frames. |
| J | Verify and package: gates, axiom audit, source identity, trust statement. |

```json
{
  "version": 2,
  "amendments": [
    {
      "revision": 2,
      "source": "#proposal",
      "reason": "Adding STy.u32 makes the five exhaustive cases blocks in Fragment.lean non-exhaustive; the mechanical u32 arms belong to the same source extension, so D owns the file for those arms",
      "changes": [
        {
          "item": "D",
          "field": "ownedPaths",
          "kind": "scope",
          "from": [
            "Sealean/C/Source/Syntax.lean",
            "Sealean/C/Source/Typing.lean",
            "Sealean/C/Source/Exec.lean",
            "Sealean/C/Source/Program.lean",
            "Sealean/Sqlite/Wal/Program.lean",
            "docs/c-semantics.md"
          ],
          "to": [
            "Sealean/C/Source/Syntax.lean",
            "Sealean/C/Source/Typing.lean",
            "Sealean/C/Source/Exec.lean",
            "Sealean/C/Source/Program.lean",
            "Sealean/Sqlite/Wal/Program.lean",
            "docs/c-semantics.md",
            "Sealean/C/Source/Fragment.lean"
          ]
        }
      ]
    },
    {
      "revision": 3,
      "source": "#proposal",
      "reason": "The source type/expression extension changes the reader-facing entry and JSON semantics pages; D's wiki stage must keep them current, so those two documentation surfaces are shared with D",
      "changes": [
        {
          "item": "D",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "Sealean/C/Source/Syntax.lean",
            "Sealean/C/Source/Typing.lean",
            "Sealean/C/Source/Exec.lean",
            "Sealean/C/Source/Program.lean",
            "Sealean/Sqlite/Wal/Program.lean",
            "docs/c-semantics.md",
            "Sealean/C/Source/Fragment.lean"
          ],
          "to": [
            "Sealean/C/Source/Syntax.lean",
            "Sealean/C/Source/Typing.lean",
            "Sealean/C/Source/Exec.lean",
            "Sealean/C/Source/Program.lean",
            "Sealean/Sqlite/Wal/Program.lean",
            "docs/c-semantics.md",
            "Sealean/C/Source/Fragment.lean",
            "README.md",
            "docs/c-json-parser.md"
          ],
          "basis": "shared-surface"
        }
      ]
    },
    {
      "revision": 4,
      "source": "#proposal",
      "reason": "E's new array/struct types force the Fragment exhaustiveness arms, and its new SExpr/SLValue constructors force the census walkers in D's WAL module to traverse them; both are mechanical arms on shared surfaces",
      "changes": [
        {
          "item": "E",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "Sealean/C/Source/Syntax.lean",
            "Sealean/C/Source/Typing.lean",
            "Sealean/C/Source/Exec.lean",
            "Sealean/C/Source/Program.lean",
            "Sealean/Sqlite/Wal/Decoder.lean",
            "docs/c-semantics.md"
          ],
          "to": [
            "Sealean/C/Source/Syntax.lean",
            "Sealean/C/Source/Typing.lean",
            "Sealean/C/Source/Exec.lean",
            "Sealean/C/Source/Program.lean",
            "Sealean/Sqlite/Wal/Decoder.lean",
            "docs/c-semantics.md",
            "Sealean/C/Source/Fragment.lean",
            "Sealean/Sqlite/Wal/Program.lean"
          ],
          "basis": "boundary"
        }
      ]
    },
    {
      "revision": 5,
      "source": "#proposal",
      "reason": "The decoder's sqlite3Get4byte branch needs a real addressable local and memcpy; the handoff requires modelling it, so E owns the computable step function and its equivalence proof in Compose.lean",
      "changes": [
        {
          "item": "E",
          "field": "ownedPaths",
          "kind": "scope",
          "from": [
            "Sealean/C/Source/Syntax.lean",
            "Sealean/C/Source/Typing.lean",
            "Sealean/C/Source/Exec.lean",
            "Sealean/C/Source/Program.lean",
            "Sealean/Sqlite/Wal/Decoder.lean",
            "docs/c-semantics.md",
            "Sealean/C/Source/Fragment.lean",
            "Sealean/Sqlite/Wal/Program.lean"
          ],
          "to": [
            "Sealean/C/Source/Syntax.lean",
            "Sealean/C/Source/Typing.lean",
            "Sealean/C/Source/Exec.lean",
            "Sealean/C/Source/Program.lean",
            "Sealean/Sqlite/Wal/Decoder.lean",
            "docs/c-semantics.md",
            "Sealean/C/Source/Fragment.lean",
            "Sealean/Sqlite/Wal/Program.lean",
            "Sealean/C/Source/Compose.lean"
          ]
        }
      ]
    },
    {
      "revision": 6,
      "source": "#proposal",
      "reason": "declCell and externOk make the universal Frame writable/inBounds and returning-memory theorems false; the statements must carry their true non-allocating/non-extern hypotheses, and the two consumers need the premise discharged, so E owns Frame and those consumer sites",
      "changes": [
        {
          "item": "E",
          "field": "ownedPaths",
          "kind": "scope",
          "from": [
            "Sealean/C/Source/Syntax.lean",
            "Sealean/C/Source/Typing.lean",
            "Sealean/C/Source/Exec.lean",
            "Sealean/C/Source/Program.lean",
            "Sealean/Sqlite/Wal/Decoder.lean",
            "docs/c-semantics.md",
            "Sealean/C/Source/Fragment.lean",
            "Sealean/Sqlite/Wal/Program.lean",
            "Sealean/C/Source/Compose.lean"
          ],
          "to": [
            "Sealean/C/Source/Syntax.lean",
            "Sealean/C/Source/Typing.lean",
            "Sealean/C/Source/Exec.lean",
            "Sealean/C/Source/Program.lean",
            "Sealean/Sqlite/Wal/Decoder.lean",
            "docs/c-semantics.md",
            "Sealean/C/Source/Fragment.lean",
            "Sealean/Sqlite/Wal/Program.lean",
            "Sealean/C/Source/Compose.lean",
            "Sealean/Contracts/Frame.lean",
            "Sealean/Proofs/Hoare.lean",
            "Sealean/Examples/ParserSlice.lean"
          ]
        }
      ]
    },
    {
      "revision": 7,
      "source": "#proposal",
      "reason": "The run-level frame lemmas are false once declCell can allocate; the cell-free syntactic invariant needs the HelperRuns universal body-run signatures and the entry composition, so E owns those surfaces for the proof adaptation while the public theorem statement stays fixed",
      "changes": [
        {
          "item": "E",
          "field": "ownedPaths",
          "kind": "scope",
          "from": [
            "Sealean/C/Source/Syntax.lean",
            "Sealean/C/Source/Typing.lean",
            "Sealean/C/Source/Exec.lean",
            "Sealean/C/Source/Program.lean",
            "Sealean/Sqlite/Wal/Decoder.lean",
            "docs/c-semantics.md",
            "Sealean/C/Source/Fragment.lean",
            "Sealean/Sqlite/Wal/Program.lean",
            "Sealean/C/Source/Compose.lean",
            "Sealean/Contracts/Frame.lean",
            "Sealean/Proofs/Hoare.lean",
            "Sealean/Examples/ParserSlice.lean"
          ],
          "to": [
            "Sealean/C/Source/Syntax.lean",
            "Sealean/C/Source/Typing.lean",
            "Sealean/C/Source/Exec.lean",
            "Sealean/C/Source/Program.lean",
            "Sealean/Sqlite/Wal/Decoder.lean",
            "docs/c-semantics.md",
            "Sealean/C/Source/Fragment.lean",
            "Sealean/Sqlite/Wal/Program.lean",
            "Sealean/C/Source/Compose.lean",
            "Sealean/Contracts/Frame.lean",
            "Sealean/Proofs/Hoare.lean",
            "Sealean/Examples/ParserSlice.lean",
            "Sealean/C/Source/HelperRuns.lean",
            "Sealean/C/Source/Public.lean",
            "Sealean/C/Source/Theorem.lean"
          ]
        }
      ]
    },
    {
      "revision": 8,
      "source": "#proposal",
      "reason": "The decoder extends the reader-facing source-language inventory, so E's wiki stage owns README.md and docs/c-json-parser.md as shared reader-facing surfaces",
      "changes": [
        {
          "item": "E",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "Sealean/C/Source/Syntax.lean",
            "Sealean/C/Source/Typing.lean",
            "Sealean/C/Source/Exec.lean",
            "Sealean/C/Source/Program.lean",
            "Sealean/Sqlite/Wal/Decoder.lean",
            "docs/c-semantics.md",
            "Sealean/C/Source/Fragment.lean",
            "Sealean/Sqlite/Wal/Program.lean",
            "Sealean/C/Source/Compose.lean",
            "Sealean/Contracts/Frame.lean",
            "Sealean/Proofs/Hoare.lean",
            "Sealean/Examples/ParserSlice.lean",
            "Sealean/C/Source/HelperRuns.lean",
            "Sealean/C/Source/Public.lean",
            "Sealean/C/Source/Theorem.lean"
          ],
          "to": [
            "Sealean/C/Source/Syntax.lean",
            "Sealean/C/Source/Typing.lean",
            "Sealean/C/Source/Exec.lean",
            "Sealean/C/Source/Program.lean",
            "Sealean/Sqlite/Wal/Decoder.lean",
            "docs/c-semantics.md",
            "Sealean/C/Source/Fragment.lean",
            "Sealean/Sqlite/Wal/Program.lean",
            "Sealean/C/Source/Compose.lean",
            "Sealean/Contracts/Frame.lean",
            "Sealean/Proofs/Hoare.lean",
            "Sealean/Examples/ParserSlice.lean",
            "Sealean/C/Source/HelperRuns.lean",
            "Sealean/C/Source/Public.lean",
            "Sealean/C/Source/Theorem.lean",
            "README.md",
            "docs/c-json-parser.md"
          ],
          "basis": "shared-surface"
        }
      ]
    },
    {
      "revision": 9,
      "source": "#proposal",
      "reason": "Item I's axiom audit adds the Prefix import and 24 #print axioms rows to Sealean/Checks.lean, so the item owns that path as G and H do",
      "changes": [
        {
          "item": "I",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "Sealean/Sqlite/Wal/Prefix.lean"
          ],
          "to": [
            "Sealean/Sqlite/Wal/Prefix.lean",
            "Sealean/Checks.lean"
          ],
          "basis": "boundary"
        }
      ]
    }
  ],
  "collector": "dag/sqlite-wal",
  "base": "f072d8f",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "~/.elan/bin/lake build && bash tests/checks/axioms.sh && bash tools/check_parser_source.sh --gate",
  "interfaces": [],
  "items": [
    {
      "id": "D",
      "title": "Admit the checksum body and the first pair",
      "outcome": "The pinned walChecksumBytes body is emitted and typechecked in Sealean/Sqlite/Wal, with u32 and literal typing, casts, address-of an indexed lvalue, do/while, compound assignment, the hoisted-temporary post-increment lowering and single-block pointer comparison added to the shared source semantics; a symbolic run of one native pair preserves the read address, cursor increment and updated word, all three loop paths are admitted, and a data-dependent mutation changes the emitted term.",
      "dependsOn": [],
      "ownedPaths": [
        "Sealean/C/Source/Syntax.lean",
        "Sealean/C/Source/Typing.lean",
        "Sealean/C/Source/Exec.lean",
        "Sealean/C/Source/Program.lean",
        "Sealean/Sqlite/Wal/Program.lean",
        "docs/c-semantics.md",
        "Sealean/C/Source/Fragment.lean",
        "README.md",
        "docs/c-json-parser.md"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the audit's D first slice is implemented as a documented extension, not a desugaring that drops effects",
        "one native pair: old address, increment and updated word in the source run",
        "all three checksum loop paths admitted and typechecked",
        "swapped loop bitwise operators and pointer comparison admitted",
        "changed data-dependent expression changes the emitted term (semantic sensitivity)",
        "remote build and the existing gates stay green"
      ],
      "commit": "wal: admit the checksum body and the first pair"
    },
    {
      "id": "E",
      "title": "Admit the decoder and helpers",
      "outcome": "The pinned walDecodeFrame and its helper closure are emitted and typechecked: struct and arrow lvalues with layout offsets, address-of, dereference stores, expression calls, short-circuit, memcpy, memcmp and bswap32 bound to the selected branch/config, with every library/builtin contract named in the trust ledger.",
      "dependsOn": [
        "D"
      ],
      "ownedPaths": [
        "Sealean/C/Source/Syntax.lean",
        "Sealean/C/Source/Typing.lean",
        "Sealean/C/Source/Exec.lean",
        "Sealean/C/Source/Program.lean",
        "Sealean/Sqlite/Wal/Decoder.lean",
        "docs/c-semantics.md",
        "Sealean/C/Source/Fragment.lean",
        "Sealean/Sqlite/Wal/Program.lean",
        "Sealean/C/Source/Compose.lean",
        "Sealean/Contracts/Frame.lean",
        "Sealean/Proofs/Hoare.lean",
        "Sealean/Examples/ParserSlice.lean",
        "Sealean/C/Source/HelperRuns.lean",
        "Sealean/C/Source/Public.lean",
        "Sealean/C/Source/Theorem.lean",
        "README.md",
        "docs/c-json-parser.md"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "struct/arrow lvalues and address-of resolved against the recorded layout",
        "deref stores for *piPage and *pnTruncate",
        "expression calls: memcmp compared to zero, sqlite3Get4byte in a condition",
        "memcpy/bswap32 bound to the A-selected branch; contracts in the trust ledger",
        "decoder body emitted and typechecked; remote build and gates green"
      ],
      "commit": "wal: admit the decoder and helpers"
    },
    {
      "id": "F",
      "title": "Native reference checks",
      "outcome": "A test-only native build exercises the pinned static functions and compares them with the specification vectors, capturing return values, both outputs, rolling checksum and surrounding bytes, including a recovery-shaped allocation.",
      "dependsOn": [],
      "ownedPaths": [
        "tests/wal/",
        "tools/wal_native.sh"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "pinned functions compiled in a test-only build or same-translation-unit wrapper",
        "vectors from B agree; return outputs checksum and bytes recorded",
        "recovery-shaped allocation exercised",
        "command and source ID recorded"
      ],
      "commit": "wal: check the native reference vectors"
    },
    {
      "id": "G",
      "title": "Prove the checksum source theorem P1",
      "outcome": "For every admitted walChecksumBytes invocation, all maximal source runs terminate with the same final state and no modeled fault; the two output words equal the specification fold; caller memory outside the eight-byte output is preserved.",
      "dependsOn": [
        "D"
      ],
      "ownedPaths": [
        "Sealean/Sqlite/Wal/Checksum.lean",
        "Sealean/Checks.lean"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "both seed modes and exact aliasing aIn == aOut, seed read from the initial heap",
        "all three loop paths, lengths 8..65536 by 8, both serialized orders",
        "output words equal extend; frame outside the two words",
        "P1 in the axiom audit, allowed set only; remote build"
      ],
      "commit": "wal: prove the checksum source theorem"
    },
    {
      "id": "H",
      "title": "Prove the decoder source theorem P2",
      "outcome": "For every admitted complete frame, the decoder terminates uniquely and fault-free and realizes the three-row exit table, including the in-place rolling checksum on a late rejection, exact scalar outputs and the frame.",
      "dependsOn": [
        "E",
        "G"
      ],
      "ownedPaths": [
        "Sealean/Sqlite/Wal/DecoderProof.lean",
        "Sealean/Checks.lean"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "early-guard, mismatch and accept rows, acceptance stated as iff",
        "late rejection: final pair differs from the initial pair; no blanket rollback claim",
        "big-endian page number and database-size outputs; zero database size accepted",
        "one reachable example per row; axiom audit; remote build"
      ],
      "commit": "wal: prove the decoder source theorem"
    },
    {
      "id": "I",
      "title": "Prove the accepted-prefix corollary P3",
      "outcome": "For a well-formed header and a finite frame sequence supplied by a caller that stops on first rejection, the successful prefix, decoded fields and per-frame checksums agree with the format fold; the last accepted checksum is distinguished from the concrete cell after a late rejection.",
      "dependsOn": [
        "H"
      ],
      "ownedPaths": [
        "Sealean/Sqlite/Wal/Prefix.lean",
        "Sealean/Checks.lean"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "append law composes P2 across frames",
        "same-allocation witness with adjacent header and page; multi-frame example with nonzero prior checksum",
        "caller stop condition explicit; no recovery-loop claim",
        "axiom audit; remote build"
      ],
      "commit": "wal: prove the accepted-prefix corollary"
    },
    {
      "id": "J",
      "title": "Verify and package",
      "outcome": "One record states which C bytes were checked, which complete frames are accepted, and what memory changes when validation fails, with theorem types, axioms, source identity, target configuration, reproduction commands and the trust ledger.",
      "dependsOn": [
        "F",
        "I"
      ],
      "ownedPaths": [
        "README.md",
        "docs/",
        "AGENTS.md",
        "tools/",
        "tests/"
      ],
      "profile": "Focused",
      "workflow": "build-first",
      "evidence": [
        "clean build, existing regressions, WAL source gates and native checks",
        "theorem types, axiom reports, pins and target config stated",
        "reproduction commands; remaining trusted assumptions named separately",
        "three questions answerable from one page"
      ],
      "commit": "wal: record the source-level validation results"
    }
  ]
}
```
