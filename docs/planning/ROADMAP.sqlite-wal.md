# SQLite WAL verification — phase 1

Handoff: `docs/planning/sealean-sqlite-wal-handoff.md`. Phase 1 is tasks A, B
and C: pin the SQLite 3.55.0 source and one target profile, write the
independent byte-level checksum and frame specification, and audit SeaLean's
source semantics against the two pinned bodies. The handoff's D–J follow only
once C's audit fixes the source-language extension; the first milestone remains
P1, the source theorem for `walChecksumBytes`.

| Item | Outcome |
| --- | --- |
| A | Pin the SQLite source, helper closure and one little-endian LP64 WAL-enabled target profile, with a deterministic source projection and span provenance. |
| B | Specify the checksum fold, frame acceptance and exit observations independently of the C AST, with the eight-byte append law and hand-calculated vectors. |
| C | Audit `Sealean/C/Source/{Syntax,Typing,Exec}` and `Core/Mem` against the pinned bodies; record every missing construct, the word-load interpretation, and the first-iteration verdict. |

```json
{
  "version": 2,
  "collector": "dag/sqlite-wal",
  "base": "276d028",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "~/.elan/bin/lake build && bash tests/checks/axioms.sh",
  "interfaces": [],
  "items": [
    {
      "id": "A",
      "title": "Pin SQLite source and target profile",
      "outcome": "The SQLite 3.55.0 checksum and decoder bodies, their helper closure and headers are pinned by digest; one ordinary x86-64 little-endian LP64 WAL-enabled build is recorded with compiler, flags, defines, byte order, integer widths and alignment; and a deterministic projection with file/span provenance is available for the source reader.",
      "dependsOn": [],
      "ownedPaths": [
        "c/sqlite/",
        "docs/planning/wal-source-pin.md",
        "tools/wal_source_pin.sh"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "src/wal.c reproduces baff5a6c5a312412b9efe0895c12fe5e9d4cb3be38cd0bb33ae0e9fc4e250db3",
        "util.c, headers and include closure digests recorded with the selected defines",
        "one little-endian LP64 WAL-enabled build recorded: compiler, flags, byte order, widths, alignment",
        "projection maps every retained line to its file and source span",
        "no Lean build required; the pins are reproducible from the recorded commands"
      ],
      "commit": "wal: pin the SQLite source and target profile"
    },
    {
      "id": "B",
      "title": "Independent WAL checksum and frame specification",
      "outcome": "Sealean/Sqlite/Wal/Spec.lean defines the byte-level fold extend, the two-word state update, frame field decoding, the acceptance predicate and the exit observations, independent of the C AST, and proves the append law at eight-byte boundaries for arbitrary seeds; hand-calculated acceptance and rejection vectors witness the definition.",
      "dependsOn": [],
      "ownedPaths": [
        "Sealean/Sqlite/Wal/Spec.lean"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "extend is a left fold over successive eight-byte groups, decoded in the selected order",
        "append law: extend(order, seed, xs ++ ys) for an eight-byte-boundary split",
        "empty input accepted by the pure fold; the C helper's positive-length premise kept separate",
        "vectors: 00..07 from zero seed give (0x03020100, 0x0a080604) little-endian and (0x00010203, 0x0406080a) big-endian",
        "acceptance/rejection witnesses including salt, page-number and checksum-word mismatch",
        "lake build of the module; no change to the existing axiom allowlist"
      ],
      "commit": "wal: specify the checksum fold and frame acceptance"
    },
    {
      "id": "C",
      "title": "Audit SeaLean source semantics for the SQLite bodies",
      "outcome": "A tracked audit compares walChecksumBytes and walDecodeFrame with Sealean/C/Source/{Syntax,Typing,Exec} and Core/Mem, lists every missing construct with the rule or target assumption it needs, specifies the admitted-profile interpretation of typed word loads, aliasing and one-past pointers, and records the first checksum-iteration verdict.",
      "dependsOn": [],
      "ownedPaths": [
        "docs/planning/wal-semantics-audit.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "construct table: do/while, post-increment and compound assignment, deref loads, index and deref stores, struct fields, address-of, expression calls, u32/bit operations, memcpy/bswap32/memcmp",
        "each gap classified as parser rule, typed desugaring, memory rule or target assumption",
        "word-load interpretation: bounds, alignment, aliasing/effective type and one-past comparisons",
        "verdict on whether one genuine checksum iteration is expressible with its original pointer effects",
        "no source edit; the audit names the exact expression and required rule"
      ],
      "commit": "wal: audit the source semantics against the SQLite bodies"
    }
  ]
}
```
