# Proof-reuse assessment

What the proof corpus repeats, how much of it is now shared, and what remains
for the proof-reuse follow-ons. The counts below were measured at revision
`1ceeb74` on a clean snapshot of the tree; anchors for declarations that moved
or were deleted carry `@1ceeb74`, and anchors for surviving lines were re-read
on the final tree after `Sealean/Proofs/Facts.lean` landed.

The commands are written inline so the page can be reproduced by copying them;
the grouping script used for the duplicate counts is reproduced in full in the
`python` fence near the end. The run used a scratch copy named
`a1-dupmeasure.py`, kept outside the repository; it is not tracked, and the
fenced script is the reproducible source.

## Corpus

- **Lean source files.** `find Sealean -name '*.lean' | wc -l` → 56.
- **Lean source lines.** `find Sealean -name '*.lean' -print0 | xargs -0 wc -l | tail -1`
  → 78,043 total lines.
- **Declarations at column 0, attribute and modifier prefixes allowed, `example`
  excluded.** `grep -rhE '^(@\[[^]]*\] *)*(private |protected |noncomputable |partial |unsafe |nonrec )*(theorem|lemma|def|abbrev|structure|inductive|class|instance)\b' Sealean --include='*.lean' | wc -l`
  → 4,429.
- **The same count without prefixes.** `grep -rhE '^(theorem|lemma|def|abbrev|structure|inductive|class|instance)\b' Sealean --include='*.lean' | wc -l`
  → 3,462.
- **`example` lines, excluded from both counts.** `grep -rn 'example' Sealean --include='*.lean' | wc -l`
  → 225.
- **Declarations the grouping parser accepts** (attributes and modifiers
  stripped, a non-empty statement required): 4,409, printed by the script
  below.

These commands cover `Sealean/`; the import-only root `Sealean.lean` (54 lines,
0 declarations) lies outside every count.

Both column-0 counts anchor on the first character, so a declaration indented
inside a `where` or `let` block is not counted; that is the floor, not an
inventory of every local definition.

## Duplicate declaration-signature groups

The groups are computed by the script reproduced below: it pairs each
declaration's kind with the source text of its signature, erases the declared
name, and groups equal signatures. Comments are stripped and whitespace is
collapsed, so a re-spelling of the same statement groups together. Binder style
is *not* normalized, and the statement is cut at the first top-level `:=` or
`where`, so bodies do not participate.

At `1ceeb74`:

- `python3 a1-dupmeasure.py <checkout>` prints: declarations with a statement
  4,409; duplicate groups 294; declarations in duplicate groups 1,341.
- The theorem-only subset, from the same output, is 115 groups and 237
  declarations: `grep -c '^[0-9]*x theorem:'` → 115, and summing each group
  header's leading count → 237.

An earlier measurement of 114 groups / 235 declarations differs from this one
by one group and two declarations. The script's normalization choices
that bear on the difference are that it keeps binder styles apart and keeps
spellings of the same fact apart: `interpret_u8_of_range` with an explicit `x`
(`SourceSemantics.lean:195`, `HelperRuns.lean:1841`) is a separate group from
`interpret_u8_of` with an implicit `x` (`ParserScalars.lean:678`,
`HelperRuns.lean:6308`), and the same split occurs for `Ty.interpret .u64`
(`HelperRuns.lean:427`, `Literal.lean:128` against `HelperRuns.lean:6292`,
`HelperRuns.lean:12366`, `ParserScalars.lean:672`). The two measurement methods
were not otherwise reconciled; the difference is recorded rather than
harmonized away.

### The named families

Each family was checked by hand against the base revision, independently of the
script. Several families are what the script counts as more than one group
because of binder style or spelling.

| Family | Copies at `1ceeb74` | Disposition |
| --- | --- | --- |
| `nat_mod_2_64` | `Number.lean:252` (`number_mod_2_64`), `Skip.lean:57`, `String.lean:594` (`int_mod_2_64`), `While.lean:123` | All four copies are in modules edited here. One shared copy in `Sealean/Proofs/Facts.lean:38`; the `Number` use of `number_mod_2_64` (`Number.lean:503` `@1ceeb74`, `:498` on the final tree) now names `nat_mod_2_64`; the other three local copies deleted and their uses resolve inside `Sealean.Proofs` — `Skip`, `String` and `Number` open it, and `While` declares that namespace. |
| `Ty.interpret .u64` | Implicit: `HelperRuns.lean:6292`, `HelperRuns.lean:12366`, `ParserScalars.lean:672`. Explicit: `HelperRuns.lean:427`, `Literal.lean:128`. | The two copies in modules edited here (`ParserScalars.lean:672`, `Literal.lean:128`) merge into the explicit-`x` fact at `Sealean/Proofs/Facts.lean:50`; `ParserScalars.lean`'s implicit uses gained an explicit `_`. The three `HelperRuns` copies stay, outside the edited modules. |
| `mem_load_u8_byte` | Nat binders: `HelperRuns.lean:6321`, `Literal.lean:152` (`literal_load_byte`), `ParserScalars.lean:685`. Block/Offset binders: `ParserFull.lean:4679`, `ParserFull.lean:10290`, `ParserScalars.lean:7479` (`scalar_load_of_cell`). | Both shapes present in the edited modules merge into `Sealean/Proofs/Facts.lean:69`; `Block`/`Offset` are `Nat` abbreviations, so the call sites unify. Literal's use became `mem_load_u8_byte hcell'`, and the four scalar-slice uses became `mem_load_u8_byte hcell`. The `HelperRuns`/`ParserFull` copies stay. |
| `Steps_trans` | `Grammar.lean:3253`, `Number.lean:539`, `String.lean:873` (private) | Merged into `Sealean/Proofs/Facts.lean:32`; `Number`'s copy was unused. Every consumer already opens `Sealean.Proofs`. |
| `jsonFrame_refl` | `ParserFull.lean:9413` (`jsonFrame_refl_mem`), `ParserScalars.lean:4908` (`scalar_jsonFrame_refl`), `ParserSlice.lean:783` (`jsonFrame_refl`) | Three differently named variants; only the `ParserScalars` copy is in an edited module, and it is left in place for the frame follow-on. |
| `Resume_finish` | `Lex.lean:413` (`resume_finish`, a wrapper), `Run.lean:107` (`Resume_finish`) | The `Lex` wrapper moves to `Sealean/Proofs/Facts.lean:128`, declared inside `Sealean.C.Lex` so the fully qualified name cited by `Checks.lean:461` is unchanged. `Run.lean:107` stays. |
| `eval_andThen_assoc` | `SourceSemantics.lean:163`, `C/String.lean:701` | Merged into `Sealean/Proofs/Facts.lean:95`, declared inside `Sealean.C.SourceSemantics` so `Checks.lean:395` keeps resolving; `C/String.lean:709` now cites the fully qualified name. |
| `interpret_u8_of_range` | `SourceSemantics.lean:195`, `ParserScalars.lean:678` (spelled `interpret_u8_of`); explicit `HelperRuns.lean:1841` and implicit `HelperRuns.lean:6308` also match the statement | Both edited copies merge into `Sealean/Proofs/Facts.lean:45` with explicit `x`; the four `ParserScalars` uses were renamed and given an explicit `_`. The `HelperRuns` copies stay. |
| `interpret_i32_of_range` | `SourceSemantics.lean:201`, `HelperRuns.lean:1848` | Only the `SourceSemantics` copy moves, to `Sealean/Proofs/Facts.lean:57`. |

### After the change

Re-measured on the final tree, with the same commands and script:

- Lean source files 57; source lines 77,980; declarations at column 0 with
  prefixes 4,418 and without 3,461; the parser accepts 4,398 declarations.
- Duplicate groups 289 and declarations in them 1,325 for all kinds; 110 groups
  and 221 declarations for theorem-kind statements.

The five groups that disappeared are the four-copy `nat_mod_2_64` group, the
three-copy `Steps_trans` group, the two-copy `eval_andThen_assoc` group, the
two-copy `Chunk.interpret .u8` group (`Literal.lean:145`, `Number.lean:258`),
and the implicit-`x` `interpret_u8_of` group. Three groups shrank by one member
without disappearing: the Nat-binder byte load (`HelperRuns.lean:6321` and the
new `Facts` fact remain), the Block/Offset byte load (the two `ParserFull`
copies remain), and the implicit-`x` `Ty.interpret .u64` group (the two
`HelperRuns` copies remain). Four equal-sized groups replaced a deleted copy
with the shared fact: explicit-`x` `Ty.interpret .u64`, explicit-`x`
`interpret_u8_of_range`, `interpret_i32_of_range`, and `Resume_finish`.

## Pattern clusters

Paths are relative to `Sealean/`; anchors are on the final tree.

- **`Frame`.** `grep -ro 'Frame' Sealean --include='*.lean' | wc -l` → 168
  occurrences across 12 files. Per file, with the file's first occurrence (counts
  sum to 168):

  | File | Occurrences | First occurrence |
  | --- | --- | --- |
  | `Examples/ParserScalars.lean` | 56 | `Examples/ParserScalars.lean:3455` |
  | `Examples/ParserSlice.lean` | 41 | `Examples/ParserSlice.lean:107` |
  | `Examples/ParserFull.lean` | 29 | `Examples/ParserFull.lean:4537` |
  | `C/Source/Compose.lean` | 14 | `C/Source/Compose.lean:1094` |
  | `C/Source/CallPath.lean` | 9 | `C/Source/CallPath.lean:597` |
  | `Json/CBoundary.lean` | 8 | `Json/CBoundary.lean:518` |
  | `C/Source/Theorem.lean` | 3 | `C/Source/Theorem.lean:67` |
  | `Checks.lean` | 2 | `Checks.lean:376` |
  | `C/Source/Public.lean` | 2 | `C/Source/Public.lean:79` |
  | `C/Source/HelperRuns.lean` | 2 | `C/Source/HelperRuns.lean:14023` |
  | `Semantics/Call.lean` | 1 | `Semantics/Call.lean:141` |
  | `Contracts/Assertion.lean` | 1 | `Contracts/Assertion.lean:149` |

- **`jsonFrame_`.** `grep -ro 'jsonFrame_' Sealean --include='*.lean' | wc -l`
  → 59 occurrences. `grep -ro 'jsonFrame_[A-Za-z0-9_]*' Sealean --include='*.lean' | sort -u | wc -l`
  → 19, the number of distinct file/name pairs, because `-r -o` prefixes the
  file; `grep -roh 'jsonFrame_[A-Za-z0-9_]*' Sealean --include='*.lean' | sort -u | wc -l`
  → 8, the number of distinct identifiers: `jsonFrame_header_extend`,
  `jsonFrame_input_preserved`, `jsonFrame_mono`, `jsonFrame_other_cells`,
  `jsonFrame_refl`, `jsonFrame_refl_mem`, `jsonFrame_shift`, `jsonFrame_store`.
  The predicate and its lemmas are declared at:

  | Name | Declaration |
  | --- | --- |
  | `jsonFrame` | `Examples/ParserSlice.lean:107` (`def`) |
  | `jsonFrame_header_extend` | `C/Source/Compose.lean:1094` |
  | `jsonFrame_input_preserved` | `Json/CBoundary.lean:1248` |
  | `jsonFrame_mono` | `Examples/ParserFull.lean:9430` |
  | `jsonFrame_other_cells` | `Json/CBoundary.lean:1272` |
  | `jsonFrame_refl` | `Examples/ParserSlice.lean:783` (`private`) |
  | `jsonFrame_refl_mem` | `Examples/ParserFull.lean:9413` |
  | `jsonFrame_shift` | `Examples/ParserFull.lean:9419` |
  | `jsonFrame_store` | `Examples/ParserSlice.lean:787` |

  The `jsonFrame_refl` proposition is also declared under another name,
  `scalar_jsonFrame_refl`, at `Examples/ParserScalars.lean:4880`; the table has
  one row per declared identifier, so it is not exhaustive of the proposition's
  declarations. Per file, with the first `jsonFrame_` occurrence (counts sum to
  59):

  | File | Occurrences | First occurrence |
  | --- | --- | --- |
  | `Examples/ParserSlice.lean` | 18 | `Examples/ParserSlice.lean:783` |
  | `Examples/ParserScalars.lean` | 17 | `Examples/ParserScalars.lean:4880` |
  | `Examples/ParserFull.lean` | 7 | `Examples/ParserFull.lean:9413` |
  | `C/Source/Compose.lean` | 6 | `C/Source/Compose.lean:1094` |
  | `Json/CBoundary.lean` | 4 | `Json/CBoundary.lean:1248` |
  | `C/Source/CallPath.lean` | 4 | `C/Source/CallPath.lean:805` |
  | `Checks.lean` | 2 | `Checks.lean:376` |
  | `C/Source/Public.lean` | 1 | `C/Source/Public.lean:98` |

- **`inBounds`.** `grep -ro 'inBounds' Sealean --include='*.lean' | wc -l` → 220
  occurrences; `grep -r 'inBounds' Sealean --include='*.lean' | wc -l` → 214
  lines. Per file, with the first occurrence (counts sum to 220):

  | File | Occurrences | First occurrence |
  | --- | --- | --- |
  | `Examples/ParserScalars.lean` | 58 | `Examples/ParserScalars.lean:806` |
  | `Examples/ParserSlice.lean` | 43 | `Examples/ParserSlice.lean:122` |
  | `C/Source/HelperRuns.lean` | 42 | `C/Source/HelperRuns.lean:53` |
  | `Examples/ParserFull.lean` | 32 | `Examples/ParserFull.lean:1055` |
  | `C/Source/Compose.lean` | 17 | `C/Source/Compose.lean:879` |
  | `Examples/Whitespace.lean` | 9 | `Examples/Whitespace.lean:71` |
  | `Examples/Grammar.lean` | 7 | `Examples/Grammar.lean:4787` |
  | `Examples/Literal.lean` | 5 | `Examples/Literal.lean:106` |
  | `Examples/StoreByte.lean` | 3 | `Examples/StoreByte.lean:29` |
  | `Examples/Emit.lean` | 3 | `Examples/Emit.lean:296` |
  | `Core/Mem.lean` | 1 | `Core/Mem.lean:221` |

- **`HaltsTo.step`.** `grep -ro 'HaltsTo\.step' Sealean --include='*.lean' | wc -l`
  → 448 occurrences; the line count `grep -r 'HaltsTo\.step' ... | wc -l` → 244.
  Per file, with the first occurrence (counts sum to 448):

  | File | Occurrences | First occurrence |
  | --- | --- | --- |
  | `Examples/ParserScalars.lean` | 249 | `Examples/ParserScalars.lean:2503` |
  | `Examples/ParserFull.lean` | 77 | `Examples/ParserFull.lean:1404` |
  | `Examples/ParserSlice.lean` | 47 | `Examples/ParserSlice.lean:1177` |
  | `C/Literal.lean` | 31 | `C/Literal.lean:410` |
  | `C/String.lean` | 17 | `C/String.lean:140` |
  | `Examples/String.lean` | 10 | `Examples/String.lean:849` |
  | `Examples/Grammar.lean` | 5 | `Examples/Grammar.lean:2994` |
  | `Proofs/While.lean` | 3 | `Proofs/While.lean:24` |
  | `Json/Walk.lean` | 3 | `Json/Walk.lean:3037` |
  | `Examples/StoreByte.lean` | 2 | `Examples/StoreByte.lean:81` |
  | `Examples/Emit.lean` | 2 | `Examples/Emit.lean:378` |
  | `Semantics/Run.lean` | 1 | `Semantics/Run.lean:463` |
  | `Examples/Whitespace.lean` | 1 | `Examples/Whitespace.lean:539` |

- **`Nat.strongRecOn`.** `grep -rn 'Nat\.strongRecOn' Sealean --include='*.lean'`
  → 15 sites: `C/Source/Compose.lean:569,620,662`,
  `C/Source/HelperRuns.lean:2265,4561,4877,14403`, `C/String.lean:1247`,
  `Examples/Grammar.lean:1596`, `Examples/Number.lean:193`,
  `Examples/ParserFull.lean:6381`, `Examples/ParserScalars.lean:582`,
  `Examples/Skip.lean:164`, `Json/Walk.lean:522`, `Proofs/While.lean:60`.
- **`while_rule`.** `grep -rno 'while_rule' Sealean --include='*.lean' | wc -l`
  → 12 occurrences: one definition (`While.lean:41`), one header docstring
  (`While.lean:6`), one comment (`ParserFull.lean:7742`), and nine call sites:
  `C/Digit.lean:36`, `Examples/Grammar.lean:4920`, `Examples/Number.lean:696`,
  `Examples/ParserFull.lean:8326`, `Examples/ParserSlice.lean:1750`,
  `Examples/String.lean:2358`, `Examples/Whitespace.lean:520`,
  `Json/Walk.lean:3076`, `Proofs/While.lean:277`.

## The separation layer is unused

- **`star`.** `grep -rnw 'star' Sealean --include='*.lean'` → 12 lines and 14
  word occurrences. Ten are the operator and its lemmas in
  `Contracts/Assertion.lean`: the declaration at 64, `star_fp` at 84,
  `mem_star_fp` at 87, `star_fp_closed` at 92, `star_holds_iff` at 96,
  `extent_star` at 128, and `star_comm` at 132–133 (two occurrences on each
  line). The other four are local parser variables, not assertions:
  `C/Frontend.lean:398–399` and `C/Source/Program.lean:391–392`.
- **`pointsTo`.** `grep -rnw 'pointsTo' Sealean --include='*.lean'` → 4
  occurrences, all in `Contracts/Assertion.lean`: the declaration at 54,
  `pointsTo_fp` at 80, `pointsto_mem_iff` at 109 and `extent_pointsTo` at 122.

No module outside `Contracts/Assertion.lean` consumes `pointsTo` or `star`, so
the separation logic is declared and exercised only by its own lemmas; no
contract is stated through it.

## Extraction inventory

**Moved now.** The nine declarations of `Sealean/Proofs/Facts.lean`: `Steps`,
`Steps_trans`, `nat_mod_2_64`, `interpret_u8_of_range`, `interpret_u64_of`,
`interpret_i32_of_range`, `mem_load_u8_byte`,
`Sealean.C.SourceSemantics.eval_andThen_assoc` and
`Sealean.C.Lex.resume_finish`, with their call sites in the edited modules
migrated and their local copies deleted.

**Frame and in-bounds follow-on (A2).** The frame family is the largest
remaining repeat: `jsonFrame_*` accounts for 59 occurrences over 8 identifiers
and 8 files, including the `jsonFrame_refl` trio at `ParserFull.lean:9413`,
`ParserScalars.lean:4880` and `ParserSlice.lean:783`. The copies of the
interpretation and byte-load facts that remain outside the edited modules sit
at `HelperRuns.lean:6292,6308,6321,427,1841,1848,1864,2438` and
`ParserFull.lean:4679,10290`. The `inBounds` predicates (220 occurrences over
214 lines) and the `HaltsTo.step` transport (448 occurrences over 244 lines)
belong to the same layer. The large JSON modules `HelperRuns`,
`ParserFull` and `ParserSlice` are the bulk of it and were deliberately left
untouched here.

**Triples and loop follow-on (A3).** `while_rule` is a single statement applied
at nine sites, and the decreasing-variant pattern around it overlaps the 15
`Nat.strongRecOn` sites listed above; a triple/loop layer is the natural home
for that repetition and is not part of this change.

## Documentation anchor drift

`docs/json-proof.md` and `docs/c-json-parser.md` cite lines in the modules this
change edited. Those pages are outside the files edited here and were not
edited; the citations now point at the wrong lines, and the corrected target
lines on the final tree are recorded here. The citing document line is given
first, then the cited file with its old and new line.

| Citing line | Cited location | At `1ceeb74` | Final tree |
| --- | --- | --- | --- |
| `docs/json-proof.md:115` | `Examples.skip_totalCorrect` | `Skip.lean:231` | `Skip.lean:227` |
| `docs/json-proof.md:117` | `while_rule` | `While.lean:45` | `While.lean:41` |
| `docs/json-proof.md:123` | `Examples.literal_totalCorrect` | `Literal.lean:1017` | `Literal.lean:990` |
| `docs/json-proof.md:124` | `Examples.scanString_totalCorrect` | `String.lean:2361` | `String.lean:2350` |
| `docs/c-json-parser.md:399` | `Examples.bytes_unique` | `ParserScalars.lean:3670` | `ParserScalars.lean:3642` |
| `docs/c-json-parser.md:408` | `Examples.drive` | `Grammar.lean:127` | `Grammar.lean:128` |

The `Grammar.lean` citation moves by one line because the module gained an
`import Sealean.Proofs.Facts` line; the deletion of its `Steps_trans` is far
below the cited line and does not contribute. The `Number` and `Grammar`
consumers of the moved facts are otherwise shifted only by their own deleted
declarations, which is why the page records the final target rather than a
delta rule.

## Grouping script

```python
#!/usr/bin/env python3
"""Group Lean declarations by declaration kind plus statement text.

Statement text is the source between the declared name and the first top-level
`:=` or `where`, comments removed, whitespace collapsed. The declared name is
erased, so equal statements under different names group together. Binder style
(explicit `(x : T)` vs implicit `{x : T}`) is *not* normalized, so the two
spellings of the same interpretation fact form separate groups.
"""
import pathlib, re, sys

DECL = re.compile(
    r"^(@\[[^\]]*\]\s*)*"
    r"(private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+|nonrec\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+"
    r"([A-Za-z_][A-Za-z0-9_'\u2080-\u209f\.]*)")

def strip_comments(lines):
    out, in_block = [], False
    for ln in lines:
        s, i = "", 0
        while i < len(ln):
            if in_block:
                j = ln.find("-/", i)
                if j < 0: i = len(ln); continue
                in_block = False; i = j + 2; continue
            j = ln.find("/-", i)
            if j < 0: s += ln[i:]; break
            s += ln[i:j]; in_block = True; i = j + 2
        k = s.find("--")
        if k >= 0: s = s[:k]
        out.append(s)
    return out

def statement_of(lines, start, rest):
    parts, cur, i = [], rest, start
    while True:
        cut = None
        for token in (":=", " where ", "\twhere ", "\nwhere "):
            j = cur.find(token)
            if j >= 0 and (cut is None or j < cut): cut = j
        if cut is not None: parts.append(cur[:cut]); break
        parts.append(cur); i += 1
        if i >= len(lines): break
        nxt = lines[i]; stripped = nxt.strip()
        if stripped == "": break
        if nxt[:1] not in (" ", "\t"): break
        if stripped.startswith(("|", "where", "deriving")): break
        cur = nxt
    return re.sub(r"\s+", " ", " ".join(parts)).strip()

def main():
    root = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else ".")
    groups, total = {}, 0
    for path in sorted(root.glob("Sealean/**/*.lean")):
        lines = strip_comments(path.read_text(encoding="utf-8").splitlines())
        for idx, ln in enumerate(lines):
            m = DECL.match(ln)
            if not m: continue
            stmt = statement_of(lines, idx, ln[m.end():])
            if not stmt: continue
            total += 1
            groups.setdefault((m.group(3), stmt), []).append(
                f"{path.relative_to(root)}:{idx + 1}")
    dup = {k: v for k, v in groups.items() if len(v) >= 2}
    print(f"declarations with a statement: {total}")
    print(f"duplicate groups: {len(dup)}")
    print(f"declarations in duplicate groups: {sum(map(len, dup.values()))}")
    for (kind, stmt), locs in sorted(dup.items(), key=lambda kv: (-len(kv[1]), kv[1][0])):
        print(f"{len(locs)}x {kind}: {stmt[:160]}")
        print("    " + ", ".join(locs))

if __name__ == "__main__":
    main()
```
