# The newuidmap refinement importer (R1)

## 1. Scope and position

R1 of the `dag/newuidmap-refinement` work is the importer that turns the Clang
text AST of the pinned closure into the repository's vendored Cabs syntax. Its
base is `b3a4fc8`. R0 fixed the architecture, the trusted boundary and the
frozen admission target in
[`newuidmap-refinement-admission.md`](newuidmap-refinement-admission.md) §9 and
§11; this page states what R1 built against that decision and does not restate
or replace it. R1 admits nothing, types nothing and executes nothing: it maps
Clang's printed syntax to Cabs and names every form it does not map as an
explicit refusal. Whether the mapped forms are admitted is R2's and R4's
interface, described in §7.

The importer is `Sealean/C/Frontend/ClangImport.lean`, reading the dump grammar
of `Sealean/C/Frontend/ClangAst.lean`. It adds no Cabs constructor: the output
is the vocabulary `Sealean/C/Frontend/Parser.lean` already produces and
`Sealean/C/Frontend/Translate.lean` already consumes.

## 2. The trusted-frontend boundary

The preprocessor is the build's gcc; Clang is given its output. Clang is
trusted for four items and nothing else:

1. the **printed syntactic shape** of the tree it emits, one node per line,
   including each node's presumed file, line and column;
2. the **canonical type spelling** printed beside a type string, used only
   where a system typedef, `typeof` or `_Generic` is desugared;
3. the **selected association** of a `GenericSelectionExpr`, which Clang's type
   computation fixes;
4. the **bit width** of a bitfield member, which only the record-layout dump
   prints.

Everything else is re-derived by SeaLean: every conversion (all **5,697**
`ImplicitCastExpr` nodes are dropped, never imported as casts), array and
function decay, typing and `STy`, constant folding, record layout beyond the
bit width, and every fault rule. No Clang diagnostic, layout value beyond the
bit width, or folded constant is imported as a fact. The JSON dump is not used:
its main-file nodes omit `file` and `line`, and the text dump carries the
presumed locations the mapping needs.

## 3. The input and the dump grammar

The dumps are produced with

```sh
clang -x c -std=gnu2x -fsyntax-only -Xclang -ast-dump
clang -x c -std=gnu2x -fsyntax-only -Xclang -fdump-record-layouts-complete
```

over the gcc-preprocessed text of each linked unit. The eighteen corpus dumps
are **137,639 lines / 10,852,430 bytes**; the largest is `subordinateio` at
14,870 lines and the smallest is `shadowlog` at 1,344. Byte-identical `.fixed`
copies are skipped by name.

The printed grammar is one node per physical line: a tree prefix of `|`, `` ` ``
and `-`, a node kind, an optional `0x` address, a begin/end location span, an
optional own location, tags, a name and a single-quoted type spelling, which
may be followed by `:'` and its canonical spelling. A line that does not begin
with a node kind is a continuation of the node above it. Locations are absolute
paths with `:line:col`, relative `line:L:C` or `col:C` forms, and non-location
angle tokens such as `<invalid sloc>` or `<BitCast>`; type spellings are
quote-aware. Capitalised kinds are nodes; the loc-less lowercase `case` block
of a `_Generic` selection is not.

## 4. The project/system filter

A node is a project node exactly when its resolved presumed location lies under
the source root or the build root. A node with no own location is kept exactly
when its nearest located ancestor is kept, so a structural child survives under
a project parent while a loc-less node under a dropped one stays dropped. A
non-project subtree is dropped whole, and every dropped subtree that nevertheless
contained a project-located descendant is reported with the dropped kind and the
survivor's location, rather than silently lost. The committed corpus asserts
zero such violations. **8 of the 18** units print a loc-less `case` block whose
children are project expressions; those blocks are kept with their project
children and are not counted as located nodes. The build-root `generated/`
convention is project, which is why `generated/libsubid/subid.h` is kept.

## 5. The type convention

A printed type string is parsed by a total recursive-descent parser into Cabs
type specifiers plus an abstract declarator; the declared name is re-inserted
into the innermost direct-abstract-declarator position. The typedef environment
is built once from the dump's whole `TypedefDecl` stream, read **before** the
project filter, with each entry marked project or system by its resolved
location. Five cases cover the closure:

| Printed form | Condition | Cabs |
|---|---|---|
| canonical part, e.g. `'size_t':'unsigned long'` | a canonical part is printed | the canonical type, by the ordinary rules |
| `'commonio_ops'` | a project typedef | `TSpec_name "commonio_ops"` |
| `'gid_t'`, `'FILE *restrict'`, `'va_list'` | a system typedef the dump declares | its declared underlying type, expanded transitively, with the surrounding pointer, array, function or qualifier applied |
| `'atomic_flag'` → `_Atomic(struct (unnamed …))` | a system typedef whose resolution is outside the printed grammar | `TSpec_name "atomic_flag"`: the name the source wrote, left for `Translate` to refuse |
| a name absent from both with no canonical part | any | refused `unresolvedType`, naming the string |

A directly printed anonymous tag is refused `unresolvedType` (an anonymous type
has no Cabs spelling); a parseable system canonical still expands. The
closure's only project typedef is `cleanup_function`, a function-pointer type
with **12** occurrences across twelve of the eighteen units. A `typeof` with a
canonical part takes the printed canonical type. A `typeof` without one prints
its operand as C
expression text; the closure has **30** distinct such spellings across **9**
units, all inside the printed-expression operand grammar, which is parsed
rather than refused. Text outside that grammar is refused `unresolvedType`
carrying the string; it is never guessed or dropped.

## 6. The construct table

`tests/frontend/clang-import/ast-census.py` is the independent census. The
whole dumps show **92 kinds** across system and project nodes; the project
filter leaves **55 project kinds**. `tests/frontend/clang-import/census.tsv`
pins the per-unit, per-kind counts: **990** data rows (18 units × 55 kinds) and
**28,725 project nodes**. The totals below are that table's sums; every kind
has exactly one disposition — mapped, dropped with its reason, or refused. Any
kind outside this table is refused by the default rule.

| # | Kind | Count | Disposition |
|---:|---|---:|---|
| 1 | `ImplicitCastExpr` | 5697 | drop (conversion re-derived) |
| 2 | `DeclRefExpr` | 4338 | `CabsEident` |
| 3 | `ParmVarDecl` | 3743 | parameter |
| 4 | `FunctionDecl` | 2419 | definition or prototype |
| 5 | `BinaryOperator` | 1715 | `CabsEbinary`, assignment for `=` |
| 6 | `IntegerLiteral` | 1665 | `CabsEconst` |
| 7 | `ParenExpr` | 1492 | drop (grouping) |
| 8 | `CallExpr` | 1063 | `CabsEcall` |
| 9 | `UnaryOperator` | 768 | pre/post inc-dec, unary forms |
| 10 | `CompoundStmt` | 638 | `CabsSblock` |
| 11 | `CStyleCastExpr` | 613 | `CabsEcast` |
| 12 | `IfStmt` | 520 | `CabsSif` |
| 13 | `VarDecl` | 501 | declaration |
| 14 | `FieldDecl` | 476 | `SDecl_simple` / `SDecl_bitfield` |
| 15 | `MemberExpr` | 471 | `CabsEmemberof` / `CabsEmemberofptr` |
| 16 | `ReturnStmt` | 452 | `CabsSreturn` |
| 17 | `DeclStmt` | 437 | `CabsSdecl` |
| 18 | `StringLiteral` | 280 | `CabsEstring` |
| 19 | `InitListExpr` | 152 | `Init_list` |
| 20 | `ConstantExpr` | 152 | drop (fold re-derived) |
| 21 | `CXXBoolLiteralExpr` | 113 | `CabsEconst` 0/1 |
| 22 | `FormatAttr` | 104 | drop (attribute) |
| 23 | `ConditionalOperator` | 101 | `CabsEcond` |
| 24 | `UnaryExprOrTypeTraitExpr` | 96 | `CabsEsizeof_*` / `CabsEalignof` |
| 25 | `RecordDecl` | 87 | `TSpec_struct` |
| 26 | `EnumConstantDecl` | 72 | enumerator |
| 27 | `StmtExpr` | 59 | `CabsEgcc_statement` |
| 28 | `CompoundLiteralExpr` | 51 | `CabsEcompound` |
| 29 | `ArraySubscriptExpr` | 48 | `CabsEsubscript` |
| 30 | `GenericSelectionExpr` | 47 | the selected association |
| 31 | `GotoStmt` | 41 | `CabsSgoto` |
| 32 | `DoStmt` | 33 | `CabsSdo` |
| 33 | `RestrictAttr` | 30 | drop (attribute) |
| 34 | `NoThrowAttr` | 29 | drop (attribute) |
| 35 | `EnumDecl` | 24 | `TSpec_enum` |
| 36 | `ForStmt` | 21 | `CabsSfor` |
| 37 | `OpaqueValueExpr` | 20 | drop (hidden duplicate of `?:`) |
| 38 | `LabelStmt` | 19 | `CabsSlabel` |
| 39 | `WhileStmt` | 18 | `CabsSwhile` |
| 40 | `BreakStmt` | 18 | `CabsSbreak` |
| 41 | `ContinueStmt` | 18 | `CabsScontinue` |
| 42 | `CharacterLiteral` | 15 | `CabsEconst` character |
| 43 | `AllocSizeAttr` | 14 | drop (attribute) |
| 44 | `TypedefDecl` | 12 | typedef declaration |
| 45 | `BinaryConditionalOperator` | 10 | `CabsEcondGNU` |
| 46 | `CaseStmt` | 8 | `CabsScase` |
| 47 | `CompoundAssignOperator` | 5 | `CabsEassign` |
| 48 | `UnusedAttr` | 4 | drop (attribute) |
| 49 | `RecoveryExpr` | 4 | **refuse** (`unsupportedNode`) |
| 50 | `SwitchStmt` | 4 | `CabsSswitch` |
| 51 | `DefaultStmt` | 4 | `CabsSdefault` |
| 52 | `NullStmt` | 1 | `CabsSnull` |
| 53 | `PredefinedExpr` | 1 | `CabsEstring` from its `StringLiteral` child, value printed and bound-checked |
| 54 | `AtomicExpr` | 1 | **refuse** (`unsupportedNode`) |
| 55 | `StaticAssertDecl` | 1 | `Declaration_static_assert` |

Five node-kind refusals (`RecoveryExpr`, `AtomicExpr`, `OffsetOfExpr`,
`GCCAsmStmt`, `DesignatedInitExpr`), five attribute drops (`FormatAttr`,
`RestrictAttr`, `NoThrowAttr`, `AllocSizeAttr`, `UnusedAttr`) and five wrapper
drops (`ImplicitCastExpr`, `ParenExpr`, `ConstantExpr`, `OpaqueValueExpr`,
`__extension__`); the rest are mapped. `VAArgExpr` is mapped but unexercised.
The default rule covers `FloatingLiteral` and any future kind.

Two printed-type conventions are pinned by the `--equivalence` row. A printed
`(void)` is one abstract `void` parameter — the Cabs form of a prototype with
no parameters, the same shape the hand parser emits for `void f(void)` — while
a printed `()` is an empty, unprototyped parameter list. A `union` definition
is mapped like a record, but to `TSpec_union` rather than `TSpec_struct`
(the record mapping reads the keyword its printed line carries); `Translate`
refuses it at `Sealean/C/Frontend/Translate.lean:390`. No pinned unit has a
union definition, so the corpus exercises neither the union arm nor any change
in its counts.

Two R4 admission decisions are already fixed at the syntax layer:
`PredefinedExpr` is emitted as `CabsEstring` from its `StringLiteral` child, and
the printed value is bound-checked against the type's byte count; `RecoveryExpr`
is refused, not mapped.

## 7. The refusal list, the R1→R2 interface, and the two R4 interfaces

Refusals are structured and named. The node-kind refusals are `RecoveryExpr`
(**4** nodes) and `AtomicExpr` (**1** node), both only in `nss`; `OffsetOfExpr`,
`GCCAsmStmt` and `DesignatedInitExpr` are absent from the closure but refused by
the same rule. The default rule refuses any kind outside the 55-row table with
`unsupportedNode`, the kind name and the node's position. Type strings outside
the printed grammar are a separate class: `unresolvedType` carries the offending
string. A dump whose shape contradicts the grammar is `malformedDump`.

R1 does not modify `Translate`. The importer's output that `Translate` does not
admit is already an explicit refusal there, and that vocabulary is the R1→R2
interface:

| Emitted Cabs | `Translate` refusal |
|---|---|
| `TSpec_enum` | enum type (`Translate.lean:391`) |
| `TSpec_union` | union type (`Translate.lean:390`) |
| `TSpec_typeof_expr` / `TSpec_typeof_type` | `typeof` typing (`Translate.lean:392-393`) |
| `TSpec_struct` with fields or a tag | records and the layout registry (`Translate.lean:376-390`, tag resolution `:476-483`); field-list and anonymous definitions have the stable details `struct definition is outside the admitted source subset` and `anonymous struct is outside the admitted source subset` |
| `SDecl_bitfield` | no bit storage in the source syntax |
| function declarator in object position | function-pointer types (`Translate.lean:552`) |
| variadic `Params … true` | varargs (`Translate.lean:574`) |
| pointer depth two or more | multi-level pointers (`Translate.lean:534`), detail `pointer depth two or more` |
| `SC_static` / `SC_extern` / `FS_inline` on a definition | file-scope objects, inline (`Translate.lean:510`, `:1614`) |
| statement forms | `CabsSswitch`, `CabsScase`, `CabsSdefault`, `CabsSgoto`, `CabsSlabel`, `CabsSbreak`, `CabsScontinue` (`Translate.lean:1464`) |
| `CabsEstring` | string expressions outside call arguments (`Translate.lean:681`, `:944`); a string literal call argument is lowered to a hoisted `declArray` and `&name[0]` |
| `CabsEcall` | call expressions in other expression positions (`Translate.lean:944`, `:1366-1393`); a direct `return f(args)` to a defined, library or registry callee is lowered with a `@ret` temporary |
| `CabsEgcc_statement` | statement expressions (`Translate.lean:944`) |
| `CabsEgeneric` | generic selection (`Translate.lean:944`) |
| `CabsEcompound` | compound literals (`Translate.lean:944`) |
| `CabsEcondGNU` | GNU `?:` (`Translate.lean:944`) |

Two statements are interface, not R1 admission:

- Operand-text `_Generic` and `typeof` are **mapped at the syntax level;
  typing and translation registration are R2/R4's interface**. The R1 evidence
  is the mapped Cabs plus the named refusal sites (`TSpec_typeof_expr` and
  `TSpec_typeof_type` at `Sealean/C/Frontend/Translate.lean:392`,
  `CabsEgeneric` at `Sealean/C/Frontend/Translate.lean:944`), not downstream
  typing. Whether the pinned units need the typed forms is R2/R4's decision, and
  if they do, the admission item owns the extension.
- `nss`'s refusal at `RecoveryExpr` is R0 §9's known atomic limit, **not an R1
  defect**. R4 must preprocess that unit separately or model the `__atomic_*`
  builtins. The corpus's **17 ok** / **1 refused** distribution is a prediction
  under `observed == derived`; it is **not an importability claim** about the
  whole program, and the frozen target in R0 §11 is unchanged by it.

## 8. Tests

The harness is `tests/frontend/clang-import/check.sh`; the driver is
`ImportRun.lean`. Rows are `PASS <row>` or `FAIL <row>: <detail>`, and the run
ends with `N passed, M failed` (exit 0 all green, 1 a row failed, 2 usage or
setup).

- `--read` — five rows over the committed excerpts: the project census, the
  resolved locations, the drop boundary, the crafted containment violation, and
  the loc-less `_Generic` association block.
- `--decls` — eight rows over the declaration excerpts: type expansion, system
  typedefs, the type-grammar refusal with its twin, the `typeof` operand and
  its refusal, the enum excerpt, the record translation unit with its bitfield
  width from the layout excerpt, and the function-pointer typedef with its two
  prototypes' translation unit.
- `--exprs` — seven rows over the expression and statement excerpts: the call
  and literal translation unit, the `_Generic` statement expression, member
  access and casts, GNU `?:`, the multi-declarator `for`-initializer, the
  ten-construct coverage claim, and the `PredefinedExpr` value rule.
- `--refusals` — six rows: `RecoveryExpr`, `AtomicExpr` and the default rule,
  each with a twin that imports.
- `--corpus` — fifty-six rows: one reporting row per unit, the derived
  expectation (`corpus-derived`), the per-unit census, the independent
  `ast-census.py` comparison, and the source-text signature check. The pinned
  `census.tsv` (**990** rows, **28,725 project nodes**) is frozen and never
  rewritten by a run.
- `--equivalence` — three rows comparing the importer's route with the hand
  parser over committed dumps: the two `Program`s are equal when both accept,
  and the refusal kind, construct and position are equal when both refuse. The
  fixtures are `eq-signature`, `eq-admitted` and `eq-refused`; `gen-dumps.sh`
  is their only producer.
- `--docs` — one row (`docs-page`): every token derived from `census.tsv`'s
  kind column and the driver's fixed vocabulary (`docsFixedTokens` in
  `tests/frontend/clang-import/ImportRun.lean`) must occur in this page. It
  checks presence, not placement; a reader checks the prose.

The independent instruments are the census script (a second reading of the same
dumps), the source-text signature check, and the hand parser via
`--equivalence`. Each mode may be selected alone; the full union is 86 rows.

## 9. Reproduction

On the recording worker, from the copied worktree root:

```sh
# The fixtures, declarations, expressions and refusals are committed.
bash tests/frontend/clang-import/check.sh --read --decls --exprs --refusals

# The corpus needs the R0 dump directory and the source/build roots it was
# recorded under. Set PYTHON when python3 is not on PATH.
PYTHON=/nix/store/9qkpw9669q6w9nl6bmh2k35nq76i52nf-python3-3.13.18/bin/python3 \
  bash tests/frontend/clang-import/check.sh --corpus \
  --dumps "$HOME/r0-build2/admission" --source "$HOME/shadow-src" \
  --build "$HOME/r0-build2"

# The equivalence dumps and their .i texts are committed; no clang is needed.
bash tests/frontend/clang-import/check.sh --equivalence \
  --dumps tests/frontend/clang-import/fixtures

bash tests/frontend/clang-import/check.sh --docs
```

`gen-dumps.sh` regenerates the three equivalence dumps when clang is available
(`bash tests/frontend/clang-import/gen-dumps.sh`). `extract-excerpts.sh`
regenerates the small committed excerpts from R0's dumps
(`bash tests/frontend/clang-import/extract-excerpts.sh --astdir DIR`). The full
item gate runs `lake build`, `tests/checks/axioms.sh`,
`tools/check_parser_source.sh --gate`, and then the harness; the equivalence
group is a second harness invocation because one `--dumps` directory cannot
name both the corpus dumps and the fixtures.

## 10. Limits

- R1 admits nothing and makes no typing claim: mapped syntax is not admitted
  syntax, and every downstream rule belongs to R2/R4.
- One Clang version (21.1.8), one C profile (`gnu2x`) and one recording host.
  No compiler, ABI or machine correspondence is claimed.
- The corpus distribution is an import result for the syntax layer, not an
  importability claim. In particular `nss`'s `RecoveryExpr` refusal is R0 §9's
  known atomic limit, which R4 disposes of.
- The equivalence dumps are reviewed snapshots of one Clang run with the first
  marker rewritten and every address normalized to `0x0`. No row regenerates
  them, so a changed Clang version could change the dump text without a row
  noticing. `gen-dumps.sh`'s address substitution is textual, not positional.
- The text AST prints an integer literal's value and type but not its radix, so
  the importer emits the decimal spelling. Exact program equality on the
  equivalence fixtures therefore uses decimal literals (`0xFF` and `255` have
  the same value, but only the latter is reproducible).
- The `malformedDump` refusal path and the `unresolvedType` case where a name
  is absent from both the printed and canonical spellings are implemented but
  not exercised by a row.
- `--docs` checks token presence only; it does not check that a token sits in
  the claim it belongs to.
- The R1→R2 interface table tracks the current `Translate` refusal sites. The
  R4 subset extension now admits direct `return f(args)` of defined, library or
  registry callees and string-literal call arguments; the table names those as
  admitted rather than refused, while other call-in-expression positions and
  non-argument string positions remain refused.
