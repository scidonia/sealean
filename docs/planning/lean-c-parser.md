# Lean C parser for the admitted subset

This page is the normative record of the Lean C front end in
`Sealean/C/Frontend/{Cabs,Lexer,Parser}.lean`, the differential harness in
`tests/parser/`, and the driver `tools/parser_differential.sh`. It names the
vendored Cabs source and its pins, the admitted and refused construct sets, the
cpp/`#line` boundary, the position convention, the differential rows and their
modes, the licences, and the limits of the claim.

The parser consumes **preprocessed C text** and returns the **real generated
Cabs `translation_unit`**; it does not implement, verify or replace the C
preprocessor. The Cabs types are vendored from the pinned `cerberus-lean` fork,
not transcribed. The oracle fixtures under `tests/oracle/cabs/` are a
development reference, read-only at every stage; the Lean parser is the
delivery. Nothing on this route is part of a kernel proof, and no compiler,
binary, ABI, exploit or reachability claim is made from it.

## 1. Vendored Cabs types

`Sealean/C/Frontend/Cabs.lean` is the flat, verbatim concatenation of the
transitive import closure of the fork's generated `Cabs` module.

- Source tree: `OathTech/cerberus-lean` at commit
  `77229f8463f27c86b9ed1fa8d9cfbd8888b7d070` — the fork whose
  `lean_frontend/CabsImport.lean` consumes this schema.
- Lean prelude generator: `OathTech/lem-lean` at commit
  `2220010bc25f0c5682d8200f016e786ee66d65c6`, the revision hard-pinned in the
  fork's `lean_frontend/lakefile.toml` as `LemLib`.
- Tracked file sha256:
  `9fbedf88cba5c2dfcd04ea9244736e65f9c13b5b9bda3b70dcf773493bf7cf53`.
- Closure: **48 modules, 18,742 declaration lines**; the tracked file is
  18,829 lines including the provenance and licence header and the hoisted
  imports.
- Module markers: exactly 48 lines matching
  `/- ===== vendored module <name> ===== -/`, in dependency order.

### 1.1 Regeneration recipe

The fork's Lean prelude is generated from the same `frontend/model/*.lem`
sources the OCaml frontend uses. The recorded run installed `lem` from the
pinned `lem-lean` revision in the fork's local switch and ran the fork's
`make lean-prelude-src` target, which invokes:

```sh
lem -wl ign -wl_rename warn -wl_pat_red err -wl_pat_exh warn \
    -outdir lean_frontend/generated -cerberus_pp -lean <LEM_SRC_LEAN>
```

`<LEM_SRC_LEAN>` is the Makefile's list: the fork's `frontend/model` and
`frontend/concurrency` `.lem` files with `core_unstruct.lem` filtered out, plus
`lean_switches.lem`. The run wrote 172 modules with `Cabs.lean` at 3,930 lines;
the target copies the fork's hand-written Lean support files into the same
output directory. The recorded run used a scratch `-outdir` and did not mutate
the fork checkout.

The tracked file is assembled from the closure of the generated `Cabs.lean`
only: starting at `Cabs`, the closure walks `import` edges through generated
modules, the fork's hand-written `lean_frontend/` support modules, and
`lem-lean/lean-lib`, skipping Lean core modules. The modules are concatenated
verbatim in dependency order, each preceded by a `vendored module <name>`
marker; every `import` line is removed (the single-file form makes them
redundant) and the four core imports below are hoisted to the top. No
constructor, structure, field, type, instance, definition, comment or proof is
edited, renamed, reordered or dropped. Regenerating the closure and diffing it
against the tracked file leaves exactly the provenance and licence header and
the hoisted import block as added bytes.

The 48 modules, in dependency order:

```text
LemLib, CerbStop, CerbStopSites, CerbLocation, CerberusFresh, CerbDebug,
LemLib.Bool, LemLib.Basic_classes, LemLib.Function, LemLib.Maybe,
LemLib.Tuple, LemLib.Num, LemLib.List, LemLib.Sorting, LemLib.Set_helpers,
LemLib.Set, LemLib.Relation, LemLib.Either, LemLib.Map, LemLib.String,
LemLib.Word, LemLib.Show, LemLib.Pervasives, LemLib.Function_extra,
LemLib.Assert_extra, LemLib.Maybe_extra, LemLib.Map_extra,
LemLib.Num_extra, LemLib.Set_extra, LemLib.List_extra, LemLib.String_extra,
LemLib.Show_extra, LemLib.Machine_word, LemLib.Pervasives_extra,
LemLib.Bridges, Loc, Boot, Debug, Utils, Enum, Symbol, CerbGlobal, Global,
IntegerType, Annot, Ctype, Cn, Cabs
```

The generated root names are preserved exactly (`translation_unit`,
`cabs_expression`, `Declarator`, `TSpec_struct`, …), so the parser constructs
the same inductives the fork's `CabsImport` decodes. The hoisted imports are:

```lean
import Init.Data.String.Lemmas.Basic
import Init.Data.String.Lemmas.IsEmpty
import Lean.Data.Json.Parser
import Lean.Data.Json.Printer
```

### 1.2 Vendor rows

`tools/parser_differential.sh --vendor` asserts four static properties of the
tracked file and needs no runtime, no compiler and no Lean build:

```text
PASS vendor-sha256      the file's sha256 is the digest above
PASS vendor-markers     exactly 48 `vendored module` marker lines
PASS vendor-imports     the four hoisted imports and no other import line
PASS vendor-provenance  the header names both pinned upstream commits
```

The digest pin detects edits; it does **not** prove provenance. Provenance rests
on the recorded regeneration recipe and a reviewer's comparison of a regenerated
closure against the tracked file, where only the header and hoisted imports may
differ.

## 2. Lexer, cpp and position convention

`Lexer.lex (inputPath src : String) : Except ParseError (List Token)` is the
lexical entry point. Every token carries a `CerbLocation.Pos` and its kind and
text. `ParseError` is the shared structured error: `kind`
(`lexical` | `unsupportedConstruct`), `construct` (the refused construct's
exact name), `file`, `line`, `col`.

### 2.1 cpp vector and staging

The differential preprocesses each unit with the oracle's pinned vector, cwd the
stage directory:

```sh
gcc -std=c11 -E -CC -Wno-builtin-macro-redefined -nostdinc -undef -D__cerb__ \
    '-D__attribute__(x)=' -DCERB_WITH_LIB \
    -I prefix/lib/cerberus-lib/runtime/libc/include \
    -I prefix/lib/cerberus-lib/runtime/libc/include/posix \
    -I . \
    -include prefix/lib/cerberus-lib/runtime/libc/include/builtins.h \
    repo/<unit source>
```

`btree_native_probe` adds
`-D 'BTREE_PIN_C="repo/c/sqlite-btree/btree_pin.c"'`. The staging layout is the
oracle's: `prefix/lib/cerberus-lib/runtime` links to the supplied runtime tree
and `repo` links to the repository, so no absolute path reaches a comparison.
`-undef` removes the compiler's predefined macros. The `gcc` of the pinned
toolchain must be on `PATH`; on a host whose shell carries no `gcc`, prefix the
pinned wrapper directory from `docs/planning/cerberus-oracle.md` §8. The script
fails closed with a setup error when `gcc` or `--runtime` is missing and never
silently skips a unit.

The runtime tree comes from the C2 recipe; `--runtime DIR` takes the directory
containing `libc/` and `include/`. The same `gcc` and runtime that produced the
fixtures are the prerequisite.

### 2.2 `#line` markers

The lexer consumes a line marker of the form `# <line> "<file>" [tail]` at the
start of a line and emits **no token**. The marker's number and file apply to
the **next** line. Trailing text after the closing quote is accepted and
ignored; it need not be numeric flags. A `# 0 "<built-in>"` or
`# 0 "<command-line>"` pseudo-file is accepted and does not remap: only a
positive line number adds a mapping, so the next line continues the last
positive marker's mapping. Any other `#` directive — `#pragma`, `#ident`, the
keyword spelling `#line`, or a bare `#` — is a lexical refusal naming the
directive. The Cerberus magic-comment openers `/*@` and `/*$` are refused as
`magic-comment`; plain `/* … */` and `// …` comments, including `-CC`-preserved
comments, are consumed trivia and emit no token.

### 2.3 Position fields

For the compared declarations:

- `file` and `line` come from the last positive marker, with the marker's number
  applying to the next line;
- `col` is the 1-based column in the preprocessed line;
- `lexingFile` is the constant input path argument (`repo/<unit>.c`);
- `lexingLine` is the 1-based physical line of the preprocessed stream.

**Pre-marker convention (an item choice, not oracle parity).** Before any
positive marker, the lexer uses `file = inputPath` and `line = 1`, with `col`
and `lexingLine` as above. The oracle's line-map lookup falls back to
`(init file, physical line)` when no entry exists, so the two differ only for a
token on a physical line other than 1 before the first positive marker. `gcc`
emits `# 0` pseudo-file lines before the first token and a positive marker
before the first admitted unit's tokens, so **no admitted unit exercises the
difference**. The convention is fixed by the plan and pinned by
`tests/parser/LexerRow.lean`'s pre-marker row; it is not presented as oracle
parity.

## 3. Admitted constructs

`Parser.parseUnit (inputPath src : String) : Except ParseError
translation_unit` is the single parser entry point. The admitted set is the
**Cabs AST constructor vocabulary** in Lean spelling; the authoritative list is
`admittedTags` in `tests/parser/CabsDiff.lean` (142 names), and the driver
enforces it (§3.4). A construct outside that set is refused, never replaced by
a partial AST or a hand-written parallel node.

### 3.1 Differentially evidenced

The six fixtures exercise these constructors; each has `fixture=` and
`parser=` count rows equal on both sides:

- Translation unit and declarations: `TUnit`, `EDecl_decl`, `EDecl_func`,
  `FunDef`, `Declaration_base`, `Declaration_static_assert`, `InitDecl`,
  `specifiers` with its six fields `storage_classes`, `type_specifiers`,
  `type_qualifiers`, `function_specifiers`, `alignment_specifiers`,
  `specifier_attributes` (the JSON key is `specifier_attrs`); `Attrs`,
  `attribute0`, `Identifier`.
- Specifiers and types: `TSpec`; `TSpec_void`, `TSpec_char`, `TSpec_short`,
  `TSpec_int`, `TSpec_long`, `TSpec_float`, `TSpec_double`, `TSpec_signed`,
  `TSpec_unsigned`, `TSpec_struct`, `TSpec_union`, `TSpec_name`;
  `Struct_declaration`, `SDecl_simple`, `AS_expr`; `Q_const`, `Q_restrict`,
  `Q_volatile`; `SC_typedef`, `SC_extern`, `SC_static`, `FS_Noreturn`.
- Declarators: `Declarator`, `PDecl`, `DDecl_identifier`, `DDecl_function`,
  `DDecl_array`, `DDecl_declarator`, `ADecl`, `ADeclSize_expression`, `Params`,
  `PDeclaration_decl`, `PDeclaration_abs_decl`, `Type_name`, `AbsDecl_pointer`.
- Initializers: `Init_expr`, `Init_list`, `Desig_member`, `Static_assert`.
- Statements: `CabsStatement`, `CabsSblock`, `CabsSdecl`, `CabsSexpr`,
  `CabsSif`, `CabsSwhile`, `CabsSdo`, `CabsSfor`, `CabsSreturn`, `CabsSnull`,
  `CabsSbreak`, `FC_expr`.
- Expressions: `CabsExpression`, `CabsEident`, `CabsEconst`
  (`CabsInteger_const`, `CabsCharacter_const`), `CabsEstring`,
  `CabsEsubscript`, `CabsEcall`, `CabsEmemberof`, `CabsEmemberofptr`,
  `CabsEpostincr`, `CabsEpostdecr`, `CabsEpreincr`, `CabsEunary`,
  `CabsEsizeof_expr`, `CabsEsizeof_type`, `CabsEalignof`, `CabsEcast`,
  `CabsEbinary`, `CabsEcond`, `CabsEassign`, `CabsEcomma`, `CabsEassert`,
  `CabsEoffsetof`.
- Operator and literal enums are admitted as families because the grammar
  production is uniform: `cabs_binary_operator`, `cabs_unary_operator`,
  `cabs_assignment_operator`, `cabs_integer_suffix`, `cabs_character_prefix`,
  `cabs_encoding_prefix`, `storage_class_specifier`, `cabs_type_qualifier`,
  `function_specifier`. The rows report the members the fixtures exercise.
  Unexercised members are either exercised by a focused row (§3.2) or admitted
  by the family exemption of §3.4; none is claimed as observed.

`CabsEpostdecr`, `TSpec_float`, `CabsSnull` and `CabsSbreak` are
fixture-evidenced (3, 2, 76 and 3 occurrences respectively) and need no focused
row.

### 3.2 Focused rows (not fixture-evidenced)

Eight admitted tags have zero fixture occurrences and are exercised by one
preprocessed snippet each under `tests/parser/focused/`, compared against an
expected Cabs term in `tests/parser/CabsRun.lean`:

| tag | snippet body |
| --- | --- |
| `CabsScontinue` | `void f(void) { while (1) continue; }` |
| `CabsEpredecr` | `void f(void) { int x = 0; --x; }` |
| `AS_type` | `_Alignas(int) int x;` |
| `FC_decl` | `void f(void) { for (int i = 0; i < 3; i++) ; }` |
| `SC_auto` | `void f(void) { auto int y; }` |
| `SC_register` | `void f(void) { register int x; }` |
| `SC_Thread_local` | `_Thread_local int z;` |
| `FS_inline` | `inline void f(void) { }` |

These are focused checks, not oracle differential: no fixture exists for them.
The three storage-class members belong to the admitted
`storage_class_specifier` family, and `FS_inline` belongs to the admitted
`function_specifier` family; the focused rows give the previously unexercised
members evidence. The `unit focused-<stem>` and
`construct <tag> fixture=<expected> parser=<observed>` rows are the evidence;
the `constructs` value is the parsed non-location histogram sum, which equals
the sum of the expected `fixture=` counts.

### 3.3 Family boundaries

Variadic prototypes are admitted because the fixtures' `stdio.h` prelude
carries `Params` with `is_variadic` true. Parenthesised **named** declarators
(`DDecl_declarator`) are admitted because `stdlib.h`'s `qsort` parameter uses
one. Abstract parenthesised and direct abstract declarator forms are refused
(§4).

### 3.4 Admitted-set rule (enforced)

`tests/parser/CabsRun.lean` enforces three rules over a run's row tags, using
`admittedTags`, `focusedTags` and `enumFamilyTags` from `CabsDiff.lean`:

1. every tag observed in a fixture, or occurring in a focused row's expected or
   parsed term, is in `admittedTags`;
2. every `focusedTags` entry occurs in at least one focused row's expected or
   parsed term;
3. every `admittedTags` entry is observed, focused, or a member of an exempt
   enum family.

The exempt set is exactly the admitted constructors of the nine enum families
`cabs_unary_operator`, `cabs_binary_operator`, `cabs_assignment_operator`,
`cabs_integer_suffix`, `cabs_character_prefix`, `cabs_encoding_prefix`,
`storage_class_specifier`, `cabs_type_qualifier` and `function_specifier`, as
recorded in `enumFamilyTags` (58 names). `Q_Atomic` is refused and is not in
the exempt set.

A clean run that selected differential or focused rows prints
`PASS admitted-set`. The row is guarded by a same-run synthetic control: the
predicate is run over injected tags and must report one violation of each of
the three classes, so a check that silently passed everything would fail the
row. A violation prints `FAIL admitted-set: <detail>` and exits 1; a
refusal-only run prints no such row.

## 4. Refused constructs

Every construct outside the admitted set returns one `ParseError` value with
`kind = unsupportedConstruct` (parser) or `kind = lexical` (lexer) and the exact
construct string; no prefix AST, no fallback, no silent skip. A refused keyword
is refused at its first occurrence, before any partial node is built.

The refused parser constructs, by the outermost Cabs node of the alternative:

- Statements: `CabsSswitch`, `CabsScase`, `CabsSdefault`, `CabsSgoto`,
  `CabsSlabel`, `CabsSpar`, `CabsSasm`, `CabsScaseGNU`.
- Expressions: `CabsEgeneric`, `CabsEcompound`, `CabsEprint_type`,
  `CabsEbmc_assume`, `CabsEva_start`, `CabsEva_copy`, `CabsEva_arg`,
  `CabsEva_end`, `CabsElabel_addressGNU`, `CabsEgcc_statement`,
  `CabsEcondGNU`, `CabsEbuiltinGNU`, `CabsFloating_const`; `attribute0` with a
  non-empty `attr_args`.
- Declarations and types: `TSpec_enum`; `TSpec_typeof_expr`,
  `TSpec_typeof_type`; `TSpec_Bool`, `TSpec_Complex`, `TSpec_Atomic`;
  `Q_Atomic`; `SDecl_bitfield`; `Declaration_attribute`; `Struct_assert`;
  `AbsDecl_direct`; `ADeclSize_asterisk`; `Desig_array`; all `EDecl_*CN`
  constructors.
- Lexical refusals (`kind = lexical`): `#<word>` for any directive other than a
  line marker (`#pragma`, `#ident`, the keyword `#line`, bare `#`), and
  `magic-comment`.
- Parser-refused keywords (`kind = unsupportedConstruct`): `switch`, `goto`,
  `enum`, `typeof`, `_Generic`, `_Bool`, `_Complex`, `_Atomic`, `asm`,
  `__asm__`, `__volatile__`, `__builtin_types_compatible_p`,
  `__builtin_choose_expr`, the `__cerb_va_*` forms, `__cerb_printtype` and
  `__BMC_ASSUME`.

Subsumed names: `DAbs_abs_declarator`, `DAbs_array`, `DAbs_function` are
refused under `AbsDecl_direct`; `ADeclSize_asterisk` shares that direct
abstract production. `CabsSmarker` and `EDecl_magic` are refused lexically as
`magic-comment` (a comment-only file never reaches the parser), so no parser
error names them. The `EDecl_*CN` constructors are likewise unreachable through
the admitted text: CN declarations live inside `/*@ … @*/` magic comments,
which the lexer refuses as `magic-comment` before the parser runs. The refusal
manifest `tests/parser/refusal/manifest.tsv` carries **43 rows** over these
constructs, each with a snippet, the exact
`kind`/`construct`, and an affirmative twin. `CabsSasm` and
`CabsEbuiltinGNU` each have two rows with different spellings.

Each refusal row passes only when the snippet returns the manifest's exact
`kind` and `construct` at `refusal/<row>.c:1` **and** the affirmative twin
parses without error and contains the manifest's `twin_tag`. A blanket-refusing
parser fails the twin; a blanket-accepting parser fails the refusal. A twin's
only evidence is this gate: it is not compared against an oracle fixture.

## 5. Differential against the C2 fixtures

### 5.1 Fixtures and decoder

The six fixtures are `tests/oracle/cabs/<unit>.cabs.json` for
`btree_layout_probe`, `btree_native_probe`, `btree_pin`, `wal_layout_probe`,
`wal_native_reference` and `wal_pin`, pinned byte-for-byte by
`tests/oracle/cabs/manifest.tsv`. The harness opens them read-only; the
fixtures-readonly row compares their sha256 values before and after a `--verify`
run.

`tests/parser/CabsDiff.lean` begins with the fork's
`lean_frontend/CabsImport.lean` at fork commit `77229f8`, sha256
`4c4d952aa5a23bb637d8498a6ea8b541fd75ad4853b8a55d530b4204259b8928`. The decoder
portion — the whole fork file through `end CabsImport` and the post-namespace
`runDigest` helper — is copied verbatim after a provenance header, except its
import block; the file then adds the comparator, histogram and perturbation
code. The fork imports four modules — `Lean.Data.Json`, `Cabs`,
`CerbLocation`, `Std.Data.HashSet`; `Cabs` and `CerbLocation` resolve to
`Sealean.C.Frontend.Cabs`, so the import block is
`Sealean.C.Frontend.Cabs`, `Lean.Data.Json` and `Std.Data.HashSet`. The
`CabsImport` namespace and `parseJson : String → Except String (String ×
translation_unit)` are unchanged; the returned digest is validated but not
compared.

`tests/parser/CabsRun.lean` imports `Sealean.C.Frontend.Parser` and
`CabsDiff`. The driver is compiled as a staged olean:

```sh
lake env lean -R tests/parser -o <stage>/leanlib/CabsDiff.olean \
    -i <stage>/leanlib/CabsDiff.ilean tests/parser/CabsDiff.lean
```

and run with `LEAN_PATH=<stage>/leanlib:<repository LEAN_PATH>` so it resolves
both the staged decoder and the built parser/library oleans. The script also
runs `lake build Sealean.C.Frontend.Parser` before the driver.

### 5.2 What is compared

`parseUnit` parses the identically preprocessed unit; `CabsImport.parseJson`
decodes the fixture; the harness compares the **whole `TUnit`, prelude
included**, field by field. Every `CerbLocation.Loc` is ignored (the oracle
writes regions, the parser writes points), and `Symbol.identifier` is compared
by its name string only. Every other field — attributes, specifier lists,
operator enums, suffixes, literal text, booleans, options — is compared
exactly. A node outside the admitted constructors is an explicit
`unsupported <node> <tag>` error, never a silent success.

The declaration origin split classifies each top-level declaration by its begin
location's `file`, stripping at most one leading `./`: `origin_unit` when the
stripped file equals the unit input path, otherwise `origin_prelude`. Both
sides' splits must agree; `decls = origin_unit + origin_prelude`.

The position rows compare the `file`, `line` and `lexingLine` of each
unit-originated top-level declaration with the fixture's declaration at the
same index, after stripping at most one leading `./` from each side. `col`,
end positions, cursors and nested-node locations are **not** compared.

### 5.3 Rows and modes

The integrated gate command is:

```sh
PATH=<pinned-gcc-wrapper>/bin:$PATH bash tools/parser_differential.sh \
    --verify --refusals --negative --runtime <runtime tree>
```

It prints:

```text
unit <name> decls=<n> constructs=<n> origin_unit=<n> origin_prelude=<n> status=pass
construct <tag> fixture=<n> parser=<n> status=pass
position <unit> <index> file=<f> line=<n> lexingLine=<n> status=pass
refuse <construct> file=<f> line=<n> status=pass
PASS negative-comparator
PASS fixtures-readonly
PASS admitted-set
```

`constructs` is the total number of Cabs AST constructor nodes counted by the
same non-location histogram that prints the `construct` rows — the sum of the
per-tag counts, not the number of distinct tags. A `construct` row is printed
for each tag present in either side of a differential job, or in the focused
expected term; counts must be equal.

The observed integrated run on the item branch prints **939 passed, 0 failed**:

| rows | count |
| --- | --- |
| `unit` (6 fixtures + 8 focused) | 14 |
| `construct` (fixtures + focused) | 741 |
| `position` | 138 |
| `refuse` (43 manifest rows) | 43 |
| `PASS negative-comparator` | 1 |
| `PASS fixtures-readonly` | 1 |
| `PASS admitted-set` | 1 |

The six fixture `unit` rows are:

```text
unit btree_layout_probe decls=256 constructs=18367 origin_unit=12 origin_prelude=244
unit btree_native_probe decls=255 constructs=19297 origin_unit=28 origin_prelude=227
unit btree_pin         decls=127 constructs=12692 origin_unit=54 origin_prelude=73
unit wal_layout_probe  decls=193 constructs=8140  origin_unit=2  origin_prelude=191
unit wal_native_reference decls=212 constructs=16446 origin_unit=26 origin_prelude=186
unit wal_pin           decls=85  constructs=4091  origin_unit=16 origin_prelude=69
```

Modes:

- `--vendor` runs only the four vendor rows and combines with nothing.
- `--verify --runtime DIR` runs the six differential jobs and the eight focused
  rows; it requires the pinned `gcc` on `PATH`.
- `--refusals` runs the 43 manifest rows and their twins; it needs no runtime
  and no compiler because the snippets are checked-in preprocessed text.
- `--negative` is a modifier requiring `--verify` or `--refusals`. With
  `--verify` it perturbs a non-location scalar field of a parsed unit (an
  identifier name) and requires the comparator to report a mismatch, printing
  `PASS negative-comparator`; with `--refusals` the affirmative twins are the
  selective control.
- `--verify` and `--refusals` combine; the gate uses both.
- Exit status is 0 when every selected row passed, 1 on a row failure, and 2 on
  usage or setup error. The script resolves the repository root from its own
  path; its only writes are its staging directory and the toolchain's build
  output under the repository's `.lake`. It writes no tracked file and never
  opens a fixture for writing.

## 6. Build and checks

The front end is part of the `Sealean` library: `lake build` compiles the
vendored types and the parser. The harness, contract file, snippets and
fixtures are test-only and are not part of `lake build`.

```sh
lake build
bash tests/checks/axioms.sh
```

`bash tests/checks/axioms.sh` is unchanged; no theorem depends on the vendored
file or the parser. On the recorded lane, the assembled tree built 76 jobs and
the axioms script exited 0.

## 7. Limits and trust boundary

- **The vendor pin detects edits, not provenance.** Provenance rests on the
  recorded recipe, the 48 module markers, and a reviewer's comparison of a
  regenerated closure against the tracked file.
- **Locations are normalised.** `col`, end positions, cursors and nested-node
  locations are outside the differential. Only top-level declaration
  `file`/`line`/`lexingLine` are compared by the position rows. The parser's
  use of `Loc.point` for every emitted node is established by inspection of
  `Parser.lean`, not by a differential row, because the comparator ignores
  locations.
- **Pre-marker positions diverge by design.** The lexer uses `line = 1` before
  the first positive marker; the oracle falls back to the physical line. No
  admitted unit exercises the difference, and the page does not claim parity.
- **Refusal twins are validated only through the gate.** A twin is evidence
  only when its `refuse` row runs; no oracle fixture exists for the refused or
  focused constructs.
- **The admitted set is bounded by six fixtures plus eight focused snippets.**
  Enum-family members that neither side exercises are admitted by family and
  are not claimed as observed. A regenerated fixture with a different header
  set or unit surface changes the measured set and is a plan/contract revision,
  not a silent refresh.
- **No preprocessor.** The lexer/parser consumes preprocessed text; the cpp
  vector is an external build step, and its implementation is not modeled or
  verified.
- **No compiler or binary claim.** This route establishes structural agreement
  of the parsed Cabs AST with the pinned oracle on six units and eight focused
  snippets. It does not establish C semantics, executable behavior, ABI
  compatibility, or a compiler correspondence.

## 8. Licences

- The `cerberus-lean` fork is distributed under the **BSD 2-Clause** licence,
  apart from the exceptions listed in its `THIRD_PARTY_FILES.md`. The headers
  of both vendored files (`Sealean/C/Frontend/Cabs.lean` and the decoder block
  in `tests/parser/CabsDiff.lean`) carry the fork's copyright notice,
  conditions and disclaimer verbatim, alongside the fork commit and generator
  pins.
- The Lem runtime modules (`LemLib` and its 29 runtime modules) come from
  `lem-lean`, distributed under the **BSD 3-Clause** licence except the
  Pset/Pmap translations, which retain the upstream **GNU Library General
  Public License** terms. The vendored `LemLib` text retains those notices.
- The repository is **Apache-2.0**. Vendoring does not relicense the upstream
  bytes, and no relicensing is claimed.
- The vendored LemLib text carries five upstream `sorry`s in its `Pset`
  operations. They are unedited upstream bytes; no theorem in this repository
  depends on them, and the axioms gate remains green.

## 9. Relationship to the C2 oracle bridge

The fixture producer, its pinned OCaml build and the cpp vector are documented
in `docs/planning/cerberus-oracle.md`. That page's statement that SeaLean had no
Cabs import is historical at this revision: the vendored `Cabs.lean` and the
vendored decoder in `tests/parser/CabsDiff.lean` are the Lean consumption path,
and the differential above is where executable consumption lands. The bridge's
fixtures remain read-only and its trust boundary is unchanged.
