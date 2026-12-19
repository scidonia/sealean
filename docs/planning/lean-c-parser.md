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
  `f1ca49d4ecb88675b47520452c00a45d6f4cc44e6f910d2fd5be55a318e261cf`.
- Closure: **48 modules; the module-body text is 18,742 lines**, including the
  hoisted imports and the 48 `vendored module` marker lines. The tracked file
  is 18,906 lines: the 18,742 body lines plus the 163-line provenance and
  licence header and its separating blank line.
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
on the recorded regeneration recipe and a comparison of a regenerated closure
against the tracked file, where only the header and hoisted imports may differ.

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

### 2.2 `#line` markers and directives

The lexer handles a `#` in token position as a directive; a directive line
begins with optional horizontal whitespace then `#`, and a directive emits
**no token**. Two line-marker forms are accepted:

- `# <line> "<file>" [tail]` — the numeric form requires horizontal whitespace
  between `#` and the line number and between the line number and the opening
  quote. Trailing text after the closing quote is accepted and ignored; it need
  not be numeric flags.
- `#line <line> ["file"]` — optional horizontal whitespace is allowed after
  `#`, between `line` and the line number, and between the line number and an
  optional quoted filename. Without a quoted filename, only trailing horizontal
  whitespace up to the newline or end of input is accepted; a tail is consumed
  and ignored only after a quoted filename.

A marker filename is source spelling with no escape decoding; an empty `""`
filename is accepted. The marker's number applies to the **next** physical
line, and later physical lines continue the count. A positive number adds a
mapping; a line number of zero is accepted and does not remap, so the next line
continues the last positive marker's mapping, including its file. A `#line`
without a filename keeps the file of the previous positive marker, or the input
path when no positive marker exists. A `# 0 "<built-in>"` or
`# 0 "<command-line>"` pseudo-file is therefore consumed without remapping.

`#pragma` is accepted and inert: after the directive word the lexer consumes
the rest of the physical line, up to but not including the newline or end of
input, as raw text and emits no token. A trailing backslash does not splice the
next line; `//`, `/*`, quotes and other bytes on the pragma line have no
comment, string or continuation meaning. A pragma line does not change the
marker mapping and occupies its physical line like any other line.

The directive word is the maximal identifier-continuation run after optional
horizontal whitespace after `#`. Any other directive word — including macro,
include, conditional-compilation and diagnostic directives such as `#define`,
`#undef`, `#include`, `#if`, `#ifdef`, `#ifndef`, `#elif`, `#else`, `#endif`,
`#error`, `#warning`, `#ident` and `#sccs` — is a lexical refusal. The refused
`construct` is `#` followed by that word with whitespace omitted (`# define`
names `#define`), or `#` alone for a bare `#` (followed by a newline, end of
input, or a non-word character). A malformed `#line` (missing number, trailing
text after an unquoted number, or an unclosed filename quote) refuses as
`#line`; a malformed numeric marker keeps the existing refusal spelling
(`# 1` names `#1`, `#1 "f"` names `#1`, `# 2` without a filename names `#2`).
The refusal is reported at the `#` under the current marker mapping, as `kind =
lexical`. No macro expansion, conditional compilation, `#include` resolution or
continuation splicing is implemented.

The Cerberus magic-comment openers `/*@` and `/*$` are refused as
`magic-comment`; plain `/* … */` and `// …` comments, including `-CC`-preserved
comments, are consumed trivia and emit no token.

### 2.3 Position fields

For the compared declarations:

- `file` and `line` come from the last positive marker, with the marker's number
  applying to the next line; a `#line` without a filename keeps the previous
  positive marker's file, or the input path when no positive marker exists, and
  zero markers and `#pragma` lines do not remap;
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
  `TSpec_typeof_type`; `TSpec_Complex`, `TSpec_Atomic`;
  `Q_Atomic`; `SDecl_bitfield`; `Declaration_attribute`; `Struct_assert`;
  `AbsDecl_direct`; `ADeclSize_asterisk`; `Desig_array`; all `EDecl_*CN`
  constructors.
- Lexical refusals (`kind = lexical`): `#<word>` for any directive word other
  than a line marker or `#pragma` (the maximal identifier-continuation run
  after optional horizontal whitespace, whitespace omitted, so `# define` names
  `#define`), bare `#`, a malformed `#line` as `#line`, malformed numeric line
  markers with the existing directive spelling (such as `#1`), and
  `magic-comment`.
- Parser-refused keywords (`kind = unsupportedConstruct`): `switch`, `goto`,
  `enum`, `typeof`, `_Generic`, `_Complex`, `_Atomic`, `asm`,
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
manifest `tests/parser/refusal/manifest.tsv` carries **42 rows** over these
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

The integrated run's groups sum to **938 passed, 0 failed** after the refusal
row's removal (the refusal group is the re-observed 42):

| rows | count |
| --- | --- |
| `unit` (6 fixtures + 8 focused) | 14 |
| `construct` (fixtures + focused) | 741 |
| `position` | 138 |
| `refuse` (42 manifest rows) | 42 |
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
- `--refusals` runs the 42 manifest rows and their twins; it needs no runtime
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
file or the parser.

## 7. Limits and trust boundary

- **The vendor pin detects edits, not provenance.** Provenance rests on the
  recorded recipe, the 48 module markers, and a comparison of a regenerated
  closure against the tracked file.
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
  set or unit surface changes the measured set and is a documented contract
  change, not a silent refresh.
- **No preprocessor.** The lexer/parser consumes preprocessed text; the cpp
  vector is an external build step, and its implementation is not modeled or
  verified. The lexer consumes inert `#pragma` lines and line markers
  (`# <line> "<file>" [tail]` and `#line <line> ["file"]`) only to maintain
  source positions and refuses every other directive; it implements no macro
  expansion, conditional compilation, `#include` resolution, or backslash-newline
  continuation splicing. Inert `#pragma` and marker handling is a lexer
  boundary, not a preprocessing-conformance or oracle-parity claim.
- **No compiler or binary claim.** This route establishes structural agreement
  of the parsed Cabs AST with the pinned oracle on six units and eight focused
  snippets. It does not establish C semantics, executable behavior, ABI
  compatibility, or a compiler correspondence.

## 8. Licences

- The `cerberus-lean` fork is distributed under the **BSD 2-Clause** licence,
  apart from the exceptions listed in its `THIRD_PARTY_FILES.md`. Both vendored
  headers (`Sealean/C/Frontend/Cabs.lean` and the decoder block in
  `tests/parser/CabsDiff.lean`) carry the fork's copyright notice, conditions
  and disclaimer word-for-word (the comment wraps them differently); the
  `Cabs.lean` header names the fork commit and the
  LemLib pin, and the decoder header names the fork commit and its sha256.
- The Lem runtime modules (`LemLib` and its 29 runtime modules) come from
  `lem-lean`, distributed under the **BSD 3-Clause** licence except the
  Pset/Pmap translations, which retain the upstream **GNU Library General
  Public License** terms. Appendix A reproduces the `lem-lean` `LICENSE` (the
  BSD-3-Clause notice, the GNU Library General Public License and the OCaml
  linking exception); the Pset/Pmap source notices remain in the vendored
  `LemLib` text, and the `Cabs.lean` header also carries the Lem BSD 3-Clause
  notice next to the fork notice.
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

## Appendix A — `lem-lean` licence

The complete `lem-lean` `LICENSE` at commit `2220010bc25f0c5682d8200f016e786ee66d65c6` is reproduced verbatim below: the BSD 3-Clause notice for the default licence, the GNU Library General Public License Version 2 for the Pset/Pmap translations, and the OCaml linking exception retained for those files.

```text
Lem

(c) 2010-2026
Dominic Mulligan,
Kathryn E. Gray,
Scott Owens,
Peter Sewell, 
Thomas Tuerk;
with additional contributions from
Basile Clement,
Brian Campbell,
Christopher Pulte,
David Sheets,
Fabian Immler
Frederic Loulergue,
Francesco Zappa Nardelli.
Gabriel Kerneis,
James Lingard,
Jean Pichon-Pharabod,
Justus Matthiesen,
Kayvan Memarian,
Kyndylan Nienhuis,
Lars Hupel,
Mark Batty,
Michael Greenberg
Michael Norrish,
Ohad Kammar,
Peter Boehm,
Robert Norton
Sami Mäkelä,
Shaked Flur
Stephen Kell,
Thibaut Pérami,
Thomas Bauereiss,
Thomas Williams,
Victor Gomes, and
emersion.

All files except ocaml-lib/pmap.{ml,mli}, ocaml-lib/pset.{ml,mli}, src/ulib,
the Pset/Pmap translations in lean-lib/LemLib.lean, and scripts/capped
are distributed under the following license: 

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions 
are met:
1. Redistributions of source code must retain the above copyright
notice, this list of conditions and the following disclaimer.
2. Redistributions in binary form must reproduce the above copyright
notice, this list of conditions and the following disclaimer in the
documentation and/or other materials provided with the distribution.
3. The names of the authors may not be used to endorse or promote
products derived from this software without specific prior written
permission.

THIS SOFTWARE IS PROVIDED BY THE AUTHORS ``AS IS'' AND ANY EXPRESS 
OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED
WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE 
ARE DISCLAIMED. IN NO EVENT SHALL THE AUTHORS BE LIABLE FOR ANY
DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE
GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS
INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER
IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR
OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN 
IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.



 
The following files are modified versions of map and set from the
Objective Caml library and are distributed under the GNU LIBRARY GENERAL
PUBLIC LICENSE Version 2 as below. 

ocaml-lib/pmap.mli
ocaml-lib/pmap.ml
ocaml-lib/pset.mli
ocaml-lib/pset.ml

The Lean translations of these implementations (the Pset and Pmap
namespaces in lean-lib/LemLib.lean) retain these GNU Library General Public
License terms and the source notices reproduced in that file. See
lean-lib/NOTICE.md for the source provenance and the scope of this notice.

The original OCaml linking exception referenced by the map/set headers is
reproduced below from OCaml 3.12.0 LICENSE (checked 2026-09-25):
https://github.com/ocaml/ocaml/blob/3.12.0/LICENSE
This restores the source notice for the files and translations named above;
it does not assign the src/ulib license to them or grant a new exception.

As a special exception to the GNU Library General Public License, you
may link, statically or dynamically, a "work that uses the Library"
with a publicly distributed version of the Library to produce an
executable file containing portions of the Library, and distribute
that executable file under terms of your choice, without any of the
additional requirements listed in clause 6 of the GNU Library General
Public License.  By "a publicly distributed version of the Library",
we mean either the unmodified Library as distributed by INRIA, or a
modified version of the Library that is distributed under the
conditions defined in clause 2 of the GNU Library General Public
License.  This exception does not however invalidate any other reasons
why the executable file might be covered by the GNU Library General
Public License.

scripts/capped is adapted from Cerberus's scripts/capped and retains the
BSD 2-clause notice reproduced in that script; it is not under Lem's
BSD 3-clause default.


                  GNU LIBRARY GENERAL PUBLIC LICENSE
                       Version 2, June 1991

 Copyright (C) 1991 Free Software Foundation, Inc.
 59 Temple Place - Suite 330, Boston, MA 02111-1307, USA
 Everyone is permitted to copy and distribute verbatim copies
 of this license document, but changing it is not allowed.

[This is the first released version of the library GPL.  It is
 numbered 2 because it goes with version 2 of the ordinary GPL.]

                            Preamble

  The licenses for most software are designed to take away your
freedom to share and change it.  By contrast, the GNU General Public
Licenses are intended to guarantee your freedom to share and change
free software--to make sure the software is free for all its users.

  This license, the Library General Public License, applies to some
specially designated Free Software Foundation software, and to any
other libraries whose authors decide to use it.  You can use it for
your libraries, too.

  When we speak of free software, we are referring to freedom, not
price.  Our General Public Licenses are designed to make sure that you
have the freedom to distribute copies of free software (and charge for
this service if you wish), that you receive source code or can get it
if you want it, that you can change the software or use pieces of it
in new free programs; and that you know you can do these things.

  To protect your rights, we need to make restrictions that forbid
anyone to deny you these rights or to ask you to surrender the rights.
These restrictions translate to certain responsibilities for you if
you distribute copies of the library, or if you modify it.

  For example, if you distribute copies of the library, whether gratis
or for a fee, you must give the recipients all the rights that we gave
you.  You must make sure that they, too, receive or can get the source
code.  If you link a program with the library, you must provide
complete object files to the recipients so that they can relink them
with the library, after making changes to the library and recompiling
it.  And you must show them these terms so they know their rights.

  Our method of protecting your rights has two steps: (1) copyright
the library, and (2) offer you this license which gives you legal
permission to copy, distribute and/or modify the library.

  Also, for each distributor's protection, we want to make certain
that everyone understands that there is no warranty for this free
library.  If the library is modified by someone else and passed on, we
want its recipients to know that what they have is not the original
version, so that any problems introduced by others will not reflect on
the original authors' reputations.

  Finally, any free program is threatened constantly by software
patents.  We wish to avoid the danger that companies distributing free
software will individually obtain patent licenses, thus in effect
transforming the program into proprietary software.  To prevent this,
we have made it clear that any patent must be licensed for everyone's
free use or not licensed at all.

  Most GNU software, including some libraries, is covered by the ordinary
GNU General Public License, which was designed for utility programs.  This
license, the GNU Library General Public License, applies to certain
designated libraries.  This license is quite different from the ordinary
one; be sure to read it in full, and don't assume that anything in it is
the same as in the ordinary license.

  The reason we have a separate public license for some libraries is that
they blur the distinction we usually make between modifying or adding to a
program and simply using it.  Linking a program with a library, without
changing the library, is in some sense simply using the library, and is
analogous to running a utility program or application program.  However, in
a textual and legal sense, the linked executable is a combined work, a
derivative of the original library, and the ordinary General Public License
treats it as such.

  Because of this blurred distinction, using the ordinary General
Public License for libraries did not effectively promote software
sharing, because most developers did not use the libraries.  We
concluded that weaker conditions might promote sharing better.

  However, unrestricted linking of non-free programs would deprive the
users of those programs of all benefit from the free status of the
libraries themselves.  This Library General Public License is intended to
permit developers of non-free programs to use free libraries, while
preserving your freedom as a user of such programs to change the free
libraries that are incorporated in them.  (We have not seen how to achieve
this as regards changes in header files, but we have achieved it as regards
changes in the actual functions of the Library.)  The hope is that this
will lead to faster development of free libraries.

  The precise terms and conditions for copying, distribution and
modification follow.  Pay close attention to the difference between a
"work based on the library" and a "work that uses the library".  The
former contains code derived from the library, while the latter only
works together with the library.

  Note that it is possible for a library to be covered by the ordinary
General Public License rather than by this special one.

                  GNU LIBRARY GENERAL PUBLIC LICENSE
   TERMS AND CONDITIONS FOR COPYING, DISTRIBUTION AND MODIFICATION

  0. This License Agreement applies to any software library which
contains a notice placed by the copyright holder or other authorized
party saying it may be distributed under the terms of this Library
General Public License (also called "this License").  Each licensee is
addressed as "you".

  A "library" means a collection of software functions and/or data
prepared so as to be conveniently linked with application programs
(which use some of those functions and data) to form executables.

  The "Library", below, refers to any such software library or work
which has been distributed under these terms.  A "work based on the
Library" means either the Library or any derivative work under
copyright law: that is to say, a work containing the Library or a
portion of it, either verbatim or with modifications and/or translated
straightforwardly into another language.  (Hereinafter, translation is
included without limitation in the term "modification".)

  "Source code" for a work means the preferred form of the work for
making modifications to it.  For a library, complete source code means
all the source code for all modules it contains, plus any associated
interface definition files, plus the scripts used to control compilation
and installation of the library.

  Activities other than copying, distribution and modification are not
covered by this License; they are outside its scope.  The act of
running a program using the Library is not restricted, and output from
such a program is covered only if its contents constitute a work based
on the Library (independent of the use of the Library in a tool for
writing it).  Whether that is true depends on what the Library does
and what the program that uses the Library does.

  1. You may copy and distribute verbatim copies of the Library's
complete source code as you receive it, in any medium, provided that
you conspicuously and appropriately publish on each copy an
appropriate copyright notice and disclaimer of warranty; keep intact
all the notices that refer to this License and to the absence of any
warranty; and distribute a copy of this License along with the
Library.

  You may charge a fee for the physical act of transferring a copy,
and you may at your option offer warranty protection in exchange for a
fee.

  2. You may modify your copy or copies of the Library or any portion
of it, thus forming a work based on the Library, and copy and
distribute such modifications or work under the terms of Section 1
above, provided that you also meet all of these conditions:

    a) The modified work must itself be a software library.

    b) You must cause the files modified to carry prominent notices
    stating that you changed the files and the date of any change.

    c) You must cause the whole of the work to be licensed at no
    charge to all third parties under the terms of this License.

    d) If a facility in the modified Library refers to a function or a
    table of data to be supplied by an application program that uses
    the facility, other than as an argument passed when the facility
    is invoked, then you must make a good faith effort to ensure that,
    in the event an application does not supply such function or
    table, the facility still operates, and performs whatever part of
    its purpose remains meaningful.

    (For example, a function in a library to compute square roots has
    a purpose that is entirely well-defined independent of the
    application.  Therefore, Subsection 2d requires that any
    application-supplied function or table used by this function must
    be optional: if the application does not supply it, the square
    root function must still compute square roots.)

These requirements apply to the modified work as a whole.  If
identifiable sections of that work are not derived from the Library,
and can be reasonably considered independent and separate works in
themselves, then this License, and its terms, do not apply to those
sections when you distribute them as separate works.  But when you
distribute the same sections as part of a whole which is a work based
on the Library, the distribution of the whole must be on the terms of
this License, whose permissions for other licensees extend to the
entire whole, and thus to each and every part regardless of who wrote
it.

Thus, it is not the intent of this section to claim rights or contest
your rights to work written entirely by you; rather, the intent is to
exercise the right to control the distribution of derivative or
collective works based on the Library.

In addition, mere aggregation of another work not based on the Library
with the Library (or with a work based on the Library) on a volume of
a storage or distribution medium does not bring the other work under
the scope of this License.

  3. You may opt to apply the terms of the ordinary GNU General Public
License instead of this License to a given copy of the Library.  To do
this, you must alter all the notices that refer to this License, so
that they refer to the ordinary GNU General Public License, version 2,
instead of to this License.  (If a newer version than version 2 of the
ordinary GNU General Public License has appeared, then you can specify
that version instead if you wish.)  Do not make any other change in
these notices.

  Once this change is made in a given copy, it is irreversible for
that copy, so the ordinary GNU General Public License applies to all
subsequent copies and derivative works made from that copy.

  This option is useful when you wish to copy part of the code of
the Library into a program that is not a library.

  4. You may copy and distribute the Library (or a portion or
derivative of it, under Section 2) in object code or executable form
under the terms of Sections 1 and 2 above provided that you accompany
it with the complete corresponding machine-readable source code, which
must be distributed under the terms of Sections 1 and 2 above on a
medium customarily used for software interchange.

  If distribution of object code is made by offering access to copy
from a designated place, then offering equivalent access to copy the
source code from the same place satisfies the requirement to
distribute the source code, even though third parties are not
compelled to copy the source along with the object code.

  5. A program that contains no derivative of any portion of the
Library, but is designed to work with the Library by being compiled or
linked with it, is called a "work that uses the Library".  Such a
work, in isolation, is not a derivative work of the Library, and
therefore falls outside the scope of this License.

  However, linking a "work that uses the Library" with the Library
creates an executable that is a derivative of the Library (because it
contains portions of the Library), rather than a "work that uses the
library".  The executable is therefore covered by this License.
Section 6 states terms for distribution of such executables.

  When a "work that uses the Library" uses material from a header file
that is part of the Library, the object code for the work may be a
derivative work of the Library even though the source code is not.
Whether this is true is especially significant if the work can be
linked without the Library, or if the work is itself a library.  The
threshold for this to be true is not precisely defined by law.

  If such an object file uses only numerical parameters, data
structure layouts and accessors, and small macros and small inline
functions (ten lines or less in length), then the use of the object
file is unrestricted, regardless of whether it is legally a derivative
work.  (Executables containing this object code plus portions of the
Library will still fall under Section 6.)

  Otherwise, if the work is a derivative of the Library, you may
distribute the object code for the work under the terms of Section 6.
Any executables containing that work also fall under Section 6,
whether or not they are linked directly with the Library itself.

  6. As an exception to the Sections above, you may also compile or
link a "work that uses the Library" with the Library to produce a
work containing portions of the Library, and distribute that work
under terms of your choice, provided that the terms permit
modification of the work for the customer's own use and reverse
engineering for debugging such modifications.

  You must give prominent notice with each copy of the work that the
Library is used in it and that the Library and its use are covered by
this License.  You must supply a copy of this License.  If the work
during execution displays copyright notices, you must include the
copyright notice for the Library among them, as well as a reference
directing the user to the copy of this License.  Also, you must do one
of these things:

    a) Accompany the work with the complete corresponding
    machine-readable source code for the Library including whatever
    changes were used in the work (which must be distributed under
    Sections 1 and 2 above); and, if the work is an executable linked
    with the Library, with the complete machine-readable "work that
    uses the Library", as object code and/or source code, so that the
    user can modify the Library and then relink to produce a modified
    executable containing the modified Library.  (It is understood
    that the user who changes the contents of definitions files in the
    Library will not necessarily be able to recompile the application
    to use the modified definitions.)

    b) Accompany the work with a written offer, valid for at
    least three years, to give the same user the materials
    specified in Subsection 6a, above, for a charge no more
    than the cost of performing this distribution.

    c) If distribution of the work is made by offering access to copy
    from a designated place, offer equivalent access to copy the above
    specified materials from the same place.

    d) Verify that the user has already received a copy of these
    materials or that you have already sent this user a copy.

  For an executable, the required form of the "work that uses the
Library" must include any data and utility programs needed for
reproducing the executable from it.  However, as a special exception,
the source code distributed need not include anything that is normally
distributed (in either source or binary form) with the major
components (compiler, kernel, and so on) of the operating system on
which the executable runs, unless that component itself accompanies
the executable.

  It may happen that this requirement contradicts the license
restrictions of other proprietary libraries that do not normally
accompany the operating system.  Such a contradiction means you cannot
use both them and the Library together in an executable that you
distribute.

  7. You may place library facilities that are a work based on the
Library side-by-side in a single library together with other library
facilities not covered by this License, and distribute such a combined
library, provided that the separate distribution of the work based on
the Library and of the other library facilities is otherwise
permitted, and provided that you do these two things:

    a) Accompany the combined library with a copy of the same work
    based on the Library, uncombined with any other library
    facilities.  This must be distributed under the terms of the
    Sections above.

    b) Give prominent notice with the combined library of the fact
    that part of it is a work based on the Library, and explaining
    where to find the accompanying uncombined form of the same work.

  8. You may not copy, modify, sublicense, link with, or distribute
the Library except as expressly provided under this License.  Any
attempt otherwise to copy, modify, sublicense, link with, or
distribute the Library is void, and will automatically terminate your
rights under this License.  However, parties who have received copies,
or rights, from you under this License will not have their licenses
terminated so long as such parties remain in full compliance.

  9. You are not required to accept this License, since you have not
signed it.  However, nothing else grants you permission to modify or
distribute the Library or its derivative works.  These actions are
prohibited by law if you do not accept this License.  Therefore, by
modifying or distributing the Library (or any work based on the
Library), you indicate your acceptance of this License to do so, and
all its terms and conditions for copying, distributing or modifying
the Library or works based on it.

  10. Each time you redistribute the Library (or any work based on the
Library), the recipient automatically receives a license from the
original licensor to copy, distribute, link with or modify the Library
subject to these terms and conditions.  You may not impose any further
restrictions on the recipients' exercise of the rights granted herein.
You are not responsible for enforcing compliance by third parties to
this License.

  11. If, as a consequence of a court judgment or allegation of patent
infringement or for any other reason (not limited to patent issues),
conditions are imposed on you (whether by court order, agreement or
otherwise) that contradict the conditions of this License, they do not
excuse you from the conditions of this License.  If you cannot
distribute so as to satisfy simultaneously your obligations under this
License and any other pertinent obligations, then as a consequence you
may not distribute the Library at all.  For example, if a patent
license would not permit royalty-free redistribution of the Library by
all those who receive copies directly or indirectly through you, then
the only way you could satisfy both it and this License would be to
refrain entirely from distribution of the Library.

If any portion of this section is held invalid or unenforceable under any
particular circumstance, the balance of the section is intended to apply,
and the section as a whole is intended to apply in other circumstances.

It is not the purpose of this section to induce you to infringe any
patents or other property right claims or to contest validity of any
such claims; this section has the sole purpose of protecting the
integrity of the free software distribution system which is
implemented by public license practices.  Many people have made
generous contributions to the wide range of software distributed
through that system in reliance on consistent application of that
system; it is up to the author/donor to decide if he or she is willing
to distribute software through any other system and a licensee cannot
impose that choice.

This section is intended to make thoroughly clear what is believed to
be a consequence of the rest of this License.

  12. If the distribution and/or use of the Library is restricted in
certain countries either by patents or by copyrighted interfaces, the
original copyright holder who places the Library under this License may add
an explicit geographical distribution limitation excluding those countries,
so that distribution is permitted only in or among countries not thus
excluded.  In such case, this License incorporates the limitation as if
written in the body of this License.

  13. The Free Software Foundation may publish revised and/or new
versions of the Library General Public License from time to time.
Such new versions will be similar in spirit to the present version,
but may differ in detail to address new problems or concerns.

Each version is given a distinguishing version number.  If the Library
specifies a version number of this License which applies to it and
"any later version", you have the option of following the terms and
conditions either of that version or of any later version published by
the Free Software Foundation.  If the Library does not specify a
license version number, you may choose any version ever published by
the Free Software Foundation.

  14. If you wish to incorporate parts of the Library into other free
programs whose distribution conditions are incompatible with these,
write to the author to ask for permission.  For software which is
copyrighted by the Free Software Foundation, write to the Free
Software Foundation; we sometimes make exceptions for this.  Our
decision will be guided by the two goals of preserving the free status
of all derivatives of our free software and of promoting the sharing
and reuse of software generally.

                            NO WARRANTY

  15. BECAUSE THE LIBRARY IS LICENSED FREE OF CHARGE, THERE IS NO
WARRANTY FOR THE LIBRARY, TO THE EXTENT PERMITTED BY APPLICABLE LAW.
EXCEPT WHEN OTHERWISE STATED IN WRITING THE COPYRIGHT HOLDERS AND/OR
OTHER PARTIES PROVIDE THE LIBRARY "AS IS" WITHOUT WARRANTY OF ANY
KIND, EITHER EXPRESSED OR IMPLIED, INCLUDING, BUT NOT LIMITED TO, THE
IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR
PURPOSE.  THE ENTIRE RISK AS TO THE QUALITY AND PERFORMANCE OF THE
LIBRARY IS WITH YOU.  SHOULD THE LIBRARY PROVE DEFECTIVE, YOU ASSUME
THE COST OF ALL NECESSARY SERVICING, REPAIR OR CORRECTION.

  16. IN NO EVENT UNLESS REQUIRED BY APPLICABLE LAW OR AGREED TO IN
WRITING WILL ANY COPYRIGHT HOLDER, OR ANY OTHER PARTY WHO MAY MODIFY
AND/OR REDISTRIBUTE THE LIBRARY AS PERMITTED ABOVE, BE LIABLE TO YOU
FOR DAMAGES, INCLUDING ANY GENERAL, SPECIAL, INCIDENTAL OR
CONSEQUENTIAL DAMAGES ARISING OUT OF THE USE OR INABILITY TO USE THE
LIBRARY (INCLUDING BUT NOT LIMITED TO LOSS OF DATA OR DATA BEING
RENDERED INACCURATE OR LOSSES SUSTAINED BY YOU OR THIRD PARTIES OR A
FAILURE OF THE LIBRARY TO OPERATE WITH ANY OTHER SOFTWARE), EVEN IF
SUCH HOLDER OR OTHER PARTY HAS BEEN ADVISED OF THE POSSIBILITY OF SUCH
DAMAGES.

                     END OF TERMS AND CONDITIONS

     Appendix: How to Apply These Terms to Your New Libraries

  If you develop a new library, and you want it to be of the greatest
possible use to the public, we recommend making it free software that
everyone can redistribute and change.  You can do so by permitting
redistribution under these terms (or, alternatively, under the terms of the
ordinary General Public License).

  To apply these terms, attach the following notices to the library.  It is
safest to attach them to the start of each source file to most effectively
convey the exclusion of warranty; and each file should have at least the
"copyright" line and a pointer to where the full notice is found.

    <one line to give the library's name and a brief idea of what it does.>
    Copyright (C) <year>  <name of author>

    This library is free software; you can redistribute it and/or
    modify it under the terms of the GNU Library General Public
    License as published by the Free Software Foundation; either
    version 2 of the License, or (at your option) any later version.

    This library is distributed in the hope that it will be useful,
    but WITHOUT ANY WARRANTY; without even the implied warranty of
    MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the GNU
    Library General Public License for more details.

    You should have received a copy of the GNU Library General Public
    License along with this library; if not, write to the Free
    Software Foundation, Inc., 59 Temple Place - Suite 330, Boston,
    MA 02111-1307, USA

Also add information on how to contact you by electronic and paper mail.

You should also get your employer (if you work as a programmer) or your
school, if any, to sign a "copyright disclaimer" for the library, if
necessary.  Here is a sample; alter the names:

  Yoyodyne, Inc., hereby disclaims all copyright interest in the
  library `Frob' (a library for tweaking knobs) written by James Random Hacker.

  <signature of Ty Coon>, 1 April 1990
  Ty Coon, President of Vice

That's all there is to it!



The files in src/ulib are slightly cut down versions of files from batteries,
licensed under the GLPL 2.1 or later, reproduced below:


This library is free software; you can redistribute it and/or modify
it under the terms of the GNU Lesser General Public License (LGPL) as
published by the Free Software Foundation; either version 2.1 of the
License (see below), or (at your option) any later version.

As a special exception to the GNU Lesser General Public License, you
may link, statically or dynamically, a "work that uses the Library"
with a publicly distributed version of the Library to produce an
executable file containing portions of the Library, and distribute
that executable file under terms of your choice, without any of the
additional requirements listed in clause 6 of the GNU Lesser General
Public License. By "a publicly distributed version of the Library", we
mean either the unmodified Library as distributed, or a modified
version of the Library that is distributed under the conditions
defined in clause 2 of the GNU Lesser General Public License. This
exception does not however invalidate any other reasons why the
executable file might be covered by the GNU Lesser General Public
License.

------------

                  GNU LESSER GENERAL PUBLIC LICENSE
                       Version 2.1, February 1999

 Copyright (C) 1991, 1999 Free Software Foundation, Inc.
 51 Franklin Street, Fifth Floor, Boston, MA  02110-1301  USA
 Everyone is permitted to copy and distribute verbatim copies
 of this license document, but changing it is not allowed.

[This is the first released version of the Lesser GPL.  It also counts
 as the successor of the GNU Library Public License, version 2, hence
 the version number 2.1.]

                            Preamble

  The licenses for most software are designed to take away your
freedom to share and change it.  By contrast, the GNU General Public
Licenses are intended to guarantee your freedom to share and change
free software--to make sure the software is free for all its users.

  This license, the Lesser General Public License, applies to some
specially designated software packages--typically libraries--of the
Free Software Foundation and other authors who decide to use it.  You
can use it too, but we suggest you first think carefully about whether
this license or the ordinary General Public License is the better
strategy to use in any particular case, based on the explanations below.

  When we speak of free software, we are referring to freedom of use,
not price.  Our General Public Licenses are designed to make sure that
you have the freedom to distribute copies of free software (and charge
for this service if you wish); that you receive source code or can get
it if you want it; that you can change the software and use pieces of
it in new free programs; and that you are informed that you can do
these things.

  To protect your rights, we need to make restrictions that forbid
distributors to deny you these rights or to ask you to surrender these
rights.  These restrictions translate to certain responsibilities for
you if you distribute copies of the library or if you modify it.

  For example, if you distribute copies of the library, whether gratis
or for a fee, you must give the recipients all the rights that we gave
you.  You must make sure that they, too, receive or can get the source
code.  If you link other code with the library, you must provide
complete object files to the recipients, so that they can relink them
with the library after making changes to the library and recompiling
it.  And you must show them these terms so they know their rights.

  We protect your rights with a two-step method: (1) we copyright the
library, and (2) we offer you this license, which gives you legal
permission to copy, distribute and/or modify the library.

  To protect each distributor, we want to make it very clear that
there is no warranty for the free library.  Also, if the library is
modified by someone else and passed on, the recipients should know
that what they have is not the original version, so that the original
author's reputation will not be affected by problems that might be
introduced by others.

  Finally, software patents pose a constant threat to the existence of
any free program.  We wish to make sure that a company cannot
effectively restrict the users of a free program by obtaining a
restrictive license from a patent holder.  Therefore, we insist that
any patent license obtained for a version of the library must be
consistent with the full freedom of use specified in this license.

  Most GNU software, including some libraries, is covered by the
ordinary GNU General Public License.  This license, the GNU Lesser
General Public License, applies to certain designated libraries, and
is quite different from the ordinary General Public License.  We use
this license for certain libraries in order to permit linking those
libraries into non-free programs.

  When a program is linked with a library, whether statically or using
a shared library, the combination of the two is legally speaking a
combined work, a derivative of the original library.  The ordinary
General Public License therefore permits such linking only if the
entire combination fits its criteria of freedom.  The Lesser General
Public License permits more lax criteria for linking other code with
the library.

  We call this license the "Lesser" General Public License because it
does Less to protect the user's freedom than the ordinary General
Public License.  It also provides other free software developers Less
of an advantage over competing non-free programs.  These disadvantages
are the reason we use the ordinary General Public License for many
libraries.  However, the Lesser license provides advantages in certain
special circumstances.

  For example, on rare occasions, there may be a special need to
encourage the widest possible use of a certain library, so that it becomes
a de-facto standard.  To achieve this, non-free programs must be
allowed to use the library.  A more frequent case is that a free
library does the same job as widely used non-free libraries.  In this
case, there is little to gain by limiting the free library to free
software only, so we use the Lesser General Public License.

  In other cases, permission to use a particular library in non-free
programs enables a greater number of people to use a large body of
free software.  For example, permission to use the GNU C Library in
non-free programs enables many more people to use the whole GNU
operating system, as well as its variant, the GNU/Linux operating
system.

  Although the Lesser General Public License is Less protective of the
users' freedom, it does ensure that the user of a program that is
linked with the Library has the freedom and the wherewithal to run
that program using a modified version of the Library.

  The precise terms and conditions for copying, distribution and
modification follow.  Pay close attention to the difference between a
"work based on the library" and a "work that uses the library".  The
former contains code derived from the library, whereas the latter must
be combined with the library in order to run.

                  GNU LESSER GENERAL PUBLIC LICENSE
   TERMS AND CONDITIONS FOR COPYING, DISTRIBUTION AND MODIFICATION

  0. This License Agreement applies to any software library or other
program which contains a notice placed by the copyright holder or
other authorized party saying it may be distributed under the terms of
this Lesser General Public License (also called "this License").
Each licensee is addressed as "you".

  A "library" means a collection of software functions and/or data
prepared so as to be conveniently linked with application programs
(which use some of those functions and data) to form executables.

  The "Library", below, refers to any such software library or work
which has been distributed under these terms.  A "work based on the
Library" means either the Library or any derivative work under
copyright law: that is to say, a work containing the Library or a
portion of it, either verbatim or with modifications and/or translated
straightforwardly into another language.  (Hereinafter, translation is
included without limitation in the term "modification".)

  "Source code" for a work means the preferred form of the work for
making modifications to it.  For a library, complete source code means
all the source code for all modules it contains, plus any associated
interface definition files, plus the scripts used to control compilation
and installation of the library.

  Activities other than copying, distribution and modification are not
covered by this License; they are outside its scope.  The act of
running a program using the Library is not restricted, and output from
such a program is covered only if its contents constitute a work based
on the Library (independent of the use of the Library in a tool for
writing it).  Whether that is true depends on what the Library does
and what the program that uses the Library does.

  1. You may copy and distribute verbatim copies of the Library's
complete source code as you receive it, in any medium, provided that
you conspicuously and appropriately publish on each copy an
appropriate copyright notice and disclaimer of warranty; keep intact
all the notices that refer to this License and to the absence of any
warranty; and distribute a copy of this License along with the
Library.

  You may charge a fee for the physical act of transferring a copy,
and you may at your option offer warranty protection in exchange for a
fee.

  2. You may modify your copy or copies of the Library or any portion
of it, thus forming a work based on the Library, and copy and
distribute such modifications or work under the terms of Section 1
above, provided that you also meet all of these conditions:

    a) The modified work must itself be a software library.

    b) You must cause the files modified to carry prominent notices
    stating that you changed the files and the date of any change.

    c) You must cause the whole of the work to be licensed at no
    charge to all third parties under the terms of this License.

    d) If a facility in the modified Library refers to a function or a
    table of data to be supplied by an application program that uses
    the facility, other than as an argument passed when the facility
    is invoked, then you must make a good faith effort to ensure that,
    in the event an application does not supply such function or
    table, the facility still operates, and performs whatever part of
    its purpose remains meaningful.

    (For example, a function in a library to compute square roots has
    a purpose that is entirely well-defined independent of the
    application.  Therefore, Subsection 2d requires that any
    application-supplied function or table used by this function must
    be optional: if the application does not supply it, the square
    root function must still compute square roots.)

These requirements apply to the modified work as a whole.  If
identifiable sections of that work are not derived from the Library,
and can be reasonably considered independent and separate works in
themselves, then this License, and its terms, do not apply to those
sections when you distribute them as separate works.  But when you
distribute the same sections as part of a whole which is a work based
on the Library, the distribution of the whole must be on the terms of
this License, whose permissions for other licensees extend to the
entire whole, and thus to each and every part regardless of who wrote
it.

Thus, it is not the intent of this section to claim rights or contest
your rights to work written entirely by you; rather, the intent is to
exercise the right to control the distribution of derivative or
collective works based on the Library.

In addition, mere aggregation of another work not based on the Library
with the Library (or with a work based on the Library) on a volume of
a storage or distribution medium does not bring the other work under
the scope of this License.

  3. You may opt to apply the terms of the ordinary GNU General Public
License instead of this License to a given copy of the Library.  To do
this, you must alter all the notices that refer to this License, so
that they refer to the ordinary GNU General Public License, version 2,
instead of to this License.  (If a newer version than version 2 of the
ordinary GNU General Public License has appeared, then you can specify
that version instead if you wish.)  Do not make any other change in
these notices.

  Once this change is made in a given copy, it is irreversible for
that copy, so the ordinary GNU General Public License applies to all
subsequent copies and derivative works made from that copy.

  This option is useful when you wish to copy part of the code of
the Library into a program that is not a library.

  4. You may copy and distribute the Library (or a portion or
derivative of it, under Section 2) in object code or executable form
under the terms of Sections 1 and 2 above provided that you accompany
it with the complete corresponding machine-readable source code, which
must be distributed under the terms of Sections 1 and 2 above on a
medium customarily used for software interchange.

  If distribution of object code is made by offering access to copy
from a designated place, then offering equivalent access to copy the
source code from the same place satisfies the requirement to
distribute the source code, even though third parties are not
compelled to copy the source along with the object code.

  5. A program that contains no derivative of any portion of the
Library, but is designed to work with the Library by being compiled or
linked with it, is called a "work that uses the Library".  Such a
work, in isolation, is not a derivative work of the Library, and
therefore falls outside the scope of this License.

  However, linking a "work that uses the Library" with the Library
creates an executable that is a derivative of the Library (because it
contains portions of the Library), rather than a "work that uses the
library".  The executable is therefore covered by this License.
Section 6 states terms for distribution of such executables.

  When a "work that uses the Library" uses material from a header file
that is part of the Library, the object code for the work may be a
derivative work of the Library even though the source code is not.
Whether this is true is especially significant if the work can be
linked without the Library, or if the work is itself a library.  The
threshold for this to be true is not precisely defined by law.

  If such an object file uses only numerical parameters, data
structure layouts and accessors, and small macros and small inline
functions (ten lines or less in length), then the use of the object
file is unrestricted, regardless of whether it is legally a derivative
work.  (Executables containing this object code plus portions of the
Library will still fall under Section 6.)

  Otherwise, if the work is a derivative of the Library, you may
distribute the object code for the work under the terms of Section 6.
Any executables containing that work also fall under Section 6,
whether or not they are linked directly with the Library itself.

  6. As an exception to the Sections above, you may also combine or
link a "work that uses the Library" with the Library to produce a
work containing portions of the Library, and distribute that work
under terms of your choice, provided that the terms permit
modification of the work for the customer's own use and reverse
engineering for debugging such modifications.

  You must give prominent notice with each copy of the work that the
Library is used in it and that the Library and its use are covered by
this License.  You must supply a copy of this License.  If the work
during execution displays copyright notices, you must include the
copyright notice for the Library among them, as well as a reference
directing the user to the copy of this License.  Also, you must do one
of these things:

    a) Accompany the work with the complete corresponding
    machine-readable source code for the Library including whatever
    changes were used in the work (which must be distributed under
    Sections 1 and 2 above); and, if the work is an executable linked
    with the Library, with the complete machine-readable "work that
    uses the Library", as object code and/or source code, so that the
    user can modify the Library and then relink to produce a modified
    executable containing the modified Library.  (It is understood
    that the user who changes the contents of definitions files in the
    Library will not necessarily be able to recompile the application
    to use the modified definitions.)

    b) Use a suitable shared library mechanism for linking with the
    Library.  A suitable mechanism is one that (1) uses at run time a
    copy of the library already present on the user's computer system,
    rather than copying library functions into the executable, and (2)
    will operate properly with a modified version of the library, if
    the user installs one, as long as the modified version is
    interface-compatible with the version that the work was made with.

    c) Accompany the work with a written offer, valid for at
    least three years, to give the same user the materials
    specified in Subsection 6a, above, for a charge no more
    than the cost of performing this distribution.

    d) If distribution of the work is made by offering access to copy
    from a designated place, offer equivalent access to copy the above
    specified materials from the same place.

    e) Verify that the user has already received a copy of these
    materials or that you have already sent this user a copy.

  For an executable, the required form of the "work that uses the
Library" must include any data and utility programs needed for
reproducing the executable from it.  However, as a special exception,
the materials to be distributed need not include anything that is
normally distributed (in either source or binary form) with the major
components (compiler, kernel, and so on) of the operating system on
which the executable runs, unless that component itself accompanies
the executable.

  It may happen that this requirement contradicts the license
restrictions of other proprietary libraries that do not normally
accompany the operating system.  Such a contradiction means you cannot
use both them and the Library together in an executable that you
distribute.

  7. You may place library facilities that are a work based on the
Library side-by-side in a single library together with other library
facilities not covered by this License, and distribute such a combined
library, provided that the separate distribution of the work based on
the Library and of the other library facilities is otherwise
permitted, and provided that you do these two things:

    a) Accompany the combined library with a copy of the same work
    based on the Library, uncombined with any other library
    facilities.  This must be distributed under the terms of the
    Sections above.

    b) Give prominent notice with the combined library of the fact
    that part of it is a work based on the Library, and explaining
    where to find the accompanying uncombined form of the same work.

  8. You may not copy, modify, sublicense, link with, or distribute
the Library except as expressly provided under this License.  Any
attempt otherwise to copy, modify, sublicense, link with, or
distribute the Library is void, and will automatically terminate your
rights under this License.  However, parties who have received copies,
or rights, from you under this License will not have their licenses
terminated so long as such parties remain in full compliance.

  9. You are not required to accept this License, since you have not
signed it.  However, nothing else grants you permission to modify or
distribute the Library or its derivative works.  These actions are
prohibited by law if you do not accept this License.  Therefore, by
modifying or distributing the Library (or any work based on the
Library), you indicate your acceptance of this License to do so, and
all its terms and conditions for copying, distributing or modifying
the Library or works based on it.

  10. Each time you redistribute the Library (or any work based on the
Library), the recipient automatically receives a license from the
original licensor to copy, distribute, link with or modify the Library
subject to these terms and conditions.  You may not impose any further
restrictions on the recipients' exercise of the rights granted herein.
You are not responsible for enforcing compliance by third parties with
this License.

  11. If, as a consequence of a court judgment or allegation of patent
infringement or for any other reason (not limited to patent issues),
conditions are imposed on you (whether by court order, agreement or
otherwise) that contradict the conditions of this License, they do not
excuse you from the conditions of this License.  If you cannot
distribute so as to satisfy simultaneously your obligations under this
License and any other pertinent obligations, then as a consequence you
may not distribute the Library at all.  For example, if a patent
license would not permit royalty-free redistribution of the Library by
all those who receive copies directly or indirectly through you, then
the only way you could satisfy both it and this License would be to
refrain entirely from distribution of the Library.

If any portion of this section is held invalid or unenforceable under any
particular circumstance, the balance of the section is intended to apply,
and the section as a whole is intended to apply in other circumstances.

It is not the purpose of this section to induce you to infringe any
patents or other property right claims or to contest validity of any
such claims; this section has the sole purpose of protecting the
integrity of the free software distribution system which is
implemented by public license practices.  Many people have made
generous contributions to the wide range of software distributed
through that system in reliance on consistent application of that
system; it is up to the author/donor to decide if he or she is willing
to distribute software through any other system and a licensee cannot
impose that choice.

This section is intended to make thoroughly clear what is believed to
be a consequence of the rest of this License.

  12. If the distribution and/or use of the Library is restricted in
certain countries either by patents or by copyrighted interfaces, the
original copyright holder who places the Library under this License may add
an explicit geographical distribution limitation excluding those countries,
so that distribution is permitted only in or among countries not thus
excluded.  In such case, this License incorporates the limitation as if
written in the body of this License.

  13. The Free Software Foundation may publish revised and/or new
versions of the Lesser General Public License from time to time.
Such new versions will be similar in spirit to the present version,
but may differ in detail to address new problems or concerns.

Each version is given a distinguishing version number.  If the Library
specifies a version number of this License which applies to it and
"any later version", you have the option of following the terms and
conditions either of that version or of any later version published by
the Free Software Foundation.  If the Library does not specify a
license version number, you may choose any version ever published by
the Free Software Foundation.

  14. If you wish to incorporate parts of the Library into other free
programs whose distribution conditions are incompatible with these,
write to the author to ask for permission.  For software which is
copyrighted by the Free Software Foundation, write to the Free
Software Foundation; we sometimes make exceptions for this.  Our
decision will be guided by the two goals of preserving the free status
of all derivatives of our free software and of promoting the sharing
and reuse of software generally.

                            NO WARRANTY

  15. BECAUSE THE LIBRARY IS LICENSED FREE OF CHARGE, THERE IS NO
WARRANTY FOR THE LIBRARY, TO THE EXTENT PERMITTED BY APPLICABLE LAW.
EXCEPT WHEN OTHERWISE STATED IN WRITING THE COPYRIGHT HOLDERS AND/OR
OTHER PARTIES PROVIDE THE LIBRARY "AS IS" WITHOUT WARRANTY OF ANY
KIND, EITHER EXPRESSED OR IMPLIED, INCLUDING, BUT NOT LIMITED TO, THE
IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR
PURPOSE.  THE ENTIRE RISK AS TO THE QUALITY AND PERFORMANCE OF THE
LIBRARY IS WITH YOU.  SHOULD THE LIBRARY PROVE DEFECTIVE, YOU ASSUME
THE COST OF ALL NECESSARY SERVICING, REPAIR OR CORRECTION.

  16. IN NO EVENT UNLESS REQUIRED BY APPLICABLE LAW OR AGREED TO IN
WRITING WILL ANY COPYRIGHT HOLDER, OR ANY OTHER PARTY WHO MAY MODIFY
AND/OR REDISTRIBUTE THE LIBRARY AS PERMITTED ABOVE, BE LIABLE TO YOU
FOR DAMAGES, INCLUDING ANY GENERAL, SPECIAL, INCIDENTAL OR
CONSEQUENTIAL DAMAGES ARISING OUT OF THE USE OR INABILITY TO USE THE
LIBRARY (INCLUDING BUT NOT LIMITED TO LOSS OF DATA OR DATA BEING
RENDERED INACCURATE OR LOSSES SUSTAINED BY YOU OR THIRD PARTIES OR A
FAILURE OF THE LIBRARY TO OPERATE WITH ANY OTHER SOFTWARE), EVEN IF
SUCH HOLDER OR OTHER PARTY HAS BEEN ADVISED OF THE POSSIBILITY OF SUCH
DAMAGES.

                     END OF TERMS AND CONDITIONS
```
