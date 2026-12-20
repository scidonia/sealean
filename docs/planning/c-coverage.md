# C admitted-subset coverage and boundary

This page is the record of what `tests/coverage-c/` covers and of the exact
boundary of the admitted C subset after the coverage expansion. It names the
source constructs, states the typing and execution rules the rows exercise,
pins the Cabs differential counts, records the forms the adapter refuses, and
states what the rows do not prove. The normative description of the semantics
is `docs/c-semantics.md`; the adapter's mapping is
`docs/planning/c-frontend.md`; this page is the coverage boundary between them.

Nothing here is a compiler, ABI, linker or machine claim. Every row is a
computed fact about a closed term: the driver decodes or parses an input,
translates it, and compares values by Lean's own equality.

## 1. Constructs

The source layer (`Sealean/C/Source/Syntax.lean`) is the typed surface the
checker and evaluator consume. The expansion added:

| construct | source form | introduced for |
| --- | --- | --- |
| layout expressions | `SExpr.sizeofType`, `SExpr.sizeofExpr`, `SExpr.alignofType`, `SExpr.offsetofField` | the WAL and Pillow layout probes' static assertions |
| character literal | a `.num n .int` expression | `'\n'` in `wal_native_reference.c` |
| block scope | `SStmt.block body` | a declaration inside an `if` block |
| local array | `SStmt.declArray x t n init` | `u8 group[8] = {0, …}` |
| `for` | the exact lowering `SStmt.forLoop init c post body` | the WAL, btree and libjpeg loops |
| static assertion | a translation-time check, not a statement | the layout probes |
| inc/dec update | `assignOp .add/.sub` with the literal `1` | `i++`, `iCellLast--` |
| null pointer constant | `.cast (.num 0 .int) (.ptr t)`, recognized by `isNullConst` | pointer initializers, assignments, returns, arguments, conditionals and comparisons |
| string argument | hoisted `SStmt.declArray` and `addrOfIndex` (`&name[0]`) for any call | program, library and registry calls |
| return of a call | existing `declUninit`/`call`/`externCall`/`ret` sequence | direct `return f(args);` |
| value-position post-increment | hoisted `.decl "@post:<line>:<col>"` and `.assignOp .add` prelude | unconditionally evaluated expression positions |
| void fall-off | terminal `.ret none` normalized on a `void` body | `void` helper bodies |
| allocator extern route | `.externCall` through `libSig` or `ExternRegistry` | `malloc`/`calloc`/`free`/`realloc`/`memcpy` calls |

The expression layer keeps every existing node: no `UExpr`, `UStmt`,
`ExprTypingWith` or `StmtTypingWith` constructor is added. `STy` already carried
`array` and `struct`; local array declarators and registry-backed struct tag
references are the adapter's new users of them. The null-pointer typing
relation adds only `CastableExpr` (a castable type pair or a syntactic null
pointer constant to a pointer type), which inference uses to emit existing
`.cast` and `.un .not` expressions.

## 2. Typing and execution rules

The typing judgment is relational and syntax-directed; `checkExpr`,
`checkLValue` and `checkStmt` decide it, and `checkProgram_sound` proves the
forward direction. The rules the rows pin:

- `SStmt.block`. A compound statement's direct declarations are scoped to it.
  The typing rule types the body and concludes the *enclosing* environment, so
  a block name is not usable after the block. `freshDecls` refuses a block
  declaration that shadows a visible name. Execution steps into the body with
  the same continuation and does not restore the run-time environment; the
  leftover binding is unobservable because freshness forbids shadowing and
  later well-typed code cannot name the ended scope.
- `SStmt.declArray` and `declArrayExec`. The declaration binds the name at
  `.array t n`; the element type is integral and the length positive, and each
  initializer element must be assignable to `t`. `declArrayExec` allocates one
  block of `n * STy.sizeOf t` bytes, stores the listed elements left to right
  at their element offsets, zero-fills the unnamed elements, and binds the name
  to the first element's address. `init = none` leaves the block undefined, so
  a later read faults `uninitializedRead`.
- `SExpr.sizeofType`, `SExpr.sizeofExpr`, `SExpr.alignofType` and
  `SExpr.offsetofField`. The first three have type `u64` and reject a `void`
  operand at `checkExpr` and at `inferExpr`; `sizeofExpr` reads its operand's
  declared type, so `sizeof` of a local array is the array's whole size.
  `offsetofField base fname off` is typed only when `offsetofCheck` accepts a
  registry struct, its size and alignment, the field and exactly the recorded
  offset; a non-struct base, an unregistered field, a size-mismatched base and
  an off-by-one offset are refused.
- `constEval` and `constTrue`. `constEval` folds the constant fragment —
  literals, unary `!`/`-`, `arith`, `shift`, `cmp`, short-circuiting
  `land`/`lor`, an integral `cast`, and the four layout forms — through the
  same `Val` operations `evalExpr` uses. `constTrue e` is the static-assert
  predicate: a constant nonzero value. `constEval_sound` states that whenever
  `constEval e = some n`, evaluation returns `n` in every environment and
  memory, so the assertion's translation-time decision is the runtime value.
- `SStmt.forLoop`. `for (init; c; post) body` lowers to the initializer once,
  then `loop c (seq body post)`. An expression initializer is a `seq` at the
  enclosing scope; a declaration initializer is wrapped in a `block`. The
  adapter admits a plain-assignment initializer (including value-position
  post-increment hoists in its right-hand side or lvalue index/base) and a
  post-increment update; a post-increment in the condition is refused with the
  loop-condition detail. No update and no `break`/`continue` effect is dropped,
  because those forms are outside the subset.
- `indexElemTy`. An indexed expression or lvalue denotes the pointed-to type
  of a pointer or the element type of an array object; anything else is not
  indexable. The array-to-pointer stride is the element type's size.
- `Assignable.decay` and the null pointer constant. The assignment relation
  admits the identity, any integral-to-integral conversion, an array to a
  pointer to its element type, and the `void *` object-pointer conversions in
  both directions (`voidPtr`, `ptrVoid`); the identity is the only
  array-to-array pair, and integer/pointer mixing other than `void *`
  object-pointer conversion is not assignable. No admitted lvalue has an array
  type, so that identity case is not observable as an assignment.
  `assignable_sound` proves the decision procedure only accepts the relation.
  A syntactically null pointer constant (`isNullConst`: `.num 0 .int`,
  `.hexNum 0 .int`, or a cast of one to a pointer type) is wrapped by
  inference in an explicit `.cast` to the pointer destination for an
  initializer, assignment, return, program call argument, conditional arm and
  `.objPtr` library argument; the checker admits it through
  `CastableExpr.nullCast` (`castableExpr_sound`). At runtime `castVal` passes
  the decayed or `void *`-converted pointer through and converts `.int 0` to
  the null pointer `.ptr 0 0` for a pointer destination; a nonzero
  integer-to-pointer conversion faults `.invalidCast`. Pointer-to-integer and
  nonzero integer-to-pointer conversions stay refused.
- Null equality and inequality. Inference lowers a pointer equality or
  inequality comparison with a null pointer constant (either operand order,
  including the `(void *)0` cast spelling) to pointer truthiness: `p == 0` and
  `0 == p` become `.un .not p .int`, and `p != 0` becomes `.un .not (.un .not
  p .int) .int`. Relational pointer/null comparisons, nonzero integer/pointer
  mixing and arithmetic on null remain refused; `STy.usualConversion` and
  `Exec.evalExpr` comparisons are unchanged.
- Void fall-off normalization. The adapter emits an implicit terminal `.ret
  none` on a `void` body whose right spine does not already end in `.ret none`
  (`.skip` becomes `.ret none`, any other body `.seq body (.ret none)`); an
  explicit `return;` body and every non-void body are unchanged. The execution
  relation's body boundary still faults `fellOffEnd` when a body reaches `stop`
  without a return; the normalization uses existing `UStmt` forms and changes
  no `Exec` or `Progress` theorem.
- Value-position post-increment. The adapter lowers an admitted `CabsEpostincr`
  lvalue to a hoisted `.decl "@post:<line>:<col>" lvTy readExpr` and
  `.assignOp .add lv (.num 1)` prelude, replacing the expression with `.var
  tmp`; the source typing's existing `.decl`/`.assignOp` rules infer the
  prelude (including the pointer variable-and-literal-index rule). A post-inc
  operand that fails inference is a `typeError` with construct `CabsEpostincr`
  and detail `post-increment operand: <message>`. Excluded contexts refuse as
  `unsupportedConstruct CabsEpostincr` with one stable detail each: loop
  condition, short-circuit right operand, conditional arm, `sizeof` operand,
  nested lvalue subexpression, static assertion condition and array size
  expression (§4). Value-position post-decrement and the pre-increment/
  pre-decrement forms remain refused.
- Return of a call. A direct `return f(args);` to an identifier with empty call
  attributes lowers to existing `UStmt` forms: a fresh `@ret:<callee>:<line>:<col>`
  temporary with `.declUninit`, the `.call`/`.externCall` storing into it and
  `.ret`, or the call with no destination plus `.ret none` for a void result;
  argument hoists wrap the sequence in `.block`. An undefined or prototype-only
  program callee, non-identifier callee, nested call or non-empty attribute
  remains refused (`CabsEcall`/`Attrs`), and calls in other expression
  positions stay refused.
- `LibAssignable.objArray`. A library argument with an array type is
  assignable to an object-pointer parameter through `LibAssignable.objArray`;
  `libAssignable_sound` covers the decision procedure. The declared array type
  reaches the parameter as a pointer to its element type.
- Untyped field forms. `UExpr.addrOfField` (`&base->f`) and `ULValue.field`
  (`base->f`) infer through the supplied layout registry and lower to
  `SExpr.addrOfField` and the index-0 `SLValue.index` over it; no typed,
  statement or executor constructor is added. Dot member access (`base.f`) is
  refused as `CabsEmemberof` with detail `dot member access is outside the
  admitted source subset`.

## 3. Cabs differential

The Cabs rows decode the six checked-in oracle fixtures with
`CabsDiff.parseJson` (the vendored `CabsImport.parseJson`) and count the
constructors with `CabsDiff.tagCounts`, which walks the decoded tree and counts
decoded nodes. The counts below are the decoded counts, and they are the same
values `fixtureRows` and `walNativeCounts` pin in
`tests/coverage-c/CoverageRun.lean` for the fixtures whose bytes and digests
`tests/oracle/cabs/manifest.tsv` records.

| tag | btree_layout_probe | btree_native_probe | btree_pin | wal_layout_probe | wal_native_reference | wal_pin |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `CabsSfor` | 1 | 1 | 1 | 0 | 5 | 0 |
| `FC_expr` | 1 | 1 | 1 | 0 | 5 | 0 |
| `FC_decl` | 0 | 0 | 0 | 0 | 0 | 0 |
| `Declaration_static_assert` | 62 | 1 | 0 | 52 | 0 | 0 |
| `CabsEsizeof_expr` | 3 | 3 | 0 | 4 | 14 | 0 |
| `CabsEsizeof_type` | 32 | 2 | 0 | 22 | 2 | 0 |
| `CabsEalignof` | 0 | 0 | 0 | 4 | 0 | 0 |
| `CabsEoffsetof` | 92 | 0 | 0 | 70 | 2 | 0 |
| `CabsEstring` | 82 | 23 | 0 | 48 | 76 | 0 |
| `CabsCharacter_const` | 0 | 0 | 0 | 0 | 1 | 0 |
| `Init_list` | 1 | 1 | 1 | 2 | 22 | 0 |
| `CabsEpostincr` | 19 | 18 | 18 | 18 | 25 | 18 |
| `CabsEpostdecr` | 1 | 1 | 1 | 0 | 0 | 0 |
| `CabsEpreincr` | 22 | 22 | 22 | 0 | 0 | 0 |
| `CabsEpredecr` | 0 | 0 | 0 | 0 | 0 | 0 |
| `TSpec_struct` | 26 | 29 | 23 | 9 | 28 | 8 |

Three rows pin structural shapes rather than counts, so a count row cannot be
satisfied by the right number of the wrong nodes:

- `cabs-for-shape`: `wal_native_reference` contains a `CabsSfor` whose
  initializer clause is `FC_expr` and whose update is directly a
  `CabsEpostincr`.
- `cabs-static-assert-shape`: `wal_layout_probe` contains a
  `Declaration_static_assert` whose condition mentions `CabsEsizeof_type`.
- `cabs-init-shape`: `wal_native_reference` contains an `Init_list` of exactly
  eight `Init_expr` entries, none of them designated: the `u8 group[8] = {0,
  …}` initializer.

`FC_decl` has no fixture occurrence and no admitted unit; the adapter refuses
a declaration initializer by the `for` statement's constructor name, and the
refusal row `refuse-for-decl` pins that refusal over its own unit. No decoded
histogram contains the node, so its occurrence is evidenced by the parser's
focused `for (int i = …)` row.

`CabsEpreincr` occurs only as a nested value expression — 22 per btree
fixture, 66 total — so it has no occurrence in the statement or `for`-clause
position the adapter admits, and it is refused in both update positions as
well as in value position. `CabsEpredecr` has no fixture occurrence and is
refused in every adapter position. `CabsEpostdecr` occurs three times, all as
direct statements (one per btree fixture) and never as a `for` update; the
adapter admits it in statement position and refuses a `for` clause. The pre
forms' only evidence is the parser's focused rows. `CabsEpostincr` occurs in
statement, `for`-clause and nested expression positions; the adapter admits the
statement and `for`-update positions and also the value-position forms in
unconditionally evaluated contexts through the hoisted `@post` prelude, while
refusing loop conditions, short-circuit right operands, conditional arms,
`sizeof` operands, nested lvalue subexpressions, static assertion conditions
and array size expressions with the exact `CabsEpostincr` details.
The layout probes carry the static-assert and layout evidence but are not
translated as units: their fields are outside the accessed-field registry and
they use member access and file-scope objects, so the evidence is
construct-level and is stated as such.

The `control-cabs-count` row decodes `wal_native_reference`, requires the
pinned histogram to match, then perturbs one pinned count in memory and
requires the comparison to reject it and name the perturbed tag. A count row
whose only assertion is "the file decoded" would not be a differential.

## 4. Boundary

The adapter admits the forms the shipped units use and refuses the rest
loudly, with the construct name and a position. The boundary is exact:

- `break`, `continue`, `switch` and `goto` are refused as their own constructs.
  The `for` lowering is exact because no `break` or `continue` can escape it.
- String expression storage is the call argument for any call. A string literal
  argument of a program call, a library call (a name in the front-end signature
  table `libSig`), an extern-registry call, a call destination, a hoisted
  `if`-condition call or a direct return call is lowered to a fresh local byte
  array with its terminating NUL, and the argument is `&name[0]`. Soundness is
  enforced by source typing: the hoisted pointer must be assignable to the
  callee parameter (or accepted by `LibAssignable.objPtr` for a library/extern
  argument), so an integer parameter is a `typeError` (`inferProgram`) at the
  caller's definition and an undefined callee remains a `typeError`. A string
  literal in any other expression position is refused as `CabsEstring`. A
  static assertion's message is accepted and not translated or stored. No
  string object is otherwise created and no string-typed source expression
  exists.
- Designators are refused: an `Init_list` entry with a designator, a nested
  initializer list, a non-integral element type and too many initializers are
  each an `Init_list` refusal. `{1}` and `{1,2,3,4}` are the admitted shapes.
- Array parameters are refused as `DDecl_array`: a parameter's array
  declarator is not lowered to a pointer parameter. Local arrays, including
  the braced initializer, are the only array declarations admitted.
- Struct definitions are refused as `TSpec_struct`. A struct is admitted only
  as a tag reference whose size, alignment and accessed fields are in the
  front-end registry. A named field-list **struct definition** refuses at the
  `struct` specifier with detail `struct definition is outside the admitted
  source subset`; an anonymous struct refuses with detail `anonymous struct is
  outside the admitted source subset`; an unknown tag refuses with `struct tag S
  is outside the layout registry`, and a size/alignment/layout inconsistency
  keeps its exact layout detail. A by-value struct object is a
  `Declaration_base` refusal with detail `a struct-typed object declaration`.
  Mechanical normalization: delete the field-list definition, supply its
  `(size, align, accessed fields)` as a `LayoutRegistry` entry
  (`translateUnitWith`/`candidateProgram(s)`/`candidateProgramWithExtern`) and
  spell every use as a tag reference `struct S *`.
- File-scope objects are refused. File scope admits typedefs, function
  declarations and definitions, and static assertions; a file-scope object
  declaration is a `Declaration_base` refusal (a true file-scope assertion
  emits no program object; `admit-file-static` and
  `refuse-file-static-false` pin the pair).
- Dot member access is refused as `CabsEmemberof` at the member expression with
  detail `dot member access is outside the admitted source subset`, in
  expression, lvalue, address-of, call-destination and post-increment routes;
  the adapter builds no field-access node for it. A pointer member access
  `base->f` on a base whose struct is in the layout registry is admitted: the
  adapter emits the name-only `fieldLoad` for a load, and `&base->f` and
  `base->f = rhs` are admitted when the field resolves through the layout
  registry and lower to `SExpr.addrOfField` and the index-0
  `SLValue.index` over it; on an integral field, compound assignment,
  statement-position post-increment/post-decrement, value-position
  post-increment and the `for`-clause post-increment update are admitted too.
  Pointer-typed field updates stay refused by the pointer-compound rule, and a
  `for`-clause field post-decrement is refused as `CabsSfor`. Inference
  resolves the field's registry offset and field type. Mechanical
  normalization for a local object `base.f`: declare or obtain a pointer
  `struct S *p` to the registered struct (pass the address at the call
  boundary), rewrite `p.f` to `p->f` and `&p.f` to `&p->f`. The registry's
  accessed-field projection supplies the struct size and alignment and each
  accessed field's offset; array-field decay and a field outside the projection
  remain refused. The focused rows in `tests/frontend/field-store/check.sh`
  exercise the admitted forms, the integral-field `for`-update, the
  pointer-field update refusal and the unknown-field refusal; the adapter is
  tested rather than proved, and the source-layer lowering, checking and
  soundness results are kernel-checked.
- Pointer depth is one. A declarator or type name with two or more pointer
  levels is a `PDecl` refusal with detail `pointer depth two or more` at the
  inner pointer. Mechanical normalization: flatten to one pointer level with
  explicit address/index/offset operations or split into one-level pointer
  parameters; registry field types stay at depth at most one.
- `_Atomic` is refused before translation by the parser as
  `unsupportedConstruct` with construct `Q_Atomic` (qualifier) or
  `TSpec_Atomic` (`_Atomic(T)` type), and the adapter also refuses a directly
  constructed `Q_Atomic`/`TSpec_Atomic`; the adapter preserves that vocabulary.
  Mechanical normalization: drop `_Atomic` in single-thread helpers (`_Atomic T`
  to `T`, `_Atomic(T)` to `T`). Atomicity and concurrency are not modelled and
  no atomic operation is admitted.
- Return of a call admits only a direct `return f(args);` to an identifier with
  empty call attributes and a defined program function or a library/registered
  extern callee; undefined or prototype-only callees, non-identifier callees,
  nested non-direct calls and non-empty attributes remain `CabsEcall`/`Attrs`
  refusals. The emitted sequence uses existing `declUninit`/`call`/`externCall`/
  `ret` forms and `@ret:<callee>:<line>:<col>`; no new statement or expression
  constructor is added.
- Void fall-off is normalized, not modelled. A `void` function body whose right
  spine does not end in `.ret none` becomes `.ret none` (empty/`.skip`) or
  `.seq body (.ret none)`; explicit `return;` bodies and non-void bodies are
  unchanged. Mechanical normalization in C source: append `return;` or accept
  the adapter's implicit `.ret none`.
- Allocator extern route. A call to `malloc`, `calloc`, `free` or `memcpy` (a
  `libSig` name) or to a name in a supplied `ExternRegistry` (the modeled
  `realloc` and allocator entries in `defaultExternRegistry`) lowers to
  `.externCall`; a call to any other identifier is a program `.call`. No new
  allocator transition, signature or API is added; the explicit-helper fixtures
  (`tests/coverage-c/units/admit-helper.c.i`,
  `tests/candidate/fixtures/explicit_helper.c.i`) exercise the route with a
  registered member address/store and null checks.
- The four inc/dec tags are admitted by position. Post-increment is admitted in
  statement and `for`-clause position (27 statement and 8 `for`-clause
  occurrences) and in unconditionally evaluated value positions through the
  hoisted `@post` prelude (admitted contexts listed in §2 and the rows
  `admit-post-inc-value`/`source-post-inc-value-run` and the subset rows);
  post-decrement is admitted only in statement position (3 occurrences, no
  `for`-clause occurrence); pre-increment is refused in statement and `for`
  positions (its 66 occurrences are nested value expressions the adapter
  refuses in value position); pre-decrement is refused in both positions (no
  occurrence). `++i` is a `CabsEpreincr` refusal in statement position and the
  `for` statement-constructor refusal in a `for` clause; `--i` is a
  `CabsEpredecr` refusal in statement position and the same `for` refusal in a
  clause; `i--` is the `for` refusal in a clause. Value-position
  post-decrement and the pre forms are refused by their own constructors; a
  value-position post-increment in an excluded context is refused with its
  exact context detail. The statement-position post-increment and
  post-decrement arms and the integral arm of statement `-=` are pinned by
  `admit-update-arms`; the pointer arm of statement `-=` (`p = &p[-k]`) is
  pinned by `admit-pointer-sub`; the `for`-clause post-increment arm is pinned
  by `admit-for-expr` and its siblings. `source-for-decr-run` exercises the
  source layer's `.assignOp .sub` typing and execution; it is not adapter
  evidence for a `for`-clause C spelling.
- A `for` initializer admits a plain assignment only (including value-position
  post-increment hoists in its right-hand side or lvalue index/base) and an
  update a post-increment only; compound assignments, a plain assignment in the
  update and declaration initializers are refused by the `for` statement's
  constructor name, and a post-increment in the `for` condition is refused with
  the loop-condition detail. Statement `-=` is admitted: `admit-update-arms`
  pins the integral lowering and `admit-pointer-sub` the pointer lowering, and
  the pinned Pillow sources use the statement at
  `c/pillow/jpegdecode_12.c:59` and `jpegdecode_13.c:59`.
- The preprocessor boundary is the parser's: the lexer and parser consume
  preprocessed `.i` text, expand no macro and model no `#include`. The lexer
  accepts inert `#pragma` lines and the line markers `# <line> "<file>" [tail]`
  and `#line <line> ["file"]`, preserving marker provenance; it refuses every
  other directive with `kind = lexical` and the exact `#<word>` spelling at the
  `#` under the current mapping, and implements no conditional compilation or
  continuation splicing. The adapter and the coverage harness inherit that
  boundary and change none of it.

A declaration is admitted only as a direct child of a compound statement. That
includes a compound statement that is the body of an `if`, `while` or `do`,
whose direct declarations are admitted and scoped (`admit-nested-block-decl`).
A declaration in a non-compound nested statement, such as the body of an `if`
without braces, is a `CabsSdecl` refusal.

## 5. Trust boundary

The coverage rows are computed facts in a driver, not a theorem over every
input. The driver calls the same `evalExpr`, `checkProgram`, `translateUnit`
and `sRunFun` the rest of the repository uses, and compares closed terms; it
does not quantify over programs.

The kernel's part is the named theorems: `checkProgram_sound` (an accepted
program has a typing derivation), `checkStmt_sound` and `checkExpr_sound` (the
checker's clauses are the rules' premises), `constEval_sound` (a constant value
is the runtime value), `offsetofCheck_sound` (an accepted offset is the
registry entry), `assignable_sound` and `libAssignable_sound` (the decision
procedures accept only the relations), and `SStep_iff_sStepFun` (the relational
execution is the computable step function). `tests/checks/axioms.sh`
re-elaborates `Sealean/Checks.lean` and requires every `#print axioms` report
it prints to name only `propext`, `Classical.choice` and `Quot.sound`.
`Sealean/Checks.lean` prints `checkExpr_sound`, `checkStmt_sound`,
`offsetofCheck_sound` and `constEval_sound` directly; the other four theorems
carry their own `#print axioms` lines in `Sealean/C/Source/Typing.lean`
(`assignable_sound`, `libAssignable_sound`, `checkProgram_sound`) and
`Sealean/C/Source/Compose.lean` (`SStep_iff_sStepFun`), printed when those
module sources are elaborated.

The Cabs adapter is tested, not proved. `translateUnit` is a program; the
admit rows compare its whole output `Program` against a literal, so a mapping
that silently narrows a form fails the equality rather than passing on shape.
Membership in an admitted set is not a theorem that C's meaning is preserved:
no correspondence between C source and the emitted term is proved anywhere.

The docs row is substring containment over the boundary page, not a semantic
reading. It requires the rule names `SStmt.block`, `SStmt.declArray`,
`SExpr.sizeofType`, `SExpr.sizeofExpr`, `SExpr.alignofType`,
`SExpr.offsetofField`, `constEval`, `SStmt.forLoop`, `Assignable.decay`,
`LibAssignable.objArray` and `declArrayExec`, and the boundary words `break`,
`continue`, `switch`, `goto`, `string`, `designator`, `array parameter`,
`struct definition`, `file-scope object`, `member access` and `pointer depth`,
plus the extension boundary phrases `null pointer constant`, `value-position
post-increment`, `void fall-off`, `return of a call`, `_Atomic`, `dot member
access` and `pointer depth two or more`. Deleting the first token from the same
text in memory must make the row report exactly that token missing.

## 6. Rows

`bash tests/coverage-c/check.sh <mode>` runs one group; no argument runs all
five. The harness builds the source and frontend modules, stages
`tests/parser/CabsDiff.lean`, prints `PASS <row>` or `FAIL <row>: <detail>`,
ends with `N passed, M failed`, and exits 0/1/2.

| group | rows | what it pins |
| --- | ---: | --- |
| `--source` | 20 | typing and executable semantics through `sRunFun`: the layout forms and their rejections, constant evaluation, static assertions, character values, `for` (including the decrement update), block scope, local arrays and decay, value-position post-increment execution and null-pointer conversion/comparison execution |
| `--admit` | 33 | eighteen focused units translated and compared as whole `Program` literals, and fifteen adapter refusals with their pinned kind and construct |
| `--cabs` | 9 | six decoded fixture histograms and three structural shapes |
| `--controls` | 11 | mutations that must fail the row: the layout typing and execution cuts, `offsetof` annotation, static-assert inversion, constant-evaluation agreement, array element conversion, the `for` execution mutant, zero-fill, block scope and the decoded-count perturbation |
| `--docs` | 1 | this page's rule tokens, boundary words and deletion control |

The source row names are `source-sizeof-values`, `source-sizeof-void-reject`,
`source-sizeof-accept-control`, `source-offsetof-wrong-reject`,
`source-constEval-agreement`, `source-static-accept`,
`source-static-false-reject`, `source-static-nonconst-reject`,
`source-char-value`, `source-for-expr-run`, `source-for-decr-run`,
`source-for-decl-run`, `source-block-scope`, `source-array-full-run`,
`source-array-partial-run`, `source-array-uninit-fault`, `source-array-decay`,
`source-array-element-reject`, `source-post-inc-value-run` and
`source-null-pointer-run`.

The admit rows are `admit-for-expr`, `admit-block-decl`,
`admit-nested-block-decl`, `admit-array-full`, `admit-array-partial`,
`admit-array-uninit`, `admit-sizeof`, `admit-alignof`, `admit-offsetof`,
`admit-char`, `admit-static-accept`, `admit-file-static`,
`admit-combined`, `admit-update-arms`, `admit-pointer-sub`,
`admit-post-inc-value`, `admit-null-pointer` and `admit-helper`, and the
refusal rows
`refuse-sizeof-void`, `refuse-alignof-void`, `refuse-offsetof-nonstruct`,
`refuse-offsetof-field`, `refuse-char-multichar`, `refuse-char-prefix`,
`refuse-static-false`, `refuse-static-nonconst`, `refuse-file-static-false`,
`refuse-for-nocond`, `refuse-for-decl`, `refuse-array-param`,
`refuse-init-list`, `refuse-struct-object` and `refuse-struct-unknown`.

The Cabs rows are `cabs-btree-layout-probe`, `cabs-btree-native-probe`,
`cabs-btree-pin`, `cabs-wal-layout-probe`, `cabs-wal-native-reference`,
`cabs-wal-pin`, `cabs-for-shape`, `cabs-static-assert-shape` and
`cabs-init-shape`.

The controls are `control-sizeof-typing`, `control-alignof-typing`,
`control-offsetof-annotation`, `control-sizeof-exec`,
`control-static-inversion`, `control-constEval-agreement`,
`control-array-element-cast`, `control-exec-mutant`,
`control-array-zero-fill`, `control-block-scope` and `control-cabs-count`.
The docs row is `docs-coverage`.

## 7. Limits

- The layout-probe coverage is construct-level. The probes are not translated
  as units because their fields are outside the accessed-field registry and
  they use member access and file-scope objects.
- `FC_decl` has no fixture occurrence and no admitted unit; the adapter
  refuses a declaration initializer by the `for` statement's constructor
  name, and `refuse-for-decl` pins that refusal. The parser's focused
  `for (int i = …)` row is where the form's occurrence is evidenced, since no
  decoded histogram contains it.
- `CabsEpreincr` and `CabsEpredecr` have no fixture occurrence in an
  adapter-admitted update position: pre-increment's 66 occurrences are
  nested value expressions the adapter refuses in value position, and
  pre-decrement has none. Both are refused in every adapter position; their
  evidence is the parser's focused rows and the frontend position-refusal
  rows. Post-decrement has three fixture occurrences, all statements and
  none in a `for` update; the adapter admits the statement position and
  refuses a `for` clause. Value-position post-increment is admitted only in
  unconditionally evaluated contexts and refused in the excluded contexts with
  the exact details in §2/§4; its `@post` lowering uses existing constructors.
- Null-pointer constants, string arguments, return of a call, void fall-off and
  the allocator extern route are adapter lowerings over existing source
  constructors; the null conversion in `castVal` is the only `Exec` change,
  restricted to `.int 0` to a pointer destination. No compiler, ABI, proof or
  C-source-fidelity claim follows from any row: the adapter is tested, not
  proved.
- The rows do not prove C-source fidelity: the adapter is tested, and no
  compiler or ABI claim follows from any row.
- **Inert directive extent.** The lexer consumes `#pragma` only to the end of
  its physical line and treats `#pragma` and line markers as inert text; it
  does not interpret pragma contents, splice backslash-newline continuations,
  expand macros, select conditional branches, resolve `#include`, or model any
  preprocessor behavior. Other directives are refused with their `#<word>`
  spelling and mapped position, so a directive-bearing unit is admitted only
  when its directives are `#pragma` or line markers.
- A count row pins the decoded node count for sixteen tags; it does not pin
  every tag in the fixture. The parser's own admitted-set rows cover the
  vocabulary, and the three shape rows cover the arrangements the constructs
  appear in.
