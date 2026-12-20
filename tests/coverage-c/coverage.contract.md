# Coverage harness contract

`tests/coverage-c/check.sh` builds the source and frontend modules, stages the
vendored Cabs decoder, and runs `tests/coverage-c/CoverageRun.lean` in one of
five row groups. The actor for every row is a developer running the harness
from the repository root; the boundary is the process boundary of the named
`bash tests/coverage-c/check.sh <mode>` command. The observable is the row's
`PASS`/`FAIL` line, the final `N passed, M failed` line and the exit status:
0 when every selected row passed, 1 on a row failure and 2 on a usage or setup
error. No external system is consulted; every row is a computed fact about a
closed term.

| mode | rows |
| --- | --- |
| `--source` | typing and execution of the source expression layer |
| `--admit` | translate focused C units and compare the whole `Program` |
| `--cabs` | decode the Cabs fixtures and pin their construct counts |
| `--controls` | mutation controls that fail when a rule is removed or inverted |
| `--docs` | require the boundary page to state the recorded tokens |
| no argument | every group |

A row's expected failure is the assertion its own `Then` states: the printed
`FAIL <row>` line with a non-empty detail, from the named mutation of the
production rule. The mutations below are applied to a throwaway copy of the
tree outside the repository; the harness itself never mutates production.

## COV1 — source rows

Boundary: `bash tests/coverage-c/check.sh --source`.

| row | observable | mutation that must fail the row |
| --- | --- | --- |
| `source-sizeof-values` | `sizeof(u32)=4`, `sizeof(u64)=8`, `sizeof(u32[4])=16`, `sizeof` of a local `u32[4]` expression `=16`, `alignof(Wal)=8`, `offsetof(Wal,hdr)=72`, each typed and evaluated | `evalExpr (.sizeofType t)` returns `STy.sizeOf t + 1` |
| `source-sizeof-void-reject` | `sizeof(void)`, `_Alignof(void)` and `sizeof` of a `void` expression are refused by `checkExpr`; `sizeof(void)` and `_Alignof(void)` are refused by `inferExpr` | the `void` test of `checkExpr`'s `sizeofType`/`alignofType`/`sizeofExpr` cases is dropped or inverted, and the inference half's `void` branch in `inferExpr` returns `.ok` |
| `source-sizeof-accept-control` | `sizeof(u8)` and `_Alignof(u8)` remain accepted, so the reject row is not vacuous | the `checkExpr` case for `sizeofType`/`alignofType` is removed |
| `source-offsetof-wrong-reject` | the registry entry is accepted; an offset off by one, an unregistered field, a size-mismatched base and a non-struct base are refused; inference refuses a wrong offset | `offsetofCheck` ignores the registry offset |
| `source-constEval-agreement` | `constEval` and `evalExpr` agree on `+`, a size comparison, `!`, a shift, an integral cast and the short-circuit operators; `constEval` is `none` for a variable; the four layout forms constant-fold | the `+` branch of `constEval` returns `some (av + bv + 1)` |
| `source-static-accept` | a constant nonzero condition (`sizeof(u32) == 4`) is accepted, and the runtime computes the same nonzero value | `constEval`'s `sizeofType` branch returns `some 0`, or `constTrue` returns `false` for every `some _` |
| `source-static-false-reject` | a constant zero condition (`sizeof(u32) == 5`) is refused | `constTrue` returns `true` whenever `constEval` returns `some _` |
| `source-static-nonconst-reject` | a variable condition has no constant value and is refused | `constEval (.var _ _)` returns `some 0` |
| `source-char-value` | the translated forms of `'A'` and `'\n'` are `int` values 65 and 10 | `evalExpr (.num n _)` returns `n + 1` |
| `source-for-expr-run` | a `for (i = 0; i < 3; i++)` with an expression initializer is accepted and returns 3 | `SStmt.forLoop` drops the update, or the update runs before the body |
| `source-for-decr-run` | a `for (i = 3; 0 < i; i--)` whose body accumulates `i` is accepted and returns 6; the untyped update is lowered by `inferStmt`'s `.assignOp .sub` arm | the `.sub` arm of `inferStmt.assignOp` drops the update or subtracts two |
| `source-for-decl-run` | a `for (uint64_t i = 0; ...)` declaration initializer runs to 3, and the return of `i` after the loop is refused | the declaration initializer is not wrapped in a block, so the name stays visible |
| `source-block-scope` | a block-local declaration is usable inside (the program returns 5), refused after the block, and a shadowing block declaration is refused | the two-site block cut: `StmtTyping.block` (`Typing.lean:558-560`) yields the conclusion `Γ'` and `checkStmt.block` (`Typing.lean:888-893`) returns `some Γ₁`; cutting a single site also fails `source-for-decl-run`, and `freshDecls` accepting a visible name is the isolating fallback |
| `source-array-full-run` | `uint8_t a[4]={1,2,3,4}` is accepted and `a[2]` is 3 | `declArrayExec` stores every element at offset 0 (the index-scale cut is inert at `u8`, where the stride is 1, so it is not a mutation) |
| `source-array-partial-run` | `uint8_t a[4]={1}` is accepted and `a[0]+a[2]+a[3]` is 1: the unnamed elements are zero | `declArrayExec` omits the zero-fill, so the read faults |
| `source-array-uninit-fault` | `uint8_t a[2]; return a[0];` faults `uninitializedRead` | `declArrayExec` zero-fills an absent initializer |
| `source-array-decay` | an array passes to `memcpy` and to a `uint8_t *` local; the decayed read returns 8 | the decision-procedure branch of `Assignable`/`LibAssignable` is deleted with its dead proof branch (deleting the constructor instead breaks `assignable_sound`/`libAssignable_sound`); `castVal` faults the array-to-pointer conversion only as an explicit `.error .invalidCast`, since removing its pass-through is inert because `Val.cast` passes a pointer through |
| `source-array-element-reject` | a pointer initializer for an integral element and an array lvalue assignment are refused; the matching integral initializer is accepted | `initTypingB` accepts any element type, or the not-array test is dropped at `checkLValue.var` (`Typing.lean:860`) with that rule's premise and proof branch (`LValueTyping.var` dropping the premise alone is judgment-only and inert on `checkProgram`) |
| `source-post-inc-value-run` | the `x = y++` unit translates, infers and executes: `old_value` returns the pre-increment value 5 and `new_value` returns the incremented value 6, so the hoisted old-value temporary and the increment are both observed | the expression post-increment lowering drops the `.assignOp .add` prelude step or binds the `@post` temporary after incrementing, so the old or new value differs |
| `source-null-pointer-run` | `(.cast (.num 0 .int) (.ptr .u8))` is typed, evaluates to `.ptr 0 0`, is false under `!` and a nonzero integer-to-pointer cast is refused; the translated null fixture executes: `p_value` returns `.ptr 0 0`, `p_is_null` returns 1 and `p_not_null` returns 0 | `castVal` converts `.int 0` to `.int 0` instead of `.ptr 0 0` for a pointer destination, or `castableExprBool` accepts a nonzero integer-to-pointer cast, or the comparison lowering drops a `!` so the truth value differs |

## COV2 — adapter admit rows

Boundary: `bash tests/coverage-c/check.sh --admit`. Each admit row reads a
focused preprocessed unit from `tests/coverage-c/units/`, parses it with
`Sealean.C.Frontend.Parser.parseUnit`, translates it with
`Sealean.C.Frontend.Translate.translateUnit`, requires `checkProgram` true, and
compares the whole emitted `Program` with a literal in
`tests/coverage-c/CoverageRun.lean`. A mapping that silently narrows a form
fails the whole-literal comparison rather than passing on shape. Every void
function expected literal carries the adapter's normalized terminal `.ret none`:
an empty body becomes `.ret none`, and a non-empty body whose right spine does
not already end in `.ret none` is wrapped as `.seq body (.ret none)`.

| row | unit | observable |
| --- | --- | --- |
| `admit-for-expr` | `admit-for-expr.c.i` | `for (i = 0; i < 3; i++)` with an expression initializer becomes `seq init (loop c (seq body update))` |
| `admit-block-decl` | `admit-block-decl.c.i` | a compound statement with a direct declaration becomes `.block`, not a flattened `seq` |
| `admit-nested-block-decl` | `admit-nested-block-decl.c.i` | a direct declaration in an `if`, `while` or `do` body's compound statement becomes a scoped `.block` in that body, and the `do` body appears in both the lowered body and the loop |
| `admit-array-full` | `admit-array-full.c.i` | `unsigned char a[4] = {1,2,3,4}` becomes `.declArray "a" .u8 4 (some [1,2,3,4])` |
| `admit-array-partial` | `admit-array-partial.c.i` | `{1}` becomes `.declArray` with one element, not zero-filled at translation |
| `admit-array-uninit` | `admit-array-uninit.c.i` | `unsigned char a[4]` becomes `.declArray … none` |
| `admit-sizeof` | `admit-sizeof.c.i` | `sizeof(unsigned int)` becomes `.sizeofType .u32` |
| `admit-alignof` | `admit-alignof.c.i` | `_Alignof(unsigned int)` becomes `.alignofType .u32` |
| `admit-offsetof` | `admit-offsetof.c.i` | `offsetof(struct Wal, hdr)` becomes `.offsetofField (.struct "Wal" 144 8) "hdr" 72` |
| `admit-char` | `admit-char.c.i` | `'A'` and `'\n'` become `.num 65 .int` and `.num 10 .int` |
| `admit-static-accept` | `admit-static-accept.c.i` | a true static assertion emits no statement, and the void body normalizes to `.ret none` |
| `admit-file-static` | `admit-file-static.c.i` | a true file-scope static assertion emits no program object: the emitted program is the following function alone |
| `admit-combined` | `admit-combined.c.i` | one unit exercises a partial array, a character initializer, a `for` with an inc update, a `sizeof` declaration and a true static assertion, and the whole literal names every step |
| `admit-update-arms` | `admit-update-arms.c.i` | statement-position `x++`, `x--` and `x -= 2;` become the `.add`, `.sub` and two-subtracted `.sub` steps of the lowering, compared as a whole `Program` literal |
| `admit-pointer-sub` | `admit-pointer-sub.c.i` | statement-position pointer `p -= 1;` becomes `p = &p[-1]`, compared as a whole `Program` literal |
| `admit-post-inc-value` | `admit-post-inc-value.c.i` | two functions with `x = y++` lower the prelude `.decl "@post:<line>:<col>"` and `.assignOp .add` before the assignment, compared as a whole `Program` literal |
| `admit-null-pointer` | `admit-null-pointer.c.i` | a conditional null arm is cast to the pointer arm type, `return 0` in a pointer function becomes `.cast (.num 0 .int) (.ptr .u8)`, and pointer initializers, assignments and a `free(0)` argument are wrapped in explicit casts to their pointer destinations, compared as a whole `Program` literal |
| `admit-helper` | `admit-helper.c.i` | an explicit-layout helper checks `m == 0` as `!m`, returns a cast zero, stores through `m->upper` at offset 0 and returns its field address, and lowers `return malloc(n * 24)` and `free(p)` to `.externCall`s with the normalized void return, compared as a whole `Program` literal |

Each row's expected failure is its own `FAIL <row>` line: a mapped-form mutation
fails at `translated program differs from the expected literal`, while the
named mapping mutations fail at the row's translate guard. The first mutation
removes the `CabsSfor` mapping and fails `admit-for-expr` at `translate
unsupportedConstruct … CabsSfor`; the second maps `sizeof(type)` to
`.num 0 .u64` and fails `admit-sizeof` at `translate malformedUnit
construct=checkProgram`. Dropping the `for` update, wrapping the declaration
initializer outside `.block`, flattening a block that has a declaration,
dropping or reordering an array initializer, emitting a different layout node
or value, translating the character as `.long`, emitting a statement for a
true assertion, or omitting one of the combined unit's steps fail at the
literal comparison.

The four added rows are green at the current adapter and each fails under its
own throwaway-copy cut. Keeping the file-scope static-assert check but refusing
a true assertion fails `admit-file-static` at its translate guard; deleting
that check makes `refuse-file-static-false` fail with `the unit translated
instead of refusing`. Propagating the block case's child-map `top` flag fails
`admit-nested-block-decl` at a `CabsSdecl` translate guard; dropping the
negation from the pointer arm of statement `-=` fails `admit-pointer-sub` at
the literal comparison.

The same group also runs adapter refusal rows: each parses a unit and requires
`translateUnit` to return exactly the pinned `TranslateErrorKind` and construct
(non-empty detail). They are `refuse-sizeof-void` and `refuse-alignof-void`
(`CabsEsizeof_type`, `CabsEalignof`), `refuse-offsetof-nonstruct` and
`refuse-offsetof-field` (`CabsEoffsetof`), `refuse-char-multichar` and
`refuse-char-prefix` (`CabsCharacter_const`), `refuse-static-false` and
`refuse-static-nonconst` (`typeError` `Declaration_static_assert`),
`refuse-file-static-false` (`typeError` `Declaration_static_assert`),
`refuse-for-nocond` (`CabsSfor`), `refuse-for-decl` (`CabsSfor`),
`refuse-array-param` (`DDecl_array`), `refuse-init-list` (`Init_list`),
`refuse-struct-object` (`Declaration_base`) and `refuse-struct-unknown`
(`TSpec_struct`). Each row's expected failure is its
own `FAIL` line when the corresponding refusal is dropped or renamed.

## COV3 — Cabs differential rows

Boundary: `bash tests/coverage-c/check.sh --cabs`. Each count row reads the
named fixture from `tests/oracle/cabs/`, decodes it with `CabsDiff.parseJson`
(the vendored `CabsImport.parseJson`), and compares `CabsDiff.tagCounts` on the
decoded tree with the pinned counts for its sixteen tags: the `fixtureRows`
expected lists and `walNativeCounts` in `tests/coverage-c/CoverageRun.lean`,
whose values the boundary page's §3 table records. The three shape rows inspect
decoded structure, so a count row cannot be satisfied by the right number of
the wrong nodes.

| row | fixture | observable |
| --- | --- | --- |
| `cabs-btree-layout-probe` | `btree_layout_probe.cabs.json` | the decoded counts equal the pinned row (62 static assertions, 32 `sizeof(type)`, 92 `offsetof`, 26 struct tags, …) |
| `cabs-btree-native-probe` | `btree_native_probe.cabs.json` | the decoded counts equal the pinned row |
| `cabs-btree-pin` | `btree_pin.cabs.json` | the decoded counts equal the pinned row |
| `cabs-wal-layout-probe` | `wal_layout_probe.cabs.json` | the decoded counts equal the pinned row (52 static assertions, 22 `sizeof(type)`, 70 `offsetof`, 9 struct tags) |
| `cabs-wal-native-reference` | `wal_native_reference.cabs.json` | the decoded counts equal the pinned row (5 `CabsSfor`, 14 `sizeof(expr)`, 1 character constant, 25 post-increments) |
| `cabs-wal-pin` | `wal_pin.cabs.json` | the decoded counts equal the pinned row |
| `cabs-for-shape` | `wal_native_reference.cabs.json` | a `CabsSfor` with an `FC_expr` initializer and a direct `CabsEpostincr` update exists |
| `cabs-static-assert-shape` | `wal_layout_probe.cabs.json` | a `Declaration_static_assert` whose condition mentions `CabsEsizeof_type` exists |
| `cabs-init-shape` | `wal_native_reference.cabs.json` | an `Init_list` of exactly eight undesignated `Init_expr` entries exists |

The page carries the measured table and the fact that the counts are decoded
nodes (`docs/planning/c-coverage.md` §3). `FC_decl` and `CabsEpredecr` are
pinned at zero; the page states each as a limit, not hidden. Each
**count** row's expected failure is its own `FAIL` line naming the tag, the
decoded count and the pinned count; the three shape rows fail with their own
shape assertion — `no CabsSfor with an FC_expr initializer and a CabsEpostincr
update`, `no Declaration_static_assert whose condition mentions
CabsEsizeof_type`, and `no Init_list of eight undesignated Init_expr entries`.
The `control-cabs-count` row applies the same count comparison to a perturbed
pin and requires the perturbed tag to be named.

## COV4 — mutation controls

Boundary: `bash tests/coverage-c/check.sh --controls`. Each control pairs an
accepting reading with a rejecting one, so a removed rule drops the accepting
arm and an inverted rule flips one of the two.

| row | observable | mutation that must fail the row |
| --- | --- | --- |
| `control-sizeof-typing` | `sizeof(u32)` and `sizeof` of a typed operand are accepted; `sizeof(void)` and `sizeof` of a `void` operand are refused | the `sizeofExpr` case of `checkExpr` is removed, or its `void` premise inverted |
| `control-alignof-typing` | `alignof(u32)` is accepted; `alignof(void)` is refused | the `alignofType` rule is removed or its `void` premise inverted |
| `control-offsetof-annotation` | `offsetof(Wal,hdr)=72` and `offsetof(Wal,szPage)=56` are accepted; the same fields at another offset are refused | `offsetofCheck` compares the field name only, ignoring `entry.1 = off` |
| `control-sizeof-exec` | the executed layout values are `sizeof(u32)=4`, local `sizeof=16`, `alignof(Wal)=8`, `offsetof(Wal,hdr)=72` | `evalExpr (.sizeofType t)` returns `STy.sizeOf t + 1`, or `(.offsetofField ... off)` returns `off + 1` |
| `control-static-inversion` | a true constant condition is accepted and evaluates to 1; a false one is refused and evaluates to 0; a variable is `none` | `constTrue`'s nonzero test is inverted to `decide (v = 0)` |
| `control-constEval-agreement` | the agreement detector accepts a matching value and rejects a mismatched one, so if the constant evaluator is inverted the agreement row fails rather than silently passing | the detector is replaced by the constant `true`, which the mismatched-value assertion catches |
| `control-array-element-cast` | a pointer initializer for an integral element fails `checkProgram`, while the matching integral initializer passes | the `assignable` check of `initTypingB` is dropped, or its element type is ignored |
| `control-exec-mutant` | the `for` program with `i = i + 2` returns 2, the `i++` program returns 3, and the mutant does not return 3 | the loop's update step is dropped, or the body/update order is swapped |
| `control-array-zero-fill` | the partial initializer leaves the unnamed elements zero (the program returns 1) and an absent initializer leaves the block undefined (the read faults `uninitializedRead`) | `declArrayExec` omits the zero-fill, or zero-fills an absent initializer |
| `control-block-scope` | a block-local declaration is accepted inside (the program returns 5), refused after the block, and a shadowing block declaration is refused | the two-site block cut of `source-block-scope`, or dropping `freshDecls`' freshness premise |
| `control-cabs-count` | the decoded `wal_native_reference` histogram matches the pinned counts, and one perturbed count is rejected with the perturbed tag named | the count comparison ignores a tag, or a pinned count is changed |

## COV5 — docs row

Boundary: `bash tests/coverage-c/check.sh --docs`. The row reads
`docs/planning/c-coverage.md` and requires every recorded token: the rule names
`SStmt.block`, `SStmt.declArray`, `SExpr.sizeofType`, `SExpr.sizeofExpr`,
`SExpr.alignofType`, `SExpr.offsetofField`, `constEval`, `SStmt.forLoop`,
`Assignable.decay`, `LibAssignable.objArray` and `declArrayExec`, the
boundary words `break`, `continue`, `switch`, `goto`, `string`, `designator`,
`array parameter`, `struct definition`, `file-scope object`, `member access`
and `pointer depth`, and the extension boundary phrases `null pointer
constant`, `value-position post-increment`, `void fall-off`, `return of a
call`, `_Atomic`, `dot member access` and `pointer depth two or more`.

The row's control deletes the first token from the same text in memory and
requires the checker to report exactly that token missing, so a matcher that
matches everything cannot pass. The row fails when a present page is missing
a required token: `FAIL docs-coverage: boundary page is missing [...]`. A page
that cannot be read, including an absent one, is the separate failure `FAIL
docs-coverage: cannot read docs/planning/c-coverage.md: ...`.

The page's own measurement is pinned beside the row:
`wc -l -c docs/planning/c-coverage.md` gives **499 lines, 32830 bytes** and
`sha256sum` gives
**`a6be3db080f9406523ade388dc04a1172e4bab2221b5c56b45e893e30b7253af`**; the
token list has **29** entries (11 rule names, 11 boundary words and 7 extension
boundary phrases). A page edit that changes any of these is a pin update in
this section and in the evidence recorded here.
