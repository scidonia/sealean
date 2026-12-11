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
| `source-for-decl-run` | a `for (uint64_t i = 0; ...)` declaration initializer runs to 3, and the return of `i` after the loop is refused | the declaration initializer is not wrapped in a block, so the name stays visible |
| `source-block-scope` | a block-local declaration is usable inside (the program returns 5), refused after the block, and a shadowing block declaration is refused | the two-site block cut: `StmtTyping.block` (`Typing.lean:547-549`) yields the conclusion `Γ'` and `checkStmt.block` (`Typing.lean:877-882`) returns `some Γ₁`; cutting a single site also fails `source-for-decl-run`, and `freshDecls` accepting a visible name is the isolating fallback |
| `source-array-full-run` | `uint8_t a[4]={1,2,3,4}` is accepted and `a[2]` is 3 | `declArrayExec` stores every element at offset 0 (the index-scale cut is inert at `u8`, where the stride is 1, so it is not a mutation) |
| `source-array-partial-run` | `uint8_t a[4]={1}` is accepted and `a[0]+a[2]+a[3]` is 1: the unnamed elements are zero | `declArrayExec` omits the zero-fill, so the read faults |
| `source-array-uninit-fault` | `uint8_t a[2]; return a[0];` faults `uninitializedRead` | `declArrayExec` zero-fills an absent initializer |
| `source-array-decay` | an array passes to `memcpy` and to a `uint8_t *` local; the decayed read returns 8 | the decision-procedure branch of `Assignable`/`LibAssignable` is deleted with its dead proof branch (deleting the constructor instead breaks `assignable_sound`/`libAssignable_sound`); `castVal` faults the array-to-pointer conversion only as an explicit `.error .invalidCast`, since removing its pass-through is inert because `Val.cast` passes a pointer through |
| `source-array-element-reject` | a pointer initializer for an integral element and an array lvalue assignment are refused; the matching integral initializer is accepted | `initTypingB` accepts any element type, or the not-array test is dropped at `checkLValue.var` (`Typing.lean:850`) with that rule's premise and proof branch (`LValueTyping.var` dropping the premise alone is judgment-only and inert on `checkProgram`) |

## COV2 — adapter admit rows

Boundary: `bash tests/coverage-c/check.sh --admit`. Each admit row reads a
focused preprocessed unit from `tests/coverage-c/units/`, parses it with
`Sealean.C.Frontend.Parser.parseUnit`, translates it with
`Sealean.C.Frontend.Translate.translateUnit`, requires `checkProgram` true, and
compares the whole emitted `Program` with a literal in
`tests/coverage-c/CoverageRun.lean`. A mapping that silently narrows a form
fails the whole-literal comparison rather than passing on shape.

| row | unit | observable |
| --- | --- | --- |
| `admit-for-expr` | `admit-for-expr.c.i` | `for (i = 0; i < 3; i++)` with an expression initializer becomes `seq init (loop c (seq body update))` |
| `admit-for-decl` | `admit-for-decl.c.i` | a `for (int i = 0; ...)` declaration initializer becomes `.block (seq (decl …) (loop …))` |
| `admit-block-decl` | `admit-block-decl.c.i` | a compound statement with a direct declaration becomes `.block`, not a flattened `seq` |
| `admit-array-full` | `admit-array-full.c.i` | `unsigned char a[4] = {1,2,3,4}` becomes `.declArray "a" .u8 4 (some [1,2,3,4])` |
| `admit-array-partial` | `admit-array-partial.c.i` | `{1}` becomes `.declArray` with one element, not zero-filled at translation |
| `admit-array-uninit` | `admit-array-uninit.c.i` | `unsigned char a[4]` becomes `.declArray … none` |
| `admit-sizeof` | `admit-sizeof.c.i` | `sizeof(unsigned int)` becomes `.sizeofType .u32` |
| `admit-alignof` | `admit-alignof.c.i` | `_Alignof(unsigned int)` becomes `.alignofType .u32` |
| `admit-offsetof` | `admit-offsetof.c.i` | `offsetof(struct Wal, hdr)` becomes `.offsetofField (.struct "Wal" 144 8) "hdr" 72` |
| `admit-char` | `admit-char.c.i` | `'A'` and `'\n'` become `.num 65 .int` and `.num 10 .int` |
| `admit-static-accept` | `admit-static-accept.c.i` | a true static assertion emits no statement: the body is `.skip` |
| `admit-combined` | `admit-combined.c.i` | one unit exercises a partial array, a character initializer, a `for` with an inc update, a `sizeof` declaration and a true static assertion, and the whole literal names every step |

Each row's expected red is its own `FAIL <row>` line: a mapped-form mutation
fails at `translated program differs from the expected literal`, while the
plan-authorized cuts fail at the row's translate guard. Cut S3-A, which removes
the `CabsSfor` mapping, fails `admit-for-expr` at `translate
unsupportedConstruct … CabsSfor`; cut S3-B, which maps `sizeof(type)` to
`.num 0 .u64`, fails `admit-sizeof` at `translate malformedUnit
construct=checkProgram`. Dropping the `for` update, wrapping the declaration
initializer outside `.block`, flattening a block that has a declaration,
dropping or reordering an array initializer, emitting a different layout node
or value, translating the character as `.long`, emitting a statement for a
true assertion, or omitting one of the combined unit's steps fail at the
literal comparison.

The same group also runs adapter refusal rows: each parses a unit and requires
`translateUnit` to return exactly the pinned `TranslateErrorKind` and construct
(non-empty detail). They are `refuse-sizeof-void` and `refuse-alignof-void`
(`CabsEsizeof_type`, `CabsEalignof`), `refuse-offsetof-nonstruct` and
`refuse-offsetof-field` (`CabsEoffsetof`), `refuse-char-multichar` and
`refuse-char-prefix` (`CabsCharacter_const`), `refuse-static-false` and
`refuse-static-nonconst` (`typeError` `Declaration_static_assert`),
`refuse-for-nocond` (`CabsSfor`), `refuse-array-param` (`DDecl_array`),
`refuse-init-list` (`Init_list`), `refuse-struct-object` (`Declaration_base`)
and `refuse-struct-unknown` (`TSpec_struct`). Each row's expected red is its
own `FAIL` line when the corresponding refusal is dropped or renamed.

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
