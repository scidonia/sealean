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
