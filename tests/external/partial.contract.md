# Partial and non-returning contract interface behavior contract

Normative description of the E8 rows printed by `tests/external/check.sh` for
the partial and non-returning external contract surface in
`Sealean/External/`. It describes the observable outcomes of those rows and
their files. The directory is test-only and is not part of `lake build`.

`tests/external/PartialFixture.lean` imports only `Sealean.External`. It
declares the non-returning primitive `external_panic` through
`NonReturningPrimitive`, `declareNonReturning` and `addNonReturning`; declares
the opaque partial primitive `external_partial_opaque` through
`PartialPrimitive`, `declarePartial` and `addPartial`; imports
the guarded helper `tests/external/fixtures/panic_helper.c.i` through
`pinnedSliceProgramWithExtern` with layout `shippedRegistry`, typedef
`uint64_t` (`unsigned long`), no prelude or macros, registry `partialRegistry`
and mutation `x == 0` to `x == 1`; proves the panic branch unreachable under
`partialGuardAdmits` and the all-inputs partial outcome; exercises a modeled
partial entry through `mkPartialModeled`; and composes the partial outcome
with `partialInputs` and the visible `PartialNamedAssumption` value through
`composeExternalPartialWith`. It performs no edit to Sealean source and uses
only pure Lean values plus the frozen local C bytes.

The frozen bytes of `tests/external/fixtures/panic_helper.c.i` are:

```c
# 1 "external/panic_helper.c"

void guard(uint64_t x) {
  if (x == 0) {
    external_panic();
  }
  return;
}
```

`tests/external/PartialRun.lean` imports `Sealean.External` and the
external-only `PartialFixture`, prints `PASS <row>` on stdout or `FAIL <row>:
<detail>` on stderr for its six rows (`e8-panic-declaration`,
`e8-guard-unreachable`, `e8-partial-outcome`, `e8-modeled-partial`,
`e8-opaque-partial`, `e8-trust-boundary`), and ends with `6 passed, 0 failed`.
Exit status: 0 every row passed, 1 a row failure, 2 a usage or setup error.

`tests/external/DeclarationCheck.lean` inspects the new partial and
non-returning public declarations, the emitted `PartialPanicHelper` and
`PartialPanicHelper_mutant`
programs and their generated `_check`, `_typed`, `_mutant_check`,
`_mutant_typed` and `_mutation` theorems, the fixture definitions and the
fixture theorem types, and prints `PASS declaration-contract`, or fails
elaboration with `FAIL declaration-contract: <detail>`.

`tests/external/AxiomCheck.lean` prints one `#print axioms` report for each
new public theorem and each fixture theorem: every report uses only
`{propext, Classical.choice, Quot.sound}` and no `sorryAx`.

`tests/external/check.sh` builds `Sealean.External`, scans the external
library and fixture Lean sources for `sorry`, forbidden tokens and imports,
checks the exact single `import Sealean.External` import of the fixture files,
checks the no-manual-AST scan for `PartialFixture.lean` as
`e8-no-manual-externcall-ast`, stages `PartialFixture.lean`, runs the E8 rows
and requires `6 passed, 0 failed`, and includes the new theorem names in the
axiom census. Existing E1-E7 rows, E3 checks, scan controls and exit codes are
unchanged.

### E8a - Panic primitive declaration and trust boundary

**Actor.** A downstream external Lean library represented by
`tests/external/PartialFixture.lean`, importing only `Sealean.External`.

**External boundary.** `Sealean.External.NonReturningPrimitive`,
`declareNonReturning`, `addNonReturning`, `PartialNamedAssumption` and
`trustBoundary`.

**Inputs.**

| path | role |
| --- | --- |
| `tests/external/PartialFixture.lean` | `externalPanic`, `partialPanicEntry`, `partialRegistry`, `partialPanicAssumption` |
| `tests/external/PartialRun.lean` | row `e8-panic-declaration` |
| `Sealean/External/Contract.lean` | the subject under test |

**Observable outcome.** `partialPanicEntry` has `exec? = none`,
`toKernel = none` and `assumptionId? = some
"external.assumption.external_panic"`; its contract satisfies `NonReturning`
and is not `Realized` for its satisfiable `[]` input;
`partialRegistry.assumptions` and `(trustBoundary partialRegistry).assumptions`
both list `("external_panic", "external.assumption.external_panic")`; and
`partialPanicAssumption` carries the explicit `PartialRealized` hypothesis and
the trust label `.assumed "external.assumption.external_panic"`.

**Focused command** (from the repository root):

```sh
nix develop "path:$PWD" -c bash tests/external/check.sh
```

**Mock shape.** Pure Lean `NonReturningPrimitive` and registry values; no
external system, network, clock, model or executed opaque implementation.

### E8b - Guard branch unreachable under the admitted precondition

**Actor.** The downstream fixture `tests/external/PartialFixture.lean`.

**External boundary.** `pinnedSliceProgramWithExtern` emitting
`PartialPanicHelper` and `PartialPanicHelper_mutant`, and the registry-aware
run vocabulary `AbortsWith` and `SingleThreadTheoremWith`.

**Inputs.**

| path | role |
| --- | --- |
| `tests/external/fixtures/panic_helper.c.i` | guarded C helper calling `external_panic()` |
| `tests/external/PartialFixture.lean` | `partialGuardAdmits`, `PartialPanicHelper_guard_unreachable`, `PartialPanicHelper_guarded_returns` |
| `tests/external/PartialRun.lean` | row `e8-guard-unreachable` |

**Observable outcome.** Under `partialGuardAdmits args _ := args = [.int 1]`,
no admissible run reaches the declared non-returning call
(`¬ AbortsWith partialRegistry PartialPanicHelper "guard" args m`), and the
returning `SingleThreadTheoremWith partialRegistry PartialPanicHelper "guard"
partialGuardAdmits` holds with result `.undef` on the unchanged heap, no
fault and no divergence. The generated `PartialPanicHelper_check`,
`_typed`, `_mutant_check`, `_mutant_typed` and `_mutation` declarations have
their promised types, and the emitted program has function `guard`.

**Focused command** (from the repository root):

```sh
nix develop "path:$PWD" -c bash tests/external/check.sh
```

**Mock shape.** Frozen local C bytes via `include_str`; pure Lean layout,
typedef and registry values; no manual `Program`, `SFunc` or `.externCall`
AST construction in the fixture.

### E8c - All-inputs sound partial outcome

**Actor.** The downstream fixture `tests/external/PartialFixture.lean`.

**External boundary.** `PartialSequentialContract.SatisfiesWith`,
`PartialSingleThreadTheoremWith` and `PartialSequentialContract.toPartialSingleThreadTheoremWith`
over `PartialPanicHelper`.

**Inputs.**

| path | role |
| --- | --- |
| `tests/external/PartialFixture.lean` | `partialAllAdmits`, `partialHelperSequential`, `PartialPanicHelper_partial_satisfies`, `PartialPanicHelper_partial_outcome` |
| `tests/external/PartialRun.lean` | row `e8-partial-outcome` |

**Observable outcome.** For `partialAllAdmits args _ := ∃ k, args = [.int k]`,
every admitted call either has a maximal admissible run returning `.undef` on
the unchanged heap satisfying `partialHelperSequential.post`, or reaches the
declared non-returning call through `AbortsWith`; the permitted fault list is
empty, the heap footprint is empty, the assumption pair
`("external_panic", "external.assumption.external_panic")` is visible in
`(trustBoundary partialRegistry).assumptions`, and the contract normalizes to
`PartialPanicHelper_partial_outcome` through
`toPartialSingleThreadTheoremWith`. No returning result is claimed for the
panic path.

**Focused command** (from the repository root):

```sh
nix develop "path:$PWD" -c bash tests/external/check.sh
```

**Mock shape.** Pure Lean `PartialSequentialContract` and registry values; no
network, clock, model or executed opaque implementation.

### E8d - Modeled partial witness

**Actor.** The downstream fixture `tests/external/PartialFixture.lean`.

**External boundary.** `mkPartialModeled`, `externExecWith`,
`externExecWith_modeledPartial_post`, `modeledPartial_shape`,
`modeled_entry_no_assumption` and `trustBoundary`.

**Inputs.**

| path | role |
| --- | --- |
| `tests/external/PartialFixture.lean` | `partialModeledEntry`, `PartialModeledEntry_partialRealized`, `PartialModeledEntry_not_realized`, `PartialModeledEntry_returns_ok` |
| `tests/external/PartialRun.lean` | row `e8-modeled-partial` |

**Observable outcome.** The modeled partial entry `external_partial_modeled`
has returning input `[]` and aborting input `[.int 0]`; its contract is
`PartialRealized` and is not `Realized`; the returning input yields
`externExecWith [partialModeledEntry] "external_partial_modeled" Mem.empty []
= .ok (Mem.empty, .undef)` with `¬ aborts` and the postcondition
`partialModeledEntry.contract.post [] Mem.empty .undef Mem.empty`. The entry
has `exec? = none`, `toKernel = none` and `assumptionId? = none`, belongs to
`(trustBoundary [partialModeledEntry]).modeled`, and contributes no
trust-boundary assumption.

**Focused command** (from the repository root):

```sh
nix develop "path:$PWD" -c bash tests/external/check.sh
```

**Mock shape.** Pure Lean `ExternContract`/`ExternEntry` values and a
computable transition over `Mem`; no external system or runtime execution.

### E8e - Trust-boundary preservation through partial composition

**Actor.** The downstream fixture `tests/external/PartialFixture.lean`.

**External boundary.** `PartialNamedAssumption`, `composeExternalPartialWith`,
`PartialComposedResultWith`, `composedPartialWith_assumption_visible`,
`composedPartialWith_assumption_outcome` and
`composedPartialWith_boundary_assumptions`.

**Inputs.**

| path | role |
|---|---|
| `tests/external/PartialFixture.lean` | `partialPanicAssumption`, `partialComposedResult`, `partialComposed_boundary_assumptions`, `partialComposed_assumption_visible`, `partialComposed_assumption_outcome` |
| `tests/external/PartialRun.lean` | row `e8-trust-boundary` |

**Observable outcome.** Composing `PartialPanicHelper_partial_outcome` with
`partialInputs`, `partialRegistry` and `[partialPanicAssumption]` yields
`partialComposedResult` whose `boundary.assumptions =
partialRegistry.assumptions`, whose boundary contains
`("external_panic", "external.assumption.external_panic")`, whose carried
assumption yields its exclusive returning-or-abort outcome for the empty
argument list, whose registry is `partialRegistry`, whose boundary is
`trustBoundary partialRegistry`, whose carried assumption list is
`[partialPanicAssumption]`, and whose single-thread theorem is the supplied
partial theorem.

**Focused command** (from the repository root):

```sh
nix develop "path:$PWD" -c bash tests/external/check.sh
```

**Mock shape.** Pure Lean `PartialNamedAssumption`, `PartialComposedResultWith`
and registry values; no network, clock, model or executed opaque
implementation.

### E8f - Declaration and axiom census, rows and scans

**Actor.** The external check harness `tests/external/check.sh` with
`tests/external/DeclarationCheck.lean`, `tests/external/AxiomCheck.lean` and
`tests/external/PartialRun.lean`.

**External boundary.** Elaboration of `PartialFixture.lean` and
`PartialRun.lean`; environment inspection and axiom reports.

**Inputs.**

| path | role |
| --- | --- |
| `tests/external/fixtures/panic_helper.c.i` | frozen C helper bytes |
| `tests/external/PartialFixture.lean` | fixture declarations and theorem proofs |
| `tests/external/PartialRun.lean` | six E8 rows |
| `tests/external/DeclarationCheck.lean` | environment and type inspection |
| `tests/external/AxiomCheck.lean` | `#print axioms` census |
| `tests/external/check.sh` | staging, scans, rows and census driver |

**Observable outcome.** `PartialFixture.lean` elaborates with only
`import Sealean.External`, has no `sorry`, no forbidden tokens and no manual
AST construction; `DeclarationCheck.lean` prints `PASS declaration-contract`
after checking the new public declarations, generated programs and theorems,
and fixture theorem types; every `#print axioms` report uses only
`{propext, Classical.choice, Quot.sound}` with no `sorryAx`;
`PartialRun.lean` prints `PASS e8-panic-declaration`,
`PASS e8-guard-unreachable`, `PASS e8-partial-outcome`,
`PASS e8-modeled-partial`, `PASS e8-opaque-partial`,
`PASS e8-trust-boundary` and `6 passed, 0 failed`; and all existing E1-E7
rows, E3 checks, scan controls and exit codes remain unchanged.

**Focused command** (from the repository root):

```sh
nix develop "path:$PWD" -c bash tests/external/check.sh
```

**Mock shape.** Harness-only inspection and row printing; no external system,
network, clock or model.

### E8g - Opaque partial primitive declarations and trust-boundary visibility

**Actor.** The downstream fixture `tests/external/PartialFixture.lean`.

**External boundary.** `Sealean.External.PartialPrimitive`, `declarePartial`,
`addPartial`, `PartialNamedAssumption`, `PartialNamedAssumption.outcome` and
`trustBoundary`.

**Inputs.**

| path | role |
| --- | --- |
| `tests/external/PartialFixture.lean` | `externalPartialOpaque`, `partialOpaqueEntry`, `partialOpaqueRegistry`, `partialOpaqueAssumption`, `partialOpaqueEntry_partialRealized`, `partialOpaqueEntry_not_realized`, `partialOpaqueEntry_shape`, `partialOpaqueRegistry_assumptions_eq`, `partialOpaqueEntry_assumption_visible`, `partialOpaqueAssumption_returning_input`, `partialOpaqueAssumption_abort_input` |
| `tests/external/PartialRun.lean` | row `e8-opaque-partial` |

**Observable outcome.** The opaque partial primitive `external_partial_opaque`
is lowered through `declarePartial` from its exclusive returning-or-abort
partition proof (returning on `[]`, aborting on `[.int 0]`) to
`partialOpaqueEntry`. Its contract satisfies `PartialRealized` and is not
`Realized`; the entry has `exec? = none`, `toKernel = none` and
`assumptionId? = some "external.assumption.external_partial_opaque"`.
`partialOpaqueRegistry = addPartial partialRegistry externalPartialOpaque
externalPartialOpaque_partial` exposes
`[("external_partial_opaque", "external.assumption.external_partial_opaque"),
("external_panic", "external.assumption.external_panic")]`, and its trust
boundary contains the opaque partial assumption pair.
`partialOpaqueAssumption` carries the explicit `PartialRealized` hypothesis;
it yields the returning outcome on `[]` (`¬ aborts` and a post witness) and the
declared abort outcome on `[.int 0]` (`aborts` and no returning post witness).

**Focused command** (from the repository root):

```sh
nix develop "path:$PWD" -c bash tests/external/check.sh
```

**Mock shape.** Pure Lean `PartialPrimitive`, `ExternEntry`,
`PartialNamedAssumption` and registry values; no external system, network,
clock, model or executed opaque implementation.
