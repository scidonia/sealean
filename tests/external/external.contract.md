# External contract interface behavior contract

Normative description of the rows `tests/external/check.sh` prints for the
stable downstream contract interface in `Sealean/External.lean` and
`Sealean/External/`: what each row asserts and how it is named. It describes
the public surface's observable outcomes. The directory is test-only and is
not part of `lake build`.

`tests/external/Fixture.lean` imports only `Sealean.External`. It supplies
explicit layout, prelude, typedef and macro inputs through `ExternalInputs`,
declares the opaque primitive `external_opaque_add` with assumption id
`external.assumption.opaque_add`, imports the small admitted body
`tests/external/fixtures/body.c.i` through `pinnedSliceProgram`, proves the
body's `SingleThreadTheorem`, and composes that theorem with its inputs,
effective registry, trust-boundary metadata and named assumption through
`composeExternal`. It performs no edit to Sealean source.

`tests/external/DeclarationCheck.lean` inspects the generated declarations in
the Lean environment and prints `PASS declaration-contract`, or fails
elaboration with `FAIL declaration-contract: <detail>`.

`tests/external/Run.lean` prints `PASS <row>` on stdout or `FAIL <row>:
<detail>` on stderr for its behavior rows (`e1-external-inputs`,
`e1-explicit-input-requirements`, `e1-opaque-declaration`, `e1-compose-result`,
`e2-boundary-modeled-and-assumptions`, `e2-entry-distinction`,
`e2-addOpaque-precedence`, `e2-named-assumption-and-post`,
`e2-composed-accessors`), and ends with `N passed, M failed`. Exit status: 0
every row passed, 1 a row failure, 2 a usage or setup error.

`tests/external/OpaqueRouteAxiomCheck.lean` prints exactly one `#print axioms`
report for each of the nine generated E3 theorems (`RoutePinnedHelper_check`,
`RoutePinnedHelper_mutant_check`, `RouteCandidateHelper_check`,
`RouteCandidateBound_check`, `RoutePinnedHelper_typed`,
`RoutePinnedHelper_mutant_typed`, `RouteCandidateHelper_typed`,
`RouteCandidateBound_typed`, `RoutePinnedHelper_mutation`): every report uses
only `{propext, Classical.choice, Quot.sound}` and no `sorryAx`.

`tests/external/OpaqueRouteRun.lean` prints `PASS <row>` on stdout or `FAIL
<row>: <detail>` on stderr for its behavior rows (`e3-pinned-route`,
`e3-candidate-route`, `e3-api-wrappers`), and ends with `N passed, M failed`.
`tests/external/check-e3.sh` prints `PASS` or `FAIL` lines for the E3 fixture
imports (`e3-fixture-imports`), the no-manual-AST scan with its control
(`e3-control-manual-ast-scan`, `e3-no-manual-externcall-ast`), the fixture
elaboration (`e3-fixture`), the declaration contract
(`e3-declaration-contract`), the axiom census with its control
(`e3-control-axiom-census`, `e3-axioms`), the three behavior rows
(`e3-pinned-route`, `e3-candidate-route`, `e3-api-wrappers`), the count
`3 passed, 0 failed`, and the row-coverage check (`e3-rows-coverage`). It
exits `0` when every check passed, `1` on a row or check failure, and `2` on a
usage, setup or build error.

`tests/external/AxiomCheck.lean` prints one `#print axioms` report for each
new theorem and each fixture theorem: every report uses only `{propext,
Classical.choice, Quot.sound}` and no `sorryAx`.

`tests/external/check.sh` also prints `PASS` or `FAIL` lines for the
`Sealean.External` build, the sorry scan, the forbidden-token and import scan,
the lakefile dependency scan, the `Fixture.lean` elaboration, the declaration
contract, the behavior rows, and the axiom census. It exits `0` when every
check passed, `1` on a row or check failure, and `2` on a usage or setup
error. The no-argument mode does not read `README.md` or
`docs/contract-interface.md`; documentation is checked only by `--docs`.

Before relying on the absence scans, the script runs same-detector controls
and prints a named `PASS` row for each; a failing control fails the script:

- `control-sorry-scan`: a synthetic Lean file with
  `theorem bad : True := by sorry` is detected, while comment-only `-- sorry`
  and `/- sorry -/` are not detected by the comment-stripping regex detector.
- `control-forbidden-scan`: a synthetic declaration containing `unsafe` and
  `IO` is detected, while a clean Lean declaration is not.
- `control-import-scan`: a synthetic library file with disallowed `import Foo`
  is detected while `import Sealean.External` and `import Lean` are not; a
  synthetic fixture with an extra import is detected while an exact single
  `import Sealean.External` is accepted.
- `control-lakefile-dependency-scan`: synthetic lakefiles with a
  `[[require]]` entry or altered `globs` are detected while the real
  `lakefile.toml` is accepted.
- `control-axiom-census`: the census report check accepts a clean allowed
  report and rejects an unexpected axiom, a `sorryAx` report, a missing report
  and a duplicate report.

In `--docs` mode, the script requires each page's recorded tokens, applies a
deletion control to the first token of each page, and matches the exact
documented clauses after whitespace normalization. The required clauses for
`docs/contract-interface.md` are:

```text
`Sealean.External` is the stable downstream contract interface for external proof layers.
`ExternalInputs.toSliceInputs` converts them unchanged to `Sealean.C.Source.SliceInputs` for `readPinnedSlice` and the `pinnedSliceProgram` command.
`declareOpaque` lowers it to an ordinary opaque `ExternEntry` through the existing `mkOpaque` constructor.
`composed_single_thread` returns the supplied theorem;
The evidence requires each named assumption to name an opaque registry entry whose contract, id and trust label agree with the assumption.
`SingleThreadTheorem` has no concurrency premise and no concurrency conclusion, and this interface adds no thread, weak-memory, atomic, `volatile` or runtime semantics or dependency.
Opaque primitive contracts remain assumptions: `ExternContract.Realized` is an explicit caller hypothesis, the primitive is neither proved nor executed by SeaLean, and the trust-boundary metadata records the assumption without discharging it.
No compiler, lowering, LLVM, ABI, machine-code or C-source correspondence is claimed; the admitted-C frontend remains trusted and unchanged.
Source-pinned and candidate C helpers calling declared opaque primitive names translate through the registry-aware C-text route (`translateUnitWithExtern`, `pinnedSliceProgramWithExtern`/`readPinnedSliceWithExtern`, `candidateProgramWithExtern`/`importCandidateWithExtern`, exposed downstream as `readExternalPinnedSlice` and `importExternalCandidate`) with no manually constructed `.externCall` AST.
`SStepAssumed R s o` is `SStepWith R s o ∧ CallStepAdmissible R s o`.
`CReturnsWith` and `AllMaximalSourceRunsReturnWith` carry the same existence, terminal-uniqueness, fault-freedom and non-divergence conjuncts as `CReturns` and `AllMaximalSourceRunsReturn`, over `SHaltsToWith`/`SRunWith`/`SDivergesWith`; the relation itself claims no determinism.
The `registry_eq`, `boundary_eq`, `assumption_registered` and `assumption_visible` fields are type-level invariants of the public structure: every public `ComposedResultWith R` construction binds `registry = R`, `boundary = trustBoundary R`, and every carried assumption to a matching opaque entry in `R`, so a structure literal cannot pair a theorem over `R` with a different registry or boundary or with an assumption absent from `R`.
The evidence requires each named assumption to name an opaque entry in `R` whose contract, id and trust label agree with the assumption.
Legacy `translateUnitWith`/`translateUnit` still resolve calls through `libSig` alone.
No automatic proof of an imported body's `SingleThreadTheorem` is claimed
The JSON-free source-run and determinism vocabulary in `Sealean.C.Source.SourceRun` is reachable through `Sealean.External` without importing the internal Compose module, with unchanged names and statements for `sResumeFun`, `sResumeRetFun`, `SResume_iff_sResumeFun`, `SResumeRet_iff_sResumeRetFun`, `sStepFun`, `SStep_iff_sStepFun`, `sStepFun_none_iff`, `SStep_deterministic`, `sRunFun`, `SRunN_iff_sRunFun`, `SRunN_deterministic`, `sRunFun_none_succ`, `sRunFun_terminal_succ`, `sRunFun_terminal_no_later`, `SHaltsTo_deterministic`, `SDiverges_not_halts`, `spinFunc`, `spinProg`, `spin_diverges` and `spin_not_halts`, and new source-fault predicates `CFaults` and `CFaultsWith`.
`SequentialContract` carries `pre : List Val → Mem → Prop`, `post : List Val → Mem → Val → Mem → Prop`, `footprint : Sealean.Contracts.Footprint`, `faults : List Fault` and `assumptions : List (String × AssumptionId)`: `faults` lists the permitted fault outcomes with an empty list meaning fault-free, and every assumption pair is required visible in `(trustBoundary R).assumptions`.
`SequentialContract.Satisfies` requires, for every precondition-satisfying call, a returning run with `CReturns`, the contract postcondition, heap agreement outside the footprint via `agreesOutside`, every `CFaults` outcome among `c.faults`, and every contract assumption visible in `(trustBoundary R).assumptions`; `SequentialContract.SatisfiesWith` is the registry-aware analogue over `AllMaximalSourceRunsReturnWith` and `CFaultsWith` with the same postcondition, footprint, fault and assumption clauses.
`SequentialContract.toSingleThreadTheorem` has signature `(hs : c.Satisfies R p entry) (hf : c.faults = []) : SingleThreadTheorem p entry c.pre` and derives the legacy theorem using `SHaltsTo_deterministic` and `SDiverges_not_halts` with the empty fault list discharging fault freedom.
`SequentialContract.toSingleThreadTheoremWith` has signature `(hs : c.SatisfiesWith R p entry) : SingleThreadTheoremWith R p entry c.pre`; the registry-aware relation remains relational without a determinism claim, and its total return/fault-uniqueness clause is carried by `AllMaximalSourceRunsReturnWith`.
`ComposedResult` and `ComposedResultWith` carry an optional `contract : Option SequentialContract := none` field, `composeExternal` and `composeExternalWith` accept an optional trailing `(contract : Option SequentialContract := none)` argument, and the accessors `composed_contract?`, `composed_contract_post?`, `composed_contract_footprint?`, `composedWith_contract?`, `composedWith_contract_post?` and `composedWith_contract_footprint?` expose the supplied contract and its `post` and `footprint` metadata; omitting the argument yields `none`, a supplied contract retains its postcondition and footprint, and existing positional calls and existing accessors remain unchanged.
The external checks include `tests/external/SourceRunFixture.lean` (`e5-source-run-lemmas`), `ContractFixture.lean`/`ContractRun.lean` (`e6-contract-clauses`, `e6-f1-legacy-normalization`, `e6-f2-registry-normalization`, `3 passed, 0 failed`), `RetentionRun.lean` (`e7-legacy-retention`, `e7-registry-retention`, `e7-default-compatibility`, `3 passed, 0 failed`), the declaration and axiom census over the contract theorems, and the unchanged E1-E4 `13 passed, 0 failed`, E5, E3 `3 passed, 0 failed`/`e3-check` and `--docs` rows.
The sequential contract records permitted faults and required assumptions as metadata only: it does not prove or discharge a fault clause beyond the stated `Satisfies`/`SatisfiesWith` predicates, and it makes no registry-aware determinism claim beyond the relational `AllMaximalSourceRunsReturnWith` clause.
```

The required clauses for `README.md` are:

```text
`Sealean.External` is the stable downstream contract interface for external proof layers.
through `ExternalInputs` (converted unchanged to `SliceInputs`), declares an opaque primitive with `OpaquePrimitive`, imports a small admitted body through the existing pinned-slice or candidate entry points, and consumes and composes the body's sequential `SingleThreadTheorem` with `NamedAssumption` values and `TrustBoundary` metadata through `composeExternal`.
Opaque primitives are Lean-level contracts carrying an explicit assumption id and an explicit `ExternContract.Realized` hypothesis; the interface records assumptions and never discharges them.
It adds no new semantics or dependency: the model remains single-threaded and sequential only, with no concurrency, thread, weak-memory, atomic or runtime semantics, and no compiler, lowering, ABI or C-source correspondence is claimed.
Source-pinned or candidate C helpers calling declared opaque primitives translate through the registry-aware C-text route (`pinnedSliceProgramWithExtern`, `candidateProgramWithExtern`, `readExternalPinnedSlice`, `importExternalCandidate`) with no manual `.externCall` AST construction, and the registry-aware external surface (`SingleThreadTheoremWith`, `ComposedResultWith`, `composeExternalWith`) consumes that semantics while keeping named assumptions visible in the trust boundary.
```

`README.md` must also contain the exact markdown links
`[docs/contract-interface.md](docs/contract-interface.md)` and
`[tests/external/check.sh](tests/external/check.sh)`.

The script also prints `PASS docs-controls` after exercising the same token and
clause helpers on token-preserving near-misses: all recorded tokens remain
present but a required clause is inverted. For both `docs/contract-interface.md`
and `README.md` the C-text route claim is inverted to require a manually
constructed `.externCall` AST, and for `docs/contract-interface.md` a second
near-miss inverts the `SequentialContract.Satisfies` clause. The token check
must pass while the clause check rejects each near-miss; a near-miss that is
not rejected fails the script.

### E1 — A minimal external fixture imports one body, declares an opaque primitive and composes its single-thread theorem

**Actor.** A downstream external Lean library represented by
`tests/external/Fixture.lean`, importing only `Sealean.External` and staging
its own fixture C bytes, with no edit to Sealean source.

**External boundary.** The public `Sealean.External` facade and its
elaboration in the external fixture: `ExternalInputs` with supplied prelude,
types, macros and a `LayoutRegistry` layered over `shippedRegistry`;
`OpaquePrimitive`, `declareOpaque` and `addOpaque`; the pinned-slice command
and API importing a small admitted body; `SingleThreadTheorem`; `composeExternal`;
and the resulting `ComposedResult`.

**Inputs.**

| path | role |
| --- | --- |
| `tests/external/fixtures/body.c.i` | `# 1 "external/body.c"` followed by `void entry(struct sync_sem_t *sem, uint32_t a, uint64_t b) { return; }` |
| `tests/external/Fixture.lean` | supplied `sync_sem_t` layout layered over `shippedRegistry`, explicit prelude `typedef EXT_WIDTH uint32_t;`, type `uint64_t`, macro `EXT_WIDTH` -> `unsigned int`, `pinnedSliceProgram ExternalBody`, opaque primitive `external_opaque_add`, `SingleThreadTheorem`, `composeExternal` |
| `tests/external/DeclarationCheck.lean` | environment inspection of the generated `ExternalBody` declarations and the public declarations |
| `tests/external/Run.lean` | rows `e1-external-inputs`, `e1-explicit-input-requirements`, `e1-opaque-declaration`, `e1-compose-result` |
| `tests/external/AxiomCheck.lean` | `#print axioms` reports for the new and fixture theorems |
| `tests/external/check.sh` | build, scans, staging and row driver |
| `Sealean/External.lean`, `Sealean/External/` | the subject under test |

The supplied registry maps `sync_sem_t` to size `40`, alignment `8` and fields
`limbs` (`u64[4]` at offset 0) and `len` (`u32` at offset 32), layered over
`shippedRegistry` with `LayoutRegistry.extend`. The body request uses entry
`"entry"`, signature `([.ptr (.struct "sync_sem_t" 40 8), .u32, .u64],
.void)`, and mutation `return;` -> `return; return;`.

**Observable outcome.** `Fixture.lean` elaborates with only
`import Sealean.External`. `ExternalInputs.toSliceInputs` carries the supplied
prelude, types, macros and registry unchanged. `readPinnedSlice` with those
inputs returns `.ok r` with `r.program` equal to `ExternalBody`, `r.mutant`
equal to `ExternalBody_mutant`, `r.program ≠ r.mutant`, and both passing
`checkProgramWith` under the supplied layout. Removing the supplied layout,
prelude or macro makes the same request refuse. The opaque primitive lowers
to an entry with assumption id `external.assumption.opaque_add`, no executable
transition and no verified kernel; `addOpaque` registers it first in the
effective registry. The fixture proves `SingleThreadTheorem ExternalBody
"entry"` and passes it, the supplied inputs, the effective registry and the
named assumption to `composeExternal`; the returned `ComposedResult` carries
the supplied single-thread theorem, inputs, registry, trust-boundary metadata
and the visible named assumption.

`DeclarationCheck.lean` requires `ExternalBody` and `ExternalBody_mutant` to
be safe reducible `Program` definitions, and `ExternalBody_check`,
`ExternalBody_mutant_check`, `ExternalBody_typed`, `ExternalBody_mutant_typed`
and `ExternalBody_mutation` to be theorems of the promised types with no level
parameters. It prints `PASS declaration-contract`.

**Focused command** (from the repository root):

```sh
nix develop "path:$PWD" -c bash tests/external/check.sh
```

**Mock shape.** No external system, model, network or real runtime. The body
is a tiny preprocessed admitted C projection supplied with `include_str`
through the pinned-slice reader; the opaque primitive is a pure Lean
`ExternContract` value with computable `pre`/`post` and an explicit Lean
`Realized` hypothesis, with no executed implementation. Row printing in
`Run.lean` is harness-only output, not library semantics.

### E2 — Modeled transitions and opaque assumptions are distinguishable and assumptions remain visible in the composed result

**Actor.** The external fixture/row consumer inspecting the declared registry,
its `TrustBoundary` and the `ComposedResult` through `Sealean.External`.

**External boundary.** `Sealean.External.trustBoundary`, `TrustBoundary`, the
`ComposedResult` fields and accessors, and the declared opaque registry entry,
compared against the modeled entries from `defaultExternRegistry`.

**Inputs.**

| path | role |
| --- | --- |
| `tests/external/Fixture.lean` | `externalRegistry` (the opaque primitive layered over `defaultExternRegistry`), `externalRegistryTwo` (a second opaque primitive layered over it), `externalShadowRegistry` (an opaque entry shadowing `malloc`), `externalNamedAssumption`, and `externalComposedResult` |
| `tests/external/Run.lean` | rows `e2-boundary-modeled-and-assumptions`, `e2-entry-distinction`, `e2-addOpaque-precedence`, `e2-named-assumption-and-post`, `e2-composed-accessors` |
| `tests/external/AxiomCheck.lean` | `#print axioms` reports for the trust-boundary, distinction and composition theorems |
| `tests/external/check.sh` | row driver and axiom census |
| `Sealean/External/Contract.lean`, `Sealean/External/Compose.lean` | the subject under test |

**Observable outcome.** In the effective registry containing the shipped
modeled entries and the declared opaque primitive, `boundary.modeled` lists
exactly the modeled entry names (`["malloc", "calloc", "free", "realloc",
"memcpy"]`), `boundary.assumptions` lists exactly the opaque `(name, id)`
pairs, and `boundary.assumptions = registry.assumptions`. The opaque entry
has `assumptionId? = some "external.assumption.opaque_add"`, `exec? = none`
and `toKernel = none`; every modeled entry has `assumptionId? = none`,
`exec?` present and `toKernel` present. Extending a base registry with
`addOpaque` keeps the added assumption ahead of the base registry's
assumptions, keeps base entries reachable, and shadows a base entry of the
same name with the added opaque entry. The `NamedAssumption.post` witness and
the composed result's `composed_assumption_visible`,
`composed_assumption_post`, `composed_modeled_no_assumption` and
`composed_opaque_no_transition` expose the visible assumption, its
postcondition witness for a precondition-satisfying call, the modeled entries'
absence of an assumption id and the opaque entry's absence of a transition and
kernel. The composed result's boundary is `trustBoundary` of its registry.

**Focused command** (from the repository root):

```sh
nix develop "path:$PWD" -c bash tests/external/check.sh
```

**Mock shape.** Pure Lean values: a concrete `Realized` witness for the
opaque contract; modeled entries are the shipped `defaultExternRegistry`
entries. No external system or runtime transition is invented.

### E3 — C-text route translates helpers calling a declared opaque primitive

**Actor.** A downstream external Lean library/fixture represented by
`tests/external/OpaqueRouteFixture.lean`, importing only `Sealean.External`,
supplying its own layout registry, typedef, opaque primitive contract and local
C helper bytes, invoking the public registry-aware C-text commands and API
wrappers, and inspecting the emitted `Program` declarations.

**External boundary.** The public `Sealean.External` facade elaboration and
API: commands `pinnedSliceProgramWithExtern` and `candidateProgramWithExtern`,
and wrappers `readExternalPinnedSlice` and `importExternalCandidate`, backed by
`Sealean.C.Source.readPinnedSliceWithExtern`, `pinnedSliceProgramWithExtern`,
`importCandidateWithExtern`, `candidateProgramWithExtern` and
`Sealean.C.Frontend.Translate.translateUnitWithExtern`; plus `ExternalInputs`,
`SliceType`, `PinnedSliceRequest`, `OpaquePrimitive`, `addOpaque` and
`defaultExternRegistry`; the emitted `<Name>` program definitions and the
generated `<Name>_check`, `<Name>_typed` and `<Name>_mutation` theorems. No
external network, clock, model or runtime is touched.

**Inputs.**

| path | role |
| --- | --- |
| `tests/external/fixtures/opaque_helper.c.i` | pinned helper calling `external_opaque_add(x, 7)` |
| `tests/external/fixtures/opaque_candidate.c.i` | candidate `helper` and destination-result `bound` calling `external_opaque_add(x, 7)` |
| `tests/external/OpaqueRouteFixture.lean` | external-only fixture declaring `routeLayout`, `routeTypes`, `routeInputs`, `routeOpaqueAdd`, `routeRegistry`, the commands `pinnedSliceProgramWithExtern RoutePinnedHelper` and `candidateProgramWithExtern RouteCandidateHelper`/`RouteCandidateBound`, and the API wrappers `routePinnedRead`, `routeCandidateImport` and `routeCandidateBoundImport` |
| `tests/external/OpaqueRouteDeclarationCheck.lean` | environment inspection of the public route declarations, generated program definitions and nine generated theorems |
| `tests/external/OpaqueRouteAxiomCheck.lean` | `#print axioms` reports for the nine generated theorems |
| `tests/external/OpaqueRouteRun.lean` | rows `e3-pinned-route`, `e3-candidate-route`, `e3-api-wrappers` |
| `tests/external/check-e3.sh` | standalone build, import/scan controls, staging, axiom census and row driver |
| `Sealean/External/`, `Sealean/C/Source/PinnedSlice.lean`, `Sealean/C/Source/Candidate.lean`, `Sealean/C/Frontend/Translate.lean` | the subject under test |

**Observable outcome.** `OpaqueRouteFixture.lean` elaborates with only
`import Sealean.External`. It declares the opaque primitive
`external_opaque_add` (`params := [.size, .size]`, `result := .u64`, pure
`pre`/`post`, assumption id `external.assumption.opaque_add`) in
`routeRegistry = addOpaque defaultExternRegistry routeOpaqueAdd`. The pinned
command imports `void helper(uint64_t x) { external_opaque_add(x, 7); return; }`
with mutation `external_opaque_add(x, 7)` -> `external_opaque_add(x, 8)` as
`RoutePinnedHelper` and `RoutePinnedHelper_mutant`; the candidate command
imports the candidate unit as `RouteCandidateHelper` (`entry := "helper"`) and
`RouteCandidateBound` (`entry := "bound"`). Each emitted `Program` has function
`helper` (and `bound`) whose body contains `.externCall "external_opaque_add"`
with two arguments and, for `bound`, destination `y`, never `.call` to that
name. `RoutePinnedHelper ≠ RoutePinnedHelper_mutant`, and the mutant also
carries `.externCall`. The generated declarations have the promised types:
`<Name>_check : checkProgramWithExtern routeLayout routeRegistry <Name> = .ok ()`,
`<Name>_typed : ProgramTypingWithExtern routeLayout routeRegistry <Name>`,
and `RoutePinnedHelper_mutation : Not (RoutePinnedHelper = RoutePinnedHelper_mutant)`,
with no level parameters. `routeRegistry.lookup "external_opaque_add"` is an
opaque entry (`assumptionId? = some "external.assumption.opaque_add"`,
`exec? = none`, `toKernel = none`). `routePinnedRead` returns `.ok r` with
`r.program = RoutePinnedHelper` and `r.mutant = RoutePinnedHelper_mutant`;
`routeCandidateImport` and `routeCandidateBoundImport` return `.ok` equal to
`RouteCandidateHelper` and `RouteCandidateBound`, and those programs carry
`.externCall`. The fixture constructs no `Program`/`SFunc`/`.SStmt` AST or
`.externCall` manually (scanned with same-detector controls). The nine
generated theorems have an axiom census in `OpaqueRouteAxiomCheck.lean`:
exactly one `#print axioms` report per name, every report listing only
`{propext, Classical.choice, Quot.sound}` and no `sorryAx`.

**Rows.** `OpaqueRouteRun.lean` prints `PASS e3-pinned-route`,
`PASS e3-candidate-route`, `PASS e3-api-wrappers`, and `3 passed, 0 failed`;
a row failure prints `FAIL e3-...: <detail>` on stderr and exits 1; usage sets
exit 2. `check-e3.sh` prints, in order, `PASS e3-fixture-imports`,
`PASS e3-control-manual-ast-scan`, `PASS e3-no-manual-externcall-ast`,
`PASS e3-fixture`, `PASS e3-declaration-contract`,
`PASS e3-control-axiom-census`, `PASS e3-axioms`, `PASS e3-pinned-route`,
`PASS e3-candidate-route`, `PASS e3-api-wrappers`, `3 passed, 0 failed` and
`PASS e3-rows-coverage`.

**Focused command** (from the repository root):

```sh
nix develop "path:$PWD" -c bash tests/external/check-e3.sh
```

**Mock shape.** Pure Lean `ExternalInputs`, `LayoutRegistry`,
`OpaquePrimitive`/`ExternRegistry` values and local C bytes read by `include_str`;
no executed opaque implementation (pure `pre`/`post` values only), no external
system, model, network, clock or real runtime. `OpaqueRouteFixture.lean`
performs no IO; row printing in `OpaqueRouteRun.lean`, environment inspection
in `OpaqueRouteDeclarationCheck.lean` and `#print axioms` reporting in
`OpaqueRouteAxiomCheck.lean` are harness-only; no `native_decide`, no `sorry`.

### E4 — Registry-aware theorem consumption and composition preserve the named assumption in the trust boundary

**Actor.** A downstream external Lean proof layer/fixture represented by
`tests/external/OpaqueFixture.lean`, importing only `Sealean.External`,
supplying its own layout registry, typedef entry, opaque primitive contract,
explicit realization witness and named assumption, importing the frozen local
C helper bytes through the public registry-aware pinned C-text command, proving
the registry-aware single-thread theorem for the emitted helper, composing it
through `composeExternalWith`, and inspecting the trust boundary and named
assumption accessors.

**External boundary.** Public `Sealean.External` facade elaboration and API:
`SingleThreadTheoremWith`, `ComposedResultWith`, `composeExternalWith`,
`composedWith_single_thread`, `composedWith_assumption_visible`,
`composedWith_assumption_post`, `composedWith_modeled_no_assumption`,
`composedWith_opaque_no_transition`, `composedWith_boundary_assumptions`;
`Sealean.C.Source.CReturnsWith` and `AllMaximalSourceRunsReturnWith` consumed
through the external surface; `pinnedSliceProgramWithExtern` with
`ExternalInputs`, `LayoutRegistry`, `OpaquePrimitive`, `declareOpaque`,
`addOpaque`, `defaultExternRegistry`, `ExternContract.Realized`,
`NamedAssumption`, `TrustBoundary`/`trustBoundary`; and the emitted
`ExternalOpaqueBody` program with its generated `_check`, `_typed` and
`_mutation` theorems. No external network, clock, model or runtime is touched.

**Inputs.**

| path | role |
| --- | --- |
| `tests/external/fixtures/opaque_helper.c.i` | reused frozen E3 helper bytes read-only by `include_str` |
| `tests/external/OpaqueFixture.lean` | external-only fixture declaring `opaqueLayout`, `opaqueTypes`, `opaqueInputs`, `opaqueAdd`, `opaqueAddEntry`, `opaqueAddContract`, `opaqueRegistry`, `opaqueAdd_realized`, `opaqueNamedAssumption`, the pinned command `pinnedSliceProgramWithExtern ExternalOpaqueBody`, the registry-aware run proof and composition `opaqueComposedResult` |
| `tests/external/Run.lean` | existing E1/E2 rows plus rows `e4-opaque-body-route`, `e4-single-thread-theorem`, `e4-trust-boundary-visibility`, `e4-composed-accessors` |
| `tests/external/DeclarationCheck.lean` | environment inspection of the public registry-aware declarations, fixture theorems, and generated program/theorem types |
| `tests/external/AxiomCheck.lean`, `tests/external/check.sh` | axiom census, scans and staging/summoning driver |
| `Sealean/C/Source/SourceRun.lean`, `Sealean/External/Compose.lean`, `Sealean/C/Source/PinnedSlice.lean` | the subject under test |

**Observable outcome.** `OpaqueFixture.lean` elaborates with only
`import Sealean.External` and no manual `Program`/`SFunc`/`.externCall` AST in
code (comments stripped by the same-detector scan). It declares the opaque
primitive `external_opaque_add` (`params := [.size, .size]`, `result := .u64`,
two-integer precondition, deterministic-sum-on-unchanged-heap postcondition,
`effect := {}`, `assumptionId := "external.assumption.opaque_add"`), the
explicit `opaqueAdd_realized : opaqueAddContract.Realized` witness,
`opaqueRegistry = addOpaque defaultExternRegistry opaqueAdd`, and
`opaqueNamedAssumption`. The command emits `ExternalOpaqueBody` and its mutant
from the frozen E3 helper bytes with mutation
`external_opaque_add(x, 7)` -> `external_opaque_add(x, 8)`. The emitted helper
has function `helper` carrying `.externCall "external_opaque_add"` with two
arguments and no `.call` to that name; the mutant differs and also carries the
extern call. The fixture proves
`ExternalOpaqueBody_returns_undef_heap` and `ExternalOpaqueBody_single_thread`
with `opaqueAdmits args _ := ∃ k, args = [.int k]`, composes through
`composeExternalWith`, and exposes the named-assumption pair
`("external_opaque_add", "external.assumption.opaque_add")` in
`opaqueComposedResult.boundary.assumptions = opaqueRegistry.assumptions`, the
postcondition witness yielding `.int 7` with `Mem.empty` unchanged for
`[.int 3, .int 4]`, modeled entries with `assumptionId? = none`, opaque entries
with no `exec?` and no `toKernel`, and every composed accessor theorem. Every
new/fixture theorem reports only `{propext, Classical.choice, Quot.sound}` with
no `sorryAx`, no `sorry` and no `native_decide`.

**Rows.** `Run.lean` prints the nine existing E1/E2 rows unchanged plus
`PASS e4-opaque-body-route`, `PASS e4-single-thread-theorem`,
`PASS e4-trust-boundary-visibility`, `PASS e4-composed-accessors` and
`13 passed, 0 failed`; a row failure prints `FAIL e4-...: <detail>` on stderr
and exits 1; usage sets exit 2. `check.sh` default mode also prints
`PASS control-e4-manual-ast-scan`, `PASS e4-no-manual-externcall-ast`,
`PASS e4-fixture`, the existing declaration/axiom checks and `PASS e3-check`
after summoning `check-e3.sh` unchanged.

**Focused command** (from the repository root):

```sh
nix develop "path:$PWD" -c bash tests/external/check.sh
```

**Mock shape.** Pure Lean `ExternalInputs`, `LayoutRegistry`,
`OpaquePrimitive`/`ExternRegistry` values, an explicit `opaqueAdd_realized`
`Realized` witness, modeled shipped entries from `defaultExternRegistry`, and
local C bytes read by `include_str` from the frozen E3 fixture; no executed
opaque implementation, no external system, model, network, clock or runtime.
`OpaqueFixture.lean` performs no IO; row printing in `Run.lean` and environment
inspection in `DeclarationCheck.lean` are harness-only; no `native_decide`, no
`sorry`.

### E5 — JSON-free source-run and determinism lemmas are exposed through `Sealean.External`

**Actor.** A downstream external Lean proof layer/fixture represented by
`tests/external/SourceRunFixture.lean`, importing only `Sealean.External` and
deriving concrete normalization facts from the public JSON-free source-run and
determinism vocabulary over the existing witness programs.

**External boundary.** The public `Sealean.External` closure exposing the
JSON-free source-run and determinism lemmas reachable through
`Sealean.External` without importing the internal `Sealean.C.Source.Compose`:
`sResumeFun`, `sStepFun`, `SStep_iff_sStepFun`, `SStep_deterministic`,
`sRunFun`, `SRunN_iff_sRunFun`, `SRunN_deterministic`,
`SHaltsTo_deterministic`, `SDiverges_not_halts`, `sRunFun_none_succ`,
`sRunFun_terminal_succ`, `sRunFun_terminal_no_later`, `spinFunc`, `spinProg`,
`spin_diverges`, `spin_not_halts`, `CFaults` and `CFaultsWith`, together with
the existing witness programs `twoStmtFunc`/`twoStmtProg`,
`unresolvedFunc`/`unresolvedProg`, `source_step_inhabited` and the `SState`,
`SOutcome`, `SStep`, `SRunN`, `SHaltsTo` and `SDiverges` source-run
vocabulary. No external network, clock, model or runtime is touched.

**Inputs.**

| path | role |
| --- | --- |
| `tests/external/SourceRunFixture.lean` | external-only fixture declaring `twoStmtInitial`, `twoStmtAfterSeq`, `spinInitial` and `voidReturnInitial`, and proving `twoStmt_halting_outcome_exact`, `twoStmt_halting_outcomes_agree`, `twoStmt_stepFun_exact`, `twoStmt_first_step_agreement`, `twoStmt_first_step`, `twoStmt_runFun_one_exact`, `twoStmt_runN_one_exact`, `twoStmt_runN_one_deterministic`, `stopResume_faults`, `twoStmt_step_deterministic`, `spin_divergence_no_halting`, `spin_halts_impossible`, `voidReturn_runFun_one_exact`, `voidReturn_runFun_two_none`, `voidReturn_runFun_three_none`, `voidReturn_runFun_no_later`, `unresolved_faults_unbound` and `unresolved_faults_unbound_with` |
| `tests/external/Fixture.lean` | existing external-only fixture whose elaboration remains the detector control for the `Sealean.External` closure |
| `tests/external/check.sh` | import, sorry and forbidden-token scans, staged elaboration and `PASS e5-source-run-lemmas` row |
| `Sealean/C/Source/SourceRun.lean`, `Sealean/External/Compose.lean`, `Sealean/External.lean` | the subject under test |

**Observable outcome.** `SourceRunFixture.lean` elaborates with only
`import Sealean.External`, no `sorry`, no `native_decide`, no IO and no
forbidden scan token. Every halting outcome `o` of `twoStmtInitial` equals the
exact `.ret (.int 1) Mem.empty` through `SHaltsTo_deterministic` and
`source_step_inhabited`, and any two halting outcomes of the same initial state
agree and both equal that exact outcome. The computable step function yields
`some (.step twoStmtAfterSeq)` at `twoStmtInitial`; `SStep_iff_sStepFun`
relates the first step to that computed value and yields the first relational
step. The computable runner yields the same `.step` outcome at fuel one;
`SRunN_iff_sRunFun` binds every fuel-one relational run of `twoStmtInitial` to
that exact outcome, and `SRunN_deterministic` agrees any two same-fuel runs.
`SStep_deterministic` agrees any two steps from the same initial state, and
`sResumeFun` faults `fellOffEnd` at a stopped continuation. For
`voidReturnInitial`, `sRunFun 1` yields `.ret .undef Mem.empty`, and
`sRunFun_terminal_succ`, `sRunFun_none_succ` and `sRunFun_terminal_no_later`
yield `none` at fuel two, fuel three and every later fuel. The divergent
witness's `spin_diverges` denies every halting outcome both through
`SDiverges_not_halts` and through `spin_not_halts`. The unresolved callee's
exact fault is exposed through `CFaults` and the registry-aware `CFaultsWith`
under any registry.

**Rows.** `check.sh` default mode prints `PASS e5-source-run-lemmas` on
successful elaboration of `SourceRunFixture.lean` or
`FAIL e5-source-run-lemmas: SourceRunFixture.lean failed to elaborate` on
stderr with exit status 1; its import scan requires the exact single
`import Sealean.External`, and its sorry and forbidden-token scans cover the
fixture. All existing E1-E4 rows, the E3 check and `13 passed, 0 failed` remain
unchanged.

**Focused command** (from the repository root):

```sh
nix develop "path:$PWD" -c lake env lean -R tests/external tests/external/SourceRunFixture.lean
```

and the full external contract check:

```sh
nix develop "path:$PWD" -c bash tests/external/check.sh
```

**Mock shape.** Pure Lean source-run vocabulary and the existing witness
programs (`twoStmtFunc`/`twoStmtProg`/`source_step_inhabited` and
`spinFunc`/`spinProg`/`spin_diverges`/`spin_not_halts`), reachable through
`Sealean.External`; no network, clock, model, executed opaque implementation or
IO in the fixture. `SourceRunFixture.lean` performs no IO; no `native_decide`,
no `sorry`.

### E6 — Sequential contracts normalize to single-thread theorems through `Sealean.External`

**Actor.** A downstream external Lean proof layer/fixture represented by
`tests/external/ContractFixture.lean`, importing only `Sealean.External`,
defining its own uniquely named witness contracts over the frozen local C
fixture bytes, proving each helper slice's contract clauses, and normalizing
them through the public sequential-contract API.

**External boundary.** The public `Sealean.External` facade exposing
`SequentialContract` (`pre`, `post`, `footprint`, `faults`, `assumptions`),
`SequentialContract.Satisfies`, `SequentialContract.SatisfiesWith`,
`SequentialContract.toSingleThreadTheorem` (F1) and
`SequentialContract.toSingleThreadTheoremWith` (F2), together with the existing
`SingleThreadTheorem`, `SingleThreadTheoremWith`, `trustBoundary`,
`Sealean.Contracts.Footprint`, `Sealean.Contracts.agreesOutside`,
`pinnedSliceProgram`, `pinnedSliceProgramWithExtern`, `OpaquePrimitive`,
`declareOpaque`, `addOpaque` and `defaultExternRegistry`. No internal
`Sealean.External.Compose` import, no external network, clock, model or runtime
is touched.

**Inputs.**

| path | role |
| --- | --- |
| `tests/external/fixtures/body.c.i` | frozen admitted body bytes read by `include_str` through `pinnedSliceProgram` for F1 |
| `tests/external/fixtures/opaque_helper.c.i` | frozen registry-aware helper bytes read by `include_str` through `pinnedSliceProgramWithExtern` for F2 |
| `tests/external/ContractFixture.lean` | external-only fixture declaring `contractLayout`, `contractPrelude`, `contractTypes`, `contractMacros`, `contractBodyInputs`, emitted programs `ContractBody` and `ContractOpaqueHelper`, opaque primitive `contractOpaqueAdd`, registry `contractOpaqueRegistry`, witness contracts `contractBodySequential` and `contractHelperSequential`, their clause proofs, `contractBodySatisfies`, `contractBodySingleThread`, `contractHelperSatisfiesWith` and `contractHelperSingleThreadWith` |
| `tests/external/ContractRun.lean` | rows `e6-contract-clauses`, `e6-f1-legacy-normalization`, `e6-f2-registry-normalization` |
| `tests/external/DeclarationCheck.lean` | environment inspection of the public contract declarations and the contract fixture theorems |
| `tests/external/AxiomCheck.lean` | `#print axioms` reports for F1/F2 and the contract fixture theorems |
| `tests/external/check.sh` | import/scan coverage, staged `ContractFixture.olean` elaboration, `ContractRun.lean` row driver and axiom census |
| `Sealean/External/Compose.lean`, `Sealean/External/Contract.lean` | the subject under test |

**Observable outcome.** `ContractFixture.lean` elaborates with only
`import Sealean.External`, no `sorry`, no `native_decide`, no IO and no
forbidden scan token. It defines the witness contract
`contractBodySequential` (`pre := fun _ _ => True`, post `v = .undef ∧ m' = m`,
footprint `Footprint.empty`, `faults := []`, assumptions
`[("external_opaque_add", "external.assumption.opaque_add")]`) and
`contractHelperSequential` (`pre := fun args _ => ∃ k, args = [.int k]`, the
same post, footprint, empty fault list and assumption list). For each slice it
proves the functional postcondition (`v = .undef` with unchanged heap
`m' = m`), the heap-footprint frame clause via `Sealean.Contracts.agreesOutside`
over `Footprint.empty`, the empty `faults := []` clause and non-faulting
helper proofs, and the nonempty assumption pair visible in
`(trustBoundary contractOpaqueRegistry).assumptions`. It proves
`contractBodySatisfies : contractBodySequential.Satisfies contractOpaqueRegistry
ContractBody "entry"` and normalizes through F1 to
`contractBodySingleThread : SingleThreadTheorem ContractBody "entry"
contractBodySequential.pre`. It proves `contractHelperSatisfiesWith :
contractHelperSequential.SatisfiesWith contractOpaqueRegistry
ContractOpaqueHelper "helper"` and normalizes through F2 to
`contractHelperSingleThreadWith : SingleThreadTheoremWith
contractOpaqueRegistry ContractOpaqueHelper "helper"
contractHelperSequential.pre`. `contractOpaqueRegistry` holds
`external_opaque_add` with assumption id `external.assumption.opaque_add`, no
executable transition and no verified kernel. `DeclarationCheck.lean` requires
the public contract declarations `Sealean.External.SequentialContract`,
`Sealean.External.SequentialContract.Satisfies`,
`Sealean.External.SequentialContract.SatisfiesWith`,
`Sealean.External.SequentialContract.toSingleThreadTheorem` and
`Sealean.External.SequentialContract.toSingleThreadTheoremWith`, plus all
contract fixture witness and generated theorems, to be present theorems with no
level parameters. `AxiomCheck.lean` prints one `#print axioms` report for F1,
F2 and every contract fixture theorem: each report uses only `{propext,
Classical.choice, Quot.sound}` and no `sorryAx`.

**Rows.** `ContractRun.lean` prints `PASS e6-contract-clauses`,
`PASS e6-f1-legacy-normalization`, `PASS e6-f2-registry-normalization` and
`3 passed, 0 failed`; a row failure prints `FAIL e6-...: <detail>` on stderr
and exits 1; usage sets exit 2. `check.sh` default mode prints `PASS
e6-fixture` on successful elaboration of `ContractFixture.lean` or `FAIL
e6-fixture: ContractFixture.lean failed to elaborate` on stderr with exit
status 1; its import scan requires the exact single `import Sealean.External`,
and its sorry and forbidden-token scans cover the fixture (the IO row driver
`ContractRun.lean` is covered by the sorry scan only, like `Run.lean`). All
existing E1-E5 rows, `13 passed, 0 failed`, the E3 check and `--docs` behavior
remain unchanged.

**Focused command** (from the repository root):

```sh
nix develop "path:$PWD" -c lake env lean -R tests/external tests/external/ContractFixture.lean
```

and the full external contract check:

```sh
nix develop "path:$PWD" -c bash tests/external/check.sh
```

**Mock shape.** Pure Lean `LayoutRegistry`, `ExternalInputs`, `OpaquePrimitive`
and `ExternRegistry` values, pure `SequentialContract` values with Lean
`pre`/`post` propositions, and the frozen local C fixture bytes read by
`include_str`; no executed opaque implementation, no external system, model,
network, clock or runtime. `ContractFixture.lean` performs no IO; row printing
in `ContractRun.lean`, environment inspection in `DeclarationCheck.lean` and
`#print axioms` reporting in `AxiomCheck.lean` are harness-only; no
`native_decide`, no `sorry`.

### E7 — Composed results retain an optional sequential contract's metadata

**Actor.** A downstream external Lean proof layer/fixture represented by
`tests/external/ContractFixture.lean`, importing only `Sealean.External`,
composing the legacy body and registry-aware helper single-thread theorems
with and without an optional `SequentialContract` and inspecting the composed
results and their metadata accessors.

**External boundary.** The public `Sealean.External` facade exposing the
optional `contract : Option SequentialContract` field on `ComposedResult` and
`ComposedResultWith`, the optional trailing `(contract : Option
SequentialContract := none)` parameter on `composeExternal` and
`composeExternalWith`, and the accessors `composed_contract?`,
`composed_contract_post?`, `composed_contract_footprint?`,
`composedWith_contract?`, `composedWith_contract_post?` and
`composedWith_contract_footprint?`, together with the existing
`composed_single_thread`, `composed_assumption_visible`,
`composedWith_single_thread`, `composedWith_assumption_visible`, and the
`inputs`, `registry`, `boundary` and `assumptions` fields. No internal
`Sealean.External.Compose` import, no external network, clock, model or runtime
is touched.

**Inputs.**

| path | role |
| --- | --- |
| `tests/external/fixtures/body.c.i` | frozen admitted body bytes read by `include_str` through `pinnedSliceProgram` for the legacy body |
| `tests/external/fixtures/opaque_helper.c.i` | frozen registry-aware helper bytes read by `include_str` through `pinnedSliceProgramWithExtern` for the helper |
| `tests/external/ContractFixture.lean` | external-only fixture declaring `contractHelperInputs`, `contractOpaqueAdd_realized`, `contractNamedAssumption`, the default and contract-supplied legacy compositions `contractLegacyComposedDefault` and `contractLegacyComposedSupplied`, the default and contract-supplied registry-aware compositions `contractRegistryComposedDefault` and `contractRegistryComposedSupplied`, and the retention and compatibility theorems |
| `tests/external/RetentionRun.lean` | rows `e7-legacy-retention`, `e7-registry-retention`, `e7-default-compatibility` |
| `tests/external/DeclarationCheck.lean` | environment inspection of the six public contract accessors and the E7 fixture declarations |
| `tests/external/AxiomCheck.lean` | `#print axioms` reports for the new E7 fixture theorems |
| `tests/external/check.sh` | import/scan coverage, staged `ContractFixture.olean` elaboration, `RetentionRun.lean` row driver and axiom census |
| `Sealean/External/Compose.lean` | the subject under test |

**Observable outcome.** `ContractFixture.lean` elaborates with only
`import Sealean.External`, no `sorry`, no `native_decide`, no IO and no
forbidden scan token. Composing the legacy body with `composeExternal` and
omitting the contract yields `contractLegacyComposedDefault`, whose `contract`
field and `composed_contract?`, `composed_contract_post?` and
`composed_contract_footprint?` accessors are `none`, while
`composed_single_thread` returns `contractBodySingleThread`, `inputs` equals
`contractBodyInputs`, `registry` equals `contractOpaqueRegistry`, `boundary`
equals `trustBoundary contractOpaqueRegistry`, `assumptions` equals
`[contractNamedAssumption]` and the named assumption remains visible in the
boundary. Composing the legacy body with `(contract := some
contractBodySequential)` yields `contractLegacyComposedSupplied`, whose
`contract` field and `composed_contract?` equal `some contractBodySequential`,
`composed_contract_post?` equals `some contractBodySequential.post` and
`composed_contract_footprint?` equals `some
contractBodySequential.footprint`. Composing the registry-aware helper with
`composeExternalWith` and omitting the contract yields
`contractRegistryComposedDefault` with `none` contract and metadata accessors
and unchanged `composedWith_single_thread`, `inputs`, `registry`, `boundary`
and `assumptions`; supplying `(contract := some contractHelperSequential)`
yields `contractRegistryComposedSupplied` retaining the contract, its
postcondition and its footprint through the `With` accessors. Existing
positional calls and existing accessors in `Fixture.lean` and
`OpaqueFixture.lean` stay unchanged.

**Rows.** `RetentionRun.lean` prints `PASS e7-legacy-retention`,
`PASS e7-registry-retention`, `PASS e7-default-compatibility` and
`3 passed, 0 failed`; a row failure prints `FAIL e7-...: <detail>` on stderr
and exits 1; usage sets exit 2. `check.sh` default mode scans
`RetentionRun.lean` for `sorry` (not for forbidden IO tokens, like `Run.lean`
and `ContractRun.lean`), runs it after staging `ContractFixture.olean` and
requires all three rows and `3 passed, 0 failed`, with a row failure setting
exit status 1. Its import scan requires the exact single `import Sealean.External`
in `ContractFixture.lean`, and its sorry and forbidden-token scans cover the
fixture. The existing E1-E6 rows, `13 passed, 0 failed`, the E3 check and
`--docs` behavior remain unchanged.

**Focused command** (from the repository root):

```sh
nix develop "path:$PWD" -c lake env lean -R tests/external tests/external/ContractFixture.lean
```

and the full external contract check:

```sh
nix develop "path:$PWD" -c bash tests/external/check.sh
```

**Mock shape.** Pure Lean `ExternalInputs`, `LayoutRegistry`, `OpaquePrimitive`,
`ExternRegistry` and `NamedAssumption` values, the explicit
`contractOpaqueAdd_realized` realization witness, pure `SequentialContract`
values with Lean `pre`/`post` propositions, and the frozen local C fixture
bytes read by `include_str`; no executed opaque implementation, no external
system, model, network, clock or runtime. `ContractFixture.lean` performs no
IO; row printing in `RetentionRun.lean`, environment inspection in
`DeclarationCheck.lean` and `#print axioms` reporting in `AxiomCheck.lean` are
harness-only; no `native_decide`, no `sorry`.
