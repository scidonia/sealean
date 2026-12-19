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
No C-text route is provided for downstream opaque names
No automatic proof of an imported body's `SingleThreadTheorem` is claimed
```

The required clauses for `README.md` are:

```text
`Sealean.External` is the stable downstream contract interface for external proof layers.
through `ExternalInputs` (converted unchanged to `SliceInputs`), declares an opaque primitive with `OpaquePrimitive`, imports a small admitted body through the existing pinned-slice or candidate entry points, and consumes and composes the body's sequential `SingleThreadTheorem` with `NamedAssumption` values and `TrustBoundary` metadata through `composeExternal`.
Opaque primitives are Lean-level contracts carrying an explicit assumption id and an explicit `ExternContract.Realized` hypothesis; the interface records assumptions and never discharges them.
It adds no new semantics or dependency: the model remains single-threaded and sequential only, with no concurrency, thread, weak-memory, atomic or runtime semantics, and no compiler, lowering, ABI or C-source correspondence is claimed; downstream opaque names have no C-text route.
```

`README.md` must also contain the exact markdown links
`[docs/contract-interface.md](docs/contract-interface.md)` and
`[tests/external/check.sh](tests/external/check.sh)`.

The script also prints `PASS docs-controls` after exercising the same token and
clause helpers on a token-preserving near-miss for each page: all recorded
tokens remain present but a non-claim is inverted to its opposite. For
`docs/contract-interface.md` the inverted clause is the one asserting no
concurrency premise or conclusion and no thread, weak-memory, atomic or
runtime semantics; for `README.md` it is the clause asserting no new semantics
or dependency and no concurrency, thread, weak-memory, atomic or runtime
semantics. The token check must pass while the clause check rejects in both
cases; a near-miss that is not rejected fails the script.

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
