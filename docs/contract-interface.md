# The stable external contract interface

`Sealean.External` is the stable downstream contract interface for external
proof layers. A downstream Lean library supplies explicit layout and prelude
inputs, declares opaque primitive contracts, imports a small admitted body,
and consumes and composes the body's sequential single-thread theorem with
named assumptions and trust-boundary metadata, without editing SeaLean source.

The facade is `Sealean/External.lean`; the implementation is split across
`Sealean/External/Inputs.lean`, `Sealean/External/Contract.lean` and
`Sealean/External/Compose.lean`, all in namespace `Sealean.External`. It reuses
the existing source typing, pinned-slice, candidate-importer, extern-contract
and theorem surfaces unchanged. It adds no new semantics, no Lake dependency
and no compiler or C-source correspondence claim. The overview in `README.md`
links to this page, and `tests/external/check.sh` verifies the documented
surface.

## 1. Stable surface

Only the declarations listed here are stable. Internal helpers (such as
`lookup_mem` and `mem_filterMap_of` in `Sealean/External/Compose.lean` and
`Sealean/External/Contract.lean`) are implementation details.

`Sealean.External.Inputs` (re-exported through `Sealean.External`):

- `ExternalInputs` with fields `layout : LayoutRegistry`, `prelude : String`,
  `types : List SliceType` and `macros : List SliceMacro`;
- `ExternalInputs.toSliceInputs : ExternalInputs → SliceInputs`.

`Sealean.External.Contract` (re-exported through `Sealean.External`):

- `OpaquePrimitive`, `declareOpaque`, `addOpaque`;
- `TrustBoundary`, `trustBoundary`;
- `NamedAssumption`, with `NamedAssumption.trust_label`,
  `NamedAssumption.assumption_id?` and `NamedAssumption.post`;
- the trust-boundary and declaration theorems `declareOpaque_shape`,
  `addOpaque_assumptions`, `addOpaque_lookup`, `trustBoundary_assumptions`,
  `trustBoundary_opaque_mem`, `trustBoundary_modeled_mem`,
  `modeled_entry_no_assumption` and `opaque_entry_no_transition`.

`Sealean.External.Compose` (re-exported through `Sealean.External`):

- `SingleThreadTheorem`, `ComposedResult`, `composeExternal`;
- the accessors `composed_single_thread`, `composed_assumption_visible`,
  `composed_assumption_post`, `composed_modeled_no_assumption` and
  `composed_opaque_no_transition`.

The reused component types named on these declarations are imported from
`Sealean.C.Source`: `SliceInputs`, `LayoutRegistry`, `shippedRegistry`,
`LayoutRegistry.extend`, `ExternContract`, `ExternEntry`, `ExternRegistry`,
`ExternContract.Realized`, `AssumptionId` and `TrustLabel`. `SourceResult`,
`CReturns` and `AllMaximalSourceRunsReturn` are defined in the JSON-free
`Sealean.C.Source.SourceRun` module, which `Sealean.External.Compose` imports
directly and which `Sealean.C.Source.Theorem` imports so the names remain
reachable through `Theorem`. `checkProgramWith` is the layout-registry program
checker, and `checkProgramWithExtern` is the registry-aware checker.

## 2. Supplying layouts and prelude

`ExternalInputs` carries exactly the caller's explicit inputs:

```lean
structure ExternalInputs where
  layout : LayoutRegistry
  prelude : String := ""
  types : List SliceType := []
  macros : List SliceMacro := []
```

`ExternalInputs.toSliceInputs` converts them unchanged to
`Sealean.C.Source.SliceInputs` for `readPinnedSlice` and the
`pinnedSliceProgram` command. No layout derivation, preprocessing or macro
expansion is performed by the interface: the supplied `layout` is passed
verbatim to the pinned-slice reader and `translateUnitWith`, and the prelude,
typedef entries and single-line macros are the reader's existing explicit
inputs. A struct layout absent from the supplied registry is refused, as
documented in `docs/pinned-slice.md`.

`LayoutRegistry` is the plain value type
`String → Option (Nat × Nat × List Field)`. A caller passes `shippedRegistry`
directly or layers additional layouts with
`LayoutRegistry.extend shippedRegistry extra`; the added entries take
precedence. The supplied registry is also the layout argument to
`checkProgramWith`.

Importing a small admitted body uses one of the two existing entry points:

- `pinnedSliceProgram <Name>` with the canonical explicit arguments `entry`,
  `sig`, `prelude`, `types`, `macros`, `layout`, `mutation` and `src`, or
  `readPinnedSlice` with a `PinnedSliceRequest` carrying a `SliceInputs` and a
  mandatory mutation control. A successful read returns
  `PinnedSliceResult { program, mutant }` only when both emitted programs pass
  the checker under the supplied layout and differ. The command emits `<Name>`,
  `<Name>_check`, `<Name>_typed`, `<Name>_mutant`, `<Name>_mutant_check`,
  `<Name>_mutant_typed` and `<Name>_mutation` in the current namespace.
- `importCandidate L entry sig src` (and the `candidateProgram` command) remains
  the no-mutation importer: it parses and translates one body under the
  supplied layout, requires the entry and signature, and returns
  `Except CandidateError Program`. Use it when no mutation control is required;
  use `readPinnedSlice` or `pinnedSliceProgram` when the body's source-pinned
  mutation control is part of the import.

Both entry points retain their existing refusal behavior and trusted frontend
components; the interface adds no new parser, translator or layout system.

## 3. Declaring an opaque primitive

An `OpaquePrimitive` is a caller-supplied typed-call contract with an explicit
assumption id:

```lean
structure OpaquePrimitive where
  name : String
  params : List LibParam
  result : STy
  pre : List Val → Mem → Bool
  post : List Val → Mem → Val → Mem → Prop
  effect : ExternEffect
  assumptionId : AssumptionId
```

`declareOpaque` lowers it to an ordinary opaque `ExternEntry` through the
existing `mkOpaque` constructor. The resulting entry has:

- `assumptionId? = some primitive.assumptionId`;
- `exec? = none` (no executable transition);
- `toKernel = none` (no verified kernel);
- a `TrustLabel` of `.assumed primitive.assumptionId`.

These facts are stated by `declareOpaque_shape`. An opaque contract is usable
only under its explicit `ExternContract.Realized` hypothesis:
`ExternContract.Realized c` is
`∀ args m, c.pre args m = true → ∃ v m', c.post args m v m'`. SeaLean does
not prove or execute the primitive.

`addOpaque base primitive` layers the declaration over a base registry:

```lean
def addOpaque (base : ExternRegistry) (primitive : OpaquePrimitive) :
    ExternRegistry :=
  base.extend [declareOpaque primitive]
```

It uses `ExternRegistry.extend`, whose added entries take precedence over the
base registry for lookup. `addOpaque_assumptions` states that the added
`(name, assumptionId)` pair appears ahead of the base registry's assumptions,
and `addOpaque_lookup` states that lookup of the primitive's name returns the
declared opaque entry. The base registry can be empty, a caller-built
registry, or `Sealean.C.Source.defaultExternRegistry`, whose shipped
`malloc`/`calloc`/`free`/`realloc`/`memcpy` entries are all modeled and carry
no assumptions.

## 4. Importing a body and composing the single-thread theorem

`SingleThreadTheorem` is the stable consumed statement at a named entry over
the sequential source semantics:

```lean
def SingleThreadTheorem (p : Program) (entry : String)
    (Admits : List Val → Mem → Prop) : Prop :=
  ∀ args m, Admits args m →
    ∃ r : SourceResult,
      CReturns p entry args m r ∧ AllMaximalSourceRunsReturn p entry args m r
```

`CReturns p entry args m r` states that some run of the named entry returns
`r`; `AllMaximalSourceRunsReturn p entry args m r` states existence, terminal
uniqueness, fault freedom and non-divergence for that result. The theorem has
no additional premise or conclusion: it is over the single-threaded source
model only. SeaLean does not prove this theorem for an imported body; the
external proof layer supplies it.

`composeExternal` packages a caller-supplied theorem with the explicit inputs,
an effective registry and a list of `NamedAssumption` values:

```lean
def composeExternal (p : Program) (entry : String)
    (Admits : List Val → Mem → Prop)
    (thm : SingleThreadTheorem p entry Admits)
    (inputs : ExternalInputs)
    (registry : ExternRegistry)
    (assumptions : List NamedAssumption)
    (evidence : ∀ a, a ∈ assumptions →
      a.contract.name = a.name ∧
        registry.lookup a.name = some (.opaque a.contract a.id a.trust)) :
    ComposedResult p entry Admits
```

The evidence requires each named assumption to name an opaque registry entry
whose contract, id and trust label agree with the assumption.

A `NamedAssumption` carries `name : String`, `id : AssumptionId`,
`contract : ExternContract`, `realized : contract.Realized` and
`trust : contract.trust = .assumed id`. Its lemmas are
`NamedAssumption.trust_label` (the contract's trust label is `.assumed id`),
`NamedAssumption.assumption_id?` (the contract exposes `some id`) and
`NamedAssumption.post` (a precondition-satisfying call yields the contract's
postcondition through `opaque_call_under_assumption` and the explicit
realization witness).

`ComposedResult p entry Admits` has fields:

- `single_thread : SingleThreadTheorem p entry Admits`;
- `inputs : ExternalInputs`;
- `registry : ExternRegistry`;
- `boundary : TrustBoundary`;
- `boundary_eq : boundary = trustBoundary registry`;
- `assumptions : List NamedAssumption`;
- `assumption_visible : ∀ a, a ∈ assumptions → (a.name, a.id) ∈ boundary.assumptions`.

The accessors expose these fields without changing them:
`composed_single_thread` returns the supplied theorem;
`composed_assumption_visible` places every carried assumption in the result's
trust-boundary assumptions; `composed_assumption_post` yields the
postcondition witness for a precondition-satisfying call of a carried
assumption; `composed_modeled_no_assumption` states that modeled entries in
the result's registry carry no assumption id; and
`composed_opaque_no_transition` states that opaque entries have no executable
transition and no verified kernel.

## 5. Trust boundary and assumptions

`TrustBoundary` records the observable distinction between modeled and opaque
entries:

```lean
structure TrustBoundary where
  modeled : List String
  assumptions : List (String × AssumptionId)
```

`trustBoundary registry` derives `modeled` from the registry entries whose
`contract.trust` is `.modeled` and sets `assumptions` to
`ExternRegistry.assumptions registry`, the list of `(name, id)` pairs for the
opaque entries. The supporting theorems are:

- `trustBoundary_assumptions`: the boundary's assumptions equal the registry's
  opaque assumptions;
- `trustBoundary_opaque_mem`: every opaque registry entry contributes its
  `(name, id)` pair to `boundary.assumptions` and has `exec? = none` and
  `toKernel = none`;
- `trustBoundary_modeled_mem`: every modeled registry entry contributes its
  name to `boundary.modeled` and has `assumptionId? = none`;
- `modeled_entry_no_assumption` and `opaque_entry_no_transition`: the
  entry-level distinction for modeled and opaque entries.

Modeled entries are transitions SeaLean models and proves. Opaque entries are
assumptions: they carry a visible `AssumptionId` and `TrustLabel` but no
transition and no kernel. `TrustLabel` is `.modeled` or
`.assumed (id : AssumptionId)`. The interface records assumptions in the
trust boundary and in the composed result; it never discharges an assumption.
Every carried `NamedAssumption` remains visible with its name, id, contract
and explicit `Realized` hypothesis.

The shipped `defaultExternRegistry` is unchanged and stays modeled; layering
`addOpaque defaultExternRegistry primitive` yields the shipped modeled entries
plus the caller's opaque assumption.

## 6. Non-claims and limits

- The semantics are the sequential, single-threaded `SState`/`Mem` source
  semantics only. `SingleThreadTheorem` has no concurrency premise and no
  concurrency conclusion, and this interface adds no thread, weak-memory,
  atomic, `volatile` or runtime semantics or dependency.
- Opaque primitive contracts remain assumptions: `ExternContract.Realized` is
  an explicit caller hypothesis, the primitive is neither proved nor executed
  by SeaLean, and the trust-boundary metadata records the assumption without
  discharging it. Modeled entries remain the only entries with a proved
  transition.
- No compiler, lowering, LLVM, ABI, machine-code or C-source correspondence is
  claimed; the admitted-C frontend remains trusted and unchanged.
- No C-text route is provided for downstream opaque names: the frontend still
  resolves calls through its existing `libSig`, while downstream opaque
  primitives are Lean-level registry entries and terms (checked through
  `checkProgramWithExtern` where applicable).
- No automatic proof of an imported body's `SingleThreadTheorem` is claimed;
  the external proof layer supplies the theorem and `composeExternal` packages
  it.
- Layouts, prelude, typedef entries and macros are explicit inputs only: the
  interface performs no layout derivation and no hidden preprocessing or macro
  expansion beyond the existing pinned-slice reader's explicit table.
- Raw `Sealean.C.Frontend.Translate.translateUnitWith` remains an
  implementation parameterization; `Sealean.External` is the documented stable
  interface, and no new Lake dependency is added.

## 7. Checking

From the repository root through the flake, the external check is:

```sh
nix develop "path:$PWD" -c bash tests/external/check.sh
```

It builds `Sealean.External`, runs the same-detector scan controls, scans the
library and fixture Lean sources for `sorry` and forbidden runtime/thread
tokens and imports, verifies that `lakefile.toml` adds no dependency, stages
`tests/external/Fixture.lean`, elaborates the fixture importing only
`Sealean.External`, runs the declaration-contract check and the E1/E2 behavior
rows, and runs the axiom census over the new and fixture theorems. Every axiom
report must name only `propext`, `Classical.choice` and `Quot.sound`, with no
`sorryAx`. The check scope is targeted to `Sealean.External` and the external
fixture; it does not run a full `lake build` or the full repository axiom gate.

The documentation check is:

```sh
nix develop "path:$PWD" -c bash tests/external/check.sh --docs
```

It requires `README.md` and `docs/contract-interface.md` to contain their
recorded tokens, matches the recorded clauses exactly after whitespace
normalization (and the recorded markdown links in `README.md`), applies a
deletion control to the first token of each page, and exercises
token-preserving near-miss controls that must be rejected by the clause check.
