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
and theorem surfaces, and adds an additive registry-aware C-text import route
and registry-aware run, theorem and composition surface over the existing
sequential single-threaded model. Legacy entry points remain behaviorally
unchanged. It adds no concurrency, weak-memory or runtime semantics, no Lake
dependency and no compiler or C-source correspondence claim. The overview in
`README.md` links to this page, and `tests/external/check.sh` verifies the
documented surface.

## 1. Stable surface

Only the declarations listed here are stable. Internal helpers (such as
`lookup_mem` and `mem_filterMap_of` in `Sealean/External/Compose.lean` and
`Sealean/External/Contract.lean`) are implementation details.

`Sealean.External.Inputs` (re-exported through `Sealean.External`):

- `ExternalInputs` with fields `layout : LayoutRegistry`, `prelude : String`,
  `types : List SliceType` and `macros : List SliceMacro`;
- `ExternalInputs.toSliceInputs : ExternalInputs → SliceInputs`;
- `readExternalPinnedSlice (registry : ExternRegistry)
  (req : PinnedSliceRequest) : Except SliceError PinnedSliceResult`, wrapping
  `Sealean.C.Source.readPinnedSliceWithExtern`;
- `importExternalCandidate (registry : ExternRegistry) (layout : LayoutRegistry)
  (entry : String) (sig : List STy × STy) (src : String)
  : Except CandidateError Program`, wrapping
  `Sealean.C.Source.importCandidateWithExtern`.

`Sealean.External.Contract` (re-exported through `Sealean.External`):

- `OpaquePrimitive`, `declareOpaque`, `addOpaque`;
- `NonReturningPrimitive`, `declareNonReturning`, `addNonReturning`;
- `PartialPrimitive`, `declarePartial`, `addPartial`;
- `TrustBoundary`, `trustBoundary`;
- `NamedAssumption`, with `NamedAssumption.trust_label`,
  `NamedAssumption.assumption_id?` and `NamedAssumption.post`;
- `PartialNamedAssumption`, with `PartialNamedAssumption.trust_label`,
  `PartialNamedAssumption.assumption_id?` and `PartialNamedAssumption.outcome`;
- the trust-boundary and declaration theorems `declareOpaque_shape`,
  `addOpaque_assumptions`, `addOpaque_lookup`, `trustBoundary_assumptions`,
  `trustBoundary_opaque_mem`, `trustBoundary_modeled_mem`,
  `trustBoundary_modeledPartial_mem`, `modeled_entry_no_assumption`,
  `opaque_entry_no_transition`, `declareNonReturning_shape`,
  `declareNonReturning_nonReturning`, `declareNonReturning_not_realized`,
  `declareNonReturning_trustBoundary_mem`, `addNonReturning_assumptions`,
  `declarePartial_shape`, `declarePartial_partialRealized`,
  `declarePartial_trustBoundary_mem` and `addPartial_assumptions`.

`Sealean.External.Compose` (re-exported through `Sealean.External`):

- `SingleThreadTheorem`, `ComposedResult`, `composeExternal`;
- the accessors `composed_single_thread`, `composed_assumption_visible`,
  `composed_assumption_post`, `composed_modeled_no_assumption` and
  `composed_opaque_no_transition`;
- `SingleThreadTheoremWith`, `ComposedResultWith`, `composeExternalWith`;
- the registry-aware accessors `composedWith_single_thread`,
  `composedWith_assumption_visible`, `composedWith_assumption_post`,
  `composedWith_modeled_no_assumption`,
  `composedWith_opaque_no_transition` and
  `composedWith_boundary_assumptions`;
- `SequentialContract`, `SequentialContract.Satisfies`,
  `SequentialContract.SatisfiesWith`,
  `SequentialContract.toSingleThreadTheorem` and
  `SequentialContract.toSingleThreadTheoremWith`;
- `PartialSequentialContract`, `PartialSequentialContract.Satisfies`,
  `PartialSequentialContract.SatisfiesWith`,
  `PartialSequentialContract.toPartialSingleThreadTheorem` and
  `PartialSequentialContract.toPartialSingleThreadTheoremWith`;
- `PartialSingleThreadTheorem`, `PartialSingleThreadTheoremWith`,
  `PartialComposedResultWith` and `composeExternalPartialWith`, with
  `composedPartialWith_single_thread`,
  `composedPartialWith_assumption_visible`,
  `composedPartialWith_assumption_outcome` and
  `composedPartialWith_boundary_assumptions`;
- the optional contract-metadata accessors `composed_contract?`,
  `composed_contract_post?`, `composed_contract_footprint?`,
  `composedWith_contract?`, `composedWith_contract_post?` and
  `composedWith_contract_footprint?`.

The additive registry-aware C-text route is exposed through the following
public declarations (commands and APIs in `Sealean.C.Source`, reachable from
`Sealean.External` through its pinned-slice and candidate imports):

- `Sealean.C.Frontend.Translate.translateUnitWithExtern
  (L : LayoutRegistry) (R : ExternRegistry) (tu : translation_unit)
  : Except TranslateError Program`;
- `Sealean.C.Source.readPinnedSliceWithExtern` and the
  `pinnedSliceProgramWithExtern` command (nine required explicit inputs:
  `entry`, `sig`, `prelude`, `types`, `macros`, `layout`, `extern`, `mutation`
  and `src`);
- `Sealean.C.Source.importCandidateWithExtern` and the
  `candidateProgramWithExtern` command (required explicit inputs `entry`, `sig`,
  `layout`, `extern` and `src`);
- the `Sealean.External` wrappers `readExternalPinnedSlice` and
  `importExternalCandidate`.

The registry-aware sequential run vocabulary is defined in
`Sealean.C.Source.SourceRun` (re-exported through `Sealean.C.Source`):
`CallStepAdmissible`, `SStepAssumed`, `SRunWith`, `SHaltsToWith`,
`SDivergesWith`, `CReturnsWith` and `AllMaximalSourceRunsReturnWith`, with the
supporting lemmas `ssStepAssumed_of_step`, `ssStepAssumed_admissible`,
`ssStepAssumed_iff_sStepWith_of_not_externCall`,
`callStepAdmissible_opaque_iff`, `callStepAdmissible_opaque_witness`,
`no_fault_ssStepAssumed_of_opaque_witness`,
`ssStepAssumed_of_externOpaque`, `ssStepAssumed_of_externModeledPartial`,
`NonReturningCall`, `SReachesNonReturningWith`, `AbortsWith` and
`no_ssStepAssumed_of_nonReturningCall`.

The JSON-free source-run and determinism vocabulary in
`Sealean.C.Source.SourceRun` is reachable through `Sealean.External`
without importing the internal Compose module, with unchanged names and
statements for `sResumeFun`, `sResumeRetFun`, `SResume_iff_sResumeFun`,
`SResumeRet_iff_sResumeRetFun`, `sStepFun`, `SStep_iff_sStepFun`,
`sStepFun_none_iff`, `SStep_deterministic`, `sRunFun`,
`SRunN_iff_sRunFun`, `SRunN_deterministic`, `sRunFun_none_succ`,
`sRunFun_terminal_succ`, `sRunFun_terminal_no_later`,
`SHaltsTo_deterministic`, `SDiverges_not_halts`, `spinFunc`, `spinProg`,
`spin_diverges` and `spin_not_halts`, and new source-fault predicates
`CFaults` and `CFaultsWith`. `sStepFun` and `sRunFun` are the computable
step and runner functions agreeing with `SStep` and `SRunN`; `CFaults p
entry args m fl` states that some run of the entry halts with fault `fl`,
and `CFaultsWith R p entry args m fl` is the registry-aware analogue over
`SHaltsToWith`.

The reused component types named on these declarations are imported from
`Sealean.C.Source`: `SliceInputs`, `LayoutRegistry`, `shippedRegistry`,
`LayoutRegistry.extend`, `ExternContract`, `ExternEntry`, `ExternRegistry`,
`ExternContract.Realized`, `ExternContract.PartialRealized`,
`ExternContract.NonReturning`, `ExternRun`, `AssumptionId` and `TrustLabel`.
`ExternContract` carries the defaulted `aborts : List Val → Mem → Prop` field
(no aborting input by default), and `ExternEntry` has the additional
`.modeledPartial` constructor described in section 3. `SourceResult`,
`CReturns` and `AllMaximalSourceRunsReturn` are defined in the JSON-free
`Sealean.C.Source.SourceRun` module, which `Sealean.External.Compose` imports
directly and which `Sealean.C.Source.Theorem` imports so the names remain
reachable through `Theorem`. `checkProgramWith` is the layout-registry program
checker, and `checkProgramWithExtern` is the registry-aware checker;
`inferProgramWithExtern` and `checkProgramWithExtern` are the registry-aware
inference and checking entry points used by `translateUnitWithExtern`, and
`ProgramTypingWithExtern` is the registry-aware typing judgment with
soundness theorem `checkProgramWithExtern_sound`.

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
components; the interface adds no new parser, layout system or compiler.

Source-pinned and candidate C helpers calling declared opaque primitive names
translate through the registry-aware C-text route (`translateUnitWithExtern`,
`pinnedSliceProgramWithExtern`/`readPinnedSliceWithExtern`,
`candidateProgramWithExtern`/`importCandidateWithExtern`, exposed downstream as
`readExternalPinnedSlice` and `importExternalCandidate`) with no manually
constructed `.externCall` AST. With a supplied `ExternRegistry`, a call to a
name in `libSig` or the registry lowers to `.externCall` (defined-function calls
remain `.call`), the unit is inferred and checked by `inferProgramWithExtern`
and `checkProgramWithExtern`, and the caller writes no manual `Program` or
`.externCall` AST. A scalar-returning registry-only call in a condition is
hoisted through `resolveTypedCall R`; resolution failure is a `typeError` with
construct `"resolveTypedCall"` at the call position. Inference failure maps to
`typeError` construct `"inferProgram"`, and a checker failure to `malformedUnit`
construct `"checkProgram"` with detail `"inferred program does not pass
checkProgramWithExtern"`; only the existing `TranslateErrorKind` values are
used. The registry-aware commands emit `<Name>_check :
checkProgramWithExtern <layout> <extern> <Name> = .ok ()` and `<Name>_typed :
ProgramTypingWithExtern <layout> <extern> <Name>` (plus mutant counterparts and
`<Name>_mutation` for the pinned command), kernel-checked by reduction to
`.ok ()` without `native_decide`. `docs/pinned-slice.md` and
`docs/candidate-importer.md` document the exact command inputs and refusal
texts.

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

### Non-returning and partial primitives

`ExternContract` carries a defaulted non-returning predicate
`aborts : List Val → Mem → Prop := fun _ _ => False`; the default declares no
aborting input, so every existing contract literal and the unchanged
`ExternContract.Realized` statement keep their meaning. `ExternRun` is the
modeled transition outcome:

```lean
inductive ExternRun where
  | returns (m : Mem) (v : Val)
  | aborts
```

`ExternContract.PartialRealized c` states that every precondition-satisfying
call either satisfies `¬ c.aborts args m` with a returning post witness, or
satisfies `c.aborts args m` with no returning post witness;
`ExternContract.NonReturning c` states that every precondition-satisfying call
has `c.aborts args m` and no returning post witness. The supporting theorems
are `not_realized_of_post_false` (an always-false `post` admits no `Realized`
witness on a satisfiable precondition), `nonReturning_not_realized`
(a `NonReturning` contract is not `Realized` on a satisfiable precondition) and
`partialRealized_of_nonReturning` (every `NonReturning` contract is
`PartialRealized`).

Two separate declaration structures extend the surface without widening
`OpaquePrimitive`:

```lean
structure NonReturningPrimitive where
  name : String
  params : List LibParam
  result : STy
  pre : List Val → Mem → Bool
  effect : ExternEffect
  assumptionId : AssumptionId

structure PartialPrimitive where
  name : String
  params : List LibParam
  result : STy
  pre : List Val → Mem → Bool
  post : List Val → Mem → Val → Mem → Prop
  aborts : List Val → Mem → Prop
  effect : ExternEffect
  assumptionId : AssumptionId
```

`declareNonReturning` lowers a `NonReturningPrimitive` to an opaque entry
through `mkNonReturningOpaque`, with `post := fun _ _ _ _ => False` and
`aborts := fun args m => pre args m = true`; `declarePartial` lowers a
`PartialPrimitive` through `mkPartialOpaque` from the caller's explicit
exclusive returning-or-abort partition proof. Both produce entries with
`exec? = none`, `toKernel = none` and `assumptionId? = some assumptionId`
(`declareNonReturning_shape`, `declarePartial_shape`). Their trust-boundary
facts are `declareNonReturning_nonReturning`,
`declareNonReturning_not_realized`, `declareNonReturning_trustBoundary_mem`,
`declarePartial_partialRealized` and `declarePartial_trustBoundary_mem`; the
added `(name, assumptionId)` pair precedes the base registry's assumptions in
`addNonReturning`/`addPartial` (`addNonReturning_assumptions`,
`addPartial_assumptions`).

Modeled side: `ExternEntry.modeledPartial` carries a contract with trust label
`.modeled`, a transition `exec : List Val → Mem → Except Fault ExternRun`, and
a `sound` proof partitioning every precondition-satisfying call into
`exec args m = .ok .aborts` with `c.aborts args m` and no returning post
witness, or a returning post witness with `¬ c.aborts args m`. The constructors
`mkPartialModeled` and `mkNonReturningModeled` build it from a caller-supplied
transition and soundness proof. `modeledPartial_shape` states that a
modeled-partial entry has `exec? = none`, `assumptionId? = none` and
`toKernel = none`, and `modeledPartial_partialRealized` derives the contract's
`PartialRealized` predicate from its soundness premise; neither changes the
existing `mkOpaque`/`mkModeled` constructors or returning `Realized` API.
`externExecWith` maps a modeled-partial entry's `.ok (.returns m' v)` to
`.ok (m', v)` and its `.ok .aborts` to `.error .undefinedValue`;
`externExecWith_modeledPartial_post` proves that a successful
precondition-satisfying modeled-partial call is not a declared abort and
satisfies the postcondition.
`ExternEntry.modeledPartial` is a modeled entry: its name appears in
`(trustBoundary registry).modeled` and it contributes no assumption
(`trustBoundary_modeledPartial_mem`).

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
        registry.lookup a.name = some (.opaque a.contract a.id a.trust))
    (contract : Option SequentialContract := none) :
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
- `assumption_visible : ∀ a, a ∈ assumptions → (a.name, a.id) ∈ boundary.assumptions`;
- `contract : Option SequentialContract := none`.

The accessors expose these fields without changing them:
`composed_single_thread` returns the supplied theorem;
`composed_assumption_visible` places every carried assumption in the result's
trust-boundary assumptions; `composed_assumption_post` yields the
postcondition witness for a precondition-satisfying call of a carried
assumption; `composed_modeled_no_assumption` states that modeled entries in
the result's registry carry no assumption id; and
`composed_opaque_no_transition` states that opaque entries have no executable
transition and no verified kernel.

### Registry-aware theorem and composition

`SingleThreadTheoremWith` is the additive consumed statement over the
registry-aware sequential semantics:

```lean
def SingleThreadTheoremWith (R : ExternRegistry) (p : Program) (entry : String)
    (Admits : List Val → Mem → Prop) : Prop :=
  ∀ args m, Admits args m →
    ∃ r : SourceResult,
      CReturnsWith R p entry args m r ∧
        AllMaximalSourceRunsReturnWith R p entry args m r
```

`CallStepAdmissible R s o` restricts states whose statement is a resolved
`.externCall` with evaluated arguments. For an opaque entry, an outcome is
admissible when the contract does not declare the evaluated precondition-
satisfying arguments aborting (`¬ (c.pre vs s.mem = true ∧ c.aborts vs s.mem)`)
and either a bindable postcondition witness `(v, m')` with
`c.pre vs s.mem = true`, `c.post vs s.mem v m'`, a successful
`externBind s.env dest ret v = .ok env'` and the matching
`SResume env' m' ... o` exists, or when no such bindable witness exists; when
the contract does declare those arguments aborting, no outcome is admissible
at all. For a `.modeledPartial` entry, no outcome is admissible when the
contract declares the evaluated arguments aborting, and otherwise the state
imposes no restriction, so a returning modeled-partial transition steps
through the ordinary `SStepWith.externOk` path
(`ssStepAssumed_of_externModeledPartial`); every other state imposes no
restriction. `SStepAssumed R s o`
is `SStepWith R s o ∧ CallStepAdmissible R s o`. For an opaque call without a
declared abort, this excludes the always derivable opaque refusal fault only
when a concrete bindable witness step exists; failing-bind, no-witness,
precondition-false or absent-entry states keep their `SStepWith` steps and are
never made stuck. A call whose contract declares the evaluated precondition-
satisfying arguments aborting has no admissible outcome of any kind.
`NonReturningCall R s` records such a state for an opaque or modeled-partial
entry, `no_ssStepAssumed_of_nonReturningCall` proves `¬ SStepAssumed R s o`
for every outcome, `SReachesNonReturningWith R` inductively records an
admissible run ending at a `NonReturningCall`, and `AbortsWith R p entry args
m` states that some run of the named entry reaches it. The updated
`callStepAdmissible_opaque_iff`, `callStepAdmissible_opaque_witness` and
`ssStepAssumed_of_externOpaque` carry the declared-abort exclusion, with
`ssStepAssumed_of_externOpaque` taking an explicit `hlookup` and `hnoab`
premise. `SRunWith`,
`SHaltsToWith` and `SDivergesWith` mirror `SRunN`, `SHaltsTo` and `SDiverges`
over admissible steps. `CReturnsWith` and `AllMaximalSourceRunsReturnWith`
carry the same existence, terminal-uniqueness, fault-freedom and non-divergence
conjuncts as `CReturns` and `AllMaximalSourceRunsReturn`, over
`SHaltsToWith`/`SRunWith`/`SDivergesWith`; the relation itself claims no
determinism. `ssStepAssumed_of_step` projects to `SStepWith`,
`ssStepAssumed_of_externOpaque` constructs an admissible witness step, and the
public call-admissibility lemmas relate admissible outcomes to their bindable
witnesses.

`composeExternalWith` packages a caller-supplied `SingleThreadTheoremWith`,
explicit inputs, the effective registry and named assumptions:

```lean
def composeExternalWith (R : ExternRegistry) (p : Program) (entry : String)
    (Admits : List Val → Mem → Prop)
    (thm : SingleThreadTheoremWith R p entry Admits)
    (inputs : ExternalInputs)
    (assumptions : List NamedAssumption)
    (evidence : ∀ a, a ∈ assumptions →
      a.contract.name = a.name ∧
        R.lookup a.name = some (.opaque a.contract a.id a.trust))
    (contract : Option SequentialContract := none) :
    ComposedResultWith R p entry Admits
```

The evidence requires each named assumption to name an opaque entry in `R`
whose contract, id and trust label agree with the assumption.

`ComposedResultWith R p entry Admits` has fields:

- `single_thread : SingleThreadTheoremWith R p entry Admits`;
- `inputs : ExternalInputs`;
- `registry : ExternRegistry` with `registry_eq : registry = R`;
- `boundary : TrustBoundary` with `boundary_eq : boundary = trustBoundary R`;
- `assumptions : List NamedAssumption`;
- `assumption_registered : ∀ a, a ∈ assumptions → R.lookup a.name = some
  (.opaque a.contract a.id a.trust)`;
- `assumption_visible : ∀ a, a ∈ assumptions → (a.name, a.id) ∈
  boundary.assumptions`;
- `contract : Option SequentialContract := none`.

The `registry_eq`, `boundary_eq`, `assumption_registered` and
`assumption_visible` fields are type-level invariants of the public structure:
every public `ComposedResultWith R` construction binds `registry = R`,
`boundary = trustBoundary R`, and every carried assumption to a matching opaque
entry in `R`, so a structure literal cannot pair a theorem over `R` with a
different registry or boundary or with an assumption absent from `R`.
`composeExternalWith` fills `registry := R`, `registry_eq := rfl`, `boundary :=
trustBoundary R`, `boundary_eq := rfl`, `assumption_registered` from its
evidence, and `assumption_visible` through `trustBoundary_opaque_mem`.

The registry-aware accessors expose these fields without changing them:
`composedWith_single_thread` returns the supplied registry-aware theorem;
`composedWith_assumption_visible` places every carried assumption in the
result's trust-boundary assumptions; `composedWith_assumption_post` yields the
postcondition witness for a precondition-satisfying call of a carried
assumption; `composedWith_modeled_no_assumption` states that modeled entries
in the result's registry carry no assumption id;
`composedWith_opaque_no_transition` states that opaque entries have no
executable transition and no verified kernel; and
`composedWith_boundary_assumptions` states that
`r.boundary.assumptions = r.registry.assumptions`, proved through
`boundary_eq`, `registry_eq` and `trustBoundary_assumptions R`. The legacy
`SingleThreadTheorem`, `ComposedResult`, `composeExternal` and their accessors
remain usable for legacy #11/#14 consumers; the legacy theorem is over
`SStep`/`SHaltsTo` and does not consume registry-aware runs.

### Contract metadata on composed results

`ComposedResult` and `ComposedResultWith` carry an optional `contract :
Option SequentialContract := none` field, `composeExternal` and
`composeExternalWith` accept an optional trailing `(contract : Option
SequentialContract := none)` argument, and the accessors `composed_contract?`,
`composed_contract_post?`, `composed_contract_footprint?`,
`composedWith_contract?`, `composedWith_contract_post?` and
`composedWith_contract_footprint?` expose the supplied contract and its `post`
and `footprint` metadata; omitting the argument yields `none`, a supplied
contract retains its postcondition and footprint, and existing positional calls
and existing accessors remain unchanged.

### Sequential contracts and normalization

`SequentialContract` carries `pre : List Val → Mem → Prop`, `post : List Val →
Mem → Val → Mem → Prop`, `footprint : Sealean.Contracts.Footprint`, `faults :
List Fault` and `assumptions : List (String × AssumptionId)`: `faults` lists
the permitted fault outcomes with an empty list meaning fault-free, and every
assumption pair is required visible in `(trustBoundary R).assumptions`.

`SequentialContract.Satisfies` requires, for every precondition-satisfying
call, a returning run with `CReturns`, the contract postcondition, heap
agreement outside the footprint via `agreesOutside`, every `CFaults` outcome
among `c.faults`, and every contract assumption visible in
`(trustBoundary R).assumptions`; `SequentialContract.SatisfiesWith` is the
registry-aware analogue over `AllMaximalSourceRunsReturnWith` and `CFaultsWith`
with the same postcondition, footprint, fault and assumption clauses.

The exact signatures of the two normalization lemmas are:

```lean
theorem SequentialContract.toSingleThreadTheorem {c : SequentialContract}
    {R : ExternRegistry} {p : Program} {entry : String}
    (hs : c.Satisfies R p entry) (hf : c.faults = []) :
    SingleThreadTheorem p entry c.pre

theorem SequentialContract.toSingleThreadTheoremWith {c : SequentialContract}
    {R : ExternRegistry} {p : Program} {entry : String}
    (hs : c.SatisfiesWith R p entry) :
    SingleThreadTheoremWith R p entry c.pre
```

`SequentialContract.toSingleThreadTheorem` has signature `(hs : c.Satisfies R p
entry) (hf : c.faults = []) : SingleThreadTheorem p entry c.pre` and derives
the legacy theorem using `SHaltsTo_deterministic` and `SDiverges_not_halts` with
the empty fault list discharging fault freedom.

`SequentialContract.toSingleThreadTheoremWith` has signature `(hs : c.SatisfiesWith
R p entry) : SingleThreadTheoremWith R p entry c.pre`; the registry-aware
relation remains relational without a determinism claim, and its total
return/fault-uniqueness clause is carried by `AllMaximalSourceRunsReturnWith`.

### Partial theorem, contracts and composition

`PartialSingleThreadTheorem` and `PartialSingleThreadTheoremWith` state the
returning-or-non-returning shape: every admitted call either returns a
postcondition-satisfying result (`CReturns` for the legacy theorem,
`AllMaximalSourceRunsReturnWith` for the registry-aware theorem) or reaches a
declared non-returning call through `AbortsWith R p entry args m`. No returning
result is claimed for the aborting branch.

`PartialSequentialContract` carries `pre : List Val → Mem → Prop`, `post :
List Val → Mem → Val → Mem → Prop`, `footprint :
Sealean.Contracts.Footprint`, `faults : List Fault` and `assumptions : List
(String × AssumptionId)`. `PartialSequentialContract.Satisfies` requires, for
every precondition-satisfying call, either a returning run with `CReturns`, the
contract postcondition, heap agreement outside the footprint via
`agreesOutside`, every `CFaults` outcome among `c.faults`, and every contract
assumption visible in `(trustBoundary R).assumptions`, or `AbortsWith R p entry
args m` with every `CFaultsWith` outcome among `c.faults` and the same
assumption visibility. `PartialSequentialContract.SatisfiesWith` is the
registry-aware analogue whose returning branch uses
`AllMaximalSourceRunsReturnWith` and `CFaultsWith`, sharing the same post,
footprint, fault and assumption clauses. The normalization lemmas
`PartialSequentialContract.toPartialSingleThreadTheorem` and
`PartialSequentialContract.toPartialSingleThreadTheoremWith` have signatures
`(hs : c.Satisfies R p entry) : PartialSingleThreadTheorem R p entry c.pre
c.post` and `(hs : c.SatisfiesWith R p entry) : PartialSingleThreadTheoremWith
R p entry c.pre c.post`.

`PartialComposedResultWith R p entry Admits post` has fields `single_thread :
PartialSingleThreadTheoremWith R p entry Admits post`, `inputs :
ExternalInputs`, `registry : ExternRegistry` with `registry_eq : registry = R`,
`boundary : TrustBoundary` with `boundary_eq : boundary = trustBoundary R`,
`assumptions : List PartialNamedAssumption`, `assumption_registered`, and
`assumption_visible`, plus an optional `contract : Option
PartialSequentialContract := none`. The `registry_eq`, `boundary_eq`,
`assumption_registered` and `assumption_visible` invariants hold for every
public construction just as in `ComposedResultWith`; `composeExternalPartialWith`
fills them from its evidence, which requires each partial named assumption to
name an opaque entry in `R` whose contract, id and trust label agree with the
assumption. Its accessors are `composedPartialWith_single_thread`,
`composedPartialWith_assumption_visible`,
`composedPartialWith_assumption_outcome` (the carried assumption's exclusive
returning-or-abort outcome for a precondition-satisfying call) and
`composedPartialWith_boundary_assumptions` (`r.boundary.assumptions =
r.registry.assumptions`).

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
- `trustBoundary_modeledPartial_mem`: every modeled-partial registry entry
  contributes its name to `boundary.modeled`, has `assumptionId? = none`, and
  contributes no trust-boundary assumption;
- `modeled_entry_no_assumption` and `opaque_entry_no_transition`: the
  entry-level distinction for modeled and opaque entries.

Modeled entries, including `.modeledPartial` entries, are transitions SeaLean
models and proves. A modeled-partial entry has no transition in the returning
`exec?` shape (`exec? = none`), no verified returning kernel (`toKernel =
none`) and no assumption id (`assumptionId? = none`), as recorded by
`modeledPartial_shape`; its `ExternRun.aborts` branch maps to
`.error .undefinedValue` in `externExecWith`, while a declared-aborting call
state has no admissible step in `CallStepAdmissible`/`SStepAssumed`.
Opaque entries are
assumptions: they carry a visible `AssumptionId` and `TrustLabel` but no
transition and no kernel. Non-returning and partial opaque declarations lower
through `mkNonReturningOpaque`/`mkPartialOpaque` to opaque entries, so their
`(name, assumptionId)` pair is recorded in `ExternRegistry.assumptions` and
`trustBoundary.assumptions` while `exec? = none` and `toKernel = none`
(`declareNonReturning_trustBoundary_mem`, `declarePartial_trustBoundary_mem`);
layering them with `addNonReturning`/`addPartial` places the pair ahead of the
base assumptions (`addNonReturning_assumptions`, `addPartial_assumptions`).
`TrustLabel` is `.modeled` or
`.assumed (id : AssumptionId)`. The interface records assumptions in the
trust boundary and in the composed result; it never discharges an assumption.
Every carried `NamedAssumption` remains visible with its name, id, contract
and explicit `Realized` hypothesis. A `PartialNamedAssumption` carries `name :
String`, `id : AssumptionId`, `contract : ExternContract`, `partialRealized :
contract.PartialRealized` and `trust : contract.trust = .assumed id`; its
lemmas are `PartialNamedAssumption.trust_label`,
`PartialNamedAssumption.assumption_id?` and `PartialNamedAssumption.outcome`
(the precondition-satisfying call's exclusive returning-or-abort outcome). It
remains visible in the composed boundary with its explicit `PartialRealized`
hypothesis, and `OpaquePrimitive`, `NamedAssumption` and their `Realized`
hypotheses are unchanged.

For the registry-aware `ComposedResultWith`, the stored registry and boundary
are tied to the type parameter `R` by `registry_eq` and
`boundary_eq : boundary = trustBoundary R`, each carried assumption is proven
to resolve to a matching opaque entry in `R` by `assumption_registered`, and
`assumption_visible` proves every carried assumption appears in
`boundary.assumptions`; `composedWith_boundary_assumptions` proves
`r.boundary.assumptions = r.registry.assumptions`.

The shipped `defaultExternRegistry` is unchanged and stays modeled; layering
`addOpaque defaultExternRegistry primitive` yields the shipped modeled entries
plus the caller's opaque assumption.

## 6. Non-claims and limits

- The semantics are the sequential, single-threaded `SState`/`Mem` source
  semantics only. `SingleThreadTheorem` has no concurrency premise and no
  concurrency conclusion, and this interface adds no thread, weak-memory,
  atomic, `volatile` or runtime semantics or dependency. `SingleThreadTheoremWith`,
  `CReturnsWith` and `AllMaximalSourceRunsReturnWith` are over the same
  single-threaded source states and add no concurrency premise or conclusion.
- Opaque primitive contracts remain assumptions: `ExternContract.Realized` is
  an explicit caller hypothesis, the primitive is neither proved nor executed
  by SeaLean, and the trust-boundary metadata records the assumption without
  discharging it. Modeled entries, including `.modeledPartial` entries, remain
  the only entries with a proved transition. The existing returning
  `ExternContract.Realized` statement, `OpaquePrimitive`, `NamedAssumption`,
  `mkOpaque`, `mkModeled` and `defaultExternRegistry` are preserved unchanged.
- Non-returning and partial opaque contracts remain assumptions with explicit
  evidence: `NonReturning` and `PartialRealized` are predicates on the
  contract established by the caller's partition proof and exposed through
  `PartialNamedAssumption.partialRealized`; a non-returning contract has no
  returning realization on a satisfiable precondition, and an aborting input
  has no returning post witness. No returning witness is claimed or required
  for an aborting input, and SeaLean proves or executes neither an opaque
  non-returning nor an opaque partial primitive.
- No runtime, OS, signal, exception, longjmp or abort semantics is added.
  `ExternContract.aborts` and `ExternRun.aborts` are contract-level vocabulary
  recording a declared non-returning outcome; `Fault` and `SOutcome` are not
  extended, the sequential single-threaded source model is unchanged, and no
  concurrency, weak-memory, compiler, lowering, ABI, machine-code or
  C-source correspondence claim is added.
- No compiler, lowering, LLVM, ABI, machine-code or C-source correspondence is
  claimed; the admitted-C frontend remains trusted and unchanged.
- The registry-aware C-text route (`translateUnitWithExtern` and the
  registry-aware pinned-slice and candidate commands) translates calls to
  declared opaque names to `.externCall` with no manually constructed
  `.externCall` AST nodes and no manual `Program` construction. Legacy
  `translateUnitWith`/`translateUnit` still resolve calls through `libSig`
  alone. The route adds no compiler, lowering, LLVM, ABI, machine-code or
  C-source correspondence claim.
- No automatic proof of an imported body's `SingleThreadTheorem` is claimed;
  the external proof layer supplies the theorem and `composeExternal` packages
  it. The registry-aware surface is the same: SeaLean does not prove
  `SingleThreadTheoremWith` for an imported body; the external proof layer
  supplies it and `composeExternalWith` packages it.
- Layouts, prelude, typedef entries and macros are explicit inputs only: the
  interface performs no layout derivation and no hidden preprocessing or macro
  expansion beyond the existing pinned-slice reader's explicit table.
- Raw `Sealean.C.Frontend.Translate.translateUnitWith` remains the legacy
  implementation parameterization, while `translateUnitWithExtern` is the
  registry-aware translation entry point used by the route commands;
  `Sealean.External` remains the documented downstream stable interface, and
  no new Lake dependency is added.
- The sequential contract records permitted faults and required assumptions as
  metadata only: it does not prove or discharge a fault clause beyond the
  stated `Satisfies`/`SatisfiesWith` predicates, and it makes no registry-aware
  determinism claim beyond the relational `AllMaximalSourceRunsReturnWith`
  clause.

## 7. Checking

From the repository root through the flake, the external check is:

```sh
nix develop "path:$PWD" -c bash tests/external/check.sh
```

It builds `Sealean.External`, runs the same-detector scan controls, scans the
library and fixture Lean sources for `sorry` and forbidden runtime/thread
tokens and imports, verifies that `lakefile.toml` adds no dependency, stages
and elaborates `tests/external/Fixture.lean` and
`tests/external/OpaqueFixture.lean` (each importing only `Sealean.External`),
runs the declaration-contract check and the 13 E1/E2/E4 behavior rows, runs
the axiom census over the new and fixture theorems, and summons
`tests/external/check-e3.sh` unchanged for the registry-aware C-text route
fixtures, declaration check, nine-theorem axiom census and three E3 behavior
rows. It also stages and elaborates `tests/external/SourceRunFixture.lean`
and `tests/external/ContractFixture.lean` (each importing only
`Sealean.External`), prints `e5-source-run-lemmas`, runs
`ContractRun.lean` and `RetentionRun.lean` for the E6 and E7 rows, and includes
the sequential-contract and fixture theorems in the axiom census. It also
stages and elaborates `tests/external/PartialFixture.lean` (importing only
`Sealean.External`), runs `PartialRun.lean` for the six E8 rows
(`e8-panic-declaration`, `e8-guard-unreachable`, `e8-partial-outcome`,
`e8-modeled-partial`, `e8-opaque-partial`, `e8-trust-boundary`) requiring
`6 passed, 0 failed`, checks `e8-no-manual-externcall-ast` for
`PartialFixture.lean`, and includes the partial and non-returning public and
fixture theorems in the axiom census. The external
checks include `tests/external/SourceRunFixture.lean` (`e5-source-run-lemmas`),
`ContractFixture.lean`/`ContractRun.lean` (`e6-contract-clauses`,
`e6-f1-legacy-normalization`, `e6-f2-registry-normalization`, `3 passed, 0
failed`), `RetentionRun.lean` (`e7-legacy-retention`, `e7-registry-retention`,
`e7-default-compatibility`, `3 passed, 0 failed`), the declaration and axiom
census over the contract theorems, and the unchanged E1-E4 `13 passed, 0
failed`, E5, E3 `3 passed, 0 failed`/`e3-check` and `--docs` rows. Together
with the six E8 partial/non-returning rows (`6 passed, 0 failed`). Every axiom
report must name only `propext`, `Classical.choice` and `Quot.sound`, with no
`sorryAx`. The check scope is targeted to `Sealean.External` and the external
fixtures; it does not run a full `lake build` or the full repository axiom
gate.

The documentation check is:

```sh
nix develop "path:$PWD" -c bash tests/external/check.sh --docs
```

It requires `README.md` and `docs/contract-interface.md` to contain their
recorded tokens, matches the recorded clauses exactly after whitespace
normalization (and the recorded markdown links in `README.md`), applies a
deletion control to the first token of each page, and exercises
token-preserving near-miss controls that must be rejected by the clause check:
the registry-aware C-text route clause on both pages and a sequential-contract
`SequentialContract.Satisfies` clause on `docs/contract-interface.md`.
