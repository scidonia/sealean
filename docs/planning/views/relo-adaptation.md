# Sequential ReLoC adaptation: specification token, refinement and lifting

This page records the sequential ReLoC fragment in
[`experiments/compare/Compare/Iris/SpecMachine.lean`](../../../experiments/compare/Compare/Iris/SpecMachine.lean)
and
[`experiments/compare/Compare/Iris/Rel.lean`](../../../experiments/compare/Compare/Iris/Rel.lean):
the specification machine, its linear right token and sealed reachability
chain, distinct left/right memory identity, the relational trace and framing
rules, the `Refines` judgment, generic lifting from unary functional
specifications, abstract-operation and client rules, unary totality and
adequacy, relational iteration progress, concrete W0/W1 instantiations and the
return-only negative controls. The two modules are an isolated layer over the
SeaLean C source semantics of `Sealean.C.Source`, the Iris language instance,
adequacy bridge, physical state interpretation and TWP rules recorded in
[the Iris language page](iris-language.md) and
[the W0 Iris page](w0-iris.md), the loop rule and W1 unary contracts recorded
in [the Iris loop rule and the W1 replacement](w1-iris.md), and the frozen
shared targets of [the shared statements page](statements.md).

They introduce no second executable language, state model, memory model or
operational semantics, import no `Compare.CTT` module, and change no imported
module or frozen statement. Every declaration described here is in namespace
`Compare.Iris`; names are unqualified in that namespace while module paths
remain `Compare.Iris.*`. The page records proved declarations and their stated
assumptions only, and makes no compiler, lowering, runtime or benchmark claim.
The choices recorded below resolve the sequential-ReLoC reachability
representation, relational iteration progress and generic functional lifting
left open in section 13 of
[the Iris and sequential ReLoC theory contract](iris-reloc-contract.md), and
elaborate without contradicting its section 11 departures from upstream ReLoC.

## 1. Purpose, scope and trust boundaries

### Owned modules and exact imports

`Compare.Iris.SpecMachine` in
`experiments/compare/Compare/Iris/SpecMachine.lean` defines the side-tagged
memory identity, the sealed right reachability chain and its finite-run lemmas,
the specification machine, right configuration and linear token, the ghost
authority predicate and its initialization, the source access/ownership
helpers, the checked right-advance certificates and token updates, the right
terminal witness and the return-only negative control. Its exact imports are:

```lean
import Compare.Iris.Language
import Compare.Iris.Adequacy
import Compare.Iris.StateInterp
import Compare.Iris.TWP
import Compare.Iris.Loop
import Compare.Shared.LowLevel
import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun
import Sealean.Contracts.Footprint
import Sealean.External.Compose
```

`Compare.Iris.Rel` in `experiments/compare/Compare/Iris/Rel.lean` defines the
relational trace and its adequacy, the return/left-step/right-advance and
sequencing rule schemas, the access-confined relational frame with a third
framed resource, the `Refines` judgment and paired initialization, generic
lifting from unary functional specifications, the abstract operation call rule
and its W0/W1 instantiations, client compatibility, unary totality and
adequacy, right terminal extraction, both-postcondition and concrete
`twoStmt` witnesses, directed refinements and equality sufficient conditions,
relational iteration progress, the odd-stretch witness and the relational
negative controls. Its exact imports are:

```lean
import Compare.Iris.SpecMachine
import Compare.Iris.Language
import Compare.Iris.Adequacy
import Compare.Iris.StateInterp
import Compare.Iris.TWP
import Compare.Iris.Loop
import Compare.Iris.Examples.W0
import Compare.Iris.Examples.W1
import Compare.Shared.Statements
import Compare.Shared.LowLevel
import Compare.Shared.Workloads
import Compare.Shared.SourceBinding
import Sealean.C.Source.Exec
import Sealean.C.Source.Fragment
import Sealean.C.Source.SourceRun
import Sealean.Contracts.Footprint
import Sealean.Contracts.Assertion
import Sealean.External.Compose
```

Neither module imports `Compare.CTT` or mentions any CTT declaration. The root
`Sealean` package, root Lake files and toolchain, the pinned shared comparison
modules, the Iris modules `Language`, `Adequacy`, `StateInterp`, `TWP`, `Loop`
and `Examples/W0`, `Examples/W1`, and the CTT modules are not modified; the two
modules belong only to the isolated package under `experiments/compare/`.

### Scope and trust boundaries

- **Source semantics are consumed, not redefined.** Every definition, rule,
  witness and proof is stated over `Sealean.C.Source` vocabulary: `Program`,
  `SFunc`, `SStmt`, `SCont` (including `.seq`, `.loop`, `.stop`), `SState`,
  `SOutcome`, `SStep` (`seqStep`, `skipStep`, `retNone`, `loopEnter`),
  `SResume` (including `SResume.seq`), `SResumeRet`, `SRunN`, `SHaltsTo`,
  `initState`, `Env`, `Mem` and `Val`, together with `Footprint`,
  `WithinFootprint`, `FramedOn`, `AgreesOn`, `StepAccess`,
  `OutcomeTransport`, `BlockShapeAgree`, `HeapShape2` and
  `third_resource_preserved_pair`/`third_resource_preserved` from the
  existing Iris and contract layers.
- **Frozen targets and unary contracts are consumed unchanged.** The shared
  `Compare.Run`, `Compare.Verified`, `twoStmtProg`/`twoStmtFunc`/`twoStmtRun`/
  `twoStmtRun_any`, the workload contracts `w0Contract`/`w1Contract` with
  `w0PlacementWitness`/`w1PlacementWitness`, the source bindings and the
  unary verified contracts `w0_verified`, `w1_one_verified` and
  `w1_two_verified` are not redefined. The W0 and W1 programs are verified by
  their own modules; this fragment only relates their frozen results and
  contracts.
- **Memory identity is a side tag, not heap equality.** Left and right
  configurations are kept distinct by `SideId` even when their `Mem` values,
  block ids, contents or step counts coincide.
- **The right token and its reachability are proof-relevant Lean
  certificates.** No Iris ghost authority rule, free ghost token or
  unvalidated state transition is added. `RightToken` is a `Type` structure
  carrying its initial-state witness, sealed reachability chain and owned
  footprint agreement; every advance is a checked `SStep` or positive finite
  `SRunN` segment.
- **No claim outside the sequential bounded fragment.** There is no
  concurrency, forked thread, interleaving, weak memory, `externCall`
  execution, dynamic allocation, addressable local, callback or volatile
  observation. There is no FIFO client, shift/ring replacement proof or
  linked-client theorem here. No function pointers or opaque helper summaries
  are introduced, and no freestanding `.stop` body theorem is treated as a
  callee summary without a checked lifting step.
- **No compiler or lowering claim.** No statement asserts a C compiler,
  loader, LLVM, ABI or lowering correspondence. The source-binding trust
  boundary of [the shared statements page](statements.md) applies unchanged.

## 2. Specification machine and reachability (`Compare.Iris.SpecMachine`)

### Memory-side identity

The side tag and memory identity are:

```lean
inductive SideId
  | left
  | right
deriving Repr, DecidableEq

structure MemIdentity where
  side : SideId
  mem : Mem

def MemIdentity.Distinct (a b : MemIdentity) : Prop := a.side ≠ b.side

theorem distinct_left_right (mL mR : Mem) :
    (MemIdentity.mk .left mL).Distinct (MemIdentity.mk .right mR)
```

Only the side tag is contrasted. Different block ids, contents and step counts
on the two sides are allowed, and equal memory contents do not collapse the two
identities. The left identity `MemIdentity.mk .left sL.mem` is used in
`Refines`; the right identity is `RightToken.ident`, defined as
`MemIdentity.mk .right tok.config.state.mem`.

### Sealed right reachability and finite-run lemmas

Right configurations reachable from an initial state are sealed by:

```lean
inductive RightReachFrom (s0 : SState) : SState → Prop where
  | refl : RightReachFrom s0 s0
  | step {s s' : SState} (hreach : RightReachFrom s0 s)
      (hstep : SStep s (.step s')) : RightReachFrom s0 s'
  | runN {s s' : SState} {n : Nat} (hn : 0 < n)
      (hreach : RightReachFrom s0 s) (hrun : SRunN s n (.step s')) :
      RightReachFrom s0 s'
```

There is no constructor adding a configuration without an `SStep` or a
positive-length `SRunN` `.step` segment, and the reflexivity constructor is
only at the genuine initial state. The finite-run and composition lemmas are:

- `SRunN.trans` — concatenates `SRunN s n (.step s')` and `SRunN s' m o` into
  `SRunN s (n + m) o`;
- `SHaltsTo.step_prepend` — prepends a checked `SStep s (.step s')` to a
  halting run from `s'`;
- `SRunN_step_shaltsTo` — composes a finite `.step` run with a halting run;
- `RightReachFrom.shaltsTo` — any halting fact at a reachable state transports
  to the initial state (`SHaltsTo s0 o` from `RightReachFrom s0 s` and
  `SHaltsTo s o`);
- `RightReachFrom.trans` — transitivity of the sealed reachability chain.

These support right terminal extraction and token advancement without adding a
second evaluation relation.

### Machine, token, ghost authority and initialization

```lean
structure SpecMachine where
  prog : Program
  entry : String

structure RightConfig where
  state : SState
  owned : Footprint

structure RightToken (M : SpecMachine) where
  initial : SState
  init_ok : ∃ (f : SFunc) (args : List Val) (m : Mem),
    M.prog.lookup M.entry = some f ∧ initial = initState f M.prog args m
  config : RightConfig
  reach : RightReachFrom initial config.state
  owned_agrees : WithinFootprint initial.mem config.state.mem config.owned

def RightToken.ident {M : SpecMachine} (tok : RightToken M) : MemIdentity :=
  MemIdentity.mk .right tok.config.state.mem
```

`RightAuthority M tok` records the ghost authority over the right
configuration: reachability from the token's initial state to its current
state, ownership agreement of its tracked owned footprint, and the
genuine-initial witness from `init_ok`:

```lean
def RightAuthority (M : SpecMachine) (tok : RightToken M) : Prop :=
  RightReachFrom tok.initial tok.config.state ∧
    WithinFootprint tok.initial.mem tok.config.state.mem tok.config.owned ∧
      ∃ (f : SFunc) (args : List Val) (m : Mem),
        M.prog.lookup M.entry = some f ∧ tok.initial = initState f M.prog args m

theorem RightToken.authority {M : SpecMachine} (tok : RightToken M) :
    RightAuthority M tok
```

`RightToken.authority` is the token's own `reach`, `owned_agrees` and `init_ok`.
`rightInit M f args m hlookup` is the module's initialization constructor: it sets
`initial` and `config.state` to `initState f M.prog args m`, `config.owned` to
`Footprint.empty`, `reach` to `RightReachFrom.refl` and `owned_agrees` to the
reflexive `WithinFootprint` at the initial memory. The initialization
properties are proved:

- `rightInit_props` — the initialized token's `initial` and `config.state`
  equal `initState f M.prog args m`, `config.owned` is `Footprint.empty`,
  reachability holds from `initial` to `config.state`, and the empty owned
  footprint agrees with the unchanged initial memory;
- `rightToken_initial_is_init` — every token's `initial` is the `initState` of
  some looked-up entry function for some arguments and memory.

### Source access and ownership helpers

These connect the existing `StepAccess`, `WithinFootprint`, `FramedOn` and
`BlockShapeAgree` vocabulary to token ownership growth and relational framing:

- `stepAccess_withinFootprint` — from
  `hacc : StepAccess s (.step s')` and `hshape : BlockShapeAgree s.mem s'.mem`
  yields `WithinFootprint s.mem s'.mem hacc.writes`. The explicit block-shape
  premise is required because `StepAccess` alone does not constrain successor
  `next` or block shape;
- `WithinFootprint.trans_union` — composes `WithinFootprint` over two steps
  into `WithinFootprint m₁ m₃ (fp.union fq)`;
- `FramedOn.of_withinFootprint` — preserves a framed predicate `P` across a
  write footprint `W` disjoint from `F`, using cell agreement outside `W` from
  `WithinFootprint` and the block-shape facts it carries;
- `SStep.ret_mem` — a returning source step `SStep s (.ret v m)` has
  `m = s.mem`; it is supported by private continuation lemmas establishing
  that continuation resumption never returns and that return resumption
  preserves the memory;
- `StepAccess.pure` — builds a `StepAccess` with empty read and write
  footprints for a step whose successor memory equals the pre-state memory,
  given a transport of the step under arbitrary `AgreesOn s.mem m
  Footprint.empty`.

### Checked right advances and token update

```lean
structure RightAdvance {M : SpecMachine} (tok tok' : RightToken M) where
  same_initial : tok'.initial = tok.initial
  reach : RightReachFrom tok.config.state tok'.config.state
  writes : Footprint
  writes_owned : ∀ l, l ∈ writes → l ∈ tok'.config.owned
  within : WithinFootprint tok.config.state.mem tok'.config.state.mem writes
  step_count : Nat
```

A `RightAdvance` is a checked progress certificate: it keeps the token's
initial state fixed (`same_initial`), carries a reachability chain between the
old and new configuration states, records the write footprint (`writes`)
contained in the new owned footprint (`writes_owned`), carries the within-
footprint agreement for the segment (`within`) and records the number of
steps (`step_count`). The module supplies three constructors:

- `RightAdvance.zero` — identity advance with reflexive reachability, empty
  writes, reflexive `WithinFootprint`, and `step_count = 0`;
- `RightToken.advanceStep` and `RightAdvance.step` — single-step advancement
  requiring `hstep : SStep tok.config.state (.step s')`,
  `hacc : StepAccess tok.config.state (.step s')` and
  `hshape : BlockShapeAgree tok.config.state.mem s'.mem`. The token's
  `config.state` becomes `s'`, `config.owned` becomes
  `tok.config.owned.union hacc.writes`, reachability is `RightReachFrom.step`,
  and `owned_agrees` follows from `stepAccess_withinFootprint` composed by
  `WithinFootprint.trans_union`. `RightAdvance.step` has `writes :=
  hacc.writes`, `step_count := 1` and the checked `within`;
- `RightToken.advanceRunN` and `RightAdvance.runN` — finite-run advancement
  requiring `hn : 0 < n`, `hrun : SRunN tok.config.state n (.step s')`, a
  write footprint `hwrite` and `hwithin : WithinFootprint tok.config.state.mem
  s'.mem hwrite`. The token's owned heap grows by `hwrite`, reachability is
  `RightReachFrom.runN`, and `RightAdvance.runN` records `writes := hwrite`
  and `step_count := n`.

Every non-zero advance therefore grows the tracked owned footprint by a
checked write envelope and preserves reachability from the genuine initial
state; no constructor writes a right state directly.

### Right terminal witness

```lean
def RightTerminal {M : SpecMachine} (tok : RightToken M) (r : SourceResult) : Prop :=
  ∃ s : SState, RightReachFrom tok.initial s ∧ SHaltsTo s (.ret r.v r.mem)
```

A right terminal witness names a state reachable from the token's genuine
initial state through checked transitions that halts with return `r`; it
forbids citing an unreached right return.

### Return-only negative control and anti-forgery argument

The negative-control program is:

```lean
def retOnlyFunc : SFunc :=
  { name := "retOnly", ret := STy.void, params := [], body := .ret none }

def retOnlyProg : Program := { funcs := [retOnlyFunc] }

def retOnlyMachine : SpecMachine := { prog := retOnlyProg, entry := "retOnly" }

def retOnlyInit : SState := initState retOnlyFunc retOnlyProg [] Mem.empty

def retOnlyForged : SState :=
  ⟨retOnlyInit.env, retOnlyInit.mem, retOnlyInit.prog, retOnlyInit.retTy,
    .skip, .stop⟩
```

The proved facts are `retOnly_lookup`, `retNone_stop_outcome` (the unique step
at the initial state returns `.undef` at the unchanged heap),
`no_step_retOnlyInit` (no `.step` successor exists), and:

- `rightReachFrom_retOnlyInit` — `RightReachFrom retOnlyInit s ↔
  s = retOnlyInit`: the forged `.skip`/`.stop` configuration is unreachable
  because the only step available is a return step, not a `.step`;
- `unreached_right_config_rejected` — the forged configuration is not reachable
  from `retOnlyInit`; its statement `.skip` differs from the initial `.ret
  none`;
- `forged_right_token_rejected` — there is no right token for
  `retOnlyMachine` whose `initial` is `retOnlyInit` and whose `config.state`
  is `retOnlyForged`.

The anti-forgery argument is therefore a composition of constructor and field
constraints, not a convention:

1. `RightReachFrom` is an inductive whose only non-reflexive constructors
   demand an actual `SStep` or a positive finite `SRunN` `.step` segment;
   there is no axiom, `sorry`, field or function producing a reachable state
   without such evidence.
2. `RightToken` demands both `init_ok` (a genuine entry lookup and `initState`
   for the machine) and `reach` (the sealed chain), so a token for an
   arbitrary initial/state pair cannot be built.
3. `RightAdvance` demands a reachability chain from the current right state
   and a within-footprint certificate; the module's constructors compose only
   identity, checked single steps and finite checked runs, and never write a
   state directly.
4. Every relational right advance is a `RightAdvance` transition, and the
   relational return rule requires a checked `SHaltsTo` from the current right
   token state; adequacy extracts `RightTerminal tok0 t`, proving the right
   result is reachable from the token's genuine initial state through checked
   transitions.
5. The return-only negative control shows the refusal concretely: the forged
   configuration has no step predecessor, no `RightReachFrom` chain, no token
   and no terminal witness, and the relational control below repeats the
   rejection at the adequacy boundary.

A sealed invariant over an arbitrary right configuration without a
proof-relevant witness (or a freely writable ghost token) was not chosen: an
invariant asserted over a configuration without a chain from `initState`
through checked `SStep`/`SRunN` transactions can be inhabited for an unreached
state unless an additional coupling rule ties it to transitions, while the pure
inductive chain makes every advance carry its own checked evidence. Reopening
that choice would require an Iris-level ghost state with a checked
ownership/authority update proving the same anti-forgery property.

## 3. Relational judgment, rule schemas and lifting (`Compare.Iris.Rel`)

### Relational trace and adequacy

The proof-relevant sequential coupling is:

```lean
inductive RelTrace (M : SpecMachine) (Ψ : SourceResult → SourceResult → Prop) :
    SState → RightToken M → Prop where
  | ret {sL : SState} {tok : RightToken M} {rL rR : SourceResult}
      (hL : SHaltsTo sL (.ret rL.v rL.mem))
      (hR : SHaltsTo tok.config.state (.ret rR.v rR.mem))
      (hΨ : Ψ rL rR) : RelTrace M Ψ sL tok
  | leftStep {sL sL' : SState} {tok : RightToken M}
      (h : RelTrace M Ψ sL' tok) (hstep : SStep sL (.step sL')) :
      RelTrace M Ψ sL tok
  | rightAdvance {sL : SState} {tok tok' : RightToken M}
      (h : RelTrace M Ψ sL tok') (hadv : RightAdvance tok tok') :
      RelTrace M Ψ sL tok
```

The base return pairs checked left/right halts and `Ψ`; a left step advances
only the left configuration while retaining the right token; a right advance
uses only a checked `RightAdvance`. `relTrace_adequacy` extracts:
`∃ rL rR, SHaltsTo sL (.ret rL.v rL.mem) ∧ SHaltsTo tok.initial
(.ret rR.v rR.mem) ∧ Ψ rL rR`. The right halting fact is at `tok.initial`
through `RightReachFrom.shaltsTo tok.reach`, and right-advance chains
transport it using `RightAdvance.same_initial`.

### Return, left step, zero or more right steps, sequencing

The rule schemas are direct constructor wrappers over `RelTrace`:

- `relTrace_return` — given checked left and right `SHaltsTo` returns and
  `Ψ rL rR`, yields `RelTrace M Ψ sL tok`;
- `relTrace_left_step` — prepends a checked `SStep sL (.step sL')` to a trace
  from `sL'` with the same right token;
- `relTrace_right_steps` — prepends a checked `RightAdvance tok tok'` to a
  trace from `tok'`;
- `relTrace_right_zero` — zero right steps, stated through
  `relTrace_right_steps h (RightAdvance.zero tok)`.

Sequencing across the actual source continuation boundaries is:

- `stepAccess_seq_step` — a concrete empty-footprint `StepAccess` for
  `SStep.seqStep`, moving from `⟨env, m, p, retTy, .seq a b, k⟩` to
  `⟨env, m, p, retTy, a, .seq b k⟩`;
- `stepAccess_skip_seq` — a concrete empty-footprint `StepAccess` for
  `SStep.skipStep SResume.seq`, moving from `⟨env, m, p, retTy, .skip,
  .seq b k⟩` to `⟨env, m, p, retTy, b, k⟩`;
- `relTrace_seq_left` and `relTrace_skip_seq` — lift those two checked
  `StepAccess` steps as left steps of `RelTrace`. `SResumeRet` and loop
  continuations are handled by the same source `SStep` rules through
  `relTrace_left_step` and `relTrace_return`, with no invented intermediate
  state or `twp.bind` assumption.

### Relational framing with access confinement and third resource

```lean
inductive RelTraceF (M : SpecMachine) (F : Footprint)
    (Ψ : SourceResult → SourceResult → Prop) :
    SState → RightToken M → Prop where
  | ret {sL : SState} {tok : RightToken M} {rL rR : SourceResult}
      (hL : SStep sL (.ret rL.v rL.mem))
      (hR : SStep tok.config.state (.ret rR.v rR.mem))
      (hΨ : Ψ rL rR) : RelTraceF M F Ψ sL tok
  | leftStep {sL sL' : SState} {tok : RightToken M}
      (h : RelTraceF M F Ψ sL' tok)
      (hacc : StepAccess sL (.step sL'))
      (hmeta : BlockShapeAgree sL.mem sL'.mem)
      (hdisj : hacc.writes.Disjoint F) : RelTraceF M F Ψ sL tok
  | rightAdvance {sL : SState} {tok tok' : RightToken M}
      (h : RelTraceF M F Ψ sL tok')
      (hadv : RightAdvance tok tok')
      (hdisj : hadv.writes.Disjoint F) : RelTraceF M F Ψ sL tok
```

`RelTraceF` pairs every left step with a checked `StepAccess`, a
`BlockShapeAgree` premise and a write footprint disjoint from `F`, and pairs
every right advance with its checked `RightAdvance` write footprint disjoint
from `F`. Its results are:

- `relTraceF_toRelTrace` — forgets `F` and the access evidence to yield
  `RelTrace`; the return case converts the single `SStep ... (.ret ...)` on
  each side into `SHaltsTo` via `SHaltsTo.ret (SRunN.ret ...)`;
- `relTraceF_frame` — for `hP : FramedOn P F` and a pre-state pair
  `P sL.mem ∧ P tok.config.state.mem`, yields
  `RelTrace M (fun rL rR => Ψ rL rR ∧ P rL.mem ∧ P rR.mem) sL tok`. Left steps
  derive `WithinFootprint` via `stepAccess_withinFootprint hacc hmeta` and
  propagate `P` via `FramedOn.of_withinFootprint`; right advances use
  `hadv.within`; the return case identifies both return memories with their
  pre-state memories using `SStep.ret_mem`;
- `paired_step_frame` — propagates two framed predicates `P₁`, `P₂` over a
  checked left/right `StepAccess` pair, with explicit disjoint write
  footprints and block-shape/next metadata premises;
- `rel_frame_third_resource` — for two `HeapShape2` observations and a
  footprint `F` disjoint from each private and public footprint, preserves
  `P₁` and `P₂` through `third_resource_preserved_pair` and a third framed
  predicate `P₃` on the first side through `third_resource_preserved`:
  `(P₁ snap₁ ∧ P₂ snap₂ ∧ P₃ snap₁) → (P₁ σ₁ ∧ P₂ σ₂ ∧ P₃ σ₁)`.

Every left step carries a `StepAccess` recording its read and write footprints
and its transport obligation, and every write footprint on either side must be
disjoint from `F` (`hacc.writes.Disjoint F`, `hadv.writes.Disjoint F`). This
rejects an unaccounted write or a write to `F` hidden inside a step, rather
than observing only the final state; reads of `F` are permitted and are
accounted for by the `StepAccess` read footprint and transport obligation.

### Refinement judgment and initialization

```lean
def Refines (L R : Program) (left right : String)
    (Rin : List Val → Mem → List Val → Mem → Prop)
    (Ψ : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop) : Prop :=
  ∃ (fL fR : SFunc) (hLlookup : L.lookup left = some fL)
      (hRlookup : R.lookup right = some fR),
    (∀ a m b n, Rin a m b n → ∃ r, Compare.Run L left a m r) ∧
      (∀ a m b n, Rin a m b n → ∃ t, Compare.Run R right b n t) ∧
        ∀ a m b n, Rin a m b n →
          let M : SpecMachine := { prog := R, entry := right };
          let tok0 : RightToken M := rightInit M fR b n hRlookup;
          let sL : SState := initState fL L a m;
          (MemIdentity.mk .left sL.mem).Distinct tok0.ident ∧
            tok0.config.state = initState fR R b n ∧
            tok0.config.owned = Footprint.empty ∧
            RelTrace M (fun rL rR => Ψ a m b n rL rR) sL tok0
```

For every related input `Rin a m b n`, `Refines` requires a total `Compare.Run`
witness on both the left and the right side, establishes the right machine only
at the right entry and its related input through `rightInit`, pairs the distinct
left/right memory identities, records the empty initial owned heap, and carries
a `RelTrace` from the left initial state to the initialized token. Both unary
totality clauses are part of the definition, not consequences of the trace.

`refines_paired_init` states the initialization facts for arbitrary looked-up
left and right entries `fL`, `fR` and related inputs: distinct side-tagged
memory identities, `tok0.config.state = initState fR R b n`,
`tok0.config.owned = Footprint.empty`, and reflexive checked reachability
`RightReachFrom tok0.initial tok0.config.state`.

### Generic lifting from unary functional specifications

The unary interface and its conversion from a verified sequential contract are:

```lean
structure UnarySpec where
  pre : List Val → Mem → Prop
  post : List Val → Mem → SourceResult → Prop

def UnarySpec.RealizedBy (S : UnarySpec) (p : Program) (entry : String) : Prop :=
  (∃ f, p.lookup entry = some f) ∧
    ∀ args m, S.pre args m →
      ∃ r, Compare.Run p entry args m r ∧ S.post args m r
```

- `verified_run` — from `h : Compare.Verified p entry c` and `c.pre args m`,
  yields `∃ r, Compare.Run p entry args m r ∧ c.post args m r.v r.mem`. It
  matches the halting result of `Verified.satisfies` with the `Run` obtained
  through `Verified.toSingleThreadTheorem` and `SingleThreadTheorem.iff_run`
  using `SHaltsTo_deterministic` and lookup uniqueness;
- `unary_lifting_refines` — from left and right `RealizedBy` premises, a
  premise relating `Rin` to both unary preconditions, and a premise deriving
  `Ψ` from both unary postconditions, constructs
  `Refines L R left right Rin Ψ`; the total clauses come from the unary
  realizations and the trace uses `RelTrace.ret` with the halting facts
  extracted from the two `Compare.Run`s;
- `unary_lifting_compare` — the external comparison corollary: under the same
  premises it yields, for every related input, two `Compare.Run` witnesses and
  `Ψ`, without going through `Refines` or adequacy.

The selected route lands **internally in `Refines`**, with the external
comparison theorem as a corollary. Reasons: the right token, sealed
reachability and right terminal witness are properties of the internal
judgment; an external `Run`/relation statement alone cannot carry the token,
reject an unreached configuration or expose the right terminal witness without
re-deriving reachability. The lifting consumes the frozen unary contracts
(`w1_one_verified`, `w1_two_verified`) and does not re-prove loops per client;
client invariant, rank and failure branches are carried by `Rin`, `Ψ` and the
`ClientSpec` fields of `client_compatibility` below.

### Abstract operation call and W0/W1 instantiations

```lean
structure AbstractOp where
  name : String
  pre : List Val → Mem → Prop
  post : List Val → Mem → SourceResult → Prop

def AbstractOp.RealizedBy (op : AbstractOp) (p : Program) (entry : String) : Prop :=
  (∃ f, p.lookup entry = some f) ∧
    ∀ args m, op.pre args m →
      ∃ r, Compare.Run p entry args m r ∧ op.post args m r

def contractOp (c : SequentialContract) : AbstractOp :=
  { name := "", pre := c.pre, post := fun args m r => c.post args m r.v r.mem }
```

- `verified_realizes_op` — a `Compare.Verified p entry c` plus an entry lookup
  witnesses `(contractOp c).RealizedBy p entry` through `verified_run`;
- `abstract_operation_rule` — given realizations of the same `AbstractOp` on
  both sides, a premise relating `Rin` to both `op.pre`, and a premise deriving
  `Ψ` from both `op.post`, constructs `Refines L R left right Rin Ψ`;
- `w0_abstract_call` — instantiates the rule for `w0Prog` at `"w0"` on both
  sides with `op := contractOp (w0Contract D)`, `Rin` requiring both
  `(w0Contract D).pre` and `Ψ` requiring both `(w0Contract D).post`. No
  return-value equality is asserted: independent W0 inputs may compute
  different values (`word32Val ((x : Int) + n)` depends on the input word and
  `n`);
- `w1_abstract_call` — instantiates the rule for `w1Prog` from
  `"transfer_one"` (left, `w1OneFunc`/`w1_one_verified`) to `"transfer_two"`
  (right, `w1TwoFunc`/`w1_two_verified`) at a shared placement `D`, with both
  `w1Contract D` preconditions and both postconditions plus `r.v = t.v`.
  The return equality follows because each `w1Contract D` postcondition forces
  `.undef` (via the private helper `w1_post_val`).

### Client compatibility

```lean
structure ClientSpec where
  pre : List Val → Mem → List Val → Mem → Prop
  post : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop
  invariant : Mem → Mem → Prop
  rank : Mem → Mem → Nat
  failure : SourceResult → SourceResult → Prop
```

`client_compatibility` takes `h : Refines L R left right Rin Ψ` and a
`ClientSpec C` with premises `C.pre → Rin`, `Ψ → C.post`, and implications from
`C.post` to `C.invariant r.mem t.mem`, `C.rank r.mem t.mem = 0` and
`C.failure r t`. It concludes that for every `C.pre a m b n`, there are
`Compare.Run` witnesses on both sides satisfying `C.post`, the client
invariant, rank zero and the failure branch. The client's invariant, rank and
failure branches are explicit obligations on the client relation, not loop
proofs repeated per client. The rule itself introduces no private bytes,
layout, handle identity, costs or intermediate writes; these are hidden to the
extent `Rin`, `Ψ` and `C` omit them.

`w1_client_compatibility` instantiates the externally visible comparison for
`w1Prog` from `"transfer_one"` at `D₁` to `"transfer_two"` at `D₂` through
`unary_lifting_compare`: for inputs satisfying both `w1Contract` preconditions
it yields both `Compare.Run` witnesses, both `w1Contract` postconditions and
`r.v = t.v` (from both posts forcing `.undef`).

### Unary totality, adequacy, right terminal witness and both postconditions

- `refines_left_total` — exposes `∀ a m b n, Rin a m b n → ∃ r,
  Compare.Run L left a m r`;
- `refines_right_total` — exposes `∀ a m b n, Rin a m b n → ∃ t,
  Compare.Run R right b n t`;
- `refines_adequate` — from `Refines`, yields for every related input
  `∃ r t, Compare.Run L left a m r ∧ Compare.Run R right b n t ∧
  Ψ a m b n r t`. Its derivation extracts a `RelTrace`, applies
  `relTrace_adequacy`, and transports both total `Run` witnesses to the
  adequacy results by `SHaltsTo_deterministic` and lookup uniqueness;
- `refines_right_terminal` — additionally yields, for the looked-up right
  function `fR`, a `RightTerminal (rightInit { prog := R, entry := right } fR
  b n hRlookup) t` (witnessed at the genuine initial state with
  `RightReachFrom.refl` and the right halting fact);
- `refines_both_postconditions` — specializes an adequate `Refines` whose `Ψ`
  is `cL.post ... ∧ cR.post ... ∧ r.v = t.v` to yield both `Compare.Run`
  witnesses, both contract postconditions and the return-value equality;
- `refines_twoStmt_witness` — a concrete non-vacuous `Refines twoStmtProg
  twoStmtProg "twoStmt" "twoStmt"` with `Rin a m b n := a = [] ∧ b = [] ∧
  m = Mem.empty ∧ n = Mem.empty` and `Ψ a m b n r t := r = t`. Both total
  clauses use `twoStmtRun_any`; the trace uses `RelTrace.ret` from the frozen
  `twoStmtRun` halting result (`.ret (.int 1) Mem.empty`) on both sides.

### Directed refinements and equality sufficient conditions

`RefinesBoth L R left right Rin Ψ` is the conjunction of `Refines L R left right
Rin Ψ` and the swapped-direction `Refines R L right left` with `Rin` and `Ψ`
arguments swapped. The fragment keeps refinements directed and states equality
only under sufficient conditions:

- `refines_decoded_eq` — from `Refines` and a premise that
  `Rin ∧ Ψ` implies `decode r.v = decode t.v` for a `decode : Val → Option Nat`,
  yields runs with equal decoded values (`decode r.v = decode t.v`);
- `refines_equality_of_both` — from `RefinesBoth` and a premise that
  `Rin ∧ Ψ` implies `r.v = t.v`, yields both directions with equal return
  values (`r.v = t.v` in the forward direction and `t.v = r.v` in the reverse);
- `w1_refines` and `w1_refines_rev` — the two W1 refinement directions:
  `w1_refines D₁ D₂` relates `transfer_one` (left, placement `D₁`) to
  `transfer_two` (right, placement `D₂`); `w1_refines_rev D₁ D₂` relates
  `transfer_two` to `transfer_one`. Both are produced by
  `unary_lifting_refines` from the frozen `w1_one_verified`/`w1_two_verified`
  contracts, with `Rin` requiring both contract preconditions and `Ψ` requiring
  both postconditions plus `r.v = t.v` (from `w1_post_val`).

No syntactic equality of programs is claimed; equality is only the stated
result-value entailment under the two-direction premise.

### Relational iteration progress and odd-stretch witness

```lean
inductive RelIterSim (M : SpecMachine)
    (Ψ : SourceResult → SourceResult → Prop)
    (μ : SState → RightToken M → Nat) :
    SState → RightToken M → Prop where
  | done {sL : SState} {tok : RightToken M} {rL rR : SourceResult}
      (hL : SHaltsTo sL (.ret rL.v rL.mem))
      (hR : SHaltsTo tok.config.state (.ret rR.v rR.mem))
      (hΨ : Ψ rL rR) : RelIterSim M Ψ μ sL tok
  | stretch {sL : SState} {tok : RightToken M} {sL' : SState}
      {tok' : RightToken M} {nL : Nat}
      (h : RelIterSim M Ψ μ sL' tok')
      (hLrun : SRunN sL nL (.step sL'))
      (hRadv : RightAdvance tok tok')
      (hdec : μ sL' tok' < μ sL tok) : RelIterSim M Ψ μ sL tok
```

The relational iteration rule is a weak simulation with finite stretches on
both sides and a natural measure `μ : SState → RightToken M → Nat` strictly
decreasing on each unmatched stretch. A left stretch is a finite `SRunN` of
length `nL` (zero allowed through `SRunN.zero`) and a right stretch is a
`RightAdvance` (identity, one checked step, or finite `runN`, with
`step_count` recording its length); the `done` base case pairs the two returns
with `Ψ`. `relIterSim_adequacy` yields from `RelIterSim M Ψ μ sL tok` that
there exist `rL rR` with `SHaltsTo sL (.ret rL.v rL.mem)`,
`RightTerminal tok rR` (witnessed at `tok.config.state` with `tok.reach`), and
`Ψ rL rR`. The `stretch` case composes the left finite run with the halting run
via `SRunN_step_shaltsTo`, and transports the right terminal witness along
`RightAdvance.same_initial`.

`rel_iter_odd_stretch_witness` exhibits a concrete instance with unequal
stretches and a decreasing measure:

```lean
theorem rel_iter_odd_stretch_witness :
    ∃ (M : SpecMachine) (Ψ : SourceResult → SourceResult → Prop)
      (μ : SState → RightToken M → Nat) (sL : SState) (tok : RightToken M),
      RelIterSim M Ψ μ sL tok
```

Its proof term uses the private program `{ name := "odd", ret := .void,
params := [], body := .seq .skip (.ret none) }` with entry `"odd"` and initial
token `rightInit oddM oddFunc [] Mem.empty odd_lookup`. The right advance is a
two-step `RightAdvance.runN` (`SRunN` of length 2 via `SStep.seqStep` and
`SStep.skipStep SResume.seq`, `writes = Footprint.empty`,
`step_count = 2`), the left stretch is a one-step `SRunN` of length 1 from the
`.skip` state to the `.ret none` state, and the measure maps `.ret none`
statements to `0` and all other statements to `1`, so it drops from `1` to
`0`. The `done` case uses the single return step to `.ret .undef Mem.empty`
on both sides with `Ψ := fun rL rR => rL = rR`.

The theorem is existential: it asserts the existence of a `SpecMachine`,
relation, measure, left state and token satisfying `RelIterSim`; the proof
term above supplies the unequal 1-left-step / 2-right-step instance and the
decreasing measure rather than a trivial base instance. The frozen W1
theorems `w1_direct_stuttering` and `w1_direct_relational_odd` remain the
source-level witnesses consumed unchanged: the former shows one batched left
iteration (`SRunN` length 5) matched by two unary right iterations (`SRunN`
length 5 each); the latter discharges the odd/cleanup case where the batched
left loop exits and its cleanup takes one remaining unit while the unary right
loop takes one remaining iteration, both reaching `.undef` and equal final
words with write-footprint confinement.

A single common abstract index for all relational iteration was not chosen:
the batched and unary loops have different body step counts and the
odd/cleanup exit is not a synchronous index match; forcing a common index
would require re-indexing or re-proving the loop per client. That choice would
be reopened only if every compared workload admitted a uniform index decreasing
synchronously on both sides.

### Relational negative controls

- `forged_right_config_no_terminal` — no token for `retOnlyMachine` has
  `initial = retOnlyInit` and `config.state = retOnlyForged` (the same
  proposition as `forged_right_token_rejected`);
- `forged_right_config_no_refines_terminal` — no such forged token can carry a
  `RightTerminal` witness for any result `r`.

These repeat the return-only rejection at the relational and adequacy boundary:
a token cannot be attached to the unreached forged configuration, so no
terminal witness or `Refines`/adequacy result can be fabricated from it.

## 4. Departures from upstream ReLoC

This section elaborates section 11 of
[the Iris and sequential ReLoC theory contract](iris-reloc-contract.md) without
contradicting it.

- **Sequential setting.** Upstream ReLoC is a concurrent relational logic with
  fork and interleaving. This fragment has no concurrency, no forked threads
  and no interleavings: it inherits the sequential language adapter with empty
  observations and no forked threads, and adequacy is proved for the sequential
  fragment only. The left symbolic steps and zero-or-more checked right steps
  act on the single source configuration pair.
- **Target language and semantics.** Upstream ReLoC targets HeapLang. Here the
  fragment targets the SeaLean C source semantics (`Program`, `SState`,
  `SStep`, `SCont`, `SResume`, `SResumeRet`, `SStep.seqStep`,
  `SStep.skipStep`, `SStep.retNone`, `SStep.loopEnter`) with the existing
  block/byte heap model, permissions, initialization and fault vocabulary. No
  new executable language or translated semantics is introduced.
- **Memory identity.** Upstream ReLoC is stated over HeapLang
  configurations/heaps. The physical `Mem` here has explicit block identities,
  so the left and right configurations carry distinct side-tagged
  `MemIdentity` values (`SideId`, `MemIdentity.Distinct`,
  `distinct_left_right`, `RightToken.ident`), paired ownership and the
  existing physical heap interpretation on each side; different block ids,
  contents and step counts are allowed, and the right side may take a
  different number of steps.
- **Specification-side execution and right-side authority.** Upstream ReLoC
  uses a specification thread with an invariant over the right execution.
  Here the right configuration is carried by the linear `RightToken` with its
  owned heap and `RightReachFrom` sealed chain, and ghost authority is
  `RightAuthority`/`RightToken.authority`; every right advance is a checked
  `RightAdvance` built from `SStep` or a positive finite `SRunN` segment. A
  freely writable ghost token is rejected and no rule or adequacy theorem can
  forge an unreached right configuration; the return-only controls prove the
  refusal concretely.
- **Adequacy.** The sequential adaptation has its own adequacy proof:
  `relTrace_adequacy` extracts left/right halting results and the right
  terminal reachability from a trace, and `refines_adequate` yields both
  `Compare.Run` witnesses, `Ψ` and the right terminal witness
  (`refines_right_terminal`). No upstream ReLoC adequacy theorem is assumed
  for SeaLean C, and no unproved semantics connection to HeapLang is claimed.
- **Different step counts and relational iteration.** The left may take one
  step where the right takes two or vice versa: left steps are single `SStep`s
  (or finite left stretches in `RelIterSim`) and right advances are checked
  `RightAdvance.zero`/`step`/`runN`. Relational iteration uses
  `RelIterSim` with finite stretches and a strictly decreasing natural measure
  rather than a synchronous common index; the odd/cleanup case is witnessed by
  the concrete 1-left-step/2-right-step `rel_iter_odd_stretch_witness` and by
  the frozen W1 `w1_direct_stuttering`/`w1_direct_relational_odd` source-level
  witnesses.
- **Totality and direction.** Both sides require unary totality for every
  related input (`Compare.Run` witnesses in `Refines`,
  `refines_left_total`, `refines_right_total`). Refinements are directed:
  `Refines L R` and `Refines R L` are separate, `RefinesBoth` is their
  conjunction with swapped arguments, and equality of results is claimed only
  under the stated sufficient conditions of `refines_decoded_eq` and
  `refines_equality_of_both`.
- **Framing, third resource and representation independence.** The relational
  frame is `RelTraceF` with access-confined checked write footprints disjoint
  from `F`, `relTraceF_frame`, `paired_step_frame` and the third framed
  resource `rel_frame_third_resource`. Hidden private state is not observed:
  `Rin` and `Ψ` relate only the stated inputs and results, so private bytes,
  layout, raw handle identity, costs and intermediate private writes stay
  hidden unless explicitly placed in the relation. Hidden reads,
  restoration-only writes and overlapping exclusive ownership are rejected by
  the per-step access/write-footprint requirement rather than by a final-state
  oracle.
- **Source-call and helper treatment.** The fragment adds no function
  pointers and no opaque helper summaries. It consumes the frozen W0/W1
  verified contracts, whose `Compare.Run` facts describe the actual linked
  source programs and their continuation/body-run machinery, and its abstract
  operation call rule (`AbstractOp`, `AbstractOp.RealizedBy`, `contractOp`,
  `abstract_operation_rule`) is realized through `Compare.Run` witnesses
  produced by `verified_run`. A freestanding function theorem at `.stop` is not
  treated as a callee summary without a checked lifting step; the client and
  call rules here do not introduce one.
- **Client and functional lifting.** Generic lifting from unary functional
  specifications (`UnarySpec`, `UnarySpec.RealizedBy`) lands internally in
  `Refines` (`unary_lifting_refines`), with the external comparison result
  (`unary_lifting_compare`, and `refines_adequate` from the internal judgment)
  as a corollary. It preserves the client's invariant, rank and failure
  branches through `Rin`, `Ψ` and the explicit `ClientSpec` premises of
  `client_compatibility`, and does not require re-proving the loop per client:
  the frozen W1 unary contracts `w1_one_verified` and `w1_two_verified` are
  reused directly, and W1's direct stuttering and odd-case results remain the
  source-level witnesses.
- **Inherited design ideas versus changes.** From upstream ReLoC the fragment
  inherits specification-side symbolic execution with ghost state, a
  distinguished right configuration and a public relation over observations.
  It changes the language, concurrency model, adequacy proof, reachability
  mechanism, memory identity discipline, framing account, fault/stuck/
  divergence handling and client presentation as stated above. The
  anti-forgery argument (section 2) and the explicit reachability chain with a
  linear token are the resolution of contract section 13's sequential-ReLoC
  reachability choice.
- **Other resolved section 13 choices.** The adequacy route, heap
  interpretation granularity and access-footprint confinement, canonical
  frozen `Verified` form and `Run` conjunct, and axiom policy are those fixed
  by the earlier Iris and shared layers and consumed unchanged; this fragment
  resolves only the sequential-ReLoC reachability representation, relational
  iteration progress and generic functional-lifting target described above.

## 5. Evidence and limits

### Builds, receipts and axiom census

- **Target build.** `lake build Compare.Iris.Rel Compare.Iris.SpecMachine`
  succeeded with both modules built fresh (`Built Compare.Iris.SpecMachine`,
  then `Built Compare.Iris.Rel`) and `Build completed successfully (269 jobs).`;
  the verbose build log contains no Lean `error` and no `sorry` diagnostic.
- **Whole-project build.** `lake build Compare` succeeded with
  `Build completed successfully (314 jobs).`; both the verbose replay log and
  the clean verbose log complete at 314 jobs with no Lean error or `sorry`
  diagnostics.
- **Proof receipts.** Both modules have receipts with provenance `fresh`,
  status `completed`, target `compare`, toolchain
  `leanprover/lean4:v4.35.0` and source digests matching the final module
  bytes: `288992c9e6ba1719ce06f2508d53a0890e7fddaa2327b5258ecab22fa8cf3d94`
  for `experiments/compare/Compare/Iris/SpecMachine.lean` and
  `c3f078baba8574a1cd2726a1a80a0cc1c9f5dd2144b0c7cf9b66e31ab8adcef6` for
  `experiments/compare/Compare/Iris/Rel.lean`, with build-log completion
  `Build completed successfully (269 jobs).`.
- **Axioms.** The per-theorem `#print axioms` reports cover 42 entries for
  `Compare/Iris/SpecMachine` (11 depend on no axioms, 31 depend only on
  `propext`, `Classical.choice` and `Quot.sound`) and 48 entries for
  `Compare/Iris/Rel` (4 depend on no axioms, 44 depend only on `propext`,
  `Classical.choice` and `Quot.sound`); no entry names `sorryAx` or an axiom
  outside `{propext, Classical.choice, Quot.sound}`. The private-theorem
  census over every `.thm` constant in both modules records 138 theorem
  constants (`69` in `SpecMachine.lean`: `67` public and `2` private; `69` in
  `Rel.lean`: `50` public and `19` private) with zero excess axioms and zero
  `sorryAx`.
- **Witness and control checks.** A separate Lean check importing both modules
  compiled 63 concrete `example` assertions with exit status 0. These cover
  the side-tagged distinct identity, reflexive/step/finite-run reachability and
  halting transport, token construction and authority, initialization
  properties, the `StepAccess`/`WithinFootprint`/`FramedOn` helpers, zero,
  single-step and finite-run right advances, `RightTerminal`, every `RelTrace`
  rule schema and sequencing lemma, `RelTraceF` framing with a framed predicate
  and the third resource, paired initialization, the `twoStmt` witness,
  `verified_run`, unary and abstract-call lifting, the W0/W1 abstract-call
  instantiation, client compatibility, unary totality/adequacy/both
  postconditions/right terminal extraction, directed and equality sufficient
  conditions, the odd-stretch `RelIterSim` instance and the return-only
  negative controls.
- **Source scan.** A grep over both modules for `sorry`, `admit`,
  `native_decide`, `axiom` and `set_option` returns no matches; the build logs
  contain zero `sorry` or error lines; the axiom and private-theorem audits
  report zero excess axioms and no `sorryAx`.

### Explicit non-claims and limits

- **No concurrent contextual refinement.** `Refines` is total, deterministic,
  sequential and restricted to the bounded source fragment; it is not a general
  concurrent contextual refinement relation. `Refines` yields the external
  comparison facts through `refines_adequate`/`refines_both_postconditions`,
  not the general `RelatedRuns` statement for arbitrary layouts and programs.
- **W0 and W1 instantiation scope.** `w0_abstract_call`, `w1_abstract_call`,
  `w1_refines`, `w1_refines_rev` and `w1_client_compatibility` quantify over
  placements `D` (or `D₁`, `D₂`) and inputs satisfying the frozen contract
  preconditions; inputs failing those preconditions are vacuous. `w0_abstract_call`
  asserts both W0 postconditions only, without a return-value equality; the
  W1 equality `r.v = t.v` is derived from the W1 postconditions forcing
  `.undef`. The frozen W1 contract and witness scope recorded in
  [the Iris loop rule and the W1 replacement](w1-iris.md) applies unchanged.
- **Witness scope.** `refines_twoStmt_witness` is a concrete instance at the
  frozen `twoStmt` program with `Mem.empty` inputs and result equality
  `r = t`, not a universal theorem for arbitrary programs. `refines_adequate`
  and `refines_right_terminal` quantify over related inputs of a given
  `Refines`; the `Refines` total clauses are the only unary totality supplied
  by the judgment.
- **Odd-stretch and W1 source-level witnesses.** `rel_iter_odd_stretch_witness`
  is an existential instance; its proof term constructs the `.seq .skip
  (.ret none)` program with a 1-step left stretch, a 2-step right advance and
  a measure dropping from 1 to 0. The frozen `w1_direct_stuttering` and
  `w1_direct_relational_odd` remain the source-level batched-versus-unary
  witnesses consumed unchanged; they are not re-proved or re-stated here.
- **No extra language or client machinery.** No second executable language,
  state model, memory model, evaluation relation, function pointer, opaque
  helper summary or linked FIFO client is added. The FIFO client and ring/
  shift replacement proofs are outside this fragment, and no compiler,
  lowering, runtime, wall-clock or benchmark claim is made.
- **Axiom and trust boundary.** Every theorem result depends only on axioms
  within `{propext, Classical.choice, Quot.sound}`; the Lean kernel and pinned
  `iris-lean` v4.35.0 dependency recorded in
  [the comparison package record](package.md) remain trusted boundaries, and
  the source-binding trust boundary of [the shared statements page](statements.md)
  is unchanged.
