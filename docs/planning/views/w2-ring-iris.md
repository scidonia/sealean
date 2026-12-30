# Iris FIFO Ring layout, replacement and checks

This page records the Ring layout proof, the Ring operation contracts and
witnesses, the layout-indexed replacement theorems over the two linked W2
programs, the pairwise public replacement laws and third-resource framing, the
distinguishing-head client counterexample, and the mutation and control checks
in:

- [`experiments/compare/Compare/Iris/Fifo/Ring.lean`](../../../experiments/compare/Compare/Iris/Fifo/Ring.lean);
- [`experiments/compare/Compare/Iris/Fifo/Replace.lean`](../../../experiments/compare/Compare/Iris/Fifo/Replace.lean);
- [`experiments/compare/Compare/Iris/Checks.lean`](../../../experiments/compare/Compare/Iris/Checks.lean).

The three modules form an isolated layer over SeaLean's existing C source
semantics, the frozen shared comparison foundation and the Iris relational
layer. They introduce no second executable language, state model, evaluation
relation or heap, and they import no `Compare.CTT` module. Every declaration
described here is in namespace `Compare.Iris`; names are unqualified in that
namespace while module paths remain `Compare.Iris.Fifo.*` and
`Compare.Iris.Checks`.

The page consumes unchanged the shared statements, low-level memory
vocabulary, workload descriptors, source bindings and emitted-program pins of
`Compare.Shared`, the specification machine, relational trace, `Refines`
judgment, generic unary lifting and abstract-operation/client rules of
`Compare.Iris.SpecMachine` and `Compare.Iris.Rel`, the abstract FIFO status,
list, representation, call-result, contract and client vocabulary and the
generic client theorems of `Compare.Iris.Fifo.Abstract`, the Shift layout and
operation development of `Compare.Iris.Fifo.Shift`, the shared client
signature, identities, linked proof, package and G3 freeze manifest of
`Compare.Iris.Fifo.Client`, and the existing third-resource vocabulary
`Compare.Iris.FramedOn` and `Compare.Iris.third_resource_preserved` in
`Compare.Iris.StateInterp` (imported through `Compare.Iris.Rel`). The Iris
layer is recorded in [the sequential ReLoC adaptation page](relo-adaptation.md),
[the Iris language page](iris-language.md), [the W0 Iris page](w0-iris.md),
[the W1 Iris page](w1-iris.md) and
[the Iris FIFO representation package and W2 Shift client page](w2-shift-iris.md);
the shared foundation is recorded in
[the frozen shared statements page](statements.md),
[the compiler differential harness page](differential.md) and
[the comparison package record](package.md). The CTT FIFO Ring development is
recorded in [the CTT FIFO Ring page](w2-ring-ctt.md) and
[the CTT FIFO page](w2-shift-ctt.md) for comparison in prose only; none of the
three modules imports it. The frozen fixture bytes and assembly rule are
recorded in [the comparison C fixtures](../../../experiments/compare/c/README.md).

## 1. Purpose, scope, trust boundaries and exact imports

### Modules and exact imports

`Compare.Iris.Fifo.Ring` in
`experiments/compare/Compare/Iris/Fifo/Ring.lean` defines the Ring helper and
public wrapper bodies and function terms, their lookup and body pins, the Ring
representation predicate `ringFifoRepAt`, its existential closure
`ringFifoRep` and its `FifoRep` record `w2RingFifoRep`, the fourteen Ring
layout/frame/bound laws, the nine helper `BodyRun` effects, the five wrapper
call effects, the source/destination operation interfaces and client interface
for `w2RingProg`, the four `Compare.Verified` wrapper operation targets, its
witness memory `ringWitnessMem`, its bad-capacity placement
`ringBadCapPlacement` and memory `ringBadCapMem`, the consumed shared
`w2PlacementWitness`, and the nine operation witness theorems. Its exact
imports are:

```lean
import Compare.Iris.Fifo.Abstract
import Compare.Shared.Statements
import Compare.Shared.LowLevel
import Compare.Shared.Workloads
import Compare.Shared.SourceBinding
import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun
import Sealean.C.Source.Compose
import Sealean.Contracts.Footprint
import Sealean.Contracts.Assertion
import Sealean.External.Compose
```

`Compare.Iris.Fifo.Replace` in
`experiments/compare/Compare/Iris/Fifo/Replace.lean` defines the layout-indexed
program, representation and client-interface selectors, the frozen Iris client
theorems applied through the actual linked entries of `w2ShiftProg` and
`w2RingProg` (`Refines` and `Compare.Run` transfer theorems), the pairwise
public replacement relation with its four ordered program pairings and its
reflexivity, symmetry and transitivity laws, the third-resource preservation
theorem over the existing `Compare.Iris.FramedOn` predicate, and the
distinguishing-head client counterexample and violated-premise theorem. It
does not define or redeclare `FramedOn` or `third_resource_preserved`; those
are consumed from `Compare.Iris.StateInterp` through `Compare.Iris.Rel`. Its
exact imports are:

```lean
import Compare.Iris.Fifo.Abstract
import Compare.Iris.Fifo.Shift
import Compare.Iris.Fifo.Client
import Compare.Iris.Fifo.Ring
import Compare.Iris.Rel
import Compare.Shared.Statements
import Compare.Shared.LowLevel
import Compare.Shared.Workloads
import Compare.Shared.SourceBinding
import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun
import Sealean.C.Source.Compose
import Sealean.Contracts.Footprint
import Sealean.Contracts.Assertion
import Sealean.External.Compose
```

`Compare.Iris.Checks` in `experiments/compare/Compare/Iris/Checks.lean`
defines the wrong-tail-index mutation and its memory, the 39 arm-local
type-ascription theorems matching frozen and headline statements, the N=3
mutation-rejection theorem and full-push and empty-pop controls, and the
`#print axioms` census for the three modules. Its exact imports are:

```lean
import Compare.Iris.Fifo.Abstract
import Compare.Iris.Fifo.Shift
import Compare.Iris.Fifo.Client
import Compare.Iris.Fifo.Ring
import Compare.Iris.Fifo.Replace
import Compare.Iris.Rel
import Compare.Shared.Statements
import Compare.Shared.LowLevel
import Compare.Shared.Workloads
import Compare.Shared.SourceBinding
import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun
import Sealean.C.Source.Compose
import Sealean.Contracts.Footprint
import Sealean.Contracts.Assertion
import Sealean.External.Compose
```

All three modules open `Compare`, `Sealean`, `Sealean.C.Source`,
`Sealean.Contracts` and `Sealean.External`. None of the three modules imports
`Compare.CTT` or mentions it; the root `Sealean` package, root Lake files, root
manifest, root toolchain file, shared comparison modules, CTT base modules,
fixtures, comparison scripts and G3 freeze manifest are not modified. The
three modules belong only to the isolated package under `experiments/compare/`.

### Frozen fixture bytes and assembly rule

The W2 Ring and Shift programs are the frozen shared emitted programs
`Compare.w2RingProg` and `Compare.w2ShiftProg`, generated by the
`candidateProgram` elaborator from `Sealean.C.Source.Candidate`, invoked by
`Compare.Shared.SourceBinding`, from the frozen C fixture bytes:

- `experiments/compare/c/w2/shift_impl.c` — Shift layout helpers and public
  wrappers;
- `experiments/compare/c/w2/ring_impl.c` — Ring layout helpers and public
  wrappers;
- `experiments/compare/c/w2/client.c` — the shared `fifo_transfer` client body
  (564 bytes, no typedef);
- `experiments/compare/c/w2/w2_shift.c` — the complete Shift translation unit;
- `experiments/compare/c/w2/w2_ring.c` — the complete Ring translation unit.

The complete multi-function units are exact byte concatenations, with
`client.c` appended verbatim after the implementation unit; from the
repository root:

```sh
cat experiments/compare/c/w2/shift_impl.c experiments/compare/c/w2/client.c > experiments/compare/c/w2/w2_shift.c
cat experiments/compare/c/w2/ring_impl.c experiments/compare/c/w2/client.c > experiments/compare/c/w2/w2_ring.c
```

`w2RingProg` emits `ring_fifo_init`, `ring_fifo_size`, `ring_fifo_push`,
`ring_fifo_pop`, then the shared public wrappers `fifo_init`, `fifo_size`,
`fifo_push`, `fifo_pop` and `fifo_transfer`. `w2ShiftProg` has the same order
with the `shift_fifo_*` helpers. The shared fixture bytes and their SHA-256
digests are recorded in
[the comparison C fixtures](../../../experiments/compare/c/README.md). The
frozen `Compare.Shared.Workloads` pins the client body, census, names,
call-target and helper-signature facts: `w2ClientExpectedBody`,
`Compare.w2_client_body_shift`, `Compare.w2_client_body_ring`,
`Compare.w2_client_ast_identical`, `Compare.w2Shift_census`,
`Compare.w2Ring_census`, `Compare.w2Shift_names`, `Compare.w2Ring_names`,
`Compare.w2Shift_call_targets`, `Compare.w2Ring_call_targets` and
`Compare.w2_helper_names_distinct`. `Compare.Shared.SourceBinding` pins the
emitted `w2ShiftProg` and `w2RingProg` programs (with `lookupSig?`) and the
admission witnesses `Compare.w2Shift_admission` / `Compare.w2Ring_admission`.
No new C fixture is added and no `candidateProgram` invocation is introduced
by these three modules.

### Scope and trust boundaries

- **Source semantics are consumed, not redefined.** Every definition, effect
  predicate, contract, body-run fact, call effect, replacement run and client
  theorem is stated over `Sealean.C.Source`, `Sealean.Contracts` and
  `Compare.Shared.Statements`: `Program`, `SFunc`, `SStmt`, `SCont`, `SState`,
  `SOutcome`, `SStep`, `SResume`, `SResumeRet`, `SRunN`, `SHaltsTo`,
  `initState`, `evalExpr`, `evalCond`, `evalArgs`, `evalAddr`, `storeLValue`,
  `castVal`, `bindParams`, `Env`, `Mem`, `MemVal`, `Chunk`, `Val`, `Fault`,
  `RetPass`, `BodyRun`, `sStep_call_body_run_some`, `bodyRun_halts` and
  `Compare.Run`. The footprint and word vocabulary — `WithinFootprint`,
  `FootprintSubset`, `Compare.word32`, `Compare.word32Val` and
  `Compare.wordAt` from `Compare.Shared.LowLevel`, with `Footprint` from
  `Sealean.Contracts` — is shared low-level vocabulary and is consumed rather
  than redeclared.
- **Shared FIFO and Iris vocabulary is consumed, not redeclared.**
  `Compare.fifoSize`, `Compare.fifoPush`, `Compare.fifoPop`,
  `Compare.fifoTransferAux`, `Compare.fifoTransfer`, `Compare.FifoStatus`
  with `code`/`ofCode`, `Compare.W2Op`, `Compare.w2OpSig`,
  `Compare.FifoLayout` with `FifoLayout.slotIndex`,
  `Compare.ring_slotIndex_lt`/`ring_next_lt`, `Compare.W2Placement`,
  `Compare.w2Shape`, `Compare.w2DataFootprint` and
  `Compare.w2ClientExpectedBody` come from the frozen shared modules. The
  abstract `FifoRep`, `FifoCallResult`, `FifoSourceOps`, `FifoDestOps`,
  `FifoClientInterface`, `FifoPackage`, effect predicates, `SequentialContract`
  wrappers `fifoInitContract`/`fifoSizeContract`/`fifoPushContract`/
  `fifoPopContract`/`fifoTransferContract`, client input/output wrappers
  `fifoClientInput`/`fifoClientOutput` and frozen client theorems
  `fifo_transfer_run` / `fifo_transfer_member` come from
  `Compare.Iris.Fifo.Abstract`. `Refines`, `UnarySpec`, `AbstractOp` and
  `ClientSpec` come unchanged from `Compare.Iris.SpecMachine` and
  `Compare.Iris.Rel`. `FramedOn` and `third_resource_preserved` are consumed
  unchanged from `Compare.Iris.StateInterp` through `Compare.Iris.Rel` and are
  not redeclared in `Replace.lean`. The public wrapper and helper entry names
  are the emitted names from the frozen unit bytes.
- **No second operational semantics, resource PCM or exception handling.**
  Faults are terminal non-returning `Fault` outcomes; call faults, indexing and
  store faults and `SResume` faults are not lifted into normal status values.
  The FIFO status codes are ordinary C `u32` return values, and well-formed
  operations are proved total and fault-free. `badCapacity` is a returned
  status value, not a fault. Ring operations use cyclic slot indexing rather
  than a shifting loop; their helper body runs are straight-line source
  executions. No second heap model, separating conjunction, PCM or CTT
  `CType`/`Proc`/`Package`/`PER` layer is introduced.
- **No compiler or lowering claim.** No statement asserts a C compiler, loader,
  LLVM, ABI or lowering correspondence. The shared source-binding trust
  boundary in [the shared statements page](statements.md) applies unchanged:
  emitted programs are kernel-checked source terms; separate compiled
  execution is outside this claim.
- **No full C type system and no FIFO `TWPFor` claim.** The assertions are
  semantic theorems over the named source functions and statement shapes, not
  a syntactic typing derivation or completeness theorem. The FIFO client and
  operation proofs land in `Compare.Verified`, `Refines`, `ClientSpec` and
  `Compare.Run`, not in the Iris `TWPFor` judgment; no `TWPFor`/`StateInterp`
  derivation is added for FIFO.
- **Capacity boundary.** `W2Placement.WellFormed cap` requires
  `0 < cap < 2^31`; capacity `0` is represented by `w2Shape 0` at the
  operation level so `badCapacity` is witnessed, and is not part of a
  `FifoRep` representation or a client precondition.
- **Replacement boundary.** Public replacement is defined over the two linked
  W2 programs `w2ShiftProg` and `w2RingProg`, one side per layout; no composite
  C program, mixed translation unit or new definition of `fifo_transfer` is
  introduced. The existing G3 freeze manifest and its 40 pinned path rows plus
  the self-excluded `Client.lean` (41 files) in `Compare.Iris.Fifo.Client`
  remain unchanged; the three modules and this page are outside that freeze
  path list.
- **Axiom policy.** Only `propext`, `Classical.choice` and `Quot.sound` are
  permitted; `sorryAx` is forbidden and no `sorry`, `admit`, `native_decide`
  or new `axiom` appears in the three modules.
- **Client AST boundary.** The shared client body is the frozen
  `w2ClientExpectedBody`, whose only calls are the public operations
  `fifo_size`, `fifo_pop` and `fifo_push`; the frozen client theorem sees only
  the abstract `FifoClientInterface` and the abstract queue lists. A client
  reading raw representation fields is outside that class, as section 5 shows.

## 2. Ring layout predicate and laws

### Emitted bodies, function terms and pins

The Ring helper and public wrapper bodies are transcribed from
`experiments/compare/c/w2/ring_impl.c` as exact `SStmt` terms:

- `ringFifoInitBody`: `if (cap == 0) return 3; ctrl[0] = 0; ctrl[1] = 0;
  return 0;`
- `ringFifoSizeBody`: `return ctrl[1];`
- `ringFifoPushBody`: `decl head := ctrl[0]; decl count := ctrl[1];
  decl idx := 0; if (cap == 0) return 3; if (count >= cap) return 1;
  idx = (head + count) % cap; slots[idx] = v; ctrl[1] = count + 1; return 0;`
- `ringFifoPopBody`: `decl head := ctrl[0]; decl count := ctrl[1];
  decl v := 0; if (cap == 0) return 3; if (count == 0) return 2;
  v = slots[head]; out[0] = v; ctrl[0] = (head + 1) % cap;
  ctrl[1] = count - 1; return 0;`
- `ringPublicInitBody`: `decl r := 0; r = ring_fifo_init(ctrl, cap); return r;`
- `ringPublicSizeBody`: `decl r := 0; r = ring_fifo_size(ctrl); return r;`
- `ringPublicPushBody`: `decl r := 0; r = ring_fifo_push(slots, ctrl, cap, v);
  return r;`
- `ringPublicPopBody`: `decl r := 0; r = ring_fifo_pop(slots, ctrl, cap, out);
  return r;`

All bodies use the frozen constructors `SStmt.seq`, `.decl`, `.assign`, `.ite`,
`.skip`, `.ret`, `.call`, `SLValue.var`/`.index`, `SExpr.var`/`.num`/`.index`/
`.arith`/`.cmp`, `SCmpOp.eq`/`.ge`, and `SArithOp.add`/`.sub`/`.mod`.
`SArithOp.mod` is used for both `% cap` expressions, matching
`Compare.w2Ring_census`'s `stmtHasModBy "cap"` shape. The push and pop helpers
declare and load `head` and `count` before testing `cap == 0`, so their
bad-capacity branches read both control words; the corresponding body-run
theorems require `w2CtrlReadable D m`. The Ring pop body is straight-line: it
reads `slots[head]`, writes `out[0]`, advances `ctrl[0]` to `(head + 1) % cap`
and decrements `ctrl[1]`, with no shifting loop and no clearing of the old head
slot.

The eight Ring function terms are:

- `ringFifoInitFunc` (`"ring_fifo_init"`, params `ctrl`, `cap`, return `u32`),
  `ringFifoSizeFunc` (`"ring_fifo_size"`, param `ctrl`),
  `ringFifoPushFunc` (`"ring_fifo_push"`, params `slots`, `ctrl`, `cap`, `v`),
  `ringFifoPopFunc` (`"ring_fifo_pop"`, params `slots`, `ctrl`, `cap`, `out`);
- `ringPublicInitFunc`, `ringPublicSizeFunc`, `ringPublicPushFunc` and
  `ringPublicPopFunc` using `w2InitParams`, `w2SizeParams`, `w2PushParams` and
  `w2PopParams` respectively, with names `"fifo_init"`, `"fifo_size"`,
  `"fifo_push"`, `"fifo_pop"` and the corresponding wrapper bodies.

The sixteen lookup and body pins are:

- lookup pins `w2Ring_ring_init_lookup`, `w2Ring_ring_size_lookup`,
  `w2Ring_ring_push_lookup`, `w2Ring_ring_pop_lookup`,
  `w2Ring_fifo_init_lookup`, `w2Ring_fifo_size_lookup`,
  `w2Ring_fifo_push_lookup`, `w2Ring_fifo_pop_lookup`;
- body pins `ring_fifo_init_body`, `ring_fifo_size_body`,
  `ring_fifo_push_body`, `ring_fifo_pop_body`, `ring_fifo_init_wrapper_body`,
  `ring_fifo_size_wrapper_body`, `ring_fifo_push_wrapper_body`,
  `ring_fifo_pop_wrapper_body`.

Each lookup pin equates `w2RingProg.lookup "<name>"` with the corresponding
function term, and each body pin equates `bodyOf w2RingProg "<name>"` with the
corresponding body term; all sixteen are proved by `rfl`.

### Ring representation predicate

The Ring representation fixes `ctrl[0] = head` with `head < cap`,
`ctrl[1] = q.length`, and places the logical queue element `q[j]` in the
cyclic physical slot
`FifoLayout.slotIndex .ring head j cap = (head + j) % cap` for every
`j < q.length`:

```lean
def ringFifoRepAt (D : W2Placement) (cap : Nat) (head : Nat)
    (q : List Nat) (m : Mem) : Prop :=
  D.WellFormed cap ∧ D.toPlacement.Valid m ∧ q.length ≤ cap ∧ head < cap ∧
  w2CtlHead m D = some head ∧ w2CtlCount m D = some q.length ∧
  (∀ j (hj : j < q.length),
    w2SlotWord m D (FifoLayout.slotIndex .ring head j cap) =
      some (q.get ⟨j, hj⟩))

def ringFifoRep (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem) : Prop :=
  ∃ head : Nat, ringFifoRepAt D cap head q m
```

Slots at unoccupied indices are unconstrained, so stale slot contents are
allowed. `ringFifoRep` existentially quantifies `head`, so clients see only the
abstract queue and the representation's `shape`, `frame` and `bounded` fields
carry no head value. The `FifoRep` record is:

```lean
def w2RingFifoRep : FifoRep :=
  { rep := ringFifoRep
    shape := fun D cap q m h => ringFifoRep_shape h
    frame := fun D cap q m m' F h hFp hdisj => ringFifoRep_frame h hFp hdisj
    bounded := fun D cap q m h => ringFifoRep_bounded h }
```

### Layout laws

The fourteen public layout laws state the shape and head facts, injectivity on
occupied indices, the wrap-around slot-index identity, safe tail insertion,
logical order after pop, stale-slot irrelevance, frame preservation and the
element bound:

```lean
theorem ringFifoRep_shape {D : W2Placement} {cap : Nat} {q : List Nat} {m : Mem}
    (h : ringFifoRep D cap q m) :
    D.WellFormed cap ∧ D.toPlacement.Valid m ∧ q.length ≤ cap

theorem ringFifoRep_head {D : W2Placement} {cap : Nat} {q : List Nat} {m : Mem}
    (h : ringFifoRep D cap q m) :
    ∃ head : Nat, head < cap ∧ w2CtlHead m D = some head ∧
      w2CtlCount m D = some q.length ∧
      (∀ j (hj : j < q.length),
        w2SlotWord m D (FifoLayout.slotIndex .ring head j cap) =
          some (q.get ⟨j, hj⟩))

theorem ring_slotIndex_injective {head cap j₁ j₂ : Nat}
    (hcap : 0 < cap) (hhead : head < cap)
    (h₁ : j₁ < cap) (h₂ : j₂ < cap)
    (heq : FifoLayout.slotIndex .ring head j₁ cap =
      FifoLayout.slotIndex .ring head j₂ cap) : j₁ = j₂

theorem ring_slotIndex_succ (head j cap : Nat) (hcap : 0 < cap) :
    FifoLayout.slotIndex .ring ((head + 1) % cap) j cap =
      FifoLayout.slotIndex .ring head (j + 1) cap

theorem ringFifoRepAt_slotIndex_lt {D : W2Placement} {cap head : Nat}
    {q : List Nat} {m : Mem} (h : ringFifoRepAt D cap head q m)
    {j : Nat} (hj : j < q.length) :
    FifoLayout.slotIndex .ring head j cap < cap

theorem ringFifoRepAt_slotIndex_injective {D : W2Placement} {cap head : Nat}
    {q : List Nat} {m : Mem} (h : ringFifoRepAt D cap head q m)
    {j₁ j₂ : Nat} (h₁ : j₁ < q.length) (h₂ : j₂ < q.length)
    (heq : FifoLayout.slotIndex .ring head j₁ cap =
      FifoLayout.slotIndex .ring head j₂ cap) : j₁ = j₂

theorem ringFifoRepAt_tail_lt {D : W2Placement} {cap head : Nat}
    {q : List Nat} {m : Mem} (h : ringFifoRepAt D cap head q m)
    (hlen : q.length < cap) :
    FifoLayout.slotIndex .ring head q.length cap < cap

theorem ringFifoRepAt_tail_unoccupied {D : W2Placement} {cap head : Nat}
    {q : List Nat} {m : Mem} (h : ringFifoRepAt D cap head q m)
    (hlen : q.length < cap) {j : Nat} (hj : j < q.length) :
    FifoLayout.slotIndex .ring head q.length cap ≠
      FifoLayout.slotIndex .ring head j cap
```

The tail index `(head + q.length) % cap` is in range by
`ringFifoRepAt_tail_lt` and differs from every occupied index by
`ringFifoRepAt_tail_unoccupied`. The push layout law therefore accepts a
memory with the same head, count `q.length + 1`, unchanged occupied slots and
the value `v` at the tail index:

```lean
theorem ringFifoRepAt_push_layout {D : W2Placement} {cap head : Nat}
    {q : List Nat} {m m' : Mem} {v : Nat}
    (h : ringFifoRepAt D cap head q m) (hlen : q.length < cap)
    (hvalid : D.toPlacement.Valid m')
    (hhead : w2CtlHead m' D = some head)
    (hcount : w2CtlCount m' D = some (q.length + 1))
    (hslots : ∀ j (hj : j < q.length),
      w2SlotWord m' D (FifoLayout.slotIndex .ring head j cap) =
        w2SlotWord m D (FifoLayout.slotIndex .ring head j cap))
    (htail : w2SlotWord m' D (FifoLayout.slotIndex .ring head q.length cap) = some v) :
    ringFifoRepAt D cap head (q ++ [v]) m'
```

The pop layout law advances the head with the wrap-around identity
`ring_slotIndex_succ` and shifts the logical indices by one; it constrains only
the new occupied indices and leaves the old head slot unconstrained:

```lean
theorem ringFifoRepAt_pop_layout {D : W2Placement} {cap head : Nat}
    {v : Nat} {rest : List Nat} {m m' : Mem}
    (h : ringFifoRepAt D cap head (v :: rest) m)
    (hvalid : D.toPlacement.Valid m')
    (hhead : w2CtlHead m' D = some ((head + 1) % cap))
    (hcount : w2CtlCount m' D = some rest.length)
    (hslots : ∀ j, j < rest.length →
      w2SlotWord m' D
          (FifoLayout.slotIndex .ring ((head + 1) % cap) j cap) =
        w2SlotWord m D (FifoLayout.slotIndex .ring head (j + 1) cap)) :
    ringFifoRepAt D cap ((head + 1) % cap) rest m'
```

Stale-slot irrelevance is stated directly: a memory that is valid, keeps head
and count, and agrees on the occupied indices still represents the same queue,
whatever the unoccupied slots hold:

```lean
theorem ringFifoRepAt_stale_irrelevant {D : W2Placement} {cap head : Nat}
    {q : List Nat} {m m' : Mem} (h : ringFifoRepAt D cap head q m)
    (hvalid : D.toPlacement.Valid m')
    (hhead : w2CtlHead m' D = some head)
    (hcount : w2CtlCount m' D = some q.length)
    (hslots : ∀ j (hj : j < q.length),
      w2SlotWord m' D (FifoLayout.slotIndex .ring head j cap) =
        w2SlotWord m D (FifoLayout.slotIndex .ring head j cap)) :
    ringFifoRepAt D cap head q m'

theorem ringFifoRepAt_frame {D : W2Placement} {cap head : Nat}
    {q : List Nat} {m m' : Mem} {F : Footprint}
    (h : ringFifoRepAt D cap head q m) (hFp : WithinFootprint m m' F)
    (hdisj : F.Disjoint (w2DataFootprint D)) :
    ringFifoRepAt D cap head q m'

theorem ringFifoRep_frame {D : W2Placement} {cap : Nat}
    {q : List Nat} {m m' : Mem} {F : Footprint}
    (h : ringFifoRep D cap q m) (hFp : WithinFootprint m m' F)
    (hdisj : F.Disjoint (w2DataFootprint D)) :
    ringFifoRep D cap q m'

theorem ringFifoRep_bounded {D : W2Placement} {cap : Nat}
    {q : List Nat} {m : Mem} (h : ringFifoRep D cap q m) :
    ∀ x ∈ q, x < 2 ^ 32
```

`ringFifoRepAt_slotIndex_lt` and `ringFifoRepAt_tail_lt` invoke the shared
`Compare.ring_slotIndex_lt`; `ringFifoRepAt_frame` preserves the occupied
control words and slot words under any footprint disjoint from
`w2DataFootprint D` (the union of the slots and control footprints).
`ringFifoRep_frame` lifts that to the existential `ringFifoRep`, and
`ringFifoRep_bounded` gives the element bound used by the abstract `FifoRep`
record.

## 3. Ring operation proofs and witnesses

### Helper body-run effects

There are nine public helper body-run theorems, each for an arbitrary
continuation `k` and stated over the actual `BodyRun` relation:

```lean
theorem ring_fifo_init_body_run_badCap
    (D : W2Placement) (m : Mem) (k : SCont)
    (hshape : w2Shape 0 D) (hvalid : D.toPlacement.Valid m) :
    BodyRun w2RingProg ringFifoInitFunc
      [.ptr D.ctrl.block D.ctrl.off, .int 0] m k (.int 3) m

theorem ring_fifo_init_body_run_ok
    (D : W2Placement) (cap : Nat) (m : Mem) (k : SCont)
    (hWF : D.WellFormed cap) (hvalid : D.toPlacement.Valid m) :
    ∃ m' : Mem,
      BodyRun w2RingProg ringFifoInitFunc
        [.ptr D.ctrl.block D.ctrl.off, .int (cap : Int)] m k (.int 0) m' ∧
      ringFifoRep D cap [] m' ∧ WithinFootprint m m' D.ctrl.footprint

theorem ring_fifo_size_body_run
    (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem) (k : SCont)
    (hrep : ringFifoRep D cap q m) :
    BodyRun w2RingProg ringFifoSizeFunc
      [.ptr D.ctrl.block D.ctrl.off] m k (.int (q.length : Int)) m

theorem ring_fifo_push_body_run_ok
    (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem)
    (k : SCont) (w : Nat)
    (hrep : ringFifoRep D cap q m) (hlt : q.length < cap) (hw : w < 2 ^ 32) :
    ∃ m' : Mem,
      BodyRun w2RingProg ringFifoPushFunc
        [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
         .int (cap : Int), .int (w : Int)] m k (.int 0) m' ∧
      ringFifoRep D cap (q ++ [w]) m' ∧
      WithinFootprint m m' (w2DataFootprint D)

theorem ring_fifo_push_body_run_full
    (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem)
    (k : SCont) (w : Nat)
    (hrep : ringFifoRep D cap q m) (hfull : cap ≤ q.length) :
    BodyRun w2RingProg ringFifoPushFunc
      [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
       .int (cap : Int), .int (w : Int)] m k (.int 1) m

theorem ring_fifo_push_body_run_badCap
    (D : W2Placement) (m : Mem) (k : SCont) (w : Nat)
    (hshape : w2Shape 0 D) (hvalid : D.toPlacement.Valid m)
    (hread : w2CtrlReadable D m) (hw : w < 2 ^ 32) :
    BodyRun w2RingProg ringFifoPushFunc
      [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
       .int 0, .int (w : Int)] m k (.int 3) m

theorem ring_fifo_pop_body_run_ok
    (D : W2Placement) (cap : Nat) (v : Nat) (restQ : List Nat)
    (m : Mem) (k : SCont)
    (hrep : ringFifoRep D cap (v :: restQ) m) :
    ∃ m' : Mem,
      BodyRun w2RingProg ringFifoPopFunc
        [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
         .int (cap : Int), .ptr D.tmp.block D.tmp.off] m k (.int 0) m' ∧
      ringFifoRep D cap restQ m' ∧ wordAt m' D.tmp = some v ∧
      WithinFootprint m m' ((w2DataFootprint D).union D.tmp.footprint)

theorem ring_fifo_pop_body_run_empty
    (D : W2Placement) (cap : Nat) (m : Mem) (k : SCont)
    (hrep : ringFifoRep D cap [] m) :
    BodyRun w2RingProg ringFifoPopFunc
      [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
       .int (cap : Int), .ptr D.tmp.block D.tmp.off] m k (.int 2) m

theorem ring_fifo_pop_body_run_badCap
    (D : W2Placement) (m : Mem) (k : SCont)
    (hshape : w2Shape 0 D) (hvalid : D.toPlacement.Valid m)
    (hread : w2CtrlReadable D m) :
    BodyRun w2RingProg ringFifoPopFunc
      [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
       .int 0, .ptr D.tmp.block D.tmp.off] m k (.int 3) m
```

The init bad-capacity branch returns `3` with unchanged memory under
`w2Shape 0 D` and valid memory; the init success branch writes `ctrl[0] = 0`
then `ctrl[1] = 0` and establishes an empty Ring queue at head `0` with
control-footprint confinement. The size branch returns the stored control
count `.int q.length` with unchanged memory; `q.length < 2^32` follows from
`q.length ≤ cap < 2^31`. The push success branch computes
`(head + count) % cap`, writes the tail slot and increments the count; the full
branch returns `.int 1` with unchanged memory (no value bound is required since
`v` is not written); the bad-capacity branch returns `.int 3` with unchanged
memory under the two control reads. The pop success branch reads
`slots[head]`, writes it to `out[0]`, advances the head by `(head + 1) % cap`
and decrements the count, without clearing the old head slot; the empty branch
returns `.int 2` with unchanged memory and leaves `out[0]` untouched; the
bad-capacity branch returns `.int 3` with unchanged memory.

A private strengthening of the successful pop run,
`ring_fifo_pop_body_run_ok_strong`, records that every slot word is preserved:

```lean
private theorem ring_fifo_pop_body_run_ok_strong
    (D : W2Placement) (cap : Nat) (v : Nat) (restQ : List Nat)
    (m : Mem) (k : SCont)
    (hrep : ringFifoRep D cap (v :: restQ) m) :
    ∃ m' : Mem,
      BodyRun w2RingProg ringFifoPopFunc
        [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
         .int (cap : Int), .ptr D.tmp.block D.tmp.off] m k (.int 0) m' ∧
      ringFifoRep D cap restQ m' ∧ wordAt m' D.tmp = some v ∧
      WithinFootprint m m' ((w2DataFootprint D).union D.tmp.footprint) ∧
      (∀ j, j < cap → w2SlotWord m' D j = w2SlotWord m D j)
```

The public witness `w2Ring_fifo_pop_ok_witness` uses this preservation
conjunct to state stale-slot preservation explicitly. The Ring pop body has no
loop, so its body run is proved by direct stepping through the actual
`SStep`/`SResume`/continuation machinery rather than by a loop rule.

### Wrapper call effects and operation interfaces

The wrapper body runs are built from the wrapper lookup and body pins and the
helper body runs under a continuation frame; the wrapper call effects use
`sStep_call_body_run_some` through a private Ring call-result helper and
argument-evaluation helpers. The five public wrapper call-effect theorems are:

- `w2Ring_fifo_size_call`: under `ringFifoRep D cap q m`,
  `env "dst_ctrl" = some (.ptr D.ctrl.block D.ctrl.off)` and
  `env "dst_cap" = some (.int (cap : Int))`,
  `FifoCallResult w2RingProg "fifo_size"
  [SExpr.var "dst_ctrl" (STy.ptr STy.u32)] "sz" env m retTy rest k
  (.int (q.length : Int)) m`.
- `w2Ring_fifo_push_call_ok`: under `ringFifoRep D cap q m`, the four
  placement-variable premises `dst_slots`, `dst_ctrl`, `dst_cap`, `tmp`,
  `q.length < cap`, `wordAt m D.tmp = some w` and `w < 2^32`, there is `m'`
  with `FifoCallResult w2RingProg "fifo_push"
  [SExpr.var "dst_slots" ..., SExpr.var "dst_ctrl" ...,
  SExpr.var "dst_cap" STy.u32,
  SExpr.index (SExpr.var "tmp" ...) (SExpr.num 0 STy.int) STy.u32]
  "st" env m retTy rest k (.int 0) m'`, `ringFifoRep D cap (q ++ [w]) m'` and
  `WithinFootprint m m' (w2DataFootprint D)`.
- `w2Ring_fifo_push_call_full`: the same premises with `cap ≤ q.length` yield
  `FifoCallResult ... (.int 1) m` with unchanged memory.
- `w2Ring_fifo_pop_call_ok`: under `ringFifoRep D cap (v :: restQ) m` and the
  four source placement-variable premises `src_slots`, `src_ctrl`, `src_cap`,
  `tmp`, there is `m'` with `FifoCallResult w2RingProg "fifo_pop"
  [SExpr.var "src_slots" ..., SExpr.var "src_ctrl" ...,
  SExpr.var "src_cap" STy.u32, SExpr.var "tmp" ...]
  "st" env m retTy rest k (.int 0) m'`, `ringFifoRep D cap restQ m'`,
  `wordAt m' D.tmp = some v`, `v < 2^32` and
  `WithinFootprint m m' ((w2DataFootprint D).union D.tmp.footprint)`.
- `w2Ring_fifo_pop_call_empty`: under `ringFifoRep D cap [] m` and the four
  source placement-variable premises, `FifoCallResult w2RingProg "fifo_pop"
  ... "st" env m retTy rest k (.int 2) m`.

The operation interface values for the Ring program are:

```lean
def w2Ring_fifo_source_ops : FifoSourceOps w2RingProg w2RingFifoRep :=
  { pop_ok_call := w2Ring_fifo_pop_call_ok
    pop_empty_call := w2Ring_fifo_pop_call_empty }

def w2Ring_fifo_dest_ops : FifoDestOps w2RingProg w2RingFifoRep :=
  { size_call := w2Ring_fifo_size_call
    push_ok_call := w2Ring_fifo_push_call_ok
    push_full_call := w2Ring_fifo_push_call_full }

def w2Ring_fifo_client_interface : FifoClientInterface w2RingProg :=
  { srcRep := w2RingFifoRep, dstRep := w2RingFifoRep,
    sourceOps := w2Ring_fifo_source_ops, destOps := w2Ring_fifo_dest_ops }
```

The push call effects cover success and full; the bad-capacity push branch is
handled in the wrapper operation target at `cap = 0`, where no `FifoRep`
exists. The pop call effects cover successful pop and empty; the bad-capacity
pop branch is likewise handled at the wrapper target.

### Wrapper operation targets

The four public wrapper operation targets are `Compare.Verified` contracts
over the actual Ring entries:

```lean
theorem w2Ring_fifo_init_verified (D : W2Placement) (cap : Nat) :
    Compare.Verified w2RingProg "fifo_init" (fifoInitContract w2RingFifoRep D cap)

theorem w2Ring_fifo_size_verified (D : W2Placement) (cap : Nat) :
    Compare.Verified w2RingProg "fifo_size" (fifoSizeContract w2RingFifoRep D cap)

theorem w2Ring_fifo_push_verified (D : W2Placement) (cap val : Nat) :
    Compare.Verified w2RingProg "fifo_push"
      (fifoPushContract w2RingFifoRep D cap val)

theorem w2Ring_fifo_pop_verified (D : W2Placement) (cap : Nat) :
    Compare.Verified w2RingProg "fifo_pop" (fifoPopContract w2RingFifoRep D cap)
```

These replace the CTT wrapper `CType.Member` theorems; no `CType`, `fifo*Type`,
`Proc`, `Package` or `PER` reference remains in the module. Each target is
proved with the Ring-local private helper `w2_verified_of_run`, which reduces
`Compare.Verified w2RingProg entry c` to totality/fault-freedom of a
`SHaltsTo` return, the contract post and footprint confinement, given empty
faults and assumptions. The wrap `w2_run_of_halts` constructs `Compare.Run`
from `SHaltsTo`, and the private `ring_prog_run_of_bodyRun` specializes it to
a `BodyRun` through `bodyRun_halts`; the concrete witness theorems use the
latter.

Each target introduces `args m hpre` and splits the contract precondition:

- **Init.** `fifoInitContract w2RingFifoRep D cap`'s precondition supplies the
  argument equality, `w2Shape cap D`, `D.toPlacement.Valid m` and
  `cap = 0 ∨ D.WellFormed cap`. At `cap = 0` it applies the init bad-capacity
  wrapper body run and returns `.int 3` with unchanged memory and
  `WithinFootprint.refl`. At nonzero it applies the init success body run to
  obtain return `.int 0`, an empty `ringFifoRep D cap []` and control-footprint
  confinement.
- **Size.** From the stored queue representation, applies the size wrapper
  body run and returns `.int q.length` with unchanged memory and empty
  footprint.
- **Push.** Splits on `cap = 0` for the push bad-capacity wrapper body run and
  status 3. Otherwise obtains the stored representative queue `q` and splits on
  `q.length < cap`: success uses the push success wrapper body run,
  `fifoPush_ok`, the extended Ring representation and data-footprint
  confinement; otherwise the full branch uses the push full wrapper body run,
  `fifoPush_full` and unchanged memory.
- **Pop.** Splits on `cap = 0` for the pop bad-capacity wrapper body run and
  status 3. Otherwise obtains the stored queue `q` and splits on `q = []`
  (empty branch via the pop empty wrapper body run, `fifoPop_empty`, status 2
  and unchanged memory) and `q = v :: restQ` (success branch via the pop
  success wrapper body run, `fifoPop_ok`, status 0, the `tmp` word and
  data-plus-`tmp` footprint).

Each target closes the `fifo*Contract` post by simplification; the wrapper body
runs themselves are the private helpers `w2RingFifoInit_body_run_badCap`/`_ok`,
`w2RingFifoSize_body_run`, `w2RingFifoPush_body_run_ok`/`_full`/`_badCap` and
`w2RingFifoPop_body_run_ok`/`_empty`/`_badCap`, built from the wrapper lookup
and body pins and the nine public helper body runs.

### Concrete operation witnesses and failure branches

`ringWitnessMem (head : Nat) (q : List Nat) (stale : Nat) : Mem` is a
three-slot placement memory on `w2PlacementWitness` whose block `1` is the
12-byte slot array, block `2` is the 8-byte control region and block `3` is a
4-byte zero scratch region, all writable, with `next = 4`. Control holds
`head` and `q.length`. For slot index `i ∈ {0, 1, 2}`, the word at byte offset
`4 * i` is the `u32` value

```
q.getD ((i + 3 - head) % 3) stale
```

Thus at `head = 2`, `q = [7, 8]`, `stale = 99`, the occupied indices
`FifoLayout.slotIndex .ring 2 0 3 = 2` and `FifoLayout.slotIndex .ring 2 1 3 = 0`
hold `7` and `8`, and the unoccupied slot `1` holds stale `99`; at `head = 1`,
`q = [7]`, slot `1` holds `7` and the other slots hold stale `99`. The public
witness-memory lemmas are:

```lean
theorem ringWitnessMem_rep (head : Nat) (q : List Nat) (stale : Nat)
    (hhead : head < 3) (hlen : q.length ≤ 3)
    (hb : ∀ x ∈ q, x < 2 ^ 32) (hs : stale < 2 ^ 32) :
    ringFifoRep w2PlacementWitness 3 q (ringWitnessMem head q stale)

theorem ringWitnessMem_head (head : Nat) (q : List Nat) (stale : Nat)
    (hhead : head < 3) (hlen : q.length ≤ 3) (hs : stale < 2 ^ 32) :
    w2CtlHead (ringWitnessMem head q stale) w2PlacementWitness = some head

theorem ringWitnessMem_count (head : Nat) (q : List Nat) (stale : Nat)
    (hhead : head < 3) (hlen : q.length ≤ 3) (hs : stale < 2 ^ 32) :
    w2CtlCount (ringWitnessMem head q stale) w2PlacementWitness = some q.length

theorem ringWitnessMem_slotWord (head : Nat) (q : List Nat) (stale : Nat)
    (hhead : head < 3) (hlen : q.length ≤ 3) (hb : ∀ x ∈ q, x < 2 ^ 32)
    (hs : stale < 2 ^ 32) (j : Nat) (hj : j < 3) :
    w2SlotWord (ringWitnessMem head q stale) w2PlacementWitness j =
      some (q.getD ((j + 3 - head) % 3) stale)
```

`ringBadCapPlacement` is
`{ slots := ⟨1, 0, 0⟩, ctrl := ⟨2, 0, 8⟩, tmp := ⟨3, 0, 4⟩ }` and
`ringBadCapMem` has block `1` with size `0`, block `2` zeroed for 8 bytes,
block `3` zeroed for 4 bytes and `next = 4`. The public lemmas
`ringBadCapPlacement_shape` and `ringBadCapMem_valid` establish
`w2Shape 0 ringBadCapPlacement` and
`ringBadCapPlacement.toPlacement.Valid ringBadCapMem`; control readability
for the capacity-0 push and pop branches is established by the private
`ringBadCapMem_ctrlReadable`. The concrete run witnesses are obtained through
the private `ring_prog_run_of_bodyRun` from the corresponding wrapper body
run.

All nine public operation witnesses are `Compare.Run w2RingProg ... res`
statements at capacity 3 (N=3), except the three `badCapacity` witnesses at
capacity 0 with `ringBadCapPlacement` and `ringBadCapMem`:

- `w2Ring_fifo_init_ok_witness`: `fifo_init` with
  `w2InitArgs w2PlacementWitness 3` from `ringWitnessMem 0 [] 99` returns
  `.int 0` and leaves a memory satisfying `ringFifoRep w2PlacementWitness 3
  []`.
- `w2Ring_fifo_init_badCap_witness`: `fifo_init` with
  `w2InitArgs ringBadCapPlacement 0` from `ringBadCapMem` returns `.int 3`
  with unchanged memory.
- `w2Ring_fifo_size_witness`: `fifo_size` with
  `w2SizeArgs w2PlacementWitness` from `ringWitnessMem 2 [7, 8] 99` returns
  `.int 2` with unchanged memory.
- `w2Ring_fifo_push_ok_witness`: `fifo_push` with
  `w2PushArgs w2PlacementWitness 3 9` from `ringWitnessMem 2 [7] 99` returns
  `.int 0` and a memory satisfying `ringFifoRep w2PlacementWitness 3 [7, 9]`;
  the tail index is `(2 + 1) % 3 = 0`, wrapping around from head 2 to slot 0.
- `w2Ring_fifo_push_full_witness`: `fifo_push` with
  `w2PushArgs w2PlacementWitness 3 10` from `ringWitnessMem 2 [7, 8, 9] 99`
  returns `.int 1`, leaves memory equal to `ringWitnessMem 2 [7, 8, 9] 99`
  and preserves `ringFifoRep w2PlacementWitness 3 [7, 8, 9]`.
- `w2Ring_fifo_push_badCap_witness`: `fifo_push` with
  `w2PushArgs ringBadCapPlacement 0 10` from `ringBadCapMem` returns
  `.int 3` with unchanged memory.
- `w2Ring_fifo_pop_ok_witness`: `fifo_pop` with
  `w2PopArgs w2PlacementWitness 3` from `ringWitnessMem 2 [7, 8] 99` returns
  `.int 0`, satisfies `ringFifoRep w2PlacementWitness 3 [8]` on the result
  memory, writes `wordAt res.mem w2PlacementWitness.tmp = some 7`, and
  preserves both stale slots: `w2SlotWord res.mem w2PlacementWitness 1 =
  some 99` (the unoccupied slot) and `w2SlotWord res.mem w2PlacementWitness 2 =
  some 7` (the old head slot 2 is left unchanged).
- `w2Ring_fifo_pop_empty_witness`: `fifo_pop` with
  `w2PopArgs w2PlacementWitness 3` from `ringWitnessMem 2 [] 99` returns
  `.int 2`, leaves memory equal to `ringWitnessMem 2 [] 99` and preserves
  `ringFifoRep w2PlacementWitness 3 []`.
- `w2Ring_fifo_pop_badCap_witness`: `fifo_pop` with
  `w2PopArgs ringBadCapPlacement 0` from `ringBadCapMem` returns `.int 3`
  with unchanged memory.

Thus every Ring operation branch is witnessed at the operation level:
`badCapacity` for init, push and pop at capacity 0; `full` for push at
capacity 3; `empty` for pop on an empty queue. The successful witnesses cover
returning status 0 of init, push and pop, size returning the stored count,
wrap-around tail insertion, and stale-slot preservation after pop.

## 4. Replacement and public replacement

### Layout-indexed programs, representations and interfaces

`Compare.Iris.Fifo.Replace` indexes the two linked W2 programs by the shared
`Compare.FifoLayout`:

```lean
noncomputable def w2LayoutProg : FifoLayout → Program
  | .shift => w2ShiftProg
  | .ring => w2RingProg

def w2LayoutRep : FifoLayout → FifoRep
  | .shift => w2ShiftFifoRep
  | .ring => w2RingFifoRep

def w2LayoutClientInterface : (L : FifoLayout) → FifoClientInterface (w2LayoutProg L)
  | .shift => w2Shift_fifo_client_interface
  | .ring => w2Ring_fifo_client_interface
```

`w2LayoutProg` selects the actual emitted programs; no composite program or
mixed translation unit is defined. `w2LayoutRep` selects the corresponding
frozen `FifoRep` record, and `w2LayoutClientInterface` selects the Shift or
Ring client interface for that program.

### Frozen transfer theorem through the linked entries

`w2_layout_transfer_refines` is the Iris `Refines` transfer theorem for a
single layout; it applies the frozen `fifo_transfer_member` to the actual
linked entry of `w2LayoutProg L`:

```lean
theorem w2_layout_transfer_refines (L : FifoLayout)
    (D : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ0 dstQ0 : List Nat) :
    Refines (w2LayoutProg L) (w2LayoutProg L) "fifo_transfer" "fifo_transfer"
      (fifoClientInput (w2LayoutClientInterface L) (w2LayoutClientInterface L)
        D D srcCap dstCap n srcQ0 dstQ0)
      (fifoClientOutput (w2LayoutClientInterface L) (w2LayoutClientInterface L)
        D D srcCap dstCap n srcQ0 dstQ0)
```

The proof case-splits on `L`: for `.shift` it invokes `fifo_transfer_member`
with `w2Shift_fifo_transfer_lookup`, the parameter/return/body equalities by
`rfl`, and `w2Shift_fifo_client_interface`; for `.ring` it invokes the same
theorem with `w2Ring_fifo_transfer_lookup` and
`w2Ring_fifo_client_interface`, and simplifies through `w2LayoutProg` and
`w2LayoutClientInterface`. Both sides are at the same layout and placement `D`;
no mixed-layout `Refines` claim is made.

`w2_layout_transfer_run` is the frozen source-run theorem for either layout,
stated with the abstract transfer result `fifoTransfer srcCap dstCap n srcQ0
dstQ0`:

```lean
theorem w2_layout_transfer_run (L : FifoLayout)
    (D : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ0 dstQ0 : List Nat) (m : Mem) (F : Footprint)
    (hD : D.WellFormed srcCap dstCap) (hn : n < 2 ^ 32)
    (hsrc : (w2LayoutRep L).rep D.srcPlacement srcCap srcQ0 m)
    (hdst : (w2LayoutRep L).rep D.dstPlacement dstCap dstQ0 m)
    (hF : ∀ l, l ∈ F → l ∉ D.toPlacement.writeFootprint) :
    let r := fifoTransfer srcCap dstCap n srcQ0 dstQ0;
    ∃ res : SourceResult,
      Compare.Run (w2LayoutProg L) "fifo_transfer"
        (w2TransferArgs D srcCap dstCap n) m res ∧
      res.v = .int (r.1 : Int) ∧
      (w2LayoutRep L).rep D.srcPlacement srcCap r.2.1 res.mem ∧
      (w2LayoutRep L).rep D.dstPlacement dstCap r.2.2 res.mem ∧
      WithinFootprint m res.mem (D.toPlacement.writeFootprint.union F) ∧
      ∀ l, l ∈ F → m.cell? l.block l.off = res.mem.cell? l.block l.off
```

The proof case-splits on `L` and applies the frozen `fifo_transfer_run`
directly to `w2ShiftProg` or `w2RingProg` with `w2ClientFunc`, the actual
lookup `w2Shift_fifo_transfer_lookup` or `w2Ring_fifo_transfer_lookup`, the
parameter/return/body equalities by `rfl`, and the layout's client interface.
No client proof is re-run or specialized by layout.

### Pairwise public replacement and four linked pairings

The public replacement relation compares two layouts on independent placements
and memories but the same abstract transfer input:

```lean
def PublicReplacement (L₁ L₂ : FifoLayout) : Prop :=
  ∀ (D₁ D₂ : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ0 dstQ0 : List Nat) (m₁ m₂ : Mem) (F : Footprint),
    D₁.WellFormed srcCap dstCap → D₂.WellFormed srcCap dstCap →
    n < 2 ^ 32 →
    (w2LayoutRep L₁).rep D₁.srcPlacement srcCap srcQ0 m₁ →
    (w2LayoutRep L₁).rep D₁.dstPlacement dstCap dstQ0 m₁ →
    (w2LayoutRep L₂).rep D₂.srcPlacement srcCap srcQ0 m₂ →
    (w2LayoutRep L₂).rep D₂.dstPlacement dstCap dstQ0 m₂ →
    (∀ l, l ∈ F → l ∉ D₁.toPlacement.writeFootprint) →
    (∀ l, l ∈ F → l ∉ D₂.toPlacement.writeFootprint) →
    let r := fifoTransfer srcCap dstCap n srcQ0 dstQ0;
    ∃ res₁ res₂ : SourceResult,
      Compare.Run (w2LayoutProg L₁) "fifo_transfer"
        (w2TransferArgs D₁ srcCap dstCap n) m₁ res₁ ∧
      Compare.Run (w2LayoutProg L₂) "fifo_transfer"
        (w2TransferArgs D₂ srcCap dstCap n) m₂ res₂ ∧
      res₁.v = .int (r.1 : Int) ∧ res₂.v = .int (r.1 : Int) ∧
      (w2LayoutRep L₁).rep D₁.srcPlacement srcCap r.2.1 res₁.mem ∧
      (w2LayoutRep L₁).rep D₁.dstPlacement dstCap r.2.2 res₁.mem ∧
      (w2LayoutRep L₂).rep D₂.srcPlacement srcCap r.2.1 res₂.mem ∧
      (w2LayoutRep L₂).rep D₂.dstPlacement dstCap r.2.2 res₂.mem ∧
      WithinFootprint m₁ res₁.mem (D₁.toPlacement.writeFootprint.union F) ∧
      WithinFootprint m₂ res₂.mem (D₂.toPlacement.writeFootprint.union F) ∧
      (∀ l, l ∈ F → m₁.cell? l.block l.off = res₁.mem.cell? l.block l.off) ∧
      (∀ l, l ∈ F → m₂.cell? l.block l.off = res₂.mem.cell? l.block l.off)
```

`w2_fifo_replacement_all (L₁ L₂) : PublicReplacement L₁ L₂` applies
`w2_layout_transfer_run` to both sides, so every ordered pair is proved through
the same frozen theorem over the actual linked entries. The four named linked
replacements are the ordered left/right program pairings:

```lean
theorem w2_shift_shift_replacement : PublicReplacement .shift .shift
theorem w2_shift_ring_replacement : PublicReplacement .shift .ring
theorem w2_ring_shift_replacement : PublicReplacement .ring .shift
theorem w2_ring_ring_replacement : PublicReplacement .ring .ring
```

The pairwise laws of the public replacement relation are:

```lean
theorem w2_public_replace_refl (L : FifoLayout) : PublicReplacement L L
theorem w2_public_replace_symm {L₁ L₂ : FifoLayout} (h : PublicReplacement L₁ L₂) :
    PublicReplacement L₂ L₁
theorem w2_public_replace_trans {L₁ L₂ L₃ : FifoLayout}
    (h₁ : PublicReplacement L₁ L₂) (h₂ : PublicReplacement L₂ L₃) :
    PublicReplacement L₁ L₃
```

Reflexivity is `w2_fifo_replacement_all L L`. Symmetry swaps the two
placements, memories and runs from `h`. Transitivity is proved by the
all-pairs theorem `w2_fifo_replacement_all L₁ L₃`; every pairing exposes the
same abstract transfer count and final queue lists under its own
representations. The relation is a compositional, equivalence-like replacement
relation on the two public implementations, not a general program-equivalence
or parametricity theorem. Each pair is an ordered left/right implementation
pairing of the two linked W2 programs; no new composite C source or mixed
translation unit is introduced.

### Third-resource framing over existing Iris vocabulary

The third-resource vocabulary is not redefined in `Replace.lean`.
`Compare.Iris.FramedOn` and `Compare.Iris.third_resource_preserved` already
exist in `experiments/compare/Compare/Iris/StateInterp.lean` and are imported
into `Replace` through `Compare.Iris.Rel`. Their real signatures are:

```lean
def FramedOn (P : Mem → Prop) (F : Footprint) : Prop :=
  ∀ m m', (∀ l ∈ F, m.cell? l.block l.off = m'.cell? l.block l.off) →
    m.next = m'.next → BlockShapeAgree m m' → (P m ↔ P m')

theorem third_resource_preserved {priv pub : Footprint} {snap σ : Mem}
    (hshape : HeapShape2 priv pub snap σ) {F : Footprint} {P : Mem → Prop}
    (hF : F.Disjoint priv) (hFpub : F.Disjoint pub) (hP : FramedOn P F) :
    P snap → P σ
```

`FramedOn` states that a memory predicate is invariant under changes agreeing
on cells in `F` and preserving `next` and block shapes;
`third_resource_preserved` is the existing Iris theorem relating two memories
through `HeapShape2` and a frame disjoint from both private and public
footprints. `Compare.Iris.Checks` ascribes the existing theorem through
`check_third_resource_preserved`, with its `HeapShape2` signature and existing
`FramedOn` predicate.

`replacement_third_resource` consumes the existing `FramedOn` predicate as its
third-resource hypothesis:

```lean
theorem replacement_third_resource
    (L₁ L₂ : FifoLayout) (D₁ D₂ : W2ClientPlacement)
    (srcCap dstCap n : Nat) (srcQ0 dstQ0 : List Nat)
    (m₁ m₂ : Mem) (F : Footprint) (P : Mem → Prop) (hP : FramedOn P F)
    (hD₁ : D₁.WellFormed srcCap dstCap) (hD₂ : D₂.WellFormed srcCap dstCap)
    (hn : n < 2 ^ 32)
    (hsrc₁ : (w2LayoutRep L₁).rep D₁.srcPlacement srcCap srcQ0 m₁)
    (hdst₁ : (w2LayoutRep L₁).rep D₁.dstPlacement dstCap dstQ0 m₁)
    (hsrc₂ : (w2LayoutRep L₂).rep D₂.srcPlacement srcCap srcQ0 m₂)
    (hdst₂ : (w2LayoutRep L₂).rep D₂.dstPlacement dstCap dstQ0 m₂)
    (hF₁ : ∀ l, l ∈ F → l ∉ D₁.toPlacement.writeFootprint)
    (hF₂ : ∀ l, l ∈ F → l ∉ D₂.toPlacement.writeFootprint)
    (hm₁ : P m₁) (hm₂ : P m₂) :
    let r := fifoTransfer srcCap dstCap n srcQ0 dstQ0;
    ∃ res₁ res₂ : SourceResult,
      Compare.Run (w2LayoutProg L₁) "fifo_transfer"
        (w2TransferArgs D₁ srcCap dstCap n) m₁ res₁ ∧
      Compare.Run (w2LayoutProg L₂) "fifo_transfer"
        (w2TransferArgs D₂ srcCap dstCap n) m₂ res₂ ∧
      res₁.v = .int (r.1 : Int) ∧ res₂.v = .int (r.1 : Int) ∧
      (w2LayoutRep L₁).rep D₁.srcPlacement srcCap r.2.1 res₁.mem ∧
      (w2LayoutRep L₁).rep D₁.dstPlacement dstCap r.2.2 res₁.mem ∧
      (w2LayoutRep L₂).rep D₂.srcPlacement srcCap r.2.1 res₂.mem ∧
      (w2LayoutRep L₂).rep D₂.dstPlacement dstCap r.2.2 res₂.mem ∧
      WithinFootprint m₁ res₁.mem (D₁.toPlacement.writeFootprint.union F) ∧
      WithinFootprint m₂ res₂.mem (D₂.toPlacement.writeFootprint.union F) ∧
      (∀ l, l ∈ F → m₁.cell? l.block l.off = res₁.mem.cell? l.block l.off) ∧
      (∀ l, l ∈ F → m₂.cell? l.block l.off = res₂.mem.cell? l.block l.off) ∧
      P res₁.mem ∧ P res₂.mem
```

The proof applies `w2_fifo_replacement_all` to obtain both runs and outcomes.
For each side, `WithinFootprint` supplies the `next` equality
(`hfp₁.1.2.1.symm`/`hfp₂.1.2.1.symm`) and `BlockShapeAgree`
(`hfp₁.1.2`/`hfp₂.1.2`), while the separate frame cell equalities
`heq₁`/`heq₂` (the `∀ l ∈ F → ...` conjuncts of the replacement conclusion)
give the cell-agreement premise of `hP`; applying the forward direction of
`hP` to `hm₁`/`hm₂` yields `P res₁.mem` and `P res₂.mem`. This is the
third-resource framing: a predicate framed on `F`, disjoint from both write
footprints, is preserved by each linked run on both sides. `Replace.lean` does
not define `FramedOn` or `third_resource_preserved`; it reuses the existing
StateInterp declarations and adds no PCM, separating conjunction or second
memory model.

## 5. Distinguishing-head client counterexample and violated premise

The Ring and Shift layouts store the same abstract queue with different raw
`head` positions. `HeadRelated` compares the two control heads directly:

```lean
def HeadRelated (D₁ D₂ : W2Placement) (m₁ m₂ : Mem) : Prop :=
  w2CtlHead m₁ D₁ = w2CtlHead m₂ D₂

def w2HeadClientBody : SStmt :=
  SStmt.ret (some (SExpr.index (SExpr.var "ctrl" (STy.ptr STy.u32))
    (SExpr.num 0 STy.int) STy.u32))
```

The concrete counterexample uses the same placement `w2PlacementWitness` and
capacity 3, with the abstract queue `[7]` in both layouts:

```lean
theorem head_client_counterexample :
    shiftFifoRep w2PlacementWitness 3 [7] (shiftWitnessMem [7]) ∧
    ringFifoRep w2PlacementWitness 3 [7] (ringWitnessMem 1 [7] 0) ∧
    w2CtlHead (shiftWitnessMem [7]) w2PlacementWitness = some 0 ∧
    w2CtlHead (ringWitnessMem 1 [7] 0) w2PlacementWitness = some 1 ∧
    ¬ HeadRelated w2PlacementWitness w2PlacementWitness
      (shiftWitnessMem [7]) (ringWitnessMem 1 [7] 0)
```

The Shift witness memory holds `head = 0` and the Ring witness memory holds
`head = 1`; both are valid representations of `[7]` at capacity 3, so raw head
values are not representation-invariant. The violated-premise theorem states
three consequences:

```lean
theorem head_reading_client_violates_premise :
    (¬ ∀ (D : W2Placement) (cap : Nat) (q : List Nat) (m₁ m₂ : Mem),
      shiftFifoRep D cap q m₁ → ringFifoRep D cap q m₂ →
        HeadRelated D D m₁ m₂) ∧
    w2HeadClientBody ≠ w2ClientExpectedBody ∧
    w2HeadClientBody.callSites = []
```

The violated premises are identified twice:

1. **Public client AST premise.** The frozen generic client theorem takes
   `hbody : client.body = w2ClientExpectedBody`. The body `w2HeadClientBody`
   is a single `return ctrl[0]` statement reading raw `head`; it has no call
   sites (`w2HeadClientBody.callSites = []`) and is not the shared client
   body, whose calls are only `fifo_size`, `fifo_pop` and `fifo_push`. A client
   reading `head` is therefore outside the public client class.
2. **Head transparency premise.** For a client reading `head` to be correct
   across layouts, one would need the universal premise
   `∀ D cap q m₁ m₂, shiftFifoRep D cap q m₁ → ringFifoRep D cap q m₂ →
   HeadRelated D D m₁ m₂` (head transparency / representation invariance).
   The counterexample falsifies it at `w2PlacementWitness`, capacity 3 and
   queue `[7]`, with heads `0` and `1`.

The public client is unaffected: `ringFifoRep` existentially hides the head,
`FifoRep` and `FifoClientInterface` expose only abstract queue lists, status
codes, call results and footprint envelopes, and the frozen client body
mentions no layout helper and reads no control field. The generic client
theorem's return-value relation is `fifoTransfer` over the abstract lists and
does not observe raw head values.

## 6. Mutation and controls

### N=3 wrong-tail-index mutation

`Compare.Iris.Checks` defines the mutant tail helper and its memory:

```lean
def ringWrongTailIndex (_head count _cap : Nat) : Nat := count

def ringWrongTailMem : Mem := ringWitnessMem 2 [7, 99] 9
```

The correct Ring tail index at `head = 2`, `count = 1`, `cap = 3` is
`FifoLayout.slotIndex .ring 2 1 3 = (2 + 1) % 3 = 0`. The mutant omits the
head and wrap-around and returns `count = 1`, which is still in range
(`1 < 3`), so the rejection is semantic rather than a bounds failure. The
mutant memory `ringWrongTailMem` is `ringWitnessMem 2 [7, 99] 9`: control head
`2`, count `2`, and slots `[99, 9, 7]` — the state after writing `9` at the
wrong index `1` instead of the correct tail `0` from `ringWitnessMem 2 [7] 99`.
The public rejection theorem states the correct and wrong indices, the
accepted correct memory and the rejected wrong memory together:

```lean
theorem ring_wrong_tail_mutation_rejected :
    FifoLayout.slotIndex .ring 2 1 3 = 0 ∧
    ringWrongTailIndex 2 1 3 = 1 ∧
    ringWrongTailIndex 2 1 3 < 3 ∧
    ringFifoRep w2PlacementWitness 3 [7, 9] (ringWitnessMem 2 [7, 9] 99) ∧
    w2SlotWord ringWrongTailMem w2PlacementWitness 0 = some 99 ∧
    w2SlotWord ringWrongTailMem w2PlacementWitness 1 = some 9 ∧
    w2SlotWord ringWrongTailMem w2PlacementWitness 2 = some 7 ∧
    w2SlotWord (ringWitnessMem 2 [7, 9] 99) w2PlacementWitness 0 = some 9 ∧
    ¬ ringFifoRep w2PlacementWitness 3 [7, 9] ringWrongTailMem
```

The proof of the negation forces the represented head to `2` from the control
head `some 2` via `ringFifoRep_head`, uses logical index `1`
(`slotIndex .ring 2 1 3 = 0`) requiring slot `0` to hold `9`, and contradicts
the concrete slot word `99` from `ringWitnessMem_slotWord`. The correct-tail
memory `ringWitnessMem 2 [7, 9] 99` has slot `0 = 9`, slot `1 = 99` and slot
`2 = 7`, and is accepted as a representation of `[7, 9]`. The correct-tail
push is also exercised by `w2Ring_fifo_push_ok_witness`, which writes `9` at
the wrap-around slot `0`.

### Full-push and empty-pop controls

Two positive controls at N=3, head 2 and stale 99 re-state the Ring
failure-branch witnesses directly as public `Compare.Run` controls:

```lean
theorem ring_full_push_control :
    ∃ res : SourceResult,
      Compare.Run w2RingProg "fifo_push"
        (w2PushArgs w2PlacementWitness 3 10)
        (ringWitnessMem 2 [7, 8, 9] 99) res ∧
      res.v = .int 1 ∧
      res.mem = ringWitnessMem 2 [7, 8, 9] 99 ∧
      ringFifoRep w2PlacementWitness 3 [7, 8, 9] res.mem

theorem ring_empty_pop_control :
    ∃ res : SourceResult,
      Compare.Run w2RingProg "fifo_pop"
        (w2PopArgs w2PlacementWitness 3)
        (ringWitnessMem 2 [] 99) res ∧
      res.v = .int 2 ∧
      res.mem = ringWitnessMem 2 [] 99 ∧
      ringFifoRep w2PlacementWitness 3 [] res.mem
```

The first shows that pushing `10` into a full capacity-3 Ring queue returns
status `1`, leaves memory unchanged and preserves the representation; the
second shows that popping an empty capacity-3 Ring queue returns status `2`,
leaves memory unchanged and preserves the representation.

### Arm-local type ascriptions and assumption report

`Checks.lean` contains 39 public `check_*` type-ascription theorems that copy
the frozen or headline binders and conclusions; 38 close by their named
theorem term, while `check_ring_wrong_tail_mutation_rejected` proves its
statement directly and `ring_wrong_tail_mutation_rejected` re-exports it.
They cover the frozen transfer `Refines` (`check_frozen_fifo_transfer_refines`,
ascribing Iris `fifo_transfer_member`) and frozen transfer run
(`check_frozen_fifo_transfer_run`, ascribing Iris `fifo_transfer_run`), the
layout and frame/bound laws, push/pop body runs, the four `Compare.Verified`
wrapper targets (`check_w2Ring_fifo_init_verified`,
`check_w2Ring_fifo_size_verified`, `check_w2Ring_fifo_push_verified`,
`check_w2Ring_fifo_pop_verified`), the two layout transfer theorems
(`check_w2_layout_transfer_refines`, `check_w2_layout_transfer_run`), the
all-pairs and four named pairings, reflexivity/symmetry/transitivity,
`check_replacement_third_resource` with the existing `FramedOn` predicate,
`check_third_resource_preserved` ascribing the existing Iris
`third_resource_preserved` with its `HeapShape2` signature, the head
counterexample and premise violation, and the mutation and control theorems.
None of the ascriptions uses `CType.Member` or `fifo*Type` vocabulary, and no
`FramedOn` or `third_resource_preserved` declaration is introduced by
`Replace` or `Checks`.

The `#print axioms` census has 123 reports over the three modules: one for
every public theorem (`63 + 13 + 42 = 118`) together with the five
proof-bearing interface definitions `w2RingFifoRep`,
`w2Ring_fifo_source_ops`, `w2Ring_fifo_dest_ops`,
`w2Ring_fifo_client_interface` and `w2LayoutClientInterface`. There is no
separate `#print axioms third_resource_preserved` line because that theorem is
an existing `StateInterp` declaration; it is covered by the
`check_third_resource_preserved` ascription. Every report is within
`{propext, Classical.choice, Quot.sound}` and none names `sorryAx`.

## 7. Deliberate differences from the CTT sibling and limits

The CTT FIFO Ring development recorded in
[the CTT FIFO Ring page](w2-ring-ctt.md) is not imported, required or depended
on by any of these modules; the comparison is in prose only. The adopted
patterns are the abstract queue list interface with concrete representation
predicates and operation tables, the client parameterized over an abstract
interface with two independently represented queues, a fixed and recorded
client interface/body, and complete axiom and failure records.

Deliberate differences from the CTT Ring sibling:

- **No CTT import and no CTT type or procedure layer.** None of the three
  modules imports or mentions `Compare.CTT`, and none uses `CType`, `Proc`,
  `Package`, `PER`, `OutputSpec`, `ObservationPolicy`, CTT `rules` or CTT
  `rule_loop`. The operation targets are `Compare.Verified` contracts
  (`fifoInitContract`, `fifoSizeContract`, `fifoPushContract`,
  `fifoPopContract`) and the generic relational client theorem
  `fifo_transfer_member` is an Iris `Refines` proposition; the CTT names
  `w2Ring_fifo_*_member` and `w2_layout_transfer_member` are not reproduced.
  The transfer theorems are `w2_layout_transfer_refines` (Iris `Refines`) and
  `w2_layout_transfer_run` (frozen `fifo_transfer_run`), not a CTT membership
  and `Compare.Run` pair.
- **Reused Iris framing vocabulary.** The CTT sibling declares `FramedOn` and
  `third_resource_preserved` in `Replace.lean`. Here `Replace.lean` does not
  redeclare them: it consumes the existing `Compare.Iris.FramedOn` and
  `Compare.Iris.third_resource_preserved` from `Compare.Iris.StateInterp`
  through `Compare.Iris.Rel`. `replacement_third_resource` takes the existing
  `FramedOn` predicate and derives `P` on both result memories from the
  `WithinFootprint` `next` and block-shape facts plus the frame cell equality;
  `Checks.lean` ascribes the existing `third_resource_preserved` through the
  shared `HeapShape2` signature.
- **Operation targets and call effects over `Compare.Verified`,
  `FifoCallResult` and `BodyRun`.** Ring helper calls are discharged through
  the abstract `BodyRun` effects and wrapper `FifoCallResult` call effects
  built from `sStep_call_body_run_some`, and the four wrapper targets are
  `Compare.Verified` theorems proved through the Ring-local private
  `w2_verified_of_run`/`w2_run_of_halts` helpers. The status and failure
  conventions are expressed by the abstract list laws, effect predicates and
  `SequentialContract` wrappers of `Compare.Iris.Fifo.Abstract`, not by CTT
  `CType` and `OutputSpec`/`ObservationPolicy` declarations.
- **Representation abstraction by `FifoRep` and existential head.** The Ring
  representation is the cyclic-indexed `ringFifoRepAt`/`ringFifoRep` over
  `FifoLayout.slotIndex .ring`, with stale unoccupied slots and an existentially
  hidden head, installed as the `FifoRep` record `w2RingFifoRep`; there is no
  sealed module object or CTT `CType` membership. The operation interfaces are
  the Lean records `FifoSourceOps`, `FifoDestOps` and `FifoClientInterface`;
  the two layouts are linked source function definitions
  (`shift_fifo_*` / `ring_fifo_*`) under shared public wrapper names and a
  shared `fifo_transfer` AST.
- **Client verified over actual linked calls through `Refines` and
  `ClientSpec`.** The shared `fifo_transfer` AST identity and the frozen
  client theorems are consumed from `Compare.Iris.Fifo.Client` and
  `Compare.Iris.Fifo.Abstract`; the layout-indexed transfer theorems apply the
  same frozen theorem to the actual linked entries of either program without
  re-proving the client. The distinguishing-head counterexample shows the
  abstraction boundary is real: raw `head` is not part of the public client
  interface, and a head-reading client violates both the public AST premise
  and the head-transparency premise.
- **Pair-level replacement over two linked programs.** `PublicReplacement` is
  defined over the four ordered pairings of `w2ShiftProg` and `w2RingProg`;
  each side is proved through the same frozen theorem over its actual
  `"fifo_transfer"` entry. No composite C program, mixed source/destination
  translation unit, or new `Program` definition of `fifo_transfer` operations
  is introduced.
- **No FIFO `TWPFor` claim.** No theorem states `TWPFor` for a FIFO operation
  or client. The existing `TWPFor`/`StateInterp`/`TWP`/`Loop` modules remain
  consumed unchanged through `Compare.Iris.Rel`; the Ring and replacement
  results land in `Compare.Verified`, `Refines`, `ClientSpec` and
  `Compare.Run`, and all statements are over SeaLean C's single source
  semantics and `Mem`, with no second operational semantics, heap or PCM.
- **No protocol or process vocabulary.** The modules and this page describe
  the repository's FIFO implementations, representation predicates, contracts,
  theorems and witnesses only; they do not introduce language-level protocols,
  commands, exceptions or a second executable semantics.

Scope limits carried by these differences: the capacity-zero rules are
operation-level witnesses only; stale slots are permitted in unoccupied Ring
indices and the representation does not require zeroing them; the Ring client
placement scope is the two-queue placement of `W2ClientPlacement`; and the
public replacement relation quantifies over the two layout values `.shift` and
`.ring`, not over arbitrary programs. Section 8 states the explicit non-claims
in full.

## 8. Evidence and public surface

### Build target and public declaration census

The three modules build in the isolated Lake package `experiments/compare`
under the pinned Lean `4.35.0` toolchain recorded in
[the comparison package record](package.md). The exact build target, run from
`experiments/compare`, is:

```sh
lake build Compare.Iris.Fifo.Ring Compare.Iris.Fifo.Replace Compare.Iris.Checks
```

The target builds successfully (`306` jobs). The module line counts are
`5373` for `Ring.lean`, `266` for `Replace.lean` and `558` for `Checks.lean`
(`6197` total). The public declaration census has `88` public declarations in
`Ring.lean` (`63` theorems and `25` definitions) and `186` private helpers;
`19` public declarations in `Replace.lean` (`13` theorems and `6`
definitions); and `44` public declarations in `Checks.lean` (`42` theorems and
`2` definitions). Private helpers are confined to `Ring.lean`, add no public
surface and contain no forbidden devices; their axiom dependencies propagate
to public callers.

**`Compare.Iris.Fifo.Ring` definitions (25):** `ringFifoInitBody`,
`ringFifoSizeBody`, `ringFifoPushBody`, `ringFifoPopBody`,
`ringPublicInitBody`, `ringPublicSizeBody`, `ringPublicPushBody`,
`ringPublicPopBody`, `ringFifoInitFunc`, `ringFifoSizeFunc`,
`ringFifoPushFunc`, `ringFifoPopFunc`, `ringPublicInitFunc`,
`ringPublicSizeFunc`, `ringPublicPushFunc`, `ringPublicPopFunc`,
`ringFifoRepAt`, `ringFifoRep`, `w2RingFifoRep`,
`w2Ring_fifo_source_ops`, `w2Ring_fifo_dest_ops`,
`w2Ring_fifo_client_interface`, `ringWitnessMem`, `ringBadCapPlacement`,
`ringBadCapMem`.

**`Compare.Iris.Fifo.Ring` theorems (63):** `w2Ring_ring_init_lookup`,
`w2Ring_ring_size_lookup`, `w2Ring_ring_push_lookup`,
`w2Ring_ring_pop_lookup`, `w2Ring_fifo_init_lookup`,
`w2Ring_fifo_size_lookup`, `w2Ring_fifo_push_lookup`,
`w2Ring_fifo_pop_lookup`, `ring_fifo_init_body`, `ring_fifo_size_body`,
`ring_fifo_push_body`, `ring_fifo_pop_body`,
`ring_fifo_init_wrapper_body`, `ring_fifo_size_wrapper_body`,
`ring_fifo_push_wrapper_body`, `ring_fifo_pop_wrapper_body`,
`ringFifoRep_shape`, `ringFifoRep_head`, `ring_slotIndex_injective`,
`ring_slotIndex_succ`, `ringFifoRepAt_slotIndex_lt`,
`ringFifoRepAt_slotIndex_injective`, `ringFifoRepAt_tail_lt`,
`ringFifoRepAt_tail_unoccupied`, `ringFifoRepAt_push_layout`,
`ringFifoRepAt_pop_layout`, `ringFifoRepAt_stale_irrelevant`,
`ringFifoRepAt_frame`, `ringFifoRep_frame`, `ringFifoRep_bounded`,
`ring_fifo_init_body_run_badCap`, `ring_fifo_init_body_run_ok`,
`ring_fifo_push_body_run_ok`, `ring_fifo_push_body_run_full`,
`ring_fifo_push_body_run_badCap`, `ring_fifo_pop_body_run_ok`,
`ring_fifo_pop_body_run_empty`, `ring_fifo_pop_body_run_badCap`,
`ring_fifo_size_body_run`, `w2Ring_fifo_size_call`,
`w2Ring_fifo_push_call_ok`, `w2Ring_fifo_push_call_full`,
`w2Ring_fifo_pop_call_ok`, `w2Ring_fifo_pop_call_empty`,
`w2Ring_fifo_init_verified`, `w2Ring_fifo_size_verified`,
`w2Ring_fifo_push_verified`, `w2Ring_fifo_pop_verified`,
`ringBadCapPlacement_shape`, `ringBadCapMem_valid`, `ringWitnessMem_rep`,
`ringWitnessMem_head`, `ringWitnessMem_count`, `ringWitnessMem_slotWord`,
`w2Ring_fifo_init_ok_witness`, `w2Ring_fifo_init_badCap_witness`,
`w2Ring_fifo_size_witness`, `w2Ring_fifo_push_ok_witness`,
`w2Ring_fifo_push_full_witness`, `w2Ring_fifo_push_badCap_witness`,
`w2Ring_fifo_pop_ok_witness`, `w2Ring_fifo_pop_empty_witness`,
`w2Ring_fifo_pop_badCap_witness`.

**`Compare.Iris.Fifo.Replace` definitions (6):** `w2LayoutProg`,
`w2LayoutRep`, `w2LayoutClientInterface`, `PublicReplacement`, `HeadRelated`,
`w2HeadClientBody`.

**`Compare.Iris.Fifo.Replace` theorems (13):**
`w2_layout_transfer_refines`, `w2_layout_transfer_run`,
`w2_fifo_replacement_all`, `w2_shift_shift_replacement`,
`w2_shift_ring_replacement`, `w2_ring_shift_replacement`,
`w2_ring_ring_replacement`, `w2_public_replace_refl`,
`w2_public_replace_symm`, `w2_public_replace_trans`,
`replacement_third_resource`, `head_client_counterexample`,
`head_reading_client_violates_premise`.

**`Compare.Iris.Checks` definitions (2):** `ringWrongTailIndex`,
`ringWrongTailMem`.

**`Compare.Iris.Checks` theorems (42):** the 39 ascription theorems
`check_frozen_fifo_transfer_refines`, `check_frozen_fifo_transfer_run`,
`check_ringFifoRep_shape`, `check_ringFifoRep_head`,
`check_ring_slotIndex_injective`, `check_ring_slotIndex_succ`,
`check_ringFifoRepAt_slotIndex_lt`,
`check_ringFifoRepAt_slotIndex_injective`, `check_ringFifoRepAt_tail_lt`,
`check_ringFifoRepAt_tail_unoccupied`,
`check_ringFifoRepAt_push_layout`, `check_ringFifoRepAt_pop_layout`,
`check_ringFifoRepAt_stale_irrelevant`, `check_ringFifoRepAt_frame`,
`check_ringFifoRep_frame`, `check_ringFifoRep_bounded`,
`check_ring_fifo_push_body_run_ok`, `check_ring_fifo_pop_body_run_ok`,
`check_w2Ring_fifo_init_verified`, `check_w2Ring_fifo_size_verified`,
`check_w2Ring_fifo_push_verified`, `check_w2Ring_fifo_pop_verified`,
`check_w2_layout_transfer_refines`, `check_w2_layout_transfer_run`,
`check_w2_fifo_replacement_all`, `check_w2_shift_shift_replacement`,
`check_w2_shift_ring_replacement`, `check_w2_ring_shift_replacement`,
`check_w2_ring_ring_replacement`, `check_w2_public_replace_refl`,
`check_w2_public_replace_symm`, `check_w2_public_replace_trans`,
`check_third_resource_preserved`, `check_replacement_third_resource`,
`check_head_client_counterexample`,
`check_head_reading_client_violates_premise`,
`check_ring_wrong_tail_mutation_rejected`,
`check_ring_full_push_control`, `check_ring_empty_pop_control`; together with
`ring_wrong_tail_mutation_rejected`, `ring_full_push_control` and
`ring_empty_pop_control`.

### Axioms, witnesses, forbidden devices and source hashes

The `#print axioms` census in `Checks.lean` contains `123` reports: one for
every public theorem in the three modules (`63 + 13 + 42 = 118`) together with
the five proof-bearing interface definitions `w2RingFifoRep`,
`w2Ring_fifo_source_ops`, `w2Ring_fifo_dest_ops`,
`w2Ring_fifo_client_interface` and `w2LayoutClientInterface`. Elaborating the
checks module under the pinned toolchain reports every declaration within the
allowed set `{propext, Classical.choice, Quot.sound}`, with no `sorryAx`. The
observed breakdown is: `16` declarations depend on no axioms (the sixteen Ring
lookup/body pins); `1` declaration depends on `propext` alone
(`check_third_resource_preserved`); `6` declarations depend on
`[propext, Quot.sound]` (`ring_slotIndex_injective`, `ring_slotIndex_succ`,
`ringBadCapPlacement_shape`, `ringBadCapMem_valid`, and the ascriptions
`check_ring_slotIndex_injective` and `check_ring_slotIndex_succ`); and the
remaining `100` depend on `[propext, Classical.choice, Quot.sound]`. No report
contains `sorryAx`.

A concrete witness check exercising the final modules elaborated and exited
with status `0`: examples for the Ring witness memory and representation;
`w2Shape 0 ringBadCapPlacement`, `ringBadCapPlacement.toPlacement.Valid
ringBadCapMem` and the `w2Ring_fifo_init_badCap_witness`,
`w2Ring_fifo_push_badCap_witness` and `w2Ring_fifo_pop_badCap_witness`
statements; all four `Compare.Verified` Ring targets; all four linked
replacements, reflexivity/symmetry/transitivity examples and a
`PublicReplacement` example; an example satisfying the existing
`Compare.Iris.FramedOn` predicate and a type ascription of
`check_third_resource_preserved`; the full `head_client_counterexample`
theorem and the full `head_reading_client_violates_premise` theorem; the N=3
mutation key conjuncts (correct index `0`, wrong helper index `1`, and
rejection of `ringWrongTailMem`); and the full `ring_full_push_control` and
`ring_empty_pop_control` statements.

From the repository root, the forbidden-device scan:

```sh
grep -nE '\b(sorry|admit|native_decide|axiom)\b' \
  experiments/compare/Compare/Iris/Fifo/Ring.lean \
  experiments/compare/Compare/Iris/Fifo/Replace.lean \
  experiments/compare/Compare/Iris/Checks.lean || true
```

produces no matches in the three modules: they contain no `sorry`, `admit`,
`native_decide` or `axiom`. The CTT import scan, also from the repository root:

```sh
grep -nE '^[[:space:]]*import[[:space:]].*Compare\.CTT' \
  experiments/compare/Compare/Iris/Fifo/Ring.lean \
  experiments/compare/Compare/Iris/Fifo/Replace.lean \
  experiments/compare/Compare/Iris/Checks.lean || true
```

also produces no matches; a broader search for `Compare.CTT` in the three
modules likewise produces no matches. None of the three modules imports
`Compare.CTT`; their import lists are exactly those in section 1.

The module source SHA-256 values for this freeze are:

- `Ring.lean`:
  `360da98444ff9b841252ba5d198bd0ce1e09fcaf88ffc847344278765c0a1961`;
- `Replace.lean`:
  `e2b9927e290bd2c606af360a17ff3202c33fc9ddc14141b9d2b390b3d0cad24b`;
- `Checks.lean`:
  `e70e6de9716ba7dd2e2518270418b429ab146bc02ecbd196e7d207879fe06dc5`.

No evidence file is stored in the repository.

### Explicit non-claims and limits

- **No compiler, loader, ABI, lowering or full C type system claim.** No
  compiler, loader, LLVM, ABI, lowering, runtime or performance correspondence
  is asserted; the operations, contracts and client theorems are over the
  emitted source terms and statement shapes, not a complete syntactic C type
  system. The shared source-binding trust boundary applies.
- **No second semantics, heap or PCM; no FIFO `TWPFor` and no concurrency.**
  Every statement is over SeaLean C `SState`, `SStep`, `SCont`, `SHaltsTo`,
  `Mem`, `WithinFootprint` and the frozen `Compare.Shared` FIFO vocabulary;
  faults are terminal and the FIFO status codes are ordinary `u32` return
  values. There is no separating conjunction, duplicated heap model or new
  evaluation relation. No FIFO `TWPFor` theorem is stated; the results land in
  `Compare.Verified`, `Refines`, `ClientSpec` and `Compare.Run`. No
  concurrency, weak memory, fork, scheduling, dynamic allocation, callbacks,
  addressable locals or general contextual refinement is claimed.
- **Capacity zero and well-formedness.** `W2Placement.WellFormed cap` requires
  `0 < cap < 2^31`. Capacity `0` is covered at the operation level by
  `w2Shape 0` and the init/push/pop bad-capacity witnesses returning status
  `3`; it is not part of a `FifoRep` representation or a client precondition.
  `FifoRep.shape` and `W2ClientPlacement.WellFormed` carry the positive bounded
  capacities used by the client theorem.
- **Client placement scope.** The client theorem fixes `n < 2^32`,
  well-formed positive `srcCap`/`dstCap`, pairwise disjoint slots/control
  regions with one shared scratch `tmp`, and source/destination
  representations. It does not claim behavior for overlapping placements,
  uninitialized memory or capacities `≥ 2^31`.
- **Ring representation and stale slots.** `ringFifoRepAt` constrains only the
  occupied cyclic indices `0 ≤ j < q.length`; unoccupied slots may hold
  arbitrary values. The representation does not claim zeroing or
  initialization of unoccupied slots, and pop does not clear the old head
  slot. The operation witnesses show concrete stale values preserved across
  pop.
- **Replacement is pair-level.** `PublicReplacement` relates the four ordered
  pairings of the two linked programs `w2ShiftProg` and `w2RingProg`; each side
  is verified by the same frozen theorem over its actual linked entry. It is
  not a general theorem about arbitrary programs, a composite C source program
  or a mixed translation unit. Its reflexivity, symmetry and transitivity laws
  hold for the `FifoLayout` values `.shift` and `.ring` through the
  layout-independent abstract transfer result. The layout transfer theorems
  relate a layout to itself at the same placement `D`.
- **Third-resource framing reuses existing vocabulary.** `replacement_third_resource`
  consumes the existing `Compare.Iris.FramedOn` and states preservation of a
  framed memory predicate on both result memories using the `WithinFootprint`
  next/shape facts and frame cell equality. `Replace.lean` does not define
  `FramedOn` or `third_resource_preserved`, and no PCM, separating conjunction
  or second memory model is added.
- **Distinguishing-head client boundary.** A client reading raw `head` is
  outside the frozen public client class and violates both the public AST
  premise and the head-transparency premise; the result does not claim that
  arbitrary representation-reading clients are correct or that head values
  are equal across layouts.
- **Manifest and fixture scope.** The existing G3 freeze manifest and its 40
  pinned path rows plus the self-excluded `Client.lean` (41 files) in
  `Compare.Iris.Fifo.Client` are unchanged; the three modules and this page are
  outside that freeze path list. No new C fixture is added, no `candidateProgram`
  invocation is introduced, and no comparison script or
  `experiments/compare/scripts/` file is changed. The fixture bytes remain those
  recorded in [the comparison C fixtures](../../../experiments/compare/c/README.md).
