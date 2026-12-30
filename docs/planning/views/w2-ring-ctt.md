# CTT FIFO Ring layout, replacement and checks

This page records the Ring layout proof, the Ring operation contracts and
witnesses, the layout-indexed replacement theorems over the two linked W2
programs, the pairwise public replacement laws and third-resource framing, the
distinguishing-head client counterexample, and the mutation and control checks
in:

- [`experiments/compare/Compare/CTT/Fifo/Ring.lean`](../../../experiments/compare/Compare/CTT/Fifo/Ring.lean);
- [`experiments/compare/Compare/CTT/Fifo/Replace.lean`](../../../experiments/compare/Compare/CTT/Fifo/Replace.lean);
- [`experiments/compare/Compare/CTT/Checks.lean`](../../../experiments/compare/Compare/CTT/Checks.lean).

The three modules form an isolated layer over SeaLean's existing C source
semantics and the frozen shared comparison foundation. They introduce no
second executable language, state model, evaluation relation or heap, and
they import no Iris module. Every declaration described here is in namespace
`Compare.CTT`; names are unqualified in that namespace while module paths
remain `Compare.CTT.Fifo.*` and `Compare.CTT.Checks`.

The page consumes unchanged the CTT procedure vocabulary in `Compare.CTT.PER`
and `Compare.CTT.Proc`, the CTT rules of `Compare.CTT.Rules`, the ghost-indexed
loop rule of `Compare.CTT.Loop`, the abstract FIFO vocabulary and client
theorems of `Compare.CTT.Fifo.Abstract`, the Shift development of
`Compare.CTT.Fifo.Shift`, the client identities and G3 freeze manifest of
`Compare.CTT.Fifo.Client`, and the shared statements, low-level memory
vocabulary, workload descriptors, source bindings and emitted-program pins of
`Compare.Shared`. The shared foundation is recorded in
[the frozen shared statements and source bindings page](statements.md),
[the W0 CTT page](w0-ctt.md), [the W1 CTT page](w1-ctt.md),
[the W2 Shift CTT page](w2-shift-ctt.md),
[the compiler differential harness page](differential.md) and
[the comparison package record](package.md). The frozen fixture bytes and
assembly rule are recorded in
[the comparison C fixtures](../../../experiments/compare/c/README.md).

## 1. Purpose, scope, trust boundaries and exact imports

### Modules and exact imports

`Compare.CTT.Fifo.Ring` in
`experiments/compare/Compare/CTT/Fifo/Ring.lean` defines the Ring helper and
public wrapper bodies and function terms, their lookup and body pins, the Ring
representation predicate and its `FifoRep` record, the Ring layout laws, the
nine helper `BodyRun` effects, the five wrapper call effects, the wrapper
operation `CType.Member` theorems, the source/destination operation interfaces
and client interface for `w2RingProg`, the concrete Ring witness placement and
memory, and the nine operation witnesses. Its exact imports are:

```lean
import Compare.CTT.Fifo.Abstract
import Compare.CTT.Loop
import Compare.CTT.Rules
import Compare.CTT.Proc
import Compare.CTT.PER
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

`Compare.CTT.Fifo.Replace` in
`experiments/compare/Compare/CTT/Fifo/Replace.lean` defines the layout-indexed
program, representation and client-interface selectors, the frozen client
theorem applied through the actual linked entries of `w2ShiftProg` and
`w2RingProg`, the pairwise public replacement relation with its four ordered
program pairings and its reflexivity, symmetry and transitivity laws, the
third framed resource vocabulary, and the distinguishing-head client
counterexample and violated-premise theorem. Its exact imports are:

```lean
import Compare.CTT.Fifo.Abstract
import Compare.CTT.Fifo.Shift
import Compare.CTT.Fifo.Client
import Compare.CTT.Fifo.Ring
import Compare.CTT.Loop
import Compare.CTT.Rules
import Compare.CTT.Proc
import Compare.CTT.PER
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

`Compare.CTT.Checks` in `experiments/compare/Compare/CTT/Checks.lean` defines
the wrong-tail-index mutation and its memory, the 39 arm-local type-ascription
theorems matching frozen and headline statements, the N=3 mutation-rejection
theorem and full-push and empty-pop controls, and the `#print axioms` census
for the three modules. Its exact imports are:

```lean
import Compare.CTT.Fifo.Abstract
import Compare.CTT.Fifo.Shift
import Compare.CTT.Fifo.Client
import Compare.CTT.Fifo.Ring
import Compare.CTT.Fifo.Replace
import Compare.CTT.Loop
import Compare.CTT.Rules
import Compare.CTT.Proc
import Compare.CTT.PER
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

None of the three modules imports `Iris` or `Compare.Iris`; the root `Sealean`
package, root Lake files, root manifest, root toolchain file, shared
comparison modules, CTT base modules, fixtures, comparison scripts and G3
manifest are not modified. The three modules belong only to the isolated
package under `experiments/compare/`.

### Frozen fixture bytes and assembly rule

The W2 Ring and Shift programs are the frozen shared emitted programs
`Compare.w2RingProg` and `Compare.w2ShiftProg`, generated by the
`candidateProgram` elaborator from `Sealean.C.Source.Candidate`, invoked by
`Compare.Shared.SourceBinding`, from the frozen C fixture bytes:

- `experiments/compare/c/w2/shift_impl.c` — Shift layout helpers and public
  wrappers;
- `experiments/compare/c/w2/ring_impl.c` — Ring layout helpers and public
  wrappers;
- `experiments/compare/c/w2/client.c` — the shared `fifo_transfer` client body;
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
frozen `Compare.Shared.Workloads` pins `w2ClientExpectedBody`,
`Compare.w2_client_body_shift`, `Compare.w2_client_body_ring`,
`Compare.w2_client_ast_identical`, `Compare.w2Shift_census`,
`Compare.w2Ring_census`, `Compare.w2Shift_names`, `Compare.w2Ring_names`,
`Compare.w2Shift_call_targets`, `Compare.w2Ring_call_targets`,
`Compare.w2_helper_names_distinct` and the admission witnesses
`Compare.w2Shift_admission` / `Compare.w2Ring_admission`. No new C fixture is
added and no `candidateProgram` invocation is introduced by these three
modules.

### Scope and trust boundaries

- **Source semantics are consumed, not redefined.** Every definition, effect
  predicate, CType, body-run fact, replacement run and client theorem is
  stated over `Sealean.C.Source` and `Sealean.Contracts`: `SState`, `SOutcome`,
  `SStep`, `SCont`, `SResume`, `SResumeRet`, `SRunN`, `SHaltsTo`, `initState`,
  `evalExpr`, `evalCond`, `evalArgs`, `evalAddr`, `storeLValue`, `castVal`,
  `bindParams`, `Env`, `Mem`, `Chunk`, `Fault`, `RetPass`, `BodyRun`,
  `sStep_call_body_run_some`, `rule_call`, `run_of_halts`, `Compare.Run`,
  `WithinFootprint`, `Footprint`, `FootprintSubset` and `Word`/`wordAt`.
- **Shared FIFO and CTT vocabulary is consumed, not redeclared.**
  `Compare.fifoSize`, `Compare.fifoPush`, `Compare.fifoPop`,
  `Compare.fifoTransferAux`, `Compare.fifoTransfer`, `Compare.FifoStatus`,
  `Compare.W2Op`, `Compare.w2OpSig`, `Compare.FifoLayout` with
  `FifoLayout.slotIndex` and `Compare.ring_slotIndex_lt`/`ring_next_lt`,
  `Compare.W2Placement`, `Compare.w2Shape`, `Compare.w2DataFootprint` and
  `Compare.w2ClientExpectedBody` come from the frozen shared modules. The
  abstract `FifoRep`, `FifoCallResult`, `FifoSourceOps`, `FifoDestOps`,
  `FifoClientInterface`, `FifoPackage`, effects, output specs, operation CTypes
  and frozen client theorems `fifo_transfer_member` / `fifo_transfer_run` come
  from `Compare.CTT.Fifo.Abstract`. The public wrapper and helper entry names
  are the emitted names from the frozen unit bytes.
- **No second operational semantics, resource PCM or exception handling.**
  Faults are terminal non-returning `Fault` outcomes; call faults, indexing and
  store faults and `SResume` faults are not lifted into normal status values.
  The FIFO status codes are ordinary C `u32` return values, and well-formed
  operations are proved total and fault-free. `badCapacity` is a returned
  status value, not a fault. Ring operations use cyclic slot indexing rather
  than a shifting loop; their body runs are straight-line source executions.
- **No compiler or lowering claim.** No statement asserts a C compiler,
  loader, LLVM, ABI or lowering correspondence. The shared source-binding trust
  boundary in [the shared statements page](statements.md) applies unchanged:
  emitted programs are kernel-checked source terms; separate compiled
  execution is outside this claim.
- **No full C type system.** The CTT memberships are semantic implications for
  the named source functions and statement shapes, not a syntactic typing
  derivation or completeness theorem. `Compare.CTT.Loop.rule_loop` and the CTT
  rules in `Compare.CTT.Rules` are consumed unchanged and coexist.
- **Capacity boundary.** `W2Placement.WellFormed cap` requires
  `0 < cap < 2^31`; capacity `0` is represented by `w2Shape 0` at the
  operation level so `badCapacity` is witnessed, and is not part of a
  `FifoRep` representation or a client precondition.
- **Replacement boundary.** Public replacement is defined over the two linked
  W2 programs `w2ShiftProg` and `w2RingProg`, one side per layout; no composite
  C program, mixed translation unit or new definition of `fifo_transfer` is
  introduced. The G3 freeze manifest and its 29 pinned files in
  `Compare.CTT.Fifo.Client` remain unchanged; the three modules and this page
  are outside that freeze path list.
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
`.arith`/`.cmp`, `SCmpOp.eq/ge`, and `SArithOp.add/sub/mod`. `SArithOp.mod` is used for
both `% cap` expressions, matching `Compare.w2Ring_census`'s
`stmtHasModBy "cap"` shape. The push and pop helpers declare and load `head`
and `count` before testing `cap == 0`, so their bad-capacity branches read both
control words; the corresponding body-run theorems require
`w2CtrlReadable D m`. The Ring pop body is straight-line: it reads
`slots[head]`, writes `out[0]`, advances `ctrl[0]` to `(head + 1) % cap` and
decrements `ctrl[1]`, with no shifting loop.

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
cyclic physical slot `FifoLayout.slotIndex .ring head j cap = (head + j) % cap`
for every `j < q.length`:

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

The public layout laws state the occupied-index range, injectivity on occupied
indices, safe tail insertion, logical order after pop, the wrap-around
slot-index identity, stale-slot irrelevance, and frame and bound laws. The
principal statements are:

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

The pop layout law advances the head with the wrap-around identity and shifts
the logical indices by one; it constrains only the new occupied indices and
leaves the old head slot unconstrained:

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

The frame laws preserve a Ring representation under any memory change confined
to a footprint disjoint from `w2DataFootprint D` (the union of the slots and
control footprints). `ringFifoRep_bounded` gives the element bound used by the
abstract `FifoRep` record.

## 3. Ring operation proofs and witnesses

### Helper body-run effects

There are nine public helper body-run theorems, each for an arbitrary
continuation `k` and stated over the actual `BodyRun` relation:

- **Init.**
  - `ring_fifo_init_body_run_badCap`: under `w2Shape 0 D` and
    `D.toPlacement.Valid m`, `BodyRun w2RingProg ringFifoInitFunc
    [.ptr D.ctrl.block D.ctrl.off, .int 0] m k (.int 3) m`; the body tests
    `cap == 0` first and returns `3` with unchanged memory.
  - `ring_fifo_init_body_run_ok`: under `D.WellFormed cap` and
    `D.toPlacement.Valid m`, there is `m'` with
    `BodyRun w2RingProg ringFifoInitFunc
    [.ptr D.ctrl.block D.ctrl.off, .int (cap : Int)] m k (.int 0) m'`,
    `ringFifoRep D cap [] m'` and
    `WithinFootprint m m' D.ctrl.footprint`; the body writes `ctrl[0] = 0`
    then `ctrl[1] = 0`, establishing an empty Ring queue at head `0`.
- **Size.**
  - `ring_fifo_size_body_run`: under `ringFifoRep D cap q m`,
    `BodyRun w2RingProg ringFifoSizeFunc
    [.ptr D.ctrl.block D.ctrl.off] m k (.int (q.length : Int)) m`; the body
    returns `ctrl[1]`, cast to `u32`, and `q.length < 2^32` since
    `q.length ≤ cap < 2^31`.
- **Push.**
  - `ring_fifo_push_body_run_ok`: under `ringFifoRep D cap q m`,
    `q.length < cap` and `w < 2^32`, there is `m'` with
    `BodyRun w2RingProg ringFifoPushFunc
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int (cap : Int), .int (w : Int)] m k (.int 0) m'`,
    `ringFifoRep D cap (q ++ [w]) m'` and
    `WithinFootprint m m' (w2DataFootprint D)`; the body computes
    `(head + count) % cap`, writes the tail slot and increments the count.
  - `ring_fifo_push_body_run_full`: under `ringFifoRep D cap q m` and
    `cap ≤ q.length`, the helper returns `.int 1` with unchanged memory.
  - `ring_fifo_push_body_run_badCap`: under `w2Shape 0 D`,
    `D.toPlacement.Valid m`, `w2CtrlReadable D m` and `w < 2^32`, the helper
    returns `.int 3` with unchanged memory; both control reads precede the
    capacity test.
- **Pop.**
  - `ring_fifo_pop_body_run_ok`: under `ringFifoRep D cap (v :: restQ) m`,
    there is `m'` with `BodyRun w2RingProg ringFifoPopFunc
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int (cap : Int), .ptr D.tmp.block D.tmp.off] m k (.int 0) m'`,
    `ringFifoRep D cap restQ m'`, `wordAt m' D.tmp = some v` and
    `WithinFootprint m m' ((w2DataFootprint D).union D.tmp.footprint)`. The
    body reads `slots[head]`, writes it to `out[0]`, advances the head by
    `(head + 1) % cap` and decrements the count; it does not clear the old
    head slot.
  - `ring_fifo_pop_body_run_empty`: under `ringFifoRep D cap [] m`, the
    helper returns `.int 2` with unchanged memory and leaves `out[0]`
    untouched.
  - `ring_fifo_pop_body_run_badCap`: under `w2Shape 0 D`,
    `D.toPlacement.Valid m` and `w2CtrlReadable D m`, the helper returns
    `.int 3` with unchanged memory.

A private strengthening of the successful pop run records that every slot
word is preserved (`∀ j, j < cap → w2SlotWord m' D j = w2SlotWord m D j`);
the public witness `w2Ring_fifo_pop_ok_witness` uses it to state stale-slot
preservation explicitly. The Ring pop body has no loop, so its body run is
proved by direct stepping through the actual `SStep`/`SResume`/
continuation machinery rather than by `rule_loop`.

### Wrapper call effects and operation interfaces

The wrapper body runs are built from the wrapper lookup and body pins and the
helper body runs under a continuation frame, and the client-call effects are
obtained with `sStep_call_body_run_some` (the same machinery as `rule_call`)
through the private shared call-result helper. The five public wrapper
call-effect theorems are:

- `w2Ring_fifo_size_call`: under `ringFifoRep D cap q m`, `dst_ctrl`
  pointing to `D.ctrl` and `dst_cap = cap`,
  `FifoCallResult w2RingProg "fifo_size" [SExpr.var "dst_ctrl" ...] "sz"
  env m retTy rest k (.int (q.length : Int)) m`.
- `w2Ring_fifo_push_call_ok`: under `ringFifoRep D cap q m`, the four
  placement variable premises (`dst_slots`, `dst_ctrl`, `dst_cap`, `tmp`),
  `q.length < cap`, `wordAt m D.tmp = some w` and `w < 2^32`, there is `m'`
  with `FifoCallResult ... "fifo_push" [dst_slots, dst_ctrl, dst_cap, tmp[0]]
  "st" ... (.int 0) m'`, `ringFifoRep D cap (q ++ [w]) m'` and
  `WithinFootprint m m' (w2DataFootprint D)`.
- `w2Ring_fifo_push_call_full`: the same premises with `cap ≤ q.length` yield
  `FifoCallResult ... (.int 1) m` with unchanged memory.
- `w2Ring_fifo_pop_call_ok`: under `ringFifoRep D cap (v :: restQ) m` and
  the four source placement variable premises (`src_slots`, `src_ctrl`,
  `src_cap`, `tmp`), there is `m'` with
  `FifoCallResult ... "fifo_pop" [src_slots, src_ctrl, src_cap, tmp] "st"
  ... (.int 0) m'`, `ringFifoRep D cap restQ m'`,
  `wordAt m' D.tmp = some v`, `v < 2^32` and
  `WithinFootprint m m' ((w2DataFootprint D).union D.tmp.footprint)`.
- `w2Ring_fifo_pop_call_empty`: under `ringFifoRep D cap [] m` and the source
  variable premises, `FifoCallResult ... "fifo_pop" ... (.int 2) m`.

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
handled in the wrapper CType membership at `cap = 0`, where no `FifoRep`
exists. The pop call effects cover successful pop and empty; the bad-capacity
pop branch is likewise handled at the wrapper membership.

### Wrapper operation CType memberships

The four public wrapper memberships prove the exact operation effects as
`CType.Member` at the wrapper entries:

- `w2Ring_fifo_init_member`: from `fifoInitType w2RingFifoRep D cap .pre` at
  `initState ringPublicInitFunc w2RingProg (w2InitArgs D cap) m`, proves the
  same `CType.Member`. It splits on `cap = 0 ∨ D.WellFormed cap`: at
  `cap = 0` it applies the init bad-capacity body run and the bad-capacity
  effect branch (`return 3`, unchanged memory); at nonzero it obtains
  `D.WellFormed cap` and applies the init success body run to obtain return 0,
  `ringFifoRep D cap [] m'` and control-footprint confinement.
- `w2Ring_fifo_size_member`: from `fifoSizeType .pre`, applies the size body
  run and proves return `.int q.length`, unchanged memory and empty footprint.
- `w2Ring_fifo_push_member`: from `fifoPushType .pre`, splits on `cap = 0`
  for the push bad-capacity body run and effect status 3, or a stored
  representative queue `q`. In the nonzero branch it splits on
  `q.length < cap`: success uses the push success body run, the `fifoPush_ok`
  law, rep extension (`ringFifoRepAt_push_layout`) and data-footprint
  confinement; otherwise the full branch uses the push full body run, the
  `fifoPush_full` law and unchanged memory.
- `w2Ring_fifo_pop_member`: from `fifoPopType .pre`, splits on `cap = 0` for
  the pop bad-capacity body run and status 3, or a stored queue `q`; then
  splits `q` into `[]` (empty branch via the pop empty body run,
  `fifoPop_empty`, status 2, unchanged memory) and `v :: restQ` (success
  branch via the pop success body run, `fifoPop_ok`, status 0, `tmp` word and
  data-plus-tmp footprint).

Each membership starts with the wrapper's initial `r = 0` declaration and the
helper call through the actual continuation, returns through the wrapper body
run, and closes the `CType.Member` with `SHaltsTo`, the effect predicate and
footprint confinement.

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
`slotIndex .ring 2 0 3 = 2` and `slotIndex .ring 2 1 3 = 0` hold `7` and `8`,
and the unoccupied slot `1` holds stale `99`; at `head = 1`, `q = [7]`, slot
`1` holds `7` and the other slots hold stale `99`. The public witness-memory
lemmas are:

- `ringWitnessMem_rep`: under `head < 3`, `q.length ≤ 3`, all elements of `q`
  below `2^32` and `stale < 2^32`,
  `ringFifoRep w2PlacementWitness 3 q (ringWitnessMem head q stale)`.
- `ringWitnessMem_head`, `ringWitnessMem_count` and
  `ringWitnessMem_slotWord` expose the control head, control count and the
  word at each of the three slot indices.

`ringBadCapPlacement` is `{ slots := ⟨1, 0, 0⟩, ctrl := ⟨2, 0, 8⟩,
tmp := ⟨3, 0, 4⟩ }` and `ringBadCapMem` has block `1` with size `0`, block `2`
zeroed for 8 bytes, block `3` zeroed for 4 bytes and `next = 4`. The public
lemmas `ringBadCapPlacement_shape` and `ringBadCapMem_valid` establish
`w2Shape 0 ringBadCapPlacement` and
`ringBadCapPlacement.toPlacement.Valid ringBadCapMem`; control readability
for the capacity-0 push and pop branches is established by a private lemma.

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
  some 99` and `w2SlotWord res.mem w2PlacementWitness 2 = some 7` (the old
  head slot 2 is left unchanged).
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

`Compare.CTT.Fifo.Replace` indexes the two linked W2 programs by the shared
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

`w2_layout_transfer_member` and `w2_layout_transfer_run` case-split on the
layout `L` and apply the frozen `fifo_transfer_member` and
`fifo_transfer_run` directly to `w2ShiftProg` or `w2RingProg`. Each branch
uses the actual shared client function `w2ClientFunc`, the frozen lookup
`w2Shift_fifo_transfer_lookup` or `w2Ring_fifo_transfer_lookup`, the
parameter, return and body equalities by `rfl`, and the corresponding client
interface `w2Shift_fifo_client_interface` or
`w2Ring_fifo_client_interface`. No client proof is re-run or specialized by
layout.

`w2_layout_transfer_member` has the type

```lean
theorem w2_layout_transfer_member (L : FifoLayout)
    (D : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ0 dstQ0 : List Nat) (m : Mem)
    (hD : D.WellFormed srcCap dstCap) (hn : n < 2 ^ 32)
    (hsrc : (w2LayoutRep L).rep D.srcPlacement srcCap srcQ0 m)
    (hdst : (w2LayoutRep L).rep D.dstPlacement dstCap dstQ0 m) :
    (fifoTransferType (w2LayoutRep L) (w2LayoutRep L) D srcCap dstCap n
      srcQ0 dstQ0).Member
      (initState w2ClientFunc (w2LayoutProg L)
        (w2TransferArgs D srcCap dstCap n) m)
```

and `w2_layout_transfer_run` has the same premises plus a disjoint frame `F`
and concludes that the linked program has a `Compare.Run` witness returning
`.int (fifoTransfer srcCap dstCap n srcQ0 dstQ0).1`, with both source and
destination `w2LayoutRep L` representations for the abstract transfer result,
footprint confinement to `D.toPlacement.writeFootprint.union F`, and cell
agreement on `F`.

### Pairwise public replacement and four linked pairings

The public replacement relation compares two layouts on independent
placements and memories but the same abstract transfer input:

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
`w2_layout_transfer_run` to both sides, so every pair is proved through the
same frozen theorem over the actual linked entries. The four named linked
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
placements, memories and runs from `h`. Transitivity composes the public
outcome equalities through the layout-independent `fifoTransfer` result and is
proved by the all-pairs theorem `w2_fifo_replacement_all L₁ L₃`; every pairing
exposes the same abstract transfer count and final queue lists under its own
representations. The relation is a compositional, equivalence-like replacement
relation on the two public implementations, not a general program-equivalence
or parametricity theorem. Each pair is an ordered left/right implementation
pairing of the two linked W2 programs; no new composite C source or mixed
translation unit is introduced.

### Third framed resource

The third-resource vocabulary is a predicate on memory preserved by changes
outside a footprint:

```lean
def FramedOn (P : Mem → Prop) (F : Footprint) : Prop :=
  ∀ m m', (∀ l, l ∈ F → m.cell? l.block l.off = m'.cell? l.block l.off) →
    P m → P m'

theorem third_resource_preserved {P : Mem → Prop} {F : Footprint} {m m' : Mem}
    (hP : FramedOn P F)
    (heq : ∀ l, l ∈ F → m.cell? l.block l.off = m'.cell? l.block l.off)
    (hm : P m) : P m'
```

`replacement_third_resource` takes two layouts, two placements, a shared frame
`F` disjoint from both `D₁.toPlacement.writeFootprint` and
`D₂.toPlacement.writeFootprint`, a predicate `P` framed on `F`, and initial
`P m₁`, `P m₂`. It applies `w2_fifo_replacement_all` and uses the cell-equality
conjunct of both sides plus `FramedOn` to conclude `P res₁.mem` and
`P res₂.mem` beside the full replacement conclusion (both runs, abstract
counts, both representations, footprint confinement and frame agreement). This
is the third-resource framing: a predicate on memory outside both write
footprints is preserved by each linked run. It reuses the simple `Mem` cell
predicate and `Footprint` vocabulary; it adds no PCM, separating conjunction
or second memory model.

## 5. Distinguishing-head client counterexample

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
   `hbody : client.body = w2ClientExpectedBody`. The body
   `w2HeadClientBody` is a single `return ctrl[0]` statement reading raw
   `head`; it has no call sites (`w2HeadClientBody.callSites = []`) and is not
   the shared client body, whose calls are only `fifo_size`, `fifo_pop` and
   `fifo_push`. A client reading `head` is therefore outside the public client
   class.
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

`Compare.CTT.Checks` defines the mutant tail helper and its memory:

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
head `some 2`, uses logical index `1` (`slotIndex .ring 2 1 3 = 0`) requiring
slot `0` to hold `9`, and contradicts the concrete slot word `99` from
`ringWitnessMem_slotWord`. The correct-tail memory `ringWitnessMem 2 [7, 9] 99`
has slot `0 = 9`, `slot 1 = 99` and `slot 2 = 7`, and is accepted as a
representation of `[7, 9]`. The correct-tail push is also exercised by
`w2Ring_fifo_push_ok_witness`, which writes `9` at the wrap-around slot `0`.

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
leaves memory unchanged and preserves the representation. `Checks.lean` also
contains 39 arm-local `check_*` type-ascription theorems that copy the frozen
or headline binders and conclusions and close each by its named theorem term,
including ascriptions of `ring_wrong_tail_mutation_rejected`,
`ring_full_push_control` and `ring_empty_pop_control`; all 39 are public
theorems in the axiom census.

## 7. Deliberate sibling `imperative-ctt` differences and limits

The sibling `imperative-ctt` development is not imported, required or depended
on by any of these modules; the comparison is in prose only. The adopted
patterns are the abstract queue list interface with concrete representation
predicates and operation tables, the client parameterized over an abstract
interface with two independently represented queues, a fixed and recorded
client interface/body, and complete axiom and failure records.

Deliberate SeaLean C differences:

- **No second operational semantics or resource PCM.** The sibling has an
  independent untyped command language and a separation/PCM layer for its
  heap. Here every definition is over SeaLean C `SState`, `SStep`, `SCont`,
  `SHaltsTo`, `SRunN`, the block/byte `Mem`, `WithinFootprint` and the shared
  `Compare.Shared` FIFO list vocabulary. There is no separating conjunction, no
  duplicated heap model and no new evaluation relation; the third-resource
  framing is a predicate over `Mem` cells outside a `Footprint`.
- **No raise/try or exception outcomes.** The sibling has exception outcomes
  and `try`/`catch`. SeaLean C faults are terminal non-returning `Fault`
  outcomes; call faults, indexing/store faults and `SResume` faults are not
  lifted into normal status values. The FIFO status codes are ordinary C
  `u32` return values; well-formed operations are proved total/fault-free, and
  `badCapacity` is a returned status, not a fault.
- **Continuation and body-run machinery.** Calls are source `SStmt.call`
  statements with explicit `SCont.frame`, return unwinding through
  `SResumeRet.frameSome`/`.seq`/`.loop` and `RetPass`. Helper calls are
  discharged with `BodyRun` and `sStep_call_body_run_some`/`rule_call` under
  the actual continuation. The Ring helper bodies are loop-free (the Ring pop
  advances the head index instead of shifting slots), so their body runs are
  direct `SRunN`/`SStep` sequences. The Shift pop shifting loop is proved by
  direct strong induction over `SRunN` steps without `rule_loop`, while the
  client loop uses `rule_loop` with ghost state, owned footprint, rank and body
  runs. There is no high-level `let`/`enqueue`/`dequeue` translation: the
  client and both layouts are the actual emitted C AST.
- **Representation abstraction by `rep` predicates and call effects.** The
  abstract interface is the Lean structures `FifoRep`, `FifoSourceOps`,
  `FifoDestOps`, `FifoClientInterface` and `FifoPackage` over `CType`,
  `OutputSpec`, `ObservationPolicy`, `Proc` and `Package` vocabulary. The Ring
  representation is the cyclic-indexed `ringFifoRepAt`/`ringFifoRep` over
  `FifoLayout.slotIndex .ring`, with stale unoccupied slots; it is a `FifoRep`
  record like Shift and installs an operation interface for `w2RingProg`.
  There is no sealed module object or dynamic dispatch; the two layouts are
  linked source function definitions (`shift_fifo_*` / `ring_fifo_*`) under
  shared public wrapper names (`fifo_init`/`fifo_size`/`fifo_push`/`fifo_pop`)
  and a shared `fifo_transfer` AST. The layout-indexed replacement theorems
  instantiate the same frozen client theorem for either linked program; no new
  composite source program is defined.
- **Memory model and bounded capacity.** `Mem` is a finite block/byte heap
  with per-byte write permissions, 32-bit chunks, alignment and
  `WithinFootprint`. Slots, control and scratch are byte regions with
  `W2Placement` lengths (`4 * cap`, 8, 4) and `0 < cap < 2^31` so `head +
  count` cannot wrap `uint32_t`. The sibling's finite heap of integer arrays is
  not used. Capacity 0 is represented by `w2Shape 0` without positivity so
  `badCapacity` is witnessed at the operation level, while `FifoRep` and the
  client require well-formed positive capacities.
- **Client verified over actual linked calls.** The sibling client proof is
  parametric over its abstract interface. Here the generic theorem is
  parameterized by abstract call results `FifoCallResult`, the Shift and Ring
  instantiations discharge the actual emitted calls `fifo_size`, `fifo_pop` and
  `fifo_push` and their helpers with source continuations and body-run
  machinery, and the shared `fifo_transfer` AST identity is a kernel theorem
  over the emitted `w2ShiftProg`/`w2RingProg` bodies, not a file comparison.
  The distinguishing-head counterexample shows the abstraction boundary is
  real: raw `head` is not part of the public client interface.
- **Replacement is pair-level over two linked programs.** Here
  `PublicReplacement` is defined over the four ordered pairings of the two
  linked W2 programs, each side proved through the same frozen
  `fifo_transfer_member`/`fifo_transfer_run` over its actual
  `"fifo_transfer"` entry. No composite C program, mixed source/destination
  translation unit, or new `Program` definition of `fifo_transfer` operations
  is introduced.
- **No Iris or second proof arm.** No module imports `Iris` or `Compare.Iris`
  and no Iris adequacy claim is made; the public targets are `Compare.Run`,
  `CType.Member`, `Proc`, `Package`, the abstract FIFO effects and the
  `PublicReplacement` relation over the SeaLean source semantics.
- **No shared proof-relevant refinement or sealed `Certified` objects.** The
  sibling's `CompRefines`/`Certified` wrappers and representation synthesis are
  not imported or reproduced; the comparison uses `FifoPackage`, `Proc`
  membership, the layout-indexed `FifoRep` records and the frozen client
  theorem.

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
under the pinned toolchain recorded in [the comparison package record](package.md).
The exact build target, run from `experiments/compare`, is:

```sh
lake build Compare.CTT.Fifo.Ring Compare.CTT.Fifo.Replace Compare.CTT.Checks
```

The target builds successfully (77 jobs). The module line counts are `5320` for
`Ring.lean`, `279` for `Replace.lean` and `579` for `Checks.lean` (`6178`
total). The public declaration census has `88` public declarations in
`Ring.lean` (`63` theorems and `25` definitions/structures) and `184` private
helpers; `21` public declarations in `Replace.lean` (`14` theorems and `7`
definitions); and `44` public declarations in `Checks.lean` (`42` theorems and
`2` definitions). Private helpers are confined to `Ring.lean`, add no public
surface and contain no forbidden devices; their axiom dependencies propagate
to public callers.

**`Compare.CTT.Fifo.Ring` definitions (25):** `ringFifoInitBody`,
`ringFifoSizeBody`, `ringFifoPushBody`, `ringFifoPopBody`,
`ringPublicInitBody`, `ringPublicSizeBody`, `ringPublicPushBody`,
`ringPublicPopBody`, `ringFifoInitFunc`, `ringFifoSizeFunc`,
`ringFifoPushFunc`, `ringFifoPopFunc`, `ringPublicInitFunc`,
`ringPublicSizeFunc`, `ringPublicPushFunc`, `ringPublicPopFunc`,
`ringFifoRepAt`, `ringFifoRep`, `w2RingFifoRep`, `w2Ring_fifo_source_ops`,
`w2Ring_fifo_dest_ops`, `w2Ring_fifo_client_interface`, `ringWitnessMem`,
`ringBadCapPlacement`, `ringBadCapMem`.

**`Compare.CTT.Fifo.Ring` theorems (63):** `w2Ring_ring_init_lookup`,
`w2Ring_ring_size_lookup`, `w2Ring_ring_push_lookup`,
`w2Ring_ring_pop_lookup`, `w2Ring_fifo_init_lookup`,
`w2Ring_fifo_size_lookup`, `w2Ring_fifo_push_lookup`,
`w2Ring_fifo_pop_lookup`, `ring_fifo_init_body`, `ring_fifo_size_body`,
`ring_fifo_push_body`, `ring_fifo_pop_body`, `ring_fifo_init_wrapper_body`,
`ring_fifo_size_wrapper_body`, `ring_fifo_push_wrapper_body`,
`ring_fifo_pop_wrapper_body`, `ringFifoRep_shape`, `ringFifoRep_head`,
`ring_slotIndex_injective`, `ring_slotIndex_succ`,
`ringFifoRepAt_slotIndex_lt`, `ringFifoRepAt_slotIndex_injective`,
`ringFifoRepAt_tail_lt`, `ringFifoRepAt_tail_unoccupied`,
`ringFifoRepAt_push_layout`, `ringFifoRepAt_pop_layout`,
`ringFifoRepAt_stale_irrelevant`, `ringFifoRepAt_frame`, `ringFifoRep_frame`,
`ringFifoRep_bounded`, `ring_fifo_init_body_run_badCap`,
`ring_fifo_init_body_run_ok`, `ring_fifo_push_body_run_ok`,
`ring_fifo_push_body_run_full`, `ring_fifo_push_body_run_badCap`,
`ring_fifo_pop_body_run_ok`, `ring_fifo_pop_body_run_empty`,
`ring_fifo_pop_body_run_badCap`, `ring_fifo_size_body_run`,
`w2Ring_fifo_size_call`, `w2Ring_fifo_push_call_ok`,
`w2Ring_fifo_push_call_full`, `w2Ring_fifo_pop_call_ok`,
`w2Ring_fifo_pop_call_empty`, `w2Ring_fifo_init_member`,
`w2Ring_fifo_size_member`, `w2Ring_fifo_push_member`,
`w2Ring_fifo_pop_member`, `ringBadCapPlacement_shape`,
`ringBadCapMem_valid`, `ringWitnessMem_rep`, `ringWitnessMem_head`,
`ringWitnessMem_count`, `ringWitnessMem_slotWord`,
`w2Ring_fifo_init_ok_witness`, `w2Ring_fifo_init_badCap_witness`,
`w2Ring_fifo_size_witness`, `w2Ring_fifo_push_ok_witness`,
`w2Ring_fifo_push_full_witness`, `w2Ring_fifo_push_badCap_witness`,
`w2Ring_fifo_pop_ok_witness`, `w2Ring_fifo_pop_empty_witness`,
`w2Ring_fifo_pop_badCap_witness`.

**`Compare.CTT.Fifo.Replace` definitions (7):** `w2LayoutProg`,
`w2LayoutRep`, `w2LayoutClientInterface`, `PublicReplacement`, `FramedOn`,
`HeadRelated`, `w2HeadClientBody`.

**`Compare.CTT.Fifo.Replace` theorems (14):** `w2_layout_transfer_member`,
`w2_layout_transfer_run`, `w2_fifo_replacement_all`,
`w2_shift_shift_replacement`, `w2_shift_ring_replacement`,
`w2_ring_shift_replacement`, `w2_ring_ring_replacement`,
`w2_public_replace_refl`, `w2_public_replace_symm`,
`w2_public_replace_trans`, `third_resource_preserved`,
`replacement_third_resource`, `head_client_counterexample`,
`head_reading_client_violates_premise`.

**`Compare.CTT.Checks` definitions (2):** `ringWrongTailIndex`,
`ringWrongTailMem`.

**`Compare.CTT.Checks` theorems (42):** the 39 ascription theorems
`check_frozen_fifo_transfer_member`, `check_frozen_fifo_transfer_run`,
`check_ringFifoRep_shape`, `check_ringFifoRep_head`,
`check_ring_slotIndex_injective`, `check_ring_slotIndex_succ`,
`check_ringFifoRepAt_slotIndex_lt`, `check_ringFifoRepAt_slotIndex_injective`,
`check_ringFifoRepAt_tail_lt`, `check_ringFifoRepAt_tail_unoccupied`,
`check_ringFifoRepAt_push_layout`, `check_ringFifoRepAt_pop_layout`,
`check_ringFifoRepAt_stale_irrelevant`, `check_ringFifoRepAt_frame`,
`check_ringFifoRep_frame`, `check_ringFifoRep_bounded`,
`check_ring_fifo_push_body_run_ok`, `check_ring_fifo_pop_body_run_ok`,
`check_w2Ring_fifo_init_member`, `check_w2Ring_fifo_size_member`,
`check_w2Ring_fifo_push_member`, `check_w2Ring_fifo_pop_member`,
`check_w2_layout_transfer_member`, `check_w2_layout_transfer_run`,
`check_w2_fifo_replacement_all`, `check_w2_shift_shift_replacement`,
`check_w2_shift_ring_replacement`, `check_w2_ring_shift_replacement`,
`check_w2_ring_ring_replacement`, `check_w2_public_replace_refl`,
`check_w2_public_replace_symm`, `check_w2_public_replace_trans`,
`check_third_resource_preserved`, `check_replacement_third_resource`,
`check_head_client_counterexample`, `check_head_reading_client_violates_premise`,
`check_ring_wrong_tail_mutation_rejected`, `check_ring_full_push_control`,
`check_ring_empty_pop_control`; together with
`ring_wrong_tail_mutation_rejected`, `ring_full_push_control` and
`ring_empty_pop_control`.

### Axioms, forbidden devices and import scans

`experiments/compare/Compare/CTT/Checks.lean` contains `124` `#print axioms`
reports: one for every public theorem in the three modules
(`63 + 14 + 42 = 119`) together with the five proof-bearing interface
definitions `w2RingFifoRep`,
`w2Ring_fifo_source_ops`, `w2Ring_fifo_dest_ops`,
`w2Ring_fifo_client_interface` and `w2LayoutClientInterface`. Elaborating the
checks module under the pinned toolchain reports every declaration within the
allowed set `{propext, Classical.choice, Quot.sound}`, with no `sorryAx`. The
observed breakdown is: `18` declarations depend on no axioms (the sixteen Ring
lookup/body pins plus `third_resource_preserved` and its ascription
`check_third_resource_preserved`); `0` depend on `propext` alone; `6` depend on
`[propext, Quot.sound]` (`ring_slotIndex_injective`, `ring_slotIndex_succ`,
`ringBadCapPlacement_shape`, `ringBadCapMem_valid`, and the ascriptions
`check_ring_slotIndex_injective` and `check_ring_slotIndex_succ`); and the
remaining `100` depend on `[propext, Classical.choice, Quot.sound]`. No report
contains `sorryAx`.

From the repository root, the forbidden-device scan:

```sh
grep -nE '\b(sorry|admit|native_decide|axiom)\b' \
  experiments/compare/Compare/CTT/Fifo/Ring.lean \
  experiments/compare/Compare/CTT/Fifo/Replace.lean \
  experiments/compare/Compare/CTT/Checks.lean || true
```

produces no matches in the three modules: they contain no `sorry`, `admit`,
`native_decide` or `axiom`. The Iris import scan, also from the repository
root:

```sh
grep -nE '^[[:space:]]*import[[:space:]]+.*(Iris|Compare\.Iris)' \
  experiments/compare/Compare/CTT/Fifo/Ring.lean \
  experiments/compare/Compare/CTT/Fifo/Replace.lean \
  experiments/compare/Compare/CTT/Checks.lean || true
```

also produces no matches; none of the three modules imports `Iris` or
`Compare.Iris`. The repository prose lint check reports no findings for this
page in `register` mode, and in `commands` mode reports only advisory
unknown-driver rows for the displayed `lake build`, `grep` and `true`
commands.

The proof-receipt procedure runs per module after the module's final bytes
are fixed: it records the module source SHA-256, the build log, the
`module.olean.trace`, imports, toolchain and the axiom assumptions produced
from the `#print axioms` census, checks the source digest against the final
module bytes, and stores the receipt, build log, trace and axiom report
outside the repository. The three module source SHA-256 values for this
freeze are:

- `Ring.lean`:
  `fb551fb6260ed34c5bc13c48bf0d8de5d8f2db027e7c832eed3cf06a8ab2de8a`;
- `Replace.lean`:
  `dced92b45207cd58b66f975d769ed850690433f9189f1ef1846e3c68592015dc`;
- `Checks.lean`:
  `2b48ae3fcd70ba6fa646704a55a9a78e286d8cc75c568d9d84ee5167d895c7ef`.

The source digest of this page is recorded alongside those module digests. No
evidence file is stored in the repository.

### Explicit non-claims and limits

- **No compiler, loader or full C type system claim.** No compiler, loader,
  LLVM, ABI, lowering or runtime correspondence is asserted; the rules and CTT
  memberships are semantic implications for the named source functions and
  statement shapes, not a complete syntactic C type system. The shared
  source-binding trust boundary applies.
- **Capacity zero and well-formedness.** `W2Placement.WellFormed cap`
  requires `0 < cap < 2^31`. Capacity `0` is covered at the operation level by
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
  initialization of unoccupied slots. The operation witnesses show concrete
  stale values preserved across pop.
- **Replacement is pair-level.** `PublicReplacement` relates the four ordered
  pairings of the two linked programs `w2ShiftProg` and `w2RingProg`; each side
  is verified by the same frozen theorem over its actual linked entry. It is
  not a general theorem about arbitrary programs, a composite C source program
  or a mixed translation unit. Its reflexivity, symmetry and transitivity laws
  hold for the `FifoLayout` values `.shift` and `.ring` through the
  layout-independent abstract transfer result.
- **Distinguishing-head client boundary.** A client reading raw `head` is
  outside the frozen public client class and violates both the public AST
  premise and the head-transparency premise; the result does not claim that
  arbitrary representation-reading clients are correct or that head values
  are equal across layouts.
- **Manifest and fixture scope.** The G3 freeze manifest and its 29 pinned
  files in `Compare.CTT.Fifo.Client` are unchanged; the three modules and this
  page are outside that freeze path list. No new C fixture is added and no
  comparison script or `experiments/compare/scripts/` file is changed. The
  fixture bytes remain those recorded in
  [the comparison C fixtures](../../../experiments/compare/c/README.md).
- **No performance or Iris claim.** No runtime, wall-clock, token or benchmark
  claim is made here. No `Iris` or `Compare.Iris` import is used and no Iris
  adequacy theorem is asserted.
