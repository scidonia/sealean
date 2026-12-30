# CTT FIFO representation package and the W2 Shift client

This page records the abstract FIFO laws, the CTT operation contracts and
FIFO package vocabulary, the Shift layout proof and the linked `fifo_transfer`
client proof in:

- [`experiments/compare/Compare/CTT/Fifo/Abstract.lean`](../../../experiments/compare/Compare/CTT/Fifo/Abstract.lean);
- [`experiments/compare/Compare/CTT/Fifo/Shift.lean`](../../../experiments/compare/Compare/CTT/Fifo/Shift.lean);
- [`experiments/compare/Compare/CTT/Fifo/Client.lean`](../../../experiments/compare/Compare/CTT/Fifo/Client.lean).

The three modules form an isolated layer over SeaLean's existing C source
semantics and the frozen shared comparison foundation. They introduce no
second executable language, state model, evaluation relation or heap, and
they import no Iris module. Every declaration described here is in namespace
`Compare.CTT`; names are unqualified in that namespace while module paths
remain `Compare.CTT.Fifo.*`.

The page consumes unchanged the CTT procedure vocabulary in `Compare.CTT.PER`
and `Compare.CTT.Proc`, the CTT rules of `Compare.CTT.Rules`, the ghost-indexed
loop rule of `Compare.CTT.Loop`, and the shared statements, low-level memory
vocabulary, workload descriptors, source bindings and emitted-program pins of
`Compare.Shared`. The shared foundation is recorded in
[the frozen shared statements and source bindings page](statements.md),
[the W0 CTT page](w0-ctt.md), [the W1 CTT page](w1-ctt.md),
[the compiler differential harness page](differential.md) and
[the comparison package record](package.md). The frozen fixture bytes and
assembly rule are recorded in
[the comparison C fixtures](../../../experiments/compare/c/README.md).

## 1. Purpose, scope, trust boundaries and exact imports

### Owned modules and exact imports

`Compare.CTT.Fifo.Abstract` in
`experiments/compare/Compare/CTT/Fifo/Abstract.lean` defines the abstract FIFO
status, size, push, pop and transfer laws, the W2 storage envelope, the
two-queue client placement, the representation interface and operation
interfaces, the observation policies, effect predicates, output specs, CType
contracts, package vocabulary, the frozen generic client invariant and rank,
and the frozen generic client theorems `fifo_transfer_member` and
`fifo_transfer_run`. Its exact imports are:

```lean
import Compare.CTT.Loop
import Compare.CTT.Rules
import Compare.CTT.Proc
import Compare.CTT.PER
import Compare.Shared.Statements
import Compare.Shared.LowLevel
import Compare.Shared.Workloads
import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun
import Sealean.C.Source.Compose
import Sealean.Contracts.Footprint
import Sealean.Contracts.Assertion
import Sealean.External.Compose
```

`Compare.CTT.Fifo.Shift` in
`experiments/compare/Compare/CTT/Fifo/Shift.lean` defines the Shift helper and
public wrapper bodies and function terms, their lookup and body pins, the
Shift representation predicate and its `FifoRep` record, the nine helper
body-run effects, the five wrapper call effects, the wrapper operation CType
memberships, the source/destination operation interfaces for `w2ShiftProg`,
the concrete witness placements and memories and the operation witness
theorems. Its exact imports are:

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

`Compare.CTT.Fifo.Client` in
`experiments/compare/Compare/CTT/Fifo/Client.lean` defines the client entry
signature, lookup, AST identity and call-site checks, the Shift/Shift linked
client theorems, the push-success and bad-capacity branch lemmas, the
two-queue witness memory and concrete client witnesses, the conditional Ring
application theorem, the Shift FIFO package, and the G3 freeze manifest
constants and checks. Its exact imports are:

```lean
import Compare.CTT.Fifo.Abstract
import Compare.CTT.Fifo.Shift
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
package, root Lake files, root manifest, root toolchain file and shared
comparison modules are not modified. The three modules belong only to the
isolated package under `experiments/compare/`.

### Frozen fixture bytes and assembly rule

The W2 Shift and Ring programs are the frozen shared emitted programs
`Compare.w2ShiftProg` and `Compare.w2RingProg`, generated by the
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
`client.c` appended verbatim after the implementation unit:

```sh
cat experiments/compare/c/w2/shift_impl.c experiments/compare/c/w2/client.c > experiments/compare/c/w2/w2_shift.c
cat experiments/compare/c/w2/ring_impl.c experiments/compare/c/w2/client.c > experiments/compare/c/w2/w2_ring.c
```

`w2ShiftProg` emits `shift_fifo_init`, `shift_fifo_size`, `shift_fifo_push`,
`shift_fifo_pop`, then the shared public wrappers `fifo_init`, `fifo_size`,
`fifo_push`, `fifo_pop` and `fifo_transfer`. `w2RingProg` has the same order
with the `ring_fifo_*` helpers. The shared fixture bytes and their SHA-256
digests are recorded in
[the comparison C fixtures](../../../experiments/compare/c/README.md) and in
section 6 below. The frozen `Compare.Shared.Workloads` pins
`w2ClientExpectedBody`, `Compare.w2_client_body_shift`,
`Compare.w2_client_body_ring`, `Compare.w2_client_ast_identical`,
`Compare.w2Shift_census`, `Compare.w2Ring_census`, `Compare.w2Shift_names`,
`Compare.w2Ring_names`, `Compare.w2_helper_names_distinct` and the admission
witnesses `Compare.w2Shift_admission` / `Compare.w2Ring_admission`.

### Scope and trust boundaries

- **Source semantics are consumed, not redefined.** Every definition, effect
  predicate, CType, body-run fact and client theorem is stated over
  `Sealean.C.Source` and `Sealean.Contracts`: `SState`, `SOutcome`, `SStep`,
  `SCont`, `SResume`, `SResumeRet`, `SRunN`, `SHaltsTo`, `initState`,
  `evalExpr`, `evalCond`, `evalArgs`, `evalAddr`, `storeLValue`, `castVal`,
  `bindParams`, `Env`, `Mem`, `Chunk`, `Fault`, `RetPass`, `BodyRun`,
  `sStep_call_body_run_some`, `rule_call`, `run_of_halts`, `Compare.Run`,
  `WithinFootprint`, `Footprint`, `FootprintSubset` and `Word`/`wordAt`.
- **Shared FIFO vocabulary is consumed, not redeclared.** `Compare.fifoSize`,
  `Compare.fifoPush`, `Compare.fifoPop`, `Compare.fifoTransferAux`,
  `Compare.fifoTransfer`, `Compare.FifoStatus` with `code`/`ofCode`,
  `Compare.W2Op`, `Compare.w2OpSig`, `Compare.FifoLayout`,
  `Compare.W2Placement` and `Compare.w2ClientExpectedBody` come from the
  frozen shared modules. The public wrappers and helper entry names are the
  emitted names from the frozen unit bytes.
- **No second operational semantics, resource PCM or exception handling.**
  Faults are terminal non-returning `Fault` outcomes; call faults, indexing and
  store faults and `SResume` faults are not lifted into normal status values.
  The FIFO status codes are ordinary C `u32` return values, and well-formed
  operations are proved total and fault-free. `badCapacity` is a returned
  status value, not a fault.
- **No compiler or lowering claim.** No statement asserts a C compiler,
  loader, LLVM, ABI or lowering correspondence. The shared source-binding
  trust boundary in [the shared statements page](statements.md) applies
  unchanged: emitted programs are kernel-checked source terms; separate
  compiled execution is outside this claim.
- **No full C type system.** The CTT memberships are semantic implications for
  the named source functions and statement shapes, not a syntactic typing
  derivation or completeness theorem. `Compare.CTT.Loop.rule_loop` and the
  CT2 rules in `Compare.CTT.Rules` are consumed unchanged and coexist.
- **Client AST identity boundary.** The identity theorem
  `w2_client_ast_identity_check` checks the emitted client bodies and lookup
  signatures of `w2ShiftProg` and `w2RingProg` against the frozen shared
  `w2ClientExpectedBody` and the shared kernel theorems; it is a kernel
  theorem over the emitted `Program` terms, not a file comparison. The client
  body mentions only the shared public operation names `fifo_size`, `fifo_pop`
  and `fifo_push`.
- **Capacity boundary.** `W2Placement.WellFormed cap` requires
  `0 < cap < 2^31`; capacity `0` is represented by `w2Shape 0` at the
  operation level so `badCapacity` is witnessed, and is not part of a
  `FifoRep` representation or a client precondition.

## 2. Abstract FIFO laws, status and failure conventions

### Status codes 0/1/2/3

`FifoStatus` has four constructors with `code` values `ok = 0`, `full = 1`,
`empty = 2`, `badCapacity = 3`. The codec laws are:

```lean
theorem fifoStatus_code_ofCode (s : FifoStatus) :
    FifoStatus.ofCode s.code = some s
theorem fifoStatus_ofCode_code {n : Nat} {s : FifoStatus}
    (h : FifoStatus.ofCode n = some s) : s.code = n
theorem fifoStatus_ofCode_none {n : Nat} (hn : 4 ≤ n) : FifoStatus.ofCode n = none
theorem fifoStatus_code_lt (s : FifoStatus) : s.code < 4
```

The codec is total on the four codes and undefined outside them; no fifth
status code exists.

### Size, push, pop and transfer laws

The size laws are `fifoSize_nil` (`fifoSize [] = 0`), `fifoSize_cons`
(`fifoSize (v :: q) = fifoSize q + 1`) and `fifoSize_append_single`
(`fifoSize (q ++ [v]) = fifoSize q + 1`).

The push laws are:

- `fifoPush_badCap : fifoPush 0 q v = (.badCapacity, q)`;
- `fifoPush_ok` under `cap ≠ 0` and `q.length < cap`:
  `fifoPush cap q v = (.ok, q ++ [v])`;
- `fifoPush_full` under `cap ≠ 0` and `cap ≤ q.length`:
  `fifoPush cap q v = (.full, q)`;
- the status case split `fifoPush_status_cases` (`.ok`, `.full` or
  `.badCapacity`, never `.empty`), the inverse case lemmas
  `fifoPush_badCap_cases`, `fifoPush_full_cases` and `fifoPush_ok_cases`,
  and the length laws `fifoPush_length_le` and `fifoPush_ok_length`.

Both failure branches leave the queue unchanged; `.ok` appends the payload and
the length stays within capacity.

The pop laws are:

- `fifoPop_badCap : fifoPop 0 q = (.badCapacity, none, q)`;
- `fifoPop_empty` under `cap ≠ 0`:
  `fifoPop cap [] = (.empty, none, [])`;
- `fifoPop_ok` under `cap ≠ 0`:
  `fifoPop cap (v :: rest) = (.ok, some v, rest)`;
- the status case split `fifoPop_status_cases` (`.ok`, `.empty` or
  `.badCapacity`, never `.full`), the inverse case lemmas `fifoPop_ok_cases`,
  `fifoPop_empty_cases` and `fifoPop_badCap_cases`, the length law
  `fifoPop_ok_length`, and `fifoPop_failure_unchanged` stating that the
  `.empty` and `.badCapacity` branches leave the queue unchanged.

The transfer laws describe `fifoTransferAux fuel srcCap dstCap src dst`,
returning `(moved, remainingSource, newDestination)`:

- `fifoTransferAux_zero`, `fifoTransferAux_empty_src` and
  `fifoTransferAux_full_dst` state that zero fuel, an empty source and a full
  destination do nothing;
- `fifoTransfer_step_ok`, `fifoTransfer_step_full`,
  `fifoTransfer_step_empty`, `fifoTransfer_step_badSrcCap` and
  `fifoTransfer_step_badDstCap` state the single-step effects: a successful
  step pops the source head, appends it to the destination and increments the
  count; failed capacities or a full destination leave both lists unchanged;
- `fifoTransfer_length_sum` gives the occupied-length invariant;
- `fifoTransfer_count_le_fuel` bounds the count by the fuel;
- `fifoTransfer_prefix` exhibits the moved source prefix and the matching
  destination suffix, with equal length to the count;
- `fifoTransfer_prefix_decomp` decomposes a transfer after a successful
  prefix of `i` moves for any remaining fuel.

### Storage envelope and representation vocabulary

The frozen `Compare.W2Placement` is retained unchanged. `w2Shape cap D`
separates the geometry/alignment/disjointness facts from positivity and
bound:

```lean
def w2Shape (cap : Nat) (D : W2Placement) : Prop :=
  D.slots.len = 4 * cap ∧ D.slots.off % 4 = 0 ∧
  D.ctrl.len = 8 ∧ D.ctrl.off % 4 = 0 ∧
  D.tmp.len = 4 ∧ D.tmp.off % 4 = 0 ∧
  D.slots.Disjoint D.ctrl ∧ D.slots.Disjoint D.tmp ∧ D.ctrl.Disjoint D.tmp
```

`w2WellFormed_iff` proves
`D.WellFormed cap ↔ 0 < cap ∧ cap < 2 ^ 31 ∧ w2Shape cap D`.
`w2DataFootprint D` is `D.slots.footprint.union D.ctrl.footprint`,
`w2WriteFootprint D` is `D.toPlacement.writeFootprint`, and
`w2WriteFootprint_eq` states that it equals
`(D.slots.footprint.union D.ctrl.footprint).union D.tmp.footprint`.

The word readers load one 32-bit cell and decode an integer to `Nat`:
`w2WordAt m b o`, `w2CtlHead m D` (at `D.ctrl.off`), `w2CtlCount m D` (at
`D.ctrl.off + 4`), `w2SlotWord m D j` (at `D.slots.off + 4 * j`) and
`w2CtrlReadable D m`, which requires both control words to be readable as
`some head` and `some count`. A private lemma identifies `w2WordAt` on a
region with the shared `wordAt`, and every readable `.u32` word is bounded
below `2^32`.

The two-queue client placement `W2ClientPlacement` has five regions:
`srcSlots`, `srcCtrl`, `dstSlots`, `dstCtrl` and one shared `tmp`. Its
namespace provides `toPlacement` (writable four regions, scratch `tmp`),
`srcPlacement`, `dstPlacement`, `writeFootprint` and `WellFormed srcCap
dstCap`, the latter containing both capacities' positivity and
`< 2^31` bounds, all region lengths/alignment (`4 * cap`, `8`, `4`) and the
ten pairwise disjointnesses among the five regions. The exact validity
equivalence is:

```lean
theorem w2ClientPlacement_valid_iff (D : W2ClientPlacement) (m : Mem) :
    D.toPlacement.Valid m ↔
      D.toPlacement.WellFormed ∧
      D.srcPlacement.toPlacement.Valid m ∧
      D.dstPlacement.toPlacement.Valid m
```

The right-hand side names `D.toPlacement.WellFormed` explicitly because
`D.toPlacement.Valid m` requires full five-region pairwise disjointness,
whereas each side placement covers only its own three regions and omits cross
`src`/`dst` disjointness. `w2ClientPlacement_wellFormed_src` and
`w2ClientPlacement_wellFormed_dst` derive both side `WellFormed` facts from
the combined one, including the cross-queue disjointness needed for frame
preservation.

Exact parameter, argument and client-function vocabulary:

- parameter lists `w2InitParams` (`slots`, `ctrl`, `cap`), `w2SizeParams`
  (`ctrl`), `w2PushParams` (`slots`, `ctrl`, `cap`, `v`), `w2PopParams`
  (`slots`, `ctrl`, `cap`, `out`) and `w2ClientParams` (`src_slots`,
  `src_ctrl`, `src_cap`, `dst_slots`, `dst_ctrl`, `dst_cap`, `tmp`, `n`);
- argument builders `w2InitArgs`, `w2SizeArgs`, `w2PushArgs`, `w2PopArgs` and
  `w2TransferArgs` using pointer values to the placement regions and integer
  values for capacities and counts;
- `w2ClientFunc` has name `"fifo_transfer"`, return `STy.u32`, parameters
  `w2ClientParams` and body `w2ClientExpectedBody`;
- `w2ClientPlacementWitness` is the concrete two-queue placement with blocks
  `1`..`5` (slots sizes `12`, control sizes `8`, shared `tmp` size `4`) and
  `w2ClientPlacement_witness` proves it is `WellFormed 3 3`.

### Representation interfaces, observation policies and operation effects

The abstract representation interface is:

```lean
structure FifoRep where
  rep : W2Placement → Nat → List Nat → Mem → Prop
  shape : ∀ (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem),
    rep D cap q m → D.WellFormed cap ∧ D.toPlacement.Valid m ∧ q.length ≤ cap
  frame : ∀ (D : W2Placement) (cap : Nat) (q : List Nat) (m m' : Mem)
      (F : Footprint),
    rep D cap q m → WithinFootprint m m' F → F.Disjoint (w2DataFootprint D) →
      rep D cap q m'
  bounded : ∀ (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem),
    rep D cap q m → ∀ x ∈ q, x < 2 ^ 32
```

`FifoCallResult p fname args dest env m retTy rest k v m'` is the exact
source-call result relation: a call statement `fname(args)` binding destination
`dest : u32` under continuation `SCont.seq rest k` reaches the post-call state
`⟨Env.update env dest v, m', p, retTy, rest, k⟩` in some number of `SRunN`
steps. `FifoSourceOps p R` supplies `pop_ok_call` (status 0, source rep
`restQ`, `wordAt m' D.tmp = some v`, `v < 2^32`, write envelope
`w2DataFootprint D ∪ D.tmp.footprint`) and `pop_empty_call` (status 2, memory
unchanged). `FifoDestOps p R` supplies `size_call` (returns `q.length`, memory
unchanged), `push_ok_call` (status 0, destination rep `q ++ [w]`, write
envelope `w2DataFootprint D`) and `push_full_call` (status 1, memory
unchanged). `FifoClientInterface p` bundles `srcRep`, `dstRep`, `sourceOps`
and `destOps`; a client theorem sees only these abstract queue lists, status
codes, call results and footprint envelopes, never layout helper names.

The observation policies are `fifoStatusPolicy` and `fifoTransferPolicy`,
each observing a returning `.int z` as `z.toNat` and any other value as `0`.
The exact effect predicates are:

```lean
def w2InitEffect (R : FifoRep) (D : W2Placement) (cap : Nat)
    (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  args = w2InitArgs D cap ∧ w2Shape cap D ∧ D.toPlacement.Valid m ∧
    ((cap = 0 ∧ v = .int 3 ∧ m' = m) ∨
     (cap ≠ 0 ∧ cap < 2 ^ 31 ∧ v = .int 0 ∧ R.rep D cap [] m' ∧
        WithinFootprint m m' D.ctrl.footprint))

def w2SizeEffect (R : FifoRep) (D : W2Placement) (cap : Nat)
    (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  args = w2SizeArgs D ∧
    ∃ q : List Nat, R.rep D cap q m ∧ v = .int (q.length : Int) ∧ m' = m

def w2PushEffect (R : FifoRep) (D : W2Placement) (cap val : Nat)
    (m : Mem) (ret : Val) (m' : Mem) : Prop :=
  w2Shape cap D ∧ D.toPlacement.Valid m ∧ w2CtrlReadable D m ∧
    0 ≤ (val : Int) ∧ val < 2 ^ 32 ∧
    ((cap = 0 ∧ ret = .int 3 ∧ m' = m) ∨
     (cap ≠ 0 ∧ ∃ q : List Nat, R.rep D cap q m ∧
        let st := fifoPush cap q val;
        ret = .int (st.1.code : Int) ∧ R.rep D cap st.2 m' ∧
        WithinFootprint m m' (w2DataFootprint D) ∧
        (st.1 = .full ∨ st.1 = .badCapacity → m' = m)))

def w2PopEffect (R : FifoRep) (D : W2Placement) (cap : Nat)
    (m : Mem) (ret : Val) (m' : Mem) : Prop :=
  w2Shape cap D ∧ D.toPlacement.Valid m ∧ w2CtrlReadable D m ∧
    ((cap = 0 ∧ ret = .int 3 ∧ m' = m) ∨
     (cap ≠ 0 ∧ ∃ q : List Nat, R.rep D cap q m ∧
        match fifoPop cap q with
        | (.ok, some v0, rest) =>
              ret = .int 0 ∧ R.rep D cap rest m' ∧
              wordAt m' D.tmp = some v0 ∧
              WithinFootprint m m' ((w2DataFootprint D).union D.tmp.footprint)
        | (.ok, none, _) => False
        | (.empty, _, _) => ret = .int 2 ∧ q = [] ∧ m' = m
        | (.badCapacity, _, _) => False
        | (.full, _, _) => False))

def w2TransferEffect (Rsrc Rdst : FifoRep) (D : W2ClientPlacement)
    (srcCap dstCap n : Nat) (args : List Val) (m : Mem)
    (v : Val) (m' : Mem) : Prop :=
  args = w2TransferArgs D srcCap dstCap n ∧
  D.WellFormed srcCap dstCap ∧ n < 2 ^ 32 ∧
  ∃ srcQ dstQ : List Nat,
    Rsrc.rep D.srcPlacement srcCap srcQ m ∧
    Rdst.rep D.dstPlacement dstCap dstQ m ∧
    let r := fifoTransfer srcCap dstCap n srcQ dstQ;
    v = .int (r.1 : Int) ∧
    Rsrc.rep D.srcPlacement srcCap r.2.1 m' ∧
    Rdst.rep D.dstPlacement dstCap r.2.2 m' ∧
    WithinFootprint m m' D.toPlacement.writeFootprint
```

The operation output specs are:

| Output spec | Relation | Write footprint | Policy |
| --- | --- | --- | --- |
| `w2InitOut` | `w2InitEffect` | `D.ctrl.footprint` | `fifoStatusPolicy` |
| `w2SizeOut` | `w2SizeEffect` | `Footprint.empty` | `fifoStatusPolicy` |
| `w2PushOut` | argument pattern `[.ptr slots, .ptr ctrl, .int cap, .int w]` checking placement regions, capacity and `0 ≤ w < 2^32`, then `w2PushEffect` at `w.toNat` | `w2DataFootprint D` | `fifoStatusPolicy` |
| `w2PopOut` | argument pattern `[.ptr slots, .ptr ctrl, .int cap, .ptr out]` checking placement regions and capacity, then `w2PopEffect` | `w2DataFootprint D ∪ D.tmp.footprint` | `fifoStatusPolicy` |
| `w2TransferOut` | `w2TransferEffect` | `D.toPlacement.writeFootprint` | `fifoTransferPolicy` |

The operation CTypes `fifoInitType`, `fifoSizeType`, `fifoPushType`,
`fifoPopType` and `fifoTransferType` bind the exact argument environment with
`bindParams` and `s.retTy = STy.u32`, and their `post` relations are the
effect predicates above. `fifoInitType.pre` requires `w2Shape cap D`,
`D.toPlacement.Valid s.mem` and `(cap = 0 ∨ D.WellFormed cap)`; the disjunct
retains the `cap = 0` bad-capacity branch under the geometry predicate and
supplies `0 < cap < 2^31` for the nonzero branch. `fifoSizeType.pre` requires
`∃ q, R.rep D cap q s.mem`; `fifoPushType.pre` and `fifoPopType.pre` require
the word range/readability condition and `(cap = 0 ∨ ∃ q, R.rep D cap q
s.mem)`; `fifoTransferType.pre` requires
`s.retTy = STy.u32`, `s.stmt = w2ClientExpectedBody`, `s.k = SCont.stop`,
the bound argument environment, `D.WellFormed srcCap dstCap`, `n < 2^32` and
both reps. Their header footprints match the output specs and `fifoPopType`/
`fifoTransferType` include the `tmp` and full write footprints respectively.

The package input predicates are `FifoInitInput` (with the same final
`(cap = 0 ∨ D.WellFormed cap)` conjunct),
`FifoSizeInput`, `FifoPushInput`, `FifoPopInput` and `FifoTransferInput`;
`fifoProgramPackage p` is the `Package W2Op` operation table mapping
`W2Op.name` to the entry function of `p`, and `FifoPackage p` supplies:

```lean
structure FifoPackage (p : Program) where
  rep : FifoRep
  sourceOps : FifoSourceOps p rep
  destOps : FifoDestOps p rep
  initMember : ∀ (D : W2Placement) (cap : Nat) (args : List Val) (m : Mem),
    FifoInitInput rep D cap args m →
      (⟨args, m, Footprint.empty⟩ : Config) ∈
        Proc { prog := p, entry := "fifo_init" } (w2InitOut rep D cap)
  sizeMember : ∀ (D : W2Placement) (cap : Nat) (args : List Val) (m : Mem),
    FifoSizeInput rep D cap args m →
      (⟨args, m, Footprint.empty⟩ : Config) ∈
        Proc { prog := p, entry := "fifo_size" } (w2SizeOut rep D cap)
  pushMember : ∀ (D : W2Placement) (cap : Nat) (val : Nat)
      (args : List Val) (m : Mem),
    FifoPushInput rep D cap val args m →
      (⟨args, m, Footprint.empty⟩ : Config) ∈
        Proc { prog := p, entry := "fifo_push" } (w2PushOut rep D cap)
  popMember : ∀ (D : W2Placement) (cap : Nat) (args : List Val) (m : Mem),
    FifoPopInput rep D cap args m →
      (⟨args, m, Footprint.empty⟩ : Config) ∈
        Proc { prog := p, entry := "fifo_pop" } (w2PopOut rep D cap)
  transferMember : ∀ (D : W2ClientPlacement) (srcCap dstCap n : Nat)
      (args : List Val) (m : Mem),
    FifoTransferInput rep D srcCap dstCap n args m →
      (⟨args, m, Footprint.empty⟩ : Config) ∈
        Proc { prog := p, entry := "fifo_transfer" }
          (w2TransferOut rep rep D srcCap dstCap n)
```

`Package.Valid`, `Package.Realises` and `Package.Rel` remain available
unchanged; the FIFO package layer adds no second package semantics and does
not modify `Compare.CTT.Proc`.

## 3. Frozen generic client theorem

### Client loop vocabulary, invariant and rank

The frozen client body decomposition is over the shared
`Compare.w2ClientExpectedBody`: the loop condition `w2ClientLoopCond` is
`i < n` on `u32`, the loop body `w2ClientLoopBody` is the sequence size call,
destination-full `ite` returning `i`, pop call, pop-failure `ite` returning
`i`, push call, post-push failure `ite` returning `i`, and `i := i + 1`; the
loop exit continuation statement `w2ClientLoopRest` is `return i`. The body
never names a layout helper.

The public invariant and rank are:

```lean
def fifoClientInv (Rsrc Rdst : FifoRep) (D : W2ClientPlacement)
    (srcCap dstCap n : Nat) (srcQ0 dstQ0 : List Nat) (m0 : Mem)
    (i : Nat) (srcQ dstQ : List Nat) (env : Env) (m : Mem) : Prop :=
  i ≤ n ∧ n < 2 ^ 32 ∧ D.WellFormed srcCap dstCap ∧
  env "i" = some (.int (i : Int)) ∧
  env "src_slots" = some (.ptr D.srcSlots.block D.srcSlots.off) ∧
  env "src_ctrl" = some (.ptr D.srcCtrl.block D.srcCtrl.off) ∧
  env "src_cap" = some (.int (srcCap : Int)) ∧
  env "dst_slots" = some (.ptr D.dstSlots.block D.dstSlots.off) ∧
  env "dst_ctrl" = some (.ptr D.dstCtrl.block D.dstCtrl.off) ∧
  env "dst_cap" = some (.int (dstCap : Int)) ∧
  env "tmp" = some (.ptr D.tmp.block D.tmp.off) ∧
  env "n" = some (.int (n : Int)) ∧
  Rsrc.rep D.srcPlacement srcCap srcQ m ∧
  Rdst.rep D.dstPlacement dstCap dstQ m ∧
  (∃ pref : List Nat,
    srcQ0 = pref ++ srcQ ∧ dstQ = dstQ0 ++ pref ∧ pref.length = i) ∧
  (let r := fifoTransferAux (n - i) srcCap dstCap srcQ dstQ;
    fifoTransfer srcCap dstCap n srcQ0 dstQ0 = (r.1 + i, r.2.1, r.2.2)) ∧
  WithinFootprint m0 m D.toPlacement.writeFootprint

def fifoClientRank (n i : Nat) : Nat := n - i
```

The ghost state is `(i, srcQ, dstQ)`. The decomposition conjunct says the
already-moved prefix of length `i` is the prefix difference between `srcQ0`
and `srcQ` and the destination suffix difference between `dstQ` and `dstQ0`,
and the remaining `n - i` steps of `fifoTransferAux` complete the whole
transfer. The invariant carries `D.WellFormed srcCap dstCap` directly; its ten
region-disjointness facts are exactly `RegionsDisjoint
D.toPlacement.allRegions`, and together with the two rep `shape` fields
`D.srcPlacement.toPlacement.Valid m` and `D.dstPlacement.toPlacement.Valid m`,
`w2ClientPlacement_valid_iff` yields `D.toPlacement.Valid m` without a
separate invariant conjunct. The initial `m0` footprint confinement over
`D.toPlacement.writeFootprint` supplies the frame for the whole client body.

### `fifo_transfer_member` and `fifo_transfer_run`

```lean
theorem fifo_transfer_member
    (p : Program) (client : SFunc)
    (hclient : p.lookup "fifo_transfer" = some client)
    (hparams : client.params = w2ClientParams)
    (hret : client.ret = STy.u32)
    (hbody : client.body = w2ClientExpectedBody)
    (I : FifoClientInterface p)
    (D : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ0 dstQ0 : List Nat) (m : Mem)
    (hD : D.WellFormed srcCap dstCap) (hn : n < 2 ^ 32)
    (hsrc : I.srcRep.rep D.srcPlacement srcCap srcQ0 m)
    (hdst : I.dstRep.rep D.dstPlacement dstCap dstQ0 m) :
    (fifoTransferType I.srcRep I.dstRep D srcCap dstCap n srcQ0 dstQ0).Member
      (initState client p (w2TransferArgs D srcCap dstCap n) m)

theorem fifo_transfer_run
    (p : Program) (client : SFunc)
    (hclient : p.lookup "fifo_transfer" = some client)
    (hparams : client.params = w2ClientParams)
    (hret : client.ret = STy.u32)
    (hbody : client.body = w2ClientExpectedBody)
    (I : FifoClientInterface p)
    (D : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ0 dstQ0 : List Nat) (m : Mem) (F : Footprint)
    (hD : D.WellFormed srcCap dstCap) (hn : n < 2 ^ 32)
    (hsrc : I.srcRep.rep D.srcPlacement srcCap srcQ0 m)
    (hdst : I.dstRep.rep D.dstPlacement dstCap dstQ0 m)
    (hF : ∀ l, l ∈ F → l ∉ D.toPlacement.writeFootprint) :
    let r := fifoTransfer srcCap dstCap n srcQ0 dstQ0;
    ∃ res : SourceResult,
      Compare.Run p "fifo_transfer" (w2TransferArgs D srcCap dstCap n) m res ∧
      res.v = .int (r.1 : Int) ∧
      I.srcRep.rep D.srcPlacement srcCap r.2.1 res.mem ∧
      I.dstRep.rep D.dstPlacement dstCap r.2.2 res.mem ∧
      WithinFootprint m res.mem (D.toPlacement.writeFootprint.union F) ∧
      ∀ l, l ∈ F → m.cell? l.block l.off = res.mem.cell? l.block l.off
```

The member theorem is proved through `Compare.CTT.Loop.rule_loop` on the
loop state with ghost type `Nat × List Nat × List Nat`, `inv` given by
`fifoClientInv`, `rank := fun g _ _ => fifoClientRank n g.1` and
`own := D.toPlacement.writeFootprint`. The three entry declarations `i = 0`,
`st = 0` and `sz = 0` lead to the loop head with `i = 0`, empty prefix
decomposition and the unfolded `n - 0` transfer. The proof obligations are
discharged as follows:

- **Guard totality and exit.** While `i ≤ n < 2^32`, evaluating `i < n` at
  `u32` is total (`w2_evalCond_loop`). The false branch yields `i = n`; the
  exit statement returns `.int i`, the decomposition at `n - n = 0` gives
  `(n, srcQ, dstQ)`, and the postcondition is met with the invariant memory.
- **Destination-full early return.** On a true guard, `size_call` yields
  `sz = dstQ.length`. If `dstCap ≤ dstQ.length`, the size/full `ite` returns
  `.int i` through `SResumeRet` and `fifoTransferAux_full_dst` with the
  decomposition gives `(i, srcQ, dstQ)`; no pop or push occurs and the
  destination is never over-filled.
- **Empty-source pop failure.** If the source queue is empty,
  `pop_empty_call` returns status `2` with unchanged memory; the `st != 0`
  `ite` returns `.int i`, and `fifoTransferAux_empty_src` with the
  decomposition gives `(i, [], dstQ)`.
- **Successful pop and push.** If `srcQ = v :: restQ`, `pop_ok_call` writes
  `v` to `tmp`, updates the source rep and memory inside the source slots and
  control region together with the shared scratch `tmp`; the destination rep
  is preserved by the destination `frame` using the cross-queue disjointness
  in `D.WellFormed`. The pop status is `0`, so the pop-failure `ite` skips;
  then `push_ok_call` uses `dstQ.length < dstCap`, `wordAt tmp = some v`,
  `v < 2^32` and positive destination capacity to return status `0`, update
  the destination rep to `dstQ ++ [v]` within the destination slots and
  control region, and preserve the source rep by the source `frame`.
- **Unreachable post-push failure.** Under the invariant, the destination has
  room and the capacity is positive, so the push cannot return a nonzero
  status; the post-push failure `ite` is never taken. Its operation-level
  full and bad-capacity branches are nevertheless witnessed separately in the
  Shift module.
- **Step and termination.** `i := i + 1` evaluates without wrap because
  `i + 1 ≤ n < 2^32`. The loop re-test either continues with rank
  `n - (i + 1) < n - i` and the invariant advanced by prefix extension with
  `v` and `fifoTransfer_step_ok`, or exits at `i + 1 = n` to
  `w2ClientLoopRest` with the invariant at `n`. All memory changes stay
  within `D.toPlacement.writeFootprint` by invariant confinement and
  `WithinFootprint` composition.

The `CType.Member` conclusion supplies the halting run.
`fifo_transfer_run` applies `run_of_halts` with `hclient` to obtain
`Compare.Run`, extracts the postcondition, weakens the footprint to
`D.toPlacement.writeFootprint.union F` with `WithinFootprint.mono` and
`FootprintSubset.union_left`, and obtains the cell equality outside `F` from
`WithinFootprint` and `hF`.

## 4. Shift layout proof

### Emitted bodies, function terms and pins

The Shift helper and public wrapper bodies are transcribed from
`experiments/compare/c/w2/shift_impl.c` as exact `SStmt` terms:

- `shiftFifoInitBody`: `if (cap == 0) return 3; ctrl[0] = 0; ctrl[1] = 0;
  return 0;`
- `shiftFifoSizeBody`: `return ctrl[1];`
- `shiftFifoPushBody`: `decl count := ctrl[1]; if (cap == 0) return 3;
  if (count >= cap) return 1; slots[count] = v; ctrl[1] = count + 1;
  return 0;`
- `shiftFifoPopBody`: `decl count := ctrl[1]; decl i := 0; decl v := 0;
  if (cap == 0) return 3; if (count == 0) return 2; v = slots[0];
  out[0] = v; i = 0; while (i + 1 < count) { slots[i] = slots[i + 1];
  i = i + 1; } ctrl[1] = count - 1; return 0;`
- `fifoInitBody`: `decl r := 0; r = shift_fifo_init(ctrl, cap); return r;`
- `fifoSizeBody`: `decl r := 0; r = shift_fifo_size(ctrl); return r;`
- `fifoPushBody`: `decl r := 0; r = shift_fifo_push(slots, ctrl, cap, v);
  return r;`
- `fifoPopBody`: `decl r := 0; r = shift_fifo_pop(slots, ctrl, cap, out);
  return r;`

All bodies use the frozen constructors `SStmt.seq`, `.decl`, `.assign`,
`.ite`, `.loop`, `.ret`, `.call`, `SLValue.var`/`.index`,
`SExpr.var`/`.num`/`.index`/`.arith`/`.cmp`, `SCmpOp.eq/ge/lt/ne` and
`SArithOp.add/sub`. The eight function terms are:

- `shiftFifoInitFunc` (`"shift_fifo_init"`, params `ctrl`, `cap`, return
  `u32`), `shiftFifoSizeFunc` (`"shift_fifo_size"`, param `ctrl`),
  `shiftFifoPushFunc` (`"shift_fifo_push"`, params `slots`, `ctrl`, `cap`,
  `v`), `shiftFifoPopFunc` (`"shift_fifo_pop"`, params `slots`, `ctrl`,
  `cap`, `out`);
- `fifoInitFunc`, `fifoSizeFunc`, `fifoPushFunc`, `fifoPopFunc` using
  `w2InitParams`, `w2SizeParams`, `w2PushParams`, `w2PopParams`
  respectively and the corresponding wrapper bodies.

The eight lookup pins are `w2Shift_shift_init_lookup`,
`w2Shift_shift_size_lookup`, `w2Shift_shift_push_lookup`,
`w2Shift_shift_pop_lookup`, `w2Shift_fifo_init_lookup`,
`w2Shift_fifo_size_lookup`, `w2Shift_fifo_push_lookup` and
`w2Shift_fifo_pop_lookup`; all are `rfl`. The eight body pins are
`shift_fifo_init_body`, `shift_fifo_size_body`, `shift_fifo_push_body`,
`shift_fifo_pop_body`, `fifo_init_body`, `fifo_size_body`, `fifo_push_body`
and `fifo_pop_body`, each equating `bodyOf w2ShiftProg "<name>"` with the
corresponding body term. The wrapper bodies call their layout helpers as
statement calls with destination local `r`, matching the frozen emitted AST
and the source call-site census.

### Shift representation predicate

```lean
def shiftFifoRep (D : W2Placement) (cap : Nat) (q : List Nat) (m : Mem) : Prop :=
  D.WellFormed cap ∧ D.toPlacement.Valid m ∧ q.length ≤ cap ∧
  w2CtlHead m D = some 0 ∧ w2CtlCount m D = some q.length ∧
  (∀ j (hj : j < q.length), w2SlotWord m D j = some (q.get ⟨j, hj⟩))
```

`shiftFifoRep_shape`, `shiftFifoRep_frame` and `shiftFifoRep_bounded` supply
the three `FifoRep` fields: the shape triple `D.WellFormed cap ∧
D.toPlacement.Valid m ∧ q.length ≤ cap`; preservation by memory changes
within a footprint disjoint from `w2DataFootprint D`; and every element
below `2^32`. `w2ShiftFifoRep : FifoRep` is the record assembling those
three proofs. The representation fixes `ctrl[0] = 0`, `ctrl[1] = q.length`
and `slots[j] = q[j]` for `j < q.length`; slots at or beyond `q.length` are
unconstrained, so stale values are allowed. Frame preservation under
`w2DataFootprint D` is what lets one queue's operation preserve the other
queue when the placement's regions are disjoint.

### Helper operation body-run effects

There are nine public helper body-run theorems, each for an arbitrary
continuation `k` and stated over the actual `BodyRun` relation:

- **Init.**
  - `shift_fifo_init_body_run_badCap`: under `w2Shape 0 D` and
    `D.toPlacement.Valid m`, `BodyRun w2ShiftProg shiftFifoInitFunc
    [.ptr D.ctrl.block D.ctrl.off, .int 0] m k (.int 3) m`; the body tests
    `cap == 0` first and returns `3` with unchanged memory.
  - `shift_fifo_init_body_run_ok`: under `D.WellFormed cap` and
    `D.toPlacement.Valid m`, there is `m'` with
    `BodyRun w2ShiftProg shiftFifoInitFunc
    [.ptr D.ctrl.block D.ctrl.off, .int (cap : Int)] m k (.int 0) m'`,
    `shiftFifoRep D cap [] m'` and
    `WithinFootprint m m' D.ctrl.footprint`; the body writes `ctrl[0] = 0`
    then `ctrl[1] = 0`.
- **Size.**
  - `shift_fifo_size_body_run`: under `shiftFifoRep D cap q m`,
    `BodyRun w2ShiftProg shiftFifoSizeFunc
    [.ptr D.ctrl.block D.ctrl.off] m k (.int (q.length : Int)) m`; the body
    returns `ctrl[1]`, cast to `u32`, and `q.length < 2^32` since
    `q.length ≤ cap < 2^31`.
- **Push.**
  - `shift_fifo_push_body_run_ok`: under `shiftFifoRep D cap q m`,
    `q.length < cap` and `w < 2^32`, there is `m'` with
    `BodyRun w2ShiftProg shiftFifoPushFunc
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int (cap : Int), .int (w : Int)] m k (.int 0) m'`,
    `shiftFifoRep D cap (q ++ [w]) m'` and
    `WithinFootprint m m' (w2DataFootprint D)`.
  - `shift_fifo_push_body_run_full`: under `shiftFifoRep D cap q m` and
    `cap ≤ q.length`, the helper returns `.int 1` with unchanged memory.
  - `shift_fifo_push_body_run_badCap`: under `w2Shape 0 D`,
    `D.toPlacement.Valid m`, `w2CtrlReadable D m` and `w < 2^32`, the helper
    returns `.int 3` with unchanged memory; readability supplies the initial
    `ctrl[1]` load before the capacity test.
- **Pop.**
  - `shift_fifo_pop_body_run_ok`: under `shiftFifoRep D cap (v :: restQ) m`,
    there is `m'` with `BodyRun w2ShiftProg shiftFifoPopFunc
    [.ptr D.slots.block D.slots.off, .ptr D.ctrl.block D.ctrl.off,
     .int (cap : Int), .ptr D.tmp.block D.tmp.off] m k (.int 0) m'`,
    `shiftFifoRep D cap restQ m'`, `wordAt m' D.tmp = some v` and
    `WithinFootprint m m' ((w2DataFootprint D).union D.tmp.footprint)`.
  - `shift_fifo_pop_body_run_empty`: under `shiftFifoRep D cap [] m`, the
    helper returns `.int 2` with unchanged memory and leaves `out[0]`
    untouched.
  - `shift_fifo_pop_body_run_badCap`: under `w2Shape 0 D`,
    `D.toPlacement.Valid m` and `w2CtrlReadable D m`, the helper returns
    `.int 3` with unchanged memory.

The pop shifting loop `while (i + 1 < count) { slots[i] = slots[i + 1];
i = i + 1; }` is proved by direct strong induction over `SRunN` loop steps
through the actual `SStep`/`SResume`/continuation machinery, not by
`rule_loop` and not with a ghost loop invariant. The private helpers
`w2Pop_body_iter_run`, `w2Pop_tail_run` and `w2Pop_loop_run` step the loop
body with `SStep.loopEnter`, `SStep.seqStep`, `SStep.assignHeap`,
`SStep.assignLocal`, `SResume.loopTrue` and `SResume.loopFalse`, composing
run segments with `w2_runN_append`. At body entry with index `i`, the
induction invariant records `i + 1 < count`, the copied prefix
`slots[0..i-1] = restQ[0..i-1]`, the remaining suffix
`slots[i..count-1] = (v :: restQ)[i..count-1]`, unchanged `ctrl[1]`,
validity/head/count, and confinement within `w2DataFootprint D`; the rank is
`(count - 1) - i`. Each iteration copies one slot, increments `i` and
re-tests the guard. Exiting at `i = count - 1` leaves all `restQ.length`
slots equal to `restQ`; the tail run writes `ctrl[1] = count - 1` and
returns `0`. The public effect theorem `shift_fifo_pop_body_run_ok` has the
exact statement above. The client loop in `fifo_transfer_member` separately
uses `rule_loop` with the `LoopGhost` invariant/rank from section 3.

### Wrapper call effects and operation interfaces

The wrapper body runs are built from the wrapper lookup/body pins and the
helper body runs under a continuation frame, and the client-call effects are
obtained with `sStep_call_body_run_some` (the same machinery as `rule_call`)
through the private `w2_fifo_call_result` helper. The five public wrapper
call-effect theorems are:

- `w2Shift_fifo_size_call`: under `shiftFifoRep D cap q m`, `dst_ctrl`
  pointing to `D.ctrl` and `dst_cap = cap`,
  `FifoCallResult w2ShiftProg "fifo_size" [SExpr.var "dst_ctrl" ...] "sz"
  env m retTy rest k (.int (q.length : Int)) m`.
- `w2Shift_fifo_push_call_ok`: under `shiftFifoRep D cap q m`, the four
  placement variable premises, `q.length < cap`, `wordAt m D.tmp = some w`
  and `w < 2^32`, there is `m'` with `FifoCallResult ... "fifo_push"
  [dst_slots, dst_ctrl, dst_cap, tmp[0]] "st" ... (.int 0) m'`,
  `shiftFifoRep D cap (q ++ [w]) m'` and
  `WithinFootprint m m' (w2DataFootprint D)`.
- `w2Shift_fifo_push_call_full`: same premises with `cap ≤ q.length` yields
  `FifoCallResult ... (.int 1) m` with unchanged memory.
- `w2Shift_fifo_pop_call_ok`: under `shiftFifoRep D cap (v :: restQ) m` and
  the four source placement variable premises, there is `m'` with
  `FifoCallResult ... "fifo_pop" [src_slots, src_ctrl, src_cap, tmp] "st"
  ... (.int 0) m'`, `shiftFifoRep D cap restQ m'`,
  `wordAt m' D.tmp = some v`, `v < 2^32` and
  `WithinFootprint m m' ((w2DataFootprint D).union D.tmp.footprint)`.
- `w2Shift_fifo_pop_call_empty`: under `shiftFifoRep D cap [] m` and the
  source variable premises, `FifoCallResult ... "fifo_pop" ... (.int 2) m`.

The operation interface values for the Shift program are:

```lean
def w2Shift_fifo_source_ops : FifoSourceOps w2ShiftProg w2ShiftFifoRep :=
  { pop_ok_call := w2Shift_fifo_pop_call_ok
    pop_empty_call := w2Shift_fifo_pop_call_empty }

def w2Shift_fifo_dest_ops : FifoDestOps w2ShiftProg w2ShiftFifoRep :=
  { size_call := w2Shift_fifo_size_call
    push_ok_call := w2Shift_fifo_push_call_ok
    push_full_call := w2Shift_fifo_push_call_full }

def w2Shift_fifo_client_interface : FifoClientInterface w2ShiftProg :=
  { srcRep := w2ShiftFifoRep, dstRep := w2ShiftFifoRep,
    sourceOps := w2Shift_fifo_source_ops, destOps := w2Shift_fifo_dest_ops }
```

The push call effects cover success and full; the bad-capacity push branch is
handled in the wrapper CType membership at `cap = 0`, where no `FifoRep`
exists. The pop call effects cover successful pop and empty; the
bad-capacity pop branch is likewise handled at the wrapper membership.

### Wrapper operation CType memberships

The four public wrapper memberships prove the exact operation effects as
`CType.Member` at the wrapper entries:

- `w2Shift_fifo_init_member`: from `fifoInitType w2ShiftFifoRep D cap .pre`
  at `initState fifoInitFunc w2ShiftProg (w2InitArgs D cap) m`, proves the
  same `CType.Member`. It splits on `cap = 0 ∨ D.WellFormed cap`: at
  `cap = 0` it applies `w2FifoInit_body_run_badCap` and the bad-capacity
  effect branch (`return 3`, unchanged memory); at nonzero it obtains
  `D.WellFormed cap` and applies `w2FifoInit_body_run_ok` to obtain return 0,
  `shiftFifoRep D cap [] m'` and control-footprint confinement.
- `w2Shift_fifo_size_member`: from `fifoSizeType .pre`, applies the size
  body run and proves return `.int q.length`, unchanged memory and empty
  footprint.
- `w2Shift_fifo_push_member`: from `fifoPushType .pre`, splits on `cap = 0`
  for `w2FifoPush_body_run_badCap` and effect status 3, or a stored
  representative queue `q`. In the nonzero branch it splits on
  `q.length < cap`: success uses `w2FifoPush_body_run_ok`, the `fifoPush_ok`
  law, rep extension and data-footprint confinement; otherwise the full
  branch uses `w2FifoPush_body_run_full`, the `fifoPush_full` law and
  unchanged memory.
- `w2Shift_fifo_pop_member`: from `fifoPopType .pre`, splits on `cap = 0`
  for `w2FifoPop_body_run_badCap` and status 3, or a stored queue `q`; then
  splits `q` into `[]` (empty branch via `w2FifoPop_body_run_empty`,
  `fifoPop_empty`, status 2, unchanged memory) and `v :: restQ` (success
  branch via `w2FifoPop_body_run_ok`, `fifoPop_ok`, status 0, `tmp` word and
  data-plus-tmp footprint).

Each proof starts with the wrapper's initial `r = 0` declaration and the
helper call via `sStep_call_body_run_some` under the actual continuation,
returns through the wrapper body run, and closes the `CType.Member` with
`SHaltsTo`, effect predicate and footprint confinement. The package
`Proc` memberships in section 5 are derived from these memberships via
`Proc.member_iff`, `run_of_halts`, `Restores` and the matching `OutputSpec`.

### Concrete operation witnesses and failure branches

`shiftWitnessMem q` has block 1 slots (12 bytes), block 2 control (8 bytes),
block 3 tmp (4 bytes), all writable, `ctrl[0] = 0`, `ctrl[1] = q.length`
and the first words of `q` in the slot region (with zero fill beyond
`q.length`). `w2BadCapPlacement` has `slots := ⟨1, 0, 0⟩`,
`ctrl := ⟨2, 0, 8⟩`, `tmp := ⟨3, 0, 4⟩`; `w2BadCapMem` has block 1 size 0,
block 2 control zeroed and block 3 tmp zeroed, all writable.

The public operation witness and branch theorems are:

- `shiftWitnessMem_rep`: for `q.length ≤ 3` and all elements `< 2^32`,
  `shiftFifoRep w2PlacementWitness 3 q (shiftWitnessMem q)`.
- `w2BadCapPlacement_shape : w2Shape 0 w2BadCapPlacement` and
  `w2BadCapMem_valid : w2BadCapPlacement.toPlacement.Valid w2BadCapMem`.
- `w2Shift_fifo_init_ok_witness`: run `fifo_init` with `w2PlacementWitness`
  and capacity 3 from `shiftWitnessMem []`, result `.int 0` and
  `shiftFifoRep w2PlacementWitness 3 [] res.mem`.
- `w2Shift_fifo_init_badCap_witness`: run `fifo_init` at capacity 0 with
  `w2BadCapMem`, result `.int 3` and unchanged memory.
- `w2Shift_fifo_size_witness`: run `fifo_size` on `shiftWitnessMem [7, 8]`,
  result `.int 2` and unchanged memory.
- `w2Shift_fifo_push_ok_witness`: run `fifo_push` with capacity 3 and value
  9 from `shiftWitnessMem [7, 8]`, result `.int 0` and rep `[7, 8, 9]`.
- `w2Shift_fifo_push_full_witness`: run `fifo_push` with capacity 3 and
  value 10 from `shiftWitnessMem [7, 8, 9]`, result `.int 1` and unchanged
  memory.
- `w2Shift_fifo_push_badCap_witness`: run `fifo_push` at capacity 0 with
  `w2BadCapMem`, result `.int 3` and unchanged memory.
- `w2Shift_fifo_pop_ok_witness`: run `fifo_pop` on `shiftWitnessMem [7, 8]`,
  result `.int 0`, rep `[8]` and `wordAt res.mem tmp = some 7`.
- `w2Shift_fifo_pop_empty_witness`: run `fifo_pop` on `shiftWitnessMem []`,
  result `.int 2` and unchanged memory.
- `w2Shift_fifo_pop_badCap_witness`: run `fifo_pop` at capacity 0 with
  `w2BadCapMem`, result `.int 3` and unchanged memory.

Thus every operation failure branch is witnessed at the operation level:
`badCapacity` for init, push and pop at capacity 0; `full` for push at
capacity 3; `empty` for pop on an empty queue. The successful witnesses
cover the returning status 0 of init, push and pop, and size returns the
stored count.

## 5. Client linked result and AST identity

### Client entry, AST identity and call sites

`w2ClientSig` is `(w2ClientParams.map (·.2), STy.u32)`. The client entry
theorems are:

- `w2Shift_fifo_transfer_lookup` and `w2Ring_fifo_transfer_lookup`:
  `w2ShiftProg.lookup "fifo_transfer" = some w2ClientFunc` and
  `w2RingProg.lookup "fifo_transfer" = some w2ClientFunc`, both `rfl`.
- `w2_client_function_identical`:
  `w2ShiftProg.lookup "fifo_transfer" =
  w2RingProg.lookup "fifo_transfer"`.
- `w2_client_ast_identity_check`: the seven-conjunct identity theorem
  `bodyOf w2ShiftProg "fifo_transfer" = w2ClientExpectedBody`,
  `bodyOf w2RingProg "fifo_transfer" = w2ClientExpectedBody`,
  `bodyOf w2ShiftProg "fifo_transfer" = bodyOf w2RingProg "fifo_transfer"`,
  both wrapper lookups equal to `some w2ClientFunc`, and both
  `lookupSig?` equal to `some w2ClientSig`. Its body identity conjuncts cite
  the frozen shared kernel theorems `Compare.w2_client_body_shift`,
  `Compare.w2_client_body_ring` and `Compare.w2_client_ast_identical`; the
  signature conjuncts follow from the exact transcribed client function term.
- `w2_client_call_sites_shared`: both programs' client bodies have call sites
  `[("fifo_size", 1), ("fifo_pop", 4), ("fifo_push", 4)]`, obtained from
  `Compare.w2Shift_census` and `Compare.w2Ring_census`. The client body calls
  only shared public operations, never a layout helper.

This is the kernel-level identity check between the two layouts: the
`fifo_transfer` entry has identical AST and signature across `w2ShiftProg`
and `w2RingProg`, and the identity follows from the shared emitted body
pins rather than from file equality.

### Shift/Shift linked proof

```lean
theorem w2Shift_transfer_member
    (D : W2ClientPlacement) (srcCap dstCap n : Nat) (srcQ0 dstQ0 : List Nat) (m : Mem)
    (hD : D.WellFormed srcCap dstCap) (hn : n < 2 ^ 32)
    (hsrc : shiftFifoRep D.srcPlacement srcCap srcQ0 m)
    (hdst : shiftFifoRep D.dstPlacement dstCap dstQ0 m) :
    (fifoTransferType w2ShiftFifoRep w2ShiftFifoRep D srcCap dstCap n srcQ0 dstQ0).Member
      (initState w2ClientFunc w2ShiftProg (w2TransferArgs D srcCap dstCap n) m)

theorem w2_shift_shift_linked
    (D : W2ClientPlacement) (srcCap dstCap n : Nat) (srcQ0 dstQ0 : List Nat)
    (m : Mem) (F : Footprint)
    (hD : D.WellFormed srcCap dstCap) (hn : n < 2 ^ 32)
    (hsrc : shiftFifoRep D.srcPlacement srcCap srcQ0 m)
    (hdst : shiftFifoRep D.dstPlacement dstCap dstQ0 m)
    (hF : ∀ l, l ∈ F → l ∉ D.toPlacement.writeFootprint) :
    let r := fifoTransfer srcCap dstCap n srcQ0 dstQ0;
    ∃ res : SourceResult,
      Compare.Run w2ShiftProg "fifo_transfer" (w2TransferArgs D srcCap dstCap n) m res ∧
      res.v = .int (r.1 : Int) ∧
      shiftFifoRep D.srcPlacement srcCap r.2.1 res.mem ∧
      shiftFifoRep D.dstPlacement dstCap r.2.2 res.mem ∧
      WithinFootprint m res.mem (D.toPlacement.writeFootprint.union F) ∧
      ∀ l, l ∈ F → m.cell? l.block l.off = res.mem.cell? l.block l.off
```

Both theorems are direct instantiations of the frozen generic theorems from
section 3 with `I := w2Shift_fifo_client_interface`, `client := w2ClientFunc`,
`w2Shift_fifo_transfer_lookup`, the parameter, return and body equalities by
`rfl`, and the two Shift reps. No client proof is re-run or specialized for
the Shift layout; the actual emitted wrapper calls are discharged through
the call-effect theorems in section 4.

### Concrete client witnesses and failure controls

`w2ClientWitnessMem srcQ dstQ` uses the five blocks of
`w2ClientPlacementWitness`: block 1 source slots, block 2 source control with
head 0 and count `srcQ.length`, block 3 destination slots, block 4
destination control with head 0 and count `dstQ.length`, block 5 zeroed
tmp, all writable, with `next := 6`.
`w2ClientWitnessMem_shift_rep` proves both Shift reps on the source and
destination placements when both lists have length `≤ 3` and all elements
are `< 2^32`.

The concrete client witness and failure-control theorems are:

- `w2Shift_transfer_witnesses`: four conjuncts on the fixed placement with
  capacities 3 and 3, source `[1, 2]` and destination `[7]`:
  - `n = 0`: result `.int 0`, source `[1, 2]`, destination `[7]`;
  - `n = 1`: result `.int 1`, source `[2]`, destination `[7, 1]`;
  - `n = 2`: result `.int 2`, source `[]`, destination `[7, 1, 2]`;
  - `n = 3`: result `.int 2`, source `[]`, destination `[7, 1, 2]`
    (transfer stops when the source becomes empty).
- `w2Shift_transfer_dst_full_witness`: destination `[7, 8, 9]` full at
  capacity 3 with source `[1]` and `n = 1` returns `.int 0` and leaves both
  queues `[1]` and `[7, 8, 9]`: the size/full check stops before popping, so
  no element is lost.
- `w2Shift_transfer_pop_failure_witness`: empty source `[]`, destination
  `[7]`, `n = 1` returns `.int 0` and leaves both queues unchanged: the
  empty-source pop failure returns the current transfer count.
- `w2Shift_client_push_status_zero`: under the destination Shift rep,
  `q.length < dstCap`, matching argument variables and `wordAt m D.tmp = some
  w` with `w < 2^32`, `FifoCallResult w2ShiftProg "fifo_push" ... "st" ...
  (.int 0) m'` with `shiftFifoRep D.dstPlacement dstCap (q ++ [w]) m'` and
  destination-data footprint confinement. This discharges the reachable
  push-success branch of the client.
- `w2Shift_client_badCapacity_unreachable`: under `D.WellFormed srcCap
  dstCap`, both capacities are nonzero and neither `w2PopEffect` at the
  source placement nor `w2PushEffect` at the destination placement can
  return `.int 3`. Together with the frozen invariant and the Shift rep this
  shows the client's post-push failure test is unreachable, while the
  operation-level status 3 branches remain witnessed by section 4.

### Conditional Ring application and Shift package

The conditional Ring theorem applies the same frozen generic member theorem
to `w2RingProg` without defining a Ring representation or placement proof:

```lean
theorem w2Ring_transfer_member
    (Rsrc Rdst : FifoRep)
    (srcOps : FifoSourceOps w2RingProg Rsrc)
    (dstOps : FifoDestOps w2RingProg Rdst)
    (D : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ0 dstQ0 : List Nat) (m : Mem)
    (hD : D.WellFormed srcCap dstCap) (hn : n < 2 ^ 32)
    (hsrc : Rsrc.rep D.srcPlacement srcCap srcQ0 m)
    (hdst : Rdst.rep D.dstPlacement dstCap dstQ0 m) :
    (fifoTransferType Rsrc Rdst D srcCap dstCap n srcQ0 dstQ0).Member
      (initState w2ClientFunc w2RingProg (w2TransferArgs D srcCap dstCap n) m)
```

It is an application of `fifo_transfer_member` with the Ring lookups and
supplied `FifoSourceOps`/`FifoDestOps`; no Ring placement, Ring
representation predicate or Ring operation proof is claimed here.

`w2Shift_fifo_package : FifoPackage w2ShiftProg` records the Shift
implementation as a valid abstract FIFO package:

```lean
def w2Shift_fifo_package : FifoPackage w2ShiftProg :=
  { rep := w2ShiftFifoRep
    sourceOps := w2Shift_fifo_source_ops
    destOps := w2Shift_fifo_dest_ops
    initMember := w2Shift_fifo_package_initMember
    sizeMember := w2Shift_fifo_package_sizeMember
    pushMember := w2Shift_fifo_package_pushMember
    popMember := w2Shift_fifo_package_popMember
    transferMember := w2Shift_fifo_package_transferMember }
```

The four operation fields derive `Proc` membership from the Shift wrapper
CType memberships in `Shift.lean` via `Proc.member_iff`, `run_of_halts`,
the corresponding input predicate, `Restores` and `OutputSpec`;
`transferMember` derives from `w2_shift_shift_linked` at
`Footprint.empty`, with `w2Client_withinFootprint_union_empty` removing the
empty frame. The init member uses the `(cap = 0 ∨ D.WellFormed cap)`
disjunct of `FifoInitInput` to discharge the init pre; the other members
use their input predicates unchanged. No representation detail is exposed
outside the package.

## 6. G3 freeze manifest

### Frozen file table (`g3FreezeFiles` order)

The 28 paths of `g3FreezePaths` followed by `g3SelfPath` form
`g3FreezeFiles`. The pinned SHA-256 values in `g3FreezeEntries` and the
recorded digest of the self-excluded module are:

| # | Path | SHA-256 |
| --- | --- | --- |
| 1 | `experiments/compare/Compare/Shared/Statements.lean` | `a6d7714efd807dca547d49379d461f9a5273e11a38351d0598b9267c3fd748f5` |
| 2 | `experiments/compare/Compare/Shared/LowLevel.lean` | `ca6d7d6c073156b5aab41d6d201e8b7ec033006860a1ea33078935fb11b6dda0` |
| 3 | `experiments/compare/Compare/Shared/Workloads.lean` | `1958aa01f002ba6f91db7d6b6178cedd05265e6708b9777d1c9b4a3fa81e26c5` |
| 4 | `experiments/compare/Compare/Shared/SourceBinding.lean` | `473032f5ca12dd0c7ad98dbd0385c721586864db81e48e9976c34c59745cc6b6` |
| 5 | `experiments/compare/Compare/Shared.lean` | `fe7e233424ddf2a6cf7c1825067e5df3e7eb3359be7105474c751d21cb9d76d6` |
| 6 | `experiments/compare/c/w2/shift_impl.c` | `34f69bcd68c9e6fd149b4b9e91d9f1f33d985dda51be6936f56d9b1b149b99da` |
| 7 | `experiments/compare/c/w2/ring_impl.c` | `fc1f67505a1906719ba886e8c1cf489363fd1be3167758894839dfb052087093` |
| 8 | `experiments/compare/c/w2/client.c` | `45eac8b40d0c8348345aeafa9118a31f775980bc7de94e7f7eefa91047adfa2f` |
| 9 | `experiments/compare/c/w2/w2_shift.c` | `791053c87994bc3e60d9c6498d1fddb530ae6c2e64358828b0d739071c9c8736` |
| 10 | `experiments/compare/c/w2/w2_ring.c` | `f482713d8ba6a11b83d997e96de496dbafcdafa7f41a7a7518cf8c50f4ddb1cd` |
| 11 | `experiments/compare/c/README.md` | `8f1a4eee5d6bbb5bb7e25f58e526d6470367ca6ec791d201fd5984e1757720c7` |
| 12 | `experiments/compare/Compare/CTT/PER.lean` | `09fe4c5c071640501b6f8d1a8eb20003ab5bb4a65b0efb2527effc80c1ba81d5` |
| 13 | `experiments/compare/Compare/CTT/Proc.lean` | `e91b1f83775156221d2d6afb7391a8cf90af355859863ba085017adcda2a0ee4` |
| 14 | `experiments/compare/Compare/CTT/Rules.lean` | `64869bc7b6330969525d305e63f4bf25ec341b22b44aa184c99edffd375730a2` |
| 15 | `experiments/compare/Compare/CTT/Loop.lean` | `9d4119ea84af61c2813282aa825bf1ec62f68004fdb14fdac8110a5cd4c50f57` |
| 16 | `experiments/compare/Compare/CTT/Examples/W0.lean` | `1177581da33aab6262abe9e0caf6a1a216cefff4970a49d8849e3b3a362262cd` |
| 17 | `experiments/compare/Compare/CTT/Examples/W1.lean` | `248164b32105c59ed69c6c5078e4bbb160b05ef97b4022dac70c85ce1b26db0d` |
| 18 | `experiments/compare/Compare/CTT/Fifo/Abstract.lean` | `2013779f97064b5122539f2d3d78119398113d76856199cc281503f3523e0d49` |
| 19 | `experiments/compare/Compare/CTT/Fifo/Shift.lean` | `64ed51d4274e886e0a55ff3429b5532a92c3dba1d6033e827bf8184d32ac3628` |
| 20 | `experiments/compare/lakefile.toml` | `1ae7dc780976cdf1ed8acd03348fb23d8b3784b51a87e14d7e0afe50d4464715` |
| 21 | `experiments/compare/lake-manifest.json` | `7b9152767949da1def576c5bab7cf5c438e0eead18e032402cf874fd4ca48135` |
| 22 | `experiments/compare/lean-toolchain` | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |
| 23 | `lean-toolchain` | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |
| 24 | `lakefile.toml` | `022303ec33be366e6e87e375a89afd8277aa18b120484ef4be5ce46512997490` |
| 25 | `lake-manifest.json` | `ef8c11aea8bcc8d8ebaa2c21a37eff892d0846635d5e816efe5470c58d3c13c6` |
| 26 | `experiments/compare/scripts/differential.sh` | `7d63e4eea7761754c7eff7d60741268ddb75b8e1c527ae92566dabff41a7d898` |
| 27 | `experiments/compare/scripts/import_audit.sh` | `e76e0e03120b8a7b8a516394aad8ee5b3c4e8c42981829a92b8cf318f3c338cd` |
| 28 | `experiments/compare/scripts/probe.sh` | `5534ad3db93d0c6fb81949966c5360564bf71ffd69051e89d6e2d9a22e7ffdd8` |
| 29 | `experiments/compare/Compare/CTT/Fifo/Client.lean` | `230215b48e9150d2136d6076dc7bfa5479abeab3199bb66c454455b227c65e1f` |

### Manifest digest, combined freeze hash and self-exclusion

The canonical manifest row format is:

```
<path> <sha256>\n
```

with one space between path and digest and a trailing newline for every row.
`g3FreezeEntries` has 28 entries whose paths equal `g3FreezePaths` in order
and whose digests are rows 1–28 above; `g3FreezeFiles` is `g3FreezePaths ++
[g3SelfPath]`, the 29 paths including `Fifo/Client.lean`.

- **`g3ManifestDigest`** is the SHA-256 of the UTF-8 concatenation of the 28
  canonical rows in `g3FreezeEntries` order:
  `856db0b6f5b86258a553724bca0aefcbc9587b571fb1f3a02b17bbde8cb39d64`.
- **The combined 29-row freeze hash** is the SHA-256 of the same canonical
  format over all 29 `g3FreezeFiles` rows:
  `ed73d19a91bc1ac807dbcce6b0bbb2e4606fd92e2f48d7ccfd123cd369c5a849`.

The manifest module `experiments/compare/Compare/CTT/Fifo/Client.lean` is
self-excluded from `g3FreezePaths` and `g3FreezeEntries` because a file
cannot contain its own SHA-256 without a fixed-point collision. The Lean
manifest therefore pins the 28 other frozen files and its own
`g3ManifestDigest` over those 28 rows; the docs table records the digest of
`Client.lean` as row 29 and the combined freeze hash over all 29 rows. Any
edit to a path in `g3FreezeFiles` invalidates the corresponding row and
requires a new freeze record; the combined hash is the single 29-file
fingerprint recorded here.

The manifest constants and checks are `G3FreezeEntry` (`path`, `sha256`),
`g3SelfPath`, `g3FreezePaths`, `g3FreezeFiles`, `g3FreezeEntries`,
`g3ManifestDigest`, the private hex-format check `g3IsHex64` and
`g3FreezeCheck` (path list equality, 64-hex lowercase digests,
duplicate-free path check, file-list construction, and membership of
`Fifo/Shift.lean`, `Shared/SourceBinding.lean` and `c/w2/client.c`).
`g3FreezeFiles_paths` and `g3FreezeEntries_paths` are definitional
equalities and `g3FreezeCheck_true` is proved by `decide`.

`g3_shift_only_linked_check` is the Shift-only linked check: it asserts
`g3FreezeCheck = true`, the three frozen membership facts, the Shift
`fifo_transfer` lookup, AST equality between Shift and Ring, the shared
`AdmissionWitness w2ShiftProg "fifo_transfer" ([.ptr .u32, .ptr .u32, .u32,
.ptr .u32, .ptr .u32, .u32, .ptr .u32, .u32], .u32)`, the full
`w2_client_ast_identity_check`, the manifest path equalities and the 29-row
file list. The manifest covers public propositions, admission and client
bytes, the CTT proofs, the comparison harness scripts and the comparison/root
toolchain and Lake files; it does not include EV1 replay files and adds no
script under `experiments/compare/scripts/`.

### Reproducible digest commands

From the repository root, verify every frozen file against the table with:

```sh
sha256sum \
  experiments/compare/Compare/Shared/Statements.lean \
  experiments/compare/Compare/Shared/LowLevel.lean \
  experiments/compare/Compare/Shared/Workloads.lean \
  experiments/compare/Compare/Shared/SourceBinding.lean \
  experiments/compare/Compare/Shared.lean \
  experiments/compare/c/w2/shift_impl.c \
  experiments/compare/c/w2/ring_impl.c \
  experiments/compare/c/w2/client.c \
  experiments/compare/c/w2/w2_shift.c \
  experiments/compare/c/w2/w2_ring.c \
  experiments/compare/c/README.md \
  experiments/compare/Compare/CTT/PER.lean \
  experiments/compare/Compare/CTT/Proc.lean \
  experiments/compare/Compare/CTT/Rules.lean \
  experiments/compare/Compare/CTT/Loop.lean \
  experiments/compare/Compare/CTT/Examples/W0.lean \
  experiments/compare/Compare/CTT/Examples/W1.lean \
  experiments/compare/Compare/CTT/Fifo/Abstract.lean \
  experiments/compare/Compare/CTT/Fifo/Shift.lean \
  experiments/compare/lakefile.toml \
  experiments/compare/lake-manifest.json \
  experiments/compare/lean-toolchain \
  lean-toolchain \
  lakefile.toml \
  lake-manifest.json \
  experiments/compare/scripts/differential.sh \
  experiments/compare/scripts/import_audit.sh \
  experiments/compare/scripts/probe.sh \
  experiments/compare/Compare/CTT/Fifo/Client.lean
```

The canonical manifest digest is reproduced from the 28 literal rows with:

```sh
printf '%s %s\n' \
  experiments/compare/Compare/Shared/Statements.lean a6d7714efd807dca547d49379d461f9a5273e11a38351d0598b9267c3fd748f5 \
  experiments/compare/Compare/Shared/LowLevel.lean ca6d7d6c073156b5aab41d6d201e8b7ec033006860a1ea33078935fb11b6dda0 \
  experiments/compare/Compare/Shared/Workloads.lean 1958aa01f002ba6f91db7d6b6178cedd05265e6708b9777d1c9b4a3fa81e26c5 \
  experiments/compare/Compare/Shared/SourceBinding.lean 473032f5ca12dd0c7ad98dbd0385c721586864db81e48e9976c34c59745cc6b6 \
  experiments/compare/Compare/Shared.lean fe7e233424ddf2a6cf7c1825067e5df3e7eb3359be7105474c751d21cb9d76d6 \
  experiments/compare/c/w2/shift_impl.c 34f69bcd68c9e6fd149b4b9e91d9f1f33d985dda51be6936f56d9b1b149b99da \
  experiments/compare/c/w2/ring_impl.c fc1f67505a1906719ba886e8c1cf489363fd1be3167758894839dfb052087093 \
  experiments/compare/c/w2/client.c 45eac8b40d0c8348345aeafa9118a31f775980bc7de94e7f7eefa91047adfa2f \
  experiments/compare/c/w2/w2_shift.c 791053c87994bc3e60d9c6498d1fddb530ae6c2e64358828b0d739071c9c8736 \
  experiments/compare/c/w2/w2_ring.c f482713d8ba6a11b83d997e96de496dbafcdafa7f41a7a7518cf8c50f4ddb1cd \
  experiments/compare/c/README.md 8f1a4eee5d6bbb5bb7e25f58e526d6470367ca6ec791d201fd5984e1757720c7 \
  experiments/compare/Compare/CTT/PER.lean 09fe4c5c071640501b6f8d1a8eb20003ab5bb4a65b0efb2527effc80c1ba81d5 \
  experiments/compare/Compare/CTT/Proc.lean e91b1f83775156221d2d6afb7391a8cf90af355859863ba085017adcda2a0ee4 \
  experiments/compare/Compare/CTT/Rules.lean 64869bc7b6330969525d305e63f4bf25ec341b22b44aa184c99edffd375730a2 \
  experiments/compare/Compare/CTT/Loop.lean 9d4119ea84af61c2813282aa825bf1ec62f68004fdb14fdac8110a5cd4c50f57 \
  experiments/compare/Compare/CTT/Examples/W0.lean 1177581da33aab6262abe9e0caf6a1a216cefff4970a49d8849e3b3a362262cd \
  experiments/compare/Compare/CTT/Examples/W1.lean 248164b32105c59ed69c6c5078e4bbb160b05ef97b4022dac70c85ce1b26db0d \
  experiments/compare/Compare/CTT/Fifo/Abstract.lean 2013779f97064b5122539f2d3d78119398113d76856199cc281503f3523e0d49 \
  experiments/compare/Compare/CTT/Fifo/Shift.lean 64ed51d4274e886e0a55ff3429b5532a92c3dba1d6033e827bf8184d32ac3628 \
  experiments/compare/lakefile.toml 1ae7dc780976cdf1ed8acd03348fb23d8b3784b51a87e14d7e0afe50d4464715 \
  experiments/compare/lake-manifest.json 7b9152767949da1def576c5bab7cf5c438e0eead18e032402cf874fd4ca48135 \
  experiments/compare/lean-toolchain ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c \
  lean-toolchain ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c \
  lakefile.toml 022303ec33be366e6e87e375a89afd8277aa18b120484ef4be5ce46512997490 \
  lake-manifest.json ef8c11aea8bcc8d8ebaa2c21a37eff892d0846635d5e816efe5470c58d3c13c6 \
  experiments/compare/scripts/differential.sh 7d63e4eea7761754c7eff7d60741268ddb75b8e1c527ae92566dabff41a7d898 \
  experiments/compare/scripts/import_audit.sh e76e0e03120b8a7b8a516394aad8ee5b3c4e8c42981829a92b8cf318f3c338cd \
  experiments/compare/scripts/probe.sh 5534ad3db93d0c6fb81949966c5360564bf71ffd69051e89d6e2d9a22e7ffdd8 \
| sha256sum
```

It exits with
`856db0b6f5b86258a553724bca0aefcbc9587b571fb1f3a02b17bbde8cb39d64`.
Adding the final pair
`experiments/compare/Compare/CTT/Fifo/Client.lean 230215b48e9150d2136d6076dc7bfa5479abeab3199bb66c454455b227c65e1f`
to the same `printf` list reproduces the combined 29-row freeze hash:

```sh
printf '%s %s\n' \
  experiments/compare/Compare/Shared/Statements.lean a6d7714efd807dca547d49379d461f9a5273e11a38351d0598b9267c3fd748f5 \
  experiments/compare/Compare/Shared/LowLevel.lean ca6d7d6c073156b5aab41d6d201e8b7ec033006860a1ea33078935fb11b6dda0 \
  experiments/compare/Compare/Shared/Workloads.lean 1958aa01f002ba6f91db7d6b6178cedd05265e6708b9777d1c9b4a3fa81e26c5 \
  experiments/compare/Compare/Shared/SourceBinding.lean 473032f5ca12dd0c7ad98dbd0385c721586864db81e48e9976c34c59745cc6b6 \
  experiments/compare/Compare/Shared.lean fe7e233424ddf2a6cf7c1825067e5df3e7eb3359be7105474c751d21cb9d76d6 \
  experiments/compare/c/w2/shift_impl.c 34f69bcd68c9e6fd149b4b9e91d9f1f33d985dda51be6936f56d9b1b149b99da \
  experiments/compare/c/w2/ring_impl.c fc1f67505a1906719ba886e8c1cf489363fd1be3167758894839dfb052087093 \
  experiments/compare/c/w2/client.c 45eac8b40d0c8348345aeafa9118a31f775980bc7de94e7f7eefa91047adfa2f \
  experiments/compare/c/w2/w2_shift.c 791053c87994bc3e60d9c6498d1fddb530ae6c2e64358828b0d739071c9c8736 \
  experiments/compare/c/w2/w2_ring.c f482713d8ba6a11b83d997e96de496dbafcdafa7f41a7a7518cf8c50f4ddb1cd \
  experiments/compare/c/README.md 8f1a4eee5d6bbb5bb7e25f58e526d6470367ca6ec791d201fd5984e1757720c7 \
  experiments/compare/Compare/CTT/PER.lean 09fe4c5c071640501b6f8d1a8eb20003ab5bb4a65b0efb2527effc80c1ba81d5 \
  experiments/compare/Compare/CTT/Proc.lean e91b1f83775156221d2d6afb7391a8cf90af355859863ba085017adcda2a0ee4 \
  experiments/compare/Compare/CTT/Rules.lean 64869bc7b6330969525d305e63f4bf25ec341b22b44aa184c99edffd375730a2 \
  experiments/compare/Compare/CTT/Loop.lean 9d4119ea84af61c2813282aa825bf1ec62f68004fdb14fdac8110a5cd4c50f57 \
  experiments/compare/Compare/CTT/Examples/W0.lean 1177581da33aab6262abe9e0caf6a1a216cefff4970a49d8849e3b3a362262cd \
  experiments/compare/Compare/CTT/Examples/W1.lean 248164b32105c59ed69c6c5078e4bbb160b05ef97b4022dac70c85ce1b26db0d \
  experiments/compare/Compare/CTT/Fifo/Abstract.lean 2013779f97064b5122539f2d3d78119398113d76856199cc281503f3523e0d49 \
  experiments/compare/Compare/CTT/Fifo/Shift.lean 64ed51d4274e886e0a55ff3429b5532a92c3dba1d6033e827bf8184d32ac3628 \
  experiments/compare/lakefile.toml 1ae7dc780976cdf1ed8acd03348fb23d8b3784b51a87e14d7e0afe50d4464715 \
  experiments/compare/lake-manifest.json 7b9152767949da1def576c5bab7cf5c438e0eead18e032402cf874fd4ca48135 \
  experiments/compare/lean-toolchain ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c \
  lean-toolchain ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c \
  lakefile.toml 022303ec33be366e6e87e375a89afd8277aa18b120484ef4be5ce46512997490 \
  lake-manifest.json ef8c11aea8bcc8d8ebaa2c21a37eff892d0846635d5e816efe5470c58d3c13c6 \
  experiments/compare/scripts/differential.sh 7d63e4eea7761754c7eff7d60741268ddb75b8e1c527ae92566dabff41a7d898 \
  experiments/compare/scripts/import_audit.sh e76e0e03120b8a7b8a516394aad8ee5b3c4e8c42981829a92b8cf318f3c338cd \
  experiments/compare/scripts/probe.sh 5534ad3db93d0c6fb81949966c5360564bf71ffd69051e89d6e2d9a22e7ffdd8 \
  experiments/compare/Compare/CTT/Fifo/Client.lean 230215b48e9150d2136d6076dc7bfa5479abeab3199bb66c454455b227c65e1f \
| sha256sum
```

It exits with
`ed73d19a91bc1ac807dbcce6b0bbb2e4606fd92e2f48d7ccfd123cd369c5a849`.
Both digests match the Lean constants `g3ManifestDigest` and the table rows;
changing any frozen file or the manifest module requires updating the table,
`g3FreezeEntries`/`g3ManifestDigest` and the combined freeze record.

## 7. Deliberate sibling `imperative-ctt` differences

The sibling `imperative-ctt` development is not imported, required or depended
on by any of these modules; the comparison is in prose only. The adopted
patterns are the abstract queue list interface with concrete representation
predicates and operation tables, the client parameterized over an abstract
interface with two independently represented queues, freezing the client
interface and bytes with a recorded manifest, and complete axiom/failure
records.

Deliberate SeaLean C differences:

- **No second operational semantics or resource PCM.** The sibling has an
  independent untyped command language and a separation/PCM layer for its
  heap. Here every definition is over SeaLean C `SState`, `SStep`, `SCont`,
  `SHaltsTo`, `SRunN`, the block/byte `Mem`, `WithinFootprint` and the shared
  `Compare.Shared` FIFO list vocabulary. There is no separating conjunction,
  no duplicated heap model and no new evaluation relation.
- **No raise/try or exception outcomes.** The sibling has exception outcomes
  and `try`/`catch`. SeaLean C faults are terminal non-returning `Fault`
  outcomes; call faults, indexing/store faults and `SResume` faults are not
  lifted into normal status values. The FIFO status codes are ordinary C
  `u32` return values; well-formed operations are proved total/fault-free,
  and `badCapacity` is a returned status, not a fault.
- **Continuation and body-run machinery.** Calls are source `SStmt.call`
  statements with explicit `SCont.frame`, return unwinding through
  `SResumeRet.frameSome`/`.seq`/`.loop` and `RetPass`. Helper calls are
  discharged with `BodyRun` and `sStep_call_body_run_some`/`rule_call` under
  the actual continuation. The pop shifting loop is proved by direct strong
  induction over `SRunN` steps through actual `SStep`/`SResume`/continuation
  machinery without `rule_loop`; the client loop uses `rule_loop` with ghost
  state, owned footprint, rank and body runs. There is no high-level
  `let`/`enqueue`/`dequeue` translation: the client is the actual emitted C
  AST.
- **Representation abstraction by `rep` predicates and call effects.** The
  abstract interface is the Lean structures `FifoRep`, `FifoSourceOps`,
  `FifoDestOps`, `FifoClientInterface` and `FifoPackage` over `CType`,
  `OutputSpec`, `ObservationPolicy`, `Proc` and `Package` vocabulary.
  There is no sealed module object or dynamic dispatch; the two layouts are
  linked source function definitions (`shift_fifo_*`/`ring_fifo_*`) under
  shared public wrapper names (`fifo_init`/`fifo_size`/`fifo_push`/`fifo_pop`)
  and a shared `fifo_transfer` AST. Later mixed pairings instantiate the same
  theorem with operation specs whose helpers resolve through the linked
  program, not through an object-level representation parameter.
- **Memory model and bounded capacity.** `Mem` is a finite block/byte heap
  with per-byte write permissions, 32-bit chunks, alignment and
  `WithinFootprint`. Slots, control and scratch are byte regions with
  `W2Placement` lengths (`4 * cap`, 8, 4) and `0 < cap < 2^31` so `head +
  count` cannot wrap `uint32_t`. The sibling's finite heap of integer arrays
  is not used. Capacity 0 is represented by `w2Shape 0` without positivity so
  `badCapacity` is witnessed at the operation level, while `FifoRep` and the
  client require well-formed positive capacities.
- **Client verified over actual linked calls.** The sibling client proof is
  parametric over its abstract interface. Here the generic theorem is
  parameterized by abstract call results `FifoCallResult`, and the Shift
  instantiation discharges the actual emitted calls `fifo_size`, `fifo_pop`
  and `fifo_push` and their helper calls `shift_fifo_*` with source
  continuations and body-run machinery. The AST identity check is a kernel
  theorem over the emitted `w2ShiftProg`/`w2RingProg` bodies, not a file
  comparison.
- **No Iris or second proof arm.** No module imports `Iris` or `Compare.Iris`
  and no Iris adequacy claim is made; the public targets are `Compare.Run`,
  `CType.Member`, `Proc`, `Package` and the abstract FIFO effects over the
  SeaLean source semantics.
- **No shared proof-relevant refinement or sealed `Certified` objects.** The
  sibling's `CompRefines`/`Certified` wrappers and representation synthesis
  are not imported or reproduced; the comparison uses `FifoPackage`, `Proc`
  membership and the generic client theorem.

## 8. Evidence and limits

### Build target and public declaration census

The three modules build in the isolated Lake package `experiments/compare`
under the pinned toolchain recorded in [the comparison package record](package.md).
The exact build target, run from `experiments/compare`, is:

```sh
lake build Compare.CTT.Fifo.Abstract Compare.CTT.Fifo.Shift Compare.CTT.Fifo.Client
```

The module line counts are `2223` for `Abstract.lean`, `5145` for
`Shift.lean` and `1045` for `Client.lean` (`8413` total). The public
declaration census has `105` public declarations in `Abstract.lean` (`45`
theorems and `60` definitions/structures), `73` in `Shift.lean` (`49`
theorems and `24` definitions/structures) and `28` in `Client.lean` (`18`
theorems and `10` definitions/structures), for `206` public declarations
total. Private helpers are `44` in `Abstract.lean`, `175` in `Shift.lean`
and `41` in `Client.lean`; they add no public surface and their axiom
dependencies propagate to public callers.

**`Compare.CTT.Fifo.Abstract` definitions/structures (60):** `w2Shape`,
`w2DataFootprint`, `w2WriteFootprint`, `w2WordAt`, `w2CtlHead`,
`w2CtlCount`, `w2SlotWord`, `w2CtrlReadable`, `W2ClientPlacement`
(`toPlacement`, `srcPlacement`, `dstPlacement`, `writeFootprint`,
`WellFormed`), `w2InitParams`, `w2SizeParams`, `w2PushParams`,
`w2PopParams`, `w2ClientParams`, `w2InitArgs`, `w2SizeArgs`, `w2PushArgs`,
`w2PopArgs`, `w2TransferArgs`, `w2ClientFunc`, `w2ClientPlacementWitness`,
`FifoRep`, `FifoCallResult`, `FifoSourceOps`, `FifoDestOps`,
`FifoClientInterface`, `fifoStatusPolicy`, `fifoTransferPolicy`,
`w2InitEffect`, `w2SizeEffect`, `w2PushEffect`, `w2PopEffect`,
`w2TransferEffect`, `w2InitOut`, `w2SizeOut`, `w2PushOut`, `w2PopOut`,
`w2TransferOut`, `fifoInitType`, `fifoSizeType`, `fifoPushType`,
`fifoPopType`, `fifoTransferType`, `FifoInitInput`, `FifoSizeInput`,
`FifoPushInput`, `FifoPopInput`, `FifoTransferInput`, `fifoProgramPackage`,
`FifoPackage`, `w2ClientLoopCond`, `w2ClientLoopBody`, `w2ClientLoopRest`,
`fifoClientInv`, `fifoClientRank`.

**`Compare.CTT.Fifo.Abstract` theorems (45):** `fifoStatus_code_ofCode`,
`fifoStatus_ofCode_code`, `fifoStatus_ofCode_none`, `fifoStatus_code_lt`,
`fifoSize_nil`, `fifoSize_cons`, `fifoSize_append_single`,
`fifoPush_badCap`, `fifoPush_ok`, `fifoPush_full`, `fifoPush_status_cases`,
`fifoPush_badCap_cases`, `fifoPush_full_cases`, `fifoPush_ok_cases`,
`fifoPush_length_le`, `fifoPush_ok_length`, `fifoPop_badCap`,
`fifoPop_empty`, `fifoPop_ok`, `fifoPop_status_cases`, `fifoPop_ok_cases`,
`fifoPop_empty_cases`, `fifoPop_badCap_cases`, `fifoPop_ok_length`,
`fifoPop_failure_unchanged`, `fifoTransferAux_zero`,
`fifoTransferAux_empty_src`, `fifoTransferAux_full_dst`,
`fifoTransfer_step_ok`, `fifoTransfer_step_full`,
`fifoTransfer_step_empty`, `fifoTransfer_step_badSrcCap`,
`fifoTransfer_step_badDstCap`, `fifoTransfer_length_sum`,
`fifoTransfer_count_le_fuel`, `fifoTransfer_prefix`,
`fifoTransfer_prefix_decomp`, `w2WellFormed_iff`, `w2WriteFootprint_eq`,
`w2ClientPlacement_valid_iff`, `w2ClientPlacement_wellFormed_src`,
`w2ClientPlacement_wellFormed_dst`, `w2ClientPlacement_witness`,
`fifo_transfer_member`, `fifo_transfer_run`.

**`Compare.CTT.Fifo.Shift` definitions (24):** `shiftFifoInitBody`,
`shiftFifoSizeBody`, `shiftFifoPushBody`, `shiftFifoPopBody`, `fifoInitBody`,
`fifoSizeBody`, `fifoPushBody`, `fifoPopBody`, `shiftFifoInitFunc`,
`shiftFifoSizeFunc`, `shiftFifoPushFunc`, `shiftFifoPopFunc`, `fifoInitFunc`,
`fifoSizeFunc`, `fifoPushFunc`, `fifoPopFunc`, `shiftFifoRep`,
`w2ShiftFifoRep`, `w2Shift_fifo_source_ops`, `w2Shift_fifo_dest_ops`,
`w2Shift_fifo_client_interface`, `shiftWitnessMem`, `w2BadCapPlacement`,
`w2BadCapMem`.

**`Compare.CTT.Fifo.Shift` theorems (49):** `w2Shift_shift_init_lookup`,
`w2Shift_shift_size_lookup`, `w2Shift_shift_push_lookup`,
`w2Shift_shift_pop_lookup`, `w2Shift_fifo_init_lookup`,
`w2Shift_fifo_size_lookup`, `w2Shift_fifo_push_lookup`,
`w2Shift_fifo_pop_lookup`, `shift_fifo_init_body`, `shift_fifo_size_body`,
`shift_fifo_push_body`, `shift_fifo_pop_body`, `fifo_init_body`,
`fifo_size_body`, `fifo_push_body`, `fifo_pop_body`, `shiftFifoRep_shape`,
`shiftFifoRep_frame`, `shiftFifoRep_bounded`, `shift_fifo_init_body_run_badCap`,
`shift_fifo_init_body_run_ok`, `shift_fifo_size_body_run`,
`shift_fifo_push_body_run_ok`, `shift_fifo_push_body_run_full`,
`shift_fifo_push_body_run_badCap`, `shift_fifo_pop_body_run_ok`,
`shift_fifo_pop_body_run_empty`, `shift_fifo_pop_body_run_badCap`,
`w2Shift_fifo_size_call`, `w2Shift_fifo_push_call_ok`,
`w2Shift_fifo_push_call_full`, `w2Shift_fifo_pop_call_ok`,
`w2Shift_fifo_pop_call_empty`, `w2Shift_fifo_init_member`,
`w2Shift_fifo_size_member`, `w2Shift_fifo_push_member`,
`w2Shift_fifo_pop_member`, `shiftWitnessMem_rep`, `w2BadCapPlacement_shape`,
`w2BadCapMem_valid`, `w2Shift_fifo_init_ok_witness`,
`w2Shift_fifo_init_badCap_witness`, `w2Shift_fifo_size_witness`,
`w2Shift_fifo_push_ok_witness`, `w2Shift_fifo_push_full_witness`,
`w2Shift_fifo_push_badCap_witness`, `w2Shift_fifo_pop_ok_witness`,
`w2Shift_fifo_pop_empty_witness`, `w2Shift_fifo_pop_badCap_witness`.

**`Compare.CTT.Fifo.Client` definitions (10):** `w2ClientSig`,
`w2ClientWitnessMem`, `w2Shift_fifo_package`, `G3FreezeEntry`, `g3SelfPath`,
`g3FreezePaths`, `g3FreezeFiles`, `g3FreezeEntries`, `g3ManifestDigest`,
`g3FreezeCheck`.

**`Compare.CTT.Fifo.Client` theorems (18):** `w2Shift_fifo_transfer_lookup`,
`w2Ring_fifo_transfer_lookup`, `w2_client_function_identical`,
`w2_client_ast_identity_check`, `w2_client_call_sites_shared`,
`w2Shift_transfer_member`, `w2_shift_shift_linked`,
`w2Shift_client_push_status_zero`, `w2Shift_client_badCapacity_unreachable`,
`w2ClientWitnessMem_shift_rep`, `w2Shift_transfer_witnesses`,
`w2Shift_transfer_dst_full_witness`, `w2Shift_transfer_pop_failure_witness`,
`w2Ring_transfer_member`, `g3FreezeFiles_paths`, `g3FreezeEntries_paths`,
`g3FreezeCheck_true`, `g3_shift_only_linked_check`.

### Axioms, forbidden devices and import scans

The axiom report covers every public theorem (`45 + 49 + 18 = 112`) together
with the proof-bearing package and client-interface definitions
`w2Shift_fifo_package` and `w2Shift_fifo_client_interface`, `114` reports in
all. Every report depends only on a subset of `{propext, Classical.choice,
Quot.sound}`; no report contains `sorryAx`. Lookup and body pins and the
manifest path theorems depend on no axioms; `w2_client_ast_identity_check`,
`w2_client_call_sites_shared`, most pure law lemmas and the lookup/identity
setup depend only on `propext` or `propext, Quot.sound`; the semantic proofs
and witnesses depend on the allowed subsets, with the client and Shift main
proofs using `[propext, Classical.choice, Quot.sound]`.

The forbidden-device scan:

```sh
grep -nE '\b(sorry|admit|native_decide|axiom)\b' \
  experiments/compare/Compare/CTT/Fifo/Abstract.lean \
  experiments/compare/Compare/CTT/Fifo/Shift.lean \
  experiments/compare/Compare/CTT/Fifo/Client.lean || true
```

produces no matches in the three modules: they contain no `sorry`, `admit`,
`native_decide` or `axiom`. The Iris import scan:

```sh
grep -nE '^[[:space:]]*import[[:space:]]+.*(Iris|Compare\.Iris)' \
  experiments/compare/Compare/CTT/Fifo/Abstract.lean \
  experiments/compare/Compare/CTT/Fifo/Shift.lean \
  experiments/compare/Compare/CTT/Fifo/Client.lean || true
```

also produces no matches; none of the three modules imports `Iris` or
`Compare.Iris`.

The repository prose lint check reports no findings for this page in
`register` mode, and in `commands` mode reports only advisory unknown-driver
rows for the displayed `lake build`, `grep` and `true` commands.

The proof-receipt procedure runs per module after the module's final bytes
are fixed: it records the module source SHA-256, the build log, the
`module.olean.trace`, imports, toolchain and the axiom assumptions produced
from the `#print axioms` census, checks the source digest against the final
module bytes, and stores the receipt, build log, trace and axiom report
outside the repository. The three module source SHA-256 values for this
freeze are:

- `Abstract.lean`: `2013779f97064b5122539f2d3d78119398113d76856199cc281503f3523e0d49`;
- `Shift.lean`: `64ed51d4274e886e0a55ff3429b5532a92c3dba1d6033e827bf8184d32ac3628`;
- `Client.lean`: `230215b48e9150d2136d6076dc7bfa5479abeab3199bb66c454455b227c65e1f`.

The source digest of this page is recorded alongside those module digests.
No evidence file is stored in the repository.

The root gate is run from the repository root after the three modules build:
`lake build SealeanAll && bash tests/checks/axioms.sh`. The root `Sealean`
package, root Lake files, root manifest and root toolchain are unchanged by
this work; the recorded gate log reports `Build completed successfully (138
jobs)` followed by the root axiom report.

### Explicit non-claims and limits

- **No compiler, loader or full C type system claim.** No compiler, loader,
  LLVM, ABI, lowering or runtime correspondence is asserted; the rules and
  CTT memberships are semantic implications for the named source functions
  and statement shapes, not a complete syntactic C type system. The shared
  source-binding trust boundary applies.
- **Capacity zero and well-formedness.** `W2Placement.WellFormed cap`
  requires `0 < cap < 2^31`. Capacity `0` is covered at the operation level
  by `w2Shape 0` and `w2InitEffect`/`w2PushEffect`/`w2PopEffect` returning
  `badCapacity = 3`; it is not part of a `FifoRep` representation or a
  client precondition. `FifoRep.shape` and `W2ClientPlacement.WellFormed`
  carry the positive bounded capacities used by the client theorem.
- **Client placement scope.** The client theorem fixes `n < 2^32`,
  well-formed positive `srcCap`/`dstCap`, pairwise disjoint slots/control
  regions with one shared scratch `tmp`, and source/destination reps. It does
  not claim behavior for overlapping placements, uninitialized memory or
  capacities `≥ 2^31`.
- **Transfer stopping behavior.** `fifoTransfer` stops when the source is
  empty, the destination reaches capacity or a pop/push fails. The client
  checks `fifo_size(dst_ctrl) >= dst_cap` before popping, so a full
  destination never loses an element. The post-push failure return in the
  client is unreachable under the invariant; the operation-level full,
  empty and bad-capacity branches are still witnessed in the Shift module.
- **Ring scope.** `w2Ring_transfer_member` is a conditional application
  theorem only; no Ring placement, Ring representation predicate or Ring
  operation proof is claimed here.
- **Manifest scope.** The G3 manifest pins file hashes, not a cryptographic
  proof of correctness. The Lean manifest module is self-excluded from the
  Lean entry list; its own digest and the combined freeze hash are recorded
  in the docs table and reproducible from the displayed commands. No EV1
  replay script is added or changed.
- **No performance or Iris claim.** No runtime, wall-clock, token or
  benchmark claim is made here; cost and timing belong to later comparison
  reporting. No Iris or `Compare.Iris` import is used and no Iris adequacy
  theorem is asserted.
