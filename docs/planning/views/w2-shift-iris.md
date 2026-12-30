# Iris FIFO representation package and the W2 Shift client

This page records the abstract FIFO laws, the Iris representation and operation
interfaces, the Shift layout proof, the shared linked `fifo_transfer` client
proof and the G3 freeze manifest in:

- [`experiments/compare/Compare/Iris/Fifo/Abstract.lean`](../../../experiments/compare/Compare/Iris/Fifo/Abstract.lean);
- [`experiments/compare/Compare/Iris/Fifo/Shift.lean`](../../../experiments/compare/Compare/Iris/Fifo/Shift.lean);
- [`experiments/compare/Compare/Iris/Fifo/Client.lean`](../../../experiments/compare/Compare/Iris/Fifo/Client.lean).

The three modules form an isolated layer over SeaLean's existing C source
semantics, the frozen shared comparison foundation and the Iris relational
layer. They introduce no second executable language, state model, evaluation
relation or heap, and they import no `Compare.CTT` module. Every declaration
described here is in namespace `Compare.Iris`; names are unqualified in that
namespace while module paths remain `Compare.Iris.Fifo.*`.

The page consumes unchanged the shared statements, low-level memory vocabulary,
workload descriptors, source bindings and emitted-program pins of
`Compare.Shared`, and the specification machine, relational trace, `Refines`
judgment, generic unary lifting, abstract-operation and client-compatibility
rules of `Compare.Iris.SpecMachine` and `Compare.Iris.Rel`. The Iris layer is
recorded in
[the sequential ReLoC adaptation page](relo-adaptation.md),
[the Iris language page](iris-language.md),
[the W0 Iris page](w0-iris.md) and
[the W1 Iris page](w1-iris.md); the shared foundation is recorded in
[the frozen shared statements page](statements.md) and
[the comparison package record](package.md). The CTT FIFO development is
recorded in [the CTT FIFO page](w2-shift-ctt.md) for comparison in prose only;
none of the three modules imports it. The frozen fixture bytes and assembly
rule are recorded in
[the comparison C fixtures](../../../experiments/compare/c/README.md).

## 1. Purpose, scope, trust boundaries and exact imports

### Owned modules and exact imports

`Compare.Iris.Fifo.Abstract` in
`experiments/compare/Compare/Iris/Fifo/Abstract.lean` defines the abstract FIFO
status, size, push, pop and transfer laws, the W2 storage envelope, the
two-queue client placement, the representation interface, the call-result
relation and operation interfaces, the effect predicates, input predicates and
`SequentialContract` wrappers, the `FifoPackage` vocabulary, the frozen generic
client invariant and rank, the source-level unary realization, and the generic
client run, relational-membership and compatibility theorems. Its exact
imports are:

```lean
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

`Compare.Iris.Fifo.Shift` in
`experiments/compare/Compare/Iris/Fifo/Shift.lean` defines the Shift helper and
public wrapper bodies and function terms, their lookup and body pins, the Shift
representation predicate and its `FifoRep` record, the nine helper body-run
effects, the five wrapper call effects, the source and destination operation
interfaces for `w2ShiftProg`, the four `Compare.Verified` operation targets, the
concrete witness placements and memories and the operation witness theorems.
Its exact imports are:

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

`Compare.Iris.Fifo.Client` in
`experiments/compare/Compare/Iris/Fifo/Client.lean` defines the client entry
signature, the witness memory and the Shift client specification, the lookup,
AST identity and call-site checks, the Shift/Shift linked run, `Refines` and
`ClientSpec` theorems, the push-status and unreachable-bad-capacity branch
controls, the two-queue witness memory and concrete client witnesses, the
transfer `Compare.Verified` target, the Shift FIFO package, the four
operation-level Shift/Shift `Refines` theorems, and the G3 freeze manifest
constants and checks. Its exact imports are:

```lean
import Compare.Iris.Fifo.Abstract
import Compare.Iris.Fifo.Shift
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
`Compare.CTT`; the root `Sealean` package, root Lake files, root manifest, root
toolchain file and shared comparison modules are not modified. The three
modules belong only to the isolated package under `experiments/compare/`.

### Frozen fixture bytes and assembly rule

The W2 Shift and Ring programs are the frozen shared emitted programs
`Compare.w2ShiftProg` and `Compare.w2RingProg`, generated by the
`candidateProgram` elaborator from `Sealean.C.Source.Candidate`, invoked by
`Compare.Shared.SourceBinding`, from the frozen C fixture bytes:

- `experiments/compare/c/w2/shift_impl.c` - Shift layout helpers and public
  wrappers;
- `experiments/compare/c/w2/ring_impl.c` - Ring layout helpers and public
  wrappers;
- `experiments/compare/c/w2/client.c` - the shared `fifo_transfer` client body
  (564 bytes, no typedef);
- `experiments/compare/c/w2/w2_shift.c` - the complete Shift translation unit;
- `experiments/compare/c/w2/w2_ring.c` - the complete Ring translation unit.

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
witnesses `Compare.w2Shift_admission` / `Compare.w2Ring_admission`. The Iris
modules add no fixture bytes and no second emitted-program source.

### Scope and trust boundaries

- **Source semantics are consumed, not redefined.** Every definition, effect
  predicate, contract, body-run fact, call effect and client theorem is stated
  over `Sealean.C.Source` and `Sealean.Contracts`: `Program`, `SFunc`, `SStmt`,
  `SCont`, `SState`, `SOutcome`, `SStep`, `SResume`, `SResumeRet`, `SRunN`,
  `SHaltsTo`, `initState`, `evalExpr`, `evalCond`, `evalArgs`, `evalAddr`,
  `storeLValue`, `castVal`, `bindParams`, `Env`, `Mem`, `MemVal`, `Chunk`,
  `Val`, `Fault`, `RetPass`, `BodyRun`, `sStep_call_body_run_some`,
  `bodyRun_halts`, `Compare.Run`, `WithinFootprint`, `Footprint`,
  `FootprintSubset`, `Word` and `wordAt`.
- **Shared FIFO vocabulary is consumed, not redeclared.** `Compare.fifoSize`,
  `Compare.fifoPush`, `Compare.fifoPop`, `Compare.fifoTransferAux`,
  `Compare.fifoTransfer`, `Compare.FifoStatus` with `code`/`ofCode`,
  `Compare.W2Op`, `Compare.w2OpSig`, `Compare.W2Placement`,
  `Compare.w2PlacementWitness` and `Compare.w2ClientExpectedBody` come from the
  frozen shared modules. The public wrappers and helper entry names are the
  emitted names from the frozen unit bytes. The client loop condition, loop
  body and exit statement are defined locally in `Abstract` over that frozen
  client body.
- **Iris relational infrastructure is consumed unchanged.** `SpecMachine`,
  `RightToken`, `RightReachFrom`, `RightAdvance`, `RightTerminal`, `RelTrace`,
  `RelTraceF`, `rel_frame_third_resource`, `Refines`, `UnarySpec`,
  `UnarySpec.RealizedBy`, `unary_lifting_refines`, `AbstractOp`, `contractOp`,
  `verified_realizes_op`, `abstract_operation_rule`, `ClientSpec` and
  `client_compatibility` are used as defined in `Compare.Iris.SpecMachine` and
  `Compare.Iris.Rel`. No new relational semantics, inference rule or ghost
  resource is introduced.
- **No second operational semantics or fault lifting.** Faults are terminal
  non-returning `Fault` outcomes; call faults, indexing/store faults and
  `SResume` faults are not lifted into normal status values. The FIFO status
  codes are ordinary C `u32` return values, and well-formed operations are
  proved total and fault-free. `badCapacity` is a returned status value, not a
  fault.
- **No compiler or lowering claim.** No statement asserts a C compiler, loader,
  LLVM, ABI or lowering correspondence. The shared source-binding trust
  boundary in [the shared statements page](statements.md) applies unchanged:
  emitted programs are kernel-checked source terms; separate compiled execution
  is outside this claim.
- **No CTT type or procedure layer.** The modules do not import `Compare.CTT`
  and do not use or reproduce CTT `CType`, `Proc`, `Package`, `OutputSpec` or
  `ObservationPolicy` vocabulary. Operation targets are frozen
  `Compare.Verified` contracts and Iris `Refines` theorems; status and failure
  conventions are represented by abstract list laws, effect predicates, contract
  wrappers and concrete witness runs.
- **Client AST identity boundary.** The identity theorem
  `w2_client_ast_identity_check` checks the emitted client bodies and lookup
  signatures of `w2ShiftProg` and `w2RingProg` against the frozen shared
  `w2ClientExpectedBody` and the shared kernel theorems; it is a kernel theorem
  over the emitted `Program` terms, not a file comparison. The client body
  mentions only the shared public operation names `fifo_size`, `fifo_pop` and
  `fifo_push`.
- **Capacity boundary.** `W2Placement.WellFormed cap` requires
  `0 < cap < 2^31`; capacity `0` is represented by `w2Shape 0` at the
  operation level so `badCapacity` is witnessed, and is not part of a
  `FifoRep` representation or a client precondition.
- **No FIFO `TWPFor` claim.** The FIFO client and operation proofs land in
  `Refines`, `ClientSpec` and the frozen `Compare.Verified` proposition, not in
  the Iris `TWPFor` judgment; the reason and the reopening condition are in
  section 3.

## 2. Abstract FIFO laws, status and failure conventions, and interfaces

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
  count; failed capacities, an empty source or a full destination leave both
  lists unchanged;
- `fifoTransfer_length_sum` gives the occupied-length invariant;
- `fifoTransfer_count_le_fuel` bounds the count by the fuel;
- `fifoTransfer_prefix` exhibits the moved source prefix and the matching
  destination suffix, with length equal to the count;
- `fifoTransfer_prefix_decomp` decomposes a transfer after a successful
  prefix of `i` moves for any remaining fuel.

These laws are the pure queue semantics used by the Shift operation effects
and the generic client proof; no failure branch modifies the abstract queue.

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
`some head` and `some count`.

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

### Representation interfaces and call-result relation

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
source-call result relation, defined as an existential over finite source steps:

```lean
def FifoCallResult (p : Program) (fname : String) (args : List SExpr)
    (dest : VarName) (env : Env) (m : Mem) (retTy : STy)
    (rest : SStmt) (k : SCont) (v : Val) (m' : Mem) : Prop :=
  ∃ n : Nat,
    SRunN ⟨env, m, p, retTy, SStmt.call fname args (some (dest, STy.u32)),
        SCont.seq rest k⟩ n
      (.step ⟨Env.update env dest v, m', p, retTy, rest, k⟩)
```

A call statement `fname(args)` binding destination `dest : u32` under
continuation `SCont.seq rest k` reaches the post-call state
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

### Effect predicates, inputs and `SequentialContract` wrappers

In place of CTT operation types and output specifications, `Abstract` defines
the five exact effect predicates and five `SequentialContract` wrappers over
the shared `Sealean.External.SequentialContract` vocabulary:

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

The package input predicates are `FifoInitInput`, `FifoSizeInput`,
`FifoPushInput`, `FifoPopInput` and `FifoTransferInput`:

```lean
def FifoInitInput (R : FifoRep) (D : W2Placement) (cap : Nat)
    (args : List Val) (m : Mem) : Prop :=
  args = w2InitArgs D cap ∧ w2Shape cap D ∧ D.toPlacement.Valid m ∧
    (cap = 0 ∨ D.WellFormed cap)

def FifoSizeInput (R : FifoRep) (D : W2Placement) (cap : Nat)
    (args : List Val) (m : Mem) : Prop :=
  args = w2SizeArgs D ∧ ∃ q : List Nat, R.rep D cap q m

def FifoPushInput (R : FifoRep) (D : W2Placement) (cap val : Nat)
    (args : List Val) (m : Mem) : Prop :=
  args = w2PushArgs D cap val ∧ 0 ≤ (val : Int) ∧ val < 2 ^ 32 ∧
  w2Shape cap D ∧ D.toPlacement.Valid m ∧ w2CtrlReadable D m ∧
  (cap = 0 ∨ ∃ q : List Nat, R.rep D cap q m)

def FifoPopInput (R : FifoRep) (D : W2Placement) (cap : Nat)
    (args : List Val) (m : Mem) : Prop :=
  args = w2PopArgs D cap ∧ w2Shape cap D ∧ D.toPlacement.Valid m ∧
  w2CtrlReadable D m ∧
  (cap = 0 ∨ ∃ q : List Nat, R.rep D cap q m)

def FifoTransferInput (R : FifoRep) (D : W2ClientPlacement)
    (srcCap dstCap n : Nat) (args : List Val) (m : Mem) : Prop :=
  args = w2TransferArgs D srcCap dstCap n ∧ D.WellFormed srcCap dstCap ∧
  n < 2 ^ 32 ∧
  ∃ srcQ dstQ : List Nat,
    R.rep D.srcPlacement srcCap srcQ m ∧ R.rep D.dstPlacement dstCap dstQ m
```

`FifoInitInput` retains the `(cap = 0 ∨ D.WellFormed cap)` disjunct so the
capacity-zero bad-capacity branch stays inside the geometry predicate, while
the nonzero branch supplies `0 < cap < 2^31`. The contract wrappers bind each
effect predicate to its input predicate and footprint, with empty fault and
assumption lists:

```lean
def fifoInitContract (R : FifoRep) (D : W2Placement) (cap : Nat) : SequentialContract :=
  { pre := FifoInitInput R D cap
    post := fun args m v m' => w2InitEffect R D cap args m v m'
    footprint := D.ctrl.footprint, faults := [], assumptions := [] }

def fifoSizeContract (R : FifoRep) (D : W2Placement) (cap : Nat) : SequentialContract :=
  { pre := FifoSizeInput R D cap
    post := fun args m v m' => w2SizeEffect R D cap args m v m'
    footprint := Footprint.empty, faults := [], assumptions := [] }

def fifoPushContract (R : FifoRep) (D : W2Placement) (cap val : Nat) : SequentialContract :=
  { pre := FifoPushInput R D cap val
    post := fun args m v m' => w2PushEffect R D cap val m v m'
    footprint := w2DataFootprint D, faults := [], assumptions := [] }

def fifoPopContract (R : FifoRep) (D : W2Placement) (cap : Nat) : SequentialContract :=
  { pre := FifoPopInput R D cap
    post := fun args m v m' => w2PopEffect R D cap m v m'
    footprint := (w2DataFootprint D).union D.tmp.footprint, faults := [], assumptions := [] }

def fifoTransferContract (Rsrc Rdst : FifoRep) (D : W2ClientPlacement)
    (srcCap dstCap n : Nat) (srcQ0 dstQ0 : List Nat) : SequentialContract :=
  { pre := fun args m => args = w2TransferArgs D srcCap dstCap n ∧
      D.WellFormed srcCap dstCap ∧ n < 2 ^ 32 ∧
      Rsrc.rep D.srcPlacement srcCap srcQ0 m ∧ Rdst.rep D.dstPlacement dstCap dstQ0 m
    post := fun args m v m' =>
      let r := fifoTransfer srcCap dstCap n srcQ0 dstQ0
      v = .int (r.1 : Int) ∧ Rsrc.rep D.srcPlacement srcCap r.2.1 m' ∧
      Rdst.rep D.dstPlacement dstCap r.2.2 m' ∧ WithinFootprint m m' D.toPlacement.writeFootprint
    footprint := D.toPlacement.writeFootprint, faults := [], assumptions := [] }
```

| Contract | Pre | Post | Footprint |
| --- | --- | --- | --- |
| `fifoInitContract` | `FifoInitInput R D cap` | `w2InitEffect R D cap` | `D.ctrl.footprint` |
| `fifoSizeContract` | `FifoSizeInput R D cap` | `w2SizeEffect R D cap` | `Footprint.empty` |
| `fifoPushContract` | `FifoPushInput R D cap val` | `w2PushEffect R D cap val` | `w2DataFootprint D` |
| `fifoPopContract` | `FifoPopInput R D cap` | `w2PopEffect R D cap` | `w2DataFootprint D ∪ D.tmp.footprint` |
| `fifoTransferContract` | fixed-queue transfer precondition | fixed-queue transfer postcondition | `D.toPlacement.writeFootprint` |

No `fifoStatusPolicy`, `fifoTransferPolicy`, `w2InitOut`, `w2SizeOut`,
`w2PushOut`, `w2PopOut`, `w2TransferOut`, `fifoInitType` or `fifoProgramPackage`
is defined; those CTT operation-type and observation-policy names are not part
of this layer.

### `FifoPackage`

`FifoPackage p` records the abstract representation and operation interfaces
together with frozen `Compare.Verified` targets for every public entry:

```lean
structure FifoPackage (p : Program) where
  rep : FifoRep
  sourceOps : FifoSourceOps p rep
  destOps : FifoDestOps p rep
  initVerified : ∀ D cap, Compare.Verified p "fifo_init" (fifoInitContract rep D cap)
  sizeVerified : ∀ D cap, Compare.Verified p "fifo_size" (fifoSizeContract rep D cap)
  pushVerified : ∀ D cap val, Compare.Verified p "fifo_push" (fifoPushContract rep D cap val)
  popVerified : ∀ D cap, Compare.Verified p "fifo_pop" (fifoPopContract rep D cap)
  transferVerified : ∀ D srcCap dstCap n srcQ0 dstQ0,
    Compare.Verified p "fifo_transfer"
      (fifoTransferContract rep rep D srcCap dstCap n srcQ0 dstQ0)
```

The package layer adds no second package semantics and does not modify
`Compare.Iris.Rel` or any CTT procedure module.

### Generic client loop vocabulary, invariant and rank

The frozen client body decomposition is over the shared
`Compare.w2ClientExpectedBody`: the loop condition `w2ClientLoopCond` is
`i < n` on `u32`; the loop body `w2ClientLoopBody` is the sequence size call,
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
region-disjointness facts are exactly `RegionsDisjoint D.toPlacement.allRegions`
(equivalently `D.toPlacement.WellFormed`), and together with the two rep `shape` fields
`D.srcPlacement.toPlacement.Valid m` and `D.dstPlacement.toPlacement.Valid m`,
`w2ClientPlacement_valid_iff` yields `D.toPlacement.Valid m` without a
separate invariant conjunct. The initial `m0` footprint confinement over
`D.toPlacement.writeFootprint` supplies the frame for the whole client body.

## 3. Iris relational layer usage and source-call lifting

### Relational vocabulary consumed

`Compare.Iris.SpecMachine` supplies the side-tagged memory identity, the
specification machine (`SpecMachine` with `prog` and `entry`), the sealed
right-token chain (`RightToken`, `rightInit`, `RightReachFrom`,
`RightAdvance`, `RightTerminal` and forged-token rejection) and the checked
right-advance certificates. `Compare.Iris.Rel` supplies `RelTrace` and
`relTrace_adequacy`, the framed trace `RelTraceF` and
`rel_frame_third_resource`, the judgment `Refines`, paired initialization
`refines_paired_init`, the unary interface `UnarySpec` with
`UnarySpec.RealizedBy`, generic lifting `unary_lifting_refines` and its
external corollary `unary_lifting_compare`, the abstract-operation rule
`abstract_operation_rule` with `AbstractOp`, `contractOp` and
`verified_realizes_op`, the client compatibility rule `client_compatibility`
with `ClientSpec`, and the consequences `refines_adequate`,
`refines_left_total`, `refines_right_total` and `refines_right_terminal`.

`Refines L R left right Rin Ψ` requires total `Compare.Run` witnesses on both
sides for every related input, initializes the right specification machine at
the right entry with a `RightToken` and distinct side-tagged memory identity,
and carries a `RelTrace` from the left initial state to that token. The FIFO
modules add no new relational rule or ghost rule; they state and prove
instances of the existing judgments. `Refines` is sequential, total,
deterministic and bounded, not a concurrent contextual refinement.

### Source continuations, `BodyRun` and `FifoCallResult` call lifting

Helper effects use the actual source `BodyRun` relation
(`Sealean/C/Source/Compose.lean`): a finite `SRunN` from
`bindParams f.params args` to a `.ret (some e)` with `RetPass kw k`,
`evalExpr` and `castVal`. `bodyRun_halts` lifts a helper body run at `.stop`
to `SHaltsTo`. Wrapper effects are assembled with
`sStep_call_body_run_some` under the continuation frame
`.frame env (some (dest, STy.u32)) retTy (.seq rest k)`; the private helper
`w2_fifo_call_result` in `Shift` combines a `BodyRun` and
`sStep_call_body_run_some` into the public `FifoCallResult` relation of
`Abstract`. Because `FifoCallResult` is the actual `SStmt.call` under its
caller continuation, no summary transition is invented and no freestanding
`.stop` body theorem is used as a callee summary without the checked lifting
step.

`w2_run_of_halts` converts a halting source run into `Compare.Run` with the
lookup, `SHaltsTo_deterministic` determinism, the absence of faults and the
absence of divergence; it is the bridge used by the concrete witnesses and
by the `Compare.Verified` operations. The generic client theorem never
unfolds a layout helper: it consumes only the abstract `FifoCallResult` fields
of `FifoSourceOps` and `FifoDestOps`.

### Source-level unary realization and relational client lifting

`Abstract` defines the source-level input/output relations and the unary
specification used by `unary_lifting_refines`:

```lean
def fifoClientInput {L R : Program}
    (IL : FifoClientInterface L) (IR : FifoClientInterface R)
    (D₁ D₂ : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ dstQ : List Nat)
    (a : List Val) (m : Mem) (b : List Val) (m' : Mem) : Prop :=
  a = w2TransferArgs D₁ srcCap dstCap n ∧
  b = w2TransferArgs D₂ srcCap dstCap n ∧
  D₁.WellFormed srcCap dstCap ∧ D₂.WellFormed srcCap dstCap ∧ n < 2 ^ 32 ∧
  IL.srcRep.rep D₁.srcPlacement srcCap srcQ m ∧
  IL.dstRep.rep D₁.dstPlacement dstCap dstQ m ∧
  IR.srcRep.rep D₂.srcPlacement srcCap srcQ m' ∧
  IR.dstRep.rep D₂.dstPlacement dstCap dstQ m'

def fifoClientOutput {L R : Program}
    (IL : FifoClientInterface L) (IR : FifoClientInterface R)
    (D₁ D₂ : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ dstQ : List Nat)
    (a : List Val) (m : Mem) (b : List Val) (m' : Mem)
    (r t : SourceResult) : Prop :=
  let q := fifoTransfer srcCap dstCap n srcQ dstQ
  a = w2TransferArgs D₁ srcCap dstCap n ∧
  b = w2TransferArgs D₂ srcCap dstCap n ∧
  r.v = .int (q.1 : Int) ∧ t.v = .int (q.1 : Int) ∧
  IL.srcRep.rep D₁.srcPlacement srcCap q.2.1 r.mem ∧
  IL.dstRep.rep D₁.dstPlacement dstCap q.2.2 r.mem ∧
  IR.srcRep.rep D₂.srcPlacement srcCap q.2.1 t.mem ∧
  IR.dstRep.rep D₂.dstPlacement dstCap q.2.2 t.mem ∧
  WithinFootprint m r.mem D₁.toPlacement.writeFootprint ∧
  WithinFootprint m' t.mem D₂.toPlacement.writeFootprint

def fifoClientUnarySpec (Rs Rd : FifoRep) (D : W2ClientPlacement)
    (srcCap dstCap n : Nat) (srcQ dstQ : List Nat) : UnarySpec :=
  { pre := fun args m =>
      args = w2TransferArgs D srcCap dstCap n ∧
      D.WellFormed srcCap dstCap ∧ n < 2 ^ 32 ∧
      Rs.rep D.srcPlacement srcCap srcQ m ∧
      Rd.rep D.dstPlacement dstCap dstQ m
    post := fun args m r =>
      let q := fifoTransfer srcCap dstCap n srcQ dstQ
      args = w2TransferArgs D srcCap dstCap n ∧
      r.v = .int (q.1 : Int) ∧
      Rs.rep D.srcPlacement srcCap q.2.1 r.mem ∧
      Rd.rep D.dstPlacement dstCap q.2.2 r.mem ∧
      WithinFootprint m r.mem D.toPlacement.writeFootprint }
```

The generic client theorem is `fifo_transfer_run`:

```lean
theorem fifo_transfer_run (p : Program) (client : SFunc)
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

Its conclusion and binders are the same frozen public client proposition as
the CTT FIFO `fifo_transfer_run` and the conclusion of its
`w2_shift_shift_linked`, with the local `FifoRep` and `FifoClientInterface`
definitions and the shared `Compare.Run` predicate.
The proof is a direct source-level induction over the actual client
continuation states and loop:

- The initial declarations `i = 0`, `st = 0` and `sz = 0` lead to the loop
  head with `i = 0`, empty prefix decomposition and the unfolded `n - 0`
  transfer. The body initializes `fifoClientInv` at `i = 0` with
  `WithinFootprint.refl`.
- `fifo_client_loop_halts` splits on the guard `i < n` at `u32` using
  `w2_evalCond_loop`. On the false branch `i = n`; `w2_client_rest_halts`
  returns `.int i`, the decomposition at `n - n = 0` gives `(n, srcQ, dstQ)`,
  and the invariant memory discharges the postcondition.
- On the true branch, `fifo_client_body_halts` discharges the loop body under
  a continuation, using only the abstract `FifoCallResult` fields. The size
  call yields `sz = dstQ.length`; if `dstCap ≤ dstQ.length`, the size/full
  `ite` returns `.int i` through `SResumeRet` and
  `fifoTransferAux_full_dst` with the decomposition gives `(i, srcQ, dstQ)`
  without popping or pushing, so the destination is never over-filled.
- If the source queue is empty, `pop_empty_call` returns status `2` with
  unchanged memory; the `st != 0` `ite` returns `.int i`, and
  `fifoTransferAux_empty_src` with the decomposition gives `(i, [], dstQ)`.
- If `srcQ = v :: restQ`, `pop_ok_call` writes `v` to `tmp`, updates the
  source rep and memory inside the source slots and control region together
  with the shared scratch `tmp`; the destination rep is preserved by the
  destination `frame` using the cross-queue disjointness in
  `D.WellFormed`. The pop status is `0`, so the pop-failure `ite` skips; then
  `push_ok_call` uses `dstQ.length < dstCap`, `wordAt tmp = some v`,
  `v < 2^32` and positive destination capacity to return status `0`, update
  the destination rep to `dstQ ++ [v]` within its slots and control region,
  and preserve the source rep by the source `frame`.
- The post-push failure `ite` is unreachable under the invariant because the
  destination has room and the capacity is positive, so the push cannot return
  a nonzero status; its operation-level full and bad-capacity branches are
  nevertheless witnessed in `Shift`.
- The increment `i := i + 1` evaluates without wrap because
  `i + 1 ≤ n < 2^32`. The loop re-test either continues with rank
  `n - (i + 1) < n - i` and the invariant advanced by prefix extension with
  `v` and `fifoTransfer_step_ok`, or exits at `i + 1 = n` to
  `w2ClientLoopRest` with the invariant at `n`. All memory changes stay within
  `D.toPlacement.writeFootprint` by invariant confinement and
  `WithinFootprint` composition.

`fifo_transfer_run` applies `w2_run_of_halts` with `hclient` to obtain
`Compare.Run`, extracts the postcondition, weakens the footprint to
`D.toPlacement.writeFootprint.union F` with `WithinFootprint.mono` and
`FootprintSubset.union_left`, and obtains the cell equality outside `F` from
`WithinFootprint` and `hF`. `fifo_client_unary_realized` converts
`fifo_transfer_run` into
`(fifoClientUnarySpec I.srcRep I.dstRep D srcCap dstCap n srcQ dstQ).RealizedBy p
"fifo_transfer"`. The generic relational membership is:

```lean
theorem fifo_transfer_member {L R : Program} {clientL clientR : SFunc}
    (hL : L.lookup "fifo_transfer" = some clientL)
    (hLparams : clientL.params = w2ClientParams)
    (hLret : clientL.ret = STy.u32)
    (hLbody : clientL.body = w2ClientExpectedBody)
    (hR : R.lookup "fifo_transfer" = some clientR)
    (hRparams : clientR.params = w2ClientParams)
    (hRret : clientR.ret = STy.u32)
    (hRbody : clientR.body = w2ClientExpectedBody)
    (IL : FifoClientInterface L) (IR : FifoClientInterface R)
    (D₁ D₂ : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ dstQ : List Nat) :
    Refines L R "fifo_transfer" "fifo_transfer"
      (fifoClientInput IL IR D₁ D₂ srcCap dstCap n srcQ dstQ)
      (fifoClientOutput IL IR D₁ D₂ srcCap dstCap n srcQ dstQ)
```

It is proved from the two `fifo_client_unary_realized` instances and
`unary_lifting_refines`, so the lifting lands internally in `Refines`.
`fifo_transfer_client_compat` lifts that relational membership to an explicit
`ClientSpec` through `client_compatibility`: it takes a `ClientSpec C` with
pre/post/invariant/rank/failure implications from `fifoClientInput` and
`fifoClientOutput` and concludes, for every `C.pre a m b m'`, existence of
both `Compare.Run` witnesses satisfying `C.post`, `C.invariant`,
`C.rank = 0` and `C.failure`. The generic theorem takes a fixed queue pair;
universal quantification over queues is obtained by quantifying `srcQ dstQ`
at the call site, while `Refines` itself universally quantifies over inputs
satisfying `fifoClientInput`.

### Operation-level Shift/Shift `Refines` theorems

The four operation-level relational theorems in `Client` are:

- `w2_shift_shift_init_refines (D : W2Placement) (cap : Nat)`;
- `w2_shift_shift_size_refines (D : W2Placement) (cap : Nat)`;
- `w2_shift_shift_push_refines (D : W2Placement) (cap val : Nat)`;
- `w2_shift_shift_pop_refines (D : W2Placement) (cap : Nat)`.

Each proves `Refines w2ShiftProg w2ShiftProg entry entry` for the corresponding
public entry `fifo_init`, `fifo_size`, `fifo_push` or `fifo_pop`, with the
relation `Rin` equal to the conjunction of the two contract preconditions and
`Ψ` equal to the conjunction of the two contract postconditions for the same
placement `D`. Each is proved by `abstract_operation_rule` applied to
`contractOp (fifo*Contract w2ShiftFifoRep ...)` using
`verified_realizes_op` over the corresponding `Compare.Verified` operation
target (`w2Shift_fifo_*_verified`) and the entry lookup
(`w2Shift_fifo_*_lookup`). The operations therefore also land in `Refines`,
not only in `Compare.Verified`.

### No FIFO `TWPFor` claim

`TWPFor` and the unary Iris adequacy/loop rules exist unchanged in
`Compare.Iris.Adequacy`, `Compare.Iris.TWP` and `Compare.Iris.Loop` and are
imported through `Compare.Iris.Rel` and the existing Iris examples. No FIFO
theorem is stated in `TWPFor`, and no `rule_loop_TWPFor` derivation is offered
for the client or the layout helpers. The reason is semantic: `FifoCallResult`
is a cost-free finite source-run fact under an actual call continuation
(`SRunN`), and the helper effects are `BodyRun` facts, while the TWP judgment
consumes checked per-step transitions, ghost state and access-confined
footprints. The present layer has no checked lifting lemma from `BodyRun` or
`SRunN` into `TWPFor`; such a lifting lemma would be a new interface, not a
consequence of the lemmas here. The FIFO client is therefore proved in
`Refines` and `ClientSpec`, and the operations in `Compare.Verified` plus
`Refines`. If a checked `BodyRun`/`SRunN`-to-`TWPFor` lifting rule is later
added, a FIFO TWP derivation can be reopened; it is not claimed here.

## 4. Shift implementation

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
`w2Pop_body_iter_run` (the run of the loop body at an index, by
`Nat.strongRecOn`), `w2Pop_tail_run` and `w2Pop_loop_run` step the loop body
with the actual `SStep`/`SResume` constructors, composing run segments with
`w2_runN_append`. At body entry with index `i`, the induction invariant
records `i + 1 < count`, the copied prefix `slots[0..i-1] = restQ[0..i-1]`,
the remaining suffix `slots[i..count-1] = (v :: restQ)[i..count-1]`,
unchanged `ctrl[1]`, validity/head/count, and confinement within
`w2DataFootprint D`; the rank is `(count - 1) - i`. Each iteration copies one
slot, increments `i` and re-tests the guard. Exiting at `i = count - 1`
leaves all `restQ.length` slots equal to `restQ`; the tail run writes
`ctrl[1] = count - 1` and returns `0`. The public effect theorem
`shift_fifo_pop_body_run_ok` has the exact statement above.

### Wrapper call effects and operation interfaces

The wrapper body runs are built from the wrapper lookup/body pins and the
helper body runs under a continuation frame, and the client-call effects are
obtained with `sStep_call_body_run_some` through the private
`w2_fifo_call_result` helper. The five public wrapper call-effect theorems
are:

- `w2Shift_fifo_size_call`: under `shiftFifoRep D cap q m`,
  `dst_ctrl` pointing to `D.ctrl` and `dst_cap = cap`,
  `FifoCallResult w2ShiftProg "fifo_size" [SExpr.var "dst_ctrl" ...] "sz"
  env m retTy rest k (.int (q.length : Int)) m`.
- `w2Shift_fifo_push_call_ok`: under `shiftFifoRep D cap q m`, the four
  placement variable premises, `q.length < cap`, `wordAt m D.tmp = some w`
  and `w < 2^32`, there is `m'` with `FifoCallResult w2ShiftProg "fifo_push"
  [dst_slots, dst_ctrl, dst_cap, tmp[0]] "st" env m retTy rest k (.int 0) m'`,
  `shiftFifoRep D cap (q ++ [w]) m'` and
  `WithinFootprint m m' (w2DataFootprint D)`.
- `w2Shift_fifo_push_call_full`: same premises with `cap ≤ q.length` yields
  `FifoCallResult ... (.int 1) m` with unchanged memory.
- `w2Shift_fifo_pop_call_ok`: under `shiftFifoRep D cap (v :: restQ) m` and
  the four source placement variable premises, there is `m'` with
  `FifoCallResult w2ShiftProg "fifo_pop" [src_slots, src_ctrl, src_cap, tmp]
  "st" env m retTy rest k (.int 0) m'`, `shiftFifoRep D cap restQ m'`,
  `wordAt m' D.tmp = some v`, `v < 2^32` and
  `WithinFootprint m m' ((w2DataFootprint D).union D.tmp.footprint)`.
- `w2Shift_fifo_pop_call_empty`: under `shiftFifoRep D cap [] m` and the
  source variable premises, `FifoCallResult w2ShiftProg "fifo_pop"
  [src_slots, src_ctrl, src_cap, tmp] "st" env m retTy rest k (.int 2) m`.

The push call effects cover success and full; the bad-capacity push branch is
handled in the `Compare.Verified` operation target at `cap = 0`, where no
`FifoRep` exists. The pop call effects cover successful pop and empty; the
bad-capacity pop branch is likewise handled at the `Compare.Verified`
operation target.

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

### Frozen `Compare.Verified` operation targets

The four public wrapper operation targets prove the exact contract effects as
`Compare.Verified` at the wrapper entries:

```lean
theorem w2Shift_fifo_init_verified (D : W2Placement) (cap : Nat) :
    Compare.Verified w2ShiftProg "fifo_init" (fifoInitContract w2ShiftFifoRep D cap)
theorem w2Shift_fifo_size_verified (D : W2Placement) (cap : Nat) :
    Compare.Verified w2ShiftProg "fifo_size" (fifoSizeContract w2ShiftFifoRep D cap)
theorem w2Shift_fifo_push_verified (D : W2Placement) (cap val : Nat) :
    Compare.Verified w2ShiftProg "fifo_push" (fifoPushContract w2ShiftFifoRep D cap val)
theorem w2Shift_fifo_pop_verified (D : W2Placement) (cap : Nat) :
    Compare.Verified w2ShiftProg "fifo_pop" (fifoPopContract w2ShiftFifoRep D cap)
```

Each proof uses the private `w2_verified_of_run` helper, which builds the
`SequentialContract.Satisfies` and `ContractFrame` fields of `Verified` from a
halting run for every contract pre, using `SHaltsTo_deterministic`, empty
`faults` and empty `assumptions`. The wrapper body runs are supplied by the
private `w2Fifo*_body_run_*` helpers built from the wrapper lookup/body pins,
the helper body runs and `w2_wrapper_body_run`/`sStep_call_body_run_some`; no
helper contract is assumed.

- `w2Shift_fifo_init_verified` splits on `cap = 0 ∨ D.WellFormed cap`: at
  capacity `0` it applies `w2FifoInit_body_run_badCap` and the bad-capacity
  effect branch (return `3`, unchanged memory); at nonzero it obtains
  `D.WellFormed cap` and applies `w2FifoInit_body_run_ok` to obtain return
  `0`, `shiftFifoRep D cap [] m'` and control-footprint confinement.
- `w2Shift_fifo_size_verified` applies the size body run and returns
  `.int q.length`, unchanged memory and empty footprint.
- `w2Shift_fifo_push_verified` splits on `cap = 0` for
  `w2FifoPush_body_run_badCap` and effect status `3`, or a stored
  representative queue `q`. In the nonzero branch it splits on
  `q.length < cap`: success uses `w2FifoPush_body_run_ok`, the `fifoPush_ok`
  law, rep extension and data-footprint confinement; otherwise the full
  branch uses `w2FifoPush_body_run_full`, the `fifoPush_full` law and
  unchanged memory.
- `w2Shift_fifo_pop_verified` splits on `cap = 0` for
  `w2FifoPop_body_run_badCap` and status `3`, or a stored queue `q`; then
  splits `q` into `[]` (empty branch via `w2FifoPop_body_run_empty`,
  `fifoPop_empty`, status `2`, unchanged memory) and `v :: restQ` (success
  branch via `w2FifoPop_body_run_ok`, `fifoPop_ok`, status `0`, `tmp` word and
  data-plus-tmp footprint).

The `Compare.Verified` targets are the operation fields of `FifoPackage` and
the inputs to the four operation-level `Refines` theorems in `Client`.

### Concrete operation witnesses and failure branches

`shiftWitnessMem q` has block 1 slots (12 bytes), block 2 control (8 bytes),
block 3 tmp (4 bytes), all writable, `ctrl[0] = 0`, `ctrl[1] = q.length`
and the first words of `q` in the slot region (with zero fill beyond
`q.length`); `next := 4`. `w2BadCapPlacement` has `slots := ⟨1, 0, 0⟩`,
`ctrl := ⟨2, 0, 8⟩`, `tmp := ⟨3, 0, 4⟩`; `w2BadCapMem` has block 1 size 0,
block 2 control zeroed and block 3 tmp zeroed, all writable, `next := 4`.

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

## 5. Shared client, AST identity and linked results

### Client signature, witness memory and client specification

`w2ClientSig` is `(w2ClientParams.map (·.2), STy.u32)`. The concrete
two-queue memory `w2ClientWitnessMem srcQ dstQ` uses the five blocks of
`w2ClientPlacementWitness`: block 1 source slots, block 2 source control with
head 0 and count `srcQ.length`, block 3 destination slots, block 4
destination control with head 0 and count `dstQ.length`, block 5 zeroed
tmp, all writable, with `next := 6`. `w2ClientWitnessMem_shift_rep` proves
both Shift reps on the source and destination placements when both lists
have length `≤ 3` and all elements are `< 2^32`.

`w2ShiftClientSpec D srcCap dstCap n srcQ0 dstQ0` is the `ClientSpec` for the
Shift program and interface:

```lean
def w2ShiftClientSpec (D : W2ClientPlacement) (srcCap dstCap n : Nat)
    (srcQ0 dstQ0 : List Nat) : ClientSpec :=
  let I := w2Shift_fifo_client_interface
  let q := fifoTransfer srcCap dstCap n srcQ0 dstQ0
  { pre := fifoClientInput I I D D srcCap dstCap n srcQ0 dstQ0
    post := fifoClientOutput I I D D srcCap dstCap n srcQ0 dstQ0
    invariant := fun m m' =>
      shiftFifoRep D.srcPlacement srcCap q.2.1 m ∧
      shiftFifoRep D.dstPlacement dstCap q.2.2 m ∧
      shiftFifoRep D.srcPlacement srcCap q.2.1 m' ∧
      shiftFifoRep D.dstPlacement dstCap q.2.2 m'
    rank := fun _ _ => 0
    failure := fun r t => r.v = t.v }
```

The terminal invariant is therefore the pair of final Shift representations at
`q = fifoTransfer ... srcQ0 dstQ0` in both memories, the terminal rank is
identically `0`, and the terminal failure relation is equality of returned
values. The loop's intermediate invariant and rank are `fifoClientInv` and
`fifoClientRank` inside the generic client proof in `Abstract`.

### Client entry lookup, AST identity and call sites

The client entry and identity theorems are:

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
pins rather than from file equality. No Ring representation, Ring operation
proof or Ring client application theorem is stated here; the Ring program is
used only for this frozen AST identity and in the manifest membership rows.

### Shift/Shift linked proof, `Refines` and client compatibility

The linked client theorems in `Client` are:

```lean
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

theorem w2_shift_shift_refines
    (D : W2ClientPlacement) (srcCap dstCap n : Nat) (srcQ0 dstQ0 : List Nat) :
    Refines w2ShiftProg w2ShiftProg "fifo_transfer" "fifo_transfer"
      (fifoClientInput w2Shift_fifo_client_interface w2Shift_fifo_client_interface
        D D srcCap dstCap n srcQ0 dstQ0)
      (fifoClientOutput w2Shift_fifo_client_interface w2Shift_fifo_client_interface
        D D srcCap dstCap n srcQ0 dstQ0)

theorem w2_shift_shift_client_compatibility
    (D : W2ClientPlacement) (srcCap dstCap n : Nat) (srcQ0 dstQ0 : List Nat) :
    ∀ a m b m', (w2ShiftClientSpec D srcCap dstCap n srcQ0 dstQ0).pre a m b m' →
      ∃ r t, Compare.Run w2ShiftProg "fifo_transfer" a m r ∧
        Compare.Run w2ShiftProg "fifo_transfer" b m' t ∧
        (w2ShiftClientSpec D srcCap dstCap n srcQ0 dstQ0).post a m b m' r t ∧
        (w2ShiftClientSpec D srcCap dstCap n srcQ0 dstQ0).invariant r.mem t.mem ∧
        (w2ShiftClientSpec D srcCap dstCap n srcQ0 dstQ0).rank r.mem t.mem = 0 ∧
        (w2ShiftClientSpec D srcCap dstCap n srcQ0 dstQ0).failure r t
```

`w2_shift_shift_linked` is the direct instantiation of the frozen generic
`fifo_transfer_run` with `I := w2Shift_fifo_client_interface`,
`client := w2ClientFunc`, `w2Shift_fifo_transfer_lookup`, the parameter,
return and body equalities by `rfl`, and the two Shift reps; its conclusion
matches the CTT FIFO `w2_shift_shift_linked` conclusion with the local
`shiftFifoRep`. `w2_shift_shift_refines` instantiates
`fifo_transfer_member` at `L = R = w2ShiftProg`, `IL = IR =
w2Shift_fifo_client_interface`, `D₁ = D₂ = D`. It is the Shift/Shift client
replacement relation through the Iris relational layer, over actual linked
calls. `w2_shift_shift_client_compatibility` instantiates
`fifo_transfer_client_compat` with `w2ShiftClientSpec`; it exposes the
terminal postcondition, final-rep invariant, rank zero and result-equality
failure obligations without re-proving the loop per layout. No client proof
is re-run or specialized for the Shift layout; the actual emitted wrapper
calls are discharged through the call-effect theorems in section 4.

### Branch controls and concrete client witnesses

The branch controls and concrete client witnesses are:

- `w2Shift_client_push_status_zero`: under the destination Shift rep,
  `q.length < dstCap`, matching argument variables and
  `wordAt m D.tmp = some w` with `w < 2^32`, there is `m'` with
  `FifoCallResult w2ShiftProg "fifo_push" ... "st" ... (.int 0) m'`,
  `shiftFifoRep D.dstPlacement dstCap (q ++ [w]) m'` and destination-data
  footprint confinement. This discharges the reachable push-success branch of
  the client.
- `w2Shift_client_badCapacity_unreachable`: under
  `D.WellFormed srcCap dstCap`, both capacities are nonzero and neither
  `w2PopEffect w2ShiftFifoRep D.srcPlacement srcCap` nor
  `w2PushEffect w2ShiftFifoRep D.dstPlacement dstCap` can return `.int 3`
  for any represented queue and memory. Together with the frozen invariant
  and the Shift rep this shows the client's status-3 post-push failure branch
  is unreachable, while the operation-level status-3 branches remain
  witnessed by section 4.
- `w2ClientWitnessMem_shift_rep`: for `srcQ` and `dstQ` of length `≤ 3` with
  elements `< 2^32`, both Shift reps hold on
  `w2ClientWitnessMem srcQ dstQ` at `w2ClientPlacementWitness`'s source and
  destination placements with capacity 3.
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

Thus the reachable client branches are covered by concrete runs and the
unreachable post-push failure is covered by the impossibility theorem, while
the operation-level `badCapacity`, `full` and `empty` branches are covered by
the witnesses in section 4.

### Transfer `Compare.Verified` target and Shift package

`w2Shift_fifo_transfer_verified` is the frozen `Compare.Verified` target for
the shared transfer client at the Shift program:

```lean
theorem w2Shift_fifo_transfer_verified
    (D : W2ClientPlacement) (srcCap dstCap n : Nat) (srcQ0 dstQ0 : List Nat) :
    Compare.Verified w2ShiftProg "fifo_transfer"
      (fifoTransferContract w2ShiftFifoRep w2ShiftFifoRep D srcCap dstCap n srcQ0 dstQ0)
```

It is proved by the private `w2_client_verified_of_run` from
`w2_shift_shift_linked` at `F = Footprint.empty`: the halting run supplies
`SequentialContract.Satisfies`, `SHaltsTo_deterministic` supplies
`ContractFrame`, and empty `faults` and `assumptions` are definitional. The
conclusion is the same frozen public proposition as the CTT FIFO transfer
`Compare.Verified` target, with the local `w2ShiftFifoRep` representation.

The Shift package is the record:

```lean
def w2Shift_fifo_package : FifoPackage w2ShiftProg :=
  { rep := w2ShiftFifoRep
    sourceOps := w2Shift_fifo_source_ops
    destOps := w2Shift_fifo_dest_ops
    initVerified := w2Shift_fifo_init_verified
    sizeVerified := w2Shift_fifo_size_verified
    pushVerified := w2Shift_fifo_push_verified
    popVerified := w2Shift_fifo_pop_verified
    transferVerified := w2Shift_fifo_transfer_verified }
```

The package records the Shift representation, both operation interfaces and
the five frozen `Compare.Verified` targets. No CTT `Proc` membership or Ring
package is defined.

## 6. G3 freeze manifest

### Frozen file table (`g3FreezeFiles` order)

`g3FreezePaths` has 40 entries; rows 1-40 are the pinned SHA-256 literals of
`g3FreezeEntries` and row 41 is the self-excluded `g3SelfPath` module whose
digest is recorded in this table (not in `g3FreezeEntries`). The pinned values
are:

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
| 20 | `experiments/compare/Compare/CTT/Fifo/Client.lean` | `230215b48e9150d2136d6076dc7bfa5479abeab3199bb66c454455b227c65e1f` |
| 21 | `experiments/compare/Compare/Iris/Language.lean` | `021251816db51a130e30d3fe29a2a5f8cc6b807f2b3021038922765dc729efdf` |
| 22 | `experiments/compare/Compare/Iris/Adequacy.lean` | `f21127c0c3d449320d69686d5f31314e2e04ccc7a7ffe28793816b6ef2bff040` |
| 23 | `experiments/compare/Compare/Iris/StateInterp.lean` | `ed53392a4526f55c546114c84bf1250dacf99b9453d1f77256e75316dab01fce` |
| 24 | `experiments/compare/Compare/Iris/TWP.lean` | `17b5eb0b64dcb150c09ab8e617294beb52e56e224ae9c5e720dd40d2726c9cf8` |
| 25 | `experiments/compare/Compare/Iris/Loop.lean` | `ad1feb4d39512d93f6652b4a01151691f96135f4e7b7123c735981372e4078d4` |
| 26 | `experiments/compare/Compare/Iris/Examples/W0.lean` | `abcd41826b239f49f3c2fb4c00b19ea4e88ad08821d8478bc1d9e98f403c802b` |
| 27 | `experiments/compare/Compare/Iris/Examples/W1.lean` | `e3701ba5a15ba4a1479d99bf22fc22e6f018c99b4395aefe832aa4fdf110219b` |
| 28 | `experiments/compare/Compare/Iris/SpecMachine.lean` | `288992c9e6ba1719ce06f2508d53a0890e7fddaa2327b5258ecab22fa8cf3d94` |
| 29 | `experiments/compare/Compare/Iris/Rel.lean` | `c3f078baba8574a1cd2726a1a80a0cc1c9f5dd2144b0c7cf9b66e31ab8adcef6` |
| 30 | `experiments/compare/Compare/Iris/Fifo/Abstract.lean` | `b3093eb9353be355fe63b215040a2d7b849913e5b1c0375d941613974936f66c` |
| 31 | `experiments/compare/Compare/Iris/Fifo/Shift.lean` | `016c2679414a6ddd18436e3e6d42a46f6bfbd8558cc7761660f2f4d958e897ba` |
| 32 | `experiments/compare/lakefile.toml` | `1ae7dc780976cdf1ed8acd03348fb23d8b3784b51a87e14d7e0afe50d4464715` |
| 33 | `experiments/compare/lake-manifest.json` | `7b9152767949da1def576c5bab7cf5c438e0eead18e032402cf874fd4ca48135` |
| 34 | `experiments/compare/lean-toolchain` | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |
| 35 | `lean-toolchain` | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |
| 36 | `lakefile.toml` | `022303ec33be366e6e87e375a89afd8277aa18b120484ef4be5ce46512997490` |
| 37 | `lake-manifest.json` | `ef8c11aea8bcc8d8ebaa2c21a37eff892d0846635d5e816efe5470c58d3c13c6` |
| 38 | `experiments/compare/scripts/differential.sh` | `7d63e4eea7761754c7eff7d60741268ddb75b8e1c527ae92566dabff41a7d898` |
| 39 | `experiments/compare/scripts/import_audit.sh` | `e76e0e03120b8a7b8a516394aad8ee5b3c4e8c42981829a92b8cf318f3c338cd` |
| 40 | `experiments/compare/scripts/probe.sh` | `5534ad3db93d0c6fb81949966c5360564bf71ffd69051e89d6e2d9a22e7ffdd8` |
| 41 | `experiments/compare/Compare/Iris/Fifo/Client.lean` | `32cb5bb38064274f7feb41dddf15aea86e5e76dbdc4076e36c77414e0c2504c4` |

### Manifest digest, combined freeze hash and self-exclusion

The canonical manifest row format is:

```
<path> <sha256>\n
```

with one space between path and digest and a trailing newline for every row.
`g3FreezeEntries` has 40 entries whose paths equal `g3FreezePaths` in order
and whose digests are rows 1-40 above; `g3FreezeFiles` is
`g3FreezePaths ++ [g3SelfPath]`, the 41 paths including `Fifo/Client.lean`.

- **`g3ManifestDigest`** is the SHA-256 of the UTF-8 concatenation of the 40
  canonical rows in `g3FreezeEntries` order:
  `09d5821a072c3c0b487a1240930e2db0d83ae214808c157dff657671aef27f38`.
- **The combined 41-row freeze hash** is the SHA-256 of the same canonical
  format over all 41 `g3FreezeFiles` rows:
  `b0a9d1309074df0312fb612c0e9f7afb00851717779ff4d9a8bfa8086458e74c`.
- **Row 41 self digest** (`experiments/compare/Compare/Iris/Fifo/Client.lean`):
  `32cb5bb38064274f7feb41dddf15aea86e5e76dbdc4076e36c77414e0c2504c4`.

Rows 1-19 and 32-40 reproduce with identical paths and digests the 28 entries
of the CTT FIFO manifest; row 20 is the recorded digest of
`experiments/compare/Compare/CTT/Fifo/Client.lean`
(`230215b48e9150d2136d6076dc7bfa5479abeab3199bb66c454455b227c65e1f`), matching
that page's row 29. Rows 21-31 pin the Iris proof modules
`Language`, `Adequacy`, `StateInterp`, `TWP`, `Loop`, `Examples/W0`,
`Examples/W1`, `SpecMachine`, `Rel`, `Fifo/Abstract` and `Fifo/Shift`. The
manifest therefore records the same shared statements, source bindings,
fixture bytes, CTT proof modules, harness scripts and toolchain/Lake files as
the CTT FIFO freeze, together with the Iris proof modules.

The manifest module `experiments/compare/Compare/Iris/Fifo/Client.lean` is
self-excluded from `g3FreezePaths` and `g3FreezeEntries` because a file
cannot contain its own SHA-256 without a fixed-point collision. The Lean
manifest therefore pins the 40 other frozen files and its own
`g3ManifestDigest` over those 40 rows; the docs table records the digest of
`Client.lean` as row 41 and the combined freeze hash over all 41 rows. Any
edit to a path in `g3FreezeFiles` invalidates the corresponding row and
requires a new freeze record; the combined hash is the single 41-file
fingerprint recorded here.

The manifest constants and checks are `G3FreezeEntry` (`path`, `sha256`),
`g3SelfPath`, `g3FreezePaths`, `g3FreezeFiles`, `g3FreezeEntries`,
`g3ManifestDigest`, the private hex-format check `g3IsHex64` and
`g3FreezeCheck`. `g3FreezeCheck` checks path-list equality between
`g3FreezeEntries.map (·.path)` and `g3FreezePaths`, that every digest is
64 lowercase hexadecimal characters, that `g3FreezePaths` is duplicate-free,
that `g3FreezeFiles = g3FreezePaths ++ [g3SelfPath]`, and the required
memberships of `experiments/compare/Compare/Iris/Fifo/Shift.lean`,
`experiments/compare/Compare/CTT/Fifo/Shift.lean`,
`experiments/compare/Compare/Shared/SourceBinding.lean` and
`experiments/compare/c/w2/client.c`. `g3FreezeFiles_paths` and
`g3FreezeEntries_paths` are definitional equalities and `g3FreezeCheck_true`
is proved by `decide`.

`g3_shift_only_linked_check` is the Shift-only linked check: it asserts
`g3FreezeCheck = true`, the four frozen membership facts, the Shift
`fifo_transfer` lookup, AST equality between Shift and Ring, the shared
`AdmissionWitness w2ShiftProg "fifo_transfer" ([.ptr .u32, .ptr .u32, .u32,
.ptr .u32, .ptr .u32, .u32, .ptr .u32, .u32], .u32)`, the full
`w2_client_ast_identity_check`, the manifest path equalities and the 41-row
file list. The manifest covers public propositions, admission and client
bytes, the CTT proof modules, the Iris proof modules, the comparison harness
scripts and the comparison/root toolchain and Lake files; it does not include
EV1 replay files and adds no script under `experiments/compare/scripts/`.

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
  experiments/compare/Compare/CTT/Fifo/Client.lean \
  experiments/compare/Compare/Iris/Language.lean \
  experiments/compare/Compare/Iris/Adequacy.lean \
  experiments/compare/Compare/Iris/StateInterp.lean \
  experiments/compare/Compare/Iris/TWP.lean \
  experiments/compare/Compare/Iris/Loop.lean \
  experiments/compare/Compare/Iris/Examples/W0.lean \
  experiments/compare/Compare/Iris/Examples/W1.lean \
  experiments/compare/Compare/Iris/SpecMachine.lean \
  experiments/compare/Compare/Iris/Rel.lean \
  experiments/compare/Compare/Iris/Fifo/Abstract.lean \
  experiments/compare/Compare/Iris/Fifo/Shift.lean \
  experiments/compare/lakefile.toml \
  experiments/compare/lake-manifest.json \
  experiments/compare/lean-toolchain \
  lean-toolchain \
  lakefile.toml \
  lake-manifest.json \
  experiments/compare/scripts/differential.sh \
  experiments/compare/scripts/import_audit.sh \
  experiments/compare/scripts/probe.sh \
  experiments/compare/Compare/Iris/Fifo/Client.lean
```

The 40-row canonical manifest digest is reproduced from the literal rows with:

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
  experiments/compare/Compare/CTT/Fifo/Client.lean 230215b48e9150d2136d6076dc7bfa5479abeab3199bb66c454455b227c65e1f \
  experiments/compare/Compare/Iris/Language.lean 021251816db51a130e30d3fe29a2a5f8cc6b807f2b3021038922765dc729efdf \
  experiments/compare/Compare/Iris/Adequacy.lean f21127c0c3d449320d69686d5f31314e2e04ccc7a7ffe28793816b6ef2bff040 \
  experiments/compare/Compare/Iris/StateInterp.lean ed53392a4526f55c546114c84bf1250dacf99b9453d1f77256e75316dab01fce \
  experiments/compare/Compare/Iris/TWP.lean 17b5eb0b64dcb150c09ab8e617294beb52e56e224ae9c5e720dd40d2726c9cf8 \
  experiments/compare/Compare/Iris/Loop.lean ad1feb4d39512d93f6652b4a01151691f96135f4e7b7123c735981372e4078d4 \
  experiments/compare/Compare/Iris/Examples/W0.lean abcd41826b239f49f3c2fb4c00b19ea4e88ad08821d8478bc1d9e98f403c802b \
  experiments/compare/Compare/Iris/Examples/W1.lean e3701ba5a15ba4a1479d99bf22fc22e6f018c99b4395aefe832aa4fdf110219b \
  experiments/compare/Compare/Iris/SpecMachine.lean 288992c9e6ba1719ce06f2508d53a0890e7fddaa2327b5258ecab22fa8cf3d94 \
  experiments/compare/Compare/Iris/Rel.lean c3f078baba8574a1cd2726a1a80a0cc1c9f5dd2144b0c7cf9b66e31ab8adcef6 \
  experiments/compare/Compare/Iris/Fifo/Abstract.lean b3093eb9353be355fe63b215040a2d7b849913e5b1c0375d941613974936f66c \
  experiments/compare/Compare/Iris/Fifo/Shift.lean 016c2679414a6ddd18436e3e6d42a46f6bfbd8558cc7761660f2f4d958e897ba \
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
`09d5821a072c3c0b487a1240930e2db0d83ae214808c157dff657671aef27f38`.
Adding the final pair
`experiments/compare/Compare/Iris/Fifo/Client.lean 32cb5bb38064274f7feb41dddf15aea86e5e76dbdc4076e36c77414e0c2504c4`
to the same `printf` list reproduces the combined 41-row freeze hash:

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
  experiments/compare/Compare/CTT/Fifo/Client.lean 230215b48e9150d2136d6076dc7bfa5479abeab3199bb66c454455b227c65e1f \
  experiments/compare/Compare/Iris/Language.lean 021251816db51a130e30d3fe29a2a5f8cc6b807f2b3021038922765dc729efdf \
  experiments/compare/Compare/Iris/Adequacy.lean f21127c0c3d449320d69686d5f31314e2e04ccc7a7ffe28793816b6ef2bff040 \
  experiments/compare/Compare/Iris/StateInterp.lean ed53392a4526f55c546114c84bf1250dacf99b9453d1f77256e75316dab01fce \
  experiments/compare/Compare/Iris/TWP.lean 17b5eb0b64dcb150c09ab8e617294beb52e56e224ae9c5e720dd40d2726c9cf8 \
  experiments/compare/Compare/Iris/Loop.lean ad1feb4d39512d93f6652b4a01151691f96135f4e7b7123c735981372e4078d4 \
  experiments/compare/Compare/Iris/Examples/W0.lean abcd41826b239f49f3c2fb4c00b19ea4e88ad08821d8478bc1d9e98f403c802b \
  experiments/compare/Compare/Iris/Examples/W1.lean e3701ba5a15ba4a1479d99bf22fc22e6f018c99b4395aefe832aa4fdf110219b \
  experiments/compare/Compare/Iris/SpecMachine.lean 288992c9e6ba1719ce06f2508d53a0890e7fddaa2327b5258ecab22fa8cf3d94 \
  experiments/compare/Compare/Iris/Rel.lean c3f078baba8574a1cd2726a1a80a0cc1c9f5dd2144b0c7cf9b66e31ab8adcef6 \
  experiments/compare/Compare/Iris/Fifo/Abstract.lean b3093eb9353be355fe63b215040a2d7b849913e5b1c0375d941613974936f66c \
  experiments/compare/Compare/Iris/Fifo/Shift.lean 016c2679414a6ddd18436e3e6d42a46f6bfbd8558cc7761660f2f4d958e897ba \
  experiments/compare/lakefile.toml 1ae7dc780976cdf1ed8acd03348fb23d8b3784b51a87e14d7e0afe50d4464715 \
  experiments/compare/lake-manifest.json 7b9152767949da1def576c5bab7cf5c438e0eead18e032402cf874fd4ca48135 \
  experiments/compare/lean-toolchain ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c \
  lean-toolchain ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c \
  lakefile.toml 022303ec33be366e6e87e375a89afd8277aa18b120484ef4be5ce46512997490 \
  lake-manifest.json ef8c11aea8bcc8d8ebaa2c21a37eff892d0846635d5e816efe5470c58d3c13c6 \
  experiments/compare/scripts/differential.sh 7d63e4eea7761754c7eff7d60741268ddb75b8e1c527ae92566dabff41a7d898 \
  experiments/compare/scripts/import_audit.sh e76e0e03120b8a7b8a516394aad8ee5b3c4e8c42981829a92b8cf318f3c338cd \
  experiments/compare/scripts/probe.sh 5534ad3db93d0c6fb81949966c5360564bf71ffd69051e89d6e2d9a22e7ffdd8 \
  experiments/compare/Compare/Iris/Fifo/Client.lean 32cb5bb38064274f7feb41dddf15aea86e5e76dbdc4076e36c77414e0c2504c4 \
| sha256sum
```

It exits with
`b0a9d1309074df0312fb612c0e9f7afb00851717779ff4d9a8bfa8086458e74c`.
Both digests match the Lean constants `g3ManifestDigest` and the table rows;
changing any frozen file or the manifest module requires updating the table,
`g3FreezeEntries`/`g3ManifestDigest` and the combined freeze record. The
displayed `sha256sum` and both `printf` pipelines were run from the repository
root against the final module bytes and matched every row and both recorded
digests.

## 7. Deliberate differences from the CTT FIFO development

The CTT FIFO development recorded in [the CTT FIFO page](w2-shift-ctt.md) is
not imported, required or depended on by any of these modules; the comparison
is in prose only. The adopted patterns are the abstract queue list interface
with concrete representation predicates and operation interfaces, the client
parameterized over an abstract interface with two independently represented
queues, freezing the client interface and bytes with a recorded manifest, and
complete witness and failure records.

Deliberate differences from the CTT FIFO modules:

- **No CTT import and local relational vocabulary.** None of the three modules
  imports `Compare.CTT`, and every FIFO vocabulary declaration
  (`FifoRep`, `FifoCallResult`, `FifoSourceOps`, `FifoDestOps`,
  `FifoClientInterface`, `FifoPackage`, `UnarySpec` glue) lives in
  `Compare.Iris` or is consumed from `Compare.Shared`. The CTT proof modules
  appear only as hashed files in the manifest rows 12-20.
- **`SequentialContract`, `Compare.Verified`, `Refines` and `ClientSpec`
  replace `CType`, `Proc` and `Package`.** The operation targets are
  `fifoInitContract`/`fifoSizeContract`/`fifoPushContract`/`fifoPopContract`/
  `fifoTransferContract` and `Compare.Verified` theorems
  (`w2Shift_fifo_init_verified`, `w2Shift_fifo_size_verified`,
  `w2Shift_fifo_push_verified`, `w2Shift_fifo_pop_verified`,
  `w2Shift_fifo_transfer_verified`). The generic client theorem
  `fifo_transfer_member` is an Iris `Refines` proposition, not a CTT
  `CType.Member`; the CTT names `w2Shift_fifo_*_member` and
  `w2Shift_transfer_member` are not reproduced. The client relations are
  `w2_shift_shift_refines` and `w2_shift_shift_client_compatibility`, and the
  four operation-level Shift/Shift theorems are `Refines` instances proved
  with `abstract_operation_rule` and `verified_realizes_op`.
- **No observation policies or output specifications.** There are no
  `fifoStatusPolicy`, `fifoTransferPolicy`, `w2InitOut`, `w2SizeOut`,
  `w2PushOut`, `w2PopOut`, `w2TransferOut`, `fifoInitType`, `fifoSizeType`,
  `fifoPushType`, `fifoPopType`, `fifoTransferType` or `fifoProgramPackage`
  declarations. Status and failure conventions are expressed by the codec and
  list laws in `Abstract`, the five effect predicates and `SequentialContract`
  wrappers, the concrete operation witness runs, and the unreachable-branch
  control.
- **Direct source-level client induction instead of a CTT loop rule.** The
  client proof `fifo_transfer_run` is a direct induction over the actual client
  continuation and loop states using `fifoClientInv`/`fifoClientRank` and the
  abstract `FifoCallResult` fields; it does not use CTT `rule_loop` (and, as
  recorded in section 3, does not use an Iris TWP loop rule either). The
  operation proofs use actual wrapper `BodyRun` effects and `Compare.Verified`.
- **Superset freeze manifest.** The 40 entry rows are the CTT FIFO manifest's
  28 entry rows (identical paths and digests), plus row 20 for the CTT FIFO
  client module, plus rows 21-31 for the Iris proof modules. The self-excluded
  Iris client is row 41 recorded here with the combined 41-row hash. Shared,
  fixture, CTT, toolchain, Lake and harness digests are identical.
- **No Ring representation, replacement or mutation claims.** `Client` defines
  no Ring representation predicate, no Ring placement proof, no conditional
  Ring transfer application theorem, no Replace module and no mutation
  controls. The Ring program appears only in the frozen AST identity theorem
  and the manifest membership rows; all operation-level `Refines` theorems
  relate `w2ShiftProg` to itself at the same placement `D`.
- **No FIFO `TWPFor`.** No theorem in these modules states `TWPFor` for a
  FIFO operation or client. The existing `TWPFor`/`StateInterp`/`TWP`/
  `Loop` modules remain consumed unchanged through `Compare.Iris.Rel`; the
  FIFO proofs land in `Compare.Verified`, `Refines` and `ClientSpec`.

## 8. Evidence and limits

### Build target and public declaration census

The three modules build in the isolated Lake package `experiments/compare`
under the pinned toolchain `leanprover/lean4:v4.35.0` recorded in
[the comparison package record](package.md). The exact build target, run from
`experiments/compare`, is:

```sh
lake build Compare.Iris.Fifo.Abstract Compare.Iris.Fifo.Shift Compare.Iris.Fifo.Client
```

The three-module target and the whole-project target `lake build Compare` both
succeeded under that toolchain. The module line counts are `2322` for
`Abstract.lean`, `5208` for `Shift.lean` and `1130` for `Client.lean`
(`8660` total). The module source SHA-256 values for this freeze are:

- `Abstract.lean`:
  `b3093eb9353be355fe63b215040a2d7b849913e5b1c0375d941613974936f66c`;
- `Shift.lean`:
  `016c2679414a6ddd18436e3e6d42a46f6bfbd8558cc7761660f2f4d958e897ba`;
- `Client.lean`:
  `32cb5bb38064274f7feb41dddf15aea86e5e76dbdc4076e36c77414e0c2504c4`.

The public declaration census has `102` public declarations in `Abstract.lean`
(`47` theorems and `55` definitions/structures, including the nested
`W2ClientPlacement` members), `73` in `Shift.lean` (`49` theorems and `24`
definitions) and `34` in `Client.lean` (`23` theorems and `11` definitions),
for `209` public declarations total. Private helpers are `48` in
`Abstract.lean` (`36` theorems and `12` definitions), `177` in `Shift.lean`
(`143` theorems and `34` definitions, including the four
`private noncomputable def` state constructors `w2PopBodyState`,
`w2PopExitState`, `w2PopLoopState` and `w2PopRet0State`) and `35` in
`Client.lean` (`29` theorems and `6` definitions), for `260` private helpers
total; they add no public surface and their axiom dependencies propagate to
public callers.

**`Compare.Iris.Fifo.Abstract` definitions/structures (55):** `w2Shape`,
`w2DataFootprint`, `w2WriteFootprint`, `w2WordAt`, `w2CtlHead`,
`w2CtlCount`, `w2SlotWord`, `w2CtrlReadable`, `W2ClientPlacement`
(`toPlacement`, `srcPlacement`, `dstPlacement`, `writeFootprint`,
`WellFormed`), `w2InitParams`, `w2SizeParams`, `w2PushParams`,
`w2PopParams`, `w2ClientParams`, `w2InitArgs`, `w2SizeArgs`, `w2PushArgs`,
`w2PopArgs`, `w2TransferArgs`, `w2ClientFunc`, `w2ClientPlacementWitness`,
`FifoRep`, `FifoCallResult`, `FifoSourceOps`, `FifoDestOps`,
`FifoClientInterface`, `w2InitEffect`, `w2SizeEffect`, `w2PushEffect`,
`w2PopEffect`, `w2TransferEffect`, `FifoInitInput`, `FifoSizeInput`,
`FifoPushInput`, `FifoPopInput`, `FifoTransferInput`, `fifoInitContract`,
`fifoSizeContract`, `fifoPushContract`, `fifoPopContract`,
`fifoTransferContract`, `FifoPackage`, `w2ClientLoopCond`,
`w2ClientLoopBody`, `w2ClientLoopRest`, `fifoClientInv`, `fifoClientRank`,
`fifoClientInput`, `fifoClientOutput`, `fifoClientUnarySpec`.

**`Compare.Iris.Fifo.Abstract` theorems (47):** `fifoStatus_code_ofCode`,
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
`fifo_transfer_run`, `fifo_client_unary_realized`, `fifo_transfer_member`,
`fifo_transfer_client_compat`.

**`Compare.Iris.Fifo.Shift` definitions (24):** `shiftFifoInitBody`,
`shiftFifoSizeBody`, `shiftFifoPushBody`, `shiftFifoPopBody`, `fifoInitBody`,
`fifoSizeBody`, `fifoPushBody`, `fifoPopBody`, `shiftFifoInitFunc`,
`shiftFifoSizeFunc`, `shiftFifoPushFunc`, `shiftFifoPopFunc`, `fifoInitFunc`,
`fifoSizeFunc`, `fifoPushFunc`, `fifoPopFunc`, `shiftFifoRep`,
`w2ShiftFifoRep`, `w2Shift_fifo_source_ops`, `w2Shift_fifo_dest_ops`,
`w2Shift_fifo_client_interface`, `shiftWitnessMem`, `w2BadCapPlacement`,
`w2BadCapMem`.

**`Compare.Iris.Fifo.Shift` theorems (49):** `w2Shift_shift_init_lookup`,
`w2Shift_shift_size_lookup`, `w2Shift_shift_push_lookup`,
`w2Shift_shift_pop_lookup`, `w2Shift_fifo_init_lookup`,
`w2Shift_fifo_size_lookup`, `w2Shift_fifo_push_lookup`,
`w2Shift_fifo_pop_lookup`, `shift_fifo_init_body`, `shift_fifo_size_body`,
`shift_fifo_push_body`, `shift_fifo_pop_body`, `fifo_init_body`,
`fifo_size_body`, `fifo_push_body`, `fifo_pop_body`, `shiftFifoRep_shape`,
`shiftFifoRep_frame`, `shiftFifoRep_bounded`,
`shift_fifo_init_body_run_badCap`, `shift_fifo_init_body_run_ok`,
`shift_fifo_size_body_run`, `shift_fifo_push_body_run_ok`,
`shift_fifo_push_body_run_full`, `shift_fifo_push_body_run_badCap`,
`shift_fifo_pop_body_run_ok`, `shift_fifo_pop_body_run_empty`,
`shift_fifo_pop_body_run_badCap`, `w2Shift_fifo_size_call`,
`w2Shift_fifo_push_call_ok`, `w2Shift_fifo_push_call_full`,
`w2Shift_fifo_pop_call_ok`, `w2Shift_fifo_pop_call_empty`,
`w2Shift_fifo_init_verified`, `w2Shift_fifo_size_verified`,
`w2Shift_fifo_push_verified`, `w2Shift_fifo_pop_verified`,
`shiftWitnessMem_rep`, `w2BadCapPlacement_shape`, `w2BadCapMem_valid`,
`w2Shift_fifo_init_ok_witness`, `w2Shift_fifo_init_badCap_witness`,
`w2Shift_fifo_size_witness`, `w2Shift_fifo_push_ok_witness`,
`w2Shift_fifo_push_full_witness`, `w2Shift_fifo_push_badCap_witness`,
`w2Shift_fifo_pop_ok_witness`, `w2Shift_fifo_pop_empty_witness`,
`w2Shift_fifo_pop_badCap_witness`.

**`Compare.Iris.Fifo.Client` definitions (11):** `w2ClientSig`,
`w2ClientWitnessMem`, `w2ShiftClientSpec`, `w2Shift_fifo_package`,
`G3FreezeEntry`, `g3SelfPath`, `g3FreezePaths`, `g3FreezeFiles`,
`g3FreezeEntries`, `g3ManifestDigest`, `g3FreezeCheck`.

**`Compare.Iris.Fifo.Client` theorems (23):** `w2Shift_fifo_transfer_lookup`,
`w2Ring_fifo_transfer_lookup`, `w2_client_function_identical`,
`w2_client_ast_identity_check`, `w2_client_call_sites_shared`,
`w2_shift_shift_linked`, `w2_shift_shift_refines`,
`w2_shift_shift_client_compatibility`, `w2Shift_client_push_status_zero`,
`w2Shift_client_badCapacity_unreachable`, `w2ClientWitnessMem_shift_rep`,
`w2Shift_transfer_witnesses`, `w2Shift_transfer_dst_full_witness`,
`w2Shift_transfer_pop_failure_witness`, `w2Shift_fifo_transfer_verified`,
`g3FreezeFiles_paths`, `g3FreezeEntries_paths`, `g3FreezeCheck_true`,
`g3_shift_only_linked_check`, `w2_shift_shift_init_refines`,
`w2_shift_shift_size_refines`, `w2_shift_shift_push_refines`,
`w2_shift_shift_pop_refines`.

### Axioms, forbidden devices and import scans

The public `#print axioms` report has `102 + 73 + 34 = 209` lines and covers
all public declarations (theorems plus definitions and structures). Every
line depends only on a subset of `{propext, Classical.choice, Quot.sound}`;
no line names `sorryAx` or an axiom outside that set. Private theorem
constants are covered by the separate private axiom audit, which records no
excess axioms and no `sorryAx`, and likewise stays within
`{propext, Classical.choice, Quot.sound}`.

The forbidden-device scan:

```sh
grep -nE '\b(sorry|admit|native_decide|axiom)\b' \
  experiments/compare/Compare/Iris/Fifo/Abstract.lean \
  experiments/compare/Compare/Iris/Fifo/Shift.lean \
  experiments/compare/Compare/Iris/Fifo/Client.lean || true
```

produces no matches in the three modules: they contain no `sorry`, `admit`,
`native_decide` or `axiom`. The CTT import scan:

```sh
grep -nE '^[[:space:]]*import[[:space:]].*Compare\.CTT' \
  experiments/compare/Compare/Iris/Fifo/Abstract.lean \
  experiments/compare/Compare/Iris/Fifo/Shift.lean \
  experiments/compare/Compare/Iris/Fifo/Client.lean || true
```

also produces no matches; a broader search for `Compare.CTT` in the three
modules likewise produces no matches. None of the three modules imports
`Compare.CTT`; their import lists are exactly those in section 1.

### Witness and failure-branch evidence

The concrete witnesses are closed theorems in the modules rather than
assumptions:

- representation and placement witnesses: `w2ClientPlacement_witness`,
  `shiftWitnessMem_rep`, `w2BadCapPlacement_shape`, `w2BadCapMem_valid`,
  `w2ClientWitnessMem_shift_rep`;
- successful operation runs: `w2Shift_fifo_init_ok_witness`,
  `w2Shift_fifo_size_witness`, `w2Shift_fifo_push_ok_witness`,
  `w2Shift_fifo_pop_ok_witness`;
- operation failure branches: `w2Shift_fifo_init_badCap_witness`,
  `w2Shift_fifo_push_full_witness`, `w2Shift_fifo_push_badCap_witness`,
  `w2Shift_fifo_pop_empty_witness`, `w2Shift_fifo_pop_badCap_witness`;
- client runs and stops: `w2Shift_transfer_witnesses` (`n = 0..3`),
  `w2Shift_transfer_dst_full_witness`, `w2Shift_transfer_pop_failure_witness`;
- branch controls: `w2Shift_client_push_status_zero` for the reachable push
  success and `w2Shift_client_badCapacity_unreachable` for the unreachable
  status-3 post-push branch.

The witness runs and failure branches witness non-vacuity of the representation
and operation contracts; they do not add any executable semantics beyond the
source runs already described.

### G3 verification and manifest checks

The displayed `sha256sum` command was run from the repository root against the
41 table paths and matched every row. The displayed 40-row `printf` pipeline
was run from the repository root and exited with
`09d5821a072c3c0b487a1240930e2db0d83ae214808c157dff657671aef27f38`, matching
`g3ManifestDigest`; adding the self row reproduced the combined 41-row hash
`b0a9d1309074df0312fb612c0e9f7afb00851717779ff4d9a8bfa8086458e74c`. Rows 1-19
and 32-40 match the 28 CTT FIFO manifest entries with identical paths and
digests, and row 20 matches the recorded CTT FIFO client digest. In the
modules, `g3FreezeFiles_paths` and `g3FreezeEntries_paths` are `rfl`,
`g3FreezeCheck_true` is `by decide`, and `g3_shift_only_linked_check` proves
the Shift-only linked check described in section 6. No evidence file is stored
in the repository, and no EV1 replay script is added or changed.

### Explicit non-claims and limits

- **No compiler, loader or full C type system claim.** No compiler, loader,
  LLVM, ABI, lowering or runtime correspondence is asserted; the effects,
  contracts and client theorems are over the source terms and statement shapes,
  not a complete syntactic C type system. The shared source-binding trust
  boundary applies.
- **Capacity zero and well-formedness.** `W2Placement.WellFormed cap`
  requires `0 < cap < 2^31`. Capacity `0` is covered at the operation level by
  `w2Shape 0` and `w2InitEffect`/`w2PushEffect`/`w2PopEffect` returning
  `badCapacity = 3`; it is not part of a `FifoRep` representation or a client
  precondition. `FifoRep.shape` and `W2ClientPlacement.WellFormed` carry the
  positive bounded capacities used by the client theorem.
- **Client placement scope.** The client theorem fixes `n < 2^32`,
  well-formed positive `srcCap`/`dstCap`, pairwise disjoint slots/control
  regions with one shared scratch `tmp`, and source/destination reps. It does
  not claim behavior for overlapping placements, uninitialized memory or
  capacities `≥ 2^31`.
- **Transfer stopping behavior.** `fifoTransfer` stops when the source is
  empty, the destination reaches capacity or a pop/push fails. The client
  checks `fifo_size(dst_ctrl) >= dst_cap` before popping, so a full destination
  never loses an element. The post-push failure return in the client is
  unreachable under the invariant; the operation-level full, empty and
  bad-capacity branches are still witnessed in the Shift module.
- **Ring and replacement scope.** The Ring program is used only for the frozen
  client AST identity and manifest membership. No Ring representation, Ring
  operation proof, Ring conditional application theorem, Replace module,
  replacement pairing or mutation control is stated here.
- **No FIFO `TWPFor` and no concurrent refinement.** The FIFO client and
  operation results land in `Compare.Verified`, `Refines` and `ClientSpec`, not
  in `TWPFor`; no `TWPFor`/`StateInterp` derivation is added for FIFO. `Refines`
  is sequential, total, deterministic and bounded, not a general concurrent
  contextual refinement. No concurrency, weak memory, fork, scheduling,
  callbacks, dynamic allocation, addressable locals or `externCall` execution
  is claimed.
- **Manifest scope.** The G3 manifest pins file hashes, not a cryptographic
  proof of correctness. The Lean manifest module is self-excluded from the
  Lean entry list; its own digest and the combined freeze hash are recorded in
  the docs table and reproducible from the displayed commands. Cross-layer
  agreement with the CTT FIFO manifest is by identical hashed rows, not by
  importing CTT declarations. No performance, wall-clock or benchmark claim is
  made here.
