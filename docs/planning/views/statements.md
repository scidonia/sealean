# Frozen shared statements and source bindings

This page records the frozen shared comparison foundation under
`experiments/compare/Compare/Shared`: the five public comparison statements,
the low-level region/placement/memory vocabulary, the exact C fixture bytes and
their source-binding declarations, and the workload placement descriptors,
contracts, abstract FIFO vocabulary and emitted-shape pins.

The foundation belongs to the shared-foundation item of the
[comparison roadmap](../ROADMAP.md) and supplies the frozen targets consumed by
the Arm B theory in the
[Iris and sequential ReLoC theory contract](iris-reloc-contract.md). The
isolated Lake package, its pinned toolchain and its import closure are recorded
in [the comparison package record](package.md). The C fixture bytes and their
assembly rule are recorded in
[the fixture directory](../../../experiments/compare/c/README.md).

## 1. Purpose, scope and trust boundaries

The shared modules reuse `Sealean.C.Source` and `Sealean.Contracts` unchanged.
They introduce no second executable language, state model or evaluation
relation, and they verify no benchmark, no CTT or Iris arm obligation and no
arm-specific semantic representation. In particular:

- `Compare.Shared.LowLevel` imports only `Sealean.C.Source.Exec`,
  `Sealean.Contracts.Footprint` and `Sealean.Contracts.Assertion`; it imports no
  parser, Iris or arm module.
- `Compare.Shared.Statements` imports `Compare.Shared.LowLevel`,
  `Sealean.C.Source.SourceRun`, `Sealean.External.Compose`,
  `Sealean.Contracts.Assertion` and `Sealean.Contracts.Footprint`.
- `Compare.Shared.SourceBinding` imports `Sealean.C.Source.Candidate` and
  `Sealean.C.Source.Program`.
- `Compare.Shared.Workloads` imports `Compare.Shared.Statements`,
  `Compare.Shared.LowLevel`, `Compare.Shared.SourceBinding` and
  `Sealean.C.Source.Program`.
- `Compare.Shared` is an aggregate module with a docstring and exactly the four
  imports `Compare.Shared.Statements`, `Compare.Shared.SourceBinding`,
  `Compare.Shared.LowLevel` and `Compare.Shared.Workloads`. It declares nothing
  beyond those imports.

Every declaration in the four shared modules is in the single top-level
namespace `Compare`; qualified names are therefore `Compare.Region`,
`Compare.Verified`, `Compare.w0Prog`, `Compare.W0Placement` and so on, while
module paths remain `Compare.Shared.*`.

### Source-binding trust boundaries

Source binding keeps three separate trust boundaries:

1. **Trusted frontend.** `Sealean/C/Frontend/Translate.lean`,
   `Sealean/C/Source/Candidate.lean` and `Sealean/C/Source/PinnedSlice.lean`
   parse and translate the admitted C bytes and supply the admission verdict.
   `candidateProgram` executes `importCandidate` at elaboration time over the
   exact `include_str` bytes, emits a reducible `Program` definition, and
   emits kernel-checked `_check : checkProgram <prog> = true` and `_typed :
   ProgramTyping <prog>` theorems from the admission check.
2. **Kernel-checked emitted program.** `Compare.w0Prog`, `Compare.w1Prog`,
   `Compare.w2ShiftProg` and `Compare.w2RingProg` are the emitted `Program`
   terms, and the admission, signature, lookup, shape and census theorems in
   `Compare.Shared.SourceBinding` and `Compare.Shared.Workloads` are checked
   against those terms.
3. **Separate compiled execution.** Compilation and execution by an external C
   compiler is a separate boundary and is not established by the Lean source
   binding. The source binding makes no compiler, lowering or LLVM
   correspondence claim.

The frozen fixture bytes are read at elaboration time, so a clean build
re-elaborates the emitted programs from the current C bytes. A parser-source-
only mutation shows only that a parser changed; it is not behavioral evidence
about re-elaborating the C reader and is not accepted as such. Section 6
records the real C-change procedure and the pinned build commands.

## 2. Frozen statements (`Compare.Shared.Statements`)

The statements are defined in
`experiments/compare/Compare/Shared/Statements.lean` under `namespace Compare`.
The exact definitions are:

```lean
/-- Full memory promise of a contract: every returning run preserves block
metadata, permissions, `next` and cells outside the footprint and changes only
bytes inside the footprint, and every permitted fault is in `c.faults`. -/
def ContractFrame (p : Program) (entry : String) (c : SequentialContract) : Prop :=
  (∀ args m, c.pre args m → ∀ r, CReturns p entry args m r →
    WithinFootprint m r.mem c.footprint) ∧
  (∀ args m, c.pre args m → ∀ fl, CFaults p entry args m fl → fl ∈ c.faults)

/-- Frozen verified target: a fault-free, assumption-free sequential contract
satisfied by the program under the empty registry, with the full frame. The
single-thread theorem is derived (`Compare.Verified.toSingleThreadTheorem`),
not an additional conjunct. -/
def Verified (p : Program) (entry : String) (c : SequentialContract) : Prop :=
  c.faults = [] ∧ c.assumptions = [] ∧ c.Satisfies [] p entry ∧
    ContractFrame p entry c

/-- Frozen source-run target: every maximal run returns `r`, with the
returning run retained as the explicit `CReturns` conjunct. The conjunct is
redundant; `Compare.Run.iff_allMaximal` records the equivalence. -/
def Run (p : Program) (entry : String) (args : List Val) (m : Mem)
    (r : SourceResult) : Prop :=
  CReturns p entry args m r ∧ AllMaximalSourceRunsReturn p entry args m r

/-- Related admitted inputs: each placement is valid in its own heap and the
public input relation holds; private block identities, offsets and layouts may
differ. -/
def RelatedInputs (D₁ D₂ : Placement)
    (R : List Val → Mem → List Val → Mem → Prop)
    (a : List Val) (m₁ : Mem) (b : List Val) (m₂ : Mem) : Prop :=
  D₁.Valid m₁ ∧ D₂.Valid m₂ ∧ R a m₁ b m₂

/-- Related public results: same decoded abstract result, public output
relation, and each side's heap confined to its own placement write footprint
with metadata, permissions and `next` preserved. -/
def RelatedOutputs (D₁ D₂ : Placement)
    (S : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop)
    (decode : Val → Option Nat)
    (a : List Val) (m₁ : Mem) (r : SourceResult)
    (b : List Val) (m₂ : Mem) (t : SourceResult) : Prop :=
  decode r.v = decode t.v ∧ S a m₁ b m₂ r t ∧
    WithinFootprint m₁ r.mem D₁.writeFootprint ∧
    WithinFootprint m₂ t.mem D₂.writeFootprint

/-- Frozen relational target: for every pair of placement descriptors, every
disjoint frame `F` and every related input, both sides have `Compare.Run`
witnesses satisfying `Compare.RelatedOutputs`, and each side also agrees outside its own write
footprint together with the frame `F`. Quantification is over all placements,
layouts and frames, not a fixed witness. -/
def RelatedRuns (p q : Program) (left right : String)
    (R : List Val → Mem → List Val → Mem → Prop)
    (S : List Val → Mem → List Val → Mem → SourceResult → SourceResult → Prop)
    (decode : Val → Option Nat) : Prop :=
  ∀ D₁ D₂ : Placement, ∀ F : Footprint,
    (∀ l, l ∈ F → l ∉ D₁.writeFootprint ∧ l ∉ D₂.writeFootprint) →
    ∀ a m₁ b m₂,
      RelatedInputs D₁ D₂ R a m₁ b m₂ →
        ∃ r t,
          Run p left a m₁ r ∧ Run q right b m₂ t ∧
          RelatedOutputs D₁ D₂ S decode a m₁ r b m₂ t ∧
          WithinFootprint m₁ r.mem (D₁.writeFootprint.union F) ∧
          WithinFootprint m₂ t.mem (D₂.writeFootprint.union F)
```

### Canonical `Compare.Verified`

`Compare.Verified` is the single canonical verified target. It requires an
empty fault list, an empty assumption list, satisfaction of the sequential
contract under the empty registry (`c.Satisfies [] p entry`), and the full
memory/fault frame `Compare.ContractFrame p entry c`. The single-thread
statement is derived rather than carried as a fifth conjunct:
`Compare.Verified.toSingleThreadTheorem` obtains `SingleThreadTheorem p entry
c.pre` through `SequentialContract.toSingleThreadTheorem (Verified.satisfies h)
h.1`, using the empty-faults conjunct. `Compare.verified_iff_conjunction` records
that this canonical form is equivalent to the conjunction that also lists
`SingleThreadTheorem p entry c.pre`; it is an equivalence theorem, not a second
definition. The contract satisfaction and footprint/postcondition facts and the
single-thread statement are therefore both retained where a consumer needs
them.

`Compare.ContractFrame` strengthens the cell-only `agreesOutside` of
`SequentialContract.Satisfies`: every returning source execution from a
precondition-satisfying input preserves `Mem.next`, block liveness, block sizes
and permissions and keeps all changed bytes inside `c.footprint` via
`Compare.WithinFootprint`; every permitted fault is a member of `c.faults`.

### `Compare.Run` and the documented redundant conjunct

`AllMaximalSourceRunsReturn` already includes a returning run, terminal result
uniqueness, fault freedom and non-divergence. `Compare.Run` still carries the
explicit `CReturns p entry args m r` conjunct so the frozen target exposes the
returning run directly; the conjunct is redundant and the redundancy is
recorded in the definition's docstring and in `Compare.Run.iff_allMaximal`:

```lean
theorem Run.iff_allMaximal {p : Program} {entry : String} {args : List Val}
    {m : Mem} {r : SourceResult} :
    Run p entry args m r ↔ AllMaximalSourceRunsReturn p entry args m r
```

`Compare.SingleThreadTheorem.iff_run` ties the single-thread theorem over an
admission predicate to existence of a `Compare.Run` witness for every admitted
input.

### `Compare.RelatedInputs`, `Compare.RelatedOutputs` and `Compare.RelatedRuns`

`Compare.RelatedInputs` requires each side's placement descriptor to be valid
in its own heap together with the supplied public input relation; private
block identities, offsets and layouts may differ. `Compare.RelatedOutputs` has
parameter order `(D₁ D₂ S decode a m₁ r b m₂ t)`: after `D₁ D₂ S decode` come
the left input/result triple `a m₁ r` and then the right triple `b m₂ t`. It
requires equal decoded values (`decode r.v = decode t.v`), the public output
relation, and `WithinFootprint` for each side against its own
`D.writeFootprint`. `Compare.RelatedRuns` universally quantifies over both
placement descriptors, the frame `F` and all related inputs, requires `F` to be
disjoint from both write footprints, and produces both `Compare.Run` witnesses,
`Compare.RelatedOutputs` in the parameter order above, and the stronger
`WithinFootprint` obligations against `D₁.writeFootprint.union F` and
`D₂.writeFootprint.union F`.

### Tie theorems and non-vacuity witnesses

The exact public tie theorems in `Statements.lean` are:

```lean
theorem Verified.satisfies {p : Program} {entry : String}
    {c : SequentialContract} (h : Verified p entry c) :
    c.Satisfies [] p entry

theorem Verified.toSingleThreadTheorem {p : Program} {entry : String}
    {c : SequentialContract} (h : Verified p entry c) :
    SingleThreadTheorem p entry c.pre

theorem verified_iff_conjunction {p : Program} {entry : String}
    {c : SequentialContract} :
    Verified p entry c ↔
      c.faults = [] ∧ c.assumptions = [] ∧ c.Satisfies [] p entry ∧
        ContractFrame p entry c ∧ SingleThreadTheorem p entry c.pre

theorem Run.iff_allMaximal {p : Program} {entry : String} {args : List Val}
    {m : Mem} {r : SourceResult} :
    Run p entry args m r ↔ AllMaximalSourceRunsReturn p entry args m r

theorem SingleThreadTheorem.iff_run {p : Program} {entry : String}
    {Admits : List Val → Mem → Prop} :
    SingleThreadTheorem p entry Admits ↔
      ∀ args m, Admits args m → ∃ r : SourceResult, Run p entry args m r
```

Non-vacuity is witnessed on the existing tiny source program `twoStmtProg`
with entry `"twoStmt"` and source function `twoStmtFunc` from
`Sealean.C.Source.Exec` (`twoStmtProg` returns `.int 1` without touching
memory). The witnesses are non-benchmark theorems:

```lean
theorem twoStmtRun_any (args : List Val) (m : Mem) :
    Run twoStmtProg "twoStmt" args m ⟨.int 1, m⟩

theorem twoStmtRun : Run twoStmtProg "twoStmt" [] Mem.empty ⟨.int 1, Mem.empty⟩

theorem twoStmtVerified :
    Verified twoStmtProg "twoStmt"
      { pre := fun args m => args = [] ∧ m = Mem.empty
        post := fun _ _ _ _ => True
        footprint := Footprint.empty
        faults := []
        assumptions := [] }

theorem relatedInputs_empty :
    RelatedInputs Placement.empty Placement.empty
      (fun _ _ _ _ => True) [] Mem.empty [] Mem.empty

theorem relatedOutputs_empty :
    RelatedOutputs Placement.empty Placement.empty
      (fun _ _ _ _ _ _ => True)
      (fun v => match v with | .int x => some x.toNat | _ => none)
      [] Mem.empty ⟨.int 0, Mem.empty⟩ [] Mem.empty ⟨.int 0, Mem.empty⟩

theorem relatedRuns_twoStmt :
    RelatedRuns twoStmtProg twoStmtProg "twoStmt" "twoStmt"
      (fun a m b n => a = [] ∧ b = [] ∧ m = Mem.empty ∧ n = Mem.empty)
      (fun _ _ _ _ _ _ => True)
      (fun v => match v with | .int x => some x.toNat | _ => none)
```

`Compare.twoStmtVerified` discharges `ContractFrame` with
`Compare.WithinFootprint.refl`, and `Compare.relatedRuns_twoStmt` has witnesses
`r = t = ⟨.int 1, Mem.empty⟩`, `Compare.twoStmtRun`, equal decoded results,
`S := True`, and `WithinFootprint.refl` for both framed obligations. All of
these theorems have `#print axioms` reports within the allowed set
`{propext, Classical.choice, Quot.sound}`, with no `sorryAx`.

## 3. Low-level vocabulary (`Compare.Shared.LowLevel`)

`LowLevel.lean` imports only `Sealean.C.Source.Exec`,
`Sealean.Contracts.Footprint` and `Sealean.Contracts.Assertion`; it carries no
parser, Iris or arm dependency.

### Regions

```lean
structure Region where
  block : Block
  off : Offset
  len : Nat
deriving Repr, DecidableEq

namespace Region
def footprint (r : Region) : Footprint := Footprint.range r.block r.off r.len
def Disjoint (r s : Region) : Prop :=
  ∀ l, l ∈ r.footprint → l ∉ s.footprint
def Contains (r : Region) (b : Block) (o : Offset) (n : Nat) : Prop :=
  r.block = b ∧ r.off ≤ o ∧ o + n ≤ r.off + r.len
def Aligned (r : Region) (w : Nat) : Prop := r.off % w = 0
end Region

def RegionsDisjoint : List Region → Prop
  | [] => True
  | r :: rs => (∀ s ∈ rs, r.Disjoint s) ∧ RegionsDisjoint rs

def regionsFootprint (rs : List Region) : Footprint :=
  ⟨rs.flatMap (fun r => r.footprint.locs)⟩

def FootprintSubset (fp fq : Footprint) : Prop := ∀ l, l ∈ fp → l ∈ fq
```

`Compare.mem_regionsFootprint` records finite footprint membership:

```lean
theorem mem_regionsFootprint {rs : List Region} {l : Loc} :
    l ∈ regionsFootprint rs ↔ ∃ r ∈ rs, l ∈ r.footprint
```

`Compare.FootprintSubset` has `refl`, `trans`, `empty`, `union_left` and
`union_right` lemmas with the expected types (`FootprintSubset.refl fp`,
`FootprintSubset.trans`, `FootprintSubset.empty fp`,
`FootprintSubset.union_left fp fq`, `FootprintSubset.union_right fp fq`).

### Placement descriptors

A `Placement` splits regions explicitly into writable, readable and scratch
lists:

```lean
structure Placement where
  writable : List Region
  readable : List Region
  scratch : List Region
deriving Repr, DecidableEq

namespace Placement
def empty : Placement := { writable := [], readable := [], scratch := [] }
def allRegions (D : Placement) : List Region :=
  D.writable ++ D.readable ++ D.scratch
def writeFootprint (D : Placement) : Footprint :=
  regionsFootprint (D.writable ++ D.scratch)
def readFootprint (D : Placement) : Footprint :=
  regionsFootprint D.allRegions
def WellFormed (D : Placement) : Prop := RegionsDisjoint D.allRegions
def Valid (D : Placement) (m : Mem) : Prop :=
  D.WellFormed ∧
  (∀ r ∈ D.writable,
    m.inBounds r.block r.off r.len = true ∧ m.writable r.block r.off r.len = true) ∧
  (∀ r ∈ D.scratch,
    m.inBounds r.block r.off r.len = true ∧ m.writable r.block r.off r.len = true) ∧
  (∀ r ∈ D.readable, m.inBounds r.block r.off r.len = true)
end Placement
```

`writeFootprint` is the public write envelope: writable and scratch regions.
`readFootprint` covers all three lists. `WellFormed` requires pairwise
disjointness across `allRegions`. `Valid m` requires every writable and scratch
region to be in bounds and writable in `m`, and every readable region to be in
bounds; the split keeps readable-only and scratch regions explicit.

### Full memory agreement, confinement and outcomes

`Sealean.Contracts.agreesOutside` compares only `Mem.cell?`. The shared
vocabulary adds `Compare.HeapAgreesOutside`, which also preserves `Mem.next`,
block liveness, block sizes and write permissions, and `Compare.WithinFootprint`,
which confines all changed cells to the footprint:

```lean
def HeapAgreesOutside (m m' : Mem) (fp : Footprint) : Prop :=
  Sealean.Contracts.agreesOutside m m' fp ∧
  m'.next = m.next ∧
  ∀ b, match m.block? b, m'.block? b with
    | none, none => True
    | some blk, some blk' =>
        blk.size = blk'.size ∧ ∀ o, blk.writable o = blk'.writable o
    | _, _ => False

def WithinFootprint (m m' : Mem) (fp : Footprint) : Prop :=
  HeapAgreesOutside m m' fp ∧
  ∀ b o, m.cell? b o ≠ m'.cell? b o → Loc.mk b o ∈ fp

def OutcomeWithin (fp : Footprint) (s : SState) : SOutcome → Prop
  | .step s' => WithinFootprint s.mem s'.mem fp
  | .ret _ m' => WithinFootprint s.mem m' fp
  | .fault _ => True
```

The agreement and confinement relations have transitivity, reflexivity and
monotone weakening. Both `mono` lemmas take `(hsub : FootprintSubset fp fq)`,
so agreement/change confinement on `fp` weakens to any larger footprint `fq`:

```lean
theorem HeapAgreesOutside.refl (m : Mem) (fp : Footprint) : HeapAgreesOutside m m fp
theorem HeapAgreesOutside.trans {m₁ m₂ m₃ : Mem} {fp : Footprint}
    (h₁ : HeapAgreesOutside m₁ m₂ fp) (h₂ : HeapAgreesOutside m₂ m₃ fp) :
    HeapAgreesOutside m₁ m₃ fp
theorem HeapAgreesOutside.mono {m m' : Mem} {fp fq : Footprint}
    (h : HeapAgreesOutside m m' fp) (hsub : FootprintSubset fp fq) :
    HeapAgreesOutside m m' fq
theorem WithinFootprint.refl (m : Mem) (fp : Footprint) : WithinFootprint m m fp
theorem WithinFootprint.trans {m₁ m₂ m₃ : Mem} {fp : Footprint}
    (h₁ : WithinFootprint m₁ m₂ fp) (h₂ : WithinFootprint m₂ m₃ fp) :
    WithinFootprint m₁ m₃ fp
theorem WithinFootprint.mono {m m' : Mem} {fp fq : Footprint}
    (h : WithinFootprint m m' fp) (hsub : FootprintSubset fp fq) :
    WithinFootprint m m' fq
```

The store and allocation facts are:

```lean
theorem mem_store_next {m m' : Mem} {c : Chunk} {b : Block} {o : Offset} {v : Val}
    (h : m.store c b o v = .ok m') : m'.next = m.next
theorem mem_store_withinFootprint {m m' : Mem} {c : Chunk} {b : Block}
    {o : Offset} {v : Val} (h : m.store c b o v = .ok m') :
    WithinFootprint m m' (Footprint.range b o c.size)
theorem mem_alloc_next (m : Mem) (n : Nat) : (m.alloc n).1.next = m.next + 1
theorem mem_alloc_block (m : Mem) (n : Nat) : (m.alloc n).2 = m.next
```

`Compare.mem_store_withinFootprint` is the general store-frame fact: a
successful store preserves block layout, sizes, permissions, `next` and every
cell outside the written chunk, and confines all changed bytes to
`Footprint.range b o c.size`. `Compare.OutcomeWithin` gives the per-outcome
write envelope including a faulting step (a fault outcome writes nothing).

### 32-bit words, load readout and modulo/ring lemmas

```lean
def word32 (x : Int) : Nat := (Val.normalize 32 x).toNat
def word32Val (x : Int) : Val := .int (Val.normalize 32 x)
def wordAt (m : Mem) (r : Region) : Option Nat :=
  match m.load .u32 r.block r.off with
  | .ok (.int x) => some x.toNat
  | _ => none
```

The word and modulo facts are:

```lean
theorem word32_lt (x : Int) : word32 x < 2 ^ 32
theorem word32_ofNat (n : Nat) (hn : n < 2 ^ 32) : word32 (Int.ofNat n) = n
theorem nat_mod_add (a b n : Nat) : (a + b) % n = ((a % n) + (b % n)) % n
theorem nat_mod_lt (a n : Nat) (hn : 0 < n) : a % n < n
theorem ring_index_lt (head count cap : Nat) (hcap : 0 < cap) :
    (head + count) % cap < cap
theorem ring_next_lt (head cap : Nat) (hcap : 0 < cap) : (head + 1) % cap < cap
```

Every theorem in `LowLevel.lean` has a `#print axioms` report within
`{propext, Classical.choice, Quot.sound}`, with no `sorryAx`; the module uses no
`sorry`, `admit`, `native_decide` or new `axiom`.

## 4. Exact C fixtures and source bindings

`Compare.Shared.SourceBinding` binds four complete translation units from
`experiments/compare/c/` through `Sealean.C.Source.Candidate.candidateProgram`,
using the default `shippedRegistry` (the fixtures contain no struct types and
need no custom layout registry). The seven fixture files are frozen by byte
count and SHA-256; every file ends with a newline and the byte counts include
the final newline:

| File | Bytes | SHA-256 |
| --- | --- | --- |
| `experiments/compare/c/w0/w0.c` | 169 | `4ccc0ab89b5aa4e1c78a428cac86a6eb54fb25349dc2d4f3820a48d6f59d3586` |
| `experiments/compare/c/w1/w1.c` | 447 | `b2c4d54a3b7211d44672f4c7ce2c934d49cc6b8c756206d0aa2334a630db13ba` |
| `experiments/compare/c/w2/shift_impl.c` | 1376 | `34f69bcd68c9e6fd149b4b9e91d9f1f33d985dda51be6936f56d9b1b149b99da` |
| `experiments/compare/c/w2/ring_impl.c` | 1402 | `fc1f67505a1906719ba886e8c1cf489363fd1be3167758894839dfb052087093` |
| `experiments/compare/c/w2/client.c` | 564 | `45eac8b40d0c8348345aeafa9118a31f775980bc7de94e7f7eefa91047adfa2f` |
| `experiments/compare/c/w2/w2_shift.c` | 1940 | `791053c87994bc3e60d9c6498d1fddb530ae6c2e64358828b0d739071c9c8736` |
| `experiments/compare/c/w2/w2_ring.c` | 1966 | `f482713d8ba6a11b83d997e96de496dbafcdafa7f41a7a7518cf8c50f4ddb1cd` |

### Leading typedef and admitted syntax

`candidateProgram` supplies no prelude types, so every complete translation
unit declares exactly `typedef unsigned int uint32_t;` at the top of its
implementation source before any use. `w2/client.c` has no typedef and is
appended after an implementation file that already declares it.

The fixtures use only admitted-fragment C with indexing-only pointer access:
`word[0]`, `a[0]`, `b[0]`, `out[0]`, `tmp[0]`, `slots[i]`, `ctrl[0]` and
`ctrl[1]`. No fixture uses `#include`, macros, structs, storage classes
(`static` in particular is refused by the translator as `SC_static`),
`declCell`, `declArray`, `externCall`, pointer indirection `*p` (refused as
`CabsIndirection`), or function pointers. Calls are statements with a
destination local. The fixtures use `void`, `uint32_t` and one pointer level
(`uint32_t *`); no optional `# 1` line marker is present.

### Complete units, concatenation rule and function order

`w0/w0.c` and `w1/w1.c` are single-file complete units. The two W2 complete
units are exact byte concatenations:

```sh
cat experiments/compare/c/w2/shift_impl.c experiments/compare/c/w2/client.c > experiments/compare/c/w2/w2_shift.c
cat experiments/compare/c/w2/ring_impl.c experiments/compare/c/w2/client.c > experiments/compare/c/w2/w2_ring.c
```

`experiments/compare/c/w2/client.c` contains only `fifo_transfer` and is the
exact 564-byte suffix of both `w2_shift.c` and `w2_ring.c`, after the
implementation's typedef, four layout helpers and four public wrappers. The two
implementation files differ only in their `shift_fifo_*`/`ring_fifo_*` layout
helpers and forwarding calls; the public wrapper names, signatures and the
client suffix are identical.

Emitted function order in each complete unit is:

| Program | Functions in order |
| --- | --- |
| `w0Prog` | `w0` |
| `w1Prog` | `transfer_one`, `transfer_two` |
| `w2ShiftProg` | `shift_fifo_init`, `shift_fifo_size`, `shift_fifo_push`, `shift_fifo_pop`, `fifo_init`, `fifo_size`, `fifo_push`, `fifo_pop`, `fifo_transfer` |
| `w2RingProg` | `ring_fifo_init`, `ring_fifo_size`, `ring_fifo_push`, `ring_fifo_pop`, `fifo_init`, `fifo_size`, `fifo_push`, `fifo_pop`, `fifo_transfer` |

### Signatures

Types are written in the source syntax `STy` (`ptr u32` is `STy.ptr STy.u32`,
`u32` is `STy.u32`, `void` is `STy.void`). `Compare.lookupSig? p f` returns
`some (g.params.map (·.2), g.ret)` when `p.lookup f = some g`, and `none`
otherwise.

| Name | Parameters | Return |
| --- | --- | --- |
| `w0` | `ptr u32`, `ptr u32`, `u32` | `u32` |
| `transfer_one` | `ptr u32`, `ptr u32`, `u32` | `void` |
| `transfer_two` | `ptr u32`, `ptr u32`, `u32` | `void` |
| `fifo_init` | `ptr u32`, `ptr u32`, `u32` | `u32` |
| `fifo_size` | `ptr u32` | `u32` |
| `fifo_push` | `ptr u32`, `ptr u32`, `u32`, `u32` | `u32` |
| `fifo_pop` | `ptr u32`, `ptr u32`, `u32`, `ptr u32` | `u32` |
| `fifo_transfer` | `ptr u32`, `ptr u32`, `u32`, `ptr u32`, `ptr u32`, `u32`, `ptr u32`, `u32` | `u32` |
| `shift_fifo_init`, `ring_fifo_init` | `ptr u32`, `u32` | `u32` |
| `shift_fifo_size`, `ring_fifo_size` | `ptr u32` | `u32` |
| `shift_fifo_push`, `ring_fifo_push` | `ptr u32`, `ptr u32`, `u32`, `u32` | `u32` |
| `shift_fifo_pop`, `ring_fifo_pop` | `ptr u32`, `ptr u32`, `u32`, `ptr u32` | `u32` |

The bound entry of each program is `w0Prog` on `w0`, `w1Prog` on
`transfer_one` (with `transfer_two` checked by a separate admission witness),
and `w2ShiftProg`/`w2RingProg` on `fifo_transfer`. All public W2 wrappers
declare a local `r = 0`, call their layout helper as a statement with
destination `r`, and return `r`.

### Source-binding declarations and admission witnesses

`SourceBinding.lean` defines:

```lean
def lookupSig? (p : Program) (f : String) : Option (List STy × STy) :=
  (p.lookup f).map fun g => (g.params.map (·.2), g.ret)

structure AdmissionWitness (p : Program) (entry : String)
    (sig : List STy × STy) : Prop where
  nonempty : p.funcs ≠ []
  typed : ProgramTyping p
  entrySig : lookupSig? p entry = some sig
```

The four candidate-program commands are:

```lean
candidateProgram w0Prog
  (entry := "w0")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/w0/w0.c")

candidateProgram w1Prog
  (entry := "transfer_one")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .void))
  (src := include_str "../../c/w1/w1.c")

candidateProgram w2ShiftProg
  (entry := "fifo_transfer")
  (sig := ([.ptr .u32, .ptr .u32, .u32, .ptr .u32, .ptr .u32, .u32,
           .ptr .u32, .u32], .u32))
  (src := include_str "../../c/w2/w2_shift.c")

candidateProgram w2RingProg
  (entry := "fifo_transfer")
  (sig := ([.ptr .u32, .ptr .u32, .u32, .ptr .u32, .ptr .u32, .u32,
           .ptr .u32, .u32], .u32))
  (src := include_str "../../c/w2/w2_ring.c")
```

Each command emits the reducible `Program` definition plus its kernel-checked
facts: `w0Prog_check : checkProgram w0Prog = true`, `w0Prog_typed :
ProgramTyping w0Prog`, and similarly `w1Prog_check`/`w1Prog_typed`,
`w2ShiftProg_check`/`w2ShiftProg_typed`, and
`w2RingProg_check`/`w2RingProg_typed`. The five nonempty admission witnesses
are:

```lean
theorem w0_admission :
    AdmissionWitness w0Prog "w0" ([.ptr .u32, .ptr .u32, .u32], .u32)

theorem w1_admission :
    AdmissionWitness w1Prog "transfer_one" ([.ptr .u32, .ptr .u32, .u32], .void)

theorem w1_two_admission :
    AdmissionWitness w1Prog "transfer_two" ([.ptr .u32, .ptr .u32, .u32], .void)

theorem w2Shift_admission :
    AdmissionWitness w2ShiftProg "fifo_transfer"
      ([.ptr .u32, .ptr .u32, .u32, .ptr .u32, .ptr .u32, .u32, .ptr .u32, .u32], .u32)

theorem w2Ring_admission :
    AdmissionWitness w2RingProg "fifo_transfer"
      ([.ptr .u32, .ptr .u32, .u32, .ptr .u32, .ptr .u32, .u32, .ptr .u32, .u32], .u32)
```

Each witness proves `nonempty` by `decide`, uses the emitted `_typed` theorem
for `ProgramTyping`, and proves `entrySig` by `decide`. The five admission
theorems have `#print axioms` reports using only `[propext, Quot.sound]`, with
no `sorryAx`.

## 5. Workload layouts, contracts, vocabulary and shape pins (`Compare.Shared.Workloads`)

`Workloads.lean` imports `Compare.Shared.Statements`, `Compare.Shared.LowLevel`,
`Compare.Shared.SourceBinding` and `Sealean.C.Source.Program`. It defines only
storage-layout descriptors, shared W0/W1 contracts, abstract FIFO/list/status
vocabulary and laws, and emitted-body/shape/lookup pins; it proves no benchmark
or arm representation law.

### Placement descriptors and well-formedness

```lean
structure W0Placement where
  word : Region
  sentinel : Region
deriving Repr, DecidableEq

namespace W0Placement
def toPlacement (D : W0Placement) : Placement :=
  { writable := [D.word], readable := [D.sentinel], scratch := [] }
def WellFormed (D : W0Placement) : Prop :=
  D.word.len = 4 ∧ D.word.off % 4 = 0 ∧ D.sentinel.len = 4 ∧
    D.word.Disjoint D.sentinel
end W0Placement

structure W1Placement where
  a : Region
  b : Region
deriving Repr, DecidableEq

namespace W1Placement
def toPlacement (D : W1Placement) : Placement :=
  { writable := [D.a, D.b], readable := [], scratch := [] }
def WellFormed (D : W1Placement) : Prop :=
  D.a.len = 4 ∧ D.a.off % 4 = 0 ∧ D.b.len = 4 ∧ D.b.off % 4 = 0 ∧
    D.a.Disjoint D.b
end W1Placement

structure W2Placement where
  slots : Region
  ctrl : Region
  tmp : Region
deriving Repr, DecidableEq

namespace W2Placement
def toPlacement (D : W2Placement) : Placement :=
  { writable := [D.slots, D.ctrl], readable := [], scratch := [D.tmp] }
def WellFormed (cap : Nat) (D : W2Placement) : Prop :=
  0 < cap ∧ cap < 2 ^ 31 ∧ D.slots.len = 4 * cap ∧ D.slots.off % 4 = 0 ∧
    D.ctrl.len = 8 ∧ D.ctrl.off % 4 = 0 ∧
    D.tmp.len = 4 ∧ D.tmp.off % 4 = 0 ∧
    D.slots.Disjoint D.ctrl ∧ D.slots.Disjoint D.tmp ∧ D.ctrl.Disjoint D.tmp
end W2Placement
```

W0 places the owned `word` (4 bytes, 4-byte aligned) in `writable` and the
disjoint `sentinel` (4 bytes) in `readable`; it never treats `sentinel` as
writable. W1 places the two disjoint 4-byte aligned words `a` and `b` in
`writable`. W2 places `slots` (`4 * cap` bytes, aligned), `ctrl` (8 bytes, two
32-bit control words, aligned) in `writable`, and the 4-byte aligned scratch
word `tmp` in `scratch`; all three regions are pairwise disjoint and
`0 < cap < 2^31` so `head + count` cannot wrap `uint32_t`. (`Compare.W2Placement`
describes the storage placement and `Compare.FifoLayout.slotIndex` chooses the
Shift or Ring layout; these are not frontend struct layouts.)

### Shared W0 and W1 contracts

The exact W0 contract is:

```lean
/-- W0 contract: read word `x`, store `x + n` modulo 2^32, return it, preserve
sentinel and all memory outside the word footprint; bound `n < 2^32 - 1`. -/
def w0Contract (D : W0Placement) : SequentialContract :=
  { pre := fun args m =>
      D.WellFormed ∧ D.toPlacement.Valid m ∧
      match args with
      | [.ptr wb wo, .ptr sb so, .int n] =>
          wb = D.word.block ∧ wo = D.word.off ∧
          sb = D.sentinel.block ∧ so = D.sentinel.off ∧
          0 ≤ n ∧ n < (2 : Int) ^ 32 - 1 ∧
          ∃ x : Nat, wordAt m D.word = some x
      | _ => False
    post := fun args m v m' =>
      match args with
      | [.ptr wb wo, .ptr sb so, .int n] =>
          ∃ x : Nat, wordAt m D.word = some x ∧
            wordAt m' D.word = some (word32 ((x : Int) + n)) ∧
            v = word32Val ((x : Int) + n) ∧
            m.cell? D.sentinel.block D.sentinel.off =
              m'.cell? D.sentinel.block D.sentinel.off
      | _ => False
    footprint := D.word.footprint
    faults := []
    assumptions := [] }
```

Its precondition requires a well-formed, valid placement, matching argument
pointers for `word` and `sentinel`, `0 ≤ n < 2^32 - 1`, and an existing 32-bit
word at `D.word`; its postcondition requires the stored modular sum
`word32 ((x : Int) + n)` at `word` and as the returned value, and equality of
the sentinel cell. Its footprint is `D.word.footprint`, with empty `faults` and
`assumptions`.

The exact W1 contract is:

```lean
/-- W1 shared contract for both transfer entries: move `n` units from `a` to
`b`, preserving sum, with `n ≤ x` and boundary-sum condition `x + y < 2^32`. -/
def w1Contract (D : W1Placement) : SequentialContract :=
  { pre := fun args m =>
      D.WellFormed ∧ D.toPlacement.Valid m ∧
      match args with
      | [.ptr ab ao, .ptr bb bo, .int n] =>
          ab = D.a.block ∧ ao = D.a.off ∧ bb = D.b.block ∧ bo = D.b.off ∧
          0 ≤ n ∧ n < (2 : Int) ^ 32 ∧
          ∃ x y : Nat, wordAt m D.a = some x ∧ wordAt m D.b = some y ∧
            x + y < 2 ^ 32 ∧ n.toNat ≤ x
      | _ => False
    post := fun args m v m' =>
      match args with
      | [.ptr _ _, .ptr _ _, .int n] =>
          ∃ x y : Nat, wordAt m D.a = some x ∧ wordAt m D.b = some y ∧
            wordAt m' D.a = some (x - n.toNat) ∧
            wordAt m' D.b = some (y + n.toNat) ∧ v = .undef
      | _ => False
    footprint := D.a.footprint.union D.b.footprint
    faults := []
    assumptions := [] }
```

Its precondition requires a well-formed, valid placement, matching pointers
for `a` and `b`, `0 ≤ n < 2^32`, existing words `x` at `a` and `y` at `b`
with boundary-sum condition `x + y < 2^32`, and `n.toNat ≤ x`. Its
postcondition requires `a' = x - n.toNat`, `b' = y + n.toNat`, and the `void`
return value `.undef`. Its footprint is `D.a.footprint.union
D.b.footprint`, with empty `faults` and `assumptions`. Each W1 iteration writes
`a` then `b`, so downstream locality accounts include the intermediate write
envelope `a ∪ b`, not only the final bytes.

### Abstract FIFO vocabulary, status codes and laws

```lean
inductive FifoLayout where
  | shift
  | ring
deriving Repr, DecidableEq

inductive FifoStatus where
  | ok
  | full
  | empty
  | badCapacity
deriving Repr, DecidableEq

def FifoStatus.code : FifoStatus → Nat
  | .ok => 0 | .full => 1 | .empty => 2 | .badCapacity => 3

def FifoStatus.ofCode : Nat → Option FifoStatus
  | 0 => some .ok | 1 => some .full | 2 => some .empty
  | 3 => some .badCapacity | _ => none

def fifoSize (q : List Nat) : Nat := q.length

def fifoPush (cap : Nat) (q : List Nat) (v : Nat) : FifoStatus × List Nat :=
  if cap = 0 then (.badCapacity, q)
  else if q.length < cap then (.ok, q ++ [v]) else (.full, q)

def fifoPop (cap : Nat) (q : List Nat) :
    FifoStatus × Option Nat × List Nat :=
  if cap = 0 then (.badCapacity, none, q)
  else match q with
    | [] => (.empty, none, q)
    | v :: rest => (.ok, some v, rest)
```

The transfer client vocabulary is:

```lean
def fifoTransferAux (fuel srcCap dstCap : Nat) (src dst : List Nat) :
    Nat × List Nat × List Nat :=
  match fuel with
  | 0 => (0, src, dst)
  | k + 1 =>
      if src.isEmpty || dst.length >= dstCap then (0, src, dst)
      else match fifoPop srcCap src with
        | (.ok, some v, src') =>
            match fifoPush dstCap dst v with
            | (.ok, dst') =>
                let (m, s, d) := fifoTransferAux k srcCap dstCap src' dst'
                (m + 1, s, d)
            | _ => (0, src, dst)
        | _ => (0, src, dst)

def fifoTransfer (srcCap dstCap n : Nat) (src dst : List Nat) :
    Nat × List Nat × List Nat :=
  fifoTransferAux n srcCap dstCap src dst
```

`Compare.fifoTransfer` stops when the source is empty or the destination has
reached capacity, returns the number of transferred units, and leaves both
lists unchanged when a pop or push fails.

### Layout slot indices, operation table and FIFO laws

```lean
def FifoLayout.slotIndex : FifoLayout → Nat → Nat → Nat → Nat
  | .shift, _, j, _ => j
  | .ring, head, j, cap => (head + j) % cap

inductive W2Op where
  | init | size | push | pop | transfer
deriving Repr, DecidableEq

def W2Op.name : W2Op → String
  | .init => "fifo_init" | .size => "fifo_size" | .push => "fifo_push"
  | .pop => "fifo_pop" | .transfer => "fifo_transfer"

def w2OpSig (op : W2Op) : List STy × STy :=
  match op with
  | .init => ([.ptr .u32, .ptr .u32, .u32], .u32)
  | .size => ([.ptr .u32], .u32)
  | .push => ([.ptr .u32, .ptr .u32, .u32, .u32], .u32)
  | .pop => ([.ptr .u32, .ptr .u32, .u32, .ptr .u32], .u32)
  | .transfer =>
      ([.ptr .u32, .ptr .u32, .u32, .ptr .u32, .ptr .u32, .u32,
        .ptr .u32, .u32], .u32)
```

The frozen laws are:

```lean
theorem fifoPush_ok_spec {cap : Nat} {q : List Nat} {v : Nat}
    (h : (fifoPush cap q v).1 = .ok) :
    (fifoPush cap q v).2 = q ++ [v] ∧ (fifoPush cap q v).2.length = q.length + 1
theorem fifoPush_full_spec {cap : Nat} {q : List Nat} {v : Nat}
    (h : (fifoPush cap q v).1 = .full) : (fifoPush cap q v).2 = q
theorem fifoPush_badCap_spec {q : List Nat} {v : Nat} :
    fifoPush 0 q v = (.badCapacity, q)
theorem fifoPop_ok_spec {cap : Nat} {q : List Nat} {v : Nat}
    {rest : List Nat} (h : fifoPop cap q = (.ok, some v, rest)) :
    q = v :: rest
theorem fifoPop_empty_spec {cap : Nat} {q : List Nat}
    (h : (fifoPop cap q).1 = .empty) : (fifoPop cap q).2.2 = q
theorem fifoPop_badCap_spec (q : List Nat) :
    fifoPop 0 q = (.badCapacity, none, q)
theorem fifoTransfer_zero (srcCap dstCap : Nat) (src dst : List Nat) :
    fifoTransfer srcCap dstCap 0 src dst = (0, src, dst)
theorem ring_slotIndex_lt (head j cap : Nat) (hcap : 0 < cap) :
    (FifoLayout.slotIndex .ring head j cap) < cap
theorem shift_slotIndex_eq (head j cap : Nat) :
    FifoLayout.slotIndex .shift head j cap = j
```

The C status convention is frozen by `Compare.FifoStatus`: `ok = 0`, `full =
1`, `empty = 2`, `badCapacity = 3`. `fifo_init` rejects `cap == 0` with
`badCapacity` and writes both control words only when `cap > 0`; `fifo_push`
rejects `cap == 0` (`badCapacity`) and `count >= cap` (`full`) without
writing; `fifo_pop` rejects `cap == 0` (`badCapacity`) and `count == 0`
(`empty`) without writing `out[0]`; `fifo_transfer` uses `tmp[0]` as scratch,
checks `fifo_size(dst_ctrl) >= dst_cap` before popping so a full destination
stops without losing an element, and returns the transferred count.

### Placement and FIFO witnesses

The non-vacuity witnesses in `Workloads.lean` are:

```lean
def w0PlacementWitness : W0Placement := { word := ⟨1, 0, 4⟩, sentinel := ⟨1, 4, 4⟩ }
theorem w0Placement_witness : w0PlacementWitness.WellFormed

def w1PlacementWitness : W1Placement := { a := ⟨1, 0, 4⟩, b := ⟨1, 4, 4⟩ }
theorem w1Placement_witness : w1PlacementWitness.WellFormed

def w2PlacementWitness : W2Placement :=
  { slots := ⟨1, 0, 12⟩, ctrl := ⟨2, 0, 8⟩, tmp := ⟨3, 0, 4⟩ }
theorem w2Placement_witness : w2PlacementWitness.WellFormed 3

theorem fifoPush_witness : fifoPush 1 [] 7 = (.ok, [7])
```

### Emitted body shapes, lookup/census pins and client AST identity

The shape predicates are `Compare.hasWhile`, `Compare.hasIf`,
`Compare.hasDerefAssign`, `Compare.exprHasModBy` and
`Compare.stmtHasModBy`. `hasDerefAssign x` matches the indexing assignment
shape `SStmt.assign (.index (.var x (.ptr .u32)) (.num 0 .int) .u32) _`;
`exprHasModBy v` matches `.arith .mod _ (.var v _) _` under the expression
forms; `stmtHasModBy v` traverses statements and expressions. `hasWhile` and
`hasIf` traverse `SStmt`. Only the helper `lvalueHasModBy`, the two region
disjointness helpers `region_disjoint_by_blocks` and
`region_disjoint_adjacent` are private; all listed declarations and predicates
are public.

Four literal `SStmt` definitions are the golden bodies:
`Compare.w0ExpectedBody`, `Compare.w1OneExpectedBody`,
`Compare.w1TwoExpectedBody` and `Compare.w2ClientExpectedBody`. They are
transcribed from the emitted terms with exact sequence/expression nodes:

- `w0ExpectedBody`: `decl x := word[0]; decl y := x + n; word[0] := y;
  ret (some y)`.
- `w1OneExpectedBody`: `decl i := 0; loop (i < n) { a[0] := a[0] - 1;
  b[0] := b[0] + 1; i := i + 1 }; ret none`.
- `w1TwoExpectedBody`: `decl i := 0; loop (i + 1 < n) { a[0] := a[0] - 2;
  b[0] := b[0] + 2; i := i + 2 }; ite (i < n) { a[0] := a[0] - 1;
  b[0] := b[0] + 1; i := i + 1 } skip; ret none`.
- `w2ClientExpectedBody`: `decl i := 0; decl st := 0; decl sz := 0;
  loop (i < n) { sz := fifo_size(dst_ctrl); ite (sz >= dst_cap) (ret (some i))
  skip; st := fifo_pop(src_slots, src_ctrl, src_cap, tmp); ite (st != 0)
  (ret (some i)) skip; st := fifo_push(dst_slots, dst_ctrl, dst_cap, tmp[0]);
  ite (st != 0) (ret (some i)) skip; i := i + 1 }; ret (some i)`, with
  statement calls carrying destinations `("sz", u32)` and `("st", u32)` and
  the push argument `tmp[0]` as an indexed read.

The body and AST-identity pins are:

```lean
theorem w0_body : bodyOf w0Prog "w0" = w0ExpectedBody := rfl
theorem w1_one_body : bodyOf w1Prog "transfer_one" = w1OneExpectedBody := rfl
theorem w1_two_body : bodyOf w1Prog "transfer_two" = w1TwoExpectedBody := rfl
theorem w2_client_body_shift :
    bodyOf w2ShiftProg "fifo_transfer" = w2ClientExpectedBody := rfl
theorem w2_client_body_ring :
    bodyOf w2RingProg "fifo_transfer" = w2ClientExpectedBody := rfl
theorem w2_client_ast_identical :
    bodyOf w2ShiftProg "fifo_transfer" = bodyOf w2RingProg "fifo_transfer" := by
  rw [w2_client_body_shift, w2_client_body_ring]
```

`Compare.w2_client_ast_identical` is a kernel theorem over the actual emitted
programs, derived from both golden client-body equalities, not a file
comparison; its `#print axioms` report contains no axioms. Both Shift and Ring
programs therefore have the identical `fifo_transfer` AST, and
`w2/client.c` is the exact shared 564-byte suffix of both complete units.

The lookup, function-name and call-target pins are:

```lean
theorem w0_lookup_sig :
    lookupSig? w0Prog "w0" = some ([.ptr .u32, .ptr .u32, .u32], .u32)
theorem w1_one_lookup_sig :
    lookupSig? w1Prog "transfer_one" = some ([.ptr .u32, .ptr .u32, .u32], .void)
theorem w1_two_lookup_sig :
    lookupSig? w1Prog "transfer_two" = some ([.ptr .u32, .ptr .u32, .u32], .void)
theorem w1_names : programNames w1Prog = ["transfer_one", "transfer_two"]
theorem w2Shift_names :
    programNames w2ShiftProg =
      ["shift_fifo_init", "shift_fifo_size", "shift_fifo_push", "shift_fifo_pop",
       "fifo_init", "fifo_size", "fifo_push", "fifo_pop", "fifo_transfer"]
theorem w2Ring_names :
    programNames w2RingProg =
      ["ring_fifo_init", "ring_fifo_size", "ring_fifo_push", "ring_fifo_pop",
       "fifo_init", "fifo_size", "fifo_push", "fifo_pop", "fifo_transfer"]
theorem w2Shift_call_targets :
    programCallTargets w2ShiftProg =
      ["shift_fifo_init", "shift_fifo_size", "shift_fifo_push", "shift_fifo_pop",
       "fifo_size", "fifo_push", "fifo_pop"]
theorem w2Ring_call_targets :
    programCallTargets w2RingProg =
      ["ring_fifo_init", "ring_fifo_size", "ring_fifo_push", "ring_fifo_pop",
       "fifo_size", "fifo_push", "fifo_pop"]
```

The census pins exact call sites (callee name and arity) and layout-specific
shape facts:

```lean
theorem w2Shift_census :
    (bodyOf w2ShiftProg "fifo_transfer").callSites =
      [("fifo_size", 1), ("fifo_pop", 4), ("fifo_push", 4)] ∧
    (bodyOf w2ShiftProg "fifo_init").callSites = [("shift_fifo_init", 2)] ∧
    (bodyOf w2ShiftProg "fifo_size").callSites = [("shift_fifo_size", 1)] ∧
    (bodyOf w2ShiftProg "fifo_push").callSites = [("shift_fifo_push", 4)] ∧
    (bodyOf w2ShiftProg "fifo_pop").callSites = [("shift_fifo_pop", 4)] ∧
    (bodyOf w2ShiftProg "shift_fifo_pop").callSites = [] ∧
    hasWhile (bodyOf w2ShiftProg "shift_fifo_pop") = true ∧
    stmtHasModBy "cap" (bodyOf w2ShiftProg "shift_fifo_pop") = false
theorem w2Ring_census :
    (bodyOf w2RingProg "fifo_transfer").callSites =
      [("fifo_size", 1), ("fifo_pop", 4), ("fifo_push", 4)] ∧
    (bodyOf w2RingProg "fifo_init").callSites = [("ring_fifo_init", 2)] ∧
    (bodyOf w2RingProg "fifo_size").callSites = [("ring_fifo_size", 1)] ∧
    (bodyOf w2RingProg "fifo_push").callSites = [("ring_fifo_push", 4)] ∧
    (bodyOf w2RingProg "fifo_pop").callSites = [("ring_fifo_pop", 4)] ∧
    (bodyOf w2RingProg "ring_fifo_push").callSites = [] ∧
    (bodyOf w2RingProg "ring_fifo_pop").callSites = [] ∧
    stmtHasModBy "cap" (bodyOf w2RingProg "ring_fifo_push") = true ∧
    stmtHasModBy "cap" (bodyOf w2RingProg "ring_fifo_pop") = true
theorem w2_helper_names_distinct :
    lookupSig? w2ShiftProg "ring_fifo_push" = none ∧
    lookupSig? w2RingProg "shift_fifo_push" = none ∧
    lookupSig? w2ShiftProg "shift_fifo_push" ≠ none ∧
    lookupSig? w2RingProg "ring_fifo_push" ≠ none
```

```lean
theorem w0_census :
    (bodyOf w0Prog "w0").callSites = [] ∧
    hasWhile (bodyOf w0Prog "w0") = false ∧
    hasDerefAssign "word" (bodyOf w0Prog "w0") = true ∧
    hasDerefAssign "sentinel" (bodyOf w0Prog "w0") = false
theorem w1_census :
    (bodyOf w1Prog "transfer_one").callSites = [] ∧
    (bodyOf w1Prog "transfer_two").callSites = [] ∧
    hasWhile (bodyOf w1Prog "transfer_one") = true ∧
    hasWhile (bodyOf w1Prog "transfer_two") = true ∧
    hasIf (bodyOf w1Prog "transfer_two") = true ∧
    hasIf (bodyOf w1Prog "transfer_one") = false ∧
    hasDerefAssign "a" (bodyOf w1Prog "transfer_two") = true ∧
    hasDerefAssign "b" (bodyOf w1Prog "transfer_two") = true
```

Thus the multi-function W2 programs have the shared `fifo_transfer` client body
calling the public wrappers `fifo_size` (arity 1), `fifo_pop` (arity 4) and
`fifo_push` (arity 4); each public wrapper calls its own layout-specific helper
(`shift_fifo_init`/`shift_fifo_size`/`shift_fifo_push`/`shift_fifo_pop` or the
`ring_fifo_*` counterparts) with exact call arities 2, 1, 4 and 4. The
opposite-layout push helper lookups are `none` in each program
(`lookupSig? w2ShiftProg "ring_fifo_push" = none` and `lookupSig? w2RingProg
"shift_fifo_push" = none`), and the `programNames` pins give each program's
complete function list. Shift contains a loop and no modulo by `cap` in
`shift_fifo_pop`, and Ring uses modulo by `cap` in both `ring_fifo_push` and
`ring_fifo_pop`.

All 32 workload theorems and five admission theorems have `#print axioms`
reports within the allowed set `{propext, Classical.choice, Quot.sound}`, with
no `sorryAx`; the source modules use no `sorry`, `admit`, `native_decide` or
new `axiom`.

## 6. Pins, clean re-elaboration and build commands

### Frozen module bytes

For reference, the frozen shared Lean modules and the aggregate have these line,
byte and SHA-256 records:

| File | Lines | Bytes | SHA-256 |
| --- | --- | --- | --- |
| `experiments/compare/Compare/Shared/LowLevel.lean` | 338 | 12656 | `ca6d7d6c073156b5aab41d6d201e8b7ec033006860a1ea33078935fb11b6dda0` |
| `experiments/compare/Compare/Shared/Statements.lean` | 263 | 11897 | `a6d7714efd807dca547d49379d461f9a5273e11a38351d0598b9267c3fd748f5` |
| `experiments/compare/Compare/Shared/SourceBinding.lean` | 66 | 2300 | `473032f5ca12dd0c7ad98dbd0385c721586864db81e48e9976c34c59745cc6b6` |
| `experiments/compare/Compare/Shared/Workloads.lean` | 652 | 24168 | `1958aa01f002ba6f91db7d6b6178cedd05265e6708b9777d1c9b4a3fa81e26c5` |
| `experiments/compare/Compare/Shared.lean` | 8 | 264 | `fe7e233424ddf2a6cf7c1825067e5df3e7eb3359be7105474c751d21cb9d76d6` |

### Clean re-elaboration after a real C change

The fixture bytes in `experiments/compare/c/` are frozen. `SourceBinding.lean`
reads them with `include_str`, and `candidateProgram` elaborates the reader at
elaboration time, so a clean build re-elaborates the emitted programs from the
current C bytes. Because Lake reuses compiled `.olean` files, a C change is
observed only after deleting the relevant build artifacts under
`experiments/compare/.lake/build/lib/lean/Compare/` (the `Shared/` module
artifacts for `LowLevel`, `Statements`, `SourceBinding` and `Workloads`, and
the top-level `Shared.olean` aggregate artifact).

The real C-change control used to verify re-elaboration is:

1. In a throwaway copy outside the repository, change the real C body line
   `uint32_t y = x + n;` in `experiments/compare/c/w0/w0.c` to
   `uint32_t y = x + n + 1;` (changing the file digest from the pinned
   `4ccc0ab8…` value).
2. Delete the shared module build artifacts named above.
3. Build `Compare.Shared`. Fresh elaboration of `Compare.Shared.SourceBinding`
   succeeds from the changed C bytes, and the build then fails at the pinned
   shape theorem `Compare.w0_body` (or `Compare.w0_census`) in
   `Compare.Shared.Workloads` with a proof/type failure, not a C parse,
   translation, missing-file, toolchain or setup error.

At source-binding scope alone (building `Compare.Shared.SourceBinding` without
`Workloads`), the same body change re-elaborates successfully and changes the
emitted `bodyOf Compare.w0Prog "w0"` at the added addition node. A real
signature mutation, such as adding a fourth `uint32_t` parameter to `w0`, is
refused during elaboration by `candidateProgram` with the diagnostic
`wrong signature for entry 'w0'`, showing that the entry-signature pin is
enforced against changed C bytes. A parser-source-only mutation shows only that
the parser changed and is explicitly not accepted as behavioral evidence of
re-elaborating the C reader.

### Build commands pinned for the shared modules

The package toolchain is pinned to Lean 4.35.0 by
`experiments/compare/lean-toolchain`, and the package requires `Sealean` by
path and `iris` at `v4.35.0` (`experiments/compare/lakefile.toml`); the
first materialization and probe commands are in
[the comparison package record](package.md). From the repository root, the
following three targeted builds are the build commands pinned for these frozen
bytes:

```sh
nix develop "path:$PWD" -c bash -c 'cd experiments/compare && lake build Compare.Shared.SourceBinding'
nix develop "path:$PWD" -c bash -c 'cd experiments/compare && lake build Compare.Shared.LowLevel Compare.Shared.Statements'
nix develop "path:$PWD" -c bash -c 'cd experiments/compare && lake build Compare.Shared'
```

The first elaborates the four candidate programs and admission witnesses; the
second elaborates the low-level facts and frozen statements; the third
elaborates the aggregate `Compare.Shared`, which imports all four modules
(`Statements`, `SourceBinding`, `LowLevel` and `Workloads`). Each completes
successfully on the frozen bytes under the pinned toolchain. Removing the
artifacts under `experiments/compare/.lake/build/lib/lean/Compare/` before one
of these commands gives a clean targeted build rather than an incremental cache
replay. No other build command is claimed here for the shared foundation.
