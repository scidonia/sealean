# Iris heap resources, TWP rules and W0 replay

`Compare/Iris/StateInterp.lean`, `Compare/Iris/TWP.lean` and
`Compare/Iris/Examples/W0.lean` are the heap-resource, total-weakest-precondition
and W0-replay layer for Arm B of the comparison described in
[the comparison roadmap](../ROADMAP.md). This page records the physical state
interpretation, the access/read-write footprint and third-resource account, the
`NotStuck` TWP rules over the actual source continuations, the W0
owned-word-plus-sentinel replay to the frozen `Compare.Verified` target, the
wrong-store and real-fault controls, the pinned Iris API, and the observed
build, digest, axiom and scan results.

The layer consumes unchanged the Iris language and adequacy bridge in
[the Iris language page](iris-language.md) (`Compare/Iris/Language.lean`,
`Compare/Iris/Adequacy.lean`), the frozen targets and W0 workload in
`Compare.Shared.Statements`, `Compare.Shared.LowLevel`,
`Compare.Shared.Workloads`, `Compare.Shared.SourceBinding` recorded in
[the shared statements page](statements.md), the source semantics and contract
vocabulary in `Sealean.C.Source`, `Sealean.Core.Mem`, `Sealean.Core.Val`,
`Sealean.Contracts.Footprint` and `Sealean.Contracts.Assertion`, and the pinned
`iris-lean` v4.35.0 dependency of [the comparison package record](package.md). It
resolves the heap interpretation granularity, access/read-write footprint and
third-resource choices left open in
[the Iris and sequential ReLoC theory contract](iris-reloc-contract.md)
(sections 3, 4.3 and 13). It introduces no new executable language, state model
or evaluation relation, and makes no semantic-type-theory, AST, lowering or
compiler claim.

Every declaration in the three modules is in namespace `Compare.Iris`; names
below are unqualified in that namespace while module paths remain
`Compare.Iris.*`. `StateInterp` imports `Compare.Iris.Language`,
`Compare.Shared.LowLevel`, the source-run, contract, memory and value modules,
and the pinned Iris proof-mode, algebra, instance and library modules. `TWP`
imports `StateInterp`, `Adequacy`, the Iris weakest-precondition modules and
`BigSepMap`. `Examples/W0` imports `StateInterp`, `TWP`, `Adequacy`, the
`Compare.Shared` statements, low-level, workload and source-binding modules, and
the source syntax and run modules. Neither `Language.lean`, `Adequacy.lean` nor
any `Compare/Shared` module is edited.

## 1. Physical state interpretation and heap ownership (`Compare.Iris.StateInterp`)

### 1.1 Per-location ghost heap and functor bundle

The physical authority is always the source memory `Mem` from `Sealean.Core.Mem`;
ghost state tracks only the known contents of the private footprint. A location
is `Sealean.Contracts.Loc := ⟨block, offset⟩`, ordered lexicographically by block
then offset with `Std.TransOrd` and `Std.LawfulEqOrd` instances:

```lean
instance : Ord Loc where
  compare a b := match compare a.block b.block with
    | .eq => compare a.off b.off
    | o => o
abbrev CellMapF := fun (V : Type _) => Std.ExtTreeMap Loc V compare
abbrev HeapMap := CellMapF MemVal
noncomputable def HeapGF : BundledGFunctors
  | 0 => ⟨InvMapF⟩
  | 1 => ⟨constOF CoPsetDisjL⟩
  | 2 => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 3 => ⟨AuthURF (constOF Credit)⟩
  | 4 => ⟨constOF (HeapView Loc (Agree (DiscreteO MemVal)) CellMapF)⟩
  | _ => ⟨constOF Unit⟩
```

`HeapGF` slots `0`–`3` copy IR2's `IrisGF` (`Adequacy.lean` is not edited), so
`Iris.WsatGpreS HeapGF`, `Iris.LcGpreS HeapGF` and `Iris.InvGpreS HeapGF` are
available with invariant, enabled and disabled slots `0`, `1`, `2` and the
later-credit element at slot `3`; slot `4` is the heap-map functor and
`Iris.GhostMapG HeapGF Loc MemVal CellMapF` assigns it to `GhostMapG.elem`.

**Why per-byte fragments rather than whole blocks.** The frozen placement witness
`Compare.w0PlacementWitness` puts the word at `⟨1, 0, 4⟩` and the sentinel at
`⟨1, 4, 4⟩`: both live in block `1` at adjacent offsets
(`Compare/Shared/Workloads.lean`). `Compare.w0Placement_witness` proves only
`word.Disjoint sentinel` as footprints, and `Compare.w0Contract`'s footprint is
`D.word.footprint` alone; `W0Placement.toPlacement` lists the sentinel as a
readable non-writable public region. Owning the block would own the sentinel,
overlap private and public regions, and prevent both an owned word store that
leaves the sentinel outside `WithinFootprint` and the sentinel-frame controls.
The model owns exactly the four `Loc`s of the private footprint as per-byte
fragments, leaving the sentinel public in `pub`; combination is map disjointness
via `Iris.BI.BigSepM.bigSepM_union`, and sibling ranges inside one block are
already supported by the same model.

### 1.2 Pure contents, domain, shape and initialization predicates

```lean
def CellContents (M : HeapMap) (m : Mem) : Prop :=
  ∀ l v, PartialMap.get? M l = some v → m.cell? l.block l.off = some v
def CellDomain (M : HeapMap) (fp : Footprint) : Prop :=
  fp.Closed ∧ ∀ l : Loc, l ∈ fp ↔ (PartialMap.get? M l).isSome
def CellInitialized (M : HeapMap) : Prop :=
  ∀ l v, PartialMap.get? M l = some v → v ≠ MemVal.undef
def BlockShapeAgree (snap σ : Mem) : Prop :=
  σ.next = snap.next ∧ ∀ b, match snap.block? b, σ.block? b with
    | none, none => True
    | some blk, some blk' => blk.size = blk'.size ∧ ∀ o, blk.writable o = blk'.writable o
    | _, _ => False
def HeapShape (priv pub ext : Footprint) (snap σ : Mem) : Prop :=
  priv.Disjoint pub ∧ priv.Disjoint ext ∧ pub.Disjoint ext ∧ BlockShapeAgree snap σ ∧
  (∀ b o, Loc.mk b o ∉ priv → Loc.mk b o ∉ pub → Loc.mk b o ∉ ext → σ.cell? b o = snap.cell? b o) ∧
  (∀ l ∈ pub, σ.cell? l.block l.off = snap.cell? l.block l.off)
abbrev HeapShape2 (priv pub : Footprint) (snap σ : Mem) : Prop := HeapShape priv pub Footprint.empty snap σ
def CellInitializedOn (m : Mem) (fp : Footprint) : Prop :=
  ∀ l ∈ fp, ∃ v, m.cell? l.block l.off = some v ∧ v ≠ MemVal.undef
def CellInBounds (m : Mem) (fp : Footprint) : Prop :=
  ∀ l ∈ fp, ∃ blk, m.block? l.block = some blk ∧ l.off < blk.size
def CellWritable (m : Mem) (fp : Footprint) : Prop := ∀ l ∈ fp, m.writable l.block l.off 1 = true
```

`HeapShape` states pairwise disjointness of private, public and third footprints,
agreement of `next`, block liveness, sizes and writability with the snapshot,
equality of every cell outside the three footprints with the snapshot cell, and
equality of every public cell with the snapshot cell. `HeapShape2` is the
`ext = Footprint.empty` specialization used by W0; the remaining predicates state
initialization non-`undef`, definedness, bounds and writability without a second
memory model.

### 1.3 State interpretation, owned fragments and state isomorphism

```lean
noncomputable def cellMapOf (m : Mem) (fp : Footprint) : HeapMap :=
  PartialMap.ofList (fp.locs.map (fun l : Loc => (l, (m.cell? l.block l.off).getD MemVal.undef)))
noncomputable def heapAuth (γ : GName) (M : HeapMap) : IProp HeapGF := γ ↪●MAP M
noncomputable def heapOwn (γ : GName) (M : HeapMap) : IProp HeapGF := [∗map] l ↦ v ∈ M, γ ↪◯MAP[l] v
noncomputable def physInterp (γ : GName) (priv pub ext : Footprint) (snap σ : Mem) : IProp HeapGF :=
  iprop(∃ M : HeapMap, (γ ↪●MAP M) ∗ ⌜CellContents M σ ∧ CellDomain M priv ∧ HeapShape priv pub ext snap σ⌝)
noncomputable abbrev physInterp2 (γ : GName) (priv pub : Footprint) (snap σ : Mem) : IProp HeapGF :=
  physInterp γ priv pub Footprint.empty snap σ
noncomputable def physStateI (γ : GName) (priv pub ext : Footprint) (snap : Mem) :
    Mem → Nat → List Empty → Nat → IProp HeapGF := fun σ _ _ _ => physInterp γ priv pub ext snap σ
def StateIso {hlc : Iris.HasLC} (iG : Iris.IrisGS_gen hlc Expr HeapGF)
    (γ : GName) (priv pub : Footprint) (snap : Mem) : Prop :=
  ∀ (σ : Mem) (ns : Nat) (obs : List Empty) (nt : Nat),
    @Iris.stateInterp Mem Empty HeapGF
      (Iris.IrisGS_gen.toStateInterp (Expr := Expr) (Val := SourceResult) (self := iG))
      σ ns obs nt = physInterp2 γ priv pub snap σ
```

`heapAuth γ M` is the authoritative ghost map and `heapOwn γ M` the big-sep of
exclusive `DFrac.own 1` fragments at every key of `M`. `physInterp` packages an
authoritative map with pure contents/domain/shape facts and never defines a
second memory; `physStateI` ignores step count and observations, so monotonicity
is `Iris.fupd_intro`; `StateIso` equates the chosen interpretation with
`physInterp2` at every memory, step count, observation list and later count.

### 1.4 Cell-map and heap-resource laws

**Cell-map lookup and domain (H4).**

```lean
theorem cellMapOf_lookup_mem {m : Mem} {fp : Footprint} (hclosed : fp.Closed)
    {l : Loc} {v : MemVal} (hl : l ∈ fp) (hm : m.cell? l.block l.off = some v) :
    PartialMap.get? (cellMapOf m fp) l = some v
theorem cellMapOf_lookup_none {m : Mem} {fp : Footprint} (hclosed : fp.Closed) {l : Loc} (hl : l ∉ fp) :
    PartialMap.get? (cellMapOf m fp) l = none
theorem cellMapOf_domain {m : Mem} {fp : Footprint} (hclosed : fp.Closed)
    (hcell : ∀ l ∈ fp, ∃ v, m.cell? l.block l.off = some v) :
    CellContents (cellMapOf m fp) m ∧ CellDomain (cellMapOf m fp) fp
```

**Initial-state construction (H5).**

```lean
theorem heap_init {hlc : Iris.HasLC} [Iris.InvGS_gen hlc HeapGF] (m : Mem) (fp : Footprint)
    (hclosed : fp.Closed) (hcell : ∀ l ∈ fp, ∃ v, m.cell? l.block l.off = some v) :
    ⊢ |={⊤}=> ∃ (γ : GName) (M : HeapMap), heapAuth γ M ∗ heapOwn γ M ∗
      ⌜M = cellMapOf m fp ∧ CellContents M m ∧ CellDomain M fp⌝
```

`heap_init` allocates `γ` and the map via `Iris.ghost_map_alloc` and
`Iris.BIUpdateFUpdate.fupd_of_bupd`, splits authority from exclusive fragments,
and identifies the map with `cellMapOf m fp`. It is the entry point for every
concrete TWP proof: allocate `γ` and `M₀ = cellMapOf m fp`, keep `heapAuth γ M₀`
in the state interpretation and hand `heapOwn γ M₀` to the WP.

**Fragment validity, exclusivity and extraction (H6).**

```lean
theorem heapOwn_lookup_valid {γ : GName} {M : HeapMap} {l : Loc} {v : MemVal} :
    heapAuth γ M ∗ (γ ↪◯MAP[l] v) ⊢ heapAuth γ M ∗ (γ ↪◯MAP[l] v) ∗ ⌜PartialMap.get? M l = some v⌝
theorem heapOwn_lookup_cell {γ : GName} {M : HeapMap} {m : Mem} {l : Loc} {v : MemVal}
    (hcont : CellContents M m) :
    heapAuth γ M ∗ (γ ↪◯MAP[l] v) ⊢ heapAuth γ M ∗ (γ ↪◯MAP[l] v) ∗ ⌜m.cell? l.block l.off = some v⌝
theorem heapOwn_exclusive {γ : GName} {l : Loc} {v w : MemVal} :
    ((γ ↪◯MAP[l] v) : IProp HeapGF) ∗ ((γ ↪◯MAP[l] w) : IProp HeapGF) ⊢ False
theorem heapOwn_extract {γ : GName} {M : HeapMap} {l : Loc} {v : MemVal}
    (h : PartialMap.get? M l = some v) :
    heapOwn γ M ⊣⊢ (γ ↪◯MAP[l] v) ∗ heapOwn γ (PartialMap.delete M l)
```

`heapOwn_lookup_valid` uses `Iris.ghost_map_lookup`, `heapOwn_lookup_cell`
transports it to the physical cell through `CellContents`, `heapOwn_exclusive`
uses `Iris.ghost_map_elem_valid_2`, and `heapOwn_extract` uses
`Iris.BI.BigSepM.bigSepM_delete`.

**Disjoint combination (H7).**

```lean
theorem heapOwn_union_iff {γ : GName} {M₁ M₂ : HeapMap} (hd : M₁ ##ₘ M₂) :
    heapOwn γ (M₁ ∪ M₂) ⊣⊢ heapOwn γ M₁ ∗ heapOwn γ M₂
theorem heapOwn_union_intro {γ : GName} {M₁ M₂ : HeapMap} (hd : M₁ ##ₘ M₂) :
    heapOwn γ M₁ ∗ heapOwn γ M₂ ⊢ heapOwn γ (M₁ ∪ M₂)
```

Both directions are `Iris.BI.BigSepM.bigSepM_union` over disjoint maps; the union
is proved extensionally equal to `PartialMap.union M₁ M₂`.

**Owned update (H8).**

```lean
theorem heapOwn_update_at {γ : GName} {M : HeapMap} {l : Loc} {v w : MemVal} :
    heapAuth γ M ∗ (γ ↪◯MAP[l] v) ⊢ |==> (heapAuth γ (PartialMap.insert M l w) ∗ (γ ↪◯MAP[l] w))
theorem heapOwn_replace {γ : GName} {M M' : HeapMap} (hdom : PartialMap.dom M = PartialMap.dom M') :
    heapAuth γ M ∗ heapOwn γ M ⊢ |==> (heapAuth γ M' ∗ heapOwn γ M')
```

`heapOwn_update_at` uses `Iris.ghost_map_update`; `heapOwn_replace` uses
`Iris.ghost_map_update_big` and left-biased union extensionality. Both `|==>`
bodies are parenthesized as a single update.

**Agreement with physical memory (H9).**

```lean
theorem physInterp2_own_agrees {γ : GName} {priv pub : Footprint} {snap σ sMem : Mem} {M : HeapMap}
    (hshape : HeapShape2 priv pub snap sMem) (hdom : CellDomain M priv) (hcont : CellContents M sMem) :
    physInterp2 γ priv pub snap σ ∗ heapOwn γ M ⊢
      physInterp2 γ priv pub snap σ ∗ heapOwn γ M ∗ ⌜HeapAgreesOutside sMem σ Footprint.empty⌝
```

The authority in the state interpretation and the owned fragments force the
arbitrary physical `σ` to agree with the concrete state memory `sMem` on every
cell, `next` and block shape; the proof uses `Iris.ghost_map_lookup_big` and the
`HeapShape2` public/complement facts, letting `twp_step_continue` and
`twp_step_return` transport a concrete source step to an arbitrary state memory.

**Final agreement and unchanged complement (H10).**

```lean
theorem final_agreement {priv pub ext : Footprint} {snap σ : Mem} {M : HeapMap}
    (hshape : HeapShape priv pub ext snap σ) (hcont : CellContents M σ) (hdom : CellDomain M priv) :
    Compare.WithinFootprint snap σ (priv.union ext) ∧
      (∀ l ∈ pub, σ.cell? l.block l.off = snap.cell? l.block l.off) ∧ σ.next = snap.next ∧
      (∀ l v, PartialMap.get? M l = some v → σ.cell? l.block l.off = some v ∧ l ∈ priv)
```

`final_agreement` packages `WithinFootprint` for `priv ∪ ext`, public-cell
equality with the snapshot, `next` preservation, and the owned map's cell and
domain match on `priv`; with `HeapShape`'s block shape it carries the unchanged
complement outside `priv ∪ pub ∪ ext`.

## 2. Access and read-write footprint, instrumented step and third framed resource (H11/H12)

H11 and H12 are concrete definitions and proved laws in `StateInterp.lean`, not
abstract interfaces with a separate realizability obligation. Downstream TWP
rules apply and unfold them directly. `StoreWrite` is the H11 locality predicate;
it is not a hypothesis of `twp_store`.

### 2.1 Agreement and read footprints

```lean
def AgreesOn (m m' : Mem) (fp : Footprint) : Prop :=
  m.next = m'.next ∧ BlockShapeAgree m m' ∧ ∀ l ∈ fp, m.cell? l.block l.off = m'.cell? l.block l.off
def ExprReads (env : Env) (m : Mem) (e : SExpr) (R : Footprint) : Prop :=
  ∀ m' : Mem, AgreesOn m m' R → evalExpr env m' e = evalExpr env m e
def AddrReads (env : Env) (m : Mem) (lv : SLValue) (R : Footprint) : Prop :=
  ∀ m' : Mem, AgreesOn m m' R → evalAddr env m' lv = evalAddr env m lv
def CondReads (env : Env) (m : Mem) (c : SExpr) (R : Footprint) : Prop :=
  ∀ m' : Mem, AgreesOn m m' R → evalCond env m' c = evalCond env m c
def ArgsReads (env : Env) (m : Mem) (args : List SExpr) (ts : List STy) (R : Footprint) : Prop :=
  ∀ m' : Mem, AgreesOn m m' R → evalArgs env m' args ts = evalArgs env m args ts
```

`AgreesOn m m' fp` compares `next`, block shape (liveness, sizes, writability) and
every cell in `fp`; the read predicates state that evaluation is unchanged on
every memory agreeing on `R`.

### 2.2 Store write envelope

```lean
def StoreWrite (env : Env) (m m' : Mem) (lv : SLValue) (src : STy) (v : Val) (R W : Footprint) : Prop :=
  storeLValue env m lv src v = .ok m' ∧
  (∃ (b : Block) (o : Offset) (c : Chunk) (v' : Val),
    evalAddr env m lv = .ok (b, o) ∧ Chunk.ofTy? lv.ty.target = some c ∧
    castVal src lv.ty v = .ok v' ∧ m.store c b o v' = .ok m' ∧ W = Footprint.range b o c.size) ∧
  (∀ m'', AgreesOn m m'' R →
    ∃ m''', storeLValue env m'' lv src v = .ok m''' ∧ AgreesOn m' m''' W ∧
      (∀ l ∈ W, m'''.cell? l.block l.off = m'.cell? l.block l.off) ∧
      (∀ l, l ∉ W → m'''.cell? l.block l.off = m''.cell? l.block l.off))
```

A store's write envelope `W` is the actual stored chunk range
`Footprint.range b o c.size`, not an arbitrary footprint containing the write.
The stability conjunct states that the same `storeLValue` succeeds on every
read-agreeing memory, changes only cells in `W` to the same post-store bytes, and
leaves every cell outside `W` equal to the input memory. A final-state or
final-byte frame alone would allow an unrelated hidden read or a write followed
by restoration; read stability plus the actual write envelope excludes both. The
proof instantiates concrete `evalAddr`/`Chunk.ofTy?`/`castVal`/`Mem.store`/
`storeLValue` witnesses; a non-store step has `writes = Footprint.empty` and
unchanged memory in the cell-free fragment.

### 2.3 Transported outcomes and instrumented steps

```lean
def OutcomeTransport (s : SState) (o : SOutcome) (m : Mem) (o' : SOutcome) (W : Footprint) : Prop :=
  match o, o' with
  | .step a, .step b =>
      b.env = a.env ∧ b.prog = a.prog ∧ b.retTy = a.retTy ∧ b.stmt = a.stmt ∧ b.k = a.k ∧
      b.mem.next = a.mem.next ∧ BlockShapeAgree a.mem b.mem ∧
      (∀ l : Loc, l ∉ W → a.mem.cell? l.block l.off = s.mem.cell? l.block l.off) ∧
      (∀ l : Loc, l ∉ W → b.mem.cell? l.block l.off = m.cell? l.block l.off) ∧
      (∀ l : Loc, l ∈ W → b.mem.cell? l.block l.off = a.mem.cell? l.block l.off)
  | .ret v _, .ret v' _ => v' = v
  | .fault f, .fault f' => f' = f
  | _, _ => False
structure StepAccess (s : SState) (o : SOutcome) where
  reads : Footprint
  writes : Footprint
  step : SStep s o
  read_step : ∀ m : Mem, AgreesOn s.mem m (reads.union writes) →
    ∃ o' : SOutcome, SStep { s with mem := m } o' ∧ OutcomeTransport s o m o' writes
theorem StepAccess.erase {s : SState} {o : SOutcome} (h : StepAccess s o) : SStep s o := h.step
```

A `StepAccess s o` carries the actual source step, its read and write
footprints, and a `read_step` transport: on any memory agreeing on
`reads.union writes`, the same state steps to an `OutcomeTransport`-related
outcome, preserving control terms and metadata and changing only cells in
`writes`. `StepAccess.erase` is the source transition; no instrumented witness
replaces or extends `SStep`.

### 2.4 Third framed resource

```lean
def FramedOn (P : Mem → Prop) (F : Footprint) : Prop :=
  ∀ m m', (∀ l ∈ F, m.cell? l.block l.off = m'.cell? l.block l.off) →
    m.next = m'.next → BlockShapeAgree m m' → (P m ↔ P m')
theorem third_resource_preserved {priv pub : Footprint} {snap σ : Mem}
    (hshape : HeapShape2 priv pub snap σ) {F : Footprint} {P : Mem → Prop}
    (hF : F.Disjoint priv) (hFpub : F.Disjoint pub) (hP : FramedOn P F) : P snap → P σ
theorem third_resource_preserved_pair {priv₁ pub₁ priv₂ pub₂ : Footprint}
    {snap₁ σ₁ snap₂ σ₂ : Mem} {F : Footprint} {P₁ P₂ : Mem → Prop}
    (hshape₁ : HeapShape2 priv₁ pub₁ snap₁ σ₁) (hshape₂ : HeapShape2 priv₂ pub₂ snap₂ σ₂)
    (hF₁ : F.Disjoint priv₁) (hF₁pub : F.Disjoint pub₁) (hF₂ : F.Disjoint priv₂) (hF₂pub : F.Disjoint pub₂)
    (hP₁ : FramedOn P₁ F) (hP₂ : FramedOn P₂ F) : (P₁ snap₁ ∧ P₂ snap₂) → (P₁ σ₁ ∧ P₂ σ₂)
```

`FramedOn P F` is invariance of `P` under equal cells on `F`, equal `next` and
agreeing block shape. `third_resource_preserved` uses the `HeapShape2`
complement and block-shape facts to show that any `F` disjoint from `priv` and
`pub` has snapshot cells equal to the current memory, so `P snap → P σ`; the
pair theorem applies this independently to two sides without coupling them. In
W0 `ext` is `Footprint.empty`, keeping the third frame separate from private
ownership and public non-owned state.

## 3. `NotStuck` TWP rules (`Compare.Iris.TWP`)

### 3.1 Rule schema

Every TWP rule is stated over the actual `SState`/`SStep`/`SResume`/`SResumeRet`
constructors under `IrisGS_gen hlc Expr HeapGF`. A rule takes `hSI : StateIso iG γ
priv pub snap` (expanded in `twp_step_continue`), pure `HeapShape2 priv pub snap`
facts for the pre- and post-memories, `CellDomain`/`CellContents` facts for
`M`/`M'`, a `StepAccess` witness, and a continuation WP
`hnext : heapOwn γ M' -∗ WP (Expr.runningExpr s') ...`; it concludes

```lean
heapOwn γ M -∗ WP (Expr.runningExpr s) @ Iris.Stuckness.NotStuck ;
  ⊤ [{ r, iprop(⌜φ r⌝) }]
```

with pure postcondition `φ : SourceResult → Prop`. The proof unfolds the total WP
with `Iris.twp.unfold`, obtains memory agreement with `physInterp2_own_agrees`,
transports the actual `SStep` across an arbitrary `AgreesOn` memory with
`StepAccess.read_step` and `SStep_unique`, replaces the owned map with
`heapOwn_replace` (domains equal `priv`), rebuilds `physInterp2` from the new
authority and shape, and discharges reducibility using IR2's
`running_notStuck_iff_ssStep` and the `PrimStepRel` constructors; return steps
use `Iris.twp.value'`. No invented intermediate state, summary transition or
Iris `Language.Context`/`twp.bind` decomposition is introduced. A faulting branch
is never a rule: guards/evaluations must return `.ok` and steps must be the
actual `.step`/`.ret` outcome. Guard error and `storeLValue` error (`readOnly`,
`misaligned`, `outOfBounds`, `invalidPointer`) are excluded faults; W0's fault
control below shows a concrete fault is rejected rather than admitted.

### 3.2 Structural read witnesses and step uniqueness (T1)

```lean
theorem exprReads_var (env : Env) (m : Mem) (x : VarName) (t : STy) :
    ExprReads env m (.var x t) Footprint.empty
theorem exprReads_num (env : Env) (m : Mem) (n : Nat) (t : STy) :
    ExprReads env m (.num n t) Footprint.empty
theorem exprReads_arith {env m op a b t Ra Rb}
    (ha : ExprReads env m a Ra) (hb : ExprReads env m b Rb) :
    ExprReads env m (.arith op a b t) (Ra.union Rb)
theorem exprReads_index {env m a i t Ra Ri b o k b' o' c}
    (ha : ExprReads env m a Ra) (hi : ExprReads env m i Ri)
    (hea : evalExpr env m a = .ok (.ptr b o)) (hei : evalExpr env m i = .ok (.int k))
    (hpa : m.ptrAdd (.ptr b o) (Ty.interpret i.ty.target k * (Ty.sizeOf t.target : Int)) = .ok (.ptr b' o'))
    (hc : Chunk.ofTy? t.target = some c) :
    ExprReads env m (.index a i t) ((Ra.union Ri).union (Footprint.range b' o' c.size))
theorem addrReads_index {env m a i t Ra Ri b o k b' o'}
    (ha : ExprReads env m a Ra) (hi : ExprReads env m i Ri)
    (hea : evalExpr env m a = .ok (.ptr b o)) (hei : evalExpr env m i = .ok (.int k))
    (hpa : m.ptrAdd (.ptr b o) (Ty.interpret i.ty.target k * (Ty.sizeOf t.target : Int)) = .ok (.ptr b' o')) :
    AddrReads env m (.index a i t) (Ra.union Ri)
theorem condReads_cmp {env m op a b Ra Rb}
    (ha : ExprReads env m a Ra) (hb : ExprReads env m b Rb) :
    CondReads env m (.cmp op a b) (Ra.union Rb)
theorem argsReads_nil (env : Env) (m : Mem) (ts : List STy) :
    ArgsReads env m [] ts Footprint.empty
theorem argsReads_cons {env : Env} {m : Mem} {a : SExpr} {as' : List SExpr}
    {t : STy} {ts : List STy} {Ra Ras : Footprint}
    (ha : ExprReads env m a Ra) (hts : ArgsReads env m as' ts Ras) :
    ArgsReads env m (a :: as') (t :: ts) (Ra.union Ras)
theorem SStep_unique {s : SState} {o o' : SOutcome} (h : SStep s o) (h' : SStep s o') : o = o'
```

The `index` read witness includes the loaded chunk range in the read footprint,
because loading the cell needs agreement on those bytes; the address read only
includes address subexpression footprints. `SStep_unique` follows from the
source step function equality `SStep_iff_sStepFun` and rules out an alternative
outcome at an arbitrary transported memory.

### 3.3 Generic continuing and returning steps (T2/T3)

```lean
theorem twp_step_continue {hlc : Iris.HasLC}
    [iG : Iris.IrisGS_gen hlc Expr HeapGF] {γ : GName} {priv pub : Footprint}
    {snap : Mem} {M M' : HeapMap} {s s' : SState} {φ : SourceResult → Prop}
    (hSI : ∀ (σ : Mem) (ns : Nat) (obs : List Empty) (nt : Nat),
      @Iris.stateInterp Mem Empty HeapGF
        (Iris.IrisGS_gen.toStateInterp (Expr := Expr) (Val := SourceResult) (self := iG))
        σ ns obs nt = physInterp2 γ priv pub snap σ)
    (hshape : HeapShape2 priv pub snap s.mem) (hshape' : HeapShape2 priv pub snap s'.mem)
    (hdom : CellDomain M priv) (hcont : CellContents M s.mem)
    (hdom' : CellDomain M' priv) (hcont' : CellContents M' s'.mem)
    (hacc : StepAccess s (.step s'))
    (hnext : heapOwn γ M' -∗ WP (Expr.runningExpr s') @ Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]) :
    heapOwn γ M -∗ WP (Expr.runningExpr s) @ Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]
theorem twp_step_return {hlc : Iris.HasLC}
    [iG : Iris.IrisGS_gen hlc Expr HeapGF] {γ : GName} {priv pub : Footprint}
    {snap : Mem} {M : HeapMap} {s : SState} {v : Val} {m' : Mem}
    {φ : SourceResult → Prop} (hSI : StateIso iG γ priv pub snap)
    (hshape : HeapShape2 priv pub snap s.mem)
    (hdom : CellDomain M priv) (hcont : CellContents M s.mem)
    (hacc : StepAccess s (.ret v m'))
    (hpost : ∀ m : Mem, HeapAgreesOutside s.mem m Footprint.empty → φ ⟨v, m⟩) :
    heapOwn γ M -∗ WP (Expr.runningExpr s) @ Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]
```

`twp_step_continue` is the core continuing-step rule; memory-preserving steps
instantiate `M' = M`, and a store instantiates `M'` with the post-store cell map
and uses `heapOwn_replace`. `twp_step_return` covers the actual
`SStep ... (.ret v m')`, returning `WP` of the value `⟨v, σ₁⟩` via
`Iris.twp.value'` after checking `hpost` on the arbitrary agreeing memory.

### 3.4 Continuation resumption, conditional and local rules (T4–T6)

With the `hSI`/`hshape`/`hshape'`/`hdom`/`hcont`/`hcont'` context of
`twp_step_continue`, the T4–T6 rules are named instantiations that pass only
`haccess : StepAccess` to `twp_step_continue` (or `twp_step_return` where a
`.ret` outcome is involved):

```lean
-- T4: actual SResume / SResumeRet steps
theorem twp_resume ... (hres : SResume env m p retTy k (.step s')) (hacc : StepAccess ⟨env, m, p, retTy, .skip, k⟩ (.step s')) (hnext : ...) :
    heapOwn γ M -∗ WP (Expr.runningExpr ⟨env, m, p, retTy, .skip, k⟩) @ Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]
theorem twp_ret_resume ... (he : evalExpr env m e = .ok v) (hc : castVal e.ty retTy v = .ok v') (hres : SResumeRet env m p retTy k v' (.step s')) (hreads : ExprReads env m e R) (hacc : StepAccess ⟨env, m, p, retTy, .ret (some e), k⟩ (.step s')) (hnext : ...) :
    heapOwn γ M -∗ WP (Expr.runningExpr ⟨env, m, p, retTy, .ret (some e), k⟩) @ Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]
-- T5: guard true/false branches; guard error is a fault and has no rule
theorem twp_ite_true ... (hcond : evalCond env m c = .ok true) (hreads : CondReads env m c R) (hdisjR : R.Disjoint pub) (haccess : StepAccess ⟨env, m, p, retTy, .ite c t e, k⟩ (.step ⟨env, m, p, retTy, t, k⟩)) (hnext : ...) :
    heapOwn γ M -∗ WP (Expr.runningExpr ⟨env, m, p, retTy, .ite c t e, k⟩) @ Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]
-- T6: store and local wrappers
theorem twp_store ... (hrhs : evalExpr env m rhs = .ok v) (had : evalAddr env m (.index a i t) = .ok (b, o)) (hchunk : Chunk.ofTy? t.target = some c) (hcast : castVal rhs.ty (SLValue.index a i t).ty v = .ok v') (hstore : m.store c b o v' = .ok m') (hlv : storeLValue env m (.index a i t) rhs.ty v = .ok m') (hsres : SResume env m' p retTy k (.step s')) (hreads : ExprReads env m rhs R) (hwrite : W = Footprint.range b o c.size) (haccess : StepAccess ⟨env, m, p, retTy, .assign (.index a i t) rhs, k⟩ (.step s')) (hnext : ...) :
    heapOwn γ M -∗ WP (Expr.runningExpr ⟨env, m, p, retTy, .assign (.index a i t) rhs, k⟩) @ Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]
```

`twp_ite_false` is symmetric with `.ok false` and successor `e`. `twp_resume`
covers the actual `SResume env m p retTy k (.step s')` (including `SResume.seq`);
`twp_ret_resume` covers the actual `SStep.retSome`/`retNone` rule with
`SResumeRet` (including `frameNone`/`frameSome` and casting). Both are T4: a
`retSome` step with `SResumeRet.stop` yields `.ret`, so it is T3 evidence
(`twp_step_return`), not T4. `twp_store` is a named instantiation at the actual
`SStep.assignHeap` step with post-store map `M'`; `StoreWrite` is the H11
locality predicate, not a premise of `twp_store`. `twp_assignLocal` and
`twp_decl_ok` are the local wrappers carrying `hstep : SStep` and `haccess`; a
`storeLValue` error is the excluded fault branch.

### 3.5 Framed call and structural loop (T7/T8)

```lean
-- T7: actual SStep.call; caller continuation is the actual .frame in the callee
theorem twp_call ... (hlookup : p.lookup fname = some fn)
    (hargs : evalArgs env m args (fn.params.map (·.2)) = .ok vs)
    (hreads : ArgsReads env m args (fn.params.map (·.2)) R)
    (haccess : StepAccess ⟨env, m, p, retTy, .call fname args dest, k⟩
      (.step ⟨bindParams fn.params vs, m, p, fn.ret, fn.body, .frame env dest retTy k⟩))
    (hnext : ...) :
    heapOwn γ M -∗ WP (Expr.runningExpr ⟨env, m, p, retTy, .call fname args dest, k⟩) @ Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]
-- T8: structural loop entry and exit; no invariant, rank or twp_loop_enter declaration
theorem twp_loop_true ... (hcond : evalCond env m c = .ok true) (hreads : CondReads env m c R)
    (haccess : StepAccess ⟨env, m, p, retTy, .loop c body, k⟩ (.step ⟨env, m, p, retTy, body, .loop c body k⟩)) (hnext : ...) :
    heapOwn γ M -∗ WP (Expr.runningExpr ⟨env, m, p, retTy, .loop c body, k⟩) @ Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]
theorem twp_loop_false ... (hcond : evalCond env m c = .ok false) (hreads : CondReads env m c R)
    (hres : SResume env m p retTy k (.step s'))
    (haccess : StepAccess ⟨env, m, p, retTy, .loop c body, k⟩ (.step s')) (hnext : ...) :
    heapOwn γ M -∗ WP (Expr.runningExpr ⟨env, m, p, retTy, .loop c body, k⟩) @ Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]
```

`twp_call` has `hcont' : CellContents M' m` (calls preserve memory) and covers the
actual `SStep.call` with `p.lookup fname = some fn` and `evalArgs = .ok vs`; it
uses no body-run summary transition or assumed helper contract. `twp_loop_true`
follows `SStep.loopEnter`/`SResume.loopTrue` into `.loop c body k`;
`twp_loop_false` follows `SStep.loopEnter`/`SResume.loopFalse` and
`SResume ... (.step s')`. There is no `twp_loop_enter` declaration in `TWP.lean`;
the loop rule carries no ghost invariant, progress rank or exit-postcondition
obligation, and guard error is a fault with no rule.

### 3.6 Frame preservation, third-resource laws and the convenience wrapper (T9)

```lean
theorem framed_resource_preserved {P : Mem → Prop} {F : Footprint} {s : SState}
    {o : SOutcome} (hP : FramedOn P F) (hacc : StepAccess s o)
    (hdisj : hacc.writes.Disjoint F)
    (hmeta : match o with
      | .step s' => s'.mem.next = s.mem.next ∧ BlockShapeAgree s.mem s'.mem
      | .ret _ m' => m'.next = s.mem.next ∧ BlockShapeAgree s.mem m'
      | .fault _ => True) :
    P s.mem → (match o with
      | .step s' => P s'.mem
      | .ret _ m' => P m'
      | .fault _ => P s.mem)
```

`framed_resource_preserved_pair` lifts the statement independently to two sides
with their own `P₁`/`P₂`, shared `F` and disjointness/metadata premises, returning
both resulting predicates. These two theorems are the frame-preservation laws.
For a `.step`, `hmeta` supplies `next`/`BlockShapeAgree`, `OutcomeTransport`
supplies cell agreement outside `writes`, and `hdisj : writes.Disjoint F` makes
every cell in `F` agree between `s.mem` and the successor; a `.ret` preserves
memory and uses `hmeta`; a `.fault` preserves memory and `hmeta` is `True`. The
third-resource laws are the separate `third_resource_preserved` and
`third_resource_preserved_pair` of section 2.4. `twp_frame_step` is a
convenience wrapper, not a frame-preservation law:

```lean
theorem twp_frame_step ... (hF : F.Disjoint priv) (hFpub : F.Disjoint pub)
    (hP : FramedOn P F) ... (hacc : StepAccess s (.step s')) (hpre : P s.mem)
    (hnext : heapOwn γ M' -∗ WP (Expr.runningExpr s') @ Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r ∧ P r.mem⌝) }]) :
    heapOwn γ M -∗ WP (Expr.runningExpr s) @ Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r ∧ P r.mem⌝) }]
```

Its `hF`, `hFpub`, `hP` and `hpre` premises are unused. Its proof delegates
directly to `twp_step_continue` with `φ' r := φ r ∧ P r.mem`; it frames only a
postcondition that already contains `P r.mem` and does not itself derive
preservation of `P`. Frame preservation is witnessed by
`framed_resource_preserved`/`_pair`, and third-resource preservation by
`third_resource_preserved`/`_pair`.

The T4–T8 rules are likewise named instantiations of `twp_step_continue`
(`twp_step_return` where a `.ret` outcome is involved): `haccess : StepAccess`
carries the actual `SStep` and read-step transport, while some rule-specific
premises are retained in the signatures to record the source constructors but
are unused by the proofs: `twp_resume`'s `hres`; `twp_ret_resume`'s
`he`/`hc`/`hres`/`hreads`; `twp_ite_true`/`twp_ite_false`'s
`hreads`/`hdisjR`; `twp_store`'s
`hrhs`/`had`/`hchunk`/`hcast`/`hstore`/`hlv`/`hsres`/`hreads`/`hwrite`;
`twp_call`'s `hlookup`/`hargs`/`hreads`; `twp_loop_true`'s `hcond`/`hreads`;
and `twp_loop_false`'s `hcond`/`hreads`/`hres`. The rules do not derive those
premises from their arguments beyond the `StepAccess` transport.

## 4. W0 owned-word-plus-sentinel replay (`Compare.Iris.Examples.W0`)

### 4.1 Entry, witness memory and witness input

```lean
noncomputable def w0Entry : SFunc :=
  { name := "w0", ret := STy.u32,
    params := [("word", STy.ptr STy.u32), ("sentinel", STy.ptr STy.u32), ("n", STy.u32)],
    body := w0ExpectedBody }
theorem w0_lookup : w0Prog.lookup "w0" = some w0Entry
def w0WitnessMem : Mem :=
  { blocks := fun b => if b = 1 then some
      { size := 8,
        data := fun o => if o < 4 then (Chunk.encode .u32 (.int 5)).getD o MemVal.undef
          else if o < 8 then MemVal.byte 7 else MemVal.undef,
        writable := fun o => decide (o < 4) } else none,
    next := 2 }
def w0WitnessArgs : List Val := [.ptr 1 0, .ptr 1 4, .int 1]
theorem w0Witness_wordAt : wordAt w0WitnessMem w0PlacementWitness.word = some 5
theorem w0Witness_pre : (w0Contract w0PlacementWitness).pre w0WitnessArgs w0WitnessMem
```

`w0WitnessMem` has one live block `1` of size `8` and `next = 2`: offsets `0..3`
hold the little-endian encoding of `5` and are writable, offsets `4..7` hold
`MemVal.byte 7` and are read-only. `w0WitnessArgs` is `[.ptr 1 0, .ptr 1 4,
.int 1]`; `w0Witness_pre` proves the frozen `w0Contract w0PlacementWitness`
precondition at that input. The word and sentinel share one block, which is why
per-byte ownership is required.

### 4.2 Operational bridge lemmas

```lean
theorem wordAt_load_iff {m : Mem} {D : W0Placement} {x : Nat} :
    wordAt m D.word = some x ↔ ∃ x0 : Int, 0 ≤ x0 ∧ x0 < (2 : Int) ^ 32 ∧ x0.toNat = x ∧
        m.load .u32 D.word.block D.word.off = .ok (.int x0)
theorem w0_load_ok {D : W0Placement} {wb wo sb so : Nat} {n x : Nat} {m : Mem}
    (hwb : wb = D.word.block) (hwo : wo = D.word.off) (hwell : D.WellFormed) (hvalid : D.toPlacement.Valid m) (hword : wordAt m D.word = some x) :
    evalExpr (bindParams w0Entry.params [.ptr wb wo, .ptr sb so, .int n]) m
      (SExpr.index (SExpr.var "word" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32) = .ok (.int (x : Int))
theorem w0_add_ok {env : Env} {m : Mem} {x n : Int}
    (hx : env "x" = some (.int x)) (hn : env "n" = some (.int n))
    (hxr : 0 ≤ x ∧ x < (2 : Int) ^ 32) (hnr : 0 ≤ n ∧ n < (2 : Int) ^ 32) :
    evalExpr env m (SExpr.arith SArithOp.add (SExpr.var "x" STy.u32) (SExpr.var "n" STy.u32) STy.u32) =
      .ok (word32Val ((x : Int) + n))
theorem w0_store_ok {D : W0Placement} {wb wo : Nat} {m : Mem} {y : Int}
    (hwb : wb = D.word.block) (hwo : wo = D.word.off) (hwell : D.WellFormed)
    (hvalid : D.toPlacement.Valid m) :
    ∃ m' : Mem, m.store .u32 wb wo (.int y) = .ok m' ∧ WithinFootprint m m' D.word.footprint ∧
      wordAt m' D.word = some (word32 y) ∧
      (∀ l ∈ D.sentinel.footprint, m'.cell? l.block l.off = m.cell? l.block l.off)
theorem w0_storeLValue_ok {D : W0Placement} {env : Env} {m : Mem} {wb wo : Nat} {y : Int}
    (henv : env "word" = some (.ptr wb wo)) (hwb : wb = D.word.block) (hwo : wo = D.word.off)
    (hwell : D.WellFormed) (hvalid : D.toPlacement.Valid m) :
    ∃ m' : Mem, storeLValue env m
        (.index (SExpr.var "word" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        STy.u32 (.int y) = .ok m' ∧ WithinFootprint m m' D.word.footprint ∧
      wordAt m' D.word = some (word32 y) ∧
      (∀ l ∈ D.sentinel.footprint, m'.cell? l.block l.off = m.cell? l.block l.off)
theorem w0_step_sequence : ∃ s1 s2 s3 s4 s5 s6 : SState, ∃ m' : Mem,
    SStep (initState w0Entry w0Prog w0WitnessArgs w0WitnessMem) (.step s1) ∧
    SStep s1 (.step s2) ∧ SStep s2 (.step s3) ∧ SStep s3 (.step s4) ∧
    SStep s4 (.step s5) ∧ SStep s5 (.step s6) ∧ SStep s6 (.ret (.int 6) m') ∧
    wordAt m' w0PlacementWitness.word = some 6 ∧ m'.cell? 1 4 = some (.byte 7)
theorem w0_return_ok {env : Env} {m : Mem} {y : Int} (hy : env "y" = some (.int y)) :
    SStep ⟨env, m, w0Prog, STy.u32, .ret (some (SExpr.var "y" STy.u32)), .stop⟩
      (.ret (.int (Val.normalize 32 y)) m)
```

The bridge lemmas connect the frozen source operations `evalExpr`, `evalAddr`,
`storeLValue`, `Mem.load`, `Mem.store` and `SStep` to the W0 TWP proof and the
controls, using the `frag_*` facts, `Mem.store`/`Mem.load`,
`Chunk.encode`/`decode`, `Val.normalize`/`Val.arith` and the memory model's
bounds/alignment/writability conditions. `w0_step_sequence` gives the exact
seven-step run on the witness input: six `.step` steps and `.ret (.int 6) m'`,
with word `some 6` and sentinel cell `some (.byte 7)`.

### 4.3 `w0_TWPFor` proof route and frozen `Verified` target

```lean
theorem w0_TWPFor (D : W0Placement) (args : List Val) (m : Mem)
    (hpre : (w0Contract D).pre args m) :
    TWPFor Compare.Iris.HeapGF (Expr.initExpr w0Entry w0Prog args) m
      (fun r => (w0Contract D).post args m r.v r.mem ∧ Compare.WithinFootprint m r.mem D.word.footprint)
theorem w0_verified (D : W0Placement) : Compare.Verified w0Prog "w0" (w0Contract D)
theorem w0_witness_run : ∃ r : SourceResult,
    Compare.Run w0Prog "w0" w0WitnessArgs w0WitnessMem r ∧
    (w0Contract w0PlacementWitness).post w0WitnessArgs w0WitnessMem r.v r.mem ∧
    Compare.WithinFootprint w0WitnessMem r.mem w0PlacementWitness.word.footprint
```

`hpre` is unpacked to `D.WellFormed`, `D.toPlacement.Valid m`, the argument
pointers and `n` bounds, and `wordAt m D.word = some x`. The proof:

1. allocates `γ` and `M₀ = cellMapOf m D.word.footprint` with `heap_init`
   (using `Footprint.range_closed` and the four defined word cells from `wordAt_load_iff`);
2. chooses `stateI := physStateI γ D.word.footprint D.sentinel.footprint
   Footprint.empty m`, i.e. `physInterp2` with private word, public sentinel and
   snapshot `m`, with `forkPost := fun _ => iprop(True)`,
   `mono := fun _ _ _ _ => Iris.fupd_intro`, `numLatersPerStep := fun _ => 0`,
   and proves `hSI : StateIso ...` by `rfl`;
3. splits `heapAuth γ M₀` into the state interpretation and `heapOwn γ M₀` into
   the WP precondition;
4. discharges the seven actual source steps: five memory-preserving
   `twp_step_continue` steps (`s0 → s1` sequence, `s1 → s2` word load
   declaration, `s2 → s3` sequence, `s3 → s4` arithmetic declaration,
   `s4 → s5` sequence), a sixth `twp_step_continue` for the store `s5 → s6` with
   `M' = M₁ = cellMapOf m' D.word.footprint` (via `heapOwn_replace`, not
   `twp_store`) and the store's `StepAccess` transport from
   `stepAccess_assign_store`, and one `twp_step_return` at `s6` for the returning
   `SStep.retSome`; the store's post-memory `m'` and word/sentinel facts come
   from `w0_store_ok`;
5. proves the final postcondition and `WithinFootprint m r.mem D.word.footprint`
   at the return step, using `final_agreement`, `HeapShape2`, the word update and
   sentinel preservation.

`w0_verified` applies
`verified_of_TWPFor (GF := HeapGF) (f := w0Entry) w0_lookup rfl rfl w0_TWPFor`;
`w0Contract D` has `faults = []`, `assumptions = []` and footprint
`D.word.footprint`, so the bridge yields the unchanged frozen
`Compare.Verified w0Prog "w0" (w0Contract D)`. `w0_witness_run` applies
`run_of_TWPFor` at the concrete witness input and `w0Witness_pre`, proving a real
run with the contract postcondition and the word footprint; the proof is
non-vacuous because `w0Witness_pre` is proved.

### 4.4 Wrong-store and real-fault controls (W6/W7)

`w0WrongStoreBody` is the same sequence as `w0ExpectedBody` with the word store
right-hand side `SExpr.var "x" STy.u32` instead of `SExpr.var "y" STy.u32`;
`w0WrongStoreEntry`/`w0WrongStoreProg` carry it. `w0FaultBody` stores to
`sentinel[0]` instead of `word[0]`; `w0FaultEntry`/`w0FaultProg` wrap it.

```lean
theorem w0_wrong_store_halts :
    SHaltsTo (initState w0WrongStoreEntry w0WrongStoreProg w0WitnessArgs w0WitnessMem)
      (.ret (.int 6) w0WitnessMem)
theorem w0_wrong_store_post_fails :
    ¬ (w0Contract w0PlacementWitness).post w0WitnessArgs w0WitnessMem (.int 6) w0WitnessMem
theorem w0_wrong_store_not_verified :
    ¬ Compare.Verified w0WrongStoreProg "w0" (w0Contract w0PlacementWitness)
theorem w0_fault_step :
    ∃ s : SState, SStep s (.fault .readOnly) ∧
      SHaltsTo (initState w0FaultEntry w0FaultProg w0WitnessArgs w0WitnessMem) (.fault .readOnly)
theorem w0_fault_not_verified :
    ¬ Compare.Verified w0FaultProg "w0" (w0Contract w0PlacementWitness)
```

At the witness input the wrong-store program returns `.int 6` but leaves the word
at `5` (it writes `x = 5`, not `x + n = 6`), so the post fails while return and
sentinel are right; `w0_wrong_store_not_verified` uses `Verified.satisfies`,
`SHaltsTo_deterministic` and `w0_wrong_store_post_fails`. For the fault control,
the witness precondition holds because the sentinel is in bounds and readable;
the sentinel bytes are read-only in `w0WitnessMem`, so `Mem.store .u32 1 4
(.int 6)` returns `.error .readOnly` and the actual source constructor
`SStep.assignHeapStoreFault` gives a concrete `SStep ... (.fault .readOnly)`.
`w0_fault_not_verified` contradicts a returning `CReturns` run obtained from
`Verified.satisfies` with the fault run by `SHaltsTo_deterministic`; the fault is
rejected, not admitted as success. The same precondition also admits misaligned
and out-of-bounds stores, whose `Mem.store` error order yields concrete faults,
but the read-only sentinel store is the pinned witness.

### 4.5 Sentinel preservation (W8)

```lean
theorem w0_sentinel_preserved (D : W0Placement) (args : List Val) (m : Mem)
    (r : SourceResult) (hpre : (w0Contract D).pre args m) (hrun : Compare.Run w0Prog "w0" args m r) :
    m.cell? D.sentinel.block D.sentinel.off = r.mem.cell? D.sentinel.block D.sentinel.off
theorem w0_sentinel_preserved_from_verified (D : W0Placement)
    (args : List Val) (m : Mem) (hpre : (w0Contract D).pre args m) :
    ∃ r : SourceResult, Compare.Run w0Prog "w0" args m r ∧
      m.cell? D.sentinel.block D.sentinel.off = r.mem.cell? D.sentinel.block D.sentinel.off
theorem w0_witness_sentinel_preserved :
    ∃ r : SourceResult, Compare.Run w0Prog "w0" w0WitnessArgs w0WitnessMem r ∧
      w0WitnessMem.cell? 1 4 = r.mem.cell? 1 4
```

`w0_sentinel_preserved` holds for arbitrary valid `D`, arguments and memory: it
uses the `ContractFrame` component of `w0_verified D` (its `WithinFootprint`
obligation applied to the returning run's `CReturns` conjunct), the contract's
word-only footprint, and the descriptor's word/sentinel footprint disjointness to
conclude that the sentinel cell is unchanged. No determinism step is needed here;
determinism is used in the wrong-store and fault controls.
`w0_sentinel_preserved_from_verified` obtains a run for any `hpre` via
`run_of_TWPFor` and applies `w0_sentinel_preserved`; the concrete witness is
`w0_witness_sentinel_preserved`.

### 4.6 Non-vacuity checked witnesses for H11/H12 and T4–T9

A separate checked probe over the delivered declarations closes 33 closed checked
witnesses for H11/H12 and T4–T9: 30 closed theorems and three closed `StepAccess`
definitions, all with no hypotheses left and all axiom reports in the allowed set.
**H11** `AgreesOn`; `ExprReads` for the W0 word load (read footprint the word
footprint) and for `var`/`num`/`arith`; `AddrReads` for the word index;
`CondReads` for `cmp .lt .var .var`; `ArgsReads` for `[]` and
`[SExpr.num 0 STy.u32]`; `StoreWrite` at `w0WitnessMem` with the post-store memory
from `w0_store_ok`, lvalue `word[0]`, `u32`, `.int 6`, read footprint
`Footprint.empty`, write envelope `word.footprint` (`range 1 0 4`) and the
`AgreesOn` stability conjunct. **H12** `StepAccess` values for the W0 sequence
step (`reads = writes = Footprint.empty`), load declaration (`reads = word
footprint`, `writes = Footprint.empty`) and word store (`reads = Footprint.empty`,
`writes = word footprint`), with their `read_step` transports; `StepAccess.erase`;
`OutcomeTransport` for sequence and store; `third_resource_preserved` at
`priv = word`, `pub = Footprint.empty`, `snap = w0WitnessMem`, post-store `σ = m'`,
`F = sentinel footprint`, `P m := m.cell? 1 4 = some (MemVal.byte 7)`, and
`third_resource_preserved_pair` with `P₁` that byte and `P₂ : m.next = 2`.
**T4** `twp_resume` at `.skip` with `SResume.seq` yielding `.step` and
`SStep.skipStep`, and `twp_ret_resume` with `SResumeRet.frameNone` and separately
`frameSome`, both yielding `.step`. **T5** `twp_ite_true`/`twp_ite_false` at
`w0WitnessMem` with `c = cmp .lt .var .var`, `i = 0, n = 1` / `i = 1, n = 0`,
`condReads_cmp`, `SStep.iteTrue`/`iteFalse` and `twp_step_return`. **T6**
`twp_store`, `twp_assignLocal`, `twp_decl_ok` with their actual premises. **T7**
`twp_call` on a local two-function probe program (callee
`{ name := "callee", ret := STy.u32, params := [], body := .ret (some (.num 0 STy.u32)) }`)
with empty arguments, a `.seq` continuation and
`twp_step_continue`/`SResumeRet.frameSome`/`SResume.seq`/`twp_step_return`. **T8**
`twp_loop_true`/`twp_loop_false` at a concrete `.loop` with `i = 0, n = 1` /
`i = 1, n = 0` through `SStep.loopEnter`/`SResume.loopTrue`/`SResume.loopFalse`,
no invariant or rank. **T9** `framed_resource_preserved` at the W0 word store
(`F = sentinel footprint`, `hdisj : word.Disjoint sentinel`, `P m := m.cell? 1 4 =
some (.byte 7)`), `framed_resource_preserved_pair` on two copies, and
`twp_frame_step` with `P := fun _ => True` and `hF`/`hFpub`/`hP`/`hpre` explicit.

## 5. Pinned Iris API and compile-probe results

The compile probe against the pinned `iris-lean` v4.35.0 import surface records 77 type checks and
118 `#print axioms` reports. The probed Iris declarations are `Iris.StateInterp`, `Iris.stateInterp`,
`Iris.IrisGS_gen.stateInterp_mono`, `Iris.IrisGS_gen.toStateInterp`,
`Iris.ProgramLogic.Language`, `Iris.ProgramLogic.PrimStep.NotStuck`, `Iris.wp_unfold`,
`Iris.twp.unfold`, `Iris.twp.to_wp`, `Iris.twp.strong_mono`, `Iris.twp.mono`, `Iris.twp.value'`,
`Iris.ProgramLogic.twp.lift_step`, `Iris.ProgramLogic.wp_strong_adequacy_gen`, `Iris.InvGpreS`,
`Iris.WsatGpreS`, `Iris.LcGpreS`, `Iris.InvGS_gen`, `Iris.GhostMapG`, `Iris.ghost_map_alloc`,
`Iris.ghost_map_lookup`, `Iris.ghost_map_update`, `Iris.ghost_map_update_big`,
`Iris.ghost_map_lookup_big`, `Iris.BI.BigSepM.bigSepM_union`, `Iris.BI.BigSepM.bigSepM_delete`,
`Iris.fupd_intro` and `Iris.BIUpdateFUpdate.fupd_of_bupd`. The IR2 bridge declarations are
`Compare.Iris.TWPFor`, `Compare.Iris.verified_of_TWPFor`, `Compare.Iris.running_notStuck_iff_ssStep`
and `Compare.Iris.nSteps_iff_sRunN`. The actual identifiers are used throughout:
`Iris.ProgramLogic.twp.lift_step`, `Iris.fupd_intro`, `Iris.BIUpdateFUpdate.fupd_of_bupd`,
`Iris.IrisGS_gen.stateInterp_mono`, `Iris.IrisGS_gen.toStateInterp`, and the W0 witness is
`w0Witness_pre`.

Every probed axiom report is a subset of `{propext, Classical.choice, Quot.sound}` with no `sorryAx`;
`Iris.fupd_intro` and `Iris.BIUpdateFUpdate.fupd_of_bupd` depend only on `propext`, and some
declarations (for example `CellInitializedOn`, `CellInBounds`, `CellWritable`, `w0Entry`,
`w0_lookup`, `w0WitnessArgs`) depend on no axioms. The compile-probe and per-module axiom reports
for the 118 public declarations agree with the private-helper audit below.

## 6. Observed build, digest, axiom and scan results

All commands below ran from `experiments/compare` under the pinned toolchain `leanprover/lean4:v4.35.0`;
the build logs and receipts record the observed output from the final module bytes.

### 6.1 Builds and receipts

```text
lake build Compare.Iris.StateInterp Compare.Iris.TWP Compare.Iris.Examples.W0
lake build Compare
```

The combined build reports `Built Compare.Iris.StateInterp (1.1s)`,
`Built Compare.Iris.TWP (994ms)`, `Built Compare.Iris.Examples.W0 (1.6s)` and
`Build completed successfully (264 jobs).` The whole-project `lake build Compare`
reports `Built Compare.Iris.StateInterp (1.4s)`, `Built Compare.Iris.TWP (1.1s)`,
`Built Compare.Iris.Examples.W0 (1.8s)` and `Build completed successfully (274
jobs).` The individual per-module builds also completed: `Compare.Iris.StateInterp`
with `Build completed successfully (244 jobs).`, `Compare.Iris.TWP` with
`Build completed successfully (261 jobs).`, and `Compare.Iris.Examples.W0` with
`Build completed successfully (264 jobs).` The only warnings are deprecation hints (`if_pos`/`if_neg`) and an unused variable/simp-argument
hint; there is no `declaration uses sorry` warning and no `sorryAx` diagnostic in any build log,
probe log or axiom census.

The per-module proof receipts record `kind = fresh` and `status = completed`, target `compare`, and
toolchain `leanprover/lean4:v4.35.0`:

| Module | SHA-256 | Receipt completion |
| --- | --- | --- |
| `experiments/compare/Compare/Iris/StateInterp.lean` | `ed53392a4526f55c546114c84bf1250dacf99b9453d1f77256e75316dab01fce` | `Build completed successfully (244 jobs).` |
| `experiments/compare/Compare/Iris/TWP.lean` | `17b5eb0b64dcb150c09ab8e617294beb52e56e224ae9c5e720dd40d2726c9cf8` | `Build completed successfully (261 jobs).` |
| `experiments/compare/Compare/Iris/Examples/W0.lean` | `abcd41826b239f49f3c2fb4c00b19ea4e88ad08821d8478bc1d9e98f403c802b` | `Build completed successfully (264 jobs).` |

### 6.2 Axiom census and private-theorem audit

```text
lake env lean .lake/ir3_probe.lean
lake env lean .lake/rule-witness-probe.lean
lake env lean .lake/private-axiom-audit.lean
```

The compile probe and axiom census record 118 `#print axioms` reports for the
selected Iris, IR2 and public StateInterp/TWP/W0 declarations: 43 in
`StateInterp`, 24 in `TWP`, 30 in `W0`, and 21 for the pinned Iris and IR2
declarations; every report is within `{propext, Classical.choice, Quot.sound}`
with no `sorryAx`.

The private-theorem audit runs `Lean.collectAxioms` over every `.thm` constant
declared in the three modules, public and private, and records 373 theorem
constants:

| Module | Total theorem constants | Public | Private | Excess axiom or `sorryAx` |
| --- | --- | --- | --- | --- |
| `Compare/Iris/StateInterp.lean` | 47 | 42 | 5 | 0 |
| `Compare/Iris/TWP.lean` | 72 | 34 | 38 | 0 |
| `Compare/Iris/Examples/W0.lean` | 254 | 100 | 154 | 0 |
| Total | 373 | 176 | 197 | 0 |

The theorem-constant total is reported as `TOTAL theorem_constants=373 bad=0` with final `bad=0`.

### 6.3 Source scans and frozen surfaces

The source scan over the three delivered Lean files reports zero `sorry`, zero
`admit`, zero `native_decide`, zero top-level `axiom` and zero `set_option`:

```text
experiments/compare/Compare/Iris/StateInterp.lean   sorry=0 admit=0 native_decide=0 top_axiom=0 set_option=0
experiments/compare/Compare/Iris/TWP.lean           sorry=0 admit=0 native_decide=0 top_axiom=0 set_option=0
experiments/compare/Compare/Iris/Examples/W0.lean   sorry=0 admit=0 native_decide=0 top_axiom=0 set_option=0
```

The diff against base revision `5914f6b74bbe9bf28307386f45bfc9891f306730` contains
exactly the three delivered Lean modules before this documentation page is added.
Frozen surfaces are byte-unchanged: `Sealean/**`,
`experiments/compare/Compare/Shared/**`,
`experiments/compare/Compare/Iris/Language.lean`,
`experiments/compare/Compare/Iris/Adequacy.lean`,
`experiments/compare/lakefile.toml`, `experiments/compare/lake-manifest.json`,
`experiments/compare/lean-toolchain`, root `lakefile.toml`, `lake-manifest.json`,
`lean-toolchain`, `flake.nix`, `flake.lock` and `Sealean.lean`. No root package,
package pin or toolchain pin changes; the `iris-lean` dependency remains v4.35.0
at commit `9a4ae0df7ea421267d6cbed9496a3845dd14e1e1`.
