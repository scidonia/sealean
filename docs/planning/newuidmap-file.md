# newuidmap file-backend soundness

This page is the normative record of the file backend's `have_range` scan, as
modelled and proved in `Sealean/Newuidmap/File.lean` (namespace
`Sealean.Newuidmap`): the loop over a stored delegation snapshot, the lookup
interface the loop needs, the proof that a positive answer covers the requested
interval, the converse conditional on that lookup, the frontier argument that
makes the loop terminate, the concrete two-pass lookup that realizes the
interface, the realization of `FileBackend.Sound` and `FileBackend.Zero`, the
checked fixtures, the axiom census and the commands that reproduce it.

The handoff `docs/planning/sealean-newuidmap-theory-handoff.md` splits the work
into three layers — policy, C source and representation, environment. This page
belongs to the environment layer's file backend: it is stated against the
authorization vocabulary of `docs/planning/newuidmap-policy.md` (`InRange`,
`Delegation`, `IdentitySnapshot`, `OwnerResolves`, `Covers`) and realizes the
interface propositions N5 named in `docs/planning/newuidmap-extern.md`
(`FileBackend.Sound`, `FileBackend.Zero`). The theory plan is
`docs/planning/ROADMAP.newuidmap.md`.

## 1. Scope and boundary

The contracts are relative to a stated row store and a resolved identity
snapshot. The C loop is modelled, not executed.

- **A Lean function and Lean theorems.** The module states `scan`, `haveRange`
  and `findRange` as Lean functions and proves propositions about them. It makes
  no claim that `lib/subordinateio.c` compiles to them, that the C control flow
  is this recursion, or that the binary behaves this way; source execution is the
  source layer's work, and the differential harness samples the C.
- **The store is given.** `commonio_open`/`commonio_rewind`/`commonio_next`
  (`lib/commonio.c`) are not modelled: `rows` is N5's `FileBackend.rows`, the
  already-loaded store, and the database snapshot stays external.
- **The resolution is recorded, not executed.** `is_same_user` resolves both
  names through `getpw_uid_or_nam`. The model records the resolution in the
  snapshot: the store's rows carry their resolved principal, and the second pass
  matches a row whose owner carries the snapshot's uid, guarded by the caller's
  name occurring in `snap.names`. `getpwnam` is outside this layer.
- **No 64-bit arithmetic claim.** The model is over `Nat`; `start + count - 1`
  does not wrap. Representability is Policy's `EndpointRepresentable`/`lastUid`;
  no theorem here asserts it for an arbitrary row.
- **The caller's name must resolve.** Every completeness statement carries
  `owner ∈ snap.names`, the same tie N5's `FileBackend.Sound` carries. A caller
  name absent from the snapshot skips the second pass and can leave a covered
  request unanswered; section 8 states this as not claimed.
- **NSS is a separate contract.** `NssHandle`, `NssHandle.Sound`, `haveSubUids`'s
  `some` branch and `haveSubUids_nss_*` are untouched. No declaration in this
  module names a plugin, and the NSS result remains pending.
- **N5's interface, realized.** `FileBackend`, `FileBackend.Sound` and
  `FileBackend.Zero` are N5's, cited verbatim. Nothing here restates or weakens
  them: `scanBackend_sound` concludes that exact proposition, hypothesis for
  hypothesis.
- **Module shape.** One file, importing exactly `Sealean.Newuidmap.Extern` (which
  imports `Sealean.Newuidmap.Policy`, `Sealean.Semantics.Extern` and
  `Sealean.Contracts.Footprint`). No Mathlib, no Lake dependency, no new axiom.

## 2. The pinned scan and its model

At revision `038dee1d…` the pinned `have_range`
(`lib/subordinateio.c:560-606`) is:

```c
if (count == 0) return false;
end = start + count - 1;
range = find_range (db, owner, start);
while (range) {
    last = range->start + range->count - 1;
    if (last >= (start + count - 1)) { ret = true; break; }
    count = end - last;
    start = last + 1;
    range = find_range(db, owner, start);
}
```

and the lookup it calls (`lib/subordinateio.c:211-273`) has two passes: the
first answers the first row whose stored owner string equals the queried owner
and whose interval contains the uid; the second — for the subuid/subgid files
only — answers the first containing row whose owner is the same user, where
`is_same_user` (`lib/subordinateio.c:162-179`) resolves both names and compares
uids.

Two facts of the loop are what the model reproduces:

- **The last uid is fixed.** `count = end - last; start = last + 1` keeps
  `start + count - 1 = (last + 1) + (end - last) - 1 = end`, so the acceptance
  test compares the answered row against the request's *initial* last uid for the
  whole loop. The model carries that uid as `stop`.
- **The frontier advances only because the lookup covers it.** `last ≥ start`
  needs the answered row to contain the frontier, and a zero-count row is skipped
  by the same containment. Without it `last` can fall below `start`,
  `start = last + 1` need not increase, and the C loop need not terminate. The
  model therefore puts the containment in the lookup's codomain: an answer is a
  `RowAt u`, a row together with the proof that it contains `u`. The recursion's
  measure `stop - start` then decreases by construction, and the definition does
  not elaborate without it.

| C construct | Lean model |
| --- | --- |
| `if (count == 0) return false;` | `haveRange`'s zero branch (`haveRange_zero`) |
| `end = start + count - 1` | `haveRange` passes `start + count - 1` as `scan`'s `stop` |
| `range = find_range (db, owner, start)` | `L owner start`; an answer carries its containment |
| `while (range)` / NULL exit | `L owner start = none` ⇒ `false` (`scan_none`) |
| `last = range->start + range->count - 1` | `r.row.start + r.row.count - 1` |
| `if (last >= start + count - 1)` | `if stop ≤ r.row.start + r.row.count - 1 then true` (`scan_final`) |
| `count = end - last; start = last + 1` | recursion at `r.row.start + r.row.count` (`scan_advance`) |
| loop termination | `termination_by stop - start`, discharged by the answer's containment |
| `start > stop` (unreachable from `haveRange`) | the guard branch (`scan_exhausted`) |
| `doclose`, `sub_uid_open`, `sub_uid_close` | outside the model (the store is given) |
| `find_range` pass 1 | `NameHit owner u` |
| `find_range` pass 2 | `UidHit snap u`, guarded by `owner ∈ snap.names` |
| `if (range->count == 0) continue;` | implied: `InRange` is false at count zero |
| `streq(db->filename, SUBUID_FILE)` | the model's store *is* the subuid store |
| `is_same_user(a, owner)` | `d.owner.uid = snap.uid`, with `owner ∈ snap.names` recording the resolution |

The recursion is `scan`, well founded on `stop - start`; Lean generates
`scan.induct` with the motive over the frontier and four cases — exhausted
interval, no answer, final row, advancing row — which are the loop's four
readings (section 4).

## 3. Vocabulary

```lean
structure RowAt (u : Nat) where
  row : Delegation
  mem : InRange row.start row.count u

abbrev Lookup : Type := (owner : String) → (u : Nat) → Option (RowAt u)

def scan (L : Lookup) (owner : String) (start stop : Nat) : Bool :=
  if h : stop < start then false
  else
    match L owner start with
    | none => false
    | some r =>
        if stop ≤ r.row.start + r.row.count - 1 then true
        else scan L owner (r.row.start + r.row.count) stop
termination_by stop - start

def haveRange (L : Lookup) (owner : String) (start count : Nat) : Bool :=
  if count = 0 then false else scan L owner start (start + count - 1)

def FileBackend.ofLookup (L : Lookup) (rows : List Delegation) : FileBackend where
  hasRange := fun owner start count => haveRange L owner start count
  rows := rows
```

`RowAt u` is one `find_range` answer with the containment `find_range`
guarantees. `scan` is the loop from a frontier; `stop - start` is the measure.
`haveRange` is the whole C function at a request: the zero guard, then the loop
over `start … start + count - 1`. `FileBackend.ofLookup` builds N5's backend from
a lookup and its store.

```lean
def firstRow (u : Nat) (p : Delegation → Prop) [DecidablePred p]
    (hp : ∀ d, p d → InRange d.start d.count u) :
    List Delegation → Option (RowAt u)
  | [] => none
  | d :: ds => if h : p d then some ⟨d, hp d h⟩ else firstRow u p hp ds

def NameHit (owner : String) (u : Nat) (d : Delegation) : Prop :=
  d.owner.name = owner ∧ InRange d.start d.count u
attribute [reducible] NameHit

def UidHit (snap : IdentitySnapshot) (u : Nat) (d : Delegation) : Prop :=
  d.owner.uid = snap.uid ∧ InRange d.start d.count u
attribute [reducible] UidHit

def findRange (snap : IdentitySnapshot) (rows : List Delegation) : Lookup :=
  fun owner u =>
    match firstRow u (NameHit owner u) (fun _ h => h.2) rows with
    | some r => some r
    | none =>
        if owner ∈ snap.names then
          firstRow u (UidHit snap u) (fun _ h => h.2) rows
        else none

def FileBackend.scan (snap : IdentitySnapshot) (rows : List Delegation) : FileBackend :=
  FileBackend.ofLookup (findRange snap rows) rows
```

`firstRow` is the `commonio_rewind`/`commonio_next` walk, carrying the test's
containment proof. `NameHit` and `UidHit` are the two passes' tests; `InRange`
also excludes a zero-count row, which is C's `count == 0` skip. The
`attribute [reducible]` lines are what let instance search synthesize
`DecidablePred (NameHit owner u)` and `DecidablePred (UidHit snap u)` — the same
mechanism Policy's `InRange` uses. `findRange` is `find_range`: the exact-name
pass first, then, only for a name that resolves into the snapshot, the pass that
matches a row whose owner carries the snapshot's uid. `FileBackend.scan` is the
concrete backend.

```lean
def LookupSound (L : Lookup) (rows : List Delegation) (snap : IdentitySnapshot) : Prop :=
  ∀ (owner : String) (u : Nat) {r : RowAt u}, owner ∈ snap.names →
    L owner u = some r → r.row ∈ rows ∧ OwnerResolves snap r.row

def LookupCovers (L : Lookup) (rows : List Delegation) (snap : IdentitySnapshot) : Prop :=
  ∀ (owner : String) (u : Nat), owner ∈ snap.names →
    (∃ d ∈ rows, OwnerResolves snap d ∧ InRange d.start d.count u) →
      ∃ r : RowAt u, L owner u = some r

def SnapshotCoherent (rows : List Delegation) (snap : IdentitySnapshot) : Prop :=
  ∀ d ∈ rows, (d.owner.name ∈ snap.names ↔ d.owner.uid = snap.uid)
```

`LookupSound` states provenance: a positive answer is a stored, snapshot-owned
row. Containment is in the answer's type, so the interface does not repeat it.
`LookupCovers` states that a covered uid is answered by some row. Both are
interface propositions, realized by `findRange` in section 9.
`SnapshotCoherent` is the environment predicate the concrete lookup's soundness
needs: the name↔uid tie the store must satisfy for `OwnerResolves` to follow
from a name match (first pass) or a uid match (second pass). It is a visible
premise of the realization, not an interface; the impostor fixtures in section
11 refute it.

## 4. The four loop cases

The recursion's cases are the four equations the proofs use:

| theorem | statement |
| --- | --- |
| `scan_exhausted` | `stop < start → scan L owner start stop = false` |
| `scan_none` | `¬ stop < start → L owner start = none → scan L owner start stop = false` |
| `scan_final` | `¬ stop < start → L owner start = some r → stop ≤ r.row.start + r.row.count - 1 → scan L owner start stop = true` |
| `scan_advance` | `¬ stop < start → L owner start = some r → ¬ stop ≤ r.row.start + r.row.count - 1 → scan L owner start stop = scan L owner (r.row.start + r.row.count) stop` |

`haveRange` enters the loop through `haveRange_pos` (`count ≠ 0 →
haveRange L owner start count = scan L owner start (start + count - 1)`) and the
zero rule `haveRange_zero` (`haveRange L owner start 0 = false`). The exhausted
case is unreachable from `haveRange`, whose positive count gives
`start ≤ start + count - 1`; it is stated because the well-founded recursion has
that branch, and the completeness proof rules it out by its `start ≤ stop`
premise.

## 5. The lookup interface, and why two items

The interface is two propositions, not one bundle, because they are consumed
with different premise sets: soundness needs only `LookupSound`, completeness
only `LookupCovers`. A bundle would put the completeness hypothesis on the
soundness headline, a public premise the proof never uses.
`SnapshotCoherent` stays a separate, visible premise of the realization rather
than being folded into `LookupSound`: folding it in would hide the environment
assumption and make the impostor fixtures unstateable as refutations of the
hypothesis.

`findRange` is the C lookup: the exact-name pass first, then the same-uid pass,
entered only when the caller's name resolves into the snapshot. That guard is
`is_same_user`'s resolution half; the uid comparison is the store's resolved
principal. The two passes are why soundness needs one direction of
`SnapshotCoherent` each, and completeness needs neither (section 9).

## 6. The frontier and the measure

```lean
theorem scan_step {start stop : Nat} {r : RowAt start} (hr : ¬ stop < start)
    (hlt : ¬ stop ≤ r.row.start + r.row.count - 1) :
    start < r.row.start + r.row.count ∧ r.row.start + r.row.count ≤ stop

theorem scan_measure {start stop : Nat} {r : RowAt start} (hr : ¬ stop < start)
    (hlt : ¬ stop ≤ r.row.start + r.row.count - 1) :
    stop - (r.row.start + r.row.count) < stop - start
```

`scan_step` is the loop's progress fact: the answered row contains the frontier,
so its exclusive end is past it, and the acceptance test's failure keeps it
inside the request. `scan_measure` is that fact as the `termination_by` measure:
it is exactly the obligation the definition discharges from the answer's
containment, stated as a theorem of its own. Without the containment both are
false, which is why the containment sits in the lookup's type rather than in a
hypothesis.

## 7. Soundness

```lean
theorem scan_sound {L : Lookup} {rows : List Delegation} {snap : IdentitySnapshot}
    (hS : LookupSound L rows snap) {owner : String} (howner : owner ∈ snap.names) :
    ∀ start stop, scan L owner start stop = true → ∀ u, start ≤ u → u ≤ stop →
      ∃ d ∈ rows, OwnerResolves snap d ∧ InRange d.start d.count u

theorem haveRange_covers {L : Lookup} {rows : List Delegation} {snap : IdentitySnapshot}
    (hS : LookupSound L rows snap) {owner : String} (howner : owner ∈ snap.names)
    {start count : Nat} (hpos : haveRange L owner start count = true) :
    Covers rows snap ⟨0, start, count⟩
```

`scan_sound` is the scan invariant: an accepting scan covers its whole frontier
interval, by chaining the rows it accepted. The proof is the well-founded
induction over the four cases; the accepting case uses the final row's
containment and the advancing case splits the interval at the row's last uid.
`haveRange_covers` is the item's obligation in policy vocabulary: a positive
answer at a request interval covers every outside uid of that interval,
including the interval `⟨0, start, count⟩` the wrapper's backend is queried at.

`ofLookup_sound` derives N5's `FileBackend.Sound` for a backend built over any
sound lookup, and `scanBackend_covers` is the same fact for the concrete
`FileBackend.scan`:

```lean
theorem ofLookup_sound {L : Lookup} {rows : List Delegation} {snap : IdentitySnapshot}
    (hS : LookupSound L rows snap) : (FileBackend.ofLookup L rows).Sound snap

theorem scanBackend_covers {rows : List Delegation} {snap : IdentitySnapshot}
    (hcoh : SnapshotCoherent rows snap) {owner : String} (howner : owner ∈ snap.names)
    {start count : Nat}
    (hpos : (FileBackend.scan snap rows).hasRange owner start count = true) :
    Covers rows snap ⟨0, start, count⟩
```

`scanBackend_covers` is the roadmap's N8 outcome: the concrete multi-row scan's
positive answer covers the request over the admitted snapshot, with the owner
matching supplied by `SnapshotCoherent` and the frontier by the scan's own
progress.

## 8. Completeness conditional on the lookup

```lean
theorem scan_complete {L : Lookup} {rows : List Delegation} {snap : IdentitySnapshot}
    (hC : LookupCovers L rows snap) {owner : String} (howner : owner ∈ snap.names) :
    ∀ start stop, start ≤ stop →
      (∀ u, start ≤ u → u ≤ stop →
        ∃ d ∈ rows, OwnerResolves snap d ∧ InRange d.start d.count u) →
      scan L owner start stop = true

theorem haveRange_complete {L : Lookup} {rows : List Delegation} {snap : IdentitySnapshot}
    (hC : LookupCovers L rows snap) {owner : String} (howner : owner ∈ snap.names)
    {start count : Nat} (hpos : 0 < count) (hcov : Covers rows snap ⟨0, start, count⟩) :
    haveRange L owner start count = true
```

`scan_complete` is the converse of the scan invariant under the lookup's
completeness. It needs no fuel premise: the measure is the frontier's, and the
lookup always answers on a covered frontier. The `start ≤ stop` premise is the
request's non-emptiness; without it the exhausted branch would report `false`.
`haveRange_complete` needs `0 < count` because `Covers` is vacuous at zero count
while `haveRange` answers `false` there.

**What is not claimed.** Acceptance of a caller whose name is absent from
`snap.names` is not claimed: the second pass is not entered, so a covered
request can go unanswered. The module states the `owner ∈ snap.names` tie on
every completeness statement instead of assuming it away; the `#guard` fixture
at `"bob"` records the negative.

## 9. The concrete realization

```lean
theorem firstRow_mem {u : Nat} {p : Delegation → Prop} [DecidablePred p]
    {hp : ∀ d, p d → InRange d.start d.count u} {rows : List Delegation} {r : RowAt u}
    (h : firstRow u p hp rows = some r) : r.row ∈ rows

theorem firstRow_spec {u : Nat} {p : Delegation → Prop} [DecidablePred p]
    {hp : ∀ d, p d → InRange d.start d.count u} {rows : List Delegation} {r : RowAt u}
    (h : firstRow u p hp rows = some r) : p r.row

theorem firstRow_complete {u : Nat} {p : Delegation → Prop} [DecidablePred p]
    {hp : ∀ d, p d → InRange d.start d.count u} {rows : List Delegation} {d : Delegation}
    (hd : d ∈ rows) (hp' : p d) : ∃ r : RowAt u, firstRow u p hp rows = some r
```

`firstRow_mem` and `firstRow_spec` say the walk answers only stored rows, and
only ones its test accepts. `firstRow_complete` is constructive: a satisfying row
makes the walk answer, with no choice from an existential.

```lean
theorem findRange_lookupSound {rows : List Delegation} {snap : IdentitySnapshot}
    (hcoh : SnapshotCoherent rows snap) : LookupSound (findRange snap rows) rows snap

theorem findRange_lookupCovers (rows : List Delegation) (snap : IdentitySnapshot) :
    LookupCovers (findRange snap rows) rows snap

theorem findRange_realizes {rows : List Delegation} {snap : IdentitySnapshot}
    (hcoh : SnapshotCoherent rows snap) :
    ∃ L : Lookup, LookupSound L rows snap ∧ LookupCovers L rows snap
```

`findRange_lookupSound` needs `SnapshotCoherent`: a name match gives the name
half of `OwnerResolves` and the coherence's forward direction gives the uid
half; a uid match gives the uid half and the reverse direction gives the name
half. `findRange_lookupCovers` needs no hypothesis: the same-uid pass answers any
snapshot-owned row containing the uid, which is exactly why completeness does not
need coherence while soundness does. `findRange_realizes` states, constructively
at `findRange`, that one function satisfies both interfaces, so the soundness and
completeness theorems are not conditional on an empty interface.

The impostor fixtures make `SnapshotCoherent` load-bearing: a row that matches by
uid but whose name is not in the snapshot, and a row that matches by name but
carries another uid, both answer `true` from the lookup, while neither is
`OwnerResolves` and neither store is coherent. The concrete backend's soundness
is therefore not a consequence of the scan alone; it rests on the admitted
snapshot's name↔uid tie.

## 10. N5's interface realized

```lean
theorem scanBackend_sound {rows : List Delegation} {snap : IdentitySnapshot}
    (hcoh : SnapshotCoherent rows snap) : (FileBackend.scan snap rows).Sound snap

theorem scanBackend_zero (snap : IdentitySnapshot) (rows : List Delegation) :
    (FileBackend.scan snap rows).Zero
```

`FileBackend.Sound` is N5's proposition, unweakened; `FileBackend.Zero` is its
zero rule. The composition with N5's wrapper is direct:

```lean
haveSubUids_file_covers (scanBackend_sound hcoh) howner hpos :
    Covers (FileBackend.scan snap rows).rows snap ⟨0, start, count⟩

haveSubUids_zero (scanBackend_zero snap rows) :
    haveSubUids none (FileBackend.scan snap rows) owner start 0 = false
```

The NSS branch of `haveSubUids` is untouched; its `NssHandle.Sound` contract
remains a separate, pending obligation, as the theory plan states.

## 11. Fixtures

All rows below are kernel-checked `example`s and `#guard`s in
`tests/newuidmap/file/Check.lean`; each is a closed proposition the kernel
checks, or a `#guard` the evaluator computes. `alice` is uid `1000` with names
`["alice"]`; `aliceRow start count` is a row owned by that principal;
`aliceAlias` is uid `1000` with names `["alice", "a2"]`, and `aliasRow`'s stored
name is `"a2"`.

| fixture | values | checked proposition |
| --- | --- | --- |
| adjacent two-row cover | `adjacentRows = [100/1, 101/1]`, `"alice"`, `100/2` | `haveRange (findRange alice adjacentRows) "alice" 100 2 = true`; `Covers adjacentRows alice ⟨0, 100, 2⟩`; second row accepts |
| three-row cover | `threeRowRows = [200/1, 201/1, 202/1]`, `200/3` | `= true`; `Covers`; `Authorized threeRowRows alice ⟨0, 200, 3⟩` by Policy's `authorized_of_positive` |
| overlapping rows | `overlapRows = [100/3, 102/3]`, `100/5` | `= true`; the frontier advances `100 → 103`; the lookup at `103` is answered by the row starting at `102`; `Covers` |
| row starting before the request | `prefixRows = [98/5]`, `100/3` | `= true`; `Covers prefixRows alice ⟨0, 100, 3⟩` |
| gapped rows | `gapRows = [300/1, 302/1]`, `300/3` | `= false` — the lookup at `301` answers `none`; `¬ Covers` (uid `301` covered by no row, via `pointCovered_iff` and a `decide`d `pointCovered = false`) |
| foreign-owner rows | `foreignRows = [bob/100/2]`, `"alice"`, `100/2` | `= false`; `¬ Covers` |
| foreign coverage only | `mixedForeignRows = [bob/100/1, alice/101/1]`, `100/2` | `= false`; `¬ Covers` — `100` is covered only by bob's row |
| impostor name, uid only | `[⟨⟨1000, "mallory"⟩, 100, 2⟩]` | `= true` (uid pass), yet `¬ OwnerResolves`, `¬ Covers`, `¬ SnapshotCoherent`, `¬ LookupSound` |
| impostor uid, name only | `[⟨⟨1001, "alice"⟩, 100, 2⟩]` | `= true` (name pass), yet `¬ OwnerResolves`, `¬ Covers`, `¬ SnapshotCoherent`, `¬ LookupSound` |
| second pass, positively | `aliasRows = [⟨⟨1000, "a2"⟩, 98, 5⟩]` under `aliceAlias`, `100/3` | `= true` via the uid pass; `SnapshotCoherent`; `OwnerResolves`; `Covers`; `(FileBackend.scan aliceAlias aliasRows).hasRange "alice" 100 3 = true` |
| caller name not in snapshot | `adjacentRows`, `"bob"`, `100/2` | `= false` — the uid pass is not entered |
| zero count | `adjacentRows`, `"alice"`, `100/0` | `= false`; `(FileBackend.scan alice adjacentRows).Zero`; `haveSubUids none … "alice" 100 0 = false` |
| exhausted interval | `adjacentRows`, start `101`, stop `100` | `scan … 101 100 = false` — unreachable from `haveRange` |
| coherent snapshot | `adjacentRows`/`threeRowRows` under `alice` | `SnapshotCoherent` (both directions by case analysis over the rows) |
| interface inhabited | `adjacentRows` under `alice` | `∃ L : Lookup, LookupSound L adjacentRows alice ∧ LookupCovers L adjacentRows alice` |

No fixture states equality of two `RowAt` values — `DecidableEq (RowAt u)` is not
assumed. The fixtures use `#guard` on `Bool` results and the `firstRow_*` lemmas
instead. No `native_decide` is used: it would introduce `Lean.ofReduceBool`,
outside the allowed axiom set.

## 12. Axiom census and reproduction

The census is `tests/newuidmap/file/Check.lean`, elaborated by
`tests/newuidmap/file/run.sh`. It names the 24 theorems and the two interface
propositions `LookupSound` and `LookupCovers`; the module's definitions carry no
proof content and are not printed.
Each of the 26 names has exactly one `#print axioms` line; every reported axiom is one of
`propext`, `Classical.choice`, `Quot.sound`; no report names `sorryAx`.

| group | declarations | footprint |
| --- | --- | --- |
| loop cases and request entry | `scan_exhausted`, `scan_none`, `scan_final`, `scan_advance`, `haveRange_pos`, `haveRange_zero` | `propext`, `Quot.sound` |
| interface propositions | `LookupSound`, `LookupCovers` | none |
| frontier and measure | `scan_step`, `scan_measure` | `propext`, `Classical.choice`, `Quot.sound` |
| soundness | `scan_sound`, `haveRange_covers` | `propext`, `Quot.sound` |
| completeness | `scan_complete`, `haveRange_complete` | `propext`, `Classical.choice`, `Quot.sound` |
| backend over a lookup | `ofLookup_sound`, `ofLookup_zero` | `propext`, `Quot.sound` |
| the stored-row walk | `firstRow_mem`, `firstRow_spec`, `firstRow_complete` | `propext` |
| the concrete lookup | `findRange_lookupSound`, `findRange_lookupCovers`, `findRange_realizes` | `propext` |
| the concrete backend | `scanBackend_sound`, `scanBackend_zero`, `scanBackend_covers` | `propext`, `Quot.sound` |
| two-sided realization | `scanBackend_complete` | `propext`, `Classical.choice`, `Quot.sound` |

`Classical.choice` enters through the arithmetic automation (`omega`) of the
frontier and completeness proofs; the interface propositions and the stored-row
walk need no axiom beyond `propext`. Counted by class: two declarations depend on
no axiom, six on `propext` alone (the three `firstRow_*` theorems and the three
concrete-lookup theorems), thirteen on `propext` and `Quot.sound`, and five
additionally on `Classical.choice` (`scan_step`, `scan_measure`,
`scan_complete`, `haveRange_complete`, `scanBackend_complete`).

The commands, from the repository root with the pinned Lean 4.35.0 of
`lean-toolchain`:

```bash
lake build Sealean.Newuidmap.File
lake env lean tests/newuidmap/file/Check.lean
bash tests/newuidmap/file/run.sh
LAKE="$HOME/.elan/bin/lake" bash tests/newuidmap/file/run.sh
```

`run.sh` locates the repository root itself, builds the module, elaborates the
census file, prints the reports, requires one report per name, rejects an axiom
outside the allowed three, and fails on `sorryAx`. It honours `LAKE` when set and
otherwise prefers an `elan` install's `lake`. The census is an explicit step, not
part of `lake build`, because the `Sealean` globs cover the library modules only.

## 13. What N9/N11 consume

- The file branch of the wrapper's interval theorem:
  `haveSubUids_file_covers (scanBackend_sound hcoh) howner hpos` yields `Covers`
  for the admitted request, and `haveSubUids_zero (scanBackend_zero snap rows)`
  yields the zero-count negative.
- The headline `scanBackend_covers` states the same fact at the backend's own
  `hasRange`, so a consumer that reasons about the concrete scan can cite it
  directly.
- `findRange_realizes` and the two realizability theorems give the lookup
  interface an inhabitant without importing the concrete lookup's definition into
  a proof that only needs the interface.

The NSS branch remains the consumer's separate contract, exactly as
`docs/planning/newuidmap-extern.md` records.
