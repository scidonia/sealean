# newuidmap authorization policy

This page is the normative record of the source-independent authorization policy for
`newuidmap`, as stated and proved in `Sealean/Newuidmap/Policy.lean` (namespace
`Sealean.Newuidmap`): the interval and identity vocabulary, the predicates `Covers`
and `Authorized`, an executable decision over interval endpoints with kernel-checked
soundness and completeness, the representability boundary of the 64-bit endpoint
arithmetic, the checked fixtures, and the axiom footprint of the thirty-one theorems.

The handoff `docs/planning/sealean-newuidmap-theory-handoff.md` splits the work into
three layers — policy, C source and representation, environment. This page is the
first of them: the C-layer theorems are stated against this policy, and the
environment contracts supply what the C layer cannot prove. The ordering of the
layers and the dependencies between them are in
`docs/planning/ROADMAP.newuidmap.md`.

## 1. Scope and boundary

The policy layer is a theory of half-open `Nat` intervals, a delegation list and one
mapping request. It makes no claim about the pinned shadow-utils text: it names no C
program, file, parser, syscall or kernel state, its only C-facing vocabulary being
the record view `CMapRange`, and it imports no other SeaLean module.

- **Interface.** `Covers`, `Authorized` and the executable decision are what the
  file-backend work (N8) and the verifier-composition work (N9) of the theory plan
  consume. N8 must establish `Covers` for the rows the backend accepts; N9 must
  establish `Authorized` for a row that reaches serialization.
- **`IdentitySnapshot`.** `{ uid : Nat, names : List String }` is the *already
  resolved* snapshot: the caller's numeric uid plus the stored owner names that
  resolve to that identity. `OwnerResolves snap d` is

  ```lean
  def OwnerResolves (snap : IdentitySnapshot) (d : Delegation) : Prop :=
    d.owner.uid = snap.uid ∧ d.owner.name ∈ snap.names
  ```

  the relation N8 must derive from its lookup. It is deliberately not equality of
  the owner record with the caller: both the numeric identity and the resolved-name
  membership must hold. The impostor fixture (same uid, a name the snapshot does
  not carry) shows the name conjunct discriminates on its own, and
  `not_ownerResolves_of_uid_ne` / `not_ownerResolves_of_name_not_mem` are the two
  elimination lemmas. The coverage test's owner condition is the uid half;
  `ownerResolves_uid` states it and `Covers.owner_uid` carries it through the
  quantifier.
- **Excluded.** No claim is made about arbitrary `/etc/subuid` text, about NSS
  plugin implementations, about credentials, target handles, syscalls or kernel
  application of a mapping, or about the `have_range` scan. Rows are taken as
  given; resolution is taken as done.
- **Module shape.** One file, importing exactly `Init.Omega`,
  `Init.Data.List.Lemmas` and `Init.Data.Nat.Lemmas`: no Mathlib, no Lake
  dependency, no added axiom. Five `Prop`-valued definitions (`InRange`,
  `MapRange.Mem`, `OwnerResolves`, `EndpointRepresentable`, `selfMap`) carry
  `attribute [reducible]`, because instance search does not unfold a plain `def`
  in Lean 4.35.0 and `decide` would not synthesize a `Decidable` instance for them.
  The annotation changes no declaration, binder, hypothesis or conclusion.

## 2. Vocabulary

| name | fields | reading |
| --- | --- | --- |
| `Principal` | `uid`, `name` | a resolved identity |
| `Delegation` | `owner`, `start`, `count` | a delegation row: the half-open interval `[start, start + count)` owned by `owner` |
| `MapRange` | `inside`, `outside`, `count` | one requested mapping row: inside ids from `inside`, outside ids from `outside`, `count` of each |
| `CMapRange` | `upper`, `lower`, `count` | the `struct map_range` view of one request row |

`MapRange.toC` and `MapRange.ofC` state the correspondence: the C `upper` field is
the inside id, the C `lower` field is the outside id, and `count` is shared.
`MapRange.mem_toC` relates the two readings: under `m.toC.lower ≤ u`, `m.Mem u` is
`u < m.toC.lower + m.toC.count`.

Membership is written in subtraction form:

```lean
def InRange (start count u : Nat) : Prop := start ≤ u ∧ u - start < count
def MapRange.Mem (m : MapRange) (u : Nat) : Prop := InRange m.outside m.count u
```

`u - start < count` is the form the decision evaluates, so a uid check never forms
a `start + count` term for that uid at all — neither a `Nat` sum nor a 64-bit one.
The addition form is available only as a lemma under the lower bound:
`mem_iff_sub {start count u} (h : start ≤ u)` gives
`(start ≤ u ∧ u < start + count) ↔ u - start < count`, and `InRange.iff_add`
gives `InRange start count u ↔ u < start + count`. Both need `start ≤ u`, and the
`Nat` reading of `u < start + count` agrees with a 64-bit reading only where
section 5's representability predicate holds.

The interval laws the rest of the module uses:

| theorem | statement |
| --- | --- |
| `InRange.pos` | `InRange start count u → 0 < count` |
| `InRange.start_mem` | `0 < count → InRange start count start` |
| `InRange.not_end` | `¬ InRange start count (start + count)`: the exclusive endpoint is not a member |

Half-openness is exactly `InRange.not_end`: the endpoint belongs to the next
interval, not to this one.

## 3. Policy: `Covers` and `Authorized`

```lean
def Covers (ds : List Delegation) (snap : IdentitySnapshot) (m : MapRange) : Prop :=
  ∀ u, m.Mem u → ∃ d ∈ ds, OwnerResolves snap d ∧ InRange d.start d.count u

def Authorized (ds : List Delegation) (snap : IdentitySnapshot) (m : MapRange) : Prop :=
  0 < m.count ∧ (Covers ds snap m ∨ (m.count = 1 ∧ m.outside = snap.uid))
```

`Covers` says every outside uid of the request is covered by *some* caller
delegation. It is not single-row containment: the file backend may authorize one
request from several rows, advancing to the next row when the request continues —
the backend behavior the handoff records, which is why a one-row predicate is too
strong. The module therefore states coverage over the whole request, and claims
nothing about the scan that produces the rows. A row for another principal
contributes no coverage, because `OwnerResolves` fails for it.

`Authorized` has three parts, and each is needed:

- **`0 < m.count` is a separate conjunct** because `Covers` is *vacuously true* on
  a zero-count request: `m.Mem u` is false for every `u`, so the quantifier holds
  with no delegation at all. `not_covers_nil` makes the dependency explicit — it
  needs `0 < m.count` as a hypothesis. Without the conjunct, an empty list would
  authorize an empty request.
- **`Covers ds snap m`** is the coverage branch.
- **`m.count = 1 ∧ m.outside = snap.uid`** is the singleton self-map branch of the
  pinned verifier rule. It does not imply coverage: the fixture `selfMapRange`
  (outside `1000`, count `1`, caller uid `1000`) satisfies `Authorized [] alice
  selfMapRange` while `¬ Covers [] alice selfMapRange` holds by `not_covers_nil`.
  The branch is an alternative to coverage, not a consequence of it.

Introduction and elimination: `Authorized.count_pos`, `Authorized.of_covers`
(from `0 < m.count` and `Covers`), `Authorized.selfMap` (from the two equalities).
`Covers.mono` is monotonicity in the row list: a sublist's coverage is coverage for
the superlist, which is how a caller may add unrelated rows without losing the
claim.

## 4. The endpoint-only decision

```lean
def coversPoint (snap : IdentitySnapshot) (d : Delegation) (u : Nat) : Bool :=
  decide (OwnerResolves snap d ∧ InRange d.start d.count u)

def pointCovered (ds : List Delegation) (snap : IdentitySnapshot) (u : Nat) : Bool :=
  ds.any (fun d => coversPoint snap d u)

def inTarget (m : MapRange) (e : Nat) : Bool :=
  decide (m.outside ≤ e ∧ e < m.outside + m.count)

def candidates (ds : List Delegation) (m : MapRange) : List Nat :=
  (m.outside :: ds.map (fun d => d.start + d.count)).filter (inTarget m)

def coversDecision (ds : List Delegation) (snap : IdentitySnapshot) (m : MapRange) : Bool :=
  (candidates ds m).all (pointCovered ds snap)

def selfMap (snap : IdentitySnapshot) (m : MapRange) : Prop :=
  m.count = 1 ∧ m.outside = snap.uid

def authorizedDecision (ds : List Delegation) (snap : IdentitySnapshot) (m : MapRange) : Bool :=
  decide (0 < m.count) && (coversDecision ds snap m || decide (selfMap snap m))
```

The candidate list is the request's first uid followed by every row's exclusive
endpoint `d.start + d.count`, filtered into the request's outside interval. Its
extent is bounded by the number of rows, not by the number of uids:
`length_candidates_le ds m` gives `(candidates ds m).length ≤ ds.length + 1`, so the
decision never enumerates the `count` uids of the request. `mem_candidates_iff`
states membership exactly: `e ∈ candidates ds m` iff `e` is the request start or
some row's exclusive endpoint, `m.outside ≤ e`, and `e < m.outside + m.count`.

**Soundness.** If the request start and every row endpoint inside the request are
covered, then every uid of the request is covered. The argument is an induction
that establishes `coversDecision_sound`'s content as
`pointCovered ds snap (m.outside + j)` for every `j < m.count`. The zero case is the
`m.outside` candidate. In the successor case, the row covering the predecessor
either still covers the next uid, or ends exactly at it; in the second case that
endpoint is a candidate and the candidate check supplies a (possibly different)
covering row. **Completeness** is direct: every candidate is a member of
the request's outside interval, and `Covers` supplies a covering row for it.
`pointCovered_iff` is the bridge between the boolean test and the existential:

```lean
theorem pointCovered_iff {ds : List Delegation} {snap : IdentitySnapshot} {u : Nat} :
    pointCovered ds snap u = true ↔
      ∃ d ∈ ds, OwnerResolves snap d ∧ InRange d.start d.count u
```

**Correctness of the pair.** `coversDecision_iff` and `authorizedDecision_iff`
state the two directions for each decision:

| theorem | statement |
| --- | --- |
| `coversDecision_sound` | `coversDecision ds snap m = true → Covers ds snap m` |
| `coversDecision_complete` | `Covers ds snap m → coversDecision ds snap m = true` |
| `coversDecision_iff` | `coversDecision ds snap m = true ↔ Covers ds snap m` |
| `authorizedDecision_sound` | `authorizedDecision ds snap m = true → Authorized ds snap m` |
| `authorizedDecision_complete` | `Authorized ds snap m → authorizedDecision ds snap m = true` |
| `authorizedDecision_iff` | `authorizedDecision ds snap m = true ↔ Authorized ds snap m` |

**Rejection.** Two theorems pin the negative outcomes by name rather than leaving
them to the equivalence: `authorizedDecision_rejects_zero` (`m.count = 0` gives
`authorizedDecision ds snap m = false`, whatever the rows) and
`authorizedDecision_rejects_uncovered` (`0 < m.count`, `coversDecision ds snap m =
false` and `¬ selfMap snap m` give `false`). A zero count and an uncovered request
that is not the self-map therefore each have a named `false` result, and the
self-map's `true` result is a fixture in section 6.

## 5. No-overflow arithmetic

```lean
def u64Max : Nat := 2 ^ 64 - 1
def EndpointRepresentable (start count : Nat) : Prop := start + count ≤ 2 ^ 64
def addULong (a b : Nat) : Nat := (a + b) % 2 ^ 64
def lastUid (start count : Nat) : Nat := start + count - 1
```

`EndpointRepresentable start count` is the admission predicate for an endpoint:
`start + count ≤ 2 ^ 64`, so the last uid `start + count - 1` fits a 64-bit uid and
the sum `start + count` is exact in `Nat`. The boundary is exact and inclusive:

- **`start + count = 2 ^ 64` is representable**, with last uid `2 ^ 64 - 1`. That is
  the `nearMax` fixture: `start = 2 ^ 64 - 1`, `count = 1`,
  `EndpointRepresentable nearMax 1` holds and `lastUid nearMax 1 = nearMax`. A row
  starting past that last representable uid is not admitted:
  `¬ EndpointRepresentable (2 ^ 64) 1`.
- **`lastUid` needs `0 < count`** to be read as the last uid; on `count = 0` the
  expression names `start - 1` in `Nat`, which is not a member of the empty
  interval. `lastUid_succ hc` states
  the relation that matters, `lastUid start count + 1 = start + count` for
  `0 < count`: the exclusive endpoint is available in `Nat` without forming
  `last + 1` on a bounded type.
- **`lastUid` does not lose precision under admission.** `lastUid_le_u64Max` gives
  `lastUid start count ≤ u64Max`, `lastUid_lt_two_pow` gives
  `lastUid start count < 2 ^ 64`, and `lastUid_mod64` gives
  `lastUid start count % 2 ^ 64 = lastUid start count` — the `Nat` value is the
  64-bit value.
- **`addULong` is the 64-bit wrap model, not the decision's arithmetic.** Its
  witness `addULong (2 ^ 64 - 1) 1 = 0` is why the decision must never compute
  `last + 1`: on an unrepresentable row that addition wraps to a small uid.

The decision itself uses the subtraction membership of section 2 and the `Nat`
exclusive endpoint of section 4, so it is well defined for every row, representable
or not. Two consequences are worth stating separately:

- The decision claims nothing about the exclusive endpoint fitting a 64-bit uid.
  Representability is what a C-facing layer must discharge per row; the policy
  lemmas that mention it (`lastUid_le_u64Max`, `lastUid_lt_two_pow`,
  `lastUid_mod64`) take it as a hypothesis, and no policy theorem asserts it for an
  arbitrary row.
- A sum that appears inside the decision is a `Nat` sum, which does not wrap. The
  only wrapping operation in the module is `addULong`, and nothing in the decision
  calls it.

## 6. Checked fixtures

Every row below is a kernel-checked `example` in `Sealean/Newuidmap/Policy.lean`,
closed by `decide` or by applying a named theorem. None is a sampled test: the
kernel checks the proposition itself, for the exact concrete values.

Caller `alice` is uid `1000` with names `["alice"]`; `aliceRow start count` is a
row owned by that principal.

| fixture | values | checked proposition |
| --- | --- | --- |
| adjacent two-row cover | `adjacentMap` outside `100`, count `2`; `adjacentRows` `[100/1, 101/1]` | `coversDecision adjacentRows alice adjacentMap = true`, and `Covers adjacentRows alice adjacentMap` by `coversDecision_sound` |
| three-row cover | `threeRowMap` outside `200`, count `3`; `threeRowRows` `[200/1, 201/1, 202/1]` | `coversDecision threeRowRows alice threeRowMap = true`, and `Authorized threeRowRows alice threeRowMap` |
| gapped rows | `gappedMap` outside `300`, count `3`; `gappedRows` `[300/1, 302/1]`, uid `301` uncovered | `gappedMap.Mem 301`; `pointCovered gappedRows alice 301 = false`; `¬ ∃ d ∈ gappedRows, OwnerResolves alice d ∧ InRange d.start d.count 301`; `coversDecision gappedRows alice gappedMap = false`; `¬ Covers gappedRows alice gappedMap` |
| self-map, empty delegations | `selfMapRange` inside and outside `1000`, count `1`, caller uid `1000`, row list `[]` | `authorizedDecision [] alice selfMapRange = true`; `Authorized [] alice selfMapRange`; and `¬ Covers [] alice selfMapRange` |
| foreign owner | `bob` uid `1001`; `[bobRow 100 2]` against `adjacentMap` | `coversDecision [bobRow 100 2] alice adjacentMap = false`; `¬ Covers [bobRow 100 2] alice adjacentMap` |
| impostor name | `impostorRow` owner uid `1000`, name `"mallory"`, start `100`, count `2` | `¬ OwnerResolves alice impostorRow`; `coversDecision [impostorRow] alice adjacentMap = false` |
| zero count | `zeroMapRange` outside `100`, count `0`; row `[aliceRow 100 1]` | `authorizedDecision [aliceRow 100 1] alice zeroMapRange = false` by `authorizedDecision_rejects_zero` |
| near-max representable | `nearMax = 2 ^ 64 - 1` | `EndpointRepresentable nearMax 1`; `lastUid nearMax 1 = nearMax` |
| unrepresentable endpoint | start `2 ^ 64`, count `1` | `¬ EndpointRepresentable (2 ^ 64) 1` |
| 64-bit wrap | `addULong` | `addULong nearMax 1 = 0` |

The gapped and impostor fixtures are negative in two ways: the decision returns
`false`, and the corresponding `Prop`-level negation is proved, so neither verdict
rests on the executable path alone.

## 7. Theorem groups and axiom footprint

Thirty-one theorems, all kernel-checked, none with `sorryAx`. The footprint below is
per theorem, as reported by `#print axioms`. `Classical.choice` enters through the
classical case split on whether a covering row still covers the successor uid in the
soundness induction: it is reported on `coversDecision_sound` and on the three
theorems that consume it, `coversDecision_iff`, `authorizedDecision_sound` and
`authorizedDecision_iff`.

| group | theorems | footprint |
| --- | --- | --- |
| interval vocabulary and C view | `mem_iff_sub`, `InRange.iff_add`, `InRange.pos`, `InRange.start_mem`, `InRange.not_end`, `MapRange.mem_toC` | `InRange.pos` none; `InRange.not_end` `propext`; the rest `propext`, `Quot.sound` |
| owner resolution | `ownerResolves_uid`, `ownerResolves_name`, `not_ownerResolves_of_uid_ne`, `not_ownerResolves_of_name_not_mem` | none |
| `Covers` | `Covers.owner_uid`, `Covers.mono`, `not_covers_nil` | first two none; `not_covers_nil` `propext`, `Quot.sound` |
| `Authorized` | `Authorized.count_pos`, `Authorized.of_covers`, `Authorized.selfMap` | first two none; `Authorized.selfMap` `propext`, `Quot.sound` |
| representability | `lastUid_le_u64Max`, `lastUid_lt_two_pow`, `lastUid_mod64`, `lastUid_succ` | `propext`, `Quot.sound` |
| decision core | `pointCovered_iff`, `mem_candidates_iff`, `length_candidates_le` | first two `propext`, `Quot.sound`; `length_candidates_le` `propext` |
| coverage decision | `coversDecision_sound`, `coversDecision_complete`, `coversDecision_iff` | `_sound` and `_iff` `propext`, `Quot.sound`, `Classical.choice`; `_complete` `propext`, `Quot.sound` |
| authorized decision and rejection | `authorizedDecision_sound`, `authorizedDecision_complete`, `authorizedDecision_iff`, `authorizedDecision_rejects_zero`, `authorizedDecision_rejects_uncovered` | `_sound` and `_iff` `propext`, `Quot.sound`, `Classical.choice`; `_complete` and `_rejects_zero` `propext`, `Quot.sound`; `_rejects_uncovered` `propext` |

Every reported axiom is one of `propext`, `Classical.choice`, `Quot.sound`. Counted
by class: nine theorems depend on no axiom, three on `propext` alone
(`InRange.not_end`, `length_candidates_le`, `authorizedDecision_rejects_uncovered`),
fifteen on `propext` and `Quot.sound`, and four additionally on `Classical.choice`
(`coversDecision_sound`, `coversDecision_iff`, `authorizedDecision_sound`,
`authorizedDecision_iff`).

`Sealean/Checks.lean` together with `tests/checks/axioms.sh` is the repository's
pre-existing axiom gate and is unchanged by this layer: it re-elaborates
`Sealean/Checks.lean`, requires an axiom report, rejects a named axiom outside the
three, and rejects `sorryAx`. That gate does not name the new module's theorems, so
the policy layer adds its own census: `tests/newuidmap/policy/Check.lean` holds one
`#print axioms` line per theorem above, and `tests/newuidmap/policy/run.sh` builds
the module, elaborates the census file, and enforces three conditions — a report
for every named theorem, every reported axiom within the allowed three, and no
`sorryAx`. The census file holds one `#print axioms` line per theorem, so each
named theorem reports once; the script checks the names and the axiom sets. The
census covers all thirty-one theorems, including those that report no axioms.

## 8. Reproduction

The toolchain is the pinned Lean 4.35.0 of `lean-toolchain`, built from the
repository root:

```bash
lake build
bash tests/newuidmap/policy/run.sh
```

When the pinned toolchain's `lake` is not the default one on `PATH`, name it
instead (the same `LAKE` hook `tests/checks/axioms.sh` uses):

```bash
LAKE="$HOME/.elan/bin/lake" bash tests/newuidmap/policy/run.sh
```

`lake build` compiles the module through the `Sealean` library globs of
`lakefile.toml`; no `lakefile.toml` change is needed to include it. `run.sh` locates
the repository root itself and may be invoked from anywhere; it builds
`Sealean.Newuidmap.Policy`, elaborates `tests/newuidmap/policy/Check.lean`, prints
the census, and exits nonzero on a missing report, an unexpected axiom, or
`sorryAx`. The script honours `LAKE` when set; otherwise it prefers an
`elan` install's `lake` when that file is executable and falls back to `lake` from
`PATH`. The script is not wired into `lake build`, because the `Sealean` globs cover
the library modules only, so the census is an explicit step.
