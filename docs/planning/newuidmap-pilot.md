# newuidmap pilot composition

This page is the normative record of the pilot composition, as modelled and
proved in `Sealean/Newuidmap/Pilot.lean` (namespace `Sealean.Newuidmap`): the
local-file backend's authority — the `have_range` scan over a coherent snapshot
— and the write request at the `write_full` boundary, joined in one theorem. The
pilot bundle is built from the file scan's own soundness, so a `have_sub_uids`
answer is the stored-row scan's answer; `pilot_compose` then carries a request
whose every parsed row the scan grants through `verifyInputs`, through the
request buffer, to the boundary's pre/post and its call step. Three closed
witnesses instance the general result at a granted write, the singleton
self-map and a gapped rejection. The module's census is nineteen `#print
axioms` reports, and its receipt fixes the toolchain and the compiled artifacts.

The handoff `docs/planning/sealean-newuidmap-theory-handoff.md` splits the work
into three layers — policy, C source and representation, environment. This page
composes the layers already landed: it consumes the file backend of
`docs/planning/newuidmap-file.md` (N8), the verifier composition of
`docs/planning/newuidmap-verify.md` (N9) and the write request of
`docs/planning/newuidmap-write.md` (N10), with the parser of
`docs/planning/newuidmap-conversion.md` (N2) and the authorization vocabulary of
`docs/planning/newuidmap-policy.md` (N1) reached through them. The ordering of
the layers is in `docs/planning/ROADMAP.newuidmap.md`; N11 is the W4 pilot
composition.

## 1. Scope and boundary

The composition is one Lean chain over the repository's definitions. It is not
an execution of the pinned C.

- **A Lean composition, not an executed program.** Every theorem below is a
  proposition about total Lean functions over `Mem`, `Kernel` and `Step`.
  Nothing here claims that `src/newuidmap.c` compiles to these definitions, that
  an admitted `Program` reaches this state, that the kernel applies the mapping,
  or that a target file received any bytes.
- **The chain ends at the model's `write_full` `Step`.** The last conjunct of
  `pilot_compose` is the semantics' call step of `write_full` with the verified
  buffer, the verified count and the caller's descriptor. No admitted `Program`,
  no compilation of the pinned C to these definitions, no target-file write and
  no capability transition is claimed.
- **The file backend's authority is the model's `scan`/`findRange` over a
  `SnapshotCoherent` store.** `pilotVerifier` is `Verifier.ofFile` at the
  concrete `FileBackend.scan`, and its `sound` field is N8's
  `scanBackend_sound`. The authority statement is therefore about the model's
  lookup loop, not about `lib/subordinateio.c` executing this recursion.
- **The dependency pages keep their own boundaries.** This page neither repeats
  nor withdraws the separate boundary statements of
  `docs/planning/newuidmap-file.md` §1, `docs/planning/newuidmap-verify.md` §1
  and `docs/planning/newuidmap-write.md` §1 and §9. In particular, the tie from
  `src/newuidmap.c` to these definitions is made by no page of this chain: this
  composition starts at the model's parser input and ends at the model's call
  step.
- **No C module is imported.** Nothing under `Sealean/C/` is imported, and no
  admitted `Program` is a hypothesis. The imported modules' declarations —
  `FileBackend.scan`, `Verifier.ofFile`, `verifyInputs`, `newuidmapWrite`,
  `writeFullKernel` and their lemmas — are the composition's inputs.
- **Requested bytes, not written bytes.** The byte conjuncts are about the
  buffer the caller hands to `write_full`. No bytes are claimed to have reached
  a target file, and the `-1` prefix case outside `Mem` is not modelled, as
  `docs/planning/newuidmap-write.md` records.
- **One store, one allocation.** The instance bundles are fixed fixtures over
  the policy module's `alice` snapshot; no theorem quantifies over an arbitrary
  admitted delegation file.
- **The self-map is not file-authorized.** The policy's second branch is
  independent of the store, and the module records the separation as facts
  rather than absorbing it into the file-authority claim.

## 2. The model

The pilot bundle is a `Verifier` built from the file scan:

```lean
def pilotVerifier (snap : IdentitySnapshot) (rows : List Delegation) (owner : String)
    (hcoh : SnapshotCoherent rows snap) (howner : owner ∈ snap.names) : Verifier :=
  Verifier.ofFile snap owner (FileBackend.scan snap rows) (scanBackend_sound hcoh) howner
```

`Verifier` has six fields: `snap`, `nss`, `file`, `owner`, `rows` and `sound`.
`Verifier.ofFile` sets `nss := none`, `file := FileBackend.scan snap rows`,
`rows := file.rows` and discharges `sound` from `scanBackend_sound hcoh` together
with `howner`. The four projections are the module's second theorem:

```lean
theorem pilotVerifier_fields (snap : IdentitySnapshot) (rows : List Delegation)
    (owner : String) (hcoh : SnapshotCoherent rows snap) (howner : owner ∈ snap.names) :
    (pilotVerifier snap rows owner hcoh howner).rows = rows ∧
      (pilotVerifier snap rows owner hcoh howner).snap = snap ∧
      (pilotVerifier snap rows owner hcoh howner).file = FileBackend.scan snap rows ∧
      (pilotVerifier snap rows owner hcoh howner).nss = none
```

The `nss := none` projection is what selects the file branch: `haveSubUids none
file owner start count` reduces to `file.hasRange owner start count` by N5's
`haveSubUids_file`, so the check consults the scan and nothing else. The
`rows := rows` and `snap := snap` projections are what let the request theorems
report authorization at the store and the snapshot rather than at the bundle's
fields; the two are used by rewriting, not re-proved.

The two coherent fixtures are the policy module's snapshot and rows:

```lean
def alice : IdentitySnapshot := { uid := 1000, names := ["alice"] }
def aliceRow (start count : Nat) : Delegation :=
  { owner := { uid := 1000, name := "alice" }, start, count }
def coverRows : List Delegation := [aliceRow 100 2, aliceRow 102 2]
def gappedRows : List Delegation := [aliceRow 300 1, aliceRow 302 1]
```

`pilot_coverRows_coherent` and `pilot_gapped_coherent` discharge
`SnapshotCoherent` for the two stores by deciding each stored row's owner name
and uid against `alice`. Coherence is not empty-list vacuity: `coverRows` and
`gappedRows` each hold two rows, and the gapped store decides two rows.

The four instance definitions:

```lean
def pilotTwoRow : Verifier :=
  pilotVerifier alice coverRows "alice" pilot_coverRows_coherent (by decide)

def pilotGapped : Verifier :=
  pilotVerifier alice gappedRows "alice" pilot_gapped_coherent (by decide)

def selfMapInputs : RowInputs := ⟨['1','0','0','0'], ['1','0','0','0'], ['1']⟩

def gapInputs : RowInputs := ⟨['3','0','0'], ['3','0','0'], ['3']⟩
```

`pilotTwoRow` is the granting bundle over `coverRows`, `pilotGapped` the bundle
over the store with the interior gap, `selfMapInputs` parses to `⟨1000, 1000,
1⟩` and `gapInputs` to `⟨300, 300, 3⟩`. The bundles are definitions, not
theorems, so they carry no proof content of their own beyond the coherence
lemmas they consume.

## 3. The file-authority layer

The interval-level statement is N8's and is cited, not restated:
`scanBackend_covers` takes `SnapshotCoherent rows snap`, `owner ∈ snap.names`
and `(FileBackend.scan snap rows).hasRange owner start count = true`, and
concludes `Covers rows snap ⟨0, start, count⟩`. Restating it with the same
binders would add nothing.

What the module adds is the row-level composition at the policy predicate. The
first half is the positivity, which is a consequence of the scan's zero rule
rather than a hypothesis: `scanBackend_zero` says the scan answers `false` at a
zero count, so a positive answer forces `0 < r.count`. The second half is N1's
`Authorized.of_covers` at `r.toMap`:

```lean
theorem pilot_file_authorized {snap : IdentitySnapshot} {rows : List Delegation}
    {owner : String} (hcoh : SnapshotCoherent rows snap) (howner : owner ∈ snap.names)
    {r : ParsedRow}
    (hgrant : (FileBackend.scan snap rows).hasRange owner r.lower r.count = true) :
    Authorized rows snap r.toMap
```

The `toMap`/`Covers` bridge is the column identity. `ParsedRow.toMap` reads the
C record as `{ inside := r.upper, outside := r.lower, count := r.count }`, and
`Covers` and `MapRange.Mem` read only `outside` and `count`:

```lean
def Covers (ds : List Delegation) (snap : IdentitySnapshot) (m : MapRange) : Prop :=
  ∀ u, m.Mem u → ∃ d ∈ ds, OwnerResolves snap d ∧ InRange d.start d.count u

def Authorized (ds : List Delegation) (snap : IdentitySnapshot) (m : MapRange) : Prop :=
  0 < m.count ∧ (Covers ds snap m ∨ (m.count = 1 ∧ m.outside = snap.uid))
```

So `m.Mem u` at `r.toMap` is `InRange r.lower r.count u`, which is exactly the
interval the scan was asked about, and `Covers`' existential is over the store's
own rows. The request path reads the same correspondence backwards: N10's
`ParsedRow.toC` fills `upper`, `lower`, `count` in that order, and
`MapRange.ofC` restores them, so a swapped column would format a different
mapping without changing any parser or scan statement. The identity is
load-bearing on both sides and is what makes the authorization conjunct of
section 5 read at the store's rows.

The theorem's non-vacuity is twofold. Its positivity rests on the zero rule, so
a backend that answered `true` on the empty interval would falsify it; and its
conclusion is a policy `Authorized`, so a `toMap` that exchanged `upper` and
`lower` would move the authorized interval and falsify the theorem's use in the
witnesses.

## 4. The request layer

The acceptance composition takes an arbitrary bundle and a request whose every
parsed row the file scan grants:

```lean
theorem pilot_inputs_of_scan {snap : IdentitySnapshot} {rows : List Delegation}
    {owner : String} (hcoh : SnapshotCoherent rows snap) (howner : owner ∈ snap.names)
    {is : List RowInputs} {rs : List ParsedRow} (hparse : parseRows is = some rs)
    (hgrant : ∀ r ∈ rs, (FileBackend.scan snap rows).hasRange owner r.lower r.count = true) :
    verifyInputs (pilotVerifier snap rows owner hcoh howner) is = some rs
```

The proof is N9's `verifyInputs_some_iff`: `hparse` supplies the parse result,
and each row's `verifyRange` is true by its positive disjunct. The file branch
is rewritten to the scan by `haveSubUids_file`, `hgrant` supplies the `true`,
and the nonzero count comes from `parseRows_sound`. This is the direction the
pilot needs: an acceptance produced from the per-row scan hypothesis.

The accepted request then issues the write request:

```lean
theorem pilot_accepted_request {v : Verifier} {is : List RowInputs} {rs : List ParsedRow}
    {m : Mem} (hv : verifyInputs v is = some rs) (hm : Mem.nextFresh m = true) {fd : Nat} :
    ∃ buf m',
      newuidmapWrite v is m = .request rs buf m' ∧
      BytesAt m' buf 0 (requestBytes rs) ∧
      Mem.InitializedRange m' buf 0 (requestBytes rs).length ∧
      decode (requestBytes rs) = some (RowsToC rs) ∧
      (∀ c ∈ RowsToC rs, Authorized v.rows v.snap (MapRange.ofC c)) ∧
      (writeFullKernel buf 0 (requestBytes rs).length 0).pre
          [.int (fd : Int), .ptr buf 0, .int ((requestBytes rs).length : Int)] m' = true ∧
      (writeFullKernel buf 0 (requestBytes rs).length 0).post
          [.int (fd : Int), .ptr buf 0, .int ((requestBytes rs).length : Int)]
          m' (.int 0) m'
```

The theorem is stated at an arbitrary `Verifier`, so it is not a weakened copy
of the headline. It is the produce-direction form of N10's
`writeRequest_authorized`, which inverts a `.request` result; here the
acceptance is the input and the request, the bytes and the boundary facts are
the output. Boundedness is not a hypothesis: `rowsBounded_toC_of_parseRows`
derives `RowsBounded (RowsToC rs)` from the parse equation inside the proof,
which is what makes `newuidmapWrite_requested` applicable. The `pre`/`post`
pair is N10's `writeRequest_post` at `res = 0`; the `Authorized` conjunct is at
the bundle's `rows` and `snap`, which the pilot then rewrites to the concrete
store.

## 5. The pilot theorem

`pilot_compose` is the item's headline:

```lean
theorem pilot_compose {snap : IdentitySnapshot} {rows : List Delegation} {owner : String}
    {is : List RowInputs} {rs : List ParsedRow}
    (hcoh : SnapshotCoherent rows snap) (howner : owner ∈ snap.names)
    (hparse : parseRows is = some rs)
    (hgrant : ∀ r ∈ rs, (FileBackend.scan snap rows).hasRange owner r.lower r.count = true)
    {m : Mem} (hm : Mem.nextFresh m = true) {fd : Nat}
    (env : Env) (dest : Option VarName) (k : Cont) :
    verifyInputs (pilotVerifier snap rows owner hcoh howner) is = some rs ∧
      ∃ buf m',
        newuidmapWrite (pilotVerifier snap rows owner hcoh howner) is m = .request rs buf m' ∧
        BytesAt m' buf 0 (requestBytes rs) ∧
        Mem.InitializedRange m' buf 0 (requestBytes rs).length ∧
        decode (requestBytes rs) = some (RowsToC rs) ∧
        (∀ c ∈ RowsToC rs, Authorized rows snap (MapRange.ofC c)) ∧
        (writeFullKernel buf 0 (requestBytes rs).length 0).pre
            [.int (fd : Int), .ptr buf 0, .int ((requestBytes rs).length : Int)] m' = true ∧
        (writeFullKernel buf 0 (requestBytes rs).length 0).post
            [.int (fd : Int), .ptr buf 0, .int ((requestBytes rs).length : Int)]
            m' (.int 0) m' ∧
        Step ⟨env, m',
            .extern (writeFullVerified buf 0 (requestBytes rs).length 0 (Or.inl rfl))
              [.const (.int (fd : Int)) .i32, .const (.ptr buf 0) (.ptr .void),
                .const (.int ((requestBytes rs).length : Int)) .u64] dest, k⟩
          (finish (bindDest env dest (.int 0)) m' k)
```

Reading the conjuncts in order:

- `verifyInputs … = some rs` is section 4's acceptance at the concrete bundle,
  with the parsed list bound to the parser's output. There is no other list
  between parse and commit.
- `.request rs buf m'` is N10's request constructor at that verified list; the
  buffer and heap are existentially bound.
- `BytesAt` and `Mem.InitializedRange` bind the window: every cell of length
  `(requestBytes rs).length` holds the encoded byte, and the initialized prefix
  covers exactly that length.
- `decode (requestBytes rs) = some (RowsToC rs)` is the serializer's round trip,
  so the window's bytes decode to exactly the verified rows.
- `∀ c ∈ RowsToC rs, Authorized rows snap (MapRange.ofC c)` is the
  authorization half at the store and the snapshot. It is literally the bundle's
  conjunct after `pilotVerifier_fields` rewrites `v.rows` to `rows` and `v.snap`
  to `snap`; this rewrite is the point of the pilot bundle.
- The `pre` and `post` are N10's boundary facts at `res = 0`, with the
  request's own descriptor, buffer, offset and count.
- The `Step` is the effectful extern rule at `writeFullVerified buf 0 length 0
  (Or.inl rfl)`: the call step, binding `.int 0`, leaving the heap unchanged.

The five hypotheses are not removable:

- `hcoh` and `howner` are not proof hypotheses of the composition but arguments
  to `pilotVerifier`; without them `Verifier.ofFile`'s `sound` field — and hence
  the bundle — cannot be built.
- `hparse` binds the committed list to the parser. Without it the acceptance and
  the boundedness transfer have no list to speak about.
- `hgrant` is the file-authority hypothesis: every parsed row's `(lower, count)`
  interval is answered positively by the scan. `findRange` is total and computed
  by well-founded recursion, so `hgrant` is a hypothesis about a function, not a
  `decide`-able fact; the witnesses discharge it by proving the scan's answer.
- `hm` is the allocator's freshness premise, which excludes the `allocFailure`
  branch.
- `fd`, `env`, `dest` and `k` parameterize the boundary call. The `Step`
  conjunct needs no extra hypothesis because `writeFullVerified` carries its own
  `res = 0 ∨ res = -1` witness as `Or.inl rfl`.

Boundedness is not in the list because section 4 derives it from `hparse`.

## 6. The three witnesses

Each witness is a closed `∃`-statement with no hypotheses, and each instantiates
the general result rather than restating it:

| witness | what it instantiates | the exact fact a weakening would break |
| --- | --- | --- |
| `pilot_write_witness` | `pilotTwoRow` on `[row100, row102]` at `Mem.empty` | drop either row from `hgrant` and that row's `verifyRange` is unproved, so the `.request` is unreachable; the store holds two rows, so the grant is not the empty universal |
| `pilot_selfmap_request` | `pilotTwoRow` on `[selfMapInputs]` at `Mem.empty` | move the self-map branch behind a positive `have_sub_uids` answer and the `Authorized` conjunct is false at `¬ Covers … selfMapRange`; swap `outside` for `inside` in the self-map test and `outside = snap.uid` fails |
| `pilot_reject_gapped` | `pilotGapped` on `[gapInputs]` at `Mem.empty` | replace `gappedRows` with `coverRows` and the request is granted; drop the interior gap so the store is `[aliceRow 300 3]` and the walk accepts; the store holds rows at both endpoints, so the refusal is not an empty store |

The write witness:

```lean
theorem pilot_write_witness :
    ∃ buf m',
      newuidmapWrite pilotTwoRow [row100, row102] Mem.empty =
          .request [parsedRow100, parsedRow102] buf m' ∧
      BytesAt m' buf 0 (requestBytes [parsedRow100, parsedRow102]) ∧
      Mem.InitializedRange m' buf 0 (requestBytes [parsedRow100, parsedRow102]).length ∧
      decode (requestBytes [parsedRow100, parsedRow102]) =
        some (RowsToC [parsedRow100, parsedRow102]) ∧
      (∀ c ∈ RowsToC [parsedRow100, parsedRow102],
        Authorized coverRows alice (MapRange.ofC c)) ∧
      (writeFullKernel buf 0 (requestBytes [parsedRow100, parsedRow102]).length 0).pre
          [.int (1 : Int), .ptr buf 0,
            .int ((requestBytes [parsedRow100, parsedRow102]).length : Int)] m' = true ∧
      (writeFullKernel buf 0 (requestBytes [parsedRow100, parsedRow102]).length 0).post
          [.int (1 : Int), .ptr buf 0,
            .int ((requestBytes [parsedRow100, parsedRow102]).length : Int)]
          m' (.int 0) m'
```

Its grant conjunct is `pilot_coverRows_grant`: both parsed rows' intervals are
answered `true` by the scan, and the scan is complete at `coverRows alice`'s
covers facts, which are decided on the concrete store. The witness carries the
boundary facts for `fd = 1`.

The self-map witness:

```lean
theorem pilot_selfmap_request :
    ∃ buf m',
      newuidmapWrite pilotTwoRow [selfMapInputs] Mem.empty =
          .request [⟨1000, 1000, 1⟩] buf m' ∧
      BytesAt m' buf 0 (requestBytes [⟨1000, 1000, 1⟩]) ∧
      decode (requestBytes [⟨1000, 1000, 1⟩]) = some (RowsToC [⟨1000, 1000, 1⟩]) ∧
      Authorized coverRows alice selfMapRange ∧
      ¬ Covers coverRows alice selfMapRange ∧
      (FileBackend.scan alice coverRows).hasRange "alice" 1000 1 = false ∧
      (writeFullKernel buf 0 (requestBytes [⟨1000, 1000, 1⟩]).length 0).pre
          [.int (1 : Int), .ptr buf 0,
            .int ((requestBytes [⟨1000, 1000, 1⟩]).length : Int)] m' = true ∧
      (writeFullKernel buf 0 (requestBytes [⟨1000, 1000, 1⟩]).length 0).post
          [.int (1 : Int), .ptr buf 0,
            .int ((requestBytes [⟨1000, 1000, 1⟩]).length : Int)]
          m' (.int 0) m'
```

`pilot_scan_selfmap` supplies the scan's `false` answer, and `¬ Covers coverRows
alice selfMapRange` is proved from the store's two rows. The `Authorized`
conjunct is therefore the policy's second branch alone: the singleton is
accepted despite the file scan refusing it, and nothing on this page claims the
scan authorizes it.

The rejection witness is section 7's `pilot_reject_gapped`.

## 7. Rejection and the frontier walk

The rejection theorem is stated at a parsed list with one refused row that the
self-map cannot admit:

```lean
theorem pilot_rejected {snap : IdentitySnapshot} {rows : List Delegation} {owner : String}
    (hcoh : SnapshotCoherent rows snap) (howner : owner ∈ snap.names)
    {is : List RowInputs} {rs : List ParsedRow} (hparse : parseRows is = some rs)
    (hmiss : ∃ r ∈ rs,
      (FileBackend.scan snap rows).hasRange owner r.lower r.count = false ∧
        ¬ (r.count = 1 ∧ r.lower = snap.uid))
    (m : Mem) :
    newuidmapWrite (pilotVerifier snap rows owner hcoh howner) is m = .rejected ∧
      ¬ WriteResult.IsRequest
        (newuidmapWrite (pilotVerifier snap rows owner hcoh howner) is m)
```

The refused row's `verifyRange` is false by the negative disjunct: the scan
answered `false` and the self-map's `count = 1` and `lower = snap.uid` both
fail, which is the explicit miss hypothesis. `verifyInputs_none_iff` then gives
a `none` acceptance, and N10's `newuidmapWrite_rejected` and
`writeRequest_rejected` give the rejection and the negation. The miss hypothesis
is not removable: without it the row could be admitted by the self-map branch,
as the previous witness shows.

The scan's own refusal is a concrete frontier walk:

```lean
theorem pilot_scan_gapped :
    (FileBackend.scan alice gappedRows).hasRange "alice" 300 3 = false
```

`haveRange` at a nonzero count is `scan` over `300 … 302`. The lookup at `300`
answers `aliceRow 300 1`, whose last uid is `300`, which does not reach `302`,
so `scan_advance` moves the frontier to `301`. At `301` the exact-name pass and
the uid pass both answer `none` — no stored row contains `301` — so `scan_none`
gives `false`. The refusal is a walk of one step, not an empty store: the store
holds `aliceRow 300 1` and `aliceRow 302 1`, so rows exist at both requested
endpoints and the gap is the interior uid `301`.

`pilot_scan_selfmap` is the contrast: at `alice coverRows` the lookup at `1000`
answers `none` in both passes and the scan is `false` with no advance. The two
negative scan facts are thus different failures, and section 6's rejection
witness pairs with the walk one.

The four private lookup lemmas are what make the walk's equations provable.
`firstRow_head` reads the head answer at a satisfied predicate; `firstRow_none`
proves the lookup answers nothing when no row satisfies the predicate;
`firstRow_head_row` packages the head answer with `r.row = d`, which is what
`scan_advance`'s side condition needs; and
`findRange_some_of_firstRow_some` lifts the exact-name answer through
`findRange`. They are `private`, so the census stays at nineteen.

## 8. Census and footprint

`tests/newuidmap/pilot/Check.lean` prints one `#print axioms` report for each of
the nineteen public declarations — five definitions (three of them carrying
proof content in their values) and fourteen theorems — and
`tests/newuidmap/pilot/run.sh` requires exactly one report per name and a total
of nineteen. Every reported
axiom is inside the repository's allowed set, and no report names `sorryAx`.
The observed footprint is:

| footprint | count | declarations |
| --- | ---: | --- |
| none | 2 | `selfMapInputs`, `gapInputs` |
| `[propext]` | 2 | `pilot_coverRows_coherent`, `pilot_gapped_coherent` |
| `[propext, Quot.sound]` | 10 | `pilotVerifier`, `pilotTwoRow`, `pilotGapped`, `pilotVerifier_fields`, `pilot_scan_selfmap`, `pilot_scan_gapped`, `pilot_file_authorized`, `pilot_inputs_of_scan`, `pilot_rejected`, `pilot_reject_gapped` |
| `[propext, Classical.choice, Quot.sound]` | 5 | `pilot_coverRows_grant`, `pilot_accepted_request`, `pilot_compose`, `pilot_write_witness`, `pilot_selfmap_request` |

`Classical.choice` is recorded as observed, not claimed absent: the module text
has no `Classical.` call and no `by_contra`. The dependency is inherited from
the imported library lemmas and from `omega`, and it is inside the allowed set,
which is the set the gate checks.

`Check.lean` also carries seven `#guard` rows. They are executable observations,
not kernel evidence; `#guard`/`decide` cannot evaluate `scan`, `findRange`,
`haveRange` or any `verifyInputs` whose check reaches the scan, because the loop
is well-founded recursion. The seven rows are parse, projection, encoding and
decoding facts about this module's fixtures:

| row | evaluated proposition |
| --- | --- |
| G1 | `parseRows [row100, row102] = some [parsedRow100, parsedRow102]` |
| G2 | `parseRows [gapInputs] = some [⟨300, 300, 3⟩]` |
| G3 | `parseRows [selfMapInputs] = some [⟨1000, 1000, 1⟩]` |
| G4 | `RowsToC [parsedRow100, parsedRow102] = [⟨1000, 100, 2⟩, ⟨1001, 102, 2⟩]` |
| G5 | `decode (requestBytes [parsedRow100, parsedRow102]) = some (RowsToC [parsedRow100, parsedRow102])` |
| G6 | `decode (requestBytes [⟨1000, 1000, 1⟩]) = some (RowsToC [⟨1000, 1000, 1⟩])` |
| G7 | `requestBytes [⟨1000, 1000, 1⟩] = [49, 48, 48, 48, 32, 49, 48, 48, 48, 32, 49, 10]` |

G4 is the swapped-column observable: `parsedRow100` is `⟨1000, 100, 2⟩`, so a
`toC` that exchanged `upper` and `lower` would format `100 1000 2` and fail it.
G7 fixes the self-map row's eleven bytes as `1000 1000 1\n`.

## 9. Kernel receipt

The receipt fixes the toolchain and the compiled artifacts:

| field | value |
| --- | --- |
| toolchain | `leanprover/lean4:v4.35.0` |
| target | `Sealean` |
| module source sha256 | `0d168884a3211c716c9f52be57da66b4414b90b6ef53c43423af33721e3c8f7c` |
| OLean sha256 | `b4e629b3639fa1877cf6a19e52c79956be4ba33d475e2c905da3ac1ec6fc05b4` |
| provenance | `fresh`, `completed`, 24 jobs |
| assumption rows | 19 |
| imports / bound OLean parts | 675 / 676 |
| receipt sha256 | `046990c4f53ca22b5789bfb3d112bcfe7f269bcf19392d01033bca305924b7be` |
| `assumptions.txt` and `axioms.txt` sha256 | `9931a944788ff1bc124d8d2db888b571ef6db4fb2c09569240e1f95cb3a5f911` |

The provenance line is the receipt's own `Build completed successfully (24
jobs).`; a whole-project `lake build` after the module was 86 jobs. The
receipt's `module` field names the worker checkout, and its source digest is the
sha256 of the committed module — the module in the tree at
`Sealean/Newuidmap/Pilot.lean` hashes to the same value, 381 lines. The two
census files are byte-identical, and `base-pins.json` is 71 bytes carrying the
allowance `propext`, `Classical.choice`, `Quot.sound` with no carriers.

The receipt and its artifacts are in the evidence directory:

```text
module field:  /home/sa_109093299163291667573/work/wt-newuidmap-n11/Sealean/Newuidmap/Pilot.lean
evidence dir:  /home/gavin/.omp/run/sealean-newuidmap/evidence-n11/evidence-n11/
```

The directory holds `proof-receipt.json`, `assumptions.txt`, `axioms.txt`,
`base-pins.json`, `build.log`, `module.olean.trace`, `project-build.log`,
`checks-axioms.log`, `pilot-run.log` and the receipt streams. The module trace
has sha256 `7fc13502e31c0a661d24d9a2bb2726d4f7cabc5a0756ab97db804b2b791d2d2b`.

## 10. Reproduction

From the repository root with the pinned Lean 4.35.0 of `lean-toolchain`:

```bash
lake build
lake build Sealean.Newuidmap.Pilot
bash tests/newuidmap/pilot/run.sh
LAKE="$HOME/.elan/bin/lake" bash tests/newuidmap/pilot/run.sh
bash tests/checks/axioms.sh
```

`lake build` covers every globbed library module, including
`Sealean.Newuidmap.Pilot`, and was green at 86 jobs. `lake build
Sealean.Newuidmap.Pilot` builds the one module. `run.sh` locates the repository
root from its own path, builds the module, elaborates `Check.lean`, prints the
nineteen reports, requires exactly one report per listed name, rejects any
reported axiom outside the allowed three, fails on `sorryAx`, and requires
exactly seven `#guard` rows. It honours `LAKE` when set and otherwise prefers an
`elan` installation's `lake`. `tests/checks/axioms.sh` re-elaborates
`Sealean/Checks.lean`, which imports no Newuidmap module; it is the repository
gate and is unchanged by this item. The census is an explicit step rather than
part of `lake build`, because the `Sealean` globs cover the library modules
only.

## 11. Module shape

One file, `Sealean/Newuidmap/Pilot.lean`, importing exactly:

```lean
import Sealean.Newuidmap.File
import Sealean.Newuidmap.Verify
import Sealean.Newuidmap.Write
import Init.Omega
```

`File` supplies `SnapshotCoherent`, `FileBackend.scan`, the loop equations and
`scanBackend_{sound,covers,complete}`; `Verify` supplies `Verifier`,
`Verifier.ofFile`, `verifyInputs`, the check lemmas, `ParsedRow.toMap` and the
fixtures `coverRows`, `row100`, `row102`, `parsedRow100`, `parsedRow102`; `Write`
supplies `RowsToC`, `requestBytes`, `BytesAt`, `newuidmapWrite`, `WriteResult`,
`writeFullVerified` and the request lemmas. `Init.Omega` is named because the
proofs use `omega`, matching `Write.lean`'s own explicit import.

There is no Mathlib dependency, no `Sealean/C/*` import and no `lakefile.toml`
change: the `Sealean` library globs cover the module. The module adds no axiom
and contains no `sorry`, `partial`, `unsafe` or `native_decide`. Every function
it defines is total and computable; the only `Prop`-valued components are the
statements of the theorems. All declarations are in namespace
`Sealean.Newuidmap`.

Four private lookup helpers carry the scan evaluations of section 7:
`firstRow_head` (the head answer at a satisfied predicate), `firstRow_none`
(the lookup answers nothing when no row satisfies the predicate),
`firstRow_head_row` (the head answer together with `r.row = d`) and
`findRange_some_of_firstRow_some` (the exact-name answer lifted through
`findRange`). Their visibility keeps the census at nineteen names; making any of
them public would grow both the census and the harness's expected count.

## 12. Limits

- **No source execution beyond the model's `Step`.** The chain ends at the
  semantics' `write_full` call step with the verified buffer, count and
  descriptor. It does not claim `src/newuidmap.c` compiles to these definitions,
  that an admitted `Program` reaches this state, or that the kernel applies the
  mapping.
- **Requested bytes, not written bytes.** `BytesAt` and `decode` are about the
  buffer the caller hands to `write_full`; no bytes are claimed to have reached
  a target file, and the `-1` prefix is outside `Mem`.
- **No capability transition.** `geteuid`, `prctl`, `seteuid` and `capset` are
  not mentioned, and no environment claim is created.
- **No kernel application and no target handle.** The descriptor, the target
  `uid_map` object and `close` are N5's contracts; the boundary requires a
  nonnegative descriptor and its own buffer window.
- **The self-map is not file-authorized.** The singleton witness proves
  `Authorized` by the policy's second branch and proves `¬ Covers` and the
  scan's `false` answer beside it; no theorem claims `Covers` for it.
- **`hgrant` is a file-authority hypothesis, not a completeness claim.** It
  grants nothing about requests the scan refuses; the rejection theorem states
  the refusal side only under its own explicit miss hypothesis.
- **Fixed fixtures, not an arbitrary admitted store.** `pilotTwoRow` and
  `pilotGapped` are bundles over `alice`'s two stores; nothing quantifies over an
  arbitrary delegation file, and the mapping array's contents are not tied to
  the verified list beyond what N10 states.
- **No compiler or machine correspondence.** The deliverable is the semantic
  path over `Mem`, `Kernel` and `Step`, not a refinement of the compiled binary.
