# Allocation and backend agreements: valid heaps, stable-snapshot lookup and the verifier

This page records the allocation, stable-snapshot file-lookup and derived
backend-agreement contracts in `Sealean/Newuidmap/Bridge/Authorization.lean` and
`Sealean/Newuidmap/Bridge/Environment.lean`. The authorization decision itself is
[newuidmap-semantics-authorization.md](newuidmap-semantics-authorization.md);
the stable-snapshot lookup joins
[newuidmap-semantics-environment.md](newuidmap-semantics-environment.md) and the
file-backend modules `Sealean/Newuidmap/File.lean` and
`Sealean/Newuidmap/Env.lean`; the pinned execution witness is
[newuidmap-semantics-pilot.md](newuidmap-semantics-pilot.md) §10. The module
statements are kernel-checked; the tests and receipts are §6–§7.

## 1. Scope, status and owned paths

- **Delivered.** Allocation success and resource failure over valid initial
  heaps (§2): `HeapValid`, `WorldValid`, `heapValid_nextFresh`,
  `calloc_validHeap_success`, `xmalloc_validHeap_success`,
  `calloc_validWorld_outcomes`, `malloc_validWorld_outcomes` and
  `realloc_validWorld_resourceFailure`. Stable-snapshot file lookup and the
  `have_range` loop (§3): `StableDelegationSnapshot`, `stableSnapshot_coherent`,
  `stableSnapshot_lookupSound`, `stableSnapshot_lookupCovers`,
  `stableSnapshot_scan_sound`, `stableSnapshot_scan_complete`,
  `stableSnapshot_haveRange_sound`, `stableSnapshot_haveRange_complete` and
  `stableSnapshot_cHaveRange_covers`. Derived backend agreement consumed by the
  verifier (§4): `haveSubUidsAnswer`, `haveSubUidsAnswer_agrees`,
  `stableSnapshotAnswer`, `stableVerifier`, `stableVerifier_backendAgrees`,
  `stableVerifier_sound`, `stableVerifier_accept_authorized`,
  `stableVerifier_kernel_post_covers` and
  `stableVerifier_kernel_post_authorized`.
- **Not claimed.** No compiler, ABI, binary, linker or kernel-application
  correspondence; no NSS plugin semantics or equality with the live `commonio`
  store; no numeric-login-name grant/refusal correspondence; no source
  `Program` for the allocation or verifier units; no all-input write-request
  theorem (the `write_full` boundary is S4's); and no relational reconciliation
  of the pinned artifact. The selected calls are `calloc_T` and `xmalloc_T`;
  the null-base `reallocarray` precondition is recorded as an existing model
  boundary, not changed.
- **Owned paths.** `Sealean/Newuidmap/Bridge/Authorization.lean`,
  `Sealean/Newuidmap/Bridge/Environment.lean`,
  `tests/newuidmap/bridge/backend`, `tests/newuidmap/bridge/environment`,
  `docs/planning/newuidmap-semantics-environment.md` and this page.

The gate's checked counts are:

```text
census rows: 17
guard rows: 8
mutation controls: 6
```

## 2. Allocation over valid initial heaps

`HeapValid` is the reachable-heap invariant:

```lean
def HeapValid (m : Mem) : Prop :=
  m.blocks 0 = none ∧ 0 < m.next ∧ ∀ b : Block, m.next ≤ b → m.blocks b = none
```

The null block is dead, the next identity is positive, and no live block sits
at or above `next`. `WorldValid` pairs the process world's well-formedness with
the heap invariant: `w.wellFormedB = true ∧ HeapValid w.mem`.

- `heapValid_nextFresh`: every valid heap has `Mem.nextFresh m = true`. The
  existing `Mem.nextFresh = false` refusal branch is therefore unreachable from
  a valid initial heap, and the invalid-heap control `occupiedHeap` (`next = 1`
  live) is explicitly not valid.
- `calloc_validHeap_success`: for the selected `calloc_T(ranges, struct
  map_range)` call, `callocPre` and `HeapValid` give the checked size,
  `callocKernel.exec` returning `(.ptr m.next 0)` with the zeroed heap, the
  `callocPost`, and `HeapValid` preserved. The witness is `[.int 2]` at
  `Mem.empty` with size 48.
- `xmalloc_validHeap_success`: for the selected `xmalloc_T(bufsize, char)`
  normal return, `allocPre` and `HeapValid` give the checked size,
  `xmallocKernel.exec` returning `(.ptr m.next 0)` with the allocated heap, the
  `allocPost`, and `HeapValid` preserved. The witness is `[.int 4]` at
  `Mem.empty` with `n = 4`; the failure branch is separate (`XmallocExit`
  records the contract-boundary exit for `xmalloc` callers).
- `calloc_validWorld_outcomes` and `malloc_validWorld_outcomes`: from a valid
  world, the ExternFd pre holds, success preserves world validity with the new
  heap, and resource failure yields the null pointer with the heap unchanged,
  `Sealean.Extern.failedFrom w .enomem w'` (`ENOMEM`) and `WorldValid w'`.
  Failure is independent of `nextFresh`, so it is a separate branch rather
  than the invalid-heap refusal. The witness starts at
  `World.heapOnly Mem.empty` and instantiates both disjuncts.
- `realloc_validWorld_resourceFailure`: from a valid world and a `reallocPre`
  base pointer, the shared `reallocCore` resource-failure branch yields the
  null pointer, unchanged heap, `ENOMEM` and preserved world validity. The
  null-base `reallocarray` form (`reallocarray(NULL, n, size)`) is not admitted
  by the existing `Sealean.Extern.reallocPre`, which requires a live non-null
  base block; that precondition gap is an existing model boundary recorded
  here, not changed in `ExternFd.lean`.

The concrete heap witnesses are `emptyValid : HeapValid Mem.empty` and
`emptyValidWorld : WorldValid (World.heapOnly Mem.empty)` in
`tests/newuidmap/bridge/backend/Fixtures.lean`. `Mem.nextFresh Mem.empty = true`
and `Mem.nextFresh occupiedHeap = false` are guard rows; the invalid-heap test
shows `¬ HeapValid occupiedHeap`, and the realloc guard checks `reallocPre` on
the live block 1 of one allocation from the empty heap.

## 3. Stable-snapshot file lookup and the `have_range` loop

`StableDelegationSnapshot` carries the passwd database at load and query time
separately (`loadDb`, `queryDb`), the loaded lines, the caller's `uid` and
`owner`, stability `stable : queryDb = loadDb`, uniqueness
`unique : PwNamesUnique loadDb`, and membership
`ownerMem : owner ∈ (snapOf queryDb uid).names`. Its projections are `rows`,
`snap` and `backend := FileBackend.scan s.snap s.rows`.

- `stableSnapshot_coherent` derives `SnapshotCoherent s.rows s.snap` from
  `snapshotCoherent_rowsOf` and the stability field.
- `stableSnapshot_lookupSound` and `stableSnapshot_lookupCovers` instantiate
  `findRange_lookupSound` and `findRange_lookupCovers` at the stable snapshot:
  an answered row is stored and snapshot-owned, and every snapshot-owned
  containing row is answered.
- `stableSnapshot_scan_sound` and `stableSnapshot_scan_complete` expose the
  selected `scan` loop's soundness and completeness at the stable snapshot,
  applying `File.scan_sound` and `File.scan_complete` over the lookup and
  `s.ownerMem`. No loop induction is duplicated.
- `stableSnapshot_haveRange_sound` turns a positive `s.backend.hasRange` into
  `Covers s.rows s.snap ⟨0, start, count⟩` through `scanBackend_covers`.
- `stableSnapshot_haveRange_complete` turns a nonempty covered interval into a
  positive `s.backend.hasRange` answer through `scanBackend_complete`.
- `stableSnapshot_cHaveRange_covers` joins the C `have_range` transcription to
  the stable-snapshot backend under `NonNumericNames` and `NonNumericOwners`
  through `RefinementEnv.cHaveRange_eq`; outside that regime the numeric
  boundary remains as recorded on the environment page.

The concrete witness `stableAlice` has `loadDb = queryDb = [⟨"alice", 1000⟩]`,
`lines = [line "alice:100:2"]`, `uid = 1000`, `owner = "alice"` and rows
`[⟨⟨1000, "alice"⟩, 100, 2⟩]`. It instantiates coherence and the positive
`haveRange` answer at `100, 2` in both `Fixtures.lean` and the backend
`Check.lean`, while lookup soundness and completeness, the scan and both
`haveRange` halves, the C transcription under the non-numeric premises and the
gap negatives are instantiated in the environment `Check.lean`. In
`Fixtures.lean` and the environment `Check.lean`, the interval `⟨0, 100, 3⟩`
is not covered by the single stored row, and the concrete gapped two-row
`alice` store `gappedRows` (rows at `100, count 1` and `500, count 1`) yields
the checked `false` answer
`(FileBackend.scan (snapOf aliceDb 1000) gappedRows).hasRange "alice" 100 2 = false`
through `haveRange_pos`, `scan_advance` and `scan_none`, without adding a
`#guard` row.

## 4. Derived backend agreement

- `haveSubUidsAnswer` names the external `have_sub_uids` wrapper's total answer
  function, and `haveSubUidsAnswer_agrees` derives `BackendAgrees` against the
  wrapper answer for any verifier.
- `stableSnapshotAnswer` names the stable snapshot's file-backend answer, and
  `stableVerifier` builds the verifier from `Verifier.ofFile`, the coherence
  and `s.ownerMem` (the file branch has `nss = none`).
- `stableVerifier_backendAgrees` derives `BackendAgrees` for the stable-snapshot
  verifier and answer from `haveSubUids_file` and the file backend over
  `FileBackend.scan`.
- `stableVerifier_sound` exposes `Verifier.sound` for the constructed verifier.
- `stableVerifier_accept_authorized` derives `Authorized` at the C decision
  path through `cVerifyRangeWith_accept_authorized` and the derived agreement.
- `stableVerifier_kernel_post_covers` connects the named external
  `haveSubUidsKernel` post at `nameBytes s.owner` to coverage over the stable
  snapshot; `stableVerifier_kernel_post_authorized` derives parsed-row
  `Authorized` through `Authorized.of_covers`.

Both `Fixtures.lean` and the backend `Check.lean` instantiate the success
(`.2.1`) and resource-failure (`.2.2`) disjuncts of both ExternFd outcomes
`calloc_validWorld_outcomes` and `malloc_validWorld_outcomes` at
`World.heapOnly Mem.empty`: success at the fresh-block post
`.ptr Mem.empty.next 0` with `WorldValid w'`, and resource failure at
`.ptr 0 0` with unchanged heap, `ENOMEM` and `WorldValid w'`. Both also
instantiate stable-snapshot coherence, the positive `haveRange` answer at
`100, 2`, backend agreement through `stableVerifier_backendAgrees`, and
`stableVerifier_accept_authorized` at the non-self-map row `⟨1000, 100, 2⟩`
(`Fixtures.lean` additionally instantiates `haveSubUidsAnswer_agrees` and the
C decision call `cVerifyRangeWith`). The kernel-post witness at
`nameMem 5 (nameBytes "alice")` is instantiated in `Fixtures.lean` through both
`stableVerifier_kernel_post_covers` and
`stableVerifier_kernel_post_authorized`; lookup soundness and completeness and
the C transcription example are instantiated in the environment `Check.lean`.
No axiom outside `{propext, Classical.choice, Quot.sound}` appears.

## 5. D2a/D2c rows (accurate record)

The D2a tentative-global classifier and typed-zeroing record is
[newuidmap-semantics-authorization.md](newuidmap-semantics-authorization.md)
§5–§6. Its kernel rows are:

| row | item |
| --- | --- |
| T1 | `fileScopeObjectDecl_classification` |
| T2 | `zeroObjectWith_spec` |
| T3 | `allocateGlobals_zero_typed` |
| T4 | `fileScopeObjectDecl_tentative_examples` |
| T5 | `zeroObjectWith_ptr_null` |
| T6 | `zeroObjectWith_integer_zero` |
| T7 | `zeroObjectWith_array_components` |
| T8 | `zeroObjectWith_record_components` |
| T9 | `allocateGlobals_tentative_nss` |
| T10 | `load_ptr_null_of_zeroObjectAt` |
| T11 | `load_u8_zero_of_zeroObjectAt` |
| T12 | `zeroable_nss_types` |

The observed D2a execution rows are E2 = `ok int 1` (singleton self-map
branch accepted), E3 = `ok int 0` (refusal after `have_range`), E4 =
`ok int 0` (null NSS handle falls through), N1 = `ok ptr 0 0` (null backend
pointer) and H1 = `ok int 0` (`have_range` reached directly with the `alice`
owner block). The earlier frame fault was repaired; E5b reaches the failure
branch and faults at the `fprintf` (eprintf) extern boundary, with observed
`fault Sealean.Fault.undefinedValue`.

The D2a pinned rows in `Sealean/C/Source/Admission/Pinned.lean` are
`pinned_nss_tentative_globals` (observed axioms `propext`, `Quot.sound`) and
`pinned_nss_globals_zero` (observed axioms `propext`, `Classical.choice`,
`Quot.sound`); they are cited as recorded and are not modified by this page's
contracts.

The D2c pinned witness is recorded on
[newuidmap-semantics-pilot.md](newuidmap-semantics-pilot.md) §10. Its
genuine-grant fixture has distinct inside/outside fields `upper=1000`,
`lower=100000` and `count=1`, owner `"alice"` with `pwUid=1000`, rendering
`1000 100000 1\n` at buffer size 67. The seven trace rows are C1 conversion
`1000,100000,1`, V1 grant/verification, V2 self-map branch, V3 refusal, F1
formatted row and write length 14, W1 entry result 0 and exact file bytes, and
R1 ready state. The eleven witness theorem names are
`witness_imported_bodies`, `witnessState_ready`,
`witness_verify_ranges_dispatch`, `witnessOracle_realizes`, `witness_stages`,
`witness_continuous`, `have_range_grant_reachable`,
`selfmap_branch_reachable`, `verify_range_refusal_reachable`,
`witness_row_encoding` and `pinned_witness_delivery`. On the delivered bytes
`witness_imported_bodies` and `witness_row_encoding` depend on no axioms,
`witness_verify_ranges_dispatch` on `propext`, and the other eight on
`propext`, `Classical.choice` and `Quot.sound`. The pinned witness and the D2a
rows are cited as recorded; neither is modified by this page's contracts.

## 6. Tests, guards and negative controls

The new gate is `tests/newuidmap/bridge/backend`:

- `Check.lean` prints one `#print axioms` report for each of the 17 census
  declarations and carries concrete examples for kernel allocation success, both
  ExternFd outcome disjuncts (success and resource failure) for `calloc` and
  `malloc`, stable-snapshot coherence and the positive `haveRange` answer,
  backend agreement and derived authorization at the non-self-map row
  `⟨1000, 100, 2⟩`; it contains no `#guard` rows. Lookup soundness and
  completeness, scan and `haveRange` soundness and completeness, the C
  transcription and the gap negatives are instantiated in the environment
  `Check.lean`.
- `Fixtures.lean` defines `emptyValid`, `emptyValidWorld`, `stableAlice`,
  `gappedRows`, the guard rows and the example witnesses; it has 8 `#guard` rows
  covering `Mem.nextFresh` at `Mem.empty` and `occupiedHeap`, the kernel and
  ExternFd `callocPre`/`mallocPre`/`reallocPre` rows, the `rowsOf` concrete
  equality, and `"alice"` membership and `"bob"` non-membership in the snapshot
  names. It also carries both disjuncts of each ExternFd `calloc`/`malloc`
  outcome, stable-snapshot coherence and the positive `haveRange` answer,
  backend agreement, the derived authorization at the non-self-map row, both
  kernel-post witnesses, the `⟨0, 100, 3⟩` non-coverage example, the gapped
  `hasRange ... = false` example and the stable-snapshot witnesses.
- `run.sh` runs its base rows on every invocation: build
  `Sealean.Newuidmap.Bridge.Authorization`, scan `Authorization.lean` and
  `Environment.lean` for `sorry`, elaborate `Fixtures.lean` and require 8
  guards, check the 17-declaration census, elaborate `Check.lean` and require
  exactly one report per census name within the allowed axiom set with no
  `sorryAx`, and check `source-digest.tsv`. `--docs` checks the page's required
  tokens, declared counts and axiom table; `--negative` runs six
  positive-control-guarded mutation controls described below; `--only` narrows
  the required axiom reports; `--all` selects docs and negative; `--help` prints
  usage. No check mutates repository files (scratch copies only).
- `required-docs.txt` carries the page tokens, including the D2a/D2c row names
  and the declared counts; `source-digest.tsv` has five rows over
  `Authorization.lean`, `Environment.lean`, `Check.lean`, `Fixtures.lean` and
  `run.sh`.

The six controls are: (1) a renamed declaration in a copied
`Authorization.lean` rejected by the declaration census; (2) the axiom census,
with the real `Check.lean` as positive control, a duplicated `#print axioms`
name in a copied check rejected, and a stub `lake` failing `env lean` producing
`FAIL axioms env`; (3) a falsified fixture guard rejected by elaboration with
the unmutated copy as positive control; (4) a page declaring sixteen census
rows rejected with the real page as positive control; (5) a page missing the
`BackendAgrees` token rejected with the real page as positive control; and (6)
a mutated `source-digest.tsv` rejected with the real digest as positive
control.

The existing environment gate is updated consistently: 16 `#print axioms`
reports in `tests/newuidmap/bridge/environment/Check.lean`, 11 `#guard` rows in
its `Fixtures.lean`, five census rows and seven negative controls preserved.
The authorization gate remains at its 47 census names and 11 guards on the
unchanged existing declarations; the new `Authorization.lean` declarations are
additive and covered by the backend gate.

## 7. Checks, axiom census and kernel receipt

From the repository root on the committed bytes, the gate commands are:

```sh
lake build Sealean.Newuidmap.Bridge.Authorization
bash tests/newuidmap/bridge/environment/run.sh --docs --negative
bash tests/newuidmap/bridge/backend/run.sh --docs --negative
bash tests/newuidmap/bridge/backend/run.sh --all
```

The backend `--docs --negative` run reports the base build, no-`sorry` scan,
fixtures elaboration with 8 guards, declaration census, 17 axiom reports,
digest, the page tokens/counts/table, and the six mutation controls rejected
with their positive controls; every positive row passes and the run exits 0.
The environment `--docs --negative` run reports its 16 axiom reports, 11
guards, five census rows, page rows and seven rejected controls. The existing
authorization gate is unchanged. Observed on the committed bytes (the
full gate log is retained outside the repository): full `lake build` completed
125 jobs; `bash tests/checks/axioms.sh` exited 0; the authorization gate passed
47 reports, 11 guards and 13 body rows plus its negative and docs rows; the
pinned gate passed 37/37 and the pinned witness passed 10/10; the environment
gate passed 16 reports, 11 guards, 5 census rows and 7 negative controls; the
backend gate passed 17 reports, 8 guards and 6 mutation controls; the pilot
`--all` run passed; and the coverage ladder and docs gates passed.

The axiom census reports, for the seventeen declarations:

| declaration | axioms |
| --- | --- |
| `HeapValid` | none |
| `WorldValid` | none |
| `heapValid_nextFresh` | propext |
| `calloc_validHeap_success` | propext, Quot.sound |
| `xmalloc_validHeap_success` | propext, Quot.sound |
| `calloc_validWorld_outcomes` | propext, Classical.choice, Quot.sound |
| `malloc_validWorld_outcomes` | propext, Classical.choice, Quot.sound |
| `realloc_validWorld_resourceFailure` | propext, Quot.sound |
| `haveSubUidsAnswer` | propext |
| `haveSubUidsAnswer_agrees` | propext |
| `stableSnapshotAnswer` | propext, Classical.choice, Quot.sound |
| `stableVerifier` | propext, Classical.choice, Quot.sound |
| `stableVerifier_backendAgrees` | propext, Classical.choice, Quot.sound |
| `stableVerifier_sound` | propext, Classical.choice, Quot.sound |
| `stableVerifier_accept_authorized` | propext, Classical.choice, Quot.sound |
| `stableVerifier_kernel_post_covers` | propext, Classical.choice, Quot.sound |
| `stableVerifier_kernel_post_authorized` | propext, Classical.choice, Quot.sound |

No row depends on `sorryAx`, and every row lies inside `{propext,
Classical.choice, Quot.sound}`.

The observed source digests on the delivered bytes are:

| source | sha256 |
| --- | --- |
| `Sealean/Newuidmap/Bridge/Authorization.lean` | `d5e02b2f02be7bccd149d43bf861e1698b5c788d058d4779a2c6dc3ee252b055` |
| `Sealean/Newuidmap/Bridge/Environment.lean` | `a1ecfe0bb6789e4c0e2452b311158a38a36bc77739c131b7ea3159cf71530470` |
| `tests/newuidmap/bridge/backend/Check.lean` | `8c8f0c68ce27247c7ae93851fc2722cc149dfda7d519ae723587209d35a757d3` |
| `tests/newuidmap/bridge/backend/Fixtures.lean` | `3b19cea5a4d1dc33ecda9b78d0ee2376913b2d6ea78e17aadd5870e7963e7cef` |
| `tests/newuidmap/bridge/backend/run.sh` | `12a344a97fc1a3846706d1a801a942e313a4574499aee1403062539bfb04198e` |

The kernel receipts for the two bridge modules were produced on the committed
bytes with `omp-proof receipt`:

```sh
omp-proof receipt Sealean/Newuidmap/Bridge/Authorization.lean <evidence-dir-auth>
omp-proof receipt Sealean/Newuidmap/Bridge/Environment.lean <evidence-dir-env>
```

Each receipt records a fresh whole-module build
(`provenance.kind = "fresh"`, `status = "completed"`), target `Sealean`,
toolchain `leanprover/lean4:v4.35.0`, and the `module.olean.trace` copied from
the module's `.lake/build/lib/lean/Sealean/Newuidmap/Bridge/<Module>.trace`
(no `.olean.` infix). The `omp-proof axioms` replay reports the assumption rows
in the table above with allowance `[propext, Classical.choice, Quot.sound]`,
zero excess on every row, and no `sorryAx`.

| receipt field | Authorization.lean | Environment.lean |
| --- | --- | --- |
| source sha256 | `d5e02b2f02be7bccd149d43bf861e1698b5c788d058d4779a2c6dc3ee252b055` | `a1ecfe0bb6789e4c0e2452b311158a38a36bc77739c131b7ea3159cf71530470` |
| build | fresh, 79 jobs | fresh, 79 jobs |
| target | `Sealean` | `Sealean` |
| toolchain | `leanprover/lean4:v4.35.0` | `leanprover/lean4:v4.35.0` |
| import rows | 2451 | 2450 |
| assumption rows | 17 | 16 |
| trace sha256 | `b274c4e2e6cb3aa1159ca4a3031511bfc4cf0424a2bb57b27ec21f43f7b656ed` | `28ab32113aab18cbf692d4d889a53d0d2af6da7feb2184d57c17971904316235` |
| build.log sha256 | `b983e34907c8617af88286d9ad9d251f9d492aaed9f6cb1f2d2678c8092b3eb8` | `b983e34907c8617af88286d9ad9d251f9d492aaed9f6cb1f2d2678c8092b3eb8` |
| assumptions.txt sha256 | `ba040b7d90335df62985c2071732c176f4dea1425de50ad1fe6dbeb88a5deeb6` | `c52db6e516eaf9f8c794aea3001b79374ad679c48a520447a9b56c8da1170e5d` |
| proof-receipt.json sha256 | `5c7632a659240e10291b67c21d633760d704c78b2fc141ff469c3343b8aad490` | `3843fc060f00e385dc445bb571e5a1a6a20e33ce81e2de8d63a615f182665eee` |
| axioms-report.json sha256 | `415821e0300af0a197cba181c13c9447440b121cba3c44301992fbefe8c2bdd7` | `d4371dd6aa2c61362f57a7fca539a652300ff07bb21509f59630e89c49703b44` |
| axiom replay | allowance `[propext, Classical.choice, Quot.sound]`, zero excess, no `sorryAx` | allowance `[propext, Classical.choice, Quot.sound]`, zero excess, no `sorryAx` |

## 8. Trusted, excluded and limitations

- **Trusted.** The frozen ExternFd/ExternWorld allocation contracts and the
  `Sealean.Newuidmap.Extern` wrapper/kernel contracts; the file-backend theory
  in `File.lean`, `Env.lean` and `RefinementEnv.lean`; the non-numeric regime
  `NonNumericNames` and `NonNumericOwners` for the C transcription
  correspondence; and the `have_sub_uids` wrapper answer interface.
- **Excluded.** NSS plugin semantics; equality with the live `commonio` store;
  numeric-login-name grant/refusal correspondence; compiler, ABI, binary,
  linker and kernel-installation correspondence; any source `Program` run of
  the allocation or verifier units; and the D4 all-input write-request theorem.
- **Model boundaries.** The null-base `reallocarray(NULL, n, size)` form is
  outside the existing `reallocPre` precondition, which requires a live non-null
  base block; its resource-failure branch is shared with `reallocCore` and
  recorded by `realloc_validWorld_resourceFailure`. `Mem.nextFresh = false`
  remains the invalid-heap refusal branch and is not a valid-initial-heap
  failure; `occupiedHeap` is the explicit invalid-heap contrast, while valid
  initial heaps reach resource failure through the `ENOMEM` branch. The
  `XmallocExit` contract remains the caller boundary for xmalloc failure.
