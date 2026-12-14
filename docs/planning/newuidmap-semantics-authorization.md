# The authorization bridge: `verify_range`, `verify_ranges` and the subid backend interface

This page records S2 of [ROADMAP.newuidmap-semantics.md](ROADMAP.newuidmap-semantics.md):
what the authorization bridge proves about the admitted `newuidmap`
authorization functions, what it measures over the pinned closure's recorded
dumps, and what it does not claim. The kernel statements live in
`Sealean/Newuidmap/Bridge/Authorization.lean`; the executables that produce the
tables are `tests/newuidmap/bridge/authorization/run.sh`, `Check.lean` and
`BodyRun.lean` with `bodies.tsv`. S1's execution of the closure is
[newuidmap-semantics-coverage.md](newuidmap-semantics-coverage.md); the
delivered refinement is [newuidmap.md](../newuidmap.md) §13–§19.

## 1. Scope and status

Delivered: the C branch order of `verify_range` and `verify_ranges` with the
`have_sub_uids` call abstracted to its total answer, proved equal to the
transcription (`cVerifyRange`, `cVerifyRanges`) and to the per-row policy
decision `verifyRange` for every `CMapRange` under a named backend agreement
premise, with the traversal's fail-stop reaching the `verifyRows` boundary
(`cVerifyRangesWith_reject_failstop`, composing the inherited F5); acceptance
⇒ `Authorized`; the backend branch ⇒ `Covers`;
the four rejection cases; the fail-stop traversal at the request boundary; and
the kernel-checked executor obstruction facts around the name
`have_sub_uids` and a library designator's indirect call.

The D2a execution repair classifies file-scope tentative definitions as globals
(`fileScopeObjectDecl`), allocates them and initialises them by type
(`ZeroObjectAt`, `zeroObjectWith`, `allocateGlobals`): integer and enum leaves
hold zero bytes, pointer leaves hold the eight **null-pointer fragments**, and
arrays and records recurse into their elements and fields. This is **typed
zero-initialisation** rather than raw byte zeroing, so the tentative
`nss_init_started`/`nss_init_completed` flags load as zero and the tentative
`subid_nss` global loads as a null pointer instead of decoding `.undef`. In the
recorded executor rows `have_sub_uids` now reaches `have_range`, the singleton
**self-map branch** is accepted, and `get_subid_nss_handle` returns the null
pointer. The bridge module is `Sealean/Newuidmap/Bridge/Authorization.lean`; the
repair is in `Sealean/C/Source/Admission/{Check,Init,Tentative}.lean`,
`tests/newuidmap/bridge/authorization/` and this page.

The executor-level all-input decision is **not claimed**: no theorem says the
admitted IR execution of `verify_range` decides every admitted request. The
admitted body's backend call precedes both remaining branches, and the measured
rows reach `have_range` and the self-map branch, but the all-input executor
theorem is still missing. The measurement rows and the kernel facts are the
evidence; the missing all-input executor theorem is a residual (section 9).
The other residuals are plugin/live-store semantics and source-Program/compiler
exclusions (sections 7 and 9).

The choice this page records is the interface-conditioned bridge: an all-input
decision theorem under an explicit backend agreement premise (the answers equal
`haveSubUids`; a positive answer covers the interval by snapshot-owned rows),
the rejection cases, and the raw-executor obstruction as kernel-checked
measured facts.

## 2. The decision and its transcription

`verify_range`'s admitted branch order, from the imported typed body:

```
if (range->count == 0) return 0;
if (have_sub_uids(pw->pw_name, range->lower, range->count)) return 1;
if (range->count == 1 && pw->pw_uid == range->lower) return 1;
return 0;
```

`cVerifyRangeWith` states the same order with the call abstracted to
`ans : BackendAnswers`; `cVerifyRange` is the transcription with `haveSubUids`
in that position.

| C branch | decision | model | kernel item |
| --- | --- | --- | --- |
| `range->count == 0` → 0 | false | `verifyRange = false` | `cVerifyRangeWith_zero`, `verifyRange_zero` |
| `have_sub_uids(...)` → 1 | `ans lower count` | positive ⇒ `Covers` | `cVerifyRangeWith_eq`, `_refines`, `_backend_covers` |
| `count == 1 && pw_uid == lower` → 1 | true | `Authorized.selfMap` (no `Covers`) | `cVerifyRangeWith_singleton_selfmap` |
| fallthrough → 0 | false | `verifyRange = false` | `cVerifyRangeWith_reject_negative` |

The transcription and its composition with the policy are the existing
authorization refinements, cited rather than re-proved: `verifyRange_refines`
(F3, `Sealean/Newuidmap/Refinement.lean:428`),
`verifyRange_refines_authorized` (F3, `:442`), `verifyRanges_refines` (F4,
`:451`) and `verifyRanges_rejected` (F5, `:478`). The new module substitutes the
answer function and composes.

The two accepted forms are kept distinct: the backend branch yields
`Covers` and therefore `Authorized.of_covers`; the singleton self-map yields
`Authorized.selfMap` and deliberately no `Covers` — the empty backend's
self-map is `Authorized` and not `Covers` (`not_covers_nil`), so the page
states the disjunction rather than claiming coverage for every acceptance.

## 3. The interface premise

`BackendAnswers` is `Nat → Nat → Bool`, the total answer the C call obtains.
`BackendAgrees v ans` says that function equals
`haveSubUids v.nss v.file v.owner` at every interval. Totality is part of the
trusted interface: the recorded executor path returns a null NSS handle and
falls through to `have_range` rather than computing a plugin answer, and an
unmodelled external call faults `undefinedValue` (section 5), so the premise is
what a faithful backend call would supply.

The **interface premise** is two-part: `BackendAgrees v ans` (the answers) and
`Verifier.sound` (a positive `haveSubUids` answer covers the requested interval
with snapshot-owned rows). Both concrete constructions inhabit it:

- file backend: `Verifier.ofFile` over a `FileBackend.Sound` proof, whose
  general supply is `scanBackend_sound` from `SnapshotCoherent`; the two
  fixtures prove their own small tables instead (`twoRowFile_sound` for
  `twoRowVerifier`, `emptyFile_sound` for `emptyVerifier`);
- plugin backend: `NssHandle.Sound` plus the permission-to-rows tie plus
  `Verifier.ofNss`, used by `nssVerifier`, with `alicePlugin_sound` and
  `alicePlugin_tie`.

The premise is load-bearing, not decoration: on a non-empty non-self-map row the
decision *is* the backend answer (`cVerifyRangeWith_is_answer`), so two answer
functions give different decisions on the same row. `Check.lean` has the
two-sided pair `cVerifyRangeWith (fun _ _ => true) 0 ⟨5,100,2⟩ = true` and
`(fun _ _ => false)` at the same row `= false`. The concrete negative answer
sources are already proved: `haveSubUids_nss_status_false`,
`haveSubUids_nss_not_found_false` and the file backend's zero rule
(`FileBackend.Zero`, `scanBackend_zero`).

## 4. Rejections

- **Empty request** (`count = 0`): refused backend-independently
  (`cVerifyRangeWith_zero`), and the model refuses it too (`verifyRange_zero`).
  The guard is necessary: the plugin answer has no zero rule, and
  `zeroCount_backend_positive` gives a handle, backend and owner for which
  `haveSubUids (some hh) file owner 7 0 = true`. Without the first branch an
  empty interval could be accepted.
- **Negative answer, non-empty non-self-map row**: refused at the C decision
  (`cVerifyRangeWith_reject_negative`) and at the model decision
  (`verifyRange_reject_negative`), stated over the answer so it covers a plugin
  error status, `found = false`, and a negative file answer.
- **Singleton non-self-map with a negative answer**: refused
  (`cVerifyRangeWith_reject_singleton_other`), the boundary the self-map branch
  would otherwise admit.
- **Singleton self-map**: accepted whatever the backend says
  (`cVerifyRangeWith_singleton_selfmap`), and `Authorized.selfMap` at the empty
  backend. The recorded executor row E2 reaches and accepts this branch
  (section 5); the all-input executor theorem remains missing (section 9).
- **Rejected traversal**: `cVerifyRangesWith_reject_failstop` concludes
  `.rejected` and `¬ WriteResult.IsRequest (newuidmapWrite …)` from F5, at the
  `verifyRanges`/`verifyRange` decision boundary. The admitted C traversal is
  `void` and takes its `fprintf`/`exit` failure branch on a rejected row; the
  statement is not a claim about the executor's control transfer. The observed
  failure branch faults `undefinedValue` at its `fprintf` external boundary
  (E5b), not at an uninitialised read.

`cVerifyRangesWith_eq` lifts the decision equality to the traversal, and
`cVerifyRangesWith` is the all-pass traversal with the answer abstracted.

## 5. Executor measurement

`BodyRun.lean` imports the pinned closure's eighteen units, types and links
them, initialises the program, renders the three decisive bodies and runs the
rows through `runUnit` on each unit's own `FuncRef` (these functions are
`static`, and `runProgram`'s non-static lookup cannot reach them). Field offsets
and record extents are read from the imported typed bodies, never retyped.
Observed route: `verify_range`, `verify_ranges` and `have_range` are `static`;
`have_sub_uids` is not.

| function | decisive shape in the rendering |
| --- | --- |
| `verify_range` | direct `have_sub_uids` call before the self-map test; `map_range.count@16`, `map_range.lower@8`, `passwd.pw_name@0`, `passwd.pw_uid@16` |
| `have_sub_uids` | direct `get_subid_nss_handle` call, then indirect `h->has_range` (`subid_nss_ops@0`), else `have_range(&subordinate_uid_db, …)` |
| `have_range` | zero refusal, store open via `sub_uid_open`, `find_range` loop over the store, close |

Rows (all entered through `runUnit`; pinned in `bodies.tsv`, repeated here
because this page is the first place a reader meets them):

| row | input | observed |
| --- | --- | --- |
| E1 | `verify_range`, `count = 0` | `ok int 0` (no backend consulted) |
| E2 | `verify_range`, `count = 1`, `lower = pw_uid` | `ok int 1` (self-map branch) |
| E3 | `verify_range`, `count = 2` | `ok int 0` (refusal after `have_range`) |
| E4 | `have_sub_uids` directly | `ok int 0` (null NSS handle falls through) |
| E5a | `verify_ranges`, `ranges = 0` | `ok undef` (void return) |
| E5b | `verify_ranges`, one row with `count = 0` | `fault Sealean.Fault.undefinedValue` |
| E6 | `have_range` body structure | `tokens:sub_uid_open,find_range,subordinate_uid_db` |
| F1 | selected frame sizes | `verify_range=24,verify_ranges=44,have_sub_uids=48,have_range=72` |
| N1 | `nss`, `get_subid_nss_handle` | `ok ptr 0 0` (backend pointer is null) |
| H1 | `have_range` with an `alice` owner block | `ok int 0` (`have_range` reached directly) |

**Frame layout repaired.** The earlier **frame-sizing gap** is closed. The old
packed sizing reserved 45 bytes for `have_sub_uids` (`endOff = 32` plus the
packed `h`:8 + `found`:1 + `status`:4) while the `.decl` placement put `status`
at `alignTo 41 4 = 44` with extent 4, ending at 48, so its bounds check faulted
`outOfBounds`. `openFrame` now uses the cursor-aligned layout
(`State.lean`'s `frameSizeWith`/`stmtLayoutWith`): parameters end at 32, `h` is
placed at 32, `found` at 40 and `status` at 44, the frame is 48 bytes, and
`haveSubUids_frame_fits` pins that extent. F1 pins the four selected imported
bodies' cursor-aligned sizes; nested scope entry/exit contributes
`have_range`'s loop-local `last` at 64 through 72, and an initializer extent
uses `initExtent` (including the inferred string and zero-length aggregate
extents). The regression rows E2, E3 and E4 now enter `have_sub_uids` and reach
its `get_subid_nss_handle` backend call instead of faulting at the third local
declaration.

**Tentative-global diagnosis repaired.** The earlier measured obstruction was
that entering `get_subid_nss_handle` executed `nss_init`, whose first access is
the file-scope tentative `nss_init_started`: the typed unit carried that
uninitialised file-scope object as a declaration (`TDecl.global`) rather than
an allocated global, so the executor faulted `invalidPointer` on E2/E3/E4.
The D2a repair classifies every uninitialised non-`extern` file-scope object as
a tentative `TGlobal` and allocates it. A raw byte zero of `subid_nss` would
store `.byte 0` cells, which `Chunk.decode .ptr` reads as `.undef`; instead the
typed zero-initialiser stores **null-pointer fragments** at pointer leaves
(eight `.frag .null 8 i` cells) and zero bytes at integer/enum leaves, recursing
through arrays and records. E2 now completes through `have_range` and accepts
the singleton **self-map branch** (`ok int 1`); E3 and E4 take the refusal path
after `have_range` (`ok int 0`); N1 observes `get_subid_nss_handle` returning
the null backend pointer (`ok ptr 0 0`) rather than `.undef` or an
uninitialised read; H1 reaches `have_range` directly over its zero-initialised
store path (`ok int 0`). The rejection path's `uninitializedRead` had been a
fixture defect: `mapRangeBlock` wrote only `count`, leaving `upper` and `lower`
undefined while the failure branch read them. With all three fields
initialised, E5b reaches its failure branch's `eprintf` (`fprintf`) call and
faults `undefinedValue` at the deterministic oracle boundary, so the refusal
path is reached rather than an uninitialised read.

**E7 withdrawn.** A primed plugin-state row is still not delivered: N1 observes
the tentative `subid_nss` pointer as null through `get_subid_nss_handle` and H1
reaches `have_range` directly, but neither is a primed plugin-state run and
neither reaches the indirect `h->has_range` call, so E7 remains withdrawn.
`invalidPointer` remains the kernel fact for a library designator outside the
function table (`Sealean/C/Source/Admission/State.lean:13`). The rejected
traversal does not reach `exit` either: it faults at the `fprintf` extern
boundary (E5b).

## 6. Obstruction facts (kernel)

| theorem | statement | anchor it explains |
| --- | --- | --- |
| `haveSubUids_libSig` | `libSig "have_sub_uids" = some ([.objPtr, .size, .size], .u8)` | signature table, `Typing.lean:480` |
| `rows_exclude_haveSubUids` | the frozen inventory's spellings all differ from `"have_sub_uids"` (Boolean census, closed by `decide`) | the row table, `ExternStep.lean:66` |
| `haveSubUids_no_row` | `rowOf? "have_sub_uids" = none` | no registered contract can answer the call, `ExternStep.lean:66` |
| `externExec_haveSubUids` | `externExec "have_sub_uids" m vs = .error .undefinedValue` | uninterpreted transition, `Sealean/C/Source/Exec.lean:141` |
| `externStep_unregistered_faults` | signature resolved, no row, fallback fault ⇒ the step faults `.undefinedValue` | dispatch shape, `Admission/Exec.lean:404` |
| `externStep_haveSubUids_faults` | the instance at `"have_sub_uids"` | the exact name the body calls |
| `haveSubUidsDeclPrefix` | the three-local declaration prefix of `have_sub_uids` as a typed block | the regression body shape, `Authorization.lean` |
| `haveSubUids_frame_fits` | `frameSizeWith (fun ty _ => ty.sizeOf) 32 haveSubUidsDeclPrefix = 48` (none) | cursor-aligned placement of `h`, `found`, `status`, `Authorization.lean` |
| `funcAt?_libFuncBlock` | `c.funcAt? (.ptr libFuncBlockBase 0) = none` when `c.funcTable.length ≤ 2 ^ 21` | designator not in the table, `State.lean:162,45` |
| `callWith_indirect_faults` | `callWith ctx o m (fuel + 1) (.indirect v) vs ty st = .error .invalidPointer` when `ctx.funcAt? v = none` | indirect dispatch, `Admission/Exec.lean:615` |
| `callWith_indirect_libFunc_faults` | the instance at `.ptr libFuncBlockBase 0`, at every state | the designator model, `State.lean:13` |

The `funcTable` side condition is explicit: it bounds the length of the
closure's function table, the functions of its eighteen units, well under
`2 ^ 21`. The designator is a foreign pointer by the executor's own model; what
it points at is excluded, not modelled, and §9 records the condition as a
hypothesis rather than one discharged for an arbitrary table.

### Tentative-global and typed-zero facts (kernel)

These are the D2a kernel facts, checked with only `propext`, `Classical.choice`
and `Quot.sound` and no `sorryAx`:

| item | statement | anchor it explains |
| --- | --- | --- |
| T1 `fileScopeObjectDecl_classification` | initialised object is a global with its initialiser; uninitialised `extern` stays `TDecl.global`; other uninitialised is a tentative global | classifier, `Check.lean` `fileScopeObjectDecl` |
| T2 `zeroObjectWith_spec` | a successful typed zero-initialisation of a `Zeroable` type satisfies `ZeroObjectAt` | typed zeroing, `Init.lean` `zeroObjectWith` / `ZeroObjectAt` |
| T3 `allocateGlobals_zero_typed` | each allocated global keeps linkage/type at offset 0, has a live block of the declared extent, and a typed zero-initialised object | allocator, `Init.lean` `allocateGlobals` |
| T4 `fileScopeObjectDecl_tentative_examples` | concrete classifier facts for `nss_init_started`, `nss_init_completed`, `subid_nss`, an `extern` object and an initialised object | `nss` declarations, `Check.lean` |
| T5 `zeroObjectWith_ptr_null` | a successful pointer zeroing establishes `memPtrAt ... .null` | pointer leaves, `Init.lean` `zeroObjectWith` |
| T6 `zeroObjectWith_integer_zero` | a successful integer/enum zeroing establishes zero bytes at the leaf width | integer leaves, `Init.lean` `zeroObjectWith` |
| T7 `zeroObjectWith_array_components` | every array element index of a zeroed array satisfies the element typed zero relation | arrays, `Init.lean` `zeroObjectWith` |
| T8 `zeroObjectWith_record_components` | known bitfields zero bytes, known non-bitfields typed zero, unknown tag full-extent zero | records, `Init.lean` `zeroObjectWith` |
| T9 `allocateGlobals_tentative_nss` | allocating the three tentative `nss` declarations gives two zero `u8` flags and a null `subid_nss` pointer | `nss` globals, `Init.lean` `allocateGlobals` |
| T10 `load_ptr_null_of_zeroObjectAt` | an aligned `ZeroObjectAt` pointer loads as `.ok .null` | `subid_nss` load, `Init.lean` `ZeroObjectAt` |
| T11 `load_u8_zero_of_zeroObjectAt` | a `ZeroObjectAt` `u8` loads as `.ok (.int 0)` | `nss_init_started`/`completed` loads, `Init.lean` `ZeroObjectAt` |
| T12 `zeroable_nss_types` | the `nss` `u8` and pointer-to-`subid_nss_ops` types satisfy `Zeroable` | precondition non-vacuity, `Tentative.lean` |

There is **no transcription**↔IR equality claimed: the body facts are the gate
measurement over recorded dumps, not a kernel theorem (record T3,
[newuidmap.md](../newuidmap.md) §16). No theorem equates either admitted typed
body with its transcription, and none says the executor's `commonio`/`dlsym`
path computes `haveSubUids`.

## 7. Trusted and excluded

- Trusted: the interface premise (`BackendAgrees` plus `Verifier.sound`),
  including the totality of the answer.
- Excluded: NSS plugin semantics (record E3), and equality with the live
  `commonio` store (record E4); the file side of the premise is discharged by the existing store
  transcription (`scanBackend_sound` from `SnapshotCoherent`), not by an
  equality with the live store.
- Excluded: any transcription↔IR equality (T3) and any source-layer `Program`
  for these units; no `ExecutorRefines`/`CReturns` instantiation is claimed.
- Not modelled: compiler, ABI and kernel application.

## 8. Checks and the kernel receipt

The item gate, from the repository root:

```
bash tests/newuidmap/bridge/authorization/run.sh --axioms --nosorry --negative
bash tests/newuidmap/bridge/authorization/run.sh --bodies --negative \
  --dumps "$HOME/r0-build3/admission" --source "$HOME/shadow-src" \
  --build "$HOME/r0-build3"
bash tests/newuidmap/bridge/authorization/run.sh --docs
```

The `--bodies` roots are the recorded dump, source and build trees
(`$HOME/r0-build3/admission`, `$HOME/shadow-src`, `$HOME/r0-build3`); the mode
fetches nothing, and it builds the `nss` shim itself when `--nss` is omitted.

`--axioms` builds the authorization module and the tentative-global module,
elaborates `Check.lean`, requires exactly one `#print axioms` report for each of
the 47 census names (the existing 28 plus 7 definitions and 12 theorems in
`Sealean.C.Source.Admission`), only `propext`, `Classical.choice` and
`Quot.sound`, no `sorryAx`, and exactly 11 `#guard` rows. `--nosorry` scans the
authorization module, `Sealean/C/Source/Admission/Tentative.lean` and the
directory's Lean files. `--negative` mutates a copy's expected check value and
expected census name in turn and requires each to be rejected. `--bodies`
imports the closure, pins the three body renderings and compares the ten
executor and frame rows E1–E6, F1, N1 and H1 (thirteen pinned body/row rows
including the three bodies) against `bodies.tsv`; combined with `--negative`,
its control mutates one body token, E1's expected value and E2's expected value
and requires each to be rejected while the unmutated table passes. `--docs`
requires the seventeen tokens of `required-docs.txt` here.

Observed for the D2a repair, in one run of the modes above: 47 axiom reports,
all within the allowed set (the new `Sealean.C.Source.Admission` definitions and
T1–T12 depend on none or only the allowed axioms listed above, with no
`sorryAx`), 11 `#guard` rows, no `sorry`, 13/13 body and row rows passed
(E2/E3/E4 = `ok int 1`/`ok int 0`/`ok int 0`, N1 = `ok ptr 0 0`, H1 =
`ok int 0`, F1 unchanged at `verify_range=24,verify_ranges=44,have_sub_uids=48,have_range=72`),
and the multiple negative controls (Check value and token, bodies token, E1
value and E2 value) rejected. The repository-wide gate is
`~/.elan/bin/lake build && bash tests/checks/axioms.sh && bash tools/check_parser_source.sh --gate`,
run at the repository gate.

The kernel receipt is produced with:

```
omp-proof receipt Sealean/Newuidmap/Bridge/Authorization.lean <evidence-dir>
```

from a fresh whole-module build whose trace is `module.olean.trace`; the D2a
regression module receipt is produced the same way from
`Sealean/C/Source/Admission/Tentative.lean`. The S2
record for the module at `2f2fd9f` binds source sha256
`e40498f1c617e59efa66837af954a120311286404eea8f14fc081303487ccbdc`, target
`Sealean`, toolchain `leanprover/lean4:v4.35.0`, 42 jobs, the 739-module import
closure and 26 assumption rows, with trace sha256
`5d266cdad60feb318a3c99bb60a6fedd144cd80b85c76b9ce4ad0a97258b9266`, build log
sha256 `97ad32a735d99dc9a5b51ec86f15fcf4500761c6db377a40da938f36a0efb1d0` and
receipt sha256
`8e3579244bddaeb8e5072b0619a9eddf13c7abe70eeeeda1de496b20c2ae5c86` at
`evidence-s2/auth/proof-receipt.json`. The frame-layout repair changes the
module bytes and census count to 28, and the D2a repair adds the tentative
module to the gate; that receipt is historical evidence for `2f2fd9f`. A fresh
D2a receipt is evidence for the committed D2a bytes and is recorded outside the
repository beside the gate logs.

## 9. Residuals

- The executor-level all-input decision theorem is missing (owner: the next
  executor work or a semantics change).
- The frame-sizing **gap** is repaired: `openFrame` uses the cursor-aligned
  layout and `haveSubUids_frame_fits` pins the 48-byte frame over the failing
  authorization body.
- No NSS plugin semantics and no `commonio` store equality (excluded).
- The tentative-global gap and the self-map unreachable residual are repaired
  with evidence: file-scope tentative definitions are allocated as typed
  zero-initialised globals (T1–T12), E2/E3/E4 no longer fault, N1 observes the
  null `subid_nss` pointer, H1 reaches `have_range`, and the singleton self-map
  branch is accepted in E2.
- `verify_ranges`' rejection is the body's `fprintf`/`exit` failure branch, not
  a return; the model's `.rejected` is the transcription's abstraction (owner:
  the flow bridge).
- The `funcTable` length side condition on `funcAt?_libFuncBlock` and
  `callWith_indirect_libFunc_faults` is a hypothesis of the obstruction, not
  discharged for an arbitrary table.
- `Sealean/C/Source/Admission/Eval.lean` still zeroes aggregate initialisers
  with `zeroRefObj` (raw bytes) before writing items; D2a's typed zeroing covers
  tentative (`init = none`) globals and `allocateGlobals`' pre-initialiser state.
- Pages outside the paths changed by D2a retain historical reachability prose
  and recorded counts: `docs/newuidmap.md` §18.1 X1 still states the
  tentative-global obstruction; `docs/planning/newuidmap-semantics-pilot.md` §6
  still states the frame-fault obstruction; `docs/newuidmap.md`,
  `docs/planning/newuidmap-refinement-admission.md` and
  `tests/newuidmap/refinement/admission/admission.contract.md` still show the
  recorded `PASS type nss` row declaring `globals=0`;
  `docs/planning/ROADMAP.newuidmap-execution.md`'s D1-delivered record keeps
  the tentative gap and the 28-report, 8-guard, 11/11-row gate counts; and
  `docs/planning/ROADMAP.newuidmap-semantics.md`'s S2/S3 outcome strings keep
  the frame-fault obstruction wording.
- The roadmap's S2 sentence is reconciled with the delivered narrowing by S7.
