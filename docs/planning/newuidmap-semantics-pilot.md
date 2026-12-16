# newuidmap C-semantics bridge: the pilot flow

This page records S6 of [ROADMAP.newuidmap-semantics.md](ROADMAP.newuidmap-semantics.md):
the C semantics' per-unit executions of `newuidmap`'s mapping flow composed into
the model's flow outcome and the `write_full` boundary, with the flow-level
obstructions that keep a single raw execution of the flow from existing. S0's
reference decision is [newuidmap-semantics.md](newuidmap-semantics.md); S1's
execution of the admitted closure is
[newuidmap-semantics-coverage.md](newuidmap-semantics-coverage.md); the per-unit
bridges are [newuidmap-semantics-authorization.md](newuidmap-semantics-authorization.md),
[newuidmap-semantics-serialization.md](newuidmap-semantics-serialization.md) and
[newuidmap-semantics-write.md](newuidmap-semantics-write.md); the delivered
refinement is [newuidmap.md](../newuidmap.md) §13–§19 and the flow transcription
is [newuidmap-refinement-pilot.md](newuidmap-refinement-pilot.md).

The module is `Sealean/Newuidmap/Bridge/Pilot.lean`. Its theorem set is
kernel-checked; the axiom census is §8. The item's outcome names an equality
between the C semantics' execution of the flow and `pilot_compose`; §3 states
the composition that closes at the per-unit boundary, and §4 states why a raw
flow run does not exist on this tree. The delivered result is partial at that
boundary, the same posture S2–S4 take.

## 1. Scope and status

- **Delivered.** The flow vocabulary and the six flow outcomes (§3): delivery,
  authorization refusal, parse refusal, row-array allocation refusal, buffer
  allocation failure, and write failure; the three flow-level obstruction facts
  (§4); the three non-vacuity witnesses (§5); the conditioned composition of
  S2's authorization decision, S3's serializer transfer, S4's write request and
  `write_full` boundary, S0's parse result and S1's executor refinement (§3);
  the harness and kernel receipt (§8).
- **Not claimed.** No committed source `Program` for the flow or for any of its
  units, so no single source run of `main`; S6's source-layer flow bridge makes
  no source `Program` or flow-execution claim (D2c's pinned typed execution
  witness is separate and §10 records it, not a source `Program` run); no raw
  executor run of the closure's bodies on the source tree; no heap or block correspondence between `WState.obj.mem` and the
  source `Mem`; no kernel-checked `outOfBounds` for `have_sub_uids` (that
  historical fault was repaired by D1; §4 records the history); no compiler,
  binary, ABI, linker or machine-code
  correspondence; no kernel application; no claim about the target file.
- **Owned paths.** `Sealean/Newuidmap/Bridge/Pilot.lean`,
  `tests/newuidmap/bridge/pilot/`, and this page.

The roadmap item's sentence is quoted so the narrowing is not silent:

> "The C semantics' execution of the actual `newuidmap` flow (argv and the
> snapshot through the verifier and serializer to the model's `write_full`
> `Step`) has the same observable as `pilot_compose` for all admitted inputs,
> including rejection and allocation failure; kernel receipt."

What is proved is that a flow whose per-unit C observables are the bridges'
observables has `cPilotFlow`'s outcome and `pilot_compose`'s boundary facts, for
the entry shape and the admitted row bounds. What is not proved is that one C
execution of the flow attains those observables; §4 is the measured reason.

## 2. The flow and its observable

`cPilotFlow` (`Sealean/Newuidmap/RefinementPilot.lean:210`) transcribes `main`'s
mapping flow on the shifted argument pair (`argc` is the C call's `argc - 2`,
`argv` is `argv + 2`): `get_map_ranges`, `verify_ranges`, the row-array and
`bufSize` buffer allocations, the `%lu %lu %lu\n` serializer loop and the
instrumented `write_full`. Its observable is `FlowOutcome` (`:200`):

| outcome | when |
| --- | --- |
| `.noRequest` | the entry shape or the parser refuses, the authorization decision is negative, or the row-array `calloc` fails |
| `.allocFailure` | the verified rows reach the buffer allocation and the heap cannot allocate |
| `.writeFailure rows bytes res` | the request reaches the `write_full` loop and the loop returns `-1` |
| `.delivered rows bytes` | the loop returns `0` |

`pilot_compose` (`Sealean/Newuidmap/Pilot.lean:224`) is the model's delivery
boundary: `verifyInputs` returns the parsed rows, `newuidmapWrite` issues the
request, the request bytes decode to the C `struct map_range` list, every row is
`Authorized` at the store's own rows, the `writeFullKernel` pre and post hold,
and the model's `Step` is the `write_full` call. The flow's observable is the
same value at the four branches; the content of the composition is that the C
authorization decision, the C request bytes and the C write result are those
values.

## 3. The conditioned composition

The module composes the per-unit bridges; it does not re-prove them. The
premises are these, one per unit:

| unit | C-side observable | premise | source |
| --- | --- | --- | --- |
| parse | `cGetMapRanges ranges argc is true = some (RowsToC rs)` | `parseRows is = some rs` and the entry shape | `getMapRanges_refines` (`Sealean/Newuidmap/Refinement.lean:366`); S0's measured gap (§4) |
| authorization | `cVerifyRangesWith ans v.snap.uid (RowsToC rs)` | `BackendAgrees v ans` (S2's interface) and the decision | `cVerifyRangesWith_eq` (`Bridge/Authorization.lean:193`) |
| serializer | the source/executor run at the request bytes | `ExecutorRefines`, the run, the returned value, the rendered payload, heap agreement at the buffer | `sourceRequestBytes_of_executor` (`Bridge/Serialization.lean:134`) |
| write | `cWriteFull (requestBytes rs).length steps` | the loop's result and the model's `writeFullKernel` boundary | `writeRequest_post`/`writeRequest_step` (`Sealean/Newuidmap/Write.lean:391`, `:412`), `writeRequest_observable` (`Bridge/Write.lean:148`) |

The six outcomes, each all-input at its premises:

| theorem | conclusion |
| --- | --- |
| flow_delivered | `.delivered (RowsToC rs) (requestBytes rs)`, the S3 `SourceRequestBytes`, `verifyInputs = some rs`, and the `newuidmapWrite` request with the `write_full` pre/post and `Step` |
| flow_auth_reject | `.noRequest`, `verifyInputs = none`, `newuidmapWrite = .rejected`, not a request |
| flow_parse_reject | `.noRequest`, `verifyInputs = none`, `.rejected`, not a request |
| flow_row_alloc_reject | `cGetMapRanges … false = none` and `.noRequest` — the C-only exit with no model counterpart |
| flow_buffer_alloc_failure | `.allocFailure`, `newuidmapWrite = .allocFailure`, `XmallocExit [bufSize n]`, not a request |
| flow_write_failure | `.writeFailure … (-1)`, `verifyInputs = some rs`, the request, and the `-1` boundary pre/post and `Step` |

Two helper lemmas carry the reading: `flow_getMapRanges` is the entry-shape
parse equation and `flow_verify_of_decision` turns S2's positive decision into
`cVerifyRanges = true` and `verifyRows = some rs`. The delivery theorem's
`buf'`/`m'` are the model's `newuidmapWrite` buffer and heap; the executor's
`buf`/`st'` are the serializer's. They are deliberately separate existentials:
no block correspondence between the two heaps exists (G3, §4), and the theorem
must not read as one heap.

The parse, both allocation outcomes, the refusal pair and the write failure are
proved at the same boundary without new per-unit lemmas. The delivery branch is
the only one whose C side is a source/executor run, and it is the one S3's
composition conditions. The parse refusal carries the parser's answer
(`parseRows is = none`) and the entry shape; the row-array refusal carries no
input premise beyond its universals; the authorization, buffer allocation and
write branches carry `BackendAgrees` and their named decision, loop result or heap premise.

## 4. The obstruction facts

A single raw execution of the flow does not exist on this tree. The module pins
the flow-level facts; the deeper per-unit measurements are cited, not restated.

| id | fact | statement |
| --- | --- | --- |
| O1 | `shippedProgram_no_flow` | the emitted program has no `main`, `get_map_ranges`, `verify_ranges`, `write_mapping`, `write_full`, `have_sub_uids` or `seprintf` entry, so no source run of the flow or of a composed unit exists |
| O2 | `flow_externs_unrouted` | `have_sub_uids` and `seprintf` have no frozen row, and the uninterpreted source transition faults all three of the flow's calls (`strtoumax`, `have_sub_uids`, `seprintf`) |
| O3 | `haveSubUids_frame_layout` | `32 + (8 + 1 + 4) < alignTo 41 4 + 4 ∧ alignTo 41 4 + 4 = 48`: the old packed `openFrame` size (45 bytes) was below the `.decl` placement's end (48), the arithmetic behind S2's `outOfBounds`; the cursor-aligned layout reserves 48 and covers it |

The same absence is established piecewise for the conversion and write units
by `shippedProgram_no_conversion` (`Bridge/Conversion.lean:36`) and
`shippedProgram_no_write_full` (`Bridge/Write.lean:195`); the authorization and
serializer entries are absent from the emitted inventory itself, whose nine
functions are the JSON reader's. The emitted program is
`c/json_parser.c` only (`Sealean/C/Source/Program.lean:1051`), with its nine
functions at `:1241`. O2's transition half is `extern_layer_strtoumax`
(`Bridge/Conversion.lean:54`), `externExec_haveSubUids`
(`Bridge/Authorization.lean:238`) and `externExec_seprintf`
(`Bridge/Serialization.lean:484`); its row half is `haveSubUids_no_row`
(`Bridge/Authorization.lean:229`) and `seprintf_not_a_row`
(`Bridge/Serialization.lean:530`).

The pinned typed execution witness in §10 is separate from S6's source-Program
obstruction O1–O3: it runs the actual imported bodies over the committed typed
artifact through the typed executor, not a source `Program`.

The old packed `openFrame` 45-byte frame for `have_sub_uids` was a measured S2
row, not a theorem of this item; it was repaired by D1's cursor-aligned layout to
48 bytes (`haveSubUids_frame_fits`), and the tentative `nss` globals were
repaired by D2a (`pinned_nss_tentative_globals`, `pinned_nss_globals_zero`).
E2 reaches the self-map branch and E3/E4 reach the backend/refusal paths, with
no current frame or tentative-global obstruction
([newuidmap-semantics-authorization.md](newuidmap-semantics-authorization.md)
§5–§6). O3 remains the recorded arithmetic of the historical measurement.

The serializer's gap is S3's: `seprintf` has no row and no transition
(`sStep_seprintf_faults`, `Bridge/Serialization.lean:513`), and the frozen
`vsnprintf` post does not determine the rendered bytes
(`vsnprintfPost_underdetermined`, `:472`). The write body's gap is S4's G1–G3:
no committed `write_full` term (`shippedProgram_no_write_full`), the
value-only `ExecutorRefines` transfer (`executorRefines_transfer`,
`Bridge/Write.lean:428`) against `cWriteFull_not_value_determined` (`:500`), and
the heap gap pinned by `seven_frame_block_outside_source_heap` (`:511`). The
parse gap is S0's: no emitted conversion program and no `strtoumax` transition
(`shippedProgram_no_conversion`, `extern_layer_strtoumax`), and no address for a
local (`evalAddr_local_faults`, `Bridge/Conversion.lean:122`).

## 5. Non-vacuity

Three witness theorems inhabit the flow statements at concrete inputs:

| witness | instance | what it shows |
| --- | --- | --- |
| flow_delivered_emptyRequest | the S3 `emptyRequest` executor at the zero-row request, `ranges = 0`, `argc = 0`, `Mem.empty` | `flow_delivered`'s five premises (`ExecutorRefines`, the run, the value, the payload, the heap agreement) are simultaneously satisfiable, and the flow delivers; the zero-row request is the case where the source run returns the request length and needs no payload bytes, so the heap agreement closes by `rfl` |
| flow_auth_reject_gapped | `pilotGapped` over `gappedRows` with `[gapInputs]`: the store has 300 and 302 but not 300..302 | S2's `BackendAgrees` is satisfiable and the decision is negative, so the refusal branch is not vacuous |
| flow_buffer_alloc_failure_occupiedHeap | `twoRowVerifier` with `[row100, row102]` on `occupiedHeap` (`Sealean/Newuidmap/Alloc.lean:1416`, `nextFresh = false`) | the allocation-failure branch is reached with the request-formation premises satisfied and `XmallocExit [bufSize 2]` holding |

The delivery witness is degenerate in rows but not in structure: it runs a real
committed executor, its source refinement, and the `write_full` boundary at
length zero. The other two are at the model's own fixtures. The write-failure
branch has no separate witness theorem; its instance is `steps = [.failed]` at
the two-row request, and `Fixtures.lean:26` decides
`cWriteFull 6 [.failed] = (-1, 0)`.

## 6. The ladder

| level | state |
| --- | --- |
| parse | transcription equality all-input (`getMapRanges_refines`); the C conversion is S0's measured obstruction; `flow_getMapRanges` states the C parse equation from the `parseRows = some rs` premise |
| authorization | S2's decision equality and rejections all-input at `BackendAgrees`; D1's frame repair and D2a's tentative-global repair are in place, and D2c §10's pinned typed-execution witness reaches a non-empty decision |
| serializer | S3's transfer to `SourceRequestBytes` conditional on `ExecutorRefines` and the run, the value, the payload and heap agreement; `seprintf` has no transition or row |
| write | S4's transcription side all-input three-way, the two concrete `write` steps, and the value-only executor transfer; G1–G3 open |
| flow | the six outcomes composed at the per-unit boundary; O1–O3 pin the absent raw run |

The flow is therefore **all admitted inputs at the per-unit premises**, with the
delivery branch carrying S3's five named premises (`ExecutorRefines`, the run,
the value, the payload and the heap agreement), the authorization, buffer
allocation and write branches carrying S2's `BackendAgrees`, the parse refusal
branch carrying the parser's answer and the entry shape, and the row-array
refusal branch carrying only its universals. It is not an all-input theorem
about a raw execution of `main`.

## 7. Trusted and excluded

- **Trusted, unchanged.** The 85 frozen extern contracts
  (`Sealean/Semantics/ExternInventory.lean:216`, `rows_length :316`), the
  semantics' own value/memory model, Clang as the parser that produced the
  recorded Cabs dumps, and the recorded dumps' correspondence to the pinned
  source (S1 §2). S2's interface premise is trusted as stated: the backend
  answers agree with `haveSubUids` and a positive answer covers the interval.
- **Measured, not trusted.** The `have_sub_uids` frame fault is historical (S2's
  harness row, repaired by D1), not a current measurement; the admitted body
  shapes (S1/S3's gate rows), and the absence of a block
  correspondence (an inspection claim with anchors, S1 §5, S4 §6).
- **Excluded, unchanged.** Compiler, binary, ABI, linker and machine-code
  correspondence; kernel application of a mapping; the NSS plugin; live and
  `commonio` store equality; the numeric-login-name grant/refusal
  correspondence (bounded by the proved two-sided counterexample); the target
  file's bytes and any partial prefix outside `Mem`.

## 8. Checks and kernel receipt

The item harness is `bash tests/newuidmap/bridge/pilot/run.sh`:

- `--axioms` builds `Sealean.Newuidmap.Bridge.Pilot`, scans it for `sorry`,
  requires one `#print axioms` report per census declaration inside
  `{propext, Classical.choice, Quot.sound}` with no `sorryAx`, and compares this
  page's table cell-for-cell with the reports.
- `--fixtures` elaborates `tests/newuidmap/bridge/pilot/Fixtures.lean` and
  requires its thirteen `#guard` rows.
- `--digest` checks `source-digest.tsv` over the module, `Check.lean`,
  `Fixtures.lean` and `run.sh`.
- `--docs` checks this page's required tokens and its declared counts.
- `--negative` runs four mutation controls, each with a positive control: a
  duplicated census name in a copied `Check.lean`, a page missing a required
  token, a falsified fixture guard, and a stub `lake` whose `env lean` fails.

No check runs unless its mode is selected; `--all` selects every mode. The
module depends on the sibling bridge modules' proved statements and adds no
axiom, no `sorry`, and no `native_decide`.

The page's checked counts:

```text
census rows: 14
guard rows: 13
obstruction rows: 3
```

The repository gate is the standard one:

```sh
~/.elan/bin/lake build && bash tests/checks/axioms.sh && \
  bash tools/check_parser_source.sh --gate
```

On the delivered bytes it exits 0: the whole build succeeds, the axiom check
passes, and the source gate prints
`source gate OK (C revision ca08baf444f2ae191521589d4be899881e9fdd440988ac7685944d6a9daa7b37)`
with sixteen reports inside `{propext, Classical.choice, Quot.sound}`. The gate
log is retained as `evidence-s6/evidence-s6/gate.log` (sha256
`d171ffac61f9565c6bb451fa61ef900b3bd3b2b91880fbeeebcc3ce8e0a55b0c`). The item
harness's `--all` run prints one `PASS` row per check plus its five `PASS mode`
rows, with the four `REJECT` mutation controls and their positive controls.

The kernel receipt is `evidence-s6/evidence-s6/proof-receipt.json` under the
run's evidence root. It binds `Sealean.Newuidmap.Bridge.Pilot` at source sha256
`e959e366016f36a9b0b03a8c7a554a29cb9f3f0108d4d0f7c2d673811ba6e9f6` (the module's
bytes), target `Sealean`, toolchain `leanprover/lean4:v4.35.0`, and a fresh
whole-module build (`provenance.kind = "fresh"`, `status = "completed"`,
`Build completed successfully (85 jobs).`), with the 14 assumption rows. The
trace is `module.olean.trace` (copied from
`.lake/build/lib/lean/Sealean/Newuidmap/Bridge/Pilot.trace`) with sha256
`54f3acfe177aa3e16814dcbd6c2dfe844bc30fff52a486c64c0ca5e744dcaf3a`; the build
log's sha256 is `887c07f07d6c0e31d11047cb9222205bfd9887ffcbfa1547ce86ba33a5cbfd9e`,
the assumption report's is
`156ab7194417109e2093bef324b68ccf399b5e052e5fe5aefea6aa845bf4a420`, and the
receipt file's is
`2c7c923a9b3926d46ef6625651602b75032f5b4e05cc176fb2b3f95e38cb9189`. The
`omp-proof axioms` replay exits 0 with every `excess` list empty.

| declaration | axioms |
| --- | --- |
| `flow_getMapRanges` | propext, Quot.sound |
| `flow_verify_of_decision` | propext |
| `flow_delivered` | propext, Classical.choice, Quot.sound |
| `flow_auth_reject` | propext, Quot.sound |
| `flow_parse_reject` | propext, Quot.sound |
| `flow_row_alloc_reject` | propext |
| `flow_buffer_alloc_failure` | propext, Classical.choice, Quot.sound |
| `flow_write_failure` | propext, Classical.choice, Quot.sound |
| `shippedProgram_no_flow` | propext, Classical.choice, Quot.sound |
| `flow_externs_unrouted` | propext, Classical.choice, Quot.sound |
| `haveSubUids_frame_layout` | none |
| `flow_delivered_emptyRequest` | propext, Classical.choice, Quot.sound |
| `flow_auth_reject_gapped` | propext, Quot.sound |
| `flow_buffer_alloc_failure_occupiedHeap` | propext, Classical.choice, Quot.sound |

The census is the kernel assumption report of these fourteen declarations; the
harness compares every row with the report it parses, so a row that overstates
its set fails the gate. No module in the change carries `sorryAx`, `sorry`, an
`axiom` declaration or `native_decide`.

## 9. What is not claimed

- That the C semantics executes the flow, or any of its units' bodies, on this
  tree (S6's source-layer non-claim; §10 is the pinned typed-executor witness,
  not a source `Program` run). O1–O3 are the reasons; no committed term exists to reduce.
- That `hagree` is discharged by a heap correspondence: it holds at the
  zero-payload witness by `rfl`, but no block correspondence between the
  executor's `WState.obj.mem` and the source `Mem` is proved, and the identity
  reading is false (`seven_frame_block_outside_source_heap`).
- That `have_sub_uids` faults `outOfBounds`: that was the historical S2
  measurement, repaired by D1; no current `outOfBounds` theorem is claimed, and
  O3 records the historical arithmetic only.
- That the request buffer is the executor's buffer or one heap; §3 keeps the
  model's `buf'`/`m'` and the executor's `buf`/`st'` separate.
- That the source layer observes `errno` the `write_full` body reads; the
  executor's cell is the channel (S1 §8), and S4's `EINTR` retry stays outside
  the frozen row.
- Anything about the target file's bytes or a partial prefix outside `Mem`.

## 10. Pinned typed execution witness (D2c)

This section records the pinned typed execution witness over the committed
typed artifact `tests/newuidmap/bridge/pinned/closure.typed.txt` (bound by
`pin.tsv` to upstream shadow-utils commit
`038dee1daf6f100f1c5f290d70c0f2aff79c6b37`, the recorded profile config
fingerprint and the 38 AST/layout dumps). The module is
`Sealean/Newuidmap/Bridge/Pinned.lean`; it imports the pinned admission module
read-only, keeps `Bridge/Pilot.lean` and `Bridge/Interface.lean`, and adds the
witness state, oracle, entry unit, and 11 theorems.

**Fixture and entry.** The genuine-grant row has distinct inside/outside
fields: `witnessRowUpper = 1000`, `witnessRowLower = 100000`,
`witnessRowCount = 1`, owner `"alice"` and `pwUid = 1000`; the rendered row is
`1000 100000 1\n` (`witnessRowBytes`), formatted by `%lu %lu %lu\n` at
buffer size 67. `witnessState` fixes the explicit block layout: passwd record
with `pw_uid = 1000`, shareable owner/argument/format strings, argument vector
pointers, fd 0 on `"uid_map"`, primed `subordinate_uid_db` (`alice:100000:1`)
and the self-map/refusal range blocks, and the NSS flag/pointer globals.
`witnessEntryFunc` (`d2Witness`) calls `get_map_ranges`, calls the pinned
`verify_ranges` through the sixth parameter (indirect dispatch to its pinned
static address), then calls `write_mapping`; `witnessFuel = 1024`.
`WitnessStateReady witnessState` is checked by kernel reduction.

**External services.** `WitnessOracleContract witnessOracle` names every
external service on the path. Frozen row posts apply to `calloc`, `fopen`,
`__errno_location`, `strcmp`, `bzero`, `geteuid`, `syscall` at 126, `write`,
`close`, `free`, `__builtin_c23_va_start`, `__builtin_va_end`, and the frozen
`vsnprintf` post; the four witness-local named contracts are `WitnessBase0Post`
for base-0 `strtoimax`/`strtoumax`, `WitnessVsnprintfRowPost` for the exact
rendered row bytes, `WitnessReallocarrayNullPost` for null-base `reallocarray`,
and `WitnessSyscallOpenat2Post` for `syscall(437, ...)` returning modeled fd 0
with fd 0 pre-installed at `"uid_map"`.

**Theorems and trace.** The 11 kernel-checked theorems are
`witness_imported_bodies`, `witnessState_ready`,
`witness_verify_ranges_dispatch`, `witnessOracle_realizes`,
`witness_stages`, `witness_continuous`, `have_range_grant_reachable`,
`selfmap_branch_reachable`, `verify_range_refusal_reachable`,
`witness_row_encoding` and `pinned_witness_delivery`
(`witness_continuous` is the continuous entry witness). The staged trace rows
in `tests/newuidmap/bridge/pinned/trace.tsv` are `C1` conversion
`1000,100000,1`, `V1` grant/verification, `V2` self-map branch, `V3` refusal,
`F1` formatted row and write length 14, `W1` entry result 0 and exact file
bytes, and `R1` ready state. The pinned harness `tests/newuidmap/bridge/pinned/run.sh`
selects `--witness-axioms`, `--witness` and `--witness-negative`; the
`--witness-axioms` row requires 11 theorem reports and eight witness guards,
`--witness` requires the seven trace rows, and `--witness-negative` carries
positive controls plus three mutation rejections. The witness identity is the
row of 11 theorem names and the seven trace rows above; no theorem is advertised
beyond that kernel-checked row.

**Compiler and evaluator guards.** `tests/newuidmap/bridge/pinned/SemanticsCheck.lean`
elaborates nine `#guard` rows under `--witness`: scalar compound literals in
`Eval.lean` evaluate to the stored scalar value while aggregate compound
literals keep the fresh object's address; direct declared library calls with no
program body in `Exec.lean` dispatch the frozen extern row when `libSig` names
one and otherwise keep the `invalidPointer` fault; and the evaluator and
compiler recursions in `Eval.lean` and `Exec.lean` use explicit `Nat.rec`
dispatchers, with `compileStmt`/`compileList` bounding statement and list
levels by `2 * stmtWeight` and `2 * blockWeight + 1`; empty, nested and function
body blocks are covered by the compiler guards. The witness definitions and
theorem statements are those listed above.

**Trust boundary and exclusions.** Trusted machinery: the committed typed
artifact and its manifest/regeneration pin, Clang AST/layout dumps and the
recorded atomic shim, the pinned admission elaboration, and the 85 frozen
extern contracts. Not claimed: no source `Program` for the pinned units, no
compiler/ABI/binary/linker/machine/kernel-installation correspondence, no live
NSS/plugin/store equality; the general contracts are D3a/D3b's, the pinned
all-input write-request theorem is D4's (`Bridge/WriteRequest.lean`), the
published direct boundary is D5's (`Bridge/Publication.lean`), and relational
reconciliation is not claimed because no consumer requires it. `verify_ranges`
is reached only via the pinned address and
indirect dispatch. The pinned page (§6) records the pinned artifact's scope;
this section records the typed-execution witness.

The witness axiom census on the delivered bytes reports no axioms for
`witness_imported_bodies` and `witness_row_encoding`, `propext` for
`witness_verify_ranges_dispatch`, and `propext`, `Classical.choice`,
`Quot.sound` for the other eight witness theorems; no row contains `sorryAx`.

| declaration | axioms |
| --- | --- |
| `witness_imported_bodies` | none |
| `witnessState_ready` | propext, Classical.choice, Quot.sound |
| `witness_verify_ranges_dispatch` | propext |
| `witnessOracle_realizes` | propext, Classical.choice, Quot.sound |
| `witness_stages` | propext, Classical.choice, Quot.sound |
| `witness_continuous` | propext, Classical.choice, Quot.sound |
| `have_range_grant_reachable` | propext, Classical.choice, Quot.sound |
| `selfmap_branch_reachable` | propext, Classical.choice, Quot.sound |
| `verify_range_refusal_reachable` | propext, Classical.choice, Quot.sound |
| `witness_row_encoding` | none |
| `pinned_witness_delivery` | propext, Classical.choice, Quot.sound |

The kernel receipt for `Sealean/Newuidmap/Bridge/Pinned.lean` is retained
outside the repository. It binds the committed module bytes (source sha256
`3973545da221a0008dbce8143efde89a9f76173b62b342665747c2d7bf280573`), target
`Sealean`, toolchain `leanprover/lean4:v4.35.0`, and a fresh whole-module build
(`provenance.kind = "fresh"`, `status = "completed"`, `Build completed
successfully (42 jobs).`) with 2414 import rows and the 11 assumption rows.
The root OLean sha256 is
`12b95b72093bc7d952a30804f0206b0cde72317f7f3fc1cd4f0810136f2e7f53`, the
setup sha256 is
`9411bc37790526f4eba0db54ad979c53b3e8e9443d6cb101bd11bd3b596eb970`, the
trace `module.olean.trace` sha256 is
`ef4b55d759b4b4666cd105a28c0a161e3041a11e01dbdd4d7d902c9c2a3e7bbc`, the
build log sha256 is
`fa132569be5395a31f1d163b45158e6449331dd0c85396a380238d86248d3ef8`, the
assumption report `axioms.txt` sha256 is
`b64724a126f9f0c18b664f845ddf70a288bbc564b8f33b847e9393eae217d70e`, the
`proof-receipt.json` sha256 is
`67d71ff6f965c054c69f7ba33936585f8e39e6db0db54f29de6558a37e8f8cd9`, and
the `omp-proof axioms` report sha256 is
`e767ba25d622a5fcaeb6a5e6292a3e3c61ff88509ffd984ce59ae8fcb5dd623f`. The
axiom replay exits 0 with every `excess` list empty.
