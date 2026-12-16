# newuidmap C-semantics bridge: the published final boundary

This page records D5 of
[ROADMAP.newuidmap-execution.md](ROADMAP.newuidmap-execution.md) and the
predecessor S0–S7 semantics roadmap
[ROADMAP.newuidmap-semantics.md](ROADMAP.newuidmap-semantics.md):
the published direct typed-semantics write-request boundary in
`Sealean/Newuidmap/Bridge/Publication.lean`, its exact statements, trust
boundary, exclusions, consumed contracts, kernel receipt and pure-axiom census,
the consumer-census decision not to claim relational reconciliation, and the
reconciled record. The predecessor results are the refinement record
[newuidmap.md](../newuidmap.md) §13–§19, the write-request page
[newuidmap-semantics-write.md](newuidmap-semantics-write.md), the backend page
[newuidmap-semantics-backend.md](newuidmap-semantics-backend.md), the
environment page [newuidmap-semantics-environment.md](newuidmap-semantics-environment.md),
the pinned page [newuidmap-semantics-pinned.md](newuidmap-semantics-pinned.md),
and the pilot page [newuidmap-semantics-pilot.md](newuidmap-semantics-pilot.md).

The active all-input totality and fault-freedom results over the pinned
selected bodies are recorded on
[newuidmap-semantics-totality.md](newuidmap-semantics-totality.md), with the
harness under `tests/newuidmap/bridge/totality`. Those results are additive to
the published D5 boundary below; the D5 statements, receipts and historical
gate rows remain as recorded.

## 1. Scope, decision and provenance

**Scope.** `Sealean/Newuidmap/Bridge/Publication.lean` is a leaf bridge module
that packages D4's reached `write(2)` call-boundary theorem under a named
stable-snapshot local-file boundary, adds stable-snapshot realization,
decode/authorization, initialized-prefix and written-prefix/event observations,
and provides two nonvacuity witnesses. It changes no other Lean module and adds
no `sorry`, `native_decide` or declared `axiom`. Its committed identity is:

- commit `b31b6114e568668744dc0ddf26cb2a39ab2e9b3d`
- source sha256
  `f8c3857db00e75fa9e373b204ca4c15c5a67dcac7d9406adc75ce16e5ff1b1e0`

**Decision: direct typed-semantics boundary, no relational reconciliation.** The
consumer census looked for consumers of the older relational or executor
statements and found none requiring a reachable-block, permission, pointer or
bytes relation, or a shared event observation. The disposition is:

| consumer location | what it consumes | needs a relational heap/event statement? |
| --- | --- | --- |
| `Sealean/C/Source/Admission/Refinement.lean:38` | defines `ExecutorRefines`, returned value only (`r.v = v`), no `r.mem`/state conjunct | no; kept as the declared value-only relation (T12) |
| `Sealean/Newuidmap/Bridge/Serialization.lean:134,860` | `sourceRequestBytes_of_executor`/`executorFormatRow_of_externStep`: `ExecutorRefines` plus `hval`, `hpayload`, `hagree` and the formatter contract | no; premises are named on each theorem |
| `Sealean/Newuidmap/Bridge/Environment.lean:146` | `executor_env_bridge`: `ExecutorRefines` plus `EnvExecutorBridge`/`readEnv` projection and `input` | no; the projection premise T11 is the explicit interface |
| `Sealean/Newuidmap/Bridge/Pilot.lean:75,122,149,164,174,195` | `flow_delivered` and the flow outcomes consume `ExecutorRefines` and per-unit premises | no; each theorem keeps model and executor heaps separate (G3) |
| `Sealean/Newuidmap/Bridge/Write.lean:428,500,511` | `executorRefines_transfer` is value-only; `cWriteFull_not_value_determined` proves the written prefix is not value-determined | no; written-prefix information is carried on the transcription side by `WriteObservable`/`cWriteFull_bytes_spec` |
| `Sealean/Newuidmap/Bridge/WriteRequest.lean:852,916,931` | D4 direct pinned call-boundary theorem under `PinnedWriteRequestRealizes`; uses capture oracles and `WriteOracleContract`, not `ExecutorRefines` | no; the theorem stops at the call boundary and carries `WriteCallOutcomeObserved`/`writePost` outcome separately |
| `docs/newuidmap.md` §13, §16 T12, §18.1 X5; `newuidmap-semantics-write.md` §6; `newuidmap-semantics-pilot.md` §9 | document the value-only observable and the open gaps | no consumer references a reachable-block, permission, pointer-value, byte relation or shared event observation |

The non-value-determined written prefix is observed separately by
`PublishedWrittenPrefixOutcome` and by `PublishedWriteCallEvent`/
`writePost_outcome`; the reached call boundary is the end of the published
claim. The refinement modules therefore stay byte-identical:

| module | source sha256 |
| --- | --- |
| `Sealean/C/Source/Admission/Refinement.lean` | `06244f3cf253b18f8e336a41f9189f7ca6eda182b6138635d3f1a82a55577d95` |
| `Sealean/Newuidmap/Refinement.lean` | `33d97db0814fdc02aa7953b18749260957f5d66689916eac58587715f07e448c` |
| `Sealean/Newuidmap/RefinementPilot.lean` | `0a297c5bf35adcc849afed343ff0695cbd6c244c46cb65445aabef4a4d54bc57` |
| `Sealean/Newuidmap/RefinementEnv.lean` | `8bcceda0dd2d75024ec9af65f48bc7c9ffa2696df718550e4297684b535dbb5c` |

## 2. Exact published statements

The ten public declarations below are reproduced from the committed
`Sealean/Newuidmap/Bridge/Publication.lean`; proof bodies are omitted and the
definition bodies are included because they are the published predicates. Line
anchors are in the committed module.

`PublishedWriteBoundary` (`:29`), `PublishedWriteCallEvent` (`:42`) and
`PublishedWrittenPrefixOutcome` (`:52`):

```lean
/-- The published trust boundary: a coherent stable delegation snapshot over
the local-file profile, an accepted verifier decision under the derived
snapshot answer, a bound caller, the reached pinned write-mapping capture,
a map-file pointer, descriptor/length bounds, and the request-byte length. -/
def PublishedWriteBoundary (s : StableDelegationSnapshot)
    (req : PinnedWriteRequest) : Prop :=
  cVerifyRangesWith (stableSnapshotAnswer s) (stableVerifier s).snap.uid
      (RowsToC req.parsed) = true ∧
    CallerBound req (stableVerifier s) ∧
    PinnedWriteMappingReach req ∧
    (∃ (b : Block) (o : Offset), req.mapFile = .ptr b o) ∧
    req.inputFd < 2 ^ 64 ∧
    req.len < 2 ^ 64 ∧
    req.len = (requestBytes req.parsed).length

/-- The published call-boundary event: boundary observations, the outcome
observation, and the expected call-time pre record. -/
def PublishedWriteCallEvent (req : PinnedWriteRequest)
    (capture : CapturedWriteCall) : Prop :=
  WriteCallBoundaryObserved req capture ∧
    WriteCallOutcomeObserved req capture ∧
    capture.pre = expectedPreWith req capture.pre.bufBlockPresent
      capture.pre.bufExtentFit capture.pre.callErrno

/-- The written-prefix/return-status observation of the `write_full`
transcription at the request-byte count, stated separately from the request
bytes and from any heap relation. -/
def PublishedWrittenPrefixOutcome (rows : List ParsedRow)
    (steps : List WriteStep) : Prop :=
  let r := cWriteFull (requestBytes rows).length steps
  (r.1 = 0 ∧ r.2 = (requestBytes rows).length) ∨
    (r.1 = -1 ∧ r.2 ≤ (requestBytes rows).length)
```

`published_local_file_realizes` (`:165`):

```lean
theorem published_local_file_realizes (s : StableDelegationSnapshot)
    (req : PinnedWriteRequest) (h : PublishedWriteBoundary s req) :
    PinnedWriteRequestRealizes req (stableVerifier s) (stableSnapshotAnswer s)
```

`published_write_request_boundary` (`:174`):

```lean
theorem published_write_request_boundary
    {s : StableDelegationSnapshot} {req : PinnedWriteRequest}
    (hboundary : PublishedWriteBoundary s req)
    (hcontract : WriteOracleContract req.o) :
    ∃ (stEnd : WState) (vEnd : Val) (blockPresent extentFit : Bool)
      (callErrno : Option Sealean.Extern.Errno) (outcome : CapturedOutcome),
      let capture : CapturedWriteCall :=
        expectedCaptureWith req blockPresent extentFit callErrno outcome
      runUnit req.ctx
          (writeCallCaptureOracle req.o req.inputFd req.buf req.off req.len
            req.mapFile req.mapFilePath)
          "idmapping" "write_mapping" req.fuel req.stVerify
          [.int (req.inputFd : Int), .int (req.parsed.length : Int),
           req.mapsPtr, req.mapFile, .int (req.uid : Int)] = .ok (stEnd, vEnd) ∧
      stEnd.world.log = writeCallCaptureEntries capture ++ req.stVerify.world.log ∧
      writeCallOutcomeValidB req.len outcome.result outcome.errnoAfter = true ∧
      PublishedWriteCallEvent req capture ∧
      capture.pre = expectedPreWith req blockPresent extentFit callErrno ∧
      capture.pre.bufferBytes = requestBytes req.parsed ∧
      capture.pre.bufferBytes.length = req.len ∧
      capture.pre.callErrno = callErrno ∧
      (∀ (w wOut : Sealean.Extern.World) (v' : Val),
        req.o w "write"
            [.int (req.inputFd : Int), .ptr req.buf req.off,
             .int (req.len : Int)] = some (wOut, v') →
          Sealean.Extern.writePost w
              [.int (req.inputFd : Int), .ptr req.buf req.off,
               .int (req.len : Int)] wOut v' ∧
            ((v' = .int (req.len : Int)) ∨
              (v' = .int (-1) ∧
                wOut.errno = some Sealean.Extern.Errno.eio))) ∧
      runUnit req.ctx
          (writeCallFaultOracle req.o req.inputFd req.buf req.off req.len)
          "idmapping" "write_mapping" req.fuel req.stVerify
          [.int (req.inputFd : Int), .int (req.parsed.length : Int),
           req.mapsPtr, req.mapFile, .int (req.uid : Int)] = .error .invalidCast
```

`published_write_request_decode_authorized` (`:224`):

```lean
theorem published_write_request_decode_authorized
    {s : StableDelegationSnapshot} {req : PinnedWriteRequest}
    (hboundary : PublishedWriteBoundary s req) :
    parseRows req.is = some req.parsed ∧
      ParsedMappingArray req.stVerify req.is req.mapsPtr req.parsed ∧
      cVerifyRangesWith (stableSnapshotAnswer s) (stableVerifier s).snap.uid
          (RowsToC req.parsed) = true ∧
      decode (requestBytes req.parsed) = some (RowsToC req.parsed) ∧
      ∀ c ∈ RowsToC req.parsed,
        Authorized (stableVerifier s).rows (stableVerifier s).snap (MapRange.ofC c)
```

`published_write_request_initialized_prefix` (`:238`):

```lean
theorem published_write_request_initialized_prefix
    {s : StableDelegationSnapshot} {req : PinnedWriteRequest}
    (hboundary : PublishedWriteBoundary s req) :
    ∃ (capture : CapturedWriteCall) (blockPresent extentFit : Bool)
      (callErrno : Option Sealean.Extern.Errno),
      capture.pre = expectedPreWith req blockPresent extentFit callErrno ∧
      CapturedInitializedPrefix capture ∧
      capture.pre.bufferBytes = requestBytes req.parsed ∧
      capture.pre.bufferBytes.length = req.len ∧
      req.len = (requestBytes req.parsed).length ∧
      capture.pre.bufBlockPresent = blockPresent ∧
      capture.pre.bufExtentFit = extentFit ∧
      capture.pre.callErrno = callErrno ∧
      (∀ (w : Sealean.Extern.World) (wOut : Sealean.Extern.World)
          (v' : Val) (blk : Alloc),
        observedCapture w req.inputFd req.buf req.off req.len req.mapFile
            req.mapFilePath wOut v' = capture →
        w.mem.blocks req.buf = some blk →
        req.off + req.len ≤ blk.size →
        OutputInitializedPrefix w.mem req.buf req.off req.len ∧
        Mem.InitializedRange w.mem req.buf req.off req.len ∧
        Sealean.Extern.memBytesEq w.mem req.buf req.off (requestBytes req.parsed) ∧
        Sealean.Newuidmap.Bridge.bytesAt w.mem req.buf req.off req.len =
          requestBytes req.parsed) ∧
      (∀ (w : Sealean.Extern.World) (wOut : Sealean.Extern.World) (v' : Val),
        observedCapture w req.inputFd req.buf req.off req.len req.mapFile
            req.mapFilePath wOut v' = capture →
        blockPresent = true → extentFit = true →
        Mem.InitializedRange w.mem req.buf req.off req.len)
```

`published_written_prefix_outcome` (`:271`):

```lean
theorem published_written_prefix_outcome (rows : List ParsedRow)
    (steps : List WriteStep) :
    PublishedWrittenPrefixOutcome rows steps
```

`published_stable_boundary_witness` (`:281`) and
`published_written_prefix_witness` (`:330`):

```lean
theorem published_stable_boundary_witness :
    ∃ (s : StableDelegationSnapshot) (req : PinnedWriteRequest)
      (v : Verifier) (ans : BackendAnswers) (capture : CapturedWriteCall),
      PublishedWriteBoundary s req ∧
        PinnedWriteRequestRealizes req v ans ∧
        WriteOracleContract req.o ∧
        PublishedWriteCallEvent req capture

theorem published_written_prefix_witness :
    PublishedWrittenPrefixOutcome [] []
```

The published boundary consumes these existing declarations unchanged:
`Sealean/Newuidmap/Bridge/WriteRequest.lean`'s `PinnedWriteRequest` (`:86`),
`PinnedWriteRequestRealizes` (`:626`), `PinnedWriteMappingReach` (`:591`),
`WriteOracleContract` (`:68`), `WriteCallBoundaryObserved` (`:648`),
`WriteCallOutcomeObserved` (`:657`), `CapturedInitializedPrefix` (`:645`),
`pinned_write_request_boundary` (`:852`),
`pinned_write_request_decode_authorized` (`:916`) and
`pinned_write_request_initialized_prefix` (`:931`);
`Sealean/Newuidmap/Bridge/Authorization.lean`'s `BackendAgrees` (`:57`),
`stableSnapshotAnswer` (`:561`), `stableVerifier` (`:566`),
`stableVerifier_backendAgrees` (`:571`), `stableVerifier_sound` (`:577`) and
`stableVerifier_accept_authorized` (`:586`);
`Sealean/Newuidmap/Bridge/Environment.lean`'s `StableDelegationSnapshot`
(`:182`), `stableSnapshot_coherent` (`:205`),
`stableSnapshot_haveRange_sound` (`:238`) and
`stableSnapshot_haveRange_complete` (`:247`); and
`Sealean/Newuidmap/Bridge/Write.lean`'s `cWriteFull_bytes_spec` (`:76`),
`writePost_outcome` (`:95`), `writeTranscribe_witness` (`:518`) and
`requestBytes_decode` (`:544`).

## 3. Trust boundary and exclusions

**Trusted boundary.** The boundary is a coherent stable delegation snapshot
`s : StableDelegationSnapshot` over the local-file profile: database equal at
load and query time, unique passwd names, caller owner membership, and rows
loaded from `s.lines` by `rowsOf`. `BackendAgrees (stableVerifier s)
(stableSnapshotAnswer s)` is derived by `stableVerifier_backendAgrees`, not
assumed. The boundary also carries D4's pinned request `req :
PinnedWriteRequest` with its `PinnedWriteMappingReach` capture-oracle reach,
the pinned verifier's accepted decision on `RowsToC req.parsed`, the bound
caller `CallerBound` (uid and passwd `pw_uid` field), the map-file pointer
shape, descriptor and length bounds, and the request-byte length
(`PublishedWriteBoundary`). The frozen `write` row contract `WriteOracleContract
req.o` supplies both row outcomes: a full write returning the count, or `-1`
with `EIO`. The conclusion ends at the reached `write(2)` call boundary, before
the write result; it records the call-time capture and log equality, outcome
gate, descriptor/target identity, request bytes, initialized prefix and the
conditional frozen-row post. It does not claim `write_mapping` completion or
target-file bytes.

**Exclusions.** The publication inherits E1–E12 of
[newuidmap.md](../newuidmap.md) §18 and states its own boundary exclusions:

- **No kernel installation or kernel application (E2).** No mapping takes
  effect and no syscall is claimed to succeed.
- **No compiler, binary, ABI, linker or machine-code correspondence (E1).**
- **No live NSS plugin semantics and no live `commonio` store equality
  (E3, E4).** The local-file snapshot profile is the trusted side;
  `NssHandle.Sound` and `SnapshotCoherent`'s file supply remain as recorded, and
  no plugin or store execution is modelled behind the authorization interface.
- **No whole-body `write_full` execution or relation, and no committed source
  `Program` for the closure path.** The target file's bytes, any partial prefix
  outside `Mem`, and an `EINTR` retry model remain outside (E6, S4's G1–G3,
  §18.1 X2).
- **No heap/block/permission/pointer/bytes relation and no shared event
  reconciliation.** `ExecutorRefines` remains value-only (T12); no reachable
  block, permission, pointer-value, byte relation or shared event observation is
  added, and no relational reconciliation is claimed because the consumer census
  found none. `Sealean/C/Source/Admission/Refinement.lean`,
  `Sealean/Newuidmap/Refinement.lean`, `RefinementPilot.lean` and
  `RefinementEnv.lean` stay byte-identical.
- **T3 remains trusted.** The transcription-to-typed-body premise T3 is not
  discharged; the pinned artifact's Clang/import/profile trust, recorded dumps,
  the 85 frozen extern contracts and the `Sealean.Mem`/`World` model remain the
  trusted inputs.
- **No numeric-login-name correspondence (E5), no portability claim (E11), no
  arbitrary delegation-file claim (E9), no admission-own-limit change (E10), and
  the differential corpus remains regression fixtures (E12).**

## 4. Written-prefix and event observations

`PublishedWriteCallEvent req capture` combines three observations: the boundary
observation `WriteCallBoundaryObserved req capture`, the outcome observation
`WriteCallOutcomeObserved req capture`, and the expected call-time pre record
`capture.pre = expectedPreWith req capture.pre.bufBlockPresent
capture.pre.bufExtentFit capture.pre.callErrno`. The boundary theorem's
conclusion carries this event together with the capture-oracle run, log
equality, outcome validity gate, request bytes and length, call errno, the
conditional `writePost` outcome (full write of `req.len` bytes, or `-1` with
`EIO`), and the target-fault sentinel `.invalidCast` on the fault oracle.

`PublishedWrittenPrefixOutcome rows steps` is stated separately from the request
bytes and from any heap relation: for the transcription `cWriteFull
(requestBytes rows).length steps`, either the result is `0` with accepted count
`(requestBytes rows).length`, or the result is `-1` with accepted count at most
that length. It follows from `cWriteFull_bytes_spec`. The written prefix is not
value-determined: `cWriteFull_not_value_determined` exhibits two traces
returning `-1` with different prefixes for the same returned value, and
`writePost_outcome` splits the frozen row's two outcomes. S4's G1–G3
(§18.1 X2) remain: there is no committed whole-body `write_full` term, the
executor transfer is value-only, and no block correspondence exists between
the executor heap and the source heap. The initialized-prefix theorem
`published_write_request_initialized_prefix` states the cellwise
`OutputInitializedPrefix`, `Mem.InitializedRange`, `memBytesEq` and `bytesAt`
facts under the observed capture and block bounds; outside those bounds no
heap/byte relation is claimed.

## 5. Consumed contracts and receipts

**Consumed contracts.** The publication consumes, without changing:

- **PIN2** — pinned admission artifact and regeneration:
  `Sealean/C/Source/Admission/Pinned.lean` and
  `tests/newuidmap/bridge/pinned`. Recorded source
  `ceff034dcf16d432b93c7a60262f5a838a877ba38c55e518ca931de16eb8ab02`,
  fresh receipt, 18 assumption rows; pinned page §5.
- **EXEC2** — pinned typed execution boundary: `Bridge/Pilot.lean`,
  `Bridge/Interface.lean`, `Bridge/Pinned.lean`; pinned stage and witness facts
  `witness_stages`, `witness_continuous`, `witnessFuel = 1024`,
  `have_range_grant_reachable`, `selfmap_branch_reachable`,
  `verify_range_refusal_reachable`, `witness_row_encoding` and
  `pinned_witness_delivery`. `Bridge/Pinned.lean` source
  `3973545da221a0008dbce8143efde89a9f76173b62b342665747c2d7bf280573`, fresh
  receipt, 42 jobs; pilot page §10.
- **CONV3** — conversion and formatter contracts:
  `Bridge/Conversion.lean` (`5d0ecd98a5eca506e8e2feff7d740489a20fd5dee8a276ac7f001391ec1d24e0`,
  fresh receipt, 79 jobs) and `Bridge/Serialization.lean`
  (`b7d124035106e3cd5655684440963a1a13807cb2619771317877b03d627179f5`,
  fresh receipt, 79 jobs), including the per-call `WriteOracleContract`,
  `FormatterOracleContract`, `FormatRowArgs`, `FormatRowPost`,
  `ExecutorRequestBytes`, `sourceRequestBytes_of_executor` and
  `executorFormatRow_of_externStep`; no global `Base0OracleContract
  witnessOracle` is assumed.
- **AUTH3** — allocation, file lookup and backend contracts:
  `Bridge/Authorization.lean`
  (`d5e02b2f02be7bccd149d43bf861e1698b5c788d058d4779a2c6dc3ee252b055`,
  fresh receipt, 79 jobs) and `Bridge/Environment.lean`
  (`a1ecfe0bb6789e4c0e2452b311158a38a36bc77739c131b7ea3159cf71530470`,
  fresh receipt, 79 jobs), including `BackendAgrees`,
  `StableDelegationSnapshot`, the stable-snapshot/backend-agreement contracts
  and `cVerifyRangeWith_accept_authorized`.
- **WRITE4** — write-request theorem boundary: `Bridge/Write.lean`
  (`9929d64d21c3c3cb27e7c7319f485f91a451788e962e11b889db86464e6d3de2`, fresh
  receipt, 95 jobs) and `Bridge/WriteRequest.lean`
  (`77c1614047a7c8407b67bcddd3cec584a475b7cb383482ac6d46b43d29439a87`, fresh
  receipt, 95 jobs). The consumed D4 rows are
  `pinned_write_request_boundary`, `pinned_write_request_decode_authorized`,
  `pinned_write_request_initialized_prefix`, the refusal and allocation
  no-write corollaries (`pinned_verify_refusal_no_request`,
  `pinned_refusal_excludes_realization`, `pinned_refusal_no_realized_request`,
  `pinned_no_call_no_reach`, `pinned_parse_refusal_no_request`,
  `pinned_parse_refusal_no_boundary`, `pinned_parse_refusal_no_realized_request`,
  `pinned_allocation_failure_no_request`,
  `pinned_row_allocation_refusal_no_request`,
  `pinned_refusal_exit_no_write`, `pinned_allocation_exit_no_write`,
  `witness_get_map_ranges_alloc_refusal`), the initialized-prefix theorem
  `pinned_write_request_initialized_prefix`, and the `writePost` outcomes
  through `WriteOracleContract`/`writePost_outcome` (full write returning the
  count, or `-1` with `EIO`). The write-request witnesses remain
  `pinned_write_request_witness`, `pinned_selfmap_witness` and
  `pinned_refusal_witness`; D4's recorded write/writereq receipts and axiom
  census are on the write page §17.

**Fresh receipt and pure-axiom census for `Publication.lean`.** A fresh
whole-module build of `Sealean.Newuidmap.Bridge.Publication` was run at commit
`b31b6114e568668744dc0ddf26cb2a39ab2e9b3d` after removing the module's
`.olean`, `.trace` and `.c` artifacts, followed by one `#print axioms` per
public declaration and the `proof-receipt.json`/`axioms-report.json` checks.
The observed files are in `evidence-d5/publication/`:

| file | sha256 |
| --- | --- |
| `proof-receipt.json` | `a49693235f1d7b5f519c3bd5921de6d03b429a060b8328cb33aad8ebab50e238` |
| `axioms-report.json` | `88e343447b88c54409fc52e8d8bd4b327a3915ff2126eff53c14fef3d455a159` |
| `build.log` | `bc0122253702290ddbc524b9ced444a695775592ff42d981692aada7c4869b29` |
| `module.olean.trace` | `2a634faf1bd5a926bd105463cbf9d0d892d595900e1aff415dd51ca998f5cbd6` |
| `assumptions.txt` | `e0ebcbd3be435f2f1d19a49f47e3961d20af137932df6b3a124713a9b6a4cbd7` |
| `axioms.txt` | `e0ebcbd3be435f2f1d19a49f47e3961d20af137932df6b3a124713a9b6a4cbd7` |
| `PublicationCheck.lean` | `1a29aef0dec05f40a1fc96f2025fc586a7008cabefeba7a513acb35cb8293d85` |
| `base-pins.json` | `bcb5e98fdcca23bd20ac2d74d69b530273dc32631800f4b43ee59800cc9d0a5f` |

The receipt records target `Sealean`, toolchain
`leanprover/lean4:v4.35.0`, provenance `kind = fresh`, `status = completed`,
completion `Build completed successfully (96 jobs).`, source sha256
`f8c3857db00e75fa9e373b204ca4c15c5a67dcac7d9406adc75ce16e5ff1b1e0`
matching the committed module, 10 assumption rows, and no `sorryAx` (olean
sha256 `ccccf0cb37c6bbde29c09589de5c679fb726e9912184e0b85254088ab00a3c33`).
`base-pins.json` is
`{"allowance":["propext","Classical.choice","Quot.sound"],"carriers":[]}`.
`omp-proof axioms` reported zero `excess` on every row, no `sorryAx`, and the
following observed pure-axiom census (one `#print axioms` per public
declaration):

| declaration | axioms |
| --- | --- |
| `PublishedWriteBoundary` | `propext`, `Classical.choice`, `Quot.sound` |
| `PublishedWriteCallEvent` | `propext`, `Classical.choice`, `Quot.sound` |
| `PublishedWrittenPrefixOutcome` | none |
| `published_local_file_realizes` | `propext`, `Classical.choice`, `Quot.sound` |
| `published_write_request_boundary` | `propext`, `Classical.choice`, `Quot.sound` |
| `published_write_request_decode_authorized` | `propext`, `Classical.choice`, `Quot.sound` |
| `published_write_request_initialized_prefix` | `propext`, `Classical.choice`, `Quot.sound` |
| `published_written_prefix_outcome` | `propext`, `Classical.choice`, `Quot.sound` |
| `published_stable_boundary_witness` | `propext`, `Classical.choice`, `Quot.sound` |
| `published_written_prefix_witness` | `propext`, `Quot.sound` |

`Publication.lean` contains no `sorry`, `native_decide` or declared `axiom`,
and `PublicationCheck.lean` holds exactly one `#print axioms` for each of the
ten declarations above.

## 6. Record reconciliation and carried historical notes

At D5 the record surfaces were reconciled to the nine-harness tree and current rows:
`README.md`'s bridge page list and harness count, `AGENTS.md`'s nine-harness
enumeration and modes, `docs/planning/ROADMAP.md`'s harness count,
`docs/newuidmap.md` §13–§19 (including §14.4 module digests and the
`Publication.lean` row, §14.5 current execution/publication rows, §15's observed
`PASS type nss: functions=13 globals=3 expressions=372 statements=194` row,
§18.1's repaired-history X1 and residuals, and §19's nine-harness command list),
`docs/planning/ROADMAP.newuidmap-semantics.md`'s frame-fault wording,
`docs/planning/newuidmap-semantics-pilot.md`, and
`docs/planning/newuidmap-refinement-admission.md` with
`tests/newuidmap/refinement/admission/admission.contract.md` (the observed
`globals=3` `nss` row and the typed-zero note). The D5 harnesses are
`tests/newuidmap/bridge/{conversion,authorization,serialization,write,writereq,environment,backend,pilot,pinned}/run.sh`,
nine in total; the active harness set additionally includes
`tests/newuidmap/bridge/totality/run.sh --all` (§9).

Carried historical notes, outside this record's edit scope, are recorded here
and in `docs/newuidmap.md` §18.1: `docs/planning/newuidmap-semantics-authorization.md`
§9's list of earlier pages and counts is historical (its owned pages are
reconciled and its §5–§6 carry the repaired rows), and
`docs/planning/ROADMAP.newuidmap-execution.md`'s D1-delivered record retains the
pre-repair 28-report, 8-guard, 11/11-row counts and tentative-gap prose. Neither
is a current claim. The three pre-existing residuals recorded in
`docs/newuidmap.md` §18.1 also remain stated there: the `int seven(void)`
docstring mismatch at `Sealean/C/Source/Admission/Refinement.lean:13,49` against
`sevenFunc.ret := .u64`, the unused `mallocW0` at
`Sealean/C/Source/Admission/Reconcile.lean:155`, and the S1 run-plan citation of
`$HOME/r0-build2` versus its `$HOME/r0-build3` runs. X1 is repaired history;
X2–X6 remain the measured gaps and none is a premise a later theorem may
assume.

## 7. Reproduction checks

The final D5 gate command set, one line per check. The commands use the
recorded worker inputs below, which are external recorded inputs rather than
paths created in this checkout:

- `DUMPS` is the recorded AST/layout dump root: an external recorded copy of
  the configured-build admission outputs `DIR/admission/ast` and
  `DIR/admission/layout` created by
  [newuidmap-refinement-admission.md](newuidmap-refinement-admission.md) §12
  (`--build DIR --out DIR/admission`). The recorded worker copy was supplied
  because the configured build is not carried; it is not reconstructed on a
  host without that build.
- `NSS` is the shim NSS dump root: an external recorded copy of
  `tests/newuidmap/refinement/admission/shim-nss.sh --source SOURCE_CHECKOUT --build CONFIGURED_BUILD --out NSS`
  output (`nss.ast.txt`, `nss.layout.txt`), where `CONFIGURED_BUILD` holds
  `config.h`. The configured build is unavailable on the worker, so the
  recorded copy is an external input.
- `SOURCE_CHECKOUT` is the pinned shadow-utils checkout at commit
  `038dee1daf6f100f1c5f290d70c0f2aff79c6b37`, produced by the clone steps in
  `docs/newuidmap.md` §11 and supplied to the admission study as
  caller-provided pinned source
  ([newuidmap-refinement-admission.md](newuidmap-refinement-admission.md) §2).
- `SOURCE_ROOT` and `BUILD_ROOT` are literal AST-embedded path-prefix filter
  strings recorded in `tests/newuidmap/bridge/pinned/pin.tsv` rows
  `root/source` and `root/build` (see
  [newuidmap-semantics-pinned.md](newuidmap-semantics-pinned.md) §1); their
  directories need not exist for the importer.

The pinned shadow-utils checkout's expected HEAD is
`038dee1daf6f100f1c5f290d70c0f2aff79c6b37`. If any expected root or file is
missing or has the wrong identity, stop and record the failed preflight command
and output as an evidence question; never fabricate a passing row and never
delete or relocate caches. A command that names no root needs only Lean. The
earlier C-semantics item-page runs that name roots (authorization and coverage)
used `$HOME/r0-build3`; the refinement pages used `$HOME/r0-build2`; and the
pinned page records the two worker prefix strings equal to `SOURCE_ROOT` and
`BUILD_ROOT` (pinned page §1). Those are distinct from the final gate worker
inputs below.

```text
DUMPS=/tmp/dumps
NSS=/tmp/nss
SOURCE_CHECKOUT=/tmp/shadow-src
SOURCE_ROOT=/home/sa_109093299163291667573/shadow-bootstrap
BUILD_ROOT=/home/sa_109093299163291667573/build-shadow-r0
```

The admission `--import` and `--witness` modes are not in the command set
below. `tests/newuidmap/refinement/admission/shim-nss.sh` requires a configured
build directory holding `config.h`, and the configured build tree and raw
`config.h` are unavailable in the recorded inputs, as the pinned page §1 and §6
state. The admission typed rows were therefore observed by invoking
`TypeRun.lean` directly over the recorded dumps and NSS root, which supplies
the typed rows recorded in §8.

```bash
# full repository gate
lake build
bash tests/checks/axioms.sh

# all nine bridge harnesses and their modes
bash tests/newuidmap/bridge/conversion/run.sh
bash tests/newuidmap/bridge/authorization/run.sh \
  --axioms --nosorry --bodies --negative --docs \
  --dumps "$DUMPS" --source "$SOURCE_ROOT" \
  --build "$BUILD_ROOT" --nss "$NSS"
bash tests/newuidmap/bridge/serialization/run.sh
bash tests/newuidmap/bridge/serialization/run.sh --negative
bash tests/newuidmap/bridge/serialization/run.sh \
  --dumps "$DUMPS" --source "$SOURCE_ROOT" \
  --build "$BUILD_ROOT"
bash tests/newuidmap/bridge/write/run.sh --all
bash tests/newuidmap/bridge/writereq/run.sh --all
bash tests/newuidmap/bridge/environment/run.sh --docs --negative
bash tests/newuidmap/bridge/backend/run.sh --all
bash tests/newuidmap/bridge/pilot/run.sh --all
bash tests/newuidmap/bridge/pinned/run.sh \
  --axioms --nosorry --pin --docs --negative
bash tests/newuidmap/bridge/pinned/run.sh \
  --witness-axioms --witness --witness-negative
bash tests/newuidmap/bridge/pinned/run.sh \
  --regenerate --dumps "$DUMPS" --nss "$NSS" \
  --source-checkout "$SOURCE_CHECKOUT" --source-root "$SOURCE_ROOT" \
  --build-root "$BUILD_ROOT"

# coverage, admission and source gate
bash tests/frontend/semantics-coverage/run.sh \
  --ladder --negative --docs --axioms
bash tests/newuidmap/refinement/admission/run.sh \
  --closure --registry --negative --source "$SOURCE_CHECKOUT"
bash tests/newuidmap/refinement/admission/run.sh --docs
lake env lean --run tests/newuidmap/refinement/admission/TypeRun.lean \
  --units all --dumps "$DUMPS" \
  --source "$SOURCE_ROOT" --build "$BUILD_ROOT" \
  --system-layouts tests/newuidmap/refinement/admission/system-layouts.tsv \
  --nss "$NSS"
bash tools/check_parser_source.sh --gate
```

The active harness set adds `bash tests/newuidmap/bridge/totality/run.sh --all`
alongside `bash tests/newuidmap/bridge/writereq/run.sh --all`; the D5 gate
command set above remains the historical record.

The fresh whole-module receipt and pure-axiom census for the published module
use the foreign-census file `PublicationCheck.lean` with one `#print axioms`
per declaration, the module's artifacts removed first, and the corrected trace
path `.lake/build/lib/lean/Sealean/Newuidmap/Bridge/Publication.trace` (no
`.olean.` infix):

```lean
import Sealean.Newuidmap.Bridge.Publication
open Sealean.Newuidmap.Bridge
#print axioms PublishedWriteBoundary
#print axioms PublishedWriteCallEvent
#print axioms PublishedWrittenPrefixOutcome
#print axioms published_local_file_realizes
#print axioms published_write_request_boundary
#print axioms published_write_request_decode_authorized
#print axioms published_write_request_initialized_prefix
#print axioms published_written_prefix_outcome
#print axioms published_stable_boundary_witness
#print axioms published_written_prefix_witness
```

```bash
rm -f .lake/build/lib/lean/Sealean/Newuidmap/Bridge/Publication.olean \
      .lake/build/lib/lean/Sealean/Newuidmap/Bridge/Publication.trace \
      .lake/build/ir/Sealean/Newuidmap/Bridge/Publication.c
mkdir -p "$HOME/d5-evidence/publication"
lake build --verbose Sealean.Newuidmap.Bridge.Publication \
  > "$HOME/d5-evidence/publication/build.log" 2>&1
cp .lake/build/lib/lean/Sealean/Newuidmap/Bridge/Publication.trace \
  "$HOME/d5-evidence/publication/module.olean.trace"
lake env lean "$HOME/d5-evidence/publication/PublicationCheck.lean" \
  > "$HOME/d5-evidence/publication/assumptions.txt"
cp "$HOME/d5-evidence/publication/assumptions.txt" \
  "$HOME/d5-evidence/publication/axioms.txt"
printf '%s\n' '{"allowance":["propext","Classical.choice","Quot.sound"],"carriers":[]}' \
  > "$HOME/d5-evidence/publication/base-pins.json"
"$HOME/omp-proof" receipt "$PWD/Sealean/Newuidmap/Bridge/Publication.lean" \
  "$HOME/d5-evidence/publication"
"$HOME/omp-proof" axioms "$HOME/d5-evidence/publication"
```

The per-gate observed rows and success markers belong to the item pages
(`newuidmap-semantics-authorization.md` §5–§6,
`newuidmap-semantics-conversion.md` §6–§8,
`newuidmap-semantics-serialization.md` §7,§11,
`newuidmap-semantics-backend.md` §2–§7,
`newuidmap-semantics-environment.md` §6–§7,
`newuidmap-semantics-write.md` §10–§17,
`newuidmap-semantics-pinned.md` §3,§5,
`newuidmap-semantics-pilot.md` §10, and
`newuidmap-semantics-coverage.md` §8). The final gate results are recorded in
§8 and referenced from `docs/newuidmap.md` §19; no output for an unrun gate is
recorded here.

## 8. Observed final gate results

The full final gate first ran on committed HEAD
`de720e9df0760814d72ee31a4918ecb84903ebfe`, tree
`b3a187fdb507ec53bc4cc55c84219a2fce334f13`, with clean status 0, then on
`c87141d351132e4162ee3cd2925b94750fe52b8c`, tree
`6a0c1546f2bae7ae3737cfebd3d398d1becf980a`, with clean status 0, and on
`7fc7f8f366e6b99968c5cc3d7d65b133fe992c22`, tree
`3410ea551471a9ae1bd8d356bbbb9dc7bfb08832`, with clean status 0, and on
`ef3a72ee94eeeadf4471f1f367e184f20a95bad8`, tree
`aa83ec20c91624291c6810a4027ff34c0e26af2c`, with clean status 0. All 20 gate
commands exited 0 on each run (`RC=0`). The first log is
`evidence-d5/final-gates-de720e9.log` with sha256
`8eb03a4147aacfc0f327bde4fe5daddc1ed64733f7d21361731d8eda088cbb7f`; the log
for the run on `c87141d` is `evidence-d5/final-gates-c87141d.log` with sha256
`8807a3940fbe938fea7e73cb8d2ef9de505ad7714e301e90a1ac8f4ca1f189b5`; the log
for the run on `7fc7f8f` is `evidence-d5/final-gates-7fc7f8f.log` with sha256
`25ce7384e5d3d4b5382a04ce4b1e0828faabd443113c565586787ddb398c691b`; the log
for the run on `ef3a72e` is `evidence-d5/final-gates-ef3a72e.log` with sha256
`57334bbf212c53f126aeb043b066f0a27fc49e9a799ff4bcdda447b4a7fe9cef`. The
final gate was re-run on committed HEAD
`d61640e63d01bbe0548ea8b6cfc2b04d69cfa3d0`, tree
`29c92156353d06ad6d3d1a43b62ad40fd62a75a6`, with clean status 0; all 20 gate
commands exited 0 (`RC=0`), and the log
`evidence-d5/final-gates-final.log` has sha256
`414c291f5765b8d55b902f292245958f63e5bfb384b06deb38c452809ce93c09`, kept
beside the fresh-worker gate script `evidence-d5/final-gates-d5b.sh`.

The admission `--import` and `--witness` modes were not run in this gate:
`shim-nss.sh` requires a configured build directory holding `config.h`, and
the configured build tree and raw `config.h` are unavailable (pinned page §1
and §6). The admission closure/registry/negative modes, the admission page
tokens, and direct `TypeRun.lean` over the recorded dumps and NSS root were run
instead and supply the observed typed rows below.

| gate | observed result |
| --- | --- |
| full-build | `Build completed successfully (127 jobs).`, exit 0 |
| checks-axioms | exit 0 |
| conversion | `PASS census-b1`–`census-b7`, module scan and negatives pass; `Build completed successfully (79 jobs).` |
| serialization-default | `PASS census-b1`–`census-b5`, guard rows 18, axioms 36, page tokens and negatives pass; explicit `SKIP h2-write-mapping: no --dumps` (expected in default mode) |
| serialization-negative | pass, exit 0 |
| serialization-dumps | `PASS h2-write-mapping args=upper,lower,count`; census rows 5, guard rows 18, axioms 36 |
| write `--all` | `36 passed, 0 failed` (18 reports, 9 guard rows, 3 gaps) |
| writereq `--all` | `96 passed, 0 failed` (81 declarations/reports, 21 guard rows) |
| authorization | 47 reports, 11 guards, 13 unmutated body/row rows, docs tokens; exit 0 |
| environment | 16 reports, 11 guards, 5 census rows; exit 0 |
| backend | 17 reports, 8 guards, 17 declarations; exit 0 |
| pilot | 14 declarations/reports, 13 guard rows, 3 obstruction rows; exit 0 |
| pinned | 4 theorem reports, seven approved guards; `37 passed, 0 failed`; exit 0 |
| pinned-witness | 11 theorem reports, eight witness guards, nine semantics guards, 7 trace rows; `10 passed, 0 failed`; exit 0 |
| pinned-regenerate | `2 passed, 0 failed`; exit 0 |
| coverage | ladder, docs and axioms pass (14-job and 66-job build logs); exit 0 |
| admission-closure-registry-negative | `5 passed, 0 failed` scope/closure-table driver, `9 passed, 0 failed` closure/link driver, `5 passed, 0 failed` registry, `5 passed, 0 failed` negative; exit 0 |
| admission-docs | `2 passed, 0 failed`; exit 0 |
| admission-type-run | `25 passed, 0 failed`, including `PASS type nss: functions=13 globals=3 expressions=372 statements=194`; exit 0 |
| source-gate | `source gate OK (C revision ca08baf444f2ae191521589d4be899881e9fdd440988ac7685944d6a9daa7b37)`; exit 0 |

## 9. All-input totality and fault freedom

The all-input totality and fault-freedom results the roadmap records as
`T2 — All-input totality and fault freedom`
([ROADMAP.newuidmap-execution.md](ROADMAP.newuidmap-execution.md)) are stated
in `Sealean/Newuidmap/Bridge/Totality.lean` and documented in full on
[newuidmap-semantics-totality.md](newuidmap-semantics-totality.md). Under
`SelectedBodiesPinned ctx`, the admission predicates, the eleven-name
`PinnedExternContract o` and the named `PinnedProfileContract ctx o ranges`,
the three selected bodies terminate within explicit fuel bounds and return
`.ok (st', v)` with the stated terminal outcome predicate, with no fault.

| theorem or witness | role |
| --- | --- |
| `pinned_fuel_bounds` | fuel values at one range and explicit profile/body fuel functions |
| `pinned_total_oracle_witness` | constructive total extern oracle for the eleven directly called externs |
| `pinned_model_context_witness` | concrete model context, selected pinning and helper-profile nonvacuity |
| `pinned_get_map_ranges_total` | all-input `get_map_ranges` totality and pointer/null outcome |
| `pinned_verify_ranges_total` | all-input `verify_ranges` totality and `.undef`/exit-1 outcome |
| `pinned_write_mapping_total` | all-input `write_mapping` totality and `.undef`/exit-1/exit-13 outcome |
| `pinned_selected_bodies_total` | combined theorem over all three selected bodies |
| `pinned_totality_success_witness` | closed success path for all three selected bodies |
| `pinned_totality_malformed_witness` | closed malformed-input refusal path returning null |
| `pinned_totality_refusal_witness` | closed refusal path reaching exit boundary 1 |
| `pinned_totality_allocation_witness` | closed allocation-failure paths returning null and reaching exit boundary 13 |
| `pinned_totality_write_failure_witness` | closed write-failure path reaching exit boundary 1 |

**Active harness references.** The write-request and all-input totality
harnesses are active and self-contained:

```bash
bash tests/newuidmap/bridge/writereq/run.sh --all
bash tests/newuidmap/bridge/totality/run.sh --all
```

The totality harness modes are `--axioms`, `--fixtures`, `--digest`, `--docs`,
`--negative` and `--all`; `census.sh --write` refreshes the declaration census
and page table skeleton. The allowed axioms are
`{propext, Classical.choice, Quot.sound}` with no `sorryAx`.

**Receipt record.** The fresh whole-module receipt, trace, build log and
pure-axiom report for `Sealean/Newuidmap.Bridge.Totality` are recorded under
`evidence-t2/Totality/`; the observed receipt fields and per-declaration axiom
table are recorded on
[newuidmap-semantics-totality.md](newuidmap-semantics-totality.md) §11, which
records the completed receipt. The D5 receipts and row tables above are
unchanged historical records.
