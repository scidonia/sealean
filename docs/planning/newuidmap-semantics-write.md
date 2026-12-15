# newuidmap C-semantics bridge: the write request

This page records S4 of [ROADMAP.newuidmap-semantics.md](ROADMAP.newuidmap-semantics.md):
the write request's observable, the transcription-side bridge for every
admitted input, the frozen `write` row's two outcomes and the `EINTR` retry
outside it, the executor-side transfer with its measured gap, the write-error
and allocation-failure paths, the trusted boundary, and the checks and kernel
receipt. S0's reference decision is
[newuidmap-semantics.md](newuidmap-semantics.md); S1's execution of the admitted
closure is [newuidmap-semantics-coverage.md](newuidmap-semantics-coverage.md);
the delivered refinement is [newuidmap.md](../newuidmap.md) §13–§19 and the
transcription is [newuidmap-refinement-units.md](newuidmap-refinement-units.md)
§6.

## 1. Scope and status

- **Delivered.** The observable and its input (§3); the all-input
  transcription-side bridge at the model's `write_full` boundary, including the
  `-1`-with-prefix branch and the three-way request outcome (§4); the frozen
  `write` row's full-write-or-`EIO` classification and the `EINTR` gap (§5);
  two concrete `write` extern steps through the admission executor (§5); the
  executor-side value-only transfer and its three measured-gap rows (§6); the
  caller-side allocation-failure fact (§4); the harness and kernel receipt
  (§8).
- **Not claimed.** No committed or emitted source `Program` for the closure's
  `write_full` body and no all-input whole-body executor correspondence; no
  heap or block correspondence between the executor's `WState.obj.mem` and the
  source `Mem`; no compiler, binary, ABI, linker or machine-code
  correspondence; no kernel application; no claim about the target file's
  bytes. The pinned typed `write_full` failure arm is executed by `runUnit` in
  `pinned_write_full_failure_witness`, recorded on
  [newuidmap-semantics-failure-paths.md](newuidmap-semantics-failure-paths.md);
  §6 says exactly which whole-body/all-input half of the item's outcome
  remains open.
- **Owned paths.** `Sealean/Newuidmap/Bridge/Write.lean`,
  `tests/newuidmap/bridge/write`, and this page.

## 2. The write request in the admitted closure

The pinned `lib/write_full.c` function is the admitted `write_full` unit's
whole body (the census row `tu write_full lib/write_full.c` in
`c/newuidmap/admission/closure.tsv`; the transcription census in
`tests/newuidmap/refinement/units/transcripts.tsv` records 31 expressions, 15
statements, three parameters and the two library calls
`__errno_location:lib:1 write:lib:1`):

```c
int
write_full(int fd, const void *buf, size_t count)
{
	ssize_t              w;
	const unsigned char  *p;

	p = buf;
	while (count > 0) {
		w = write(fd, p, count);
		if (w == -1) {
			if (errno == EINTR)
				continue;

			return -1;
		}

		p += w;
		count -= w;
	}

	return 0;
}
```

The transcription is `WriteStep`/`cWriteFullGo`/`cWriteFull`
(`Sealean/Newuidmap/Refinement.lean:168`, :177, :189): a finite list of abstract
`write(2)` outcomes (`wrote n`, `eintr`, `failed`) with the retry and
prefix-advance branches, returning the C result (`0` or `-1`) and the accepted
byte count. The model's boundary is `writeFullKernel`
(`Sealean/Newuidmap/Extern.lean:465`): the request names `count` bytes at
`buf`, the result is `0` or `-1`, and the heap is unchanged. The request path
around it is `newuidmapWrite` (`Sealean/Newuidmap/Write.lean:60`): the verifier
either rejects, the buffer allocation either fails, or a buffer holding
`requestBytes rows` is handed to the boundary.

The body's one `write` call is a frozen inventory row
(`Sealean/Semantics/ExternFd.lean:175-197`) with the `fd/file` role;
`__errno_location` is modelled by the executor's errno cell (`readErrno` and
`writeErrno`), not by an oracle call.

## 3. The observable and the input

The item's input is `WriteInput` (a verifier, a row-input list, a heap, a
descriptor and a finite `List WriteStep`). Its observable is
`WriteObservable`:

```lean
inductive WriteObservable where
  | rejected
  | allocFailure
  | wrote (result : Int) (written : List UInt8)
```

`writeTranscribe` reads it from the model: `newuidmapWrite` gives the three-way
request result, and on a request the loop at the request bytes gives the
`write_full` result and the accepted prefix (the request bytes truncated to the
loop's written count). This is S0's write-request observable — the
`write_full` result and the written bytes — with the request path's rejection
and allocation-failure outcomes carried in the same value.

The observable is deliberately a pair on a request: §6 shows that for every
request length above one the prefix is not a function of the result, so a
bridge whose observable were the returned value alone would lose the item's
second component. At a one-byte request the pair is determined (`0` accepts one
byte, `-1` accepts none), which is why §6's statement carries `1 < count`.

## 4. The transcription side, for every admitted input

Two theorems carry the all-input transcription-side bridge. Neither has a
boundedness hypothesis: `writeAdmitted` derives `RowsBounded (RowsToC rows)`
from `verifyInputs = some rows` through `verifyInputs_some_iff` and
`rowsBounded_toC_of_parseRows`, so the parser's own bounds are a theorem on
every admitted input, not a premise.

`cWriteFull_bytes_spec` states the loop's accounting in request bytes: for
every byte list and every finite outcome sequence the result is `0` or `-1`;
`0` accepts the whole count; `-1` accepts at most a prefix. It is R5's
`writeFull_refines` at the quantity the observable carries.

`writeRequest_observable` is the headline: for every `WriteInput`,

- a rejected verification is `.rejected` and issues no request;
- a verified input whose buffer cannot be allocated is `.allocFailure`,
  `XmallocExit [bufSize ...]` holds, and no request is issued;
- a verified input with a fresh buffer is `.request`: the model's
  `newuidmapWrite` returns the buffer and heap, the observable is the
  transcription's `.wrote` at the loop's result and prefix, and the
  `writeFullKernel` pre and post hold at that result on that heap, in both the
  `0` and `-1` branches.

The boundary post's heap equality is the write path's own statement: the
external write is outside `Mem`, and a partial prefix on failure is outside
`Mem` too (`newuidmap-extern.md` §7). The initialized range behind the boundary pre is R5's `writeRequest_post`; the
request bytes' decode and the `Authorized` rows remain R5's `writeRequest_authorized`
and are not an observable component here.

The allocation-failure path is the caller's. `writeFullKernel_post_heap` shows
the boundary's post fixes the heap, and `allocation_failure_caller_side` shows
`XmallocExit` is a `Mem.nextFresh` fact on the caller's heap, so `.allocFailure`
is not a boundary outcome. The `xmalloc_T` refusal itself is the caller
`write_mapping`'s, in the `idmapping` unit, and its `exit` is outside this
unit's body and outside `Mem`.

## 5. The frozen `write` row

`writePost` has exactly two branches (`Sealean/Semantics/ExternFd.lean:175`):
a success that writes exactly the requested `n` bytes (the post binds `bytes`
with `bytes.length = n` and returns `bytes.length`), and a failure that returns
`-1` and installs `EIO` through `failedFrom`. `writePost_outcome` and
`writePost_failure_errno` state that split; `write_witness` is the concrete
full-write pair.

The transcription is broader than the row. Its `.eintr` step makes no progress
and retries (`cWriteFullGo_eintr`), and the row's failure branch names `EIO`
only (`eintr_is_not_eio`), so a row-faithful `write` answer cannot classify as
`.eintr`; its `.wrote n` can be a short write, while the row's success writes
the whole requested count. R5's P8 named the `EINTR` retry as an environment
premise; this item states it at the bridge: the retry branch is outside the
frozen row's outcomes, and the row-admissible traces are a full write of the
remaining count or an `EIO` failure.

The `EINTR` retry remains an obligation for S6's environment premise (or an
`EINTR`-aware row); the allocation-failure path is closed at the caller's heap,
as §4 states.

The row's two outcomes are executed by the admission executor itself.
`externStep_write_full` and `externStep_write_eio` carry a concrete `write`
call through `externStep` over `write_witness`'s world (descriptor 3 on an
empty file, `abc` in block 1) with the reserved errno cell at block `2 ^ 20`:
the full-write instance returns `.int 3` and the `EIO` instance returns
`.int (-1)`, both satisfy `writeContract.post` at the world the oracle
returns, install that world's fields, and leave the errno cell reading the
world's errno. This is the C-side, kernel-checked evidence for the `write_full`
body's one library call, at both row outcomes.

## 6. The executor side and the measured gap

The reference execution is the source relation (S0 §2) and the executable is
the admission executor `runProgram` (S0 §4, S1 §1). S1's `ExecutorRefines`
relates a successful run to a source run at the returned value only.
`executorRefines_transfer` composes that predicate with any observable that is
a function of the returned `Val`, and `executorRefines_transfer_seven` is the
same transfer conclusion at S1's `seven` witness.

The write request's observable is not such a function.
`cWriteFull_not_value_determined` exhibits two traces that return `-1` with
different accepted prefixes (at every request length above one), so no
factorisation through the returned value carries the written bytes. The
predicate's statement is:

```lean
def ExecutorRefines (ctx : ExecCtx) (o : ExternOracle) (entry : String)
    (fuel : Nat) (st : WState) (p : Program) (args : List Val) : Prop :=
  ∀ st' v, runProgram ctx o entry fuel st args = .ok (st', v) →
    ∃ r : SourceResult,
      CReturns p entry args st.obj.mem r ∧
        AllMaximalSourceRunsReturn p entry args st.obj.mem r ∧
          r.v = v
```

Three facts bound the C-execution half of the item's outcome, each pinned:

| # | gap | pinning fact | closes in |
| --- | --- | --- | --- |
| G1 | no committed or emitted `write_full` term: the emitted program is `c/json_parser.c` only, and the closure's unit is imported at gate time from the recorded dumps | `shippedProgram_no_write_full` | a frontend item that emits `lib/write_full.c` as a source `Program` |
| G2 | `ExecutorRefines` equates only the returned value, and the write observable is not a function of it | `executorRefines_transfer`, `cWriteFull_not_value_determined` | an executor observable carrying the written count |
| G3 | the executor heap and the source heap differ at a block; no block correspondence between `WState.obj.mem` and the source `Mem` is committed | `seven_frame_block_outside_source_heap`: the executor's frame allocation creates block 1 where the source heap has none, so an identity reading fails | a heap-agreement relation, then S6 |

The item's all-input statement is therefore closed at the transcription and
model boundary (§4) and at the per-call execution (§5), and its whole-body
C-execution half is the named residual G1–G3. The pinned typed `write_full`
body's failure arm is executed directly by `runUnit` in
`pinned_write_full_failure_witness` on
[newuidmap-semantics-failure-paths.md](newuidmap-semantics-failure-paths.md);
G1–G3 remain the emitted-`Program`, value-only-observable and
heap-correspondence gaps for an all-input whole-body claim. It is not a
conditional theorem with a heap premise: G3 is the absence of a relation, not
a hypothesis a later proof could discharge from `ExecutorRefines`.

The page's checked counts are census rows: 18, guard rows: 9, residuals: 3.

## 7. The ladder

| row | state |
| --- | --- |
| transcription side, all admitted inputs, both loop outcomes | proved |
| three-way request outcome, rejection and allocation failure | proved |
| boundary pre/post at the loop result, `0` and `-1` | proved |
| frozen `write` row classification and the `EINTR` gap | proved |
| concrete `write` extern steps, full write and `EIO` | proved |
| executor transfer at a value-determined observable | proved |
| pinned typed `write_full` failure-arm `runUnit` execution | proved: `pinned_write_full_failure_witness` on [newuidmap-semantics-failure-paths.md](newuidmap-semantics-failure-paths.md) |
| all-input whole-body executor refinement of `write_full` | open: G1–G3 |

The item's outcome is partial: proved at the observable the model owns and open
at the whole-body C execution; the open half is exactly G1–G3, each with its
pinning fact and closing owner. S6 and S7 must not describe this item as having
proved the whole-body execution.

## 8. Trusted and excluded

- **Trusted, unchanged.** The frozen extern inventory's rows (here `write` and
  `__errno_location`), the semantics' own value/memory model, Clang as the
  parser, and the recorded dumps' correspondence to the pinned source (S1 §2).
- **Excluded, unchanged.** Compiler, binary, ABI, linker and machine-code
  correspondence; kernel application; the NSS plugin; live and `commonio` store
  equality; the numeric-login-name correspondence; the target file's bytes and
  any partial prefix outside `Mem`.

## 9. Checks and kernel receipt

The item harness is `tests/newuidmap/bridge/write/run.sh`: it builds
`Sealean.Newuidmap.Bridge.Write`, requires one `#print axioms` report per
census declaration (18 of the module's 29 theorems; the rest feed them
transitively) inside the repository's allowed set with no `sorryAx`,
elaborates the `#guard` fixtures, checks the module's source digest, re-derives
the gap census from the committed tables (the `tu write_full` closure row, the
transcript row's counts and calls, and the emitted program's single translation
unit), checks this page's required tokens, and runs the negative controls (a mutated transcript row, a missing page token,
a page whose axiom cell is changed, and a failing `lake env lean`), with the
positive control that a page carrying every required token is accepted.
Its modes are `--axioms`, `--fixtures`, `--digest`, `--gaps`, `--docs`,
`--negative` and `--all`.

The repository gate is the standard one:

```sh
~/.elan/bin/lake build && bash tests/checks/axioms.sh && \
  bash tools/check_parser_source.sh --gate
```

The census's declarations and their axiom reports:

| declaration | axioms |
| --- | --- |
| `cWriteFull_bytes_spec` | `propext`, `Classical.choice`, `Quot.sound` |
| `cWriteFullGo_eintr` | none |
| `eintr_is_not_eio` | none |
| `writePost_outcome` | `propext` |
| `writePost_failure_errno` | `propext`, `Quot.sound` |
| `writeFullKernel_post_heap` | `propext` |
| `allocation_failure_caller_side` | `propext` |
| `writeAdmitted` | `propext`, `Quot.sound` |
| `writeRequest_observable` | `propext`, `Classical.choice`, `Quot.sound` |
| `shippedProgram_no_write_full` | `propext`, `Classical.choice`, `Quot.sound` |
| `externStep_write_full` | `propext`, `Classical.choice`, `Quot.sound` |
| `externStep_write_eio` | `propext`, `Classical.choice`, `Quot.sound` |
| `executorRefines_transfer` | `propext`, `Classical.choice`, `Quot.sound` |
| `seven_run_ok` | `propext`, `Classical.choice`, `Quot.sound` |
| `executorRefines_transfer_seven` | `propext`, `Classical.choice`, `Quot.sound` |
| `cWriteFull_not_value_determined` | `propext`, `Quot.sound` |
| `seven_frame_block_outside_source_heap` | none |
| `writeTranscribe_witness` | `propext`, `Classical.choice`, `Quot.sound` |

The table is the kernel assumption report of these declarations; the harness
compares every row with the report it parses, so a row that overstates its set
fails the gate.

The S0 conversion harness's `census-b1` row pins the bridge directory to exactly
`Conversion.lean` and `Interface.lean`; this branch adds `Write.lean`, so that
row is red on this tree. The collector carries the relaxed containment row;
this item does not claim the S0 gate passes on its own tree.

The receipt is produced from a fresh whole-module build on the worker: the
module's `.olean` is removed, `lake build --verbose Sealean.Newuidmap.Bridge.Write`
writes the log, the module's `Write.trace` is copied as `module.olean.trace`, the
assumption report is written for the 18 census declarations, and
`omp-proof receipt` binds the source digest, target, toolchain, import closure
and assumption rows; `omp-proof axioms` reports an empty `excess` list for every
row. The evidence root is the run's external `evidence-s4` directory
(`run/sealean-newuidmap/evidence-s4` under the session's run root).

| module | source sha256 | receipt | trace sha256 | build log sha256 | jobs |
| --- | --- | --- | --- | --- | --- |
| `Write.lean` | `1946c1b5d358bcf7373100ef3bebbc1a2fa19164e4f35e255ee1614c449f275a` | `evidence-s4/proof-receipt.json` (`72b4c160e0f210f9d03ac4b8255a7dcb2af325ef0140a60bed3d1a849baafd95`) | `c529e6d540963779ee22129fd7c5a5f508a718decb3bc17e32e489bf44fa0fb5` | `542eb816de3a64bc67c7359d1a17ffa15471d06fd364b66738c96af1e717a9dd` | 74 |

The source digest is the committed module's bytes (the digest above is the
module's sha256, which the receipt binds). The whole-project gate was run from a
cold `.lake`: `lake build` reported `Build completed successfully (118 jobs)`,
`tests/checks/axioms.sh` exited 0, and `tools/check_parser_source.sh --gate`
printed `source gate OK` with 16 axiom reports.

## 10. D4 scope and status

- **Delivered.** The additive bridge corollaries in
  `Sealean/Newuidmap/Bridge/Write.lean`
  (`requestBytes_decode`, `writeRequest_request_full`,
  `writeRequest_rejected_no_request`,
  `writeRequest_allocFailure_no_request`); the pinned write-request module
  `Sealean/Newuidmap/Bridge/WriteRequest.lean`; the shared parsed
  mapping-array relation; the call-time capture record, encoding, outcome
  gate and capture/fault/allocation oracles; the pinned all-input conditional
  theorem over the reached `write(2)` call boundary under one exact trusted
  premise; the output initialized-prefix invariant; refusal, parse-refusal,
  buffer-allocation and row-allocation no-request corollaries; the marker and
  caller binding (`writeProbeMarker`, `CallerPasswdBound`, `CallerBound`); the
  target-fault sentinel and pinned exit facts (`writeCallFaultOracle`,
  `PinnedRunNoTargetWrite`, `pinned_exit_no_target_write`,
  `pinned_ok_no_target_write`, `pinned_refusal_exit_no_write`,
  `pinned_allocation_exit_no_write`, `witness_get_map_ranges_alloc_refusal`);
  termination/fault freedom and the pinned witness fuel bound; the three
  nonvacuity witnesses; and the `tests/newuidmap/bridge/writereq` harness.
- **Trust boundary.** D4 states its request conclusion at the call-time
  capture interface under `PinnedWriteRequestRealizes`. It does not claim a
  committed all-input IR-to-transcription equivalence between the pinned typed
  bodies and the transcription, nor a universal `runUnit` log-invariant
  theorem. `PinnedWriteRequestRealizes` is supplied as a theorem hypothesis
  and realized concretely by the genuine-grant witness.
- **Limitations.** The finite `CapturedWriteCall` records the fixed target
  arguments, dynamic pre-call observations and the delegated result and
  post-errno; it does not reconstruct the full call-time `World` or C
  `WState`/errno cell and makes no endpoint call. `writeCall_captured_post` is
  the proved conditional frozen-row consequence: `writePost` over an
  uncaptured full `World` is not publicly reconstructed. The measured pinned
  executor's `write_full` comparison defect is fixed by `CTy.convertFrom` and
  the `applyBin` comparison conversion; the pinned failure arm is witnessed by
  `pinned_write_full_failure_witness` on
  [newuidmap-semantics-failure-paths.md](newuidmap-semantics-failure-paths.md).
  The pinned body tests `*__errno_location() == 4` (`EINTR = 4`), not EIO,
  while the frozen write failure row sets `EIO = 5`; a single `-1`/`EIO`
  oracle answer therefore takes `return -1` immediately, returns `.int (-1)`
  through the signed `i32` return slot, writes no bytes and leaves errno
  `EIO`, and the retry branch is unreachable under a faithful
  `WriteOracleContract`. The missing `fprintf`/`vfprintf`/`exit` oracle
  answers are modeled by `ErrorReportPost`/`ErrorReportOracleContract` and
  `ExitBoundaryPost`/`ExitBoundaryOracleContract` with the named exit-boundary
  sentinel, so the refusal, row-allocation and buffer-allocation witness runs
  finish `.ok` (with `exitBoundaryVal 1` or `13`), and the malformed-input run
  finishes `.ok` returning null. The finite captured record still does not
  reconstruct the full call-time `World`, and `writeCall_captured_post` is
  still only the conditional frozen-row consequence.
- **Owned paths (D4, historical).** `Sealean/Newuidmap/Bridge/Write.lean`,
  `Sealean/Newuidmap/Bridge/WriteRequest.lean` (new in D4),
  `tests/newuidmap/bridge/write`, `tests/newuidmap/bridge/writereq` (new in
  D4), and this page. The active failure-path addition also owns
  `Sealean/C/Source/Admission/Eval.lean`,
  `Sealean/C/Source/Admission/Exec.lean`, and
  [newuidmap-semantics-failure-paths.md](newuidmap-semantics-failure-paths.md).
- **Counts.** The D4 census retained in §16 has 81 declarations (4 in
  `Write.lean` plus 77 public declarations in `WriteRequest.lean`) and 21 D4
  guard rows; the active expanded failure-path gate census has 115
  declarations and 33 guard rows and is recorded on
  [newuidmap-semantics-failure-paths.md](newuidmap-semantics-failure-paths.md)
  with `writereq census rows: 115` and `writereq guard rows: 33`. The S4
  section keeps its own `census rows: 18`, `guard rows: 9` and G1–G3 rows.

## 11. Shared parsed mapping-array relation and call-time capture

`MapRangeRecordAt`, `MappingArrayRows` and `ParsedMappingArray` name one live
array relation used by both the verifier and the serializer. The record layout
is the pinned `struct map_range` layout: three `u64` fields at offsets 0, 8 and
16 (`upper`, `lower`, `count`) with a 24-byte stride, matching
`pinned_witness_layout` in `Sealean/C/Source/Admission/Pinned.lean`.

```lean
def MapRangeRecordAt (st : WState) (b : Block) (off : Offset)
    (r : CMapRange) : Prop :=
  loadScalar st.obj { block := b, off := off } .u64 =
      .ok (.int (r.upper : Int)) ∧
  loadScalar st.obj { block := b, off := off + 8 } .u64 =
      .ok (.int (r.lower : Int)) ∧
  loadScalar st.obj { block := b, off := off + 16 } .u64 =
      .ok (.int (r.count : Int))

def MappingArrayRows (st : WState) (mapsPtr : Val) (rows : List CMapRange) : Prop :=
  ∃ (b : Block) (off : Offset),
    mapsPtr = .ptr b off ∧
      ∀ i : Nat, i < rows.length →
        MapRangeRecordAt st b (off + 24 * i) (rows.getD i ⟨0, 0, 0⟩)

def ParsedMappingArray (st : WState) (is : List RowInputs) (mapsPtr : Val)
    (parsed : List ParsedRow) : Prop :=
  parseRows is = some parsed ∧ MappingArrayRows st mapsPtr (RowsToC parsed)
```

`PinnedWriteRequest` carries the same relation at both the conversion state
(`shared`) and the verifier/serializer input state (`sharedVerify`), together
with the prefix stage equations (`mapStage`, `verifyStage`) and the entry shape
tying the row list to `ranges`/`argc`/`argvBlk`; there is no endpoint
`callState` or `call` field. `parsedMappingArray_consumers` exposes the parsed
row list and the live record relation at the pointer; `pinned_shared_array_verify`
re-exposes the verifier/serializer-input relation `req.sharedVerify`. Both the
verifier and serializer therefore consume the same `RowsToC parsed`.

The call-time capture record, encoding, outcome gate, oracle and predicates:

```lean
def writeProbeMarker : List UInt8 := [87, 82, 73, 84, 69]

structure CapturedPre where
  bufferInitialized : Bool
  bufferBytes : List UInt8
  bufBlockPresent : Bool
  bufExtentFit : Bool
  fdPresent : Bool
  fdPath : List UInt8
  mapFileCString : Bool
  callErrno : Option Sealean.Extern.Errno

structure CapturedOutcome where
  result : Val
  errnoAfter : Option Sealean.Extern.Errno

structure CapturedWriteCall where
  fd : Nat
  buf : Block
  off : Offset
  len : Nat
  mapFile : Val
  mapFilePath : List UInt8
  pre : CapturedPre
  outcome : CapturedOutcome

def observedPre (w : Sealean.Extern.World) (fd : Nat) (buf : Block)
    (off : Offset) (len : Nat) (mapFile : Val) (mapFilePath : List UInt8) :
    CapturedPre :=
  { bufferInitialized := captureBufferInitializedB w.mem buf off len,
    bufferBytes := Sealean.Newuidmap.Bridge.bytesAt w.mem buf off len,
    bufBlockPresent := captureBufBlockPresentB w.mem buf,
    bufExtentFit := captureBufExtentFitB w.mem buf off len,
    fdPresent := (w.fds.lookup fd).isSome,
    fdPath := match w.fds.lookup fd with | some e => e.path | none => [],
    mapFileCString :=
      match mapFile with
      | .ptr b o => Sealean.Extern.CStringAtB w.mem b o mapFilePath
      | _ => false,
    callErrno := w.errno }

def observedOutcome (wOut : Sealean.Extern.World) (v : Val) : CapturedOutcome :=
  { result := v, errnoAfter := wOut.errno }

def observedCapture (w : Sealean.Extern.World) (fd : Nat) (buf : Block)
    (off : Offset) (len : Nat) (mapFile : Val) (mapFilePath : List UInt8)
    (wOut : Sealean.Extern.World) (v : Val) : CapturedWriteCall :=
  { fd := fd, buf := buf, off := off, len := len,
    mapFile := mapFile, mapFilePath := mapFilePath,
    pre := observedPre w fd buf off len mapFile mapFilePath,
    outcome := observedOutcome wOut v }

def expectedPreWith (req : PinnedWriteRequest) (bufBlockPresent bufExtentFit : Bool)
    (callErrno : Option Sealean.Extern.Errno) : CapturedPre :=
  { bufferInitialized := true, bufferBytes := requestBytes req.parsed,
    bufBlockPresent := bufBlockPresent, bufExtentFit := bufExtentFit,
    fdPresent := true, fdPath := req.mapFilePath, mapFileCString := true,
    callErrno := callErrno }

def expectedCaptureWith (req : PinnedWriteRequest) (bufBlockPresent bufExtentFit : Bool)
    (callErrno : Option Sealean.Extern.Errno) (outcome : CapturedOutcome) :
    CapturedWriteCall :=
  { fd := req.inputFd, buf := req.buf, off := req.off, len := req.len,
    mapFile := req.mapFile, mapFilePath := req.mapFilePath,
    pre := expectedPreWith req bufBlockPresent bufExtentFit callErrno,
    outcome := outcome }

def expectedPre (req : PinnedWriteRequest) : CapturedPre :=
  expectedPreWith req true true none

def writeCallCaptureEntries (c : CapturedWriteCall) : List (List UInt8) :=
  [ writeProbeMarker,
    encodeBoolU8 c.pre.bufferInitialized ++ c.pre.bufferBytes,
    encodeBoolU8 c.pre.bufBlockPresent,
    encodeBoolU8 c.pre.bufExtentFit,
    encodeBoolU8 c.pre.fdPresent ++ c.pre.fdPath,
    encodeBoolU8 c.pre.mapFileCString,
    encodeValU8 c.outcome.result,
    encodeErrnoOptionU8 c.outcome.errnoAfter,
    encodeErrnoOptionU8 c.pre.callErrno ]
```

`writeCallCaptureEntries_length` fixes the captured log rows at nine;
`writeCallCaptureEntries_injective` recovers both `c.pre` and `c.outcome`
from equal entry rows under the injective boolean, natural, integer, value and
errno encoders (`encodeBoolU8`, `encodeNatU8`, `encodeIntU8`, `encodeValU8`,
`encodeErrnoOptionU8`). `writeCallOutcomeValidB` is the target outcome gate:

```lean
def writeCallOutcomeValidB : Nat → Val → Option Sealean.Extern.Errno → Bool
  | len, .int z, e =>
      decide (z = (len : Int)) ||
        (decide (z = (-1 : Int)) &&
          match e with
          | some .eio => true
          | _ => false)
  | _, _, _ => false

theorem writeCallOutcomeValidB_iff {len : Nat} {v : Val}
    {e : Option Sealean.Extern.Errno} :
    writeCallOutcomeValidB len v e = true ↔
      v = .int (len : Int) ∨
        (v = .int (-1) ∧ e = some Sealean.Extern.Errno.eio)
```

`writeCallCaptureOracle` delegates the exact target `write` call to `o`,
computes `observedCapture` from the actual incoming call-time `World` and the
delegated answer, gates the answer with `writeCallOutcomeValidB`, prepends the
nine `writeCallCaptureEntries` rows of that capture to the log, and returns the
delegated value. It stubs `close`, `free`, `__errno_location`,
`__builtin_c23_va_start`, `__builtin_va_end`, `vfprintf`, `fprintf`,
`strerror` and `exit` so both real write outcomes continue to `.ok`, and every
non-target fallback preserves the incoming log while discarding `o`'s log
change. `writeCallCaptureOracle_target` states that any successful target-branch
answer delegates to `o`, passes the gate, and installs the captured entry rows.
`writeCallFaultOracle` replaces the exact target `write` answer with `.ptr 0 0`
while stubbing `close`/`free` and preserving non-target logs, and
`writeAllocFailOracle` returns a null pointer for `calloc` and `reallocarray`.

```lean
def PinnedRunNoTargetWrite (ctx : ExecCtx) (o : ExternOracle) (fuel : Nat)
    (unit entry : String) (st : WState) (args : List Val)
    (fd : Nat) (buf : Block) (off : Offset) (len : Nat) : Prop :=
  ∀ e : Fault,
    runUnit ctx (writeCallFaultOracle o fd buf off len) unit entry fuel st args =
      .error e → e ≠ .invalidCast

def PinnedWriteMappingNoCall (ctx : ExecCtx) (o : ExternOracle) (fuel : Nat)
    (stVerify : WState) (fd : Nat) (buf : Block) (off : Offset) (len : Nat)
    (args : List Val) : Prop :=
  PinnedRunNoTargetWrite ctx o fuel "idmapping" "write_mapping" stVerify args
    fd buf off len

def PinnedWriteMappingReach (req : PinnedWriteRequest) : Prop :=
  ∃ (stEnd : WState) (vEnd : Val)
    (blockPresent extentFit : Bool)
    (callErrno : Option Sealean.Extern.Errno)
    (outcome : CapturedOutcome),
    let capture : CapturedWriteCall :=
      expectedCaptureWith req blockPresent extentFit callErrno outcome
    runUnit req.ctx
      (writeCallCaptureOracle req.o req.inputFd req.buf req.off req.len
        req.mapFile req.mapFilePath)
      "idmapping" "write_mapping" req.fuel req.stVerify
      [.int (req.inputFd : Int), .int (req.parsed.length : Int),
       req.mapsPtr, req.mapFile, .int (req.uid : Int)] = .ok (stEnd, vEnd) ∧
    stEnd.world.log =
      writeCallCaptureEntries capture ++ req.stVerify.world.log ∧
    writeCallOutcomeValidB req.len outcome.result outcome.errnoAfter = true ∧
    runUnit req.ctx
      (writeCallFaultOracle req.o req.inputFd req.buf req.off req.len)
      "idmapping" "write_mapping" req.fuel req.stVerify
      [.int (req.inputFd : Int), .int (req.parsed.length : Int),
       req.mapsPtr, req.mapFile, .int (req.uid : Int)] = .error .invalidCast
```

The captured boundary predicates and the outcome observation:

```lean
def CapturedMapFileTargetBound (c : CapturedWriteCall) (fd : Nat)
    (mapFile : Val) (path : List UInt8) : Prop :=
  c.fd = fd ∧ c.pre.fdPresent = true ∧ c.pre.fdPath = path ∧
    c.mapFile = mapFile ∧ c.mapFilePath = path ∧
    c.pre.mapFileCString = true ∧
    ∃ (b : Block) (o : Offset), mapFile = .ptr b o

def CapturedInitializedPrefix (c : CapturedWriteCall) : Prop :=
  c.pre.bufferInitialized = true

def WriteCallBoundaryObserved (req : PinnedWriteRequest)
    (c : CapturedWriteCall) : Prop :=
  c.fd = req.inputFd ∧ c.buf = req.buf ∧ c.off = req.off ∧
    c.len = req.len ∧ c.len = (requestBytes req.parsed).length ∧
    CapturedInitializedPrefix c ∧
    c.pre.bufferBytes = requestBytes req.parsed ∧
    c.pre.bufferBytes.length = c.len ∧
    CapturedMapFileTargetBound c req.inputFd req.mapFile req.mapFilePath

def WriteCallOutcomeObserved (req : PinnedWriteRequest)
    (c : CapturedWriteCall) : Prop :=
  c.outcome.result = .int (req.len : Int) ∨
    (c.outcome.result = .int (-1) ∧
      c.outcome.errnoAfter = some Sealean.Extern.Errno.eio)
```

## 12. Exact theorem statements

The shared-relation and boundary-observation surface:

```lean
theorem parsedMappingArray_consumers {st : WState} {is : List RowInputs}
    {mapsPtr : Val} {parsed : List ParsedRow}
    (h : ParsedMappingArray st is mapsPtr parsed) :
    parseRows is = some parsed ∧
      ∃ (b : Block) (off : Offset),
        mapsPtr = .ptr b off ∧
          ∀ i : Nat, i < parsed.length →
            MapRangeRecordAt st b (off + 24 * i)
              ((RowsToC parsed).getD i ⟨0, 0, 0⟩)

theorem pinned_shared_array_verify (req : PinnedWriteRequest) :
    ParsedMappingArray req.stVerify req.is req.mapsPtr req.parsed

theorem cVerifyRangesWith_true_iff (ans : BackendAnswers) (uid : Nat)
    (rs : List CMapRange) :
    cVerifyRangesWith ans uid rs = true ↔
      ∀ r ∈ rs, cVerifyRangeWith ans uid r = true
```

`writeCall_boundary_observes` carries any answered `write` extern step to the
oracle world at the adapted arguments: the oracle call returns `some (w', v)`,
`writePost` holds at that call, the resulting executor world is `{ w' with
mem := st'.obj.mem }`, and the errno cell reads `w'.errno`.

The main pinned request theorem consumes the capture-oracle run and log
equality, the outcome gate, the captured boundary observations, the initialized
prefix, and a conditional frozen-row clause over any answered call at the
captured arguments:

```lean
theorem pinned_write_request_boundary
    {req : PinnedWriteRequest} {v : Verifier} {ans : BackendAnswers}
    (hreal : PinnedWriteRequestRealizes req v ans)
    (hcontract : WriteOracleContract req.o) :
    ∃ (stEnd : WState) (vEnd : Val)
      (blockPresent extentFit : Bool)
      (callErrno : Option Sealean.Extern.Errno)
      (outcome : CapturedOutcome),
      let capture : CapturedWriteCall :=
        expectedCaptureWith req blockPresent extentFit callErrno outcome
      runUnit req.ctx
          (writeCallCaptureOracle req.o req.inputFd req.buf req.off req.len
            req.mapFile req.mapFilePath)
          "idmapping" "write_mapping" req.fuel req.stVerify
          [.int (req.inputFd : Int), .int (req.parsed.length : Int),
           req.mapsPtr, req.mapFile, .int (req.uid : Int)] = .ok (stEnd, vEnd) ∧
      stEnd.world.log =
        writeCallCaptureEntries capture ++ req.stVerify.world.log ∧
      writeCallOutcomeValidB req.len outcome.result outcome.errnoAfter = true ∧
      WriteCallBoundaryObserved req capture ∧
      CapturedInitializedPrefix capture ∧
      capture.pre = expectedPreWith req blockPresent extentFit callErrno ∧
      capture.pre.bufferBytes = requestBytes req.parsed ∧
      capture.pre.bufferBytes.length = req.len ∧
      capture.pre.callErrno = callErrno ∧
      WriteCallOutcomeObserved req capture ∧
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

The decode and authorization theorem, and the initialized-prefix theorem:

```lean
theorem pinned_write_request_decode_authorized
    {req : PinnedWriteRequest} {v : Verifier} {ans : BackendAnswers}
    (hreal : PinnedWriteRequestRealizes req v ans) :
    parseRows req.is = some req.parsed ∧
      ParsedMappingArray req.stVerify req.is req.mapsPtr req.parsed ∧
      cVerifyRangesWith ans v.snap.uid (RowsToC req.parsed) = true ∧
      decode (requestBytes req.parsed) = some (RowsToC req.parsed) ∧
      ∀ c ∈ RowsToC req.parsed, Authorized v.rows v.snap (MapRange.ofC c)

theorem pinned_write_request_initialized_prefix
    {req : PinnedWriteRequest} {v : Verifier} {ans : BackendAnswers}
    (hreal : PinnedWriteRequestRealizes req v ans) :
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

The capture laws `capturedPre_mem_equiv` and `writeCall_captured_post`:

```lean
theorem capturedPre_mem_equiv
    {w : Sealean.Extern.World} {fd : Nat} {buf : Block} {off : Offset}
    {len : Nat} {mapFile : Val} {mapFilePath : List UInt8}
    {pre : CapturedPre}
    (h : observedPre w fd buf off len mapFile mapFilePath = pre) :
    (pre.bufferInitialized = true ↔ OutputInitializedPrefix w.mem buf off len) ∧
    (pre.bufferInitialized = true →
      Sealean.Extern.memBytesEq w.mem buf off pre.bufferBytes ∧
      Sealean.Newuidmap.Bridge.bytesAt w.mem buf off len = pre.bufferBytes) ∧
    ((pre.bufBlockPresent = true ∧ pre.bufExtentFit = true) ↔
      ∃ blk : Alloc, w.mem.blocks buf = some blk ∧ off + len ≤ blk.size) ∧
    (pre.bufferInitialized = true → pre.bufBlockPresent = true →
      pre.bufExtentFit = true → Mem.InitializedRange w.mem buf off len)

theorem writeCall_captured_post {o : ExternOracle}
    {capture : CapturedWriteCall}
    (hcontract : WriteOracleContract o)
    {w w' : Sealean.Extern.World} {v' : Val}
    (hans : o w "write"
      [.int (capture.fd : Int), .ptr capture.buf capture.off,
       .int (capture.len : Int)] = some (w', v')) :
    Sealean.Extern.writePost w
        [.int (capture.fd : Int), .ptr capture.buf capture.off,
         .int (capture.len : Int)] w' v' ∧
      ((v' = .int (capture.len : Int)) ∨
        (v' = .int (-1) ∧ w'.errno = some Sealean.Extern.Errno.eio))
```

The refusal and allocation corollaries state that a rejected verifier, parse
refusal, row-array allocation refusal or buffer allocation failure issues no
map-write request in the model and transcription flow, and that refusal is
incompatible with a realized pinned request:

```lean
theorem pinned_verify_refusal_no_request
    {v : Verifier} {ans : BackendAnswers} {is : List RowInputs}
    {rs : List ParsedRow} {ranges argc : Int} {m : Mem} {steps : List WriteStep}
    (hparse : parseRows is = some rs) (hans : BackendAgrees v ans)
    (hdec : cVerifyRangesWith ans v.snap.uid (RowsToC rs) = false)
    (hlo : 0 ≤ ranges) (hlen : is.length = ranges.toNat)
    (hargc : ranges * 3 = argc) :
    verifyInputs v is = none ∧
      newuidmapWrite v is m = .rejected ∧
      ¬ WriteResult.IsRequest (newuidmapWrite v is m) ∧
      cPilotFlow v ranges argc is true m steps = .noRequest

theorem pinned_refusal_excludes_realization
    {req : PinnedWriteRequest} {v : Verifier} {ans : BackendAnswers}
    (hreal : PinnedWriteRequestRealizes req v ans)
    (hrej : cVerifyRangesWith ans v.snap.uid (RowsToC req.parsed) = false) :
    False

theorem pinned_refusal_no_realized_request
    {req : PinnedWriteRequest} {v : Verifier} {ans : BackendAnswers}
    (hrej : cVerifyRangesWith ans v.snap.uid (RowsToC req.parsed) = false) :
    ¬ PinnedWriteRequestRealizes req v ans

theorem pinned_no_call_no_reach {req : PinnedWriteRequest}
    (hnc : PinnedWriteMappingNoCall req.ctx req.o req.fuel req.stVerify
      req.inputFd req.buf req.off req.len
      [.int (req.inputFd : Int), .int (req.parsed.length : Int),
       req.mapsPtr, req.mapFile, .int (req.uid : Int)]) :
    ¬ PinnedWriteMappingReach req

theorem pinned_parse_refusal_no_request
    {v : Verifier} {is : List RowInputs} {ranges argc : Int}
    {m : Mem} {steps : List WriteStep}
    (hparse : parseRows is = none) (hlo : 0 ≤ ranges)
    (hlen : is.length = ranges.toNat) (hargc : ranges * 3 = argc) :
    verifyInputs v is = none ∧
      newuidmapWrite v is m = .rejected ∧
      ¬ WriteResult.IsRequest (newuidmapWrite v is m) ∧
      cPilotFlow v ranges argc is true m steps = .noRequest

theorem pinned_parse_refusal_no_boundary
    {req : PinnedWriteRequest} {v : Verifier} {ans : BackendAnswers}
    (hreal : PinnedWriteRequestRealizes req v ans)
    (hparse : parseRows req.is = none) : False

theorem pinned_parse_refusal_no_realized_request
    {req : PinnedWriteRequest} {v : Verifier} {ans : BackendAnswers}
    (hparse : parseRows req.is = none) :
    ¬ PinnedWriteRequestRealizes req v ans

theorem pinned_allocation_failure_no_request
    {v : Verifier} {ans : BackendAnswers} {is : List RowInputs}
    {rs : List ParsedRow} {ranges argc : Int} {m : Mem} {steps : List WriteStep}
    (hparse : parseRows is = some rs) (hans : BackendAgrees v ans)
    (hdec : cVerifyRangesWith ans v.snap.uid (RowsToC rs) = true)
    (hlo : 0 ≤ ranges) (hlen : is.length = ranges.toNat)
    (hargc : ranges * 3 = argc) (hm : Mem.nextFresh m = false) :
    verifyInputs v is = some rs ∧
      newuidmapWrite v is m = .allocFailure ∧
      XmallocExit [.int ((bufSize (RowsToC rs).length : Int))] m ∧
      ¬ WriteResult.IsRequest (newuidmapWrite v is m) ∧
      cPilotFlow v ranges argc is true m steps = .allocFailure

theorem pinned_row_allocation_refusal_no_request
    {v : Verifier} {is : List RowInputs} {ranges argc : Int}
    {m : Mem} {steps : List WriteStep} :
    cGetMapRanges ranges argc is false = none ∧
      cPilotFlow v ranges argc is false m steps = .noRequest
```

Fault freedom fixes the two prefix `.ok` stages, and the exit facts use the
target-fault sentinel:

```lean
theorem pinned_request_fault_free (req : PinnedWriteRequest) :
    (∃ st' v', runUnit req.ctx req.o "idmapping" "get_map_ranges" req.fuel
        req.st0 req.args0 = .ok (st', v')) ∧
    (∃ st' v', runUnit req.ctx req.o "newuidmap" "verify_ranges" req.fuel
        req.stMap [req.pw, .int (req.parsed.length : Int), req.mapsPtr] =
          .ok (st', v'))

theorem witness_fuel_bound :
    witnessFuel = 1024 ∧
      ∃ st' : WState,
        runProgram witnessCtx witnessOracle "d2Witness" witnessFuel
          witnessState witnessEntryArgs = .ok (st', .int 0) ∧
        st'.world.files witnessMapPathBytes = witnessRowBytes

theorem pinned_exit_no_target_write
    {ctx : ExecCtx} {o : ExternOracle} {fuel : Nat} {unit entry : String}
    {st : WState} {args : List Val} {fd : Nat} {buf : Block}
    {off : Offset} {len : Nat}
    (hrun : ∃ e : Fault,
      runUnit ctx (writeCallFaultOracle o fd buf off len) unit entry fuel st args =
        .error e ∧ e ≠ .invalidCast) :
    PinnedRunNoTargetWrite ctx o fuel unit entry st args fd buf off len

theorem pinned_ok_no_target_write
    {ctx : ExecCtx} {o : ExternOracle} {fuel : Nat} {unit entry : String}
    {st : WState} {args : List Val} {fd : Nat} {buf : Block}
    {off : Offset} {len : Nat} {st' : WState} {v' : Val}
    (hrun : runUnit ctx (writeCallFaultOracle o fd buf off len)
      unit entry fuel st args = .ok (st', v')) :
    PinnedRunNoTargetWrite ctx o fuel unit entry st args fd buf off len

theorem pinned_refusal_exit_no_write :
    (∃ e : Fault,
      runUnit witnessCtx
        (writeCallFaultOracle witnessOracle 0 witnessCallBuf 0
          (requestBytes [witnessBridgeParsedRow]).length)
        "newuidmap" "verify_ranges" witnessFuel witnessState
        [.ptr witnessPwBlock 0, .int 1, .ptr witnessRefusalRangeBlock 0] =
          .error e ∧ e ≠ .invalidCast) ∧
    PinnedRunNoTargetWrite witnessCtx witnessOracle witnessFuel
      "newuidmap" "verify_ranges" witnessState
      [.ptr witnessPwBlock 0, .int 1, .ptr witnessRefusalRangeBlock 0]
      0 witnessCallBuf 0 (requestBytes [witnessBridgeParsedRow]).length

theorem pinned_allocation_exit_no_write :
    ∃ (stMap stVerify : WState) (mapsPtr : Val) (e : Fault),
      runUnit witnessCtx witnessOracle "idmapping" "get_map_ranges" witnessFuel
          witnessState [.int 1, .int 3, .ptr witnessArgvBlock 0] =
            .ok (stMap, mapsPtr) ∧
      runUnit witnessCtx witnessOracle "newuidmap" "verify_ranges" witnessFuel
          stMap [.ptr witnessPwBlock 0, .int 1, mapsPtr] =
            .ok (stVerify, .undef) ∧
      runUnit witnessCtx
          (writeCallFaultOracle (writeAllocFailOracle witnessOracle) 0
            witnessCallBuf 0 (requestBytes [witnessBridgeParsedRow]).length)
          "idmapping" "write_mapping" witnessFuel stVerify
          [.int 0, .int 1, mapsPtr, .ptr witnessMapPathBlock 0,
           .int (witnessPwUid : Int)] = .error e ∧
      e ≠ .invalidCast ∧
      PinnedWriteMappingNoCall witnessCtx (writeAllocFailOracle witnessOracle)
        witnessFuel stVerify 0 witnessCallBuf 0
        (requestBytes [witnessBridgeParsedRow]).length
        [.int 0, .int 1, mapsPtr, .ptr witnessMapPathBlock 0,
         .int (witnessPwUid : Int)]

theorem witness_get_map_ranges_alloc_refusal :
    ∃ (e : Fault),
      runUnit witnessCtx
        (writeCallFaultOracle (writeAllocFailOracle witnessOracle) 0
          witnessCallBuf 0 (requestBytes [witnessBridgeParsedRow]).length)
        "idmapping" "get_map_ranges" witnessFuel witnessState
        [.int 1, .int 3, .ptr witnessArgvBlock 0] = .error e ∧
      e ≠ .invalidCast ∧
      PinnedRunNoTargetWrite witnessCtx (writeAllocFailOracle witnessOracle)
        witnessFuel "idmapping" "get_map_ranges" witnessState
        [.int 1, .int 3, .ptr witnessArgvBlock 0]
        0 witnessCallBuf 0 (requestBytes [witnessBridgeParsedRow]).length
```

The three nonvacuity witnesses:

```lean
theorem pinned_write_request_witness :
    ∃ (req : PinnedWriteRequest) (v : Verifier) (ans : BackendAnswers)
      (capture : CapturedWriteCall),
      req.ctx = witnessCtx ∧ req.o = witnessOracle ∧
      req.st0 = witnessState ∧
      req.args0 = [.int 1, .int 3, .ptr witnessArgvBlock 0] ∧
      req.ranges = 1 ∧ req.argc = 3 ∧ req.argvBlk = witnessArgvBlock ∧
      req.is = [witnessGrantInputs] ∧
      req.parsed = [witnessBridgeParsedRow] ∧
      req.inputFd = 0 ∧ req.mapFile = .ptr witnessMapPathBlock 0 ∧
      req.mapFilePath = witnessMapPathBytes ∧
      req.len = (requestBytes [witnessBridgeParsedRow]).length ∧
      PinnedWriteRequestRealizes req v ans ∧
      capture.fd = 0 ∧ capture.buf = witnessCallBuf ∧
      capture.off = 0 ∧ capture.len = req.len ∧
      capture.mapFile = .ptr witnessMapPathBlock 0 ∧
      capture.mapFilePath = witnessMapPathBytes ∧
      capture.pre = expectedPreWith req true true capture.pre.callErrno ∧
      capture.pre.bufBlockPresent = true ∧
      capture.pre.bufExtentFit = true ∧
      capture.pre.bufferInitialized = true ∧
      capture.pre.bufferBytes = witnessRowBytes ∧
      capture.pre.bufferBytes.length = req.len ∧
      capture.pre.fdPresent = true ∧
      capture.pre.fdPath = witnessMapPathBytes ∧
      capture.pre.mapFileCString = true ∧
      capture.outcome.result = .int (req.len : Int) ∧
      capture.outcome.errnoAfter = capture.pre.callErrno ∧
      (writeCallCaptureEntries capture).length = 9 ∧
      writeCallOutcomeValidB req.len capture.outcome.result
          capture.outcome.errnoAfter = true ∧
      WriteCallOutcomeObserved req capture ∧
      WriteCallBoundaryObserved req capture ∧
      CapturedInitializedPrefix capture ∧
      CapturedMapFileTargetBound capture 0 (.ptr witnessMapPathBlock 0)
        witnessMapPathBytes ∧
      WriteOracleContract witnessOracle ∧
      WitnessOracleContract witnessOracle ∧
      FormatterOracleContract witnessBridgeRow witnessOracle ∧
      decode (requestBytes [witnessBridgeParsedRow]) = some [witnessBridgeRow] ∧
      ∀ c ∈ RowsToC [witnessBridgeParsedRow],
        Authorized v.rows v.snap (MapRange.ofC c)
```

`pinned_selfmap_witness` and `pinned_refusal_witness` keep their statements:
the pinned singleton self-map branch plus the model request, prefix, decode
and authorization; the pinned `verify_range` refusal plus model rejection,
`verifyInputs = none`, and transcription `.noRequest`.

## 13. Trust boundary and consumed contracts

The one exact trusted premise is `PinnedWriteRequestRealizes`:

```lean
def PinnedWriteRequestRealizes (req : PinnedWriteRequest)
    (v : Verifier) (ans : BackendAnswers) : Prop :=
  BackendAgrees v ans ∧
    cVerifyRangesWith ans v.snap.uid (RowsToC req.parsed) = true ∧
    CallerBound req v ∧
    PinnedWriteMappingReach req ∧
    (∃ (b : Block) (o : Offset), req.mapFile = .ptr b o) ∧
    req.inputFd < 2 ^ 64 ∧
    req.len < 2 ^ 64 ∧
    req.len = (requestBytes req.parsed).length
```

It carries the pinned verifier's acceptance of the shared parsed rows under
`BackendAgrees`; the runtime-caller binding `CallerBound`, which ties
`req.uid` and the passwd record's `pw_uid` field loaded as `u32` at offset 16
to `v.snap.uid`; the operational serializer-reach premise
`PinnedWriteMappingReach`, which states the capture-oracle run's `.ok` result,
the direct equality of the final log with
`writeCallCaptureEntries (expectedCaptureWith ...) ++ req.stVerify.world.log`,
the target outcome gate `writeCallOutcomeValidB req.len outcome.result
outcome.errnoAfter = true`, and the target-fault sentinel
`.error .invalidCast` run; the explicit map-file pointer-shape conjunct; the
descriptor and length bounds needed for the `write` row's `size` argument
adaptation; and the request-byte length equality. It does not state `decode`,
policy authorization or prefix initialization; those are derived from
`decode_encode`, `cVerifyRangeWith_accept_authorized`, the policy definitions
and `capturedPre_mem_equiv` / `initializedRange_of_cells`. It omits
`write_mapping` completion and final-file equality, so a write error returned
after the boundary remains covered by `writePost`'s failure branch.

**Semantic boundary.** There is no universal `runUnit` log-invariant theorem.
The capture-oracle definition shows that only its exact target branch appends
the nine rows of `observedCapture` (computed from the incoming world and the
delegated answer), while every other branch preserves the incoming log; the
trusted `PinnedWriteMappingReach` log equality names the expected capture
entries, and the witness proves its concrete instance by fast-context
reduction of the actual run log. This is an explicit assurance boundary, not a
kernel-checked universal trace invariant. Non-target calls still delegate to
`o` with the incoming log preserved; reach requires `o` to answer the calls
needed to reach the target. The finite capture does not reconstruct a full
call-time `World` or `WState`/errno cell, and `Fault` carries no state, so the
target-fault sentinel distinguishes reach only by fault constructor
(`.invalidCast`), not post-fault state.

**Consumed contracts.** The pinned stage and witness facts are EXEC2's pinned
execution boundary (`witness_stages`, `witness_continuous`, `witnessFuel = 1024`,
`have_range_grant_reachable`, `selfmap_branch_reachable`,
`verify_range_refusal_reachable`, `witness_row_encoding`,
`pinned_witness_delivery`). The serializer grammar and render contracts are
CONV3's per-call surface (`WriteOracleContract`, `FormatterOracleContract`,
`FormatRowArgs`, `FormatRowPost`, `ExecutorRequestBytes`,
`sourceRequestBytes_of_executor`, `executorFormatRow_of_externStep`); no global
`Base0OracleContract witnessOracle` is assumed. The caller and backend
agreements are AUTH3's `BackendAgrees`, `StableDelegationSnapshot`,
stable-snapshot/backend-agreement contracts and
`cVerifyRangeWith_accept_authorized`. The frozen `write` row is consumed
through `writePost` under `WriteOracleContract`.

**Trusted, unchanged.** D2's pinned artifact, manifest, Clang dumps and typed
elaboration; D3a/D3b carriers and frozen extern contracts; the 85 frozen extern
contracts; the `Sealean.Mem`/`World` model and Clang parser; `ExecutorRefines`
remains value-only.

**Excluded, unchanged.** Compiler, binary, ABI, linker, machine-code and
kernel-installation correspondence; NSS plugin semantics; live `commonio`
store equality; numeric-login-name correspondence; target-file bytes outside
`Mem`; relational reconciliation. No all-input IR-to-transcription equivalence
is claimed.

## 14. Initialized prefix, boundary-before-result and termination

`OutputInitializedPrefix` is the cellwise invariant: every cell in
`[off, off + len)` is a concrete byte, and `captureBufferInitializedB_iff`
links its computable boolean form to the invariant.
`pinned_write_request_initialized_prefix` derives the captured prefix fields
and the universal Mem-level consequences from `capturedPre_mem_equiv` under
the captured block/extent flags, including `OutputInitializedPrefix`,
`Mem.InitializedRange`, `memBytesEq` and exact `bytesAt` readback of
`requestBytes req.parsed` when the block is live and the extent fits.

The request conclusion is stated at the reached `write(2)` call boundary before
the write result. Both `writePost` outcomes are allowed: a full write returning
the written count, or `-1` with `EIO`. The premise deliberately omits
`write_mapping` completion and final-file equality, so a later `-1` or exit
after the boundary is outside the request conclusion while `writePost`'s
failure branch still holds at the boundary. Outcome classification follows
from the Reach gate conjunct via `writeCallOutcomeValidB_iff`;
`WriteCallOutcomeObserved` records it at the expected capture, while the
frozen-row consequence is the proved conditional `writeCall_captured_post`.
`PinnedWriteMappingNoCall` names the target-fault absence condition,
`pinned_no_call_no_reach` derives `¬ PinnedWriteMappingReach` from it by
construing `.invalidCast` as a contradiction with the absence predicate, and
`pinned_exit_no_target_write` lifts an existential non-`invalidCast` fault run
to `PinnedRunNoTargetWrite`. `pinned_allocation_exit_no_write` derives the
allocation-exit absence from the concrete `write_mapping` run under
`writeAllocFailOracle`, and `witness_get_map_ranges_alloc_refusal` records the
concrete row-allocation `.undefinedValue` fault and derives its no-target
absence.

Termination and fault freedom are stated separately from the trusted premise:
`runUnit` and `runProgram` are total structural recursions on fuel, so no
divergence is possible and a too-small fuel yields `.error` rather than a
request. `pinned_request_fault_free` records the `.ok` equations for the
conversion and verifier prefix stages; it does not require `write_mapping`
completion. `witness_fuel_bound` fixes the concrete pinned witness fuel
(`1024`) and the final file bytes of the pinned run.

The three nonvacuity witnesses are `pinned_write_request_witness` (genuine
grant row `1000,100000,1` with the capture-oracle run and expected
success capture at block 58 offset 0 with length 14, fd 0 on `uid_map`,
map-file path block, `WriteOracleContract`, `WitnessOracleContract`,
`FormatterOracleContract`, `CallerBound`, `PinnedWriteMappingReach` with the
success outcome gate, decode and `Authorized`), `pinned_selfmap_witness`
(pinned singleton self-map branch plus the model request, prefix, decode and
authorization) and `pinned_refusal_witness` (pinned `verify_range` refusal plus
model rejection and transcription `.noRequest`). The measured pinned executor limitation on the `write_full` `-1` comparison is
resolved by the failure-path conversion fix and pinned failure-arm witness on
[newuidmap-semantics-failure-paths.md](newuidmap-semantics-failure-paths.md).

## 15. Harnesses and negative controls

The existing S4 harness `tests/newuidmap/bridge/write/run.sh` is preserved: its
18-name census, 9 guard rows, 3 gap rows, negative controls and page checks all
remain, with `source-digest.tsv` unchanged for the `Write.lean` bytes and the
failure-path cross-reference tokens added to `required-docs.txt`.

The active failure-path harness is `tests/newuidmap/bridge/writereq/run.sh`,
with modes `--axioms`, `--fixtures`, `--digest`, `--docs`, `--negative` and
`--all` (default all). It:

- builds `Sealean.Newuidmap.Bridge.WriteRequest` (together with its changed
  `Eval.lean` and `Exec.lean` dependencies), scans `WriteRequest.lean`,
  `Write.lean`, `Eval.lean` and `Exec.lean` for `sorry`, `sorryAx`,
  `native_decide` and `axiom`, and checks the 115-name census over those four
  modules;
- elaborates `Check.lean` and requires exactly one `#print axioms` report for
  each of the 115 census names within `{propext, Classical.choice, Quot.sound}`
  with no `sorryAx`, and compares the active axiom table on
  [newuidmap-semantics-failure-paths.md](newuidmap-semantics-failure-paths.md)
  with the reports;
- elaborates `Fixtures.lean` and enforces its 33 `#guard` rows: the 21 D4
  write-request rows plus 12 failure-path rows covering conversion, exit
  boundary, malformed input, failure-path oracles, concrete run outcomes,
  fuel/state facts and request-byte/block regression;
- checks `source-digest.tsv` over `Eval.lean`, `Exec.lean`, `Write.lean`,
  `WriteRequest.lean`, `Check.lean`, `Fixtures.lean` and `run.sh`;
- checks the failure-paths page's required tokens and counts;
- runs positive-control-guarded negative controls: a duplicated census report,
  falsified guards (witness-fuel, probe-marker and exit-boundary mutations),
  stale page token/census/guard counts and a stale page axiom cell, a mutated
  source digest, injected forbidden tokens (`sorry`, `sorryAx`,
  `native_decide`, `axiom`) and a failing `lake env lean` stub.

The D4-era 81-declaration/21-guard table and D4 receipts remain as historical
records in §16–§17; active gate results and module receipts are on
[newuidmap-semantics-failure-paths.md](newuidmap-semantics-failure-paths.md)
§8–§9.

## 16. Axiom census for the 81 pinned write-request declarations

The following table is the historical D4 81-declaration kernel assumption
report produced by `lake env lean tests/newuidmap/bridge/writereq/Check.lean`
on the worker. The harness compares every row with the report it parses, so a
row that overstates its set fails the gate; no row contains `sorryAx`. The
active expanded 115-declaration census and its axiom table are on
[newuidmap-semantics-failure-paths.md](newuidmap-semantics-failure-paths.md).

| declaration | axioms |
| --- | --- |
| `requestBytes_decode` | `propext`, `Classical.choice`, `Quot.sound` |
| `writeRequest_request_full` | `propext`, `Classical.choice`, `Quot.sound` |
| `writeRequest_rejected_no_request` | `propext` |
| `writeRequest_allocFailure_no_request` | `propext`, `Classical.choice`, `Quot.sound` |
| `MapRangeRecordAt` | `propext`, `Classical.choice`, `Quot.sound` |
| `MappingArrayRows` | `propext`, `Classical.choice`, `Quot.sound` |
| `ParsedMappingArray` | `propext`, `Classical.choice`, `Quot.sound` |
| `WriteCallObserved` | `propext`, `Classical.choice`, `Quot.sound` |
| `OutputInitializedPrefix` | none |
| `WriteOracleContract` | `propext` |
| `EntryShape` | none |
| `PinnedWriteRequest` | `propext`, `Classical.choice`, `Quot.sound` |
| `writeProbeMarker` | none |
| `CapturedPre` | none |
| `CapturedOutcome` | none |
| `CapturedWriteCall` | none |
| `captureBufferInitializedB` | `propext` |
| `captureBufferInitializedB_iff` | `propext`, `Classical.choice`, `Quot.sound` |
| `captureBufBlockPresentB` | none |
| `captureBufExtentFitB` | none |
| `observedPre` | `propext` |
| `observedOutcome` | none |
| `observedCapture` | `propext` |
| `expectedPreWith` | `propext`, `Classical.choice`, `Quot.sound` |
| `expectedCaptureWith` | `propext`, `Classical.choice`, `Quot.sound` |
| `expectedPre` | `propext`, `Classical.choice`, `Quot.sound` |
| `encodeBoolU8` | none |
| `encodeNatU8` | none |
| `encodeIntU8` | none |
| `encodeValU8` | none |
| `encodeErrnoOptionU8` | none |
| `writeCallCaptureEntries` | none |
| `writeCallCaptureEntries_length` | none |
| `writeCallCaptureEntries_injective` | `propext`, `Quot.sound` |
| `writeCallOutcomeValidB` | `propext` |
| `writeCallOutcomeValidB_iff` | `propext` |
| `writeCallCaptureOracle` | `propext` |
| `writeCallCaptureOracle_target` | `propext` |
| `writeCallFaultOracle` | none |
| `writeAllocFailOracle` | none |
| `PinnedRunNoTargetWrite` | `propext`, `Classical.choice`, `Quot.sound` |
| `PinnedWriteMappingNoCall` | `propext`, `Classical.choice`, `Quot.sound` |
| `PinnedWriteMappingReach` | `propext`, `Classical.choice`, `Quot.sound` |
| `CallerPasswdBound` | `propext`, `Classical.choice`, `Quot.sound` |
| `CallerBound` | `propext`, `Classical.choice`, `Quot.sound` |
| `PinnedWriteRequestRealizes` | `propext`, `Classical.choice`, `Quot.sound` |
| `CapturedMapFileTargetBound` | none |
| `CapturedInitializedPrefix` | none |
| `WriteCallBoundaryObserved` | `propext`, `Classical.choice`, `Quot.sound` |
| `WriteCallOutcomeObserved` | `propext`, `Classical.choice`, `Quot.sound` |
| `witnessGrantInputs` | `propext`, `Classical.choice`, `Quot.sound` |
| `witnessBridgeParsedRow` | none |
| `refusalInputs` | none |
| `capturedPre_mem_equiv` | `propext`, `Classical.choice`, `Quot.sound` |
| `writeCall_captured_post` | `propext` |
| `parsedMappingArray_consumers` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_shared_array_verify` | `propext`, `Classical.choice`, `Quot.sound` |
| `writeCall_boundary_observes` | `propext`, `Classical.choice`, `Quot.sound` |
| `cVerifyRangesWith_true_iff` | `propext`, `Quot.sound` |
| `pinned_write_request_boundary` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_write_request_decode_authorized` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_write_request_initialized_prefix` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_verify_refusal_no_request` | `propext`, `Quot.sound` |
| `pinned_refusal_excludes_realization` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_refusal_no_realized_request` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_no_call_no_reach` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_parse_refusal_no_request` | `propext`, `Quot.sound` |
| `pinned_parse_refusal_no_boundary` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_parse_refusal_no_realized_request` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_allocation_failure_no_request` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_row_allocation_refusal_no_request` | `propext` |
| `pinned_request_fault_free` | `propext`, `Classical.choice`, `Quot.sound` |
| `witness_fuel_bound` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_exit_no_target_write` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_ok_no_target_write` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_refusal_exit_no_write` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_allocation_exit_no_write` | `propext`, `Classical.choice`, `Quot.sound` |
| `witness_get_map_ranges_alloc_refusal` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_write_request_witness` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_selfmap_witness` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_refusal_witness` | `propext`, `Classical.choice`, `Quot.sound` |

## 17. D4 module digests and receipts

The active failure-path module receipts for `Eval.lean`, `Exec.lean` and
`WriteRequest.lean` are on
[newuidmap-semantics-failure-paths.md](newuidmap-semantics-failure-paths.md)
§9; the D4 receipts below remain the historical 81-declaration records.

The S4 receipt in §9 binds the pre-D4 `Write.lean` bytes (`1946c1b5...`); D4
changes that module additively, so the D4 module digests below are the new byte
identities. Both D4 receipts come from one fresh whole-module build of the
delivered bytes (module and IR artifacts removed and rebuilt from a clean
path-local build); the `Write.lean` receipt carries 22 assumption rows (the 18
S4 census rows plus the four new bridge corollaries) and the
`WriteRequest.lean` receipt carries 77 assumption rows. The §16 81-declaration
harness census selects the four new `Write.lean` rows and all 77
`WriteRequest` rows.

| module | source sha256 | receipt | trace sha256 | build log sha256 |
| --- | --- | --- | --- | --- |
| `Write.lean` | `9929d64d21c3c3cb27e7c7319f485f91a451788e962e11b889db86464e6d3de2` | `evidence-d4/d4-finish-evidence-write/proof-receipt.json` (`ac56a8040c6ba50079375a43f49de1b2cc32d27490bc754c38835f2d5ce16dd4`) | `ac6d8b0379ee0dd90081bbe2c9d4b1246e0d02075724ea62e64083d4df861389` | `45944532201c097448398d914552fe65155979832503d9e7f1e2871d506eb636` |
| `WriteRequest.lean` | `77c1614047a7c8407b67bcddd3cec584a475b7cb383482ac6d46b43d29439a87` | `evidence-d4/d4-finish-evidence-writereq/proof-receipt.json` (`dff941ca90628edb0225831815335b435a9460ed9dbd1e0fe77a313255f74362`) | `17c3a5d0bfa046dd917244c455450ef888e13e15190ead4dfa9ccb75d6dab0e5` | `45944532201c097448398d914552fe65155979832503d9e7f1e2871d506eb636` |

Target `Sealean`; toolchain `leanprover/lean4:v4.35.0`; allowance
`[propext, Classical.choice, Quot.sound]`. Both receipts record a fresh
whole-module build `Build completed successfully (95 jobs).` and bind the
committed source digests above; `omp-proof axioms` reported zero `excess` on
every row, no `sorryAx`, and 22/77 assumption rows respectively (the axiom
report JSON hashes are `2e3a7ece0b055ad795f0b244f3dc4410264795f08ff80f3f841915991c18672a`
and `517253ae05af6771d2de0725c144f618698b34e0dff6d0ff2749ea63e4573103`).

Historical D4 remote harness observations on the D4 committed bytes under Lean
4.35.0 (not the active failure-path state):

- `lake env lean tests/newuidmap/bridge/writereq/Check.lean`: exit 0, one
  `#print axioms` report for each of the 81 declarations in the §16 table, no
  `sorryAx`.
- `lake env lean tests/newuidmap/bridge/writereq/Fixtures.lean`: exit 0, 21
  `#guard` rows elaborated.
- `bash tests/newuidmap/bridge/writereq/run.sh --all`: exit 0,
  `96 passed, 0 failed` (81 reports, 21 guard rows, digest, page checks and all
  negative controls with their positive controls, including the witness-fuel
  and probe-marker mutations).
- `bash tests/newuidmap/bridge/write/run.sh --all`: exit 0,
  `36 passed, 0 failed` (the 18-name census, 9 guard rows, 3 gap rows and all
  controls remain green).

Historical D4 full remote gates on the D4 module and harness bytes (including
the D4 `Build completed successfully (126 jobs).` record): `lake build`
reported `Build completed successfully (126 jobs).`; `tests/checks/axioms.sh`
exited 0; write harness `36 passed, 0 failed`; writereq harness
`96 passed, 0 failed` (81 reports, 21 guard rows); conversion and serialization
gates exited 0; authorization gate reported 47 reports, 13 unmutated body rows
and passed negative and docs modes; environment and backend gates exited 0;
pilot `--all` exited 0; pinned gate `37 passed, 0 failed`; pinned witness gate
`10 passed, 0 failed`; coverage ladder, docs, axioms and negative gates exited
0; and `tools/check_parser_source.sh --gate` printed `source gate OK`. The D4
gate log on the module and harness bytes is
`evidence-d4/final-gates-6724640.log` (sha256
`9e0c09291af3bdad90f26b7db0a3492d8f082bcd6aad8bb13d2d201e37db7ec5`);
the same gate script is rerun on the final documentation HEAD and kept beside
it.

The active failure-path state is recorded on
[newuidmap-semantics-failure-paths.md](newuidmap-semantics-failure-paths.md)
§8–§9: 115 reports, 33 guard rows, `60 passed, 0 failed` for writereq,
`38 passed, 0 failed` for the write harness, and fresh `Eval.lean`,
`Exec.lean` and `WriteRequest.lean` receipts.
