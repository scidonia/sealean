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
  `write_full` body; no executor run of that body; no heap or block
  correspondence between the executor's `WState.obj.mem` and the source `Mem`;
  no compiler, binary, ABI, linker or machine-code correspondence; no kernel
  application; no claim about the target file's bytes. §6 says exactly which
  half of the item's outcome is open.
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
C-execution half is the named residual G1–G3. It is not a conditional theorem
with a heap premise: G3 is the absence of a relation, not a hypothesis a later
proof could discharge from `ExecutorRefines`.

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
| executor run of the `write_full` body | open: G1–G3 |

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
  `Sealean/Newuidmap/Bridge/Write.lean`; the pinned write-request module
  `Sealean/Newuidmap/Bridge/WriteRequest.lean`; the pinned all-input
  conditional theorem over the reached `write(2)` call boundary under one
  exact trusted premise; the output initialized-prefix invariant; refusal,
  parse-refusal, buffer-allocation and row-allocation no-request corollaries;
  the marker-probe definitions and caller binding (`writeProbeMarker`,
  `writeProbeOracle`, `PinnedWriteMappingReach`, `PinnedWriteMappingNoCall`,
  `CallerPasswdBound`, `CallerBound`, `PinnedAllocationExitNoWrite`) and the
  refusal-exclusion and probe-absence theorems (`pinned_no_call_no_reach`,
  `pinned_allocation_exit_no_write`, `pinned_refusal_forecloses_write`);
  termination/fault freedom and the pinned witness fuel bound; the
  three nonvacuity witnesses; and the `tests/newuidmap/bridge/writereq` harness.
- **Trust boundary.** D4 states its request conclusion at the reached call
  boundary under `PinnedWriteRequestRealizes`; it does not claim a committed
  all-input IR-to-transcription equivalence between the pinned typed bodies
  and the transcription. `PinnedWriteRequestRealizes` is supplied as a
  theorem hypothesis and realized concretely by the genuine-grant witness.
- **Owned paths.** `Sealean/Newuidmap/Bridge/Write.lean`,
  `Sealean/Newuidmap/Bridge/WriteRequest.lean` (new),
  `tests/newuidmap/bridge/write`, `tests/newuidmap/bridge/writereq` (new),
  and this page.
- **Counts.** The pinned write-request census has 47 declarations and the
  fixture file has 14 guard rows; the page records `writereq census rows: 47`
  and `writereq guard rows: 14`. The S4 section keeps its own `census rows:
  18`, `guard rows: 9` and G1–G3 rows.

## 11. Shared parsed mapping-array relation and pinned layout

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
with the prefix stage equations (`mapStage`, `verifyStage`), the entry shape
tying the row list to `ranges`/`argc`/`argvBlk`, and the observed call boundary
(`call : WriteCallObserved`). `parsedMappingArray_consumers` exposes the parsed
row list and the live record relation at the pointer; `pinned_shared_array_verify`
re-exposes the verifier/serializer-input relation `req.sharedVerify`. Both the
verifier and serializer therefore consume the same `RowsToC parsed`.

The call-boundary, prefix, oracle, target-handle and entry-shape predicates:

```lean
def WriteCallObserved (o : ExternOracle) (st : WState) (fd : Nat)
    (buf : Block) (off : Offset) (len : Nat) : Prop :=
  ∃ (st' : WState) (v : Val),
    Sealean.C.Source.Admission.externStep o st "write"
      [.int (fd : Int), .ptr buf off, .int (len : Int)] = .ok (st', v)

def OutputInitializedPrefix (m : Mem) (b : Block) (off len : Nat) : Prop :=
  ∀ i : Nat, i < len → ∃ u : UInt8, m.cell? b (off + i) = some (.byte u)

def WriteOracleContract (o : ExternOracle) : Prop :=
  ∀ (w : Sealean.Extern.World) (args : List Val)
    (w' : Sealean.Extern.World) (v : Val),
    o w "write" args = some (w', v) →
      Sealean.Extern.writePost w args w' v

def MapFileTargetBound (st : WState) (fd : Nat) (mapFile : Val)
    (path : List UInt8) : Prop :=
  ∃ (b : Block) (o : Offset),
    mapFile = .ptr b o ∧
      Sealean.Extern.CStringAt st.obj.mem b o path ∧
      ∃ e : Sealean.Extern.FdEntry,
        st.world.fds.lookup fd = some e ∧ e.path = path

def EntryShape (is : List RowInputs) (ranges argc : Int)
    (argvBlk : Block) : Prop :=
  0 ≤ ranges ∧ is.length = ranges.toNat ∧ ranges * 3 = argc ∧ argvBlk ≠ 0
```

The stronger probe adds the marker, probe oracle with tail `close`/`free`
no-op stubs, operational serializer reach ending at `callState`, runtime-caller
binding, the probe-absence predicate and the named allocation-exit absence
predicate:

```lean
def writeProbeMarker : List UInt8 := [87, 82, 73, 84, 69]

def writeProbeOracle (o : ExternOracle) (fd : Nat) (buf : Block)
    (off : Offset) (len : Nat) : ExternOracle :=
  fun w name args =>
    if decide (name = "write" ∧
        args = [.int (fd : Int), .ptr buf off, .int (len : Int)]) then
      some ({ w with log := writeProbeMarker :: w.log }, .int (len : Int))
    else if decide (name = "close" ∧ args = [.int (fd : Int)]) then
      some (w, .int 0)
    else if decide (name = "free" ∧ args = [.ptr buf 0]) then
      some (w, .undef)
    else
      match o w name args with
      | some (w', v) => some ({ w' with log := w.log }, v)
      | none => none

def PinnedWriteMappingReach (req : PinnedWriteRequest) : Prop :=
  ∃ (stEnd : WState) (vEnd : Val),
    runUnit req.ctx
      (writeProbeOracle req.o req.inputFd req.buf req.off req.len)
      "idmapping" "write_mapping" req.fuel req.stVerify
      [.int (req.inputFd : Int), .int (req.parsed.length : Int),
       req.mapsPtr, req.mapFile, .int (req.uid : Int)] = .ok (stEnd, vEnd) ∧
    stEnd.world.log = writeProbeMarker :: req.stVerify.world.log ∧
    req.callState = stEnd

def PinnedWriteMappingNoCall (ctx : ExecCtx) (o : ExternOracle) (fuel : Nat)
    (stVerify : WState) (fd : Nat) (buf : Block) (off : Offset) (len : Nat)
    (args : List Val) : Prop :=
  match runUnit ctx (writeProbeOracle o fd buf off len)
      "idmapping" "write_mapping" fuel stVerify args with
  | .ok (stEnd, _) => stEnd.world.log = stVerify.world.log
  | .error _ => True

def CallerPasswdBound (req : PinnedWriteRequest) (uid : Nat) : Prop :=
  ∃ (b : Block) (o : Offset),
    req.pw = .ptr b o ∧
    loadScalar req.stMap.obj { block := b, off := o + 16 } .u32 =
      .ok (.int (uid : Int))

def CallerBound (req : PinnedWriteRequest) (v : Verifier) : Prop :=
  req.uid = v.snap.uid ∧ CallerPasswdBound req v.snap.uid

def PinnedAllocationExitNoWrite (req : PinnedWriteRequest) : Prop :=
  PinnedWriteMappingNoCall req.ctx req.o req.fuel req.stVerify req.inputFd
      req.buf req.off req.len
      [.int (req.inputFd : Int), .int (req.parsed.length : Int),
       req.mapsPtr, req.mapFile, .int (req.uid : Int)] ∧
    ¬ PinnedWriteMappingReach req
```

`writeProbeOracle` intercepts only the exact target call `[.int fd, .ptr buf
off, .int len]` on name `"write"`, appends `writeProbeMarker` to the incoming
log and returns `len`; the tail `close` of the target fd and `free` of the
target buf are stubbed as no-op successes so the buffer and descriptor remain
live at the run endpoint; every other call delegates to `o` while preserving
the incoming log and discarding `o`'s log changes, so only the target call can
introduce a marker. `PinnedWriteMappingReach` additionally binds the probe
run's endpoint `stEnd` to `req.callState`. `PinnedWriteMappingNoCall` records
that a probe run leaves the log unchanged, or faults; `PinnedAllocationExitNoWrite`
conjoins that absence with `¬ PinnedWriteMappingReach req`. The success override
is probe-only: it establishes operational reachability of the target call, not
the real `write` result, and the real boundary still admits both `writePost`
branches.

The concrete fixture inputs are `witnessGrantInputs` (`1000,100000,1`),
`witnessBridgeParsedRow` (`⟨witnessRowUpper, witnessRowLower, witnessRowCount⟩`)
and `refusalInputs` (`[⟨0,1000,2⟩]`).

## 12. Exact theorem statements

The additive bridge corollaries in `Sealean/Newuidmap/Bridge/Write.lean`
preserve every existing S4 declaration and add:

```lean
theorem requestBytes_decode (rs : List ParsedRow) :
    decode (requestBytes rs) = some (RowsToC rs)

theorem writeRequest_request_full {v : Verifier} {is : List RowInputs}
    {rows : List ParsedRow} {m₀ m : Mem} {buf : Block} {fd : Nat}
    (h : newuidmapWrite v is m₀ = .request rows buf m) :
    writeMapping m₀ rows = some (buf, m) ∧
      BytesAt m buf 0 (requestBytes rows) ∧
      Mem.InitializedRange m buf 0 (requestBytes rows).length ∧
      decode (requestBytes rows) = some (RowsToC rows) ∧
      (∀ c ∈ RowsToC rows, Authorized v.rows v.snap (MapRange.ofC c)) ∧
      (∀ res : Int, res = 0 ∨ res = -1 →
        (writeFullKernel buf 0 (requestBytes rows).length res).pre
            [.int (fd : Int), .ptr buf 0,
             .int ((requestBytes rows).length : Int)] m = true ∧
        (writeFullKernel buf 0 (requestBytes rows).length res).post
            [.int (fd : Int), .ptr buf 0,
             .int ((requestBytes rows).length : Int)] m (.int res) m)

theorem writeRequest_rejected_no_request {v : Verifier} {is : List RowInputs}
    {m : Mem} (h : verifyInputs v is = none) :
    newuidmapWrite v is m = .rejected ∧
      ¬ WriteResult.IsRequest (newuidmapWrite v is m)

theorem writeRequest_allocFailure_no_request {v : Verifier} {is : List RowInputs}
    {rows : List ParsedRow} (hv : verifyInputs v is = some rows)
    (hb : RowsBounded (RowsToC rows)) {m : Mem} (hm : Mem.nextFresh m = false) :
    newuidmapWrite v is m = .allocFailure ∧
      XmallocExit [.int ((bufSize (RowsToC rows).length : Int))] m ∧
      ¬ WriteResult.IsRequest (newuidmapWrite v is m)
```

The shared-relation and carrier lemmas in `WriteRequest.lean`:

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

theorem writeCall_boundary_observes {o : ExternOracle} {st : WState}
    {fd : Nat} {buf : Block} {off : Offset} {len : Nat}
    {st' : WState} {v : Val} {ps : List LibParam} {ret : STy}
    {vs' : List Val} {e0 : Option Sealean.Extern.Errno}
    {rrow : Sealean.Extern.SymbolSpec}
    (hrow : Sealean.C.Source.rowOf? "write" = some rrow)
    (hsig : Sealean.C.Source.libSig "write" = some (ps, ret))
    (hadapt : Sealean.C.Source.Admission.adaptLibVals
      [.int (fd : Int), .ptr buf off, .int (len : Int)] ps = .ok vs')
    (he0 : Sealean.C.Source.Admission.readErrno st.obj.mem = .ok e0)
    (hcontract : WriteOracleContract o)
    (h : Sealean.C.Source.Admission.externStep o st "write"
      [.int (fd : Int), .ptr buf off, .int (len : Int)] = .ok (st', v)) :
    ∃ w' : Sealean.Extern.World,
      o { st.world with mem := st.obj.mem, errno := e0 } "write"
          (Sealean.C.Source.adaptArgs "write" vs') = some (w', v) ∧
        Sealean.Extern.writePost
          { st.world with mem := st.obj.mem, errno := e0 }
          (Sealean.C.Source.adaptArgs "write" vs') w' v ∧
        st'.world = { w' with mem := st'.obj.mem } ∧
        Sealean.C.Source.Admission.readErrno st'.obj.mem = .ok w'.errno

theorem cVerifyRangesWith_true_iff (ans : BackendAnswers) (uid : Nat)
    (rs : List CMapRange) :
    cVerifyRangesWith ans uid rs = true ↔
      ∀ r ∈ rs, cVerifyRangeWith ans uid r = true
```

The stronger probe enriches `PinnedWriteRequestRealizes` with the
`CallerBound req v` and `PinnedWriteMappingReach req` conjuncts (the full
definition is in §13), binds `PinnedWriteMappingReach`'s endpoint `stEnd` to
`req.callState`, and adds the refusal-exclusion and probe-absence theorems
below; the boundary statement itself is unchanged.

The main pinned request theorem observes the reached `write(2)` call boundary
before the write result, carries the target-handle relation and request bytes,
allows both `writePost` outcomes, and derives the initialized prefix:

```lean
theorem pinned_write_request_boundary
    {req : PinnedWriteRequest} {v : Verifier} {ans : BackendAnswers}
    (hreal : PinnedWriteRequestRealizes req v ans)
    (hwc : WriteOracleContract req.o) :
    ∃ (st' : WState) (v' : Val) (e0 : Option Sealean.Extern.Errno)
      (w' : Sealean.Extern.World),
      Sealean.C.Source.Admission.readErrno req.callState.obj.mem = .ok e0 ∧
      Sealean.C.Source.Admission.externStep req.o req.callState "write"
        [.int (req.inputFd : Int), .ptr req.buf req.off,
          .int (req.len : Int)] = .ok (st', v') ∧
      req.o { req.callState.world with mem := req.callState.obj.mem, errno := e0 }
        "write" [.int (req.inputFd : Int), .ptr req.buf req.off,
          .int (req.len : Int)] = some (w', v') ∧
      Sealean.Extern.writePost
        { req.callState.world with mem := req.callState.obj.mem, errno := e0 }
        [.int (req.inputFd : Int), .ptr req.buf req.off,
          .int (req.len : Int)] w' v' ∧
      ((∃ bytes : List UInt8, bytes.length = req.len ∧
          Sealean.Extern.memBytesEq req.callState.obj.mem req.buf req.off bytes ∧
          v' = .int (bytes.length : Int)) ∨
        (v' = .int (-1) ∧ w'.errno = some Sealean.Extern.Errno.eio)) ∧
      st'.world = { w' with mem := st'.obj.mem } ∧
      Sealean.C.Source.Admission.readErrno st'.obj.mem = .ok w'.errno ∧
      req.len = (requestBytes req.parsed).length ∧
      MapFileTargetBound req.callState req.inputFd req.mapFile req.mapFilePath ∧
      Sealean.Extern.memBytesEq req.callState.obj.mem req.buf req.off
        (requestBytes req.parsed) ∧
      Sealean.Newuidmap.Bridge.execBytesAt req.callState req.buf req.off req.len =
        requestBytes req.parsed ∧
      OutputInitializedPrefix req.callState.obj.mem req.buf req.off req.len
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
    (hreal : PinnedWriteRequestRealizes req v ans)
    {blk : Alloc}
    (hblk : req.callState.obj.mem.blocks req.buf = some blk)
    (hfit : req.off + req.len ≤ blk.size) :
    OutputInitializedPrefix req.callState.obj.mem req.buf req.off req.len ∧
      Mem.InitializedRange req.callState.obj.mem req.buf req.off req.len ∧
      Sealean.Newuidmap.Bridge.bytesAt req.callState.obj.mem req.buf req.off req.len =
        requestBytes req.parsed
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
       req.mapsPtr, req.mapFile, .int (req.uid : Int)])
    (hmarker : writeProbeMarker ≠ []) : ¬ PinnedWriteMappingReach req

theorem pinned_allocation_exit_no_write {req : PinnedWriteRequest}
    (hnc : PinnedWriteMappingNoCall req.ctx req.o req.fuel req.stVerify
      req.inputFd req.buf req.off req.len
      [.int (req.inputFd : Int), .int (req.parsed.length : Int),
       req.mapsPtr, req.mapFile, .int (req.uid : Int)])
    (hmarker : writeProbeMarker ≠ []) : PinnedAllocationExitNoWrite req

theorem pinned_refusal_forecloses_write
    {req : PinnedWriteRequest} {v : Verifier} {ans : BackendAnswers}
    (hrej : cVerifyRangesWith ans v.snap.uid (RowsToC req.parsed) = false)
    (hnc : PinnedWriteMappingNoCall req.ctx req.o req.fuel req.stVerify
      req.inputFd req.buf req.off req.len
      [.int (req.inputFd : Int), .int (req.parsed.length : Int),
       req.mapsPtr, req.mapFile, .int (req.uid : Int)])
    (hmarker : writeProbeMarker ≠ []) :
    ¬ PinnedWriteRequestRealizes req v ans ∧ ¬ PinnedWriteMappingReach req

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

Fault freedom, the pinned witness fuel bound, and the three nonvacuity
witnesses:

```lean
theorem pinned_request_fault_free (req : PinnedWriteRequest) :
    (∃ st' v', runUnit req.ctx req.o "idmapping" "get_map_ranges" req.fuel
        req.st0 req.args0 = .ok (st', v')) ∧
    (∃ st' v', runUnit req.ctx req.o "newuidmap" "verify_ranges" req.fuel
        req.stMap [req.pw, .int (req.parsed.length : Int), req.mapsPtr] =
          .ok (st', v')) ∧
    (∃ st' v', Sealean.C.Source.Admission.externStep req.o req.callState "write"
        [.int (req.inputFd : Int), .ptr req.buf req.off, .int (req.len : Int)] =
          .ok (st', v'))

theorem witness_fuel_bound :
    witnessFuel = 1024 ∧
      ∃ st' : WState,
        runProgram witnessCtx witnessOracle "d2Witness" witnessFuel witnessState
          witnessEntryArgs = .ok (st', .int 0) ∧
        st'.world.files witnessMapPathBytes = witnessRowBytes

theorem pinned_write_request_witness :
    ∃ (req : PinnedWriteRequest) (v : Verifier) (ans : BackendAnswers),
      req.ctx = witnessCtx ∧ req.o = witnessOracle ∧ req.st0 = witnessState ∧
      req.args0 = [.int 1, .int 3, .ptr witnessArgvBlock 0] ∧
      req.ranges = 1 ∧ req.argc = 3 ∧ req.argvBlk = witnessArgvBlock ∧
      req.is = [witnessGrantInputs] ∧
      req.parsed = [witnessBridgeParsedRow] ∧
      req.inputFd = 0 ∧ req.mapFile = .ptr witnessMapPathBlock 0 ∧
      req.mapFilePath = witnessMapPathBytes ∧
      req.len = (requestBytes [witnessBridgeParsedRow]).length ∧
      PinnedWriteRequestRealizes req v ans ∧
      WriteOracleContract witnessOracle ∧
      WitnessOracleContract witnessOracle ∧
      FormatterOracleContract witnessBridgeRow witnessOracle ∧
      MapFileTargetBound req.callState 0 (.ptr witnessMapPathBlock 0)
        witnessMapPathBytes ∧
      decode (requestBytes [witnessBridgeParsedRow]) = some [witnessBridgeRow] ∧
      (∀ c ∈ RowsToC [witnessBridgeParsedRow],
        Authorized v.rows v.snap (MapRange.ofC c))

theorem pinned_selfmap_witness :
    (∃ st' : WState,
      runUnit witnessCtx witnessOracle "newuidmap" "verify_range" witnessFuel
        witnessState [.ptr witnessPwBlock 0, .ptr witnessSelfmapRangeBlock 0] =
          .ok (st', .int 1)) ∧
    (∃ (buf : Block) (m' : Mem),
      newuidmapWrite pilotTwoRow [selfMapInputs] Mem.empty =
          .request [⟨1000, 1000, 1⟩] buf m' ∧
      BytesAt m' buf 0 (requestBytes [⟨1000, 1000, 1⟩]) ∧
      Mem.InitializedRange m' buf 0 (requestBytes [⟨1000, 1000, 1⟩]).length ∧
      decode (requestBytes [⟨1000, 1000, 1⟩]) = some [⟨1000, 1000, 1⟩] ∧
      Authorized pilotTwoRow.rows pilotTwoRow.snap (MapRange.ofC ⟨1000, 1000, 1⟩))

theorem pinned_refusal_witness :
    (∃ st' : WState,
      runUnit witnessCtx witnessOracle "newuidmap" "verify_range" witnessFuel
        witnessState [.ptr witnessPwBlock 0, .ptr witnessRefusalRangeBlock 0] =
          .ok (st', .int 0)) ∧
    parseRows refusalInputs = some [⟨0, 1000, 2⟩] ∧
    verifyInputs pilotTwoRow refusalInputs = none ∧
    (∀ m : Mem,
      newuidmapWrite pilotTwoRow refusalInputs m = .rejected ∧
        ¬ WriteResult.IsRequest (newuidmapWrite pilotTwoRow refusalInputs m)) ∧
    (∀ (m : Mem) (steps : List WriteStep),
      cPilotFlow pilotTwoRow 1 3 refusalInputs true m steps = .noRequest)
```

The genuine-grant witness's call state is the probed `write_mapping` endpoint:
the stage run from `stVerify` under
`writeProbeOracle witnessOracle 0 witnessCallBuf 0 14` returns `stEnd`, sets
`req.callState = stEnd`, and mounts the request bytes in block 58 at offset 0
with length 14 while retaining block 58 and descriptor 0 to the endpoint; the
oracle's `close`/`free` no-op stubs keep that buffer and descriptor live, and
`stEnd.world.log = writeProbeMarker :: stVerify.world.log`. There is no
separate call state. That is the concrete witness for
`PinnedWriteMappingReach`, while `CallerBound` pins the passwd `pw_uid` field
at offset 16 to the snapshot uid.

## 13. Trust boundary and consumed contracts

The one exact trusted premise is `PinnedWriteRequestRealizes`:

```lean
def PinnedWriteRequestRealizes (req : PinnedWriteRequest)
    (v : Verifier) (ans : BackendAnswers) : Prop :=
  BackendAgrees v ans ∧
    cVerifyRangesWith ans v.snap.uid (RowsToC req.parsed) = true ∧
    CallerBound req v ∧
    PinnedWriteMappingReach req ∧
    req.inputFd < 2 ^ 64 ∧
    req.len < 2 ^ 64 ∧
    req.len = (requestBytes req.parsed).length ∧
    Sealean.Extern.memBytesEq req.callState.obj.mem req.buf req.off
      (requestBytes req.parsed) ∧
    MapFileTargetBound req.callState req.inputFd req.mapFile req.mapFilePath
```

It carries the pinned verifier's acceptance of the shared parsed rows under
`BackendAgrees`; the runtime-caller binding `CallerBound`, which ties
`req.uid` and the passwd record's `pw_uid` field loaded as `u32` at offset 16
to `v.snap.uid`; the operational serializer-reach premise
`PinnedWriteMappingReach`, which runs the pinned `write_mapping` unit from
`req.stVerify` under `writeProbeOracle`; the descriptor and length bounds
needed for the `write` row's `size` argument adaptation; the request-byte
length and memory relation; and the target-handle relation between the input
descriptor and the map-file path. `writeProbeOracle` overrides only the exact
target `write` call with a success returning `len` and appends
`writeProbeMarker` to the log, stubs the tail `close`/`free` as no-op
successes, and `PinnedWriteMappingReach` requires the probe run's endpoint to
equal `req.callState`; it establishes operational reach of that call, while
the real `writePost` branches at the boundary still both remain covered, and
`write_mapping` completion is not required. It
does not state `decode`, policy authorization or prefix initialization; those
are derived from `decode_encode`, `cVerifyRangeWith_accept_authorized`, the
policy definitions and `memBytesEq` / `initializedRange_of_cells`. It also omits
`write_mapping` completion and final-file equality, so a write error returned
after the boundary remains covered by `writePost`'s failure branch.

`PinnedWriteMappingNoCall` names the probe-absence condition: the
`write_mapping` probe run from `stVerify` leaves the log unchanged, or faults.
`PinnedAllocationExitNoWrite` conjoins that absence with
`¬ PinnedWriteMappingReach req`, and `pinned_allocation_exit_no_write` derives
it from `PinnedWriteMappingNoCall` using `writeProbeMarker ≠ []`;
`pinned_no_call_no_reach` derives `¬ PinnedWriteMappingReach req` from the same
absence. C17's model/transcription allocation corollary does not derive this
absence from the model heap's `Mem.nextFresh = false`, so mapping the model and
D3b allocation failure to `PinnedWriteMappingNoCall` remains the named trusted
pinned-flow guard, stated explicitly rather than obtained from that model heap
flag. Refusal forecloses the write path through
`pinned_refusal_forecloses_write`, which combines
`pinned_refusal_no_realized_request` with `pinned_no_call_no_reach` to conclude
`¬ PinnedWriteRequestRealizes req v ans ∧ ¬ PinnedWriteMappingReach req`.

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
`[off, off + len)` is a concrete byte. `pinned_write_request_initialized_prefix`
derives it from the boundary memory relation `memBytesEq`, together with
`Mem.InitializedRange` and exact `bytesAt` readback of `requestBytes req.parsed`
under a live block and extent. The same relation appears inside
`pinned_write_request_boundary`.

The request conclusion is stated at the reached `write(2)` call boundary before
the write result. Both `writePost` outcomes are allowed: a full write returning
the written count, or `-1` with `EIO`. The premise deliberately omits
`write_mapping` completion and final-file equality, so a later `-1` or exit
after the boundary is outside the request conclusion while `writePost`'s
failure branch still holds at the boundary. The initialized prefix and decode
do not depend on the write result. `PinnedWriteMappingReach` witnesses
operational reach of the exact target call under `writeProbeOracle`'s
probe-only success override and binds the probe endpoint `stEnd` to
`req.callState`, while the boundary theorem still covers both real `writePost`
branches. `PinnedWriteMappingNoCall` names the log-preserving probe absence,
`pinned_no_call_no_reach` derives `¬ PinnedWriteMappingReach` from it,
`pinned_allocation_exit_no_write` derives `PinnedAllocationExitNoWrite`, and
`pinned_refusal_forecloses_write` combines refusal with probe absence to
foreclose both realization and reach.

Termination and fault freedom are stated separately from the trusted premise:
`runUnit` and `runProgram` are total structural recursions on fuel, so no
divergence is possible and a too-small fuel yields `.error` rather than a
request. `pinned_request_fault_free` records the `.ok` equations for the
conversion and verifier prefix stages and the reached call boundary; the
request record does not require `write_mapping` completion. `witness_fuel_bound`
fixes the concrete pinned witness fuel (`1024`) and the final file bytes of the
pinned run. The witness call state is the probed `write_mapping` endpoint
`stEnd`, which mounts the 14 request bytes at block 58 offset 0 and retains
block 58 and descriptor 0; the probe run from `stVerify` returns `.ok` with
`stEnd.world.log = writeProbeMarker :: stVerify.world.log`, while the real call
boundary uses the unprobed `witnessOracle` at `stEnd`.

The three nonvacuity witnesses are `pinned_write_request_witness` (genuine
grant row `1000,100000,1` with the probe endpoint `stEnd` as call state at
block 58 offset 0 with length 14, fd 0 on `uid_map`, map-file path block,
`WriteOracleContract`, `WitnessOracleContract`, `FormatterOracleContract`,
`CallerBound`, `PinnedWriteMappingReach` from the probe run, decode and
`Authorized`), `pinned_selfmap_witness` (pinned singleton self-map branch plus
the model request, prefix, decode and authorization) and
`pinned_refusal_witness` (pinned `verify_range` refusal plus model rejection
and transcription `.noRequest`). The refusal-exclusion and probe-absence
theorems `pinned_refusal_no_realized_request`,
`pinned_parse_refusal_no_realized_request`, `pinned_no_call_no_reach`,
`pinned_allocation_exit_no_write` and `pinned_refusal_forecloses_write` state
that verifier or parse refusal is incompatible with a realized pinned request,
that probe absence contradicts reach, that the allocation exit is no-write, and
that refusal forecloses the write path.

## 15. Harnesses and negative controls

The existing S4 harness `tests/newuidmap/bridge/write/run.sh` is preserved: its
18-name census, 9 guard rows, 3 gap rows, negative controls and page checks all
remain, with `source-digest.tsv` refreshed for the new `Write.lean` bytes and
D4 tokens added to `required-docs.txt`.

The new harness is `tests/newuidmap/bridge/writereq/run.sh`, with modes
`--axioms`, `--fixtures`, `--digest`, `--docs`, `--negative` and `--all`
(default all). It:

- builds `Sealean.Newuidmap.Bridge.WriteRequest` (and its imported
  `Sealean.Newuidmap.Bridge.Write`), scans `WriteRequest.lean` and `Write.lean`
  for `sorry`, `sorryAx`, `native_decide` and new `axiom`, and checks the
  declaration census;
- elaborates `Check.lean` and requires exactly one `#print axioms` report for
  each of the 47 census names within `{propext, Classical.choice, Quot.sound}`
  with no `sorryAx`, and compares the page table with the reports;
- elaborates `Fixtures.lean` and enforces its 14 `#guard` rows, including the
  marker/probe-oracle guard checking `writeProbeMarker` bytes, exact-target
  marker append, non-target delegation and log preservation;
- checks `source-digest.tsv` over `Write.lean`, `WriteRequest.lean`,
  `Check.lean`, `Fixtures.lean` and `run.sh`;
- checks the page's required tokens and its `writereq` census and guard counts;
- runs positive-control-guarded negative controls: a duplicated census report,
  a falsified guard (both the witness-fuel and probe-guard mutations), a stale
  page token and stale census/guard counts, a mutated source digest, injected
  forbidden tokens (`sorry`, `sorryAx`, `native_decide`, `axiom`) and a
  failing `lake env lean` stub.

The observed remote gate output on the copied worker bytes is recorded in the
D4 receipt section below.

## 16. Axiom census for the 47 pinned write-request declarations

The following table is the kernel assumption report produced by
`lake env lean tests/newuidmap/bridge/writereq/Check.lean` on the worker. The
harness compares every row with the report it parses, so a row that overstates
its set fails the gate; no row contains `sorryAx`.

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
| `MapFileTargetBound` | `propext` |
| `EntryShape` | none |
| `PinnedWriteRequest` | `propext`, `Classical.choice`, `Quot.sound` |
| `PinnedWriteRequestRealizes` | `propext`, `Classical.choice`, `Quot.sound` |
| `writeProbeMarker` | none |
| `writeProbeOracle` | none |
| `PinnedWriteMappingReach` | `propext`, `Classical.choice`, `Quot.sound` |
| `PinnedWriteMappingNoCall` | `propext`, `Classical.choice`, `Quot.sound` |
| `CallerPasswdBound` | `propext`, `Classical.choice`, `Quot.sound` |
| `CallerBound` | `propext`, `Classical.choice`, `Quot.sound` |
| `PinnedAllocationExitNoWrite` | `propext`, `Classical.choice`, `Quot.sound` |
| `witnessGrantInputs` | `propext`, `Classical.choice`, `Quot.sound` |
| `witnessBridgeParsedRow` | none |
| `refusalInputs` | none |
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
| `pinned_allocation_exit_no_write` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_refusal_forecloses_write` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_parse_refusal_no_request` | `propext`, `Quot.sound` |
| `pinned_parse_refusal_no_boundary` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_parse_refusal_no_realized_request` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_allocation_failure_no_request` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_row_allocation_refusal_no_request` | `propext` |
| `pinned_request_fault_free` | `propext`, `Classical.choice`, `Quot.sound` |
| `witness_fuel_bound` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_write_request_witness` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_selfmap_witness` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_refusal_witness` | `propext`, `Classical.choice`, `Quot.sound` |

## 17. D4 module digests and receipts

The S4 receipt in §9 binds the pre-D4 `Write.lean` bytes (`1946c1b5...`); D4
changes that module additively, so the D4 module digest below is the new byte
identity. Both D4 receipts come from one fresh whole-module build of the
delivered bytes; the `Write.lean` receipt carries 22 assumption rows and the
`WriteRequest.lean` receipt carries 43 assumption rows, together covering the
47-declaration harness census.

| module | source sha256 | receipt | trace sha256 | build log sha256 |
| --- | --- | --- | --- | --- |
| `Write.lean` | `9929d64d21c3c3cb27e7c7319f485f91a451788e962e11b889db86464e6d3de2` | `evidence-d4/d4-evidence-write/proof-receipt.json` (`532fe11bf30d470d15206313b78ee548a704c939005b298b7f993dfc8ca9f088`) | `948d89680c6b1b116be3ca4509c765cd08e69f2cbcb8df45d3868a0ca3f2a096` | `9441c56fda890146685632efd64d096b632102faeec62977b6d6101d5eb1f284` |
| `WriteRequest.lean` | `aef26821f905b7a88b9951f199ac63caeff752ae50261f280c2f8e3f90ea8949` | `evidence-d4/d4-evidence-writereq/proof-receipt.json` (`213ad5476d9459176c82f3ec7647c5565c451d85e80a79fee4cabeef46d3fcc5`) | `4bc7a9167160ac7eccb28850945635ca9a3caa8aaf22ef349a5813341872d871` | `9441c56fda890146685632efd64d096b632102faeec62977b6d6101d5eb1f284` |

Target `Sealean`; toolchain `leanprover/lean4:v4.35.0`; allowance
`[propext, Classical.choice, Quot.sound]`. Both receipts record a fresh
whole-module build `Build completed successfully (95 jobs).`, and
`omp-proof axioms` exited 0 with zero excess on every theorem row and no
`sorryAx`.

Observed remote harness runs on the worker bytes under Lean 4.35.0:

- `bash tests/newuidmap/bridge/write/run.sh --all`: exit 0, `36 passed, 0 failed`
  (the 18-name census, 9 guard rows, 3 gap rows and all controls remain green).
- `bash tests/newuidmap/bridge/writereq/run.sh --all`: exit 0,
  `70 passed, 0 failed` (47 reports, 14 guard rows, digest, page checks and all
  negative controls with their positive controls, including the probe-guard
  mutation).
- `lake env lean tests/newuidmap/bridge/writereq/Check.lean`: exit 0, one
  `#print axioms` report for each of the 47 declarations in the §16 table, no
  `sorryAx`.

Full remote gates on the delivered module and harness bytes: `lake build`
reported `Build completed successfully (126 jobs).`; `tests/checks/axioms.sh`
exited 0; write harness `36 passed, 0 failed`; writereq harness
`70 passed, 0 failed` (47 reports, 14 guard rows); conversion and serialization
gates exited 0; authorization gate reported 47 reports, 13 unmutated body rows
and passed negative and docs modes; environment and backend gates exited 0;
pilot `--all` exited 0; pinned gate `37 passed, 0 failed`; pinned witness gate
`10 passed, 0 failed`; coverage ladder, docs, axioms and negative gates exited
0; and `tools/check_parser_source.sh --gate` printed `source gate OK`.
