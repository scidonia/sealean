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
