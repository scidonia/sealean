# newuidmap C-semantics bridge: defined failure paths and `write_full` failure reachability

This page records the failure-path formalization over the pinned `newuidmap`
closure: the signed-comparison conversion fix, the named error-report and
exit-boundary extern contracts, the exit-boundary executor propagation, the
concrete pinned witnesses for refusal, row-allocation failure,
malformed-input refusal and buffer-allocation exit, the single-answer
`write_full` `-1`/`EIO` failure-arm witness, termination/definedness facts,
harness checks and the active 115-declaration census. The write-request
background is [newuidmap-semantics-write.md](newuidmap-semantics-write.md);
the reference semantics are
[newuidmap-semantics.md](newuidmap-semantics.md).

## 1. Scope and status

- **Delivered.** The source-aware integer conversion `CTy.convertFrom` and the
  comparison conversion in `applyBin` (`Sealean/C/Source/Admission/Eval.lean`),
  with the regressions `convertFrom_i32_i64_neg_one` and
  `applyBin_eq_i64_i32_neg_one`; the named exit-boundary primitives and
  executor propagation (`Sealean/C/Source/Admission/Exec.lean`); the named
  error-report and exit contracts, failure-path oracles, concrete failure
  witness states and the pinned witnesses (`Sealean/Newuidmap/Bridge/WriteRequest.lean`);
  the failure-path harness under `tests/newuidmap/bridge/writereq`; and the
  documentation cross-reference in
  [newuidmap-semantics-write.md](newuidmap-semantics-write.md).
- **Not claimed.** No all-input totality/fault-freedom theorem for the pinned
  bodies is stated here (the concrete witnesses are the result; the
  follow-up roadmap item covers all-input totality); no compiler, binary, ABI,
  linker, machine-code or source `Program` correspondence; no kernel application;
  no live NSS or live-store behavior.
- **Owned paths.** `Sealean/C/Source/Admission/Eval.lean`,
  `Sealean/C/Source/Admission/Exec.lean`,
  `Sealean/Newuidmap/Bridge/WriteRequest.lean`,
  `Sealean/Newuidmap/Bridge/Write.lean` (unchanged),
  `tests/newuidmap/bridge/writereq`, `tests/newuidmap/bridge/write`,
  `docs/planning/newuidmap-semantics-write.md`, and this page.
  `Sealean/Newuidmap/Bridge/Pinned.lean` and
  `Sealean/C/Source/Admission/Pinned.lean` are unchanged.

## 2. Measured defects and diagnosis

1. **Signed conversion comparison.** In the pinned `write_full` body the
   `write` result `w : i64` is compared with the i32 literal `-1` by `applyBin`
   at `commonArith i64 i32 = i64`. The i32 literal is
   `Val.normalize 32 (-1) = 4294967295`; converting it with source-blind
   `CTy.convert .i64` left `4294967295` instead of the canonical i64 `-1`
   (`18446744073709551615`), so the `w == -1` comparison was false and the
   pinned failure arm was unreachable.
2. **Missing diagnostic and exit oracle answers.** The existing witness oracle
   has no answer for `fprintf`, `vfprintf` or `exit`: the refusal path's
   `fprintf`/`exit(1)`, the row-allocation failure's `fprintf`, and
   `exit_if_null_`'s `fprintf`/`exit(13)` faulted `.undefinedValue` rather than
   being modeled. The frozen `exitCore.post` is `False` and
   `exitCore.effect.noReturn = true`, so `exit` must terminate at a named
   non-returning boundary rather than return a value.
3. **Errno numbering in the pinned failure test.** The pinned `write_full`
   body tests `*__errno_location() == 4`. In the semantics
   `Errno.eintr.number = 4` and `Errno.eio.number = 5`
   (`Sealean/Semantics/ExternWorld.lean:200-204`). The frozen `writePost`
   failure branch is `failedFrom w .eio w'`, so a faithful failure answer sets
   `EIO = 5`; the `== 4` test is false and the body takes `return -1`
   immediately. The `EINTR` retry branch is unreachable under a faithful
   `WriteOracleContract`.

## 3. Source-aware conversion and regressions (`Eval.lean`)

`CTy.convertFrom` interprets an integer under its source type (signed sources
sign-extend) before normalizing to the target type; non-integer targets reuse
the existing `convert`:

```lean
def convertFrom («from» to : CTy) (v : Val) : Except Fault Val :=
  match to.intWidth? with
  | some w =>
      match v with
      | .int x => .ok (.int (Val.normalize w («from».interpret x)))
      | .undef => .ok .undef
      | .ptr _ _ => .error .invalidCast
  | none => convert to v
```

The binder is escaped as `«from»` because `from` is a reserved Lean keyword;
call sites and theorem statements use `CTy.convertFrom .i32 .i64 ...`
unchanged. The comparison arm of `applyBin` uses
`CTy.convertFrom ta.decay cmpTy` and `CTy.convertFrom tb.decay cmpTy`; the
arithmetic and assignment conversions and `CTy.convert` are unchanged.

The regression statements are:

```lean
theorem convertFrom_i32_i64_neg_one :
    CTy.convertFrom .i32 .i64 (.int (Val.normalize 32 (-1))) =
      .ok (.int (Val.normalize 64 (-1)))

theorem applyBin_eq_i64_i32_neg_one (obj : ObjMem) :
    applyBin obj .eq .i32 .i64 .i32
      (.int (Val.normalize 64 (-1))) (.int (Val.normalize 32 (-1))) =
      .ok (.int 1)
```

`Val.signedValue 32 (Val.normalize 32 (-1)) = -1` and the i32 `-1`
promotion to i64 `-1` are also guarded in the fixtures.

## 4. Exit-boundary primitives and executor propagation (`Exec.lean`)

```lean
def exitBoundaryBlock : Block := 2 ^ 24

def exitBoundaryVal (code : Nat) : Val := .ptr exitBoundaryBlock code

def isExitBoundaryVal : Val → Option Nat
  | .ptr b o => if b = exitBoundaryBlock then some o else none
  | _ => none

def ExitBoundaryResult (v : Val) : Prop :=
  ∃ code : Nat, v = exitBoundaryVal code

theorem isExitBoundaryVal_eq_some_iff {v : Val} {code : Nat} :
    isExitBoundaryVal v = some code ↔ v = exitBoundaryVal code
```

`exitBoundaryBlock = 2 ^ 24` is distinct from the reserved executor blocks
`2 ^ 20` (`errnoBlock`) and `2 ^ 21`–`2 ^ 23` (function/library blocks).
`externCall` checks `isExitBoundaryVal` on an extern answer and aborts the
evaluation with a `.ret (some v)` flow carrying the sentinel before converting
the return value. `runFunctionWith` pops the callee frame and propagates a
`.ret (some v)` sentinel flow across function boundaries instead of treating
it as a normal return; `runDef` accepts a top-level sentinel flow as
`.ok (st', v)` and still returns `.fellOffEnd` for any other non-normal flow.
Consequently the whole program stops at the `exit` call, later instructions
and callers do not execute, and the top-level `runUnit`/`runProgram` result is
`.ok (st', exitBoundaryVal code)`. Existing oracles that never return a
sentinel retain their existing behavior; the non-owned `Refinement.lean` and
`Serialization.lean` proofs remain green without edits.

## 5. Named error-report and exit contracts (`WriteRequest.lean`)

`formatBlockLive` checks that a format pointer lies inside a live block with
an in-extent offset. `ErrorReportPost` and `ErrorReportOracleContract` model
diagnostic output: the call has the C argument shape, its format pointer lies
inside a live block with an in-extent offset, it returns `-1` or a non-negative
count, and the modeled world is unchanged (stderr output is outside the
modeled heap and file map). `ExitBoundaryPost` and
`ExitBoundaryOracleContract` require every answered `exit` call to have the
single argument `.int code`, return `exitBoundaryVal code` and leave the world
unchanged.

`failurePathOracle o` answers `fprintf`/`vfprintf` only for a live format
block (returning `.int (-1)` and preserving the world), answers `exit` for
`[.int code]` with `0 ≤ code` with `exitBoundaryVal code.toNat`, and returns
`none` for a malformed diagnostic/exit call; every other spelling delegates to
`o`. `failurePathOracle_contracts` proves both named contracts for every base
oracle.

`failurePathOracle` and the concrete instances are:

```lean
def refusalOracle : ExternOracle := failurePathOracle witnessOracle
def allocFailureOracle : ExternOracle :=
  failurePathOracle (writeAllocFailOracle witnessOracle)
def malformedOracle : ExternOracle :=
  failurePathOracle (malformedBaseOracle witnessOracle)
```

The single-answer write failure oracle is:

```lean
def witnessFailureBuf : Block := 512

def writeEioFailureOracle (base : ExternOracle) (fd : Nat) (buf : Block)
    (off : Offset) (len : Nat) : ExternOracle :=
  fun w name args =>
    if decide (name = "write" ∧
        args = [.int (fd : Int), .ptr buf off, .int (len : Int)]) then
      some ({ w with errno := some Sealean.Extern.Errno.eio }, .int (-1))
    else base w name args

def writeFullFailureOracle : ExternOracle :=
  writeEioFailureOracle witnessOracle 0 witnessFailureBuf 0
    (witnessRowBytes.length)

def WriteFailureFirstAnswer : Prop :=
  ∀ w : Sealean.Extern.World,
    writeFullFailureOracle w "write"
      [.int 0, .ptr witnessFailureBuf 0, .int (witnessRowBytes.length : Int)] =
      some ({ w with errno := some Sealean.Extern.Errno.eio }, .int (-1))
```

`malformedUpperBytes = [120]` names the malformed upper literal `"x"`.
`malformedInputs = [⟨['x'], ['1','0','0','0'], ['1']⟩]` is the malformed row.
`malformedBaseOracle o` answers `strtoumax`/`strtoimax` only for the exact
three-argument shape with base `0` and the malformed upper C string, returning
`0` and storing the unchanged end pointer through the base-0 no-digits branch;
it returns `none` for every other `strtoumax`/`strtoimax` argument (never
delegating those names to `witnessOracle`), and delegates all other names to
`o`. The `Base0OracleContract` discharge for `malformedOracle` is therefore
vacuous on unanswered base-0 calls, and the pinned malformed path calls only
the malformed upper expression.

Concrete failure states extend `witnessState` without changing
`mem.next = 32`, fixture blocks 1–19 or the success allocation sequence
(including `witnessCallBuf = 58`). `failureWitnessState` adds block
`witnessFailureBuf = 512` of size 14 holding `witnessRowBytes`, the pinned
diagnostic literal blocks 1000–1002 taken from the pinned units' interned
strings (newuidmap's refusal format, idmapping's row-allocation format and
idmapping's `%s` format), and keeps descriptor 0 on `witnessMapPathBytes` at
offset 0 with empty file bytes. `malformedWitnessState` additionally provides
blocks for the three malformed argv strings (`"x"`, `"1000"`, `"1"`) and the
pointer array block `malformedArgvBlock = 513`.

## 6. Concrete witnesses, termination and definedness

The existing success witness `witness_fuel_bound` / `pinned_write_request_witness`
is preserved over `witnessOracle` and `witnessState`; sentinel propagation is
inert for oracles that never return `exitBoundaryVal`.

- **Write `-1`/`EIO` failure arm (`pinned_write_full_failure_witness`).**
  `WriteOracleContract writeFullFailureOracle` and
  `WriteFailureFirstAnswer` hold. Running `write_full` on
  `failureWitnessState` with `[.int 0, .ptr witnessFailureBuf 0,
  .int (witnessRowBytes.length : Int)]` and `witnessFuel = 1024` returns
  `.ok (st', .int (-1))`; the value is `-1` through the signed i32 return-slot
  encode/reload (`Chunk.decode` uses `Val.signedValue`), `st'.world.files
  witnessMapPathBytes = []`, and `readErrno st'.obj.mem = .ok (some .eio)`.
  The signed comparison fix makes `w == -1` true; `*__errno_location() == 4`
  is false for `EIO = 5`, so `return -1` runs without a write and without a
  retry.
- **Refusal exit boundary (`pinned_refusal_exit_boundary_witness`).**
  `refusalOracle` satisfies both named oracle contracts; `verify_ranges` on
  `failureWitnessState` with `[.ptr witnessPwBlock 0, .int 1, .ptr
  witnessRefusalRangeBlock 0]` returns `.ok (st', exitBoundaryVal 1)`.
- **Row-allocation failure (`pinned_row_allocation_failure_witness`).**
  `allocFailureOracle` satisfies `ErrorReportOracleContract`; `get_map_ranges`
  on `failureWitnessState` with `[.int 1, .int 3, .ptr witnessArgvBlock 0]`
  returns `.ok (st', .ptr 0 0)`.
- **Malformed-input refusal
  (`pinned_malformed_input_refusal_witness`).** `parseRows malformedInputs =
  none`, `verifyInputs pilotTwoRow malformedInputs = none`, the model write is
  `.rejected` with no request, and `cPilotFlow pilotTwoRow 1 3 malformedInputs
  true m steps = .noRequest`. `malformedOracle` satisfies
  `ErrorReportOracleContract` and `Base0OracleContract`; `get_map_ranges` on
  `malformedWitnessState` with `[.int 1, .int 3, .ptr malformedArgvBlock 0]`
  returns `.ok (st', .ptr 0 0)`.
- **Buffer-allocation exit boundary
  (`pinned_buffer_allocation_exit_boundary_witness`).** `get_map_ranges` and
  `verify_ranges` succeed under `witnessOracle` on `failureWitnessState`, and
  `write_mapping` then runs under `allocFailureOracle`; the null buffer
  allocation calls `exit_if_null_`, whose `fprintf` is answered and whose
  `exit(13)` stops at `.ok (stExit, exitBoundaryVal 13)`, with no target
  `write` request on the trace.

`pinned_exercised_paths_defined` records `witnessFuel = 1024` and the explicit
`.ok` run equations for success, the `-1`/`EIO` write failure, refusal,
row-allocation failure, malformed-input refusal and buffer-allocation exit.
`runUnit` and `runProgram` are structural recursions on fuel, so termination is
immediate once the fuel equation holds; an `.ok` result excludes every `Fault`,
including `uninitializedRead`, `outOfBounds`, `invalidPointer`, `invalidCast`,
`fellOffEnd` and `undefinedValue`.

## 7. Trusted boundaries and follow-up residuals

- **Exit sentinel disjointness.** The sentinel uses reserved tag block
  `2 ^ 24`, distinct from the executor's reserved blocks `2 ^ 20` and
  `2 ^ 21`–`2 ^ 23`. The concrete witnesses keep fixture and allocated blocks
  below this tag. An all-state theorem for the follow-up item must state that
  the sentinel tag is not a live/reachable pointer value or use the named
  `ExitBoundaryResult` predicate; this is a recorded interface premise, not a
  weakening of the concrete witnesses.
- **Comparison-only conversion scope.** Only the `applyBin` comparison arm
  uses `CTy.convertFrom`; arithmetic and assignment conversions and
  `CTy.convert` are unchanged so unrelated observed behavior does not move.
- **No all-input theorem.** All-input totality and fault-freedom over the full
  pinned `get_map_ranges`, `verify_ranges` and `write_mapping` bodies remains
  for the follow-up item; this page claims the concrete witnessed paths.
- **Trusted interfaces.** The frozen extern inventory's contracts and errno
  numbers, the pinned typed units, the semantics' value/memory model, and the
  parser-layout dumps remain trusted as recorded in
  [newuidmap-semantics-write.md](newuidmap-semantics-write.md). The named error
  report and exit contracts are the accepted boundary for stderr diagnostics
  and process exit; no live process output or exit-code delivery is claimed.

## 8. Harness, checks and negative controls

`tests/newuidmap/bridge/writereq/run.sh` is the failure-path gate with modes
`--axioms`, `--fixtures`, `--digest`, `--docs`, `--negative` and `--all`
(default all). It:

- builds `Sealean.Newuidmap.Bridge.WriteRequest` (which builds the changed
  `Eval.lean` and `Exec.lean` dependencies), scans `WriteRequest.lean`,
  `Write.lean`, `Eval.lean` and `Exec.lean` for `sorry`, `sorryAx`,
  `native_decide` and `axiom`, and checks the 115-name census over those four
  modules;
- elaborates `Check.lean`, requiring exactly one `#print axioms` report for
  each of the 115 census declarations within `{propext, Classical.choice,
  Quot.sound}` with no `sorryAx`, and comparing the table below with the
  reports;
- elaborates `Fixtures.lean`, enforcing its 33 `#guard` rows: the 21 existing
  write-request rows plus 12 failure-path rows covering the conversion
  regression, signed interpretation, exit-boundary recognition, malformed
  input, failure-path oracles, the six concrete run outcomes, fuel/state
  facts and request-byte/block regression;
- checks `source-digest.tsv` over `Eval.lean`, `Exec.lean`, `Write.lean`,
  `WriteRequest.lean`, `Check.lean`, `Fixtures.lean` and `run.sh`;
- checks this page's required tokens and counts, and runs positive-control
  guarded negative controls for a duplicated census report, falsified
  witness-fuel/probe/new failure-path guards, a stale page token/census/guard
  count, a stale page axiom cell, a mutated source digest, injected forbidden
  tokens and a failing `lake env lean` stub.

`tests/newuidmap/bridge/write/run.sh --all` keeps its 18-name census, 9 guard
rows, 3 gap rows G1–G3 and negative controls; its required tokens include the
cross-reference token into this page, and its page records the signed-failure
resolution while retaining the D4 historical 81-declaration table.

The page's checked counts are:

writereq census rows: 115

writereq guard rows: 33

The active gate run on the synced worker tree observed `60 passed, 0 failed`
for `tests/newuidmap/bridge/writereq/run.sh --all` (115 axiom reports, 33
guard rows, digest, page tokens and counts, and all negative controls) and
`38 passed, 0 failed` for `tests/newuidmap/bridge/write/run.sh --all` (18
axiom reports, 9 guard rows, 3 gap rows, and all negative controls).


## 9. Kernel evidence and receipts

Fresh whole-module builds of the changed Lean modules were run under the worker's shared build lock after removing each module's
`.olean` and `.trace`; each module's trace was copied as
`module.olean.trace`, its build log as `build.log`, and a `#print axioms`
capture of the new/changed declarations as `assumptions.txt`:

| module | source sha256 | trace sha256 | build log sha256 | assumptions sha256 |
| --- | --- | --- | --- | --- |
| `Eval.lean` | `4655e8d55d22225fce6f1bcb2b6c2d97eabbd667f63577649d7e00fad55a132b` | `bff33e10df2827fe9130805638ac240f1c9a12141f71d1f356aca397908d06b5` | `c54d8391d9b4b553930014584b3f64aa317eb9aa0b5adae2ad776e8865b4b268` | `54dbb06cefa22a84fa265332910804a0023064a4201fbc3b8e5ca3443947b643` |
| `Exec.lean` | `8d950d4a595f42249f3c997e4bd81b77f0c8e6feffe1db1cc68e5f93ceb86630` | `24a8c7e50976322c6f11c136438654906535cd0423ce7fb75768615653411ee1` | `f7ffdf2c07983dfe48a73e4880e42fd64a52b59d3d2ab20d4e0f777554246d07` | `5e868cb5875743becabf23b5e588870c4a726870c4a60c1881973f027ab48db9` |
| `WriteRequest.lean` | `57fca9ef6f15d74a860c3bc6941bb58e52be72864e576ba964ac589237719fb8` | `3f4ec7cdaa34261a60c36e3651cc90171bd4416cdda91f9480bed5babda9623f` | `6a068913b5a08edf66a9110c2076d594c9baa45f47db1bea3c81bc16adc873d8` | `0ed9e911626e052e1ccad2be670acadf9b9bf1b3e00bdc4041a0b7a96e59ed81` |

Canonical receipts were produced on the worker by the worker-built
`omp-proof` against the worker Lean 4.35.0 toolchain identity
`leanprover/lean4:v4.35.0`, toolchain root
`/nix/store/bkkg0bxfw5xl46icjwkd1ap9d0f19rd3-lean4-4.35.0/lib/lean`. Each
`proof-receipt.json` binds the source digest, target, toolchain, import
closure, artifact and trace hashes, fresh compile provenance and assumption
report; each `axioms-report.json` is the per-theorem assumption census.

| module | receipt | receipt sha256 | axioms report sha256 | fresh build | assumption rows / theorems |
| --- | --- | --- | --- | --- | --- |
| `Eval.lean` | `evidence-t1/Eval/t1-evidence-Eval/proof-receipt.json` | `00d58cdc888ca2e03b67fb545f73e196a5ef1d9ab9c5f4a5af02b3634424fa2f` | `205b78f480096b086f9301d12a416b695e1f1f9c9e85fd564f64e8cd43b396b6` | 32 jobs, completed | 3 / 3 |
| `Exec.lean` | `evidence-t1/Exec/t1-evidence-Exec/proof-receipt.json` | `b89da8f9df100adcc42b6885ba23a837bb8706917a0ace2507f5929f6371d8d1` | `fe8b790fa97d4a34ab12eabf4b4b45680363e517d4ed325df5c5394ea6a8f359` | 33 jobs, completed | 5 / 5 |
| `WriteRequest.lean` | `evidence-t1/WriteRequest/t1-evidence-WriteRequest/proof-receipt.json` | `8e98ff784680a715294fe4efc5cbafd16945e2a5df48ce7764617a153b854dbc` | `76f0b2c3855b136d6e71056532fbbfbc45e0facfeaac3dbde91eccd7e201de2c` | 95 jobs, completed | 26 / 26 |

The receipt source digests equal the candidate bytes above, and the receipt
trace and build-log hashes match the table; `omp-proof axioms` reports zero
excess over the allowed axiom set `{propext, Classical.choice, Quot.sound}`
and no sorryAx for all three modules (3, 5 and 26 theorems respectively, with
no declaration reporting `sorryAx`; the report is no sorryAx).

The write-page D4 receipts in
[newuidmap-semantics-write.md](newuidmap-semantics-write.md) §17 remain the
historical 81-declaration records; this section records the active
failure-path module receipts.

The repository gates run on the synced worker tree are:

```sh
lake build
bash tests/checks/axioms.sh
bash tests/newuidmap/bridge/writereq/run.sh --all
bash tests/newuidmap/bridge/write/run.sh --all
```

## 10. Active census and axiom table

This table is the active 115-declaration census over the four source modules:
`Write.lean` and `WriteRequest.lean` (the 81 existing names plus 26 new
`WriteRequest.lean` failure-path declarations), `Eval.lean` (3 declarations)
and `Exec.lean` (5 declarations). It is the `#print axioms` report produced by
`tests/newuidmap/bridge/writereq/Check.lean`; every row is compared with the
report parsed by the harness, and no row contains `sorryAx`.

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
| `convertFrom` | `propext` |
| `convertFrom_i32_i64_neg_one` | `propext` |
| `applyBin_eq_i64_i32_neg_one` | `propext` |
| `exitBoundaryBlock` | none |
| `exitBoundaryVal` | none |
| `isExitBoundaryVal` | `propext` |
| `ExitBoundaryResult` | none |
| `isExitBoundaryVal_eq_some_iff` | `propext` |
| `formatBlockLive` | none |
| `ErrorReportPost` | none |
| `ErrorReportOracleContract` | none |
| `ExitBoundaryPost` | none |
| `ExitBoundaryOracleContract` | none |
| `failurePathOracle` | `propext` |
| `failurePathOracle_contracts` | `propext` |
| `witnessFailureBuf` | none |
| `writeEioFailureOracle` | none |
| `writeFullFailureOracle` | `propext`, `Classical.choice`, `Quot.sound` |
| `WriteFailureFirstAnswer` | `propext`, `Classical.choice`, `Quot.sound` |
| `refusalOracle` | `propext`, `Classical.choice`, `Quot.sound` |
| `allocFailureOracle` | `propext`, `Classical.choice`, `Quot.sound` |
| `malformedUpperBytes` | none |
| `malformedInputs` | none |
| `malformedBaseOracle` | `propext`, `Classical.choice`, `Quot.sound` |
| `malformedOracle` | `propext`, `Classical.choice`, `Quot.sound` |
| `failureWitnessState` | `propext` |
| `malformedWitnessState` | `propext` |
| `malformedArgvBlock` | none |
| `pinned_write_full_failure_witness` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_refusal_exit_boundary_witness` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_row_allocation_failure_witness` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_malformed_input_refusal_witness` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_buffer_allocation_exit_boundary_witness` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_exercised_paths_defined` | `propext`, `Classical.choice`, `Quot.sound` |
