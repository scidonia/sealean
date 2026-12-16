# The pilot flow (`newuidmap`'s `main` path)

## 1. Status and scope

This page is normative for the flow refinement of the `newuidmap` pilot: the
statement that the program's `main` path, from argv and the resolved caller
through the verifier and the serializer, refines `pilot_compose` at the model's
`write_full` `Step`.

The statements live in `Sealean/Newuidmap/RefinementPilot.lean` (605 lines,
namespace `Sealean.Newuidmap`, no `sorry`). It imports exactly
`Sealean.Newuidmap.Refinement` (`:22`), `Sealean.Newuidmap.Pilot` (`:23`) and
`Init.Omega` (`:24`); every definition and theorem of this page is in that one
module.

The boundary is the same one [newuidmap-pilot.md](newuidmap-pilot.md) §1 states
for the composition, one level down:

- **A Lean flow over the repository's definitions, not an execution of the
  pinned C.** `cPilotFlow` is a total Lean function over `Mem`, `Verifier`,
  `List RowInputs` and `List WriteStep`. Nothing here claims that
  `src/newuidmap.c` compiles to it, that an admitted `Program` reaches its
  states, or that the kernel applies a mapping.
- **The end point is the model's `write_full` `Step`.** The delivered statement's
  last conjunct is the semantics' call step of `write_full` with the request
  buffer, the request length and the caller's descriptor, at `res = 0`; the
  failure statement is the same boundary at `res = -1`.
- **The C side is R5's independent Lean transcription**, plus the flow-level
  transcriptions this module adds (`get_my_pwent`, `usage`, and `main`'s call
  order). Their correspondence to the admitted typed IR bodies is the
  trusted-transcription boundary of
  [newuidmap-refinement-units.md](newuidmap-refinement-units.md) §1 and §8, and of
  §10 of this page; it is a stated premise, checked structurally, and not proof
  evidence.
- **The model-level record is unchanged.** The definitions compared against are
  N9 (`Verify`), N10 (`Write`), N11 (`Pilot`), N6 (`Serialize`), N3 (`Alloc`) and
  the policy's `IdentitySnapshot`; see [../newuidmap.md](../newuidmap.md) §3.

The scope limits are §11, the exclusions §12.

## 2. The flow transcription

The flow's observable is `FlowOutcome` (`:200`):

```lean
inductive FlowOutcome where
  | noRequest
  | allocFailure
  | writeFailure (rows : List CMapRange) (bytes : List UInt8) (res : Int)
  | delivered (rows : List CMapRange) (bytes : List UInt8)
deriving DecidableEq, Repr
```

`.delivered` and `.writeFailure` carry the serializer's own product — the rows
and the bytes — so the flow states what it produced rather than only that it
succeeded; `.writeFailure` additionally carries the C result. `.noRequest` is
one constructor for every exit that produces no request (the model's observable
cannot distinguish them), and `.allocFailure` is the buffer allocation's
non-return.

`cPilotFlow` (`:210`) takes the *shifted* mapping arguments — `argc` is the C
call's `argc - 2` and `argv` is `argv + 2`, matching
`get_map_ranges(ranges, argc - 2, argv + 2)` — and is a single `match` over the
transcriptions:

```lean
def cPilotFlow (v : Verifier) (ranges argc : Int) (argv : List RowInputs)
    (mappingsFresh : Bool) (m : Mem) (steps : List WriteStep) : FlowOutcome :=
  match cGetMapRanges ranges argc argv mappingsFresh with
  | none => .noRequest
  | some rows =>
      if cVerifyRanges v rows then
        if Mem.nextFresh m then
          match cLoopEncode 0 (cBufsize rows.length) rows with
          | none => .noRequest
          | some (nbytes, bs) =>
              if (cWriteFull nbytes steps).1 = 0 then .delivered rows bs
              else .writeFailure rows bs (cWriteFull nbytes steps).1
        else .allocFailure
      else .noRequest
```

**Non-vacuity is definitional.** The body names only
`cGetMapRanges`, `cVerifyRanges`, `cBufsize`, `cLoopEncode`, `cWriteFull` and
`Mem.nextFresh` — R5's transcriptions and the heap predicate. It does not name
`newuidmapWrite`, `verifyInputs`, `writeMapping`, `requestBytes`, `decode`,
`encode` or `RowsToC`; the delivered statements reach the model by rewriting
through R5's equalities, never by unfolding a model definition. There is
therefore no reading in which the flow agrees with `pilot_compose` because both
sides are the same function.

The C statements map onto the branches as follows.

| C, in `main`'s order | Flow branch | Lean |
|---|---|---|
| `ranges = ((argc - 2) + 2) / 3`; `get_map_ranges(ranges, argc - 2, argv + 2)` | first `match` | `cGetMapRanges` (`Refinement.lean:102`) |
| `calloc_T(ranges, struct map_range)` inside `get_map_ranges` (`lib/idmapping.c:49-59`) | `mappingsFresh` argument | `getMapRanges_allocFailure` (`Refinement.lean:405`) |
| `verify_ranges` over the row array | the `cVerifyRanges … then` branch | `cVerifyRanges` (`:119`) |
| `xmalloc_T(bufsize)` in `write_mapping` (`lib/idmapping.c:192-194`) | `Mem.nextFresh m` | `Mem.nextFresh` (`Sealean/Semantics/Alloc.lean:23`) |
| the `%lu %lu %lu` `seprintf` loop (`lib/idmapping.c:197-207`) | `cLoopEncode 0 (cBufsize rows.length) rows` | `cLoopEncode` (`:155`) |
| `write_full` at the descriptor with the serializer's length (`lib/idmapping.c:216-222`) | `(cWriteFull nbytes steps).1 = 0` | `cWriteFull` (`:189`) |
| `write_full == -1` → exit (`lib/idmapping.c:217-221`); `close` failure → exit (`:222-225`); `free(buf)` (`:226-228`, the statement at `:227`); `main` returns `EXIT_SUCCESS` (`src/newuidmap.c:150`) | the result constructor | `.delivered` / `.writeFailure` |

The last row is the post-write control, not a `res`-valued return:
`write_mapping` is `void` and exits on a failed write or a failed close, and
`main` returns `EXIT_SUCCESS`. The two result constructors are the
`write_full` result (`0` or `-1`), not the process exit status: a `close`
failure after a successful write exits `EXIT_FAILURE`
(`lib/idmapping.c:222-225`) and lies outside the flow's observable (P18).

The parts of `write_mapping` the flow does not model — `bzero` of the buffer,
`strcmp` against the lowering rule, `geteuid`/`prctl`/`seteuid`/`capset`,
`samedev_openat`, `close` and `free` — are premises P14, P15 and P18 (§9), not
branches: the descriptor is an argument, the guard holds on the admitted input,
and the cleanup has no effect on `Mem`'s observable.

## 3. The entry and the initialisation

`cRangeCount` (`:150`) is the call site's own expression, `((argc - 2) + 2) / 3`,
and `cRangeCount_eq` (`:152`) simplifies it to `argc / 3`. The entry's arithmetic
is a separate lemma set over the C `argc`, so the flow statements keep exactly
R5's `Int` shapes and no stronger:

- `cRangeCount_shape` (`:156`): with `2 ≤ argc` and `argc % 3 = 2`, the count is
  non-negative and `ranges * 3 = argc - 2` — R5's `hlo` and `hargc` at the
  shifted argument.
- `cRangeCount_of_shape` (`:166`): at `argc = 2 + 3 * n` the count is `n`, its
  `toNat` is `n`, and `ranges * 3 = argc - 2`. This is the Nat-level bridge from
  the C argv shape to R5's read shape.
- `cRangeCount_reject` (`:161`): any residue other than `2` makes
  `ranges * 3 ≠ argc - 2`, with no lower-bound hypothesis — the residue alone
  forces the disequality `get_map_ranges` refuses on.
- `cGetMapRanges_entry_reject` (`:179`): at `argc < 2` or a wrong residue, the
  shifted call returns `none`. The `argc < 2` path exits earlier at `usage()`;
  the lemma does not claim the C reached `get_map_ranges` there. Both paths have
  the same observable, `noRequest`, which is why the flow has no separate entry
  guard.
- `cEntry_readShape` (`:187`): from `argcC = 2 + 3 * argv.length`, the three
  read-shape facts `0 ≤ cRangeCount`, `argv.length = count.toNat` and
  `count * 3 = argcC - 2`.

The caller is resolved before any mapping work. `CallerPasswd` (`:32`) carries
the two fields the flow's verifier context reads, `name` and `uid`;
`callerSnapshot` (`:37`) is the snapshot `{ uid := pw.uid, names := [pw.name] }`,
with `callerSnapshot_uid` (`:40`) and `callerSnapshot_name` (`:43`).

`cGetMyPwent` (`:50`) transcribes `get_my_pwent`'s fallback order:
`getlogin` → `xgetpwnam`, accepted only if the entry's uid is the real uid →
`xgetpwuid(ruid)`. The three statements are total:

- `cGetMyPwent_none_iff` (`:62`) — the entry is `none` exactly when the uid
  lookup fails and no name lookup returns an entry whose uid is the real uid.
  This is the C `return EXIT_FAILURE` with no request (P14's path with no model
  counterpart).
- `cGetMyPwent_uid` (`:113`) — a returned entry's uid is the real uid, under the
  premise that `getpwuid` answers the queried uid's own entry (P13).
- `cGetMyPwent_caller` (`:140`) — the snapshot's uid is the real uid and the
  resolved name is in the snapshot's name list, so
  `pilotVerifier (callerSnapshot pw) rows pw.name` is the flow's `v`.

The heap the flow runs on is R4's initialised one.
`Sealean/C/Source/Admission/Init.lean` defines `allocBlock` (`:45`) and
`initializeProgram` (`:139`); `allocBlock` is `Mem.alloc`, which allocates at
`Mem.next` and sets `next` to the block after it (`Sealean/Core/Mem.lean:234`).
Initialisation starts from `errnoState` (`:50`), whose heap is
`{ Mem.empty with next := errnoCellBlock }` (`:51`) with the errno cell
allocated at `:52`, and `initializeWith` chains `allocBlock` from there
(`:129-135`), so after every allocation no live block holds the next identity.
`Mem.nextFresh` (`Sealean/Semantics/Alloc.lean:23`) is
`decide (0 < m.next) && (m.blocks m.next).isNone`. R4 states no theorem for the
real initialisation's freshness, so it enters as premise P16.

Two allocations sit inside the flow. The row array `calloc_T(ranges)` is the
`mappingsFresh` argument (P17: it succeeds on the admitted input) and has no
model counterpart, because the model's parser receives the row list. The request
buffer `xmalloc_T(bufsize)` is the `Mem.nextFresh m` test: its reachable failure
is `.allocFailure` (§6).

## 4. The verifier and the serializer

The flow's verifier is `cVerifyRanges` (`Refinement.lean:119`), R5's
transcription of `verify_ranges`; the model-side counterpart is
`verifyRows`/`verifyInputs` with `verifyRange_sound`
(`Sealean/Newuidmap/Verify.lean:100`). The serializer is `cLoopEncode`
(`Refinement.lean:155`) at the `cBufsize` limit (`:148`), whose product is pinned
by `cLoopEncode_rows` (`RefinementPilot.lean:225`): a successful loop returns
`cEncode rows` and a count equal to `pos + bs.length`. The write side is
`cWriteFull` (`:189`) over an abstract step list.

R5's equalities are consumed as follows. F2's `getMapRanges_refines`
(`Refinement.lean:366`) turns the read shape plus the parse image into
`some (RowsToC rs)`; F4's `verifyRanges_refines` (`:451`) turns the C check into
`verifyRows v rs`; F8's `writeMapping_refines` (`:610`) gives the serializer's
exact product at `bufsize (RowsToC rs).length`; F9's `cBufsize_eq_bufSize`
(`:709`) rewrites that limit to the model's `bufSize`; and F10's
`writeFull_refines` (`:771`) is the C result's range and count discipline. The
delivery's `bytes = requestBytes rs` is not assumed: F8 at the `cBufsize` limit
gives the loop's product as exactly
`((requestBytes rs).length, requestBytes rs)`, which is the pair `cPilotFlow`
carries, and that is what ties the loop's own byte list to the model's
`requestBytes` that `BytesAt`, `decode` and the boundary speak about.
`cLoopEncode_rows` states the general form of the same fact for any successful
loop (`bs = cEncode rows` and `q = pos + bs.length`); the delivery uses F8
directly.

The composition is `cPilotFlow_delivered_of_verify` (`:263`), the workhorse. At
the C-side acceptance hypothesis — the *check* form,
`cVerifyRanges v (RowsToC rs) = true`, not the grant form — it concludes the flow
equation `.delivered (RowsToC rs) (requestBytes rs)`, the bundle's
`verifyInputs … = some rs`, and the full delivery bundle from
`pilot_accepted_request` (`Sealean/Newuidmap/Pilot.lean:202`): the request, the
bytes, the initialized range, `decode (requestBytes rs) = some (RowsToC rs)`,
per-row `Authorized`, the boundary pre/post at `res = 0`, and the `Step` at
`Or.inl rfl`.

The check form is deliberate: the policy's singleton self-map branch
(`selfMapRange`, `Sealean/Newuidmap/Policy.lean:388`) authorizes a row that the
file scan refuses, so a grant-only statement could not state the self-map
witness. `cPilotFlow_delivered` (`:316`) is the grant form, which recovers the
check from `pilot_inputs_of_scan` (`Pilot.lean:182`).

## 5. The flow theorem

`cPilotFlow_delivered` (`:316`) is the all-input statement:

```lean
theorem cPilotFlow_delivered {snap : IdentitySnapshot} {rows : List Delegation}
    {owner : String} (hcoh : SnapshotCoherent rows snap) (howner : owner ∈ snap.names)
    {is : List RowInputs} {rs : List ParsedRow} (hparse : parseRows is = some rs)
    (hgrant : ∀ r ∈ rs, (FileBackend.scan snap rows).hasRange owner r.lower r.count = true)
    {ranges argc : Int} (hlo : 0 ≤ ranges) (hlen : is.length = ranges.toNat)
    (hargc : ranges * 3 = argc) {m : Mem} (hm : Mem.nextFresh m = true)
    (steps : List WriteStep)
    (hfull : cWriteFull (requestBytes rs).length steps = (0, (requestBytes rs).length))
    {fd : Nat} (env : Env) (dest : Option VarName) (k : Cont) :
    cPilotFlow (pilotVerifier snap rows owner hcoh howner) ranges argc is true m steps =
        .delivered (RowsToC rs) (requestBytes rs) ∧
      -- the remaining conjuncts are `pilot_compose`'s conclusion at this bundle
      verifyInputs (pilotVerifier snap rows owner hcoh howner) is = some rs ∧
      ∃ buf m', …
```

The first conjunct is the flow equation; the second onward is
`pilot_compose`'s conclusion (`Sealean/Newuidmap/Pilot.lean:224`, quoted
verbatim in [newuidmap-pilot.md](newuidmap-pilot.md) §5) after
`pilotVerifier_fields` rewrites the bundle's `rows` and `snap`. The
authorization conjunct is literally `pilot_compose`'s, at the grant form;
`verifyInputs`'s argument is the same bundle.

The hypotheses come in six groups, and none is removable:

- **The store and the caller** — `hcoh : SnapshotCoherent rows snap` and
  `howner : owner ∈ snap.names` (`Sealean/Newuidmap/File.lean:105`,
  `Policy.lean:94`). They are `pilotVerifier`'s arguments, not proof hypotheses:
  without them `Verifier.ofFile`'s `sound` field cannot be built, and the
  bundle's authority is undefined.
- **The parse image** — `hparse : parseRows is = some rs`. It binds the committed
  list to the parser; without it neither the acceptance nor the
  `RowsBounded` transfer has a list to speak about.
- **The per-row grant** — `hgrant`, the file authority at every parsed row. It
  is what `pilot_inputs_of_scan` turns into the check; dropping it leaves only
  the check form.
- **The argv shape** — `hlo`, `hlen` and `hargc`, R5's read shape at the shifted
  argument (`0 ≤ ranges`, `is.length = ranges.toNat`, `ranges * 3 = argc`).
  `cEntry_readShape` derives them from the C shape `argcC = 2 + 3 * argv.length`.
- **The heap** — `hm : Mem.nextFresh m = true`. It is simultaneously the
  buffer's allocation success (F9's `bufsize_allocFailure`) and the model
  `writeRequest`'s own precondition; its negation is §6's `.allocFailure`.
- **The write step** — `hfull : cWriteFull (requestBytes rs).length steps =
  (0, (requestBytes rs).length)`. Not removable: the flow branches on the C
  result, so the delivered equation is false at a failing step list, and the
  model's `Step` is the `res = 0` rule.

The quantification is over the whole admitted space: any snapshot with coherent
rows and an owning name, any parse image `rs` of any `List RowInputs`, any argv at
the read shape, any live `Mem` with a fresh next block, any finite
`List WriteStep` that writes the request in full, any descriptor, environment,
destination and continuation. No fixture is a hypothesis.

## 6. Rejection and allocation failure

| C exit | Flow | Model | Statement |
|---|---|---|---|
| a refused row inside `get_map_ranges` / a refused parse | `.noRequest` | `newuidmapWrite v is m = .rejected`, `¬ WriteResult.IsRequest` | `cPilotFlow_parseReject` (`:363`) |
| `verify_ranges` refuses a row | `.noRequest` | `.rejected`, no request | `cPilotFlow_verifyReject` (`:376`) |
| the store refuses the interval and the singleton self-map does not admit it | `.noRequest` | `.rejected`, no request | `cPilotFlow_scanReject` (`:390`) |
| `calloc_T(ranges)` fails (`mappingsFresh = false`) | `.noRequest` | **no counterpart** | `cPilotFlow_mapAllocReject` (`:424`) |
| the serializer cannot place the next row (`cLoopEncode` is `none`) | `.noRequest` | **no counterpart** (unreachable at a parse image) | the flow's `cLoopEncode` `none` branch |
| `xmalloc_T(bufsize)` cannot allocate | `.allocFailure` | `.allocFailure`, `XmallocExit` at `bufSize` | `cPilotFlow_allocFailure` (`:429`) |
| `usage()` (`argc < 2`), `open_pidfd`, `get_my_pwent` NULL, `fstat`, the identity guard | `.noRequest` | **no counterpart** (P14) | `cGetMyPwent_none_iff` (`:62`), `cGetMapRanges_entry_reject` (`:179`) |

The parse and verify refusals are the model's own rejection: the C-side `none` is
derived from `parseRows = none` through F2 (`getMapRanges_refines` at the read
shape), so the statement cannot assume well-formedness, and the model's
`writeRequest_rejected` (`Sealean/Newuidmap/Write.lean:444`) supplies both the
`.rejected` value and the `IsRequest` negation.

`cPilotFlow_mapAllocReject` has **no hypotheses at all**, which is the point: at
any verifier, any argv, any heap, any step list and `mappingsFresh = false`, the
flow issues no request. The model has nothing to compare against, because
`parseRows` receives the row list rather than allocating it; the row array is a
representation step (P17), and its failure is a C-only exit.

`cPilotFlow_allocFailure` is the one failure with a model counterpart. At an
accepted request with `Mem.nextFresh m = false`, the flow is `.allocFailure`, the
model's `newuidmapWrite` is `.allocFailure` (`writeRequest_allocFailure`,
`Write.lean:452`), `XmallocExit` holds at the model's `bufSize`
(`Sealean/Newuidmap/Alloc.lean:922`; the non-return is `xmalloc_exit_no_return`,
`:941`), and no request exists. The `bufSize` rewrite is F9's
`cBufsize_eq_bufSize`.

## 7. The write failure and the boundary

`cPilotFlow_writeFailure` (`:458`) is the failure at the C boundary. Given the
same hypotheses as the delivered statement plus a failing step list
`cWriteFull (requestBytes rs).length steps = (-1, written)`, it concludes:

```lean
cPilotFlow (pilotVerifier snap rows owner hcoh howner) ranges argc is true m steps
    = .writeFailure (RowsToC rs) (requestBytes rs) (-1) ∧
  ∃ buf m',
    newuidmapWrite (pilotVerifier snap rows owner hcoh howner) is m = .request rs buf m' ∧
    (writeFullKernel buf 0 (requestBytes rs).length (-1)).pre  … = true ∧
    (writeFullKernel buf 0 (requestBytes rs).length (-1)).post … (.int (-1)) m' ∧
    Step ⟨env, m',
        .extern (writeFullVerified buf 0 (requestBytes rs).length (-1) (Or.inr rfl)) …, k⟩
      (finish (bindDest env dest (.int (-1))) m' k)
```

The `…` elisions stand for the descriptor/offset/count argument lists and the
lemma applications the module spells out; the conjuncts shown are exact.

The request *still exists*: the buffer was built and the model's
`newuidmapWrite` is `.request rs buf m'` — the failure is the write's, not the
request's. The boundary is stated at `-1`, with `writeFullVerified … (Or.inr rfl)`
selecting the failing branch and `bindDest` binding `.int (-1)`. The C result is
pinned to `-1` by F10's `writeFull_refines`, whose first conjunct says the loop's
result is `0` or `-1`.

`pilot_compose`'s `res = 0` `Step` is the delivered case, not this one: the two
statements are the two branches of the same boundary, and neither subsumes the
other. What the boundary cannot see is P18: `write_full`'s `EINTR` retry, the
partial prefix it may leave written, and the target file's bytes are outside
`Mem` (`Sealean/Semantics/ExternFd.lean:175-197`; [../newuidmap.md](../newuidmap.md)
§3's write boundary). The `written` count in the hypothesis is the loop's own
accounting and is not claimed to be a file's contents.

## 8. The three witnesses

`pilotFlow_write_witness` (`:504`) instantiates the headline at the flow's own
entry arguments — `ranges = 2`, `argc = 6`, two row inputs — and the single
full-write step:

```lean
cPilotFlow pilotTwoRow 2 6 [row100, row102] true Mem.empty
    [.wrote (requestBytes [parsedRow100, parsedRow102]).length]
  = .delivered (RowsToC [parsedRow100, parsedRow102])
      (requestBytes [parsedRow100, parsedRow102]) ∧
  ∃ buf m', newuidmapWrite pilotTwoRow [row100, row102] Mem.empty =
      .request [parsedRow100, parsedRow102] buf m' ∧ … ∧
    (∀ c ∈ RowsToC [parsedRow100, parsedRow102],
      Authorized coverRows alice (MapRange.ofC c)) ∧ …
```

`pilotFlow_selfmap_request` (`:543`) is the self-map through the check form:

```lean
cPilotFlow pilotTwoRow 1 3 [selfMapInputs] true Mem.empty
    [.wrote (requestBytes [⟨1000, 1000, 1⟩]).length]
  = .delivered (RowsToC [⟨1000, 1000, 1⟩]) (requestBytes [⟨1000, 1000, 1⟩]) ∧
  ∃ buf m', … ∧
    Authorized coverRows alice selfMapRange ∧
    ¬ Covers coverRows alice selfMapRange ∧
    (FileBackend.scan alice coverRows).hasRange "alice" 1000 1 = false ∧ …
```

`pilotFlow_reject_gapped` (`:588`) is the gapped rejection at the store:

```lean
cPilotFlow pilotGapped 1 3 [gapInputs] true Mem.empty [] = .noRequest ∧
  newuidmapWrite pilotGapped [gapInputs] Mem.empty = .rejected ∧
  ¬ WriteResult.IsRequest (newuidmapWrite pilotGapped [gapInputs] Mem.empty) ∧
  (FileBackend.scan alice gappedRows).hasRange "alice" 300 3 = false ∧
  aliceRow 300 1 ∈ gappedRows ∧
  aliceRow 302 1 ∈ gappedRows
```

The `…` elisions stand for the delivery conjuncts §5 lists and the argument
lists they carry; every conjunct shown is exact, and the three flow equations
are quoted whole.

What each adds over N11's witnesses (`pilot_write_witness` `Pilot.lean:293`,
`pilot_selfmap_request` `:329`, `pilot_reject_gapped` `:366`):

- The first is a flow-level argument, not a model-level one: it fixes the entry's
  `ranges`/`argc` pair, admits only via the shifted argument pair, and exhibits
  the `.delivered` constructor carrying the serializer's bytes as the same list
  the model's `requestBytes` names.
- The second is the case that forces the check form: `Authorized` holds through
  the policy's second branch while the file scan refuses the interval, and the
  flow must still deliver. N11 states the model-level fact; this one states that
  the C check and the flow agree on it.
- The third is a rejection argued at the store, with rows at both requested
  endpoints (`aliceRow 300 1` and `aliceRow 302 1`), so it is not a rejection
  from an empty database.

The fixtures are N11's (`pilotTwoRow` `Pilot.lean:152`, `pilotGapped` `:155`,
`coverRows` `Sealean/Newuidmap/Verify.lean:318`, `gappedRows`
`Sealean/Newuidmap/Policy.lean:365`, `alice` `:339`, `selfMapInputs`
`Pilot.lean:158`, `gapInputs` `:160`); no new store is introduced.

## 9. Admitted inputs and premises

The admitted input space is: any `Verifier` (or, for the grant form, any
`SnapshotCoherent` snapshot with an owning name); any `List RowInputs` at the
read shape; the `parseRows` image; any live `Mem`; any finite
`List WriteStep`; any descriptor, environment, destination and continuation.

R5's premises P1–P11 are inherited by reference and not restated;
[newuidmap-refinement-units.md](newuidmap-refinement-units.md) §7 is their table.
The flow adds:

| # | Premise | Anchor | Assumed |
|---|---|---|---|
| P12 | The flow-level transcriptions (`get_my_pwent`, `usage`, `main`'s call order and this shape of the entry) correspond to the admitted typed IR bodies | `tests/newuidmap/refinement/admission/TypeRun.lean:307-330`; `c/newuidmap/admission/calls.tsv`; the pilot frozen table | the frozen structural check covers construct counts, parameter/variadic shape and direct-call/referenced-global signature; it does not compare the Lean transcription to the IR |
| P13 | `getpwuid` answers the queried uid's own entry | `lib/myname.c` `get_my_pwent`; `cGetMyPwent_uid`'s `hby` (`:113`) | the entry's uid is the real uid |
| P14 | The identity guard holds on the admitted input: `getuid() = pw_uid`, the gid tests, `st_uid = pw_uid`, and the `GRANT_AUX_GROUP_SUBIDS` exception | `src/newuidmap.c` `main` (`c/newuidmap/source-map.tsv`, rows `77`–`151`) | the guard-refusal path issues no request and has no model counterpart; the model's verifier context is already the bound caller |
| P15 | The descriptor is the `uid_map` descriptor `samedev_openat` returned inside `write_mapping`, and that open succeeded | `lib/idmapping.c` `write_mapping` (`source-map.tsv` rows `117`–`228`); R5 §6 | the capability transition, the open and the target file are outside `Mem`; `fd` is `write_full`'s argument |
| P16 | The real initialisation leaves an allocatable next identity: `Mem.nextFresh (initializeProgram ctx).state.obj.mem = true` | `Sealean/C/Source/Admission/Init.lean:45`, `:139`; `Sealean/Core/Mem.lean:234`; `Sealean/Semantics/Alloc.lean:23` | `allocBlock` allocates at the old `next` and advances it, so no live block holds the next identity; R4 states no theorem for it |
| P17 | The first `calloc_T(ranges)` succeeds on the admitted input | R5 P10; `Sealean/Newuidmap/Alloc.lean:746`, `:821-835` | the row-array allocation is a representation step with no model counterpart |
| P18 | `write_full`'s `EINTR` retry, its partial prefix and the target file's bytes are outside `Mem` | R5 P8; `Sealean/Semantics/ExternFd.lean:175-197`; `../newuidmap.md` §3 | the boundary's `-1` is the model's observable |

Every premise is either proved in this module (the entry lemmas) or stated as an
assumption here; none is silently used.

**Record compatibility.** Each statement is compatible with the model-level
record of [../newuidmap.md](../newuidmap.md) through the definition and the
anchor below.

| Statement | Record definition | Record anchor |
|---|---|---|
| `cPilotFlow_delivered`'s flow equation and conjunction | `pilot_compose` (N11) | `Sealean/Newuidmap/Pilot.lean:224`; `docs/newuidmap.md:87` |
| `cPilotFlow_delivered_of_verify`, `cPilotFlow_delivered` request, bytes, decode | `newuidmapWrite`, `requestBytes`, `decode` (N10, N6) | `Sealean/Newuidmap/Write.lean:60`, `:31`; `Sealean/Newuidmap/Serialize.lean:107`, `:376` |
| `cPilotFlow_delivered_of_verify`, `cPilotFlow_delivered` per-row `Authorized` | `verifyRange`, `Authorized` (N9) | `Sealean/Newuidmap/Verify.lean:100`, `:260` |
| `cPilotFlow_parseReject`, `cPilotFlow_verifyReject`, `cPilotFlow_scanReject` `.rejected` | `writeRequest_rejected` (N10) | `Sealean/Newuidmap/Write.lean:444`, `:302` |
| `cPilotFlow_allocFailure` `.allocFailure` | `writeRequest_allocFailure`; `XmallocExit` (N10, N3) | `Sealean/Newuidmap/Write.lean:452`; `Sealean/Newuidmap/Alloc.lean:922`, `:941` |
| `cPilotFlow_writeFailure` `res = -1` boundary | `writeRequest_post`, `writeRequest_step` (N10) | `Sealean/Newuidmap/Write.lean:391`, `:412` |
| `pilotFlow_write_witness`, `pilotFlow_selfmap_request`, `pilotFlow_reject_gapped` | `pilot_compose`'s three cases (N11) | `Sealean/Newuidmap/Pilot.lean:224`, `:293`, `:329`, `:366` |

No separate theorem carries the table: `cPilotFlow_delivered`'s second conjunct
*is* `pilot_compose`'s conclusion, and `cPilotFlow_writeFailure`'s pre/post/`Step`
are `writeRequest_post` and `writeRequest_step` at `Or.inr rfl`.

## 10. The trusted-transcription boundary

The pilot gate freezes the structure of the nine admitted bodies the flow
transcribes, one row each:

```
unit             function        anchor
newuidmap        main            get_map_ranges
newuidmap        usage           usage
newuidmap        verify_range    verify_range
newuidmap        verify_ranges   not allowed
myname           get_my_pwent    getlogin
subordinateio    have_sub_uids   have_range
idmapping        get_map_ranges  get_map_ranges
idmapping        write_mapping   %lu %lu %lu
write_full       write_full      write_full
```

Each row freezes nine compared columns: the unit and function names, the
expression and statement construct counts, the parameter count and variadic
flag, the sorted multiset of direct callees as `<name>:<func|lib>:<count>` (the
designator kind is part of the frozen value), the sorted multiset of referenced
globals as `<name>:<count>`, and the indirect-call count. The anchor column is a
literal occurrence in the unit's
recorded `ast.txt`; a name-only anchor is an existence check, not evidence of the
transcription. The rows are in
`tests/newuidmap/refinement/pilot/transcripts.tsv`.

What the table **does not** compare is the Lean transcription to the typed IR.
The census says the admitted body has this shape; it says nothing about whether
`cPilotFlow`'s branches are that body. That residue is P12, and it is the same
trusted-transcription boundary
[newuidmap-refinement-units.md](newuidmap-refinement-units.md) §1 states for
R5 — this page does not narrow it, and the flow does not compare the Lean
transcription either.

The reused rows are checked twice. The two `idmapping` rows (`get_map_ranges`,
`write_mapping`) and the `newuidmap` `verify_range`/`verify_ranges` rows must
agree with the units table's own rows, and the pilot gate re-runs the units gate's
`--transcript` mode so the call-graph rows are checked by their owner, not by a
copy. `main`'s row is the flow's own: it freezes `main`'s construct counts, its
two parameters, its referenced globals (`Prog` ×5, `stderr` ×5) and a direct
callee multiset that contains `get_my_pwent`, `get_map_ranges`, `verify_ranges`,
`write_mapping` and `usage` ×3 — the designators the flow's order names. The
multiset fixes counts, not order: `main`'s statement order and `cPilotFlow`'s
branch order are P12, not a frozen column.

The source anchors are `c/newuidmap/source-map.tsv`: `main` at
`src/newuidmap.c:77-151`, `verify_range` at `:31-46`, `write_mapping` at
`lib/idmapping.c:117-228`, `have_sub_uids` at `lib/subordinateio.c:638-651`;
`get_map_ranges`'s `calloc_T(ranges)` at `lib/idmapping.c:49-59`,
`write_mapping`'s `xmalloc_T(bufsize)` at `:192-194`, `seprintf` at `:197-207`
and the `write_full` call at `:216-222` are the same file's N3 and N6 rows.
`get_my_pwent` is `myname`'s admitted function (P13) and has no row in that
table, which maps the model's consumers; its source is `lib/myname.c` and its
frozen anchor is the `getlogin` call. The callee names are cross-checked against
`c/newuidmap/admission/calls.tsv`, which carries a row per called symbol except
that two compiler builtins have two each.

## 11. Scope

- The atomic shim (`nss` through `tests/newuidmap/refinement/admission/shim-nss.sh`)
  and the 15 off-profile units are R4's admission scope
  (`tests/newuidmap/refinement/admission/scope.tsv`,
  [newuidmap-refinement-admission.md](newuidmap-refinement-admission.md) §14).
- The numeric-login-name regime is the R7 environment's: where a login name is
  itself a decimal numeral the model's store and `have_range` disagree in both
  directions, and no grant-or-refusal agreement is claimed for it.
- There is no `commonio` store equality and no NSS plugin semantics:
  `have_sub_uids`' file branch is the `haveSubUids` interface
  (`Sealean/Newuidmap/Extern.lean:276`, `haveSubUids_file` `:305`), and the store
  is a `SnapshotCoherent` list of delegations, not a parsed file.
- There is no capability transition, no `samedev_openat` semantics, and no
  target-file bytes.
- The model is not changed: no shared definition or lemma is added, and the
  module's only exports are the ones §5 and §9 name.

## 12. What this item does not claim

- No compiler, binary, ABI, linker or machine-code correspondence, and no
  claim that the pinned C compiles to these definitions.
- No claim that an admitted `Program` reaches `cPilotFlow`'s states, or that the
  initialised heap satisfies P16 — R4 states no theorem for it.
- No claim that the typed IR body equals the Lean transcription; the frozen table
  checks structure, and P12 is the residue.
- No claim that the guard, `open_pidfd`, `fstat`, `usage` or the cleanup steps
  are modelled: their exits are `noRequest` free of a model counterpart.
- No kernel application: no mapping takes effect, and no syscall is claimed to
  succeed.
- No target-file bytes and no partial prefix: the boundary's `-1` is the
  observable, and P18 keeps the file outside `Mem`.
- No capability transition, no `commonio` store equality, no NSS plugin
  semantics, and no numeric-login-name correspondence.
- No claim about an arbitrary admitted delegation file: the grant form quantifies
  over coherent snapshots, not over `commonio_open`'s output.

## 13. The pilot gate

`tests/newuidmap/refinement/pilot/run.sh` is the executable check. Every
invocation builds the module, scans it for a `sorry` token, runs the axiom
census over `Check.lean`, runs the `negative-axioms` control, and verifies
`source-digest.tsv`; `--transcript` adds the frozen rows and the five table
controls; `--docs` checks this page against `required-docs.txt`.

The observed run:

```bash
bash tests/newuidmap/refinement/pilot/run.sh --transcript \
  --dumps "$HOME/r0-build2/admission" --source "$HOME/shadow-src" \
  --build "$HOME/r0-build2"
```

reports `20 passed, 0 failed` and `PASS mode pilot`, with these rows:

- `PASS build Sealean.Newuidmap.RefinementPilot`
- `PASS no-sorry`
- `PASS axioms pilot (23 reports)`
- `PASS negative-axioms`
- `PASS digest`
- `PASS transcript-units`
- `PASS transcript newuidmap/main`, `…/usage`, `…/verify_range`,
  `…/verify_ranges`, `PASS transcript myname/get_my_pwent`,
  `PASS transcript subordinateio/have_sub_uids`,
  `PASS transcript idmapping/get_map_ranges`,
  `PASS transcript idmapping/write_mapping`,
  `PASS transcript write_full/write_full`
- `PASS negative-drop-row`, `PASS negative-add-row`,
  `PASS negative-change-count`, `PASS negative-change-call`,
  `PASS negative-change-global`

`--docs` adds `PASS docs-page` and `PASS docs-tokens`, for 22 rows in the same
summary.

The frozen rows (`tests/newuidmap/refinement/pilot/transcripts.tsv`):

```
unit	function	expressions	statements	parameters	variadic	calls	globals	indirect	anchor
newuidmap	main	205	57	2	false	__errno_location:lib:6 fprintec:func:2 fprintf:lib:2 fstat:lib:1 get_map_ranges:func:1 get_my_pwent:func:1 getdef_bool:func:1 getgid:lib:3 getuid:lib:3 log_set_logfd:func:1 log_set_progname:func:1 open_pidfd:func:1 sub_uid_close:func:1 sub_uid_dbname:func:1 sub_uid_open:func:1 syslog:lib:1 usage:func:3 verify_ranges:func:1 want_subuid_file:func:2 write_mapping:func:1	Prog:5 stderr:5	0	get_map_ranges
newuidmap	usage	8	3	0	false	exit:lib:1 fprintf:lib:1	Prog:1 stderr:1	0	usage
newuidmap	verify_range	26	8	2	false	have_sub_uids:func:1	none	0	verify_range
newuidmap	verify_ranges	41	11	3	false	exit:lib:1 fprintf:lib:1 verify_range:func:1	Prog:1 stderr:1	0	not allowed
myname	get_my_pwent	40	14	0	false	getlogin:lib:1 getuid:lib:1 pw_free:func:1 strcmp:lib:1 xgetpwnam:func:1 xgetpwuid:func:1	none	0	getlogin
subordinateio	have_sub_uids	30	12	3	false	get_subid_nss_handle:func:1 have_range:func:1	subordinate_uid_db:1	1	have_range
idmapping	get_map_ranges	282	67	3	false	__errno_location:lib:6 calloc:lib:2 fprintf:lib:6 free:lib:3 log_get_logfd:func:6 log_get_progname:func:6 strtou_noneg:func:3	none	0	get_map_ranges
idmapping	write_mapping	323	84	5	false	__errno_location:lib:7 bzero:lib:1 close:lib:1 exit:lib:8 exit_if_null_:func:1 fprintec:func:3 fprintf:lib:5 free:lib:1 geteuid:lib:2 log_get_logfd:func:8 log_get_progname:func:8 mallocarray:func:2 maps_lower_root:func:1 my_capset:func:1 prctl:lib:1 samedev_openat:func:1 seprintf:func:1 seteuid:lib:1 strcmp:lib:2 write_full:func:1	none	0	%lu %lu %lu
write_full	write_full	31	15	3	false	__errno_location:lib:1 write:lib:1	none	0	write_full
```

The five controls mutate a copy of that table — drop a data row, add a ghost
row, change a construct count, replace a call signature, replace a global
signature — and each must make the comparison fail (`REJECT`) while the gate
passes. The `negative-axioms` control runs the gate under a stub `lake` whose
`env lean` fails and requires `FAIL axioms pilot` with exit status 1.

## 14. The kernel receipt

The receipt is the wrapper capture in the evidence directory, whose files are
`build.log`, `module.olean.trace`, `assumptions.txt`, `base-pins.json` and
`proof-receipt.json`. The evidence directory is external to the repository; the
receipt is cited here by file name and digest.

| Field | Observed |
|---|---|
| source sha256 | `0a297c5bf35adcc849afed343ff0695cbd6c244c46cb65445aabef4a4d54bc57` |
| committed blob | the same digest for `git show HEAD:Sealean/Newuidmap/RefinementPilot.lean` |
| toolchain | `leanprover/lean4:v4.35.0` |
| target | `Sealean` |
| provenance | `kind: fresh`, `status: completed`, "Build completed successfully (26 jobs)." |
| `module.olean.trace` sha256 | `3bfc54bc1b26761a65a7a3c76b5ee247b31a0aa7051332423b35ad5017888a4e` |
| `build.log` sha256 | `7bd0eb24f7507b32b716a4eca2a40fa1eb4e2d8eb14d09c3cff6bc02bfa53f42` |
| `proof-receipt.json` sha256 | `bf59f157ade3b2617831edb60f53d22346073e8a8aa3ceb00165ff94c5655ead` |
| assumption rows | 23 |
| `base-pins.json` | `{"allowance":["propext","Classical.choice","Quot.sound"],"carriers":[]}` |

The 23 assumption rows are one per census theorem, and the allowed set is
`propext, Classical.choice, Quot.sound`; no row names `sorryAx`. The receipt's
inputs are the verbose build log, the module's `.olean.trace`, the
`#print axioms` output in `assumptions.txt`, and `base-pins.json`; the trace is
the record of the module's inputs — the toolchain's version, the import closure's
hashes and the source file's own hash — together with the output artifacts'
hashes, and it is what makes the receipt a statement about the committed bytes
rather than about a later build.

## 15. Reproduction

Every Lean command runs on the Cloud worker; the host runs no `lake`/`lean`.
With the worktree synced and the pinned toolchain on the worker, from the
repository root:

```bash
lake build Sealean.Newuidmap.RefinementPilot
lake env lean tests/newuidmap/refinement/pilot/Check.lean
sha256sum -c tests/newuidmap/refinement/pilot/source-digest.tsv
grep -nE '\bsorry\b' Sealean/Newuidmap/RefinementPilot.lean || true
bash tests/newuidmap/refinement/pilot/run.sh --transcript --docs \
  --dumps "$HOME/r0-build2/admission" --source "$HOME/shadow-src" \
  --build "$HOME/r0-build2"
```

`--dumps`, `--source` and `--build` are the R0/R4 build outputs: the recorded
dumps under `admission/ast` and `admission/layout`, the pinned shadow-utils tree,
and the configured build holding `config.h`. The gate builds the `nss` shim
itself with `tests/newuidmap/refinement/admission/shim-nss.sh` when `--nss` is
omitted, and re-runs the units gate's `--transcript` mode. `run.sh` resolves
`lake` from `LAKE`, then `$HOME/lean-bin/lake`, then `$HOME/.elan/bin/lake`, then
`PATH`.

The kernel receipt is produced by the wrapper, from the repository root, with
four inputs beside the module: the verbose build log, the module's own Lake
trace under the name `module.olean.trace`, the 23 `#print axioms` rows in
`assumptions.txt`, and the allowance in `base-pins.json`.

```bash
rm -f .lake/build/lib/lean/Sealean/Newuidmap/RefinementPilot.olean \
      .lake/build/lib/lean/Sealean/Newuidmap/RefinementPilot.trace \
      .lake/build/ir/Sealean/Newuidmap/RefinementPilot.c
mkdir -p "$HOME/r6-evidence"
lake build --verbose Sealean.Newuidmap.RefinementPilot \
  > "$HOME/r6-evidence/build.log" 2>&1
cp .lake/build/lib/lean/Sealean/Newuidmap/RefinementPilot.trace \
  "$HOME/r6-evidence/module.olean.trace"
lake env lean tests/newuidmap/refinement/pilot/Check.lean \
  > "$HOME/r6-evidence/assumptions.txt"
cp "$HOME/r6-evidence/assumptions.txt" "$HOME/r6-evidence/axioms.txt"
printf '%s\n' '{"allowance":["propext","Classical.choice","Quot.sound"],"carriers":[]}' \
  > "$HOME/r6-evidence/base-pins.json"
$HOME/omp-proof receipt "$PWD/Sealean/Newuidmap/RefinementPilot.lean" "$HOME/r6-evidence"
$HOME/omp-proof axioms "$HOME/r6-evidence"
```

The receipt is invoked with the module's absolute path: at a relative path it
cannot match the compile the trace records. The directory then holds
`module.olean.trace`, `assumptions.txt`, `axioms.txt`, `base-pins.json` and
`proof-receipt.json` beside the log, and the receipt names the trace by its
relative path; the trace's digest is the one §14 records. A plain `lake build`
records no per-module compile action (the plain action line is not the
`trace:` form the wrapper parses), and a rebuild of an already-present olean is
not evidence about the source, which is why `--verbose` and the remove step
precede it. `$HOME/omp-proof` is the worker's receipt wrapper; if it is absent
there, the gate capture of §13 is the receipt, as
[newuidmap-refinement-units.md](newuidmap-refinement-units.md) §9 records for the
earlier modules.
