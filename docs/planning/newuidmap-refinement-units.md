# Per-unit refinements (`newuidmap`)

## 1. Status and scope

This page is normative for the statements and the transcription of the four
per-unit refinement groups of `newuidmap`:

- **conversion** — `a2i`/`strtou_noneg`/`strtou_`/`strtoumax`/`get_map_ranges`
  refine `parseRef`/`parseRow`/`parseRows`;
- **authorization** — `verify_range`/`verify_ranges` refine `verifyRange` and
  the `verifyRows` traversal, and a rejected traversal issues no request;
- **serialization** — the `%lu` renderer, `encodeRow`/`encode`, the `seprintf`
  loop and `bufsize` refine `digitBytes`/`encode`/`loopEncode`/`bufSize`;
- **the write request** — `write_full`'s retry loop refines the model's
  `write_full` boundary and is compatible with `writeRequest_step` and
  `pilot_compose`.

The proofs live in `Sealean/Newuidmap/Refinement.lean`. The C side there is an
**independent Lean transcription** of the pinned source's control flow at the
admitted vocabulary. What the gate checks about the admitted body is its
construct census, its parameter/variadic shape, and its
direct-call/referenced-global signature; it does not compare the Lean
transcription to the IR. That correspondence is the gate's
**trusted-transcription boundary**: a stated premise, not proof evidence. The
typed bodies come from R1's importer (`Sealean/C/Frontend/ClangImport.lean`)
under R4's dump gate (`tests/newuidmap/refinement/admission/run.sh`,
`tests/newuidmap/refinement/admission/TypeRun.lean:307-330`), and the callee
names are cross-checked against the admitted program call table
`c/newuidmap/admission/calls.tsv`. The four groups are proved against the
model-level record of `docs/newuidmap.md`: the readers are N2 (`Conversion`),
N6 (`Serialize`), N9 (`Verify`), N10 (`Write`) and N11 (`Pilot`).

The page describes the statements; the executable check is
`tests/newuidmap/refinement/units/run.sh`.

## 2. The pinned functions and the transcription

The pinned shadow-utils commit is `038dee1d`. The nine functions and macros are
read from three admitted units:

| Unit | Function/macro | Source |
|---|---|---|
| `idmapping` | `get_map_ranges` | `lib/idmapping.c` |
| `idmapping` | `strtou_` | `lib/atoi/strtoi/strtou.h` |
| `idmapping` | `strtou_noneg` | `lib/atoi/strtoi/strtou_noneg.h` |
| `idmapping` | `strtoi_` | `lib/atoi/strtoi/strtoi.h` |
| `idmapping` | `write_mapping` | `lib/idmapping.c` |
| `idmapping` | `a2i` (macro) | `lib/atoi/a2i.h` |
| `write_full` | `write_full` | `lib/write_full.c` |
| `newuidmap` | `verify_range` | `src/newuidmap.c` |
| `newuidmap` | `verify_ranges` | `src/newuidmap.c` |

The transcriptions are the definitions at the head of
`Sealean/Newuidmap/Refinement.lean`:

| Definition | C shape | Line |
|---|---|---|
| `CScan`, `cStrtoumax` | `strtoumax(s, endp, 0)` | `:32`, `:40` |
| `cStrtoiProbe` | `strtoi_(s, NULL, 0, 0, 1, status)` | `:50` |
| `cStrtou` | `strtou_(s, NULL, 0, lo, hi, status)` | `:60` |
| `cStrtoUNoneg` | `strtou_noneg` | `:71` |
| `cA2i` | the `a2i` macro | `:78` |
| `cRow`, `cGetMapRangesGo`, `cGetMapRanges` | the row loop and `get_map_ranges` | `:83`, `:92`, `:102` |
| `cVerifyRange`, `cVerifyRanges` | `verify_range`, `verify_ranges` | `:112`, `:119` |
| `cPrintUGo`, `cPrintU` | `%lu` rendering | `:127`, `:134` |
| `cEncodeRow`, `cEncode` | the row text and the whole text | `:137`, `:140` |
| `cUlongDigits`, `cBufsize` | the `bufsize` macro | `:145`, `:148` |
| `cSeprintfStep`, `cLoopEncode` | the `seprintf` loop | `:150`, `:155` |
| `WriteStep`, `cWriteFullGo`, `cWriteFull` | `write_full`'s loop | `:168`, `:177`, `:189` |

The transcription is deliberately not definitionally equal to the model:
`cA2i` re-implements the probe/`strtou_` branch order, `cGetMapRangesGo`
re-implements the read loop, `cBufsize` re-implements the macro arithmetic, and
`cWriteFull` re-implements the retry loop. Each is proved equal to the model's
definition by the theorems below.

## 3. Conversion

The conversion group is `a2i_refines`, `a2iRef_refines`, and the five
`getMapRanges_*` theorems.

| Item | Theorem | Statement line |
|---|---|---|
| F1 | `a2i_refines` | `Sealean/Newuidmap/Refinement.lean:272` |
| F1 | `a2iRef_refines` | `:304` |
| F2 | `getMapRanges_refines` | `:366` |
| F2 | `getMapRanges_none_iff` | `:374` |
| F2 | `getMapRanges_argc_reject` | `:389` |
| F2 | `getMapRanges_negative` | `:398` |
| F2 | `getMapRanges_allocFailure` | `:405` |

`a2i_refines` quantifies over every `s : List Char` and every
`lo ≤ hi ≤ convU64Max`; it states that the probe's intercept, the `ERANGE`
value, the `ECANCELED` value, the `ENOTSUP` value and the accepted language are
exactly `parseRef`'s. The five failure rows are covered: a negative numeral, a
value above `uintmax_t`, a value below/above the call site's bounds, trailing
junk, and no digits. `a2iRef_refines` is the macro's `-!!status` return.

`getMapRanges_refines` states that `get_map_ranges`' rows are `parseRows`' rows
under the `struct map_range` view; `getMapRanges_none_iff` states that the
failure is exactly the parser's; the three remaining rows cover the
wrong-`argc`, negative-count, and `calloc_T`-failure refusals. A parse failure's
`free` is not modelled: the model's `none` is the observable.

P1's gap is explicit here: R3's `strtoumax` contract is base-10 only
(`Sealean/Semantics/ExternString.lean:391`, `:400`, `:415`), while the pinned
call sites pass base `0`. The base-0 scan is transcribed with the model's own
`scanSignedNum` (`Sealean/Newuidmap/Conversion.lean:131`); R3's contract is not
claimed to model base 0.

## 4. Authorization

| Item | Theorem | Statement line |
|---|---|---|
| F3 | `verifyRange_refines` | `Sealean/Newuidmap/Refinement.lean:428` |
| F3 | `verifyRange_refines_authorized` | `:442` |
| F4 | `verifyRanges_refines` | `:451` |
| F5 | `verifyRanges_rejected` | `:478` |

`verifyRange_refines` says `verify_range`'s `count == 0` refusal, the
`have_sub_uids` grant, and the singleton self-map grant are exactly
`verifyRange`'s branch order (`Sealean/Newuidmap/Verify.lean:61`). A positive
answer yields `Authorized` through `verifyRange_sound`
(`Sealean/Newuidmap/Verify.lean:100`); that corollary is
`verifyRange_refines_authorized`. `verifyRanges_refines` says "every row
passes" is exactly `verifyRows` returning a list
(`Sealean/Newuidmap/Verify.lean:122`, `:167`), and `verifyRanges_rejected` says
a failed traversal makes `newuidmapWrite` return `.rejected` and issue no
request (`Sealean/Newuidmap/Write.lean:302`, `:444`).

P6 and P7 are assumed, not proved here: the C callee `have_sub_uids` is the
model's `haveSubUids` interface (`Sealean/Newuidmap/Extern.lean:276`), and the
caller's resolved identity is the verifier context's
(`Sealean/Newuidmap/Verify.lean:15-24`). The callee's implementation and
`get_my_pwent` are the R6 pilot flow's.

## 5. Serialization

| Item | Theorem | Statement line |
|---|---|---|
| F6 | `cPrintU_refines` | `Sealean/Newuidmap/Refinement.lean:574` |
| F7 | `encode_refines` | `:588` |
| F8 | `loopEncode_refines` | `:599` |
| F8 | `writeMapping_refines` | `:610` |
| F8 | `loopEncode_some_lt` | `:656` |
| F8 | `loopEncode_overflow` | `:667` |
| F9 | `cBufsize_eq_bufSize` | `:709` |
| F9 | `bufsize_allocFailure` | `:714` |

`cPrintU_refines` states the `%lu` div/mod loop produces exactly
`digitBytes` for every `Nat`; the LP64 bound is P3, so the rendering fact is
not weakened by a spare hypothesis. `encode_refines` states the row text is
`"%lu %lu %lu\n"` and the whole text is the rows in order. `loopEncode_refines`
states the `seprintf` loop is the model's `loopEncode`
(`Sealean/Newuidmap/Serialize.lean:110`, `:114`); `writeMapping_refines`
specializes it to the `parseRows` image, where the buffer bound makes it
succeed with exactly `requestBytes`; `loopEncode_some_lt` says a successful
loop finishes before the limit; `loopEncode_overflow` names the row that does
not fit. `cBufsize_eq_bufSize` is the macro's own arithmetic
(`Sealean/Newuidmap/Alloc.lean:621`), and `bufsize_allocFailure` says the
`xmalloc_T` failure is `XmallocExit` and `.allocFailure`
(`Sealean/Newuidmap/Alloc.lean:922`, `Sealean/Newuidmap/Write.lean:307`).

P2, P3 and P9 are the formatting premises: the per-call-site descriptor is
`"%lu %lu %lu\n"`, the three fields are `unsigned long` on LP64, and the
rendering is `digitBytes`.

## 6. The write request

| Item | Theorem | Statement line |
|---|---|---|
| F10 | `writeFull_refines` | `Sealean/Newuidmap/Refinement.lean:771` |
| F10 | `cWriteFull_full` | `:779` |
| F10 | `writeFull_kernel_post` | `:786` |
| F11 | `writeFull_pilot_compatible` | `:801` |

`writeFull_refines` states the loop returns `0` or `-1`, that success accounts
for the whole count and failure for at most a prefix. `cWriteFull_full` is the
single `wrote count` step. `writeFull_kernel_post` instantiates the model's
`write_full` post (`Sealean/Newuidmap/Extern.lean:465`, `:839`): the value is
`0` or `-1`, and the heap is unchanged. `writeFull_pilot_compatible` is the
statement-compatibility row: the C loop's `(0, count)` result is exactly the
`res = 0` at which `writeRequest_step` (`Sealean/Newuidmap/Write.lean:412`) and
`pilot_compose` (`Sealean/Newuidmap/Pilot.lean:224`) hand the verified buffer
to the model's `write_full` step.

P8's gap is stated: `EINTR` is a no-progress `write(2)` outcome outside R3's
`writePost`, which models the failure branch as `EIO` only
(`Sealean/Semantics/ExternFd.lean:175-197`). The retry branch is transcribed;
its correspondence to the environment's `errno` is a premise. The target
file's bytes and any partial prefix are outside `Mem`
(`docs/newuidmap.md:333`, `:360-361`); the kernel post's `m' = m` is the heap
statement.

## 7. Admitted inputs and premises

The admitted input spaces are: any `s : List Char`; `lo ≤ hi ≤ convU64Max`;
`argv : List RowInputs` with `argv.length = ranges.toNat` and
`ranges * 3 = argc`; the `parseRows` image; any `Verifier`; the `parseRows`
image again for serialization; a live buffer with `off = 0`; and a finite
`List WriteStep`. The call-site facts are the page's, not the C reader's.

| # | Premise | Anchor | Assumed |
|---|---|---|---|
| P1 | R3's `strtoumax` is base-10; the call sites pass base 0 | `Sealean/Semantics/ExternString.lean:391`, `:400`, `:415`; `Sealean/Newuidmap/Conversion.lean:5-10` | the base-0 scan is transcribed; the R3 contract is not claimed for base 0 |
| P2 | R3 leaves the format descriptor to this item | `Sealean/Semantics/ExternString.lean:14`, `:491-525` | the descriptor is exactly `"%lu %lu %lu\n"` |
| P3 | LP64 widths; `struct map_range` is three `unsigned long`s | `Sealean/C/Source/Abi.lean:207-209`; `Sealean/Newuidmap/Alloc.lean:615`, `:618`, `:621`; `Sealean/C/Source/Typing.lean:450` | the numeric bounds and `%lu` width |
| P4 | R4 admits the 18-unit closure and records the dumps | `docs/planning/newuidmap-refinement-admission.md:601-650`; `tests/newuidmap/refinement/admission/run.sh`; `c/newuidmap/admission/closure.tsv` | the typed bodies are the dumps'; the transcription is trusted |
| P5 | R4's scope limits | `tests/newuidmap/refinement/admission/scope.tsv`; `docs/planning/newuidmap-refinement-admission.md:872-879` | the atomic shim; the 15 off-profile units; the numeric-name regime is R7 environment; the end-to-end `main` is the R6 pilot flow |
| P6 | `have_sub_uids` is `haveSubUids` | `Sealean/Newuidmap/Extern.lean:276`; `Sealean/Newuidmap/Verify.lean:61-64`, `:14-27` | the positive backend answer covers the interval |
| P7 | `pw_name`/`pw_uid` are the verifier context's | `Sealean/Newuidmap/Verify.lean:15-24` | the caller resolution is the R6 pilot flow's |
| P8 | `EINTR` is outside R3's `writePost` | `Sealean/Semantics/ExternFd.lean:175-197`; `lib/write_full.c`; `docs/newuidmap.md:333`, `:360-361` | the retry branch is a named environment premise |
| P9 | `%lu` is `digitBytes`; the row is `upper ++ ' ' ++ lower ++ ' ' ++ count ++ '\n'` | `Sealean/Newuidmap/Serialize.lean:24-38`, `:110-122` | the format descriptor and decimal rendering |
| P10 | zero-size `calloc_T` returns a unique non-null pointer | `Sealean/Newuidmap/Alloc.lean:821-835` | the `ranges = 0` request is admitted |
| P11 | allocator failure is `Mem.nextFresh m = false` | `Sealean/Newuidmap/Alloc.lean:922-923`; `Sealean/Newuidmap/Write.lean:281-300` | the failure branch is a named non-return |

**Corrected attributions.** The admission page's §14.11 sentence that the
end-to-end `main` "is R5" means the R6 pilot flow under the roadmap's split; the
`scope.tsv` `numeric-name` row's "R5's gap" means the R7 environment. R4's page
and table are outside this change and are not edited; this page records the
corrected assignment. The atomic shim and the 15 off-profile units remain R4's
scope.

### All-input quantification and record compatibility (A5)

The statements quantify over the whole admitted space: `a2i_refines` for every
`s : List Char` and every `lo ≤ hi ≤ convU64Max`; `getMapRanges_refines` for
every `List RowInputs` at the admitted read shape; `verifyRange_refines` for
every `Verifier` and row; `verifyRanges_refines` for every parsed row list; and
the write-request rows for every `newuidmapWrite` result and every finite
`List WriteStep`. Each headline theorem is compatible with the model-level
record of `docs/newuidmap.md` through the definition and named result below.

| Theorem(s) | Compared definition | Record | Record anchor |
|---|---|---|---|
| `a2i_refines`, `a2iRef_refines` | `parseRef` | N2 (`Conversion.lean`) | `parseRef_ok_iff` (:598) |
| `getMapRanges_refines`, `getMapRanges_none_iff`, `getMapRanges_argc_reject`, `getMapRanges_negative`, `getMapRanges_allocFailure` | `parseRows` | N2 | `parseRows_sound` (:887), `parseRows_complete` (:917) |
| `verifyRange_refines`, `verifyRange_refines_authorized` | `verifyRange`, `Authorized` | N9 (`Verify.lean`) | `verifyRange_sound` (:100) |
| `verifyRanges_refines`, `verifyRanges_rejected` | `verifyRows`, `newuidmapWrite` rejection | N9, N10 (`Write.lean`) | `verifyRows_some_iff` (:122); `writeRequest_rejected` (:444) |
| `cPrintU_refines`, `encode_refines`, `loopEncode_refines`, `writeMapping_refines`, `loopEncode_some_lt`, `loopEncode_overflow` | `digitBytes`, `encode`, `loopEncode`, `requestBytes` | N6 (`Serialize.lean`) | `encode_injective` (:379), `encode_length_lt_bufsize` (:242) |
| `cBufsize_eq_bufSize`, `bufsize_allocFailure` | `bufSize`, `XmallocExit` | N3 (`Alloc.lean`) | `bufSize_u64_bound` (:644), `xmalloc_exit_no_return` (:941) |
| `writeFull_refines`, `cWriteFull_full`, `writeFull_kernel_post` | the `write_full` post | N10; `Sealean/Newuidmap/Extern.lean` | `writeRequest_post` (:391); `write_full` post (:465) |
| `writeFull_pilot_compatible` | `writeRequest_step`, `pilot_compose` | N10, N11 (`Pilot.lean`) | `writeRequest_step` (:412); `pilot_compose` (:224) |

## 8. The units gate

`tests/newuidmap/refinement/units/run.sh` always builds
`Sealean.Newuidmap.Refinement`, runs the axiom census over the selected group,
scans the module for a `sorry` token, and checks `source-digest.tsv`.
`--transcript` adds the transcription census and its five negative controls;
`--docs` checks this page against `required-docs.txt`.

The 23 census names are the F1–F11 theorems above. The gate elaborates
`Check.lean` and requires exactly one `#print axioms` report per name, each
naming only `propext, Classical.choice, Quot.sound` (or nothing), and no
`sorryAx`.

The transcript check reads the recorded dumps through `ClangImport.importUnit`
and `checkTranslationUnit`, exactly as
`tests/newuidmap/refinement/admission/TypeRun.lean` does, and freezes the
per-function census. The nine compared columns are the construct counts, the
parameter/variadic shape, and the
direct-call/referenced-global signature:

| Unit | Function | Exprs | Stmts | Params | Variadic | Direct calls | Globals | Indirect | Anchor |
|---|---|---:|---:|---:|---|---|---|---:|---|
| `idmapping` | `get_map_ranges` | 282 | 67 | 3 | false | `__errno_location:lib:6 calloc:lib:2 fprintf:lib:6 free:lib:3 log_get_logfd:func:6 log_get_progname:func:6 strtou_noneg:func:3` | none | 0 | `get_map_ranges` |
| `idmapping` | `strtou_` | 113 | 25 | 6 | false | `__errno_location:lib:4 strtoumax:lib:1` | none | 0 | `strtou_` |
| `idmapping` | `strtou_noneg` | 32 | 7 | 6 | false | `strtoi_:func:1 strtou_:func:1` | none | 0 | `strtou_noneg` |
| `idmapping` | `strtoi_` | 123 | 25 | 6 | false | `__errno_location:lib:4 strtoimax:lib:1` | none | 0 | `strtoi_` |
| `idmapping` | `write_mapping` | 323 | 84 | 5 | false | `__errno_location:lib:7 bzero:lib:1 close:lib:1 exit:lib:8 exit_if_null_:func:1 fprintec:func:3 fprintf:lib:5 free:lib:1 geteuid:lib:2 log_get_logfd:func:8 log_get_progname:func:8 mallocarray:func:2 maps_lower_root:func:1 my_capset:func:1 prctl:lib:1 samedev_openat:func:1 seprintf:func:1 seteuid:lib:1 strcmp:lib:2 write_full:func:1` | none | 0 | `%lu %lu %lu` |
| `write_full` | `write_full` | 31 | 15 | 3 | false | `__errno_location:lib:1 write:lib:1` | none | 0 | `write_full` |
| `newuidmap` | `verify_range` | 26 | 8 | 2 | false | `have_sub_uids:func:1` | none | 0 | `verify_range` |
| `newuidmap` | `verify_ranges` | 41 | 11 | 3 | false | `exit:lib:1 fprintf:lib:1 verify_range:func:1` | `Prog:1 stderr:1` | 0 | `not allowed` |
| `idmapping` | `a2i` (macro) | — | — | — | — | — | — | — | `strtou_noneg` |

The `calls` cell is the sorted multiset `<name>:<func|lib>:<count>` of a
body's direct callees: every `.call` node whose callee is an `.ident` `.func`
or `.libFunc` designator under `CallKind.direct`. The designator kind is part
of the frozen value, so a library call (`lib`) cannot stand in for a project
function (`func`). The `globals` cell is the sorted multiset `<name>:<count>`
of `.ident _ .global _` references (`none` when empty), and `indirect` counts
`CallKind.indirect` calls, which is zero for all eight function rows. A count
multiset is frozen rather than a bare set because a dropped or duplicated call
must be visible: `get_map_ranges` carries three `strtou_noneg` expansions and
two `calloc` calls, and the counts record both. The `a2i` row is a macro with
no `FunctionDecl`; its expansion is covered by the `get_map_ranges`,
`strtou_noneg`, `strtou_` and `strtoi_` rows, and its new fields stay `—`.

Read the rows against §2: `get_map_ranges` is `cGetMapRanges`/`cGetMapRangesGo`/
`cRow`, `strtou_`/`strtou_noneg`/`strtoi_` are `cStrtou`/`cStrtoUNoneg`/
`cStrtoiProbe`, `write_mapping` is `cLoopEncode`/`cSeprintfStep`/`cBufsize`,
`write_full` is `cWriteFull`/`cWriteFullGo`, and `verify_range`/`verify_ranges`
are `cVerifyRange`/`cVerifyRanges`. The two globals in `verify_ranges` are the
program name and `stderr`; the other function rows read none.

The callee names were cross-checked against the admitted program call table
`c/newuidmap/admission/calls.tsv`, which carries a row per called symbol except
that two compiler builtins have two rows each; 28 of the 29 observed designator
names occur there. The exception is
`strtou_noneg`, an admitted inline definition recorded by
`c/newuidmap/admission/constructs.tsv` under the `inline-def` kind at
`lib/atoi/strtoi/strtou_noneg.h:21`, `:25`, not a called symbol of its own. The
observed `TABLE` row is authoritative. The observed rows are frozen in
`transcripts.tsv` with the anchor as a tenth column.

The expression and statement columns count construct nodes of the typed body
(expressions and statements separately); the macro row has no `FunctionDecl`
and is folded onto its expansion's anchor. The first `--transcript` run
populated the numeric and signature columns; they are frozen in
`transcripts.tsv`.

The anchors are literal text verified in the unit's recorded `ast.txt`. The
first draft's source-expression anchors (`ranges * 3 != argc`, `ENOTSUP`,
`ECANCELED`, `EINTR`, `range->count == 0`, `QChar_of(s)`) are absent from the
dumps because Clang's AST prints structured nodes rather than joined source
expressions. They were replaced by literals that do occur: the two body
literals `%lu %lu %lu` and `not allowed` are the preferred form, and a
same-name anchor is an existence check that the unit's dump declares or expands
the named function. The numeric `TABLE` row is the structural check; the anchor
only ties that row to the dump text. The transcript check is therefore a
structural/dump-anchor check, not proof evidence.

The gate's five negative controls drop a row, add a row, change a frozen
construct count, change a call signature and change a global signature; each
mutation is rejected and prints `REJECT`, then the control row passes. A sixth
control, `negative-axioms`, substitutes a stub `lake` whose `env lean` fails
and requires the axiom census to print `FAIL axioms conversion` and the gate to
exit 1.

**What the signature freezes, and what it does not.** The census and the
signature freeze the admitted body's behavior-bearing operations: its direct
callees, the designators they resolve to, the globals it reads, and the absence
of indirect calls. The gate does not compare the Lean transcription to the IR,
and it does not certify statement-level control flow or expression semantics;
that residue is the stated trusted-transcription premise. The typed bodies come
from R1's importer (`Sealean/C/Frontend/ClangImport.lean`) under R4's dump gate
(`tests/newuidmap/refinement/admission/run.sh`,
`tests/newuidmap/refinement/admission/TypeRun.lean:307-330`). A settlement that
proved the transcription's semantics equal the typed body's would need an IR
interpreter or symbolic executor; that is not this page's claim.

## 9. The kernel receipt

No `omp-proof` executable is present on the host. These paths were checked and
hold no executable:

```text
/home/gavin/omp-proof
/home/gavin/omp-proof*
/home/gavin/.omp/proof*
```

The only references in the tree are prose
(`docs/planning/newuidmap-conversion.md:472`,
`docs/planning/newuidmap-refinement-abi.md:351-352`). This deliverable
therefore uses the repository's own gate receipt, the same form as the R3 and
R4 gates:

1. `lake build Sealean.Newuidmap.Refinement` — the module and its import
   closure.
2. `lake env lean tests/newuidmap/refinement/units/Check.lean` — exactly one
   report per census name; only `propext, Classical.choice, Quot.sound`; no
   `sorryAx`.
3. `sha256sum -c tests/newuidmap/refinement/units/source-digest.tsv` — the
   module, `Check.lean`, and `transcripts.tsv` are the committed bytes.
4. `grep -nE '\bsorry\b' Sealean/Newuidmap/Refinement.lean` — no match.
5. The captured stdout of `run.sh --group all --transcript --docs` is the
   receipt. Its transcript rows are the structural/dump-anchor census above,
   not proof evidence; the kernel evidence is items 1–4.

`tests/checks/axioms.sh` re-elaborates `Sealean/Checks.lean`, which the
newuidmap modules do not extend (`docs/newuidmap.md` §7); it is the repo-wide
gate, not this item's receipt. The observed census reports only the admitted
axioms, and `cBufsize_eq_bufSize` depends on no axiom at all.

## 10. What this item does not claim

- No compiler, binary, ABI, linker, machine-code, or kernel-application
  correspondence.
- The atomic shim and the 15 off-profile units are R4's admission scope.
- The numeric-name regime is the R7 environment's.
- The end-to-end `main` is the R6 pilot flow's.
- No `commonio` store equality and no NSS plugin semantics.
- The transcription is trusted: the gate freezes the admitted body's construct
  census and its direct-call/referenced-global signature, but it does not
  compare the Lean transcription to the IR, and the gate is not proof evidence.
- `write_full`'s partial prefix and the target file's bytes are outside `Mem`.
- `EINTR` is not modelled by R3.

## 11. Reproduction

Every Lean command runs on the Cloud worker; no local Lean is assumed. From the
repository root:

```bash
lake build Sealean.Newuidmap.Refinement
lake env lean tests/newuidmap/refinement/units/Check.lean
sha256sum -c tests/newuidmap/refinement/units/source-digest.tsv
grep -nE '\bsorry\b' Sealean/Newuidmap/Refinement.lean || true
bash tests/newuidmap/refinement/units/run.sh --group all --transcript --docs \
  --dumps "$HOME/r0-build2/admission" --source "$HOME/shadow-src" \
  --build "$HOME/r0-build2"
```

The `--dumps`, `--source` and `--build` inputs are the R0/R4 build outputs: the
recorded dumps under `admission/ast` and `admission/layout`, the pinned
shadow-utils tree, and the configured build holding `config.h`. The gate builds
the `nss` shim itself with
`tests/newuidmap/refinement/admission/shim-nss.sh` when `--nss` is omitted.

Expected rows: `PASS build Sealean.Newuidmap.Refinement`; `PASS no-sorry`;
`PASS axioms all (23 reports)`; `PASS negative-axioms`; `PASS digest`; one `PASS
transcript <unit>/<function>` per table row; `PASS transcript-macro
idmapping/a2i`; `PASS negative-drop-row`; `PASS negative-add-row`; `PASS
negative-change-count`; `PASS negative-change-call`; `PASS
negative-change-global`; `PASS docs-page`; `PASS docs-tokens`; `PASS mode all`.
