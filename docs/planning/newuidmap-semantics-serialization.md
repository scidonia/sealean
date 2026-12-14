# newuidmap C-semantics bridge: serialization

This page records S3 of [ROADMAP.newuidmap-semantics.md](ROADMAP.newuidmap-semantics.md):
the bridge from the C semantics' execution of the formatting loop to the
request text, the composition that transfers an executor run to the source
relation at the request-bytes observable, the length arithmetic it rests on,
and the measured gap that keeps the transfer conditional. S0's
reference decision is [newuidmap-semantics.md](newuidmap-semantics.md); S1's
execution of the admitted closure is
[newuidmap-semantics-coverage.md](newuidmap-semantics-coverage.md); the
delivered transcription is [newuidmap-refinement-units.md](newuidmap-refinement-units.md)
§2 and §7; the request-bytes theory is
[newuidmap-serialize.md](newuidmap-serialize.md) and
[newuidmap-write.md](newuidmap-write.md).

The module is `Sealean/Newuidmap/Bridge/Serialization.lean`. The theorem set is
kernel-checked; the axiom census is §7. The two external-facing results are
`sourceRequestBytes_of_executor` (the transfer) and
`executorBytes_of_externStep` (the executor's own extern step producing the
rendered bytes). Neither is an unconditional all-input bridge of the pinned C
function, and §1 says exactly which part is not.

## 1. Scope and status

**Proved.** For every row under the admission bounds and every list under
`RowsBounded`, the encoder and the formatting loop agree (inherited:
`loopEncode_from_zero`, `loopEncode_rows`, `loopEncode_emits`,
`cPrintU_refines`, `encode_refines`, `loopEncode_refines`,
`writeMapping_refines`); the length arithmetic holds under those bounds (§4);
the byte projection and its laws are new (§2); the composition transfers a
successful executor run to the source relation's halting return with the
loop's position and the request text at `(buf, off)` (§2, §3); the
executor's `externStep` delivers a frozen row's rendered bytes to the state's
heap under a row-faithful oracle and the side condition that the buffer is not
the reserved errno cell (§5); and three kernel-checked facts measure the gap
(§5).

**Not proved: the unconditioned sentence.** The roadmap's outcome asks that the
C semantics' execution of the formatting loop have the same observable for all
admitted inputs. On this tree that sentence is false as stated, for three
independent reasons:

- the source relation's extern dispatch is the hardcoded `externExec`
  (`Sealean/C/Source/Exec.lean:141-153`), which handles `memcpy` and faults
  every other name; `seprintf` has a source signature
  (`Sealean/C/Source/Typing.lean:481-484`) but no transition, so no source run
  of the loop halts (`externExec_seprintf`, `sStep_seprintf_faults`);
- the executor dispatches a frozen row through the `ExternOracle` and falls
  back to the same refusal otherwise (`Sealean/C/Source/Admission/Exec.lean:404-428`);
  `seprintf` has no frozen row (`seprintf_not_a_row`, with
  `vsnprintf_is_a_row` as the control), and the `vsnprintf` row's post is
  existential in the rendered bytes (`Sealean/Semantics/ExternString.lean:489-526`,
  `vsnprintfPost_underdetermined`);
- no term of any closure body is committed (S1, §2), so the executor's run of
  the real `write_mapping` body cannot be reduced in the kernel.

The bridge is therefore stated and proved as a **conditional composition**:
its premises are the returned-value half, the rendered payload, and heap
agreement at the buffer. Each is named in §3, and §5 shows why the tree cannot
discharge them. This is a narrow, measured result, not the unconditional
theorem the roadmap sentence describes.

## 2. The bridge statement

The request text is observed as a list of bytes at a heap offset. Both layers
share the memory type (`Sealean/Core/Mem.lean:201`; the executor's `ObjMem`
wraps it, `Sealean/Core/ObjMem.lean:27`), so one projection serves both:

```lean
def bytesAt (m : Mem) (b : Block) (off : Nat) (len : Nat) : List UInt8 :=
  (List.range len).map (fun i =>
    match m.cell? b (off + i) with
    | some (.byte x) => x
    | _ => 0)

def execBytesAt (st : WState) (b : Block) (off : Nat) (len : Nat) : List UInt8 :=
  bytesAt st.obj.mem b off len
```

The projection is total: a missing cell and a non-byte cell both read `0`. That
makes it a faithful observation of *written* bytes only up to initialization;
where initialization matters the stronger `memBytesEq` (`Sealean/Semantics/ExternWorld.lean:400`)
is used instead (`bytesAt_of_BytesAt`, `bytesAt_memWriteBytes`). The
write-at-offset and frame laws (`memBytesEq_memWriteBytes`,
`bytesAt_memWriteBytes`, `bytesAt_memWriteBytes_disjoint`) are one-line
corollaries of the inherited `memWriteBytes_cell_self` and
`memWriteBytes_cell_out`; the frame law serves the page's reading, not the
composition, whose executor writes are `Mem.store` on its own heap.

The two observables are:

```lean
def ExecutorRequestBytes (ctx : ExecCtx) (o : ExternOracle) (entry : String)
    (fuel : Nat) (st : WState) (args : List Val) (buf : Block) (off : Nat)
    (rows : List CMapRange) : Prop :=
  ∃ st' v, runProgram ctx o entry fuel st args = .ok (st', v) ∧
    v = .int ((encode rows).length : Int) ∧
    execBytesAt st' buf off (encode rows).length = encode rows

def SourceRequestBytes (p : Program) (entry : String) (args : List Val) (mem0 : Mem)
    (buf : Block) (off : Nat) (rows : List CMapRange) : Prop :=
  ∃ r : SourceResult,
    CReturns p entry args mem0 r ∧
      AllMaximalSourceRunsReturn p entry args mem0 r ∧
      r.v = .int ((encode rows).length : Int) ∧
      bytesAt r.mem buf off (encode rows).length = encode rows
```

`ExecutorRequestBytes` is the executor-side observable: the value is the
position the formatting loop advances to, and the text is the state's heap
contents at `(buf, off)`. The pinned `write_mapping` returns `void`
(`lib/idmapping.c:117`); `pos - buf` is the length it hands to `write_full`
(`:217`), not a return. The value conjunct is therefore stated for a program
whose entry returns the loop's position, as the transcription `cLoopEncode`
does; at the pinned unit only the byte conjunct is the function's observable,
and the value conjunct is not instantiable there.
`SourceRequestBytes` is the source-side observable at the same projection, with
the stronger halting contract: existence, terminal uniqueness, fault freedom
and no divergence (`AllMaximalSourceRunsReturn`,
`Sealean/C/Source/Theorem.lean:55`). `encode` is the theory's request text
(`Sealean/Newuidmap/Serialize.lean:40-46`), and `requestBytes rs` is
definitionally `encode (RowsToC rs)` (`Sealean/Newuidmap/Write.lean:28-32`), so
the same observable is the request bytes the write path hands to `write_full`.

## 3. The composition and its premises

```lean
theorem sourceRequestBytes_of_executor
    {ctx : ExecCtx} {o : ExternOracle} {entry : String} {fuel : Nat} {st : WState}
    {p : Program} {args : List Val} {st' : WState} {v : Val} {buf : Block}
    {off : Nat} {rows : List CMapRange}
    (href : ExecutorRefines ctx o entry fuel st p args)
    (hrun : runProgram ctx o entry fuel st args = .ok (st', v))
    (hval : v = .int ((encode rows).length : Int))
    (hpayload : execBytesAt st' buf off (encode rows).length = encode rows)
    (hagree : ∀ r : SourceResult, CReturns p entry args st.obj.mem r →
      bytesAt r.mem buf off (encode rows).length =
        execBytesAt st' buf off (encode rows).length) :
    SourceRequestBytes p entry args st.obj.mem buf off rows
```

`ExecutorRefines` (`Sealean/C/Source/Admission/Refinement.lean:38`) supplies a
source result `r` with `CReturns`, `AllMaximalSourceRunsReturn` and `r.v = v`.
The proof is three rewrites: the value through `hval`, the bytes through
`hagree` and `hpayload`. The premise roles are the measured gap's structure:

| premise | what it says | why the tree cannot discharge it |
| --- | --- | --- |
| `hval` | the executor's returned value is the encoded length | the pinned `write_mapping` returns `void`, so this conjunct is not instantiable at it; even for a loop-shaped entry that returns the position, no committed term lets the kernel evaluate the real loop |
| `hpayload` | the rendered payload is `encode rows` | the frozen `vsnprintf` post is existential in the rendered bytes; only `executorBytes_of_externStep` reduces this to the per-call rendering under a row-faithful oracle |
| `hagree` | the source heap and the executor heap carry the same bytes at the buffer | `ExecutorRefines` equates only the returned value; `WState.obj : ObjMem` and the source `Mem` have no block-mapping relation in the tree |

The composition is the item's transfer theorem. It is schematic over every
`rows`, state, program and fuel; it is
*conditional* in the three premises above, and nothing in the module asserts
them at the pinned function.

## 4. The length arithmetic

The arithmetic is inherited from the deliverable transcription and theory; this
item re-states it as the chain the bridge's observable depends on, and adds one
characterization.

| quantity | fact | theorem |
| --- | --- | --- |
| `ULONG_DIGITS` | `= 21` at LP64 | `ulongDigits`, `ulongDigits_eq` (`Sealean/Newuidmap/Alloc.lean:618,624`) |
| `bufsize` | `= 66 * ranges + 1` | `bufsize` (`Serialize.lean:24`), `bufsize_eq` |
| digits of one field | for `n < 2 ^ 64`: `1 ≤ d ≤ 20`, hence `≤ 21` | `digitCount_pos` (`:174`), `digitCount_le_twenty` (`:179`), `digitCount_le_ulongDigits` (`:185`) |
| one row | under `ULongBounded r`: `0 < len ≤ 66` | `encodeRow_length` (`:190`), `encodeRow_length_pos` (`:194`), `encodeRow_length_le` (`:209`) |
| whole text | `len = Σ row lens` always; under `RowsBounded rows`: `≤ 66 * n` | `encode_length` (`:200`), `encode_length_le` (`:221`) |
| buffer fit | under `RowsBounded rows`: `len (encode rows) + 1 ≤ bufsize n` and `<` | `encode_length_add_one_le_bufsize` (`:236`), `encode_length_lt_bufsize` (`:242`) |
| one `seprintf` step | succeeds iff the row fits, and then advances by its length | `seprintfStep_some_iff` (new), `seprintfStep_fit` (`:403`), `seprintfStep_advance` (`:408`) |
| loop position and bytes | a successful loop ends at `pos + len (encode rows)` and emits `encode rows` | `loopEncode_rows` (`Write.lean:126`), `loopEncode_emits` (`Serialize.lean:459`), `loopEncode_fit` (`:417`) |
| loop failure | a failing loop names a row that does not fit | `loopEncode_overflow` (`Refinement.lean:667`) |
| loop at the buffer | from zero at `bufsize n`, the loop emits the request text | `loopEncode_from_zero` (`Serialize.lean:433`) |

The transcription chain is the same fact on the C side: `cPrintU_refines`
(`Refinement.lean:574`), `encode_refines` (`:588`), `loopEncode_refines`
(`:599`) and `writeMapping_refines` (`:610`) say the C transcription of the
renderer, the row text, the `seprintf` loop and the buffer fit is the theory's
`digitBytes`/`encode`/`loopEncode`/`bufsize` for every admitted
(`ULongBounded`/`RowsBounded`) input. Their trusted-transcription boundary is
unchanged: the admitted-body check measures the admitted IR body's
formatting-loop shape only — one `for` loop, one `seprintf` call whose first
two arguments are the identifiers `pos` and `end`, whose format literal is the
exact twelve bytes of `"%lu %lu %lu\n"`, and whose last three arguments
are the `upper`/`lower`/`count` member accesses in order — not a full
transcription-to-IR equivalence, which remains a trusted premise (§8).

## 5. The measured gap

Three kernel-checked facts and one page-level inspection claim.

**The frozen `vsnprintf` post does not determine the rendered bytes
(`vsnprintfPost_underdetermined`).** Two worlds satisfy the post for the same
world, argument list and returned value and differ on the buffer: on an
eight-byte block, the second branch (`0 < n ∧ n ≤ out.length`,
`ExternString.lean:502-516`) writes `out.take (n - 1) ++ [0]`; with `n = 4` the
rendered `[65,66,67,68]` and `[65,66,68,68]` differ at offset 2. The row is a
real contract about lengths and the write footprint, not a format
implementation; the bytes must come from a separate rendering premise. The
strengthened per-call premise is exactly what `executorBytes_of_externStep`
consumes.

**The source relation refuses `seprintf` (`externExec_seprintf`,
`externCallExec_seprintf_ne_ok`, `sStep_seprintf_faults`).** `externExec` has no
`seprintf` branch, so `externCallExec`, which dispatches through `libSig`,
never returns `.ok` for that name, and every source step out of an
`.externCall "seprintf" …` configuration is a fault. The fault-only claim is
not vacuous: `.externCall "seprintf" [] none` is such a configuration, and
`externCallFault` gives it a faulting step (`.error .undefinedValue` from
`externExec`), so the refusal is witnessed rather than assumed.

**`seprintf` is not a frozen row (`seprintf_not_a_row`), `vsnprintf` is
(`vsnprintf_is_a_row`).** The executor's `externStep` therefore takes the
`rowOf? = none` branch for `seprintf` and reaches the same refusal, so the gap
is symmetric between the two layers; the affirmative control shows the same
detector finds a name that is present.

**The executor's extern step delivers a row's rendered bytes
(`executorBytes_of_externStep`).** From S1's reconciliation
(`externStep_post`, `Sealean/C/Source/Admission/Reconcile.lean:80`), for a
registered row, a resolved signature, adapted arguments, a readable errno cell,
the row's precondition, and a row-faithful oracle, a successful step satisfies
the row's post at the oracle's world. Adding the per-call rendering premise
`∀ w' v', post … w' v' → v' = out.length ∧ memBytesEq w'.mem b off out` and the
side condition `b ≠ errnoCellBlock`, the conclusion transfers to the state's
heap: `st'.obj.mem` is `w'.mem` with the reserved errno cell rewritten, so
`storeScalar_frame` (`Sealean/Core/ObjMem.lean:783`) preserves every cell of block
`b`. `mallocMem_fresh_ne_errnoCell` discharges the side condition's shape at
the initialised heap (`mallocMem.next = errnoCellBlock + 1`).

**The heap relation is not proved.** `ExecutorRefines` concludes `r.v = v` and
nothing about `r.mem` versus `st'.obj.mem`. The two are different block spaces:
the executor's heap carries function-address blocks, the reserved errno cell and
interned string blocks, and no relation between a source `Mem`'s blocks and the
executor's exists in the tree. This is stated as an inspection claim with
anchors, not as a theorem, and `hagree` is the premise that would discharge it.
A positive "no relation exists" theorem is not worth its cost and is not
claimed.

## 6. Non-vacuity

`int emptyRequest(void) { return 0; }` is transcribed as a source program and as
a typed unit, and executed by `runProgram` at fuel three:

- `emptyRequest_run` — the executor returns `.int 0` (a kernel reduction);
- `emptyRequest_refines` — `ExecutorRefines` holds at that input (the source
  `.ret` step, terminal uniqueness, fault freedom, no divergence);
- `executorRequestBytes_nil` — `ExecutorRequestBytes … [] 0 0 []` is inhabited;
- `sourceRequestBytes_nil` — `SourceRequestBytes … [] 0 0 []`, which exercises
  the composition rather than restating it.

The zero-row input is the one instantiation: `(encode []).length = 0`, the
zero-length projection is `[]`, and both heaps agree trivially. A non-empty
input would need an executor program that performs the loop's stores; the tree
has no committed term for the loop, and this item does not manufacture one. The
page therefore claims non-vacuity of the predicates and the composition, not a
proved run of the pinned `write_mapping` at a non-empty input.

`executorBytes_of_externStep` is not instantiated at a full `externStep` run
here; the step-level instance belongs to the item that commits a loop term. Its
side condition is discharged at the initialised heap by
`mallocMem_fresh_ne_errnoCell`. Its per-call rendering premise is *not*
witnessed by `vsnprintfPost_underdetermined`: that theorem shows the `vsnprintf`
row has two post-satisfiers with different buffers, so the frozen row is
precisely not a premise-determining row. The premise is satisfiable at a row
whose post fixes both the value and the bytes — for example the `getpid` row,
whose post is `args = [] ∧ v = .int w.pid ∧ w' = w` — where every
post-satisfier gives `v' = .int out.length` and `memBytesEq w'.mem b off out` for
`out` of that length. That instance is an inspection argument, not a kernel
term; the page does not claim it as evidence.

## 7. Checks and kernel receipt

The harness is `bash tests/newuidmap/bridge/serialization/run.sh`; its
`--dumps` mode additionally reads the recorded closure dumps and checks the
admitted `write_mapping` body's shape. The kernel receipt and its supporting
artifacts live in an evidence directory outside the tree, at
`run/sealean-newuidmap/evidence-s3/evidence-s3` under the run root:

```text
census rows: 5
guard rows: 10
axioms: 28
module digest: sha256:bc184c6a51169d2d028cb68cef3c4f7fb4f0f8995d9c6e77e6e15c47689a11b6
```

```text
evidence-s3/proof-receipt.json
evidence-s3/assumptions.txt
evidence-s3/axioms.txt
evidence-s3/axioms-census.json
evidence-s3/module.olean.trace
evidence-s3/build.log
```

The receipt binds `Sealean.Newuidmap.Bridge.Serialization` at source
`bc184c6a51169d2d028cb68cef3c4f7fb4f0f8995d9c6e77e6e15c47689a11b6` (the
committed module bytes), target `Sealean`, toolchain
`leanprover/lean4:v4.35.0`, a fresh whole-module build (`Build completed
successfully (73 jobs).`), and the 28 assumption rows. Its trace is
`module.olean.trace` with sha256
`6c583979689acaf16c8ec70c6ee07b6c53154afd215fc5d07fed250fe07db994`; the build
log's sha256 is
`0fce8ad5d05b355dcdede73949958d1595dff8e0650e223f6a11b87c34d66069`. The
`omp-proof axioms` replay exits 0 with every `excess` list empty.

The axiom census reported by `Check.lean`:

| declaration | axioms |
| --- | --- |
| `seprintfStep_some_iff` | `propext` |
| `bytesAt_length` | `propext` |
| `memBytesEq_memWriteBytes` | `propext`, `Classical.choice`, `Quot.sound` |
| `bytesAt_memWriteBytes` | `propext`, `Classical.choice`, `Quot.sound` |
| `bytesAt_memWriteBytes_disjoint` | `propext`, `Quot.sound` |
| `bytesAt_of_BytesAt` | `propext`, `Quot.sound` |
| `sourceRequestBytes_of_executor` | `propext`, `Classical.choice`, `Quot.sound` |
| `emptyRequest_run` | `propext`, `Classical.choice`, `Quot.sound` |
| `emptyRequest_refines` | `propext`, `Classical.choice`, `Quot.sound` |
| `executorRequestBytes_nil` | `propext`, `Classical.choice`, `Quot.sound` |
| `sourceRequestBytes_nil` | `propext`, `Classical.choice`, `Quot.sound` |
| `vsnprintfPost_underdetermined` | `propext`, `Quot.sound` |
| `externExec_seprintf` | `propext`, `Classical.choice`, `Quot.sound` |
| `externCallExec_seprintf_ne_ok` | `propext`, `Classical.choice`, `Quot.sound` |
| `sStep_seprintf_faults` | `propext`, `Classical.choice`, `Quot.sound` |
| `seprintf_not_a_row` | `propext`, `Classical.choice`, `Quot.sound` |
| `vsnprintf_is_a_row` | `propext`, `Classical.choice`, `Quot.sound` |
| `executorBytes_of_externStep` | `propext`, `Classical.choice`, `Quot.sound` |
| `mallocMem_fresh_ne_errnoCell` | none |
| `ExecutorRefines` (inherited) | `propext`, `Classical.choice`, `Quot.sound` |
| `externStep_post` (inherited) | `propext`, `Classical.choice`, `Quot.sound` |
| `memWriteBytes_cell_self` (inherited) | `propext`, `Classical.choice`, `Quot.sound` |
| `memWriteBytes_cell_out` (inherited) | `propext`, `Quot.sound` |
| `storeScalar_frame` (inherited) | `propext` |
| `loopEncode_from_zero` (inherited) | `propext`, `Classical.choice`, `Quot.sound` |
| `loopEncode_rows` (inherited) | `propext`, `Quot.sound` |
| `bytesAt_writeBytes` (inherited) | `propext`, `Classical.choice`, `Quot.sound` |
| `executorRefines_witness` (inherited) | `propext`, `Classical.choice`, `Quot.sound` |

The module has no `sorry`, no `axiom` declaration and no `native_decide`. The
repository gate is the standard one; on the delivered tree it exits 0:

```sh
~/.elan/bin/lake build && bash tests/checks/axioms.sh && \
  bash tools/check_parser_source.sh --gate
```

## 8. Trusted and excluded

- **Trusted, unchanged.** The 85 frozen extern contracts
  (`Sealean/Semantics/ExternInventory.lean` and its family modules), the
  semantics' own value and memory model, and Clang as the parser that produced
  the recorded Cabs dumps. The `vsnprintf` row is trusted only for the lengths,
  the write footprint and the errno effect it states; its rendering is the
  premise discussed in §5, not a trusted equality.
- **Measured, not trusted.** The admitted `write_mapping` body's formatting-loop
  shape is checked by the harness's admitted-body row: one `for` loop, calls
  naming `seprintf`, the exact `"%lu %lu %lu\n"` literal, and the
  `upper`/`lower`/`count` field arguments in order. That is a shape check, not
  an equivalence proof between the R5 transcription and the IR body; the
  equivalence remains a trusted premise (§8).
- **Excluded, unchanged.** Compiler, binary, ABI, linker and machine-code
  correspondence; kernel application of a mapping; the NSS plugin; live and
  `commonio` store equality; the numeric-login-name correspondence.

## 9. What is not claimed

- That the source relation halts on the formatting loop. It faults at the
  `seprintf` call (`sStep_seprintf_faults`).
- That the executor's run of the real `write_mapping` unit returns, or that it
  performs the loop's calls. No committed term exists to reduce.
- That the frozen `vsnprintf` row determines the rendered bytes
  (`vsnprintfPost_underdetermined` shows it does not).
- That `seprintf` has an extern contract; it is not a row
  (`seprintf_not_a_row`).
- That the request bytes follow without the rendering premise, or that a
  relation between `ObjMem.mem` and the source `Mem` is proved.
- Anything about the loop at a non-empty admitted input from the witness: the
  witness is at `rows = []`.

The one positive unconditional claim is the projection laws of §2; the length
arithmetic of §4 holds for every row under `ULongBounded` and every list under
`RowsBounded`, not for arbitrary `CMapRange` lists. The bridge's gap theorems
are unconditional too, but they are negative facts.

## 10. Reuse and provenance

The module imports `Sealean.Newuidmap.Write`,
`Sealean.C.Source.Admission.Refinement`, `Sealean.C.Source.Admission.Reconcile`,
`Sealean.C.Source.Exec` and `Sealean.Semantics.ExternString`, and opens
`Sealean.C.Source`, `Sealean.C.Source.Admission` and `Sealean.Extern`. It adds
no dependency and no axiom. The inherited statements it cites and their owning
harnesses are listed on [newuidmap-refinement-units.md](newuidmap-refinement-units.md)
§8 and [newuidmap-write.md](newuidmap-write.md); the executor reconciliation is
[newuidmap-semantics-coverage.md](newuidmap-semantics-coverage.md) §4.
