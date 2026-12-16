# SQLite WAL source-level verification record

This page records what the kernel checks about the pinned SQLite 3.55.0 WAL checksum helper and
decoder, and the accepted-prefix scan built over them. It answers three questions in order: which C
bytes were checked; which complete frames can be accepted; and what memory changes when validation
fails. It then lists the theorems, the axiom evidence, the reproduction commands, and the limits of
the claim. The execution theorems are statements about the emitted Lean terms under the
`Sealean.C.Source` semantics, not compiled machine code and not the C source's meaning; the scan
equations and fold laws over `scan`, `extend`, `pages` and `committedFrames` are properties of the
format model. Each theorem holds under its stated admissions.

## 1. Which C bytes were checked

The pinned release is SQLite **3.55.0** at git mirror `65ceee7c97b1ec3db2c2e76a78f3c254abc1d473` and
Fossil `c63252be05c68d554991a6c822b67595ea358916c16f2c27d1c611000e56a985`. The tarball sha256 is
`52ea19ed0b7bf8db7b9423e316567475cfbc0c223a20a55fc756d88d63b6bf2b`; `src/wal.c` is
`baff5a6c5a312412b9efe0895c12fe5e9d4cb3be38cd0bb33ae0e9fc4e250db3` and `src/util.c` is
`a871a2ea2c4a4579ae1f16059ca1a2f3efea729b6bec918f3a1e67bf0b7dcc1d`. The C bytes that enter the Lean
terms are the verbatim projection `c/sqlite/wal_pin.c`: 253 records selected by line span, with the
line mapping in `c/sqlite/source-map.tsv` and the digest closure in `c/sqlite/pins.tsv`.
`docs/planning/wal-source-pin.md` sections 1-3 are the pin authority for the file list, the digests,
the exclusions and the slicing rules. The projected bodies and their helper are:

| Object | Source span | Lines |
|---|---|---:|
| `walChecksumBytes` | `src/wal.c:879-944` | 66 |
| `walDecodeFrame` | `src/wal.c:1027-1085` | 59 |
| `sqlite3Get4byte` | `src/util.c:1763-1784` | 22 |
| `BYTESWAP32` | `src/wal.c:874-877` | 4 |

One ordinary x86-64 little-endian LP64 build is recorded, compiled by
`cc (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0` with `-DNDEBUG`, `SQLITE_BYTEORDER 1234`,
`SQLITE_BIGENDIAN 0` and `SQLITE_LITTLEENDIAN 1`. On that build `sqlite3Get4byte` takes the
`GCC_VERSION` branch that copies four bytes with `memcpy` and returns `__builtin_bswap32`. The
recorded layout has `Wal` 144 bytes, `Wal.hdr` at 72, `WalIndexHdr.aFrameCksum` at 96 (24 bytes into
`WalIndexHdr`), `WalIndexHdr.aSalt` at 104 and `WalIndexHdr.bigEndCksum` at 85. The two page-size
fields are distinct: `Wal.szPage` at 56 is a byte count, while `WalIndexHdr.szPage` at 14 is the
compact on-disk form in which 1 means 65536.

`Sealean/Sqlite/Wal/Program.lean` and `Sealean/Sqlite/Wal/Decoder.lean` read `c/sqlite/wal_pin.c` at
elaboration time with `include_str`, strip comments, select the spans and emit typed terms. The
kernel checks an emitted term's typing (`walChecksum_typed_check`, `walDecoder_typed_check`), a
census of the selected shapes (`walChecksum_census`, `walDecoder_census`), mutation controls
(`walChecksum_mutation_sensitive`, `walDecoder_mutation_sensitive`) and a concrete run of the helper
(`walGet4byte_run`), and then checks the execution theorems over that term. That chain does not
check that elaboration preserves C meaning. The projection is a textual slice of the selected
preprocessor configuration; the libc and compiler contracts behind `memcpy`, `memcmp` and
`__builtin_bswap32`, and the ABI layout, are assumptions. A plain `lake build` does not track the
included file, so elaborating the WAL modules again is what re-reads the pinned bytes.

## 2. Which complete frames can be accepted

A `Frame` is three byte strings: the WAL header it follows (only its first 24 bytes are read), a
24-byte frame header, and a page. The WAL header's magic selects the checksum order: `0x377f0682`
little-endian and `0x377f0683` big-endian; any other magic selects no order and accepts nothing. For
a selected order the candidate pair is the format recurrence over the first eight bytes of the frame
header followed by the page:

```text
frameBytes f = f.hdr.take 8 ++ f.page
candidate order previous f = extend order previous (frameBytes f)
```

`extend` is a left fold of `step` over successive eight-byte groups, with `a' = a + x + b` and
`b' = b + y + a'` modulo `2^32`. A frame is accepted when `guardsHold f` holds and
`candidate order previous f` equals `(decodeFrameHeader f.hdr).checksum`. `guardsHold` is three
conditions: the WAL header's eight salt bytes equal the frame header's eight salt bytes; the decoded
page number is nonzero; and the decoded WAL header's page-size field is nonzero.
`accepts previous f` applies that test at the order the WAL header's magic selects. A zero
database-size field is **not** a guard: it denotes a non-commit frame and such a frame may be
accepted. A checksum match means the frame agrees with the format recurrence; it is not evidence
of authenticity.

The accepted-prefix scan in `Sealean/Sqlite/Wal/Prefix.lean` folds `acceptedBy` through a
caller-supplied finite `List Frame` from a starting pair. An accepted frame is returned and the
running pair becomes its candidate; the first rejected frame ends the scan without being returned,
and the tail is not inspected. `headerSeed order wal` is `extend order ⟨0,0⟩ (wal.take 24)`, and
`committedFrames` is the pure list cut `(fs.reverse.dropWhile (fun f => !isCommitFrame f)).reverse`;
it is not commit processing. The scan's agreement with the format fold is conditional:
`scan_checksum_fold` and `scan_header_fold` require `(frameBytes f).length % 8 = 0` for every
returned frame, and `scan_header_fold` also requires `24 ≤ wal.length`. The decoder rows
`scan_accept_row` and `scan_reject_row` each take one `WalDecoderAdmitted P order previous f m` and
`RecoveryLayout P`. `RecoveryLayout P` is `P.dataBlock = P.frameBlock` and
`P.dataOff = P.frameOff + 24`: the page follows the 24-byte header in one
allocation. There is one admission per call and no heap is threaded across
calls. The successful prefix, its pages, its decoded fields and each frame's
candidate agree with the format fold, and the pair after the prefix is
distinguished from the candidate a late rejection writes.

## 3. What memory changes when validation fails

`walDecodeFrame_correct` gives one final heap for every admitted call, reached by every maximal run
without fault or divergence. Its exit table is:

| Exit | Return | Output cells | Rolling pair at `P.walOff+96/+100` | Frame and page bytes |
|---|---:|---|---|---|
| Salt guard fails | 0 | unchanged | initial previous pair | unchanged |
| Page number zero | 0 | unchanged | initial previous pair | unchanged |
| Context page size zero | 0 | unchanged | initial previous pair | unchanged |
| Guards pass, stored word differs | 0 | unchanged | computed candidate | unchanged |
| Accepted | 1 | big-endian page number, database size | computed candidate | unchanged |

The salt row makes no helper call; the page-number and page-size rows run one four-byte helper call.
A guard-passing checksum mismatch is **not** rolled back: the C body extends `hdr.aFrameCksum` in
place with both helper calls before comparing either stored word, so after a word-A or word-B
mismatch the rolling pair holds the computed candidate. Only an early guard failure leaves the pair
at the initial previous pair. On acceptance the two output cells receive the decoded page number and
database size, both big-endian words.

The helper allocates a four-byte cell per call, so the decoder may allocate between zero and four
fresh four-byte blocks (`m.next ≤ m'.next ≤ m.next + 4`). `WalDecoderFrame` constrains only blocks
live before the call: it preserves their size and writability, gives any fresh block size 4, and
leaves the checked ranges outside the `piPage`/`pnTruncate` stores and, when the checksum ran,
outside the `96..104` checksum pair unchanged. For the checksum helper, `OutsideOutputFrame` is a
final-memory claim: every cell outside the eight-byte output equals the caller's initial cell, and
no transient-write claim is made outside that range.

## 4. Theorems and axioms

**P1 — `walChecksum_correct`** (`Sealean/Sqlite/Wal/Checksum.lean:4228`). For every
`WalChecksumAdmitted native aBlock aOff nByte bytes aIn seed aOutBlock aOutOff m` there is one final
heap, reached by every maximal run of the emitted `walChecksumProg` without fault or divergence; the
two output words are `(extend (orderOfSelector native) seed bytes).a` and `.b`; and
`OutsideOutputFrame` holds. Admission requires `HelperLength nByte` (that is,
`8 ≤ nByte ∧ nByte ≤ 65536 ∧ nByte % 8 = 0`), `bytes.length = nByte`, four-byte alignment, in-bounds
initialized input bytes matching `bytes`, a null `aIn` with the zero seed pair or a nonzero
four-byte-aligned seed pointer whose two words are read from the initial heap (which covers a
separate seed pair and exact aliasing `aIn == aOut`), a writable eight-byte output, and disjoint
input and output. Both selector values cover both serialized orders.
This is the checksum helper, not the decoder.

**P2 — `walDecodeFrame_correct`** (`Sealean/Sqlite/Wal/DecoderProof.lean:7061`). For every
`WalDecoderAdmitted P order previous f m` there is one final heap and one return `r`, reached by
every maximal run of the emitted `walDecoderProg` without fault or divergence; `r = 1` exactly when
`accepts previous f` and `r = 0` otherwise; on acceptance the output cells hold the big-endian page
number and database size and on rejection they are unchanged; the rolling pair is the candidate when
`guardsHold f = true` and the initial previous pair when it is false; frame and page bytes are
preserved; and `WalDecoderFrame` holds. Admission (`DecoderProof.lean:250-295`) states
`24 ≤ wal.length`, a magic that selects the order, a 24-byte frame header, a page length equal to
the decoded page size or a zero page size, a page size that is zero or `HelperLength`, a live
144-byte `Wal` context with the page size at `+56`, the byte-order byte at `+85`, the salt bytes at
`+104..112` and the previous pair at `+96/+100`, writable aligned output cells, and disjointness of
all checked ranges. The heap's next identity is unused and every live block is below it;
`previous.a` and `previous.b` are below `2^32`; the checksum pair at
`P.walOff+96` inside the 144-byte `Wal` context is writable; and the frame-header
cells at `P.frameBlock`/`P.frameOff` match `f.hdr` while the page cells at
`P.dataBlock`/`P.dataOff` match `f.page`. The landed page-size admission is `HelperLength`,
not a powers-of-two predicate:
SQLite's own page sizes are powers of two from 512 to 65536, but the theorem's premise is the
predicate above. Seven exit-row witnesses have their own admitted heaps:
`walDecodeFrame_witness_accept`, `walDecodeFrame_witness_acceptBig`,
`walDecodeFrame_witness_earlySalt`, `walDecodeFrame_witness_pageZero`,
`walDecodeFrame_witness_pageSizeZero`, `walDecodeFrame_witness_mismatchA` and
`walDecodeFrame_witness_mismatchB`.

**P3 — the accepted-prefix scan** (`Sealean/Sqlite/Wal/Prefix.lean:65-652`). The scan equations are
C1 `scan_nil`, C2 `scan_cons_true` and C3 `scan_cons_false`; the prefix and stop laws are C4
`scan_frames_prefix`, C5 `scan_take_frames` and C6 `scan_stop`; the append and fold laws are C7
`scan_append`, C8 `scan_checksum_fold` and C9 `scan_header_fold`; the observation and page laws are
C10 `scan_observe_accepted`, C11 `pages_append` and C12 `scan_pages_prefix`. The commit boundary is
C13 `isCommitFrame_true_iff_dbSize`, C14 `committedFrames_suffix_noncommit`, C15
`committedFrames_last_commit`, C16 `committedFrames_snoc_noncommit`, C17
`committedFrames_snoc_commit` and C18 `committed_pages_decomposition`. The rejection reasons are C19
`acceptedBy_false_cases`. The decoder rows are C20 `scan_accept_row` and C21 `scan_reject_row`; C22
`scan_recovery_layout_witness` supplies a concrete heap and layout, and C23
`scan_multi_frame_late_reject_witness` accepts two frames and rejects a third, with the rejected
candidate distinguished from the pair after the prefix. C24 `committed_pages_of_last_commit`, with
helper `committedFrames_eq_self_of_last_commit`, gives the committed pages of a prefix that ends at
a commit frame. The scan equations, fold laws, page and commit results and the two witnesses are
properties of the format model; C20 and C21 are the execution rows over the emitted decoder.
`scan_observe_accepted` carries its own magic premise, and the decoder rows carry
their admission and `RecoveryLayout` premises.

**Axioms.** `Sealean/Checks.lean` re-elaborates and prints `#print axioms` for the P1, P2 and P3
theorems. Every report names only subsets of `propext`, `Classical.choice` and `Quot.sound`;
`sorryAx` is not allowed. That audit is the evidence, not a per-theorem axiom list.

## 5. Reproduction

A build that starts from zero, or an explicit re-elaboration of the two reader modules, re-reads the
pinned bytes:

```sh
lake build
lake env lean Sealean/Sqlite/Wal/Program.lean
lake env lean Sealean/Sqlite/Wal/Decoder.lean
bash tests/checks/axioms.sh
```

The source pin, its contract and the native reference harness need the pinned SQLite 3.55.0 tree,
and the contract also needs a configured build directory. The fetch, extract and configure steps are
in `docs/planning/wal-source-pin.md` section 5; the scripts never fetch the tree.

```sh
bash tools/wal_source_pin.sh --check --source DIR [--build DIR]
bash c/sqlite/pin_contract.sh --source DIR --build DIR
bash tools/wal_native.sh --source DIR [--tarball PATH] [--cc CC] [--negative]
```

`wal_source_pin.sh --check` without `--build` skips the four generated-header digests and reports
them as skipped, never as passed. `tools/wal_native.sh` compiles `tests/wal/native_reference.c`
against the tracked projection after checking its byte-identical regeneration, the `VERSION` value,
the `src/wal.c` and `src/util.c` digests, and any supplied `--tarball` digest; it does not check the
rest of the `c/sqlite/pins.tsv` closure or the four generated-header digests.
With `--negative` it runs the unmutated control, then mutates the
swapped-loop accumulator line in a temporary copy of the projection and requires the harness to
fail at `cksum-be-56-wrap-b`. None of these commands is part of `lake build`.

## 6. Limits and trust

- The theorems target the emitted Lean terms under the `Sealean.C.Source` semantics, not compiled
  machine code and not the C source's meaning. No compiler, ABI or lowering correspondence is
  claimed.
- No recovery loop, filesystem I/O, index update, transaction application, commit handling, or
  cross-call heap re-admission is modelled or claimed. `committedFrames` is a pure list cut. The
  caller's prior header validation and completed reads are premises, not theorems about the 32-byte
  header checksum or about a file.
- The readers are trusted: the kernel checks the emitted term's typing and shape controls and the
  execution theorems over it, not that elaboration preserves C meaning. The projection is a textual
  slice, and the selected preprocessor branches are those recorded in the pin.
- `pointerOrder` in `Sealean/C/Source/Exec.lean` orders two pointers in one live
  block by offset only when both offsets lie in the allocation's extent (`[0,
  size]`, one past included), and faults `undefinedValue` for a dead block, an
  out-of-extent offset, or a cross-block pair. P1 is sound on its admitted
  domain because each compared pair lies in one bounded admitted block: the
  admission and loop invariants supply liveness and both offsets' in-extent
  facts. P2 does not compare pointers.
- The libc and builtin contracts behind `memcpy`, `memcmp` and `__builtin_bswap32`, and the recorded
  ABI layout, are assumptions rather than proved facts.
- The native harness corroborates the emitted terms against stock compilation of the projection. It
  is not part of the kernel claim.
