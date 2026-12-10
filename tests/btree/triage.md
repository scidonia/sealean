# Btree decoder native check

The model column of this record is fixed by kernel theorems in
`Sealean/Sqlite/Btree/SafetyProof.lean`; the C column is the pinned projection
`c/sqlite-btree/btree_pin.c` compiled by `tests/btree/native_probe.c` and driven
by `tools/btree_native.sh`. The base revision is
`f989a9d6d86d40d49147a9aff82bab2ef7e2f211`. The measured tree is the tip
`fd2015fad3ffb2e02a45b1928466f778b9693d85` above it: its four C-side paths are
byte-identical to the base, and the intervening commits change only the Lean
model, its fixture theorems and its checks. The projection digest under test is
`212c22468ad34f5ff8e4bdb730073651f42c64c010a2ecdcb7635a1488edd11e`.

## Invocation

```
nix shell nixpkgs#gcc -c bash -c 'bash tools/btree_native.sh --cc gcc --negative'
```

The exact 512-byte allocation report was captured with the same probe and
flags:

```
nix shell nixpkgs#gcc -c bash -c 'gcc -std=c11 -Wall -Wextra -Werror \
  -Wno-unused-function -O1 -g -fsanitize=address,undefined \
  -static-libasan -static-libubsan -fno-omit-frame-pointer -DNDEBUG \
  -I c/sqlite-btree -DBTREE_EXACT_ALLOC tests/btree/native_probe.c \
  -o /tmp/s3-exact && \
  ASAN_OPTIONS=detect_leaks=0:abort_on_error=0:symbolize=1 \
  UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1 \
  /tmp/s3-exact lookahead > /tmp/s3-exact.out 2> /tmp/s3-exact.err'
```

The route is also pinned by its behavior contract:

```
nix shell nixpkgs#gcc -c bash -c 'bash tests/btree/native_witness_contract.sh --cc gcc'
```

With the pinned SQLite 3.55.0 tree at `/tmp/sqlite-pin-c1/sqlite-pin-c1`:

```
nix shell nixpkgs#gcc -c bash -c 'bash tools/btree_native.sh \
  --source /tmp/sqlite-pin-c1/sqlite-pin-c1 --cc gcc --negative'
bash tools/btree_source_pin.sh --check --source /tmp/sqlite-pin-c1/sqlite-pin-c1
```

Compiler: `gcc (GCC) 15.3.0`. Sanitizer runtime: `libasan`/`libubsan`
statically linked from the same GCC 15.3.0 toolchain
(`btree: sanitizer runtime static`).

## Observed rows

The route without a source pin exits 0 and prints:

```
PASS B1_projection_digest
btree: compiler gcc (GCC) 15.3.0
btree: sanitizer runtime static
PASS B2_compile
btree: bounds maxLeaf 477 minLeaf 39 maxLocal 102 minLocal 39
btree: case leaf-table-ok ok
btree: case bad-flag corrupt
btree: case ncell-overflow corrupt
btree: case cell-pointer-below-first corrupt
btree: case cell-pointer-above-last corrupt
btree: case cell-size-overruns corrupt
btree: case interior-child ok
btree: case cell-pointer-unchecked ok
btree: size page8100 131
btree: case page8100 corrupt
btree: size page8001 4
btree: case page8001 ok
btree: size floor 4
btree: case floor ok
btree: case lookahead corrupt
PASS B3_bounds
PASS B4_decode_cases
PASS B5_page8100
PASS B6_page8001
PASS B7_floor
PASS B8_lookahead_pager
btree: bounds maxLeaf 477 minLeaf 39 maxLocal 102 minLocal 39
btree: case exact-good ok
PASS B9_exact_good_control
btree: asan exact-lookahead heap-buffer-overflow READ of size 1 512-byte region
PASS B10_lookahead_exact_asan
FAIL B8_lookahead_pager: the mutated projection accepts the lookahead page
PASS B11_negative
btree: 11 passed, 0 failed
```

The `FAIL B8_lookahead_pager` line is the mutant's row; the control binary passed
every row, and the mutation (`if( pc+sz>usableSize ){` to
`if( pc+sz>usableSize+8 ){`) changed only the lookahead verdict. The route prints
`btree: asan exact-lookahead heap-buffer-overflow READ of size 1 512-byte region`
after `PASS B9_exact_good_control` and before `PASS B10_lookahead_exact_asan`,
summarising the exact-lookahead sanitizer report.

The route with `--source` exits 0 and prints the same rows with `B0_source_pin`
first, the control rows unchanged, and the final count `12`:

```
PASS B0_source_pin
PASS B1_projection_digest
btree: compiler gcc (GCC) 15.3.0
btree: sanitizer runtime static
PASS B2_compile
btree: bounds maxLeaf 477 minLeaf 39 maxLocal 102 minLocal 39
btree: case leaf-table-ok ok
btree: case bad-flag corrupt
btree: case ncell-overflow corrupt
btree: case cell-pointer-below-first corrupt
btree: case cell-pointer-above-last corrupt
btree: case cell-size-overruns corrupt
btree: case interior-child ok
btree: case cell-pointer-unchecked ok
btree: size page8100 131
btree: case page8100 corrupt
btree: size page8001 4
btree: case page8001 ok
btree: size floor 4
btree: case floor ok
btree: case lookahead corrupt
PASS B3_bounds
PASS B4_decode_cases
PASS B5_page8100
PASS B6_page8001
PASS B7_floor
PASS B8_lookahead_pager
btree: bounds maxLeaf 477 minLeaf 39 maxLocal 102 minLocal 39
btree: case exact-good ok
PASS B9_exact_good_control
btree: asan exact-lookahead heap-buffer-overflow READ of size 1 512-byte region
PASS B10_lookahead_exact_asan
FAIL B8_lookahead_pager: the mutated projection accepts the lookahead page
PASS B11_negative
btree: 12 passed, 0 failed
```

The source-pin check exits 0 and prints:

```
PASS manifest header
PASS manifest structure
PASS pinned VERSION
PASS pinned src/btree.c
PASS pinned src/btree.h
PASS pinned src/btreeInt.h
PASS pinned src/pager.h
PASS pinned src/sqlite.h.in
PASS pinned src/sqliteInt.h
PASS pinned src/util.c
PASS pinned src/vdbe.h
PASS pinned src/vdbeInt.h
PASS pinned src/vdbeaux.c
PASS cross-manifest: 7 shared rows agree with c/sqlite/pins.tsv
PASS map header
PASS map invariant 1: out_line 1..945 dense and ascending
PASS map invariant 2: one contiguous block per span in table order
PASS map invariant 4: every file is a pinned translation unit
PASS map invariant 3: every projection line equals its source line
PASS projection: 945 records, span table and checked-in map re-derivations agree
PASS map: byte-identical regeneration
PASS version: VERSION contains 3.55.0
22 passed, 0 failed
```

### Route behavior contract

`tests/btree/native_witness_contract.sh` drives the route
`bash tools/btree_native.sh --cc gcc --negative` and asserts over that route's
report alone. These rows are the contract's own, not the route's rows above;
the contract exits 0:

```
PASS H1 pager-shaped report
PASS H2 negative control
2 passed, 0 failed
```

## Observed sanitizer report

The exact-lookahead probe exits 1 and writes the report below. The process id,
the heap addresses and the code addresses change on every run; the frames, the
region size and the faulting offset are stable.

```
=================================================================
==31552==ERROR: AddressSanitizer: heap-buffer-overflow on address 0x7711259e0280 at pc 0x5a3804f8d67e bp 0x7ffcca235860 sp 0x7ffcca235858
READ of size 1 at 0x7711259e0280 thread T0
    #0 0x5a3804f8d67d in cellSizePtrTableLeaf c/sqlite-btree/btree_pin.c:631
    #1 0x5a3804f8e3fd in btreeCellSizeCheck c/sqlite-btree/btree_pin.c:746
    #2 0x5a3804f8f229 in btreeInitPage c/sqlite-btree/btree_pin.c:799
    #3 0x5a3804f8f229 in decode_row tests/btree/native_probe.c:158
    #4 0x5a3804f91739 in main tests/btree/native_probe.c:204
    #5 0x79c12662b284 in __libc_start_call_main (/nix/store/pagq7gjgxqbi09g0091x2cxwq2kwxyx8-glibc-2.42-103/lib/libc.so.6+0x2b284) (BuildId: f625956bffe1ccd05812ec0c6c7ce167558cf0be)
    #6 0x79c12662b337 in __libc_start_main@GLIBC_2.2.5 (/nix/store/pagq7gjgxqbi09g0091x2cxwq2kwxyx8-glibc-2.42-103/lib/libc.so.6+0x2b337) (BuildId: f625956bffe1ccd05812ec0c6c7ce167558cf0be)
    #7 0x5a3804e4c3c4 in _start (/tmp/s3-exact+0x143c4)

0x7711259e0280 is located 0 bytes after 512-byte region [0x7711259e0080,0x7711259e0280)
allocated by thread T0 here:
    #0 0x5a3804f2db4b in malloc (/tmp/s3-exact+0xf5b4b)
    #1 0x5a3804f91698 in setup_alloc tests/btree/native_probe.c:65
    #2 0x5a3804f91698 in main tests/btree/native_probe.c:199
    #3 0x79c12662b284 in __libc_start_call_main (/nix/store/pagq7gjgxqbi09g0091x2cxwq2kwxyx8-glibc-2.42-103/lib/libc.so.6+0x2b284) (BuildId: f625956bffe1ccd05812ec0c6c7ce167558cf0be)
    #4 0x79c12662b337 in __libc_start_main@GLIBC_2.2.5 (/nix/store/pagq7gjgxqbi09g0091x2cxwq2kwxyx8-glibc-2.42-103/lib/libc.so.6+0x2b337) (BuildId: f625956bffe1ccd05812ec0c6c7ce167558cf0be)
    #5 0x5a3804e4c3c4 in _start (/tmp/s3-exact+0x143c4)

SUMMARY: AddressSanitizer: heap-buffer-overflow c/sqlite-btree/btree_pin.c:631 in cellSizePtrTableLeaf
Shadow bytes around the buggy address:
  0x7711259e0000: fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa
  0x7711259e0080: 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00
  0x7711259e0100: 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00
  0x7711259e0180: 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00
  0x7711259e0200: 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00
=>0x7711259e0280:[fa]fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa
  0x7711259e0300: fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa
  0x7711259e0380: fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa
  0x7711259e0400: fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa
  0x7711259e0480: fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa
  0x7711259e0500: fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa
Shadow byte legend (one shadow byte represents 8 application bytes):
  Addressable:           00
  Partially addressable: 01 02 03 04 05 06 07 
  Heap left redzone:       fa
  Freed heap region:       fd
  Stack left redzone:      f1
  Stack mid redzone:       f2
  Stack right redzone:     f3
  Stack after return:      f5
  Stack use after scope:   f8
  Global redzone:          f9
  Global init order:       f6
  Poisoned by user:        f7
  Container overflow:      fc
  Array cookie:            ac
  Intra object redzone:    bb
  ASan internal:           fe
  Left alloca redzone:     ca
  Right alloca redzone:    cb
==31552==ABORTING
```

## Fixtures

The pager-shaped allocation is `malloc(512 + 8 + sizeof(MemPage))`, that is
`malloc(656)`: the page image at offset 0, the 8-byte `PgHdr1` prefix at 512,
the `MemPage` at 520, and `mp->aData` at the allocation start. The model page
`pagerLookaheadPage` records the same shape as `slack = 144` (`8 + 136`). The
exact allocation is `malloc(512)` with a separate `MemPage`.

| Fixture | Model theorem and verdict | C verdict and extent | Sanitizer | Classification |
| --- | --- | --- | --- | --- |
| `page8100` (pointer 400, `81 00 00`) | `page8100_oversize`: `.error .oversizeCell`; the payload varint is 128, so the size is 131 and `400 + 131 > 512` | pager: `corrupt`; size 131 | none | closed: big-endian varint plus the size guard |
| `page8001` (pointer 400, `80 01 00`) | `page8001_admitted`: `ok`, cell `(400, 4)`, `varintReads [(400, 2), (402, 1)]` | pager: `ok`; size 4 (payload varint 1, key 1 byte) | none | closed: big-endian varint plus the size guard |
| `floorPage` (pointer 504, `00 00`) | `floorPage_admitted`: `ok`, cell `(504, 4)`, `varintReads [(504, 1), (505, 1)]`; the parse sum 2 is clamped to 4 | pager: `ok`; size 4 (the four-byte floor raises 2 to 4) | none | closed: the four-byte clamp |
| `pagerLookaheadPage` (pointer 508, four `0x80`, 144 overrun bytes) | `pagerLookahead_rejected`: `getVarint 508 = some (0, 5)`; `varintReadExtent 508 = (508, 5)`; `508 + 5 ≤ bytes.length` (656); `pageSize 512 < 508 + 5`; `decode = .error .oversizeCell` | pager: `corrupt`; extent 6 (four in-page continuation bytes, the terminating byte at 512, the key byte at 513); `508 + 6 > 512` | none | closed: recorded overrun, rejected at the size guard |
| `lookaheadPage` (pointer 508, four `0x80`, exact 512 bytes) | `lookaheadPage_rejected`: `getVarint 508 = none`; `varintReadExtent 508 = (508, 5)`; `bytes.length 512 < 508 + 5`; `decode = .error .varintOverflow` | pager: the same image with an overrun byte is `corrupt` (previous row); under an exact 512-byte allocation the probe faults | exact: `heap-buffer-overflow`, `READ of size 1` at offset 512; pager: none | closed: the attempted read is identified and refused |
| `nineBytePage` (pointer 200, eight `0x80` then `0x00` at 208, key at 209) | `nineBytePage_admitted`: `ok`, cell `(200, 10)`, `varintReads [(200, 9), (209, 1)]`; the read set contains `(200, 9)` | no separate route row; `sqlite3GetVarint` consumes the same nine bytes (`btree_pin.c:214-246`) | none | closed: the nine-byte extent is recorded |
| `interiorPage` (pointer 504, cell at 12, `00` at 508) | `interiorPage_admitted`: `ok`, cell `(504, 5)`, `varintReads [(508, 1)]` | pager: `interior-child ok`; extent 5 | none | bounded: the non-leaf pointer bound, below |
| `leaf-table-ok` control (pointer 504, payload length 2) | `goodPage_admitted`: `ok`; `goodDecoded` is the cell `(504, 4)` | exact: `exact-good ok`, exit 0; pager: `ok` | none | control |

The lookahead extent is derived, not printed: five payload-varint bytes plus
one key byte. Any terminator after the four `0x80` bytes still leaves
`pIter - pCell ≥ 6`, so `508 + nSize ≥ 514 > 512` and the corrupt verdict is
content-independent. The pager shape places the prefix's first byte
(`PgHdr1.isBulkLocal = 0`) at `aData[512]`.

The eight decoder cases behave as pinned: `leaf-table-ok ok`, `bad-flag
corrupt`, `ncell-overflow corrupt`, `cell-pointer-below-first corrupt`,
`cell-pointer-above-last corrupt`, `cell-size-overruns corrupt`,
`interior-child ok`, and `cell-pointer-unchecked ok`. The last is the
affirmative control that the corruption comes from `btreeCellSizeCheck`, not
from `decodeFlags`.

## Closed model gaps

### The varint byte order

`getVarintGo` (`Sealean/Sqlite/Btree/Safety.lean:117-129`) reads big-endian
base-128, the first byte most significant, matching `sqlite3GetVarint`
(`c/sqlite-btree/btree_pin.c:214-246`). The two-byte flip is the kernel theorem
`getVarint_page8100_page8001`: `0x81 0x00` is 128 and `0x80 0x01` is 1. The
consequence is the two rows above: `page8100` is rejected at the size guard
(`page8100_oversize`) where it was previously admitted, and `page8001` is
admitted at size 4 (`page8001_admitted`) where it was previously rejected. Both
agree with the reader.

### The lookahead read set and the pager overrun

`Page` records the pager's overrun allocation as `slack`
(`Safety.lean:68`) and states `pageSize + slack ≤ bytes.length`
(`Safety.lean:73`); `readByte` is bounded by `bytes.length`
(`Safety.lean:90-91`), so a pager-shaped page may read into its recorded overrun
area. The nine-byte walk is lazy: `getVarintGo` reads at most nine positions and
stops at the terminator, `getVarint` refuses a walk whose success would leave
the allocation, and `varintReadExtent` records the width the walk attempted
even when it refuses (`Safety.lean:117-155`). Every admitted cell's varint
extents are carried in `CellInfo.varintReads` and repeated in `Decoded.reads`,
so `Decoded.reads` is the header extents, the pointer array, each cell extent
and each varint extent.

The three rows follow. `nineBytePage_admitted` records the nine-byte extent
`(200, 9)`. `pagerLookahead_rejected` records `(508, 5)`: the walk reads the
overrun byte at 512, terminates with value 0, `508 + 5 ≤ 656`, and the cell
size 6 is refused by the size guard, matching the reader's `corrupt` under the
pager allocation. `lookaheadPage_rejected` records the same attempted extent on
an exact 512-byte buffer, where `readByte` returns `none` at 512, the varint is
refused and the decode reports `.varintOverflow`; `512 < 508 + 5` is exactly
the offset-512 `READ of size 1` in the sanitizer report above. The model
identifies the read and does not perform it, so the exact allocation carries no
out-of-buffer access in the model.

### The four-byte floor

The two parse functions clamp `nSize` to at least four
(`c/sqlite-btree/btree_pin.c:440,479`), and the model applies the same clamp in
the leaf kinds of `computeCell`. `floorPage_admitted` records the cell
`(504, 4)`: the parse sum is 2 and the clamp raises it to 4, matching the
reader's size 4. No admission changes, because the pointer guard already gives
`pc ≤ usable - 4`.

## Bounded items

Each item below is a limit of the stated claim, recorded rather than modelled.
None is a C bug, and the C side is unchanged.

- **The non-leaf pointer bound.** `btreeCellSizeCheck` bounds a cell pointer by
  `usableSize - 4` and, on a non-leaf page, by one less
  (`c/sqlite-btree/btree_pin.c:734,737`). The model admits the pointer
  `usable - 4` on an interior page. The admitted set does not grow: both
  interior kinds return a size of at least five (`interiorCell_nSize_ge_five`),
  so such a pointer fails the size guard anyway, and the admitted
  five-byte interior cell is the reader's `interior-child ok` shape
  (`interiorPage_admitted`). If a later change lets an interior cell size fall
  below five, the bound must be added or the claim restated.
- **The payload varint's 32-bit truncation.** The reader masks the payload to
  32 bits (`if( nPayload>=0x80 ){ … nPayload &= 0xffffffff; }`,
  `btree_pin.c:386`); the model keeps the full `Nat`. For a payload varint of
  `2 ^ 32` or more the local-payload split and the cell size can differ. No
  cell-size correspondence is claimed.
- **The size-only scan's ninth-byte skip.** `cellSizePtrTableLeaf` reads eight
  bytes and then skips the ninth without reading it, while the model's
  value-reading varint reads all nine. On an admitted cell the difference is
  bounded by the cell extent, so it cannot produce an out-of-allocation read;
  `nineBytePage_admitted` records the model's nine-byte read rather than the
  scan's eight.
- **The mmap page path.** The page images here come from `malloc`; the mmap
  path has its own allocation shape and is untested. It stays outside the
  stated buffer contract.
- **`payloadOff` is not the reader's `pPayload`.** For `intKeyLeaf` the model's
  `payloadOff = cell + n1` points at the key varint, not at the first payload
  byte. No theorem uses it; correcting the arithmetic is separate from the
  decoder correspondence.

`get2byteAligned` is an aligned two-byte load and the model reads two bytes;
`aCellIdx = aData + childPtrSize + 8` with `childPtrSize ∈ {0, 4}` keeps the
load two-byte aligned, so there is no alignment fault.

## Verdict

No C bug appears in the pinned checked reader under the pager-shaped
allocation, and the recorded decoder cases behave as the source pin describes.
On every recorded row the model column now agrees with the C column: the
two-byte varint flip, the size guard, the four-byte clamp, the nine-byte read
extent, the pager-shaped lookahead and the exact-512 refusal all match the
reader or the sanitizer report, with the interior pointer bound, the payload
truncation, the ninth-byte skip, the mmap path and `payloadOff` recorded as
bounded items.

## Claim boundary

`DecodeSafetyClaim` is a model statement under the admissions and trust
boundaries stated in `Sealean/Sqlite/Btree/Safety.lean`. It makes no claim
about a compiled binary, an ABI, a particular allocator, concurrency, the mmap
page path, or attacker reachability. The full record of the claim, the model
gaps and the trust boundaries is [docs/safety.md](../../docs/safety.md).

## Follow-ups

- Revisit the non-leaf pointer bound if an interior cell's size can drop below
  five: add the extra `- 1` bound or restate the claim.
- Leave the mmap page path outside the stated buffer contract until it has its
  own allocation shape and measurement.
- Keep the payload varint's 32-bit truncation and the size-only scan's
  ninth-byte skip recorded, not modelled, unless a cell-size correspondence is
  claimed.
- Correct `payloadOff` to point at the first payload byte in a separate change;
  no theorem depends on its current value.
