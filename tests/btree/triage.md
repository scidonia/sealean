# Btree decoder native check

The model side of this record is fixed by kernel theorems in
`Sealean/Sqlite/Btree/SafetyProof.lean`; the C side is the pinned projection
`c/sqlite-btree/btree_pin.c` compiled by `tests/btree/native_probe.c` and driven
by `tools/btree_native.sh`. The measured tree is the base revision
`2b052f2464b204670df8af3415f29b22762c5024` together with the probe, the script,
the proof module `Sealean/Sqlite/Btree/SafetyProof.lean` that fixes the model
column, and this record. The projection digest under test is
`212c22468ad34f5ff8e4bdb730073651f42c64c010a2ecdcb7635a1488edd11e`.

## Invocation

```
nix shell nixpkgs#gcc -c bash -c 'bash tools/btree_native.sh --cc gcc --negative'
```

The exact lookahead report was captured with the same probe and flags:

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

Compiler: `gcc (GCC) 15.3.0`. Sanitizer runtime: `libasan`/`libubsan`
statically linked from the same GCC 15.3.0 toolchain
(`btree: sanitizer runtime static`).

## Observed rows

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

### Route behavior contract

`tests/btree/native_witness_contract.sh` drives the route
`bash tools/btree_native.sh --cc gcc --negative` and asserts over that route's
report alone. These rows are the contract's own, not the route's rows above:

```
PASS H1 pager-shaped report
PASS H2 negative control
2 passed, 0 failed
```

## Observed sanitizer report

The exact-lookahead probe exits 1 and writes:

```
=================================================================
==8830==ERROR: AddressSanitizer: heap-buffer-overflow on address 0x727aefde0280 at pc 0x5c98f951d67e bp 0x7fff646e9f10 sp 0x7fff646e9f08
READ of size 1 at 0x727aefde0280 thread T0
    #0 0x5c98f951d67d in cellSizePtrTableLeaf c/sqlite-btree/btree_pin.c:631
    #1 0x5c98f951e3fd in btreeCellSizeCheck c/sqlite-btree/btree_pin.c:746
    #2 0x5c98f951f229 in btreeInitPage c/sqlite-btree/btree_pin.c:799
    #3 0x5c98f951f229 in decode_row tests/btree/native_probe.c:158
    #4 0x5c98f9521739 in main tests/btree/native_probe.c:204
    #5 0x752af0a2b284 in __libc_start_call_main (/nix/store/pagq7gjgxqbi09g0091x2cxwq2kwxyx8-glibc-2.42-103/lib/libc.so.6+0x2b284) (BuildId: f625956bffe1ccd05812ec0c6c7ce167558cf0be)
    #6 0x752af0a2b337 in __libc_start_main@GLIBC_2.2.5 (/nix/store/pagq7gjgxqbi09g0091x2cxwq2kwxyx8-glibc-2.42-103/lib/libc.so.6+0x2b337) (BuildId: f625956bffe1ccd05812ec0c6c7ce167558cf0be)
    #7 0x5c98f93dc3c4 in _start (/tmp/s3-exact+0x143c4)

0x727aefde0280 is located 0 bytes after 512-byte region [0x727aefde0080,0x727aefde0280)
allocated by thread T0 here:
    #0 0x5c98f94bdb4b in malloc (/tmp/s3-exact+0xf5b4b)
    #1 0x5c98f9521698 in setup_alloc tests/btree/native_probe.c:65
    #2 0x5c98f9521698 in main tests/btree/native_probe.c:199
    #3 0x752af0a2b284 in __libc_start_call_main (/nix/store/pagq7gjgxqbi09g0091x2cxwq2kwxyx8-glibc-2.42-103/lib/libc.so.6+0x2b284) (BuildId: f625956bffe1ccd05812ec0c6c7ce167558cf0be)
    #4 0x752af0a2b337 in __libc_start_main@GLIBC_2.2.5 (/nix/store/pagq7gjgxqbi09g0091x2cxwq2kwxyx8-glibc-2.42-103/lib/libc.so.6+0x2b337) (BuildId: f625956bffe1ccd05812ec0c6c7ce167558cf0be)
    #5 0x5c98f93dc3c4 in _start (/tmp/s3-exact+0x143c4)

SUMMARY: AddressSanitizer: heap-buffer-overflow c/sqlite-btree/btree_pin.c:631 in cellSizePtrTableLeaf
Shadow bytes around the buggy address:
  0x727aefde0000: fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa
  0x727aefde0080: 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00
  0x727aefde0100: 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00
  0x727aefde0180: 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00
  0x727aefde0200: 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00
=>0x727aefde0280:[fa]fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa
  0x727aefde0300: fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa
  0x727aefde0380: fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa
  0x727aefde0400: fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa
  0x727aefde0480: fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa
  0x727aefde0500: fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa fa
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
==8830==ABORTING
```

## Fixtures

The pager-shaped allocation is `malloc(512 + 8 + sizeof(MemPage))`: the page
image at offset 0, the 8-byte `PgHdr1` prefix at 512, the `MemPage` at 520, and
`mp->aData` at the allocation start. The exact allocation is `malloc(512)` with
a separate `MemPage`.

| Fixture | Model theorem and verdict | C verdict and extent | Sanitizer | Classification |
| --- | --- | --- | --- | --- |
| `page8100` (pointer 400, `81 00 00`) | `page8100_admitted`: `ok`, cell `(400, 4)` | pager: `corrupt`; extent 131 (payload varint 128, key 1 byte, `128+3`) | none | model/reader gap: varint endianness |
| `page8001` (pointer 400, `80 01 00`) | `page8001_oversize`: `.error .oversizeCell` | pager: `ok`; extent 4 (payload varint 1, key 1 byte, `1+3`) | none | model/reader gap: varint endianness |
| `floorPage` (pointer 504, `00 00`) | `floorPage_admitted`: `ok`, cell `(504, 2)` | pager: `ok`; extent 4 (the four-byte floor raises 2 to 4) | none | known model omission: four-byte floor |
| `lookaheadPage` (pointer 508, `80 80 80 80`) | `lookaheadPage_rejected`: `.error .varintOverflow` | pager: `corrupt`; extent 6 (four in-page continuation bytes, terminating byte at 512, key byte at 513); `508+6 = 514 > 512` | exact: `heap-buffer-overflow`, `READ of size 1`; pager: none | model/reader gap: unlogged lookahead |
| `leaf-table-ok` control (pointer 504, `02 00`) | `goodPage` shape (`Safety.lean`): `ok` | exact: `ok`, exit 0 | none | control |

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

## Findings

### Model omission: varint endianness

`decodeVarintAux` (`Sealean/Sqlite/Btree/Safety.lean:103-114`) is little-endian
base-128; the pinned `sqlite3GetVarint` is big-endian base-128. The kernel
witness `varint_little_endian_witness` fixes the model reading, and rows
`page8100`/`page8001` show the two directions: the model admits while the
reader rejects, and the model rejects while the reader admits. Neither is a
subset of the other for multi-byte varints. `DecodeSafetyClaim` remains true of
the model, but it is not a value or cell-size correspondence claim about the C
decoder. Classification: model/reader gap, not a C bug. A faithful model needs a
big-endian varint in `Safety.lean`; the C reader is not changed.

### Model/reader gap: the unlogged lookahead

`Decoded.reads` logs admitted extents only. `getVarint`'s nine-byte lookahead
is not logged, and `Page.hlen` states only `pageSize ≤ bytes.length`. The
pcache line is `szPage + ROUND8(sizeof(PgHdr1)) + szExtra` (`src/pcache1.c:819`):
the `PgHdr1` sits immediately after the page image, with
`aData[pageSize]` its first byte (`isBulkLocal = 0` for a page from
`pcache1AllocPage`), and the `MemPage` is the extra region after it
(`src/pcache1.c:485-488`). The lookahead therefore stays inside the pager's
allocation: the varint terminates at `aData[pageSize]` and the extent is 6, so
`508 + 6 > 512` rejects. Under an exact 512-byte allocation the same read is a
heap-buffer-overflow, which the route reports after `PASS B9_exact_good_control`
and before `PASS B10_lookahead_exact_asan` as
`btree: asan exact-lookahead heap-buffer-overflow READ of size 1 512-byte region`,
as the report above shows for `cellSizePtrTableLeaf`.

The exact-size shape is not the pager's allocation. This is an access-level
finding about the model's understated read set and its `hlen`, which does not
account for `ROUND8(sizeof(PgHdr1)) + szExtra`; it is not a C bug. The mmap page
path is untested and outside the model's stated buffer contract, and no claim
is made about it.

### Known model omission: the four-byte floor

`floorPage` has model extent 2 and reader extent 4: the pinned parse functions
clamp `nSize` to at least four (`src/btree.c:1368,1407`). There is no admission
change, because the pointer guard already gives `pc ≤ usable - 4`
(`btree_pin.c:734`), so `pc + 4 ≤ usable`. Not a C finding.

### Non-findings

`get2byteAligned` is an aligned two-byte load and the model reads two bytes;
`aCellIdx = aData + childPtrSize + 8` with `childPtrSize ∈ {0, 4}` keeps the
load two-byte aligned, so there is no alignment fault. The C payload varint's
32-bit truncation (`nPayload &= 0xffffffff`, `btree_pin.c:386`) is a separate
arithmetic detail, not a finding and not a row.

### Verdict

No C bug appears in the pinned checked reader under the pager-shaped
allocation, and the recorded decoder cases behave as the source pin describes.
The divergences are on the model side: the varint byte order and the
unlogged lookahead.

## Claim boundary

`DecodeSafetyClaim` is a model statement under the admissions and trust
boundaries stated in `Sealean/Sqlite/Btree/Safety.lean`. It makes no claim
about a compiled binary, an ABI, a particular allocator, concurrency, the mmap
page path, or attacker reachability. The full record of the claim, the model
gaps and the trust boundaries is [docs/safety.md](../../docs/safety.md).

## Follow-ups

- Read the payload and key varints big-endian in the model, matching
  `sqlite3GetVarint`.
- Record the varint lookahead in `Decoded.reads`, or admit the pager's extra
  bytes in `Page`, so the read set reflects the nine-byte walk.
- Leave the mmap page path outside the stated buffer contract until it has its
  own allocation shape and measurement.
