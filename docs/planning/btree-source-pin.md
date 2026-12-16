# SQLite 3.55.0 btree page and record source pin

This page is the normative record of the source pin behind the SeaLean SQLite
btree work. It names the pinned release and its digests, one x86-64
little-endian LP64 build, the verbatim projection and its line mapping, the
recorded page/record field layout, the projected decoder's accept/reject
behaviour on hand-built adversarial pages, the commands that regenerate and
check all of it, and the limits of the claim. The tracked artifacts are
`c/sqlite-btree/pins.tsv`, `c/sqlite-btree/btree_pin.c`,
`c/sqlite-btree/source-map.tsv`, `c/sqlite-btree/layout_probe.c` and
`tools/btree_source_pin.sh`; the behavior contract is
`c/sqlite-btree/pin_contract.sh`.

No SQLite source tree, tarball or generated header is committed. The only
upstream bytes in the repository are the 945 projected records and their line
mapping; the tree is fetched, not redistributed.

## 1. Pinned source

- Release: SQLite **3.55.0** (`VERSION` contains `3.55.0`).
- Fossil check-in: `c63252be05c68d554991a6c822b67595ea35891616f2c27d1c611000e56a985`.
- Tarball sha256: `52ea19ed0b7bf8db7b9423e316567475cfbc0c223a20a55fc756d88d63b6bf2b`.
- `src/btree.c` sha256: `76b6da9171883bf875c56db93cf373d14611dcb4b36c092f14f994c375a3164f`.

`c/sqlite-btree/pins.tsv` pins the closure by sha256. Its schema is `role`,
`root`, `path`, `sha256`, tab-separated, `pinned` rows only; rows are sorted
by `(role, path)` under `LC_ALL=C`:

```text
role	root	path	sha256
pinned	source	VERSION	8466196bede65246c9aa49aa483c5ccf9736911e78d2f45d1d3646080a06999e
pinned	source	src/btree.c	76b6da9171883bf875c56db93cf373d14611dcb4b36c092f14f994c375a3164f
pinned	source	src/btree.h	2b8e38729097808f00a0513723387d059fe1493d05d89a3cbd98b5faeec7b75b
pinned	source	src/btreeInt.h	903f2d3ba81ea9cba1dbb6fafef824688adef56a8b4d0fe7a8411261c2b4910e
pinned	source	src/pager.h	dd71356ea0978be3a2eec25bb2c44b1378630a1e1a63c511ee6697fa3e620f62
pinned	source	src/sqlite.h.in	233c02ba68bc9a5a357bf41fa058312ff1eb61dae94f90b4e55a003a6b52cc04
pinned	source	src/sqliteInt.h	6f1a1f5e7122de364df438fe30e90d6dea20776a4c1aa0e9ccd91f452a592b7f
pinned	source	src/util.c	a871a2ea2c4a4579ae1f16059ca1a2f3efea729b6bec918f3a1e67bf0b7dcc1d
pinned	source	src/vdbe.h	22f6526090a843f930bbc359409c2559c7fe23a195849fd0037b8094024d2bcc
pinned	source	src/vdbeInt.h	ee68507d00f4c465ae7b7a344b3017b548e0a1df18e621ea132552c002480936
pinned	source	src/vdbeaux.c	4374924d97113d63722287d0698f10b79125adfbafc8ab99f1cfe7b5e41f06f7
```

All eleven files are read under the supplied source directory. Seven rows are
also pinned by `c/sqlite/pins.tsv` (`VERSION`, `src/btree.h`, `src/pager.h`,
`src/sqlite.h.in`, `src/sqliteInt.h`, `src/util.c`, `src/vdbe.h`) and the two
manifests agree on every shared digest. The projection is a curated selection
rather than a compiled translation unit that reads generated headers, so the
manifest carries no `generated` rows.

## 2. Target profile

One ordinary build is recorded, the same configure line, compiler and defines
as `docs/planning/wal-source-pin.md` section 2. Compiler: `cc (Ubuntu
13.3.0-6ubuntu2~24.04.1) 13.3.0`, target x86-64, LP64.

The projection's own compile line, output outside the tree:

```text
cc -std=c11 -Wall -Wextra -Werror -Wno-unused-function -O0 -DNDEBUG -c btree_pin.c
```

The preamble the probe and the compile contract prepend is the harness, not
projected source:

```c
#define SQLITE_BYTEORDER 1234
#define GCC_VERSION 13003000
struct sqlite3 { unsigned flags; };
#include "btree_pin.c"
```

Defines that fix the selected text and the recorded layout:

| Define or setting | Effect |
|---|---|
| `NDEBUG` | every `assert` is compiled out; the recorded release build. |
| `SQLITE_BYTEORDER` = `1234` | little-endian numeric behaviour; `get2byte` reads two bytes and `get4byte` takes the little-endian `sqlite3Get4byte` path. |
| `GCC_VERSION` = `13003000` | selects the `__builtin_bswap16` form of `get2byteAligned` and the `memcpy` + `__builtin_bswap32` form of `sqlite3Get4byte`. |
| `HAVE_UINT32_T`, `HAVE_UINT16_T`, `HAVE_INT16_T`, `HAVE_UINT8_T`, `HAVE_INT8_T` | the selected `sqliteInt.h` lines define `UINT32_TYPE`/`UINT16_TYPE`/`INT16_TYPE`/`UINT8_TYPE`/`INT8_TYPE` from the `<stdint.h>` names; the `#ifdef` around each line is not projected. |
| `SQLITE_DEBUG` undefined | `struct sqlite3_value` omits its three debug fields and `assert` is out. |
| `SQLITE_OMIT_AUTOVACUUM`, `SQLITE_OMIT_SHARED_CACHE` undefined | `struct BtShared`'s conditional fields are present, which is why `pageSize` is at 52 and `usableSize` at 56. |
| `SQLITE_ENABLE_OVERSIZE_CELL_CHECK` defined (checked configuration) | the only setting that sets `SQLITE_CellSizeCk` (`main.c:3554-3555`), the flag `btreeInitPage` tests at `btree.c:2294`. The probe sets the flag word directly, so the projection compiles without the define. |
| `_HAVE_SQLITE_CONFIG_H` | not used: the projected type lines are the concrete `#define`s, so the projection does not include `sqlite_cfg.h`. |

`get2byte` is the plain `((x)[0]<<8 | (x)[1])` form. `get2byteAligned` is the
byte-swapped aligned load, and the model in the Lean module reads two bytes
instead; the alignment-dependent form is recorded here rather than claimed as
a model correspondence.

## 3. Projection

`c/sqlite-btree/btree_pin.c` holds 945 verbatim records (`sha256
212c22468ad34f5ff8e4bdb730073651f42c64c010a2ecdcb7635a1488edd11e`), selected
by the 66-span table below. The table is embedded in `tools/btree_source_pin.sh`
and is the authority for slicing; the map is generated from it and is never the
input to slicing.

Byte rules:

- Files are read as bytes; line `n` is the `n`-th LF-terminated record. A file
  whose last record lacks a trailing LF keeps that record, and the projection
  still terminates it with exactly one `\n`.
- The projection is the concatenation of the selected records in table order,
  each terminated by exactly one `\n`. No header, banner, generated line or
  added `#include`. Nothing is reflowed, re-indented or normalised.
- Selected-branch text only where the table names one line of an `#if` chain:
  the `#if/#else/#endif` that selected it is not projected.
- The file ends after record 945's `\n`; there is no empty trailing record.

Columns: row number, file, span start, span end, selected lines, output lines.

```text
1	src/btree.c	1	15	15	1..15
2	src/sqliteInt.h	249	249	1	16..16
3	src/sqliteInt.h	666	668	3	17..19
4	src/sqlite.h.in	304	305	2	20..21
5	src/sqliteInt.h	852	852	1	22..22
6	src/sqliteInt.h	859	859	1	23..23
7	src/sqliteInt.h	866	866	1	24..24
8	src/sqliteInt.h	873	873	1	25..25
9	src/sqliteInt.h	885	890	6	26..31
10	src/sqlite.h.in	275	275	1	32..32
11	src/sqlite.h.in	449	449	1	33..33
12	src/sqlite.h.in	461	461	1	34..34
13	src/sqlite.h.in	1311	1311	1	35..35
14	src/pager.h	33	33	1	36..36
15	src/pager.h	38	38	1	37..37
16	src/pager.h	43	43	1	38..38
17	src/sqliteInt.h	1372	1372	1	39..39
18	src/btree.h	39	41	3	40..42
19	src/btreeInt.h	232	234	3	43..45
20	src/sqliteInt.h	303	303	1	46..46
21	src/sqliteInt.h	1363	1364	2	47..48
22	src/sqliteInt.h	511	511	1	49..49
23	src/sqliteInt.h	904	904	1	50..50
24	src/sqliteInt.h	1900	1900	1	51..51
25	src/sqliteInt.h	4798	4798	1	52..52
26	src/sqliteInt.h	4779	4779	1	53..53
27	src/btree.c	161	161	1	54..54
28	src/btreeInt.h	256	259	4	55..58
29	src/btreeInt.h	222	230	9	59..67
30	src/btreeInt.h	499	503	5	68..72
31	src/btreeInt.h	725	747	23	73..95
32	src/btreeInt.h	273	304	32	96..127
33	src/btreeInt.h	425	460	36	128..163
34	src/btreeInt.h	480	486	7	164..170
35	src/util.c	1763	1784	22	171..192
36	src/sqliteInt.h	5489	5509	21	193..213
37	src/util.c	1637	1672	36	214..249
38	src/util.c	1723	1750	28	250..277
39	src/btree.c	1183	1196	14	278..291
40	src/btree.c	1205	1253	49	292..340
41	src/btree.c	1269	1285	17	341..357
42	src/btree.c	1286	1373	88	358..445
43	src/btree.c	1374	1412	39	446..484
44	src/btree.c	1413	1434	22	485..506
45	src/btree.c	1435	1476	42	507..548
46	src/btree.c	1477	1518	42	549..590
47	src/btree.c	1519	1539	21	591..611
48	src/btree.c	1540	1591	52	612..663
49	src/btree.c	2055	2112	58	664..721
50	src/btree.c	2208	2240	33	722..754
51	src/btree.c	2251	2298	48	755..802
52	src/vdbe.h	33	33	1	803..803
53	src/sqliteInt.h	812	816	5	804..808
54	src/sqliteInt.h	880	880	1	809..809
55	src/sqliteInt.h	891	891	1	810..810
56	src/sqliteInt.h	1373	1373	1	811..811
57	src/sqliteInt.h	1393	1393	1	812..812
58	src/sqliteInt.h	1386	1386	1	813..813
59	src/sqliteInt.h	1422	1422	1	814..814
60	src/vdbeInt.h	233	257	25	815..839
61	src/vdbeInt.h	622	622	1	840..840
62	src/vdbeInt.h	656	656	1	841..841
63	src/sqliteInt.h	2719	2727	9	842..850
64	src/sqliteInt.h	2781	2795	15	851..865
65	src/vdbeaux.c	4043	4078	36	866..901
66	src/vdbeaux.c	4281	4324	44	902..945
```

The projection compiles as a scratch translation unit holding the preamble
above with the recorded flags; that compile is assertion `P4_compile` of the
contract, not part of `lake build`.

## 4. Source map

`c/sqlite-btree/source-map.tsv` has one header row and 945 data rows (`sha256
d821b0e51608119eed0a63fd82b6ea3d9b0fcb1b5431692761973a659329ae88`). Schema:
`out_line`, `file`, `span_start`, `span_end`, `source_line`, tab-separated.

Four invariants, each asserted on parsed columns by both scripts:

1. `out_line` is dense and ascending from 1 through 945.
2. One contiguous block per span, in table order; a block has
   `span_end - span_start + 1` rows and `source_line = span_start + index`.
3. Every projection line is byte-identical to the source line it maps.
4. Every mapped file is one of the projected files and has a `pinned` row.

The projection is also re-derived from the checked-in map rows alone
(`sed -n "<source_line>p"` per row) and must be byte-identical to
`btree_pin.c`; that path does not consult the span table.

## 5. Layout record

The probe `c/sqlite-btree/layout_probe.c` includes the projection and
`_Static_assert`s every printed value, so a different layout fails to compile
rather than printing a different number. The printed rows, in probe order, on
the recorded target:

```text
layout u8 1
layout u16 2
layout u32 4
layout u64 8
layout i8 1
layout i16 2
layout i64 8
layout int 4
layout long 8
layout voidptr 8
layout Mem.size 56
layout Mem.u 0
layout Mem.z 8
layout Mem.n 16
layout Mem.flags 20
layout Mem.enc 22
layout Mem.eSubtype 23
layout Mem.db 24
layout Mem.szMalloc 32
layout Mem.uTemp 36
layout Mem.zMalloc 40
layout Mem.xDel 48
layout KeyInfo.size 32
layout KeyInfo.nRef 0
layout KeyInfo.enc 4
layout KeyInfo.nKeyField 6
layout KeyInfo.nAllField 8
layout KeyInfo.db 16
layout KeyInfo.aSortFlags 24
layout KeyInfo.aColl 32
layout UnpackedRecord.size 40
layout UnpackedRecord.pKeyInfo 0
layout UnpackedRecord.aMem 8
layout UnpackedRecord.u 16
layout UnpackedRecord.n 24
layout UnpackedRecord.nField 28
layout UnpackedRecord.default_rc 30
layout UnpackedRecord.errCode 31
layout UnpackedRecord.r1 32
layout UnpackedRecord.r2 33
layout UnpackedRecord.eqSeen 34
layout MemPage.size 136
layout MemPage.isInit 0
layout MemPage.pgno 4
layout MemPage.maxLocal 14
layout MemPage.pBt 72
layout MemPage.aData 80
layout MemPage.pDbPage 112
layout MemPage.xCellSize 120
layout MemPage.xParseCell 128
layout BtShared.size 152
layout BtShared.pPager 0
layout BtShared.db 8
layout BtShared.pageSize 52
layout BtShared.usableSize 56
layout BtShared.mutex 88
layout CellInfo.size 24
layout CellInfo.nKey 0
layout CellInfo.pPayload 8
layout CellInfo.nPayload 16
layout CellInfo.nLocal 20
layout CellInfo.nSize 22
```

## 6. Decode behaviour

The probe drives the real projected `btreeInitPage` / `btreeCellSizeCheck`
path on a 520-byte backing array with `pageSize = usableSize = 512` (the extra
eight bytes keep the probe inside its own object). Harness initialisation, in
this order and before any decode case: `memset(page, 0, sizeof page)`;
`bt.pageSize = 512`, `bt.usableSize = 512`, `bt.maxLocal = 102`,
`bt.minLocal = 39`, `bt.maxLeaf = 477`, `bt.minLeaf = 39`,
`bt.max1bytePayload = 102`, `bt.db = &db`; `mp.pBt = &bt`, `mp.aData = page`,
`mp.pgno = 2`, `mp.hdrOffset = 0`, `mp.isInit = 0`.

The checked configuration's flag word is set before the pointer and
oversize-cell cases, so those cases reach
`if( pBt->db->flags & SQLITE_CellSizeCk ) return btreeCellSizeCheck(pPage);`
at `btree.c:2294`. `cell-pointer-unchecked` is the affirmative control: the
same page as `cell-pointer-below-first` under `db.flags = 0`, which must come
back `ok`.

The eight cases and their observed outcomes, in probe order:

```text
decode leaf-table-ok ok
decode bad-flag corrupt
decode ncell-overflow corrupt
decode cell-pointer-below-first corrupt
decode cell-pointer-above-last corrupt
decode cell-size-overruns corrupt
decode interior-child ok
decode cell-pointer-unchecked ok
```

`bad-flag` and `ncell-overflow` are rejected by `decodeFlags` and the
`MX_CELL` check before the cell-size check runs. `cell-pointer-below-first`
and `cell-pointer-above-last` fail the pointer bounds. `cell-size-overruns`
places a 127-byte payload varint at 505; with the probe's `maxLeaf = 477` and
`maxLocal = 102` bounds, the pinned overflow split's local run plus the cell
header and overflow pointer overruns the 512-byte page, which fails the size
bound. `interior-child` exercises the
four-byte child pointer and the leaf-adjusted last-cell bound.

## 7. Commands and the contract

The scripts never fetch the tree, and none of these checks is part of
`lake build`. `DIR` is the pinned source directory.

```sh
bash tools/btree_source_pin.sh --check --source "$DIR"
bash tools/btree_source_pin.sh --print-map --source "$DIR" | wc -l
cc -std=c11 -Wall -Wextra -Werror -Wno-unused-function -O0 -DNDEBUG \
   -I c/sqlite-btree -o /tmp/btree_probe c/sqlite-btree/layout_probe.c
/tmp/btree_probe
bash c/sqlite-btree/pin_contract.sh --source "$DIR"
```

Observed against the pinned tree: `--check` reports `22 passed, 0 failed`,
`--print-map` has 946 lines (one header plus 945 rows), the probe prints 62
`layout` and 8 `decode` rows and exits 0, and the contract reports `9 passed,
0 failed` with exit 0. The contract's own copies live under `mktemp -d` and
are removed on exit; nothing is written inside the repository.

`--check` rows: `manifest header`, `manifest structure`, one `pinned <path>`
per manifest row, `cross-manifest`, `map header`, `map invariant 1` through
`map invariant 4`, `projection`, `map`, and `version`. Its `projection` row
requires both the span-table regeneration and the map-only re-derivation to
match the tracked bytes.

The contract's nine assertions, one `PASS`/`FAIL` row each:

| id | assertion |
|---|---|
| `P1_pins` | every manifest row's sha256 matches the file under its declared root; `VERSION` contains `3.55.0`. |
| `P2_projection` | the projection re-derived from the checked-in map rows is byte-identical to `btree_pin.c`. |
| `P3_map` | map header, dense ascending `out_line`, one contiguous block per span, the `source_line` arithmetic, and every projection line equal to its mapped source line. |
| `P4_compile` | a scratch translation unit holding the harness preamble and the projection compiles with the recorded flags. |
| `P5_layout` | the probe compiles, links and exits 0, and every printed `layout` row equals this page's row, in order. |
| `P6_decode` | every printed `decode` row equals this page's recorded outcome, in order. |
| `P7_inspan_mutation` | mutating the unique in-span anchor `pc<iCellFirst` changes `--print-projection` and makes `--check` exit 1 with a `FAIL projection` row; the unmutated copy is the control. |
| `P8_outspan_mutation` | mutating the exact, unprojected line `static const char zMagicHeader[] = SQLITE_FILE_HEADER;` leaves `--print-projection` unchanged while `--check` exits 1 on the `src/btree.c` digest; the unmutated copy is the control. |
| `P9_doc_digests` | this page's pinned-digest rows equal the manifest rows, path-for-path. |

`P7` and `P8` first assert the anchor occurs exactly once in the source copy; a
stale or ambiguous anchor is a failure, not a silent no-op.

## 8. Trust boundary and limits of the claim

This page records a source selection, a field layout on one compiler, and the
accept/reject outcomes of the projected decoder on hand-built pages. It does
not claim correspondence to a compiled binary or ABI, btree-operation safety,
concurrency, allocator behaviour, or exploit-freedom.

The Lean statement module `Sealean/Sqlite/Btree/Safety.lean` states the
adversarial input domain and the decode-safety property. Its boundary:

- The pager is trusted for the allocation it reports: at least `pageSize +
  slack` bytes, with `slack` the recorded overrun (`8 + sizeof(MemPage)` = 144
  in the probe, a lower bound for the pcache line's
  `ROUND8(sizeof(PgHdr1)) + szExtra`), and the recorded `pageSize`/`usableSize`.
  Those are the `Page` fields the module admits.
- `maxLocal`, `minLocal`, `maxLeaf` and `minLeaf` are derived from
  `usableSize` by the pinned formulas at `src/btree.c:3474-3477`.
- `struct sqlite3` is a one-field model of the connection's `flags` word,
  because the projected `btreeInitPage` reads only `db->flags` for the
  cell-size check.
- `sqlite3VdbeSerialGet` and `sqlite3VdbeMemSetNull` are declared, not
  projected; the byte reads inside them are outside the statement.
- The checked configuration is the one that sets `SQLITE_CellSizeCk`
  (`SQLITE_ENABLE_OVERSIZE_CELL_CHECK`). The unchecked configuration, where
  `btreeCellSizeCheck` never runs, is outside the claim.
- The model's `getVarintGo` is the pinned reader's big-endian base-128 walk,
  lazy over at most nine positions with `readByte` bounded by `bytes.length`,
  and the two leaf kinds apply the pinned four-byte `nSize` clamp.
- The universal property is proved in `Sealean/Sqlite/Btree/SafetyProof.lean`
  as `decodeSafetyClaim`: for every page in the admitted `Page` domain,
  `DecodeReadSafe p ∧ AdmissionSafe p`. The read half is `ReadFitsAlloc`
  against `bytes.length` over `Decoded.reads`: the two header extents `(0, 1)`
  and `(3, 2)`, the pointer array `(cellOffset, 2 * nCell)`, each admitted cell
  extent and each admitted cell's varint extents; admission stays against
  `usable`. The sixteen declared theorems are `decode_cells_fit`,
  `decode_nCell_le_mxCell`, `decode_extents_fit`, `admissionSafe`,
  `decode_readSafe`, `decodeSafetyClaim`, `decodeSafetyClaim_goodPage`,
  `getVarint_page8100_page8001`, `page8100_oversize`, `page8001_admitted`,
  `floorPage_admitted`, `nineBytePage_admitted`, `pagerLookahead_rejected`,
  `lookaheadPage_rejected`, `interiorCell_nSize_ge_five` and
  `interiorPage_admitted`. The native route and contract
  (`tools/btree_native.sh`, `tests/btree/native_witness_contract.sh`, record
  `tests/btree/triage.md`) report `11 passed, 0 failed` without a source tree
  and `12 passed, 0 failed` with `--source`; the contract reports `2 passed, 0
  failed`, and the source pin reports `22 passed, 0 failed`. The pager-shaped
  allocation (`slack = 144`) is clean; on the exact 512-byte allocation
  (`slack = 0`) the probe reports the AddressSanitizer
  `heap-buffer-overflow` in `cellSizePtrTableLeaf` at offset 512, and
  `varintReadExtent (508, 5)` ends at 513 — the model refuses the varint where
  C reads.
- The bounded items are limits of the claim, and none is a C bug: the non-leaf
  pointer bound (the model's `ptr + 4 ≤ usable` for every kind; an interior
  cell's `nSize ≥ 5` makes the size guard refuse the pointer, so the admitted
  set is unchanged and `interiorPage_admitted` matches `interior-child ok`);
  the payload varint's 32-bit truncation (`btree_pin.c:386`, with no cell-size
  correspondence claimed); the size-only scan's ninth-byte skip (bounded by the
  cell extent on an admitted cell); the mmap page path (outside the stated
  buffer contract); and `payloadOff`, which is not the reader's `pPayload` and
  which no theorem uses.
- `get2byteAligned`'s selected branch loads a `u16` through a cast at a
  possibly unaligned address. The model reads two bytes and does not
  reproduce that alignment-dependent form.
