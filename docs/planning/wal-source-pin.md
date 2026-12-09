# SQLite 3.55.0 WAL source pin and target profile

This page is the normative record of the source pin behind the SeaLean SQLite
WAL work. It names the pinned release, its digests and helper closure, one
x86-64 little-endian LP64 WAL-enabled build, the verbatim projection and its
line mapping, the commands that regenerate and check all of it, the licence
position, and the limits of the claim. The tracked artifacts are
`c/sqlite/pins.tsv`, `c/sqlite/wal_pin.c`, `c/sqlite/source-map.tsv`,
`c/sqlite/layout_probe.c` and `tools/wal_source_pin.sh`; the behavior
contract is `c/sqlite/pin_contract.sh`.

No SQLite source tree, tarball or generated header is committed. The only
upstream bytes in the repository are the 253 projected records and their line
mapping; the tree is fetched, not redistributed.

## 1. Pinned source

- Release: SQLite **3.55.0** (`VERSION` contains `3.55.0`).
- Git mirror: `65ceee7c97b1ec3db2c2e76a78f3c254abc1d473`.
- Fossil check-in: `c63252be05c68d554991a6c822b67595ea358916c16f2c27d1c611000e56a985`.
- Tarball: `https://codeload.github.com/sqlite/sqlite/tar.gz/65ceee7c97b1ec3db2c2e76a78f3c254abc1d473`
- Tarball sha256: `52ea19ed0b7bf8db7b9423e316567475cfbc0c223a20a55fc756d88d63b6bf2b`
- `src/wal.c` sha256: `baff5a6c5a312412b9efe0895c12fe5e9d4cb3be38cd0bb33ae0e9fc4e250db3`

`c/sqlite/pins.tsv` pins the closure by sha256. Its schema is
`role`, `root`, `path`, `sha256`, tab-separated. `pinned` rows are read under
the source directory, `generated` rows under the configured build directory;
rows are sorted by `(role, path)` under `LC_ALL=C` with `pinned` first:

```text
role	root	path	sha256
pinned	source	VERSION	8466196bede65246c9aa49aa483c5ccf9736911e78d2f45d1d3646080a06999e
pinned	source	src/btree.h	2b8e38729097808f00a0513723387d059fe1493d05d89a3cbd98b5faeec7b75b
pinned	source	src/hash.h	b86508766ea7a672f24b804f2c74b2ac15b0fc085a8cd2d9a5ec0bd72a8b63cb
pinned	source	src/msvc.h	d2402dad40c4dc46ed0e9c9c65e51ac4036c39e7e8c5811f13990a6c30cbcc39
pinned	source	src/mutex.h	03c98c73bf08e8099b1248d08d6b174be18287c039cc8a0ee83ed5c039cf2cbb
pinned	source	src/os.h	2837c7443ac1d54e6c3d81dbbe3c24f4c1c79cd9a282cbf5bce98ad6b538a967
pinned	source	src/os_setup.h	a9b1e1c29bc6efe705f9888d8e7c1aba0a2d36259cec5c345e46f17295ec0439
pinned	source	src/pager.h	dd71356ea0978be3a2eec25bb2c44b1378630a1e1a63c511ee6697fa3e620f62
pinned	source	src/parse.y	d152eb2c4f7a8bdd4ca467aace34ceda15979059d7cae2378fa26c66793f5431
pinned	source	src/pcache.h	7fea70c56696d0a435df09bd7d13c684642905cac22651ea604f613fe9d1c277
pinned	source	src/sqlite.h.in	233c02ba68bc9a5a357bf41fa058312ff1eb61dae94f90b4e55a003a6b52cc04
pinned	source	src/sqliteInt.h	6f1a1f5e7122de364df438fe30e90d6dea20776a4c1aa0e9ccd91f452a592b7f
pinned	source	src/sqliteLimit.h	983182fb13569a6047d392ec117602eaf00b549b8ed5036c7720af807a932aa2
pinned	source	src/util.c	a871a2ea2c4a4579ae1f16059ca1a2f3efea729b6bec918f3a1e67bf0b7dcc1d
pinned	source	src/vdbe.h	22f6526090a843f930bbc359409c2559c7fe23a195849fd0037b8094024d2bcc
pinned	source	src/vxworks.h	b1b1d5bceeb52cfe519df08896fb95508290167e70bacd09fe02e3659806dd8c
pinned	source	src/wal.c	baff5a6c5a312412b9efe0895c12fe5e9d4cb3be38cd0bb33ae0e9fc4e250db3
pinned	source	src/wal.h	54cf9d2dffbc2f83115464ecf9b19ae9a0c27f3aea0baf2839b98de29f6afe69
generated	build	opcodes.h	895438d33c70456b56484a0c5282c8677d28a49db163c17bafabd2f5ac343bb3
generated	build	parse.h	bf8058d86e0b5fb75168e288a35c88a651fe7ec4fe43bfdaccc3dae9d4e06674
generated	build	sqlite3.h	40f64c4288bb9ec835d5f8926bfcbb610e715af625d4041a4d82beaaa3945ed6
generated	build	sqlite_cfg.h	a90ba202980a0d0e712f04502458a89957165c1c078ab08ad54ed4c385c135f7
```

The closure is not taken on trust from that list. The preprocessor dependency
query over `src/wal.c` with the recorded defines and only the source and build
include paths (`cc -MM`, so `"sqlite3.h"`, `"sqlite_cfg.h"`,
`"parse.h"` and `"opcodes.h"` resolve to the build directory) names every
project-local file the translation unit reads. Every path it names must appear
as a `pinned` or `generated` row; the contract asserts the containment. The
query alone does not expose the full intended closure, so the contract
additionally requires seven declared `pinned` extras: `VERSION`, the second
projected body `src/util.c`, the templates `src/sqlite.h.in` and `src/parse.y`,
and `src/msvc.h`/`src/vxworks.h`, which the query does open on this target and
which are pinned because their content is platform-conditional. The seventh is
`src/wal.c` itself, the queried translation unit, pinned so its digest is
verified directly rather than inferred from the query.

## 2. Target profile

One ordinary build is recorded, produced by `configure --disable-shared` in a
separate build directory:

```sh
mkdir -p "$SQLITE_BUILD"
cd "$SQLITE_BUILD"
"$SQLITE_SRC/configure" --disable-shared
```

Compiler: `cc (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0`, target x86-64, LP64.
The exact `make -n -B wal.o` compile line follows, with the checkout path
written as `$SQLITE_SRC`; it is otherwise unabridged:

```text
cc -DNDEBUG -fPIC -O2 -g  -DSQLITE_ENABLE_MATH_FUNCTIONS -DSQLITE_ENABLE_PERCENTILE -DSQLITE_HAVE_ZLIB=1 -DSQLITE_THREADSAFE=1    -D_HAVE_SQLITE_CONFIG_H -DBUILD_sqlite -I. -I$SQLITE_SRC/src -I$SQLITE_SRC/ext/rtree -I$SQLITE_SRC/ext/icu -I$SQLITE_SRC/ext/fts3 -I$SQLITE_SRC/ext/session -I$SQLITE_SRC/ext/misc -c $SQLITE_SRC/src/wal.c
```

The preprocessing configuration below was observed by running
`cc -dM -E` on that line, not inferred from the source alone. Each define and
the branch it selects:

| Define | Value | Effect on the projection |
|---|---|---|
| `NDEBUG` | defined | `assert` is compiled out in the recorded build. |
| `SQLITE_THREADSAFE` | `1` | Serialized threading model (outside the projected spans). |
| `SQLITE_BYTEORDER` | `1234` | Selects the little-endian numeric behaviour at `sqliteInt.h:1024`. |
| `SQLITE_BIGENDIAN` | `0` | `walDecodeFrame` compares `hdr.bigEndCksum` against 0. |
| `SQLITE_LITTLEENDIAN` | `1` | The complementary flag. |
| `SQLITE_MAX_PAGE_SIZE` | `65536` | Upper bound recorded by the build (outside the projected spans). |
| `SQLITE_DEFAULT_PAGE_SIZE` | `4096` | Default page size (outside the projected spans). |
| `__GNUC__`, `__GNUC_MINOR__`, `__GNUC_PATCHLEVEL__` | `13`, `3`, `0` | `GCC_VERSION` is defined; `sqlite3Get4byte` takes the `memcpy` + `__builtin_bswap32` path. |
| `GCC_VERSION` | `(__GNUC__*1000000+__GNUC_MINOR__*1000+__GNUC_PATCHLEVEL__)` | Expands to `13003000`, so `GCC_VERSION >= 4003000` holds at `util.c:1771`. |
| `HAVE_UINT32_T`, `HAVE_UINT16_T`, `HAVE_INT16_T`, `HAVE_UINT8_T` | `1` | `sqlite_cfg.h` selects the `*_TYPE` `#define` lines at `sqliteInt.h:852/859/866/873`. |
| `SQLITE_ENABLE_MATH_FUNCTIONS` | `1` | Recorded compile define; its branches are outside the projected spans. |
| `SQLITE_ENABLE_PERCENTILE` | `1` | Recorded compile define; outside the projected spans. |
| `SQLITE_HAVE_ZLIB` | `1` | Recorded compile define; outside the projected spans. |
| `BUILD_sqlite` | `1` | Promotes symbols in the shared-library build; outside the projected spans. |
| `_HAVE_SQLITE_CONFIG_H` | defined | `sqliteInt.h:213-214` includes `sqlite_cfg.h`, which supplies `HAVE_UINT32_T`, `HAVE_UINT16_T`, `HAVE_INT16_T` and `HAVE_UINT8_T`. |
| `SQLITE_DEBUG`, `SQLITE_USE_SEH` | undefined | The debug and SEH fields of `struct Wal` are preprocessed out. |
| `SQLITE_OMIT_WAL` | undefined | The whole WAL implementation remains compiled in: in the pinned `src/wal.c`, `#ifndef SQLITE_OMIT_WAL` encloses it from line 250 to its `#endif` at line 4829. This define selects no `struct Wal` field. |
| `SQLITE_ENABLE_SNAPSHOT`, `SQLITE_ENABLE_SETLK_TIMEOUT` | undefined | The snapshot and lock-timeout fields of `struct Wal` are preprocessed out. |
| `SQLITE_INT64_TYPE`, `_MSC_VER`, `__BORLANDC__` | undefined | The `#else` branch of `sqlite.h.in:303-305` is selected: `sqlite_int64` is `long long int`, `sqlite_uint64` is `unsigned long long int`. |
| `SQLITE_DISABLE_INTRINSIC` | undefined | The `GCC_VERSION` definition is taken at `sqliteInt.h:111-115`. |

`sqlite3Get4byte` therefore takes
`#elif SQLITE_BYTEORDER==1234 && GCC_VERSION>=4003000`, which copies four
bytes with `memcpy` and returns `__builtin_bswap32(x)`.

### Widths and layout

`c/sqlite/layout_probe.c` includes the projection as its whole translation
unit, `_Static_assert`s every fact below, and prints one tab-separated row
per fact in this fixed order (`kind`, `name`, `value`). The values were
observed by compiling and running the probe with the recorded compiler; a
build against a different type layout fails to compile rather than printing a
different number. A separate research probe compiled against the pinned
`src/wal.c` under the same recorded build produced the same values.

```text
width	u8	1
width	u16	2
width	u32	4
width	u64	8
width	i16	2
width	i64	8
width	int	4
width	long	8
width	voidptr	8
type	Wal.size	144
type	Wal.align	8
field	Wal.pVfs	0
field	Wal.pDbFd	8
field	Wal.pWalFd	16
field	Wal.iCallback	24
field	Wal.mxWalSize	32
field	Wal.nWiData	40
field	Wal.szFirstBlock	44
field	Wal.apWiData	48
field	Wal.szPage	56
field	Wal.readLock	60
field	Wal.syncFlags	62
field	Wal.exclusiveMode	63
field	Wal.writeLock	64
field	Wal.ckptLock	65
field	Wal.readOnly	66
field	Wal.truncateOnCommit	67
field	Wal.syncHeader	68
field	Wal.padToSectorBoundary	69
field	Wal.bShmUnreliable	70
field	Wal.hdr	72
field	Wal.minFrame	120
field	Wal.iReCksum	124
field	Wal.zWalName	128
field	Wal.nCkpt	136
type	WalIndexHdr.size	48
type	WalIndexHdr.align	4
field	WalIndexHdr.iVersion	0
field	WalIndexHdr.unused	4
field	WalIndexHdr.iChange	8
field	WalIndexHdr.isInit	12
field	WalIndexHdr.bigEndCksum	13
field	WalIndexHdr.szPage	14
field	WalIndexHdr.mxFrame	16
field	WalIndexHdr.nPage	20
field	WalIndexHdr.aFrameCksum	24
field	WalIndexHdr.aSalt	32
field	WalIndexHdr.aCksum	40
```

The probe also asserts `WAL_FRAME_HDRSIZE == 24`, `SQLITE_BYTEORDER == 1234`,
`SQLITE_BIGENDIAN == 0` and `SQLITE_LITTLEENDIAN == 1`. It compiles only the
projection, so the conditional `Wal` fields are absent by construction.

Two page-size fields with different representations must not be conflated:

- `Wal.szPage` (offset 56) is the byte count of the database page
  (`/* Database page size */`). `walDecodeFrame` rejects a zero value and
  passes this value as the byte length to `walChecksumBytes`.
- `WalIndexHdr.szPage` (offset 14) is the compact on-disk representation
  (`/* Database page size in bytes. 1==64K */`): a stored value of `1` means
  65536 bytes.

`walDecodeFrame` takes `u32 *aCksum = pWal->hdr.aFrameCksum` and passes that
same pointer as both the input seed and the output of each
`walChecksumBytes` call, so the running checksum in `hdr.aFrameCksum` is
updated in place before the comparison with the frame's stored words.

## 3. Projection

`c/sqlite/wal_pin.c` is a verbatim, ordered selection of source records. The
span table below is the single authority for slicing. It is embedded in
`tools/wal_source_pin.sh`; `c/sqlite/source-map.tsv` is generated from it and
is never the input to slicing.

| file | start | end | lines | role |
|---|---:|---:|---:|---|
| `src/wal.h` | 1 | 15 | 15 | SQLite blessing notice (licence, retained) |
| `src/wal.h` | 56 | 56 | 1 | opaque `Wal` typedef |
| `src/sqliteInt.h` | 249 | 249 | 1 | `#include <stdint.h>` |
| `src/sqliteInt.h` | 666 | 668 | 3 | `<string.h>`, `<assert.h>`, `<stddef.h>` |
| `src/sqliteInt.h` | 111 | 115 | 5 | `GCC_VERSION` conditional |
| `src/sqlite.h.in` | 275 | 275 | 1 | opaque `sqlite3` typedef |
| `src/sqlite.h.in` | 304 | 305 | 2 | `sqlite_int64` / `sqlite_uint64` typedefs |
| `src/sqlite.h.in` | 747 | 747 | 1 | opaque `sqlite3_file` typedef |
| `src/sqlite.h.in` | 1522 | 1522 | 1 | opaque `sqlite3_vfs` typedef |
| `src/sqliteInt.h` | 852 | 852 | 1 | `UINT32_TYPE = uint32_t` (selected `HAVE_UINT32_T` branch) |
| `src/sqliteInt.h` | 859 | 859 | 1 | `UINT16_TYPE = uint16_t` (selected branch) |
| `src/sqliteInt.h` | 866 | 866 | 1 | `INT16_TYPE = int16_t` (selected branch) |
| `src/sqliteInt.h` | 873 | 873 | 1 | `UINT8_TYPE = uint8_t` (selected branch) |
| `src/sqliteInt.h` | 885 | 890 | 6 | `i64`/`u64`/`u32`/`u16`/`i16`/`u8` typedefs |
| `src/sqliteInt.h` | 1024 | 1024 | 1 | `SQLITE_BYTEORDER 1234` (selected branch) |
| `src/sqliteInt.h` | 1043 | 1044 | 2 | `SQLITE_BIGENDIAN 0` / `SQLITE_LITTLEENDIAN 1` |
| `src/wal.c` | 303 | 303 | 1 | `WalIndexHdr` typedef |
| `src/wal.c` | 321 | 333 | 13 | `struct WalIndexHdr` |
| `src/wal.c` | 477 | 477 | 1 | `WAL_FRAME_HDRSIZE 24` |
| `src/wal.c` | 511 | 554 | 44 | `struct Wal` (conditional fields selected out) |
| `src/wal.c` | 874 | 877 | 4 | `BYTESWAP32` macro |
| `src/wal.c` | 879 | 944 | 66 | `walChecksumBytes` with its comment |
| `src/util.c` | 1763 | 1784 | 22 | `sqlite3Get4byte` with its comment |
| `src/wal.c` | 1027 | 1085 | 59 | `walDecodeFrame` with its comment |

The record count is

```text
15+1+1+3+5+1+2+1+1+1+1+1+1+6+1+2+1+13+1+44+4+66+22+59 = 253
```

Byte rules:

- Files are read as bytes. Line `n` is the `n`-th LF-terminated record
  (`n` from 1). A file whose last record lacks a trailing LF keeps that
  record, and the projection still terminates it with exactly one `\n`.
- `wal_pin.c` is the concatenation of the selected records in table order,
  each terminated by exactly one `\n`. There is no header, banner, generated
  line or added `#include`.
- The first 15 records are `src/wal.h:1-15`, the upstream blessing, byte for
  byte. Nothing is reflowed, re-indented or normalised.
- The last span is `src/wal.c:1027-1085`; record 1085 is the closing brace of
  `walDecodeFrame`. The file ends after that record's `\n`, with no further
  byte and no empty trailing record.
- The projection is the whole translation unit. It compiles with
  `cc -std=c11 -Wall -Wextra -Werror -Wno-unused-function -c`; the one
  suppression exists because the two pinned functions are `static`
  definitions with no caller in the projection. The layout probe calls them.

The two bodies are `walChecksumBytes` (`src/wal.c:879-944`) and
`walDecodeFrame` (`src/wal.c:1027-1085`); the helper is `sqlite3Get4byte`
(`src/util.c:1763-1784`), and the `BYTESWAP32` macro
(`src/wal.c:874-877`) is its non-native companion. The selected branches under
the recorded defines are those stated in section 2: the four `HAVE_*_TYPE`
lines, `SQLITE_BYTEORDER 1234`, both endianness flags, the whole
`GCC_VERSION` conditional, and the `sqlite.h.in` `#else` typedef branch.
`struct Wal` retains its conditionals textually, but the fields guarded by
`SQLITE_USE_SEH`, `SQLITE_DEBUG`, `SQLITE_ENABLE_SNAPSHOT` and
`SQLITE_ENABLE_SETLK_TIMEOUT` are preprocessed out on this target.

## 4. Mapping format

`c/sqlite/source-map.tsv` is tab-separated: one header row and exactly 253
data rows, one per projection record:

```text
out_line	file	span_start	span_end	source_line
```

Four invariants hold, and `tools/wal_source_pin.sh --check` asserts each on
parsed columns:

1. `out_line` is `1..253`, dense and ascending; the row count is 253.
2. Each span appears as one contiguous block of rows in span-table order.
   Within a block, `source_line = span_start + (out_line -
   first_out_line_of_block)`, and the block length is
   `span_end - span_start + 1`.
3. For every row, the projection's line `out_line` is byte-identical to line
   `source_line` of `file` in the pinned source tree.
4. `file` is one of the five projected translation units, and every such file
   has a `pinned` row in `c/sqlite/pins.tsv`.

A reader can check the relation by hand on the first and last rows. Row 1 is
`1`, `src/wal.h`, span `1-15`, `source_line 1`: projection line 1 is
`src/wal.h` line 1, the opening `/*` of the blessing. Row 253 is `253`,
`src/wal.c`, span `1027-1085`, `source_line 1085`: projection line 253 is the
`}` that closes `walDecodeFrame`, and it is the final byte of the projection
apart from its terminating LF. Any middle row follows the same per-row
binding; row 2, for example, is `2	src/wal.h	1	15	2`.

The check regenerates the projection and the map from the embedded span
table, compares both byte-identically with the tracked files, and separately
re-derives the projection from the checked-in map rows and compares that
against the tracked projection. A map that disagrees with the source therefore
fails even when both map and projection were regenerated consistently.

## 5. Reproducing the pin

The commands below are ordered so that each named input exists before it is
used. Beyond `bash`, `make` and a C compiler, the pin and its contract use
`curl`, `tar`, `sha256sum`, `cmp`, `mktemp`, `mkdir`, `awk`, `sed`, `grep`,
`dd`, `cp`, `head` and `tail`; only `curl` is not a POSIX or coreutils tool,
and only the fetch step needs it. Run from the repository root.

```sh
# 1. Fetch the pinned release tarball and verify its digest.
curl -L -o sqlite-65ceee7c.tar.gz \
  https://codeload.github.com/sqlite/sqlite/tar.gz/65ceee7c97b1ec3db2c2e76a78f3c254abc1d473
echo "52ea19ed0b7bf8db7b9423e316567475cfbc0c223a20a55fc756d88d63b6bf2b  sqlite-65ceee7c.tar.gz" \
  | sha256sum -c -

# 2. Extract the tree and configure a separate build directory.
tar -xzf sqlite-65ceee7c.tar.gz
REPO=$PWD
SQLITE_SRC=$REPO/sqlite-65ceee7c97b1ec3db2c2e76a78f3c254abc1d473
SQLITE_BUILD=$REPO/sqlite-build
mkdir -p "$SQLITE_BUILD"
cd "$SQLITE_BUILD"
"$SQLITE_SRC/configure" --disable-shared
make wal.o util.o
make -n -B wal.o

# 3. Back in the repository root, regenerate the manifest, projection and map.
cd "$REPO"
bash tools/wal_source_pin.sh --manifest --source "$SQLITE_SRC" --build "$SQLITE_BUILD" \
  > c/sqlite/pins.tsv
bash tools/wal_source_pin.sh --print-projection --source "$SQLITE_SRC" \
  > c/sqlite/wal_pin.c
bash tools/wal_source_pin.sh --print-map --source "$SQLITE_SRC" \
  > c/sqlite/source-map.tsv

# 4. Verify digests, regeneration and the mapping invariants.
bash tools/wal_source_pin.sh --check --source "$SQLITE_SRC" --build "$SQLITE_BUILD"

# 5. Compile the projection and run the layout probe.
cc -std=c11 -Wall -Wextra -Werror -Wno-unused-function -c c/sqlite/wal_pin.c -o /dev/null
cc -std=c11 -Wall -Wextra -Wno-unused-function -I c/sqlite -o layout_probe c/sqlite/layout_probe.c
./layout_probe
rm -f layout_probe

# 6. Run the behavior contract, which drives the advertised --check route.
bash c/sqlite/pin_contract.sh --source "$SQLITE_SRC" --build "$SQLITE_BUILD"
```

Expected results: `--check` ends with `32 passed, 0 failed, 0 skipped` and
exits 0; the strict compile exits 0 with empty stderr; the probe prints the 48
rows of section 2 and exits 0; the contract prints nine `PASS` lines, ends
with `9 passed, 0 failed`, and exits 0.

`make wal.o util.o` builds the generated headers `sqlite3.h`, `sqlite_cfg.h`,
`parse.h` and `opcodes.h` as prerequisites. `make -n -B wal.o` forces the
recorded compile line to be printed even when `wal.o` already exists. The
four generated header digests are verified only when `--build` is supplied;
without it `--check` reports each as `SKIP generated <path> (no --build)` and
never as passed.

## 6. Licence and provenance

The retained spans are verbatim excerpts of SQLite 3.55.0 at Git
`65ceee7c97b1ec3db2c2e76a78f3c254abc1d473` and Fossil
`c63252be05c68d554991a6c822b67595ea358916c16f2c27d1c611000e56a985`.
SQLite is in the public domain. The blessing in `src/wal.h:1-15` is reproduced
as the first 15 lines of `c/sqlite/wal_pin.c`. No licence is asserted over
upstream text: the projection is a selection, not a modification, and it
retains the upstream notice unchanged. No SQLite tree is redistributed; the
source is fetched by the recorded command.

Upstream contribution terms are the ones in SQLite's own `AGENTS.md` at the
pinned commit:
`https://github.com/sqlite/sqlite/blob/65ceee7c97b1ec3db2c2e76a78f3c254abc1d473/AGENTS.md`.

The pin's identity is the digest pair (tarball sha256 and `src/wal.c` sha256)
together with the commit id.

## 7. Residual trust

1. **Line-span slicing is textual.** The pin binds exact bytes at named lines.
   It does not prove those spans are the reachable bodies under arbitrary
   preprocessing. An upstream edit to a comment or a line break shifts every
   later line; the file digest catches file-level drift, and the map-to-source
   comparison catches a stale line number. A deliberate upstream change is a
   new pin, not a repair.
2. **Selected preprocessor branches only.** The projection records the branch
   taken under the recorded defines and compiler.
   `sqliteInt.h:111-115` retains the whole `GCC_VERSION` conditional, the four
   `*_TYPE` spans and the byte-order span retain only the selected `#define`
   lines, and `sqlite.h.in:304-305` is the `#else` branch. Other
   configurations are not represented and are not claimed.
3. **Generated headers are environment-bound.** `sqlite3.h`, `sqlite_cfg.h`,
   `parse.h` and `opcodes.h` depend on the configure/make run and the
   toolchain. Their digests are verified only with `--build`; without it the
   check reports them skipped, never passed.
4. **The C compiler and ABI bound the layout.** Widths, alignment and offsets
   are those of the recorded `cc` 13.3.0 on x86-64 LP64. `_Static_assert` is
   a compile-time fact for that compiler and target, not a refinement
   theorem. A different compiler may fail the build; that loud failure is the
   intended behaviour.
5. **Library and builtin behaviour is assumed.** The projected
   `sqlite3Get4byte` uses `memcpy` and `__builtin_bswap32`; the semantics of
   those operations are taken from the C library and compiler, not proved
   here.
6. **The projection is not a preprocessor output.** It is a hand-selected
   verbatim slice. Its compilation is evidence that the slice is a well-formed
   translation unit under the recorded flags, not that it is textually
   identical to the preprocessed `wal.c`.

## 8. What this pin does not claim

- No Lean semantics, Lean theorem or kernel-checked claim. No Lean source is
  involved in this pin.
- No correspondence from these C sources or this ABI to compiler output or
  machine code.
- No WAL runtime behaviour: no I/O, checkpointing, crash recovery or SQLite
  correctness claim. Those are separate obligations.
- The layout table is one compiler's observation for one target profile, not
  a portability guarantee.
