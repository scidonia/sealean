# shadow-utils newuidmap source pin and target profile

This page is the normative record of the shadow-utils source pin behind the
SeaLean `newuidmap` work. It names the pinned release and commit, the source
closure and its digests, one x86-64 LP64 target profile, the declared
configuration profile, the selected helper implementations, the source map,
the C grammar and feature inventory that feeds N4, the commands that
regenerate and verify the tracked artifacts, the licence position, and the
limits of the claim.

The tracked artifacts are `c/newuidmap/pins.tsv`, `c/newuidmap/source-map.tsv`
and `tools/newuidmap_source_pin.sh`. No shadow-utils tree, tarball or
generated header is committed: the manifest of digests is the identity of the
pin, and the source tree is supplied by the caller.

## 1. Pinned source

- Project: shadow-utils.
- Release: **4.21.0-rc1** (`configure.ac:7`).
- Commit: `038dee1daf6f100f1c5f290d70c0f2aff79c6b37`.
- Remote: `https://github.com/shadow-maint/shadow`.

`c/newuidmap/pins.tsv` is tab-separated with the columns `role`, `path` and
`sha256`. It has one `config` row (`configure.ac`), 55 `pinned` rows and one
`template` row (`libsubid/subid.h.in`), 57 data rows in total, sorted by
`(role, path)` under `LC_ALL=C`. Every path is relative to the supplied source
root and every digest is the sha256 of that file's bytes.

### Closure derivation

The closure is derived by walking quoted `#include "..."` directives
breadth-first from six translation units:

- `src/newuidmap.c`
- `lib/idmapping.c`
- `lib/subordinateio.c`
- `libsubid/api.c`
- `lib/nss.c`
- `lib/commonio.c`

A target resolves against the includer's directory, then `lib/`, `libsubid/`,
`src/` and the source root. The candidate is normalized before it is
classified, so a path such as `lib/../libsubid/subid.h` is recognized by its
normalized name. The walk reaches 48 pinned paths: the six translation units
and 42 project headers.

Nine closure paths are not quoted-include targets of the walk:

- `configure.ac`, read by the build rather than by a translation unit;
- the seven helper translation units `lib/alloc/calloc.c`,
  `lib/alloc/malloc.c`, `lib/alloc/reallocf.c`, `lib/atoi/a2i.c`,
  `lib/atoi/strtoi/strtoi.c`, `lib/atoi/strtoi/strtou.c` and
  `lib/atoi/strtoi/strtou_noneg.c`, which are included by nothing. Five of
  them (`malloc.c`, `reallocf.c`, `strtoi.c`, `strtou.c`,
  `strtou_noneg.c`) include headers that define `inline` functions;
  `calloc.c` and `a2i.c` include macro-only headers and carry no function
  definition;
- `libsubid/subid.h.in`, the template for the generated public header.

48 + 9 = 57, which is the manifest row count.

### Generated files

`config.h` is configure output. `libsubid/subid.h` is generated from the
pinned template `libsubid/subid.h.in`. Neither generated file is pinnable as
source, and neither is committed. The pin check reports both as `SKIP`, never
as `PASS`; the template itself is pinned and has a digest row.

### Extern boundary

The closure pins declarations, not every definition they name. Four project
functions are declared by pinned headers and defined outside the closure:
`getdef_ulong` (`lib/getdef.h:22`), `log_get_progname` and `log_get_logfd`
(`lib/shadowlog.h:36, 38`), and `samedev_openat` (`lib/fs/open/open.h:13`).
Their implementations are N5 extern obligations, not pinned definitions.
`getpw_uid_or_nam` is different: it is an inline definition in the pinned
header `lib/shadow/passwd/getpw.h:17, 21-27`, so it is part of the pin.

## 2. Target profile

The observations below were taken on the recording host without building
project code. Widths are observations of one target, not proofs.

```sh
uname -m
getconf LONG_BIT
getconf WORD_BIT
getconf CHAR_BIT
getconf UINT_MAX
getconf ULONG_MAX
cc --version
```

Observed output:

```text
x86_64
64
32
8
4294967295
18446744073709551615
cc (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0
```

Widths on this profile:

| Type | Bits | Basis |
|---|---:|---|
| `unsigned int` | 32 | `getconf UINT_MAX` is 4294967295 |
| `unsigned long` | 64 | `getconf ULONG_MAX` is 18446744073709551615 |
| `size_t` | 64 | LP64 target; `LONG_BIT` is 64 |
| `ptrdiff_t` | 64 | LP64 target |
| `uid_t` | 32 | host header mapping below |
| `gid_t` | 32 | host header mapping below |
| pointer | 64 | LP64 target |
| endianness | little | x86-64 target |

The host C library supplies the numeric typedefs used by the pinned code. In
`/usr/include/x86_64-linux-gnu/bits/typesizes.h:39-40`, `__UID_T_TYPE` and
`__GID_T_TYPE` are both `__U32_TYPE`. In
`/usr/include/x86_64-linux-gnu/bits/types.h:112`, `__U32_TYPE` is
`unsigned int`; line 114 defines `__ULONGWORD_TYPE` as `unsigned long int`.

These are observations for the recorded compiler and target. They are not a
portability statement and not a refinement theorem.

## 3. Configuration profile

The profile below is declared, not built: no `config.h` was produced, and none
is committed. Each row names the branch it selects or leaves out in the pinned
closure.

| Define | Declared value | Source anchor | Effect in the closure |
|---|---|---|---|
| `ENABLE_SUBIDS` | 1 | `configure.ac:287-303`, `AC_DEFINE` at 295 | enables `lib/subordinateio.c:7` and the subid declarations |
| `HAVE_SEPRINTF` | undefined | `configure.ac:44-50` checks libc functions | `lib/string/sprintf/seprintf.h:18-27, 30-43, 46-63` supplies the inline functions under `#if !defined(HAVE_SEPRINTF)` |
| `SHADOWGRP` | 1 (configure default) | default at `configure.ac:103-112`, define at 265 | guards the gshadow declarations at `lib/prototypes.h:79-92` |
| `USE_SYSLOG` | 1 (configure default) | default at `configure.ac:148-158`, define at 211 | with `ENABLE_NLS` undefined, selects the `#else` branch at `lib/io/syslog.h:32-33`, so `SYSLOG_` expands to `syslog(__VA_ARGS__)` |
| `ENABLE_LASTLOG` | undefined (configure default no) | default at `configure.ac:127-133`, define at 315 | guards `lib/prototypes.h:31-33` |
| `USE_NSCD` | undefined | `configure.ac:225` | guards `lib/nscd.h:7` |
| `USE_SSSD` | undefined | `configure.ac:231` | guards `lib/sssd.h:12` |
| `WITH_SELINUX` | off for this profile | option at `configure.ac:168-171`, define at 456 | guards `scontext` at `lib/commonio.h:92-94` and the SELinux writes at `lib/commonio.c:870-945` |
| `WITH_AUDIT` | off for this profile | option at `configure.ac:159-161`, define at 407 | guards `lib/prototypes.h:163` |
| `WITH_TCB` | off for this profile | option at `configure.ac:177-180`, define at 481 | guards `lib/commonio.c:31-33, 572-578` |
| `USE_PAM` | off for this profile | option at `configure.ac:162-164`, define at 537 | guards `lib/prototypes.h:42, 181, 288-292, 299, 329, 376, 432` |
| `ENABLE_NLS` | off for this profile | `AM_GNU_GETTEXT` at `configure.ac:581` | undefined selects the identity `_()` at `lib/defines.h:23`; with `USE_SYSLOG=1`, `SYSLOG_` resolves to `syslog(__VA_ARGS__)` at `lib/io/syslog.h:32-33` |

`WITH_AUDIT`, `WITH_SELINUX`, `WITH_TCB` and `USE_PAM` default to `maybe` and
are defined only when configure finds their headers and libraries. The
declared profile selects them off. `ENABLE_NLS` follows `AM_GNU_GETTEXT`; it
is declared off here. The `ENABLE_SUBIDS` branch is entered only when
`AC_CHECK_SIZEOF` finds `uid_t` and `gid_t` at least 4 bytes
(`configure.ac:291-294`); the LP64 profile in section 2 gives both 32 bits.
Because no configure step is performed, these values are declarations about a
chosen profile, not readings of a generated file.

With `USE_SYSLOG=1` and `ENABLE_NLS` undefined, both `lib/io/syslog.h:28` and
`:30` are false, so `lib/io/syslog.h:32-33` defines `SYSLOG_(...)` as
`syslog(__VA_ARGS__)`. `lib/defines.h:15-26` takes its `#else` branch at line
18, and line 23 defines `_(Text)` as `Text`.

Compiler branch selection:

- `__GNUC__` is 13 and `__GNUC_MINOR__` is 3. At `lib/typetraits.h:14-24` the
  `__GNUC__ >= 16` test is false, so the `typeof`-based `maxof`/`minof`
  definitions are selected.
- At `lib/attr.h:43-47` the `__GNUC__ >= 11` test is true, so `ATTR_MALLOC` is
  `[[gnu::malloc(deallocator)]]`.

Include roots are the includer's directory first, then `lib/`, `libsubid/`,
`src/` and the source root, matching the closure walk.

Residual trust: `config.h` is configure output and is not pinned. The values
above are declared from configure's defaults and the observed compiler;
`USE_NSCD`, `USE_SSSD` and `ENABLE_NLS` are declared off against their
configure default and are profile choices, not inferred outcomes, and none is
read from a generated file. No `config.h` is invented or committed.

## 4. Helper providers

The selected implementations, with anchors in the pinned tree:

### Conversion

- `a2i` macro: `lib/atoi/a2i.h:21-44`.
- `strtoi_`: `lib/atoi/strtoi/strtoi.h:21-61`.
- `strtou_`: `lib/atoi/strtoi/strtou.h:21-61`.
- `strtou_noneg`: `lib/atoi/strtoi/strtou_noneg.h:21-37`; it delegates to
  `strtoi_`/`strtou_` after rejecting a negative result.
- `get_uid`: `lib/atoi/getnum.h:26, 43-47`.
- Consumers: `lib/idmapping.c:56-80` has three `a2i(unsigned long, ...)`
  calls at 59, 66 and 73; `lib/subordinateio.c:121-128` parses a subordinate
  range with the same macro.

### Allocation

- `calloc_T`: `lib/alloc/calloc.h:17-22`; `xcalloc_T` at 26.
- `malloc_T`: `lib/alloc/malloc.h:18-23`; `xmalloc_T` at 27; the inline
  `mallocarray` declaration and definition at `30-40`.
- `reallocf_T`: `lib/alloc/reallocf.h:18-24`; the inline `reallocarrayf`
  declaration and definition at `29-45`.
- `exit_if_null`: `lib/exit_if_null.h:26-45`.
- `free` is the C library function.
- Consumers: `lib/idmapping.c:49-59`, `192-194`, `226-228` and
  `lib/subordinateio.c:45-68`, `946-981`.

### Subid and NSS lookup

- `have_sub_uids`: `lib/subordinateio.c:638-651`.
- `have_range`: `lib/subordinateio.c:560-606`.
- `want_subuid_file`: `lib/subordinateio.c:714-721`.
- `nss_init`: `lib/nss.c:54-171`; `get_subid_nss_handle` is used throughout
  that function, and the operations table is `struct subid_nss_ops` at
  `lib/prototypes.h:223-284`.
- libsubid entry points: `libsubid/api.c`, with `subid_get_uid_ranges` at 58.
- `is_same_user`: `lib/subordinateio.c:162-179`.
- `getpw_uid_or_nam`: inline at `lib/shadow/passwd/getpw.h:17, 21-27`.

### Helper translation units

The seven `.c` files named in section 1 are closure members that no other file
includes. `lib/alloc/malloc.c`, `lib/alloc/reallocf.c`,
`lib/atoi/strtoi/strtoi.c`, `lib/atoi/strtoi/strtou.c` and
`lib/atoi/strtoi/strtou_noneg.c` include headers that define `inline`
functions. `lib/alloc/calloc.c` and `lib/atoi/a2i.c` include macro-only
headers and carry no function definition; they are pinned with the same shape
so the closure is complete.

## 5. Source map

`c/newuidmap/source-map.tsv` is tab-separated with one header row and 44 data
rows:

```text
consumer	path	start	end	anchor
```

Invariants, asserted by the pin check on parsed columns:

1. `consumer` is one of `N2`, `N3`, `N4`, `N5`, `N6`, `N8`, and each appears
   at least once.
2. `path` has a `pinned` row in `c/newuidmap/pins.tsv`.
3. `1 <= start <= end <= line count of path`.
4. `anchor` occurs literally in the inclusive slice `start..end`; it is not a
   regular expression.
5. Rows are sorted by `(consumer, path, start)` with numeric `start`
   comparison, so `1158` follows `835`.

A span is a locating window, not a construct bound. Several rows begin in a
comment or end before a closing brace. The invariants are bounds and literal
anchor containment; they do not claim that a span is exactly one function.

| Consumer | Purpose |
|---|---|
| N2 | conversion helpers and their `a2i` call sites |
| N3 | allocation helpers and their call sites |
| N4 | the three proof-path translation units in full |
| N5 | extern boundaries and their call sites |
| N6 | serializer: `ULONG_DIGITS`, the `seprintf` loop, `write_full` |
| N8 | file backend: commonio read path, `is_same_user`, `range_exists`, `find_range`, `have_range` |

The map's `consumer` column is a locator for the roadmap item that reads the
span. It is not a proof of relevance and does not enlarge any admission.

Regeneration and verification:

```sh
bash tools/newuidmap_source_pin.sh --print-map > c/newuidmap/source-map.tsv
bash tools/newuidmap_source_pin.sh --check --source "$SHADOW_SRC"
```

## 6. C grammar and feature inventory

This inventory is an input to N4, not an admission. Each construct names its
anchor lines (in the pinned tree, or out-of-closure for the item that records
the absence) and one of three tags: `consumed by the proof path`, `pinned but
outside the path`, or `not pinned`. N4 decides what to admit, and every gap it
adds needs a positive and a negative check.

| # | Construct | Anchor | Status |
|---:|---|---|---|
| 1 | GNU statement expressions `({ ... })` | `lib/atoi/a2i.h:22-44`; `lib/alloc/calloc.h:20-22`; `lib/alloc/malloc.h:21-23`; `lib/alloc/reallocf.h:21-24`; `lib/sizeof.h:21`; `lib/exit_if_null.h:27-32` | consumed by the proof path |
| 2 | `_Generic` selection | `lib/atoi/a2i.h:30-39`; `lib/typetraits.h:40-45`; `lib/sizeof.h:19`; `lib/alloc/reallocf.h:22`; `lib/memory/memdup/memdup.h:22-26`; `lib/cast.h:12`; `lib/string/strcmp/strcaseprefix.h:25` | consumed by the proof path |
| 3 | `typeof` | `lib/sizeof.h:19`; `lib/typetraits.h:18-19, 22, 38-46` | consumed by the proof path |
| 4 | GNU `?:` elvis operator | `lib/alloc/reallocf.h:26, 40` | consumed by the proof path |
| 5 | `__builtin_types_compatible_p` | `lib/typetraits.h:27-30` | consumed by the proof path |
| 6 | Variadic macros, `__VA_ARGS__`, `__VA_OPT__` | `lib/macro.h:13-14`; `lib/io/fprintf.h:20-34`; `lib/io/syslog.h:28-74`; `lib/string/sprintf/stprintf.h:21-25`; `lib/attr.h:31-59` | consumed by the proof path |
| 7 | `__has_include`, `__has_c_attribute` | `lib/sizeof.h:12`; `lib/defines.h:44`; `lib/attr.h:8-10`; `lib/shadow/gshadow/sgrp.h:15` | consumed by the proof path |
| 8 | C23 attribute syntax `[[gnu::...]]`, `[[maybe_unused]]`, `[[noreturn]]` | `lib/attr.h:13-59` | consumed by the proof path |
| 9 | `inline` definitions with companion translation units | `lib/atoi/strtoi/strtoi.h:21-61` and `lib/atoi/strtoi/strtoi.c:12-13`; `lib/atoi/strtoi/strtou.h:21-61` and `lib/atoi/strtoi/strtou.c:12-13`; `lib/atoi/strtoi/strtou_noneg.h:21-37` and `lib/atoi/strtoi/strtou_noneg.c:12-13`; `lib/alloc/malloc.h:30-40` and `lib/alloc/malloc.c:16`; `lib/alloc/reallocf.h:29-45` and `lib/alloc/reallocf.c:16`; `lib/string/sprintf/seprintf.h:18-63`; `lib/shadow/passwd/getpw.h:17-27`; `lib/string/strtok/strsep2arr.h:27-48` | consumed by the proof path |
| 10 | `static_assert` | `lib/subordinateio.c:354` | consumed by the proof path |
| 11 | Bitfields | `lib/commonio.h:27, 111-115` | consumed by the proof path |
| 12 | Compound literals and aggregate initializers | `lib/atoi/a2i.h:30`; `lib/typetraits.h:41-44`; `lib/sizeof.h:19-22`; `lib/idmapping.c:128`; `src/newuidmap.c:29`; `lib/subordinateio.c:150-158, 530-548, 738-756` | consumed by the proof path |
| 13 | Function pointers and arrays of function pointers | `lib/commonio.h:33-61`; `lib/prototypes.h:223-284`; `lib/nss.c:130-145` | consumed by the proof path |
| 14 | `restrict` | `lib/atoi/getnum.h:22-26`; `lib/atoi/strtoi/strtoi.h:22-23`; `lib/atoi/strtoi/strtou.h:22-23`; `lib/atoi/strtoi/strtou_noneg.h:21-22`; `lib/string/sprintf/seprintf.h:21-26, 32, 48` | consumed by the proof path |
| 15 | Parameter array declarator `char *a[restrict n]` | `lib/string/strtok/strsep2arr.h:29-30, 35` | consumed by the proof path |
| 16 | `char end[0]` static array parameter | `lib/string/sprintf/seprintf.h:21-22, 25-26, 32, 48` | consumed by the proof path |
| 17 | `#pragma GCC diagnostic push/error "-Wpadded"/pop` | `libsubid/subid.h.in:13-14, 30` | consumed by the proof path |
| 18 | `<stdatomic.h>` `atomic_flag`, `atomic_bool` and atomic operations | `lib/nss.c:10, 35-36, 41, 61-78` | consumed by the proof path |
| 19 | C99 `bool`, `true`, `false` | `lib/commonio.h:27, 111-115`; `<stdbool.h>` throughout the closure | consumed by the proof path |
| 20 | Declaration in a `for` initializer | `lib/idmapping.c:58` | consumed by the proof path |
| 21 | `switch` and `enum` | `lib/subordinateio.c:903-918`; `libsubid/subid.h.in:32-42` | consumed by the proof path |
| 22 | `goto` and labels | `lib/commonio.c:219-222`; `lib/nss.c:78-166` | consumed by the proof path |
| 23 | Variadic functions, `va_list`, `va_start`, `va_end` | `lib/string/sprintf/seprintf.h:30-63`; `lib/string/sprintf/stprintf.h:32-53`; `lib/io/fprintf.h:42-62` | consumed by the proof path |
| 24 | Integer conversions, promotions and casts | `lib/idmapping.c:59-73`; `lib/atoi/strtoi/strtoi.h:22-28`; `lib/atoi/strtoi/strtou.h:22-28`; `lib/sizeof.h:23`; `lib/typetraits.h:20-23`; `lib/macro.h:13-14` | consumed by the proof path |
| 25 | Pointer arithmetic and difference | `lib/string/sprintf/seprintf.h:56`; `lib/idmapping.c:194, 217` | consumed by the proof path |
| 26 | String-literal concatenation | `lib/sizeof.h:31`; `lib/io/syslog.h:74` | consumed by the proof path |
| 27 | `void *` implicit conversions from allocator calls | `lib/idmapping.c:49-59`; `lib/subordinateio.c:45-60` | consumed by the proof path |
| 28 | Generated-header inclusion and subdirectory resolution | `src/newuidmap.c:7`; `lib/nss.c:15`; `lib/subordinateio.c:15`; `libsubid/api.c:18`; `lib/prototypes.h:219` | consumed by the proof path |
| 29 | `#ifdef __cplusplus` `extern "C"` guards | `libsubid/subid.h.in:44-46, 174-176` | consumed by the proof path |
| 30 | Comments and `#undef NDEBUG` before `<assert.h>` | `lib/subordinateio.c:36-37`; `lib/commonio.c:43-44` | consumed by the proof path |
| 31 | `do { } while (0)` macro idiom | `lib/io/fprintf.h:27-34` | consumed by the proof path |
| 32 | Designated initializers | outside the closure: `lib/copydir.c:797-804`; `lib/fs/open/open.c:35-36` | not pinned |
| 33 | `MAYBE_UNUSED`, `NORETURN`, `ATTR_*` | `lib/attr.h:13-59`; `lib/commonio.c:835` | consumed by the proof path |
| 34 | Kernel UAPI structs and constants | `lib/idmapping.c:15-17`; `112-114`; `127-128`; `179, 185`; `114` | consumed by the proof path |
| 35 | Extern surface | `lib/idmapping.c:114, 171, 179, 211-222`; `lib/fs/open/open.h:13`; `lib/nss.c:120-154`; `lib/atoi/strtoi/strtoi.h:47`; `lib/atoi/strtoi/strtou.h:47`; `src/newuidmap.c:114` | consumed by the proof path |

The search for designated initializers was
`grep -REn '^[[:space:]]*\.[A-Za-z_][A-Za-z0-9_]*[[:space:]]*=' lib libsubid src/newuidmap.c`.
Its only hits are the two files above, both outside the closure; positional
aggregate initializers dominate the pinned code.

### Pinned but outside the path

The pinned translation units also contain code the `newuidmap` path does not
reach. It is pinned so that a later change to it is visible, but it is outside
the admission surface:

- the backup and lock paths of `lib/commonio.c`: `create_backup` is declared
  at 53 and defined at 235, the `commonio_close` backup site is at `868-880`,
  and `commonio_lock_nowait`/`commonio_lock` are defined at 320 and 351;
- the SELinux context handling at `lib/commonio.c:870-945` and the
  `scontext` field at `lib/commonio.h:92-94`;
- the gshadow declarations guarded by `SHADOWGRP` at
  `lib/prototypes.h:79-92`, and the fallback `struct sgrp` at
  `lib/shadow/gshadow/sgrp.h:18`.

These anchors are tagged `pinned but outside the path`. They do not add a
grammar item; they record where pinned bytes exist outside the proof path.

## 7. Reproducing the pin

The commands below are ordered so that each named input exists before it is
used. The reproduction block runs `bash`, `git` and `mktemp` directly; the
pin tool and its contract also use `sha256sum`, `cmp`, `awk`, `sed`, `grep`,
`readlink`, `cp`, `rm`, `tail`, `tr` and `wc`. Only the clone needs
the network; the pin tool and its independent harness never fetch.

```sh
SHADOW_SRC=$(mktemp -d)/shadow
git clone --quiet https://github.com/shadow-maint/shadow "$SHADOW_SRC"
git -C "$SHADOW_SRC" checkout --quiet --detach 038dee1daf6f100f1c5f290d70c0f2aff79c6b37

bash tools/newuidmap_source_pin.sh --check --source "$SHADOW_SRC"
bash tools/newuidmap_source_pin.sh --manifest --source "$SHADOW_SRC" \
  > c/newuidmap/pins.tsv
bash tools/newuidmap_source_pin.sh --print-map \
  > c/newuidmap/source-map.tsv
bash c/newuidmap/pin_contract.sh --source "$SHADOW_SRC"
```

Expected results: the first command ends with
`67 passed, 0 failed, 2 skipped` and exits 0; the two regeneration commands
produce byte-identical files; the last command ends with
`15 passed, 0 failed` and exits 0. The two `SKIP generated ...` rows name
`config.h` and `libsubid/subid.h`.

The regeneration commands are the only way the two tab-separated files are
produced. Neither file is edited by hand.

## 8. Licence and provenance

shadow-utils is BSD-3-Clause: `COPYING:1` declares
`SPDX-License-Identifier: BSD-3-Clause`, and the pinned files carry per-file
SPDX headers. No upstream bytes are committed. The repository holds only
digests, relative paths and line anchors, so no licence is asserted over
upstream text. The pin's identity is the commit id together with the 57
digests in `c/newuidmap/pins.tsv`.

## 9. Residual trust

1. **Generated files are not pinned.** `config.h` and `libsubid/subid.h` are
   configure and build output. Their absence is reported as `SKIP`, so a
   green pin check does not certify them.
2. **The configuration profile is declared.** Section 3 records the selected
   branches from configure defaults and the observed compiler. No configure
   step is performed and no generated configuration file is read.
3. **Widths are observed, not proved.** Section 2 records one host's
   `getconf` output and the host header definitions. A different target can
   differ, and the pin does not constrain it.
4. **Preprocessor conditions are not evaluated.** The walk follows quoted
   project includes textually, including includes inside `#ifdef` branches
   (for example `lib/subordinateio.c:9-15` under `#ifdef ENABLE_SUBIDS`).
   Angle-bracket system headers and branches selected or excluded by
   generated configuration are outside the walk.
5. **Spans and anchors are textual.** An upstream edit shifts lines; the
   digest catches file drift and the anchor check catches a stale span. A
   deliberate upstream change is a new pin, not a repair.
6. **Spans locate regions.** The map asserts bounds and literal anchor
   containment, not exact function or construct boundaries.
7. **The C library and compiler are assumed.** The semantics of libc
   functions and compiler builtins used by the pinned code are taken from
   those implementations, not proved here.

## 10. What this pin does not claim

- No Lean theorem, Lean model or kernel-checked statement. The pin is a
  digest manifest, a line map and a prose inventory.
- No C admission. Section 6 is input to N4; it admits nothing.
- No build, object-file or ABI claim. No project source is compiled.
- No `newuidmap` runtime behaviour, capability handling or mapping
  correctness.
- No correspondence between these sources and compiler output or machine
  code.
