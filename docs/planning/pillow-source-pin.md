# Pillow JPEG decoder source pin and target profile

This page is the normative record of the source pin behind the SeaLean Pillow
JPEG work. It names the pinned releases, their digests and helper closure, one
x86-64 little-endian LP64 libjpeg-turbo build, the verbatim decoder
projections and their line mapping, the commands that regenerate and check all
of it, the licence position, the libjpeg decompression contract the projected
code relies on, and the limits of the claim. The tracked artifacts are
`c/pillow/pins.tsv`, the eight projections `c/pillow/jpegdecode_13.c`,
`c/pillow/jpegdecode_12.c`, `c/pillow/decode_setimage_13.c`,
`c/pillow/decode_setimage_12.c`, `c/pillow/jpeg_state.h`,
`c/pillow/imaging_codec_state.h`, `c/pillow/imaging_codec_state_12.h` and
`c/pillow/libjpeg_contract.c`, their map `c/pillow/source-map.tsv`,
`c/pillow/layout_probe.c`, `c/pillow/layout_probe_12.c`,
`c/pillow/make_sof3_witness.c`, the two fixtures
under `c/pillow/witness/`, and `tools/pillow_source_pin.sh`; the behavior
contract is `c/pillow/pin_contract.sh`.

No Pillow or libjpeg-turbo tree, tarball or generated header is committed.
The only upstream bytes in the repository are the 1103 projected records,
their line mapping, the two witness fixtures and the generator; the trees are
fetched, not redistributed.

## 1. Pinned source

- Pillow **12.3.0**: `https://github.com/python-pillow/Pillow/releases/tag/12.3.0`,
  tarball `https://codeload.github.com/python-pillow/Pillow/tar.gz/refs/tags/12.3.0`,
  sha256 `d7ce60fdf8b3d3b4370ea213834d7c852b1ca16396d4e75e5046be815b11b2fb`.
- Pillow **13.0.0**: `https://github.com/python-pillow/Pillow/releases/tag/13.0.0`,
  tarball `https://codeload.github.com/python-pillow/Pillow/tar.gz/refs/tags/13.0.0`,
  sha256 `edf59ba26a21ea6d7e6a3755fe139a57297704591c4113ad470dac9ac2ccaf5e`.
- libjpeg-turbo **3.1.4**: `https://github.com/libjpeg-turbo/libjpeg-turbo/releases/tag/3.1.4`,
  tarball `https://codeload.github.com/libjpeg-turbo/libjpeg-turbo/tar.gz/refs/tags/3.1.4`,
  sha256 `3a581ad5a3060cee69487aae0bc71a1f3be94b89f92215e32b43742ec4a5055c`.

The three tarball digests are reproduced by the fetch step in section 5. The
release files are also published as PyPI sdists; those are release identity
records only. No step of this pin fetches an sdist, projects an sdist, or
claims an equality between an sdist and a tag tree:

| Release | PyPI sdist sha256 | sdist bytes |
|---|---|---:|
| Pillow 12.3.0 | `3b8182a766685eaa002637e28b4ec8d6b18819a0c71f579bf0dbaa5830297cce` | 47025035 |
| Pillow 13.0.0 | `cdcd1ba258178f7356d74170c9a81ba4eab6a5d55748bc402a5a2a6fe6be3510` | 47058631 |

The security case is advisory **GHSA-8g5g-8vmr-9782** / **CVE-2026-112403**.
Its affected commit is `e41083f383c9cd3db95de52564cc0b6452313d4a`
("Improve reference handling in encode.c (#9920)", 2026-08-29) and its patched
commit is `242a059aedc1935097d9aa1dc3f099750467ba75` ("Reject JPEG streams
whose scanlines are wider or have more components", #10131, 2026-10-06).

The pin binds the release tags, not the advisory commits. The two commits were
fetched once to establish identity, and the measured byte relations are:

| file | 12.3.0 tag | 13.0.0 tag | affected `e41083f` | patched `242a059` |
|---|---|---|---|---|
| `src/libImaging/JpegDecode.c` | `895fc76b3f04e93fbc8a31f952e168432ecd140ae38fc1bba3c70d5803ed4682` | `9c575a6e9e1247f06635047862cca39873e9d888a51b5d592ee0f57965f4c5df` | `895fc76b…` (equal to the 12.3.0 tag) | `9c575a6e…` (equal to the 13.0.0 tag) |
| `src/decode.c` | `766d0646b14975cb323806c46ba7dbc0eafa76f66ce3021812d549607188c305` | `c812afb725d8d11b7724368e9f2b9d00398ed43c63ff6ca6155c64683cfc71da` | `32f7439693985beb3cb96402dae2985720e095d1d72a9a0fa955eeb2cf32bf17` (differs from the tag) | not recorded |
| `src/PIL/JpegImagePlugin.py` | `27ebe8f59a7a12e40277f8f84ce4637c300145e181fb5bd05ad894b89c391bb1` | `43ede4e4c76826e9c4ce9b7dbcfbae61abb09b9955816a88a0d775de28220bba` | `4e55d2abe147b27631ab46e248551308a04b2ab4ae9af2fafac36a418d7c7bde` | not recorded |

The affected commit's `src/decode.c` is not the 12.3.0 tag file, but its lines
222–231 are the allocation block quoted in section 9 — `if (state->bits > 0)`
through `if (!state->buffer) {` — the same text the 12.3.0 tag carries at the
same line numbers. The `JpegDecode.c` equality is what links the advisory to
the two pinned releases: 12.3.0 carries the affected decoder body and 13.0.0
carries the patched one.

`c/pillow/pins.tsv` pins the closure by sha256. Its schema is `role`, `root`,
`path`, `sha256`, tab-separated. `pinned` rows are read under the named source
root, `generated` under the libjpeg build root, `fixture` under the repository
root. Rows are ordered by a declared role order (`pinned`, `generated`,
`fixture`), then by a declared root order (`pillow123`, `pillow130`,
`libjpeg`, `libjpeg-build`, `repo`), then by path under `LC_ALL=C`; the order is
declared, not lexical:

```text
role	root	path	sha256
pinned	pillow123	LICENSE	15181e7363dca9aed78b79bebebc7fde7f1814b8bd311ea3b87ae8ccadfc185b
pinned	pillow123	src/PIL/ImageFile.py	983c4f35e0c51046d4c636998ec77000cd2da208870a03b205e104cd0b2df629
pinned	pillow123	src/PIL/JpegImagePlugin.py	27ebe8f59a7a12e40277f8f84ce4637c300145e181fb5bd05ad894b89c391bb1
pinned	pillow123	src/decode.c	766d0646b14975cb323806c46ba7dbc0eafa76f66ce3021812d549607188c305
pinned	pillow123	src/libImaging/Imaging.h	95909de733446fccf4a613efd8b708231d4497356b1f44671fd110206aa68a23
pinned	pillow123	src/libImaging/Jpeg.h	6c8e541d259afb406418d1af3bbc3dda437274e60012bee23dd136ed91211850
pinned	pillow123	src/libImaging/JpegDecode.c	895fc76b3f04e93fbc8a31f952e168432ecd140ae38fc1bba3c70d5803ed4682
pinned	pillow130	LICENSE	15181e7363dca9aed78b79bebebc7fde7f1814b8bd311ea3b87ae8ccadfc185b
pinned	pillow130	src/PIL/ImageFile.py	55a48a69263e4b4d52fc3b419103c92836cf259a4f6383f93d65e1f22aab0c04
pinned	pillow130	src/PIL/JpegImagePlugin.py	43ede4e4c76826e9c4ce9b7dbcfbae61abb09b9955816a88a0d775de28220bba
pinned	pillow130	src/decode.c	c812afb725d8d11b7724368e9f2b9d00398ed43c63ff6ca6155c64683cfc71da
pinned	pillow130	src/libImaging/Imaging.h	afb08dabaf9a40b6ed1a3476130988534c02b79cdf18c9188080438a299f1645
pinned	pillow130	src/libImaging/Jpeg.h	4ee36ded65d00821baf1df8b4dfe2ed36fa7667f6997356cd1b8ff56509d4f80
pinned	pillow130	src/libImaging/JpegDecode.c	9c575a6e9e1247f06635047862cca39873e9d888a51b5d592ee0f57965f4c5df
pinned	pillow130	src/libImaging/Unpack.c	07ad55ca18714f0a37197e374a3d41fc195ee78a6a6d408b760ad8a10fce31d1
pinned	libjpeg	LICENSE.md	e10114e6e40f3d0311c401ca25245ac5ef459a43c20f976fd63f03e816f5741f
pinned	libjpeg	README.ijg	75815e3bf6484201a3c3d17a1bbf10f2e8e3237f84df10a2357ea896db2a81d6
pinned	libjpeg	src/jdlossls.c	d20d42182813833fb051cff5e733415daa18f1e0fa3fbe01aaf7785b4af9af4a
pinned	libjpeg	src/jdmaster.c	aeaf73d414cdac5fe34c9c5ae3594a22433c241e56da927d8d77231ee9663c7d
pinned	libjpeg	src/jmorecfg.h	b86b4abf452d39b737cb45503591e04e9ca38c5fd0e90d429387d0464005a28b
pinned	libjpeg	src/jpeglib.h	dc3e8220f34b7e9f9e48620f5cb8dc070834feb3214bb12bbad78478ebb29e60
generated	libjpeg-build	jconfig.h	648c47b4389d4309f468df1b351b8ae87eed97afaa703028c5f1adb6c641aab8
fixture	repo	c/pillow/witness/sof3_1200x1100.jpg	75b1b73205970f4f4ef86a1098ae29bb5744355b06303de58b23df4863852151
fixture	repo	c/pillow/witness/baseline_dct_1200x1100.jpg	57893874ee4287f27e9a66b05a95807cb0422f91480e6049c439f81f6791cca1
```

That is 21 `pinned` rows across the three source trees, one `generated` row
and two `fixture` rows: 24 rows.

Why each closure member is pinned:

- Both Pillow `LICENSE` files and libjpeg-turbo's `LICENSE.md` and
  `README.ijg`: the licence position of section 6 is reproducible from pinned
  bytes. The two Pillow licence files are byte-identical.
- `src/PIL/JpegImagePlugin.py` in both versions: supplies the `draft()` method
  that derives the `s=2` geometry of section 10. The projected line ranges
  12.3.0:428–466 and 13.0.0:439–477 are byte-identical.
- `src/libImaging/Imaging.h` in both versions: declares `struct
  ImagingCodecStateInstance`, whose `xsize`, `bits`, `bytes`, `planes` and
  `buffer` fields the projected `decode.c` block writes; the declaration and
  `planes` differ between the versions.
- `src/PIL/ImageFile.py` in both versions: the load loop that calls
  `setimage` and supplies `state->shuffle` and the row extent.
- `src/libImaging/Unpack.c` in 13.0.0: the mode-L unpacker that consumes
  `state->xsize` samples from the row buffer.
- `src/libImaging/Jpeg.h` in 12.3.0, not projected: within the projected lines
  1–52 the only difference from 13.0.0 is the include style at line 11
  (`"jpeglib.h"` against `<jpeglib.h>`), so one state projection serves both
  versions. 13.0.0 continues past line 52 with encoder declarations that no
  decoder projection uses.
- `src/decode.c` in both versions: the `_setimage` row-buffer allocation block
  is projected per version. The 13.0.0 `planes` branch is reachable only for
  the 2- and 4-bit planar raw modes; JPEG decodes with `state->planes == 0`,
  so the non-`planes` formula applies.
- The six libjpeg files: the four `src/` files are projected; `LICENSE.md` and
  `README.ijg` carry the licence; `jmorecfg.h` and `jpeglib.h` are projected
  and are also included by `layout_probe.c`.

No preprocessor containment query is run, because no projection is compiled as
a delivered translation unit (section 7). The closure is declared, and
`--check` asserts containment: every `(root, file)` named by the map or by a
projection has a `pinned` row of the same root, and every declared closure row
is present exactly once.

## 2. Target profile

One ordinary libjpeg-turbo build is recorded, produced in a separate build
directory:

```sh
cmake -S "$LJ" -B "$LJB" \
  -DCMAKE_BUILD_TYPE=Release -DENABLE_SHARED=OFF -DWITH_SIMD=OFF
```

Compiler: `cc (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0`, target x86-64, LP64.
cmake 3.28.3, generator `Unix Makefiles`; cmake reports `WITH_JPEG8=OFF` (the
default). The resulting `jconfig.h` sha256 is
`648c47b4389d4309f468df1b351b8ae87eed97afaa703028c5f1adb6c641aab8`, with
`JPEG_LIB_VERSION` 62, `LIBJPEG_TURBO_VERSION` 3.1.4 and
`LIBJPEG_TURBO_VERSION_NUMBER` 3001004.

`D_LOSSLESS_SUPPORTED` has two views. `jmorecfg.h:221-225` promotes
`JPEG_INTERNALS` to `JPEG_INTERNAL_OPTIONS`, and only under
`JPEG_INTERNAL_OPTIONS` does `jmorecfg.h:265-266` define
`D_LOSSLESS_SUPPORTED`. A consumer of `jpeglib.h` therefore does not see it;
the library's own translation units do. The projected `libjpeg_contract.c`
retains the `#define` at lines 20–21 and the `jdmaster.c` use at 311–316, and
the 13.0.0 layout probe is compiled twice: once as a consumer, once with
`-DJPEG_INTERNAL_OPTIONS`, where it requires the macro and asserts the same
layout.

### Layout

`c/pillow/layout_probe.c` takes the projection's own preamble — Pillow's
`Imaging.h`, the same `#undef` block `JpegDecode.c` uses before `Jpeg.h`, then
the projected `jpeg_state.h` — and `_Static_assert`s every fact below. It
prints one tab-separated row per fact in this fixed order, 51 rows, observed
by compiling and running the probe with the recorded compiler. A build against
a different layout fails to compile instead of printing a different number.

```text
size	JDIMENSION	4
size	boolean	4
size	JSAMPLE	1
type	JPEGSTATE.size	1080
type	JPEGSTATE.align	8
field	JPEGSTATE.jpegmode	0
field	JPEGSTATE.rawmode	4
field	JPEGSTATE.draft	8
field	JPEGSTATE.scale	12
field	JPEGSTATE.cinfo	16
field	JPEGSTATE.error	648
field	JPEGSTATE.source	1016
type	ImagingCodecStateInstance.size	88
field	ImagingCodecStateInstance.count	0
field	ImagingCodecStateInstance.state	4
field	ImagingCodecStateInstance.errcode	8
field	ImagingCodecStateInstance.y	16
field	ImagingCodecStateInstance.xsize	24
field	ImagingCodecStateInstance.ysize	28
field	ImagingCodecStateInstance.xoff	32
field	ImagingCodecStateInstance.yoff	36
field	ImagingCodecStateInstance.shuffle	40
field	ImagingCodecStateInstance.bits	48
field	ImagingCodecStateInstance.bytes	52
field	ImagingCodecStateInstance.planes	56
field	ImagingCodecStateInstance.buffer	64
field	ImagingCodecStateInstance.context	72
type	jpeg_decompress_struct.size	632
type	jpeg_decompress_struct.align	8
macro	JPEG_LIB_VERSION	62
macro	LIBJPEG_TURBO_VERSION	3.1.4
macro	LIBJPEG_TURBO_VERSION_NUMBER	3001004
enum	JCS_GRAYSCALE	1
enum	JCS_RGB	2
enum	JCS_YCbCr	3
enum	JCS_CMYK	4
enum	JCS_YCCK	5
field	jpeg_decompress_struct.image_width	48
field	jpeg_decompress_struct.image_height	52
field	jpeg_decompress_struct.num_components	56
field	jpeg_decompress_struct.jpeg_color_space	60
field	jpeg_decompress_struct.out_color_space	64
field	jpeg_decompress_struct.scale_num	68
field	jpeg_decompress_struct.scale_denom	72
field	jpeg_decompress_struct.output_width	136
field	jpeg_decompress_struct.output_height	140
field	jpeg_decompress_struct.out_color_components	144
field	jpeg_decompress_struct.output_components	148
field	jpeg_decompress_struct.rec_outbuf_height	152
field	jpeg_decompress_struct.output_scanline	168
field	jpeg_decompress_struct.data_precision	296
```

`c/pillow/layout_probe_12.c` is the second probe. The 12.3.0 codec state is
Pillow's own struct and does not depend on the libjpeg configuration macros,
so it needs no internal view: the probe includes `<stdio.h>`, `<stddef.h>`,
`<Python.h>` and the 12.3.0 `src/libImaging/Imaging.h` (which must precede the
Python include directory), `_Static_assert`s every row, and prints 16 rows. It
is compiled by `--check` and by the contract with

```sh
cc -std=c11 -Wall -Wextra -Werror -Wno-ignored-qualifiers \
  -I "$ROOT/c/pillow" -I "$P12/src/libImaging" $(python3-config --includes) \
  -o "$TMP/layout_probe_12" "$ROOT/c/pillow/layout_probe_12.c"
```

The 12.3.0 codec-state rows, in the probe's fixed order, 16 rows:

```text
type	ImagingCodecStateInstance.size	80
type	ImagingCodecStateInstance.align	8
field	ImagingCodecStateInstance.count	0
field	ImagingCodecStateInstance.state	4
field	ImagingCodecStateInstance.errcode	8
field	ImagingCodecStateInstance.y	16
field	ImagingCodecStateInstance.xsize	24
field	ImagingCodecStateInstance.ysize	28
field	ImagingCodecStateInstance.xoff	32
field	ImagingCodecStateInstance.yoff	36
field	ImagingCodecStateInstance.shuffle	40
field	ImagingCodecStateInstance.bits	48
field	ImagingCodecStateInstance.bytes	52
field	ImagingCodecStateInstance.buffer	56
field	ImagingCodecStateInstance.context	64
field	ImagingCodecStateInstance.fd	72
```

Against 13.0.0 the struct is 80 bytes rather than 88 and has no `planes`:
`bytes` is at 52 in both versions, `buffer` is 56 rather than 64, `context` is
64 rather than 72, `fd` is at 72 and has no 13.0.0 counterpart, and the 13.0.0
`planes` occupies 56. `xsize` 24, `bits` 48 and `bytes` 52 are identical, and
so is the `state->bytes` allocation expression the projected `decode.c` blocks
compute.

The representation facts that matter here:

- `JDIMENSION` is `unsigned int`, 4 bytes; `boolean` is 4 bytes on this target
  and `JSAMPLE` is 1 byte.
- `struct jpeg_decompress_struct` is 632 bytes, alignment 8; `JPEGSTATE` is
  1080 bytes, alignment 8; `struct ImagingCodecStateInstance` is 88 bytes at
  13.0.0 and 80 bytes at 12.3.0.
- `JPEGSTATE.cinfo` is at offset 16 and is the whole 632-byte decompression
  struct; `JPEGSTATE.error` is at 648 and `JPEGSTATE.source` at 1016.
- The row-buffer fields the projections write are `xsize` at 24, `bits` at 48,
  `bytes` at 52, `planes` at 56 (13.0.0 only) and `buffer` at 64 in 13.0.0 and
  56 in 12.3.0, all in `struct ImagingCodecStateInstance`.
- The libjpeg output geometry the guard and the read loop read is
  `output_width` at 136, `output_height` at 140, `out_color_components` at
  144, `output_components` at 148 and `rec_outbuf_height` at 152, with
  `image_width`/`image_height`/`num_components` at 48/52/56 and
  `data_precision` at 296.

The codec-state field declarations the probes and the projected `decode.c`
blocks read are projected twice, once per release. `imaging_codec_state.h` is
Pillow 13.0.0: `ImagingCodecState` at `Imaging.h:597`, `ImagingShuffler` at
694 and `struct ImagingCodecStateInstance` at 714–728, projection lines 1, 2
and 3–17. `imaging_codec_state_12.h` is Pillow 12.3.0: the same two typedefs
at 597 and 694 and the struct at 714–726, projection lines 1, 2 and 3–15.
`layout_probe.c` compiles the pinned 13.0.0 `src/libImaging/Imaging.h` and
`layout_probe_12.c` compiles the pinned 12.3.0 header, the files whose digests
the `pillow130` and `pillow123` `pins.tsv` rows bind, so the projected
declarations and the asserted offsets describe the same bytes.

The probe is compiled with `-Wno-ignored-qualifiers`; the exact line without
it fails on four pre-existing `const`-qualified return types in Pillow's
`Mode.h` (`34`, `36`, `223`, `225`), none of them in the probe. The suppression
is the only one on that line.

## 3. Projection

The eight projections are verbatim, ordered selections of source records. The
span table below is the single authority for slicing. It is embedded in
`tools/pillow_source_pin.sh`; `c/pillow/source-map.tsv` is generated from it
and is never the input to slicing.

| projection | root | file | start | end | lines | out | role |
|---|---|---|---:|---:|---:|---|---|
| jpegdecode_13 | pillow130 | src/libImaging/JpegDecode.c | 1 | 22 | 22 | 1–22 | file header and PIL notice |
| jpegdecode_13 | pillow130 | src/libImaging/JpegDecode.c | 24 | 24 | 1 | 23 | `#include "Imaging.h"` |
| jpegdecode_13 | pillow130 | src/libImaging/JpegDecode.c | 26 | 26 | 1 | 24 | `#ifdef HAVE_LIBJPEG` |
| jpegdecode_13 | pillow130 | src/libImaging/JpegDecode.c | 28 | 35 | 8 | 25–32 | `#undef` block |
| jpegdecode_13 | pillow130 | src/libImaging/JpegDecode.c | 37 | 37 | 1 | 33 | `#include "Jpeg.h"` |
| jpegdecode_13 | pillow130 | src/libImaging/JpegDecode.c | 67 | 111 | 45 | 34–78 | source manager and `jpeg_buffer_src` |
| jpegdecode_13 | pillow130 | src/libImaging/JpegDecode.c | 113 | 125 | 13 | 79–91 | error handler and `output` |
| jpegdecode_13 | pillow130 | src/libImaging/JpegDecode.c | 131 | 299 | 169 | 92–260 | `ImagingJpegDecode` |
| jpegdecode_13 | pillow130 | src/libImaging/JpegDecode.c | 301 | 314 | 14 | 261–274 | cleanup |
| jpegdecode_13 | pillow130 | src/libImaging/JpegDecode.c | 316 | 316 | 1 | 275 | `#endif` |
| jpegdecode_12 | pillow123 | src/libImaging/JpegDecode.c | 1 | 22 | 22 | 1–22 | file header and PIL notice |
| jpegdecode_12 | pillow123 | src/libImaging/JpegDecode.c | 24 | 24 | 1 | 23 | `#include "Imaging.h"` |
| jpegdecode_12 | pillow123 | src/libImaging/JpegDecode.c | 26 | 26 | 1 | 24 | `#ifdef HAVE_LIBJPEG` |
| jpegdecode_12 | pillow123 | src/libImaging/JpegDecode.c | 28 | 35 | 8 | 25–32 | `#undef` block |
| jpegdecode_12 | pillow123 | src/libImaging/JpegDecode.c | 37 | 37 | 1 | 33 | `#include "Jpeg.h"` |
| jpegdecode_12 | pillow123 | src/libImaging/JpegDecode.c | 67 | 111 | 45 | 34–78 | source manager and `jpeg_buffer_src` |
| jpegdecode_12 | pillow123 | src/libImaging/JpegDecode.c | 113 | 125 | 13 | 79–91 | error handler and `output` |
| jpegdecode_12 | pillow123 | src/libImaging/JpegDecode.c | 131 | 288 | 158 | 92–249 | `ImagingJpegDecode` (no guard) |
| jpegdecode_12 | pillow123 | src/libImaging/JpegDecode.c | 290 | 304 | 15 | 250–264 | cleanup (`int` form) |
| jpegdecode_12 | pillow123 | src/libImaging/JpegDecode.c | 306 | 306 | 1 | 265 | `#endif` |
| decode_setimage_13 | pillow130 | src/decode.c | 1 | 28 | 28 | 1–28 | file header and PIL notice |
| decode_setimage_13 | pillow130 | src/decode.c | 215 | 243 | 29 | 29–57 | state binding, tile extent, allocation |
| decode_setimage_12 | pillow123 | src/decode.c | 1 | 28 | 28 | 1–28 | file header and PIL notice |
| decode_setimage_12 | pillow123 | src/decode.c | 213 | 234 | 22 | 29–50 | state binding, tile extent, allocation |
| jpeg_state | pillow130 | src/libImaging/Jpeg.h | 1 | 52 | 52 | 1–52 | header, `JPEGERROR`, `JPEGSOURCE`, `JPEGSTATE` |
| imaging_codec_state | pillow130 | src/libImaging/Imaging.h | 597 | 597 | 1 | 1 | `ImagingCodecState` typedef |
| imaging_codec_state | pillow130 | src/libImaging/Imaging.h | 694 | 694 | 1 | 2 | `ImagingShuffler` typedef |
| imaging_codec_state | pillow130 | src/libImaging/Imaging.h | 714 | 728 | 15 | 3–17 | `struct ImagingCodecStateInstance` |
| imaging_codec_state_12 | pillow123 | src/libImaging/Imaging.h | 597 | 597 | 1 | 1 | `ImagingCodecState` typedef |
| imaging_codec_state_12 | pillow123 | src/libImaging/Imaging.h | 694 | 694 | 1 | 2 | `ImagingShuffler` typedef |
| imaging_codec_state_12 | pillow123 | src/libImaging/Imaging.h | 714 | 726 | 13 | 3–15 | `struct ImagingCodecStateInstance` (no `planes`) |
| libjpeg_contract | libjpeg | src/jmorecfg.h | 1 | 18 | 18 | 1–18 | IJG notice |
| libjpeg_contract | libjpeg | src/jmorecfg.h | 156 | 156 | 1 | 19 | `JDIMENSION` typedef |
| libjpeg_contract | libjpeg | src/jmorecfg.h | 265 | 266 | 2 | 20–21 | `D_LOSSLESS_SUPPORTED` |
| libjpeg_contract | libjpeg | src/jpeglib.h | 1 | 19 | 19 | 22–40 | IJG notice |
| libjpeg_contract | libjpeg | src/jpeglib.h | 521 | 770 | 250 | 41–290 | `struct jpeg_decompress_struct` |
| libjpeg_contract | libjpeg | src/jdmaster.c | 1 | 20 | 20 | 291–310 | IJG notice |
| libjpeg_contract | libjpeg | src/jdmaster.c | 524 | 532 | 9 | 311–319 | lossless scale reset, then dimension calc |
| libjpeg_contract | libjpeg | src/jdlossls.c | 1 | 15 | 15 | 320–334 | IJG notice |
| libjpeg_contract | libjpeg | src/jdlossls.c | 16 | 21 | 6 | 335–340 | `JPEG_INTERNALS`, includes, `#ifdef` |
| libjpeg_contract | libjpeg | src/jdlossls.c | 241 | 272 | 32 | 341–372 | `start_pass_lossless` |

The record count is

```text
jpegdecode_13      22+1+1+8+1+45+13+169+14+1 = 275
jpegdecode_12      22+1+1+8+1+45+13+158+15+1 = 265
decode_setimage_13 28+29                     =  57
decode_setimage_12 28+22                     =  50
jpeg_state         52                        =  52
imaging_codec_state 1+1+15                   =  17
imaging_codec_state_12 1+1+13                =  15
libjpeg_contract   18+1+2+19+250+20+9+15+6+32 = 372
total                                        = 1103
```

Byte rules:

- Files are read as bytes. Line `n` is the `n`-th LF-terminated record
  (`n` from 1). A file whose last record lacks a trailing LF keeps that
  record, and the projection still terminates it with exactly one `\n`.
- A projection is the concatenation of its selected records in table order,
  each terminated by exactly one `\n`. There is no header, banner, generated
  line or added `#include`.
- Within a span, records are contiguous. A projection starts at the first
  byte of its first record and ends after the LF of its last record; there is
  no empty trailing record.
- Nothing is reflowed, re-indented or normalised. Each projection begins with
  its source file's retained notice, byte for byte.

What each projection is:

- `jpegdecode_13` — Pillow 13.0.0 `src/libImaging/JpegDecode.c`: the file
  header, the source manager and in-memory JPEG source, the error handler, the
  full `ImagingJpegDecode` with the geometry guard, and the cleanup function.
- `jpegdecode_12` — the same file in 12.3.0: the same opening spans, an
  `ImagingJpegDecode` without the guard, and the cleanup function in its
  `int` form.
- `decode_setimage_13` — Pillow 13.0.0 `src/decode.c`: `_setimage`'s state
  binding, tile extent, the `planes` and non-`planes` allocation branches, and
  the `calloc`.
- `decode_setimage_12` — the same block in 12.3.0, without the `planes`
  branch.
- `jpeg_state` — Pillow 13.0.0 `src/libImaging/Jpeg.h` lines 1–52: the
  `JPEGERROR` and `JPEGSOURCE` types and `JPEGSTATE`, with the
  `struct jpeg_decompress_struct cinfo` member.
- `imaging_codec_state` — Pillow 13.0.0 `src/libImaging/Imaging.h` lines 597,
  694 and 714–728: the `ImagingCodecState` and `ImagingShuffler` typedefs and
  `struct ImagingCodecStateInstance`, the codec-state fields the projected
  `decode.c` block writes and the shuffler call reads.
- `imaging_codec_state_12` — Pillow 12.3.0 `src/libImaging/Imaging.h` lines
  597, 694 and 714–726: the same two typedefs and the 12.3.0
  `struct ImagingCodecStateInstance`, which has no `planes` field.
- `libjpeg_contract` — the libjpeg-turbo notices, the `JDIMENSION` typedef,
  `D_LOSSLESS_SUPPORTED`, `struct jpeg_decompress_struct`,
  `jpeg_calc_output_dimensions`' lossless reset, and `start_pass_lossless`.

Projection-local anchors, as the projections number them:

`jpegdecode_13` (`out = source − 39` inside `ImagingJpegDecode`, out 92–260):
201 = `jpeg_start_decompress`, 205–214 = guard comment and `if`,
208 = `output_width > (JDIMENSION)state->xsize` (the first condition line),
209–210 = the `output_components * output_width > state->bytes` comparison
(209 carries the left side and 210 the cast `state->bytes`),
224 = `jpeg_read_scanlines`, 228–232 = `state->shuffle`, 234 = `state->y++`,
260 = the function's closing brace.

`jpegdecode_12` (same offset, out 92–249): 201 = `jpeg_start_decompress`,
213 = `jpeg_read_scanlines`, 217 = `state->shuffle`, 249 = function close,
255 = `ImagingJpegDecodeCleanup`, 263 = its `return -1;`.

`decode_setimage_13` (`out = source − 186` for out 29–57): 34 =
`state->xsize = x1 - x0;`, 37 = allocation comment, 39 = `if (!state->bytes)`,
40 = `if (state->planes)` (39 is the `bytes` test, not the `planes` branch),
46–47 = the `INT_MAX` check of the non-`planes` branch, 49 =
`state->bytes = (state->bits * state->xsize + 7) / 8;`, 53 = `calloc`.

`decode_setimage_12` (`out = source − 184`): 34 = `state->xsize`, 37 =
allocation comment, 40–41 = the `INT_MAX` check, 43 = the same `state->bytes`
expression, 46 = `calloc`.

`jpeg_state`: 11 = `#include <jpeglib.h>`, 46 = `struct
jpeg_decompress_struct cinfo;`, 48 = `JPEGERROR error;`, 50 = `JPEGSOURCE
source;`, 52 = `} JPEGSTATE;`.

`imaging_codec_state` (`out = source − 711` for the struct): 1 =
`ImagingCodecState` typedef, 2 = `ImagingShuffler` typedef, 3 = `struct
ImagingCodecStateInstance {`, 4 = `count`, 5 = `state`, 6 = `errcode`, 7 =
`x, y`, 8 = `ystep`, 9 = `xsize, ysize, xoff, yoff`, 10 = `shuffle`, 11 =
`bits, bytes`, 12 = the `planes` comment, 13 = `planes`, 14 = `buffer`, 15 =
`context`, 16 = `fd`, 17 = `};`.

`imaging_codec_state_12` (`out = source − 711` for the struct): 1 =
`ImagingCodecState` typedef, 2 = `ImagingShuffler` typedef, 3 = `struct
ImagingCodecStateInstance {`, 4 = `count`, 5 = `state`, 6 = `errcode`, 7 =
`x, y`, 8 = `ystep`, 9 = `xsize, ysize, xoff, yoff`, 10 = `shuffle`, 11 =
`bits, bytes`, 12 = `buffer`, 13 = `context`, 14 = `fd`, 15 = `};`; there is
no `planes` comment or field.

`libjpeg_contract`: 19 = `JDIMENSION`, 20–21 = lossless define, 41–290 =
`struct jpeg_decompress_struct`, 52/53/54 = image width/height/components,
62 = `out_color_space`, 64 = `scale_num, scale_denom`, 91/92 = output
width/height, 93/94 = out_color/output components, 125 = `output_scanline`,
169 = `data_precision`, 311–319 = lossless reset then
`jpeg_calc_output_dimensions`, 341–372 = `start_pass_lossless`.

## 4. Mapping format

`c/pillow/source-map.tsv` is tab-separated: one header row and exactly 1103
data rows, one per projection record:

```text
projection	out_line	root	file	span_start	span_end	source_line
```

The columns beyond the WAL map are deliberate. `out_line` is per projection,
and `file` alone is ambiguous because `src/decode.c` exists under both
`pillow123` and `pillow130`; naming the projection and the root makes each
row's source binding unique.

Five invariants hold, and `tools/pillow_source_pin.sh --check` asserts each on
parsed columns:

1. The data rows number 1103. Projections appear as contiguous blocks in the
   fixed order of section 3; within each block `out_line` is `1..N` dense and
   ascending, where `N` is that projection's record count.
2. Each span appears as exactly one contiguous block of rows. Within a block
   `source_line = span_start + (out_line − first_out_line_of_block)`, and the
   block length is `span_end − span_start + 1`.
3. For every row, the projection's line `out_line` is byte-identical to line
   `source_line` of `file` under `root` in the pinned tree.
4. Every `(root, file)` named is a `pinned` manifest row of the same root, and
   the tracked projection file exists with exactly `N` lines.
5. Re-deriving each projection from the checked-in map rows
   (`sed -n "${source_line}p"`) reproduces the tracked projection
   byte-identically.

A reader can check the relation by hand on a few rows. Row 1 is
`jpegdecode_13	1	pillow130	src/libImaging/JpegDecode.c	1	22	1`:
projection line 1 is source line 1, the opening `/*` of the PIL notice. Row
541 is `decode_setimage_13	1	pillow130	src/decode.c	1	28	1`: the first line
of the second Pillow 13 projection, again source line 1. Row 700 is
`imaging_codec_state	1	pillow130	src/libImaging/Imaging.h	597	597	597`:
the 13.0.0 codec-state declaration set's first line, and row 717 is
`imaging_codec_state_12	1	pillow123	src/libImaging/Imaging.h	597	597	597`:
the 12.3.0 set's first line. Row 1103 is
`libjpeg_contract	372	libjpeg	src/jdlossls.c	241	272	272`: the last
projection line is source line 272, the closing brace of `start_pass_lossless`
and the final byte of the projection apart from its terminating LF. Any middle
row within a span follows the same arithmetic; for example row 536, inside
`jpegdecode_12`'s cleanup span `290–304`, is out line 261 and source line 301.

The check regenerates the projections and the map from the embedded span
table, compares both byte-identically with the tracked files, and separately
re-derives every projection from the checked-in map rows. A map that disagrees
with the source therefore fails even when map and projection were regenerated
consistently together.

## 5. Reproducing the pin

The commands below are ordered so that each named input exists before it is
used. Run from the repository root. Beyond `bash`, `cmake` and a C compiler,
the pin, its contract and the commands below use `curl`, `tar`, `sha256sum`,
`cmp`, `mktemp`, `cat`, `head`, `tr`, `awk`, `sed`, `grep`, `cut`, `wc`, `cp`,
`mv`, `rm`, `mkdir`, `dirname`, `truncate` and `python3-config`; only the fetch
step needs `curl`. The fetch and the temporary build write under `mktemp -d`
directories outside the repository.

```sh
# 1. Fetch the three pinned tag tarballs outside the repository and verify
#    their digests.
REPO=$PWD
WORK=$(mktemp -d)
cd "$WORK"
curl -L -o pillow-12.3.0.tar.gz \
  https://codeload.github.com/python-pillow/Pillow/tar.gz/refs/tags/12.3.0
curl -L -o pillow-13.0.0.tar.gz \
  https://codeload.github.com/python-pillow/Pillow/tar.gz/refs/tags/13.0.0
curl -L -o libjpeg-turbo-3.1.4.tar.gz \
  https://codeload.github.com/libjpeg-turbo/libjpeg-turbo/tar.gz/refs/tags/3.1.4
cat <<'EOF' | sha256sum -c -
d7ce60fdf8b3d3b4370ea213834d7c852b1ca16396d4e75e5046be815b11b2fb  pillow-12.3.0.tar.gz
edf59ba26a21ea6d7e6a3755fe139a57297704591c4113ad470dac9ac2ccaf5e  pillow-13.0.0.tar.gz
3a581ad5a3060cee69487aae0bc71a1f3be94b89f92215e32b43742ec4a5055c  libjpeg-turbo-3.1.4.tar.gz
EOF

# 2. Extract the trees and configure a separate libjpeg-turbo build directory.
tar -xzf pillow-12.3.0.tar.gz
tar -xzf pillow-13.0.0.tar.gz
tar -xzf libjpeg-turbo-3.1.4.tar.gz
P12=$WORK/Pillow-12.3.0
P13=$WORK/Pillow-13.0.0
LJ=$WORK/libjpeg-turbo-3.1.4
LJB=$WORK/libjpeg-build
cmake -S "$LJ" -B "$LJB" \
  -DCMAKE_BUILD_TYPE=Release -DENABLE_SHARED=OFF -DWITH_SIMD=OFF

# 3. Regenerate the manifest, the eight projections and the map.
cd "$REPO"
bash tools/pillow_source_pin.sh --manifest \
  --pillow-12 "$P12" --pillow-13 "$P13" --libjpeg "$LJ" --libjpeg-build "$LJB" \
  > c/pillow/pins.tsv
bash tools/pillow_source_pin.sh --pillow-13 "$P13" --print-projection jpegdecode_13 \
  > c/pillow/jpegdecode_13.c
bash tools/pillow_source_pin.sh --pillow-12 "$P12" --print-projection jpegdecode_12 \
  > c/pillow/jpegdecode_12.c
bash tools/pillow_source_pin.sh --pillow-13 "$P13" --print-projection decode_setimage_13 \
  > c/pillow/decode_setimage_13.c
bash tools/pillow_source_pin.sh --pillow-12 "$P12" --print-projection decode_setimage_12 \
  > c/pillow/decode_setimage_12.c
bash tools/pillow_source_pin.sh --pillow-13 "$P13" --print-projection jpeg_state \
  > c/pillow/jpeg_state.h
bash tools/pillow_source_pin.sh --pillow-13 "$P13" --print-projection imaging_codec_state \
  > c/pillow/imaging_codec_state.h
bash tools/pillow_source_pin.sh --pillow-12 "$P12" --print-projection imaging_codec_state_12 \
  > c/pillow/imaging_codec_state_12.h
bash tools/pillow_source_pin.sh --libjpeg "$LJ" --print-projection libjpeg_contract \
  > c/pillow/libjpeg_contract.c
bash tools/pillow_source_pin.sh --print-map > c/pillow/source-map.tsv

# 4. Verify digests, regeneration, the map invariants and the layout.
bash tools/pillow_source_pin.sh --check \
  --pillow-12 "$P12" --pillow-13 "$P13" --libjpeg "$LJ" --libjpeg-build "$LJB"

# 5. Compile and run the 13.0.0 layout probe.
TMP=$(mktemp -d)
cc -std=c11 -Wall -Wextra -Werror -Wno-ignored-qualifiers \
  -I "$REPO/c/pillow" -I "$P13/src/libImaging" -I "$LJ/src" -I "$LJB" \
  $(python3-config --includes) -o "$TMP/layout_probe" "$REPO/c/pillow/layout_probe.c"
"$TMP/layout_probe"

# 6. Compile and run the 12.3.0 codec-state probe.
cc -std=c11 -Wall -Wextra -Werror -Wno-ignored-qualifiers \
  -I "$REPO/c/pillow" -I "$P12/src/libImaging" $(python3-config --includes) \
  -o "$TMP/layout_probe_12" "$REPO/c/pillow/layout_probe_12.c"
"$TMP/layout_probe_12"

# 7. Build the witness generator, emit the witness, and classify both fixtures.
cc -std=c11 -Wall -Wextra -Werror \
  -o "$TMP/make_sof3_witness" "$REPO/c/pillow/make_sof3_witness.c"
"$TMP/make_sof3_witness" --emit "$TMP/sof3_1200x1100.jpg"
sha256sum "$TMP/sof3_1200x1100.jpg"
cmp "$TMP/sof3_1200x1100.jpg" "$REPO/c/pillow/witness/sof3_1200x1100.jpg"
"$TMP/make_sof3_witness" --describe "$REPO/c/pillow/witness/sof3_1200x1100.jpg"
"$TMP/make_sof3_witness" --describe "$REPO/c/pillow/witness/baseline_dct_1200x1100.jpg"

# 8. Run the behavior contract for the advertised --check route.
bash c/pillow/pin_contract.sh \
  --pillow-12 "$P12" --pillow-13 "$P13" --libjpeg "$LJ" --libjpeg-build "$LJB"
```

Expected results: `--check` ends with `46 passed, 0 failed, 0 skipped` and
exits 0; the 13.0.0 probe prints the 51 rows of section 2 and exits 0; the
12.3.0 probe prints the 16 codec-state rows of section 2 and exits 0; the
emitted witness is byte-identical to the committed fixture and has sha256
`75b1b73205970f4f4ef86a1098ae29bb5744355b06303de58b23df4863852151`; the
generator classifies the witness as `SOF3 P=8 1200x1100 components=1 Ss=1 Se=0`
and the control as `SOF0 P=8 1200x1100 components=1 Ss=0 Se=63`; the contract
prints nine `PASS` lines, ends with `9 passed, 0 failed`, and exits 0.

`--python-include DIR` supplies the Python include directory when
`python3-config` is unavailable; without either, both layout lines report
`SKIP` and never `PASS`. The probe's `-I` order matters: Pillow's
`src/libImaging` must precede the Python include directory, because a system
Pillow installation can place an unrelated `Imaging.h` there that lacks
`RawModeID`. A missing C compiler for the witness or layout steps is a setup
error (exit 2) in the contract, never a skip.

Run with no root flags, `--check` still verifies everything that does not read
a fetched tree and reports `10 passed, 0 failed, 36 skipped`, exit 0. The ten
passes are `manifest structure`, the two fixture digests, `map regenerates
byte-identically`, `map invariant 1`, `map invariant 2`, `map invariant 4`,
`witness generator`, `fixture witness markers` and `fixture baseline markers`.
The 36 skips are the 21 pinned digest rows, `generated jconfig.h`, the eight
projection regeneration rows, `manifest regenerates byte-identically`, `map
invariant 3`, `projection re-derived from the checked-in map`, the two 13.0.0
layout lines and `layout probe (12.3.0)`. A pinned row skips when its root flag
is absent. A projection row skips when any root it draws from is absent
(`imaging_codec_state` needs `--pillow-13`, `imaging_codec_state_12` needs
`--pillow-12`, `libjpeg_contract` needs `--libjpeg`). `manifest regenerates
byte-identically` needs all four source/build roots, `map invariant 3` and
`projection re-derived from the checked-in map` need every root their rows
name, `generated jconfig.h` needs `--libjpeg-build`, the two 13.0.0 layout
lines need `--pillow-13`, `--libjpeg`, `--libjpeg-build` and a Python include,
and `layout probe (12.3.0)` needs `--pillow-12` and a Python include. Absent
roots are reported as `SKIP`, never `PASS`.

`--check` is offline and never touches the network. Its `--manifest`,
`--print-projection` and `--print-map` modes are the only writers of the
tracked artifacts, and each writes to standard output for the redirects above.

The baseline control is pinned bytes reproduced once from the same
libjpeg-turbo build. This command is provenance, not part of `--check`; the
check neither builds nor runs `cjpeg`:

```sh
printf 'P5\n1200 1100\n255\n' > "$TMP/gray_1200x1100.pgm"
head -c 1320000 /dev/zero | tr '\0' '\200' >> "$TMP/gray_1200x1100.pgm"
"$LJB/cjpeg-static" -quality 75 "$TMP/gray_1200x1100.pgm" \
  > "$TMP/baseline_dct_1200x1100.jpg"
sha256sum "$TMP/baseline_dct_1200x1100.jpg"
```

The PGM is 1,320,017 bytes with every pixel 128; the JPEG is 15,855 bytes
with sha256
`57893874ee4287f27e9a66b05a95807cb0422f91480e6049c439f81f6791cca1`, and is the
committed `c/pillow/witness/baseline_dct_1200x1100.jpg`.

## 6. Licence and provenance

Pillow is licensed under the MIT-CMU licence. The pinned `LICENSE` file is
byte-identical in 12.3.0 and 13.0.0 and has sha256
`15181e7363dca9aed78b79bebebc7fde7f1814b8bd311ea3b87ae8ccadfc185b`. The two
Pillow projections begin with the PIL copyright and licence notice
(`jpegdecode_13.c` and `jpegdecode_12.c` lines 1–22, and
`decode_setimage_13.c`/`decode_setimage_12.c` lines 1–28); `jpeg_state.h`
retains the Jpeg.h copyright lines.

The two codec-state projections select declarations from the middle of
`src/libImaging/Imaging.h` and therefore carry no notice of their own; the
licence position for those bytes is the pinned `Imaging.h` file itself, whose
12.3.0 and 13.0.0 digests are `pins.tsv` rows. `layout_probe_12.c` compiles
the pinned 12.3.0 `src/libImaging/Imaging.h`, and the declarations it measures
at 597, 694 and 714–726 are exactly the projected ones.

libjpeg-turbo is covered by the IJG licence and the Modified (3-clause) BSD
licence, with the zlib licence covering the SIMD source in isolation; within
the libjpeg API library the zlib terms are subsumed by the IJG terms. The
pinned `LICENSE.md` sha256 is
`e10114e6e40f3d0311c401ca25245ac5ef459a43c20f976fd63f03e816f5741f` and
`README.ijg` is
`75815e3bf6484201a3c3d17a1bbf10f2e8e3237f84df10a2357ea896db2a81d6`. Every
libjpeg projection begins with its source file's IJG notice: `jmorecfg.h`
lines 1–18, `jpeglib.h` lines 1–19, `jdmaster.c` lines 1–20 and `jdlossls.c`
lines 1–15, reproduced as `libjpeg_contract.c` lines 1–18, 22–40, 291–310 and
320–334.

No licence is asserted over upstream text: each projection is a selection,
not a modification, and retains the upstream notice unchanged. No Pillow or
libjpeg-turbo tree is redistributed; both are fetched by the recorded
commands.

The Pillow tarball contains no libjpeg source tree: it has no `jpeglib.h` or
`jconfig.h`, and its JPEG support is built against an external libjpeg.
`setup.py` and `pyproject.toml` contain no fetch call (`urlopen`, `urllib`,
`requests`, `curl`, `wget` or `download`), so the build does not download
libjpeg either. The libjpeg-turbo tree is fetched separately and pinned by
section 1.

The witness material has its own provenance. The advisory generator is a
Python script of 3,172 bytes with sha256
`7c0d6efca4148ec93fdd74f570c428f6c4da5e60f0a94083524d9b42bc34d034`; its
output is 876,354 bytes with sha256
`75b1b73205970f4f4ef86a1098ae29bb5744355b06303de58b23df4863852151`, which is
exactly the committed `c/pillow/witness/sof3_1200x1100.jpg` and exactly the
digest `c/pillow/make_sof3_witness.c` reproduces. The advisory script and its
output are not committed; the generator is a clean-room C implementation of
the same stream format.

## 7. Residual trust

1. **Line-span selection is textual.** The pin binds exact bytes at named
   lines. It does not prove those spans are the reachable bodies under
   arbitrary preprocessing. An upstream edit to a comment or a line break
   shifts every later line; the file digest catches file-level drift, and the
   map-to-source comparison catches a stale line number. A deliberate upstream
   change is a new pin, not a repair.
2. **Selected branches only.** The projections record the text of the releases,
   not the output of a particular preprocessing configuration.
   `decode_setimage_13.c` retains both allocation branches; JPEG takes the
   non-`planes` one. `D_LOSSLESS_SUPPORTED` is present textually but is
   compiled only for the library's own translation units. Other configurations
   are not represented.
3. **`jconfig.h` is build-bound.** Its pinned digest comes from the recorded
   cmake configure on this host and toolchain. Another build may legitimately
   produce a different digest; `--check` reports that as a failure and skips
   the row only when `--libjpeg-build` is absent. It never passes it on
   absence.
4. **The layout is one compiler's observation.** Sizes, alignments and
   offsets are those of `cc` 13.3.0 on x86-64 LP64. `_Static_assert` is a
   compile-time fact for that compiler and target, not a refinement theorem. A
   different layout fails the build; that loud failure is intended.
5. **libjpeg's geometry and write extent are assumed, not proved.** Section 9
   states what `jpeg_start_decompress` sets and what `jpeg_read_scanlines`
   writes and returns. Those statements are libjpeg's contract as observed and
   documented; this pin does not prove them, and the witness arithmetic
   depends on them.
6. **The projections are records, not preprocessed output.** No check compiles
   a projection as a delivered translation unit, and no `cc -MM` containment
   query exists. The two `JpegDecode.c` projections were observed to pass
   `-fsyntax-only` under the pinned Pillow and libjpeg headers with
   `-DHAVE_LIBJPEG`; that is evidence only and is not a check. The layout
   probes are separate translation units compiled against the upstream
   headers, `layout_probe.c` also against the projected `jpeg_state.h` and
   `layout_probe_12.c` against the pinned 12.3.0 `Imaging.h`.
7. **The baseline fixture is pinned, not re-derived.** Its cjpeg command is
   recorded once and reproduces the bytes, but `--check` compares the pinned
   digest and classifies the markers; it does not run cjpeg.
8. **The advisory commit files are identity records.** `e41083f` and
   `242a059` were fetched once for the two decoder-file comparisons of section
   1. Neither commit is pinned, and no check fetches either.

## 8. What this pin does not claim

- No Lean semantics, Lean theorem or kernel-checked claim. No Lean source is
  involved in this pin.
- No correspondence from these C sources or this ABI to compiler output or
  machine code.
- No Pillow runtime behaviour and no ASan result is claimed by this pin or
  produced by any of its checks. Those measurements are recorded in
  `tests/pillow/README.md` and produced by `tools/pillow_native.sh --check`,
  which builds the pinned trees under AddressSanitizer and checks their
  identity and the two witness fixtures in thirteen report lines; they are
  observations of those fixtures and those builds, not theorems. The Lean
  record of the guard case is `docs/pillow-jpeg.md`.
- No proof of libjpeg-turbo. The decompression contract of section 9 is an
  assumption recorded as an inventory, not a theorem.
- The layout table is one compiler's observation for one target profile, not a
  portability guarantee.

## 9. Libjpeg extern-contract inventory

The projected Pillow code relies on seven statements about libjpeg-turbo and
Pillow's own codec state. Each is bound to a recorded span or field offset,
and each carries its trust status. Field offsets are the measured values of
section 2.

1. **`jpeg_start_decompress` sets the output geometry after forcing lossless
   scale to 1/1.** For a lossless stream, `jdmaster.c:524-532` (projection
   311–319) runs
   `if (cinfo->master->lossless) { cinfo->raw_data_out = FALSE;
   cinfo->scale_num = cinfo->scale_denom = 1; }` and then calls
   `jpeg_calc_output_dimensions`. The resulting fields are `output_width`
   (offset 136), `output_height` (140), `out_color_components` (144) and
   `output_components` (148); the input geometry is `image_width`/`image_height`
   (48/52) and `num_components` (56), and `scale_num`/`scale_denom` are at
   68/72. Trust: libjpeg's documented and observed behaviour; assumed here.
2. **A successful `jpeg_read_scanlines(..., &state->buffer, 1)` returns 1 and
   writes exactly `output_width * output_components` bytes.** The call is at
   `jpegdecode_13` line 224 (12.3.0 line 213), the field offsets as above;
   `output_components` is 1 for the grayscale witness. Trust: the named trust
   boundary. This pin does not prove the write extent.
3. **`state->shuffle` consumes `state->xsize` samples from the row buffer.**
   The call and its arguments are `jpegdecode_13` 228–232
   (`state->buffer`, `state->xsize`); `state->xsize` is at offset 24 of
   `struct ImagingCodecStateInstance`. The third argument is the row's sample
   count: `Imaging.h:694` declares
   `typedef void (*ImagingShuffler)(UINT8 *out, const UINT8 *in, int pixels)`,
   and the mode-L unpacker `unpackLI` at 13.0.0 `src/libImaging/Unpack.c:439-446`
   loops `i < pixels`. Trust: Pillow's own code, pinned and partially
   projected.
4. **The row buffer is `ceil(bits*xsize/8)`.** In 13.0.0 the non-`planes`
   branch checks `state->xsize > ((INT_MAX / state->bits) - 7)` and then sets
   `state->bytes = (state->bits * state->xsize + 7) / 8`
   (`decode_setimage_13` 46–49), followed by `calloc(1, state->bytes)` at 53.
   In 12.3.0 the same expression and check appear without the `planes` branch
   (`decode_setimage_12` 40–43, `calloc` at 46). For JPEG, `state->planes` is
   0, so the 13.0.0 formula is the 12.3.0 formula. Trust: Pillow's own code,
   textually projected; the `INT_MAX` guard is an overflow bound, not a proof
   of the arithmetic.
5. **The 13.0.0 guard returns before any read when the geometry does not
   fit.** `jpegdecode_13` 205–214 tests
   `output_width > (JDIMENSION)state->xsize` (line 208) or
   `(size_t)output_components * output_width > (size_t)state->bytes`
   (lines 209–210) and then calls `jpeg_destroy_decompress`, sets
   `state->errcode = IMAGING_CODEC_BROKEN` and returns `-1`. 12.3.0 has no
   such block: `jpegdecode_12` 202–213 goes from the start-decompress call
   directly to the read loop. Trust: Pillow's own code, textually projected.
6. **The projected codec-state declarations are the 13.0.0 struct.** The
   fields the buffer formula and the shuffler call read are declared in
   `struct ImagingCodecStateInstance` (`imaging_codec_state` 3–17: `count`,
   `state`, `errcode`, `x, y`, `ystep`, `xsize, ysize, xoff, yoff`, `shuffle`,
   `bits, bytes`, `planes`, `buffer`, `context`, `fd`), with
   `ImagingCodecState` and `ImagingShuffler` at 1–2. The probe's offsets are
   for the same pinned `Imaging.h` bytes. Trust: Pillow's own code, textually
   projected and compile-time asserted.
7. **The 12.3.0 declarations differ and are projected separately.**
   `imaging_codec_state_12` 3–15 is the 12.3.0 `struct
   ImagingCodecStateInstance`: no `planes`, `buffer` at 56, `context` at 64,
   `fd` at 72 and size 80, with the same two typedefs at 1–2.
   `layout_probe_12.c` records those offsets from the pinned 12.3.0
   `Imaging.h`. `xsize` 24, `bits` 48 and `bytes` 52 are identical in both
   versions, which is why the shared allocation expression is the same.
   Trust: Pillow's own code, textually projected and compile-time asserted.

## 10. The SOF3 witness and the s=2 geometry

`c/pillow/make_sof3_witness.c` is a clean-room C implementation of an 8-bit
grayscale lossless-Huffman JPEG, not a copy of the advisory Python text. Its
stream is:

- `WIDTH` 1200, `HEIGHT` 1100, 8-bit precision, one component.
- Sample rows repeat the 16-byte pattern `AAAABBBBCCCCDDDD`, truncated to
  1200 bytes; 1100 identical rows. Lossless coding reproduces the bytes
  exactly, so the sample data carries an attacker-chosen pattern through the
  decoder.
- Predictor 1: the first sample of the image predicts `1 << 7`; the first
  sample of each later row predicts the sample above (`Rb`); every other
  sample predicts its left neighbour (`Ra`). Differences are emitted as their
  T.81 Annex H magnitude category followed by the category's extra bits.
- One DHT: class 0, table 0, 17 codes of length 5 for symbols 0..16; symbol
  `i` is the 5-bit code `i`.
- The bit writer pads the final byte with ones and stuffs `0x00` after every
  emitted `0xFF`, as T.81 B.1.1.5 requires.

The marker segments, with their bytes as emitted:

| marker | bytes | length field | payload |
|---|---|---|---|
| SOI | `ff d8` | — | — |
| DHT | `ff c4` | `00 24` (36) | class 0/table 0; one code length 5 with count 17; symbols 0..16 |
| SOF3 | `ff c3` | `00 0b` (11) | precision 8; height 1100 (`04 4c`); width 1200 (`04 b0`); components 1; component id 1; `h=v=1`, `Tq=0` (`11 00`) |
| SOS | `ff da` | `00 08` (8) | `Ns=1`; `Cs=1`; `Td/Ta=0`; `Ss=1`; `Se=0`; `Ah=Al=0` |
| entropy-coded data | — | — | 1,100 rows of predictor-1 differences |
| EOI | `ff d9` | — | — |

`--emit` writes the stream; `--describe` walks the marker segments up to the
first scan and prints the SOF and SOS fields; `--verify` exits 0 only for the
exact witness bytes. Output is a function of the compile-time constants only:
there is no clock, locale, random source or formatted input, the bit-padding
and stuffing rules are fixed, and every allocation is either fixed-size or
grown by doubling. Two emissions, including one under
`LC_ALL=C.UTF-8 TZ=Pacific/Kiritimati`, are byte-identical.

Measured results: the witness is 876,354 bytes with sha256
`75b1b73205970f4f4ef86a1098ae29bb5744355b06303de58b23df4863852151`,
equal to the advisory generator's output digest; `--describe` prints
`SOF3 P=8 1200x1100 components=1 Ss=1 Se=0`. The committed baseline control
is `SOF0 P=8 1200x1100 components=1 Ss=0 Se=63`.

### The 600-byte allocation and the 1200-byte row

The lossless stream reaches the vulnerable shape through Pillow's `draft()`,
which is byte-identical in the two releases at 12.3.0:428–466 and
13.0.0:439–477. For a 1200×1100 mode-L image loaded through
`thumbnail((256, 256))` with the default `reducing_gap=2.0`, the draft request
is 512×512 (`int(256 * 2.0)` in each dimension):

- `scale = min(1200 // 512, 1100 // 512) = 2`.
- The loop over `[8, 4, 2, 1]` selects `s = 2`.
- The tile extent becomes
  `(0, 0, (1200 + 1) // 2, (1100 + 1) // 2) = (0, 0, 600, 550)`, and the
  decoder image size is `(600, 550)`.

`_setimage` then sets `state->xsize = 600`, and with `state->bits == 8` the
row buffer is

```text
state->bytes = (8 * 600 + 7) / 8 = 600
```

libjpeg, however, does not keep the scale for a lossless stream: it resets
`scale_num = scale_denom = 1` at `jdmaster.c:524-532`, so `output_width` stays
1200 and `output_components` is 1, so a successful `jpeg_read_scanlines`
writes `output_width * output_components = 1200 * 1 = 1200` bytes into a
600-byte allocation: 600 bytes past the end. The 13.0.0
guard tests `1200 > 600` at projection line 208 and returns before the read;
12.3.0 has no test and reads.

This is consistent with the recorded `djpeg-static` observation on the two
fixtures:

```sh
"$LJB/djpeg-static" -scale 1/2 -outfile "$TMP/base.ppm" \
  c/pillow/witness/baseline_dct_1200x1100.jpg
"$LJB/djpeg-static" -scale 1/2 -outfile "$TMP/sof3.ppm" \
  c/pillow/witness/sof3_1200x1100.jpg
```

The baseline DCT control honours the 1/2 scale and produces a 600×550 PGM, so
the negative control demonstrates that the requested scale is otherwise
effective; the lossless witness stays 1200×1100, because the lossless path
ignores the scale. Both observations are evidence only: no delivered check
runs `djpeg`.

## 11. What P1–P3 consume

P1–P3 consume these recorded facts and must not re-derive them:

- **Guard and read-loop anchors.** `jpegdecode_13.c` 205–214 is the guard
  (first condition line 208, second comparison 209–210) and 224 is the
  `jpeg_read_scanlines` call; `jpegdecode_12.c` has no guard and reads at 213.
  The shuffle call is 228–232 in 13.0.0 and 217–221 in 12.3.0, and the
  function closes at 260 and 249 respectively.
- **Allocation anchors.** `decode_setimage_13.c` 39 is the `bytes` test, 40
  the `planes` branch, 46–47 the `INT_MAX` check, 49 the `state->bytes`
  expression and 53 the `calloc`; `decode_setimage_12.c` 40–41, 43 and 46 are
  the corresponding lines.
- **Field offsets.** `struct ImagingCodecStateInstance` at 13.0.0: `xsize`
  24, `bits` 48, `bytes` 52, `planes` 56, `buffer` 64, `context` 72, size 88;
  at 12.3.0: `xsize` 24, `bits` 48, `bytes` 52, `buffer` 56, `context` 64,
  `fd` 72, size 80, no `planes`. `struct jpeg_decompress_struct`:
  `image_width` 48, `image_height` 52, `num_components` 56,
  `out_color_space` 64, `scale_num` 68, `scale_denom` 72, `output_width` 136,
  `output_height` 140, `out_color_components` 144, `output_components` 148,
  `rec_outbuf_height` 152, `output_scanline` 168, `data_precision` 296.
  `JPEGSTATE`: `cinfo` 16, `error` 648, `source` 1016.
- **Codec-state declarations.** `imaging_codec_state.h` 1 = `ImagingCodecState`
  (`Imaging.h:597`), 2 = `ImagingShuffler` (694), and 3–17 = `struct
  ImagingCodecStateInstance` (714–728), the declaration set behind the 13.0.0
  field offsets above; `imaging_codec_state_12.h` 1 = `ImagingCodecState`
  (597), 2 = `ImagingShuffler` (694), and 3–15 = the 12.3.0 `struct
  ImagingCodecStateInstance` (714–726), the declaration set behind the 12.3.0
  offsets.
- **Witness sizes and digests.** The SOF3 witness is 876,354 bytes, sha256
  `75b1b73205970f4f4ef86a1098ae29bb5744355b06303de58b23df4863852151`, SOF3
  P=8 1200×1100 1 component `Ss=1`; the baseline control is 15,855 bytes,
  sha256 `57893874ee4287f27e9a66b05a95807cb0422f91480e6049c439f81f6791cca1`,
  SOF0 P=8 1200×1100 1 component `Ss=0`; the allocation is 600 bytes and the
  libjpeg row write is 1200 bytes, 600 past.
- **Identity.** The three tarball digests, the 21 pinned source digests, the
  `jconfig.h` digest and the 1103-row map are the pin's identity. A later item
  that needs them reads `c/pillow/pins.tsv` and `c/pillow/source-map.tsv`
  rather than re-fetching or re-measuring. A changed upstream tree is a new
  pin, not a silent update.

The downstream items are expected to consume, not re-derive: the guard text
and its line numbers, the read extent at 224/213, the offset table, the 600/1200
arithmetic, and the two fixture digests and classifications. A fact that does
not match these records is a contradiction to resolve against the pinned
bytes, not a local measurement to prefer.
