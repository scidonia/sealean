# Native SOF3 witness

`tools/pillow_native.sh --check` builds the pinned Pillow 12.3.0 and 13.0.0
source trees against the pinned libjpeg-turbo 3.1.4 built with
AddressSanitizer and UndefinedBehaviorSanitizer. It then drives
`tests/pillow/native_witness.py` and `tests/pillow/jpeg_geometry.c` over the
two witness streams in `c/pillow/witness/`. Source identities are checked
before anything is built, each build and each leg is reported on its own
`PASS`/`FAIL` line, and the run ends with `13 passed, 0 failed` when every
check passes.

## Claim

- **Pillow 12.3.0 + SOF3.** The decoder's row copy overflows. libjpeg's
  `jcopy_sample_rows` copies `output_width` = 1200 bytes into Pillow's
  600-byte scanline buffer, AddressSanitizer reports a heap-buffer-overflow,
  and the process exits nonzero.
- **Pillow 13.0.0 + SOF3, drafted.** A 512-pixel draft edge asks for 1/2
  scale. The decoder's geometry guard rejects the stream with `OSError: broken
  data stream when reading image file`, the process exits 0, and there is no
  sanitizer report. The guard fires because libjpeg's output width (1200)
  exceeds the 600-pixel draft tile.
- **Pillow 13.0.0 + SOF3, full size.** A 1200-pixel draft edge asks for the
  full size. The same stream decodes 1200x1100 in mode `L` (1320000 bytes),
  exits 0, and reports no sanitizer finding. The 13.0.0 witness is therefore
  "no overflow at the draft scale, and a clean full-size decode", not "clean
  decode at every scale".
- **Pillow 12.3.0 + baseline DCT.** The same 1200x1100 stream decodes
  600x550 in mode `L` (330000 bytes) with no sanitizer report, which is the
  affirmative control for the absence of a report in the 13.0.0 leg.

## Pinned inputs

The two witness files and their digests are also pinned in
`c/pillow/pins.tsv`. Both streams declare 1200x1100.

| Input | Bytes | sha256 |
| --- | ---: | --- |
| `c/pillow/witness/sof3_1200x1100.jpg` | 876354 | `75b1b73205970f4f4ef86a1098ae29bb5744355b06303de58b23df4863852151` |
| `c/pillow/witness/baseline_dct_1200x1100.jpg` | 15855 | `57893874ee4287f27e9a66b05a95807cb0422f91480e6049c439f81f6791cca1` |

The source trees are the tag tarballs named in
`docs/planning/pillow-source-pin.md`:

| Tarball | sha256 |
| --- | --- |
| `Pillow-12.3.0.tar.gz` | `d7ce60fdf8b3d3b4370ea213834d7c852b1ca16396d4e75e5046be815b11b2fb` |
| `Pillow-13.0.0.tar.gz` | `edf59ba26a21ea6d7e6a3755fe139a57297704591c4113ad470dac9ac2ccaf5e` |
| `libjpeg-turbo-3.1.4.tar.gz` | `3a581ad5a3060cee69487aae0bc71a1f3be94b89f92215e32b43742ec4a5055c` |

## Recorded environment

| Item | Observed |
| --- | --- |
| Compiler, first `--version` line | `gcc (GCC) 15.3.0` |
| cmake | `cmake version 4.1.6` |
| Python | `Python 3.13.18` |
| libjpeg-turbo | 3.1.4 (`set(VERSION 3.1.4)` in `CMakeLists.txt`) |
| Pillow | 12.3.0 and 13.0.0 (`src/PIL/_version.py`) |
| AddressSanitizer | gcc 15.3.0 runtime, soname `libasan.so.8`, preloaded with `LD_PRELOAD` |
| Sanitizer flags | `-fsanitize=address,undefined -fno-omit-frame-pointer -g -O1` |
| libjpeg configure | `-DCMAKE_BUILD_TYPE=RelWithDebInfo -DCMAKE_POSITION_INDEPENDENT_CODE=ON -DENABLE_SHARED=OFF -DWITH_SIMD=OFF` |
| Runtime codec identity | `jpeglib 6.2`, `libjpeg-turbo 3.1.4` (printed by the harness in every leg) |

libjpeg is built out of tree as a static, position-independent archive and
staged with `jconfig.h`, `jerror.h`, `jmorecfg.h` and `jpeglib.h`. Each Pillow
tree is copied into the work directory before it is built, so the supplied
trees stay pristine, and `build_clib build_ext --inplace` builds the extension
against the staged prefix. The `jconfig.h` digest is part of the identity
checks.

## Geometry

Both probes request the 1/2 scale Pillow's draft asks for:

```
jpeg_geometry: sof3_1200x1100.jpg image 1200x1100 request 1/2 output 1200x1100 components 1
jpeg_geometry: baseline_dct_1200x1100.jpg image 1200x1100 request 1/2 output 600x550 components 1
```

The baseline DCT stream honours the scale (600x550); the SOF3 stream does not,
and libjpeg reports output 1200x1100. Pillow drafts to a 600x550 tile, so its
decoder row buffer is 600 bytes (mode `L`, one byte per draft pixel) while
libjpeg's scanline copy writes `output_width x output_components` = 1200
bytes:

```
pillow-native: geometry sof3 image 1200x1100 draft 600x550 buffer 600 output 1200x1100 write 1200
```

## Observed report

Excerpt of the 12.3.0 SOF3 leg's stderr. The pinned libjpeg tree prefix is
elided as `<libjpeg>` and the process id as `...`; addresses and the
registration dump vary between runs, the frames and line numbers do not.

```
=================================================================
==...==ERROR: AddressSanitizer: heap-buffer-overflow on address 0x... at pc 0x... bp 0x... sp 0x...
WRITE of size 1200 at 0x... thread T0
    #0 0x... in memcpy (libasan.so+0x11f361)
    #1 0x... in jcopy_sample_rows <libjpeg>/src/wrapper/../jutils.c:121
    #2 0x... in sep_upsample <libjpeg>/src/wrapper/../jdsample.c:100
    #3 0x... in process_data_simple_main <libjpeg>/src/wrapper/../jdmainct.c:317
    #4 0x... in jpeg_read_scanlines <libjpeg>/src/wrapper/../jdapistd.c:359
    #5 0x... in ImagingJpegDecode src/libImaging/JpegDecode.c:252
    #6 0x... in _decode src/decode.c:132
...
0x... is located 0 bytes after 600-byte region [0x...,0x...)
allocated by thread T0 here:
    #0 0x... in calloc (libasan.so+0x121583)
    #1 0x... in _setimage src/decode.c:230
...
SUMMARY: AddressSanitizer: heap-buffer-overflow <libjpeg>/src/wrapper/../jutils.c:121 in jcopy_sample_rows
==...==ABORTING
```

The report names four libjpeg source files. Their digests in the pinned
libjpeg-turbo 3.1.4 tarball are:

| File | sha256 |
| --- | --- |
| `src/jutils.c` | `70c0ba2953ca8f4abd6858d8ed71aa3266f37d529313b8e0cdfa0d1a43e31b2e` |
| `src/jdsample.c` | `7736ee967c5df3afaa0f86e7638bd550e67774b670d484e070d9f8685ced12c0` |
| `src/jdmainct.c` | `995f8132b3a56d251716ef67486d428d7aacf44aac0271d77624de988c55b6b2` |
| `src/jdapistd.c` | `cf3818c48a41d4f469d5d7d1597a2a78f598e7ad43c26fba690ad48fdd4387ac` |

## Observed checks

The run's check lines, in order:

```
PASS identity pillow-12.3.0
PASS identity pillow-13.0.0
PASS identity libjpeg-turbo
PASS identity libjpeg-config
PASS identity fixtures
PASS build libjpeg-turbo
PASS build pillow-12.3.0
PASS build pillow-13.0.0
PASS geometry sof3-output-1200x1100 baseline-output-600x550
PASS 12.3.0-sof3 asan-heap-buffer-overflow write-1200 region-600 offset-0 jcopy-sample-rows
PASS 13.0.0-sof3 guard-rejected-oserror-broken-data-stream no-asan
PASS 12.3.0-baseline-dct decoded-600x550-no-asan
PASS 13.0.0-sof3-clean decoded-1200x1100-no-asan
```

Each leg also prints its runtime identity, geometry, result and sanitizer
count. The fourth leg drives the harness with `--size 1200`, so its draft
request asks for the full size; the other three use the default 512. The four
legs observed:

```
sof3_witness: pillow 12.3.0 jpeglib 6.2 libjpeg-turbo 3.1.4 jpg True
size 1200x1100
draft 600x550
leg 12.3.0-sof3 pillow 12.3.0 jpeglib 6.2 libjpeg-turbo 3.1.4 size 1200x1100 draft 600x550 result asan-abort
asan-count 12.3.0-sof3 1

sof3_witness: pillow 13.0.0 jpeglib 6.2 libjpeg-turbo 3.1.4 jpg True
size 1200x1100
draft 600x550
guard-rejected OSError broken data stream when reading image file
leg 13.0.0-sof3 pillow 13.0.0 jpeglib 6.2 libjpeg-turbo 3.1.4 size 1200x1100 draft 600x550 result guard-rejected OSError broken-data-stream
asan-count 13.0.0-sof3 0

sof3_witness: pillow 12.3.0 jpeglib 6.2 libjpeg-turbo 3.1.4 jpg True
size 1200x1100
draft 600x550
decoded 600x550 L 330000
leg 12.3.0-baseline-dct pillow 12.3.0 jpeglib 6.2 libjpeg-turbo 3.1.4 size 1200x1100 draft 600x550 result decoded 600x550 L 330000
asan-count 12.3.0-baseline-dct 0

sof3_witness: pillow 13.0.0 jpeglib 6.2 libjpeg-turbo 3.1.4 jpg True
size 1200x1100
draft 1200x1100
decoded 1200x1100 L 1320000
leg 13.0.0-sof3-clean pillow 13.0.0 jpeglib 6.2 libjpeg-turbo 3.1.4 size 1200x1100 draft 1200x1100 result decoded 1200x1100 L 1320000
asan-count 13.0.0-sof3-clean 0
```

The run exits 0 and its last line is `13 passed, 0 failed`. A failed check
prints `FAIL <check> <reason>`, the count line reports what passed, and the
run exits 1. A usage or setup problem (a missing flag, a missing tool, a
`--work` directory inside the repository) exits 2.

## Reproduction

The tool needs `bash`, `cmake`, a C compiler, GNU make, `pkg-config`, and a
Python whose headers, `setuptools` and `pybind11` are importable. A missing
compiler, cmake, Python, `setuptools`/`pybind11`, Python headers or sanitizer
runtime is exit 2 before any build; a missing GNU make or `pkg-config` is not
preflighted and surfaces later as a `FAIL build ...` line with exit 1.

Steps 1-2 of `docs/planning/pillow-source-pin.md` fetch the three tag
tarballs, verify their digests and extract them; the block below uses the
`P12`, `P13` and `LJ` those steps name, and `WORK` is any directory outside
the repository. The tool fetches nothing and writes only under the work
directory, so the source trees stay unmodified.

```sh
# After steps 1-2 of docs/planning/pillow-source-pin.md have created
# $P12, $P13 and $LJ from the pinned tarballs:
bash tools/pillow_native.sh --check \
  --pillow-12 "$P12" --pillow-13 "$P13" --libjpeg "$LJ" \
  --work "$WORK"
```

`--work` keeps the trees it builds, so a later run reuses them; a work
directory is never removed by the tool. Without `--work` the tool builds in a
temporary directory it removes on exit unless `--keep` is given. `--cc` and
`--python` select the compiler and interpreter; both default to `cc` and
`python3`. `--help` prints the same contract and the three exit statuses.

## Limits

- The `generated jconfig.h` digest is build-bound. A different cmake,
  platform or compiler may legitimately produce a different file; the identity
  check reports that as a failure and it needs a new pin, not a skip.
- Only AddressSanitizer diagnostics gate the checks. UndefinedBehaviorSanitizer
  is compiled into libjpeg and Pillow, but a UBSan report alone does not turn a
  leg red or green.
- The 13.0.0 outcome depends on the draft request. Its guard compares
  libjpeg's output geometry with the draft tile and returns
  `IMAGING_CODEC_BROKEN`, which Pillow raises as `OSError`; when the draft asks
  for the full size the guard's condition does not hold and the stream decodes
  cleanly. A future release that scales lossless JPEG instead of rejecting it
  would change the drafted witness, not the pin.
- The witness streams are synthetic and the claim covers exactly these two
  files and these pinned builds. The report's frame line numbers are the
  upstream 12.3.0 text pinned in `c/pillow/pins.tsv`.
- The Python process is not instrumented; the sanitizer runtime is preloaded
  into it, and leak detection is disabled so interpreter-exit allocations do
  not appear as reports.
