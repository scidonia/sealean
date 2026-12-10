# Pillow JPEG decoder case record

This page records what the kernel checks about the pinned Pillow JPEG decoder geometry guard,
and what the native harness measured over the two pinned witness streams. It answers three
questions in order: which C bytes and versions were checked; which geometry and guard path is
covered; and what is claimed and trusted. The execution theorems are statements about the
emitted Lean terms under the `Sealean.C.Source` semantics, not compiled machine code and not
the C source's meaning. Each theorem holds under its stated admissions.

## 1. Which C bytes were checked

The pinned releases are Pillow **12.3.0** and **13.0.0**, with libjpeg-turbo **3.1.4**. The
tag tarball digests are `d7ce60fdf8b3d3b4370ea213834d7c852b1ca16396d4e75e5046be815b11b2fb`
for Pillow 12.3.0, `edf59ba26a21ea6d7e6a3755fe139a57297704591c4113ad470dac9ac2ccaf5e` for
Pillow 13.0.0 and `3a581ad5a3060cee69487aae0bc71a1f3be94b89f92215e32b43742ec4a5055c` for
libjpeg-turbo 3.1.4 (`docs/planning/pillow-source-pin.md:26-34`). The full digest tables, the
advisory commit comparison and the licence position stay in that pin page, sections 1 and 6.

The tracked closure is `c/pillow/pins.tsv`: 21 `pinned` rows, one `generated` row and two
`fixture` rows, 24 rows in all (`docs/planning/pillow-source-pin.md:104-106`). The projections
are eight verbatim records — `c/pillow/jpegdecode_13.c`, `c/pillow/jpegdecode_12.c`,
`c/pillow/decode_setimage_13.c`, `c/pillow/decode_setimage_12.c`,
`c/pillow/jpeg_state.h`, `c/pillow/imaging_codec_state.h`,
`c/pillow/imaging_codec_state_12.h` and `c/pillow/libjpeg_contract.c` — selected by line span
and mapped in `c/pillow/source-map.tsv`, which holds 1103 projected records. No upstream tree,
tarball or generated header is committed (`docs/planning/pillow-source-pin.md:13-22`).

The guard and read spans are the ones the Lean reader selects; the allocation span is the
recorded basis for the row-buffer model. The 13.0.0 guard is
`c/pillow/jpegdecode_13.c:205-214`, with the `jpeg_read_scanlines` call at `:224`. The
12.3.0 projection carries no guard: its read is `c/pillow/jpegdecode_12.c:213`, with no
guard between `:202` and `:213`. The allocation test and the `state->bytes` expression are
`c/pillow/decode_setimage_13.c:39-53` and `c/pillow/decode_setimage_12.c:40-46`
(`docs/planning/pillow-source-pin.md` section 11).

The layout slices read are compile-time `_Static_assert` observations. The 13.0.0
`struct ImagingCodecStateInstance` is 88 bytes, with `xsize` at 24, `bits` at 48,
`bytes` at 52, `planes` at 56, `buffer` at 64 and `context` at 72; the 12.3.0 struct is 80
bytes, with `buffer` at 56, `context` at 64 and `fd` at 72, and no `planes`. The
`struct jpeg_decompress_struct` is 632 bytes with `image_width` at 48, `image_height` at 52,
`num_components` at 56, `scale_num` at 68, `scale_denom` at 72, `output_width` at 136,
`output_height` at 140, `out_color_components` at 144, `output_components` at 148,
`rec_outbuf_height` at 152 and `data_precision` at 296. `JPEGSTATE` is 1080 bytes with `cinfo`
at 16. The probes `c/pillow/layout_probe.c` (51 rows) and `c/pillow/layout_probe_12.c` (16
rows) record those rows (`docs/planning/pillow-source-pin.md:169-306`).

The two fixtures are pinned with size and digest in `tests/pillow/README.md:37-40`.
`c/pillow/witness/sof3_1200x1100.jpg` is 876354 bytes, sha256
`75b1b73205970f4f4ef86a1098ae29bb5744355b06303de58b23df4863852151`; its marker
classification is SOF3 P=8 1200x1100 with one component and `Ss=1`
(`docs/planning/pillow-source-pin.md:883-884`).
`c/pillow/witness/baseline_dct_1200x1100.jpg` is 15855 bytes, sha256
`57893874ee4287f27e9a66b05a95807cb0422f91480e6049c439f81f6791cca1`; its
classification is SOF0 P=8 1200x1100 with `Ss=0`
(`docs/planning/pillow-source-pin.md:883-884`).

## 2. Which geometry and guard path is covered

`Sealean/Pillow/Jpeg/Contract.lean` holds the model and its 26 theorems (`:87-275`). The
definitions are `rowBytes` (`(bits * xsize + 7) / 8`), `RowBuffer` (a positive sample bit
width with `bytes = rowBytes bits xsize`), `allocOverflow` (the `INT_MAX` test),
`sizeTProduct` (the `(size_t)output_components * output_width` product), `guardFires`
(`output_width > xsize` or the 64-bit `sizeTProduct components outputWidth > bytes`
comparison, equal to the raw product under the stated `≤ intMax` admission) and the
`ScanlineRead` record (`:39-60`), whose
`written = width * components` is the named libjpeg boundary, together with `GuardedRead` and
`readRow` (`:62-85`). The 26 theorems are the arithmetic bridge (`rowBytes_le_iff`,
`allocOverflow_iff_int`, `rowBytes_mul_le_intMax`, `rowBytes_le_intMax`), the `size_t`
product (`sizeTProduct_eq`, `sizeTProduct_lt_two_pow_64`), the guard bridge
(`guardFires_iff_nat`, `guard_pass_width_le`, `guard_pass_write_fits`, `guard_pass_fits`),
the read (`scanline_writes_extent`, `guard_pass_scanline_fits`, `guard_fires_error`,
`readRow_scanline`), the nine SOF3 instances (`sof3_rowBytes`, `sof3_rowBuffer`,
`sof3_alloc_ok`, `sof3_guard_fires`, `sof3_write_extent`, `sof3_write_exceeds_buffer`,
`sof3_write_does_not_fit`, `sof3_overrun_bytes`, `sof3_read_error`) and the three passing
witness facts (`pass_rowBuffer`, `pass_guard_passes`, `pass_write_fits`).

`Sealean/Pillow/Jpeg/GuardProof.lean` holds the emitted-slice proof and its 20 theorems
(`:904-1181`). Its reader selects the guard, the error return and the read from the two pinned
projections by unique anchors, strips comments, emits typed `SExpr`/`SStmt` terms at the
recorded offsets, and fails elaboration on a comment-only edit, on a changed guard or read
token that does not change the term, on a missing anchor, or on a 12.3.0 projection that
carries the 13.0.0 guard (`:2-26`). The 20 theorems are the typing and emission of the patched
and vulnerable slices (`jpegPatched_typed_check`, `jpegPatched_typed`, `jpegPatched_body_eq`,
`jpegPatched_lookup`, `jpegVulnerable_typed_check`, `jpegVulnerable_typed`,
`jpegVulnerable_body_eq`, `jpegVulnerable_no_guard`), the near-miss control
(`jpegTyped_not_check`), the two mutation controls (`jpegPatched_mutation_sensitive`,
`jpegVulnerable_mutation_sensitive`), the registry and the typed destroy call
(`jpegStructRegistry`, `jpegDestroyCall_typed`), the guard evaluation (`jpegGuardCond_eval`),
the signed error word (`jpegErrorValue_signed`), the firing path
(`jpegPatched_guard_fires_returns_error`, `sof3_patched_returns_error`), the passing path
(`jpegPatched_guard_passes_reaches_read`, `pass_patched_reaches_read`) and the refutation
(`sof3_vulnerable_overrun`).

The SOF3 chain is the measured geometry. A 1200x1100 lossless stream loaded through
`thumbnail((256, 256))` drafts 512 (the default `reducing_gap` of 2.0 times 256), so
`scale = min(1200 // 512, 1100 // 512) = 2`; the tile is 600x550 and
`state->bytes = (8 * 600 + 7) / 8 = 600`. libjpeg resets the lossless scale to 1/1 at
`jdmaster.c:524-532`, so `output_width` stays 1200, and one component writes 1200 bytes,
600 bytes past the allocation (`docs/planning/pillow-source-pin.md:888-913`). The
kernel-checked instance is `sof3_vulnerable_overrun`
(`Sealean/Pillow/Jpeg/GuardProof.lean:1181`): `RowBuffer 8 600 600`, the 1200-byte write,
the 4-step read state and the failed fit. `sof3_read_error`
(`Sealean/Pillow/Jpeg/Contract.lean:257`) is the modelled 13.0.0 step that takes the `.broken`
row instead of reading.

The universal theorems admit the three `intMax` bounds and take the loads at the recorded
codec-state offsets; the registry entries behind those offsets are checked by
`jpegStructRegistry`, and the witness theorems instantiate the universal results at the two
heaps. Those bounds and loads are part of each theorem's statement, not implicit
assumptions.

## 3. What is claimed and what is trusted

**The claim.** Over the emitted terms, under the `Sealean.C.Source` semantics, a firing 13.0.0
guard returns the i32 word for `-1` before any read; a passing guard reaches the read, and the
successful read's assumed `output_width * output_components` extent fits `state->bytes` and
the computed row buffer; and the 12.3.0 slice has no guard, and the read it reaches carries a
1200-byte extent against the 600-byte buffer. The two execution results are
`jpegPatched_guard_fires_returns_error`
(`Sealean/Pillow/Jpeg/GuardProof.lean:1071`) and
`jpegPatched_guard_passes_reaches_read` (`:1115`), with the refutation at `:1181`. This is not
the C source's meaning and not compiled code.

**Axiom evidence.** The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`;
`sorryAx` is not allowed (`AGENTS.md:48-50`). The block at `Sealean/Checks.lean:847-868`
prints `#print axioms` for the 20 `GuardProof.lean` theorems (lines 849-868), and
`bash tests/checks/axioms.sh` re-elaborates that file and requires every report to name only
the allowed set. The coverage limit is exact: the print list is the 20 guard theorems, so the
`Contract.lean` lemmas those theorems depend on are covered transitively by their reports,
and a contract lemma outside that dependency closure has no individual `#print axioms` line.
There are 26 contract theorems and 20 printed axiom reports; the two numbers count different
sets. A `#print axioms` census over the 26 contract theorems reported 15 depending only within
the allowed set and 11 depending on none, with no other axiom.

**Trust boundaries.** The trusted C reader is the first: the front end and the span reader in
`Sealean/Pillow/Jpeg/GuardProof.lean` emit the term and the kernel checks the term, not that
elaboration preserves the C meaning. libjpeg's output-geometry report and scanline write
extent are the second: `ScanlineRead` records `written = width * components` as an assumption,
and `docs/planning/pillow-source-pin.md` section 9 items 1-2 record the geometry and the write
extent as assumed libjpeg behaviour rather than theorems. The LP64 target profile is the
third: the sizes and offsets are `_Static_assert` observations of one compiler, not a
refinement theorem. The output boundary is the fourth: the claim is the extent of the
scanline write, nothing about decoded pixel values or the completed image. The compiler and
libc behind the C, and the native process itself, are the fifth.

**Native checks.** `tools/pillow_native.sh --check` prints 13 `PASS`/`FAIL` lines — five
identity, three build, one geometry and four witness legs — and ends `13 passed, 0 failed`
(`tests/pillow/README.md:132-146`). `tests/pillow/native_witness_contract.sh` asserts those
as A1-A7 and adds A8, a mutated-witness copy that must fail identity before any build
(`tests/pillow/native_witness_contract.sh:11-21`). The four legs are: 12.3.0 with SOF3 aborts
with an AddressSanitizer heap-buffer-overflow, `WRITE of size 1200`, 0 bytes after a 600-byte
region, through `jcopy_sample_rows`; 13.0.0 with SOF3 drafted is rejected by the guard with
`OSError: broken data stream when reading image file`, exit 0 and no report; 12.3.0 with the
baseline DCT stream decodes 600x550, the affirmative control for no report; and 13.0.0 with
SOF3 at `--size 1200` decodes 1200x1100 in mode `L` (1320000 bytes) with no report. The
13.0.0 clean decode is the full-size leg; the drafted `s = 2` leg is the guard rejection.

**Limits.** The slice is the guard and one read: no loop, no `state->shuffle`, no decoded
output, no `setjmp`/`longjmp` and no Python C API. The error row's
`jpeg_destroy_decompress` call is projected separately as `jpegDestroyStmt` and typed by
`jpegDestroyCall_typed`, but it is not executed; `IMAGING_CODEC_BROKEN` and the `errcode`
store are modelled only as the `.broken` row with return `-1`
(`Sealean/Pillow/Jpeg/Contract.lean:62-76`). The 12.3.0 result is a counterexample over the
emitted slice, not a whole-program proof that no other geometry is safe. The native legs are
observations of two fixtures and two pinned builds; only AddressSanitizer diagnostics gate
them, UndefinedBehaviorSanitizer does not, and the report's frame line numbers are the pinned
upstream text (`tests/pillow/README.md:215-231`). No compiled-code correspondence is claimed,
and no claim is made about a compiled Pillow binary.

The pin and the libjpeg inventory are in `docs/planning/pillow-source-pin.md`; the native
harness is `tests/pillow/README.md`; the definitions and theorems are in
`Sealean/Pillow/Jpeg/Contract.lean` and `Sealean/Pillow/Jpeg/GuardProof.lean`.
