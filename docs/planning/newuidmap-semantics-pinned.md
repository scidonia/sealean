# Pinned admission artifact and canonical regeneration

This page records the pinned typed admission artifact for the `newuidmap`
closure: its canonical text encoding, its manifest bindings to the pinned
shadow-utils source and recorded configuration profile, the deterministic
regeneration check, the kernel facts over the decoded program, and the limits
of that evidence.

## 1. Artifact and manifest

The canonical artifact is `tests/newuidmap/bridge/pinned/closure.typed.txt`.
It contains the eighteen checked units of the closure in closure order, as
recorded in `c/newuidmap/admission/closure.tsv`; the header is
`typed-units-v1` and `units 18`. The committed file is 958,752 bytes with
SHA-256:

```text
bece737753fa5233eb2dc0bac13bb11012bf4f34b726f12e2a38061ba8ffa48c
```

The manifest is `tests/newuidmap/bridge/pinned/pin.tsv`, a strict three-column
TSV (`kind`, `key`, `value`) with a header, no duplicate `(kind, key)` pairs,
and an exact required row set. Its bytes have SHA-256:

```text
55d0c388697b0cdb46187bbf2a7f9bd0021e719558aa44d565b521f86ab1aaca
```

The manifest binds:

| Kind | Key | Value (SHA-256 unless noted) |
| --- | --- | --- |
| source | `commit` | `038dee1daf6f100f1c5f290d70c0f2aff79c6b37` |
| config | `config.h` | `c777337edf57a995bc636b034c7d33ae3204749c4aa2fb8cc43bd8dc9103600c` |
| pin | `c/newuidmap/admission/closure.tsv` | `a6ed29252e6f7781af3a3fa1a66ca2ba5e6b1894a2a0f12483b6846696e3485d` |
| pin | `c/newuidmap/admission/profile.tsv` | `177c5770bf6e112f0a43ccbb7ca68e4206e570866a68285406e91e2047a277e0` |
| shim | `tests/newuidmap/refinement/admission/atomic-shim.h` | `e1c8bc5d22c7c110c242e0996cac95a0eb05f91cd17e539707ba882303b25ec6` |
| shim | `tests/newuidmap/refinement/admission/shim-nss.sh` | `9863f5012927b2bc426ed070717030e6de36396200d133d8a31dfbea75b299f3` |
| root | `source` | recorded AST source root, literal below |
| root | `build` | recorded AST build root, literal below |
| artifact | `tests/newuidmap/bridge/pinned/closure.typed.txt` | `bece737753fa5233eb2dc0bac13bb11012bf4f34b726f12e2a38061ba8ffa48c` |

```text
root / source = /home/sa_109093299163291667573/shadow-bootstrap
root / build  = /home/sa_109093299163291667573/build-shadow-r0
```

The remaining 38 manifest rows bind dump files: 36 regular AST/layout dumps
(eighteen units, each with one AST and one layout file) and two separately named shim `nss` dumps. The ordinary `nss` pair is pinned as regular-dump
provenance; the separate shim pair is the one imported for the `nss` unit
because of the `--nss` override. Every dump key resolves to one distinct file
path; missing, duplicate, conflated, or unexpected keys are rejected. All
digests are raw-file SHA-256 values computed by the harness, not kernel
computations.

`Sealean/C/Source/Admission/Pinned.lean` repeats the source-commit,
configuration-fingerprint, closure-table, and artifact digests in
`pinnedSourceCommit`, `pinnedConfigDigest`, `pinnedClosureDigest`, and
`pinnedArtifactDigest`. The gate checks that these constants agree with the
manifest rows.

### Source identity, importer roots, and configuration limit

The upstream source commit 038dee1daf6f100f1c5f290d70c0f2aff79c6b37 is the
pinned identity. The manifest check reads the
supplied source checkout only to run `git rev-parse HEAD` and compare that
commit. The AST-embedded source/build root filters are separate literal path
prefixes recorded in the dumps: those strings are bound as the `root / source`
and `root / build` rows and passed separately to `ClangImport.Roots`; the
source checkout path is never used as an AST prefix filter.

The configuration binding is a declared fingerprint, not a raw generated header.
`c/newuidmap/admission/profile.tsv` records the configured profile and declares
the config.h fingerprint c777337edf57a995bc636b034c7d33ae3204749c4aa2fb8cc43bd8dc9103600c.
The manifest binds that value and the exact `profile.tsv` bytes, and the gate
checks that the profile row, manifest value, and module constant agree. The
configured build tree and raw `config.h` bytes are not present in the recorded
inputs: the profile's recorded config.h fingerprint is bound; raw config.h bytes are not re-hashed.
No claim of raw `config.h` recomputation is made.

## 2. Canonical encoding and strict decoding

`encodeUnits` is the only canonical serializer. Its output is ASCII tokens
separated by single spaces within a row and LF between rows, with decimal
numbers and no comments, paths, timestamps, trailing spaces, or final newline.
The first line is exactly `typed-units-v1`, the second is exactly
`units <canonical Nat>`, and the file ends after the declared number of unit
rows. A nonempty unit row is a single-space join of the fixed unit grammar:
unit name, functions, globals, declarations, typedefs, records, enums, string
byte arrays, expression counts, and statement counts, with length-delimited
lists and UTF-8 strings.

`decodeUnits` parses the complete versioned grammar over the exact bytes. It
rejects empty input, unknown tags, wrong arity, noncanonical numeric spellings,
malformed options, invalid UTF-8 byte sequences, malformed lengths, premature
end, leftovers, and trailing bytes. Strings are decoded only as valid UTF-8.
After parsing, decoding accepts the value only when re-encoding it reproduces
the input string byte-for-byte, so the encoder's exact spelling is the unique
accepted canonical encoding; alternate whitespace, CRLF, leading-zero or
signed numeric spellings, and trailing newline or space are rejected.

The `pinnedProgram` elaboration command decodes the embedded
`pinnedArtifactText` during elaboration and emits the checked literal,
reducible definition `pinnedUnits : List TypedUnit`; any rejected artifact
fails elaboration. The executable checks use `decodeUnits` and `encodeUnits`
directly, and the `pinnedUnits` runtime implementation decodes the same
embedded text so compiled checks avoid compiling the literal term while the
kernel continues to see the literal definition.

## 3. Kernel facts and witnesses

The four kernel theorems in `Sealean/C/Source/Admission/Pinned.lean` use only
the allowed axiom set `{propext, Classical.choice, Quot.sound}` and contain no
`sorryAx`. Observed `#print axioms` reports:

| Name | Consequence | Observed axioms |
| --- | --- | --- |
| `pinned_units_closure` | The decoded artifact has the eighteen closure units in order, the listed function/global counts, and link-table counts (214 functions, 15 global declarations). | none |
| `pinned_nss_tentative_globals` | The pinned `nss` unit carries `nss_init_started` and `nss_init_completed` as tentative `u8` globals with no initializer, and `subid_nss` as a tentative pointer to `subid_nss_ops`, with no same-named global declarations. | `propext`, `Quot.sound` |
| `pinned_nss_globals_zero` | For any successful allocation of the pinned `nss` unit's globals, both flag bytes are zero-initialized and the `subid_nss` pointer is null-fragment encoded. | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_witness_layout` | The pinned record tables give the stated offsets and bitfield geometry for `map_range`, `passwd`, `commonio_db`, `commonio_entry`, and `subordinate_range`, and the listed functions are present in the pinned link table. | none |

The concrete witnesses are the nonempty generated artifact, the actual literal
`nss` unit and its three globals/declarations, the allocation from
`errnoState` (checked by `#guard` to succeed and produce three pairs), and the
actual imported record-layout and function-link tables. `Check.lean` has seven
`#guard` rows covering canonical re-encoding at the text boundary, UTF-8
round-tripping, the empty canonical artifact, the successful `nss` allocation
control, noncanonical numeric/whitespace rejections, invalid UTF-8, and
trailing content.

## 4. Trust boundary and exclusions

The artifact is generated from recorded Clang 21.1.8 AST and record-layout
dumps of the pinned shadow-utils source commit, preprocessed under the recorded
GCC 15.3.0 profile. `ClangImport` remains trusted for the printed AST node shape, system-typedef expansion, the selected `_Generic` association, and
bitfield widths obtained from the record-layout dumps. The LP64 x86_64 target
and layout profile remains trusted for object widths and system record layouts.
The `nss` unit additionally uses the recorded single-threaded atomic rewrite
(`atomic-shim.h` and `shim-nss.sh`) so its atomic globals are imported as
ordinary tentative globals.

The kernel checks properties of the literal checked typed units. They do not
prove that the Clang dump is a faithful translation of the C source, and they
establish no source `Program` or `ExecutorRefines`/`CReturns` correspondence
for these units. They also establish no compiler, binary, ABI, linker, machine-code, kernel-installation, or live-store correspondence, and no live
NSS-plugin behavior. The profile fingerprint limitation stated above is part of
this boundary: the declared `config.h` digest is bound, while raw `config.h`
bytes are not independently re-hashed.

## 5. Regeneration and checks

The pinned harness is `tests/newuidmap/bridge/pinned/run.sh`. Its modes are
`--axioms`, `--nosorry`, `--pin`, `--regenerate`, `--docs`, and `--negative`.
`Regenerate.lean` imports the eighteen closure units from the recorded AST and
layout dumps, checks them through the admission pipeline, encodes the result
with `encodeUnits`, and compares the bytes with the committed artifact.
`--regenerate` requires the dump, shim-`nss`, source-checkout, source-root, and
build-root inputs; it runs the full manifest check before comparing. The
`--negative` mode builds scratch copies only: it first confirms the positive
controls (manifest, regeneration comparison, and canonicality guards), then
requires a mutated artifact byte, a mutated manifest digest, and noncanonical
text mutations to be rejected. No command edits the committed artifact or
manifest.

Observed remote checks on the delivered bytes (worker with Lean 4.35.0):

- `lake build`: `Build completed successfully (124 jobs).`
- `bash tests/checks/axioms.sh`: exit 0 with only the allowed axioms.
- `lake build Sealean.C.Source.Admission.Pinned`: `Build completed successfully (38 jobs).`
- `lake env lean tests/newuidmap/bridge/pinned/Check.lean`: four reported theorem axioms within the allowed set, no `sorryAx`, exit 0.
- `bash tests/newuidmap/bridge/pinned/run.sh --pin`: `1 passed, 0 failed`.
- `bash tests/newuidmap/bridge/pinned/run.sh --axioms --nosorry --pin --docs --negative`: `37 passed, 0 failed`.
- `bash tests/newuidmap/bridge/pinned/run.sh --regenerate ...`: `PASS pin`, `PASS source`, `PASS profile fingerprint`, `PASS regenerate`, `2 passed, 0 failed`.
- `omp-proof receipt` for the committed `Pinned.lean` source digest `ceff034dcf16d432b93c7a60262f5a838a877ba38c55e518ca931de16eb8ab02` recorded a fresh build for the `Sealean` target on `leanprover/lean4:v4.35.0` with 18 assumption rows. `omp-proof axioms` reported the allowance `[propext, Classical.choice, Quot.sound]`, zero excess on every row, and no `sorryAx`.

The kernel receipt and per-theorem assumption census are recorded externally
against the committed `Pinned.lean` source digest; they are supporting
evidence beside the harness results, not a substitute for the manifest or the
kernel build.

## 6. Residual limitations

- The configured build tree and raw `config.h` are unavailable; the recorded
  profile fingerprint is bound as declared and exact profile bytes are hashed.
- Clang importer behavior, the target/profile trust, dump provenance, and the
  single-threaded `nss` atomic shim remain trusted inputs.
- This page does not advertise a continuous execution witness or the general
  semantic theorems of later work items; it binds the pinned artifact and its
  kernel-checked facts only.
