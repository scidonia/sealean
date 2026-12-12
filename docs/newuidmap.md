# The newuidmap authorization theory

This page is the programme record of the newuidmap authorization theory: a
model-level Lean development of UID-map authorization, delivered by items N0–N13
of the newuidmap work DAG and recorded by N14. The theory covers the
`Covers`/`Authorized` policy and its executable decision, the pinned unsigned
conversion and the three-field serializer, the allocation and extern contracts,
the file-backend scan over a coherent subuid store, the verifier composition, the
write request at the model's `write_full` call step, the pilot composition, and
the `/etc/subuid` line parse and owner resolution. The work breakdown is
[ROADMAP.newuidmap.md](planning/ROADMAP.newuidmap.md); the item pages under
`planning/` are normative for their own statements, and this record summarizes and
indexes them.

## 1. What is claimed

The chain is one Lean development over the repository's definitions. It runs from
the pinned conversion (`parseRef`, `parseRow`, `parseRows`) through the
authorization check (`verifyInputs`), the serializer (`encode`/`decode`,
`requestBytes`), the write request at the `write_full` boundary
(`newuidmapWrite`, `writeRequest_post`, `writeRequest_step`) and the pilot
composition (`pilot_compose`) to the environment layer (`parseLine`, `rowsOf`,
`snapshotCoherent_rowsOf`, `env_authorized`). The end point is **the model's
`write_full` `Step`**: the last conjunct of `pilot_compose` is the semantics'
effectful call step of `write_full` with the verified buffer, the verified count
and the caller's descriptor.

The covered parts are:

- **Main path.** `parseRows` → `verifyInputs` → `writeMapping`/`requestBytes` →
  the `writeFullKernel` `Step`, over `Mem` and the model's `Kernel`/`Step`
  semantics.
- **File backend.** `FileBackend.scan`/`findRange`/`haveRange` over a
  `SnapshotCoherent` store, composed into `haveSubUids`'s file branch.
- **OS-partitioned environment.** The `/etc/subuid` line parse, field split, the
  reused base-0 conversion, `numField`/`resolveName`/`rowsOf`/`snapOf`, the
  coherence theorem and the two environment authority theorems.

It is not an execution of the pinned C. No C source execution or refinement, no
compilation of the pinned C to these definitions, no compiler/binary/ABI
correspondence and no kernel application of a mapping is claimed; §9 states the
full exclusion list. The item page's boundary is normative:
[newuidmap-pilot.md](planning/newuidmap-pilot.md) §1 states "A Lean composition,
not an executed program".

## 2. The pinned source and profile

The source is shadow-utils release **4.21.0-rc1** at commit
`038dee1daf6f100f1c5f290d70c0f2aff79c6b37` (remote
`https://github.com/shadow-maint/shadow`). `c/newuidmap/pins.tsv` carries
**57 data rows** — one `config` row (`configure.ac`), 55 `pinned` rows and one
`template` row (`libsubid/subid.h.in`) — sorted by `(role, path)`, with a sha256
per path. The closure walk from six translation units reaches 48 pinned paths;
nine further paths are not quoted-include targets (configure input, the seven
helper translation units and the generated-header template
`libsubid/subid.h.in`), so 48 + 9 = 57. `c/newuidmap/source-map.tsv` carries
44 data rows mapping a consumer item to a line span and a literal anchor.

The target profile is one x86-64 LP64 observation: `unsigned int` and `uid_t`/
`gid_t` 32 bits, `unsigned long`/`size_t`/`ptrdiff_t`/pointer 64 bits, little
endian. The selected helper implementations are `a2i`/`strtou_noneg`, the
`calloc_T`/`xmalloc_T`/`free`/`reallocf_T` allocation helpers, and the
subid/NSS lookup (`have_sub_uids`, `have_range`, `want_subuid_file`,
`getpw_uid_or_nam`). `config.h` and `libsubid/subid.h` are generated files and
are reported `SKIP` by the pin check, never `PASS`; the template itself is
pinned. Widths are observations of one target, not proofs, and the configuration
profile is declared, not built.

Sources: [newuidmap-source-pin.md](planning/newuidmap-source-pin.md) §1–§4,
`c/newuidmap/pins.tsv`, `c/newuidmap/source-map.tsv`.

## 3. The theorem chain

One row per landed item, in dependency order. Every theorem name and line is in
the tracked module at the base of this record; the receipts are indexed in §12.
N1 is the policy foundation the rest of the chain consumes.

| item | module | headline theorems | establishes | journal and receipt |
| --- | --- | --- | --- | --- |
| N1 | `Sealean/Newuidmap/Policy.lean` | `Covers` (:115), `Authorized` (:137), `coversDecision_iff` (:273), `authorizedDecision_iff` (:315) | coverage policy, owner resolution, and a sound and complete decision over interval endpoints | journal entry not retained (`J38.plan.md`, `J38.request.md` remain); `J38.evidence/proof-receipt.json`, source `46f5be3d…` |
| N2 | `Sealean/Newuidmap/Conversion.lean` | `parseRef_sound` (:538), `parseRef_complete` (:579), `parseRef_ok_iff` (:598), `parseRow_sound` (:791), `parseRow_complete` (:804), `parseRows_sound` (:887), `parseRows_complete` (:917) | the accepted language, value, min/max bounds, and the row/rows parser | `J39.md`; post-delta `J45.md`, `evidence/n2-post/proof-receipt.json`, source `2621bca6…` |
| N3 | `Sealean/Newuidmap/Alloc.lean` | `callocKernel_satisfies` (:708), `calloc_success` (:746), `calloc_zero_size` (:821), `xmalloc_normal` (:866), `xmalloc_exit_no_return` (:941), `freeCKernel_satisfies` (:1038), `free_consumes` (:1116), `free_preserves_other` (:1126), `reallocf_success` (:1258), `reallocf_failure` (:1339), `bufSize_u64_bound` (:644) | the four helper contracts, layout, extent, buffer bounds and the initialized prefix | `J40.md`; `evidence/N3/proof-receipt.json`, source `50f83b42…` |
| N6 | `Sealean/Newuidmap/Serialize.lean` | `decode_encode` (:376), `parseRow_encodeRow` (:324), `encode_injective` (:379), `encode_swap_ne` (:394), `encode_length_lt_bufsize` (:242) | the decode/encode round trip, buffer extent, and swapped-column observability | `J43.md`; post-delta `J47.md`, `evidence/n6-post/proof-receipt.json`, source `52ea8bbf…` |
| N8 | `Sealean/Newuidmap/File.lean` | `scan_sound` (:120), `haveRange_covers` (:143), `scanBackend_covers` (:325); `scan_complete` (:155), `haveRange_complete` (:174), `scanBackend_complete` (:329) | the scan invariant, soundness, and completeness under the lookup interface | `J50.md`; `J50.evidence/n8-final2/proof-receipt.json`, source `14443596…` |
| N9 | `Sealean/Newuidmap/Verify.lean` | `verifyRange_sound` (:100), `verifyRows_some_iff` (:122), `verifyInputs_some_iff` (:215), `verifyInputs_authorized` (:260), `verifyInputs_endpointRepresentable` (:270) | parse and check compose; every accepted row is `Authorized`; endpoint representability | `J51.md`; `J51.evidence/verify-r4/proof-receipt.json`, source `ace0d05d…` |
| N10 | `Sealean/Newuidmap/Write.lean` | `writeRequest_authorized` (:369), `writeRequest_post` (:391), `writeRequest_step` (:412), `writeRequest_rejected` (:444), `writeRequest_allocFailure` (:452), `newuidmapWrite_rejected` (:302), `newuidmapWrite_allocFailure` (:307) | request bytes are exactly the verified rows at the `write_full` boundary; rejection and allocation-failure outcomes | `J53.md`; `evidence-n10/evidence-n10/proof-receipt.json`, source `166808f1…` |
| N11 | `Sealean/Newuidmap/Pilot.lean` | `pilot_compose` (:224), `pilot_write_witness` (:293), `pilot_selfmap_request` (:329), `pilot_reject_gapped` (:366), `pilot_scan_selfmap` (:87), `pilot_scan_gapped` (:107) | file authority and the write request composed; a granted write, the self-map and a gapped rejection | `J54.md`; `evidence-n11/evidence-n11/proof-receipt.json`, source `0d168884…` |
| N13 | `Sealean/Newuidmap/Env.lean` | `splitColon` (:61), `parseLine` (:81), `loadRows` (:98), `numField` (:127), `resolveName` (:137), `rowsOf` (:150), `snapshotCoherent_rowsOf` (:665), `env_scan_covers` (:688), `env_authorized` (:691) | subuid line parse, owner resolution, store provenance, coherence, and environment authority | `wi/n13` journal (see §12); `evidence-n13/final/evidence-n13/proof-receipt.json`, source `c58777f6…` |

The module digests of all nine modules in this table match their receipts in the
tree at this record's base; for N2 and N6 that is the post-delta receipt, not the
earlier one (§5, §8).

## 4. Supporting items

The supporting items do not add a theorem to the chain:

- **N0 — the source pin.** `c/newuidmap/pins.tsv`, `c/newuidmap/source-map.tsv`
  and `tools/newuidmap_source_pin.sh`; the pin is the identity the chain's source
  anchors refer to, and it claims no Lean statement
  ([newuidmap-source-pin.md](planning/newuidmap-source-pin.md) §10).
- **N4 — the grammar admission.** The admitted slice is the `verify_range` and
  `write_mapping` shape: `_Bool` as a type specifier, `CabsEmemberofptr` field
  loads, a hoisted whole-condition call, library calls with string-literal
  arguments, the comma-separated `for` update, and the two-entry layout registry
  (`struct passwd` 48/8, `struct map_range` 24/8). Each admission carries a
  refusal twin, and the units are compared as whole emitted `Program` values and
  checked by `checkProgram`. N4 contributes no newuidmap theorem to the chain; its
  own evidence receipt binds the source-typing module
  (`Sealean/C/Source/Typing.lean`, source `fb54913d…`, 6 jobs, 6 assumption rows)
  ([newuidmap-grammar.md](planning/newuidmap-grammar.md)).
- **N5 — the extern contracts.** The observations and contracts the chain
  consumes: the credential, passwd, target, descriptor, result, subid-backend,
  configuration and log-stream observations; the kernels and their `_satisfies`
  theorems; the effectful call rule and `CallEffect`; the subid wrapper and its
  interval theorem; the identity/target guard; and the failure boundary. Its
  census names 53 declarations — `Sealean.extern_step_effect`, the 49 theorems of
  `Sealean/Newuidmap/Extern.lean`, and the three interface propositions
  `NssHandle.Sound`, `FileBackend.Sound` and `FileBackend.Zero` — all within the
  allowed axiom set ([newuidmap-extern.md](planning/newuidmap-extern.md) §2–§8).
- **N7/N12 — the differential harness.** N7 is the scaffold and N12 the
  end-to-end completion: conversion and formatting rows against the pinned
  helpers, the byte-boundary comparison against `requestBytes`, the tracked trace,
  and the expected-side and subject-side mutation controls. It is a check on a
  supplied tree, not a proof
  ([newuidmap-differential.md](planning/newuidmap-differential.md)).

## 5. Axioms

Every declaration in the chain is kernel-checked and reports only `propext`,
`Classical.choice` and `Quot.sound`; no report names `sorryAx` and no report
names an axiom outside the repository's allowed set. Each item's `run.sh` builds
the module, elaborates the item's `Check.lean`, requires exactly one `#print
axioms` report per listed name, rejects an outside axiom, and fails on `sorryAx`.
The per-item census:

| item | reports | census | footprint classes |
| --- | ---: | --- | --- |
| N1 | 31 | `tests/newuidmap/policy/run.sh` | 9 none; 3 `propext`; 15 `propext`+`Quot.sound`; 4 additionally `Classical.choice` |
| N2 | 25 | `tests/newuidmap/conversion/run.sh` | 10 `propext`; 15 `propext`+`Quot.sound`; none `Classical.choice` |
| N3 | 89 | `tests/newuidmap/alloc/run.sh` | 9 none; 46 `propext`; 20 `propext`+`Quot.sound`; 14 additionally `Classical.choice` |
| N6 | 42 | `tests/newuidmap/serialize/run.sh` | 10 none; 6 `propext`; 8 `propext`+`Quot.sound`; 18 additionally `Classical.choice` |
| N8 | 26 | `tests/newuidmap/file/run.sh` | 2 none; 6 `propext`; 13 `propext`+`Quot.sound`; 5 additionally `Classical.choice` |
| N9 | 20 | `tests/newuidmap/verify/run.sh` | 1 none; 11 `propext`; 8 `propext`+`Quot.sound`; none `Classical.choice` |
| N10 | 27 | `tests/newuidmap/write/run.sh` | 1 none; 6 `propext`; 5 `propext`+`Quot.sound`; 15 additionally `Classical.choice` |
| N11 | 19 | `tests/newuidmap/pilot/run.sh` | 2 none; 2 `propext`; 10 `propext`+`Quot.sound`; 5 additionally `Classical.choice` |
| N13 | 16 | `tests/newuidmap/env/run.sh` | 1 none; 1 `propext`; 7 `propext`+`Quot.sound`; 7 additionally `Classical.choice` |

Read the columns together. N3's 89 names are its theorems and lemmas. N6's 42
reports are its 41 theorems plus the imported `ulongDigits_eq`; the item page
records the import edge. N8's 26 names are 24 theorems and the two interface
propositions `LookupSound` and `LookupCovers`. N13's 16 names are 14 theorems and
the two interface propositions `PwNamesUnique` and `NumField`, and its `run.sh`
also requires `run.sh: guard rows 23 match Check.lean`. N9's page records 20
declarations including the two constructors whose values carry soundness
proofs. N10's page records 27 declarations: 26 theorems and lemmas plus the
definition `writeFullVerified`. N11's page records 19 declarations: five
definitions and fourteen theorems.

The receipts cited are the regenerated ones. N2's post-delta receipt is
`evidence/n2-post/proof-receipt.json` (source `2621bca6…`, 25 assumption rows, 2
jobs) and N6's is `evidence/n6-post/proof-receipt.json` (source `52ea8bbf…`, 42
assumption rows, 18 jobs). The N2 item page's §10 still prints the pre-rename
source digest `6d606cf4…` from `J39`/`evidence-n2`; that paragraph predates the
rename, and **the post-delta receipt, not the page paragraph, is authoritative
for N2's bytes**. The N2 page already uses the renamed `scanSignedNum` and its
census is 25 reports; only the §10 receipt paragraph is stale. N6's page already
names the imported definition and `parseRowBytes`
([newuidmap-conversion.md](planning/newuidmap-conversion.md) §10,
[newuidmap-serialize.md](planning/newuidmap-serialize.md) §5–§8).

## 6. Source gates

Three checks bind the source side of this record. They bind different artefacts:

- **The shadow-utils pin check.** `bash tools/newuidmap_source_pin.sh --check
  --source "$SHADOW_SRC"` ends `67 passed, 0 failed, 2 skipped` and exits 0. It
  binds the 57 manifest rows: every pinned path's sha256, the closure and the
  source map's bounds and literal anchors. The two skips are the generated
  `config.h` and `libsubid/subid.h`; a green pin check does not certify them.
- **The pin contract.** `bash c/newuidmap/pin_contract.sh --source
  "$SHADOW_SRC"` runs fifteen independent assertions and ends `15 passed, 0
  failed`. It recomputes all 57 digests with `sha256sum` from the parsed rows,
  requires the exact header and roles, requires `--manifest` and `--print-map` to
  be byte-identical to the tracked files, checks the 44-row map's bounds and
  anchor containment, drives an unmutated control, checks determinism, and checks
  the generated-file `SKIP` semantics.
- **The JSON parser source gate.** `bash tools/check_parser_source.sh --gate`
  prints

  ```text
  source gate OK (C revision ca08baf444f2ae191521589d4be899881e9fdd440988ac7685944d6a9daa7b37)
    re-elaborated ./Sealean/C/SourceSemantics.lean, ./Sealean/C/Source/Program.lean and the source-body modules
    16 axiom reports within {propext, Classical.choice, Quot.sound}
  ```

  and exits 0. It pins the sha256 of `c/json_parser.c` and
  `c/json_parser.h`, checks every canonical body line, and re-elaborates the
  source-body modules so the C bytes are read again rather than taken from a
  cached build.

The parser gate is this repository's C source gate; it belongs to the JSON
parser slice and is a different artefact from the shadow-utils pin. The
newuidmap theory consumes no SQLite code and pins no SQLite source: the
repository's SQLite identities are the WAL and btree programmes' own
([wal-source-pin.md](planning/wal-source-pin.md),
[btree-source-pin.md](planning/btree-source-pin.md)), outside this theory's
closure. The source identity this record binds is the shadow-utils commit above,
together with the shared C source gate's JSON parser revision.

Sources: [newuidmap-source-pin.md](planning/newuidmap-source-pin.md) §7–§9,
`c/newuidmap/pin_contract.sh` (assertions A0–A13), `README.md` Build section,
[docs/c-json-parser.md](c-json-parser.md) source-pin status,
`tools/check_parser_source.sh`.

## 7. Build and differential results

### Final gate

The final gate was run with Lean 4.35.0 (commit `eb6cafb`) against the base tree
of this record:

| command | observed result |
| --- | --- |
| `~/.elan/bin/lake build` | `Build completed successfully (87 jobs).`, exit 0 |
| `bash tests/checks/axioms.sh` | exit 0; every report names only `propext`, `Classical.choice`, `Quot.sound`, and none names `sorryAx` |
| `bash tools/check_parser_source.sh --gate` | `source gate OK (C revision ca08baf…)`, 16 axiom reports, exit 0 |

`lake build` covers every globbed library module, including every module under
`Sealean/Newuidmap/`. `tests/checks/axioms.sh` re-elaborates
`Sealean/Checks.lean`, which the newuidmap modules do not extend; the item
censuses of §5 are the explicit per-module steps and are not part of `lake build`.

### Conversion differential

`bash tests/newuidmap/conversion/differential.sh --source "$SHADOW_SRC"` ends
`differential: 41 rows compared, 0 mismatches`; `--self-check` prints
`self-check: 5 row(s) differ; the differential is sensitive`, so the comparison
discriminates. The rows compare the pinned `a2i` path against the Lean reference
over `tests/newuidmap/conversion/rows.tsv`, with the pinned helper-header digests
verified against `c/newuidmap/pins.tsv` first.

### The N12 byte-boundary harness

The harness compares the bytes the pinned C slice hands to `write_full` with the
bytes `requestBytes` produces, with expected-side and subject-side controls.

| command | observed tail |
| --- | --- |
| `bash tools/newuidmap_differential.sh --e2e-fixtures` | `7 passed, 0 failed, 0 skipped` |
| `bash tools/newuidmap_differential.sh --e2e --source "$SHADOW_SRC"` | `22 passed, 0 failed, 1 skipped` (the skip is `e2e/trace`) |
| `bash tools/newuidmap_differential.sh --e2e --source "$SHADOW_SRC" --trace tests/newuidmap/differential/trace/live.sh` | `23 passed, 0 failed, 0 skipped` |
| `bash tests/newuidmap/differential/trace/run.sh --check` | `trace/run.sh: matches tests/newuidmap/differential/e2e.trace.tsv`, exit 0 |
| `bash tools/newuidmap_differential.sh --source "$SHADOW_SRC" --rows` | `25 passed, 0 failed, 2 skipped` |
| `bash tools/newuidmap_differential.sh --source "$SHADOW_SRC" --controls` | `3 passed, 0 failed, 0 skipped` |
| `bash tools/newuidmap_differential.sh --source "$SHADOW_SRC"` | `41 passed, 0 failed, 2 skipped` |
| `s1`–`s9` scenario scripts (see §11) | `6/0`, `6/0`, `4/0`, `5/0`, `4/0`, `6/0`, `6/0`, `4/0`, `6/0`, each exit 0 |

The scenarios are `tests/newuidmap/differential/scenarios/s1-fixtures.sh` through
`s9-e2e-controls.sh`. The end-to-end group needs the pinned tree and a C
compiler; the trace check needs Lean; the shell harness never builds or runs Lean.
`--e2e`'s single skip is the trace row it is told not to run. The harness makes
no claim about C correctness, compiler correspondence or machine code, and the
byte comparison stops at the parser and formatter boundary.

Sources: [newuidmap-differential.md](planning/newuidmap-differential.md) §13–§16,
[newuidmap-conversion.md](planning/newuidmap-conversion.md) §9.

## 8. Integration deltas

The chain's modules share one `Sealean.Newuidmap` namespace, and three name
collisions were resolved by renaming or moving a definition. The deltas are
recorded here because they are observable in the modules:

- **`ulongDigits` moved to N3 and is imported by N6.** `ulongDigits` is defined in
  `Sealean/Newuidmap/Alloc.lean:618` with `ulongDigits_eq` at `:624`, and imported
  by `Sealean/Newuidmap/Serialize.lean:12`. Both modules had declared the name, and
  no module could import both. The observed **N6 → N3 import edge** is not in the
  roadmap's `dependsOn` list (N6 depends on N0), so it is recorded here rather
  than inferred from the DAG.
- **N6's byte decoder is `parseRowBytes`.** `Sealean/Newuidmap/Serialize.lean:76`
  declares the byte-level `List UInt8 → Option (CMapRange × List UInt8)` decoder
  under the new name; `Conversion.parseRow` keeps `RowInputs → Option ParsedRow`.
  The public theorem `parseRow_encodeRow` keeps its name and its statement
  changed only by the identifier.
- **N2's scanner is `scanSignedNum`.** `Sealean/Newuidmap/Conversion.lean:131`
  declares the char-level scanner under the new name; N8's `File.scan` keeps
  `scan`. No theorem name, hypothesis or conclusion changed, only the identifier
  inside statement texts.
- **The N2 and N6 receipts were regenerated after the renames.** The receipt
  bytes of §5 (`evidence/n2-post`, `evidence/n6-post`) are the post-delta ones,
  and the tracked module digests equal them. The earlier receipts
  (`evidence-n2/n2-evidence2`, source `6d606cf4…`; `evidence-n6`, source
  `757647e1…`) bind the pre-delta bytes.

**Root cause.** The roadmap's item records name dependency edges but no interface
registry for the shared `Sealean.Newuidmap` vocabulary, so three names were
independently declared in modules that a later consumer must import together.
The renames fix the build; the registry gap is the lesson, not a theorem.

Sources: [newuidmap-write.md](planning/newuidmap-write.md) §8,
[newuidmap-serialize.md](planning/newuidmap-serialize.md) §1 and §8,
`Sealean/Newuidmap/Serialize.lean`, `Sealean/Newuidmap/Conversion.lean`,
`Sealean/Newuidmap/Alloc.lean`.

## 9. Exclusions and limits

The following are outside the claim, in every item of the chain:

- **No C source execution or refinement.** No theorem says `src/newuidmap.c`,
  `lib/idmapping.c`, `lib/subordinateio.c` or `lib/commonio.c` executes as these
  definitions; the differential harness samples the pinned conversion and the
  byte boundary, not the execution.
- **No admitted `Program` execution and no C compilation.** The chain is over
  `Mem`, `Kernel` and `Step`; nothing claims that an admitted `Program` reaches
  the model's state or that the pinned C compiles to it.
- **No compiler, binary or ABI correspondence.** No claim is made about the
  installed `newuidmap` binary or about machine code.
- **No kernel application.** No theorem says a mapping in `/proc/<pid>/uid_map`
  takes effect, or that any syscall succeeds.
- **No NSS plugin.** `NssHandle.Sound` remains a pending interface; no configured
  plugin realizes it, and the only instance in the repository is a test fixture.
- **No numeric-login-name grant/refusal correspondence.** Where a login name is
  itself a decimal numeral the model's store and `have_range` disagree in **both
  directions** at one observed database; no grant-or-refusal agreement with
  `have_range`/`verify_range` is claimed in either direction for that regime.
- **No `commonio` store equality.** `rowsOf db ls` is not claimed equal to the
  store `commonio_open` builds.
- **No live passwd database.** `getpwnam`/`getpwuid`, `nsswitch.conf` and a
  running service are not modelled; the snapshot is an observed input and its
  stability between load and query is admitted.
- **No target-file write and no capability transition.** The bytes are those the
  caller hands to `write_full`; the `-1` partial prefix is outside `Mem`, and the
  `geteuid`/`prctl`/`seteuid`/`capset` transition is not modelled.

Sources: [newuidmap-env.md](planning/newuidmap-env.md) §12–§13,
[newuidmap-extern.md](planning/newuidmap-extern.md) §1,
[newuidmap-pilot.md](planning/newuidmap-pilot.md) §1 and §12,
[newuidmap-serialize.md](planning/newuidmap-serialize.md) §9.

## 10. Trusted contracts and assumptions

**N5's named contracts.** The chain consumes these, and N5 states them rather
than proving them:

- `haveSubUids`, the backend selector, with the file branch `haveSubUids_file`
  and its interval form `haveSubUids_file_covers`; the NSS branch
  `haveSubUids_nss_permits` and `haveSubUids_nss_covers`, the latter under a
  consumer-supplied snapshot tie;
- the wrapper's positive answer `haveSubUids_positive` and the zero rule
  `haveSubUids_zero`;
- the effectful call rule `extern_step_effect` and the declared write frame
  `CallEffect`/`CallEffect.Holds`;
- the interface propositions `NssHandle.Sound` (pending), `FileBackend.Sound` and
  `FileBackend.Zero` (realized by N8);
- the identity/target guard `GuardOk` with `guardOk_iff` and its four rejection
  lemmas, including the `GRANT_AUX_GROUP_SUBIDS` bypass of the passwd gid
  comparison only;
- the failure boundary: failures are result values (`0`/`-1`, `false`, the null
  pointer) the caller branches on, not step outcomes; `write_full`'s partial
  prefix and `close`'s masked `EINTR` are named, not modelled.

**N13's admissions A1–A7.** These are premises, not theorems:

- **A1 — file format, as modelled.** `List Char` denotes the ASCII byte string;
  `l.length < 1024` is the C `strlen(line) < sizeof(rangebuf)` guard; exactly two
  `':'` separators with no empty field, no embedded NUL, and a leading `+`/`-`
  NIS line carries no row. Newline termination of every line is admitted.
- **A2 — `id_t` width.** `maxof(id_t) = 2^32 - 1` on the pinned LP64 profile;
  `unsigned long` is 64-bit, so `convU64Max` bounds the conversion itself.
- **A3 — passwd snapshot and its uniqueness.** One observed `db`; `PwNamesUnique`
  is admitted. Uids are not assumed unique.
- **A4 — numeric-name resolution.** `get_uid`'s base-10 language is frozen by
  `NumField`/`numField`; the tie between its answer and `getpwuid` is admitted.
- **A5 — snapshot-to-resolution relation.** Resolution happens at load and the
  caller's name is checked against the same `db`; stability between load and
  query is admitted, and the two-sided disagreement with `have_range` in the
  numeric-login-name regime is explicitly unclaimed.
- **A6 — observed versus admitted.** The text and the snapshot are observed; the
  split, format, bounds, resolution, store provenance, coherence and the two
  environment theorems are proved; store equality, grant/refusal correspondence,
  source execution, compiler/binary correspondence, kernel application and NSS
  are unclaimed.
- **A7 — arithmetic.** The model is over `Nat`; `idMax + 1 - st` does not wrap
  because `st ≤ idMax`.

Sources: [newuidmap-extern.md](planning/newuidmap-extern.md) §3–§7,
[newuidmap-env.md](planning/newuidmap-env.md) §12.

## 11. Reproduction

`$SHADOW_SRC` is a clean shadow-utils checkout at the pinned commit; the first
three commands create it. Every command runs from the repository root.

```bash
SHADOW_SRC=$(mktemp -d)/shadow
git clone --quiet https://github.com/shadow-maint/shadow "$SHADOW_SRC"
git -C "$SHADOW_SRC" checkout --quiet --detach 038dee1daf6f100f1c5f290d70c0f2aff79c6b37

# pin and pin contract
bash tools/newuidmap_source_pin.sh --check --source "$SHADOW_SRC"
bash c/newuidmap/pin_contract.sh --source "$SHADOW_SRC"

# per-item censuses (Lean only; not part of lake build)
bash tests/newuidmap/policy/run.sh
bash tests/newuidmap/conversion/run.sh
bash tests/newuidmap/alloc/run.sh
bash tests/newuidmap/serialize/run.sh
bash tests/newuidmap/file/run.sh
bash tests/newuidmap/verify/run.sh
bash tests/newuidmap/write/run.sh
bash tests/newuidmap/pilot/run.sh
bash tests/newuidmap/env/run.sh

# conversion differential (pinned tree)
bash tests/newuidmap/conversion/differential.sh --source "$SHADOW_SRC"

# byte-boundary harness (pinned tree and C compiler)
bash tools/newuidmap_differential.sh --e2e-fixtures
bash tools/newuidmap_differential.sh --e2e --source "$SHADOW_SRC"
bash tools/newuidmap_differential.sh --e2e --source "$SHADOW_SRC" \
  --trace tests/newuidmap/differential/trace/live.sh
bash tools/newuidmap_differential.sh --source "$SHADOW_SRC" --rows
bash tools/newuidmap_differential.sh --source "$SHADOW_SRC" --controls
bash tools/newuidmap_differential.sh --source "$SHADOW_SRC"

# trace check (Lean)
bash tests/newuidmap/differential/trace/run.sh --check

# scenarios s1-s9
bash tests/newuidmap/differential/scenarios/s1-fixtures.sh
bash tests/newuidmap/differential/scenarios/s2-rows.sh
bash tests/newuidmap/differential/scenarios/s3-controls.sh
bash tests/newuidmap/differential/scenarios/s4-composite.sh
bash tests/newuidmap/differential/scenarios/s5-docs.sh
bash tests/newuidmap/differential/scenarios/s6-e2e-fixtures.sh
bash tests/newuidmap/differential/scenarios/s7-e2e-rows.sh
bash tests/newuidmap/differential/scenarios/s8-e2e-failures.sh
bash tests/newuidmap/differential/scenarios/s9-e2e-controls.sh

# final gate
~/.elan/bin/lake build
bash tests/checks/axioms.sh
bash tools/check_parser_source.sh --gate
```

Expected tails are the ones §5–§7 record. When the pinned `lake` is not the
default one on `PATH`, the `run.sh` scripts honour the `LAKE` hook, as in
`LAKE="$HOME/.elan/bin/lake" bash tests/newuidmap/pilot/run.sh`.

## 12. Evidence index

The `journals/sealean/…` and `run/sealean-newuidmap/…` paths are relative to the
run's OMP data directory; the N13 journal is given in full. Each receipt row gives
the module source digest it binds, the build's job count and its assumption rows;
the digest of every module in §3 equals its receipt's.

```text
item  journal                                                       receipt
N0    not identified in this index                                  c/newuidmap/pins.tsv (57 rows), c/newuidmap/source-map.tsv (44 rows),
                                                                    tools/newuidmap_source_pin.sh --check
N1    not retained; J38.plan.md, J38.request.md                      journals/sealean/J38.evidence/proof-receipt.json (46f5be3d…, 2 jobs, 31 rows)
N2    journals/sealean/J39.md; post-delta J45.md                     run/sealean-newuidmap/evidence/n2-post/proof-receipt.json (2621bca6…, 2 jobs, 25 rows)
N3    journals/sealean/J40.md                                       run/sealean-newuidmap/evidence/N3/proof-receipt.json (50f83b42…, 17 jobs, 89 rows)
N4    not identified in this index                                  run/sealean-newuidmap/evidence-n4/evidence-n4/proof-receipt.json (fb54913d…, 6 jobs, 6 rows; Source/Typing.lean)
N5    not identified in this index                                  tests/newuidmap/extern/Check.lean + tests/newuidmap/extern/run.sh (53 names)
N6    journals/sealean/J43.md; post-delta J47.md                     run/sealean-newuidmap/evidence/n6-post/proof-receipt.json (52ea8bbf…, 18 jobs, 42 rows)
N7    not identified in this index                                  tools/newuidmap_differential.sh and tests/newuidmap/differential/ (scaffold)
N8    journals/sealean/J50.md                                       journals/sealean/J50.evidence/n8-final2/proof-receipt.json (14443596…, 17 jobs, 26 rows)
N9    journals/sealean/J51.md                                       journals/sealean/J51.evidence/verify-r4/proof-receipt.json (ace0d05d…, 18 jobs, 20 rows)
N10   journals/sealean/J53.md                                       run/sealean-newuidmap/evidence-n10/evidence-n10/proof-receipt.json (166808f1…, 22 jobs, 27 rows)
N11   journals/sealean/J54.md                                       run/sealean-newuidmap/evidence-n11/evidence-n11/proof-receipt.json (0d168884…, 24 jobs, 19 rows)
N12   journals/sealean/J55.md, J56.md                               docs/planning/newuidmap-differential.md §16 and the scenario scripts
N13   /home/gavin/.omp/agent/retro-journal/2026-12-12-~2fhome~2fgavin~2fdev~2f~53cidonia~2fsealean-wi~2fn13-1604.md
                                                                    run/sealean-newuidmap/evidence-n13/final/evidence-n13/proof-receipt.json (c58777f6…, 25 jobs, 16 rows)
```

The N13 journal is a `wi/n13` run journal. The N1 journal entry itself
is not retained; its plan, request, publication record and evidence directory
remain, and the policy page is the item's normative statement. The two older,
superseded receipts are
`run/sealean-newuidmap/evidence-n2/n2-evidence2` (source `6d606cf4…`) and
`run/sealean-newuidmap/evidence-n6` (source `757647e1…`); both bind the
pre-rename bytes and neither is cited as the item's receipt above.
