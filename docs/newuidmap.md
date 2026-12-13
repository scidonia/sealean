# The newuidmap authorization theory and its C refinement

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

The model chain is not, by itself, an execution of the pinned C: no compilation
of it to these definitions, no compiler/binary/ABI correspondence and no kernel
application is claimed. §13–§19 state the refinement at its trusted-transcription
boundary, with its theorem, axioms, gate, trusted contracts and exclusions. The
model item page stays normative: [newuidmap-pilot.md](planning/newuidmap-pilot.md)
§1's "A Lean composition, not an executed program" remains its boundary.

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

The following are outside the model chain's claim; §18 lists the refinement's.

- **No native C execution and no compiler correspondence.** No theorem says the
  pinned units execute natively as these definitions; §13 relates a trusted
  transcription to them, and §17 samples the conversion and the bytes, not the
  transcription.
- **No `Program`-state equality and no C compilation.** The chain is over `Mem`,
  `Kernel` and `Step`; §15 executes the typed IR, but no theorem equates a
  `Program`'s states with the model's, and nothing claims the C compiles to it.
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

## 13. The refinement claim

The refinement is delivered at the trusted-transcription boundary: the
kernel-checked statements below relate the Lean transcriptions of the admitted
control flow to the theory for every admitted input, and the agreement between a
transcription and its admitted typed IR body is the stated premise (P4/P12), not
a theorem. The source-level reading — the pinned source executed under SeaLean's
C semantics yielding these observables — is reached only through that premise.

The C-to-model refinement programme is the R0–R8 DAG of
[ROADMAP.newuidmap-refinement.md](planning/ROADMAP.newuidmap-refinement.md); its
scope decision is the "newuidmap refinement programme" section of
[ROADMAP.md](planning/ROADMAP.md). It extends the model chain recorded above to
the pinned shadow-utils control flow, stated over independent Lean
transcriptions of the admitted typed bodies.

The claim is about three observables of the executed path at the model's
`write_full` `Step`, for every admitted input:

- **The accepted row list.** The path accepts exactly `RowsToC rs` for the
  `parseRows` image `rs` that the model accepts, in the same order and with the
  same three fields per row.
- **The serialized bytes.** The bytes the path hands to `write_full` are exactly
  `requestBytes rs`, including the row text, the separators and the terminating
  newline.
- **The accept/reject decision.** A rejected input issues no write request: the
  flow is `.noRequest` and the model is `.rejected`. A reachable allocation
  failure is the flow's `.allocFailure` and the model's `.allocFailure`, again
  with no request. Only an accepted input reaches the `write_full` `Step`, and
  it carries the verified buffer and count.

The subject is three modules, each an independent Lean transcription of the
pinned control flow at the admitted vocabulary, each compared with the theory:

- `Sealean/Newuidmap/Refinement.lean` (R5), the per-unit refinements, source
  digest `33d97db0814fdc02aa7953b18749260957f5d66689916eac58587715f07e448c`,
  23 census names.
- `Sealean/Newuidmap/RefinementPilot.lean` (R6), the flow, source
  `0a297c5bf35adcc849afed343ff0695cbd6c244c46cb65445aabef4a4d54bc57`,
  23 reports.
- `Sealean/Newuidmap/RefinementEnv.lean` (R7), the environment layer, source
  `8bcceda0dd2d75024ec9af65f48bc7c9ffa2696df718550e4297684b535dbb5c`,
  17 reports.

The comparison is uniform only in form: R5's and R6's statements quantify over
their admitted inputs; R7's parse, load and resolution equalities are
unconditional, and its owner-matching and covering statements are conditional on
the non-numeric premises (§14.3).

The import edges are `RefinementPilot` → `Refinement` and `RefinementEnv` →
`Refinement`: the three modules share one transcribed vocabulary, and every
statement is stated against the model's own definitions, not against a second
specification.

The bridge premise is one sentence, and it is not proved here: the transcription
is trusted to be the admitted typed body. The gates freeze structure — construct
counts, parameter and variadic shape, direct-call and referenced-global
multisets, indirect-call count, dump anchors — not semantics
([units](planning/newuidmap-refinement-units.md) §1,
[pilot](planning/newuidmap-refinement-pilot.md) §10,
[environment](planning/newuidmap-refinement-env.md) §6). The composition is
therefore "transcription-refines-theory" plus "transcription-is-the-body", and
this record states only the first as proved.

The admitted input space is: any `s : List Char`; `lo ≤ hi ≤ convU64Max`; an
`argv` at the read shape (`0 ≤ ranges`, `is.length = ranges.toNat`,
`ranges * 3 = argc`); the `parseRows` image; any `Verifier`, or for the grant
form any `SnapshotCoherent` snapshot with an owning name; a live `Mem` with
`Mem.nextFresh m = true`; a finite `List WriteStep`; and any descriptor,
environment, destination and continuation. No fixture is a hypothesis.

Section 12 indexes the model chain's receipts; the refinement's are in §14.4 and
§19.

## 14. The refinement theorems

Every statement in this section is about the Lean transcription; none equates a
transcription with, or states a property of, the typed IR body.

### 14.1 The per-unit refinements (R5)

All statements are in `Sealean/Newuidmap/Refinement.lean`.

| Group | Statements |
| --- | --- |
| Conversion | `a2i_refines` :272, `a2iRef_refines` :304, `getMapRanges_refines` :366, `getMapRanges_none_iff` :374, `getMapRanges_argc_reject` :389, `getMapRanges_negative` :398, `getMapRanges_allocFailure` :405 |
| Authorization | `verifyRange_refines` :428, `verifyRange_refines_authorized` :442, `verifyRanges_refines` :451, `verifyRanges_rejected` :478 |
| Serialization | `cPrintU_refines` :574, `encode_refines` :588, `loopEncode_refines` :599, `writeMapping_refines` :610, `loopEncode_some_lt` :656, `loopEncode_overflow` :667, `cBufsize_eq_bufSize` :709, `bufsize_allocFailure` :714 |
| Write request | `writeFull_refines` :771, `cWriteFull_full` :779, `writeFull_kernel_post` :786, `writeFull_pilot_compatible` :801 |

`a2i_refines` and `a2iRef_refines` compare the pinned conversion's intercept,
error values and accepted language with `parseRef`; the `getMapRanges_*` rows
compare `get_map_ranges` with `parseRows`, including the wrong-`argc`, negative
and allocation refusals. `verifyRange_refines` and `verifyRanges_refines`
compare `verify_range`/`verify_ranges` with `verifyRange`/`verifyRows` at the
same branch order, and `verifyRanges_rejected` states the rejection composes to
`newuidmapWrite`'s `.rejected`. `cPrintU_refines`, `encode_refines`,
`loopEncode_refines` and `writeMapping_refines` compare the `%lu` loop, the row
text, the `seprintf` loop and the buffer bound with `digitBytes`, `encode`,
`loopEncode` and `requestBytes`; `loopEncode_some_lt` and `loopEncode_overflow`
name the successful bound and the overflowing row. `writeFull_refines`,
`cWriteFull_full`, `writeFull_kernel_post` and `writeFull_pilot_compatible`
compare the C `write_full` loop with its post and with the `writeRequest_step`
handoff. The full statements are on
[newuidmap-refinement-units.md](planning/newuidmap-refinement-units.md) §3–§6.

The `a2i` row is the macro's expansion at the call site, and its rendering row
is the `-!!status` return. P1's base-0 gap is explicit: R3's `strtoumax`
contract is base-10 only, while the pinned call sites pass base `0`, so the
base-0 scan is transcribed and R3's contract is not claimed for it.

### 14.2 The pilot flow (R6)

The all-input headline flow equation is the first conjunct of
`cPilotFlow_delivered` (`Sealean/Newuidmap/RefinementPilot.lean:316`):

```lean
cPilotFlow (pilotVerifier snap rows owner hcoh howner) ranges argc is true m steps =
    .delivered (RowsToC rs) (requestBytes rs) ∧
  -- the remaining conjuncts are `pilot_compose`'s conclusion at this bundle
  verifyInputs (pilotVerifier snap rows owner hcoh howner) is = some rs ∧
  ∃ buf m', …
```

The `…` elisions are the page's: they stand for the delivery conjuncts and
their argument lists. The remaining conjuncts are exactly `pilot_compose`'s
conclusion at the same bundle (`Sealean/Newuidmap/Pilot.lean:224`), after
`pilotVerifier_fields` rewrites the bundle's `rows` and `snap`; the snippet is
not the full signature, whose hypotheses are:

- **The store and the caller** — `SnapshotCoherent rows snap` and
  `owner ∈ snap.names`, the verifier bundle's arguments.
- **The parse image** — `parseRows is = some rs`, binding the committed list to
  the parser.
- **The per-row grant** — the file authority at every parsed row.
- **The argv shape** — `0 ≤ ranges`, `is.length = ranges.toNat` and
  `ranges * 3 = argc`, R5's read shape at the shifted argument.
- **The heap** — `Mem.nextFresh m = true`, both the buffer allocation's success
  and the model's own precondition.
- **The write step** — `cWriteFull (requestBytes rs).length steps =
  (0, (requestBytes rs).length)`, not removable because the flow branches on
  the C result.

The failure and boundary statements are:

| Statement | Line | Outcome |
| --- | --- | --- |
| `cPilotFlow_parseReject` | :363 | parse refusal, no request |
| `cPilotFlow_verifyReject` | :376 | verifier refusal, no request |
| `cPilotFlow_scanReject` | :390 | scan refusal, no request |
| `cPilotFlow_mapAllocReject` | :424 | row-array allocation refusal, no model counterpart |
| `cPilotFlow_allocFailure` | :429 | reachable allocation failure |
| `cPilotFlow_writeFailure` | :458 | `write_full` `-1`, no delivery |
| `cPilotFlow_delivered_of_verify` | :263 | delivery from an accepted verification |

The three witnesses each instantiate the flow at the entry arguments:
`pilotFlow_write_witness` (:504) is a granted two-row delivery with the single
full-write step; `pilotFlow_selfmap_request` (:543) is the self-map that
`Authorized` admits through the policy's second branch while the file scan
refuses the interval, so the C check and the flow must still agree;
`pilotFlow_reject_gapped` (:588) is a gapped rejection argued at the store with
rows at both requested endpoints. Each adds a flow-level argument over N11's
model-level witness.

### 14.3 The environment layer (R7)

All statements are in `Sealean/Newuidmap/RefinementEnv.lean`. Five equalities
hold unconditionally, for every input: `cSplitColon_eq` (:95) with
`splitColon`, `cParseLine_eq` (:607) with `parseLine`, `cLoadRows_eq` (:638)
with `loadRows`, `cGetUid_eq` (:224) with `numField`, and `cResolveName_eq`
(:432) with `resolveName`.

Six statements refine the owner matching and the covering decision under four
premises — `PwNamesUnique db`, `NonNumericNames db`, `NonNumericOwners db ls`
and `owner ∈ (snapOf db u).names`: `cFindRange_corresponds` (:645),
`cScan_eq` (:717), `cHaveRange_eq` (:766), `cHaveRange_covers` (:783),
`cHaveRange_iff_covers` (:791) and `cEnv_authorized` (:804). The elided
`have_range` open/close branch and `find_range` filename guard are stated
conditions of that world, not checked model steps.

The numeric-login-name regime is excluded by proof, not by caveat.
`numericName_cGrants_modelDenies` (:943) and
`numericName_cRefuses_modelGrants` (:972) are the two one-direction
counterexamples; `numericName_two_sided` (:1014) bundles them, and
`numericName_no_uniform_correspondence` (:1026) proves that no uniform
C↔model covering correspondence exists over the admitted space. The non-numeric
hypotheses are therefore not removable, and the exclusion is narrowed to the
non-numeric regime rather than closed.

### 14.4 Axioms and receipts

| Module | Census | Evidence | Axiom report |
| --- | ---: | --- | --- |
| `Refinement.lean` | 23 | `bash tests/newuidmap/refinement/units/run.sh --group all`; source `33d97db0…`; no external receipt — the gate capture is the receipt | `propext`, `Classical.choice`, `Quot.sound`, or none; no `sorryAx` |
| `RefinementPilot.lean` | 23 | `run/sealean-newuidmap/evidence-r6/proof-receipt.json`: source `0a297c5b…`, trace `3bfc54bc…`, 26 jobs, fresh/completed, toolchain `leanprover/lean4:v4.35.0` | same |
| `RefinementEnv.lean` | 17 | `run/sealean-newuidmap/evidence-r7/proof-receipt.json`: source `8bcceda0…`, trace `a6e31f79…`, 27 jobs, fresh/completed | same |

Both receipts carry `base-pins.json`'s
`{"allowance":["propext","Classical.choice","Quot.sound"],"carriers":[]}`, and
each report is exactly one `#print axioms` per census name. The R5 census is the
gate's own capture because no `omp-proof` executable existed on the recording
host; its source digest is
`33d97db0814fdc02aa7953b18749260957f5d66689916eac58587715f07e448c`, and
`tests/checks/axioms.sh` re-elaborates `Sealean/Checks.lean`, which these
modules do not extend, so it is the repository-wide gate and not their census.

## 15. The admission gate

The gate is `tests/newuidmap/refinement/admission/run.sh`. Four invocations were
observed from the repository root. The blocks and their prose counts below are
the page's recording in
[newuidmap-refinement-admission.md](planning/newuidmap-refinement-admission.md)
§14.10: the `--witness` invocation printed 53 witness rows, 36 statement rows,
18 `init <unit>` rows and `55 passed`. A fresh run of the same invocations, made
for this record on the recording host, printed 5 passed for the scope driver and
9 for the link driver in the closure group, 5 for the registry group, 5 for the
negative group, 55 for the witness group, 25 for the import group with
`PASS import-deterministic`, and 2 for the docs group. The same run gave the
units gate `21 passed`, the pilot gate `22 passed`, and the environment gate
`24 passed` with `PASS docs-guards (26)`; the admission, units, pilot and
environment gate scripts all exited 0.

```sh
bash tests/newuidmap/refinement/admission/run.sh \
  --closure --registry --negative --source "$HOME/shadow-src"
```

```text
PASS axioms
PASS scope-units
PASS scope-off-profile
PASS scope-required
PASS no-missing
PASS closure-distinct
5 passed, 0 failed
PASS closure
PASS closure-distinct
PASS closure-target
PASS link-missing
PASS link-duplicate
PASS link-signature
PASS link-entry
PASS link-extern
PASS link-static
9 passed, 0 failed
PASS mode closure
PASS registry-coverage
PASS registry-arity
PASS registry-arity-exceptions: getpwnam_r declared 5 = arity.min 4 + 1 (drops struct passwd *), getpwuid_r declared 5 = arity.min 4 + 1 (drops struct passwd *)
PASS registry-tsv
PASS registry-legacy
5 passed, 0 failed
PASS mode registry
REJECT drop-unit: scope unit newuidmap is not a closure.tsv tu row
PASS negative-drop-unit
REJECT add-unit: closure.tsv unit synthetic-unit has no scope row
PASS negative-add-unit
REJECT flip-kind: scope unit newuidmap is not a closure.tsv tu row
PASS negative-flip-kind
REJECT drop-target: targetUnits names aprintf, which target.tsv does not admit
PASS negative-drop-target
REJECT drop-scope: scope nss-atomics has 0 rows, expected exactly one
PASS negative-drop-scope
5 passed, 0 failed
PASS mode negative
```

The `--witness` invocation (with `--dumps "$HOME/r0-build2/admission"`,
`--source "$HOME/shadow-src"` and `--build "$HOME/r0-build2"`) prints
`PASS axioms`, then 53 `PASS witness <row>` rows and the expression driver's own
`53 passed, 0 failed`; then the 36 statement rows, `PASS init program`, the 18
`PASS init <unit>: globals=<n> strings=<m>` rows, ending with
`55 passed, 0 failed`; then `PASS mode witness`.

The third invocation types and initialises the imported units twice:

```sh
bash tests/newuidmap/refinement/admission/run.sh \
  --import --dumps "$HOME/r0-build2/admission" \
  --source "$HOME/shadow-src" --build "$HOME/r0-build2"
```

```text
PASS axioms
PASS type newuidmap: functions=6 globals=1 expressions=245 statements=99
PASS type get_pid: functions=11 globals=0 expressions=582 statements=156
PASS type getdef: functions=21 globals=4 expressions=1256 statements=340
PASS type idmapping: functions=15 globals=0 expressions=813 statements=288
PASS type fprintf: functions=2 globals=0 expressions=44 statements=21
PASS type myname: functions=1 globals=0 expressions=28 statements=14
PASS type pwmem: functions=7 globals=0 expressions=168 statements=81
PASS type shadowlog: functions=4 globals=2 expressions=23 statements=12
PASS type seprintf: functions=4 globals=0 expressions=70 statements=36
PASS type stprintf: functions=2 globals=0 expressions=34 statements=19
PASS type subordinateio: functions=61 globals=3 expressions=2300 statements=821
PASS type write_full: functions=1 globals=0 expressions=27 statements=15
PASS type xgetpwnam: functions=5 globals=0 expressions=148 statements=77
PASS type xgetpwuid: functions=5 globals=0 expressions=148 statements=77
PASS type commonio: functions=49 globals=2 expressions=2483 statements=958
PASS type open: functions=2 globals=0 expressions=17 statements=5
PASS type nss: functions=13 globals=0 expressions=372 statements=194
PASS type aprintf: functions=5 globals=0 expressions=76 statements=43
PASS refuse-pointer-depth-3
PASS refuse-false-static-assert
PASS refuse-unknown-identifier
PASS refuse-opaque-member
PASS refuse-union
PASS refuse-asm
25 passed, 0 failed
PASS import-deterministic
PASS mode import
```

The fourth invocation checks the admission page's §14.10:

```sh
bash tests/newuidmap/refinement/admission/run.sh --docs
```

```text
PASS axioms
PASS docs-page
PASS docs-tokens
2 passed, 0 failed
PASS mode docs
```

The gate prints no combined total: each driver prints its own `N passed, M
failed`, and each selected mode adds one `PASS mode <m>` or `FAIL mode <m>`
line.

The admitted closure is the 18 units of `c/newuidmap/admission/closure.tsv` in
the table's order: `newuidmap`, `get_pid`, `getdef`, `idmapping`, `fprintf`,
`myname`, `pwmem`, `shadowlog`, `seprintf`, `stprintf`, `subordinateio`,
`write_full`, `xgetpwnam`, `xgetpwuid`, `commonio`, `open`, `nss`, `aprintf`.
`nss` is admitted through `tests/newuidmap/refinement/admission/shim-nss.sh`,
which generates `atomic-scope.h` around the committed `atomic-shim.h`, and it is
the only unit that needs that rewrite. The typed surface over the recorded dumps
is 21 expression, 16 statement and 12 type-specifier constructors. The eight
system records are `passwd`, `stat`, `timespec`, `utimbuf`, `option`,
`open_how`, `__user_cap_header_struct` and `__user_cap_data_struct`; `struct
stat`'s `st_atim`, `st_mtim` and `st_ctim` each nest `record timespec 16 8`, and
the `commonio` unit reaches `sb.st_atim.tv_sec` through two member accesses.

Registration covers the 85 frozen signatures bound by `libSig`, which is at
`Sealean/C/Source/Typing.lean:473` and resolves every spelling with the C
prototype's parameter kinds, declared count and variadic flag. `memcpy` keeps
its direct legacy case in `libSig`, definitionally equal to the registry row, so
the frozen `externCallExec "memcpy"` reduction is preserved. The four recorded
argument-shape rows are `open`, the two passwd lookups, `sscanf` and `syscall`;
`adaptArgs` supplies the six laws `adaptArgs_open_short`, `adaptArgs_open_full`,
`adaptArgs_getpwuid_r`, `adaptArgs_getpwnam_r`, `adaptArgs_memcpy` and
`adaptArgs_sscanf`. The contract-aware dispatch is `externCallExecC` and
`externCallExecO` in `Sealean/C/Source/ExternStep.lean`, and the whole-program
executor repeats it in its own `externStep`, reading and writing the
`errnoPointer` cell around the call.

The kernel checks are a 26-name axiom census
(`tests/newuidmap/refinement/admission/AxiomCheck.lean`), the gate's own `PASS
axioms` row, and the 19-report `ExternStepCheck.lean` elaboration that runs
before the census; every report names only `propext`, `Classical.choice` and
`Quot.sound`, or no axiom, and `sorryAx` is rejected wherever it appears.

The scope record is 18 `unit` rows, 15 `off-profile` rows and 10 `scope` rows,
nine of which the gate requires exactly once: `nss-atomics`, `foreign-indirect`,
`numeric-name`, `system-records`, `open`, `sscanf`, `syscall`, `passwd-lookups`
and `__builtin_c23_va_start`; the tenth, `variadic-body`, records that extra
variadic arguments bind in `Frame.variadic` and that the typed IR has no
`va_start` or `va_arg` node. The `nss` atomic scope rewrites `atomic_load`,
`atomic_store`, `atomic_flag_test_and_set`, `atomic_flag` and `atomic_bool` in
the generated shim headers; the `foreign-indirect` row records that a foreign
call through an indirect target faults with `invalidPointer`. The gate also
observes `PASS no-missing`, `PASS closure-distinct`, the 18 `PASS type <unit>`
rows and `PASS import-deterministic`; the 18 `init <unit>` rows assert each
unit's global and deduplicated-string counts after link-time initialization.

The scope record also honours the R0 decisions. `PredefinedExpr` is a
compile-time string constant emitted as a `CabsEstring`; `RecoveryExpr` is
refused by the importer with `unsupportedNode`; `typeof` is resolved by the
source typing (R2); and the `nss` atomic scope is the shim rewrite above. The
character-literal delta renders a `CharacterLiteral` in the hand parser's
canonical form, admits `'+'` and treats `'\0'` as NUL, and adds the `chars`
function to the equivalence corpus — the only cross-item delta.

The limits are the study's: the executor runs the typed IR and link-time
initialization, not native code, and no compiler, binary, ABI, linker or
machine-code correspondence and no kernel application is claimed. The
end-to-end `main` is R6's pilot flow and the numeric-name regime is R7's
environment layer under the roadmap's split, as
[units](planning/newuidmap-refinement-units.md) §7 records, despite the
admission page's §14.11 wording.

## 16. Trusted contracts and assumptions

Section 10 remains the model chain's trusted list (N5's named contracts and
N13's A1–A7); this section adds only what the refinement itself assumes and does
not supersede it.

**T1 — the libc and syscall contract layer (R3).** Six modules (`ExternWorld`,
`ExternFd`, `ExternString`, `ExternProcess`, `ExternInventory`, `ExternBridge`)
carry 85 symbols with contracts and effects. `Contract.Realized`
(`Sealean/Semantics/ExternWorld.lean:604`) is assumed for returning contracts
and never proved. The role counts are fd/file 27, string/format 23, process 14,
passwd/group 6, alloc 5, dl 4, compiler-builtin 2, errno 1, syslog 1, assert 1
and other 1, summing to 85; every family law is a projection of its contract's
post relation, and no library implementation is proved.

**T2 — the trusted front end.** Clang 21.1.8 is the trusted parser and R1's
mapping is trusted. The importer's refusals (`RecoveryExpr`, `AtomicExpr`, the
default rule, `unresolvedType`, `malformedDump`) and the R1→R2 interface are
the importer page's; this record cites them rather than restating them.

**T3 — the structured-transcription boundary (P4/P12).** The Lean
transcriptions are checked only structurally: construct counts,
parameter/variadic shape, direct-call and referenced-global multisets,
indirect-call count, and the dump anchor. No theorem equates a transcription
with the typed IR. `tests/newuidmap/refinement/env/absences.tsv` records the
four inline definitions (`getpw_uid_or_nam` and `get_uid`, each in `xgetpwnam`
and `xgetpwuid`) as stated, not checked.

**T4 — R5's P1–P11** (`newuidmap-refinement-units.md` §7): the base-0 call
sites against R3's base-10 `strtoumax`; the `"%lu %lu %lu\n"` descriptor; LP64
widths and `struct map_range`; the 18-unit closure and recorded dumps; R4's
scope limits; `have_sub_uids` = `haveSubUids`; the verifier's `pw_name`/`pw_uid`
context; `EINTR` outside `writePost`; `%lu` = `digitBytes`; zero-size
`calloc_T` as a unique non-null pointer; and allocator failure as
`Mem.nextFresh m = false`.

**T5 — R6's P12–P18** (`newuidmap-refinement-pilot.md` §9): the flow
transcriptions; `getpwuid` answering the queried uid; the identity guard (gid
tests, `st_uid`, `GRANT_AUX_GROUP_SUBIDS`); `fd` as `samedev_openat`'s
successful `uid_map` descriptor; the initialised heap's fresh next identity;
the first `calloc_T(ranges)` succeeding; and `write_full`'s `EINTR` retry,
partial prefix and target-file bytes outside `Mem`.

**T6 — R7's premises** (`newuidmap-refinement-env.md` §6): `PwNamesUnique db`,
`NonNumericNames db`, `NonNumericOwners db ls` and
`owner ∈ (snapOf db u).names`; N13's A1–A7 (byte encoding, `id_t` width,
snapshot uniqueness, the numeric-field language and `getpwuid` tie, load/query
stability, observed versus admitted, `Nat` arithmetic); and the elided
`have_range` open/close branch and `find_range` filename guard.

**T7 — one host's and one toolchain's observations.** LP64 widths, the nine
record layouts and bit positions, gcc 15.3.0, Clang 21.1.8, binutils 2.46,
glibc 2.42-103, libxcrypt 4.5.2, the `config.h` digest, and the recorded dumps
are observations, not theorems.

**T8 — the environment boundaries.** The filesystem world table, an immutable
passwd/group snapshot, the file subid backend only, the credentials world, a
single thread and one stable errno cell are the environment's; NSS resolution
and the loaded plugin lie outside the refinement.

## 17. The differential corpus as fixtures

The differential corpus is regression fixtures, not the refinement's evidence;
the corpus demoted here is the 41-row conversion differential, the 25-row,
23-row and e2e groups, and the three control rows. The 41-row conversion
differential compares the pinned `a2i` path with the Lean reference and ends
`41 rows compared, 0 mismatches`, the tail §7 records; the 25-row, 23-row and
e2e groups sample the row list and the byte boundary at `requestBytes`; the
three control rows check that the comparison discriminates; the conversion
self-check's five differing rows show the comparison is sensitive. §14's
quantification over the admitted space is the evidence, and this section
governs §7's harnesses' reading.

| Corpus | Rows observed | What it samples |
| --- | ---: | --- |
| conversion differential | 41 rows compared, 0 mismatches | the pinned `a2i` path against the Lean reference |
| row harness | 25 passed, 0 failed, 2 skipped | row parsing and the accepted list |
| e2e fixtures / live / trace | 7 / 22 / 23 | the byte boundary's `requestBytes` |
| controls | 3 passed, 0 failed, 0 skipped | expected-side and subject-side discrimination |
| conversion self-check | 5 rows differ | sensitivity of the differential |

These are regression fixtures. They are not the refinement's evidence; §14's
quantification over the admitted space is.

## 18. Exclusions and limits of the refinement

**E1 — no compiler, binary, ABI, linker or machine-code correspondence.** No
translation of the Lean definitions to an installed artifact is claimed.

**E2 — no kernel application.** No mapping takes effect, and no syscall is
claimed to succeed.

**E3 — no NSS plugin semantics.** `NssHandle.Sound` stays a pending interface.

**E4 — no `commonio` store equality.** `rowsOf db ls` is not the store
`commonio_open` builds.

**E5 — no numeric-login-name correspondence in the numeric regime.** The
general claim is narrowed to the non-numeric regime by the proved two-sided
counterexample of §14.3; it is not closed for all names.

**E6 — no target-file bytes, partial prefix or `EINTR` retry model.** The
boundary's `-1` is the observable.

**E7 — no capability transition, no `samedev_openat` semantics and no `open`
success.** The descriptor is an input.

**E8 — no `Program`-state equality and no typed-IR↔transcription equality.**
The executor runs the typed IR, and the transcription is trusted (§13, §16 T3).

**E9 — no claim over an arbitrary delegation file.** The grant form quantifies
over coherent snapshots, not `commonio_open`'s output.

**E10 — the admission's own limits.** The 15 off-profile units, the `nss`
atomic shim (`atomic_load`/`atomic_store`/`atomic_flag_test_and_set` as byte
accesses; `atomic_flag`/`atomic_bool` as `unsigned char`), a foreign indirect
call faulting with `invalidPointer`, and the typed IR's lack of `va_start`/
`va_arg` (extra variadic arguments bind in `Frame.variadic`) remain as admitted.

**E11 — no portability claim.** Widths, offsets, tool versions and digests are
one host's and one toolchain's observations.

**E12 — the differential corpus is regression fixtures.** It is not the
evidence; §17 states the distinction.

## 19. Reproduction of the refinement

The gate commands are the ones the item pages record. `$HOME/shadow-src` and
`$HOME/r0-build2` are the roots the gates were recorded with. Section 11's
clone creates the pinned commit at any path; the dumps and configured build are
created by
[newuidmap-refinement-admission.md](planning/newuidmap-refinement-admission.md)
§12 with `--build "$HOME/r0-build2" --out "$HOME/r0-build2/admission"`.

```bash
# $HOME/shadow-src and $HOME/r0-build2 are the roots the gates were recorded
# with. Section 11's clone creates the pinned commit at any path; the dumps and
# configured build are created by
# planning/newuidmap-refinement-admission.md section 12 with
# --build "$HOME/r0-build2" --out "$HOME/r0-build2/admission".
bash tests/newuidmap/refinement/admission/run.sh \
  --closure --registry --negative --source "$HOME/shadow-src"
bash tests/newuidmap/refinement/admission/run.sh \
  --witness --dumps "$HOME/r0-build2/admission" \
  --source "$HOME/shadow-src" --build "$HOME/r0-build2"
bash tests/newuidmap/refinement/admission/run.sh \
  --import --dumps "$HOME/r0-build2/admission" \
  --source "$HOME/shadow-src" --build "$HOME/r0-build2"
bash tests/newuidmap/refinement/admission/run.sh --docs
bash tests/newuidmap/refinement/units/run.sh --group all --transcript --docs \
  --dumps "$HOME/r0-build2/admission" --source "$HOME/shadow-src" \
  --build "$HOME/r0-build2"
bash tests/newuidmap/refinement/pilot/run.sh --transcript --docs \
  --dumps "$HOME/r0-build2/admission" --source "$HOME/shadow-src" \
  --build "$HOME/r0-build2"
bash tests/newuidmap/refinement/env/run.sh --transcript --docs \
  --dumps "$HOME/r0-build2/admission" --source "$HOME/shadow-src" \
  --build "$HOME/r0-build2"
```

The expected rows are the item pages': the admission gate's four mode groups in
§15 above and admission §14.10; the units gate's transcript and census in
`newuidmap-refinement-units.md` §11; the pilot gate's rows in
`newuidmap-refinement-pilot.md` §13; and the environment gate's rows in
`newuidmap-refinement-env.md` §7–§9. A fresh run of the block above, made
for this record on the recording host, is the run whose counts §15 cites:
`21 passed` and `PASS mode all` for units, `22 passed` and `PASS mode pilot`,
and `24 passed` with `PASS docs-guards (26)` and `PASS mode env`.

The receipt recipe is the corrected one: a plain build records no `trace:`
compile action, so the module's oleans and IR are removed and the build is run
with `--verbose`; the absolute module path is required for `omp-proof receipt`.
The module placeholder is replaced by `Refinement`, `RefinementPilot` or
`RefinementEnv`, and the item placeholder by `units`, `pilot` or `env`.

```bash
rm -f .lake/build/lib/lean/Sealean/Newuidmap/<Module>.olean \
      .lake/build/lib/lean/Sealean/Newuidmap/<Module>.trace \
      .lake/build/ir/Sealean/Newuidmap/<Module>.c
mkdir -p "$HOME/r8-evidence"
lake build --verbose Sealean.Newuidmap.<Module> > "$HOME/r8-evidence/build.log" 2>&1
cp .lake/build/lib/lean/Sealean/Newuidmap/<Module>.trace \
  "$HOME/r8-evidence/module.olean.trace"
lake env lean tests/newuidmap/refinement/<item>/Check.lean \
  > "$HOME/r8-evidence/assumptions.txt"
cp "$HOME/r8-evidence/assumptions.txt" "$HOME/r8-evidence/axioms.txt"
printf '%s\n' '{"allowance":["propext","Classical.choice","Quot.sound"],"carriers":[]}' \
  > "$HOME/r8-evidence/base-pins.json"
$HOME/omp-proof receipt "$PWD/Sealean/Newuidmap/<Module>.lean" "$HOME/r8-evidence"
$HOME/omp-proof axioms "$HOME/r8-evidence"
```

When the wrapper is absent, the gate capture is the receipt, as it is for R5;
§14.4 records which module has an external receipt and which does not.
