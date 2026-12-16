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
indexes them. A second programme, the S0–S7 C-semantics bridge
([ROADMAP.newuidmap-semantics.md](planning/ROADMAP.newuidmap-semantics.md)),
states the same refinement over the toolkit's C operational semantics; §13–§19
carry both boundaries.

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
application is claimed. §13–§19 state two layers: the transcription refinement,
whose theorem, axioms, gate, trusted contracts and exclusions stand at the
trusted-transcription boundary (T3, §16), and the C-semantics bridge programme
(S0–S7) of
[ROADMAP.newuidmap-semantics.md](planning/ROADMAP.newuidmap-semantics.md), which
narrows T3 at named boundaries under enumerated interface and heap premises.
Whole-body execution of a closure function and a single raw execution of `main`
remain measured and open; §18.1 names that residue. The model item page stays
normative: [newuidmap-pilot.md](planning/newuidmap-pilot.md)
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

The C-semantics bridge modules keep their own censuses (§14.5): one `#print
axioms` report per listed name, in the repository's allowed set. Those are
separate checks and are not part of these item gates.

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

The gate was run once more on this revision's tree, after the bridge programme
landed. This revision changes four documentation files only, so the Lean tree is
the collector's and the observed rows bound the same modules the bridge
statements name:

| command | observed result |
| --- | --- |
| `lake build` with the pinned Lean 4.35.0 | `Build completed successfully (122 jobs).`, exit 0 |
| `bash tests/checks/axioms.sh` | exit 0; every report names only `propext`, `Classical.choice`, `Quot.sound`, and none names `sorryAx` |
| `bash tools/check_parser_source.sh --gate` | `source gate OK (C revision ca08baf…)`, 16 axiom reports, exit 0 |

The focused checks were run with the same revision: the S0 bridge census
exits 0 with its five `PASS census-b` rows, the semantics-coverage gate exits 0
with `PASS census residuals=1`, its six ladder rows and its two mutation
controls, and the paragraph checks of the coverage, authorization, write,
environment and pilot pages exit 0 with their declared row counts. The item
harnesses beyond those modes are not re-run by this revision; their observed
rows are their pages'.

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
  transcription to them and §14.5 states the per-boundary C-semantics bridges at
  their own observables, none of which executes the pinned units natively; §17
  samples the conversion and the bytes, not the transcription.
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

The bridge programme's interface premises are a separate list — §16's T9–T14 —
and none of them replaces a contract above.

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

The transcription refinement stands at its trusted-transcription boundary: the
kernel-checked statements below relate the Lean transcriptions of the admitted
control flow to the theory for every admitted input, and the agreement between a
transcription and its admitted typed IR body is the stated premise (P4/P12), not
a theorem. The source-level reading — the pinned source executed under SeaLean's
C semantics yielding these observables — is reached only through that premise.

The C-semantics bridge programme — the S0–S7 DAG of
[ROADMAP.newuidmap-semantics.md](planning/ROADMAP.newuidmap-semantics.md), whose
scope decision is the "newuidmap C-semantics bridge" section of
[ROADMAP.md](planning/ROADMAP.md) — narrows that premise at named boundaries; it
does not remove it. Per boundary, a kernel-checked theorem relates a
transcription to the theory, and, where an executor run exists, a successful
executor run to the source relation, at one stated observable under an
enumerated interface or heap premise (§16 T9–T14). The two kinds are not
interchangeable: S2's decision theorem is transcription-side and its
executor-level all-input decision is explicitly not claimed, while S3's transfer
and S5's composition are executor-side and consume `ExecutorRefines`. The bridge
is conditional exactly where its premise is named, and §14.5 gives the per-unit
theorems.

The published direct typed-semantics boundary is D5's:
`Sealean/Newuidmap/Bridge/Publication.lean` states the write-request theorem
over a coherent stable local-file delegation snapshot, ending at the reached
`write(2)` call boundary with the trust boundary and exclusions recorded in
[newuidmap-semantics-final.md](planning/newuidmap-semantics-final.md); the
R5/R6 and C-admission refinement modules stay byte-identical, and no relational
reconciliation is claimed because the consumer census found no consumer
requiring it.

Three results are not available, and the record states them as absent: no
theorem equates a transcription with its admitted typed body; no whole-body
execution of a closure function is proved; and no single raw execution of `main`
exists. The S0 conversion pilot does not close — four kernel-checked
obstructions stand between `strtoumax` and the source relation — and the
conversion bridge over the C source semantics is not claimed (§14.5).

The source-level reading is therefore premise-mediated at every boundary this
record states, and no sentence here claims otherwise.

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

The bridge premise is not proved here, and it does not become smaller because
the C-semantics bridges exist: the transcription is still trusted to be the
admitted typed body (T3, §16). The gates freeze structure — construct counts,
parameter and variadic shape, direct-call and referenced-global multisets,
indirect-call count, dump anchors — not semantics
([units](planning/newuidmap-refinement-units.md) §1,
[pilot](planning/newuidmap-refinement-pilot.md) §10,
[environment](planning/newuidmap-refinement-env.md) §6). The programme's third
edge is the executor relation: `ExecutorRefines`
(`Sealean/C/Source/Admission/Refinement.lean:38`, T12) relates a successful
executor run to a source run at the returned value only — it names `r.v = v`
and no heap, block or state relation — and each per-boundary bridge adds the
payload, heap or projection premise its own observable needs (T10–T13). The
composition is therefore "transcription-refines-theory",
"transcription-is-the-body" and
"executor-refines-source-at-one-observable-under-a-named-premise". This record
states the first as proved, the second as trusted, and the third as the
conditional executor-side bridge theorems of §14.5, each under its named
premise.

The admitted input space is: any `s : List Char`; `lo ≤ hi ≤ convU64Max`; an
`argv` at the read shape (`0 ≤ ranges`, `is.length = ranges.toNat`,
`ranges * 3 = argc`); the `parseRows` image; any `Verifier`, or for the grant
form any `SnapshotCoherent` snapshot with an owning name; a live `Mem` with
`Mem.nextFresh m = true`; a finite `List WriteStep`; and any descriptor,
environment, destination and continuation. No fixture is a hypothesis.

The programme divides the boundary by layer, and the record keeps each item's
disposition: S0 fixes the reference execution, the observable and the bridge
interface, and measures the conversion pilot's four obstructions; S1 imports,
types, links and initialises the whole 18-unit closure in the admission executor,
states the executor-refinement predicate `ExecutorRefines` (the returned value
only) and inhabits it at one witness, and pins the coverage ladder and the
deterministic replay gate; S2–S5 are the per-unit
bridges at the authorization backend interface, the serialization transfer's
returned-value, payload and heap premises, the write composition boundary with
G1–G3 open, and the environment observable projection; S6 composes the flow at the per-unit boundary and pins
the three obstructions to a raw run; S7 is this record. The remaining residue —
whole-body execution, unemitted bodies, source extern transitions, a
heap/block mapping and the narrowed typed census — is §18.1's X2–X6; X1 records
the repaired frame-sizing and tentative-global history.

Section 12 indexes the model chain's receipts; the refinement's are in §14.4 and
§19.

## 14. The refinement theorems

§14.1–§14.4 are about the Lean transcription and none equates it with the typed
IR body; §14.4's second table is provenance and states no theorem about either
side; §14.5–§14.6 are about the C side.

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

**Bridge and executor modules.** One row per module, with the source sha256
verified against the committed bytes and the evidence the item pages record:

| module | source sha256 | evidence |
| --- | --- | --- |
| `Sealean/Newuidmap/Bridge/Interface.lean` | `9f81818f1b3a27190cf4ca1ef7e6f679cb9ff14ee3c4494c2ea9f80a9d1fb35e` | in `Conversion`'s import closure (not the bound module) |
| `Sealean/Newuidmap/Bridge/Conversion.lean` | `5d0ecd98a5eca506e8e2feff7d740489a20fd5dee8a276ac7f001391ec1d24e0` | conversion page §7–§8; fresh receipt, 79 jobs |
| `Sealean/Newuidmap/Bridge/Authorization.lean` | `d5e02b2f02be7bccd149d43bf861e1698b5c788d058d4779a2c6dc3ee252b055` | backend page §7; fresh receipt, 79 jobs |
| `Sealean/Newuidmap/Bridge/Serialization.lean` | `b7d124035106e3cd5655684440963a1a13807cb2619771317877b03d627179f5` | serialization page §7–§8; fresh receipt, 79 jobs |
| `Sealean/Newuidmap/Bridge/Write.lean` | `9929d64d21c3c3cb27e7c7319f485f91a451788e962e11b889db86464e6d3de2` | write page §17; fresh receipt, 95 jobs |
| `Sealean/Newuidmap/Bridge/WriteRequest.lean` | `77c1614047a7c8407b67bcddd3cec584a475b7cb383482ac6d46b43d29439a87` | write page §17; fresh receipt, 95 jobs |
| `Sealean/Newuidmap/Bridge/Publication.lean` | `f8c3857db00e75fa9e373b204ca4c15c5a67dcac7d9406adc75ce16e5ff1b1e0` | [final page](planning/newuidmap-semantics-final.md) §2, §5; fresh receipt, 96 jobs, 10 assumption rows |
| `Sealean/Newuidmap/Bridge/Totality.lean` | `7745e6338eb13cfb000a2cfdb2f645faa8d7cb1a74d2263f077b9c9cbc077e4c` | [totality page](planning/newuidmap-semantics-totality.md) §11; fresh receipt, 96 jobs, 96 assumption rows |
| `Sealean/Newuidmap/Bridge/Environment.lean` | `a1ecfe0bb6789e4c0e2452b311158a38a36bc77739c131b7ea3159cf71530470` | backend page §7; fresh receipt, 79 jobs |
| `Sealean/Newuidmap/Bridge/Pilot.lean` | `126cb8857bb1923dd58cf9e74b6aeacc966171d6f365838de02741c4e1b43301` | pilot page §8; gate capture (page's external receipt binds earlier `e959e366…` bytes; current digest checked by `sha256sum`) |
| `Sealean/C/Source/Admission/Pinned.lean` | `ceff034dcf16d432b93c7a60262f5a838a877ba38c55e518ca931de16eb8ab02` | pinned page §5; fresh receipt, 18 assumption rows |
| `Sealean/Newuidmap/Bridge/Pinned.lean` | `3973545da221a0008dbce8143efde89a9f76173b62b342665747c2d7bf280573` | pilot page §10; fresh receipt, 42 jobs |
| `Sealean/C/Source/Admission/Coverage.lean` | `339f66745cd94b317fd1fa6d60f00a371309d21090c3245bb48dff36b3abde31` | item page record; 14 jobs |
| `Sealean/C/Source/Admission/Reconcile.lean` | `3e96430de81b40ddfcee0b252ba057a8a45557a2a01b81126f592f55665089b8` | item page record; 34 jobs |
| `Sealean/C/Source/Admission/Refinement.lean` | `06244f3cf253b18f8e336a41f9189f7ca6eda182b6138635d3f1a82a55577d95` | item page record; 64 jobs |

Each external receipt's provenance is `kind = fresh`, `status = completed`, and
its toolchain is `leanprover/lean4:v4.35.0`. The receipt paths and the trace and
build-log digests are on the corresponding item page's checks-and-receipt
section, with one exception: the environment page identifies its receipt by
source digest and fresh-build provenance only, and names no receipt path or
trace/build-log digest. The `Pilot.lean` entry's external receipt binds earlier
bytes while its current committed digest is verified by `sha256sum` and the gate
capture. This record adds no run-state path of its own. `Interface.lean` is the
one row that is not a receipt's bound module: its bytes are the committed bytes
S0 records, and it is in `Conversion.lean`'s import closure.

### 14.5 The C-semantics bridge theorems

The rows are of two kinds, and the difference is a claim boundary. A
**transcription-side** bridge relates the transcription to the theory for every
admitted input, under the interface premise named in its row. An
**executor-side** bridge relates a successful admission-executor run to the
source relation at one observable, consuming `ExecutorRefines` (T12) and the row's
additional premise. No row is an all-input theorem about a raw execution, and
S2's executor-level all-input decision is not claimed: its theorem is the
decision transcription under T9, and its obstruction facts record the
unregistered `have_sub_uids` row, the indirect-call designator and the remaining
open raw executor-level decision. The premise lists are §16's T9–T14, and the
module digests are §14.4's rows, each the revision its observations belong to.

| bridge | observable | headline statements | interface premise | census |
| --- | --- | --- | --- | ---: |
| Interface / S0 — `Bridge/Interface.lean`, `Bridge/Conversion.lean` | the conversion result and the bridge interface | `ExecBridge` (:103), `ExecBridge.obs_unique` (:121), `twoStmtBridge` (:166), `externContractsHold_memcpy` (:207), `not_externContractsHold_unregistered` (:214); `shippedProgram_no_conversion` (`Conversion.lean:36`), `extern_layer_strtoumax` (:54), `sStep_strtoumax_externCall` (:65), `strtoumax_contract_base_zero` (:89), `contractCall_strtoumax_base_zero` (:102), `memOfWorld_errno_blind` (:113), `evalAddr_local_faults` (:122) | the interface's `bridge` field is the run obligation, not a premise; the conversion bridge is not claimed | 32 |
| S2 — `Bridge/Authorization.lean` | the `Covers`/`Verify` decision and the accepted rows | `cVerifyRangeWith_eq` (:78), `cVerifyRangeWith_refines` (:86), `cVerifyRangeWith_accept_authorized` (:92), `cVerifyRangeWith_backend_covers` (:101), `cVerifyRangeWith_zero` (:112), `cVerifyRangeWith_reject_negative` (:131), `cVerifyRangeWith_reject_singleton_other` (:160), `cVerifyRangesWith_reject_failstop` (:203); obstruction facts `haveSubUids_no_row` (:229), `externExec_haveSubUids` (:238), `externStep_haveSubUids_faults` (:266), `callWith_indirect_libFunc_faults` (:311) | T9 | 47 |
| S3 — `Bridge/Serialization.lean` | the request bytes | `sourceRequestBytes_of_executor` (:134), `executorBytes_of_externStep` (:553), `emptyRequest_refines` (:373), `sourceRequestBytes_nil` (:415), `vsnprintfPost_underdetermined` (:472), `externExec_seprintf` (:484), `sStep_seprintf_faults` (:513), `seprintf_not_a_row` (:530), `vsnprintf_is_a_row` (:542), `mallocMem_fresh_ne_errnoCell` (:611) | T10 | 36 |
| S4 — `Bridge/Write.lean` | the `write_full` result and the written bytes | `writeRequest_observable` (:148), `cWriteFull_bytes_spec` (:76), `writePost_outcome` (:95), `shippedProgram_no_write_full` (:195), `externStep_write_full` (:386), `externStep_write_eio` (:406), `executorRefines_transfer` (:428), `cWriteFull_not_value_determined` (:500), `seven_frame_block_outside_source_heap` (:511) | T13's row-faithful oracle at the two `write` steps; no premise closes the whole body (G1–G3, §18.1 X2) | 18 |
| S5 — `Bridge/Environment.lean` | `EnvObs`: the loaded rows, the owner resolution and the covering decision | `EnvObs` (:43), `envRows_eq` (:135), `envObs_eq` (:140), `executor_env_bridge` (:146), `envObs_numeric_two_sided` (:154), `envObs_no_uniform_correspondence` (:159), `shippedProgram_no_env` (:165), `extern_layer_env` (:168), `closure_env_units` (:175) | T11 | 16 |
| S6 — `Bridge/Pilot.lean` | the flow decision, including rejection and allocation failure | `flow_delivered` (:75), `flow_auth_reject` (:122), `flow_parse_reject` (:149), `flow_row_alloc_reject` (:164), `flow_buffer_alloc_failure` (:174), `flow_write_failure` (:195), `flow_getMapRanges` (:44), `flow_verify_of_decision` (:53); obstructions `shippedProgram_no_flow` (:237), `flow_externs_unrouted` (:258), `haveSubUids_frame_layout` (:272); witnesses `flow_delivered_emptyRequest` (:281), `flow_auth_reject_gapped` (:348), `flow_buffer_alloc_failure_occupiedHeap` (:391) | T14 at the per-unit premises; T9–T13 as the unit premises | 14 |

**Current execution and publication rows (D1–D5, T1, T2).**

| item | module(s) | delivered rows | observed census / guards | item page |
| --- | --- | --- | --- | --- |
| D1 frame layout | `Bridge/Authorization.lean` frame repair | `haveSubUids_frame_fits` pins the 48-byte frame; F1 sizes `verify_range=24, verify_ranges=44, have_sub_uids=48, have_range=72`; E2/E3/E4 reach the backend/self-map paths (`ok int 1`/`ok int 0`/`ok int 0`) | authorization gate: 47 reports, 11 guards, 13 body/row rows | [authorization](planning/newuidmap-semantics-authorization.md) §5–§6 |
| D2a tentative globals | `Sealean/C/Source/Admission/Tentative.lean` | 12 kernel facts T1–T12 and typed-zero allocation of the `nss` tentative globals | authorization census includes 7 definitions and 12 theorems; 47 reports total | [authorization](planning/newuidmap-semantics-authorization.md) §6, [backend](planning/newuidmap-semantics-backend.md) §5 |
| D2b pinned artifact | `Sealean/C/Source/Admission/Pinned.lean` | 4 kernel facts: `pinned_units_closure`, `pinned_nss_tentative_globals`, `pinned_nss_globals_zero`, `pinned_witness_layout` | pinned gate: 4 theorem reports, 7 approved guards | [pinned](planning/newuidmap-semantics-pinned.md) §3, §5 |
| D2c pinned witness | `Bridge/Pinned.lean` | 11 theorems and 7 trace rows, including `witness_continuous` and `pinned_witness_delivery` | pinned witness: 11 reports, 8 witness guards, 7 trace rows | [pilot](planning/newuidmap-semantics-pilot.md) §10, [backend](planning/newuidmap-semantics-backend.md) §5 |
| D3a conversion/formatter contracts | `Bridge/Conversion.lean`, `Bridge/Serialization.lean` | conversion byte-map/parse contracts and formatter contracts F1–F8 | conversion: 32 declarations, 18 contract rows, 8 contract guard rows (plus S0's 5 fixture guards); serialization: 36 reports, 5 census rows, 18 guard rows | [conversion](planning/newuidmap-semantics-conversion.md) §6–§8, [serialization](planning/newuidmap-semantics-serialization.md) §7, §11 |
| D3b allocation/stable-snapshot/backend contracts | `Bridge/Authorization.lean`, `Bridge/Environment.lean` | allocation, stable-snapshot lookup and derived backend-agreement contracts | backend: 17 reports, 8 guards; environment: 16 reports, 5 census rows, 11 guards | [backend](planning/newuidmap-semantics-backend.md) §2–§7, [environment](planning/newuidmap-semantics-environment.md) §6–§7 |
| D4 write-request theorem | `Bridge/Write.lean`, `Bridge/WriteRequest.lean` | direct pinned write-request theorem at the captured call boundary, with refusal/allocation and initialized-prefix rows | write: 18 census names, 9 guards, 3 gaps; writereq: 81 census names (4 in `Write.lean` and 77 public declarations in `WriteRequest.lean`), 21 guards | [write](planning/newuidmap-semantics-write.md) §10–§17 |
| D5 direct boundary publication | `Bridge/Publication.lean` | published direct typed-semantics write-request boundary at the call boundary with explicit exclusions; no relational reconciliation (consumer census found none) | 10 public declarations; final statement and receipt in `docs/planning/newuidmap-semantics-final.md` | `docs/planning/newuidmap-semantics-final.md` |
| T1 defined failure paths | `Sealean/C/Source/Admission/Eval.lean`, `Sealean/C/Source/Admission/Exec.lean`, `Bridge/WriteRequest.lean` | signed target conversion and `write_full` `-1`/`EIO` failure reachability; named error-report and exit-boundary contracts; pinned success, refusal, allocation-failure and malformed-input witnesses with `pinned_exercised_paths_defined` | writereq: 115 census names, 33 guards, 60 passed; write: 18 census names, 9 guards, 3 gaps, 38 passed | [failure paths](planning/newuidmap-semantics-failure-paths.md) |
| T2 all-input totality | `Bridge/Totality.lean` | all-input termination and fault freedom over the pinned `get_map_ranges`, `verify_ranges` and `write_mapping` bodies under explicit fuel and named-exit bounds, with success, malformed-input, refusal, allocation-failure and write-failure witnesses | 96 public declarations (63 contract and 33 `VerifyLemmas`), 96 axiom reports, 21 guards, 126 passed | [totality](planning/newuidmap-semantics-totality.md) §1, §11 |

The S0 pilot does not close, and its four obstructions stand as kernel-checked
facts: `shippedProgram_no_conversion` (no emitted conversion program; the source
layer emits only `c/json_parser.c`), `evalAddr_local_faults` (no address for a
register local), `extern_layer_strtoumax` with `sStep_strtoumax_externCall` (no
source extern transition for `strtoumax`), and `strtoumax_contract_base_zero`
with `contractCall_strtoumax_base_zero` and `memOfWorld_errno_blind` (the frozen
row is base-10 only and errno is not projected). The conversion bridge over the
C source semantics is therefore not claimed. The interface itself is inhabited:
`twoStmtBridge` is a real `ExecBridge` over a two-statement source program, and
`externContractsHold_memcpy` with `not_externContractsHold_unregistered`
exercises the extern census in both directions.

Every module's `#print axioms` census is within
`{propext, Classical.choice, Quot.sound}` and none names `sorryAx`; the census
sizes are the item pages' tables, and no bridge module adds an axiom. The bridge
census `tests/newuidmap/bridge/conversion/run.sh` requires `Conversion.lean` and
`Interface.lean` to be present in `Sealean/Newuidmap/Bridge` and permits the
sibling bridge modules: it is a containment check, not an exact-set check.

### 14.6 The whole-closure execution and its gate

The 18 units of `c/newuidmap/admission/closure.tsv` are imported from the
recorded Clang ASTs, typed, linked — `closureUnits`
(`Sealean/C/Source/Admission/Link.lean:350`), with
`closureUnits_length : closureUnits.length = 18` (`:363`) — and initialised by
`initializeProgram` (`Sealean/C/Source/Admission/Init.lean:209`). The
observations in this subsection belong to three module digests: `Coverage.lean`
source `339f6674…`, `Reconcile.lean` `3e96430d…`, `Refinement.lean` `06244f3c…`.

The coverage ladder (`tests/frontend/semantics-coverage/ladder.tsv`) has one row
per census kind: 27 kinds, 11 `executed`, 15 `frontend-gap` and one `residual`,
`atomic-expr`. The fifteen `frontend-gap` kinds are `bitfield`, `break`,
`compound-literal`, `continue`, `enum`, `enum-constant`, `function-pointer`,
`generic-selection`, `goto`, `label`, `member-dot`, `stmt-expr`, `struct-def`,
`switch` and `varargs-fn`. The six kernel checks are `ladder_length`,
`ladder_nodup`, `ladder_covers`, `ladder_no_orphan`, `ladder_reasoned` and
`ladder_no_unowned_residual`, and the gate ends with `PASS census residuals=1`.

The executor's extern step is reconciled with the frozen rows at its own layer:
`externStep_post` (`Sealean/C/Source/Admission/Reconcile.lean:80`) concludes the
row's post at the oracle's world, with the state's process fields equal to it and
the errno cell reading its errno, and `externStep_malloc_reconciled` (`:229`)
records the allocation instance. The source transition's own disagreement with
those rows is the gap §13's bridges cite; this reconciliation is not a theorem
about it.

`ExecutorRefines` (`Sealean/C/Source/Admission/Refinement.lean:38`) is a
returned-value relation — `r.v = v`, with no `r.mem` or state conjunct — and it
is inhabited by `executorRefines_witness` (`:246`) over the `seven` program.
Fuel exhaustion is a non-result: an exhausted or failing run is never mapped to
an equality.

The gate `tests/frontend/semantics-coverage/run.sh --replay` runs the admission
gate's import and witness modes twice over the recorded dumps and compares the
two reports byte for byte. It requires the eighteen `PASS type` rows, the
initialisation rows and `PASS import-deterministic`, and an absent dump is a
`FAIL`, never a skip.

What did not happen is part of the claim: no closure body is executed on the
source relation; the replay pins import, typing, link tables and initialisation,
and the admission gate's construct witnesses are hand-built admitted terms, not
the closure's own bodies; and no raw execution of `main` exists. §18.1 records X1 as repaired history and names the
remaining measured gaps X2–X6 between this executor and a whole-body execution.

## 15. The admission gate

The gate is `tests/newuidmap/refinement/admission/run.sh`. Its blocks below
are labelled by provenance. The D5 final gate ran
`--closure --registry --negative --source DIR`, `--docs`, and direct
`TypeRun.lean` over the recorded dumps and the NSS root. It did not rerun the
`--witness` or `--import` invocations: `shim-nss.sh` requires a configured
build directory holding `config.h`, and the configured build tree and raw
`config.h` are unavailable. The `--closure`/`--registry`/`--negative` block and
the `--docs` block below are the D5 final gate observations; the displayed
closure/negative block is the recorded invocation form, and in the D5 final
gate `--source` was the recorded `SOURCE_CHECKOUT` input defined in §19; the
`--witness`
invocation is historical. The direct `TypeRun.lean` run produced the current
`PASS type nss: functions=13 globals=3 expressions=372 statements=194` row. In
the `--import` block below, that `nss` row is the current direct `TypeRun.lean`
observation over the recorded dumps and NSS root; every other row in the block
is the historical configured-build recording.

Four invocations were recorded from the repository root. The pass totals and
prose counts below match the record in
[newuidmap-refinement-admission.md](planning/newuidmap-refinement-admission.md)
§14.10: the `--witness` invocation printed 53 witness rows, 36 statement rows,
18 `init <unit>` rows and `55 passed`. A historical rerun of the same
invocations on the recording host printed 5 passed for the scope driver and
9 for the link driver in the closure group, 5 for the registry group, 5 for the
negative group, 55 for the witness group, 25 for the import group with
`PASS import-deterministic`, and 2 for the docs group. The same historical run
gave the units gate `21 passed`, the pilot gate `22 passed`, and the
environment gate `24 passed` with `PASS docs-guards (26)`; the admission,
units, pilot and environment gate scripts all exited 0.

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

**Historical recording.** The `--witness` invocation (with
`--dumps "$HOME/r0-build2/admission"`, `--source "$HOME/shadow-src"` and
`--build "$HOME/r0-build2"`) prints
`PASS axioms`, then 53 `PASS witness <row>` rows and the expression driver's own
`53 passed, 0 failed`; then the 36 statement rows, `PASS init program`, the 18
`PASS init <unit>: globals=<n> strings=<m>` rows, ending with
`55 passed, 0 failed`; then `PASS mode witness`.

**The `--import` invocation.** It was not rerun in the D5 final gate. Its
displayed block carries the historical configured-build rows, except the
current `PASS type nss: functions=13 globals=3 expressions=372 statements=194`
row observed by direct `TypeRun.lean` over the recorded dumps and NSS root:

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
PASS type nss: functions=13 globals=3 expressions=372 statements=194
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

The historical configured-build run printed the `nss` row with `globals=0`;
D2a's typed-zero tentative-global allocation moved the `nss` file-scope
tentative globals into `typed.globals`, and the current direct `TypeRun.lean`
row is the `globals=3` row displayed above.

The fourth invocation checks the admission page's §14.10 and was part of the D5
final gate:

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

R4's admission gate is the closure's admission and is unchanged: it checks the
scope record, the closure and its link rows, the registry, the typing and import
rows, the initialisation rows and the admission page's own tokens. §14.6's gate
is a different check over the same 18-unit closure — the coverage ladder and the
deterministic replay of the import, typing, link tables and initialisation — and
neither gate substitutes for the other: R4 admits the closure, and §14.6
dispositions every construct that enters it and pins the replay.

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

The C-semantics half's premises are a separate list. Each is a named clause, and
each is load-bearing where it is stated: a bridge that needed it would fail
without it, and none of them is a proved relation.

**T9 — the authorization backend interface (S2).** `BackendAnswers` is the total
`Nat → Nat → Bool` answer function; `BackendAgrees v ans` equates it to
`haveSubUids v.nss v.file v.owner` at every interval; `Verifier.sound` says a
positive `haveSubUids` answer covers the interval with snapshot-owned rows.
Totality is trusted because the executor faults rather than returning an answer.
The file backend inhabits it by `scanBackend_sound` from `SnapshotCoherent`; the
plugin side would inhabit it under `NssHandle.Sound` with the permission-to-rows
tie, and that interface is still pending (E3). The premise is load-bearing: on a non-empty non-self-map row the decision
*is* the answer (`cVerifyRangeWith_is_answer`). The store and NSS backend states
are excluded (E3/E4).

**T10 — the serialization transfer premises (S3).** `ExecutorRefines`, the run,
`hval` (the returned value is the encoded length), `hpayload` (the executor heap
carries `encode rows` at the buffer) and `hagree` (the source heap carries the
same bytes at the buffer). The `vsnprintf` row is trusted for lengths, footprint
and errno only; the rendered bytes come from the separate rendering premise
consumed by `executorBytes_of_externStep`, together with its side condition that
the buffer is not the reserved errno cell.

**T11 — the environment observable projection (S5).** `readEnv : Mem →
Option EnvObs` is a parameter because no block-mapping relation exists; the
`EnvExecutorBridge` heap field asserts the executor heap reads the
transcription's observable at the input. The projection is the interface, not a
proved relation; the constant projection is one witness instance, not the
general claim.

**T12 — the executor-refinement observable (S1).** `ExecutorRefines` equates only
the returned `Val` (`r.v = v`); it names no `r.mem`/`st'.obj.mem` relation.
Fuel exhaustion and failure are non-results, and the final heap is not equated.

**T13 — the row-faithful oracle (S1/S4).** The oracle answers every call whose
row precondition holds with a world and value satisfying the row's post;
`externStep_post` concludes the row post at that world, with the state's process
fields equal to it and the errno cell reading its errno. The concrete `write`
full-write and `EIO` steps (`externStep_write_full`, `externStep_write_eio`) are
the S4 instances.

**T14 — the flow composition premises (S6).** The parse image and the entry
shape; S2's `BackendAgrees` and decision; S3's three transfer premises together
with `ExecutorRefines` and the run; the write loop's result and the model's
`writeFullKernel` boundary; and the row-array and buffer allocation outcomes. The flow is an all-input statement at these per-unit
premises, not over a raw execution.

These are the C-semantics half's premises and they do not replace T1–T8. T3
stands unchanged, and a bridge premise that holds only at a witness is a gap,
not a theorem.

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

The bridge censuses and the semantics-coverage ladder are regression checks of
the same kind: they pin the admitted surface — the bridge directory's
containment, the construct census on both sides, the errno projection and the
ladder's per-kind dispositions — and the replay gate pins determinism by
comparing two invocations byte for byte. They are not soundness evidence. They do not displace
T3: no census equates a transcription with its typed body, and no ladder row
states a theorem about a closure body. §14's quantification and the
kernel-checked bridge statements of §14.5 are the evidence; this section governs
how the checks are read.

## 18. Exclusions and limits of the refinement

**E1 — no compiler, binary, ABI, linker or machine-code correspondence.** No
translation of the Lean definitions to an installed artifact is claimed.

**E2 — no kernel application.** No mapping takes effect, and no syscall is
claimed to succeed.

**E3 — no NSS plugin semantics and no store or NSS execution behind the
authorization interface.** `NssHandle.Sound` stays a pending interface, and S2's
theorem is conditioned on `BackendAgrees` and `Verifier.sound` (T9), so the
plugin's and the `commonio` store's answers are premises, not modelled
executions.

**E4 — no `commonio` store equality.** `rowsOf db ls` is not the store
`commonio_open` builds. The file side of T9 is supplied by `scanBackend_sound`
from `SnapshotCoherent`, not by equality with a live store.

**E5 — no numeric-login-name correspondence in the numeric regime (kept).** The
exclusion is narrowed to the non-numeric regime by the proved two-sided
counterexample of §14.3 and restated at the bridge observable:
`envObs_numeric_two_sided` gives the two directions at one database and
`envObs_no_uniform_correspondence` proves that no uniform C↔model covering
correspondence exists over the admitted space. It is not closed for all names.

**E6 — no target-file bytes, partial prefix or `EINTR` retry model.** The
boundary's `-1` is the observable.

**E7 — no capability transition, no `samedev_openat` semantics and no `open`
success.** The descriptor is an input.

**E8 — no `Program`-state equality and no typed-IR↔transcription or
whole-body-execution equality.** The executor runs the typed IR and is proved a
refinement of the source relation at the returned value only (`ExecutorRefines`,
T12); no block or heap relation exists, and no whole-body execution of a
closure function is proved. The transcription is trusted (§13, §16 T3). The
whole-body and raw-execution residue is §18.1.

**E9 — no claim over an arbitrary delegation file.** The grant form quantifies
over coherent snapshots, not `commonio_open`'s output, and the authorization
bridge quantifies over backend states satisfying T9.

**E10 — the admission's own limits.** The 15 off-profile units, the `nss`
atomic shim (`atomic_load`/`atomic_store`/`atomic_flag_test_and_set` as byte
accesses; `atomic_flag`/`atomic_bool` as `unsigned char`), a foreign indirect
call faulting with `invalidPointer`, and the typed IR's lack of `va_start`/
`va_arg` (extra variadic arguments bind in `Frame.variadic`) remain as admitted.

**E11 — no portability claim.** Widths, offsets, tool versions and digests are
one host's and one toolchain's observations.

**E12 — the differential corpus is regression fixtures.** It is not the
evidence; §17 states the distinction.

### 18.1 The execution successor's measured gaps and repaired history

X1 records repaired/closed history. X2–X6 each name one measured gap between
the admitted closure's execution and a whole-body execution of its functions,
the fact that pins it, and its owner — the execution successor. None is a
premise a later theorem may assume.

| # | gap | pinning fact |
| --- | --- | --- |
| X1 | repaired/closed history: D1's cursor-aligned layout fixes `have_sub_uids` at 48 bytes (`haveSubUids_frame_fits`) and D2a's typed-zero allocation fixes the tentative globals (`pinned_nss_tentative_globals`, `pinned_nss_globals_zero`); E2/E3/E4 reach backend/self-map paths (`ok int 1`/`ok int 0`/`ok int 0`) and D2c's witness reaches a non-empty decision. Not a current gap. | `haveSubUids_frame_fits` (`Bridge/Authorization.lean`), `pinned_nss_tentative_globals`/`pinned_nss_globals_zero` (`Admission/Pinned.lean`), `witness_continuous` (`Bridge/Pinned.lean`) |
| X2 | whole-body `write_full`: no committed term, a value-only transfer, no block/heap relation (S4's G1–G3) | `shippedProgram_no_write_full` (`Bridge/Write.lean:195`), `cWriteFull_not_value_determined` (`:500`), `seven_frame_block_outside_source_heap` (`:511`) |
| X3 | unemitted bodies: no source `Program` and no committed typed unit for the environment and loop bodies, although the closure names them | `shippedProgram_no_env` (`Bridge/Environment.lean:165`); `closure_env_units` (`:175`) is the contrast that the four names are closure members, not that a committed `TypedUnit` exists; [serialization](planning/newuidmap-semantics-serialization.md) §6 |
| X4 | source extern transitions: `externExec` handles `memcpy` only; `strtoumax`, `have_sub_uids` and `seprintf` fault, two of them with no row | `extern_layer_strtoumax` (`Bridge/Conversion.lean:54`), `externExec_haveSubUids` (`Bridge/Authorization.lean:238`), `externExec_seprintf` (`Bridge/Serialization.lean:484`), `haveSubUids_no_row` (`Bridge/Authorization.lean:229`), `seprintf_not_a_row` (`Bridge/Serialization.lean:530`) |
| X5 | heap/block mapping absent: `ExecutorRefines` is value-only, and `hagree`/`readEnv` are premises | `Sealean/C/Source/Admission/Refinement.lean:38`, `seven_frame_block_outside_source_heap` (`Bridge/Write.lean:511`) |
| X6 | narrowed typed census: the per-constructor kind→typed-spelling cross-check is not implemented, so the ladder rests on the committed C census and the typed import rows | [coverage](planning/newuidmap-semantics-coverage.md) §8's residual table |

S4's G1–G3 fold into X2 — the missing committed term, the value-only transfer
and the absent block relation are one gap, not three — so X2–X6 do not
double-count; X1 is repaired history. X1's F1 sizes
(`verify_range=24,verify_ranges=44,have_sub_uids=48,have_range=72`) are on the
[authorization](planning/newuidmap-semantics-authorization.md) page §5–§6, and
D2c's pinned witness and `witness_continuous` are on the
[pilot](planning/newuidmap-semantics-pilot.md) page §10.

The published direct typed-semantics write-request boundary is
`Sealean/Newuidmap/Bridge/Publication.lean` (`PublishedWriteBoundary` and its
corollaries), ending at the reached `write(2)` call boundary over a coherent
local-file delegation snapshot. It explicitly excludes kernel installation,
compiler/binary/ABI/linker/machine-code correspondence, live NSS plugin
semantics, live `commonio` store equality, whole-body `write_full` execution and
any heap/block/permission/pointer/bytes relation. The consumer census found no
consumer requiring relational reconciliation, so it is not claimed; the final
statement and receipt are recorded in
[newuidmap-semantics-final.md](planning/newuidmap-semantics-final.md).

**Residuals stated, not fixed.** Three pre-existing residuals stand in place and
are recorded here. The docstrings at
`Sealean/C/Source/Admission/Refinement.lean:13` and `:49` describe
`int seven(void)` while `sevenFunc.ret := .u64` and the coverage page's witness
is `uint64_t seven(void)`.
`Sealean/C/Source/Admission/Reconcile.lean:155` defines an unused `mallocW0`.
And the S1 item's recorded run plan cites `$HOME/r0-build2` for its C3 evidence
while that item's runs used `$HOME/r0-build3`; the record's own refinement block
at §19 legitimately names `$HOME/r0-build2`, the root R0–R8 recorded its gates
with, so the two are different citations rather than one stale path. Each is a
documentation or dead-definition defect outside the theorem chain, and none
changes a theorem. X6 remains the narrowed typed census. The frame-sizing and
tentative-global items formerly listed here are repaired by D1/D2a and recorded
in X1 as history, not live residuals. Two out-of-owned records retain historical
wording: `docs/planning/newuidmap-semantics-authorization.md` §9's list of
earlier pages and counts is historical (the owned pages it names are reconciled
by this record, and its §5–§6 carry the repaired rows), and
`docs/planning/ROADMAP.newuidmap-execution.md`'s D1-delivered record retains the
pre-repair 28-report, 8-guard, 11/11-row counts and tentative-gap prose; neither
is a current claim.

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

### The C-semantics bridge and execution checks

The final D5 gate command set, one line per check. A command that names no root
needs only Lean. The commands use the recorded worker inputs below, which are
external recorded inputs rather than paths created in this checkout:

- `DUMPS` is the recorded AST/layout dump root: an external recorded copy of
  the configured-build admission outputs `DIR/admission/ast` and
  `DIR/admission/layout` created by
  [newuidmap-refinement-admission.md](planning/newuidmap-refinement-admission.md)
  §12 (`--build DIR --out DIR/admission`). The recorded worker copy was
  supplied because the configured build is not carried; it is not reconstructed
  on a host without that build.
- `NSS` is the shim NSS dump root: an external recorded copy of
  `tests/newuidmap/refinement/admission/shim-nss.sh --source SOURCE_CHECKOUT --build CONFIGURED_BUILD --out NSS`
  output (`nss.ast.txt`, `nss.layout.txt`), where `CONFIGURED_BUILD` holds
  `config.h`. The configured build is unavailable on the worker, so the
  recorded copy is an external input.
- `SOURCE_CHECKOUT` is the pinned shadow-utils checkout at commit
  `038dee1daf6f100f1c5f290d70c0f2aff79c6b37` (HEAD), produced by the clone
  steps in §11 and supplied to the admission study as caller-provided pinned
  source
  ([newuidmap-refinement-admission.md](planning/newuidmap-refinement-admission.md)
  §2).
- `SOURCE_ROOT` and `BUILD_ROOT` are literal AST-embedded path-prefix filter
  strings recorded in `tests/newuidmap/bridge/pinned/pin.tsv` rows
  `root/source` and `root/build` (see
  [newuidmap-semantics-pinned.md](planning/newuidmap-semantics-pinned.md) §1);
  their directories need not exist for the importer.

The earlier C-semantics item-page runs that name roots (authorization and
coverage) used `$HOME/r0-build3`; the refinement pages used `$HOME/r0-build2`;
and the pinned page records the two worker prefix strings equal to
`SOURCE_ROOT` and `BUILD_ROOT` (pinned page §1). Those are distinct from the
final gate worker inputs below. The dumps and configured build for those
earlier runs were created by
[newuidmap-refinement-admission.md](planning/newuidmap-refinement-admission.md)
§12 with `--build WORK --out OUT`, with the pinned tree cloned as §11 does.

```text
DUMPS=/tmp/dumps
NSS=/tmp/nss
SOURCE_CHECKOUT=/tmp/shadow-src
SOURCE_ROOT=/home/sa_109093299163291667573/shadow-bootstrap
BUILD_ROOT=/home/sa_109093299163291667573/build-shadow-r0
```

```bash
# full repository gate
lake build
bash tests/checks/axioms.sh

# all ten bridge harnesses and their modes
bash tests/newuidmap/bridge/conversion/run.sh
bash tests/newuidmap/bridge/authorization/run.sh \
  --axioms --nosorry --bodies --negative --docs \
  --dumps "$DUMPS" --source "$SOURCE_ROOT" \
  --build "$BUILD_ROOT" --nss "$NSS"
bash tests/newuidmap/bridge/serialization/run.sh
bash tests/newuidmap/bridge/serialization/run.sh --negative
bash tests/newuidmap/bridge/serialization/run.sh \
  --dumps "$DUMPS" --source "$SOURCE_ROOT" \
  --build "$BUILD_ROOT"
bash tests/newuidmap/bridge/write/run.sh --all
bash tests/newuidmap/bridge/writereq/run.sh --all
bash tests/newuidmap/bridge/environment/run.sh --docs --negative
bash tests/newuidmap/bridge/backend/run.sh --all
bash tests/newuidmap/bridge/pilot/run.sh --all
bash tests/newuidmap/bridge/totality/run.sh --all
bash tests/newuidmap/bridge/pinned/run.sh \
  --axioms --nosorry --pin --docs --negative
bash tests/newuidmap/bridge/pinned/run.sh \
  --witness-axioms --witness --witness-negative
bash tests/newuidmap/bridge/pinned/run.sh \
  --regenerate --dumps "$DUMPS" --nss "$NSS" \
  --source-checkout "$SOURCE_CHECKOUT" --source-root "$SOURCE_ROOT" \
  --build-root "$BUILD_ROOT"

# coverage, admission and source gate
bash tests/frontend/semantics-coverage/run.sh \
  --ladder --negative --docs --axioms
bash tests/newuidmap/refinement/admission/run.sh \
  --closure --registry --negative --source "$SOURCE_CHECKOUT"
bash tests/newuidmap/refinement/admission/run.sh --docs
lake env lean --run tests/newuidmap/refinement/admission/TypeRun.lean \
  --units all --dumps "$DUMPS" \
  --source "$SOURCE_ROOT" --build "$BUILD_ROOT" \
  --system-layouts tests/newuidmap/refinement/admission/system-layouts.tsv \
  --nss "$NSS"
bash tools/check_parser_source.sh --gate
```

The command set above is the final D5 gate on committed bytes; the observed
per-gate results, the log digest and the `Publication.lean` receipt are
recorded in
[newuidmap-semantics-final.md](planning/newuidmap-semantics-final.md) §5 and
§8. The admission `--import` and `--witness` commands in the earlier §15
recording are historical: `shim-nss.sh` requires a configured build directory
holding `config.h`, and the configured build tree and raw `config.h` are
unavailable (final page §7 and pinned page §1 and §6). The final gate ran the
admission closure/registry/negative modes, the admission docs tokens and direct
`TypeRun.lean` over the recorded dumps and the NSS root, which supplies the
observed typed rows. The gate ran on committed `de720e9` and then on
`c87141d351132e4162ee3cd2925b94750fe52b8c`, tree
`6a0c1546f2bae7ae3737cfebd3d398d1becf980a`, whose log
`evidence-d5/final-gates-c87141d.log` has sha256
`8807a3940fbe938fea7e73cb8d2ef9de505ad7714e301e90a1ac8f4ca1f189b5`, and on
`7fc7f8f366e6b99968c5cc3d7d65b133fe992c22`, tree
`3410ea551471a9ae1bd8d356bbbb9dc7bfb08832`, clean status 0, with all 20 gate
commands exiting 0 (`RC=0`), whose log `evidence-d5/final-gates-7fc7f8f.log`
has sha256
`25ce7384e5d3d4b5382a04ce4b1e0828faabd443113c565586787ddb398c691b`; and on
`ef3a72ee94eeeadf4471f1f367e184f20a95bad8`, tree
`aa83ec20c91624291c6810a4027ff34c0e26af2c`, clean status 0, with all 20 gate
commands exiting 0 (`RC=0`), whose log `evidence-d5/final-gates-ef3a72e.log`
has sha256
`57334bbf212c53f126aeb043b066f0a27fc49e9a799ff4bcdda447b4a7fe9cef`; and on
committed HEAD `d61640e63d01bbe0548ea8b6cfc2b04d69cfa3d0`, tree
`29c92156353d06ad6d3d1a43b62ad40fd62a75a6`, clean status 0, with all 20 gate
commands exiting 0 (`RC=0`), whose log `evidence-d5/final-gates-final.log`
has sha256
`414c291f5765b8d55b902f292245958f63e5bfb384b06deb38c452809ce93c09`, kept
beside the fresh-worker gate script `evidence-d5/final-gates-d5b.sh`. Each
command is the programme's own check,
and the item pages record their own observed rows. The C-semantics runs the
item pages record used their recorded `$HOME/r0-build3` roots (authorization and
coverage, the two pages that name roots), distinct from the final gate worker
inputs above.
The refinement block above writes `$HOME/r0-build2` because that is the root the
R0–R8 gates were recorded with; the two citations are not interchangeable, and
the S1 item's recorded run plan citing `$HOME/r0-build2` is the residual §18.1
records.

Two recipe corrections apply to the receipts behind §14.4 and §14.5. The build
trace is `.lake/build/lib/lean/<path>/<Module>.trace` — no `.olean.` infix —
copied as `module.olean.trace`; the `.olean.`-infixed source path does not
exist, so a recipe that removes that path fails. And the worker helper's CPU
argument is a systemd `CPUQuota` percentage, `1600%` for 16 cores, not a core
count — `16` would be sixteen percent.
