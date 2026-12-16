# newuidmap execution successor

The C-semantics bridge programme S0–S7
([ROADMAP.newuidmap-semantics.md](ROADMAP.newuidmap-semantics.md), record
[../newuidmap.md](../newuidmap.md) §13–§19) narrowed the transcription premise at
named interfaces and measured the gaps blocking the first public theorem: no
single execution of the pinned C mapping flow derives the authorized rows,
preserves the mapping array, produces the expected bytes and reaches the
write-request boundary. The assessment is
[sealean-newuidmap-semantics-assessment-2f2fd9f.md](sealean-newuidmap-semantics-assessment-2f2fd9f.md);
the measured gap register is [../newuidmap.md](../newuidmap.md) §18.1 (X1–X6).
This programme closes the execution path in that order.

## Exit condition

One continuous execution of the pinned admitted bodies runs from conversion
through verification and formatting to the write request: a request carries
bytes that decode exactly to the verified list, every row is authorized for the
bound caller over the local-file profile and a coherent delegation snapshot, and
verification or allocation refusal leaves no map-write request on that trace.
The theorem ends at the call boundary, before the write result; kernel
installation, compiler correspondence and live store reconstruction remain
outside it. Each item's page records its measured rows, trusted premises and
kernel receipt.

## Items

- **D1 — Frame layout.** Size frames by the same cursor-alignment rule used to
  place objects, including parameter offsets, nested scope entry/exit, and
  supported aggregate initialization extents; prove a sizing bound over the
  selected function bodies; diagnose the rejection-path `uninitializedRead`
  separately. Regression: the imported `have_sub_uids` reaches its backend
  boundary and the unauthorized traversal reaches its defined refusal path, not
  a frame bounds fault.
- **D2 — Pin one executable boundary.** Publish the typed admission executor as
  the first execution boundary: commit or deterministically regenerate the
  checked typed program bound to the pinned source/configuration, state the
  Clang/import and target-profile trust, and run one continuous witness from
  conversion through verification and formatting to an instrumented write
  request with a genuine grant of distinct inside/outside fields.
- **D3 — Extern contracts.** Give conversion its accepted grammar, bounds and
  return effects; specify exact decimal render bytes for the selected formatter;
  model allocation success and failure over valid initial heaps; supply
  file-lookup contracts over an admitted stable snapshot and prove the selected
  `have_range` loop; derive any backend agreement the verifier uses.
- **D4 — Write-request theorem.** Prove directly over the pinned execution that a
  reached write request observes fd identity, length and bytes matching
  the verified list, that one relation carries the parsed mapping array into
  verifier and serializer input, that the output carries an initialized-prefix
  invariant, and that refusal or allocation exit issues no request; state
  termination/fault freedom separately or derive a fuel bound.
- **D5 — Relational reconciliation.** Where a consumer needs the older
  relational statement, extend the transfer with a relation on reachable blocks,
  permissions, pointer values and bytes plus a shared event observation; reason
  over the `write_full` written-prefix events and return status separately.
  Otherwise publish the direct typed-semantics theorem with that trust boundary.
- **T1 — Defined failure paths and `write_full` failure reachability.** Fix the
  admission integer conversion so signed target comparisons treat `-1` as
  signed, making the pinned `write_full` failure arm reachable for a `-1`/`EIO`
  write row. Model the error-report/exit refusal and allocation-refusal paths
  through named extern contracts and exit boundaries instead of an unregistered
  `.undefinedValue` oracle miss. Add pinned witnesses for success, `-1`/`EIO`
  write failure, refusal, row-allocation failure and malformed-input refusal,
  with termination/fuel and definedness facts for the exercised paths.
- **T2 — All-input totality and fault freedom.** Over the pinned artifact and
  the named snapshot/profile/extern contracts, prove that `get_map_ranges`,
  `verify_ranges` and `write_mapping` terminate under an explicit fuel bound and
  that every execution returns or reaches a named non-returning exit boundary:
  no uninitialized read, out-of-bounds access, invalid pointer, invalid cast,
  fall-off-end or fuel exhaustion on success, malformed-input, refusal,
  allocation-failure or write-failure paths.

## Delivery

- **T2 delivered.** The all-input totality and fault-freedom theorem over the
  pinned selected bodies is proved in `Sealean/Newuidmap/Bridge/Totality.lean`
  with explicit fuel and named-exit bounds, five path witnesses and a fresh
  receipt; the harness passes 126 rows (96 axiom census rows, 21 guards and
  the digest/docs/negative controls) and the page is
  [newuidmap-semantics-totality.md](newuidmap-semantics-totality.md).
- **D3 and D4 delivered.** D3a proved the conversion base-0 grammar/bounds/effects
  and indexed formatter byte contract; D3b proved the allocation, stable-snapshot
  file-lookup, `have_range` and backend-agreement contracts; D4 proved the
  pinned write-request theorem at the captured reached-call boundary with the
  initialized-prefix invariant, refusal/allocation no-write corollaries,
  nonvacuity witnesses and fresh receipts. Their gates and axiom censuses are
  clean on the merged tree.
- **D2 delivered.** D2a allocated and typed-zeroed file-scope tentative globals
  (`Sealean/C/Source/Admission/Tentative.lean`) and updated the authorization
  rows; D2b committed the canonical 18-unit typed artifact, pin manifest and
  regeneration harness (`Sealean/C/Source/Admission/Pinned.lean`,
  `tests/newuidmap/bridge/pinned`); D2c ran the pinned continuous witness over
  the imported bodies with the scalar compound-literal, direct library-call and
  `Nat.rec` dispatcher fixes, with kernel receipt and clean axiom census.
- **D2c scope amendment.** The pinned witness measured scalar compound literals
  such as `(T *){calloc(...)}` evaluating to the temporary's address rather than
  the stored scalar value; `Sealean/C/Source/Admission/Eval.lean` is added to
  D2c's owned paths for the scalar compound-literal value fix, with regression
  rows in the pilot/pinned checks and the deviation recorded on the pilot page.
  It also measured direct calls to declared library functions with no typed
  body (the compiler builtins in `seprintf`), which the checker emits as direct
  calls; `Sealean/C/Source/Admission/Exec.lean` is added to D2c's owned paths so
  a direct call with no program body falls back to the frozen extern row when
  one exists, preserving the invalidPointer fault otherwise.
- **Remaining split.** After D1, the execution path is D2a (tentative globals and
  reachability), D2b (pinned admission artifact and regeneration), D2c (pinned
  continuous witness), then D3a (conversion and formatter contracts) and D3b
  (allocation, file lookup and verifier backend contracts) in parallel, then D4
  (the write-request theorem) and D5 (publication or relational reconciliation).
  Each item owns exact files; D2a and D2b precede D2c, and D3a/D3b consume D2c's
  execution boundary.
- **T1 and T2 delivered.** T1 closed the measured failure-path gaps: the
  `write_full` `i64`/`i32` `-1` conversion mismatch, the unregistered
  `fprintf`/exit refusal path, and the absence of pinned failure-path
  witnesses. T2 followed with the all-input termination/definedness theorem
  over the full selected `get_map_ranges`, `verify_ranges` and `write_mapping`
  bodies, with zero `sorry` declarations and the recorded kernel receipt.
- **D1 delivered.** `openFrame` sizes frames by the cursor-aligned layout
  (`State.lean`: `frameSizeWith`/`stmtLayoutWith`, with initializer extents from
  `initExtent`); the regression theorem `haveSubUids_frame_fits` pins
  `have_sub_uids`'s 48-byte frame; the authorization body gate pins the selected
  sizes `verify_range=24, verify_ranges=44, have_sub_uids=48, have_range=72`;
  E2/E3/E4 now reach the `get_subid_nss_handle` backend call and stop at the
  tentative-static-global gap inside `nss_init`; E5b's fixture initializes all
  map-range fields and reaches the `eprintf`/`fprintf` external boundary. The
  authorization gate passes 28 axiom reports, 8 guards, no `sorry`, 11/11 body
  and row rows, and all four negative controls.

## Acceptance for this DAG

The first public theorem holds over one pinned executable artifact: for every
admitted execution that reaches a write request, its bytes decode to exactly
the list that passed verification and every decoded row is `Authorized` for the
bound caller and delegation snapshot; rejection and allocation failure imply
absence of a map-write request on that trace. Nonvacuity witnesses cover a
write request, a singleton self-map and a rejection. Every premise is derived
from the pinned bodies and their named contracts or is recorded as a trusted
boundary; no `sorryAx` and no unrecorded axiom.

```json
{
  "version": 2,
  "collector": "dag/newuidmap-execution",
  "base": "2f2fd9f",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "lake build && bash tests/checks/axioms.sh && bash tests/newuidmap/bridge/authorization/run.sh --axioms --nosorry && bash tests/frontend/semantics-coverage/run.sh --ladder",
  "interfaces": [
    {
      "id": "PIN2",
      "name": "pinned admission artifact and regeneration",
      "owner": "D2b",
      "surface": [
        "Sealean/C/Source/Admission/Pinned.lean",
        "tests/newuidmap/bridge/pinned"
      ]
    },
    {
      "id": "EXEC2",
      "name": "pinned typed execution boundary",
      "owner": "D2c",
      "surface": [
        "Sealean/Newuidmap/Bridge/Pilot.lean",
        "Sealean/Newuidmap/Bridge/Interface.lean",
        "Sealean/Newuidmap/Bridge/Pinned.lean"
      ]
    },
    {
      "id": "CONV3",
      "name": "conversion and formatter contracts",
      "owner": "D3a",
      "surface": [
        "Sealean/Newuidmap/Bridge/Conversion.lean",
        "Sealean/Newuidmap/Bridge/Serialization.lean"
      ]
    },
    {
      "id": "AUTH3",
      "name": "allocation, file lookup and backend contracts",
      "owner": "D3b",
      "surface": [
        "Sealean/Newuidmap/Bridge/Authorization.lean",
        "Sealean/Newuidmap/Bridge/Environment.lean"
      ]
    },
     {
       "id": "WRITE4",
       "name": "write-request theorem boundary",
       "owner": "D4",
       "surface": [
         "Sealean/Newuidmap/Bridge/Write.lean"
       ]
     },
     {
       "id": "FAIL1",
       "name": "defined failure paths and named exit contracts",
       "owner": "T1",
       "surface": [
         "Sealean/Newuidmap/Bridge/WriteRequest.lean",
         "tests/newuidmap/bridge/writereq"
       ]
     }
   ],
  "items": [
    {
      "id": "D1",
      "title": "Frame layout and rejection-path diagnosis",
      "outcome": "openFrame sizes frames by the cursor-alignment placement rule, covering parameter offsets, nested scope entry/exit and supported aggregate initialization extents; a kernel sizing bound holds over the selected function bodies; the imported have_sub_uids reaches its backend boundary and the unauthorized traversal reaches its defined refusal path; the rejection-path uninitializedRead is diagnosed separately and its fixture corrected.",
      "dependsOn": [],
      "ownedPaths": [
        "Sealean/C/Source/Admission",
        "Sealean/Newuidmap/Bridge/Authorization.lean",
        "tests/newuidmap/bridge/authorization",
        "docs/planning/newuidmap-semantics-authorization.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the cursor-aligned frame-layout function and its agreement with .decl placement",
        "the sizing bound over the selected bodies",
        "the corrected authorization rows and rejection-path diagnosis",
        "kernel receipt"
      ],
      "commit": "semantics: size frames by cursor-aligned layout"
    },
    {
      "id": "D2a",
      "title": "Tentative static globals and verifier reachability",
      "outcome": "File-scope tentative definitions are classified as globals and zero-initialised in the admission executor, so have_sub_uids reaches have_range and the singleton self-map branch; the authorization body rows record backend, self-map and refusal reachability without frame or uninitialised-read faults.",
      "dependsOn": [
        "D1"
      ],
      "ownedPaths": [
        "Sealean/C/Source/Admission/Check.lean",
        "Sealean/C/Source/Admission/Init.lean",
        "Sealean/C/Source/Admission/Exec.lean",
        "Sealean/C/Source/Admission/State.lean",
        "Sealean/C/Source/Admission/Tentative.lean",
        "Sealean/C/Source/Admission/Types.lean",
        "tests/newuidmap/bridge/authorization",
        "docs/planning/newuidmap-semantics-authorization.md"
      ],
      "order": 1,
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "tentative-global classification and zero-initialisation",
        "updated authorization rows reaching the backend, self-map and refusal branches",
        "kernel receipt"
      ],
      "commit": "semantics: allocate file-scope tentative globals"
    },
    {
      "id": "D2b",
      "title": "Pinned admission artifact and deterministic regeneration",
      "outcome": "One canonical typed admission artifact is committed and deterministically regenerated from the pinned source/configuration and recorded closure dumps, with its manifest digests bound to upstream source and configuration and its import/target-profile trust stated.",
      "dependsOn": [
        "D2a"
      ],
      "ownedPaths": [
        "Sealean/C/Source/Admission/Pinned.lean",
        "tests/newuidmap/bridge/pinned",
        "docs/planning/newuidmap-semantics-pinned.md"
      ],
      "order": 2,
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the canonical artifact and manifest digests bound to pinned source and configuration",
        "the deterministic regeneration check",
        "the stated import and target-profile trust",
        "kernel receipt"
      ],
      "commit": "semantics: pin the typed admission artifact"
    },
    {
      "id": "D2c",
      "title": "Pinned continuous witness",
      "outcome": "One continuous execution of the actual imported bodies runs from conversion through verification and formatting to an instrumented write request over the pinned artifact, with a genuine grant carrying distinct inside/outside fields and named contracts for external services; the witness trace and nonvacuity rows are checked.",
      "dependsOn": [
        "D2a",
        "D2b"
      ],
      "consumes": [
        "PIN2"
      ],
      "ownedPaths": [
        "Sealean/Newuidmap/Bridge/Pilot.lean",
        "Sealean/Newuidmap/Bridge/Interface.lean",
        "Sealean/Newuidmap/Bridge/Pinned.lean",
        "Sealean/C/Source/Admission/Eval.lean",
        "Sealean/C/Source/Admission/Exec.lean",
        "tests/newuidmap/bridge/pilot",
        "tests/newuidmap/bridge/pinned",
        "docs/planning/newuidmap-semantics-pilot.md"
      ],
      "order": 3,
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the continuous witness trace over the pinned artifact",
        "the genuine-grant inside/outside fixture",
        "the named external-service contracts",
        "kernel receipt"
      ],
      "commit": "semantics: run the pinned continuous witness"
    },
    {
      "id": "D3a",
      "title": "Conversion and formatter contracts",
      "outcome": "Conversion has an accepted grammar, bounds and return effects; exact decimal render bytes are specified for the selected formatter; both contracts are consumable by the pinned typed execution.",
      "dependsOn": [
        "D2c"
      ],
      "consumes": [
        "EXEC2"
      ],
      "ownedPaths": [
        "Sealean/Newuidmap/Bridge/Conversion.lean",
        "Sealean/Newuidmap/Bridge/Serialization.lean",
        "tests/newuidmap/bridge/conversion",
        "tests/newuidmap/bridge/serialization",
        "docs/planning/newuidmap-semantics-conversion.md",
        "docs/planning/newuidmap-semantics-serialization.md"
      ],
      "order": 2,
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the conversion grammar, bounds and return-effect contract",
        "the exact formatter byte contract",
        "the consumer-side checks over the pinned executor",
        "kernel receipt"
      ],
      "commit": "semantics: specify conversion and formatter contracts"
    },
    {
      "id": "D3b",
      "title": "Allocation, file lookup and verifier backend contracts",
      "outcome": "Allocation success and failure are modeled over valid initial heaps; file lookup has contracts over an admitted stable snapshot; the selected have_range loop is proved; the backend agreement consumed by the verifier is derived.",
      "dependsOn": [
        "D2c"
      ],
      "consumes": [
        "EXEC2"
      ],
      "ownedPaths": [
        "Sealean/Newuidmap/Bridge/Authorization.lean",
        "Sealean/Newuidmap/Bridge/Environment.lean",
        "tests/newuidmap/bridge/backend",
        "tests/newuidmap/bridge/environment",
        "docs/planning/newuidmap-semantics-environment.md",
        "docs/planning/newuidmap-semantics-backend.md"
      ],
      "order": 3,
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the allocation success/failure theory",
        "the stable-snapshot file-lookup contracts",
        "the have_range loop proof",
        "the derived backend agreement",
        "kernel receipt"
      ],
      "commit": "semantics: specify allocation and file contracts"
    },
    {
      "id": "D4",
      "title": "Write-request theorem over the pinned execution",
      "outcome": "For every admitted execution, a reached write request observes fd identity, length and bytes at the call boundary, carries one relation from the parsed mapping array to verifier and serializer input, and its bytes decode exactly to the verified list with every row authorized for the bound caller; the output has an initialized-prefix invariant; refusal and allocation exit issue no map-write request; termination/fault freedom is stated separately or bounded by fuel; nonvacuity witnesses cover a write request, a singleton self-map and a rejection.",
      "dependsOn": [
        "D3a",
        "D3b"
      ],
      "consumes": [
        "EXEC2",
        "CONV3",
        "AUTH3"
      ],
      "ownedPaths": [
        "Sealean/Newuidmap/Bridge/Write.lean",
        "Sealean/Newuidmap/Bridge/WriteRequest.lean",
        "tests/newuidmap/bridge/write",
        "tests/newuidmap/bridge/writereq",
        "docs/planning/newuidmap-semantics-write.md"
      ],
      "order": 4,
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the write-request theorem and its refusal/failure corollaries",
        "the initialized-prefix invariant",
        "the nonvacuity witnesses",
        "kernel receipt"
      ],
      "commit": "semantics: prove the write request over the pinned execution"
    },
    {
      "id": "D5",
      "title": "Relational reconciliation or direct-theorem boundary",
      "outcome": "Where a consumer needs the older relational statement, the transfer carries a relation on reachable blocks, permissions, pointer values and bytes plus a shared event observation, with executor-local frames, interned strings and reserved cells on the executor side and written-prefix events for write_full; otherwise the branch publishes the direct typed-semantics theorem with its trust boundary stated.",
      "dependsOn": [
        "D4"
      ],
      "consumes": [
        "WRITE4"
      ],
      "ownedPaths": [
        "Sealean/C/Source/Admission/Refinement.lean",
        "Sealean/Newuidmap/Refinement.lean",
        "Sealean/Newuidmap/RefinementPilot.lean",
        "Sealean/Newuidmap/Bridge/Publication.lean",
        "README.md",
        "AGENTS.md",
        "docs/newuidmap.md",
        "docs/planning/ROADMAP.md",
        "docs/planning/ROADMAP.newuidmap-semantics.md",
        "docs/planning/newuidmap-semantics-final.md",
        "docs/planning/newuidmap-semantics-pilot.md",
        "docs/planning/newuidmap-refinement-admission.md",
        "tests/newuidmap/refinement/admission/admission.contract.md"
      ],
      "order": 5,
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the strengthened transfer or the published direct-theorem boundary",
        "the written-prefix and event observations",
        "the record's revised exclusions and receipts",
        "kernel receipt"
      ],
       "commit": "semantics: publish the execution theorem boundary"
     },
     {
       "id": "T1",
       "title": "Defined failure paths and write_full failure reachability",
       "outcome": "Signed target conversion makes the pinned write_full failure arm reachable for a -1/EIO write row; refusal and allocation-refusal error reporting and exit are modeled through named extern contracts and exit boundaries rather than an unregistered undefinedValue oracle miss; pinned witnesses cover success, -1/EIO write failure, refusal, row-allocation failure and malformed-input refusal; the exercised paths have termination/fuel and definedness facts with no uninitializedRead, out-of-bounds, invalid pointer or undefinedValue fault.",
       "dependsOn": [],
       "ownedPaths": [
         "Sealean/C/Source/Admission/Eval.lean",
         "Sealean/C/Source/Admission/Exec.lean",
         "Sealean/Newuidmap/Bridge/WriteRequest.lean",
         "Sealean/Newuidmap/Bridge/Write.lean",
         "tests/newuidmap/bridge/writereq",
         "tests/newuidmap/bridge/write",
         "docs/planning/newuidmap-semantics-failure-paths.md",
         "docs/planning/newuidmap-semantics-write.md"
       ],
       "order": 6,
       "profile": "Assurance",
       "workflow": "lean-proof",
       "evidence": [
         "the signed conversion regression and pinned write_full failure-arm witness",
         "named error-report and exit extern contracts for refusal and allocation failure",
         "termination/fuel and definedness facts for success, refusal, allocation-failure and write-failure paths",
         "pinned witnesses for write success, write -1/EIO, refusal, row-allocation failure and malformed input",
         "kernel receipt and harness negative controls"
       ],
       "commit": "semantics: define failure paths and reach the write_full failure arm"
     },
     {
       "id": "T2",
       "title": "All-input totality and fault freedom of the pinned flow",
       "outcome": "For every input admitted by the pinned artifact and the named snapshot/profile/extern contracts, get_map_ranges, verify_ranges and write_mapping terminate under an explicit fuel bound and every execution returns or reaches a named non-returning exit boundary: no uninitializedRead, outOfBounds, invalidPointer, invalidCast, fellOffEnd or fuel-exhaustion fault on success, malformed-input, refusal, allocation-failure or write-failure paths; the theorem covers the full selected bodies rather than witnesses alone, with nonvacuity witnesses for each path.",
       "dependsOn": [
         "T1"
       ],
       "consumes": [
         "FAIL1"
       ],
       "ownedPaths": [
         "Sealean/Newuidmap/Bridge/Totality.lean",
         "tests/newuidmap/bridge/totality",
         "docs/planning/newuidmap-semantics-totality.md",
         "docs/planning/newuidmap-semantics-final.md"
       ],
       "order": 7,
       "profile": "Assurance",
       "workflow": "lean-proof",
       "evidence": [
         "the all-input totality and fault-freedom theorem over the pinned get_map_ranges, verify_ranges and write_mapping bodies",
         "the explicit termination/fuel bound and named-exit boundary",
         "malformed-input, refusal, allocation-failure and write-failure witnesses",
         "kernel receipt and harness negative controls"
       ],
       "commit": "semantics: prove totality and fault freedom of the pinned flow"
     }
   ]
 }
```
