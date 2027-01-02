# Parquet INT32 verification with Open CTT and Iris-Lean

This roadmap is the first deliverable of
[`scidonia/sealean#23`](https://github.com/scidonia/sealean/issues/23). It
builds the source-bound PLAIN INT32 decoder for the existing Parquet example,
with a backend-independent specification, independent SeaLean/native Open CTT
and Iris-Lean proof routes, and a frozen replacement client.

The existing `experiments/parquet` reader and specification remain the
reference. The new work lives in three downstream Lake packages so the two
proof routes share source, specification and decoding lemmas without either
route importing the other's final proof:

- `experiments/parquet-proof/` — shared Parquet INT32 specification, C source
  binding and client statement, with no Open CTT or Iris final proof;
- `experiments/parquet-open-ctt/` — the Open CTT public type, native SeaLean
  realisation and decoder/client proof;
- `experiments/parquet-iris/` — the independent Iris-Lean `TWPFor` and
  adequacy proof of the same decoder/client obligations.

The first milestone stops at the decoder result and its frozen client. The
issue's Milestone 2 extraction and Milestone 3 relation extension remain
follow-on work after the reusable C adapter decisions made here.

## Items

| Item | Outcome |
| --- | --- |
| `P1` | Three pinned downstream packages, package probes, import audit and recorded Open CTT/spec-transport compatibility. |
| `P2` | Backend-independent INT32 decoder specification, public domain, totality and uniqueness, exact values, consumption and rejection facts. |
| `P3` | SeaLean source binding of `read_u32_le` and the `TYPE_INT32` path of `decode_plain_values`, with preservation and disjoint-frame obligations. |
| `P4` | Open CTT public type and native SeaLean realisation of the INT32 decoder and its resource contract. |
| `P5` | Independent Iris-Lean `TWPFor`/adequacy proof of the same decoder obligations. |
| `P6` | Frozen negative-counting client, paired-loop replacement, common `Same` derivation and wrong-endian/missing-tail/out-of-frame controls. |
| `P7` | Clean replay, import audit, theorem/axiom inventory and evidence record for the first milestone. |

## Reproducible commands

The shared package and both proof packages are typechecked on a remote worker
with the repository's pinned Lean 4.35.0 toolchain. The root package remains
independent of these experiments; its existing gate is:

```bash
nix develop "path:$PWD" -c bash -c 'lake build SealeanAll && bash tests/checks/axioms.sh'
```

The item leads record the exact package build, replay, digest and axiom
commands in their evidence and journal.

```json
{
  "version": 2,
  "collector": "dag/parquet-open-ctt",
  "base": "3d0accf74004cf4d43329279f6924513f62563f5",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "nix develop \"path:$PWD\" -c bash -c 'lake build SealeanAll && bash tests/checks/axioms.sh'",
  "interfaces": [
    {
      "id": "PARQUET-INT32-SPEC",
      "name": "backend-independent Parquet INT32 decoder specification and domain",
      "owner": "P2",
      "surface": [
        "experiments/parquet/ParquetSpec/Int32Spec.lean"
      ]
    },
    {
      "id": "PARQUET-SOURCE-BINDING",
      "name": "SeaLean C source binding for read_u32_le and TYPE_INT32 decode_plain_values",
      "owner": "P3",
      "surface": [
        "experiments/parquet-proof/ParquetProof/SourceBinding.lean"
      ]
    },
    {
      "id": "PARQUET-OPENCTT-DECODER",
      "name": "Open CTT public decoder type and native SeaLean realisation",
      "owner": "P4",
      "surface": [
        "experiments/parquet-open-ctt/ParquetOpenCTT/Decoder.lean"
      ]
    },
    {
      "id": "PARQUET-IRIS-DECODER",
      "name": "Iris-Lean TWPFor and adequacy decoder proof",
      "owner": "P5",
      "surface": [
        "experiments/parquet-iris/ParquetIris/Decoder.lean"
      ]
    },
    {
      "id": "PARQUET-CLIENT",
      "name": "frozen decoder client statement, replacement and controls",
      "owner": "P6",
      "surface": [
        "experiments/parquet-proof/ParquetProof/ClientSpec.lean",
        "experiments/parquet-open-ctt/ParquetOpenCTT/Client.lean",
        "experiments/parquet-iris/ParquetIris/Client.lean"
      ]
    }
  ],
  "settlements": [],
  "items": [
    {
      "id": "P1",
      "title": "Downstream Parquet verification packages, pins and probes",
      "outcome": "The shared `experiments/parquet-proof`, Open CTT `experiments/parquet-open-ctt` and independent Iris `experiments/parquet-iris` Lake packages exist with Lean 4.35.0, path dependencies on SeaLean and `experiments/parquet`, pinned Open CTT and iris-lean revisions, and package probes that record exact imported types and axiom dependencies. An import-audit script reports the complete package closure; the root `lake build SealeanAll` remains unchanged; Open CTT and spec-transport compatibility pins and a replayable probe are recorded.",
      "dependsOn": [],
      "ownedPaths": [
        "experiments/parquet-proof/lean-toolchain",
        "experiments/parquet-proof/lakefile.toml",
        "experiments/parquet-proof/lake-manifest.json",
        "experiments/parquet-proof/ParquetProof/PackageProbe.lean",
        "experiments/parquet-proof/scripts/package_probe.sh",
        "experiments/parquet-proof/scripts/import_audit.sh",
        "experiments/parquet-open-ctt/lean-toolchain",
        "experiments/parquet-open-ctt/lakefile.toml",
        "experiments/parquet-open-ctt/lake-manifest.json",
        "experiments/parquet-open-ctt/ParquetOpenCTT/PackageProbe.lean",
        "experiments/parquet-iris/lean-toolchain",
        "experiments/parquet-iris/lakefile.toml",
        "experiments/parquet-iris/lake-manifest.json",
        "experiments/parquet-iris/ParquetIris/PackageProbe.lean",
        "docs/planning/views/parquet-open-ctt/package.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "all three Lake manifests resolve against Lean 4.35.0 and their pinned dependencies",
        "the package probes compile and record exact imported types and axiom dependencies",
        "`scripts/import_audit.sh` reports the complete package closures and the expected independence boundary",
        "the recorded Open CTT revision and spec-transport compatibility note are reproducible at the recorded commands",
        "root `lake build SealeanAll` succeeds with no new root dependency"
      ],
      "commit": "parquet: add pinned verification packages and probes"
    },
    {
      "id": "P2",
      "title": "Backend-independent INT32 decoder specification and domain",
      "outcome": "The abstract Parquet INT32 inputs, admissible domain, concrete byte representations and public `decodeInt32s` decoder are specified once in the shared package. The specification proves domain coverage, existence of a successful outcome from totality, uniqueness of decoded observations, exact ordered signed values, output tags, `4 * count` consumed bytes and untouched input suffix for valid counts and sufficient data, including zero count, both signed extremes and trailing bytes; negative or excessive counts and truncated input are rejected without output or `consumed` mutation, with reachable success and rejection states and a frozen public test domain.",
      "dependsOn": [],
      "ownedPaths": [
        "experiments/parquet/ParquetSpec/Int32Spec.lean",
        "experiments/parquet/ParquetSpec/Int32Examples.lean",
        "docs/planning/views/parquet-open-ctt/int32-spec.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "`cd experiments/parquet && lake build ParquetSpec.Int32Spec` succeeds under the pinned toolchain",
        "kernel-checked coverage, totality/existence and uniqueness theorems for the public decoder observation",
        "kernel-checked exact value, consumed-bytes, suffix, zero-count, signed-extreme and trailing-bytes theorems",
        "kernel-checked rejection theorems with no output or `consumed` mutation, plus reachable success and rejection witnesses",
        "the public test domain and differential expectations are frozen in the documentation",
        "`#print axioms` report within `propext`, `Classical.choice`, `Quot.sound` with no `sorryAx`"
      ],
      "commit": "parquet: specify the bounded INT32 decoder and domain"
    },
    {
      "id": "P3",
      "title": "SeaLean source binding for read_u32_le and TYPE_INT32 decoding",
      "outcome": "The actual `read_u32_le` helper and the `TYPE_INT32` path of `decode_plain_values` in `experiments/parquet/c/parquet_read.c` are bound to SeaLean source execution. The binding proves agreement with `ParquetSpec.readU32LE`, input preservation and disjoint-frame preservation for every readable four-byte prefix where the caller establishes the length check, and covers `signed_from_u32`, output initialisation and `consumed` without hidden assumptions; any helper extraction is used at the call site. Remaining frontend, layout or external-call assumptions are explicitly recorded, and the existing C reader differential checks remain unchanged or stronger.",
      "dependsOn": [
        "P1",
        "P2"
      ],
      "consumes": [
        "PARQUET-INT32-SPEC"
      ],
      "ownedPaths": [
        "experiments/parquet-proof/ParquetProof/SourceBinding.lean",
        "experiments/parquet-proof/ParquetProof/SourceFacts.lean",
        "experiments/parquet/c/parquet_read.c",
        "experiments/parquet/c/parquet.h",
        "experiments/parquet/scripts/check.sh",
        "docs/planning/views/parquet-open-ctt/source-binding.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "`lake build ParquetProof.SourceBinding` succeeds under the pinned toolchain",
        "kernel-checked `read_u32_le` agreement, input preservation and disjoint-frame theorem from a caller-established length check",
        "kernel-checked `TYPE_INT32` path theorem covering `signed_from_u32`, output initialisation and `consumed`",
        "the actual C source path and any extracted helper call site are identified in the evidence",
        "the existing Parquet C differential check passes unchanged or with a stronger recorded mutant control",
        "remaining frontend, layout and external-call assumptions are listed explicitly",
        "`#print axioms` report within `propext`, `Classical.choice`, `Quot.sound` with no `sorryAx`"
      ],
      "commit": "parquet: bind read_u32_le and INT32 source decoding"
    },
    {
      "id": "P4",
      "title": "Open CTT decoder realisation from native SeaLean rules",
      "outcome": "The Open CTT package defines the public Parquet INT32 decoder type, its membership/realisation observation and resource obligation, and derives the same Open CTT judgement from the native SeaLean rules over the shared source binding, specification and decoding lemmas. It reuses the useful C-specific parts of `Compare.CTT` without introducing a second generic PER theory, records the public observation policy and resource contract, and exposes the exact theorem needed by the client and by the Iris correspondence.",
      "dependsOn": [
        "P2",
        "P3"
      ],
      "consumes": [
        "PARQUET-INT32-SPEC",
        "PARQUET-SOURCE-BINDING"
      ],
      "ownedPaths": [
        "experiments/parquet-open-ctt/ParquetOpenCTT/Decoder.lean",
        "experiments/parquet-open-ctt/ParquetOpenCTT/Realisation.lean",
        "docs/planning/views/parquet-open-ctt/open-ctt-decoder.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "`lake build ParquetOpenCTT.Decoder ParquetOpenCTT.Realisation` succeeds",
        "the public Open CTT type, observation policy and resource contract are defined once",
        "the native SeaLean rule derivation reaches the exact public Open CTT judgement",
        "no new generic PER theory is introduced; any adapted `Compare.CTT` dependency is recorded",
        "the decoder theorem has a non-vacuity witness and the recorded reachable success/rejection states",
        "`#print axioms` report within `propext`, `Classical.choice`, `Quot.sound` with no `sorryAx`"
      ],
      "commit": "parquet: derive Open CTT INT32 decoder realisation"
    },
    {
      "id": "P5",
      "title": "Independent Iris-Lean decoder proof and adequacy",
      "outcome": "The independent `experiments/parquet-iris` package proves the same public Parquet INT32 decoder behaviour and resource obligations through upstream Iris-Lean `TWPFor` and adequacy. It shares only the source binding, specification and decoding lemmas from `parquet-proof`; it does not import `ParquetOpenCTT` or any Open CTT final proof. The package records the exact Iris theorem, observation/adequacy bridge, assumptions and axiom report, and exhibits the same reachable success and rejection states.",
      "dependsOn": [
        "P2",
        "P3"
      ],
      "consumes": [
        "PARQUET-INT32-SPEC",
        "PARQUET-SOURCE-BINDING"
      ],
      "ownedPaths": [
        "experiments/parquet-iris/ParquetIris/Decoder.lean",
        "experiments/parquet-iris/ParquetIris/Adequacy.lean",
        "docs/planning/views/parquet-open-ctt/iris-decoder.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "`lake build ParquetIris.Decoder ParquetIris.Adequacy` succeeds",
        "the `TWPFor` theorem and adequacy bridge establish the same public decoder behaviour and resource contract as `PARQUET-INT32-SPEC`",
        "the import audit proves no dependency on `ParquetOpenCTT` or another backend's final proof",
        "the reachable success and rejection witnesses are recorded",
        "`#print axioms` report within `propext`, `Classical.choice`, `Quot.sound` with no `sorryAx`"
      ],
      "commit": "parquet: prove INT32 decoder through Iris-Lean adequacy"
    },
    {
      "id": "P6",
      "title": "Frozen INT32 client, paired replacement and mutation controls",
      "outcome": "A client that counts negative decoded values is specified once and verified against the abstract decoder, initially over a scalar loop and then over a paired loop with an explicit odd tail. The client proof is frozen once and reused unchanged after replacement; `OpenCTT.Same` is derived through common realisation, and the ledger records that the Iris route establishes the same client behaviour. A wrong-endian decoder mutant, a missing odd-tail loop mutant and an out-of-frame write are rejected at named controls, with their failure classes distinguished from setup failures and timeouts.",
      "dependsOn": [
        "P4",
        "P5"
      ],
      "consumes": [
        "PARQUET-INT32-SPEC",
        "PARQUET-SOURCE-BINDING",
        "PARQUET-OPENCTT-DECODER",
        "PARQUET-IRIS-DECODER"
      ],
      "ownedPaths": [
        "experiments/parquet-proof/ParquetProof/ClientSpec.lean",
        "experiments/parquet-open-ctt/ParquetOpenCTT/Client.lean",
        "experiments/parquet-open-ctt/ParquetOpenCTT/ClientReplacement.lean",
        "experiments/parquet-iris/ParquetIris/Client.lean",
        "experiments/parquet/c/int32_client.c",
        "experiments/parquet-proof/scripts/client_check.sh",
        "docs/planning/views/parquet-open-ctt/client.md"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "the client public specification and its initial scalar proof are frozen with recorded hashes",
        "the paired-loop replacement proves the same client theorem without changing the frozen client statement",
        "`OpenCTT.Same` is derived through common realisation and the Iris route establishes the matching client observation",
        "the wrong-endian, missing-odd-tail and out-of-frame-write mutants fail at their named controls",
        "the client source, test commands, digests, axiom reports and non-vacuity witnesses are recorded",
        "`#print axioms` reports within `propext`, `Classical.choice`, `Quot.sound` with no `sorryAx`"
      ],
      "commit": "parquet: verify and freeze the INT32 negative-count client"
    },
    {
      "id": "P7",
      "title": "Milestone 1 replay, import audit and evidence record",
      "outcome": "A clean replay script and recorded evidence package demonstrate the first deliverable on the settled tree: exact theorem statements, source and specification digests, clean build and replay commands, axiom reports, independent differential and negative-control results, and the import audit showing that neither proof route depends on the other's final proof. Shared infrastructure is reported separately from backend-specific proof effort, and the record explicitly states that this milestone establishes the decoder result only.",
      "dependsOn": [
        "P4",
        "P5",
        "P6"
      ],
      "consumes": [
        "PARQUET-CLIENT"
      ],
      "ownedPaths": [
        "experiments/parquet-proof/scripts/replay.sh",
        "experiments/parquet-proof/evidence/",
        "docs/planning/views/parquet-open-ctt/milestone1.md"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "clean replay commands reproduce both proof-route builds and the client/differential checks on the final tree",
        "source, package, theorem and script digests are recorded with the exact commands",
        "the axiom inventory and negative-control outcomes are recorded for each route",
        "the import audit shows `parquet-iris` does not import `ParquetOpenCTT` and `parquet-open-ctt` does not import Iris final proofs",
        "the report separates shared infrastructure from each backend's marginal proof effort and states the decoder-only limit"
      ],
      "commit": "parquet: record milestone 1 replay and evidence"
    }
  ]
}
```
