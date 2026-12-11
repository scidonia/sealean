# Frontend translation fixtures

`units/` holds the checked-in preprocessed inputs and `oracle/` the decoded
Cabs fixture. Both directories' `manifest.tsv` record the bytes and sha256 the
harness and the differential rows rely on.

## Pinned values

- `units/json_parser.c.i`: 11,492 bytes, sha256
  `117f842af233faaf0cc3008e10240db28504ec40fc58ea5a2909063ff8631913`.
- `units/admitted.c.i`: 897 bytes, sha256
  `89063c6aa4653e63d6aeb80d39b2d29eea0993e83e59592cd03233cd3be0ea98`.
- `oracle/json_parser.cabs.json`: 1,155,455 bytes, sha256
  `0a471777631d7a204cfd78f6a43e0101b5ee54c3b8b8c4fc95dd9f33cb3864ee`.

A regeneration that moves any digest is a contract change, not a refresh.

## Regeneration

The `.i` is produced by preprocessing `c/json_parser.c` with the cpp vector
recorded in `docs/planning/lean-c-parser.md` section 2.1 in the oracle staging
layout (`repo` -> the repository, `prefix/lib/cerberus-lib/runtime` -> the
supplied runtime). The oracle fixture is produced by the C2-built OCaml driver
with the recipe in `docs/planning/cerberus-oracle.md` sections 3-4. Neither
step is part of `lake build` or `check.sh`; neither fetches anything.

The oracle fixture was produced from compact JSON. The digest of the pretty
JSON was not retained when the fixture was produced, so the oracle manifest
records only the compact fixture's bytes and sha256 and does not carry a
`pretty_sha256` column.
