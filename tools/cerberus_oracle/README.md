# Cerberus Cabs oracle bridge

A pinned, offline build of the OCaml Cerberus frontend and its `--cabs-json`
output for the six WAL and btree units this repository pins, with the runner
that writes those Cabs fixtures and the offline validator that checks them.

The oracle is a development reference, not a kernel component. Nothing here is
part of `lake build`, no Lean theorem depends on the oracle's output, and the
fixtures are the bridge's contract: an upstream change, a toolchain change or a
recipe change that moves their bytes is a contract change, not a refresh.

`docs/planning/cerberus-oracle.md` is the normative page. It records the pinned
source and toolchain, the five build transforms, the cpp boundary, the staging
layout that makes output path-independent, the fixture manifest, how
`CabsImport` consumes the fixtures, the trust boundary, the exact commands with
their exit statuses, and the six-unit and one-toolchain limits.

## Commands

Build the driver from the pinned source archive. No network is used: the input
is a local archive or checkout and the toolchain is a resolved nixpkgs
checkout.

```sh
bash tools/cerberus_oracle/build.sh \
    --tarball ARCHIVE.tar --work WORK --nixpkgs /path/to/nixpkgs
```

Check the source identity without building. The input is extracted to a
temporary directory outside the repository, the versions and pins are compared,
and nothing is written:

```sh
bash tools/cerberus_oracle/build.sh \
    --tarball ARCHIVE.tar --check-only --nixpkgs /path/to/nixpkgs
```

Produce the fixtures, or verify the tracked ones without writing. Both
commands need the pinned `gcc` on `PATH`: the driver spawns the cpp vector's
`gcc`, so `run.sh` requires it and exits 2 naming it when absent instead of
falling back to a host compiler. The build's toolchain is the closure
`build.sh` resolves from `--nixpkgs`; the validator needs no toolchain.

```sh
bash tools/cerberus_oracle/run.sh \
    --binary WORK/src/_build/default/backend/driver/main.exe \
    --runtime WORK/src/runtime --repo . --out tests/oracle/cabs
bash tools/cerberus_oracle/run.sh \
    --binary WORK/src/_build/default/backend/driver/main.exe \
    --runtime WORK/src/runtime --repo . --verify
```

Validate the tracked fixtures offline, with a negative control:

```sh
bash tools/cerberus_oracle/check.sh --dir tests/oracle/cabs
bash tools/cerberus_oracle/check.sh --dir tests/oracle/cabs --negative
```

`build.sh` exits 0 when every row passed, 1 when a build step failed, and 2 on
a usage error, a version mismatch or a source-identity mismatch. The other two
scripts use the same convention; `--help` prints each interface.

## Pins

`pins.tsv` records the digest of each source file the build input must carry,
the digest of the two `lean_frontend` files the slice excludes by design (fork
identity, checked when the supplied input carries them and counted when it does
not), the digest of the filtered unpatched tree, and the digest of `run.sh`
itself, so an edited runner makes the tracked fixtures stale. `versions.tsv`
records the toolchain and OCaml library versions the recipe is pinned to.
`--check-only` compares both, and the full build performs the same comparison
before it patches anything.
