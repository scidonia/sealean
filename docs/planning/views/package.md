# Comparison package: pins, probe and import audit

`experiments/compare/` is the isolated downstream Lake package for the CTT and
Iris/ReLoC comparison views. It depends on the root SeaLean package by path
(`Sealean` at `../..`) and on `iris-lean` at tag `v4.35.0`. It is outside the
root build: the root `lakefile.toml` has no `[[require]]` entries, the root
`lake-manifest.json` has `packages == []`, and the root toolchain and build
remain unchanged. The package carries its own toolchain file, Lake package
file, committed manifest, compile probe and audit scripts.

## Layout

- `experiments/compare/lean-toolchain` — declares
  `leanprover/lean4:v4.35.0`, byte-identical to the root `lean-toolchain`.
- `experiments/compare/lakefile.toml` — package `compare` with default target
  `Compare`; the `Compare` library has `globs = ["Compare.+"]`; requires
  `Sealean` at path `../..` and `iris` from git.
- `experiments/compare/lake-manifest.json` — the committed lock; sha256
  `7b9152767949da1def576c5bab7cf5c438e0eead18e032402cf874fd4ca48135`.
- `experiments/compare/Compare/Shared/PackageProbe.lean` — imports six Iris
  `ProgramLogic` modules and issues 23 `#check @…` and 9 `#print axioms`
  commands.
- `experiments/compare/scripts/probe.sh` — emits the environment and probe
  record as one JSON object on stdout.
- `experiments/compare/scripts/import_audit.sh` — emits the import closure,
  per-module namespaces and namespace index as one JSON object on stdout.
- `experiments/compare/.lake/` — ignored build state holding materialized
  checkouts under `.lake/packages/{iris,Qq,batteries}` and compiled outputs;
  nothing under `.lake/` is committed. The root `.gitignore` ignores `.lake/`.

## Toolchain and dependency pins

Both `lean-toolchain` files declare exactly `leanprover/lean4:v4.35.0`. The
pinned toolchain reports `Lean (version 4.35.0, x86_64-unknown-linux-gnu,
commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)` and `Lake version
5.0.0-src+eb6cafb (Lean version 4.35.0)`.

| Package | Requirement | Input | Subdirectory | Resolved commit |
| --- | --- | --- | --- | --- |
| `Sealean` | path `../..` | root package | — | — |
| `iris` | git `https://github.com/leanprover-community/iris-lean.git` | `v4.35.0` | `Iris` | `9a4ae0df7ea421267d6cbed9496a3845dd14e1e1` |
| `batteries` | transitive from `iris` (`inherited: true`) | `v4.35.0` | — | `66e469188fe07963e5cf666c7d4433f45b8131c5` |
| `Qq` | transitive from `iris` (`inherited: true`) | `v4.35.0` | — | `dce0ad79c486cb1fb504af04f953c3466b0c6db8` |

The package require in `lakefile.toml` is `rev = "v4.35.0"` with
`git.subDir = "Iris"`; the manifest records that tag as `inputRev` and the
commit above as `rev`. `batteries` and `Qq` are transitive from the `iris`
package at the same tag and have no explicit require in
`experiments/compare/lakefile.toml`. The root manifest has sha256
`ef8c11aea8bcc8d8ebaa2c21a37eff892d0846635d5e816efe5470c58d3c13c6`.
The package manifest is committed and is never rewritten by the build or the
scripts; `probe.sh` checks its sha256 before and after `lake build`.

## Materialization and verification

From the repository root, the first build fetches the manifest-pinned
checkouts into `experiments/compare/.lake/packages/` and elaborates the probe:

```sh
nix develop "path:$PWD" -c bash -c 'cd experiments/compare && lake build Compare.Shared.PackageProbe'
```

Once the checkouts are materialized, the two verification scripts read the
local checkouts and committed manifest and need no network:

```sh
nix develop "path:$PWD" -c bash experiments/compare/scripts/probe.sh
nix develop "path:$PWD" -c bash experiments/compare/scripts/import_audit.sh
```

Each script emits exactly one JSON object (`"schema": 1`) on stdout and exits
zero only when its checks pass; errors go to stderr with a nonzero exit. The
root flake shell hook prints one banner line,
`sealean: Lean (version 4.35.0, ...)`, to stdout before command output, so a
consumer should skip at most one leading line beginning `sealean: ` before
parsing JSON. The scripts themselves write only their JSON object to stdout;
`probe.sh` sends `lake build` output to stderr. `import_audit.sh` fails with a
clear message when the package checkouts are absent.

`probe.sh` verifies both toolchain files, the Lean version (`4.35.0`) and
non-empty Lake version output, the manifest entries for `iris`, `Qq` and
`batteries`, each checkout's `HEAD` against its manifest revision, the
`Sealean` path require (`../..` resolving to the repository root), the root
`name = "Sealean"` declaration, zero root `[[require]]` entries, zero root
manifest packages, the probe source's imports and check lists, successful build
and elaboration (`probe.build_exit: 0`, `probe.elab_exit: 0`), and an unchanged
package manifest sha256. Its JSON records `package_root`, `repo_root`,
`toolchain_declared`, `root_toolchain_declared`, `lean_version`,
`lake_version`, `manifest_sha256`,
`root_manifest_sha256`, `root_manifest_packages` (`0`),
`root_lakefile_requires` (`0`), `sealean`, `pins` (for each package:
`input_rev`, `subdir`, `expected_rev`, `manifest_rev`, `checkout_rev`) and
`probe` (module, imports, type checks, axiom checks, build and elaboration
exits, and normalized output), with absolute `package_root` and `repo_root`.

## Compile probe

`Compare/Shared/PackageProbe.lean` imports six Iris `ProgramLogic` modules, in
source order:

- `Iris.ProgramLogic.Language`
- `Iris.ProgramLogic.WeakestPre`
- `Iris.ProgramLogic.TotalWeakestPre`
- `Iris.ProgramLogic.Adequacy`
- `Iris.ProgramLogic.TotalAdequacy`
- `Iris.ProgramLogic.Atomic`

The JSON `probe.imports` list is these six names sorted. The probe itself
imports no SeaLean module.

The 23 `#check @…` declarations, in probe source order, are
`Iris.ProgramLogic.Language`, `Iris.ProgramLogic.PrimStep`,
`Iris.ProgramLogic.ToVal`, `Iris.ProgramLogic.PrimStep.NotStuck`,
`Iris.ProgramLogic.Language.val_stuck`, `Iris.StateInterp`,
`Iris.IrisGS_gen`, `Iris.wp.pre`, `Iris.wp_unfold`, `Iris.twp.unfold`,
`Iris.twp.induction`, `Iris.twp.value_fupd'`,
`Iris.ProgramLogic.wp_step`, `Iris.ProgramLogic.wptp`,
`Iris.ProgramLogic.wp_not_stuck`,
`Iris.ProgramLogic.wp_strong_adequacy_gen`,
`Iris.ProgramLogic.wp_strong_adequacy`,
`Iris.ProgramLogic.wp_adequacy_gen`, `Iris.ProgramLogic.wp_adequacy`,
`Iris.ProgramLogic.twptp.unfold`, `Iris.ProgramLogic.twp_total`,
`Iris.atomic_wp`, `Iris.atomic_wp_seq`.

The 9 `#print axioms` declarations, in probe source order, are
`Iris.wp_unfold`, `Iris.twp.unfold`, `Iris.twp.induction`,
`Iris.twp.value_fupd'`, `Iris.ProgramLogic.wp_not_stuck`,
`Iris.ProgramLogic.wp_strong_adequacy_gen`,
`Iris.ProgramLogic.wp_adequacy_gen`, `Iris.ProgramLogic.twp_total`,
`Iris.atomic_wp_seq`.

`probe.output` has 32 entries in source order: the 23 `#check` type blocks
followed by the 9 `#print axioms` blocks. Each type check uses `#check @` in
the probe source so binders are explicit, and its entry records the complete
elaborated type printed by Lean; Lean may wrap a diagnostic across lines, and
`probe.sh` joins continuation lines with single spaces while leaving the type
tokens exact. All nine axiom reports are exactly
`'<Name>' depends on axioms: [propext, Classical.choice, Quot.sound]`, with no
`sorryAx`. This probe records the pinned import surface's declaration types
and axiom dependencies; it proves no SeaLean statement.

## Import and namespace audit

`import_audit.sh` takes the six probe imports as its roots and checks that the
probe source still names exactly those six modules. It resolves module names
to source files under the materialized checkouts (`Iris` to `iris`, `Batteries`
to `batteries`, `Qq` to `Qq`, with fallback across the three), walks literal
`import` lines (including `public` and `meta` prefixes) transitively, and
records sorted unique imports and literal `namespace <Name>` declarations per
module. An unresolvable import whose first segment is `Init`, `Std`, `Lean` or
`Lake` is recorded as a `lean4` leaf with `path: null`, no imports and no
namespaces; any other unresolvable import is recorded in `unresolved` and makes
the script exit nonzero. `namespace_index` maps each namespace literal to its
sorted unique module list; `modules` entries carry `module`, `package`, `path`,
`namespaces` and `imports`.

The observed audit has roots `Iris.ProgramLogic.Adequacy`,
`Iris.ProgramLogic.Atomic`, `Iris.ProgramLogic.Language`,
`Iris.ProgramLogic.TotalAdequacy`, `Iris.ProgramLogic.TotalWeakestPre` and
`Iris.ProgramLogic.WeakestPre`, and a closure of 264 modules:
`iris` 188, `batteries` 19, `Qq` 14 and `lean4` 43.
`packages_in_closure` is `["Qq", "batteries", "iris", "lean4"]` and
`unresolved` is `[]`. The `modules` list has one entry per closure module in
the same sorted order; non-`lean4` entries carry repository-relative paths
under `experiments/compare/.lake/packages/` and each of their imports is in
the closure. The JSON also records absolute `package_root` and `repo_root`
paths and the manifest revisions in `pins`.

The namespace index has 139 keys. `Iris.ProgramLogic` maps to
`["Iris.ProgramLogic.Adequacy", "Iris.ProgramLogic.Language",
"Iris.ProgramLogic.TotalAdequacy"]`. The `Qq` key is present with its nine
module entries (`Qq.AssertInstancesCommute`, `Qq.Commands`, `Qq.Delab`,
`Qq.Macro`, `Qq.Match`, `Qq.MatchImpl`, `Qq.MetaM`, `Qq.SortLocalDecls`,
`Qq.Typ`). The keys `Batteries`, `Batteries.Tactic.Alias`,
`Batteries.Tactic.Lint` and `Batteries.Util` are present, and
`Batteries.Data.List.Lemmas` is in the closure under `batteries` with
namespace `List` (source path
`experiments/compare/.lake/packages/batteries/Batteries/Data/List/Lemmas.lean`).
The audit JSON `pins` records the manifest revisions of `iris`, `Qq` and
`batteries`.

## Root unchanged invariant

The comparison package does not alter the root package:
`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `Sealean/**`,
`tests/checks/axioms.sh` and `AGENTS.md` are byte-unchanged from commit
`fa226c651a95ad213538c32500ac8b8e756affa0`. The root `lakefile.toml` still has
zero `[[require]]` entries and the root `lake-manifest.json` still has
`packages == []`; `probe.sh` rechecks both counts on every invocation and
reports `root_lakefile_requires: 0` and `root_manifest_packages: 0`. The root
build and checks remain:

```sh
nix develop "path:$PWD" -c lake build SealeanAll
nix develop "path:$PWD" -c bash tests/checks/axioms.sh
```

Bare `lake build` builds the default `SealeanAll` target, and the axiom check
re-elaborates `Sealean/Checks.lean` and enforces the allowed axiom set. The
comparison package's build and its two scripts are separate from these root
commands and are not part of the root build.
