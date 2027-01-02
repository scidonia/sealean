# Parquet verification packages: pins, probes and import audit

## Purpose and independence boundary

The first milestone organises the downstream verification work in three Lake
packages under `experiments/`. All three depend by path on the root SeaLean
package (`Sealean` at `../..`) and on the reference spec package in
`experiments/parquet` (`«parquet-spec»` at `../parquet`):

- `experiments/parquet-proof` (`parquet-proof`, library `ParquetProof`) is the
  shared specification and source-binding package. It imports neither Open CTT
  nor Iris-Lean.
- `experiments/parquet-open-ctt` (`parquet-open-ctt`, library
  `ParquetOpenCTT`) is the Open CTT package. It depends on `parquet-proof`,
  Open CTT and `experiments/parquet`, and imports no Iris-Lean module.
- `experiments/parquet-iris` (`parquet-iris`, library `ParquetIris`) is the
  independent Iris-Lean package. It depends on `parquet-proof`,
  `experiments/parquet` and `iris-lean` with its transitive `batteries` and
  `Qq` dependencies, and imports neither Open CTT nor `ParquetOpenCTT`.

The root package stays independent of these experiments: its `lean-toolchain`,
`lakefile.toml` (zero `[[require]]` entries), `lake-manifest.json`
(`packages == []`), `Sealean/**`, `tests/checks/axioms.sh`, `AGENTS.md` and
`experiments/parquet/**` are byte-unchanged from base
`5248ac4e2e2f767170611d5434323c4b1339c25c`.

## Layout

- `experiments/parquet-proof/lean-toolchain` — declares
  `leanprover/lean4:v4.35.0`, byte-identical to the root `lean-toolchain`.
- `experiments/parquet-proof/lakefile.toml` — package `parquet-proof`, default
  target `ParquetProof`; library `ParquetProof` with `globs = ["ParquetProof.+"]`;
  path requires `Sealean` (`../..`) and `parquet-spec` (`../parquet`); no git
  requirement.
- `experiments/parquet-proof/lake-manifest.json` — committed Lake 1.3.0
  manifest; sha256
  `e321e8bc7756f9967e494858a0c56a0eb3fc31d17a221be788422b764dafc17c`.
- `experiments/parquet-proof/ParquetProof/PackageProbe.lean` — compile probe
  for the shared surface.
- `experiments/parquet-proof/scripts/package_probe.sh` — multi-package probe
  and pin check; emits one schema-1 JSON object on stdout.
- `experiments/parquet-proof/scripts/import_audit.sh` — multi-package import
  closure and independence audit; emits one schema-1 JSON object on stdout.
- `experiments/parquet-open-ctt/lean-toolchain` — declares
  `leanprover/lean4:v4.35.0`, byte-identical to the root `lean-toolchain`.
- `experiments/parquet-open-ctt/lakefile.toml` — package `parquet-open-ctt`,
  default target `ParquetOpenCTT`; library `ParquetOpenCTT` with
  `globs = ["ParquetOpenCTT.+"]`; path requires `Sealean` (`../..`),
  `parquet-spec` (`../parquet`) and `parquet-proof` (`../parquet-proof`); git
  require `OpenCTT` at full commit
  `58d445b7469913c673e4e27bffc90517210e381e`.
- `experiments/parquet-open-ctt/lake-manifest.json` — committed Lake 1.3.0
  manifest; sha256
  `24d24820340184167498883a9ebcd2227deaa83752bf573af6b7d97af78e0583`.
- `experiments/parquet-open-ctt/ParquetOpenCTT/PackageProbe.lean` — compile
  probe for the Open CTT and shared surface.
- `experiments/parquet-iris/lean-toolchain` — declares
  `leanprover/lean4:v4.35.0`, byte-identical to the root `lean-toolchain`.
- `experiments/parquet-iris/lakefile.toml` — package `parquet-iris`, default
  target `ParquetIris`; library `ParquetIris` with
  `globs = ["ParquetIris.+"]`; path requires `Sealean` (`../..`),
  `parquet-spec` (`../parquet`) and `parquet-proof` (`../parquet-proof`); git
  require `iris` at tag `v4.35.0`, `git.subDir = "Iris"`.
- `experiments/parquet-iris/lake-manifest.json` — committed Lake 1.3.0
  manifest; sha256
  `0a5e256517080a332eb8f38f2fb2835f564c50eab7d1cb509253484de308daba`.
- `experiments/parquet-iris/ParquetIris/PackageProbe.lean` — compile probe for
  the Iris program-logic and shared surface.

Each package keeps ignored build state under its `.lake/` directory:
materialized dependency checkouts under `.lake/packages/` (`OpenCTT` for
`parquet-open-ctt`; `iris`, `batteries` and `Qq` for `parquet-iris`) and
compiled outputs. Nothing under `.lake/` is committed; the root `.gitignore`
ignores `.lake/`.

## Toolchain, dependency pins and manifests

All four `lean-toolchain` files declare exactly
`leanprover/lean4:v4.35.0`. On the remote build lane the pinned toolchain
reported:

```text
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
Lake version 5.0.0-src+eb6cafb (Lean version 4.35.0)
```

| Package | Requirement | Input | Subdirectory | Resolved commit |
| --- | --- | --- | --- | --- |
| `Sealean` | path `../..` | root package | — | — |
| `«parquet-spec»` | path `../parquet` | `experiments/parquet` | — | — |
| `«parquet-proof»` | path `../parquet-proof` | `experiments/parquet-proof` | — | — |
| `OpenCTT` | git `https://github.com/scidonia/open-ctt` | full commit `58d445b7469913c673e4e27bffc90517210e381e` | — | `58d445b7469913c673e4e27bffc90517210e381e` |
| `iris` | git `https://github.com/leanprover-community/iris-lean.git` | `v4.35.0` | `Iris` | `9a4ae0df7ea421267d6cbed9496a3845dd14e1e1` |
| `batteries` | transitive from `iris` (`inherited: true`) | `v4.35.0` | — | `66e469188fe07963e5cf666c7d4433f45b8131c5` |
| `Qq` | transitive from `iris` (`inherited: true`) | `v4.35.0` | — | `dce0ad79c486cb1fb504af04f953c3466b0c6db8` |

`parquet-proof` has no git requirement, and its manifest has exactly the
`Sealean` and `«parquet-spec»` entries. `parquet-open-ctt` has exactly the
`Sealean`, `«parquet-spec»`, `«parquet-proof»` and `OpenCTT` entries, with no
`iris`, `batteries` or `Qq`. `parquet-iris` has exactly the `Sealean`,
`«parquet-spec»`, `«parquet-proof»`, `iris`, `batteries` and `Qq` entries, with
no `OpenCTT`.

Each committed manifest is Lake's generated bytes, unchanged from first
generation and never rewritten by builds or scripts. Its top-level fields are
`"version": "1.3.0"`, `"packagesDir": ".lake/packages"`, `"lakeDir":
".lake"`, `"fixedToolchain": false`, and `"name"` equal to `«parquet-proof»`,
`«parquet-open-ctt»` or `«parquet-iris»` respectively (the TOML package names
are escaped with guillemets by Lake). Path entries carry `type: "path"`,
`scope: ""`, `name`, `manifestFile: "lake-manifest.json"`, `inherited: false`,
`dir`, `copy: false` and `configFile` (`lakefile.toml` for `Sealean` and
`«parquet-proof»`, `lakefile.lean` for `«parquet-spec»`). Git entries carry
`type: "git"`, `scope`, `name`, `manifestFile: "lake-manifest.json"`,
`inherited`, `url`, `subDir`, `rev`, `inputRev` and `configFile`. The explicit
`git.url` requires (`OpenCTT` and `iris`) have `scope: ""`; the inherited
`batteries` and `Qq` entries have `scope: "leanprover-community"`,
`url: "https://github.com/leanprover-community/batteries"` and
`url: "https://github.com/leanprover-community/quote4"` respectively, with
`subDir: null` and `inputRev: "v4.35.0"`. Observed manifest sha256 values
(before and after every build identical) are:

| Package | Manifest sha256 |
| --- | --- |
| `parquet-proof` | `e321e8bc7756f9967e494858a0c56a0eb3fc31d17a221be788422b764dafc17c` |
| `parquet-open-ctt` | `24d24820340184167498883a9ebcd2227deaa83752bf573af6b7d97af78e0583` |
| `parquet-iris` | `0a5e256517080a332eb8f38f2fb2835f564c50eab7d1cb509253484de308daba` |

The root manifest keeps sha256
`ef8c11aea8bcc8d8ebaa2c21a37eff892d0846635d5e816efe5470c58d3c13c6`.

## Open CTT and spec-transport compatibility

The Open CTT package pinned by `parquet-open-ctt` is
`https://github.com/scidonia/open-ctt` at full commit
`58d445b7469913c673e4e27bffc90517210e381e` (branch `dag/research-programme`);
the repository's `main` branch is at
`81a77b0b377c84e3799e0b4bde0689983f2b2d94`. The `spec-transport` checkout used
for comparison is commit `4fbb298a89047dd3d17ce4becbe9f5325865e597` (short
`4fbb298`): its `lakefile.toml` requires `OpenCTT` at
`https://github.com/scidonia/open-ctt` with `rev =
"81a77b0b377c84e3799e0b4bde0689983f2b2d94"`, and its `README.md` and
`docs/open-ctt-integration.md` record the same `main` pin at Lean `4.35.0`.

Both revisions expose the same ordinary core interface in
`OpenCTT.Core.Realisation` and `OpenCTT.Core.Support`: `OpenCTT.Model` (with
`Prog`, `realises` and the uniqueness field `Model.unique`), `OpenCTT.Same`
(ordinary existence of a common realiser,
`∃ a, L.realises p a ∧ M.realises q a`), `OpenCTT.Supports`,
`OpenCTT.ProgramSupported`, `OpenCTT.SameComp`, `OpenCTT.SupportsSubset`,
`OpenCTT.PER` and `OpenCTT.taggedPER`. Milestone 1 uses ordinary
`OpenCTT.Same` and keeps uniqueness separate in `Model.unique`; no new Open CTT
interface change is assumed for Milestone 1.

The revisions recorded above are reproducible from local checkouts named by
`$OPEN_CTT_CHECKOUT` and `$SPEC_TRANSPORT_CHECKOUT`:

```sh
git -C "$OPEN_CTT_CHECKOUT" rev-parse HEAD
# expected: 58d445b7469913c673e4e27bffc90517210e381e
git -C "$OPEN_CTT_CHECKOUT" rev-parse main
# expected: 81a77b0b377c84e3799e0b4bde0689983f2b2d94
git -C "$SPEC_TRANSPORT_CHECKOUT" rev-parse HEAD
# expected: 4fbb298a89047dd3d17ce4becbe9f5325865e597
grep -A2 'name = "OpenCTT"' "$SPEC_TRANSPORT_CHECKOUT/lakefile.toml"
# expected: rev = "81a77b0b377c84e3799e0b4bde0689983f2b2d94"
```

## Materialization, probes and audit

### Replayable commands

From the repository root, the first build of each package materializes its
manifest-pinned checkouts into its `.lake/packages/` directory and elaborates
the probe:

```sh
nix develop "path:$PWD" -c bash -c 'cd experiments/parquet-proof && lake build ParquetProof.PackageProbe'
nix develop "path:$PWD" -c bash -c 'cd experiments/parquet-open-ctt && lake build ParquetOpenCTT.PackageProbe'
nix develop "path:$PWD" -c bash -c 'cd experiments/parquet-iris && lake build ParquetIris.PackageProbe'
```

Once the checkouts are materialized, both verification scripts read the local
checkouts and committed manifests and need no network access:

```sh
nix develop "path:$PWD" -c bash experiments/parquet-proof/scripts/package_probe.sh
nix develop "path:$PWD" -c bash experiments/parquet-proof/scripts/import_audit.sh
```

The root flake shell hook prints one banner line,
`sealean: Lean (version 4.35.0, ...)`, to stdout before command output, so a
consumer should skip at most one leading line beginning `sealean: ` before
parsing JSON. Each script writes only its schema-1 JSON object to stdout and
sends build and elaboration output to stderr; errors go to stderr with a
nonzero exit. `import_audit.sh` fails with a clear message when the
materialized checkouts are absent, so run the package builds once first.

On a machine without forge access, the four pinned repositories can be staged
as local bare mirrors and redirected through a lane-local git configuration.
The committed manifests keep the upstream URLs and revisions:

```sh
# lane = /tmp/parquet-p1
# Staged bare mirrors:
#   /tmp/parquet-p1/.lake/mirrors/open-ctt.git   (58d445b7469913c673e4e27bffc90517210e381e)
#   /tmp/parquet-p1/.lake/mirrors/iris-lean.git  (v4.35.0 = 9a4ae0df7ea421267d6cbed9496a3845dd14e1e1)
#   /tmp/parquet-p1/.lake/mirrors/batteries.git  (66e469188fe07963e5cf666c7d4433f45b8131c5)
#   /tmp/parquet-p1/.lake/mirrors/Qq.git         (dce0ad79c486cb1fb504af04f953c3466b0c6db8)
# Lane-local gitconfig insteadOf rewrites:
#   https://github.com/scidonia/open-ctt \
#     -> file:///tmp/parquet-p1/.lake/mirrors/open-ctt.git
#   https://github.com/leanprover-community/iris-lean.git \
#     -> file:///tmp/parquet-p1/.lake/mirrors/iris-lean.git
#   https://github.com/leanprover-community/batteries \
#     -> file:///tmp/parquet-p1/.lake/mirrors/batteries.git
#   https://github.com/leanprover-community/quote4 \
#     -> file:///tmp/parquet-p1/.lake/mirrors/Qq.git
#   https://github.com/leanprover-community/Qq \
#     -> file:///tmp/parquet-p1/.lake/mirrors/Qq.git
export GIT_CONFIG_GLOBAL=/tmp/parquet-p1/.lake/gitconfig
export GIT_CONFIG_NOSYSTEM=1
cd /tmp/parquet-p1
bash -c 'cd experiments/parquet-proof && lake build ParquetProof.PackageProbe'
bash -c 'cd experiments/parquet-open-ctt && lake build ParquetOpenCTT.PackageProbe'
bash -c 'cd experiments/parquet-iris && lake build ParquetIris.PackageProbe'
bash experiments/parquet-proof/scripts/package_probe.sh > package_probe.json
bash experiments/parquet-proof/scripts/import_audit.sh > import_audit.json
```

### Package probes

Each probe imports its package's pinned public surface, issues `#check @…`
declarations and prints axiom reports for selected theorems. The observed
normalized elaboration output below joins Lean's wrapped lines with single
spaces; the JSON `probe.output` array records these entries in source order,
`probe.types` maps each checked name to its full entry, and `probe.axioms`
maps each axiom-checked name to its sorted axiom list (empty when the report
says `does not depend on any axioms`). All reports are within `{propext,
Classical.choice, Quot.sound}` and none mentions `sorryAx`.

`ParquetProof/PackageProbe.lean` imports `ParquetSpec.Core`,
`ParquetSpec.Decode` and `Sealean.C.Source.Syntax`, issues 10 `#check @…`
and 5 `#print axioms` declarations, and elaborates 15 entries:

```text
ParquetSpec.Bytes : Type
ParquetSpec.PhysicalType : Type
ParquetSpec.Relation : Type
ParquetSpec.Value : Type
ParquetSpec.decodeInt32s : Nat → ParquetSpec.Bytes → Option (List ParquetSpec.Value × ParquetSpec.Bytes)
ParquetSpec.decodePlain : ParquetSpec.PhysicalType → ParquetSpec.Bytes → Nat → Option (List ParquetSpec.Value × ParquetSpec.Bytes)
ParquetSpec.readU32LE : ParquetSpec.Bytes → Option (UInt32 × ParquetSpec.Bytes)
Sealean.C.Source.STy : Type
Sealean.C.Source.SExpr : Type
Sealean.C.Source.SStmt : Type
'ParquetSpec.decodeInt32s_length' depends on axioms: [propext]
'ParquetSpec.decodePlain_length' depends on axioms: [propext]
'ParquetSpec.project_preserves_height' depends on axioms: [propext]
'ParquetSpec.rowConforms_length' depends on axioms: [propext]
'Sealean.C.Source.program_cellFree_body' depends on axioms: [propext, Quot.sound]
```

The parsed axiom lists for `parquet-proof` are:
`ParquetSpec.decodeInt32s_length`, `ParquetSpec.decodePlain_length`,
`ParquetSpec.project_preserves_height` and `ParquetSpec.rowConforms_length`
each `[propext]`; `Sealean.C.Source.program_cellFree_body` is `[propext,
Quot.sound]`.

`ParquetOpenCTT/PackageProbe.lean` imports `OpenCTT.Core.Realisation`,
`OpenCTT.Core.Support`, `ParquetProof.PackageProbe` and `ParquetSpec.Decode`,
issues 10 `#check @…` and 7 `#print axioms` declarations, and elaborates 17
entries:

```text
OpenCTT.Model : Type → Type 1
OpenCTT.PER : Type → Type
@OpenCTT.ProgramSupported : {V : Type} → (L : OpenCTT.Model V) → L.Prog → Prop
@OpenCTT.Same : {V : Type} → (L M : OpenCTT.Model V) → L.Prog → M.Prog → Prop
@OpenCTT.SameComp : {V : Type} → (L : OpenCTT.Model V) → OpenCTT.Model V → (N : OpenCTT.Model V) → L.Prog → N.Prog → Prop
@OpenCTT.Supports : {V : Type} → OpenCTT.Model V → V → Prop
@OpenCTT.SupportsSubset : {V : Type} → OpenCTT.Model V → OpenCTT.Model V → Prop
@OpenCTT.taggedPER : {V Lang : Type} → (L : Lang → OpenCTT.Model V) → OpenCTT.PER (OpenCTT.Tagged L)
ParquetSpec.decodeInt32s : Nat → ParquetSpec.Bytes → Option (List ParquetSpec.Value × ParquetSpec.Bytes)
ParquetSpec.readU32LE : ParquetSpec.Bytes → Option (UInt32 × ParquetSpec.Bytes)
'OpenCTT.same_iff_realises' does not depend on any axioms
'OpenCTT.same_symm' does not depend on any axioms
'OpenCTT.same_trans' does not depend on any axioms
'OpenCTT.sameComp_iff' does not depend on any axioms
'OpenCTT.sameComp_eq_iff_supportCoverage' does not depend on any axioms
'OpenCTT.supportsSubset_trans' does not depend on any axioms
'ParquetSpec.decodeInt32s_length' depends on axioms: [propext]
```

The parsed axiom lists for `parquet-open-ctt` are:
`OpenCTT.same_iff_realises`, `OpenCTT.same_symm`, `OpenCTT.same_trans`,
`OpenCTT.sameComp_iff`, `OpenCTT.sameComp_eq_iff_supportCoverage` and
`OpenCTT.supportsSubset_trans` each `[]`; `ParquetSpec.decodeInt32s_length`
is `[propext]`.

`ParquetIris/PackageProbe.lean` imports the six Iris `ProgramLogic` modules
`Language`, `WeakestPre`, `TotalWeakestPre`, `Adequacy`, `TotalAdequacy` and
`Atomic` together with `ParquetProof.PackageProbe` and
`ParquetSpec.Decode`, issues 10 `#check @…` and 7 `#print axioms`
declarations, and elaborates 17 entries:

```text
Iris.ProgramLogic.Language : Type u_1 → outParam (Type u_2) → outParam (Type u_3) → outParam (Type u_4) → Type (max (max (max u_1 u_2) u_3) u_4)
@Iris.ProgramLogic.wptp : {hlc : Iris.HasLC} → {Expr : Type u_1} → {State : Type u_2} → {Obs : Type u_3} → {Val : Type u_4} → [inst : Iris.ProgramLogic.Language Expr State Obs Val] → {GF : Iris.BundledGFunctors} → [iG : Iris.IrisGS_gen hlc Expr GF] → Iris.Stuckness → List Expr → List (Val → Iris.IProp GF) → Iris.IProp GF
@Iris.twp.unfold : ∀ {hlc : outParam Iris.HasLC} {Expr : Type u_1} {State : Type u_3} {Obs : Type u_4} {Val : Type u_2} [Λ : Iris.ProgramLogic.Language Expr State Obs Val] {GF : Iris.BundledGFunctors} [ι : Iris.IrisGS_gen hlc Expr GF] {s : Iris.Stuckness} {E : CoPset} {e : Expr} {Φ : Val → Iris.IProp GF}, WP e @ s ; E [{ Φ }] ⊣⊢ Iris.twp.pre s (Iris.TotalWp.totalWp s) E e Φ
@Iris.twp.induction : ∀ {hlc : outParam Iris.HasLC} {Expr : Type u_2} {State : Type u_3} {Obs : Type u_4} {Val : Type u_1} [Λ : Iris.ProgramLogic.Language Expr State Obs Val] {GF : Iris.BundledGFunctors} [ι : Iris.IrisGS_gen hlc Expr GF] (s : Iris.Stuckness) (Ψ : CoPset → Expr → (Val → Iris.IProp GF) → Iris.IProp GF) [HΨ : Iris.OFE.NonExpansive fun x => Ψ x.fst x.snd.fst x.snd.snd], ⊢ (□ ∀ e E Φ, Iris.twp.pre s (fun E e Φ => iprop(Ψ E e Φ ∧ WP e @ s ; E [{ Φ }])) E e Φ -∗ Ψ E e Φ) -∗ ∀ e E Φ, WP e @ s ; E [{ Φ }] -∗ Ψ E e Φ
@Iris.twp.value_fupd' : ∀ {hlc : outParam Iris.HasLC} {Expr : Type u_1} {State : Type u_3} {Obs : Type u_4} {Val : Type u_2} [Λ : Iris.ProgramLogic.Language Expr State Obs Val] {GF : Iris.BundledGFunctors} [ι : Iris.IrisGS_gen hlc Expr GF] {s : Iris.Stuckness} {E : CoPset} {Φ : Val → Iris.IProp GF} {v : Val}, WP ↑v @ s ; E [{ Φ }] ⊣⊢ |={E}=> Φ v
@Iris.ProgramLogic.wp_not_stuck : ∀ {hlc : Iris.HasLC} {Expr : Type u_3} {State : Type u_2} {Obs : Type u_1} {Val : Type u_4} [inst : Iris.ProgramLogic.Language Expr State Obs Val] {GF : Iris.BundledGFunctors} [iG : Iris.IrisGS_gen hlc Expr GF] (κs : List Obs) (nt : Nat) (e : Expr) (σ : State) (ns : Nat) (Φ : Val → Iris.IProp GF), ⊢ Iris.stateInterp σ ns κs nt -∗ WP e @ Iris.Stuckness.NotStuck ; ⊤ {{ Φ }} ={⊤,∅}=∗ ⌜Iris.ProgramLogic.PrimStep.NotStuck (e, σ)⌝
@Iris.ProgramLogic.wp_strong_adequacy_gen : ∀ {hlc : Iris.HasLC} {Expr : Type u_1} {State : Type u_3} {Obs : Type u_2} {Val : Type u_4} [inst : Iris.ProgramLogic.Language Expr State Obs Val] {GF : Iris.BundledGFunctors} [Iris.InvGpreS GF] (s : Iris.Stuckness) (es : List Expr) (σ1 : State) (n : Nat) (κs : List Obs) (t2 : List Expr) (σ2 : State) (φ : Prop) (numLaters : Nat → Nat), (∀ [inst_2 : Iris.InvGS_gen hlc GF], ⊢ |={⊤}=> ∃ stateI Φs forkPost mono, have x := { stateInterp := stateI, invGS := inst_2, numLatersPerStep := numLaters, forkPost := forkPost, stateInterp_mono := mono }; iprop(stateI σ1 0 κs 0 ∗ ([∗list] e;Φ ∈ es;Φs, WP e @ s ; ⊤ {{ Φ }}) ∗ ∀ es' t2', ⌜t2 = es' ++ t2'⌝ -∗ ⌜es'.length = es.length⌝ -∗ ⌜∀ (e2 : Expr), s = Iris.Stuckness.NotStuck → e2 ∈ t2 → Iris.ProgramLogic.PrimStep.NotStuck (e2, σ2)⌝ -∗ stateI σ2 n [] t2'.length -∗ ([∗list] e;Φ ∈ es';Φs, (Iris.ProgramLogic.toVal e).elim iprop(True) Φ) -∗ ([∗list] v ∈ List.filterMap Iris.ProgramLogic.toVal t2', forkPost v) ={⊤,∅}=∗ ⌜φ⌝)) → Iris.ProgramLogic.Language.NSteps n (es, σ1) κs (t2, σ2) → φ
@Iris.ProgramLogic.twp_total : ∀ {Expr : Type u_1} {State : Type u_2} {Obs : Type u_3} {Val : Type u_4} {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [Iris.InvGpreS GF] [inst : Iris.ProgramLogic.Language Expr State Obs Val] (s : Iris.Stuckness) (e : Expr) (σ : State) (Φ : Val → Iris.IProp GF) (n m : Nat), (∀ [inst_1 : Iris.InvGS_gen hlc GF], ⊢ |={⊤}=> ∃ stateI numLatersPerStep forkPost mono, have x := { stateInterp := stateI, invGS := inst_1, numLatersPerStep := numLatersPerStep, forkPost := forkPost, stateInterp_mono := mono }; iprop(stateI σ n [] 0 ∗ (£ m -∗ WP e @ s ; ⊤ [{ Φ }]))) → Relation.StronglyNormalizing Iris.ProgramLogic.Language.ErasedStep ([e], σ)
ParquetSpec.decodeInt32s : Nat → ParquetSpec.Bytes → Option (List ParquetSpec.Value × ParquetSpec.Bytes)
ParquetSpec.readU32LE : ParquetSpec.Bytes → Option (UInt32 × ParquetSpec.Bytes)
'Iris.twp.unfold' depends on axioms: [propext, Classical.choice, Quot.sound]
'Iris.twp.induction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Iris.twp.value_fupd'' depends on axioms: [propext, Classical.choice, Quot.sound]
'Iris.ProgramLogic.wp_not_stuck' depends on axioms: [propext, Classical.choice, Quot.sound]
'Iris.ProgramLogic.wp_strong_adequacy_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
'Iris.ProgramLogic.twp_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'ParquetSpec.decodeInt32s_length' depends on axioms: [propext]
```

The parsed axiom lists for `parquet-iris` are: `Iris.twp.unfold`,
`Iris.twp.induction`, `Iris.twp.value_fupd'`,
`Iris.ProgramLogic.wp_not_stuck`,
`Iris.ProgramLogic.wp_strong_adequacy_gen` and
`Iris.ProgramLogic.twp_total` each `[Classical.choice, Quot.sound, propext]`;
`ParquetSpec.decodeInt32s_length` is `[propext]`.

### Package probe record

`experiments/parquet-proof/scripts/package_probe.sh` verifies the root
invariant, each package's toolchain file, Lean `4.35.0` and non-empty Lake
version output, each committed manifest's schema, name, package entries and
path/git pins, each path require's resolution, each materialized git checkout
`HEAD` against its manifest revision, each package lakefile's name, default
target, require blocks and library globs, the probe source's declarations,
successful build and elaboration, an unchanged manifest sha256 before and
after `lake build`, the normalized elaboration entries, and the allowed axiom
set with no `sorryAx`. Its JSON output was observed with `schema: 1`,
`package: "parquet-packages"`, per-package `manifest_sha256_before` equal to
`manifest_sha256_after`, `probe.build_exit: 0`, `probe.elab_exit: 0`, and
root counts `root.manifest_packages: 0` and `root.lakefile_requires: 0`.

### Import audit record

`experiments/parquet-proof/scripts/import_audit.sh` resolves each probe's
direct imports against local package sources and materialized checkouts,
walks literal `import` lines transitively (including `public`, `meta` and
`all` forms), records sorted unique imports and literal `namespace <Name>`
declarations per module, and treats unresolved `Init`, `Std`, `Lean` and `Lake`
imports as `lean4` leaves. Any other unresolved import makes the script exit
nonzero. Observed roots and closures:

| Package | Roots | Closure modules | Closure by package | `packages_in_closure` |
| --- | --- | --- | --- | --- |
| `parquet-proof` | `ParquetSpec.Core`, `ParquetSpec.Decode`, `Sealean.C.Source.Syntax` | 6 | `Sealean` 4, `«parquet-spec»` 2; others 0 | `["Sealean","«parquet-spec»"]` |
| `parquet-open-ctt` | `OpenCTT.Core.Realisation`, `OpenCTT.Core.Support`, `ParquetProof.PackageProbe`, `ParquetSpec.Decode` | 9 | `OpenCTT` 2, `Sealean` 4, `«parquet-proof»` 1, `«parquet-spec»` 2; others 0 | `["OpenCTT","Sealean","«parquet-proof»","«parquet-spec»"]` |
| `parquet-iris` | `Iris.ProgramLogic.Adequacy`, `Iris.ProgramLogic.Atomic`, `Iris.ProgramLogic.Language`, `Iris.ProgramLogic.TotalAdequacy`, `Iris.ProgramLogic.TotalWeakestPre`, `Iris.ProgramLogic.WeakestPre`, `ParquetProof.PackageProbe`, `ParquetSpec.Decode` | 271 | `iris` 188, `batteries` 19, `Qq` 14, `lean4` 43, `Sealean` 4, `«parquet-proof»` 1, `«parquet-spec»` 2; others 0 | `["Qq","Sealean","batteries","iris","lean4","«parquet-proof»","«parquet-spec»"]` |

The `parquet-iris` closure is the 264-module Iris baseline for the six
`ProgramLogic` roots (`iris` 188, `batteries` 19, `Qq` 14, `lean4` 43) plus
the seven local modules `ParquetProof.PackageProbe`, `ParquetSpec.Core`,
`ParquetSpec.Decode`, `Sealean.C.Source.Syntax`, `Sealean.Core.Basic`,
`Sealean.Core.Ty` and `Sealean.Core.Val`. All three records have
`unresolved: []`; `modules` entries carry `module`, `package`, repository-
relative `path` (or `null` for `lean4` leaves), `namespaces` and `imports`;
and `namespace_index` has 12 keys for `parquet-proof`, 16 for
`parquet-open-ctt` and 151 for `parquet-iris`.

The audit's independence record reports `ok: true`, `present_forbidden: []`
and `unresolved: []` for every package:

| Package | Forbidden packages | Forbidden module prefixes | Required packages present |
| --- | --- | --- | --- |
| `parquet-proof` | `OpenCTT`, `Qq`, `batteries`, `iris`, `«parquet-open-ctt»`, `«parquet-iris»` | `OpenCTT`, `Iris`, `ParquetOpenCTT`, `ParquetIris` | none (closure is a subset of `Sealean`, `«parquet-spec»`, `«parquet-proof»`, `lean4`) |
| `parquet-open-ctt` | `Qq`, `batteries`, `iris`, `«parquet-iris»` | `Iris`, `ParquetIris` | `OpenCTT`, `«parquet-proof»` |
| `parquet-iris` | `OpenCTT`, `«parquet-open-ctt»` | `OpenCTT`, `ParquetOpenCTT` | `iris`, `batteries`, `Qq`, `«parquet-proof»` |

The JSON also records absolute `package_root` and `repo_root` paths, the
manifest git revisions per package, and the same `pins` object at top level.

## Root unchanged invariant

The root package is byte-unchanged from base
`5248ac4e2e2f767170611d5434323c4b1339c25c` over `lean-toolchain`,
`lakefile.toml`, `lake-manifest.json`, `Sealean/**`,
`tests/checks/axioms.sh`, `AGENTS.md` and `experiments/parquet/**`. The root
`lakefile.toml` has zero `[[require]]` blocks and declares `name = "Sealean"`;
the root manifest has `packages == []` and sha256
`ef8c11aea8bcc8d8ebaa2c21a37eff892d0846635d5e816efe5470c58d3c13c6`.
`package_probe.sh` rechecks both counts on every invocation and reports
`root.lakefile_requires: 0` and `root.manifest_packages: 0`.

The root build and axiom check remain the repository gate:

```sh
nix develop "path:$PWD" -c bash -c 'lake build SealeanAll && bash tests/checks/axioms.sh'
```

On the remote build lane the root check was run with the pinned Lean 4.35.0
and Lake 5.0.0 binaries directly, rather than through `nix develop`:

```sh
lake build SealeanAll && LAKE=$(command -v lake) bash tests/checks/axioms.sh
```

`lake build SealeanAll` completed successfully (138 jobs), and
`tests/checks/axioms.sh` exited 0 with every axiom report within `{propext,
Classical.choice, Quot.sound}` and no `sorryAx`. The three packages and their
scripts are separate from these root commands and are not part of the root
build.

## Limits

This page records the packages, pins, manifests, package probes, import audit
and root invariant of item P1. It does not provide the backend-independent
INT32 decoder specification of P2, the SeaLean source binding of P3, the Open
CTT decoder realisation of P4, the Iris-Lean decoder adequacy proof of P5,
the frozen client and replacement of P6, or the milestone replay and evidence
record of P7; those modules do not exist yet. The package probes record the
imported declarations' elaborated types and axiom dependencies, and the
import audit records the module closure and independence boundary; neither
proves a Parquet decoder theorem. The scripts require materialized dependency
checkouts from a prior package build and do not fetch repositories
themselves.
