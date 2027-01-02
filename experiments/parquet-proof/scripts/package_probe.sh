#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C

PKG_PROOF_ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
REPO_ROOT=$(cd "$PKG_PROOF_ROOT/../.." && pwd -P)
PKG_OPEN_CTT_ROOT=$(cd "$REPO_ROOT/experiments/parquet-open-ctt" && pwd -P)
PKG_IRIS_ROOT=$(cd "$REPO_ROOT/experiments/parquet-iris" && pwd -P)
LAKE=${LAKE:-lake}

EXPECTED_TOOLCHAIN="leanprover/lean4:v4.35.0"

fail() {
  printf 'package_probe.sh: %s\n' "$*" >&2
  exit 1
}

for toolchain in \
  "$REPO_ROOT/lean-toolchain" \
  "$PKG_PROOF_ROOT/lean-toolchain" \
  "$PKG_OPEN_CTT_ROOT/lean-toolchain" \
  "$PKG_IRIS_ROOT/lean-toolchain"; do
  [[ -f "$toolchain" ]] || fail "missing $toolchain"
  cmp -s <(printf '%s\n' "$EXPECTED_TOOLCHAIN") "$toolchain" ||
    fail "$toolchain does not declare exactly '$EXPECTED_TOOLCHAIN'"
done

TMPDIR_PROBE=$(mktemp -d)
trap 'rm -rf "$TMPDIR_PROBE"' EXIT

for pkg in parquet-proof parquet-open-ctt parquet-iris; do
  case "$pkg" in
    parquet-proof)
      root="$PKG_PROOF_ROOT"
      module="ParquetProof.PackageProbe"
      rel="ParquetProof/PackageProbe.lean"
      ;;
    parquet-open-ctt)
      root="$PKG_OPEN_CTT_ROOT"
      module="ParquetOpenCTT.PackageProbe"
      rel="ParquetOpenCTT/PackageProbe.lean"
      ;;
    parquet-iris)
      root="$PKG_IRIS_ROOT"
      module="ParquetIris.PackageProbe"
      rel="ParquetIris/PackageProbe.lean"
      ;;
  esac

  manifest="$root/lake-manifest.json"
  [[ -f "$manifest" ]] || fail "missing $manifest"
  sha_before=$(sha256sum "$manifest" | awk '{print $1}')
  printf '%s\n' "$sha_before" >"$TMPDIR_PROBE/$pkg.sha_before"

  if ! (cd "$root" && "$LAKE" env lean --version) \
    >"$TMPDIR_PROBE/$pkg.lean_version.out" \
    2>"$TMPDIR_PROBE/$pkg.lean_version.err"; then
    cat "$TMPDIR_PROBE/$pkg.lean_version.out" \
      "$TMPDIR_PROBE/$pkg.lean_version.err" >&2
    fail "lake env lean --version failed in $pkg"
  fi
  cat "$TMPDIR_PROBE/$pkg.lean_version.err" >&2
  lean_line=$(grep -m1 -F 'version 4.35.0' "$TMPDIR_PROBE/$pkg.lean_version.out" || true)
  [[ -n "$lean_line" ]] ||
    fail "lake env lean --version in $pkg did not report version 4.35.0"
  printf '%s\n' "$lean_line" >"$TMPDIR_PROBE/$pkg.lean_version"

  if ! (cd "$root" && "$LAKE" --version) \
    >"$TMPDIR_PROBE/$pkg.lake_version.out" \
    2>"$TMPDIR_PROBE/$pkg.lake_version.err"; then
    cat "$TMPDIR_PROBE/$pkg.lake_version.out" \
      "$TMPDIR_PROBE/$pkg.lake_version.err" >&2
    fail "lake --version failed in $pkg"
  fi
  cat "$TMPDIR_PROBE/$pkg.lake_version.err" >&2
  lake_line=$(grep -m1 -F 'Lake version' "$TMPDIR_PROBE/$pkg.lake_version.out" || true)
  [[ -n "$lake_line" ]] ||
    lake_line=$(grep -m1 -v '^[[:space:]]*$' "$TMPDIR_PROBE/$pkg.lake_version.out" || true)
  [[ -n "$lake_line" ]] || fail "lake --version in $pkg produced no output"
  printf '%s\n' "$lake_line" >"$TMPDIR_PROBE/$pkg.lake_version"

  if ! (cd "$root" && "$LAKE" build "$module") >&2; then
    fail "lake build $module failed"
  fi
  printf '0\n' >"$TMPDIR_PROBE/$pkg.build_exit"

  sha_after=$(sha256sum "$manifest" | awk '{print $1}')
  [[ "$sha_before" == "$sha_after" ]] ||
    fail "lake build modified $manifest (sha256 $sha_before -> $sha_after)"
  printf '%s\n' "$sha_after" >"$TMPDIR_PROBE/$pkg.sha_after"

  elab_out="$TMPDIR_PROBE/$pkg.elab"
  elab_err="$TMPDIR_PROBE/$pkg.elab.err"
  if ! (cd "$root" && "$LAKE" env lean "$rel") >"$elab_out" 2>"$elab_err"; then
    cat "$elab_out" "$elab_err" >&2
    fail "elaborating $rel failed"
  fi
  cat "$elab_err" >&2
  printf '0\n' >"$TMPDIR_PROBE/$pkg.elab_exit"
done

python3 - \
  "$PKG_PROOF_ROOT" \
  "$REPO_ROOT" \
  "$PKG_OPEN_CTT_ROOT" \
  "$PKG_IRIS_ROOT" \
  "$TMPDIR_PROBE" <<'PY'
import hashlib
import json
import os
import re
import subprocess
import sys

(
    pkg_proof_root,
    repo_root,
    pkg_open_ctt_root,
    pkg_iris_root,
    tmpdir,
) = sys.argv[1:]


def fail(message):
    print(f"package_probe.sh: {message}", file=sys.stderr)
    sys.exit(1)


pkg_proof_root = os.path.realpath(pkg_proof_root)
repo_root = os.path.realpath(repo_root)
pkg_open_ctt_root = os.path.realpath(pkg_open_ctt_root)
pkg_iris_root = os.path.realpath(pkg_iris_root)

EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.35.0"
ALLOWED_AXIOMS = ("Classical.choice", "Quot.sound", "propext")

PACKAGES = {
    "parquet-proof": {
        "root": pkg_proof_root,
        "lib": "ParquetProof",
        "manifest_name": "«parquet-proof»",
        "probe_module": "ParquetProof.PackageProbe",
        "probe_source": "ParquetProof/PackageProbe.lean",
    },
    "parquet-open-ctt": {
        "root": pkg_open_ctt_root,
        "lib": "ParquetOpenCTT",
        "manifest_name": "«parquet-open-ctt»",
        "probe_module": "ParquetOpenCTT.PackageProbe",
        "probe_source": "ParquetOpenCTT/PackageProbe.lean",
    },
    "parquet-iris": {
        "root": pkg_iris_root,
        "lib": "ParquetIris",
        "manifest_name": "«parquet-iris»",
        "probe_module": "ParquetIris.PackageProbe",
        "probe_source": "ParquetIris/PackageProbe.lean",
    },
}

EXPECTED_REQUIRES = {
    "parquet-proof": [
        {"name": "Sealean", "path": "../.."},
        {"name": "parquet-spec", "path": "../parquet"},
    ],
    "parquet-open-ctt": [
        {"name": "Sealean", "path": "../.."},
        {"name": "parquet-spec", "path": "../parquet"},
        {"name": "parquet-proof", "path": "../parquet-proof"},
        {
            "name": "OpenCTT",
            "git.url": "https://github.com/scidonia/open-ctt",
            "rev": "58d445b7469913c673e4e27bffc90517210e381e",
        },
    ],
    "parquet-iris": [
        {"name": "Sealean", "path": "../.."},
        {"name": "parquet-spec", "path": "../parquet"},
        {"name": "parquet-proof", "path": "../parquet-proof"},
        {
            "name": "iris",
            "git.url": "https://github.com/leanprover-community/iris-lean.git",
            "git.subDir": "Iris",
            "rev": "v4.35.0",
        },
    ],
}

SEALEAN_ENTRY = {
    "type": "path",
    "scope": "",
    "name": "Sealean",
    "manifestFile": "lake-manifest.json",
    "inherited": False,
    "dir": "../..",
    "copy": False,
    "configFile": "lakefile.toml",
}
PARQUET_SPEC_ENTRY = {
    "type": "path",
    "scope": "",
    "name": "«parquet-spec»",
    "manifestFile": "lake-manifest.json",
    "inherited": False,
    "dir": "../parquet",
    "copy": False,
    "configFile": "lakefile.lean",
}
PARQUET_PROOF_ENTRY = {
    "type": "path",
    "scope": "",
    "name": "«parquet-proof»",
    "manifestFile": "lake-manifest.json",
    "inherited": False,
    "dir": "../parquet-proof",
    "copy": False,
    "configFile": "lakefile.toml",
}
OPENCTT_ENTRY = {
    "type": "git",
    "scope": "",
    "name": "OpenCTT",
    "manifestFile": "lake-manifest.json",
    "inherited": False,
    "url": "https://github.com/scidonia/open-ctt",
    "subDir": None,
    "rev": "58d445b7469913c673e4e27bffc90517210e381e",
    "inputRev": "58d445b7469913c673e4e27bffc90517210e381e",
    "configFile": "lakefile.toml",
}
IRIS_ENTRY = {
    "type": "git",
    "scope": "",
    "name": "iris",
    "manifestFile": "lake-manifest.json",
    "inherited": False,
    "url": "https://github.com/leanprover-community/iris-lean.git",
    "subDir": "Iris",
    "rev": "9a4ae0df7ea421267d6cbed9496a3845dd14e1e1",
    "inputRev": "v4.35.0",
    "configFile": "lakefile.toml",
}
BATTERIES_ENTRY = {
    "type": "git",
    "scope": "leanprover-community",
    "name": "batteries",
    "manifestFile": "lake-manifest.json",
    "inherited": True,
    "url": "https://github.com/leanprover-community/batteries",
    "subDir": None,
    "rev": "66e469188fe07963e5cf666c7d4433f45b8131c5",
    "inputRev": "v4.35.0",
    "configFile": "lakefile.toml",
}
QQ_ENTRY = {
    "type": "git",
    "scope": "leanprover-community",
    "name": "Qq",
    "manifestFile": "lake-manifest.json",
    "inherited": True,
    "url": "https://github.com/leanprover-community/quote4",
    "subDir": None,
    "rev": "dce0ad79c486cb1fb504af04f953c3466b0c6db8",
    "inputRev": "v4.35.0",
    "configFile": "lakefile.toml",
}

EXPECTED_MANIFEST_PACKAGES = {
    "parquet-proof": [SEALEAN_ENTRY, PARQUET_SPEC_ENTRY],
    "parquet-open-ctt": [
        SEALEAN_ENTRY,
        PARQUET_SPEC_ENTRY,
        PARQUET_PROOF_ENTRY,
        OPENCTT_ENTRY,
    ],
    "parquet-iris": [
        SEALEAN_ENTRY,
        PARQUET_SPEC_ENTRY,
        PARQUET_PROOF_ENTRY,
        IRIS_ENTRY,
        BATTERIES_ENTRY,
        QQ_ENTRY,
    ],
}

EXPECTED_GIT_PINS = {
    "parquet-proof": {},
    "parquet-open-ctt": {
        "OpenCTT": {
            "url": "https://github.com/scidonia/open-ctt",
            "input_rev": "58d445b7469913c673e4e27bffc90517210e381e",
            "subdir": None,
            "expected_rev": "58d445b7469913c673e4e27bffc90517210e381e",
        },
    },
    "parquet-iris": {
        "iris": {
            "url": "https://github.com/leanprover-community/iris-lean.git",
            "input_rev": "v4.35.0",
            "subdir": "Iris",
            "expected_rev": "9a4ae0df7ea421267d6cbed9496a3845dd14e1e1",
        },
        "batteries": {
            "url": "https://github.com/leanprover-community/batteries",
            "input_rev": "v4.35.0",
            "subdir": None,
            "expected_rev": "66e469188fe07963e5cf666c7d4433f45b8131c5",
        },
        "Qq": {
            "url": "https://github.com/leanprover-community/quote4",
            "input_rev": "v4.35.0",
            "subdir": None,
            "expected_rev": "dce0ad79c486cb1fb504af04f953c3466b0c6db8",
        },
    },
}

MANIFEST_NAME_FOR_REQUIRE = {
    "Sealean": "Sealean",
    "parquet-spec": "«parquet-spec»",
    "parquet-proof": "«parquet-proof»",
}

EXPECTED_RESOLVED = {
    "Sealean": repo_root,
    "parquet-spec": os.path.realpath(os.path.join(repo_root, "experiments", "parquet")),
    "parquet-proof": os.path.realpath(
        os.path.join(repo_root, "experiments", "parquet-proof")
    ),
}

EXPECTED_PROBES = {
    "parquet-proof": {
        "imports": [
            "ParquetSpec.Core",
            "ParquetSpec.Decode",
            "Sealean.C.Source.Syntax",
        ],
        "type_checks": [
            "ParquetSpec.Bytes",
            "ParquetSpec.PhysicalType",
            "ParquetSpec.Relation",
            "ParquetSpec.Value",
            "ParquetSpec.decodeInt32s",
            "ParquetSpec.decodePlain",
            "ParquetSpec.readU32LE",
            "Sealean.C.Source.STy",
            "Sealean.C.Source.SExpr",
            "Sealean.C.Source.SStmt",
        ],
        "axiom_checks": [
            "ParquetSpec.decodeInt32s_length",
            "ParquetSpec.decodePlain_length",
            "ParquetSpec.project_preserves_height",
            "ParquetSpec.rowConforms_length",
            "Sealean.C.Source.program_cellFree_body",
        ],
    },
    "parquet-open-ctt": {
        "imports": [
            "OpenCTT.Core.Realisation",
            "OpenCTT.Core.Support",
            "ParquetProof.PackageProbe",
            "ParquetSpec.Decode",
        ],
        "type_checks": [
            "OpenCTT.Model",
            "OpenCTT.PER",
            "OpenCTT.ProgramSupported",
            "OpenCTT.Same",
            "OpenCTT.SameComp",
            "OpenCTT.Supports",
            "OpenCTT.SupportsSubset",
            "OpenCTT.taggedPER",
            "ParquetSpec.decodeInt32s",
            "ParquetSpec.readU32LE",
        ],
        "axiom_checks": [
            "OpenCTT.same_iff_realises",
            "OpenCTT.same_symm",
            "OpenCTT.same_trans",
            "OpenCTT.sameComp_iff",
            "OpenCTT.sameComp_eq_iff_supportCoverage",
            "OpenCTT.supportsSubset_trans",
            "ParquetSpec.decodeInt32s_length",
        ],
    },
    "parquet-iris": {
        "imports": [
            "Iris.ProgramLogic.Language",
            "Iris.ProgramLogic.WeakestPre",
            "Iris.ProgramLogic.TotalWeakestPre",
            "Iris.ProgramLogic.Adequacy",
            "Iris.ProgramLogic.TotalAdequacy",
            "Iris.ProgramLogic.Atomic",
            "ParquetProof.PackageProbe",
            "ParquetSpec.Decode",
        ],
        "type_checks": [
            "Iris.ProgramLogic.Language",
            "Iris.ProgramLogic.wptp",
            "Iris.twp.unfold",
            "Iris.twp.induction",
            "Iris.twp.value_fupd'",
            "Iris.ProgramLogic.wp_not_stuck",
            "Iris.ProgramLogic.wp_strong_adequacy_gen",
            "Iris.ProgramLogic.twp_total",
            "ParquetSpec.decodeInt32s",
            "ParquetSpec.readU32LE",
        ],
        "axiom_checks": [
            "Iris.twp.unfold",
            "Iris.twp.induction",
            "Iris.twp.value_fupd'",
            "Iris.ProgramLogic.wp_not_stuck",
            "Iris.ProgramLogic.wp_strong_adequacy_gen",
            "Iris.ProgramLogic.twp_total",
            "ParquetSpec.decodeInt32s_length",
        ],
    },
}


def read_text(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def sha256_file(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def split_blocks(text, header):
    parts = re.split(r"(?m)^\s*\[\[" + re.escape(header) + r"\]\]\s*$", text)
    blocks = []
    for block in parts[1:]:
        block = re.split(r"(?m)^\s*\[", block, maxsplit=1)[0]
        blocks.append(block)
    return parts[0], blocks


def parse_top_level(head, path):
    values = {}
    for raw in head.splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        match = re.match(r'^([A-Za-z0-9_.]+)\s*=\s*"([^"]*)"\s*$', line)
        if match:
            key = match.group(1)
            if key in values:
                fail(f"{path} repeats top-level key {key!r}")
            values[key] = match.group(2)
            continue
        match = re.match(r"^([A-Za-z0-9_.]+)\s*=\s*\[(.*)\]\s*$", line)
        if match:
            key = match.group(1)
            if key in values:
                fail(f"{path} repeats top-level key {key!r}")
            values[key] = re.findall(r'"([^"]*)"', match.group(2))
            continue
        fail(f"{path} has unexpected top-level line {raw!r}")
    return values


def parse_require_block(block, path):
    entries = {}
    for raw in block.splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        match = re.match(r'^([A-Za-z0-9_.]+)\s*=\s*"([^"]*)"\s*$', line)
        if not match:
            fail(f"{path} require block has unexpected line {raw!r}")
        key = match.group(1)
        if key in entries:
            fail(f"{path} require block repeats key {key!r}")
        entries[key] = match.group(2)
    return entries


def parse_lean_lib_block(block, path):
    entries = {}
    for raw in block.splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        match = re.match(r'^name\s*=\s*"([^"]*)"\s*$', line)
        if match:
            entries["name"] = match.group(1)
            continue
        match = re.match(r"^globs\s*=\s*\[(.*)\]\s*$", line)
        if match:
            entries["globs"] = re.findall(r'"([^"]*)"', match.group(1))
            continue
        fail(f"{path} lean_lib block has unexpected line {raw!r}")
    return entries


# Root package invariants.
root_toolchain_path = os.path.join(repo_root, "lean-toolchain")
if not os.path.isfile(root_toolchain_path):
    fail(f"missing {root_toolchain_path}")
root_toolchain = read_text(root_toolchain_path)
if root_toolchain != EXPECTED_TOOLCHAIN + "\n":
    fail(
        f"{root_toolchain_path} declares {root_toolchain!r}, "
        f"expected {EXPECTED_TOOLCHAIN + chr(10)!r}"
    )

root_lakefile_path = os.path.join(repo_root, "lakefile.toml")
if not os.path.isfile(root_lakefile_path):
    fail(f"missing {root_lakefile_path}")
root_lakefile = read_text(root_lakefile_path)
if not re.search(r'(?m)^\s*name\s*=\s*"Sealean"\s*$', root_lakefile):
    fail(f'{root_lakefile_path} does not declare name = "Sealean"')
root_lakefile_requires = len(
    re.findall(r"(?m)^\s*\[\[require\]\]\s*$", root_lakefile)
)
if root_lakefile_requires != 0:
    fail(
        f"root lakefile has {root_lakefile_requires} [[require]] blocks, expected 0"
    )

root_manifest_path = os.path.join(repo_root, "lake-manifest.json")
if not os.path.isfile(root_manifest_path):
    fail(f"missing {root_manifest_path}")
try:
    with open(root_manifest_path, encoding="utf-8") as f:
        root_manifest = json.load(f)
except json.JSONDecodeError as exc:
    fail(f"cannot parse {root_manifest_path}: {exc}")
root_manifest_packages_list = root_manifest.get("packages")
if root_manifest_packages_list != []:
    fail(
        f"root manifest has {len(root_manifest_packages_list or [])} packages, expected 0"
    )
root_manifest_sha256 = sha256_file(root_manifest_path)

# Elaboration normalization shared with the comparison probe.
LOC_PREFIX = re.compile(r"^.*?:\d+:\d+: info: (.*)$")
IMPORT_RE = re.compile(
    r"(?m)^\s*(?:public\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.']+)\s*$"
)
CHECK_RE = re.compile(r"(?m)^\s*#check\s+@([A-Za-z0-9_.']+)\s*$")
AXIOM_RE = re.compile(r"(?m)^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$")

package_records = {}
top_lean_version = None
top_lake_version = None

for pkg_name in ("parquet-proof", "parquet-open-ctt", "parquet-iris"):
    spec = PACKAGES[pkg_name]
    package_root = spec["root"]
    lib = spec["lib"]
    manifest_name = spec["manifest_name"]
    probe_module = spec["probe_module"]
    probe_source = spec["probe_source"]

    toolchain_path = os.path.join(package_root, "lean-toolchain")
    if not os.path.isfile(toolchain_path):
        fail(f"missing {toolchain_path}")
    toolchain_declared = read_text(toolchain_path)
    if toolchain_declared != EXPECTED_TOOLCHAIN + "\n":
        fail(
            f"{toolchain_path} declares {toolchain_declared!r}, "
            f"expected {EXPECTED_TOOLCHAIN + chr(10)!r}"
        )

    lean_version = read_text(os.path.join(tmpdir, f"{pkg_name}.lean_version")).strip()
    lake_version = read_text(os.path.join(tmpdir, f"{pkg_name}.lake_version")).strip()
    if "version 4.35.0" not in lean_version:
        fail(
            f"{pkg_name} lake env lean --version reported {lean_version!r}, "
            "expected version 4.35.0"
        )
    if not lake_version:
        fail(f"{pkg_name} lake --version produced no output")
    if top_lean_version is None:
        top_lean_version = lean_version
    if top_lake_version is None:
        top_lake_version = lake_version

    manifest_sha_before = read_text(
        os.path.join(tmpdir, f"{pkg_name}.sha_before")
    ).strip()
    manifest_sha_after = read_text(
        os.path.join(tmpdir, f"{pkg_name}.sha_after")
    ).strip()
    build_exit = int(read_text(os.path.join(tmpdir, f"{pkg_name}.build_exit")).strip())
    elab_exit = int(read_text(os.path.join(tmpdir, f"{pkg_name}.elab_exit")).strip())
    if build_exit != 0:
        fail(f"lake build {probe_module} exited {build_exit}")
    if elab_exit != 0:
        fail(f"elaborating {probe_source} exited {elab_exit}")

    manifest_path = os.path.join(package_root, "lake-manifest.json")
    if not os.path.isfile(manifest_path):
        fail(f"missing {manifest_path}")
    if manifest_sha_before != manifest_sha_after:
        fail(
            f"lake build modified {manifest_path} "
            f"(sha256 {manifest_sha_before} -> {manifest_sha_after})"
        )
    current_manifest_sha = sha256_file(manifest_path)
    if current_manifest_sha != manifest_sha_after:
        fail(
            f"{manifest_path} sha256 is {current_manifest_sha}, "
            f"expected {manifest_sha_after}"
        )
    try:
        with open(manifest_path, encoding="utf-8") as f:
            manifest = json.load(f)
    except json.JSONDecodeError as exc:
        fail(f"cannot parse {manifest_path}: {exc}")

    if manifest.get("version") != "1.3.0":
        fail(
            f"{manifest_path} has version {manifest.get('version')!r}, expected '1.3.0'"
        )
    if manifest.get("name") != manifest_name:
        fail(
            f"{manifest_path} names package {manifest.get('name')!r}, "
            f"expected {manifest_name!r}"
        )
    if manifest.get("packagesDir") != ".lake/packages":
        fail(
            f"{manifest_path} has packagesDir {manifest.get('packagesDir')!r}, "
            "expected '.lake/packages'"
        )
    if manifest.get("lakeDir") != ".lake":
        fail(
            f"{manifest_path} has lakeDir {manifest.get('lakeDir')!r}, expected '.lake'"
        )
    if manifest.get("fixedToolchain") is not False:
        fail(
            f"{manifest_path} has fixedToolchain {manifest.get('fixedToolchain')!r}, "
            "expected false"
        )

    manifest_packages = manifest.get("packages")
    if not isinstance(manifest_packages, list):
        fail(f"{manifest_path} has no packages list")
    by_name = {}
    for entry in manifest_packages:
        entry_name = entry.get("name")
        if entry_name in by_name:
            fail(f"{manifest_path} repeats package entry {entry_name!r}")
        by_name[entry_name] = entry

    expected_entries = EXPECTED_MANIFEST_PACKAGES[pkg_name]
    expected_names = [entry["name"] for entry in expected_entries]
    if sorted(by_name) != sorted(expected_names):
        fail(
            f"{manifest_path} package set {sorted(by_name)!r} does not match "
            f"expected {sorted(expected_names)!r}"
        )
    for expected in expected_entries:
        entry = by_name[expected["name"]]
        if entry != expected:
            fail(
                f"{manifest_path} package entry {expected['name']!r} is {entry!r}, "
                f"expected {expected!r}"
            )

    # Package lakefile: name, default target, requires and library globs.
    lakefile_path = os.path.join(package_root, "lakefile.toml")
    if not os.path.isfile(lakefile_path):
        fail(f"missing {lakefile_path}")
    lakefile_text = read_text(lakefile_path)
    head, require_blocks = split_blocks(lakefile_text, "require")
    top_level = parse_top_level(head, lakefile_path)
    expected_top_level = {"name": pkg_name, "defaultTargets": [lib]}
    if top_level != expected_top_level:
        fail(
            f"{lakefile_path} top-level declarations {top_level!r} do not match "
            f"{expected_top_level!r}"
        )
    requirements = [
        parse_require_block(block, lakefile_path) for block in require_blocks
    ]
    if requirements != EXPECTED_REQUIRES[pkg_name]:
        fail(
            f"{lakefile_path} requires {requirements!r}, expected "
            f"{EXPECTED_REQUIRES[pkg_name]!r}"
        )
    _, lean_lib_blocks = split_blocks(lakefile_text, "lean_lib")
    lean_libs = [
        parse_lean_lib_block(block, lakefile_path) for block in lean_lib_blocks
    ]
    expected_lean_libs = [{"name": lib, "globs": [f"{lib}.+"]}]
    if lean_libs != expected_lean_libs:
        fail(
            f"{lakefile_path} lean_lib blocks {lean_libs!r}, expected "
            f"{expected_lean_libs!r}"
        )

    # Path dependency resolution.
    path_pins = {}
    for requirement in EXPECTED_REQUIRES[pkg_name]:
        if "path" not in requirement:
            continue
        require_name = requirement["name"]
        entry_name = MANIFEST_NAME_FOR_REQUIRE[require_name]
        entry = by_name[entry_name]
        expected_dir = requirement["path"]
        manifest_dir = entry.get("dir")
        if manifest_dir != expected_dir:
            fail(
                f"{manifest_path} entry {entry_name!r} dir is {manifest_dir!r}, "
                f"expected {expected_dir!r}"
            )
        resolved = os.path.realpath(os.path.join(package_root, manifest_dir))
        if resolved != EXPECTED_RESOLVED[require_name]:
            fail(
                f"{pkg_name} path require {require_name!r} resolves to {resolved}, "
                f"expected {EXPECTED_RESOLVED[require_name]}"
            )
        if not os.path.isdir(resolved):
            fail(f"{pkg_name} path require {require_name!r} is not a directory: {resolved}")
        path_pins[entry_name] = {
            "expected_dir": expected_dir,
            "manifest_dir": manifest_dir,
            "resolved": resolved,
        }

    # Git pins and materialized checkouts.
    pins = {}
    for pin_name, expected in EXPECTED_GIT_PINS[pkg_name].items():
        entry = by_name.get(pin_name)
        if entry is None:
            fail(f"{manifest_path} has no package entry named {pin_name}")
        if entry.get("url") != expected["url"]:
            fail(
                f"{manifest_path} {pin_name}.url is {entry.get('url')!r}, "
                f"expected {expected['url']!r}"
            )
        if entry.get("inputRev") != expected["input_rev"]:
            fail(
                f"{manifest_path} {pin_name}.inputRev is {entry.get('inputRev')!r}, "
                f"expected {expected['input_rev']!r}"
            )
        if entry.get("subDir") != expected["subdir"]:
            fail(
                f"{manifest_path} {pin_name}.subDir is {entry.get('subDir')!r}, "
                f"expected {expected['subdir']!r}"
            )
        if entry.get("rev") != expected["expected_rev"]:
            fail(
                f"{manifest_path} {pin_name}.rev is {entry.get('rev')!r}, "
                f"expected {expected['expected_rev']!r}"
            )
        checkout = os.path.join(package_root, ".lake", "packages", pin_name)
        if not os.path.isdir(checkout):
            fail(
                f"missing materialized checkout for {pin_name} at {checkout}; "
                f"run once: cd {package_root} && lake build {probe_module}"
            )
        if expected["subdir"]:
            subdir_path = os.path.join(checkout, expected["subdir"])
            if not os.path.isdir(subdir_path):
                fail(
                    f"missing subdirectory {expected['subdir']!r} for {pin_name} "
                    f"at {checkout}"
                )
        proc = subprocess.run(
            ["git", "-C", checkout, "rev-parse", "HEAD"],
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0:
            fail(
                f"git rev-parse HEAD failed for {pin_name} at {checkout}: "
                f"{proc.stderr.strip()}"
            )
        checkout_rev = proc.stdout.strip()
        if checkout_rev != expected["expected_rev"]:
            fail(
                f"{pin_name} checkout HEAD is {checkout_rev}, "
                f"expected {expected['expected_rev']}"
            )
        pins[pin_name] = {
            "url": entry["url"],
            "input_rev": entry["inputRev"],
            "subdir": entry.get("subDir"),
            "expected_rev": expected["expected_rev"],
            "manifest_rev": entry["rev"],
            "checkout_rev": checkout_rev,
            "inherited": entry["inherited"],
        }

    # Probe source declarations.
    probe_path = os.path.join(package_root, *probe_source.split("/"))
    if not os.path.isfile(probe_path):
        fail(f"missing {probe_path}")
    probe_src = read_text(probe_path)
    probe_imports = sorted(IMPORT_RE.findall(probe_src))
    type_checks = sorted(CHECK_RE.findall(probe_src))
    axiom_checks = sorted(AXIOM_RE.findall(probe_src))
    expected_probe = EXPECTED_PROBES[pkg_name]
    if probe_imports != sorted(expected_probe["imports"]):
        fail(
            f"{probe_path} imports {probe_imports!r} do not match expected "
            f"{sorted(expected_probe['imports'])!r}"
        )
    if type_checks != sorted(expected_probe["type_checks"]):
        fail(
            f"{probe_path} #check declarations {type_checks!r} do not match "
            f"expected {sorted(expected_probe['type_checks'])!r}"
        )
    if axiom_checks != sorted(expected_probe["axiom_checks"]):
        fail(
            f"{probe_path} #print axioms declarations {axiom_checks!r} do not match "
            f"expected {sorted(expected_probe['axiom_checks'])!r}"
        )

    # Normalize elaboration output into one logical entry per diagnostic message.
    elab_path = os.path.join(tmpdir, f"{pkg_name}.elab")
    with open(elab_path, encoding="utf-8") as f:
        raw_lines = f.read().splitlines()

    blocks = []
    current = None
    for raw in raw_lines:
        if raw == "":
            continue
        match = LOC_PREFIX.match(raw)
        if match:
            if current is not None:
                blocks.append(current)
            current = [match.group(1)]
        elif raw[0] in " \t":
            if current is None:
                current = [raw]
            else:
                current.append(raw)
        else:
            if current is not None:
                blocks.append(current)
            current = [raw]
    if current is not None:
        blocks.append(current)
    output = [" ".join(line.strip() for line in block) for block in blocks]

    expected_entries_count = len(type_checks) + len(axiom_checks)
    if len(output) != expected_entries_count:
        fail(
            f"{pkg_name} probe output has {len(output)} diagnostic entries, "
            f"expected {expected_entries_count}"
        )
    if any("sorryAx" in entry for entry in output):
        fail(f"{pkg_name} probe output mentions sorryAx")

    types = {}
    for name in type_checks:
        matches = [
            entry
            for entry in output
            if entry.startswith(f"{name} : ") or entry.startswith(f"@{name} : ")
        ]
        if not matches:
            fail(f"{pkg_name} probe output has no type check entry for {name}")
        types[name] = matches[0]

    axioms = {}
    for name in axiom_checks:
        marker = f"'{name}' "
        matches = [
            entry
            for entry in output
            if entry.startswith(marker)
            and (
                "depends on axioms:" in entry
                or "does not depend on any axioms" in entry
            )
        ]
        if not matches:
            fail(f"{pkg_name} probe output has no axiom report entry for {name}")
        entry = matches[0]
        if "does not depend on any axioms" in entry:
            axiom_list = []
        else:
            match = re.search(r"depends on axioms:\s*\[([^\]]*)\]", entry)
            if not match:
                fail(f"cannot parse axiom report entry for {name}: {entry!r}")
            axiom_list = sorted(
                part.strip() for part in match.group(1).split(",") if part.strip()
            )
        if "sorryAx" in entry or "sorryAx" in axiom_list:
            fail(f"{name} axiom report mentions sorryAx: {entry!r}")
        disallowed = [ax for ax in axiom_list if ax not in ALLOWED_AXIOMS]
        if disallowed:
            fail(
                f"{name} depends on disallowed axioms {disallowed!r}: {entry!r}"
            )
        axioms[name] = axiom_list

    probe_record = {
        "module": probe_module,
        "source": probe_source,
        "imports": probe_imports,
        "type_checks": type_checks,
        "axiom_checks": axiom_checks,
        "build_exit": build_exit,
        "elab_exit": elab_exit,
        "output": output,
        "types": types,
        "axioms": axioms,
    }

    package_records[pkg_name] = {
        "package_root": package_root,
        "toolchain_declared": EXPECTED_TOOLCHAIN,
        "lean_version": lean_version,
        "lake_version": lake_version,
        "manifest_name": manifest["name"],
        "manifest_sha256_before": manifest_sha_before,
        "manifest_sha256_after": manifest_sha_after,
        "path_pins": path_pins,
        "pins": pins,
        "probe": probe_record,
    }

record = {
    "schema": 1,
    "package": "parquet-packages",
    "repo_root": repo_root,
    "root": {
        "toolchain_declared": EXPECTED_TOOLCHAIN,
        "manifest_sha256": root_manifest_sha256,
        "manifest_packages": 0,
        "lakefile_requires": root_lakefile_requires,
    },
    "lean_version": top_lean_version,
    "lake_version": top_lake_version,
    "packages": package_records,
}

sys.stdout.write(
    json.dumps(record, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n"
)
PY
