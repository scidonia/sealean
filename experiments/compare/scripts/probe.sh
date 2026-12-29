#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C

PKG_ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
REPO_ROOT=$(cd "$PKG_ROOT/../.." && pwd -P)
LAKE=${LAKE:-lake}

EXPECTED_TOOLCHAIN="leanprover/lean4:v4.35.0"

fail() {
  printf 'probe.sh: %s\n' "$*" >&2
  exit 1
}

[[ -f "$PKG_ROOT/lean-toolchain" ]] || fail "missing $PKG_ROOT/lean-toolchain"
[[ -f "$REPO_ROOT/lean-toolchain" ]] || fail "missing $REPO_ROOT/lean-toolchain"

cmp -s <(printf '%s\n' "$EXPECTED_TOOLCHAIN") "$PKG_ROOT/lean-toolchain" ||
  fail "$PKG_ROOT/lean-toolchain does not declare exactly '$EXPECTED_TOOLCHAIN'"
cmp -s <(printf '%s\n' "$EXPECTED_TOOLCHAIN") "$REPO_ROOT/lean-toolchain" ||
  fail "$REPO_ROOT/lean-toolchain does not declare exactly '$EXPECTED_TOOLCHAIN'"

PKG_TOOLCHAIN=$EXPECTED_TOOLCHAIN
ROOT_TOOLCHAIN=$EXPECTED_TOOLCHAIN

if ! lean_version_full=$(cd "$PKG_ROOT" && "$LAKE" env lean --version 2>&1); then
  fail "lake env lean --version failed: $lean_version_full"
fi
LEAN_VERSION=$(printf '%s\n' "$lean_version_full" | head -n1)
[[ "$LEAN_VERSION" == *"version 4.35.0"* ]] ||
  fail "lake env lean --version reported '$LEAN_VERSION', expected version 4.35.0"

if ! lake_version_full=$(cd "$PKG_ROOT" && "$LAKE" --version 2>&1); then
  fail "lake --version failed: $lake_version_full"
fi
LAKE_VERSION=$(printf '%s\n' "$lake_version_full" | head -n1)
[[ -n "$LAKE_VERSION" ]] || fail "lake --version produced no output"

MANIFEST="$PKG_ROOT/lake-manifest.json"
ROOT_MANIFEST="$REPO_ROOT/lake-manifest.json"
[[ -f "$MANIFEST" ]] || fail "missing $MANIFEST"
[[ -f "$ROOT_MANIFEST" ]] || fail "missing $ROOT_MANIFEST"

MANIFEST_SHA_BEFORE=$(sha256sum "$MANIFEST" | awk '{print $1}')
ROOT_MANIFEST_SHA=$(sha256sum "$ROOT_MANIFEST" | awk '{print $1}')

if ! (cd "$PKG_ROOT" && "$LAKE" build Compare.Shared.PackageProbe) >&2; then
  fail "lake build Compare.Shared.PackageProbe failed"
fi
BUILD_EXIT=0

MANIFEST_SHA_AFTER=$(sha256sum "$MANIFEST" | awk '{print $1}')
[[ "$MANIFEST_SHA_BEFORE" == "$MANIFEST_SHA_AFTER" ]] ||
  fail "lake build modified $MANIFEST (sha256 $MANIFEST_SHA_BEFORE -> $MANIFEST_SHA_AFTER)"

TMPDIR_PROBE=$(mktemp -d)
trap 'rm -rf "$TMPDIR_PROBE"' EXIT
ELAB_OUT="$TMPDIR_PROBE/elab.out"

if ! (cd "$PKG_ROOT" && "$LAKE" env lean Compare/Shared/PackageProbe.lean) >"$ELAB_OUT" 2>&1; then
  cat "$ELAB_OUT" >&2
  fail "elaborating Compare/Shared/PackageProbe.lean failed"
fi
ELAB_EXIT=0

python3 - \
  "$PKG_ROOT" \
  "$REPO_ROOT" \
  "$PKG_TOOLCHAIN" \
  "$ROOT_TOOLCHAIN" \
  "$LEAN_VERSION" \
  "$LAKE_VERSION" \
  "$MANIFEST_SHA_AFTER" \
  "$ROOT_MANIFEST_SHA" \
  "$ELAB_OUT" \
  "$BUILD_EXIT" \
  "$ELAB_EXIT" <<'PY'
import json
import os
import re
import subprocess
import sys

(
    pkg_root,
    repo_root,
    toolchain_declared,
    root_toolchain_declared,
    lean_version,
    lake_version,
    manifest_sha256,
    root_manifest_sha256,
    elab_out,
    build_exit,
    elab_exit,
) = sys.argv[1:]


def fail(message):
    print(f"probe.sh: {message}", file=sys.stderr)
    sys.exit(1)


pkg_root = os.path.realpath(pkg_root)
repo_root = os.path.realpath(repo_root)
build_exit = int(build_exit)
elab_exit = int(elab_exit)

EXPECTED_PINS = {
    "iris": {
        "input_rev": "v4.35.0",
        "subdir": "Iris",
        "expected_rev": "9a4ae0df7ea421267d6cbed9496a3845dd14e1e1",
    },
    "Qq": {
        "input_rev": "v4.35.0",
        "subdir": None,
        "expected_rev": "dce0ad79c486cb1fb504af04f953c3466b0c6db8",
    },
    "batteries": {
        "input_rev": "v4.35.0",
        "subdir": None,
        "expected_rev": "66e469188fe07963e5cf666c7d4433f45b8131c5",
    },
}

EXPECTED_IMPORTS = sorted(
    [
        "Iris.ProgramLogic.Language",
        "Iris.ProgramLogic.WeakestPre",
        "Iris.ProgramLogic.TotalWeakestPre",
        "Iris.ProgramLogic.Adequacy",
        "Iris.ProgramLogic.TotalAdequacy",
        "Iris.ProgramLogic.Atomic",
    ]
)

EXPECTED_TYPE_CHECKS = sorted(
    [
        "Iris.ProgramLogic.Language",
        "Iris.ProgramLogic.PrimStep",
        "Iris.ProgramLogic.ToVal",
        "Iris.ProgramLogic.PrimStep.NotStuck",
        "Iris.ProgramLogic.Language.val_stuck",
        "Iris.StateInterp",
        "Iris.IrisGS_gen",
        "Iris.wp.pre",
        "Iris.wp_unfold",
        "Iris.twp.unfold",
        "Iris.twp.induction",
        "Iris.twp.value_fupd'",
        "Iris.ProgramLogic.wp_step",
        "Iris.ProgramLogic.wptp",
        "Iris.ProgramLogic.wp_not_stuck",
        "Iris.ProgramLogic.wp_strong_adequacy_gen",
        "Iris.ProgramLogic.wp_strong_adequacy",
        "Iris.ProgramLogic.wp_adequacy_gen",
        "Iris.ProgramLogic.wp_adequacy",
        "Iris.ProgramLogic.twptp.unfold",
        "Iris.ProgramLogic.twp_total",
        "Iris.atomic_wp",
        "Iris.atomic_wp_seq",
    ]
)

EXPECTED_AXIOM_CHECKS = sorted(
    [
        "Iris.wp_unfold",
        "Iris.twp.unfold",
        "Iris.twp.induction",
        "Iris.twp.value_fupd'",
        "Iris.ProgramLogic.wp_not_stuck",
        "Iris.ProgramLogic.wp_strong_adequacy_gen",
        "Iris.ProgramLogic.wp_adequacy_gen",
        "Iris.ProgramLogic.twp_total",
        "Iris.atomic_wp_seq",
    ]
)

# Manifest pins and materialized checkout revisions.
manifest_path = os.path.join(pkg_root, "lake-manifest.json")
with open(manifest_path, encoding="utf-8") as f:
    manifest = json.load(f)

if manifest.get("name") != "compare":
    fail(f"{manifest_path} names package {manifest.get('name')!r}, expected 'compare'")

by_name = {p.get("name"): p for p in manifest.get("packages", [])}
pins = {}
for name, expected in EXPECTED_PINS.items():
    entry = by_name.get(name)
    if entry is None:
        fail(f"manifest has no package entry named {name}")
    if entry.get("inputRev") != expected["input_rev"]:
        fail(
            f"manifest {name}.inputRev is {entry.get('inputRev')!r}, "
            f"expected {expected['input_rev']!r}"
        )
    if entry.get("subDir") != expected["subdir"]:
        fail(
            f"manifest {name}.subDir is {entry.get('subDir')!r}, "
            f"expected {expected['subdir']!r}"
        )
    if entry.get("rev") != expected["expected_rev"]:
        fail(
            f"manifest {name}.rev is {entry.get('rev')!r}, "
            f"expected {expected['expected_rev']!r}"
        )
    checkout = os.path.join(pkg_root, ".lake", "packages", name)
    if not os.path.isdir(checkout):
        fail(
            f"missing materialized checkout for {name} at {checkout}; "
            "run once: cd experiments/compare && lake build Compare.Shared.PackageProbe"
        )
    proc = subprocess.run(
        ["git", "-C", checkout, "rev-parse", "HEAD"],
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        fail(f"git rev-parse HEAD failed for {name} at {checkout}: {proc.stderr.strip()}")
    checkout_rev = proc.stdout.strip()
    if checkout_rev != expected["expected_rev"]:
        fail(
            f"{name} checkout HEAD is {checkout_rev}, "
            f"expected {expected['expected_rev']}"
        )
    pins[name] = {
        "input_rev": entry["inputRev"],
        "subdir": entry.get("subDir"),
        "expected_rev": expected["expected_rev"],
        "manifest_rev": entry["rev"],
        "checkout_rev": checkout_rev,
    }

# SeaLean path dependency and root dependency-free invariants.
pkg_lakefile_path = os.path.join(pkg_root, "lakefile.toml")
root_lakefile_path = os.path.join(repo_root, "lakefile.toml")
if not os.path.isfile(pkg_lakefile_path):
    fail(f"missing {pkg_lakefile_path}")
if not os.path.isfile(root_lakefile_path):
    fail(f"missing {root_lakefile_path}")

with open(pkg_lakefile_path, encoding="utf-8") as f:
    pkg_lakefile = f.read()
with open(root_lakefile_path, encoding="utf-8") as f:
    root_lakefile = f.read()

sealean_requires = []
for block in re.split(r"(?m)^\s*\[\[require\]\]\s*$", pkg_lakefile)[1:]:
    block = re.split(r"(?m)^\s*\[", block, maxsplit=1)[0]
    entry_name = re.search(r'(?m)^\s*name\s*=\s*"([^"]*)"', block)
    if entry_name and entry_name.group(1) == "Sealean":
        entry_path = re.search(r'(?m)^\s*path\s*=\s*"([^"]*)"', block)
        sealean_requires.append(entry_path.group(1) if entry_path else None)

if sealean_requires != ["../.."]:
    fail(
        f"package lakefile must require Sealean with path '../..'; found {sealean_requires!r}"
    )

sealean_path = os.path.realpath(os.path.join(pkg_root, "..", ".."))
if sealean_path != repo_root:
    fail(f"Sealean path require resolves to {sealean_path}, expected {repo_root}")

if not re.search(r'(?m)^\s*name\s*=\s*"Sealean"\s*$', root_lakefile):
    fail(f"{root_lakefile_path} does not declare name = \"Sealean\"")

root_lakefile_requires = len(
    re.findall(r"(?m)^\s*\[\[require\]\]\s*$", root_lakefile)
)
if root_lakefile_requires != 0:
    fail(
        f"root lakefile has {root_lakefile_requires} [[require]] blocks, expected 0"
    )

root_manifest_path = os.path.join(repo_root, "lake-manifest.json")
with open(root_manifest_path, encoding="utf-8") as f:
    root_manifest = json.load(f)
root_manifest_packages = len(root_manifest.get("packages", []))
if root_manifest_packages != 0:
    fail(
        f"root manifest has {root_manifest_packages} packages, expected 0"
    )

# Probe source declarations.
probe_path = os.path.join(pkg_root, "Compare", "Shared", "PackageProbe.lean")
if not os.path.isfile(probe_path):
    fail(f"missing {probe_path}")
with open(probe_path, encoding="utf-8") as f:
    probe_src = f.read()

import_re = re.compile(
    r"(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.']+)\s*$"
)
check_re = re.compile(r"(?m)^\s*#check\s+@([A-Za-z0-9_.']+)\s*$")
axiom_re = re.compile(r"(?m)^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$")

probe_imports = sorted(import_re.findall(probe_src))
type_checks = sorted(check_re.findall(probe_src))
axiom_checks = sorted(axiom_re.findall(probe_src))

if probe_imports != EXPECTED_IMPORTS:
    fail(
        f"probe imports {probe_imports!r} do not match selected modules {EXPECTED_IMPORTS!r}"
    )
if type_checks != EXPECTED_TYPE_CHECKS:
    fail(
        f"probe #check declarations {type_checks!r} do not match expected {EXPECTED_TYPE_CHECKS!r}"
    )
if axiom_checks != EXPECTED_AXIOM_CHECKS:
    fail(
        f"probe #print axioms declarations {axiom_checks!r} do not match expected {EXPECTED_AXIOM_CHECKS!r}"
    )

# Normalize elaboration output into one logical entry per diagnostic message.
LOC_PREFIX = re.compile(r"^.*?:\d+:\d+: info: (.*)$")
with open(elab_out, encoding="utf-8") as f:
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
expected_entries = len(type_checks) + len(axiom_checks)
if len(output) != expected_entries:
    fail(
        f"probe output has {len(output)} diagnostic entries, expected {expected_entries}"
    )

for name in type_checks:
    if not any(
        entry.startswith(f"{name} : ") or entry.startswith(f"@{name} : ")
        for entry in output
    ):
        fail(f"probe output has no type check entry for {name}")

for name in axiom_checks:
    marker = f"'{name}' "
    if not any(
        entry.startswith(marker)
        and ("depends on axioms:" in entry or "does not depend on any axioms" in entry)
        for entry in output
    ):
        fail(f"probe output has no axiom report entry for {name}")

record = {
    "schema": 1,
    "package": "compare",
    "package_root": pkg_root,
    "repo_root": repo_root,
    "toolchain_declared": toolchain_declared,
    "root_toolchain_declared": root_toolchain_declared,
    "lean_version": lean_version,
    "lake_version": lake_version,
    "manifest_sha256": manifest_sha256,
    "root_manifest_sha256": root_manifest_sha256,
    "root_manifest_packages": root_manifest_packages,
    "root_lakefile_requires": root_lakefile_requires,
    "sealean": {"name": "Sealean", "path": sealean_path},
    "pins": pins,
    "probe": {
        "module": "Compare.Shared.PackageProbe",
        "imports": probe_imports,
        "type_checks": type_checks,
        "axiom_checks": axiom_checks,
        "build_exit": build_exit,
        "elab_exit": elab_exit,
        "output": output,
    },
}

sys.stdout.write(
    json.dumps(record, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n"
)
PY
