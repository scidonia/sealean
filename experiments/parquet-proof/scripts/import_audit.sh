#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C

PKG_PROOF_ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
REPO_ROOT=$(cd "$PKG_PROOF_ROOT/../.." && pwd -P)
PKG_OPEN_CTT_ROOT="$REPO_ROOT/experiments/parquet-open-ctt"
PKG_IRIS_ROOT="$REPO_ROOT/experiments/parquet-iris"

fail() {
  printf 'import_audit.sh: %s\n' "$*" >&2
  exit 1
}

[[ -d "$PKG_OPEN_CTT_ROOT/.lake/packages/OpenCTT" ]] ||
  fail "missing materialized checkout for OpenCTT at $PKG_OPEN_CTT_ROOT/.lake/packages/OpenCTT; run once: cd experiments/parquet-open-ctt && lake build ParquetOpenCTT.PackageProbe"
[[ -d "$PKG_IRIS_ROOT/.lake/packages/iris" ]] ||
  fail "missing materialized checkout for iris at $PKG_IRIS_ROOT/.lake/packages/iris; run once: cd experiments/parquet-iris && lake build ParquetIris.PackageProbe"
[[ -d "$PKG_IRIS_ROOT/.lake/packages/iris/Iris" ]] ||
  fail "missing materialized iris subdirectory Iris at $PKG_IRIS_ROOT/.lake/packages/iris/Iris; run once: cd experiments/parquet-iris && lake build ParquetIris.PackageProbe"
[[ -d "$PKG_IRIS_ROOT/.lake/packages/batteries" ]] ||
  fail "missing materialized checkout for batteries at $PKG_IRIS_ROOT/.lake/packages/batteries; run once: cd experiments/parquet-iris && lake build ParquetIris.PackageProbe"
[[ -d "$PKG_IRIS_ROOT/.lake/packages/Qq" ]] ||
  fail "missing materialized checkout for Qq at $PKG_IRIS_ROOT/.lake/packages/Qq; run once: cd experiments/parquet-iris && lake build ParquetIris.PackageProbe"

python3 - \
  "$PKG_PROOF_ROOT" \
  "$REPO_ROOT" \
  "$PKG_OPEN_CTT_ROOT" \
  "$PKG_IRIS_ROOT" <<'PY'
import json
import os
import re
import sys

(
    pkg_proof_root,
    repo_root,
    pkg_open_ctt_root,
    pkg_iris_root,
) = sys.argv[1:]


def fail(message):
    print(f"import_audit.sh: {message}", file=sys.stderr)
    sys.exit(1)


pkg_proof_root = os.path.realpath(pkg_proof_root)
repo_root = os.path.realpath(repo_root)
pkg_open_ctt_root = os.path.realpath(pkg_open_ctt_root)
pkg_iris_root = os.path.realpath(pkg_iris_root)

PACKAGE_ROOTS = {
    "parquet-proof": pkg_proof_root,
    "parquet-open-ctt": pkg_open_ctt_root,
    "parquet-iris": pkg_iris_root,
}
PACKAGE_ORDER = ("parquet-proof", "parquet-open-ctt", "parquet-iris")

TOOLCHAIN_TOPS = {"Init", "Std", "Lean", "Lake"}

MATERIALIZED = {
    "OpenCTT": os.path.join(pkg_open_ctt_root, ".lake", "packages", "OpenCTT"),
    "iris": os.path.join(pkg_iris_root, ".lake", "packages", "iris"),
    "batteries": os.path.join(pkg_iris_root, ".lake", "packages", "batteries"),
    "Qq": os.path.join(pkg_iris_root, ".lake", "packages", "Qq"),
}
for name, path in MATERIALIZED.items():
    if not os.path.isdir(path):
        fail(
            f"missing materialized checkout for {name} at {path}; "
            "run once: cd experiments/parquet-open-ctt && lake build ParquetOpenCTT.PackageProbe "
            "and cd experiments/parquet-iris && lake build ParquetIris.PackageProbe"
        )
if not os.path.isdir(os.path.join(MATERIALIZED["iris"], "Iris")):
    fail(
        "missing materialized iris subdirectory Iris at "
        f"{os.path.join(MATERIALIZED['iris'], 'Iris')}; "
        "run once: cd experiments/parquet-iris && lake build ParquetIris.PackageProbe"
    )

ROOT_DEFS = {
    "Sealean": (repo_root, "Sealean"),
    "ParquetSpec": (
        os.path.join(repo_root, "experiments", "parquet"),
        "«parquet-spec»",
    ),
    "ParquetProof": (
        os.path.join(repo_root, "experiments", "parquet-proof"),
        "«parquet-proof»",
    ),
    "ParquetOpenCTT": (
        os.path.join(repo_root, "experiments", "parquet-open-ctt"),
        "«parquet-open-ctt»",
    ),
    "ParquetIris": (
        os.path.join(repo_root, "experiments", "parquet-iris"),
        "«parquet-iris»",
    ),
    "OpenCTT": (MATERIALIZED["OpenCTT"], "OpenCTT"),
    "Iris": (os.path.join(MATERIALIZED["iris"], "Iris"), "iris"),
    "Batteries": (MATERIALIZED["batteries"], "batteries"),
    "Qq": (MATERIALIZED["Qq"], "Qq"),
}
ROOT_ORDER = (
    "Sealean",
    "ParquetSpec",
    "ParquetProof",
    "ParquetOpenCTT",
    "ParquetIris",
    "OpenCTT",
    "Iris",
    "Batteries",
    "Qq",
)

for key in ROOT_ORDER:
    root, package = ROOT_DEFS[key]
    if not os.path.isdir(root):
        fail(f"missing source root for package {package!r} at {root}")

FIXED_CLOSURE_PACKAGES = (
    "OpenCTT",
    "Qq",
    "Sealean",
    "batteries",
    "iris",
    "lean4",
    "«parquet-open-ctt»",
    "«parquet-iris»",
    "«parquet-proof»",
    "«parquet-spec»",
)

PROBE_FILES = {
    "parquet-proof": os.path.join(
        pkg_proof_root, "ParquetProof", "PackageProbe.lean"
    ),
    "parquet-open-ctt": os.path.join(
        pkg_open_ctt_root, "ParquetOpenCTT", "PackageProbe.lean"
    ),
    "parquet-iris": os.path.join(
        pkg_iris_root, "ParquetIris", "PackageProbe.lean"
    ),
}

EXPECTED_ROOTS = {
    "parquet-proof": sorted(
        [
            "ParquetSpec.Core",
            "ParquetSpec.Decode",
            "Sealean.C.Source.Syntax",
        ]
    ),
    "parquet-open-ctt": sorted(
        [
            "OpenCTT.Core.Realisation",
            "OpenCTT.Core.Support",
            "ParquetProof.PackageProbe",
            "ParquetSpec.Decode",
        ]
    ),
    "parquet-iris": sorted(
        [
            "Iris.ProgramLogic.Adequacy",
            "Iris.ProgramLogic.Atomic",
            "Iris.ProgramLogic.Language",
            "Iris.ProgramLogic.TotalAdequacy",
            "Iris.ProgramLogic.TotalWeakestPre",
            "Iris.ProgramLogic.WeakestPre",
            "ParquetProof.PackageProbe",
            "ParquetSpec.Decode",
        ]
    ),
}

INDEPENDENCE = {
    "parquet-proof": {
        "allowed_packages": {
            "Sealean",
            "«parquet-spec»",
            "«parquet-proof»",
            "lean4",
        },
        "required_packages": [],
        "forbidden_packages": [
            "OpenCTT",
            "Qq",
            "batteries",
            "iris",
            "«parquet-open-ctt»",
            "«parquet-iris»",
        ],
        "forbidden_module_prefixes": [
            "OpenCTT",
            "Iris",
            "ParquetOpenCTT",
            "ParquetIris",
        ],
    },
    "parquet-open-ctt": {
        "required_packages": ["OpenCTT", "«parquet-proof»"],
        "forbidden_packages": ["Qq", "batteries", "iris", "«parquet-iris»"],
        "forbidden_module_prefixes": ["Iris", "ParquetIris"],
    },
    "parquet-iris": {
        "required_packages": ["iris", "batteries", "Qq", "«parquet-proof»"],
        "forbidden_packages": ["OpenCTT", "«parquet-open-ctt»"],
        "forbidden_module_prefixes": ["OpenCTT", "ParquetOpenCTT"],
    },
}

import_re = re.compile(
    r"(?m)^\s*(?:public\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.']+)\s*$"
)
imports_of = re.compile(
    r"^\s*(?:public\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.']+)",
    re.MULTILINE,
)
namespace_re = re.compile(r"(?m)^\s*namespace\s+([A-Za-z0-9_.']+)")


def read_text(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def manifest_git_pins(package_root):
    path = os.path.join(package_root, "lake-manifest.json")
    if not os.path.isfile(path):
        fail(f"missing {path}")
    try:
        with open(path, encoding="utf-8") as f:
            manifest = json.load(f)
    except json.JSONDecodeError as exc:
        fail(f"cannot parse {path}: {exc}")
    pins = {}
    for entry in manifest.get("packages", []):
        if entry.get("type") != "git":
            continue
        name = entry.get("name")
        rev = entry.get("rev")
        if not name or not rev:
            fail(f"{path} git package entry lacks name or rev: {entry!r}")
        pins[name] = rev
    return pins


git_pins = {pkg: manifest_git_pins(PACKAGE_ROOTS[pkg]) for pkg in PACKAGE_ORDER}


def resolve(module):
    segments = module.split(".")
    top = segments[0]
    if top in TOOLCHAIN_TOPS:
        return None, None
    rel = os.path.join(*segments) + ".lean"
    preferred = ROOT_DEFS.get(top)
    order = []
    if preferred is not None:
        for key in ROOT_ORDER:
            root, package = ROOT_DEFS[key]
            if (root, package) == preferred:
                order.append(key)
                break
    for key in ROOT_ORDER:
        if key not in order:
            order.append(key)
    for key in order:
        root, package = ROOT_DEFS[key]
        path = os.path.join(root, rel)
        if os.path.isfile(path):
            return package, path
    return None, None


def walk(roots):
    modules = {}
    unresolved = set()
    queue = list(roots)
    visited = set()
    while queue:
        module = queue.pop()
        if module in visited:
            continue
        visited.add(module)
        if module.split(".")[0] in TOOLCHAIN_TOPS:
            modules[module] = {
                "module": module,
                "package": "lean4",
                "path": None,
                "namespaces": [],
                "imports": [],
            }
            continue
        package, path = resolve(module)
        if path is None:
            unresolved.add(module)
            continue
        source = read_text(path)
        imports = sorted(set(imports_of.findall(source)))
        namespaces = sorted(set(namespace_re.findall(source)))
        modules[module] = {
            "module": module,
            "package": package,
            "path": os.path.relpath(path, repo_root),
            "namespaces": namespaces,
            "imports": imports,
        }
        for imported in imports:
            if imported not in visited:
                queue.append(imported)
    return modules, unresolved


package_records = {}
independence_records = {}

for pkg_name in PACKAGE_ORDER:
    probe_path = PROBE_FILES[pkg_name]
    if not os.path.isfile(probe_path):
        fail(f"missing {probe_path}")
    probe_src = read_text(probe_path)
    roots = sorted(import_re.findall(probe_src))
    expected_roots = EXPECTED_ROOTS[pkg_name]
    if roots != expected_roots:
        fail(
            f"{pkg_name} probe imports {roots!r} do not match expected "
            f"{expected_roots!r}"
        )

    modules, unresolved = walk(roots)
    if unresolved:
        fail(
            f"{pkg_name} unresolved imports: " + ", ".join(sorted(unresolved))
        )

    closure = sorted(modules)
    closure_by_package = {name: 0 for name in FIXED_CLOSURE_PACKAGES}
    for entry in modules.values():
        package = entry["package"]
        if package not in closure_by_package:
            fail(f"{pkg_name} closure has unexpected package {package!r}")
        closure_by_package[package] += 1
    packages_in_closure = sorted({entry["package"] for entry in modules.values()})

    namespace_index = {}
    for entry in modules.values():
        for namespace in entry["namespaces"]:
            namespace_index.setdefault(namespace, set()).add(entry["module"])
    namespace_index = {
        namespace: sorted(mods)
        for namespace, mods in sorted(namespace_index.items())
    }

    spec = INDEPENDENCE[pkg_name]
    if "allowed_packages" in spec:
        extra = sorted(
            set(packages_in_closure) - spec["allowed_packages"]
        )
        if extra:
            fail(
                f"{pkg_name} closure contains packages outside the allowed set: "
                f"{extra!r}"
            )
    for required in spec["required_packages"]:
        if required not in packages_in_closure:
            fail(f"{pkg_name} closure lacks required package {required!r}")

    present_forbidden = []
    for forbidden in spec["forbidden_packages"]:
        if forbidden in packages_in_closure:
            present_forbidden.append(forbidden)
    for prefix in spec["forbidden_module_prefixes"]:
        if any(
            module == prefix or module.startswith(prefix + ".")
            for module in closure
        ):
            present_forbidden.append(prefix)
    if present_forbidden:
        fail(
            f"{pkg_name} closure violates independence: {present_forbidden!r}"
        )

    independence_records[pkg_name] = {
        "forbidden_packages": spec["forbidden_packages"],
        "forbidden_module_prefixes": spec["forbidden_module_prefixes"],
        "present_forbidden": [],
        "ok": True,
    }

    package_records[pkg_name] = {
        "package_root": PACKAGE_ROOTS[pkg_name],
        "roots": roots,
        "pins": git_pins[pkg_name],
        "closure": closure,
        "closure_by_package": closure_by_package,
        "packages_in_closure": packages_in_closure,
        "unresolved": [],
        "modules": [modules[module] for module in closure],
        "namespace_index": namespace_index,
    }

record = {
    "schema": 1,
    "repo_root": repo_root,
    "packages": package_records,
    "pins": git_pins,
    "independence": independence_records,
}

sys.stdout.write(
    json.dumps(record, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n"
)
PY
