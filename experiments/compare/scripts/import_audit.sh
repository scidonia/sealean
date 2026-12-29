#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C

PKG_ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
REPO_ROOT=$(cd "$PKG_ROOT/../.." && pwd -P)

fail() {
  printf 'import_audit.sh: %s\n' "$*" >&2
  exit 1
}

for pkg in iris batteries Qq; do
  [[ -d "$PKG_ROOT/.lake/packages/$pkg" ]] ||
    fail "missing materialized checkout for $pkg at $PKG_ROOT/.lake/packages/$pkg; run once: cd experiments/compare && lake build Compare.Shared.PackageProbe"
done

python3 - "$PKG_ROOT" "$REPO_ROOT" <<'PY'
import json
import os
import re
import sys

pkg_root, repo_root = sys.argv[1:]
pkg_root = os.path.realpath(pkg_root)
repo_root = os.path.realpath(repo_root)


def fail(message):
    print(f"import_audit.sh: {message}", file=sys.stderr)
    sys.exit(1)


manifest_path = os.path.join(pkg_root, "lake-manifest.json")
if not os.path.isfile(manifest_path):
    fail(f"missing {manifest_path}")
with open(manifest_path, encoding="utf-8") as f:
    manifest = json.load(f)

by_name = {p.get("name"): p for p in manifest.get("packages", [])}
pins = {}
for name in ("iris", "Qq", "batteries"):
    entry = by_name.get(name)
    if entry is None or not entry.get("rev"):
        fail(f"manifest has no pinned revision for {name}")
    pins[name] = entry["rev"]

packages_dir = os.path.join(
    pkg_root, manifest.get("packagesDir", ".lake/packages")
)
iris_subdir = by_name["iris"].get("subDir") or ""
PACKAGE_ROOTS = {
    "iris": os.path.join(packages_dir, "iris", iris_subdir),
    "batteries": os.path.join(packages_dir, "batteries"),
    "Qq": os.path.join(packages_dir, "Qq"),
}
for name, root in PACKAGE_ROOTS.items():
    if not os.path.isdir(root):
        fail(
            f"missing materialized {name} sources at {root}; "
            "run once: cd experiments/compare && lake build Compare.Shared.PackageProbe"
        )

TOP_PACKAGE = {"Iris": "iris", "Batteries": "batteries", "Qq": "Qq"}
TOOLCHAIN_TOPS = {"Init", "Std", "Lean", "Lake"}

# Index package modules by suffix match of their source path under each checkout.
module_index = {name: {} for name in PACKAGE_ROOTS}
for name, root in PACKAGE_ROOTS.items():
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = [d for d in dirnames if d not in (".lake", ".git")]
        for filename in filenames:
            if not filename.endswith(".lean"):
                continue
            full = os.path.join(dirpath, filename)
            rel = os.path.relpath(full, root)
            module = rel[: -len(".lean")].replace(os.sep, ".")
            module_index[name].setdefault(module, full)

probe_path = os.path.join(pkg_root, "Compare", "Shared", "PackageProbe.lean")
if not os.path.isfile(probe_path):
    fail(f"missing {probe_path}")
with open(probe_path, encoding="utf-8") as f:
    probe_src = f.read()

import_re = re.compile(
    r"(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.']+)\s*$"
)
namespace_re = re.compile(r"(?m)^\s*namespace\s+([A-Za-z0-9_.']+)")
imports_of = re.compile(
    r"^\s*(?:public\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.']+)",
    re.MULTILINE,
)

roots = sorted(import_re.findall(probe_src))
EXPECTED_ROOTS = sorted(
    [
        "Iris.ProgramLogic.Language",
        "Iris.ProgramLogic.WeakestPre",
        "Iris.ProgramLogic.TotalWeakestPre",
        "Iris.ProgramLogic.Adequacy",
        "Iris.ProgramLogic.TotalAdequacy",
        "Iris.ProgramLogic.Atomic",
    ]
)
if roots != EXPECTED_ROOTS:
    fail(f"probe imports {roots!r} do not match selected six {EXPECTED_ROOTS!r}")


def resolve(module):
    preferred = TOP_PACKAGE.get(module.split(".")[0])
    order = [
        pname
        for pname in ([preferred] if preferred else [])
        + ["iris", "batteries", "Qq"]
        if pname is not None
    ]
    seen = set()
    ordered = []
    for pname in order:
        if pname not in seen:
            seen.add(pname)
            ordered.append(pname)
    for pname in ordered:
        path = module_index[pname].get(module)
        if path is not None:
            return pname, path
    return None, None


modules = {}
unresolved = set()
queue = list(roots)
visited = set()

while queue:
    module = queue.pop()
    if module in visited:
        continue
    visited.add(module)
    pname, path = resolve(module)
    if path is None:
        if module.split(".")[0] in TOOLCHAIN_TOPS:
            modules[module] = {
                "module": module,
                "package": "lean4",
                "path": None,
                "namespaces": [],
                "imports": [],
            }
        else:
            unresolved.add(module)
        continue
    with open(path, encoding="utf-8") as f:
        source = f.read()
    imports = sorted(set(imports_of.findall(source)))
    namespaces = sorted(set(namespace_re.findall(source)))
    modules[module] = {
        "module": module,
        "package": pname,
        "path": os.path.relpath(path, repo_root),
        "namespaces": namespaces,
        "imports": imports,
    }
    for imported in imports:
        if imported not in visited:
            queue.append(imported)

if unresolved:
    fail("unresolved imports: " + ", ".join(sorted(unresolved)))

closure = sorted(modules)
closure_by_package = {
    pname: sum(1 for entry in modules.values() if entry["package"] == pname)
    for pname in ("iris", "batteries", "Qq", "lean4")
}
packages_in_closure = sorted({entry["package"] for entry in modules.values()})

namespace_index = {}
for entry in modules.values():
    for namespace in entry["namespaces"]:
        namespace_index.setdefault(namespace, set()).add(entry["module"])
namespace_index = {
    namespace: sorted(mods)
    for namespace, mods in sorted(namespace_index.items())
}

record = {
    "schema": 1,
    "package_root": pkg_root,
    "repo_root": repo_root,
    "roots": roots,
    "pins": pins,
    "closure": closure,
    "closure_by_package": closure_by_package,
    "packages_in_closure": packages_in_closure,
    "unresolved": [],
    "modules": [modules[module] for module in closure],
    "namespace_index": namespace_index,
}

sys.stdout.write(
    json.dumps(record, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n"
)
PY
