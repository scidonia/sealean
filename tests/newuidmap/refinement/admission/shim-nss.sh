#!/usr/bin/env bash
# Preprocess the pinned `lib/nss.c` under the single-threaded atomic scope and
# print its Clang AST and record-layout dump.
#
# usage: shim-nss.sh --source DIR --build DIR --out DIR
#
# The profile's gcc preprocessing expands the <stdatomic.h> macros into the
# `__atomic_*` compiler builtins, which Clang rejects on `_Atomic _Bool` and
# prints as `AtomicExpr`; the importer refuses that node. `atomic-shim.h`
# includes <stdatomic.h> first and redefines the three macros as byte access,
# so the preprocessed text has the same storage with no atomic builtin. The
# include flags are the ones `c/newuidmap/admission/inventory.sh` uses for a
# `lib/` unit; the `_FloatN` normalization is the one it applies before Clang.
#
# The output is `nss.ast.txt`, `nss.layout.txt` and `nss.i` under --out. Exit 0
# when both dumps were written, 1 on a preprocessing or Clang failure, 2 on a
# usage error. The script fetches nothing.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd) || exit 2
shim=$root/tests/newuidmap/refinement/admission/atomic-shim.h

usage() {
  cat <<'USAGE'
usage: shim-nss.sh --source DIR --build DIR --out DIR
  --source DIR  the pinned shadow-utils tree
  --build DIR   the configured build directory (holds config.h and lib/)
  --out DIR     where nss.ast.txt, nss.layout.txt and nss.i are written
USAGE
}

source_dir= build_dir= out_dir=
while [ $# -gt 0 ]; do
  case "$1" in
    --source) [ $# -ge 2 ] || { usage >&2; exit 2; }; source_dir=$2; shift 2 ;;
    --build)  [ $# -ge 2 ] || { usage >&2; exit 2; }; build_dir=$2; shift 2 ;;
    --out)    [ $# -ge 2 ] || { usage >&2; exit 2; }; out_dir=$2; shift 2 ;;
    --help|-h) usage; exit 0 ;;
    *) usage >&2; exit 2 ;;
  esac
done
[ -n "$source_dir" ] && [ -d "$source_dir" ] || { echo "shim-nss: --source DIR is required" >&2; exit 2; }
[ -n "$build_dir" ] && [ -f "$build_dir/config.h" ] || { echo "shim-nss: --build DIR must hold config.h" >&2; exit 2; }
[ -n "$out_dir" ] || { echo "shim-nss: --out DIR is required" >&2; exit 2; }
[ -f "$shim" ] || { echo "shim-nss: missing $shim" >&2; exit 1; }

cc=${CC:-}
if [ -z "$cc" ]; then
  cc=$(command -v gcc || true)
fi
if [ -z "$cc" ]; then
  cc=$(ls -d /nix/store/*-gcc-15.3.0/bin/gcc 2>/dev/null | head -1 || true)
fi
[ -x "$cc" ] || { echo "shim-nss: no gcc (set CC)" >&2; exit 1; }
clang=$(command -v clang || true)
[ -n "$clang" ] || { echo "shim-nss: no clang on PATH" >&2; exit 1; }

crypt=$(ls -d /nix/store/*libxcrypt*/include 2>/dev/null | head -1 || true)
inc=(-I"$build_dir/lib" -I"$source_dir/lib" -I"$build_dir" -I"$source_dir")
[ -n "$crypt" ] && inc+=(-I"$crypt")

mkdir -p "$out_dir" || { echo "shim-nss: cannot create $out_dir" >&2; exit 1; }
raw=$out_dir/nss.raw.i
"$cc" "${inc[@]}" -g -O2 -include "$shim" -E "$source_dir/lib/nss.c" -o "$raw" || {
  echo "shim-nss: preprocessing failed" >&2; exit 1; }
sed -E 's/\b_Float32x\b/double/g; s/\b_Float64x\b/long double/g;
        s/\b_Float128x\b/long double/g; s/\b_Float32\b/float/g;
        s/\b_Float64\b/double/g; s/\b_Float128\b/long double/g' \
  "$raw" > "$out_dir/nss.i" || { echo "shim-nss: normalization failed" >&2; exit 1; }
rm -f "$raw"
"$clang" -x c -std=gnu2x -fsyntax-only -Xclang -ast-dump \
  "$out_dir/nss.i" > "$out_dir/nss.ast.txt" || { echo "shim-nss: clang AST failed" >&2; exit 1; }
"$clang" -x c -std=gnu2x -fsyntax-only -Xclang -fdump-record-layouts-complete \
  "$out_dir/nss.i" > "$out_dir/nss.layout.txt" 2>/dev/null || {
    echo "shim-nss: clang layout failed" >&2; exit 1; }
exit 0
