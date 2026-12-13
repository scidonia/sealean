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
# declared object types are the same scope: `atomic_flag` and `atomic_bool` are
# one-byte objects in the single-threaded model, so this script also rewrites
# those two type spellings to `unsigned char`; the `_Atomic` typedef Clang
# prints for them has no admitted spelling and would leave the declarations
# unresolved. The include flags are the ones
# `c/newuidmap/admission/inventory.sh` uses for a `lib/` unit; the `_FloatN`
# normalization is the one it applies before Clang.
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

# The dumps are read as plain text: clang colors them when its output reaches a
# terminal, and a colorized AST makes the importer's line scanner treat every
# line as a continuation of the previous one, silently importing nothing. The
# clang flags and the environment both disable color, the escape sequences that
# still appear are stripped, and a dump that remains unreadable fails closed.
export NO_COLOR=1 CLICOLOR=0 FORCE_COLOR=0
strip_ansi() {
  sed -E 's/\x1b\[[0-9;]*[A-Za-z]//g'
}

scope=$out_dir/atomic-scope.h
{
  echo "#include \"$shim\""
  echo '#undef atomic_flag'
  echo '#define atomic_flag unsigned char'
  echo '#undef atomic_bool'
  echo '#define atomic_bool unsigned char'
} > "$scope" || { echo "shim-nss: cannot write $scope" >&2; exit 1; }

raw=$out_dir/nss.raw.i
"$cc" "${inc[@]}" -g -O2 -include "$scope" -E "$source_dir/lib/nss.c" -o "$raw" || {
  echo "shim-nss: preprocessing failed" >&2; exit 1; }
sed -E 's/\b_Float32x\b/double/g; s/\b_Float64x\b/long double/g;
        s/\b_Float128x\b/long double/g; s/\b_Float32\b/float/g;
        s/\b_Float64\b/double/g; s/\b_Float128\b/long double/g' \
  "$raw" > "$out_dir/nss.i" || { echo "shim-nss: normalization failed" >&2; exit 1; }
rm -f "$raw"

ast_raw=$out_dir/nss.ast.raw
"$clang" -x c -std=gnu2x -fsyntax-only -fno-color-diagnostics \
  -Xclang -ast-dump "$out_dir/nss.i" > "$ast_raw" || {
    echo "shim-nss: clang AST failed" >&2; exit 1; }
strip_ansi < "$ast_raw" > "$out_dir/nss.ast.txt" || {
  echo "shim-nss: AST normalization failed" >&2; exit 1; }
rm -f "$ast_raw"
if grep -q $'\033' "$out_dir/nss.ast.txt"; then
  echo "shim-nss: AST dump still holds ANSI escapes" >&2
  exit 1
fi
ast_first=$(head -n 1 "$out_dir/nss.ast.txt")
case "$ast_first" in
  TranslationUnitDecl*) ;;
  *)
    echo "shim-nss: AST dump is corrupt: expected TranslationUnitDecl, got ${ast_first:0:60}" >&2
    exit 1
    ;;
esac

layout_raw=$out_dir/nss.layout.raw
"$clang" -x c -std=gnu2x -fsyntax-only -fno-color-diagnostics \
  -Xclang -fdump-record-layouts-complete "$out_dir/nss.i" \
  > "$layout_raw" 2>/dev/null || {
    echo "shim-nss: clang layout failed" >&2; exit 1; }
strip_ansi < "$layout_raw" > "$out_dir/nss.layout.txt" || {
  echo "shim-nss: layout normalization failed" >&2; exit 1; }
rm -f "$layout_raw"
if grep -q $'\033' "$out_dir/nss.layout.txt"; then
  echo "shim-nss: layout dump still holds ANSI escapes" >&2
  exit 1
fi
if [ ! -s "$out_dir/nss.layout.txt" ]; then
  echo "shim-nss: layout dump is empty" >&2
  exit 1
fi

exit 0
