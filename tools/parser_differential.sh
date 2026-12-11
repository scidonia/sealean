#!/usr/bin/env bash
#
# Parser differential driver for the Lean C frontend.
#
# usage: tools/parser_differential.sh --vendor
#        tools/parser_differential.sh --help
#
# --vendor pins the vendored Cabs closure at Sealean/C/Frontend/Cabs.lean:
#   vendor-sha256      the file's sha256 equals CABS_SHA256
#   vendor-markers     exactly CABS_MODULES `vendored module` marker lines
#   vendor-imports     the four hoisted core imports and no other import line
#   vendor-provenance  the header names both pinned upstream commits
#
# Later slices add --verify, --refusals and --negative as separate modes; they
# currently refuse rather than report success. Every row prints `PASS <row>` or
# `FAIL <row>: <detail>`. The script resolves the repository root from its own
# location, writes nothing, and exits 0 when every row passed, 1 when a row
# failed, and 2 on a usage or setup error.
set -u
export LC_ALL=C

PROG=parser_differential.sh

CABS=Sealean/C/Frontend/Cabs.lean
CABS_SHA256=77946276b16e084384c9087c13022274f6ea814bff490a7c2f70ee9bcd03c847
CABS_MODULES=48
FORK_COMMIT=77229f8463f27c86b9ed1fa8d9cfbd8888b7d070
LEM_COMMIT=2220010bc25f0c5682d8200f016e786ee66d65c6

USAGE="usage: $PROG --vendor
       $PROG --help

  --vendor   check the vendored Cabs digest, module markers, hoisted imports
             and provenance header"

usage() {
  printf '%s\n' "$USAGE" >&2
}

die_usage() {
  printf '%s: %s\n' "$PROG" "$1" >&2
  usage
  exit 2
}

FAILED=0

row_pass() {
  printf 'PASS %s\n' "$1"
}

row_fail() {
  printf 'FAIL %s: %s\n' "$1" "$2" >&2
  FAILED=1
}

resolve_root() {
  local d
  d=$(dirname -- "$0")
  (CDPATH= cd -- "$d/.." && pwd -P)
}

check_vendor_sha256() {
  local file=$1 got
  if ! got=$(sha256sum -- "$file"); then
    row_fail vendor-sha256 "cannot hash $CABS"
    return
  fi
  got=${got%% *}
  if [ "$got" = "$CABS_SHA256" ]; then
    row_pass vendor-sha256
  else
    row_fail vendor-sha256 "expected $CABS_SHA256, got $got"
  fi
}

check_vendor_markers() {
  local file=$1 n
  n=$(grep -cE '^/- ===== vendored module .* ===== -/$' "$file" || true)
  if [ "$n" = "$CABS_MODULES" ]; then
    row_pass vendor-markers
  else
    row_fail vendor-markers "expected $CABS_MODULES marker lines, found $n"
  fi
}

check_vendor_imports() {
  local file=$1 actual missing="" unexpected count
  local -a expected=(
    'import Init.Data.String.Lemmas.Basic'
    'import Init.Data.String.Lemmas.IsEmpty'
    'import Lean.Data.Json.Parser'
    'import Lean.Data.Json.Printer'
  )
  actual=$(grep -E '^import ' "$file" || true)
  for imp in "${expected[@]}"; do
    printf '%s\n' "$actual" | grep -Fqx -- "$imp" || missing="$missing $imp"
  done
  if [ -n "$actual" ]; then
    unexpected=$(printf '%s\n' "$actual" | grep -Fvx -e "${expected[0]}" -e "${expected[1]}" -e "${expected[2]}" -e "${expected[3]}" || true)
  fi
  count=$(printf '%s\n' "$actual" | grep -cE '^import ' || true)
  if [ -n "$missing" ]; then
    row_fail vendor-imports "missing:$missing"
  elif [ -n "$unexpected" ]; then
    row_fail vendor-imports "unexpected import lines: $(printf '%s' "$unexpected" | tr '\n' ' ')"
  elif [ "$count" != "${#expected[@]}" ]; then
    row_fail vendor-imports "expected ${#expected[@]} import lines, found $count"
  else
    row_pass vendor-imports
  fi
}

check_vendor_provenance() {
  local file=$1 header missing=""
  header=$(awk '/^import / { exit } { print }' "$file")
  for commit in "$FORK_COMMIT" "$LEM_COMMIT"; do
    printf '%s\n' "$header" | grep -Fq -- "$commit" || missing="$missing $commit"
  done
  if [ -n "$missing" ]; then
    row_fail vendor-provenance "header does not name:$missing"
  else
    row_pass vendor-provenance
  fi
}

check_vendor() {
  local file="$ROOT/$CABS"
  if [ ! -f "$file" ]; then
    for row in vendor-sha256 vendor-markers vendor-imports vendor-provenance; do
      row_fail "$row" "missing $CABS"
    done
    return
  fi
  check_vendor_sha256 "$file"
  check_vendor_markers "$file"
  check_vendor_imports "$file"
  check_vendor_provenance "$file"
}

MODE=
while [ $# -gt 0 ]; do
  case "$1" in
    --help)
      usage
      exit 0
      ;;
    --vendor|--verify|--refusals|--negative)
      [ -z "$MODE" ] || die_usage "more than one mode selected"
      MODE=$1
      shift
      ;;
    --)
      shift
      [ $# -eq 0 ] || die_usage "unexpected argument: $1"
      ;;
    -*)
      die_usage "unknown option: $1"
      ;;
    *)
      die_usage "unexpected argument: $1"
      ;;
  esac
done

[ -n "$MODE" ] || die_usage "no mode selected"

ROOT=$(resolve_root) || die_usage "cannot resolve repository root"
[ -d "$ROOT" ] || die_usage "repository root not found: $ROOT"

case "$MODE" in
  --vendor)
    check_vendor
    ;;
  --verify|--refusals|--negative)
    printf '%s: %s is not implemented in the vendor slice\n' "$PROG" "$MODE" >&2
    exit 2
    ;;
esac

exit "$FAILED"
