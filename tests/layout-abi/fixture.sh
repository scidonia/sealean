#!/usr/bin/env bash
# usage: bash tests/layout-abi/fixture.sh [--cc CC] [--root DIR] [--record FILE] [--help]
#
# Run tools/layout_abi.sh against tests/layout-abi/sync_sem_t.layout from the
# repository root and require the four sync_sem_t layout rows to match the
# compiler. The harness output is printed, and a successful run ends with
# `layout-abi fixture: PASS sync_sem_t`.
#
# Exit status: 0 when the fixture check passes, 1 when the harness fails or a
# required row is missing, and 2 for a usage or setup error.

set -euo pipefail

export LC_ALL=C
export TZ=UTC

PROG=fixture.sh
LAYOUT_REL=tests/layout-abi/sync_sem_t.layout

script_dir=${BASH_SOURCE[0]%/*}
if [ "$script_dir" = "${BASH_SOURCE[0]}" ]; then
  script_dir=.
fi
ROOT=$(CDPATH= cd -- "$script_dir/../.." && pwd)
CC=${CC:-cc}
RECORD=

usage() {
  cat <<'EOF'
usage: bash tests/layout-abi/fixture.sh [--cc CC] [--root DIR] [--record FILE] [--help]

  --cc CC        C compiler (default: $CC, else cc)
  --root DIR     repository root (default: the script's repository)
  --record FILE  write the harness stdout lines to FILE
  --help         print this usage
EOF
}

die_usage() {
  printf '%s: %s\n' "$PROG" "$1" >&2
  usage >&2
  exit 2
}

die_setup() {
  printf '%s: %s\n' "$PROG" "$1" >&2
  exit 2
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --cc)
      [ "$#" -ge 2 ] || die_usage "missing value for --cc"
      CC=$2
      shift 2
      ;;
    --root)
      [ "$#" -ge 2 ] || die_usage "missing value for --root"
      ROOT=$2
      shift 2
      ;;
    --record)
      [ "$#" -ge 2 ] || die_usage "missing value for --record"
      RECORD=$2
      shift 2
      ;;
    --help|-h)
      usage
      exit 0
      ;;
    *)
      die_usage "unknown argument: $1"
      ;;
  esac
done

[ -d "$ROOT" ] || die_setup "root directory not found: $ROOT"
ROOT=$(CDPATH= cd -- "$ROOT" && pwd)
command -v "$CC" >/dev/null 2>&1 || die_setup "compiler not found: $CC"

if [ -n "$RECORD" ]; then
  if ! : > "$RECORD" 2>/dev/null; then
    die_setup "cannot write record file: $RECORD"
  fi
fi

tmp=$(mktemp -d) || die_setup "cannot create temporary directory"
trap 'rm -rf "$tmp"' EXIT

status=0
( CDPATH= cd -- "$ROOT" && bash "$ROOT/tools/layout_abi.sh" \
    --layout "$LAYOUT_REL" --cc "$CC" ) >"$tmp/out" 2>"$tmp/err" || status=$?

if [ -n "$RECORD" ]; then
  cat -- "$tmp/out" > "$RECORD" || die_setup "cannot write record file: $RECORD"
fi

if [ "$status" -ne 0 ]; then
  cat -- "$tmp/out"
  cat -- "$tmp/err" >&2
  printf '%s: harness failed with exit status %d\n' "$PROG" "$status" >&2
  exit 1
fi

missing=0
for expected in \
  'PASS sync_sem_t size 40' \
  'PASS sync_sem_t align 8' \
  'PASS sync_sem_t.limbs offset 0' \
  'PASS sync_sem_t.len offset 32' \
  'layout-abi: 4 passed, 0 failed'; do
  if ! grep -Fqx -- "$expected" "$tmp/out"; then
    printf '%s: missing expected line: %s\n' "$PROG" "$expected" >&2
    missing=1
  fi
done

if [ "$missing" -ne 0 ]; then
  cat -- "$tmp/out"
  cat -- "$tmp/err" >&2
  exit 1
fi

cat -- "$tmp/out"
printf 'layout-abi fixture: PASS sync_sem_t\n'
