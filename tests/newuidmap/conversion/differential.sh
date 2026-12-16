#!/usr/bin/env bash
# Reference-vs-C differential for the newuidmap conversion helper.
#
# Compiles `harness.c` against the pinned shadow-utils conversion helpers,
# runs it and `Rows.lean` over the same row table, prints the rows, and diffs
# the two outputs. The C harness calls the pinned `a2i(unsigned long, ...)`
# chain; the Lean driver calls `parseRef`. Both print
#
#     <hex bytes of the input>\t<value>\t<status>
#
# and nothing is normalized between them.
#
# The pinned tree is located from --source, else $SHADOW_SRC, else
# /tmp/shadow-src/shadow-src when it contains lib/atoi, else /tmp/shadow-src.
# The four helper headers the harness includes are checked against
# `c/newuidmap/pins.tsv` before anything is compiled, so the rows are measured
# against the pinned bytes rather than a nearby working copy. A work directory
# holds an empty generated `config.h` (the pinned headers include it) and the
# compiled harnesses.
#
# --self-check additionally compiles the same harness with the `strtou_noneg`
# negative intercept bypassed (a direct `strtou_` call reproducing the `a2i`
# errno/return protocol) and requires that variant to disagree with the
# reference harness on at least one row, so the differential's sensitivity is
# observed rather than assumed.
#
# Run from anywhere; the script locates the project root. `LAKE` may name the
# pinned lake executable (for an elan install, ~/.elan/bin/lake).
set -euo pipefail

usage() {
  cat <<'EOF'
usage: differential.sh [--source DIR] [--work DIR] [--cc CMD] [--self-check]

  --source DIR   pinned shadow-utils tree containing lib/atoi
  --work DIR     scratch directory (default /tmp/newuidmap-conversion-diff)
  --cc CMD       C compiler command (default $CC, else cc)
  --self-check   also require a bypassed-intercept mutant to disagree on a row
EOF
}

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)

source_dir=""
work=""
cc=""
self_check=0

while [ $# -gt 0 ]; do
  case "$1" in
    --source)
      if [ $# -lt 2 ]; then
        echo "differential.sh: --source needs a directory" >&2
        exit 2
      fi
      source_dir=$2
      shift 2
      ;;
    --source=*)
      source_dir=${1#--source=}
      shift
      ;;
    --work)
      if [ $# -lt 2 ]; then
        echo "differential.sh: --work needs a directory" >&2
        exit 2
      fi
      work=$2
      shift 2
      ;;
    --work=*)
      work=${1#--work=}
      shift
      ;;
    --cc)
      if [ $# -lt 2 ]; then
        echo "differential.sh: --cc needs a command" >&2
        exit 2
      fi
      cc=$2
      shift 2
      ;;
    --cc=*)
      cc=${1#--cc=}
      shift
      ;;
    --self-check)
      self_check=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "differential.sh: unknown argument: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

if [ -z "$source_dir" ]; then
  if [ -n "${SHADOW_SRC:-}" ]; then
    source_dir=$SHADOW_SRC
  elif [ -d /tmp/shadow-src/shadow-src/lib/atoi ]; then
    source_dir=/tmp/shadow-src/shadow-src
  elif [ -d /tmp/shadow-src/lib/atoi ]; then
    source_dir=/tmp/shadow-src
  else
    echo "differential.sh: no pinned source tree found; pass --source DIR" >&2
    exit 2
  fi
fi

if [ ! -d "$source_dir/lib/atoi" ]; then
  echo "differential.sh: $source_dir does not contain lib/atoi" >&2
  exit 2
fi
source_dir=$(cd "$source_dir" && pwd)

work=${work:-/tmp/newuidmap-conversion-diff}
cc=${cc:-${CC:-cc}}

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
else
  LAKE=${LAKE:-lake}
fi

harness_src="$root/tests/newuidmap/conversion/harness.c"
rows="$root/tests/newuidmap/conversion/rows.tsv"
rows_lean="$root/tests/newuidmap/conversion/Rows.lean"
helpers=(
  "$source_dir/lib/atoi/strtoi/strtoi.c"
  "$source_dir/lib/atoi/strtoi/strtou.c"
  "$source_dir/lib/atoi/strtoi/strtou_noneg.c"
)
pin_headers=(
  lib/atoi/a2i.h
  lib/atoi/strtoi/strtoi.h
  lib/atoi/strtoi/strtou.h
  lib/atoi/strtoi/strtou_noneg.h
)

pins="$root/c/newuidmap/pins.tsv"
if [ ! -f "$pins" ]; then
  echo "differential.sh: missing pin table: $pins" >&2
  exit 1
fi
for rel in "${pin_headers[@]}"; do
  file="$source_dir/$rel"
  if [ ! -f "$file" ]; then
    echo "differential.sh: pinned header missing: $file" >&2
    exit 1
  fi
  want=$(awk -F'\t' -v p="$rel" '$2 == p { print $3 }' "$pins")
  if [ -z "$want" ]; then
    echo "differential.sh: no pin digest for $rel in $pins" >&2
    exit 1
  fi
  got=$(sha256sum "$file" | cut -d' ' -f1)
  if [ "$got" != "$want" ]; then
    echo "differential.sh: $rel does not match the pin" >&2
    echo "  expected $want" >&2
    echo "  observed $got" >&2
    exit 1
  fi
done
echo "differential: pinned helper headers verified against $pins"
for rel in "${pin_headers[@]}"; do
  printf '  %s  %s\n' "$(sha256sum "$source_dir/$rel" | cut -d' ' -f1)" "$rel"
done

compile_harness() {
  local out=$1

  shift
  "$cc" -std=gnu11 -O0 -Wall -Wextra "$@" \
    -I"$work" -I"$source_dir/lib" \
    "$harness_src" "${helpers[@]}" -o "$out"
}

cd "$root"
"$LAKE" build Sealean.Newuidmap.Conversion

mkdir -p "$work"
: >"$work/config.h"

compile_harness "$work/harness"
"$work/harness" "$rows" >"$work/c.out"
"$LAKE" env lean --run "$rows_lean" "$rows" >"$work/lean.out"

if [ ! -s "$work/c.out" ]; then
  echo "differential.sh: the C harness produced no rows" >&2
  exit 1
fi
if [ ! -s "$work/lean.out" ]; then
  echo "differential.sh: the Lean reference produced no rows" >&2
  exit 1
fi

echo "--- C harness"
cat "$work/c.out"
echo "--- Lean reference"
cat "$work/lean.out"

if ! diff -u "$work/c.out" "$work/lean.out"; then
  echo "differential.sh: the C harness and the Lean reference disagree" >&2
  exit 1
fi

compared=$(wc -l <"$work/c.out")
echo "differential: ${compared} rows compared, 0 mismatches"

if [ "$self_check" -eq 1 ]; then
  compile_harness "$work/harness-bypass" -DCONV_NO_NEG_BYPASS
  "$work/harness-bypass" "$rows" >"$work/c-bypass.out"

  mismatched=$(paste "$work/c.out" "$work/c-bypass.out" |
    awk -F'\t' '($1 != $4) || ($2 != $5) || ($3 != $6) { n++ } END { print n + 0 }')

  echo "--- self-check: rows where the bypassed intercept disagrees with the reference harness"
  paste "$work/c.out" "$work/c-bypass.out" |
    awk -F'\t' '($1 != $4) || ($2 != $5) || ($3 != $6) {
      printf "%s\t%s\t%s\t(reference)\n%s\t%s\t%s\t(bypassed)\n",
        $1, $2, $3, $4, $5, $6
    }'

  if [ "$mismatched" -eq 0 ]; then
    echo "self-check: the bypassed-intercept harness agreed on every row; the differential is not sensitive" >&2
    exit 1
  fi
  echo "self-check: ${mismatched} row(s) differ; the differential is sensitive"
fi
