#!/usr/bin/env bash
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$here"

python3 scripts/gen_fixture.py

fixtures=(
  "parquet_core parquet_core.expected"
  "parquet_dict_snappy parquet_dict_snappy.expected"
  "parquet_dict_snappy_v2 parquet_dict_snappy.expected"
)

cc_list=(gcc clang)
for cc in "${cc_list[@]}"; do
  out="/tmp/parquet_reader_${cc}"
  "$cc" -std=c11 -Wall -Wextra -Werror -O2 \
    c/parquet_read.c c/parquet_main.c -o "$out"
  for entry in "${fixtures[@]}"; do
    set -- $entry
    fixture="$1"
    expected="$2"
    "$out" "fixtures/${fixture}.parquet" > "/tmp/${fixture}_${cc}.actual"
    diff -u "fixtures/${expected}" "/tmp/${fixture}_${cc}.actual"
    echo "PASS: $cc $fixture matches expected relation"
  done
  if "$out" /dev/null >/dev/null 2>&1; then
    echo "$cc: empty input was not rejected" >&2
    exit 1
  fi
  echo "PASS: $cc reader refuses empty input"
done

# A truncated file must be refused.
head -c 100 fixtures/parquet_dict_snappy.parquet > /tmp/parquet_truncated.parquet
if /tmp/parquet_reader_gcc /tmp/parquet_truncated.parquet >/dev/null 2>&1; then
  echo "truncated file was not rejected" >&2
  exit 1
fi
echo "PASS: truncated dictionary file refused"

# Build the Lean specification and executable checks.
lake build
for entry in "${fixtures[@]}"; do
  set -- $entry
  fixture="$1"
  expected="$2"
  lake exe parquetCheck "fixtures/${fixture}.parquet" > "/tmp/${fixture}_lean.actual"
  diff -u "fixtures/${expected}" "/tmp/${fixture}_lean.actual"
  echo "PASS: Lean $fixture matches expected relation"
done
if lake exe parquetCheck /tmp/parquet_truncated.parquet >/dev/null 2>&1; then
  echo "Lean parser accepted a truncated file" >&2
  exit 1
fi
echo "PASS: Lean parser refuses truncated input"

# If the sibling sqrl fixture is present, use it as an external Snappy +
# dictionary + multiple-row-group corpus and require C/Lean agreement.
people="${SQRL_FIXTURE:-../../../sqrl/fixtures/people.parquet}"
if [ -f "$people" ]; then
  /tmp/parquet_reader_gcc "$people" > /tmp/people_gcc.actual
  /tmp/parquet_reader_clang "$people" > /tmp/people_clang.actual
  diff -u /tmp/people_gcc.actual /tmp/people_clang.actual
  lake exe parquetCheck "$people" > /tmp/people_lean.actual
  diff -u /tmp/people_gcc.actual /tmp/people_lean.actual
  echo "PASS: external sqrl people.parquet C/Lean agreement"
fi
