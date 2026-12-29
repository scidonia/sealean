#!/usr/bin/env bash
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$here"

python3 scripts/gen_fixture.py

cc_list=(gcc clang)
for cc in "${cc_list[@]}"; do
  out="/tmp/parquet_reader_${cc}"
  "$cc" -std=c11 -Wall -Wextra -Werror -O2 \
    c/parquet_read.c c/parquet_main.c -o "$out"
  "$out" fixtures/parquet_core.parquet > "/tmp/parquet_${cc}.actual"
  diff -u fixtures/parquet_core.expected "/tmp/parquet_${cc}.actual"
  if "$out" /dev/null >/dev/null 2>&1; then
    echo "$cc: empty input was not rejected" >&2
    exit 1
  fi
  echo "PASS: $cc reader matches expected relation and refuses empty input"
done

# A truncated file must be refused.
head -c 100 fixtures/parquet_core.parquet > /tmp/parquet_truncated.parquet
if /tmp/parquet_reader_gcc /tmp/parquet_truncated.parquet >/dev/null 2>&1; then
  echo "truncated file was not rejected" >&2
  exit 1
fi
echo "PASS: truncated file refused"

# Build the Lean specification and executable checks.
lake build
lake exe parquetCheck fixtures/parquet_core.parquet > /tmp/parquet_lean.actual
diff -u fixtures/parquet_core.expected /tmp/parquet_lean.actual
if lake exe parquetCheck /tmp/parquet_truncated.parquet >/dev/null 2>&1; then
  echo "Lean parser accepted a truncated file" >&2
  exit 1
fi
echo "PASS: Lean parser matches expected relation and refuses truncated input"
