#!/usr/bin/env bash
# usage: bash tests/checks/abi.sh [--negative]
#
# Build the pinned C JSON parser with a stock C compiler and run the ten
# native ABI smoke cases from tests/abi/abi_smoke.c. The default mode prints
# `abi: ten cases passed` on success. With --negative, first run the
# unmutated control, then rebuild the harness against a temporary copy of the
# parser whose success count store is replaced by `tape[1] = 0;` and require
# the harness to reject it. This observes the shipped C text's own entries
# and stores; it makes no claim about a compiler, a lowering, a machine, or
# the Lean model.
#
# Exit status: 0 on success, 1 on a failed case, compile failure, or missing
# negative marker, and 2 on a usage error or a broken mutation fixture.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root"

CC=${CC:-cc}
FLAGS='-std=c11 -O2 -Wall -Wextra -Werror'

usage() {
  echo "usage: bash tests/checks/abi.sh [--negative]" >&2
}

mode=default
if [ "$#" -gt 1 ]; then
  usage
  exit 2
fi
case "${1:-}" in
  "") ;;
  --negative) mode=negative ;;
  *)
    usage
    exit 2
    ;;
esac

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# The unmutated control must pass in both modes.
if ! "$CC" $FLAGS -I c tests/abi/abi_smoke.c c/json_parser.c -o "$tmp/abi_smoke"; then
  echo "abi: failed to build the ABI smoke harness" >&2
  exit 1
fi
if ! "$tmp/abi_smoke"; then
  echo "abi: ABI smoke cases failed" >&2
  exit 1
fi

if [ "$mode" = default ]; then
  echo "abi: ten cases passed"
  exit 0
fi

old='  tape[1] = s == 0 ? r / 16 : 0;'
count=$(grep -Fxc -- "$old" c/json_parser.c || true)
if [ "$count" -ne 1 ]; then
  echo "abi: expected exactly one count-store line in c/json_parser.c, found ${count}" >&2
  exit 2
fi

mkdir -p "$tmp/negative"
cp c/json_parser.h "$tmp/negative/json_parser.h"
sed 's|^  tape\[1\] = s == 0 ? r / 16 : 0;$|  tape[1] = 0;|' c/json_parser.c > "$tmp/negative/json_parser.c"

if grep -Fqx -- "$old" "$tmp/negative/json_parser.c"; then
  echo "abi: mutation left the count-store line in place" >&2
  exit 2
fi
if ! grep -Fqx -- '  tape[1] = 0;' "$tmp/negative/json_parser.c"; then
  echo "abi: mutation did not write the replacement count store" >&2
  exit 2
fi

if ! "$CC" $FLAGS -I "$tmp/negative" tests/abi/abi_smoke.c "$tmp/negative/json_parser.c" -o "$tmp/negative/abi_smoke"; then
  echo "abi: failed to build the mutated ABI smoke harness" >&2
  exit 1
fi

neg_status=0
neg_out=$("$tmp/negative/abi_smoke" 2>&1) || neg_status=$?
if [ "$neg_status" -eq 0 ]; then
  printf '%s\n' "$neg_out"
  echo "abi: mutated parser passed the harness" >&2
  exit 1
fi
if ! grep -Fqx -- 'abi: FAIL valid-null: header[1] expected 1 got 0' <<<"$neg_out"; then
  printf '%s\n' "$neg_out"
  echo "abi: mutated parser did not report the expected failure" >&2
  exit 1
fi

echo "abi: negative control rejected the count-store mutation"
