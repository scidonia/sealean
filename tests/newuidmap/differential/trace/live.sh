#!/usr/bin/env bash
# Print the live end-to-end trace for the tracked corpus.
#
# usage: live.sh CASES ALLOC-CASE WRITE-CASE
#
# The differential harness names this executable with --trace and compares its
# whole stdout with the tracked trace. trace/run.sh --print shares stdout
# between the build of Sealean.Newuidmap.Write and the driver, so this wrapper
# emits only the seven-field trace records and leaves everything else out. The
# build that run.sh performs is the same one --print performs; this script adds
# nothing to it, and run.sh's exit status is passed on.
set -euo pipefail

PROG=live.sh

if [ "$#" -ne 3 ]; then
  printf '%s: usage: %s CASES ALLOC-CASE WRITE-CASE\n' "$PROG" "$0" >&2
  exit 2
fi

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd)
tmp=$(mktemp "${TMPDIR:-/tmp}/newuidmap-live.XXXXXX") || {
  printf '%s: cannot create a temporary file\n' "$PROG" >&2
  exit 2
}
trap 'rm -f -- "$tmp"' EXIT

status=0
bash "$root/tests/newuidmap/differential/trace/run.sh" --print "$@" \
  > "$tmp" || status=$?
if [ "$status" -ne 0 ]; then
  exit "$status"
fi

awk -F'\t' 'NF == 7 && ($1 == "record" || $1 == "request" || $1 == "alloc" || $1 == "write")' \
  "$tmp"
