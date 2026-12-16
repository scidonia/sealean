#!/usr/bin/env bash
# Build the newuidmap write module and run the trace driver on the tracked
# end-to-end corpus.
#
# usage: run.sh --print | --check | --write [CASES [ALLOC-CASE WRITE-CASE]]
#
# The first positional argument names the cases file; the next two name the
# allocation and write probes. Without positional arguments the tracked corpus
# and probes are used. `--print` prints the driver's output, `--check` compares
# it with the tracked trace, and `--write` replaces the tracked trace with it.
#
# Run from anywhere; the script locates the project root. `LAKE` may name the
# pinned lake executable (for an elan installation, ~/.elan/bin/lake). This
# driver is meant for the remote Lean lane; the shell harness never calls it.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd)
cd "$root"

PROG=trace/run.sh
DRIVER=tests/newuidmap/differential/trace/Trace.lean
TRACKED=tests/newuidmap/differential/e2e.trace.tsv

USAGE="usage: $PROG --print | --check | --write [CASES [ALLOC-CASE WRITE-CASE]]

  --print  print the driver's trace on stdout
  --check  compare the driver's trace with $TRACKED
  --write  replace $TRACKED with the driver's trace

  CASES, ALLOC-CASE and WRITE-CASE are given together or not at all; the
  defaults are tests/newuidmap/differential/e2e.cases.tsv, e2e-single and
  e2e-distinct.
  The script builds Sealean.Newuidmap.Write first. Exit status: 0 on success,
  1 when --check finds a difference, and 2 on a usage, build or driver error."

usage() {
  printf '%s\n' "$USAGE"
}

die_usage() {
  printf '%s: %s\n' "$PROG" "$1" >&2
  usage >&2
  exit 2
}

mode=
positional=()
while [ "$#" -gt 0 ]; do
  case $1 in
    --print|--check|--write)
      [ -z "$mode" ] || die_usage "duplicate mode: $1"
      mode=${1#--}
      shift
      ;;
    --help|-h)
      usage
      exit 0
      ;;
    -*)
      die_usage "unknown option: $1"
      ;;
    *)
      positional+=("$1")
      shift
      ;;
  esac
done

[ -n "$mode" ] || die_usage "one of --print, --check or --write is required"

case ${#positional[@]} in
  0)
    cases=tests/newuidmap/differential/e2e.cases.tsv
    alloc=e2e-single
    write_case=e2e-distinct
    ;;
  3)
    cases=${positional[0]}
    alloc=${positional[1]}
    write_case=${positional[2]}
    ;;
  *)
    die_usage "expected 0 or 3 positional arguments: CASES ALLOC-CASE WRITE-CASE"
    ;;
esac

if [ -z "${LAKE:-}" ]; then
  if [ -x "${HOME}/.elan/bin/lake" ]; then
    LAKE="${HOME}/.elan/bin/lake"
  else
    LAKE=lake
  fi
fi

if ! "$LAKE" build Sealean.Newuidmap.Write; then
  printf '%s: build of Sealean.Newuidmap.Write failed\n' "$PROG" >&2
  exit 2
fi

tmp=$(mktemp "${TMPDIR:-/tmp}/newuidmap-trace.XXXXXX") ||
  { printf '%s: cannot create a temporary file\n' "$PROG" >&2; exit 2; }
trap 'rm -f -- "$tmp"' EXIT

if ! "$LAKE" env lean --run "$DRIVER" "$cases" "$alloc" "$write_case" > "$tmp"; then
  printf '%s: the trace driver failed\n' "$PROG" >&2
  exit 2
fi

case $mode in
  print)
    cat -- "$tmp"
    ;;
  check)
    if cmp -s -- "$tmp" "$TRACKED"; then
      printf '%s: matches %s\n' "$PROG" "$TRACKED"
    else
      printf '%s: differs from %s\n' "$PROG" "$TRACKED" >&2
      diff -u -- "$TRACKED" "$tmp" >&2 || true
      exit 1
    fi
    ;;
  write)
    mv -- "$tmp" "$TRACKED"
    trap - EXIT
    printf '%s: wrote %s\n' "$PROG" "$TRACKED"
    ;;
esac
