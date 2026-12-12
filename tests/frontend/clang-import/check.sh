#!/usr/bin/env bash
# Build the Clang printed-text-AST importer and run the importer harness.
#
# usage: check.sh [--read] [--decls] [--exprs] [--refusals] [--help]
#
# The script builds `Sealean.C.Frontend.ClangImport` (which builds the reader
# and the vendored Cabs syntax), runs `ImportRun.lean`, prints the driver's
# rows, and exits 0 when every selected row passed, 1 on a row failure and 2 on
# a usage or setup error. It writes only `.lake`; every fixture it reads is
# committed under fixtures/.
set -uo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$root" || exit 2

usage() {
  cat <<'USAGE'
usage: check.sh [--read] [--decls] [--exprs] [--refusals] [--help]
  --read      read the committed excerpts and check the reader's four rows
  --decls     read the committed declaration excerpts and check the S2 rows
  --exprs     read the expression and statement excerpts and check the S3 rows
  --refusals  read the refusal excerpts and check the S3 refusal rows
  --help      show this message
  (no args)   run --read
USAGE
}

case "${1:-}" in
  --help|-h)
    [ $# -eq 1 ] || { usage >&2; exit 2; }
    usage
    exit 0
    ;;
esac

if [ $# -gt 0 ]; then
  for arg in "$@"; do
    case "$arg" in
      --read|--decls|--exprs|--refusals) ;;
      *) usage >&2; exit 2 ;;
    esac
  done
fi

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
else
  LAKE=${LAKE:-lake}
fi

if ! "$LAKE" build Sealean.C.Frontend.ClangImport; then
  exit 2
fi

"$LAKE" env lean --run tests/frontend/clang-import/ImportRun.lean "$@"
status=$?
exit "$status"
