#!/usr/bin/env bash
# Build the Clang printed-text-AST reader and run the importer harness.
#
# usage: check.sh [--read | --help]
#
# The script builds `Sealean.C.Frontend.ClangAst`, runs
# `ImportRun.lean`, prints the driver's rows, and exits 0 when every selected
# row passed, 1 on a row failure and 2 on a usage or setup error. It writes
# only `.lake`; every fixture it reads is committed under fixtures/.
set -uo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$root" || exit 2

usage() {
  cat <<'EOF'
usage: check.sh [--read | --help]
  --read      read the committed excerpts and check the reader's four rows
  --help      show this message
  (no args)   run --read
EOF
}

case "${1:-}" in
  --help|-h)
    [ $# -eq 1 ] || { usage >&2; exit 2; }
    usage
    exit 0
    ;;
  --read)
    [ $# -eq 1 ] || { usage >&2; exit 2; }
    ;;
  "")
    ;;
  *)
    usage >&2
    exit 2
    ;;
esac

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
else
  LAKE=${LAKE:-lake}
fi

if ! "$LAKE" build Sealean.C.Frontend.ClangAst; then
  exit 2
fi

"$LAKE" env lean --run tests/frontend/clang-import/ImportRun.lean "$@"
status=$?
exit "$status"
