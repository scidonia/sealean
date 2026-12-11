#!/usr/bin/env bash
# Build the source and frontend modules and run the coverage driver.
#
# usage: check.sh [--source | --admit | --cabs | --controls | --docs | --help]
#
# With no argument the driver runs every group. The script builds the library
# modules and the staged Cabs decoder, prints the driver's rows, and exits 0
# when every selected row passed, 1 on a row failure and 2 on a usage or setup
# error. It writes only a temporary stage directory and `.lake`.
set -uo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root" || exit 2

usage() {
  cat <<'EOF'
usage: check.sh [--source | --admit | --cabs | --controls | --docs | --help]
  --source    typing and execution of the source expression layer
  --admit     translate focused C units and compare the whole Program
  --cabs      decode the Cabs fixtures and pin their construct counts
  --controls  mutation controls that fail when a rule is removed or inverted
  --docs      require the boundary page to state the recorded tokens
  (no args)   run every group
  --help      show this message
EOF
}

case "${1:-}" in
  --help|-h)
    [ $# -eq 1 ] || { usage >&2; exit 2; }
    usage
    exit 0
    ;;
  --source|--admit|--cabs|--controls|--docs)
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

stage=$(mktemp -d) || exit 2
trap 'rm -rf "$stage"' EXIT

mkdir -p "$stage/leanlib"

if ! "$LAKE" build Sealean.C.Frontend.Parser Sealean.C.Frontend.Translate \
    Sealean.C.Source.Exec Sealean.C.Source.Program Sealean.C.Source.Compose; then
  exit 2
fi

if ! "$LAKE" env lean -R tests/parser \
    -o "$stage/leanlib/CabsDiff.olean" \
    -i "$stage/leanlib/CabsDiff.ilean" \
    tests/parser/CabsDiff.lean; then
  exit 2
fi

LEAN_PATH="$stage/leanlib:$("$LAKE" env printenv LEAN_PATH)" \
  "$LAKE" env lean --run tests/coverage-c/CoverageRun.lean "$@"
status=$?
exit "$status"
