#!/usr/bin/env bash
# Build the frontend translation modules and run the translation driver.
#
# usage: check.sh [--admit | --unit | --refusals | --controls | --subset | --structural | --docs | --directives | --help]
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
usage: check.sh [--admit | --unit | --refusals | --controls | --subset | --structural | --docs | --directives | --help]
  --admit       translate units/signature.c.i and units/admitted.c.i
  --unit        check units/json_parser.c.i against the oracle fixture
  --refusals    refuse refusal/*.c.i per the manifest and check their twins
  --controls    perturb the decoded oracle Cabs and check the comparator
  --subset      check subset/manifest.tsv admitted programs and refusals
  --structural  check excluded structural form diagnostics and _Atomic refusals
  --docs        require docs/planning/c-frontend.md to state the admitted tokens
  --directives  check directive pragma and line-marker rows and refusals
  (no args)     run every group
  --help        show this message
EOF
}

case "${1:-}" in
  --help|-h)
    [ $# -eq 1 ] || { usage >&2; exit 2; }
    usage
    exit 0
    ;;
  --admit|--unit|--refusals|--controls|--subset|--structural|--docs|--directives)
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
    Sealean.C.Source.Program; then
  exit 2
fi

if ! "$LAKE" env lean -R tests/parser \
    -o "$stage/leanlib/CabsDiff.olean" \
    -i "$stage/leanlib/CabsDiff.ilean" \
    tests/parser/CabsDiff.lean; then
  exit 2
fi

LEAN_PATH="$stage/leanlib:$("$LAKE" env printenv LEAN_PATH)" \
  "$LAKE" env lean --run tests/frontend/TranslateRun.lean "$@"
status=$?
exit "$status"
