#!/usr/bin/env bash
# Build the frontend translation modules and run the translation driver.
#
# usage: check.sh [--admit]
#
# The default mode is `--admit`. The script writes only `.lake` and prints the
# driver's rows; it exits 0 when every selected row passed, 1 on a row failure
# and 2 on a usage or setup error.
set -uo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root" || exit 2

usage() {
  cat <<'EOF'
usage: check.sh [--admit]
  --admit   translate units/signature.c.i and check its signatures (default)
  --help    show this message
EOF
}

mode=
case "${1:-}" in
  --help|-h)
    [ $# -eq 1 ] || { usage >&2; exit 2; }
    usage
    exit 0
    ;;
  --admit)
    [ $# -eq 1 ] || { usage >&2; exit 2; }
    mode=--admit
    ;;
  "")
    mode=--admit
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

if ! "$LAKE" build Sealean.C.Frontend.Parser Sealean.C.Frontend.Translate; then
  exit 2
fi

"$LAKE" env lean --run tests/frontend/TranslateRun.lean "$mode"
status=$?
exit "$status"
