#!/usr/bin/env bash
# Build the frontend translation modules and run the excluded structural
# diagnostics rows.
#
# usage: check.sh
#
# With no argument the script builds the parser, translator and source program
# modules through `lake` and runs StructuralDiagnosticsRun.lean, printing its
# rows. It exits 0 when every row passed, 1 on a row failure and 2 on a usage
# or setup error. It writes only `.lake`.
set -uo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$root" || exit 2

if [ $# -ne 0 ]; then
  echo "usage: check.sh" >&2
  exit 2
fi

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
else
  LAKE=${LAKE:-lake}
fi

if ! "$LAKE" build Sealean.C.Frontend.Parser Sealean.C.Frontend.Translate \
    Sealean.C.Source.Program; then
  exit 2
fi

"$LAKE" env lean --run tests/frontend/structural-diagnostics/StructuralDiagnosticsRun.lean
status=$?
exit "$status"
