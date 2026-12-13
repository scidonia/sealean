#!/usr/bin/env bash
# The semantics-coverage gate's ladder mode: the committed construct census
# against the committed ladder, with no recorded dumps and no pinned tree.
#
# usage: run.sh [--ladder [--negative]] [--help]
#
# Modes (one selection; the flags carry no options):
#   --ladder    build Sealean.C.Source.Admission.Coverage, then run
#               CoverageRun.lean over c/newuidmap/admission/constructs.tsv and
#               tests/frontend/semantics-coverage/ladder.tsv
#   --negative  additionally mutate a copy of the ladder and require the
#               committed-bytes comparison to reject it
#
# --ladder needs no --dumps, --source or --build: this mode reads only committed
# files. Each selected mode prints one `PASS mode <name>` or `FAIL mode <name>`
# line; the driver's exit status is propagated.
#
# Exit 0 when every selected mode passed, 1 when one failed, 2 on a usage error.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd) || exit 2
cd "$root"

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/lean-bin/lake" ]; then
  LAKE="${HOME}/lean-bin/lake"
elif [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
else
  LAKE=${LAKE:-lake}
fi

coverage=tests/frontend/semantics-coverage

usage() {
  cat <<'USAGE'
usage: run.sh [--ladder [--negative]] [--help]
  --ladder    check the committed ladder against the committed construct census
  --negative  with --ladder, require the comparison to reject a perturbed copy
  --help
USAGE
}

ladder=0
negative=0

while [ $# -gt 0 ]; do
  case "$1" in
    --ladder)
      ladder=1
      shift
      ;;
    --negative)
      negative=1
      shift
      ;;
    --help|-h)
      usage
      exit 0
      ;;
    *)
      # The dump-based replay and the page check add --replay and --docs; until
      # then both, like any other unknown argument, are refused here.
      echo "run.sh: unknown argument: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

[ "$ladder" -eq 1 ] || {
  if [ "$negative" -eq 1 ]; then
    echo "run.sh: --negative needs --ladder" >&2
  else
    echo "run.sh: no mode selected" >&2
  fi
  usage >&2
  exit 2
}

if ! "$LAKE" build Sealean.C.Source.Admission.Coverage; then
  echo "FAIL mode ladder: lake build Sealean.C.Source.Admission.Coverage failed"
  exit 1
fi

driver_args=()
if [ "$negative" -eq 1 ]; then
  driver_args+=(--negative)
fi

status=0
"$LAKE" env lean --run "$coverage/CoverageRun.lean" \
  --ladder-file "$coverage/ladder.tsv" \
  --constructs-file c/newuidmap/admission/constructs.tsv \
  "${driver_args[@]}" || status=$?

if [ "$status" -ne 0 ]; then
  echo "FAIL mode ladder"
  exit "$status"
fi

echo "PASS mode ladder"
