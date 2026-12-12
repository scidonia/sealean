#!/usr/bin/env bash
# Build the newuidmap conversion module and require every theorem's axiom
# report to name only the repository's allowed axioms, with no `sorryAx`.
# `Check.lean` also carries the executable fixture rows; elaborating it runs
# them.
#
# Run from anywhere; the script locates the project root. `LAKE` may name the
# pinned lake executable (for an elan install, ~/.elan/bin/lake).
#
#   run.sh                         full census (the gate)
#   run.sh --only name[,name...]   restrict the census to the named theorems;
#                                  the full Check.lean is still elaborated
set -euo pipefail

usage() {
  cat <<'EOF'
usage: run.sh [--only name[,name...]]

  --only   require an axiom report only for the named theorems (a narrower
           re-check uses this); Check.lean is elaborated in full either way
EOF
}

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$root"

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
else
  LAKE=${LAKE:-lake}
fi

only=""
while [ $# -gt 0 ]; do
  case "$1" in
    --only)
      if [ $# -lt 2 ] || [ -z "$2" ]; then
        echo "run.sh: --only needs a comma-separated name list" >&2
        exit 2
      fi
      only=$2
      shift 2
      ;;
    --only=*)
      only=${1#--only=}
      if [ -z "$only" ]; then
        echo "run.sh: --only needs a comma-separated name list" >&2
        exit 2
      fi
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "run.sh: unknown argument: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

theorems=(
  scanBody_denotes_body
  scanBody_of_denotes_body
  scan_some_denotes
  parseRef_sound
  parseRef_complete
  parseRef_ok_iff
  parseRef_range_of_negative
  parseRef_range_of_overflow
  parseRef_range_of_lt_lo
  parseRef_range_of_gt_hi
  parseRef_canceled_iff
  parseRef_notsup_iff
  a2iRef_eq_zero_iff
  a2iRef_eq_neg_one_iff
  a2iErrno_eq_range_iff
  okValue_eq_some
  parseRow_spec
  parseRow_sound
  parseRow_complete
  parseRow_none_of_upper
  parseRow_none_of_lower
  parseRow_none_of_count
  parseRows_spec
  parseRows_sound
  parseRows_complete
)

if [ -n "$only" ]; then
  IFS=',' read -ra requested <<<"$only"
  theorems=()
  for name in "${requested[@]}"; do
    name=${name#Sealean.Newuidmap.}
    name=${name//[[:space:]]/}
    if [ -z "$name" ]; then
      echo "run.sh: empty name in --only list" >&2
      exit 2
    fi
    theorems+=("$name")
  done
  if [ "${#theorems[@]}" -eq 0 ]; then
    echo "run.sh: --only list is empty" >&2
    exit 2
  fi
fi

"$LAKE" build Sealean.Newuidmap.Conversion

if ! out=$("$LAKE" env lean tests/newuidmap/conversion/Check.lean 2>&1); then
  printf '%s\n' "$out"
  echo "run.sh: Check.lean failed to elaborate" >&2
  exit 1
fi
printf '%s\n' "$out"

status=0

# Fixture census: the normative page records the guard-row count, and the
# evidence file must carry exactly that many. A deleted fixture row, or a page
# whose count drifted from the file, fails here.
doc="$root/docs/planning/newuidmap-conversion.md"
if [ ! -f "$doc" ]; then
  echo "run.sh: missing $doc" >&2
  status=1
else
  expected=$(grep -oE 'guard rows: [0-9]+' "$doc" | awk '{print $3}')
  if [ "$(printf '%s\n' "$expected" | grep -c . || true)" -ne 1 ]; then
    echo "run.sh: expected exactly one 'guard rows: <n>' line in $doc" >&2
    status=1
  else
    actual=$(grep -cE '^[[:space:]]*#guard' "$root/tests/newuidmap/conversion/Check.lean" || true)
    if [ "$expected" != "$actual" ]; then
      echo "run.sh: documented guard rows $expected != Check.lean $actual" >&2
      status=1
    else
      echo "run.sh: guard rows $expected match Check.lean"
    fi
  fi
fi
for name in "${theorems[@]}"; do
  count=$(grep -c "^'Sealean.Newuidmap.${name}'" <<<"$out" || true)
  if [ "$count" -ne 1 ]; then
    echo "axioms: expected exactly one report for Sealean.Newuidmap.${name}, found ${count}" >&2
    status=1
  fi
done

# The --only invocation restricts the axiom scan to the requested reports; the
# no-flag invocation scans everything.
reports=$out
if [ -n "$only" ]; then
  reports=""
  while IFS= read -r line; do
    for name in "${theorems[@]}"; do
      case "$line" in
        "'Sealean.Newuidmap.${name}'"*) reports+="${line}"$'\n'; break ;;
      esac
    done
  done <<<"$out"
fi

while IFS= read -r line; do
  names=${line#*\[}
  names=${names%\]}
  IFS=',' read -ra parts <<<"$names"
  for part in "${parts[@]}"; do
    ax=$(printf '%s' "$part" | tr -d '[:space:]')
    case "$ax" in
      propext|Classical.choice|Quot.sound) ;;
      *)
        echo "axioms: unexpected axiom '$ax' in: $line" >&2
        status=1
        ;;
    esac
  done
done < <(grep "depends on axioms:" <<<"$reports")

if grep -q "sorryAx" <<<"$reports"; then
  echo "axioms: sorryAx present" >&2
  status=1
fi

exit "$status"
