#!/usr/bin/env bash
# Build the newuidmap pilot module and require every declaration's axiom report
# to name only the repository's allowed axioms, with no `sorryAx`.
#
# Run from anywhere; the script locates the project root. `LAKE` may name the
# pinned lake executable (for an elan installation, ~/.elan/bin/lake).
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$root"

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/lean-bin/lake" ]; then
  LAKE="${HOME}/lean-bin/lake"
elif [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
else
  LAKE=${LAKE:-lake}
fi

"$LAKE" build Sealean.Newuidmap.Pilot
out=$("$LAKE" env lean tests/newuidmap/pilot/Check.lean 2>&1)
printf '%s\n' "$out"

theorems=(
  pilotVerifier
  pilotTwoRow
  pilotGapped
  selfMapInputs
  gapInputs
  pilotVerifier_fields
  pilot_coverRows_coherent
  pilot_gapped_coherent
  pilot_scan_selfmap
  pilot_scan_gapped
  pilot_coverRows_grant
  pilot_file_authorized
  pilot_inputs_of_scan
  pilot_accepted_request
  pilot_compose
  pilot_rejected
  pilot_write_witness
  pilot_selfmap_request
  pilot_reject_gapped
)

status=0
reports=$(grep -cE "^'Sealean\.Newuidmap\.[A-Za-z_][A-Za-z0-9_]*'" <<<"$out" || true)
if [ "$reports" -ne "${#theorems[@]}" ]; then
  echo "axioms: expected ${#theorems[@]} reports in Check.lean, found ${reports}" >&2
  status=1
fi
for name in "${theorems[@]}"; do
  count=$(grep -c "^'Sealean.Newuidmap.${name}'" <<<"$out" || true)
  if [ "$count" -ne 1 ]; then
    echo "axioms: expected exactly one report for Sealean.Newuidmap.${name}, found ${count}" >&2
    status=1
  fi
done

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
done < <(grep "depends on axioms:" <<<"$out")

if grep -q "sorryAx" <<<"$out"; then
  echo "axioms: sorryAx present" >&2
  status=1
fi

guard_rows=$(grep -cE '^[[:space:]]*#guard' tests/newuidmap/pilot/Check.lean || true)
if [ "$guard_rows" -ne 7 ]; then
  echo "axioms: expected 7 executable guard rows in Check.lean, found ${guard_rows}" >&2
  status=1
fi

exit "$status"
