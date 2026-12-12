#!/usr/bin/env bash
# Build the newuidmap file-backend module and require every theorem's axiom
# report to name only the repository's allowed axioms, with no `sorryAx`.
#
# Run from anywhere; the script locates the project root. `LAKE` may name the
# pinned lake executable (for an elan install, ~/.elan/bin/lake).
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

"$LAKE" build Sealean.Newuidmap.File
out=$("$LAKE" env lean tests/newuidmap/file/Check.lean 2>&1)
printf '%s\n' "$out"

theorems=(
  Sealean.Newuidmap.scan_exhausted
  Sealean.Newuidmap.scan_none
  Sealean.Newuidmap.scan_final
  Sealean.Newuidmap.scan_advance
  Sealean.Newuidmap.haveRange_pos
  Sealean.Newuidmap.haveRange_zero
  Sealean.Newuidmap.LookupSound
  Sealean.Newuidmap.LookupCovers
  Sealean.Newuidmap.scan_step
  Sealean.Newuidmap.scan_measure
  Sealean.Newuidmap.scan_sound
  Sealean.Newuidmap.haveRange_covers
  Sealean.Newuidmap.scan_complete
  Sealean.Newuidmap.haveRange_complete
  Sealean.Newuidmap.ofLookup_sound
  Sealean.Newuidmap.ofLookup_zero
  Sealean.Newuidmap.firstRow_mem
  Sealean.Newuidmap.firstRow_spec
  Sealean.Newuidmap.firstRow_complete
  Sealean.Newuidmap.findRange_lookupSound
  Sealean.Newuidmap.findRange_lookupCovers
  Sealean.Newuidmap.findRange_realizes
  Sealean.Newuidmap.scanBackend_sound
  Sealean.Newuidmap.scanBackend_zero
  Sealean.Newuidmap.scanBackend_covers
  Sealean.Newuidmap.scanBackend_complete
)

status=0
for name in "${theorems[@]}"; do
  count=$(grep -c "^'${name}'" <<<"$out" || true)
  if [ "$count" -ne 1 ]; then
    echo "axioms: expected exactly one report for ${name}, found ${count}" >&2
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

exit "$status"
