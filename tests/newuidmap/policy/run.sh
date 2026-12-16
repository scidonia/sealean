#!/usr/bin/env bash
# Build the newuidmap policy module and require every theorem's axiom report to
# name only the repository's allowed axioms, with no `sorryAx`.
#
# Run from anywhere; the script locates the project root. `LAKE` may name the
# pinned lake executable (for an elan install, ~/.elan/bin/lake).
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$root"

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
else
  LAKE=${LAKE:-lake}
fi

"$LAKE" build Sealean.Newuidmap.Policy
out=$("$LAKE" env lean tests/newuidmap/policy/Check.lean 2>&1)
printf '%s\n' "$out"

theorems=(
  mem_iff_sub
  InRange.iff_add
  InRange.pos
  InRange.start_mem
  InRange.not_end
  MapRange.mem_toC
  ownerResolves_uid
  ownerResolves_name
  not_ownerResolves_of_uid_ne
  not_ownerResolves_of_name_not_mem
  Covers.owner_uid
  Covers.mono
  not_covers_nil
  Authorized.count_pos
  Authorized.of_covers
  Authorized.selfMap
  lastUid_le_u64Max
  lastUid_lt_two_pow
  lastUid_mod64
  lastUid_succ
  pointCovered_iff
  mem_candidates_iff
  length_candidates_le
  coversDecision_sound
  coversDecision_complete
  coversDecision_iff
  authorizedDecision_sound
  authorizedDecision_complete
  authorizedDecision_iff
  authorizedDecision_rejects_zero
  authorizedDecision_rejects_uncovered
)

status=0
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

exit "$status"
