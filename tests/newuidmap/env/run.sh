#!/usr/bin/env bash
# Build the newuidmap environment module and require every theorem's axiom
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

"$LAKE" build Sealean.Newuidmap.Env
out=$("$LAKE" env lean tests/newuidmap/env/Check.lean 2>&1)
printf '%s\n' "$out"

theorems=(
  Sealean.Newuidmap.splitColon_spec
  Sealean.Newuidmap.splitColon_complete
  Sealean.Newuidmap.parseLine_sound
  Sealean.Newuidmap.parseLine_complete
  Sealean.Newuidmap.loadRows_sound
  Sealean.Newuidmap.numField_sound
  Sealean.Newuidmap.numField_complete
  Sealean.Newuidmap.resolveName_spec
  Sealean.Newuidmap.rowsOf_sound
  Sealean.Newuidmap.rowsOf_complete
  Sealean.Newuidmap.rowsOf_bounds
  Sealean.Newuidmap.snapshotCoherent_rowsOf
  Sealean.Newuidmap.env_scan_covers
  Sealean.Newuidmap.env_authorized
  Sealean.Newuidmap.PwNamesUnique
  Sealean.Newuidmap.NumField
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

# The fixture table's guard rows. `#guard` is used only for the structural
# functions (`splitColon`'s lemmas, `parseLine`, `loadRows`, `rowsOf`,
# `resolveName`, `numField`); a scan answer is never guarded.
declared_guards=23
guards=$(grep -c '^#guard' tests/newuidmap/env/Check.lean || true)
if [ "$guards" -ne "$declared_guards" ]; then
  echo "fixtures: expected ${declared_guards} #guard lines, found ${guards}" >&2
  status=1
fi

exit "$status"
