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

# Fixture census: the normative page records the guard-row count, and the
# evidence file must carry exactly that many. A deleted fixture row, or a page
# whose count drifted from the file, fails here. `#guard` is used only for the
# structural functions; a scan answer is never guarded.
doc="$root/docs/planning/newuidmap-env.md"
if [ ! -f "$doc" ]; then
  echo "run.sh: missing $doc" >&2
  status=1
else
  expected=$(grep -oE 'guard rows: [0-9]+' "$doc" | awk '{print $3}' || true)
  if [ "$(printf '%s\n' "$expected" | grep -c . || true)" -ne 1 ]; then
    echo "run.sh: expected exactly one 'guard rows: <n>' line in $doc" >&2
    status=1
  else
    actual=$(grep -cE '^[[:space:]]*#guard' "$root/tests/newuidmap/env/Check.lean" || true)
    if [ "$expected" != "$actual" ]; then
      echo "run.sh: documented guard rows $expected != Check.lean $actual" >&2
      status=1
    else
      echo "run.sh: guard rows $expected match Check.lean"
    fi
  fi
fi

exit "$status"
