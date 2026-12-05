#!/usr/bin/env bash
# Compile the worked contract and the semantic checks, and require every
# `#print axioms` report to name only the repository's allowed axioms.
#
# Run from anywhere; the script locates the project root. `LAKE` may be set to
# the lake executable of the pinned toolchain (for an elan install,
# ~/.elan/bin/lake).
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root"

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
else
  LAKE=${LAKE:-lake}
fi
out=$("$LAKE" env lean Sealean/Checks.lean 2>&1)
printf '%s\n' "$out"

if ! grep -q "depends on axioms:" <<<"$out"; then
  echo "axioms: no axiom report was produced" >&2
  exit 1
fi

status=0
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
