#!/usr/bin/env bash
# Build the newuidmap verifier-composition module and require every theorem's
# axiom report to name only the repository's allowed axioms, with no `sorryAx`.
# `Check.lean` also carries the executable fixture rows; elaborating it runs them.
#
# Run from anywhere; the script locates the project root. `LAKE` may name the
# pinned lake executable (for an elan installation, ~/.elan/bin/lake).
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$root"

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
else
  LAKE=${LAKE:-lake}
fi

"$LAKE" build Sealean.Newuidmap.Verify
out=$("$LAKE" env lean tests/newuidmap/verify/Check.lean 2>&1)
printf '%s\n' "$out"

theorems=(
  Sealean.Newuidmap.verifyRange_true_iff
  Sealean.Newuidmap.verifyRange_eq_false_iff
  Sealean.Newuidmap.verifyRange_sound
  Sealean.Newuidmap.verifyRows_some_iff
  Sealean.Newuidmap.verifyRows_none_iff
  Sealean.Newuidmap.verifyInputs_some_iff
  Sealean.Newuidmap.verifyInputs_none_iff
  Sealean.Newuidmap.verifyInputs_authorized
  Sealean.Newuidmap.verifyInputs_endpointRepresentable
  Sealean.Newuidmap.verify_of_nameBytes_at_caller
  Sealean.Newuidmap.authorized_of_nameBytes_at_caller
  Sealean.Newuidmap.twoRowFile_sound
  Sealean.Newuidmap.emptyFile_sound
  Sealean.Newuidmap.gappedFile_not_sound
  Sealean.Newuidmap.alicePlugin_sound
  Sealean.Newuidmap.alicePlugin_tie
  Sealean.Newuidmap.nameAt_nameMem
  Sealean.Newuidmap.twoRowKernelPost
  Sealean.Newuidmap.Verifier.ofFile
  Sealean.Newuidmap.Verifier.ofNss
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

guard_rows=$(grep -cE '^[[:space:]]*#guard' tests/newuidmap/verify/Check.lean || true)
if [ "$guard_rows" -ne 10 ]; then
  echo "axioms: expected 10 executable guard rows in Check.lean, found ${guard_rows}" >&2
  status=1
fi

exit "$status"
