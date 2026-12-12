#!/usr/bin/env bash
# Build the newuidmap extern module and require every theorem's axiom report to
# name only the repository's allowed axioms, with no `sorryAx`.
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

"$LAKE" build Sealean.Newuidmap.Extern
out=$("$LAKE" env lean tests/newuidmap/extern/Check.lean 2>&1)
printf '%s\n' "$out"

theorems=(
  Sealean.extern_step_effect
  Sealean.Newuidmap.nameAt_of_nameAtB
  Sealean.Newuidmap.passwdAt_of_passwdAtB
  Sealean.Newuidmap.statAt_of_statAtB
  Sealean.Newuidmap.decode_encode_u32
  Sealean.Newuidmap.NssHandle.Sound
  Sealean.Newuidmap.FileBackend.Sound
  Sealean.Newuidmap.FileBackend.Zero
  Sealean.Newuidmap.NssHandle.hasRangeUid_eq_true
  Sealean.Newuidmap.haveSubUids_nss_true
  Sealean.Newuidmap.haveSubUids_nss_status_false
  Sealean.Newuidmap.haveSubUids_nss_not_found_false
  Sealean.Newuidmap.haveSubUids_file
  Sealean.Newuidmap.haveSubUids_zero
  Sealean.Newuidmap.haveSubUids_positive
  Sealean.Newuidmap.haveSubUids_file_permits
  Sealean.Newuidmap.haveSubUids_file_covers
  Sealean.Newuidmap.haveSubUids_nss_permits
  Sealean.Newuidmap.haveSubUids_nss_covers
  Sealean.Newuidmap.covers_interval_iff
  Sealean.Newuidmap.covers_subinterval
  Sealean.Newuidmap.covers_point
  Sealean.Newuidmap.authorized_of_positive
  Sealean.Newuidmap.InRange.zero_false
  Sealean.Newuidmap.getuidKernel_satisfies
  Sealean.Newuidmap.getgidKernel_satisfies
  Sealean.Newuidmap.getMyPwentKernel_satisfies
  Sealean.Newuidmap.fstatKernel_satisfies
  Sealean.Newuidmap.openPidfdKernel_satisfies
  Sealean.Newuidmap.samedevOpenatKernel_satisfies
  Sealean.Newuidmap.writeFullKernel_satisfies
  Sealean.Newuidmap.writeFullKernel_rejects
  Sealean.Newuidmap.closeKernel_satisfies
  Sealean.Newuidmap.logStreamKernel_satisfies
  Sealean.Newuidmap.logSetPrognameKernel_satisfies
  Sealean.Newuidmap.logSetLogfdKernel_satisfies
  Sealean.Newuidmap.syslogKernel_satisfies
  Sealean.Newuidmap.getdefBoolKernel_satisfies
  Sealean.Newuidmap.getdefULongKernel_satisfies
  Sealean.Newuidmap.wantSubuidFile_eq_true
  Sealean.Newuidmap.wantSubuidFile_nss_false
  Sealean.Newuidmap.wantSubuidFile_zero_false
  Sealean.Newuidmap.haveSubUidsKernel_satisfies
  Sealean.Newuidmap.haveSubUidsKernel_true
  Sealean.Newuidmap.haveSubUidsKernel_positive
  Sealean.Newuidmap.guardOk_iff
  Sealean.Newuidmap.guard_rejects_uid
  Sealean.Newuidmap.guard_rejects_gid
  Sealean.Newuidmap.guard_rejects_target_uid
  Sealean.Newuidmap.guard_rejects_target_gid
  Sealean.Newuidmap.guard_accepts_aux_gid
  Sealean.Newuidmap.effectful_calls_step
  Sealean.Newuidmap.subUidOpenKernel_satisfies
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
