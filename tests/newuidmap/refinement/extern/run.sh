#!/usr/bin/env bash
# Build the libc/syscall contract layer, check its axiom census, and compare the
# emitted symbol inventory with the frozen call and role tables.
#
# Run from anywhere; the script locates the project root. `LAKE` may name the
# pinned lake executable (for an elan install, ~/.elan/bin/lake).
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd)
cd "$root"

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/lean-bin/lake" ]; then
  LAKE="${HOME}/lean-bin/lake"
elif [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
else
  LAKE=${LAKE:-lake}
fi

check=tests/newuidmap/refinement/extern/Check.lean
checker=tests/newuidmap/refinement/extern/inventory-check.sh
calls=c/newuidmap/admission/calls.tsv
roles=c/newuidmap/admission/roles.tsv

# The number of `#guard` rows in Check.lean. This pins the check file's
# completeness; a guard whose fact is false still fails elaboration.
EXPECTED_GUARDS=43

"$LAKE" build Sealean.Semantics.ExternInventory Sealean.Semantics.ExternBridge

if ! out=$("$LAKE" env lean "$check" 2>&1); then
  printf '%s\n' "$out"
  echo "check: elaboration failed in $check" >&2
  exit 1
fi
printf '%s\n' "$out"

status=0

theorems=(
  Sealean.Extern.World.empty_wellFormed
  Sealean.Extern.errnoLocation_stable
  Sealean.Extern.errnoLocation_witness
  Sealean.Extern.open_laws
  Sealean.Extern.close_laws
  Sealean.Extern.read_laws
  Sealean.Extern.write_laws
  Sealean.Extern.fstat_laws
  Sealean.Extern.fopen_laws
  Sealean.Extern.fdopen_laws
  Sealean.Extern.fileno_laws
  Sealean.Extern.fclose_laws
  Sealean.Extern.fflush_laws
  Sealean.Extern.ferror_laws
  Sealean.Extern.getc_laws
  Sealean.Extern.putc_laws
  Sealean.Extern.fgets_laws
  Sealean.Extern.getline_laws
  Sealean.Extern.fseek_laws
  Sealean.Extern.stdio_laws
  Sealean.Extern.access_laws
  Sealean.Extern.link_laws
  Sealean.Extern.unlink_laws
  Sealean.Extern.rename_laws
  Sealean.Extern.utime_laws
  Sealean.Extern.fchmod_laws
  Sealean.Extern.fchown_laws
  Sealean.Extern.mkostemp_laws
  Sealean.Extern.path_laws
  Sealean.Extern.open_witness
  Sealean.Extern.close_witness
  Sealean.Extern.read_witness
  Sealean.Extern.write_witness
  Sealean.Extern.fstat_witness
  Sealean.Extern.stdio_witness
  Sealean.Extern.path_witness
  Sealean.Extern.malloc_laws
  Sealean.Extern.calloc_laws
  Sealean.Extern.realloc_laws
  Sealean.Extern.free_laws
  Sealean.Extern.strdup_laws
  Sealean.Extern.malloc_witness
  Sealean.Extern.calloc_witness
  Sealean.Extern.realloc_witness
  Sealean.Extern.free_witness
  Sealean.Extern.strdup_witness
  Sealean.Extern.passwd_lookup_laws
  Sealean.Extern.passwd_lock_laws
  Sealean.Extern.passwd_found_witness
  Sealean.Extern.passwd_absent_witness
  Sealean.Extern.passwd_lock_witness
  Sealean.Extern.strlen_length
  Sealean.Extern.strcmp_laws
  Sealean.Extern.strcpy_laws
  Sealean.Extern.strchr_spn_laws
  Sealean.Extern.memcpy_laws
  Sealean.Extern.strto_laws
  Sealean.Extern.sscanf_laws
  Sealean.Extern.format_laws
  Sealean.Extern.strlen_witness
  Sealean.Extern.strcmp_witness
  Sealean.Extern.strcpy_witness
  Sealean.Extern.strchr_witness
  Sealean.Extern.strto_witness
  Sealean.Extern.strto_erange_witness
  Sealean.Extern.vsnprintf_witness
  Sealean.Extern.sscanf_witness
  Sealean.Extern.credential_laws
  Sealean.Extern.fail_stop_laws
  Sealean.Extern.atexit_laws
  Sealean.Extern.time_laws
  Sealean.Extern.dl_laws
  Sealean.Extern.syslog_laws
  Sealean.Extern.qsort_laws
  Sealean.Extern.builtin_laws
  Sealean.Extern.syscall_laws
  Sealean.Extern.credential_witness
  Sealean.Extern.fail_stop_witness
  Sealean.Extern.atexit_witness
  Sealean.Extern.time_witness
  Sealean.Extern.dl_witness
  Sealean.Extern.syslog_witness
  Sealean.Extern.qsort_witness
  Sealean.Extern.builtin_witness
  Sealean.Extern.syscall_witness
  Sealean.Extern.rows_length
  Sealean.Extern.rows_symbols_nodup
  Sealean.Extern.rows_spellings_nodup
  Sealean.Extern.row_spec
  Sealean.Extern.rows_wellformed
  Sealean.Extern.role_counts
  Sealean.Extern.getopt_empty
  Sealean.Extern.time_random_empty
  Sealean.Extern.group_calls_empty
  Sealean.Extern.strlenKernel_satisfies
  Sealean.Extern.worldPreserving_step
  Sealean.Extern.worldPreserving_worldFrame
  Sealean.Extern.strlen_step
  Sealean.Extern.strlen_step_alice
)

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

guards=$(grep -c '^#guard' "$check" || true)
if [ "$guards" -ne "$EXPECTED_GUARDS" ]; then
  echo "guards: expected ${EXPECTED_GUARDS} #guard rows in ${check}, found ${guards}" >&2
  status=1
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
grep '^TABLE' <<<"$out" > "$tmp/table" || true

if positive=$(bash "$checker" --table "$tmp/table" --calls "$calls" --roles "$roles" 2>&1); then
  printf '%s\n' "$positive"
  if ! grep -qx 'INVENTORY: OK (85 symbols; 83 external + 2 compiler-builtin)' <<<"$positive"; then
    echo "inventory: positive comparison did not print its success line" >&2
    status=1
  fi
else
  printf '%s\n' "$positive"
  echo "inventory: positive comparison failed" >&2
  status=1
fi

for mode in drop extra role duplicate; do
  if mout=$(bash "$checker" --mutate "$mode" --table "$tmp/table" \
      --calls "$calls" --roles "$roles" 2>&1); then
    printf '%s\n' "$mout"
    echo "inventory: mutation '$mode' was accepted" >&2
    status=1
  else
    printf '%s\n' "$mout"
    if ! grep -qx "INVENTORY: REJECT $mode" <<<"$mout"; then
      echo "inventory: mutation '$mode' did not print INVENTORY: REJECT $mode" >&2
      status=1
    fi
  fi
done

if [ "$status" -ne 0 ]; then
  exit "$status"
fi

echo "EXTERN-CONTRACTS: OK"
