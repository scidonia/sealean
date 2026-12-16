#!/usr/bin/env bash
# Build the newuidmap serializer module and require every theorem's axiom report
# to name only the repository's allowed axioms, with no `sorryAx`.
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

"$LAKE" build Sealean.Newuidmap.Serialize
out=$("$LAKE" env lean tests/newuidmap/serialize/Check.lean 2>&1)
printf '%s\n' "$out"

theorems=(
  ulongDigits_eq
  bufsize_eq
  digitByte_toNat
  isDigitByte_digitByte
  digitValue_digitByte
  digitBytes_all_digits
  digitCount_pos
  two_pow_64_le_ten_pow_20
  digitCount_le_twenty
  digitCount_le_ulongDigits
  encodeRow_length
  encodeRow_length_pos
  encode_length
  encodeRow_length_le
  encode_length_le
  encode_length_add_one_le_bufsize
  encode_length_lt_bufsize
  bytesValue_map_digitByte
  bytesValue_digitBytes
  digitsRun_digits
  digitsRun_append_sep
  digitsRun_digitBytes
  parseField_digitBytes
  parseRow_encodeRow
  decodeRowsAux_encode
  decode_encode
  encode_injective
  eq_of_map_swap_eq_self
  encode_swap_ne
  seprintfStep_fit
  seprintfStep_advance
  loopEncode_fit
  loopEncode_from_zero
  decode_nil
  decode_rejects_blank_row
  decode_rejects_missing_newline
  decode_rejects_missing_field
  decode_rejects_non_digit
  encode_sampleRows
  decode_sampleBytes
  encode_sampleRows_swap_ne
  loopEncode_emits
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
