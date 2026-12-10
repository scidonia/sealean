#!/usr/bin/env bash
#
# Validate the tracked Cabs fixtures and the recipe that produced them.
#
# The check is offline and read-only: it needs bash, coreutils and grep, no
# OCaml, no driver binary and no network, and it writes nothing to the fixture
# directory. It checks the manifest, both digests, the compact TUnit shape, the
# position objects, the recorded paths and the recipe pin. With --negative it
# also copies the fixtures to a temporary directory, mutates one, and requires
# the digest row to reject the copy in the same run.
#
# Exit status: 0 when every row passed, 1 when a row failed, 2 on a usage
# error.

set -uo pipefail
export LC_ALL=C
export TZ=UTC

PROG=cerberus_oracle/check.sh
script_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P) || exit 2
repo_root=$(cd -- "$script_dir/../.." && pwd -P) || exit 2
PINS=$script_dir/pins.tsv

# The schema token the manifest carries and the recipe that must match it.
SCHEMA=cabs-json/tunit/v1
MANIFEST_HEADER=$(printf 'unit\tfixture\tbytes\tsha256\tpretty_sha256\tschema')
RUNNER=tools/cerberus_oracle/run.sh

# Manifest rows are sorted under LC_ALL=C.
EXPECTED_UNITS=(btree_layout_probe btree_native_probe btree_pin wal_layout_probe wal_native_reference wal_pin)

dir=
negative=0
passed=0
failed=0

usage() {
  cat <<'EOF'
usage: bash tools/cerberus_oracle/check.sh --dir DIR [--negative]

  --dir DIR    fixture directory that carries manifest.tsv and the six
               <unit>.cabs.json files
  --negative   also require a mutated fixture copy to fail the digest row
  --help       print this usage
EOF
}

die_usage() {
  printf '%s: %s\n' "$PROG" "$1" >&2
  usage >&2
  exit 2
}

fail_row() {
  printf 'FAIL %s: %s\n' "$1" "$2"
}

# Run one row; a row prints its own FAIL detail and the counter adds it once.
row() {
  local name=$1
  shift
  if "$@"; then
    printf 'PASS %s\n' "$name"
    passed=$((passed + 1))
  else
    failed=$((failed + 1))
  fi
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --dir)
      [ "$#" -ge 2 ] || die_usage "missing value for --dir"
      dir=$2
      shift 2
      ;;
    --negative)
      negative=1
      shift
      ;;
    --help)
      usage
      exit 0
      ;;
    *)
      die_usage "unknown argument: $1"
      ;;
  esac
done

[ -n "$dir" ] || die_usage "missing --dir"
[ -d "$dir" ] || die_usage "fixture directory not found: $dir"

check_manifest() {
  local root=$1 m=$1/manifest.tsv unit fixture bytes sha pretty schema badrow n_fixtures
  [ -f "$m" ] || { fail_row manifest "$m not found"; return 1; }
  if [ "$(head -n 1 -- "$m")" != "$MANIFEST_HEADER" ]; then
    fail_row manifest "unexpected header: $(head -n 1 -- "$m")"
    return 1
  fi
  if [ "$(wc -l < "$m" | tr -d ' ')" -ne 7 ]; then
    fail_row manifest "expected 7 lines (header and six rows), found $(wc -l < "$m" | tr -d ' ')"
    return 1
  fi
  badrow=$(awk -F'\t' 'NF != 6 { print NR; exit }' "$m")
  if [ -n "$badrow" ]; then
    fail_row manifest "row $badrow does not have six tab-separated fields"
    return 1
  fi
  if [ "$(tail -n +2 -- "$m" | cut -f1)" != "$(printf '%s\n' "${EXPECTED_UNITS[@]}")" ]; then
    fail_row manifest "the row units are not the six expected units in LC_ALL=C order"
    return 1
  fi
  while IFS=$'\t' read -r unit fixture bytes sha pretty schema; do
    if [ "$fixture" != "$unit.cabs.json" ]; then
      fail_row manifest "$unit: fixture column is '$fixture'"
      return 1
    fi
    case $bytes in
      ''|*[!0-9]*) fail_row manifest "$unit: byte count is not a number: '$bytes'"; return 1 ;;
    esac
    if [[ ! $sha =~ ^[0-9a-f]{64}$ ]]; then
      fail_row manifest "$unit: compact digest is not a lowercase sha256: '$sha'"
      return 1
    fi
    if [[ ! $pretty =~ ^[0-9a-f]{64}$ ]]; then
      fail_row manifest "$unit: pretty digest is not a lowercase sha256: '$pretty'"
      return 1
    fi
    if [ "$schema" != "$SCHEMA" ]; then
      fail_row manifest "$unit: schema token '$schema', expected '$SCHEMA'"
      return 1
    fi
    if [ ! -f "$root/$fixture" ]; then
      fail_row manifest "$unit: fixture not found: $fixture"
      return 1
    fi
  done < <(tail -n +2 -- "$m")
  n_fixtures=$(find "$root" -maxdepth 1 -name '*.cabs.json' -type f | wc -l | tr -d ' ')
  if [ "$n_fixtures" -ne 6 ]; then
    fail_row manifest "expected six .cabs.json fixtures, found $n_fixtures"
    return 1
  fi
  return 0
}

# Both digests and the byte count must match the manifest; this is the row the
# negative control requires to fail on a mutated copy.
check_digest() {
  local root=$1 m=$1/manifest.tsv unit fixture bytes sha pretty schema f actual_bytes actual_sha
  [ -f "$m" ] || { fail_row digest "$m not found"; return 1; }
  while IFS=$'\t' read -r unit fixture bytes sha pretty schema; do
    f=$root/$fixture
    if [ ! -f "$f" ]; then
      fail_row digest "$unit: fixture not found: $fixture"
      return 1
    fi
    actual_bytes=$(wc -c < "$f" | tr -d ' ')
    actual_sha=$(sha256sum -- "$f" | cut -d' ' -f1)
    if [ "$actual_bytes" != "$bytes" ]; then
      fail_row digest "$unit: $actual_bytes bytes, manifest $bytes"
      return 1
    fi
    if [ "$actual_sha" != "$sha" ]; then
      fail_row digest "$unit: compact sha256 $actual_sha, manifest $sha"
      return 1
    fi
  done < <(tail -n +2 -- "$m")
  return 0
}

check_shape() {
  local root=$1 unit f prefix='{"tag": "TUnit","decls": [' prefixlen
  prefixlen=${#prefix}
  for unit in "${EXPECTED_UNITS[@]}"; do
    f=$root/$unit.cabs.json
    if [ ! -f "$f" ]; then
      fail_row shape "$unit: fixture not found: $unit.cabs.json"
      return 1
    fi
    if [ "$(wc -l < "$f" | tr -d ' ')" -ne 1 ]; then
      fail_row shape "$unit: expected one compact line"
      return 1
    fi
    if [ "$(tail -c 1 -- "$f" | od -An -tu1 | tr -d ' ')" != "10" ]; then
      fail_row shape "$unit: expected exactly one trailing newline"
      return 1
    fi
    if [ "$(head -c "$prefixlen" -- "$f")" != "$prefix" ]; then
      fail_row shape "$unit: does not begin with the TUnit opening tokens"
      return 1
    fi
    if ! tail -c 48 -- "$f" | grep -Eq '^],"digest": "[0-9a-f]{32}"\}$'; then
      fail_row shape "$unit: does not end with the digest closing tokens"
      return 1
    fi
  done
  return 0
}

# The exporter writes a position as the five fields file, line, col,
# lexing_file, lexing_line, with the numbers as JSON numbers. Exactly as many
# five-field objects as field occurrences means every occurrence belongs to a
# well-formed position and no field is encoded as a bare string.
check_positions() {
  local root=$1 unit f n_file n_lex n_line n_col n_lline n_obj
  for unit in "${EXPECTED_UNITS[@]}"; do
    f=$root/$unit.cabs.json
    if [ ! -f "$f" ]; then
      fail_row positions "$unit: fixture not found: $unit.cabs.json"
      return 1
    fi
    n_file=$(grep -o '"file": ' "$f" | wc -l | tr -d ' ')
    n_lex=$(grep -o '"lexing_file": ' "$f" | wc -l | tr -d ' ')
    n_line=$(grep -o '"line": ' "$f" | wc -l | tr -d ' ')
    n_col=$(grep -o '"col": ' "$f" | wc -l | tr -d ' ')
    n_lline=$(grep -o '"lexing_line": ' "$f" | wc -l | tr -d ' ')
    n_obj=$(grep -oE '\{"file": "[^"]*","line": [0-9]+,"col": [0-9]+,"lexing_file": "[^"]*","lexing_line": [0-9]+\}' "$f" | wc -l | tr -d ' ')
    if [ "$n_file" -eq 0 ] || [ "$n_file" -ne "$n_lex" ] || [ "$n_file" -ne "$n_line" ] \
      || [ "$n_file" -ne "$n_col" ] || [ "$n_file" -ne "$n_lline" ]; then
      fail_row positions "$unit: position field counts differ: file=$n_file lexing_file=$n_lex line=$n_line col=$n_col lexing_line=$n_lline"
      return 1
    fi
    if [ "$n_obj" -ne "$n_file" ]; then
      fail_row positions "$unit: $n_file field sets but $n_obj five-field position objects"
      return 1
    fi
  done
  return 0
}

# Every recorded path is under repo/ or prefix/. The exporter writes the
# runtime headers as ./prefix/..., which is the same tree.
check_paths() {
  local root=$1 unit f bad
  for unit in "${EXPECTED_UNITS[@]}"; do
    f=$root/$unit.cabs.json
    if [ ! -f "$f" ]; then
      fail_row paths "$unit: fixture not found: $unit.cabs.json"
      return 1
    fi
    bad=$(grep -oE '"(lexing_)?file": "[^"]*"' "$f" \
      | sed -E 's/^"[^"]*": "//; s/"$//; s#^\./##' \
      | grep -Ev '^(repo|prefix)/' \
      | head -n 1)
    if [ -n "$bad" ]; then
      fail_row paths "$unit: recorded path outside repo/ or prefix/: $bad"
      return 1
    fi
  done
  return 0
}

# The pin covers the runner: an edited run.sh makes the fixtures stale.
check_recipe() {
  local rows path want got
  if [ ! -f "$PINS" ]; then
    fail_row recipe "$PINS not found"
    return 1
  fi
  rows=$(awk -F'\t' '$1 == "pinned" && $2 == "recipe" { n++ } END { print n + 0 }' "$PINS")
  if [ "$rows" -ne 1 ]; then
    fail_row recipe "expected exactly one pinned recipe row, found $rows"
    return 1
  fi
  IFS=$'\t' read -r path want < <(awk -F'\t' '$1 == "pinned" && $2 == "recipe" { print $3 "\t" $4 }' "$PINS")
  if [ "$path" != "$RUNNER" ]; then
    fail_row recipe "pinned recipe path is '$path', expected '$RUNNER'"
    return 1
  fi
  if [ ! -f "$repo_root/$path" ]; then
    fail_row recipe "$path not found"
    return 1
  fi
  got=$(sha256sum -- "$repo_root/$path" | cut -d' ' -f1)
  if [ "$got" != "$want" ]; then
    fail_row recipe "$path sha256 $got, pinned $want"
    return 1
  fi
  return 0
}

# Same-run control: the digest row must accept the tracked fixtures and reject
# a copy with one byte appended.
check_negative() {
  local tmp mut out rc
  tmp=$(mktemp -d "${TMPDIR:-/tmp}/cerberus-oracle-check.XXXXXX") || {
    fail_row negative "cannot create a temporary directory"
    return 1
  }
  if ! cp -a -- "$dir"/. "$tmp"/ 2>/dev/null; then
    fail_row negative "cannot copy $dir to a temporary directory"
    rm -rf -- "$tmp"
    return 1
  fi
  mut=$tmp/$(awk -F'\t' 'NR == 2 { print $2 }' "$dir/manifest.tsv")
  if [ -z "$mut" ] || [ ! -f "$mut" ]; then
    fail_row negative "cannot locate a fixture to mutate"
    rm -rf -- "$tmp"
    return 1
  fi
  printf ' ' >> "$mut" || {
    fail_row negative "cannot mutate the copied fixture"
    rm -rf -- "$tmp"
    return 1
  }
  out=$(check_digest "$tmp" 2>&1)
  rc=$?
  rm -rf -- "$tmp"
  if [ "$rc" -eq 0 ]; then
    fail_row negative "the digest row accepted a mutated fixture copy"
    return 1
  fi
  printf '%s\n' "$out"
  return 0
}

row manifest check_manifest "$dir"
row digest check_digest "$dir"
row shape check_shape "$dir"
row positions check_positions "$dir"
row paths check_paths "$dir"
row recipe check_recipe
if [ "$negative" -eq 1 ]; then
  row negative check_negative
fi

printf '%d passed, %d failed\n' "$passed" "$failed"
if [ "$failed" -eq 0 ]; then
  exit 0
fi
exit 1
