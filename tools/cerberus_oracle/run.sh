#!/usr/bin/env bash
#
# Produce the Cabs JSON fixtures for the six pinned WAL and btree units, or
# verify the tracked ones without writing.
#
# The driver is the binary build.sh produces from the pinned source slice and
# --runtime is that slice's runtime directory. The runner stages a symlink
# farm, `repo -> --repo` and `prefix/lib/cerberus-lib/runtime -> --runtime`,
# and runs the exporter from the staging directory, so every path it records
# is relative to the stage and the bytes do not depend on where the checkout
# lives. A unit's compact fixture is the driver's pretty JSON with the
# line-leading indentation stripped and the lines joined, plus one trailing
# newline; the driver's own bytes are kept as <unit>.pretty.json in the stage.
#
# Exit status: 0 when every unit passed, 1 when a unit failed or a digest did
# not match the manifest, 2 on a usage or setup error.

set -uo pipefail
export LC_ALL=C
export TZ=UTC

PROG=cerberus_oracle/run.sh
script_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P) || exit 2

# The cpp vector is part of the recipe: it decides which branches of the unit
# are parsed. `-undef` leaves __GNUC__ undefined and `-D__attribute__(x)=`
# erases GNU attributes the fork parser rejects.
CPP='gcc -std=c11 -E -CC -Wno-builtin-macro-redefined -nostdinc -undef -D__cerb__ -D__attribute__(x)='

# The schema token names the TUnit shape and position field set the fixtures
# carry; check.sh asserts the same constant against the manifest.
SCHEMA=cabs-json/tunit/v1
MANIFEST_HEADER=$(printf 'unit\tfixture\tbytes\tsha256\tpretty_sha256\tschema')

# Manifest rows are sorted under LC_ALL=C, so this is also the row order.
UNITS=(btree_layout_probe btree_native_probe btree_pin wal_layout_probe wal_native_reference wal_pin)

binary=
runtime=
repo=
out=
verify=0
keep_stage=0
stage=
passed=0
failed=0
error_detail=

usage() {
  cat <<'EOF'
usage: bash tools/cerberus_oracle/run.sh --binary EXE --runtime DIR --repo DIR
                                        [--out DIR] [--verify] [--keep-stage]

  --binary EXE   driver built by build.sh (backend/driver/main.exe)
  --runtime DIR  runtime directory of the same build (WORK/src/runtime)
  --repo DIR     repository checkout that carries the six units
  --out DIR      fixture directory (default: REPO/tests/oracle/cabs)
  --verify       recompute both digests and compare them with the manifest;
                 write nothing
  --keep-stage   keep the staging directory and print its path
  --help         print this usage
EOF
}

die_usage() {
  printf '%s: %s\n' "$PROG" "$1" >&2
  usage >&2
  exit 2
}

die_setup() {
  printf '%s: %s\n' "$PROG" "$1" >&2
  exit 2
}

pass_row() {
  printf 'PASS %s\n' "$1"
  passed=$((passed + 1))
}

fail_row() {
  printf 'FAIL %s: %s\n' "$1" "$2"
  failed=$((failed + 1))
}

summarize() {
  printf 'run: %d passed, %d failed\n' "$passed" "$failed"
  if [ "$failed" -eq 0 ]; then
    exit 0
  fi
  exit 1
}

cleanup() {
  if [ -n "$stage" ] && [ "$keep_stage" -eq 0 ]; then
    rm -rf -- "$stage"
  fi
}
trap cleanup EXIT

while [ "$#" -gt 0 ]; do
  case "$1" in
    --binary)
      [ "$#" -ge 2 ] || die_usage "missing value for --binary"
      binary=$2
      shift 2
      ;;
    --runtime)
      [ "$#" -ge 2 ] || die_usage "missing value for --runtime"
      runtime=$2
      shift 2
      ;;
    --repo)
      [ "$#" -ge 2 ] || die_usage "missing value for --repo"
      repo=$2
      shift 2
      ;;
    --out)
      [ "$#" -ge 2 ] || die_usage "missing value for --out"
      out=$2
      shift 2
      ;;
    --verify)
      verify=1
      shift
      ;;
    --keep-stage)
      keep_stage=1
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

[ -n "$binary" ] || die_usage "missing --binary"
[ -n "$runtime" ] || die_usage "missing --runtime"
[ -n "$repo" ] || die_usage "missing --repo"
if [ "$verify" -eq 1 ] && [ "$keep_stage" -eq 1 ]; then
  die_usage "--keep-stage cannot be combined with --verify, which writes nothing"
fi

[ -f "$binary" ] || die_setup "driver not found: $binary"
[ -x "$binary" ] || die_setup "driver is not executable: $binary"
[ -d "$runtime" ] || die_setup "runtime directory not found: $runtime"
[ -d "$repo" ] || die_setup "repository not found: $repo"

# The driver spawns the cpp vector's command by name, so it must be on PATH;
# a missing compiler is a setup error, not six driver failures.
cpp_cmd=${CPP%% *}
command -v "$cpp_cmd" >/dev/null 2>&1 || die_setup "cpp command not found on PATH: $cpp_cmd (the pinned cpp vector invokes it)"

binary=$(readlink -f -- "$binary") || die_setup "cannot resolve $binary"
runtime=$(readlink -f -- "$runtime") || die_setup "cannot resolve $runtime"
repo=$(readlink -f -- "$repo") || die_setup "cannot resolve $repo"
if [ -z "$out" ]; then
  out=$repo/tests/oracle/cabs
fi

# The staging layout the exporter sees: repo, prefix, and the runtime
# installed under the prefix the driver resolves its libc headers from.
stage=$(mktemp -d "${TMPDIR:-/tmp}/cerberus-oracle.XXXXXX") || die_setup "cannot create a staging directory"
mkdir -p -- "$stage/prefix/lib/cerberus-lib" "$stage/pretty" "$stage/compact" || die_setup "cannot populate $stage"
ln -s -- "$runtime" "$stage/prefix/lib/cerberus-lib/runtime" || die_setup "cannot link $runtime into the stage"
ln -s -- "$repo" "$stage/repo" || die_setup "cannot link $repo into the stage"

unit_source() {
  case "$1" in
    wal_pin) printf '%s\n' c/sqlite/wal_pin.c ;;
    wal_layout_probe) printf '%s\n' c/sqlite/layout_probe.c ;;
    btree_pin) printf '%s\n' c/sqlite-btree/btree_pin.c ;;
    btree_layout_probe) printf '%s\n' c/sqlite-btree/layout_probe.c ;;
    wal_native_reference) printf '%s\n' tests/wal/native_reference.c ;;
    btree_native_probe) printf '%s\n' tests/btree/native_probe.c ;;
    *) return 1 ;;
  esac
}

# The btree native probe includes the pinned projection through a macro, so it
# needs the path as the stage sees it.
unit_extra() {
  case "$1" in
    btree_native_probe) printf '%s\n' 'BTREE_PIN_C="repo/c/sqlite-btree/btree_pin.c"' ;;
    *) printf '\n' ;;
  esac
}

raw_sha=
compact_bytes=
compact_sha=
unit_detail=

# Run one unit into the stage and compute both digests. The compact form strips
# only line-leading indentation, so the exporter's spacing inside a line is
# part of the fixture.
run_unit() {
  local unit=$1 src extra raw compact rc
  src=$(unit_source "$unit") || { unit_detail="unknown unit"; return 1; }
  [ -f "$repo/$src" ] || { unit_detail="unit source not found: $src"; return 1; }
  extra=$(unit_extra "$unit")
  raw=$stage/pretty/$unit.pretty.json
  compact=$stage/compact/$unit.cabs.json
  local args=(-I .)
  if [ -n "$extra" ]; then
    args+=(-D "$extra")
  fi
  ( cd -- "$stage" && CERB_INSTALL_PREFIX=prefix "$binary" --cabs-json --cpp "$CPP" "${args[@]}" "repo/$src" ) \
    > "$raw" 2> "$stage/driver.err"
  rc=$?
  if [ "$rc" -ne 0 ]; then
    unit_detail="driver exited $rc: $(tail -n 3 "$stage/driver.err" | tr '\n' ' ')"
    return 1
  fi
  sed -e 's/^[[:space:]]*//' "$raw" | tr -d '\n' > "$compact"
  printf '\n' >> "$compact"
  raw_sha=$(sha256sum -- "$raw" | cut -d' ' -f1)
  compact_bytes=$(wc -c < "$compact" | tr -d ' ')
  compact_sha=$(sha256sum -- "$compact" | cut -d' ' -f1)
  return 0
}

generate() {
  local unit rows=$stage/manifest.rows
  mkdir -p -- "$out" || die_setup "cannot create $out"
  : > "$rows"
  for unit in "${UNITS[@]}"; do
    if run_unit "$unit"; then
      cp -- "$stage/compact/$unit.cabs.json" "$out/$unit.cabs.json" || die_setup "cannot write $out/$unit.cabs.json"
      printf '%s\t%s.cabs.json\t%s\t%s\t%s\t%s\n' \
        "$unit" "$unit" "$compact_bytes" "$compact_sha" "$raw_sha" "$SCHEMA" >> "$rows"
      pass_row "$unit bytes=$compact_bytes compact_sha256=$compact_sha pretty_sha256=$raw_sha"
    else
      fail_row "$unit" "$unit_detail"
    fi
  done
  sort -o "$rows" "$rows"
  {
    printf '%s\n' "$MANIFEST_HEADER"
    cat -- "$rows"
  } > "$stage/manifest.tsv"
  cp -- "$stage/manifest.tsv" "$out/manifest.tsv" || die_setup "cannot write $out/manifest.tsv"
}

verify_all() {
  local manifest=$out/manifest.tsv unit want_unit want_fixture want_bytes want_sha want_pretty want_schema
  [ -f "$manifest" ] || die_setup "manifest not found: $manifest (run without --verify to generate it)"
  for unit in "${UNITS[@]}"; do
    if ! run_unit "$unit"; then
      fail_row "verify $unit" "$unit_detail"
      continue
    fi
    if ! want=$(awk -F'\t' -v u="$unit" 'NR > 1 && $1 == u { print; found = 1 } END { if (!found) exit 1 }' "$manifest"); then
      fail_row "verify $unit" "no manifest row for $unit"
      continue
    fi
    IFS=$'\t' read -r want_unit want_fixture want_bytes want_sha want_pretty want_schema <<< "$want"
    if [ "$want_unit" != "$unit" ] || [ "$want_fixture" != "$unit.cabs.json" ]; then
      fail_row "verify $unit" "manifest row names '$want_unit' / '$want_fixture'"
      continue
    fi
    if [ "$want_schema" != "$SCHEMA" ]; then
      fail_row "verify $unit" "manifest schema token '$want_schema', expected '$SCHEMA'"
      continue
    fi
    if [ "$want_bytes" != "$compact_bytes" ]; then
      fail_row "verify $unit" "compact bytes $compact_bytes, manifest $want_bytes"
      continue
    fi
    if [ "$want_sha" != "$compact_sha" ]; then
      fail_row "verify $unit" "compact sha256 $compact_sha, manifest $want_sha"
      continue
    fi
    if [ "$want_pretty" != "$raw_sha" ]; then
      fail_row "verify $unit" "pretty sha256 $raw_sha, manifest $want_pretty"
      continue
    fi
    pass_row "verify $unit bytes=$compact_bytes compact_sha256=$compact_sha pretty_sha256=$raw_sha"
  done
}

if [ "$verify" -eq 1 ]; then
  verify_all
else
  generate
  if [ "$keep_stage" -eq 1 ]; then
    printf 'stage: %s\n' "$stage"
  fi
fi

summarize
