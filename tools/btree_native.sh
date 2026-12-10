#!/usr/bin/env bash
#
# Run the native access check for the pinned btree page decoder.
#
# The probe in tests/btree/native_probe.c compiles the verbatim projection
# c/sqlite-btree/btree_pin.c under ASan/UBSan and drives btreeInitPage on
# hand-built 512-byte page images. The pager-shaped allocation carries the
# page's pcache line; the exact allocation has no byte after the page image.
#
# Exit status: 0 when every executed check passed, 1 when a check failed or
# the negative control passed, and 2 for a usage or setup error.

set -euo pipefail

export LC_ALL=C
export TZ=UTC

PROG=btree_native.sh
PROJECTION=c/sqlite-btree/btree_pin.c
PROJECTION_SHA=212c22468ad34f5ff8e4bdb730073651f42c64c010a2ecdcb7635a1488edd11e
HARNESS=tests/btree/native_probe.c

script_dir=${BASH_SOURCE[0]%/*}
if [ "$script_dir" = "${BASH_SOURCE[0]}" ]; then
  script_dir=.
fi
root=$(cd "$script_dir/.." && pwd)
cd "$root"

CC=${CC:-cc}
SOURCE=
negative=0

usage() {
  cat <<'EOF'
usage: bash tools/btree_native.sh [--cc CC] [--source DIR] [--negative] [--help]

  --cc CC        C compiler (default: $CC, else cc)
  --source DIR   pinned SQLite source tree; run the source pin check first
  --negative     run the control, then require the mutant to fail the lookahead row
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

while [ "$#" -gt 0 ]; do
  case "$1" in
    --cc)
      [ "$#" -ge 2 ] || die_usage "missing value for --cc"
      CC=$2
      shift 2
      ;;
    --source)
      [ "$#" -ge 2 ] || die_usage "missing value for --source"
      SOURCE=$2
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

[ -f "$PROJECTION" ] || die_setup "projection not found: $PROJECTION"
[ -f "$HARNESS" ] || die_setup "harness not found: $HARNESS"
command -v "$CC" >/dev/null 2>&1 || die_setup "compiler not found: $CC"
if [ -n "$SOURCE" ] && [ ! -d "$SOURCE" ]; then
  die_setup "source directory not found: $SOURCE"
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

pass=0
fail=0

pass_row() {
  printf 'PASS %s\n' "$1"
  pass=$((pass + 1))
}

fail_row() {
  printf 'FAIL %s: %s\n' "$1" "$2"
  fail=$((fail + 1))
}

finish() {
  printf 'btree: %d passed, %d failed\n' "$pass" "$fail"
  if [ "$fail" -eq 0 ]; then
    exit 0
  fi
  exit 1
}

has_line() {
  grep -Fxq -- "$2" "$1"
}

# --- optional pinned-source check ---------------------------------------

if [ -n "$SOURCE" ]; then
  if bash tools/btree_source_pin.sh --check --source "$SOURCE" \
      > "$tmp/pin.out" 2> "$tmp/pin.err"; then
    summary=$(tail -n 1 "$tmp/pin.out")
    if [ "$summary" = "22 passed, 0 failed" ]; then
      pass_row B0_source_pin
    else
      fail_row B0_source_pin "source pin summary: $summary"
    fi
  else
    cat "$tmp/pin.err" >&2
    fail_row B0_source_pin "the source pin check failed"
  fi
fi

# --- projection digest ---------------------------------------------------

digest=$(sha256sum -- "$PROJECTION" | cut -d' ' -f1)
if [ "$digest" = "$PROJECTION_SHA" ]; then
  pass_row B1_projection_digest
else
  fail_row B1_projection_digest "sha256 $digest, expected $PROJECTION_SHA"
fi

# --- compile both allocation shapes --------------------------------------

compiler_version=$("$CC" --version | head -n 1)
printf 'btree: compiler %s\n' "$compiler_version"

c_flags=(-std=c11 -Wall -Wextra -Werror -Wno-unused-function -O1 -g
  -fsanitize=address,undefined -fno-omit-frame-pointer -DNDEBUG
  -I c/sqlite-btree)

compile_pair() {
  local log=$1
  shift
  "$CC" "${c_flags[@]}" "$@" "$HARNESS" -o "$tmp/pager" > "$log" 2>&1 &&
    "$CC" "${c_flags[@]}" "$@" -DBTREE_EXACT_ALLOC "$HARNESS" -o "$tmp/exact" \
      >> "$log" 2>&1
}

run_env=()
if compile_pair "$tmp/build-static.log" -static-libasan -static-libubsan; then
  printf 'btree: sanitizer runtime static\n'
  compiled=1
elif compile_pair "$tmp/build-dynamic.log"; then
  libasan=$("$CC" -print-file-name=libasan.so)
  libubsan=$("$CC" -print-file-name=libubsan.so)
  case "$libasan" in
    /*) ;;
    *) die_setup "sanitizer runtime not found: libasan.so" ;;
  esac
  case "$libubsan" in
    /*) ;;
    *) die_setup "sanitizer runtime not found: libubsan.so" ;;
  esac
  run_env=(LD_LIBRARY_PATH="$(dirname "$libasan"):$(dirname "$libubsan")")
  printf 'btree: sanitizer runtime dynamic %s %s\n' "$libasan" "$libubsan"
  compiled=1
else
  compiled=0
fi

if [ "$compiled" -eq 1 ]; then
  pass_row B2_compile
else
  cat "$tmp/build-dynamic.log" >&2
  fail_row B2_compile "the probe did not compile under -Werror"
  finish
fi

run_bin() {
  if [ "${#run_env[@]}" -gt 0 ]; then
    env "${run_env[@]}" \
      ASAN_OPTIONS=detect_leaks=0:abort_on_error=0:symbolize=1 \
      UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1 "$@"
  else
    env \
      ASAN_OPTIONS=detect_leaks=0:abort_on_error=0:symbolize=1 \
      UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1 "$@"
  fi
}

# --- pager-shaped allocation ---------------------------------------------

pager_status=0
if run_bin "$tmp/pager" > "$tmp/pager.out" 2> "$tmp/pager.err"; then
  pager_status=0
else
  pager_status=$?
fi
cat "$tmp/pager.out"

if [ "$pager_status" -eq 0 ] &&
   has_line "$tmp/pager.out" \
     'btree: bounds maxLeaf 477 minLeaf 39 maxLocal 102 minLocal 39'; then
  pass_row B3_bounds
else
  fail_row B3_bounds "status $pager_status or the bounds line is absent"
fi

b4_ok=1
b4_detail=
for spec in \
  'leaf-table-ok ok' \
  'bad-flag corrupt' \
  'ncell-overflow corrupt' \
  'cell-pointer-below-first corrupt' \
  'cell-pointer-above-last corrupt' \
  'cell-size-overruns corrupt' \
  'interior-child ok' \
  'cell-pointer-unchecked ok'; do
  if ! has_line "$tmp/pager.out" "btree: case $spec"; then
    b4_ok=0
    b4_detail="missing 'btree: case $spec'"
  fi
done
if [ "$b4_ok" -eq 1 ]; then
  pass_row B4_decode_cases
else
  fail_row B4_decode_cases "$b4_detail"
fi

if has_line "$tmp/pager.out" 'btree: size page8100 131' &&
   has_line "$tmp/pager.out" 'btree: case page8100 corrupt'; then
  pass_row B5_page8100
else
  fail_row B5_page8100 "expected size 131 and a corrupt verdict"
fi

if has_line "$tmp/pager.out" 'btree: size page8001 4' &&
   has_line "$tmp/pager.out" 'btree: case page8001 ok'; then
  pass_row B6_page8001
else
  fail_row B6_page8001 "expected size 4 and an ok verdict"
fi

if has_line "$tmp/pager.out" 'btree: size floor 4' &&
   has_line "$tmp/pager.out" 'btree: case floor ok'; then
  pass_row B7_floor
else
  fail_row B7_floor "expected size 4 and an ok verdict"
fi

if has_line "$tmp/pager.out" 'btree: case lookahead corrupt' &&
   ! grep -Fq 'AddressSanitizer' "$tmp/pager.err"; then
  pass_row B8_lookahead_pager
else
  fail_row B8_lookahead_pager "expected a corrupt verdict and no sanitizer report"
fi

# --- exact 512-byte allocation -------------------------------------------

exact_good_status=0
if run_bin "$tmp/exact" good > "$tmp/exact-good.out" 2> "$tmp/exact-good.err"; then
  exact_good_status=0
else
  exact_good_status=$?
fi
cat "$tmp/exact-good.out"
if [ "$exact_good_status" -eq 0 ] &&
   has_line "$tmp/exact-good.out" 'btree: case exact-good ok' &&
   ! grep -Fq 'AddressSanitizer' "$tmp/exact-good.err"; then
  pass_row B9_exact_good_control
else
  fail_row B9_exact_good_control \
    "status $exact_good_status, verdict or sanitizer report unexpected"
fi

exact_lookahead_status=0
if run_bin "$tmp/exact" lookahead \
    > "$tmp/exact-lookahead.out" 2> "$tmp/exact-lookahead.err"; then
  exact_lookahead_status=0
else
  exact_lookahead_status=$?
fi
cat "$tmp/exact-lookahead.out"
lookahead_asan=0
if grep -Fq 'heap-buffer-overflow' "$tmp/exact-lookahead.err" &&
   grep -Fq 'READ of size 1' "$tmp/exact-lookahead.err" &&
   grep -Fq '512-byte region' "$tmp/exact-lookahead.err"; then
  lookahead_asan=1
  printf 'btree: asan exact-lookahead heap-buffer-overflow READ of size 1 512-byte region\n'
fi
if [ "$exact_lookahead_status" -ne 0 ] && [ "$lookahead_asan" -eq 1 ]; then
  pass_row B10_lookahead_exact_asan
else
  fail_row B10_lookahead_exact_asan \
    "status $exact_lookahead_status or the sanitizer markers are absent"
fi

# --- negative control ------------------------------------------------------

if [ "$negative" -eq 1 ]; then
  anchor='    if( pc+sz>usableSize ){'
  mutant='    if( pc+sz>usableSize+8 ){'
  mkdir -p "$tmp/negative"
  cp "$PROJECTION" "$tmp/negative/btree_pin.c"
  count=$(grep -Fxc -- "$anchor" "$tmp/negative/btree_pin.c" || true)
  if [ "$count" -ne 1 ]; then
    fail_row B11_negative "expected one mutation anchor, found $count"
  else
    sed 's|^    if( pc+sz>usableSize ){$|    if( pc+sz>usableSize+8 ){|' \
      "$tmp/negative/btree_pin.c" > "$tmp/negative/btree_pin.c.new"
    mv "$tmp/negative/btree_pin.c.new" "$tmp/negative/btree_pin.c"
    after=$(grep -Fxc -- "$anchor" "$tmp/negative/btree_pin.c" || true)
    replaced=$(grep -Fxc -- "$mutant" "$tmp/negative/btree_pin.c" || true)
    if [ "$after" -ne 0 ] || [ "$replaced" -ne 1 ]; then
      fail_row B11_negative "the mutation anchor did not change exactly once"
    elif "$CC" "${c_flags[@]}" -static-libasan -static-libubsan \
        -DBTREE_PIN_C="\"$tmp/negative/btree_pin.c\"" \
        "$HARNESS" -o "$tmp/negative_pager" > "$tmp/negative-build.log" 2>&1 ||
        "$CC" "${c_flags[@]}" \
        -DBTREE_PIN_C="\"$tmp/negative/btree_pin.c\"" \
        "$HARNESS" -o "$tmp/negative_pager" >> "$tmp/negative-build.log" 2>&1; then
      neg_status=0
      if run_bin "$tmp/negative_pager" \
          > "$tmp/negative.out" 2> "$tmp/negative.err"; then
        neg_status=0
      else
        neg_status=$?
      fi
      b11_ok=1
      b11_detail=
      if has_line "$tmp/negative.out" 'btree: case lookahead corrupt'; then
        b11_ok=0
        b11_detail="the mutant still rejects the lookahead page"
      fi
      for spec in \
        'leaf-table-ok ok' \
        'bad-flag corrupt' \
        'ncell-overflow corrupt' \
        'cell-pointer-below-first corrupt' \
        'cell-pointer-above-last corrupt' \
        'cell-size-overruns corrupt' \
        'interior-child ok' \
        'cell-pointer-unchecked ok' \
        'page8100 corrupt' \
        'page8001 ok' \
        'floor ok'; do
        if ! has_line "$tmp/negative.out" "btree: case $spec"; then
          b11_ok=0
          b11_detail="mutant row changed: missing 'btree: case $spec'"
        fi
      done
      if [ "$b11_ok" -eq 1 ]; then
        printf 'FAIL B8_lookahead_pager: the mutated projection accepts the lookahead page\n'
        pass_row B11_negative
      else
        fail_row B11_negative "$b11_detail"
      fi
    else
      cat "$tmp/negative-build.log" >&2
      fail_row B11_negative "the mutated probe did not compile"
    fi
  fi
fi

finish
