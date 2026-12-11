#!/usr/bin/env bash
#
# Parser differential driver for the Lean C frontend.
#
# usage: tools/parser_differential.sh --vendor
#        tools/parser_differential.sh --help
#
# --vendor pins the vendored Cabs closure at Sealean/C/Frontend/Cabs.lean:
#   vendor-sha256      the file's sha256 equals CABS_SHA256
#   vendor-markers     exactly CABS_MODULES `vendored module` marker lines
#   vendor-imports     the four hoisted core imports and no other import line
#   vendor-provenance  the header names both pinned upstream commits
#
# --verify stages the oracle's cpp layout, preprocesses the six units with the
# pinned vector, builds the parser and the vendored decoder, and drives
# tests/parser/CabsRun.lean. --refusals feeds the checked-in snippets to the
# parser directly and needs no runtime. Every row prints `PASS <row>` or
# `FAIL <row>: <detail>`; the script resolves the repository root from its own
# location, writes only in its staging directory, and exits 0 when every row
# passed, 1 when a row failed, and 2 on a usage or setup error.
set -u
export LC_ALL=C

PROG=parser_differential.sh

CABS=Sealean/C/Frontend/Cabs.lean
CABS_SHA256=c7950dfe2fea2e8e355314d094c6d38cdaec868098ca62b5f8b185650cae50ac
CABS_MODULES=48
FORK_COMMIT=77229f8463f27c86b9ed1fa8d9cfbd8888b7d070
LEM_COMMIT=2220010bc25f0c5682d8200f016e786ee66d65c6

USAGE="usage: $PROG --vendor
       $PROG --verify [--refusals] [--negative] --runtime DIR [options]
       $PROG --refusals [--negative] [options]
       $PROG --help

  --vendor    vendor rows only; combines with nothing
  --verify    differential rows over the six fixtures plus the focused rows
  --refusals  refusal manifest rows and their affirmative twins
  --negative  modifier: perturb a decoded unit and require a comparator
              mismatch; with --refusals the twins are the control
  --runtime DIR  C2 runtime tree (required by --verify)
  --repo DIR     repository checkout (default: this script's root)
  --cc CMD       cpp command (default: gcc), invoked with the pinned vector
  --stage DIR    staging directory (default: a fresh temporary directory)"

usage() {
  printf '%s\n' "$USAGE" >&2
}

die_usage() {
  printf '%s: %s\n' "$PROG" "$1" >&2
  usage
  exit 2
}

die_setup() {
  printf '%s: %s\n' "$PROG" "$1" >&2
  exit 2
}

FAILED=0
PASSES=0
FAILS=0

row_pass() {
  printf 'PASS %s\n' "$1"
  PASSES=$((PASSES + 1))
}

row_fail() {
  printf 'FAIL %s: %s\n' "$1" "$2" >&2
  FAILS=$((FAILS + 1))
  FAILED=1
}

resolve_root() {
  local d
  d=$(dirname -- "$0")
  (CDPATH= cd -- "$d/.." && pwd -P)
}

check_vendor_sha256() {
  local file=$1 got
  if ! got=$(sha256sum -- "$file"); then
    row_fail vendor-sha256 "cannot hash $CABS"
    return
  fi
  got=${got%% *}
  if [ "$got" = "$CABS_SHA256" ]; then
    row_pass vendor-sha256
  else
    row_fail vendor-sha256 "expected $CABS_SHA256, got $got"
  fi
}

check_vendor_markers() {
  local file=$1 n
  n=$(grep -cE '^/- ===== vendored module .* ===== -/$' "$file" || true)
  if [ "$n" = "$CABS_MODULES" ]; then
    row_pass vendor-markers
  else
    row_fail vendor-markers "expected $CABS_MODULES marker lines, found $n"
  fi
}

check_vendor_imports() {
  local file=$1 actual missing="" unexpected count
  local -a expected=(
    'import Init.Data.String.Lemmas.Basic'
    'import Init.Data.String.Lemmas.IsEmpty'
    'import Lean.Data.Json.Parser'
    'import Lean.Data.Json.Printer'
  )
  actual=$(grep -E '^import ' "$file" || true)
  for imp in "${expected[@]}"; do
    printf '%s\n' "$actual" | grep -Fqx -- "$imp" || missing="$missing $imp"
  done
  if [ -n "$actual" ]; then
    unexpected=$(printf '%s\n' "$actual" | grep -Fvx -e "${expected[0]}" -e "${expected[1]}" -e "${expected[2]}" -e "${expected[3]}" || true)
  fi
  count=$(printf '%s\n' "$actual" | grep -cE '^import ' || true)
  if [ -n "$missing" ]; then
    row_fail vendor-imports "missing:$missing"
  elif [ -n "$unexpected" ]; then
    row_fail vendor-imports "unexpected import lines: $(printf '%s' "$unexpected" | tr '\n' ' ')"
  elif [ "$count" != "${#expected[@]}" ]; then
    row_fail vendor-imports "expected ${#expected[@]} import lines, found $count"
  else
    row_pass vendor-imports
  fi
}

check_vendor_provenance() {
  local file=$1 header missing=""
  header=$(awk '/^import / { exit } { print }' "$file")
  for commit in "$FORK_COMMIT" "$LEM_COMMIT"; do
    printf '%s\n' "$header" | grep -Fq -- "$commit" || missing="$missing $commit"
  done
  if [ -n "$missing" ]; then
    row_fail vendor-provenance "header does not name:$missing"
  else
    row_pass vendor-provenance
  fi
}

check_vendor() {
  local file="$ROOT/$CABS"
  if [ ! -f "$file" ]; then
    for row in vendor-sha256 vendor-markers vendor-imports vendor-provenance; do
      row_fail "$row" "missing $CABS"
    done
    return
  fi
  check_vendor_sha256 "$file"
  check_vendor_markers "$file"
  check_vendor_imports "$file"
  check_vendor_provenance "$file"
}

VENDOR=0
VERIFY=0
REFUSALS=0
NEGATIVE=0
RUNTIME=
REPO=
CC=gcc
STAGE=
STAGE_CREATED=0

while [ $# -gt 0 ]; do
  case "$1" in
    --help)
      usage
      exit 0
      ;;
    --vendor)
      VENDOR=1
      shift
      ;;
    --verify)
      VERIFY=1
      shift
      ;;
    --refusals)
      REFUSALS=1
      shift
      ;;
    --negative)
      NEGATIVE=1
      shift
      ;;
    --runtime|--repo|--cc|--stage)
      [ "$#" -ge 2 ] || die_usage "missing value for $1"
      case "$1" in
        --runtime) RUNTIME=$2 ;;
        --repo) REPO=$2 ;;
        --cc) CC=$2 ;;
        --stage) STAGE=$2 ;;
      esac
      shift 2
      ;;
    --)
      shift
      [ $# -eq 0 ] || die_usage "unexpected argument: $1"
      ;;
    -*)
      die_usage "unknown option: $1"
      ;;
    *)
      die_usage "unexpected argument: $1"
      ;;
  esac
done

if [ "$VENDOR" = 1 ] && { [ "$VERIFY" = 1 ] || [ "$REFUSALS" = 1 ] || [ "$NEGATIVE" = 1 ]; }; then
  die_usage "--vendor combines with nothing"
fi
if [ "$VENDOR" = 0 ] && [ "$VERIFY" = 0 ] && [ "$REFUSALS" = 0 ]; then
  die_usage "no mode selected"
fi
if [ "$NEGATIVE" = 1 ] && [ "$VERIFY" = 0 ] && [ "$REFUSALS" = 0 ]; then
  die_usage "--negative requires --verify or --refusals"
fi

ROOT=$(resolve_root) || die_usage "cannot resolve repository root"
[ -d "$ROOT" ] || die_usage "repository root not found: $ROOT"

if [ "$VENDOR" = 1 ]; then
  check_vendor
  exit "$FAILED"
fi

[ -n "$REPO" ] || REPO=$ROOT
[ -d "$REPO" ] || die_setup "repository not found: $REPO"
REPO=$(CDPATH= cd -- "$REPO" && pwd -P) || die_setup "cannot resolve $REPO"

MANIFEST=$REPO/tests/oracle/cabs/manifest.tsv
FIXTURE_DIR=$REPO/tests/oracle/cabs
CABSDIFF=$REPO/tests/parser/CabsDiff.lean
CABSRUN=$REPO/tests/parser/CabsRun.lean
FOCUSED=$REPO/tests/parser/focused
REFUSAL_DIR=$REPO/tests/parser/refusal

UNITS=(btree_layout_probe btree_native_probe btree_pin wal_layout_probe wal_native_reference wal_pin)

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

sha_of() {
  sha256sum -- "$1" | cut -d' ' -f1
}

manifest_sha() {
  awk -F'\t' -v u="$1" 'NR > 1 && $1 == u { print $4 }' "$MANIFEST"
}

cleanup_stage() {
  if [ "$STAGE_CREATED" = 1 ]; then
    rm -rf -- "$STAGE"
  fi
}

# Count the driver's rows into the summary.
count_driver_rows() {
  local out=$1 err=$2 line
  if [ -f "$out" ]; then
    while IFS= read -r line; do
      case "$line" in
        *status=pass*) PASSES=$((PASSES + 1)) ;;
        "PASS "*) PASSES=$((PASSES + 1)) ;;
        *status=refused*) FAILS=$((FAILS + 1)); FAILED=1 ;;
      esac
    done < "$out"
  fi
  if [ -f "$err" ]; then
    local n
    n=$(grep -c '^FAIL ' "$err" || true)
    FAILS=$((FAILS + n))
    [ "$n" -eq 0 ] || FAILED=1
  fi
}

run_driver() {
  local -a args=()
  local jobs=
  if [ "$VERIFY" = 1 ]; then
    jobs=$STAGE/jobs.tsv
    args+=("$jobs" --focused "$FOCUSED")
  fi
  if [ "$REFUSALS" = 1 ]; then
    args+=(--refusals "$REFUSAL_DIR")
  fi
  if [ "$NEGATIVE" = 1 ] && [ "$VERIFY" = 1 ]; then
    args+=(--negative)
  fi

  local repo_lean_path
  repo_lean_path=$(cd "$REPO" && lake env printenv LEAN_PATH 2>/dev/null || true)
  [ -n "$repo_lean_path" ] || repo_lean_path=$REPO/.lake/build/lib/lean

  local rc out=$STAGE/driver.out err=$STAGE/driver.err
  ( cd "$REPO" && LEAN_PATH="$STAGE/leanlib:$repo_lean_path" \
      "$LEAN" --run "$CABSRUN" "${args[@]}" ) > "$out" 2> "$err"
  rc=$?
  [ ! -f "$out" ] || cat "$out"
  [ ! -f "$err" ] || cat "$err" >&2
  count_driver_rows "$out" "$err"
  if [ "$rc" -eq 2 ]; then
    die_setup "CabsRun rejected its arguments"
  elif [ "$rc" -ne 0 ] && ! grep -q '^FAIL ' "$out" "$err" 2>/dev/null; then
    row_fail "driver" "exited $rc"
  fi
}

build_harness() {
  [ -f "$CABSDIFF" ] || die_setup "missing $CABSDIFF"
  [ -f "$CABSRUN" ] || die_setup "missing $CABSRUN"
  LEAN=$(command -v lean) || die_setup "lean not found on PATH"
  ( cd "$REPO" && lake build Sealean.C.Frontend.Parser ) \
    || die_setup "lake build Sealean.C.Frontend.Parser failed"
  mkdir -p "$STAGE/leanlib"
  ( cd "$REPO" && lake env lean -R "$(dirname -- "$CABSDIFF")" \
      -o "$STAGE/leanlib/CabsDiff.olean" -i "$STAGE/leanlib/CabsDiff.ilean" \
      "$CABSDIFF" ) || die_setup "cannot build $CABSDIFF"
}

stage_and_preprocess() {
  [ -n "$RUNTIME" ] || die_usage "--verify requires --runtime <DIR>"
  [ -d "$RUNTIME" ] || die_setup "runtime directory not found: $RUNTIME"
  command -v "$CC" >/dev/null 2>&1 \
    || die_setup "cpp command not found: $CC"

  if [ -z "$STAGE" ]; then
    STAGE=$(mktemp -d "${TMPDIR:-/tmp}/parser-differential.XXXXXX") \
      || die_setup "cannot create a staging directory"
    STAGE_CREATED=1
  else
    mkdir -p -- "$STAGE" || die_setup "cannot create $STAGE"
  fi
  trap cleanup_stage EXIT
  mkdir -p "$STAGE/cpp" "$STAGE/leanlib" "$STAGE/prefix/lib/cerberus-lib"
  ln -s -- "$REPO" "$STAGE/repo" || die_setup "cannot link $REPO into the stage"
  ln -s -- "$RUNTIME" "$STAGE/prefix/lib/cerberus-lib/runtime" \
    || die_setup "cannot link $RUNTIME into the stage"

  : > "$STAGE/jobs.tsv"
  local unit src extra
  for unit in "${UNITS[@]}"; do
    src=$(unit_source "$unit") || { row_fail "cpp-$unit" "unknown unit"; continue; }
    if [ ! -f "$REPO/$src" ]; then
      row_fail "cpp-$unit" "source not found: $src"
      continue
    fi
    local -a extra_args=()
    if [ "$unit" = btree_native_probe ]; then
      extra_args=(-D 'BTREE_PIN_C="repo/c/sqlite-btree/btree_pin.c"')
    fi
    if ! ( cd -- "$STAGE" && "$CC" \
        -std=c11 -E -CC -Wno-builtin-macro-redefined -nostdinc -undef -D__cerb__ \
        '-D__attribute__(x)=' -DCERB_WITH_LIB \
        -I prefix/lib/cerberus-lib/runtime/libc/include \
        -I prefix/lib/cerberus-lib/runtime/libc/include/posix \
        -I . \
        -include prefix/lib/cerberus-lib/runtime/libc/include/builtins.h \
        "${extra_args[@]}" "repo/$src" ) > "$STAGE/cpp/$unit.i" 2> "$STAGE/cpp/$unit.err"; then
      row_fail "cpp-$unit" "$(tail -n 3 "$STAGE/cpp/$unit.err" | tr '\n' ' ')"
      continue
    fi
    printf '%s\t%s\t%s\t%s\n' "$unit" "repo/$src" \
      "$STAGE/cpp/$unit.i" "$FIXTURE_DIR/$unit.cabs.json" >> "$STAGE/jobs.tsv"
  done
}

fixtures_before() {
  : > "$STAGE/fixtures.before"
  local unit fixture want got
  for unit in "${UNITS[@]}"; do
    fixture=$FIXTURE_DIR/$unit.cabs.json
    want=$(manifest_sha "$unit")
    if [ -z "$want" ]; then
      row_fail "fixtures-before-$unit" "no row in $MANIFEST"
      continue
    fi
    if [ ! -f "$fixture" ]; then
      row_fail "fixtures-before-$unit" "missing $fixture"
      continue
    fi
    got=$(sha_of "$fixture")
    printf '%s\t%s\n' "$unit" "$got" >> "$STAGE/fixtures.before"
    [ "$got" = "$want" ] \
      || row_fail "fixtures-before-$unit" "sha256 $got != manifest $want"
  done
}

fixtures_readonly() {
  local unit fixture want got before
  local ok=1
  for unit in "${UNITS[@]}"; do
    fixture=$FIXTURE_DIR/$unit.cabs.json
    want=$(manifest_sha "$unit")
    before=$(awk -F'\t' -v u="$unit" '$1 == u { print $2 }' "$STAGE/fixtures.before")
    got=$(sha_of "$fixture" 2>/dev/null || printf 'missing')
    if [ "$got" != "$want" ] || [ "$got" != "$before" ]; then
      ok=0
      row_fail "fixtures-readonly-$unit" \
        "before=$before after=$got manifest=$want"
    fi
  done
  if [ "$ok" = 1 ]; then
    row_pass fixtures-readonly
  else
    row_fail fixtures-readonly "a fixture changed or no longer matches the manifest"
  fi
}

[ -f "$MANIFEST" ] || die_setup "fixture manifest not found: $MANIFEST"

if [ "$VERIFY" = 1 ]; then
  [ -d "$FOCUSED" ] || die_setup "focused snippet directory not found: $FOCUSED"
  stage_and_preprocess
  fixtures_before
  build_harness
  run_driver
  fixtures_readonly
else
  [ -f "$REFUSAL_DIR/manifest.tsv" ] \
    || die_setup "refusal manifest not staged: $REFUSAL_DIR/manifest.tsv"
  STAGE=$(mktemp -d "${TMPDIR:-/tmp}/parser-refusals.XXXXXX") \
    || die_setup "cannot create a staging directory"
  STAGE_CREATED=1
  trap cleanup_stage EXIT
  build_harness
  run_driver
fi

printf '%d passed, %d failed\n' "$PASSES" "$FAILS"
if [ "$FAILS" -eq 0 ]; then
  exit 0
fi
exit 1
