#!/usr/bin/env bash
#
# Behavior contract for the advertised newuidmap source-pin route.
#
# Usage: bash c/newuidmap/pin_contract.sh --source DIR
#
# Fifteen independent assertions A0-A13, one PASS/FAIL line each, a final
# "N passed, M failed" line, and exit 0 iff every assertion passed. Exit 2 is
# reserved for the harness's own usage or setup errors. Every temporary copy
# lives under mktemp -d and is removed on exit; nothing is written inside the
# repository.
#
# The assertions are independent of the pin tool: digests are recomputed with
# sha256sum from the parsed TSV rows, map bounds and anchors are checked with
# awk/sed/grep, and the mutation detectors drive the tool's CLI as a black box.

set -u

export LC_ALL=C
export TZ=UTC

PROG=pin_contract.sh
SUMMARY='67 passed, 0 failed, 2 skipped'
PINS_HEADER=$(printf 'role\tpath\tsha256')
MAP_HEADER=$(printf 'consumer\tpath\tstart\tend\tanchor')

usage() {
  cat <<'EOF'
usage: bash c/newuidmap/pin_contract.sh --source DIR

  --source DIR   shadow-utils source tree at the pinned commit

Prints one PASS <id> <detail> or FAIL <id> <detail> line for each of the
fifteen assertions A0-A13 and a final "N passed, M failed" line. Exits 0 iff
all fifteen passed, 1 when an assertion failed, and 2 only for its own usage
or setup errors.
EOF
}

die_usage() {
  printf '%s: %s\n' "$PROG" "$1" >&2
  usage >&2
  exit 2
}

SOURCE=

while [ $# -gt 0 ]; do
  case "$1" in
    --help|-h)
      usage
      exit 0
      ;;
    --source)
      [ $# -ge 2 ] || die_usage "missing value for --source"
      SOURCE=$2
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

[ -n "$SOURCE" ] || die_usage "--source DIR is required"
[ -d "$SOURCE" ] || die_usage "source directory not found: $SOURCE"

SOURCE=$(CDPATH= cd -- "$SOURCE" && pwd -P) ||
  die_usage "cannot resolve --source: $SOURCE"
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd -P) ||
  die_usage "cannot resolve the repository root"
[ -d "$ROOT" ] || die_usage "repository root not found: $ROOT"

TMP_W=$(mktemp -d) || die_usage "cannot create a temporary directory"
cleanup() { rm -rf -- "$TMP_W"; }
trap cleanup EXIT

PASSED=0
FAILED=0
pass() { PASSED=$((PASSED + 1)); printf 'PASS %s %s\n' "$1" "$2"; }
fail() { FAILED=$((FAILED + 1)); printf 'FAIL %s %s\n' "$1" "$2"; }

PINS=$ROOT/c/newuidmap/pins.tsv
MAP=$ROOT/c/newuidmap/source-map.tsv
PIN_SCRIPT=$ROOT/tools/newuidmap_source_pin.sh

# Copy the tracked source slice named by pins.tsv from the caller's tree.
# The rows are parsed, never retyped, so the copy cannot silently disagree
# with the manifest.
copy_source_slice() {
  local dest=$1 role path sha
  mkdir -p -- "$dest" || return 1
  while IFS=$'\t' read -r role path sha || [ -n "$role" ]; do
    [ -n "$role" ] || continue
    [ -n "$path" ] || continue
    mkdir -p -- "$dest/$(dirname -- "$path")" || return 1
    cp -- "$SOURCE/$path" "$dest/$path" || return 1
  done < <(tail -n +2 -- "$PINS")
}

# Copy the minimal repository view the pin tool needs: the tool and the two
# tracked tables.
copy_repo_view() {
  local dest=$1
  mkdir -p -- "$dest/tools" "$dest/c/newuidmap" || return 1
  cp -- "$PIN_SCRIPT" "$dest/tools/newuidmap_source_pin.sh" || return 1
  cp -- "$PINS" "$dest/c/newuidmap/pins.tsv" || return 1
  cp -- "$MAP" "$dest/c/newuidmap/source-map.tsv" || return 1
}

# Drive the tool's advertised --check route as a black box; stdout and stderr
# are combined so the caller can look for either PASS/SKIP or FAIL rows.
run_detector() {
  bash "$1/tools/newuidmap_source_pin.sh" --check --source "$2" >"$3" 2>&1
}

last_line() {
  tail -n 1 -- "$1" 2>/dev/null || true
}

# --- A0: help ---------------------------------------------------------------
check_a0() {
  local out rc
  if [ ! -f "$PIN_SCRIPT" ]; then
    fail A0 "help: tools/newuidmap_source_pin.sh is absent"
    return
  fi
  out=$(bash "$PIN_SCRIPT" --help 2>&1)
  rc=$?
  if [ "$rc" -ne 0 ]; then
    fail A0 "help: --help exited $rc"
    return
  fi
  if ! printf '%s\n' "$out" | grep -qi 'usage:'; then
    fail A0 "help: --help did not print a usage line"
    return
  fi
  pass A0 "help: --help exits 0 and prints a usage line"
}

# --- A0b: usage errors ------------------------------------------------------
check_a0b() {
  local rc1 rc2
  if [ ! -f "$PIN_SCRIPT" ]; then
    fail A0b "usage: tools/newuidmap_source_pin.sh is absent"
    return
  fi
  bash "$PIN_SCRIPT" --check >/dev/null 2>&1
  rc1=$?
  bash "$PIN_SCRIPT" --print-map --source "$SOURCE" >/dev/null 2>&1
  rc2=$?
  if [ "$rc1" -ne 2 ]; then
    fail A0b "usage: --check without --source exited $rc1, expected 2"
    return
  fi
  if [ "$rc2" -ne 2 ]; then
    fail A0b "usage: --print-map with --source exited $rc2, expected 2"
    return
  fi
  pass A0b "usage: missing --source and --print-map --source both exit 2"
}

# --- A1: the advertised route reports green ---------------------------------
check_a1() {
  local rc last
  if [ ! -f "$PIN_SCRIPT" ]; then
    fail A1 "check: tools/newuidmap_source_pin.sh is absent"
    return
  fi
  bash "$PIN_SCRIPT" --check --source "$SOURCE" \
    >"$TMP_W/a1.out" 2>"$TMP_W/a1.err"
  rc=$?
  if [ "$rc" -ne 0 ]; then
    fail A1 "check: --check exited $rc, expected 0"
    return
  fi
  last=$(last_line "$TMP_W/a1.out")
  if [ "$last" != "$SUMMARY" ]; then
    fail A1 "check: final line is \"$last\", expected \"$SUMMARY\""
    return
  fi
  pass A1 "check: --check exits 0 with \"$SUMMARY\""
}

# --- A2: independent digest verification ------------------------------------
check_a2() {
  local header err= rows=0 config=0 pinned=0 template=0 ok=0
  local role path sha
  if [ ! -f "$PINS" ]; then
    fail A2 "digests: c/newuidmap/pins.tsv is absent"
    return
  fi
  IFS= read -r header < "$PINS" || header=
  if [ "$header" != "$PINS_HEADER" ]; then
    err="header is not role/path/sha256"
  fi
  : >"$TMP_W/a2.check"
  while IFS=$'\t' read -r role path sha || [ -n "$role" ]; do
    [ -n "$role$path$sha" ] || continue
    rows=$((rows + 1))
    case "$role" in
      config)
        config=$((config + 1))
        [ "$path" = configure.ac ] ||
          [ -n "$err" ] || err="config row names $path, expected configure.ac"
        ;;
      pinned)
        pinned=$((pinned + 1))
        ;;
      template)
        template=$((template + 1))
        [ "$path" = libsubid/subid.h.in ] ||
          [ -n "$err" ] || err="template row names $path, expected libsubid/subid.h.in"
        ;;
      *)
        [ -n "$err" ] || err="unknown role \"$role\""
        ;;
    esac
    if [ -z "$path" ]; then
      [ -n "$err" ] || err="a row has an empty path"
    fi
    if ! [[ "$sha" =~ ^[0-9a-f]{64}$ ]]; then
      [ -n "$err" ] || err="row $path has a digest that is not 64 hex digits"
    fi
    printf '%s  %s\n' "$sha" "$path" >>"$TMP_W/a2.check"
  done < <(tail -n +2 -- "$PINS")

  if [ "$rows" -ne 57 ]; then
    [ -n "$err" ] || err="expected 57 data rows, found $rows"
  fi
  if [ "$config" -ne 1 ] || [ "$pinned" -ne 55 ] || [ "$template" -ne 1 ]; then
    [ -n "$err" ] ||
      err="role counts are config=$config pinned=$pinned template=$template"
  fi

  if [ -z "$err" ]; then
    if ! (cd -- "$SOURCE" && sha256sum -c "$TMP_W/a2.check" \
      >"$TMP_W/a2.out" 2>"$TMP_W/a2.err"); then
      err="sha256sum -c rejected a row"
    fi
  fi
  if [ -z "$err" ]; then
    ok=$(grep -c ': OK$' "$TMP_W/a2.out" || true)
    if [ "$ok" -ne 57 ]; then
      err="sha256sum -c reported $ok OK rows, expected 57"
    fi
  fi

  if [ -n "$err" ]; then
    fail A2 "digests: $err"
  else
    pass A2 "digests: 57 rows, header and roles exact, 57 sha256sum OK"
  fi
}

# --- A3: manifest regeneration ----------------------------------------------
check_a3() {
  local rc
  if [ ! -f "$PIN_SCRIPT" ]; then
    fail A3 "manifest: tools/newuidmap_source_pin.sh is absent"
    return
  fi
  if [ ! -f "$PINS" ]; then
    fail A3 "manifest: c/newuidmap/pins.tsv is absent"
    return
  fi
  bash "$PIN_SCRIPT" --manifest --source "$SOURCE" \
    >"$TMP_W/a3.manifest" 2>"$TMP_W/a3.err"
  rc=$?
  if [ "$rc" -ne 0 ]; then
    fail A3 "manifest: --manifest exited $rc"
    return
  fi
  if ! cmp -s "$TMP_W/a3.manifest" "$PINS"; then
    fail A3 "manifest: --manifest is not byte-identical to c/newuidmap/pins.tsv"
    return
  fi
  pass A3 "manifest: --manifest is byte-identical to c/newuidmap/pins.tsv"
}

# --- A4: map regeneration ---------------------------------------------------
check_a4() {
  local rc header rows
  if [ ! -f "$PIN_SCRIPT" ]; then
    fail A4 "map: tools/newuidmap_source_pin.sh is absent"
    return
  fi
  if [ ! -f "$MAP" ]; then
    fail A4 "map: c/newuidmap/source-map.tsv is absent"
    return
  fi
  bash "$PIN_SCRIPT" --print-map >"$TMP_W/a4.map" 2>"$TMP_W/a4.err"
  rc=$?
  if [ "$rc" -ne 0 ]; then
    fail A4 "map: --print-map exited $rc"
    return
  fi
  if ! cmp -s "$TMP_W/a4.map" "$MAP"; then
    fail A4 "map: --print-map is not byte-identical to c/newuidmap/source-map.tsv"
    return
  fi
  IFS= read -r header < "$MAP" || header=
  if [ "$header" != "$MAP_HEADER" ]; then
    fail A4 "map: header is not consumer/path/start/end/anchor"
    return
  fi
  rows=$(awk 'END { print NR - 1 }' "$MAP")
  if [ "$rows" -ne 44 ]; then
    fail A4 "map: expected 44 data rows, found $rows"
    return
  fi
  pass A4 "map: 44 rows, byte-identical to --print-map"
}

# --- A5: independent map validation -----------------------------------------
check_a5() {
  local header err= rows=0 consumer path s t anchor n
  local -A line_count=()
  if [ ! -f "$MAP" ]; then
    fail A5 "map invariants: c/newuidmap/source-map.tsv is absent"
    return
  fi
  IFS= read -r header < "$MAP" || header=
  if [ "$header" != "$MAP_HEADER" ]; then
    err="header is not consumer/path/start/end/anchor"
  fi
  while IFS=$'\t' read -r consumer path s t anchor ||
        [ -n "${consumer:-}${path:-}${s:-}${t:-}${anchor:-}" ]; do
    [ -n "${consumer:-}${path:-}${s:-}${t:-}${anchor:-}" ] || continue
    rows=$((rows + 1))
    if [ -z "${consumer:-}" ] || [ -z "${path:-}" ] || [ -z "${s:-}" ] ||
       [ -z "${t:-}" ] || [ -z "${anchor:-}" ]; then
      [ -n "$err" ] || err="row $((rows + 1)) has an empty field"
      continue
    fi
    if ! [[ "$s" =~ ^[0-9]+$ && "$t" =~ ^[0-9]+$ ]]; then
      [ -n "$err" ] || err="$path has a non-numeric span $s-$t"
      continue
    fi
    if [ ! -f "$SOURCE/$path" ]; then
      [ -n "$err" ] || err="$path is missing under source"
      continue
    fi
    if [ -z "${line_count[$path]+set}" ]; then
      n=$(awk 'END { print NR }' "$SOURCE/$path") || n=
      [ -n "$n" ] || { [ -n "$err" ] || err="cannot read $path"; continue; }
      line_count[$path]=$n
    fi
    n=${line_count[$path]}
    if [ "$s" -lt 1 ] || [ "$s" -gt "$t" ] || [ "$t" -gt "$n" ]; then
      [ -n "$err" ] || err="$path:$s-$t is outside 1..$n"
      continue
    fi
    if ! sed -n "${s},${t}p" -- "$SOURCE/$path" | grep -Fq -- "$anchor"; then
      [ -n "$err" ] || err="anchor \"$anchor\" is not in $path:$s-$t"
    fi
  done < <(tail -n +2 -- "$MAP")

  if [ "$rows" -ne 44 ]; then
    [ -n "$err" ] || err="expected 44 data rows, found $rows"
  fi

  if [ -n "$err" ]; then
    fail A5 "map invariants: $err"
  else
    pass A5 "map invariants: 44 rows, bounds within each file, every anchor in its slice"
  fi
}

# --- A6: affirmative control ------------------------------------------------
check_a6() {
  local d=$TMP_W/a6 rc last
  if [ ! -f "$PIN_SCRIPT" ]; then
    fail A6 "control: tools/newuidmap_source_pin.sh is absent"
    return
  fi
  if [ ! -f "$PINS" ] || [ ! -f "$MAP" ]; then
    fail A6 "control: the tracked pins or map is absent"
    return
  fi
  mkdir -p -- "$d" || { fail A6 "control: cannot create $d"; return; }
  if ! copy_repo_view "$d/repo"; then
    fail A6 "control: cannot copy the repository view"
    return
  fi
  if ! copy_source_slice "$d/src"; then
    fail A6 "control: cannot copy the source slice"
    return
  fi
  run_detector "$d/repo" "$d/src" "$d/out"
  rc=$?
  if [ "$rc" -ne 0 ]; then
    fail A6 "control: unmutated copies exited $rc, expected 0"
    return
  fi
  last=$(last_line "$d/out")
  if [ "$last" != "$SUMMARY" ]; then
    fail A6 "control: summary is \"$last\", expected \"$SUMMARY\""
    return
  fi
  pass A6 "control: unmutated source and repository copies pass with \"$SUMMARY\""
}

# Shared detector for one mutation: fresh copies, apply the mutator, require
# exit 1 and the named FAIL row.
run_mutation() {
  local id=$1 desc=$2 expected=$3 mutator=$4
  local d=$TMP_W/$id rc
  if [ ! -f "$PIN_SCRIPT" ]; then
    fail "$id" "$desc: tools/newuidmap_source_pin.sh is absent"
    return
  fi
  if [ ! -f "$PINS" ] || [ ! -f "$MAP" ]; then
    fail "$id" "$desc: the tracked pins or map is absent"
    return
  fi
  mkdir -p -- "$d" || { fail "$id" "$desc: cannot create $d"; return; }
  if ! copy_repo_view "$d/repo"; then
    fail "$id" "$desc: cannot copy the repository view"
    return
  fi
  if ! copy_source_slice "$d/src"; then
    fail "$id" "$desc: cannot copy the source slice"
    return
  fi
  if ! "$mutator" "$d"; then
    fail "$id" "$desc: cannot apply the mutation"
    return
  fi
  run_detector "$d/repo" "$d/src" "$d/out"
  rc=$?
  if [ "$rc" -ne 1 ]; then
    fail "$id" "$desc: detector exited $rc, expected 1"
    return
  fi
  if ! grep -Fq -- "$expected" "$d/out"; then
    fail "$id" "$desc: expected row \"$expected\" was not printed"
    return
  fi
  pass "$id" "$desc: exit 1 with \"$expected\""
}

mut_a7() { printf 'x' >>"$1/src/lib/idmapping.c"; }
mut_a8() { rm -f -- "$1/src/lib/attr.h"; }
mut_a9() {
  local zeros
  zeros=$(printf '%064d' 0)
  awk -F '\t' -v OFS='\t' -v z="$zeros" '
    $2 == "lib/commonio.h" { $3 = z }
    { print }
  ' "$1/repo/c/newuidmap/pins.tsv" >"$1/pins.new" &&
    mv -- "$1/pins.new" "$1/repo/c/newuidmap/pins.tsv"
}
mut_a10() {
  awk -F '\t' -v OFS='\t' '
    $1 == "N2" && $2 == "lib/atoi/a2i.h" && $3 == "19" && $4 == "42" {
      $4 = 99999
    }
    { print }
  ' "$1/repo/c/newuidmap/source-map.tsv" >"$1/map.new" &&
    mv -- "$1/map.new" "$1/repo/c/newuidmap/source-map.tsv"
}
mut_a11() {
  awk -F '\t' -v OFS='\t' '
    $1 == "N2" && $2 == "lib/atoi/a2i.h" && $3 == "19" && $4 == "42" {
      $5 = "not_the_anchor_token"
    }
    { print }
  ' "$1/repo/c/newuidmap/source-map.tsv" >"$1/map.new" &&
    mv -- "$1/map.new" "$1/repo/c/newuidmap/source-map.tsv"
}

# --- A12: determinism -------------------------------------------------------
check_a12() {
  local rc1 rc2
  if [ ! -f "$PIN_SCRIPT" ]; then
    fail A12 "determinism: tools/newuidmap_source_pin.sh is absent"
    return
  fi
  bash "$PIN_SCRIPT" --check --source "$SOURCE" \
    >"$TMP_W/a12.one" 2>"$TMP_W/a12.one.err"
  rc1=$?
  bash "$PIN_SCRIPT" --check --source "$SOURCE" \
    >"$TMP_W/a12.two" 2>"$TMP_W/a12.two.err"
  rc2=$?
  if [ "$rc1" -ne 0 ] || [ "$rc2" -ne 0 ]; then
    fail A12 "determinism: runs exited $rc1 and $rc2, expected 0"
    return
  fi
  if ! cmp -s "$TMP_W/a12.one" "$TMP_W/a12.two"; then
    fail A12 "determinism: two --check runs produced different stdout"
    return
  fi
  pass A12 "determinism: two --check runs exit 0 with identical stdout"
}

# --- A13: generated files are SKIP, never PASS ------------------------------
check_a13() {
  local rc skips passes template
  if [ ! -f "$PIN_SCRIPT" ]; then
    fail A13 "skip semantics: tools/newuidmap_source_pin.sh is absent"
    return
  fi
  bash "$PIN_SCRIPT" --check --source "$SOURCE" \
    >"$TMP_W/a13.out" 2>"$TMP_W/a13.err"
  rc=$?
  if [ "$rc" -ne 0 ]; then
    fail A13 "skip semantics: --check exited $rc"
    return
  fi
  skips=$(grep -c '^SKIP generated ' "$TMP_W/a13.out" || true)
  passes=$(grep -c '^PASS generated ' "$TMP_W/a13.out" || true)
  template=$(grep -c '^PASS digest template libsubid/subid\.h\.in$' \
    "$TMP_W/a13.out" || true)
  if [ "$skips" -ne 2 ]; then
    fail A13 "skip semantics: found $skips SKIP generated rows, expected 2"
    return
  fi
  if [ "$passes" -ne 0 ]; then
    fail A13 "skip semantics: found $passes PASS generated rows, expected 0"
    return
  fi
  if [ "$template" -ne 1 ]; then
    fail A13 "skip semantics: the template digest PASS row is absent"
    return
  fi
  pass A13 "skip semantics: two SKIP generated rows, no PASS generated row, template PASS present"
}

check_a0
check_a0b
check_a1
check_a2
check_a3
check_a4
check_a5
check_a6
run_mutation A7 "appended source byte" \
  "FAIL digest pinned lib/idmapping.c: sha256 mismatch" mut_a7
run_mutation A8 "missing source file" \
  "FAIL digest pinned lib/attr.h: missing under source" mut_a8
run_mutation A9 "stale tracked digest" \
  "FAIL digest pinned lib/commonio.h: sha256 mismatch" mut_a9
run_mutation A10 "out-of-range tracked span" \
  "FAIL map spans" mut_a10
run_mutation A11 "bad tracked anchor" \
  "FAIL map anchors" mut_a11
check_a12
check_a13

printf '%d passed, %d failed\n' "$PASSED" "$FAILED"
if [ "$FAILED" -eq 0 ]; then
  exit 0
fi
exit 1
