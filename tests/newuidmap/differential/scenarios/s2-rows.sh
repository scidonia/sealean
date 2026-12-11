#!/usr/bin/env bash
# usage: bash tests/newuidmap/differential/scenarios/s2-rows.sh
#
# Behavior contract for the rows gate
#   bash tools/newuidmap_differential.sh --source DIR --rows [--reference EXE]
# The check builds an observation adapter from the pinned source tree, compares
# its conversion and formatting observations with the tracked expected rows,
# optionally compares a reference executable's rows, and prints one PASS/FAIL/
# SKIP row per unit followed by a
# "<passed> passed, <failed> failed, <skipped> skipped" line.
#
# The contract observes the command's stdout, stderr and exit status only, in
# the repository root with no --work, so the default temporary directory is
# exercised. The tracked fixtures are read only: they are digested before and
# after the run and must be byte-identical, and a changed or unreadable digest
# is a broken precondition reported on stderr with exit 2 rather than counted
# as an assertion. The protocol doubles used by A3 and A4 are generated into a
# temporary directory outside the repository; none of them is tracked.
#
# A1  Source only: exit 0; PASS adapter/sites, PASS profile/ulong-64, one
#     PASS conv/<id> for every tracked conversion case and one PASS fmt/<id>
#     for every tracked formatting case, no PASS ref/... and no FAIL row; the
#     two SKIP rows "ref/conv" and "ref/fmt" with detail "no --reference
#     supplied"; last line exactly "25 passed, 0 failed, 2 skipped", equal to
#     the counts recomputed from the printed rows.
# A2  Wrong reference: with the tracked reference_wrong.sh, exit 1; exactly one
#     FAIL row, id exactly "ref/conv/conv-count-zero" and detail exactly
#     "expected status err, observed ok"; every conv, fmt and ref/fmt PASS row
#     present; last line exactly "47 passed, 1 failed, 0 skipped", equal to the
#     recomputed counts.
# A3  Protocol violations: a double emitting the extra id conv-bogus and a
#     double emitting conv-zero-triple twice, each run with --reference only.
#     Each exits 2, prints no FAIL row and no summary line, and names the
#     defect on stderr: "unexpected conv case id in observation: conv-bogus"
#     and "duplicate conv case id in observation: conv-zero-triple".
# A4  Missing row: a double omitting conv-upper-max, run with --source and
#     --reference. Exit 1; exactly one FAIL row, id exactly
#     "ref/conv/conv-upper-max" and detail exactly "reference reported no row";
#     last line exactly "47 passed, 1 failed, 0 skipped", equal to the
#     recomputed counts.
#
# Every run is performed twice; both runs must print byte-identical stdout and
# return the same exit status.
#
# Temporary trees live under mktemp -d and are removed when every assertion
# holds. Exit status: 0 when every assertion held, 1 at the first unmet
# assertion (with the observed and expected rows printed), and 2 for the
# contract's own usage or setup errors.

export LC_ALL=C
export TZ=UTC

PROG=s2-rows.sh

usage() {
  cat <<'EOF'
usage: bash tests/newuidmap/differential/scenarios/s2-rows.sh

Observes the rows gate of tools/newuidmap_differential.sh at the command line,
from the repository root, against the pinned source tree at /tmp/shadow-src.

Prints PASS S2 <assertion> or FAIL S2 <assertion>: <problems> for the four
assertions, then "4 passed, 0 failed". Exits 0 when every assertion held, 1 at
the first unmet assertion, and 2 for its own usage or setup errors, including
an absent pinned source tree or tracked fixtures that changed during the run.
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
    --help|-h)
      usage
      exit 0
      ;;
    *)
      die_usage "unexpected argument: $1"
      ;;
  esac
done

script_dir=${BASH_SOURCE[0]%/*}
if [ "$script_dir" = "${BASH_SOURCE[0]}" ]; then
  script_dir=.
fi
ROOT=$(CDPATH= cd -- "$script_dir/../../../.." && pwd -P) ||
  die_setup "cannot resolve the repository root"

TOOL=$ROOT/tools/newuidmap_differential.sh
[ -f "$TOOL" ] || die_setup "the rows gate is absent: $TOOL"
if ! bash "$TOOL" --help 2>/dev/null | grep -Fq -- '--rows'; then
  die_setup "the rows mode is absent: $TOOL (this run is prerequisite-blocked)"
fi

DIFF_DIR=tests/newuidmap/differential
CONV_CASES_REL=$DIFF_DIR/conversion.cases.tsv
CONV_EXPECTED_REL=$DIFF_DIR/conversion.expected.tsv
FMT_CASES_REL=$DIFF_DIR/formatting.cases.tsv
FMT_EXPECTED_REL=$DIFF_DIR/formatting.expected.tsv

ADAPTER=$ROOT/$DIFF_DIR/adapter.c
REFERENCE_WRONG=$ROOT/$DIFF_DIR/reference_wrong.sh
SOURCE=${SHADOW_SRC:-/tmp/shadow-src}

[ -d "$SOURCE" ] ||
  die_setup "the pinned source tree is absent: $SOURCE (this run is prerequisite-blocked)"
[ -f "$ADAPTER" ] || die_setup "the observation adapter is absent: $ADAPTER"
[ -f "$REFERENCE_WRONG" ] ||
  die_setup "the wrong-reference double is absent: $REFERENCE_WRONG"

FIXTURE_RELS=(
  "$CONV_CASES_REL"
  "$CONV_EXPECTED_REL"
  "$FMT_CASES_REL"
  "$FMT_EXPECTED_REL"
)

for rel in "${FIXTURE_RELS[@]}"; do
  [ -f "$ROOT/$rel" ] || die_setup "fixture file is absent: $ROOT/$rel"
done

tmp=$(mktemp -d "${TMPDIR:-/tmp}/newuidmap-s2.XXXXXX") ||
  die_setup "cannot create a temporary directory"

cleanup() {
  local status=$?

  if [ "$status" -eq 0 ] && [ -n "$tmp" ]; then
    rm -rf -- "$tmp"
  fi
}
trap cleanup EXIT

PASSES=0

# --- digests of the tracked corpus --------------------------------------

digest_fixtures() {
  (CDPATH= cd -- "$ROOT" && sha256sum -- "${FIXTURE_RELS[@]}")
}

footprint_before=$(digest_fixtures) ||
  die_setup "cannot digest the tracked fixtures"

footprint_guard() {
  local now

  if ! now=$(digest_fixtures); then
    printf '%s: cannot digest the tracked fixtures\n' "$PROG" >&2
    return 1
  fi
  if [ "$now" != "$footprint_before" ]; then
    printf '%s: the tracked fixtures changed during the run\n' "$PROG" >&2
    printf '%s\n' "$footprint_before" | sed 's/^/  before: /' >&2
    printf '%s\n' "$now" | sed 's/^/  after:  /' >&2
    return 1
  fi
  return 0
}

# --- invocation helpers -------------------------------------------------

STATUS1=0
STATUS2=0

run_pair() { # BASE [ARGS...]
  local base=$1
  shift

  STATUS1=0
  STATUS2=0
  (CDPATH= cd -- "$ROOT" && bash "$TOOL" "$@") \
    >"$base.1.out" 2>"$base.1.err" || STATUS1=$?
  (CDPATH= cd -- "$ROOT" && bash "$TOOL" "$@") \
    >"$base.2.out" 2>"$base.2.err" || STATUS2=$?
}

add_problem() {
  problem="${problem:+$problem; }$1"
}

check_stability() { # BASE
  if [ "$STATUS1" -ne "$STATUS2" ]; then
    add_problem "exit statuses differ between the two runs: $STATUS1 and $STATUS2"
  fi
  if ! cmp -s -- "$1.1.out" "$1.2.out"; then
    add_problem "stdout differs between the two runs"
  fi
}

count_rows() { # PATTERN FILE
  local n

  n=$(grep -c -- "$1" "$2" || true)
  printf '%s\n' "${n:-0}"
}

recomputed_summary() { # FILE
  printf '%d passed, %d failed, %d skipped\n' \
    "$(count_rows '^PASS ' "$1")" \
    "$(count_rows '^FAIL ' "$1")" \
    "$(count_rows '^SKIP ' "$1")"
}

check_summary() { # FILE EXPECTED
  local last recomputed

  last=$(tail -n 1 -- "$1")
  if [ "$last" != "$2" ]; then
    add_problem "last line '$last' instead of '$2'"
  fi
  recomputed=$(recomputed_summary "$1")
  if [ "$last" != "$recomputed" ]; then
    add_problem "summary '$last' does not match the printed rows '$recomputed'"
  fi
}

check_single_fail_row() { # FILE EXPECTED_ID EXPECTED_DETAIL
  local out=$1 fail_line fail_id fail_detail

  if [ "$(count_rows '^FAIL ' "$out")" -ne 1 ]; then
    add_problem "$(count_rows '^FAIL ' "$out") FAIL row(s) instead of 1"
    return
  fi
  fail_line=$(grep '^FAIL ' "$out")
  fail_id=${fail_line#FAIL }
  fail_id=${fail_id%%:*}
  fail_detail=${fail_line#*: }
  if [ "$fail_id" != "$2" ]; then
    add_problem "FAIL row id '$fail_id' instead of '$2'"
  fi
  if [ "$fail_detail" != "$3" ]; then
    add_problem "FAIL detail '$fail_detail' instead of '$3'"
  fi
}

check_pass_row() { # FILE ID
  if ! grep -Fxq -- "PASS $2" "$1"; then
    add_problem "no PASS row with id '$2'"
  fi
}

show_run() { # BASE
  local f

  for f in "$1.1.out" "$1.1.err"; do
    printf '  %s:\n' "${f#"$tmp"/}"
    sed 's/^/    /' "$f"
  done
}

fail_assertion() { # LABEL BASE EXPECTED
  if ! footprint_guard; then
    printf '%s: the run cannot be judged; temporary copies were kept under: %s\n' \
      "$PROG" "$tmp" >&2
    exit 2
  fi
  printf 'FAIL S2 %s: %s\n' "$1" "$problem"
  printf '  expected: %s\n' "$3"
  printf '  observed exit statuses: %d and %d\n' "$STATUS1" "$STATUS2"
  show_run "$2"
  printf '  temporary copies were kept under: %s\n' "$tmp"
  exit 1
}

pass_assertion() { # LABEL
  printf 'PASS S2 %s\n' "$1"
  PASSES=$((PASSES + 1))
}

# --- protocol doubles ---------------------------------------------------

# Generated protocol doubles replay the tracked expected rows for the cases in
# FILE with one perturbation. They are protocol fixtures only: none is
# evidence about the C behaviour of the conversion or formatting units, and
# none validates an implementation.
make_double() { # DEST MODE(extra|duplicate|missing)
  local dest=$1 mode=$2

  {
    printf '#!/usr/bin/env bash\n'
    printf 'set -u\n'
    printf 'export LC_ALL=C\n'
    printf 'TAB=$(printf "\\t")\n'
    printf 'MODE=%s\n' "$mode"
    printf 'CONV_EXPECTED=%q\n' "$ROOT/$CONV_EXPECTED_REL"
    printf 'FMT_EXPECTED=%q\n' "$ROOT/$FMT_EXPECTED_REL"
    cat <<'BODY'

OP=${1-}
FILE=${2-}
[ "$#" -eq 2 ] || exit 2
case $OP in
  conv) EXPECTED=$CONV_EXPECTED ;;
  fmt) EXPECTED=$FMT_EXPECTED ;;
  *) exit 2 ;;
esac
[ -r "$FILE" ] || exit 2
[ -r "$EXPECTED" ] || exit 2

declare -A ROWS=()
n=0
while IFS= read -r line || [ -n "$line" ]; do
  n=$((n + 1))
  [ "$n" -eq 1 ] && continue
  id=${line%%"$TAB"*}
  ROWS[$id]=${line#*"$TAB"}
done < "$EXPECTED"

ids=()
n=0
while IFS= read -r line || [ -n "$line" ]; do
  n=$((n + 1))
  [ "$n" -eq 1 ] && continue
  ids+=("${line%%"$TAB"*}")
done < "$FILE"

emit() {
  [ -n "${ROWS[$1]+set}" ] || exit 2
  rest=${ROWS[$1]}
  if [ "$OP" = conv ]; then
    printf 'conv\t%s\t%s\n' "$1" "$rest"
  else
    printf 'fmt\t%s\t%s\t%s\n' "$1" "${rest%%"$TAB"*}" "${rest#*"$TAB"}"
  fi
}

previous=
for id in "${ids[@]}"; do
  if [ "$OP" = fmt ]; then
    [ "$id" = "$previous" ] && continue
    previous=$id
    emit "$id"
    continue
  fi
  case $MODE in
    extra) emit "$id" ;;
    duplicate)
      emit "$id"
      [ "$id" = conv-zero-triple ] && emit "$id"
      ;;
    missing)
      [ "$id" = conv-upper-max ] || emit "$id"
      ;;
    *) exit 2 ;;
  esac
done
if [ "$OP" = conv ] && [ "$MODE" = extra ]; then
  printf 'conv\tconv-bogus\tok\t0\t0\t1\t-\n'
fi
BODY
  } >"$dest" || return 1
  chmod +x -- "$dest"
}

mkdir -p -- "$tmp/doubles" || die_setup "cannot create the doubles directory"
make_double "$tmp/doubles/extra-id.sh" extra ||
  die_setup "cannot generate the extra-id double"
make_double "$tmp/doubles/duplicate-id.sh" duplicate ||
  die_setup "cannot generate the duplicate-id double"
make_double "$tmp/doubles/missing-row.sh" missing ||
  die_setup "cannot generate the missing-row double"

# The tracked case ids, derived from the corpus so the expectations cannot
# silently disagree with the fixtures.
CONV_IDS=()
while IFS= read -r id; do
  CONV_IDS+=("$id")
done < <(awk -F'\t' 'NR > 1 && !seen[$1]++ { print $1 }' "$ROOT/$CONV_CASES_REL")
FMT_IDS=()
while IFS= read -r id; do
  FMT_IDS+=("$id")
done < <(awk -F'\t' 'NR > 1 && !seen[$1]++ { print $1 }' "$ROOT/$FMT_CASES_REL")

# --- A1: source-only rows and skip accounting ---------------------------

problem=
run_pair "$tmp/source-only" --source "$SOURCE" --rows
check_stability "$tmp/source-only"

out=$tmp/source-only.1.out
[ "$STATUS1" -eq 0 ] || add_problem "exit $STATUS1 instead of 0"
check_pass_row "$out" adapter/sites
check_pass_row "$out" profile/ulong-64
if [ "${#CONV_IDS[@]}" -ne 17 ]; then
  add_problem "${#CONV_IDS[@]} conversion case id(s) instead of 17"
fi
for id in "${CONV_IDS[@]}"; do
  check_pass_row "$out" "conv/$id"
done
if [ "$(count_rows '^PASS conv/' "$out")" -ne 17 ]; then
  add_problem "$(count_rows '^PASS conv/' "$out") PASS conv/... row(s) instead of 17"
fi
if [ "${#FMT_IDS[@]}" -ne 6 ]; then
  add_problem "${#FMT_IDS[@]} formatting case id(s) instead of 6"
fi
for id in "${FMT_IDS[@]}"; do
  check_pass_row "$out" "fmt/$id"
done
if [ "$(count_rows '^PASS fmt/' "$out")" -ne 6 ]; then
  add_problem "$(count_rows '^PASS fmt/' "$out") PASS fmt/... row(s) instead of 6"
fi
if [ "$(count_rows '^PASS ref/' "$out")" -ne 0 ]; then
  add_problem "$(count_rows '^PASS ref/' "$out") PASS ref/... row(s) instead of 0"
fi
if [ "$(count_rows '^FAIL ' "$out")" -ne 0 ]; then
  add_problem "$(count_rows '^FAIL ' "$out") FAIL row(s) instead of 0"
fi
if [ "$(count_rows '^SKIP ' "$out")" -ne 2 ]; then
  add_problem "$(count_rows '^SKIP ' "$out") SKIP row(s) instead of 2"
fi
grep -Fxq -- 'SKIP ref/conv: no --reference supplied' "$out" ||
  add_problem 'no SKIP row "ref/conv: no --reference supplied"'
grep -Fxq -- 'SKIP ref/fmt: no --reference supplied' "$out" ||
  add_problem 'no SKIP row "ref/fmt: no --reference supplied"'
check_summary "$out" '25 passed, 0 failed, 2 skipped'

if [ -n "$problem" ]; then
  fail_assertion 'source only' "$tmp/source-only" \
    'exit 0, PASS adapter/sites, PASS profile/ulong-64, one PASS row per conv and fmt case, no PASS ref/... and no FAIL, two SKIP rows for ref/conv and ref/fmt, last line "25 passed, 0 failed, 2 skipped"'
fi
pass_assertion 'source only'

# --- A2: the wrong reference's row fails --------------------------------

problem=
run_pair "$tmp/wrong-reference" --source "$SOURCE" --rows \
  --reference "$REFERENCE_WRONG"
check_stability "$tmp/wrong-reference"

out=$tmp/wrong-reference.1.out
[ "$STATUS1" -eq 1 ] || add_problem "exit $STATUS1 instead of 1"
check_single_fail_row "$out" ref/conv/conv-count-zero \
  'expected status err, observed ok'
check_pass_row "$out" adapter/sites
check_pass_row "$out" profile/ulong-64
for id in "${CONV_IDS[@]}"; do
  check_pass_row "$out" "conv/$id"
  if [ "$id" != conv-count-zero ]; then
    check_pass_row "$out" "ref/conv/$id"
  fi
done
for id in "${FMT_IDS[@]}"; do
  check_pass_row "$out" "fmt/$id"
  check_pass_row "$out" "ref/fmt/$id"
done
check_summary "$out" '47 passed, 1 failed, 0 skipped'

if [ -n "$problem" ]; then
  fail_assertion 'wrong reference' "$tmp/wrong-reference" \
    'exit 1, one FAIL row with id ref/conv/conv-count-zero and detail "expected status err, observed ok", every conv/fmt/ref-fmt PASS row present, last line "47 passed, 1 failed, 0 skipped"'
fi
pass_assertion 'wrong reference'

# --- A3: protocol violations are setup errors --------------------------

problem=
for spec in \
  "$tmp/doubles/extra-id.sh|unexpected conv case id in observation: conv-bogus|extra id" \
  "$tmp/doubles/duplicate-id.sh|duplicate conv case id in observation: conv-zero-triple|duplicate id"
do
  double=${spec%%|*}
  rest=${spec#*|}
  diagnostic=${rest%%|*}
  label=${rest#*|}

  base=$tmp/protocol-${label// /-}
  run_pair "$base" --rows --reference "$double"
  check_stability "$base"

  out=$base.1.out
  [ "$STATUS1" -eq 2 ] || add_problem "$label: exit $STATUS1 instead of 2"
  if [ "$(count_rows '^FAIL ' "$out")" -ne 0 ]; then
    add_problem "$label: $(count_rows '^FAIL ' "$out") FAIL row(s) on stdout"
  fi
  if grep -Eq '^[0-9]+ passed, [0-9]+ failed, [0-9]+ skipped$' "$out"; then
    add_problem "$label: stdout carries a summary line"
  fi
  for run in 1 2; do
    if ! grep -Fq -- "$diagnostic" "$base.$run.err"; then
      add_problem "$label: run $run stderr does not name '$diagnostic'"
    fi
  done
done

if [ -n "$problem" ]; then
  fail_assertion 'protocol violations' "$tmp/protocol-extra-id" \
    'each double exits 2, prints no FAIL row and no summary, and names its defect on stderr'
fi
pass_assertion 'protocol violations'

# --- A4: a missing reference row fails --------------------------------

problem=
run_pair "$tmp/missing-row" --source "$SOURCE" --rows \
  --reference "$tmp/doubles/missing-row.sh"
check_stability "$tmp/missing-row"

out=$tmp/missing-row.1.out
[ "$STATUS1" -eq 1 ] || add_problem "exit $STATUS1 instead of 1"
check_single_fail_row "$out" ref/conv/conv-upper-max \
  'reference reported no row'
check_summary "$out" '47 passed, 1 failed, 0 skipped'

if [ -n "$problem" ]; then
  fail_assertion 'missing row' "$tmp/missing-row" \
    'exit 1, one FAIL row with id ref/conv/conv-upper-max and detail "reference reported no row", last line "47 passed, 1 failed, 0 skipped"'
fi
pass_assertion 'missing row'

# --- footprint and summary ----------------------------------------------

if ! footprint_guard; then
  printf '%s: the run cannot be completed; temporary copies were kept under: %s\n' \
    "$PROG" "$tmp" >&2
  exit 2
fi

printf '%d passed, 0 failed\n' "$PASSES"
exit 0
