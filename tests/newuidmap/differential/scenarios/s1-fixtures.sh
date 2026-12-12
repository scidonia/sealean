#!/usr/bin/env bash
# usage: bash tests/newuidmap/differential/scenarios/s1-fixtures.sh
#
# Behavior contract for the fixture gate
#   bash tools/newuidmap_differential.sh --fixtures
# The check validates the tracked conversion and formatting fixture corpus and
# prints one PASS/FAIL row per invariant, then a
# "<passed> passed, <failed> failed, <skipped> skipped" line.
#
# The contract observes the command's stdout, stderr and exit status only. It
# copies the tool and the four fixtures into temporary trees outside the
# repository and drives each copy there, so the copies are the corpus under
# test and the tracked files are read only. The four tracked fixtures are
# digested before and after the run and must be byte-identical; a changed digest
# or an unreadable digest is a broken precondition, reported on stderr and
# exiting 2 rather than counted as an assertion.
#
# A1  Unmutated corpus: exit 0; exactly twelve "PASS fixtures/..." rows and no
#     FAIL row; the last line is exactly "12 passed, 0 failed, 0 skipped" and
#     its three numbers equal those recomputed from the printed rows.
# A2  Boundary case removed: with the conv-upper-max row deleted from both
#     conversion.cases.tsv and conversion.expected.tsv, exit 1; exactly one
#     FAIL row, whose id (the text between "FAIL " and ":") is exactly
#     "fixtures/boundary-conversion" and whose detail names conv-upper-max; the
#     last line is exactly "11 passed, 1 failed, 0 skipped", equal to the
#     recomputed counts.
# A3  Expected rows transposed: with the conv-count-one and conv-count-overflow
#     lines transposed in conversion.expected.tsv only, exit 1; exactly one
#     FAIL row, id exactly "fixtures/order-conversion"; the last line is
#     exactly "11 passed, 1 failed, 0 skipped", equal to the recomputed counts.
# A4  Unknown option: --bogus exits 2, prints no PASS or FAIL row on stdout, and
#     prints the usage text on stderr.
# A5  Unreadable tracked fixture: on a copy whose conversion.cases.tsv is
#     absent, one whose formatting.expected.tsv is absent, and one whose
#     conversion.expected.tsv is present but mode 000, --fixtures exits 2,
#     prints no PASS, FAIL or SKIP row and no summary line on stdout, and its
#     stderr carries "cannot read fixture file: <the affected path>". The
#     mode-000 case reports itself not applicable, counting no pass, when the
#     file stays readable for the run's user.
# A6  Malformed corpus is refused: three fresh copies, each built from the
#     tracked bytes and run twice with byte-identical output. In the first the
#     conv-zero-triple row of conversion.cases.tsv carries a fifth field, so
#     exit 1, exactly eleven PASS fixtures/ rows, the single FAIL row
#     "FAIL fixtures/schema-conversion-cases: <path>: schema-conversion-cases:
#     case conv-zero-triple: expected 4 fields, found 5", and last line
#     "11 passed, 1 failed, 0 skipped". In the second the fmt-single-zero count
#     field ends with a space, and in the third the same line carries a
#     carriage return inside its last field: each exits 1 with the single FAIL
#     row "FAIL fixtures/bytes: <path>: bytes: case fmt-single-zero: <reason>"
#     for "field ends with a space" and "carriage return is not permitted", and
#     the same 11 passed, 1 failed, 0 skipped summary. The unmutated copy is
#     re-run as the control: twelve PASS fixtures/ rows, "12 passed, 0 failed,
#     0 skipped", exit 0.
#
# Each temporary copy is run twice; both runs must print byte-identical stdout
# and return the same exit status.
#
# Temporary trees live under mktemp -d and are removed when every assertion
# holds. Exit status: 0 when every assertion held, 1 at the first unmet
# assertion (with the observed and expected rows printed), and 2 for the
# contract's own usage or setup errors.

export LC_ALL=C
export TZ=UTC

PROG=s1-fixtures.sh

usage() {
  cat <<'EOF'
usage: bash tests/newuidmap/differential/scenarios/s1-fixtures.sh

Observes the fixture gate of tools/newuidmap_differential.sh at the command
line, in temporary copies of the tool and the four tracked fixtures.

Prints PASS S1 <assertion> or FAIL S1 <assertion>: <problems> for the six
assertions, then "6 passed, 0 failed". Exits 0 when every assertion held, 1 at
the first unmet assertion, and 2 for its own usage or setup errors, including
tracked fixtures that changed or cannot be digested during the run.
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
[ -f "$TOOL" ] || die_setup "the fixture gate is absent: $TOOL"

DIFF_DIR=tests/newuidmap/differential
FIXTURE_RELS=(
  "$DIFF_DIR/conversion.cases.tsv"
  "$DIFF_DIR/conversion.expected.tsv"
  "$DIFF_DIR/formatting.cases.tsv"
  "$DIFF_DIR/formatting.expected.tsv"
)

for rel in "${FIXTURE_RELS[@]}"; do
  [ -f "$ROOT/$rel" ] || die_setup "fixture file is absent: $ROOT/$rel"
done

tmp=$(mktemp -d "${TMPDIR:-/tmp}/newuidmap-s1.XXXXXX") ||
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

# --- staging and invocation helpers -------------------------------------

stage_copy() { # DEST
  local dest=$1 rel

  mkdir -p -- "$dest/tools" "$dest/$DIFF_DIR" || return 1
  cp -- "$TOOL" "$dest/tools/newuidmap_differential.sh" || return 1
  for rel in "${FIXTURE_RELS[@]}"; do
    cp -- "$ROOT/$rel" "$dest/$rel" || return 1
  done
}

STATUS1=0
STATUS2=0

run_pair() { # COPY BASE [ARGS...]
  local copy=$1 base=$2
  shift 2

  STATUS1=0
  STATUS2=0
  bash "$copy/tools/newuidmap_differential.sh" "$@" \
    >"$base.1.out" 2>"$base.1.err" || STATUS1=$?
  bash "$copy/tools/newuidmap_differential.sh" "$@" \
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

check_setup_error() { # BASE REL
  local out=$1.1.out err=$1.1.err rel=$2

  if [ "$STATUS1" -ne 2 ]; then
    add_problem "$rel: exit $STATUS1 instead of 2"
  fi
  if [ "$(count_rows '^PASS ' "$out")" -ne 0 ] ||
     [ "$(count_rows '^FAIL ' "$out")" -ne 0 ] ||
     [ "$(count_rows '^SKIP ' "$out")" -ne 0 ]; then
    add_problem "$rel: stdout carries a PASS, FAIL or SKIP row"
  fi
  if [ "$(count_rows '^[0-9][0-9]* passed, [0-9][0-9]* failed, [0-9][0-9]* skipped$' "$out")" -ne 0 ]; then
    add_problem "$rel: stdout carries a summary line"
  fi
  if ! grep -Fq -- "cannot read fixture file: $rel" "$err"; then
    add_problem "$rel: stderr does not carry 'cannot read fixture file: $rel'"
  fi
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

check_single_fail_row() { # FILE EXPECTED_ID DETAIL_TOKEN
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
  case $fail_detail in
    *"$3"*) ;;
    *) add_problem "FAIL detail does not name $3: '$fail_detail'" ;;
  esac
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
  printf 'FAIL S1 %s: %s\n' "$1" "$problem"
  printf '  expected: %s\n' "$3"
  printf '  observed exit statuses: %d and %d\n' "$STATUS1" "$STATUS2"
  show_run "$2"
  printf '  temporary copies were kept under: %s\n' "$tmp"
  exit 1
}

pass_assertion() { # LABEL
  printf 'PASS S1 %s\n' "$1"
  PASSES=$((PASSES + 1))
}

# --- mutation helpers ---------------------------------------------------

delete_case_line() { # FILE CASE
  local file=$1 id=$2

  awk -F'\t' -v id="$id" '$1 != id' "$file" >"$file.mut" &&
    mv -- "$file.mut" "$file" || return 1
  if [ "$(awk -F'\t' -v id="$id" '$1 == id' "$file" | wc -l)" -ne 0 ]; then
    return 1
  fi
}

transpose_rows() { # FILE A B
  local file=$1 a=$2 b=$3 la lb

  la=$(awk -F'\t' -v id="$a" '$1 == id { print; exit }' "$file")
  lb=$(awk -F'\t' -v id="$b" '$1 == id { print; exit }' "$file")
  [ -n "$la" ] && [ -n "$lb" ] || return 1
  awk -F'\t' -v a="$a" -v b="$b" -v la="$la" -v lb="$lb" '
    $1 == a { print lb; next }
    $1 == b { print la; next }
    { print }
  ' "$file" >"$file.mut" && mv -- "$file.mut" "$file" || return 1
}

# A6's mutations rewrite one line of a disposable copy, and each verifies its
# own result so a copy that did not change cannot be judged.

append_field() { # FILE CASE EXTRA
  local file=$1 id=$2 extra=$3

  awk -F'\t' -v id="$id" -v extra="$extra" '
    $1 == id { print $0 "\t" extra; next }
    { print }
  ' "$file" >"$file.mut" && mv -- "$file.mut" "$file" || return 1
  [ "$(awk -F'\t' -v id="$id" -v extra="$extra" '
    $1 == id && $NF == extra { n++ } END { print n + 0 }
  ' "$file")" -eq 1 ]
}

append_to_count() { # FILE CASE SUFFIX
  local file=$1 id=$2 suffix=$3

  awk -F'\t' -v OFS='\t' -v id="$id" -v suffix="$suffix" '
    $1 == id { $4 = $4 suffix; print; next }
    { print }
  ' "$file" >"$file.mut" && mv -- "$file.mut" "$file" || return 1
  [ "$(awk -F'\t' -v id="$id" -v want="1$suffix" '
    $1 == id && $4 == want { n++ } END { print n + 0 }
  ' "$file")" -eq 1 ]
}

# --- A1: the unmutated corpus -------------------------------------------

problem=
dest=$tmp/unmutated
stage_copy "$dest" || die_setup "cannot stage the unmutated copy"
run_pair "$dest" "$tmp/unmutated" --fixtures
check_stability "$tmp/unmutated"

out=$tmp/unmutated.1.out
[ "$STATUS1" -eq 0 ] || add_problem "exit $STATUS1 instead of 0"
if [ "$(count_rows '^PASS fixtures/' "$out")" -ne 12 ]; then
  add_problem "$(count_rows '^PASS fixtures/' "$out") PASS fixtures/... row(s) instead of 12"
fi
if [ "$(count_rows '^FAIL ' "$out")" -ne 0 ]; then
  add_problem "$(count_rows '^FAIL ' "$out") FAIL row(s) instead of 0"
fi
check_summary "$out" '12 passed, 0 failed, 0 skipped'

if [ -n "$problem" ]; then
  fail_assertion 'unmutated corpus' "$tmp/unmutated" \
    'exit 0, twelve PASS fixtures/... rows, no FAIL row, last line "12 passed, 0 failed, 0 skipped"'
fi
pass_assertion 'unmutated corpus'

# --- A2: a required boundary case removed -------------------------------

problem=
dest=$tmp/boundary-removed
stage_copy "$dest" || die_setup "cannot stage the boundary-removed copy"
delete_case_line "$dest/$DIFF_DIR/conversion.cases.tsv" conv-upper-max ||
  die_setup "cannot delete conv-upper-max from the cases copy"
delete_case_line "$dest/$DIFF_DIR/conversion.expected.tsv" conv-upper-max ||
  die_setup "cannot delete conv-upper-max from the expected copy"
run_pair "$dest" "$tmp/boundary" --fixtures
check_stability "$tmp/boundary"

out=$tmp/boundary.1.out
[ "$STATUS1" -eq 1 ] || add_problem "exit $STATUS1 instead of 1"
check_single_fail_row "$out" fixtures/boundary-conversion conv-upper-max
check_summary "$out" '11 passed, 1 failed, 0 skipped'

if [ -n "$problem" ]; then
  fail_assertion 'boundary case removed' "$tmp/boundary" \
    'exit 1, one FAIL row with id fixtures/boundary-conversion naming conv-upper-max, last line "11 passed, 1 failed, 0 skipped"'
fi
pass_assertion 'boundary case removed'

# --- A3: expected rows transposed ---------------------------------------

problem=
dest=$tmp/transposed
stage_copy "$dest" || die_setup "cannot stage the transposed copy"
transpose_rows "$dest/$DIFF_DIR/conversion.expected.tsv" \
  conv-count-one conv-count-overflow ||
  die_setup "cannot transpose conv-count-one and conv-count-overflow in the expected copy"
run_pair "$dest" "$tmp/transposed" --fixtures
check_stability "$tmp/transposed"

out=$tmp/transposed.1.out
[ "$STATUS1" -eq 1 ] || add_problem "exit $STATUS1 instead of 1"
check_single_fail_row "$out" fixtures/order-conversion conv-count
check_summary "$out" '11 passed, 1 failed, 0 skipped'

if [ -n "$problem" ]; then
  fail_assertion 'expected rows transposed' "$tmp/transposed" \
    'exit 1, one FAIL row with id fixtures/order-conversion, last line "11 passed, 1 failed, 0 skipped"'
fi
pass_assertion 'expected rows transposed'

# --- A4: an unknown option ----------------------------------------------

problem=
run_pair "$tmp/unmutated" "$tmp/unknown" --bogus
check_stability "$tmp/unknown"

out=$tmp/unknown.1.out
err=$tmp/unknown.1.err
if [ "$STATUS1" -ne 2 ]; then
  add_problem "exit $STATUS1 instead of 2"
fi
if [ "$(count_rows '^PASS ' "$out")" -ne 0 ] || [ "$(count_rows '^FAIL ' "$out")" -ne 0 ]; then
  add_problem "stdout carries a PASS or FAIL row"
fi
if ! grep -Fxq -- 'usage: newuidmap_differential.sh --help' "$err"; then
  add_problem 'stderr does not carry the usage line "usage: newuidmap_differential.sh --help"'
fi
if ! grep -Fxq -- '       newuidmap_differential.sh --fixtures [--work DIR]' "$err"; then
  add_problem 'stderr does not carry the usage line for --fixtures'
fi

if [ -n "$problem" ]; then
  fail_assertion 'unknown option' "$tmp/unknown" \
    'exit 2, no PASS or FAIL row on stdout, the usage text on stderr'
fi
pass_assertion 'unknown option'

# --- A5: a tracked fixture that cannot be read --------------------------

problem=
a5_expectation='exit 2, no PASS, FAIL or SKIP row and no summary line on stdout, stderr carrying "cannot read fixture file: <the affected path>"'

dest=$tmp/missing
stage_copy "$dest" || die_setup "cannot stage the missing-first-fixture copy"
rm -f -- "$dest/$DIFF_DIR/conversion.cases.tsv" ||
  die_setup "cannot remove conversion.cases.tsv from the copy"
run_pair "$dest" "$tmp/missing" --fixtures
check_stability "$tmp/missing"
check_setup_error "$tmp/missing" "$DIFF_DIR/conversion.cases.tsv"
if [ -n "$problem" ]; then
  fail_assertion 'missing fixture is a setup error' "$tmp/missing" "$a5_expectation"
fi

problem=
dest=$tmp/later-missing
stage_copy "$dest" || die_setup "cannot stage the missing-later-fixture copy"
rm -f -- "$dest/$DIFF_DIR/formatting.expected.tsv" ||
  die_setup "cannot remove formatting.expected.tsv from the copy"
run_pair "$dest" "$tmp/later-missing" --fixtures
check_stability "$tmp/later-missing"
check_setup_error "$tmp/later-missing" "$DIFF_DIR/formatting.expected.tsv"
if [ -n "$problem" ]; then
  fail_assertion 'missing fixture is a setup error' "$tmp/later-missing" "$a5_expectation"
fi

problem=
dest=$tmp/unreadable
stage_copy "$dest" || die_setup "cannot stage the unreadable-fixture copy"
chmod 000 -- "$dest/$DIFF_DIR/conversion.expected.tsv" ||
  die_setup "cannot set mode 000 on the expected copy"
if [ -r "$dest/$DIFF_DIR/conversion.expected.tsv" ] ||
   { : <"$dest/$DIFF_DIR/conversion.expected.tsv"; } 2>/dev/null; then
  printf '%s: A5 not applicable: a mode-000 fixture stays readable for this user\n' \
    "$PROG" >&2
else
  run_pair "$dest" "$tmp/unreadable" --fixtures
  check_stability "$tmp/unreadable"
  check_setup_error "$tmp/unreadable" "$DIFF_DIR/conversion.expected.tsv"
  if [ -n "$problem" ]; then
    fail_assertion 'unreadable fixture is a setup error' "$tmp/unreadable" "$a5_expectation"
  fi
fi

pass_assertion 'unreadable fixture is a setup error'

# --- A6: a malformed corpus is refused ----------------------------------

problem=
a6_expectation='exit 1, eleven PASS fixtures/ rows, exactly one FAIL row naming the malformed case and its defect, last line "11 passed, 1 failed, 0 skipped"'

dest=$tmp/five-fields
stage_copy "$dest" || die_setup "cannot stage the five-field copy"
append_field "$dest/$DIFF_DIR/conversion.cases.tsv" conv-zero-triple extra ||
  die_setup "cannot append a fifth field to the conv-zero-triple row"
run_pair "$dest" "$tmp/five-fields" --fixtures
check_stability "$tmp/five-fields"

out=$tmp/five-fields.1.out
a6_row="FAIL fixtures/schema-conversion-cases: $DIFF_DIR/conversion.cases.tsv: schema-conversion-cases: case conv-zero-triple: expected 4 fields, found 5"
[ "$STATUS1" -eq 1 ] || add_problem "exit $STATUS1 instead of 1"
if [ "$(count_rows '^PASS fixtures/' "$out")" -ne 11 ]; then
  add_problem "$(count_rows '^PASS fixtures/' "$out") PASS fixtures/... row(s) instead of 11"
fi
if [ "$(count_rows '^FAIL ' "$out")" -ne 1 ]; then
  add_problem "$(count_rows '^FAIL ' "$out") FAIL row(s) instead of 1"
fi
grep -Fxq -- "$a6_row" "$out" ||
  add_problem "no FAIL row '$a6_row'"
check_summary "$out" '11 passed, 1 failed, 0 skipped'
if [ -n "$problem" ]; then
  fail_assertion 'five-field row' "$tmp/five-fields" "$a6_expectation"
fi

problem=
dest=$tmp/trailing-space
stage_copy "$dest" || die_setup "cannot stage the trailing-space copy"
append_to_count "$dest/$DIFF_DIR/formatting.cases.tsv" fmt-single-zero ' ' ||
  die_setup "cannot append a space to the fmt-single-zero count field"
run_pair "$dest" "$tmp/trailing-space" --fixtures
check_stability "$tmp/trailing-space"

out=$tmp/trailing-space.1.out
a6_row="FAIL fixtures/bytes: $DIFF_DIR/formatting.cases.tsv: bytes: case fmt-single-zero: field ends with a space"
[ "$STATUS1" -eq 1 ] || add_problem "exit $STATUS1 instead of 1"
if [ "$(count_rows '^PASS fixtures/' "$out")" -ne 11 ]; then
  add_problem "$(count_rows '^PASS fixtures/' "$out") PASS fixtures/... row(s) instead of 11"
fi
if [ "$(count_rows '^FAIL ' "$out")" -ne 1 ]; then
  add_problem "$(count_rows '^FAIL ' "$out") FAIL row(s) instead of 1"
fi
grep -Fxq -- "$a6_row" "$out" ||
  add_problem "no FAIL row '$a6_row'"
check_summary "$out" '11 passed, 1 failed, 0 skipped'
if [ -n "$problem" ]; then
  fail_assertion 'trailing space in a field' "$tmp/trailing-space" "$a6_expectation"
fi

problem=
dest=$tmp/carriage-return
stage_copy "$dest" || die_setup "cannot stage the carriage-return copy"
append_to_count "$dest/$DIFF_DIR/formatting.cases.tsv" fmt-single-zero $'\r' ||
  die_setup "cannot append a carriage return to the fmt-single-zero count field"
run_pair "$dest" "$tmp/carriage-return" --fixtures
check_stability "$tmp/carriage-return"

out=$tmp/carriage-return.1.out
a6_row="FAIL fixtures/bytes: $DIFF_DIR/formatting.cases.tsv: bytes: case fmt-single-zero: carriage return is not permitted"
[ "$STATUS1" -eq 1 ] || add_problem "exit $STATUS1 instead of 1"
if [ "$(count_rows '^PASS fixtures/' "$out")" -ne 11 ]; then
  add_problem "$(count_rows '^PASS fixtures/' "$out") PASS fixtures/... row(s) instead of 11"
fi
if [ "$(count_rows '^FAIL ' "$out")" -ne 1 ]; then
  add_problem "$(count_rows '^FAIL ' "$out") FAIL row(s) instead of 1"
fi
grep -Fxq -- "$a6_row" "$out" ||
  add_problem "no FAIL row '$a6_row'"
check_summary "$out" '11 passed, 1 failed, 0 skipped'
if [ -n "$problem" ]; then
  fail_assertion 'carriage return in a field' "$tmp/carriage-return" "$a6_expectation"
fi

problem=
run_pair "$tmp/unmutated" "$tmp/a6-control" --fixtures
check_stability "$tmp/a6-control"

out=$tmp/a6-control.1.out
[ "$STATUS1" -eq 0 ] || add_problem "exit $STATUS1 instead of 0"
if [ "$(count_rows '^PASS fixtures/' "$out")" -ne 12 ]; then
  add_problem "$(count_rows '^PASS fixtures/' "$out") PASS fixtures/... row(s) instead of 12"
fi
if [ "$(count_rows '^FAIL ' "$out")" -ne 0 ]; then
  add_problem "$(count_rows '^FAIL ' "$out") FAIL row(s) instead of 0"
fi
check_summary "$out" '12 passed, 0 failed, 0 skipped'
if [ -n "$problem" ]; then
  fail_assertion 'unmutated control' "$tmp/a6-control" \
    'exit 0, twelve PASS fixtures/ rows, no FAIL row, last line "12 passed, 0 failed, 0 skipped"'
fi

pass_assertion 'malformed corpus is refused'

# --- footprint and summary ----------------------------------------------

if ! footprint_guard; then
  printf '%s: the run cannot be completed; temporary copies were kept under: %s\n' \
    "$PROG" "$tmp" >&2
  exit 2
fi

printf '%d passed, 0 failed\n' "$PASSES"
exit 0
