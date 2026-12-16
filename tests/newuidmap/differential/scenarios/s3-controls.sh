#!/usr/bin/env bash
# usage: bash tests/newuidmap/differential/scenarios/s3-controls.sh
#
# Behavior contract for the controls gate
#   bash tools/newuidmap_differential.sh --controls --source DIR [--cc CMD]
# The check copies the tracked expected rows, requires the unmutated copy to
# compare green, applies one mutation per control to that copy, and requires
# each mutation to be caught by exactly the case the control names. It prints
# one PASS/FAIL row per control followed by a
# "<passed> passed, <failed> failed, <skipped> skipped" line.
#
# The contract observes the command's stdout, stderr and exit status only, in
# the repository root. The four tracked fixture files are read only: they are
# digested before and after the run and must be byte-identical, and a changed
# or unreadable digest is a broken precondition reported on stderr with exit 2
# rather than counted as an assertion.
#
# A1  Unmutated control run: exit 0; exactly the three PASS rows
#     control/swap-columns, control/weakened-count and control/altered-bound,
#     no FAIL and no SKIP row; the last line is exactly
#     "3 passed, 0 failed, 0 skipped" and its three numbers equal those
#     recomputed from the printed rows.
# A2  Controls discriminate: a throwaway copy of the harness and its inputs
#     omits the mutation-installation step, so its comparison reads the
#     unmutated copy. That copy's --controls run exits 1 and prints exactly
#     three FAIL rows, each naming one control and the case id that control
#     owns -- missing ids: fmt/fmt-distinct, conv/conv-count-zero and
#     conv/conv-upper-max respectively -- and no PASS row; its --fixtures run
#     stays green (12 passed, 0 failed, 0 skipped), so the one changed line
#     reaches no other check.
# A3  Usage contract: --controls without --source exits 2 with the diagnostic
#     "--controls requires --source" and no PASS or FAIL row; --controls with
#     --source and --reference exits 2 with "--reference is not valid with
#     --controls" and no PASS or FAIL row; --controls with --source and
#     --cc cc is accepted and prints the three control rows.
# A4  Invariants: every run is performed twice and both runs print
#     byte-identical stdout and return the same exit status; the four tracked
#     fixtures are byte-identical before and after; and an invocation with
#     --work DIR leaves the repository's "git status --porcelain" output
#     unchanged.
#
# Temporary trees live under mktemp -d and are removed when every assertion
# holds. Exit status: 0 when every assertion held, 1 at the first unmet
# assertion (with the observed and expected rows printed), and 2 for the
# contract's own usage or setup errors.

export LC_ALL=C
export TZ=UTC

PROG=s3-controls.sh

usage() {
  cat <<'EOF'
usage: bash tests/newuidmap/differential/scenarios/s3-controls.sh

Observes the controls gate of tools/newuidmap_differential.sh at the command
line, from the repository root, against the pinned source tree at
/tmp/shadow-src.

Prints PASS S3 <assertion> or FAIL S3 <assertion>: <problems> for the four
assertions, then "4 passed, 0 failed". Exits 0 when every assertion held, 1 at
the first unmet assertion, and 2 for its own usage or setup errors, including
an absent pinned source tree, absent inputs, or tracked fixtures that changed
during the run.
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
[ -f "$TOOL" ] || die_setup "the controls gate is absent: $TOOL"
if ! bash "$TOOL" --help 2>/dev/null | grep -Fq -- '--controls'; then
  die_setup "the controls mode is absent: $TOOL (this run is prerequisite-blocked)"
fi

DIFF_DIR=tests/newuidmap/differential
CONV_CASES_REL=$DIFF_DIR/conversion.cases.tsv
CONV_EXPECTED_REL=$DIFF_DIR/conversion.expected.tsv
FMT_CASES_REL=$DIFF_DIR/formatting.cases.tsv
FMT_EXPECTED_REL=$DIFF_DIR/formatting.expected.tsv

ADAPTER=$ROOT/$DIFF_DIR/adapter.c
REFERENCE_WRONG=$ROOT/$DIFF_DIR/reference_wrong.sh
PIN_TOOL=$ROOT/tools/newuidmap_source_pin.sh
PINS=$ROOT/c/newuidmap/pins.tsv
SOURCE_MAP=$ROOT/c/newuidmap/source-map.tsv
SOURCE=${SHADOW_SRC:-/tmp/shadow-src}

[ -d "$SOURCE" ] ||
  die_setup "the pinned source tree is absent: $SOURCE (this run is prerequisite-blocked)"
[ -f "$ADAPTER" ] || die_setup "the observation adapter is absent: $ADAPTER"
[ -f "$REFERENCE_WRONG" ] ||
  die_setup "the wrong-reference double is absent: $REFERENCE_WRONG"
[ -f "$PIN_TOOL" ] || die_setup "the pin tool is absent: $PIN_TOOL"
[ -f "$PINS" ] || die_setup "the pinned manifest is absent: $PINS"
[ -f "$SOURCE_MAP" ] || die_setup "the pinned source map is absent: $SOURCE_MAP"

FIXTURE_RELS=(
  "$CONV_CASES_REL"
  "$CONV_EXPECTED_REL"
  "$FMT_CASES_REL"
  "$FMT_EXPECTED_REL"
)

for rel in "${FIXTURE_RELS[@]}"; do
  [ -f "$ROOT/$rel" ] || die_setup "fixture file is absent: $ROOT/$rel"
done

# The three control ids and the case id each control owns.
CONTROL_IDS=(
  control/swap-columns
  control/weakened-count
  control/altered-bound
)
CONTROL_CASES=(
  'swap-columns|fmt/fmt-distinct'
  'weakened-count|conv/conv-count-zero'
  'altered-bound|conv/conv-upper-max'
)

tmp=$(mktemp -d "${TMPDIR:-/tmp}/newuidmap-s3.XXXXXX") ||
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

# The repository's tracked-tree state: rows for modified, added and untracked
# paths, taken so a run that writes into the tree is visible as a difference.
tracked_state() {
  (CDPATH= cd -- "$ROOT" && git status --porcelain=v1 --untracked-files=all)
}

# --- invocation helpers -------------------------------------------------

STATUS1=0
STATUS2=0

run_pair() { # BASE CWD TOOL [ARGS...]
  local base=$1 cwd=$2 tool=$3
  shift 3

  STATUS1=0
  STATUS2=0
  (CDPATH= cd -- "$cwd" && bash "$tool" "$@") \
    >"$base.1.out" 2>"$base.1.err" || STATUS1=$?
  (CDPATH= cd -- "$cwd" && bash "$tool" "$@") \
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

count_exact_line() { # FILE LINE
  awk -v line="$2" '$0 == line { n++ } END { print n + 0 }' "$1"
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

check_exact_pass_ids() { # FILE ID...
  local file=$1 id expected

  shift
  expected=$#
  if [ "$(count_rows '^PASS ' "$file")" -ne "$expected" ]; then
    add_problem "$(count_rows '^PASS ' "$file") PASS row(s) instead of $expected"
  fi
  for id in "$@"; do
    grep -Fxq -- "PASS $id" "$file" ||
      add_problem "no PASS row with id '$id'"
  done
}

check_no_rows() { # FILE
  local file=$1

  if [ "$(count_rows '^PASS ' "$file")" -ne 0 ]; then
    add_problem "$(count_rows '^PASS ' "$file") PASS row(s) on stdout"
  fi
  if [ "$(count_rows '^FAIL ' "$file")" -ne 0 ]; then
    add_problem "$(count_rows '^FAIL ' "$file") FAIL row(s) on stdout"
  fi
  if grep -Eq '^[0-9]+ passed, [0-9]+ failed, [0-9]+ skipped$' "$file"; then
    add_problem "stdout carries a summary line"
  fi
}

check_no_fail_or_skip() { # FILE
  local file=$1

  if [ "$(count_rows '^FAIL ' "$file")" -ne 0 ]; then
    add_problem "$(count_rows '^FAIL ' "$file") FAIL row(s) instead of 0"
  fi
  if [ "$(count_rows '^SKIP ' "$file")" -ne 0 ]; then
    add_problem "$(count_rows '^SKIP ' "$file") SKIP row(s) instead of 0"
  fi
}

show_run() { # BASE
  local f

  for f in "$1.1.out" "$1.1.err"; do
    printf '  %s:\n' "${f#"$tmp"/}"
    sed 's/^/    /' "$f"
  done
}

fail_assertion() { # LABEL EXPECTED STATUSES BASE...
  local label=$1 expected=$2 statuses=$3 base

  shift 3
  if ! footprint_guard; then
    printf '%s: the run cannot be judged; temporary copies were kept under: %s\n' \
      "$PROG" "$tmp" >&2
    exit 2
  fi
  printf 'FAIL S3 %s: %s\n' "$label" "$problem"
  printf '  expected: %s\n' "$expected"
  printf '  observed %s\n' "$statuses"
  for base in "$@"; do
    show_run "$base"
  done
  printf '  temporary copies were kept under: %s\n' "$tmp"
  exit 1
}

pass_assertion() { # LABEL
  printf 'PASS S3 %s\n' "$1"
  PASSES=$((PASSES + 1))
}

# --- throwaway harness copy ---------------------------------------------

# A throwaway copy of the harness and every input its root resolves. The pin
# tool and its two manifests are copied so the copy's pin check resolves; the
# adapter source and the four tracked fixtures are copied and verified
# byte-identical with cmp. Only the one harness line below differs, and the
# scenario verifies that difference by exact-line count.
CUT=$tmp/cut
CUT_TOOL=$CUT/tools/newuidmap_differential.sh

stage_cut_tree() {
  local rel

  mkdir -p -- "$CUT/tools" "$CUT/c/newuidmap" "$CUT/$DIFF_DIR" || return 1
  cp -- "$TOOL" "$CUT_TOOL" || return 1
  cp -- "$PIN_TOOL" "$CUT/tools/newuidmap_source_pin.sh" || return 1
  cp -- "$PINS" "$SOURCE_MAP" "$CUT/c/newuidmap/" || return 1
  cp -- "$ADAPTER" "$CUT/$DIFF_DIR/adapter.c" || return 1
  for rel in "${FIXTURE_RELS[@]}"; do
    cp -- "$ROOT/$rel" "$CUT/$rel" || return 1
  done
  cmp -s -- "$ADAPTER" "$CUT/$DIFF_DIR/adapter.c" || return 1
  for rel in "${FIXTURE_RELS[@]}"; do
    cmp -s -- "$ROOT/$rel" "$CUT/$rel" || return 1
  done
}

# The copy prepares and verifies each mutation but never installs it: the
# comparison then reads the unmutated copy, so a control that does not report
# its own case id is not discriminating. Only the installation line changes.
CUT_OLD='  if ! mv -- "$tmp" "$target"; then'
CUT_NEW='  if ! rm -f -- "$tmp"; then'

cut_harness() {
  awk -v old="$CUT_OLD" -v new="$CUT_NEW" '
    $0 == old { print new; n++; next }
    { print }
    END { exit (n == 1 ? 0 : 3) }
  ' "$CUT_TOOL" > "$CUT_TOOL.cut" &&
    mv -- "$CUT_TOOL.cut" "$CUT_TOOL"
}

# --- A1: the unmutated control run --------------------------------------

problem=
run_pair "$tmp/real" "$ROOT" "$TOOL" --source "$SOURCE" --controls
check_stability "$tmp/real"

out=$tmp/real.1.out
[ "$STATUS1" -eq 0 ] || add_problem "exit $STATUS1 instead of 0"
check_exact_pass_ids "$out" "${CONTROL_IDS[@]}"
check_no_fail_or_skip "$out"
check_summary "$out" '3 passed, 0 failed, 0 skipped'

if [ -n "$problem" ]; then
  fail_assertion 'unmutated control run' \
    'exit 0, exactly PASS control/swap-columns, control/weakened-count and control/altered-bound, no FAIL and no SKIP row, last line "3 passed, 0 failed, 0 skipped"' \
    "exit statuses: $STATUS1 and $STATUS2" "$tmp/real"
fi
pass_assertion 'unmutated control run'

# --- A2: each control discriminates -------------------------------------

problem=
check_exact_pass_ids "$tmp/real.1.out" "${CONTROL_IDS[@]}"

stage_cut_tree ||
  die_setup "cannot stage the harness copy from $ROOT"
cut_harness ||
  die_setup "the copy did not rewrite exactly one harness line"
if [ "$(count_exact_line "$CUT_TOOL" "$CUT_OLD")" -ne 0 ] ||
   [ "$(count_exact_line "$CUT_TOOL" "$CUT_NEW")" -ne 1 ]; then
  die_setup "the harness copy does not carry exactly the one changed line"
fi

run_pair "$tmp/cut-controls" "$CUT" "$CUT_TOOL" --source "$SOURCE" --controls
CUT_STATUS1=$STATUS1
CUT_STATUS2=$STATUS2
check_stability "$tmp/cut-controls"

out=$tmp/cut-controls.1.out
[ "$STATUS1" -eq 1 ] || add_problem "modified copy: exit $STATUS1 instead of 1"
if [ "$(count_rows '^PASS ' "$out")" -ne 0 ]; then
  add_problem "modified copy: $(count_rows '^PASS ' "$out") PASS row(s) instead of 0"
fi
if [ "$(count_rows '^FAIL ' "$out")" -ne 3 ]; then
  add_problem "modified copy: $(count_rows '^FAIL ' "$out") FAIL row(s) instead of 3"
fi
for spec in "${CONTROL_CASES[@]}"; do
  name=${spec%%|*}
  required=${spec#*|}
  grep -Fxq -- "FAIL control/$name: missing ids: $required; unexpected ids: <none>; observed failure rows: 0" "$out" ||
    add_problem "modified copy: no FAIL row for control/$name naming missing id $required"
done
check_summary "$out" '0 passed, 3 failed, 0 skipped'

run_pair "$tmp/cut-fixtures" "$CUT" "$CUT_TOOL" --fixtures
FIX_STATUS1=$STATUS1
FIX_STATUS2=$STATUS2
check_stability "$tmp/cut-fixtures"

out=$tmp/cut-fixtures.1.out
[ "$STATUS1" -eq 0 ] || add_problem "modified copy --fixtures: exit $STATUS1 instead of 0"
if [ "$(count_rows '^PASS fixtures/' "$out")" -ne 12 ]; then
  add_problem "modified copy --fixtures: $(count_rows '^PASS fixtures/' "$out") PASS fixture row(s) instead of 12"
fi
check_no_fail_or_skip "$out"
check_summary "$out" '12 passed, 0 failed, 0 skipped'

if [ -n "$problem" ]; then
  fail_assertion 'controls discriminate' \
    'the modified copy exits 1 with FAIL control/swap-columns (missing fmt/fmt-distinct), control/weakened-count (missing conv/conv-count-zero) and control/altered-bound (missing conv/conv-upper-max), summary "0 passed, 3 failed, 0 skipped"; its --fixtures stays "12 passed, 0 failed, 0 skipped"' \
    "exit statuses: modified copy --controls $CUT_STATUS1 and $CUT_STATUS2; --fixtures $FIX_STATUS1 and $FIX_STATUS2" \
    "$tmp/cut-controls" "$tmp/cut-fixtures"
fi
pass_assertion 'controls discriminate'

# --- A3: the usage contract ---------------------------------------------

problem=
run_pair "$tmp/no-source" "$ROOT" "$TOOL" --controls
NS_STATUS1=$STATUS1
NS_STATUS2=$STATUS2
check_stability "$tmp/no-source"

out=$tmp/no-source.1.out
[ "$STATUS1" -eq 2 ] || add_problem "missing --source: exit $STATUS1 instead of 2"
check_no_rows "$out"
for run in 1 2; do
  grep -Fq -- '--controls requires --source' "$tmp/no-source.$run.err" ||
    add_problem "missing --source: run $run stderr does not name '--controls requires --source'"
done

run_pair "$tmp/with-reference" "$ROOT" "$TOOL" \
  --controls --source "$SOURCE" --reference "$REFERENCE_WRONG"
WR_STATUS1=$STATUS1
WR_STATUS2=$STATUS2
check_stability "$tmp/with-reference"

out=$tmp/with-reference.1.out
[ "$STATUS1" -eq 2 ] || add_problem "--reference: exit $STATUS1 instead of 2"
check_no_rows "$out"
for run in 1 2; do
  grep -Fq -- '--reference is not valid with --controls' "$tmp/with-reference.$run.err" ||
    add_problem "--reference: run $run stderr does not name '--reference is not valid with --controls'"
done

run_pair "$tmp/with-cc" "$ROOT" "$TOOL" \
  --controls --source "$SOURCE" --cc cc
CC_STATUS1=$STATUS1
CC_STATUS2=$STATUS2
check_stability "$tmp/with-cc"

out=$tmp/with-cc.1.out
[ "$STATUS1" -eq 0 ] || add_problem "--cc cc: exit $STATUS1 instead of 0"
check_exact_pass_ids "$out" "${CONTROL_IDS[@]}"
check_no_fail_or_skip "$out"
check_summary "$out" '3 passed, 0 failed, 0 skipped'

if [ -n "$problem" ]; then
  fail_assertion 'usage contract' \
    '--controls without --source exits 2 naming "--controls requires --source" with no row; --reference with --controls exits 2 naming "--reference is not valid with --controls" with no row; --controls --source DIR --cc cc exits 0 with the three control rows and "3 passed, 0 failed, 0 skipped"' \
    "exit statuses: no --source $NS_STATUS1 and $NS_STATUS2; --reference $WR_STATUS1 and $WR_STATUS2; --cc cc $CC_STATUS1 and $CC_STATUS2" \
    "$tmp/no-source" "$tmp/with-reference" "$tmp/with-cc"
fi
pass_assertion 'usage contract'

# --- A4: the invariants -------------------------------------------------

problem=
state_before=$(tracked_state) ||
  die_setup "cannot read the repository's git status"

mkdir -p -- "$tmp/workdir" || die_setup "cannot create the --work directory"

run_pair "$tmp/work" "$ROOT" "$TOOL" \
  --source "$SOURCE" --controls --work "$tmp/workdir"
check_stability "$tmp/work"

out=$tmp/work.1.out
[ "$STATUS1" -eq 0 ] || add_problem "exit $STATUS1 instead of 0"
check_exact_pass_ids "$out" "${CONTROL_IDS[@]}"
check_no_fail_or_skip "$out"
check_summary "$out" '3 passed, 0 failed, 0 skipped'
if [ ! -d "$tmp/workdir" ]; then
  add_problem "the --work directory was removed"
elif [ -z "$(ls -A -- "$tmp/workdir")" ]; then
  add_problem "the --work directory is empty"
fi

state_after=$(tracked_state) ||
  die_setup "cannot read the repository's git status"
if [ "$state_before" != "$state_after" ]; then
  add_problem "git status output changed during the --work run"
  printf '%s\n' "$state_before" > "$tmp/status.before"
  printf '%s\n' "$state_after" > "$tmp/status.after"
  diff -u -- "$tmp/status.before" "$tmp/status.after" >&2 || true
fi

if [ -n "$problem" ]; then
  fail_assertion 'invariants' \
    'both runs byte-identical with exit 0, exactly the three control rows, the --work directory left populated, the four tracked fixtures byte-identical, and unchanged git status output' \
    "exit statuses: $STATUS1 and $STATUS2" "$tmp/work"
fi
pass_assertion 'invariants'

# --- footprint and summary ----------------------------------------------

if ! footprint_guard; then
  printf '%s: the run cannot be completed; temporary copies were kept under: %s\n' \
    "$PROG" "$tmp" >&2
  exit 2
fi

printf '%d passed, 0 failed\n' "$PASSES"
exit 0
