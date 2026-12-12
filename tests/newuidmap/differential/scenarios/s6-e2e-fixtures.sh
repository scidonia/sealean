#!/usr/bin/env bash
# usage: bash tests/newuidmap/differential/scenarios/s6-e2e-fixtures.sh
#
# Behavior contract for the end-to-end corpus and trace gate
#   bash tools/newuidmap_differential.sh --e2e-fixtures
# The check validates the tracked end-to-end cases and generated trace and
# prints one PASS/FAIL row per invariant, then a
# "<passed> passed, <failed> failed, <skipped> skipped" line.
#
# The contract observes the command's stdout, stderr and exit status only. It
# copies the tool and the six tracked fixtures (the two e2e fixtures and N7's
# four) into temporary trees outside the repository and drives each copy
# there, so the copies are the corpus under test and the tracked files are read
# only. The tool and the six fixtures are digested before and after the run and
# must be byte-identical; a changed digest is reported on stderr and exits 2
# rather than counting as an assertion. Where the repository root is a git work
# tree, `git status --porcelain` is compared before and after in the same way.
#
# The mode is new: the harness at the revision before the slice does not know
# --e2e-fixtures. The capability probe below runs the tool's --help and reports
# an absent mode as a prerequisite-blocked exit 2 with a named diagnostic, so
# the pre-slice observation is never a silent pass.
#
# A1  Unmutated corpus: exit 0; exactly seven "PASS e2e/..." rows in the order
#     cases-schema, cases-ids, trace-schema, trace-coverage, trace-bytes,
#     trace-extent, trace-failures; no FAIL or SKIP row; the last line is
#     exactly "7 passed, 0 failed, 0 skipped" and its three numbers equal those
#     recomputed from the printed rows.
# A2  Usage refusals: eight invocations of the staged tool exit 2, print no
#     PASS, FAIL or SKIP row and no summary line, and carry on stderr
#     "--source is not valid with --e2e-fixtures", "--reference is not valid
#     with --e2e-fixtures", "--cc is not valid with --e2e-fixtures",
#     "duplicate mode: --e2e-fixtures", "--e2e requires --source",
#     "--reference is not valid with --e2e", "--trace requires --e2e" and
#     "--trace is not valid with --e2e-fixtures" respectively.
# A3  Unreadable inputs: a copy without e2e.cases.tsv, a copy without
#     e2e.trace.tsv, and a copy whose e2e.cases.tsv is mode 000 each exit 2,
#     print no row and no summary, and carry "cannot read fixture file:
#     tests/newuidmap/differential/e2e.cases.tsv" (or the trace path) on
#     stderr. The mode-000 case reports itself not applicable, counting no
#     assertion, when the file stays readable for the run's user.
# A4  Malformed rows: two fresh copies, each exiting 1 with exactly six PASS
#     e2e/ rows and one FAIL of the named schema row whose detail is exactly
#     the recorded text, and the exact summary "6 passed, 1 failed, 0 skipped".
#     C6 appends a fifth field to the e2e-single cases row; C7 appends a
#     six-field line after the write record.
# A5  Single-row cuts: seven fresh copies, each exiting 1 with exactly six PASS
#     e2e/ rows and one FAIL of the named row and exact detail, and the same
#     summary. C1 changes the e2e-single request bytes prefix; C2 its length;
#     C3 its extent; C4 deletes its request record; C5 deletes the alloc
#     record; C8 moves the e2e-single cases row and request record after the
#     e2e-syntax pair; C9 rewrites the e2e-single alloc outcome to ok.
# A6  Invariants: every run was performed twice with byte-identical stdout and
#     the same exit status (stderr too for A2 and A3); the tool and the six
#     tracked fixtures are byte-identical before and after; git status is
#     unchanged where the root is a git work tree. Temporary trees live under
#     mktemp -d and are removed when every assertion holds.
#
# Exit status: 0 when every assertion held, 1 at the first unmet assertion
# (with the observed and expected rows printed), 2 for the contract's own usage
# or setup errors, including an unreadable or changed tracked input and a
# harness that does not implement --e2e-fixtures.

export LC_ALL=C
export TZ=UTC

PROG=s6-e2e-fixtures.sh

usage() {
  cat <<'EOF'
usage: bash tests/newuidmap/differential/scenarios/s6-e2e-fixtures.sh

Observes the end-to-end corpus and trace gate of tools/newuidmap_differential.sh
at the command line, in temporary copies of the tool and the six tracked
fixtures.

Prints PASS S6 <assertion> or FAIL S6 <assertion>: <problems> for the six
assertions, then "6 passed, 0 failed". Exits 0 when every assertion held, 1 at
the first unmet assertion, 2 for its own usage or setup errors, and 2 with a
prerequisite-blocked diagnostic when the harness does not implement
--e2e-fixtures.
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

TOOL_REL=tools/newuidmap_differential.sh
TOOL=$ROOT/$TOOL_REL
[ -f "$TOOL" ] || die_setup "the differential harness is absent: $TOOL"

DIFF_DIR=tests/newuidmap/differential
E2E_CASES_REL=$DIFF_DIR/e2e.cases.tsv
E2E_TRACE_REL=$DIFF_DIR/e2e.trace.tsv
FIXTURE_RELS=(
  "$DIFF_DIR/conversion.cases.tsv"
  "$DIFF_DIR/conversion.expected.tsv"
  "$DIFF_DIR/formatting.cases.tsv"
  "$DIFF_DIR/formatting.expected.tsv"
  "$E2E_CASES_REL"
  "$E2E_TRACE_REL"
)
FOOTPRINT_RELS=("$TOOL_REL" "${FIXTURE_RELS[@]}")

tmp=$(mktemp -d "${TMPDIR:-/tmp}/newuidmap-s6.XXXXXX") ||
  die_setup "cannot create a temporary directory"

cleanup() {
  local status=$?

  if [ "$status" -eq 0 ] && [ -n "$tmp" ]; then
    rm -rf -- "$tmp"
  fi
}
trap cleanup EXIT

# --- capability probe ---------------------------------------------------

# --e2e-fixtures is the mode this contract observes; a harness that does not
# advertise it cannot host the scenario. The probe is the tool's own --help,
# and its failure is a prerequisite-blocked setup error, never a pass.
help_status=0
bash "$TOOL" --help >"$tmp/help.out" 2>"$tmp/help.err" || help_status=$?
if [ "$help_status" -ne 0 ]; then
  die_setup "prerequisite blocked: '$TOOL_REL --help' exited $help_status; --e2e-fixtures cannot be probed"
fi
if ! grep -Fq -- '--e2e-fixtures' "$tmp/help.out"; then
  die_setup "prerequisite blocked: $TOOL_REL does not implement --e2e-fixtures"
fi

for rel in "${FIXTURE_RELS[@]}"; do
  [ -f "$ROOT/$rel" ] || die_setup "fixture file is absent: $ROOT/$rel"
done

PASSES=0
UNSTABLE=0

# --- digests of the tracked inputs --------------------------------------

digest_footprint() {
  (CDPATH= cd -- "$ROOT" && sha256sum -- "${FOOTPRINT_RELS[@]}")
}

footprint_before=$(digest_footprint) ||
  die_setup "cannot digest the tracked inputs"

footprint_guard() {
  local now

  if ! now=$(digest_footprint); then
    printf '%s: cannot digest the tracked inputs\n' "$PROG" >&2
    return 1
  fi
  if [ "$now" != "$footprint_before" ]; then
    printf '%s: a tracked input changed during the run\n' "$PROG" >&2
    printf '%s\n' "$footprint_before" | sed 's/^/  before: /' >&2
    printf '%s\n' "$now" | sed 's/^/  after:  /' >&2
    return 1
  fi
  return 0
}

git_status() {
  if git -C "$ROOT" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
    git -C "$ROOT" status --porcelain
    return 0
  fi
  return 1
}

GIT_WORKTREE=0
status_before=
if status_before=$(git_status); then
  GIT_WORKTREE=1
fi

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

check_stability() { # BASE [STDERR]
  if [ "$STATUS1" -ne "$STATUS2" ]; then
    add_problem "exit statuses differ between the two runs: $STATUS1 and $STATUS2"
    UNSTABLE=1
  fi
  if ! cmp -s -- "$1.1.out" "$1.2.out"; then
    add_problem "stdout differs between the two runs"
    UNSTABLE=1
  fi
  if [ "${2:-}" = stderr ] && ! cmp -s -- "$1.1.err" "$1.2.err"; then
    add_problem "stderr differs between the two runs"
    UNSTABLE=1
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

check_usage_refusal() { # BASE MESSAGE
  local out=$1.1.out err=$1.1.err

  check_stability "$1" stderr
  if [ "$STATUS1" -ne 2 ]; then
    add_problem "exit $STATUS1 instead of 2"
  fi
  if [ "$(count_rows '^PASS ' "$out")" -ne 0 ] ||
     [ "$(count_rows '^FAIL ' "$out")" -ne 0 ] ||
     [ "$(count_rows '^SKIP ' "$out")" -ne 0 ]; then
    add_problem "stdout carries a PASS, FAIL or SKIP row"
  fi
  if [ "$(count_rows '^[0-9][0-9]* passed, [0-9][0-9]* failed, [0-9][0-9]* skipped$' "$out")" -ne 0 ]; then
    add_problem "stdout carries a summary line"
  fi
  if ! grep -Fq -- "$2" "$err"; then
    add_problem "stderr does not carry '$2'"
  fi
}

# The seven rows, in order, of the unmutated corpus.
EXPECTED_ROWS=(
  e2e/cases-schema
  e2e/cases-ids
  e2e/trace-schema
  e2e/trace-coverage
  e2e/trace-bytes
  e2e/trace-extent
  e2e/trace-failures
)

check_green() { # BASE
  local out=$1.1.out

  check_stability "$1"
  if [ "$STATUS1" -ne 0 ]; then
    add_problem "exit $STATUS1 instead of 0"
  fi
  if [ "$(count_rows '^PASS e2e/' "$out")" -ne 7 ]; then
    add_problem "$(count_rows '^PASS e2e/' "$out") PASS e2e/... row(s) instead of 7"
  fi
  if [ "$(count_rows '^FAIL ' "$out")" -ne 0 ]; then
    add_problem "$(count_rows '^FAIL ' "$out") FAIL row(s) instead of 0"
  fi
  if [ "$(count_rows '^SKIP ' "$out")" -ne 0 ]; then
    add_problem "$(count_rows '^SKIP ' "$out") SKIP row(s) instead of 0"
  fi
  check_summary "$out" '7 passed, 0 failed, 0 skipped'
}

check_row_order() { # FILE
  local i got=()

  mapfile -t got < <(grep '^PASS ' "$1")
  if [ "${#got[@]}" -ne 7 ]; then
    add_problem "${#got[@]} PASS row(s) instead of 7"
  fi
  for i in "${!EXPECTED_ROWS[@]}"; do
    [ "$i" -lt "${#got[@]}" ] || break
    if [ "${got[$i]}" != "PASS ${EXPECTED_ROWS[$i]}" ]; then
      add_problem "row $((i + 1)) is '${got[$i]}' instead of 'PASS ${EXPECTED_ROWS[$i]}'"
    fi
  done
}

check_cut_run() { # BASE EXPECTED_FAIL_LINE
  local out=$1.1.out

  check_stability "$1"
  if [ "$STATUS1" -ne 1 ]; then
    add_problem "exit $STATUS1 instead of 1"
  fi
  if [ "$(count_rows '^PASS e2e/' "$out")" -ne 6 ]; then
    add_problem "$(count_rows '^PASS e2e/' "$out") PASS e2e/... row(s) instead of 6"
  fi
  if [ "$(count_rows '^FAIL ' "$out")" -ne 1 ]; then
    add_problem "$(count_rows '^FAIL ' "$out") FAIL row(s) instead of 1"
  fi
  if [ "$(count_rows '^SKIP ' "$out")" -ne 0 ]; then
    add_problem "$(count_rows '^SKIP ' "$out") SKIP row(s) instead of 0"
  fi
  if ! grep -Fxq -- "$2" "$out"; then
    add_problem "no FAIL row '$2'"
  fi
  check_summary "$out" '6 passed, 1 failed, 0 skipped'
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
  printf 'FAIL S6 %s: %s\n' "$1" "$problem"
  printf '  expected: %s\n' "$3"
  printf '  observed exit statuses: %d and %d\n' "$STATUS1" "$STATUS2"
  show_run "$2"
  printf '  temporary copies were kept under: %s\n' "$tmp"
  exit 1
}

pass_assertion() { # LABEL
  printf 'PASS S6 %s\n' "$1"
  PASSES=$((PASSES + 1))
}

# --- mutation helpers ---------------------------------------------------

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

trace_line() { # FILE RECORD CASE
  local file=$1 record=$2 id=$3 line

  line=$(awk -F'\t' -v r="$record" -v c="$id" '
    NF == 7 && $1 == r && $2 == c { print; n++ } END { if (n != 1) exit 1 }
  ' "$file") || return 1
  printf '%s\n' "$line"
}

replace_trace_line() { # FILE OLD NEW
  local file=$1 old=$2 new=$3 before after

  [ "$(grep -Fxc -- "$old" "$file" || true)" -eq 1 ] || return 1
  before=$(wc -l < "$file")
  awk -v old="$old" -v new="$new" '
    $0 == old { print new; next }
    { print }
  ' "$file" >"$file.mut" && mv -- "$file.mut" "$file" || return 1
  after=$(wc -l < "$file")
  [ "$before" -eq "$after" ] || return 1
  [ "$(grep -Fxc -- "$old" "$file" || true)" -eq 0 ] || return 1
  [ "$(grep -Fxc -- "$new" "$file" || true)" -eq 1 ] || return 1
}

delete_trace_record() { # FILE RECORD CASE
  local file=$1 record=$2 id=$3 before after

  before=$(wc -l < "$file")
  awk -F'\t' -v r="$record" -v c="$id" '
    NF == 7 && $1 == r && $2 == c { next }
    { print }
  ' "$file" >"$file.mut" && mv -- "$file.mut" "$file" || return 1
  after=$(wc -l < "$file")
  [ $((before - 1)) -eq "$after" ] || return 1
  [ "$(awk -F'\t' -v r="$record" -v c="$id" '
    NF == 7 && $1 == r && $2 == c { n++ } END { print n + 0 }
  ' "$file")" -eq 0 ]
}

cases_line() { # FILE ID
  local file=$1 id=$2 line

  line=$(awk -F'\t' -v id="$id" '
    $1 == id { print; n++ } END { if (n != 1) exit 1 }
  ' "$file") || return 1
  printf '%s\n' "$line"
}

move_line_after() { # FILE MOVE ANCHOR
  local file=$1 move=$2 anchor=$3 before after

  [ "$move" != "$anchor" ] || return 1
  [ "$(grep -Fxc -- "$move" "$file" || true)" -eq 1 ] || return 1
  [ "$(grep -Fxc -- "$anchor" "$file" || true)" -eq 1 ] || return 1
  before=$(wc -l < "$file")
  awk -v move="$move" -v anchor="$anchor" '
    $0 == anchor { print anchor; print move; next }
    $0 == move { next }
    { print }
  ' "$file" >"$file.mut" && mv -- "$file.mut" "$file" || return 1
  after=$(wc -l < "$file")
  [ "$before" -eq "$after" ] || return 1
  [ "$(grep -Fxc -- "$move" "$file" || true)" -eq 1 ] || return 1
  [ "$(grep -Fxc -- "$anchor" "$file" || true)" -eq 1 ] || return 1
  awk -v move="$move" -v anchor="$anchor" '
    $0 == anchor { seen = 1; next }
    $0 == move && seen { ok = 1 }
    END { exit !ok }
  ' "$file"
}

# --- A1: the unmutated corpus -------------------------------------------

problem=
dest=$tmp/unmutated
stage_copy "$dest" || die_setup "cannot stage the unmutated copy"
run_pair "$dest" "$tmp/unmutated" --e2e-fixtures
out=$tmp/unmutated.1.out
check_green "$tmp/unmutated"
check_row_order "$out"

if [ -n "$problem" ]; then
  fail_assertion 'A1 unmutated corpus is green' "$tmp/unmutated" \
    'exit 0, the seven PASS e2e/ rows in order, no FAIL or SKIP row, last line "7 passed, 0 failed, 0 skipped"'
fi
pass_assertion 'A1 unmutated corpus is green'

# --- A2: usage refusals -------------------------------------------------

problem=
run_pair "$tmp/unmutated" "$tmp/usage-source" --e2e-fixtures --source /tmp/shadow-src
check_usage_refusal "$tmp/usage-source" '--source is not valid with --e2e-fixtures'

run_pair "$tmp/unmutated" "$tmp/usage-reference" --e2e-fixtures --reference /bin/true
check_usage_refusal "$tmp/usage-reference" '--reference is not valid with --e2e-fixtures'

run_pair "$tmp/unmutated" "$tmp/usage-cc" --e2e-fixtures --cc cc
check_usage_refusal "$tmp/usage-cc" '--cc is not valid with --e2e-fixtures'

run_pair "$tmp/unmutated" "$tmp/usage-duplicate" --e2e-fixtures --e2e-fixtures
check_usage_refusal "$tmp/usage-duplicate" 'duplicate mode: --e2e-fixtures'

run_pair "$tmp/unmutated" "$tmp/usage-e2e-no-source" --e2e
check_usage_refusal "$tmp/usage-e2e-no-source" '--e2e requires --source'

run_pair "$tmp/unmutated" "$tmp/usage-e2e-reference" --e2e --source /tmp/shadow-src --reference /bin/true
check_usage_refusal "$tmp/usage-e2e-reference" '--reference is not valid with --e2e'

run_pair "$tmp/unmutated" "$tmp/usage-trace" --trace /bin/true
check_usage_refusal "$tmp/usage-trace" '--trace requires --e2e'

run_pair "$tmp/unmutated" "$tmp/usage-trace-e2e-fixtures" --e2e-fixtures --trace /bin/true
check_usage_refusal "$tmp/usage-trace-e2e-fixtures" '--trace is not valid with --e2e-fixtures'

if [ -n "$problem" ]; then
  fail_assertion 'A2 usage refusals are named setup errors' "$tmp/usage-source" \
    'each invocation exits 2 with no row and no summary and names its diagnostic on stderr'
fi
pass_assertion 'A2 usage refusals are named setup errors'

# --- A3: unreadable inputs ----------------------------------------------

problem=
a3_expectation='exit 2, no PASS, FAIL or SKIP row and no summary line on stdout, stderr carrying "cannot read fixture file: <the affected path>"'

dest=$tmp/missing-cases
stage_copy "$dest" || die_setup "cannot stage the missing-cases copy"
rm -f -- "$dest/$E2E_CASES_REL" ||
  die_setup "cannot remove e2e.cases.tsv from the copy"
run_pair "$dest" "$tmp/missing-cases" --e2e-fixtures
check_stability "$tmp/missing-cases" stderr
check_setup_error "$tmp/missing-cases" "$E2E_CASES_REL"
if [ -n "$problem" ]; then
  fail_assertion 'A3 unreadable fixtures are setup errors' "$tmp/missing-cases" "$a3_expectation"
fi

problem=
dest=$tmp/missing-trace
stage_copy "$dest" || die_setup "cannot stage the missing-trace copy"
rm -f -- "$dest/$E2E_TRACE_REL" ||
  die_setup "cannot remove e2e.trace.tsv from the copy"
run_pair "$dest" "$tmp/missing-trace" --e2e-fixtures
check_stability "$tmp/missing-trace" stderr
check_setup_error "$tmp/missing-trace" "$E2E_TRACE_REL"
if [ -n "$problem" ]; then
  fail_assertion 'A3 unreadable fixtures are setup errors' "$tmp/missing-trace" "$a3_expectation"
fi

problem=
dest=$tmp/unreadable-cases
stage_copy "$dest" || die_setup "cannot stage the unreadable-cases copy"
chmod 000 -- "$dest/$E2E_CASES_REL" ||
  die_setup "cannot set mode 000 on the cases copy"
if [ -r "$dest/$E2E_CASES_REL" ] ||
   { : <"$dest/$E2E_CASES_REL"; } 2>/dev/null; then
  printf '%s: A3 not applicable: a mode-000 fixture stays readable for this user\n' \
    "$PROG" >&2
else
  run_pair "$dest" "$tmp/unreadable-cases" --e2e-fixtures
  check_stability "$tmp/unreadable-cases" stderr
  check_setup_error "$tmp/unreadable-cases" "$E2E_CASES_REL"
  if [ -n "$problem" ]; then
    fail_assertion 'A3 unreadable fixtures are setup errors' "$tmp/unreadable-cases" "$a3_expectation"
  fi
fi

pass_assertion 'A3 unreadable fixtures are setup errors'

# --- A4: malformed rows fail their schema row ---------------------------

problem=
dest=$tmp/a4-control
stage_copy "$dest" || die_setup "cannot stage the A4 control copy"
run_pair "$dest" "$tmp/a4-control" --e2e-fixtures
check_green "$tmp/a4-control"
if [ -n "$problem" ]; then
  fail_assertion 'A4 malformed rows fail their schema row' "$tmp/a4-control" \
    'the unmutated control copy is green before any cut'
fi

problem=
dest=$tmp/cut-c6
stage_copy "$dest" || die_setup "cannot stage the C6 copy"
append_field "$dest/$E2E_CASES_REL" e2e-single extra ||
  die_setup "cannot append a fifth field to the e2e-single cases row"
run_pair "$dest" "$tmp/cut-c6" --e2e-fixtures
check_cut_run "$tmp/cut-c6" \
  "FAIL e2e/cases-schema: $E2E_CASES_REL: schema-e2e-cases: case e2e-single: expected 4 fields, found 5"
if [ -n "$problem" ]; then
  fail_assertion 'A4 malformed rows fail their schema row' "$tmp/cut-c6" \
    'exit 1, six PASS e2e/ rows, one FAIL e2e/cases-schema naming the fifth field, last line "6 passed, 1 failed, 0 skipped"'
fi

problem=
dest=$tmp/cut-c7
stage_copy "$dest" || die_setup "cannot stage the C7 copy"
trace_file=$dest/$E2E_TRACE_REL
before_lines=$(wc -l < "$trace_file")
write_line=$(trace_line "$trace_file" write e2e-distinct) ||
  die_setup "cannot locate the write record in the trace copy"
[ "$(tail -n 1 -- "$trace_file")" = "$write_line" ] ||
  die_setup "the write record is not the last trace line, so C7 cannot append after it"
printf '%s\t%s\t%s\t%s\t%s\t%s\n' \
  request e2e-appended rejected - - - >> "$trace_file"
after_lines=$(wc -l < "$trace_file")
[ $((before_lines + 1)) -eq "$after_lines" ] ||
  die_setup "cannot append a sixth line after the write record"
run_pair "$dest" "$tmp/cut-c7" --e2e-fixtures
check_cut_run "$tmp/cut-c7" \
  "FAIL e2e/trace-schema: $E2E_TRACE_REL: schema-e2e-trace: case <line $after_lines>: expected 7 fields, found 6"
if [ -n "$problem" ]; then
  fail_assertion 'A4 malformed rows fail their schema row' "$tmp/cut-c7" \
    'exit 1, six PASS e2e/ rows, one FAIL e2e/trace-schema naming the sixth field at the appended line, last line "6 passed, 1 failed, 0 skipped"'
fi

pass_assertion 'A4 malformed rows fail their schema row'

# --- A5: single-row cuts fail their named row ---------------------------

problem=
dest=$tmp/a5-control
stage_copy "$dest" || die_setup "cannot stage the A5 control copy"
run_pair "$dest" "$tmp/a5-control" --e2e-fixtures
check_green "$tmp/a5-control"
if [ -n "$problem" ]; then
  fail_assertion 'A5 single-row cuts fail their named row' "$tmp/a5-control" \
    'the unmutated control copy is green before any cut'
fi

problem=
dest=$tmp/cut-c1
stage_copy "$dest" || die_setup "cannot stage the C1 copy"
trace_file=$dest/$E2E_TRACE_REL
old_line=$(trace_line "$trace_file" request e2e-single) ||
  die_setup "cannot locate the e2e-single request record"
IFS=$'\t' read -r rec id outcome old_bytes old_length old_bufsize old_fd <<<"$old_line"
new_bytes="g1${old_bytes:2}"
[ "${#new_bytes}" -eq "${#old_bytes}" ] ||
  die_setup "the C1 byte prefix change altered the hex length"
new_line=$(printf '%s\t%s\t%s\t%s\t%s\t%s\t%s' \
  "$rec" "$id" "$outcome" "$new_bytes" "$old_length" "$old_bufsize" "$old_fd") ||
  die_setup "cannot build the C1 trace line"
replace_trace_line "$trace_file" "$old_line" "$new_line" ||
  die_setup "cannot rewrite the e2e-single request bytes"
run_pair "$dest" "$tmp/cut-c1" --e2e-fixtures
check_cut_run "$tmp/cut-c1" \
  "FAIL e2e/trace-schema: $E2E_TRACE_REL: schema-e2e-trace: case e2e-single: bytes must be even-length lowercase hex or -"
if [ -n "$problem" ]; then
  fail_assertion 'A5 single-row cuts fail their named row' "$tmp/cut-c1" \
    'exit 1, six PASS e2e/ rows, one FAIL e2e/trace-schema naming the non-hex bytes, last line "6 passed, 1 failed, 0 skipped"'
fi

problem=
dest=$tmp/cut-c2
stage_copy "$dest" || die_setup "cannot stage the C2 copy"
trace_file=$dest/$E2E_TRACE_REL
old_line=$(trace_line "$trace_file" request e2e-single) ||
  die_setup "cannot locate the e2e-single request record"
IFS=$'\t' read -r rec id outcome old_bytes old_length old_bufsize old_fd <<<"$old_line"
new_length=$((old_length + 1))
new_line=$(printf '%s\t%s\t%s\t%s\t%s\t%s\t%s' \
  "$rec" "$id" "$outcome" "$old_bytes" "$new_length" "$old_bufsize" "$old_fd") ||
  die_setup "cannot build the C2 trace line"
replace_trace_line "$trace_file" "$old_line" "$new_line" ||
  die_setup "cannot rewrite the e2e-single request length"
run_pair "$dest" "$tmp/cut-c2" --e2e-fixtures
check_cut_run "$tmp/cut-c2" \
  "FAIL e2e/trace-bytes: $E2E_TRACE_REL: bytes-e2e-trace: case e2e-single: length $new_length is not half the hex length ${#old_bytes}"
if [ -n "$problem" ]; then
  fail_assertion 'A5 single-row cuts fail their named row' "$tmp/cut-c2" \
    'exit 1, six PASS e2e/ rows, one FAIL e2e/trace-bytes naming the length, last line "6 passed, 1 failed, 0 skipped"'
fi

problem=
dest=$tmp/cut-c3
stage_copy "$dest" || die_setup "cannot stage the C3 copy"
trace_file=$dest/$E2E_TRACE_REL
old_line=$(trace_line "$trace_file" request e2e-single) ||
  die_setup "cannot locate the e2e-single request record"
IFS=$'\t' read -r rec id outcome old_bytes old_length old_bufsize old_fd <<<"$old_line"
new_bufsize=$((old_bufsize + 1))
new_line=$(printf '%s\t%s\t%s\t%s\t%s\t%s\t%s' \
  "$rec" "$id" "$outcome" "$old_bytes" "$old_length" "$new_bufsize" "$old_fd") ||
  die_setup "cannot build the C3 trace line"
replace_trace_line "$trace_file" "$old_line" "$new_line" ||
  die_setup "cannot rewrite the e2e-single request extent"
run_pair "$dest" "$tmp/cut-c3" --e2e-fixtures
check_cut_run "$tmp/cut-c3" \
  "FAIL e2e/trace-extent: $E2E_TRACE_REL: extent-e2e-trace: case e2e-single: request extent $new_bufsize, expected $old_bufsize for 1 row(s)"
if [ -n "$problem" ]; then
  fail_assertion 'A5 single-row cuts fail their named row' "$tmp/cut-c3" \
    'exit 1, six PASS e2e/ rows, one FAIL e2e/trace-extent naming the request extent, last line "6 passed, 1 failed, 0 skipped"'
fi

problem=
dest=$tmp/cut-c4
stage_copy "$dest" || die_setup "cannot stage the C4 copy"
delete_trace_record "$dest/$E2E_TRACE_REL" request e2e-single ||
  die_setup "cannot delete the e2e-single request record"
run_pair "$dest" "$tmp/cut-c4" --e2e-fixtures
check_cut_run "$tmp/cut-c4" \
  "FAIL e2e/trace-coverage: $E2E_TRACE_REL: coverage-e2e-trace: case e2e-single: found 0 request records, expected 1"
if [ -n "$problem" ]; then
  fail_assertion 'A5 single-row cuts fail their named row' "$tmp/cut-c4" \
    'exit 1, six PASS e2e/ rows, one FAIL e2e/trace-coverage naming the missing request record, last line "6 passed, 1 failed, 0 skipped"'
fi

problem=
dest=$tmp/cut-c5
stage_copy "$dest" || die_setup "cannot stage the C5 copy"
delete_trace_record "$dest/$E2E_TRACE_REL" alloc e2e-single ||
  die_setup "cannot delete the alloc record"
run_pair "$dest" "$tmp/cut-c5" --e2e-fixtures
check_cut_run "$tmp/cut-c5" \
  "FAIL e2e/trace-coverage: $E2E_TRACE_REL: coverage-e2e-trace: case <alloc>: found 0 alloc records, expected 1"
if [ -n "$problem" ]; then
  fail_assertion 'A5 single-row cuts fail their named row' "$tmp/cut-c5" \
    'exit 1, six PASS e2e/ rows, one FAIL e2e/trace-coverage naming the missing alloc record, last line "6 passed, 1 failed, 0 skipped"'
fi

problem=
dest=$tmp/cut-c8
stage_copy "$dest" || die_setup "cannot stage the C8 copy"
cases_file=$dest/$E2E_CASES_REL
trace_file=$dest/$E2E_TRACE_REL
cases_single=$(cases_line "$cases_file" e2e-single) ||
  die_setup "cannot locate the e2e-single cases row"
cases_syntax=$(cases_line "$cases_file" e2e-syntax) ||
  die_setup "cannot locate the e2e-syntax cases row"
trace_single=$(trace_line "$trace_file" request e2e-single) ||
  die_setup "cannot locate the e2e-single request record"
trace_syntax=$(trace_line "$trace_file" request e2e-syntax) ||
  die_setup "cannot locate the e2e-syntax request record"
move_line_after "$cases_file" "$cases_single" "$cases_syntax" ||
  die_setup "cannot move the e2e-single cases row after the e2e-syntax row"
move_line_after "$trace_file" "$trace_single" "$trace_syntax" ||
  die_setup "cannot move the e2e-single request record after the e2e-syntax record"
run_pair "$dest" "$tmp/cut-c8" --e2e-fixtures
check_cut_run "$tmp/cut-c8" \
  "FAIL e2e/cases-ids: $E2E_CASES_REL: ids-e2e-cases: case e2e-single: case ids are not strictly ascending"
if [ -n "$problem" ]; then
  fail_assertion 'A5 single-row cuts fail their named row' "$tmp/cut-c8" \
    'exit 1, six PASS e2e/ rows, one FAIL e2e/cases-ids naming the out-of-order case, last line "6 passed, 1 failed, 0 skipped"'
fi

problem=
dest=$tmp/cut-c9
stage_copy "$dest" || die_setup "cannot stage the C9 copy"
trace_file=$dest/$E2E_TRACE_REL
old_line=$(trace_line "$trace_file" alloc e2e-single) ||
  die_setup "cannot locate the e2e-single alloc record"
IFS=$'\t' read -r rec id outcome old_bytes old_length old_bufsize old_fd <<<"$old_line"
new_line=$(printf '%s\t%s\t%s\t%s\t%s\t%s\t%s' \
  "$rec" "$id" ok "$old_bytes" "$old_length" "$old_bufsize" "$old_fd") ||
  die_setup "cannot build the C9 trace line"
replace_trace_line "$trace_file" "$old_line" "$new_line" ||
  die_setup "cannot rewrite the e2e-single alloc outcome"
run_pair "$dest" "$tmp/cut-c9" --e2e-fixtures
check_cut_run "$tmp/cut-c9" \
  "FAIL e2e/trace-failures: $E2E_TRACE_REL: failures-e2e-trace: case e2e-single: alloc outcome ok, expected allocFailure"
if [ -n "$problem" ]; then
  fail_assertion 'A5 single-row cuts fail their named row' "$tmp/cut-c9" \
    'exit 1, six PASS e2e/ rows, one FAIL e2e/trace-failures naming the alloc outcome, last line "6 passed, 1 failed, 0 skipped"'
fi

pass_assertion 'A5 single-row cuts fail their named row'

# --- A6: invariants -----------------------------------------------------

problem=
if [ "$UNSTABLE" -ne 0 ]; then
  add_problem "a run pair's stdout or exit status was not stable"
fi
if ! footprint_guard; then
  add_problem "the tool or a tracked fixture changed during the run"
fi
if [ "$GIT_WORKTREE" -eq 1 ]; then
  status_after=$(git_status) ||
    add_problem "cannot read git status again"
  if [ "$status_after" != "$status_before" ]; then
    add_problem "git status --porcelain changed during the run"
  fi
fi
if [ -n "$problem" ]; then
  printf 'FAIL S6 A6 tracked inputs and history are unchanged: %s\n' "$problem"
  printf '  temporary copies were kept under: %s\n' "$tmp"
  exit 1
fi
pass_assertion 'A6 tracked inputs and history are unchanged'

printf '%d passed, 0 failed\n' "$PASSES"
exit 0
