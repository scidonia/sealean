#!/usr/bin/env bash
# usage: bash tests/newuidmap/differential/scenarios/s4-composite.sh
#
# Behavior contract for the composite run
#   bash tools/newuidmap_differential.sh [--source DIR] [--reference EXE]
#                                        [--cc CMD] [--work DIR]
# With no mode argument the harness runs every group whose inputs are
# available -- the fixture corpus always, the row comparison when --source or
# --reference is given, and the controls when --source is given -- and prints
# one PASS/FAIL/SKIP row per unit followed by a single
# "<passed> passed, <failed> failed, <skipped> skipped" line.
#
# The contract observes the command's stdout, stderr and exit status only, in
# the repository root. The four tracked fixture files are read only: they are
# digested before and after the run and must be byte-identical, and a changed
# or unreadable digest is a broken precondition reported on stderr with exit 2
# rather than counted as an assertion.
#
# A1  No arguments: exit 0; a PASS row for each of the twelve fixtures/<check>
#     ids; no row of the conv/, fmt/, ref/, adapter/, profile/ or control/
#     groups; no FAIL and no SKIP row; the last line is a summary line whose
#     three numbers equal those recomputed from the printed rows, so the
#     absent --reference does not fail the run.
# A2  --source DIR: exit 0; the twelve fixtures rows, adapter/sites,
#     profile/ulong-64, one conv/<id> row per tracked conversion case, one
#     fmt/<id> row per tracked formatting case and the three control/<name>
#     rows; exactly two SKIP rows, "ref/conv" and "ref/fmt" with detail
#     "no --reference supplied", and no PASS ref/... row; no FAIL; last line a
#     summary line equal to the recomputed counts, so the two skipped rows are
#     counted as skipped and not as passed, and the status stays 0.
# A3  --reference EXE alone, naming the tracked reference_wrong.sh: exit 1;
#     the twelve fixtures rows and a ref/ row for every tracked case id
#     (ref/conv/<id> and ref/fmt/<id>); exactly one FAIL row, id exactly
#     "ref/conv/conv-count-zero" and detail exactly
#     "expected status err, observed ok"; no row of the conv/, fmt/, adapter/,
#     profile/ or control/ groups and no SKIP row; last line a summary line
#     equal to the recomputed counts.
# A4  Usage, determinism and the staged cut: --cc cc without --source exits 2
#     naming "--cc requires --source" with no row and no summary; --bogus
#     exits 2 naming "unknown option: --bogus" with no row; every run above is
#     performed twice and both runs print byte-identical stdout and return the
#     same exit status; the four tracked fixtures stay byte-identical and the
#     repository's tracked-tree state is unchanged where the root is a git work
#     tree, a copy without one noting that on stderr and skipping only that
#     comparison. A throwaway copy of the
#     harness whose composite run no longer calls the controls group prints
#     the fixtures and rows groups and, when the page is present, the docs
#     group -- exit 0, no control/ row and no FAIL row -- so A2's control-row
#     requirement is what rejects it; the same
#     copy's --fixtures run keeps the twelve fixtures rows and its --controls
#     run keeps the three control rows, so the one removed call reaches no
#     other group.
# A5  Exactly one summary line: in the no-argument run and the --source run,
#     the number of lines matching ^[0-9]+ passed, [0-9]+ failed, [0-9]+
#     skipped$ over the whole stdout is exactly 1, and that line is the last
#     line. Both runs are the pairs A1 and A2 already drive and repeat.
#
# Temporary trees live under mktemp -d and are removed when every assertion
# holds. Exit status: 0 when every assertion held, 1 at the first unmet
# assertion (with the observed and expected rows printed), and 2 for the
# contract's own usage or setup errors.

export LC_ALL=C
export TZ=UTC

PROG=s4-composite.sh

usage() {
  cat <<'EOF'
usage: bash tests/newuidmap/differential/scenarios/s4-composite.sh

Observes the composite run of tools/newuidmap_differential.sh at the command
line, from the repository root, against the pinned source tree at
/tmp/shadow-src.

Prints PASS S4 <assertion> or FAIL S4 <assertion>: <problems> for the five
assertions, then "5 passed, 0 failed". Exits 0 when every assertion held, 1 at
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
[ -f "$TOOL" ] || die_setup "the composite run is absent: $TOOL"

DIFF_DIR=tests/newuidmap/differential
CONV_CASES_REL=$DIFF_DIR/conversion.cases.tsv
CONV_EXPECTED_REL=$DIFF_DIR/conversion.expected.tsv
FMT_CASES_REL=$DIFF_DIR/formatting.cases.tsv
FMT_EXPECTED_REL=$DIFF_DIR/formatting.expected.tsv
DOCS_PAGE_REL=docs/planning/newuidmap-differential.md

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

# The twelve rows of the fixtures group and the three control ids.
FIXTURE_IDS=(
  fixtures/schema-conversion-cases
  fixtures/schema-conversion-expected
  fixtures/schema-formatting-cases
  fixtures/schema-formatting-expected
  fixtures/ids-conversion
  fixtures/ids-formatting
  fixtures/order-conversion
  fixtures/order-formatting
  fixtures/bytes
  fixtures/boundary-conversion
  fixtures/boundary-formatting
  fixtures/canonical
)
CONTROL_IDS=(
  control/swap-columns
  control/weakened-count
  control/altered-bound
)

tmp=$(mktemp -d "${TMPDIR:-/tmp}/newuidmap-s4.XXXXXX") ||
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

# --- the tracked case ids, derived from the corpus ----------------------

CONV_IDS=()
while IFS= read -r id; do
  CONV_IDS+=("$id")
done < <(awk -F'\t' 'NR > 1 && !seen[$1]++ { print $1 }' "$ROOT/$CONV_CASES_REL")
FMT_IDS=()
while IFS= read -r id; do
  FMT_IDS+=("$id")
done < <(awk -F'\t' 'NR > 1 && !seen[$1]++ { print $1 }' "$ROOT/$FMT_CASES_REL")

[ "${#CONV_IDS[@]}" -gt 0 ] ||
  die_setup "the conversion corpus names no case"
[ "${#FMT_IDS[@]}" -gt 0 ] ||
  die_setup "the formatting corpus names no case"

# --- capability probe ---------------------------------------------------

# The subject is the composite: a no-mode invocation that is not a usage
# error. A run that exits 2 before printing a row never reaches an assertion.
PROBE_STATUS=0
(CDPATH= cd -- "$ROOT" && bash "$TOOL") \
  >"$tmp/probe.out" 2>"$tmp/probe.err" || PROBE_STATUS=$?
if [ "$PROBE_STATUS" -eq 2 ]; then
  die_setup "the composite run is absent: no mode is a usage error (this run is prerequisite-blocked)"
fi

# The tracked-tree comparison needs a repository. A copy without a git work
# tree is still a usable harness root, so the snapshot is recorded as
# unavailable and only that comparison is skipped -- never an assertion.
STATE_AVAILABLE=0
state_before=
if (CDPATH= cd -- "$ROOT" && git rev-parse --is-inside-work-tree) \
     >/dev/null 2>&1; then
  state_before=$(tracked_state) ||
    die_setup "cannot read the repository's git status"
  STATE_AVAILABLE=1
else
  printf '%s: no git work tree at %s; the tracked-tree comparison is skipped\n' \
    "$PROG" "$ROOT" >&2
fi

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

count_group_rows() { # PREFIX FILE
  local n

  n=$(grep -Ec "^(PASS|FAIL|SKIP) $1" "$2" || true)
  printf '%s\n' "${n:-0}"
}

recomputed_summary() { # FILE
  printf '%d passed, %d failed, %d skipped\n' \
    "$(count_rows '^PASS ' "$1")" \
    "$(count_rows '^FAIL ' "$1")" \
    "$(count_rows '^SKIP ' "$1")"
}

check_summary() { # FILE
  local last recomputed

  last=$(tail -n 1 -- "$1")
  recomputed=$(recomputed_summary "$1")
  if ! printf '%s\n' "$last" |
       grep -Eq '^[0-9]+ passed, [0-9]+ failed, [0-9]+ skipped$'; then
    add_problem "last line '$last' is not a summary line"
  fi
  if [ "$last" != "$recomputed" ]; then
    add_problem "summary '$last' does not match the printed rows '$recomputed'"
  fi
}

check_pass_row() { # FILE ID
  if ! grep -Fxq -- "PASS $2" "$1"; then
    add_problem "no PASS row with id '$2'"
  fi
}

check_one_summary() { # FILE LABEL
  local file=$1 label=$2 n last

  n=$(grep -Ec '^[0-9]+ passed, [0-9]+ failed, [0-9]+ skipped$' "$file" || true)
  if [ "${n:-0}" -ne 1 ]; then
    add_problem "$label: ${n:-0} summary line(s) instead of 1"
  fi
  last=$(tail -n 1 -- "$file")
  if ! printf '%s\n' "$last" |
       grep -Eq '^[0-9]+ passed, [0-9]+ failed, [0-9]+ skipped$'; then
    add_problem "$label: last line '$last' is not a summary line"
  fi
}

check_no_group_rows() { # FILE PREFIX...
  local file=$1 prefix n

  shift
  for prefix in "$@"; do
    n=$(count_group_rows "$prefix" "$file")
    [ "$n" -eq 0 ] || add_problem "$n $prefix row(s) on stdout"
  done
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

check_no_rows() { # FILE
  local file=$1

  if [ "$(count_rows '^PASS ' "$file")" -ne 0 ]; then
    add_problem "$(count_rows '^PASS ' "$file") PASS row(s) on stdout"
  fi
  if [ "$(count_rows '^FAIL ' "$file")" -ne 0 ]; then
    add_problem "$(count_rows '^FAIL ' "$file") FAIL row(s) on stdout"
  fi
  if [ "$(count_rows '^SKIP ' "$file")" -ne 0 ]; then
    add_problem "$(count_rows '^SKIP ' "$file") SKIP row(s) on stdout"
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
  printf 'FAIL S4 %s: %s\n' "$label" "$problem"
  printf '  expected: %s\n' "$expected"
  printf '  observed %s\n' "$statuses"
  for base in "$@"; do
    show_run "$base"
  done
  printf '  temporary copies were kept under: %s\n' "$tmp"
  exit 1
}

pass_assertion() { # LABEL
  printf 'PASS S4 %s\n' "$1"
  PASSES=$((PASSES + 1))
}

# --- A1: no arguments ---------------------------------------------------

problem=
run_pair "$tmp/no-args" "$ROOT" "$TOOL"
NOARGS_STATUS1=$STATUS1
NOARGS_STATUS2=$STATUS2
check_stability "$tmp/no-args"

out=$tmp/no-args.1.out
[ "$STATUS1" -eq 0 ] || add_problem "exit $STATUS1 instead of 0"
for id in "${FIXTURE_IDS[@]}"; do
  check_pass_row "$out" "$id"
done
check_no_group_rows "$out" conv/ fmt/ ref/ adapter/ profile/ control/
check_no_fail_or_skip "$out"
check_summary "$out"

if [ -n "$problem" ]; then
  fail_assertion 'no arguments' \
    'exit 0, one PASS row per fixtures/<check> id, no conv/, fmt/, ref/, adapter/, profile/ or control/ row, no FAIL and no SKIP, last line a summary line equal to the recomputed counts' \
    "exit statuses: $STATUS1 and $STATUS2" "$tmp/no-args"
fi
pass_assertion 'no arguments'

# --- A2: --source runs the fixtures, rows and controls groups -----------

problem=
run_pair "$tmp/source" "$ROOT" "$TOOL" --source "$SOURCE"
SRC_STATUS1=$STATUS1
SRC_STATUS2=$STATUS2
check_stability "$tmp/source"

out=$tmp/source.1.out
[ "$STATUS1" -eq 0 ] || add_problem "exit $STATUS1 instead of 0"
for id in "${FIXTURE_IDS[@]}"; do
  check_pass_row "$out" "$id"
done
check_pass_row "$out" adapter/sites
check_pass_row "$out" profile/ulong-64
for id in "${CONV_IDS[@]}"; do
  check_pass_row "$out" "conv/$id"
done
if [ "$(count_rows '^PASS conv/' "$out")" -ne "${#CONV_IDS[@]}" ]; then
  add_problem "$(count_rows '^PASS conv/' "$out") PASS conv/... row(s) instead of ${#CONV_IDS[@]}"
fi
for id in "${FMT_IDS[@]}"; do
  check_pass_row "$out" "fmt/$id"
done
if [ "$(count_rows '^PASS fmt/' "$out")" -ne "${#FMT_IDS[@]}" ]; then
  add_problem "$(count_rows '^PASS fmt/' "$out") PASS fmt/... row(s) instead of ${#FMT_IDS[@]}"
fi
for id in "${CONTROL_IDS[@]}"; do
  check_pass_row "$out" "$id"
done
if [ "$(count_rows '^PASS ref/' "$out")" -ne 0 ]; then
  add_problem "$(count_rows '^PASS ref/' "$out") PASS ref/... row(s) without --reference"
fi
if [ "$(count_rows '^SKIP ' "$out")" -ne 2 ]; then
  add_problem "$(count_rows '^SKIP ' "$out") SKIP row(s) instead of 2"
fi
grep -Fxq -- 'SKIP ref/conv: no --reference supplied' "$out" ||
  add_problem 'no SKIP row "ref/conv: no --reference supplied"'
grep -Fxq -- 'SKIP ref/fmt: no --reference supplied' "$out" ||
  add_problem 'no SKIP row "ref/fmt: no --reference supplied"'
if [ "$(count_rows '^FAIL ' "$out")" -ne 0 ]; then
  add_problem "$(count_rows '^FAIL ' "$out") FAIL row(s) instead of 0"
fi
check_summary "$out"

if [ -n "$problem" ]; then
  fail_assertion '--source runs every available group' \
    'exit 0, the twelve fixtures rows, adapter/sites, profile/ulong-64, one conv/ and one fmt/ row per tracked case, the three control/ rows, two SKIP rows for ref/conv and ref/fmt, no PASS ref/... and no FAIL, last line a summary line equal to the recomputed counts' \
    "exit statuses: $STATUS1 and $STATUS2" "$tmp/source"
fi
pass_assertion '--source runs every available group'

# --- A3: --reference alone runs the fixtures and rows groups ------------

problem=
run_pair "$tmp/reference" "$ROOT" "$TOOL" --reference "$REFERENCE_WRONG"
check_stability "$tmp/reference"

out=$tmp/reference.1.out
[ "$STATUS1" -eq 1 ] || add_problem "exit $STATUS1 instead of 1"
for id in "${FIXTURE_IDS[@]}"; do
  check_pass_row "$out" "$id"
done
for id in "${CONV_IDS[@]}"; do
  if [ "$id" = conv-count-zero ]; then
    continue
  fi
  check_pass_row "$out" "ref/conv/$id"
done
for id in "${FMT_IDS[@]}"; do
  check_pass_row "$out" "ref/fmt/$id"
done
check_single_fail_row "$out" ref/conv/conv-count-zero \
  'expected status err, observed ok'
if [ "$(count_group_rows 'ref/' "$out")" -ne $(( ${#CONV_IDS[@]} + ${#FMT_IDS[@]} )) ]; then
  add_problem "$(count_group_rows 'ref/' "$out") ref/ row(s) instead of $(( ${#CONV_IDS[@]} + ${#FMT_IDS[@]} ))"
fi
check_no_group_rows "$out" conv/ fmt/ adapter/ profile/ control/
if [ "$(count_rows '^SKIP ' "$out")" -ne 0 ]; then
  add_problem "$(count_rows '^SKIP ' "$out") SKIP row(s) instead of 0"
fi
check_summary "$out"

if [ -n "$problem" ]; then
  fail_assertion '--reference alone runs the fixtures and rows groups' \
    'exit 1, the twelve fixtures rows, a ref/conv/<id> and ref/fmt/<id> row for every tracked case, one FAIL row ref/conv/conv-count-zero with detail "expected status err, observed ok", no conv/, fmt/, adapter/, profile/ or control/ row and no SKIP, last line a summary line equal to the recomputed counts' \
    "exit statuses: $STATUS1 and $STATUS2" "$tmp/reference"
fi
pass_assertion '--reference alone runs the fixtures and rows groups'

# --- A4: usage, determinism and the staged cut --------------------------

problem=
run_pair "$tmp/no-source-cc" "$ROOT" "$TOOL" --cc cc
NS_STATUS1=$STATUS1
NS_STATUS2=$STATUS2
check_stability "$tmp/no-source-cc"

out=$tmp/no-source-cc.1.out
[ "$STATUS1" -eq 2 ] || add_problem "--cc cc: exit $STATUS1 instead of 2"
check_no_rows "$out"
for run in 1 2; do
  grep -Fq -- '--cc requires --source' "$tmp/no-source-cc.$run.err" ||
    add_problem "--cc cc: run $run stderr does not name '--cc requires --source'"
done

run_pair "$tmp/bogus" "$ROOT" "$TOOL" --bogus
BOGUS_STATUS1=$STATUS1
BOGUS_STATUS2=$STATUS2
check_stability "$tmp/bogus"

out=$tmp/bogus.1.out
[ "$STATUS1" -eq 2 ] || add_problem "--bogus: exit $STATUS1 instead of 2"
check_no_rows "$out"
for run in 1 2; do
  grep -Fq -- 'unknown option: --bogus' "$tmp/bogus.$run.err" ||
    add_problem "--bogus: run $run stderr does not name 'unknown option: --bogus'"
done

# A throwaway copy of the harness and every input its root resolves. The pin
# tool and its two manifests are copied so the copy's pin check resolves; the
# adapter source, the four tracked fixtures and, when it exists, the
# reader-facing page are copied and verified byte-identical with cmp. Its
# composite run no longer calls the controls group; the scenario verifies that
# difference against the extracted function body so that no other line is
# claimed to differ.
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
  if [ -f "$ROOT/$DOCS_PAGE_REL" ]; then
    mkdir -p -- "$CUT/${DOCS_PAGE_REL%/*}" || return 1
    cp -- "$ROOT/$DOCS_PAGE_REL" "$CUT/$DOCS_PAGE_REL" || return 1
  fi
  cmp -s -- "$ADAPTER" "$CUT/$DIFF_DIR/adapter.c" || return 1
  for rel in "${FIXTURE_RELS[@]}"; do
    cmp -s -- "$ROOT/$rel" "$CUT/$rel" || return 1
  done
  if [ -f "$ROOT/$DOCS_PAGE_REL" ]; then
    cmp -s -- "$ROOT/$DOCS_PAGE_REL" "$CUT/$DOCS_PAGE_REL" || return 1
  fi
}

# The copy drops the three-line controls block of the composite run: the
# group is no longer reached from the no-mode invocation, while its own mode
# arm and the rows block are untouched.
cut_composite() {
  awk '
    $0 == "run_all() {" { in_all = 1; all_found++; print; next }
    in_all && $0 == "}" { in_all = 0; print; next }
    in_all && $0 == "  if [ -n \"$SOURCE_ARG\" ]; then" {
      skipping = 1; blocks++; next
    }
    skipping && $0 == "    run_controls" { next }
    skipping && $0 == "  fi" { skipping = 0; next }
    { print }
    END { exit (all_found == 1 && blocks == 1 ? 0 : 3) }
  ' "$CUT_TOOL" > "$CUT_TOOL.cut" &&
    mv -- "$CUT_TOOL.cut" "$CUT_TOOL"
}

run_all_body() { # FILE
  awk '
    $0 == "run_all() {" { in_all = 1 }
    in_all { print }
    in_all && $0 == "}" { exit }
  ' "$1"
}

stage_cut_tree ||
  die_setup "cannot stage the harness copy from $ROOT"
cut_composite ||
  die_setup "the copy did not carry exactly one composite controls block"
body=$(run_all_body "$CUT_TOOL")
if [ -z "$body" ]; then
  die_setup "the harness copy has no run_all function to inspect"
fi
if [ "$(printf '%s\n' "$body" | grep -cx -- '    run_controls' || true)" -ne 0 ] ||
   [ "$(printf '%s\n' "$body" | grep -cx -- '    run_rows' || true)" -ne 1 ]; then
  die_setup "the harness copy still calls the controls group or lost the rows group"
fi

run_pair "$tmp/cut-source" "$CUT" "$CUT_TOOL" --source "$SOURCE"
CUT_STATUS1=$STATUS1
CUT_STATUS2=$STATUS2
check_stability "$tmp/cut-source"

out=$tmp/cut-source.1.out
[ "$STATUS1" -eq 0 ] || add_problem "modified copy --source: exit $STATUS1 instead of 0"
if [ "$(count_group_rows 'control/' "$out")" -ne 0 ]; then
  add_problem "modified copy --source: $(count_group_rows 'control/' "$out") control/ row(s) instead of 0"
fi
for id in "${FIXTURE_IDS[@]}"; do
  check_pass_row "$out" "$id"
done
check_pass_row "$out" adapter/sites
check_pass_row "$out" profile/ulong-64
for id in "${CONV_IDS[@]}"; do
  check_pass_row "$out" "conv/$id"
done
for id in "${FMT_IDS[@]}"; do
  check_pass_row "$out" "fmt/$id"
done
grep -Fxq -- 'SKIP ref/conv: no --reference supplied' "$out" ||
  add_problem 'modified copy --source: no SKIP row "ref/conv: no --reference supplied"'
grep -Fxq -- 'SKIP ref/fmt: no --reference supplied' "$out" ||
  add_problem 'modified copy --source: no SKIP row "ref/fmt: no --reference supplied"'
if [ "$(count_rows '^FAIL ' "$out")" -ne 0 ]; then
  add_problem "modified copy --source: $(count_rows '^FAIL ' "$out") FAIL row(s) instead of 0"
fi
check_summary "$out"

run_pair "$tmp/cut-fixtures" "$CUT" "$CUT_TOOL" --fixtures
FIX_STATUS1=$STATUS1
FIX_STATUS2=$STATUS2
check_stability "$tmp/cut-fixtures"

out=$tmp/cut-fixtures.1.out
[ "$STATUS1" -eq 0 ] || add_problem "modified copy --fixtures: exit $STATUS1 instead of 0"
for id in "${FIXTURE_IDS[@]}"; do
  check_pass_row "$out" "$id"
done
check_no_fail_or_skip "$out"
check_summary "$out"

run_pair "$tmp/cut-controls" "$CUT" "$CUT_TOOL" --controls --source "$SOURCE"
CTL_STATUS1=$STATUS1
CTL_STATUS2=$STATUS2
check_stability "$tmp/cut-controls"

out=$tmp/cut-controls.1.out
[ "$STATUS1" -eq 0 ] || add_problem "modified copy --controls: exit $STATUS1 instead of 0"
for id in "${CONTROL_IDS[@]}"; do
  check_pass_row "$out" "$id"
done
check_no_fail_or_skip "$out"
check_summary "$out"

if [ "$STATE_AVAILABLE" -eq 1 ]; then
  state_after=$(tracked_state) ||
    die_setup "cannot read the repository's git status"
  if [ "$state_before" != "$state_after" ]; then
    add_problem "git status output changed during the run"
    printf '%s\n' "$state_before" > "$tmp/status.before"
    printf '%s\n' "$state_after" > "$tmp/status.after"
    diff -u -- "$tmp/status.before" "$tmp/status.after" >&2 || true
  fi
fi

if [ -n "$problem" ]; then
  fail_assertion 'usage, determinism and the staged cut' \
    '--cc cc without --source exits 2 naming "--cc requires --source", --bogus exits 2 naming "unknown option: --bogus", both with no row and no summary; every run is byte-identical when repeated; the tracked fixtures are unchanged and, in a git work tree, so is the status; the modified copy runs --source with exit 0, no control/ row and no FAIL row (the shape A2 rejects), --fixtures with the twelve fixtures rows, and --controls with the three control rows' \
    "exit statuses: --cc cc $NS_STATUS1 and $NS_STATUS2; --bogus $BOGUS_STATUS1 and $BOGUS_STATUS2; modified copy --source $CUT_STATUS1 and $CUT_STATUS2; --fixtures $FIX_STATUS1 and $FIX_STATUS2; --controls $CTL_STATUS1 and $CTL_STATUS2" \
    "$tmp/no-source-cc" "$tmp/bogus" \
    "$tmp/cut-source" "$tmp/cut-fixtures" "$tmp/cut-controls"
fi
pass_assertion 'usage, determinism and the staged cut'

# --- A5: exactly one summary line --------------------------------------

problem=
check_one_summary "$tmp/no-args.1.out" 'no arguments'
check_one_summary "$tmp/source.1.out" '--source'

if [ -n "$problem" ]; then
  fail_assertion 'exactly one summary line' \
    'each no-mode run prints exactly one summary-shaped line, and that line is the last line' \
    "exit statuses: no arguments $NOARGS_STATUS1 and $NOARGS_STATUS2; --source $SRC_STATUS1 and $SRC_STATUS2" \
    "$tmp/no-args" "$tmp/source"
fi
pass_assertion 'exactly one summary line'

# --- footprint and summary ----------------------------------------------

if ! footprint_guard; then
  printf '%s: the run cannot be completed; temporary copies were kept under: %s\n' \
    "$PROG" "$tmp" >&2
  exit 2
fi

printf '%d passed, 0 failed\n' "$PASSES"
exit 0
