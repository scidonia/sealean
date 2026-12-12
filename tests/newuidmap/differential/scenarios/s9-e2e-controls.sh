#!/usr/bin/env bash
# usage: bash tests/newuidmap/differential/scenarios/s9-e2e-controls.sh
#
# Behavior contract for the end-to-end mutation controls
#   bash tools/newuidmap_differential.sh --e2e --source DIR
# The check validates the tracked corpus and trace, builds the observation
# driver against the pinned tree, compares the driver's per-case request
# observations with the tracked trace, and then rebuilds the driver with one
# defect each -- swapped output columns, a weakened count predicate and an
# altered upper bound -- requiring each mutant to fail exactly its own control
# row and nothing else. It prints one PASS/FAIL/SKIP row per unit followed by a
# "<passed> passed, <failed> failed, <skipped> skipped" line.
#
# The contract observes the command's stdout, stderr and exit status only, and
# reads the supplied tree's lib/idmapping.c without writing it. Each cut
# disables one mutant by changing the harness in a temporary copy (the tool,
# the observation driver, the six tracked fixtures, the pin tool and its two
# tables) under mktemp -d, so the tracked files are never written. The tool,
# the driver, the six fixtures, the pin tables and the pin tool are digested
# before and after the run and must be byte-identical; a changed digest is
# reported on stderr and exits 2 rather than counting as an assertion. Where
# the repository root is a git work tree, `git status --porcelain` is compared
# before and after in the same way.
#
# The mode is new: a harness at the revision before the slice does not print
# the control rows. The capability probe below runs the tool's --help and
# reports an absent mode as a prerequisite-blocked exit 2 with a named
# diagnostic, so the pre-slice observation is never a silent pass.
#
# A1  Unmutated: exit 0; exactly twenty-two "PASS e2e/..." rows in the order
#     cases-schema, cases-ids, trace-schema, trace-coverage, trace-bytes,
#     trace-extent, trace-failures, profile, sites, then the eight case rows in
#     the trace's request order, then alloc, writeerr, control/swap-columns,
#     control/weakened-predicate and control/altered-bound; the single SKIP row
#     "SKIP e2e/trace: no --trace supplied"; last line exactly
#     "22 passed, 0 failed, 1 skipped", equal to the counts recomputed from
#     the printed rows; both runs byte-identical.
# A2  Disable the swapped-column mutant: with -DE2E_MUT_SWAP_COLUMNS dropped
#     from the mutant compile in a copy, exit 1; exactly e2e/control/swap-columns
#     FAILs, with "missing or mismatched:" naming the six ids e2e/e2e-distinct,
#     e2e/e2e-hex, e2e/e2e-max, e2e/e2e-two-rows, e2e/e2e-upper-edge and
#     e2e/writeerr, followed by "; unexpected: <none>; observed failures: 0";
#     the other two control rows PASS; 21 PASS e2e/ rows; the SKIP row; last
#     line exactly "21 passed, 1 failed, 1 skipped".
# A3  Disable the weakened-predicate mutant: with the mutant compile naming
#     the tracked unit instead of the rewritten copy, exit 1; exactly
#     e2e/control/weakened-predicate FAILs with "missing or mismatched:
#     e2e/e2e-count-zero; unexpected: <none>; observed failures: 0"; the other
#     two control rows PASS; 21 PASS e2e/ rows; the SKIP row; last line exactly
#     "21 passed, 1 failed, 1 skipped".
# A4  Disable the altered-bound mutant: the same shape for
#     e2e/control/altered-bound and e2e/e2e-upper-edge; the other two control
#     rows PASS; 21 PASS e2e/ rows; last line exactly
#     "21 passed, 1 failed, 1 skipped".
# A5  Pinned unit and copy discipline: the two copied-unit control rows are
#     green in the unmutated run, so the harness's line-scoped copy
#     verification held and no "mutation verification failed" detail appears;
#     the supplied tree's lib/idmapping.c sha256 is identical before and after
#     every run; every work copy lives outside the repository work tree.
# A6  Invariants: every run is performed twice with byte-identical stdout and
#     the same exit status; the tool, the driver, the six fixtures, the pin
#     tables and the pin tool are byte-identical before and after; git status
#     is unchanged where the root is a git work tree; the two no-mode
#     composites print exactly "13 passed, 0 failed, 0 skipped" and
#     "41 passed, 0 failed, 2 skipped" with no e2e/ row; the temporary tree is
#     removed.
#
# Exit status: 0 when every assertion held, 1 at the first unmet assertion
# (with the observed and expected rows printed), 2 for the contract's own usage
# or setup errors, including an unreadable or changed tracked input and a
# harness that does not implement --e2e.

export LC_ALL=C
export TZ=UTC

PROG=s9-e2e-controls.sh

usage() {
  cat <<'EOF'
usage: bash tests/newuidmap/differential/scenarios/s9-e2e-controls.sh

Observes the end-to-end mutation controls of tools/newuidmap_differential.sh at
the command line, at the repository root and in temporary copies of the tool,
the observation driver, the six tracked fixtures and the pin inputs, with one
mutant disabled per copy.

Prints PASS S9 <assertion> or FAIL S9 <assertion>: <problems> for the six
assertions, then "6 passed, 0 failed". Exits 0 when every assertion held, 1 at
the first unmet assertion, 2 for its own usage or setup errors, and 2 with a
prerequisite-blocked diagnostic when the harness does not implement --e2e.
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
E2E_C_REL=$DIFF_DIR/e2e.c
E2E_CASES_REL=$DIFF_DIR/e2e.cases.tsv
E2E_TRACE_REL=$DIFF_DIR/e2e.trace.tsv
PIN_REL=c/newuidmap/pins.tsv
MAP_REL=c/newuidmap/source-map.tsv
PIN_TOOL_REL=tools/newuidmap_source_pin.sh
FIXTURE_RELS=(
  "$DIFF_DIR/conversion.cases.tsv"
  "$DIFF_DIR/conversion.expected.tsv"
  "$DIFF_DIR/formatting.cases.tsv"
  "$DIFF_DIR/formatting.expected.tsv"
  "$E2E_CASES_REL"
  "$E2E_TRACE_REL"
)
FOOTPRINT_RELS=(
  "$TOOL_REL"
  "$E2E_C_REL"
  "${FIXTURE_RELS[@]}"
  "$PIN_REL"
  "$MAP_REL"
  "$PIN_TOOL_REL"
)

SOURCE=${SHADOW_SRC:-/tmp/shadow-src}
[ -d "$SOURCE" ] ||
  die_setup "the pinned source tree is absent: $SOURCE (this run is prerequisite-blocked)"
IDMAPPING=$SOURCE/lib/idmapping.c
[ -f "$IDMAPPING" ] ||
  die_setup "the supplied tree's lib/idmapping.c is absent: $IDMAPPING (this run is prerequisite-blocked)"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/newuidmap-s9.XXXXXX") ||
  die_setup "cannot create a temporary directory"

cleanup() {
  local status=$?

  if [ "$status" -eq 0 ] && [ -n "$tmp" ]; then
    rm -rf -- "$tmp"
  fi
}
trap cleanup EXIT

# --- capability probe ---------------------------------------------------

# --e2e is the mode this contract observes; a harness that does not advertise
# it cannot host the scenario. The probe is the tool's own --help, matched as
# a whole option so that --e2e-fixtures alone does not satisfy it, and its
# failure is a prerequisite-blocked setup error, never a pass.
help_status=0
bash "$TOOL" --help >"$tmp/help.out" 2>"$tmp/help.err" || help_status=$?
if [ "$help_status" -ne 0 ]; then
  die_setup "prerequisite blocked: '$TOOL_REL --help' exited $help_status; --e2e cannot be probed"
fi
if ! grep -Eq -- '^[[:space:]]+--e2e([[:space:]]|$)' "$tmp/help.out"; then
  die_setup "prerequisite blocked: $TOOL_REL does not implement --e2e"
fi

for rel in "${FOOTPRINT_RELS[@]}"; do
  [ -f "$ROOT/$rel" ] || die_setup "input file is absent: $ROOT/$rel"
done

PASSES=0
UNSTABLE=0

# --- digests and repository state ---------------------------------------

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

idmapping_digest() {
  sha256sum -- "$IDMAPPING"
}

idmapping_before=$(idmapping_digest) ||
  die_setup "cannot digest the supplied tree's lib/idmapping.c"

# --- staging and invocation helpers -------------------------------------

# Each copy is self-contained: the tool resolves its own root from its path,
# so the fixtures, the driver, the pin tool and its two tables must sit under
# the copy at the paths the tool reads. The source tree is always the real one.
stage_copy() { # DEST
  local dest=$1 rel

  mkdir -p -- "$dest/tools" "$dest/c/newuidmap" "$dest/$DIFF_DIR" || return 1
  cp -- "$TOOL" "$dest/tools/newuidmap_differential.sh" || return 1
  cp -- "$ROOT/$PIN_TOOL_REL" "$dest/$PIN_TOOL_REL" || return 1
  cp -- "$ROOT/$PIN_REL" "$dest/$PIN_REL" || return 1
  cp -- "$ROOT/$MAP_REL" "$dest/$MAP_REL" || return 1
  cp -- "$ROOT/$E2E_C_REL" "$dest/$E2E_C_REL" || return 1
  for rel in "${FIXTURE_RELS[@]}"; do
    cp -- "$ROOT/$rel" "$dest/$rel" || return 1
  done
}

STATUS1=0
STATUS2=0

run_pair() { # TOOL BASE [ARGS...]
  local tool=$1 base=$2
  shift 2

  STATUS1=0
  STATUS2=0
  bash "$tool" "$@" >"$base.1.out" 2>"$base.1.err" || STATUS1=$?
  bash "$tool" "$@" >"$base.2.out" 2>"$base.2.err" || STATUS2=$?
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
  printf 'FAIL S9 %s: %s\n' "$1" "$problem"
  printf '  expected: %s\n' "$3"
  printf '  observed exit statuses: %d and %d\n' "$STATUS1" "$STATUS2"
  show_run "$2"
  printf '  temporary copies were kept under: %s\n' "$tmp"
  exit 1
}

pass_assertion() { # LABEL
  printf 'PASS S9 %s\n' "$1"
  PASSES=$((PASSES + 1))
}

# --- row checks ---------------------------------------------------------

# The twenty-two rows, in order, of the unmutated command.
EXPECTED_ROWS=(
  e2e/cases-schema
  e2e/cases-ids
  e2e/trace-schema
  e2e/trace-coverage
  e2e/trace-bytes
  e2e/trace-extent
  e2e/trace-failures
  e2e/profile
  e2e/sites
  e2e/e2e-count-zero
  e2e/e2e-distinct
  e2e/e2e-hex
  e2e/e2e-max
  e2e/e2e-single
  e2e/e2e-syntax
  e2e/e2e-two-rows
  e2e/e2e-upper-edge
  e2e/alloc
  e2e/writeerr
  e2e/control/swap-columns
  e2e/control/weakened-predicate
  e2e/control/altered-bound
)

SKIP_LINE='SKIP e2e/trace: no --trace supplied'
CONTROL_ROWS=(swap-columns weakened-predicate altered-bound)

check_row_order() { # FILE
  local i got=()

  mapfile -t got < <(grep '^PASS ' "$1")
  if [ "${#got[@]}" -ne "${#EXPECTED_ROWS[@]}" ]; then
    add_problem "${#got[@]} PASS row(s) instead of ${#EXPECTED_ROWS[@]}"
  fi
  for i in "${!EXPECTED_ROWS[@]}"; do
    [ "$i" -lt "${#got[@]}" ] || break
    if [ "${got[$i]}" != "PASS ${EXPECTED_ROWS[$i]}" ]; then
      add_problem "row $((i + 1)) is '${got[$i]}' instead of 'PASS ${EXPECTED_ROWS[$i]}'"
    fi
  done
}

check_green_e2e() { # BASE
  local out=$1.1.out id

  check_stability "$1"
  if [ "$STATUS1" -ne 0 ]; then
    add_problem "exit $STATUS1 instead of 0"
  fi
  if [ "$(count_rows '^PASS e2e/' "$out")" -ne 22 ]; then
    add_problem "$(count_rows '^PASS e2e/' "$out") PASS e2e/... row(s) instead of 22"
  fi
  if [ "$(count_rows '^FAIL ' "$out")" -ne 0 ]; then
    add_problem "$(count_rows '^FAIL ' "$out") FAIL row(s) instead of 0"
  fi
  if [ "$(count_rows '^SKIP ' "$out")" -ne 1 ]; then
    add_problem "$(count_rows '^SKIP ' "$out") SKIP row(s) instead of 1"
  fi
  grep -Fxq -- "$SKIP_LINE" "$out" ||
    add_problem "no SKIP row '$SKIP_LINE'"
  check_summary "$out" '22 passed, 0 failed, 1 skipped'
  check_row_order "$out"
  for id in "${CONTROL_ROWS[@]}"; do
    grep -Fxq -- "PASS e2e/control/$id" "$out" ||
      add_problem "no PASS row for e2e/control/$id"
  done
}

check_cut_run() { # BASE SUMMARY PASS_COUNT FAIL_COUNT SKIP_COUNT
  local out=$1.1.out

  check_stability "$1"
  if [ "$STATUS1" -ne 1 ]; then
    add_problem "exit $STATUS1 instead of 1"
  fi
  if [ "$(count_rows '^PASS e2e/' "$out")" -ne "$3" ]; then
    add_problem "$(count_rows '^PASS e2e/' "$out") PASS e2e/... row(s) instead of $3"
  fi
  if [ "$(count_rows '^FAIL ' "$out")" -ne "$4" ]; then
    add_problem "$(count_rows '^FAIL ' "$out") FAIL row(s) instead of $4"
  fi
  if [ "$(count_rows '^SKIP ' "$out")" -ne "$5" ]; then
    add_problem "$(count_rows '^SKIP ' "$out") SKIP row(s) instead of $5"
  fi
  if [ "$5" -eq 1 ]; then
    grep -Fxq -- "$SKIP_LINE" "$out" ||
      add_problem "no SKIP row '$SKIP_LINE'"
  fi
  check_summary "$out" "$2"
}

check_fail_line() { # FILE LINE
  grep -Fxq -- "$2" "$1" || add_problem "no FAIL row '$2'"
}

check_control_pass() { # FILE NAME
  grep -Fxq -- "PASS e2e/control/$2" "$1" ||
    add_problem "no PASS row for e2e/control/$2"
}

# The disabled swap mutant observes the unmutated driver's green rows, so its
# required-id set is entirely missing. The order the harness walks its
# associative expected-set is not part of the contract: the six ids must be
# named once each, with no unexpected failure and no observed failure.
check_swap_detail() { # FILE
  local line middle got want

  line=$(grep -F -- 'FAIL e2e/control/swap-columns: missing or mismatched: ' "$1" |
    head -n 1 || true)
  if [ -z "$line" ]; then
    add_problem "no FAIL row for e2e/control/swap-columns naming a missing set"
    return
  fi
  case $line in
    *'; unexpected: <none>; observed failures: 0') ;;
    *)
      add_problem "the swap control detail does not end with '; unexpected: <none>; observed failures: 0': $line"
      ;;
  esac
  middle=${line#*"missing or mismatched: "}
  middle=${middle%; unexpected:*}
  got=$(printf '%s\n' $middle | LC_ALL=C sort)
  want=$(printf '%s\n' \
    e2e/e2e-distinct \
    e2e/e2e-hex \
    e2e/e2e-max \
    e2e/e2e-two-rows \
    e2e/e2e-upper-edge \
    e2e/writeerr | LC_ALL=C sort)
  if [ "$got" != "$want" ]; then
    add_problem "the swap control missing set is '$(printf '%s' "$middle")' instead of the six swapped ids"
  fi
}

# --- cut helper ---------------------------------------------------------

# Replace exactly one occurrence of a literal block inside a disposable copy,
# and verify the result: the block occurs once beforehand, the line count
# changes by LINE_DELTA (-1 for a dropped line, 0 for a substitution), the old
# block is gone and the new one is present exactly once. The blocks travel
# through the environment so that backslashes and dollar signs are taken
# literally.
count_block() { # FILE BLOCK
  BLOCK=$2 awk '
    BEGIN { n = split(ENVIRON["BLOCK"], b, "\n") }
    { line[NR] = $0 }
    END {
      c = 0
      for (i = 1; i + n - 1 <= NR; i++) {
        hit = 1
        for (j = 1; j <= n; j++)
          if (line[i + j - 1] != b[j]) { hit = 0; break }
        if (hit) c++
      }
      print c
    }
  ' "$1"
}

replace_block() { # FILE OLD NEW LINE_DELTA
  local file=$1 old=$2 new=$3 delta=$4 before after

  before=$(wc -l < "$file") || return 1
  [ "$(count_block "$file" "$old")" -eq 1 ] || return 1
  OLD=$old NEW=$new awk '
    BEGIN {
      n = split(ENVIRON["OLD"], o, "\n")
      m = split(ENVIRON["NEW"], w, "\n")
    }
    { line[NR] = $0 }
    END {
      c = 0
      for (i = 1; i <= NR; i++) {
        hit = 0
        if (i + n - 1 <= NR) {
          hit = 1
          for (j = 1; j <= n; j++)
            if (line[i + j - 1] != o[j]) { hit = 0; break }
        }
        if (hit) {
          for (j = 1; j <= m; j++) print w[j]
          i += n - 1
          c++
          continue
        }
        print line[i]
      }
      exit (c == 1 ? 0 : 3)
    }
  ' "$file" >"$file.mut" || { rm -f -- "$file.mut"; return 1; }
  mv -- "$file.mut" "$file" || return 1
  after=$(wc -l < "$file") || return 1
  [ $((before + delta)) -eq "$after" ] || return 1
  [ "$(count_block "$file" "$old")" -eq 0 ] || return 1
  [ "$(count_block "$file" "$new")" -eq 1 ]
}

# --- A1: the unmutated rows ---------------------------------------------

problem=
run_pair "$TOOL" "$tmp/unmutated" --e2e --source "$SOURCE"
check_green_e2e "$tmp/unmutated"

if [ -n "$problem" ]; then
  fail_assertion 'A1 unmutated rows and controls are green' "$tmp/unmutated" \
    'exit 0, the twenty-two PASS e2e/ rows in order including the three control rows, the SKIP row for e2e/trace, last line "22 passed, 0 failed, 1 skipped"'
fi
pass_assertion 'A1 unmutated rows and controls are green'

# --- A2: the disabled swapped-column mutant -----------------------------

problem=
dest=$tmp/cut-disable-swap
stage_copy "$dest" || die_setup "cannot stage the disabled-swap copy"
replace_block "$dest/tools/newuidmap_differential.sh" \
  '  e2e_compile "$driver" "$SOURCE_ARG/lib/idmapping.c" \
    -DE2E_MUT_SWAP_COLUMNS ||' \
  '  e2e_compile "$driver" "$SOURCE_ARG/lib/idmapping.c" ||' -1 ||
  die_setup "cannot drop the swapped-column compile flag from the harness copy"
run_pair "$dest/tools/newuidmap_differential.sh" "$tmp/cut-disable-swap" \
  --e2e --source "$SOURCE"
check_cut_run "$tmp/cut-disable-swap" '21 passed, 1 failed, 1 skipped' 21 1 1
out=$tmp/cut-disable-swap.1.out
check_swap_detail "$out"
check_control_pass "$out" weakened-predicate
check_control_pass "$out" altered-bound
if [ -n "$problem" ]; then
  fail_assertion 'A2 a disabled swap mutant fails its control row' "$tmp/cut-disable-swap" \
    'exit 1, exactly e2e/control/swap-columns FAIL naming the six swapped ids with no unexpected or observed failure, the other two control rows PASS, twenty-one PASS e2e/ rows, last line "21 passed, 1 failed, 1 skipped"'
fi
pass_assertion 'A2 a disabled swap mutant fails its control row'

# --- A3: the disabled weakened-predicate mutant -------------------------

# The mutant compile names the tracked unit instead of the rewritten copy, so
# the copied predicate change never reaches the build and the mutant is the
# unmutated driver.
problem=
dest=$tmp/cut-disable-weakened
stage_copy "$dest" || die_setup "cannot stage the disabled-weakened copy"
replace_block "$dest/tools/newuidmap_differential.sh" \
  '  e2e_compile "$driver" "$copy" ||
    setup_error "cannot build the weakened-predicate mutant"' \
  '  e2e_compile "$driver" "$SOURCE_ARG/lib/idmapping.c" ||
    setup_error "cannot build the weakened-predicate mutant"' 0 ||
  die_setup "cannot make the weakened-predicate compile name the tracked unit"
run_pair "$dest/tools/newuidmap_differential.sh" "$tmp/cut-disable-weakened" \
  --e2e --source "$SOURCE"
check_cut_run "$tmp/cut-disable-weakened" '21 passed, 1 failed, 1 skipped' 21 1 1
out=$tmp/cut-disable-weakened.1.out
check_fail_line "$out" \
  'FAIL e2e/control/weakened-predicate: missing or mismatched: e2e/e2e-count-zero; unexpected: <none>; observed failures: 0'
check_control_pass "$out" swap-columns
check_control_pass "$out" altered-bound
if [ -n "$problem" ]; then
  fail_assertion 'A3 a disabled weakened-predicate mutant fails its control row' "$tmp/cut-disable-weakened" \
    'exit 1, exactly e2e/control/weakened-predicate FAIL naming e2e/e2e-count-zero with no unexpected or observed failure, the other two control rows PASS, twenty-one PASS e2e/ rows, last line "21 passed, 1 failed, 1 skipped"'
fi
pass_assertion 'A3 a disabled weakened-predicate mutant fails its control row'

# --- A4: the disabled altered-bound mutant ------------------------------

problem=
dest=$tmp/cut-disable-altered
stage_copy "$dest" || die_setup "cannot stage the disabled-altered copy"
replace_block "$dest/tools/newuidmap_differential.sh" \
  '  e2e_compile "$driver" "$copy" ||
    setup_error "cannot build the altered-bound mutant"' \
  '  e2e_compile "$driver" "$SOURCE_ARG/lib/idmapping.c" ||
    setup_error "cannot build the altered-bound mutant"' 0 ||
  die_setup "cannot make the altered-bound compile name the tracked unit"
run_pair "$dest/tools/newuidmap_differential.sh" "$tmp/cut-disable-altered" \
  --e2e --source "$SOURCE"
check_cut_run "$tmp/cut-disable-altered" '21 passed, 1 failed, 1 skipped' 21 1 1
out=$tmp/cut-disable-altered.1.out
check_fail_line "$out" \
  'FAIL e2e/control/altered-bound: missing or mismatched: e2e/e2e-upper-edge; unexpected: <none>; observed failures: 0'
check_control_pass "$out" swap-columns
check_control_pass "$out" weakened-predicate
if [ -n "$problem" ]; then
  fail_assertion 'A4 a disabled altered-bound mutant fails its control row' "$tmp/cut-disable-altered" \
    'exit 1, exactly e2e/control/altered-bound FAIL naming e2e/e2e-upper-edge with no unexpected or observed failure, the other two control rows PASS, twenty-one PASS e2e/ rows, last line "21 passed, 1 failed, 1 skipped"'
fi
pass_assertion 'A4 a disabled altered-bound mutant fails its control row'

# --- A5: the pinned unit and the copy discipline ------------------------

problem=
idmapping_after=$(idmapping_digest) ||
  add_problem "cannot digest the supplied tree's lib/idmapping.c after the runs"
if [ -n "$idmapping_after" ] && [ "$idmapping_after" != "$idmapping_before" ]; then
  add_problem "the supplied tree's lib/idmapping.c changed during the runs ($idmapping_before -> $idmapping_after)"
fi
for id in weakened-predicate altered-bound; do
  grep -Fxq -- "PASS e2e/control/$id" "$tmp/unmutated.1.out" ||
    add_problem "e2e/control/$id is not green in the unmutated run, so its copy verification was not observed"
done
if grep -Fq -- 'mutation verification failed' "$tmp/unmutated.1.out"; then
  add_problem "the unmutated run reports a failed copy verification"
fi
case $tmp in
  "$ROOT"/*)
    add_problem "the temporary work tree is inside the repository: $tmp"
    ;;
esac
if [ -n "$problem" ]; then
  fail_assertion 'A5 the pinned unit and the copy discipline hold' "$tmp/unmutated" \
    'the supplied lib/idmapping.c sha256 identical before and after, the two copied-unit control rows green in the unmutated run with no failed copy verification, and the work copies outside the repository'
fi
pass_assertion 'A5 the pinned unit and the copy discipline hold'

# --- A6: invariants -----------------------------------------------------

problem=
run_pair "$TOOL" "$tmp/composite-bare"
check_stability "$tmp/composite-bare"
out=$tmp/composite-bare.1.out
[ "$STATUS1" -eq 0 ] || add_problem "bare composite: exit $STATUS1 instead of 0"
if [ "$(grep -Ec '^(PASS|FAIL|SKIP) e2e/' "$out" || true)" -ne 0 ]; then
  add_problem "bare composite: stdout carries an e2e/ row"
fi
check_summary "$out" '13 passed, 0 failed, 0 skipped'

run_pair "$TOOL" "$tmp/composite-source" --source "$SOURCE"
check_stability "$tmp/composite-source"
out=$tmp/composite-source.1.out
[ "$STATUS1" -eq 0 ] || add_problem "source composite: exit $STATUS1 instead of 0"
if [ "$(grep -Ec '^(PASS|FAIL|SKIP) e2e/' "$out" || true)" -ne 0 ]; then
  add_problem "source composite: stdout carries an e2e/ row"
fi
check_summary "$out" '41 passed, 0 failed, 2 skipped'

if [ -n "$problem" ]; then
  fail_assertion 'A6 the no-mode composites never reach the e2e rows' "$tmp/composite-bare" \
    'exit 0 with "13 passed, 0 failed, 0 skipped" and "41 passed, 0 failed, 2 skipped", no e2e/ row in either'
fi

problem=
if [ "$UNSTABLE" -ne 0 ]; then
  add_problem "a run pair's stdout or exit status was not stable"
fi
if ! footprint_guard; then
  add_problem "the tool, the driver, a tracked fixture or a pin input changed during the run"
fi
if [ "$GIT_WORKTREE" -eq 1 ]; then
  status_after=$(git_status) ||
    add_problem "cannot read git status again"
  if [ "$status_after" != "$status_before" ]; then
    add_problem "git status --porcelain changed during the run"
  fi
fi
if [ -n "$problem" ]; then
  printf 'FAIL S9 A6 invariants hold: %s\n' "$problem"
  printf '  temporary copies were kept under: %s\n' "$tmp"
  exit 1
fi

# The work tree is removed when every assertion holds, and its absence is the
# observation that the temporary trees did not outlive the run.
if ! rm -rf -- "$tmp" || [ -e "$tmp" ]; then
  printf 'FAIL S9 A6 invariants hold: the temporary tree %s could not be removed\n' "$tmp"
  exit 1
fi
tmp=
pass_assertion 'A6 invariants hold'

printf '%d passed, 0 failed\n' "$PASSES"
exit 0
