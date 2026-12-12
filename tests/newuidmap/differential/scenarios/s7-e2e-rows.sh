#!/usr/bin/env bash
# usage: bash tests/newuidmap/differential/scenarios/s7-e2e-rows.sh
#
# Behavior contract for the end-to-end rows gate
#   bash tools/newuidmap_differential.sh --e2e --source DIR [--trace EXE]
# The check validates the tracked corpus and trace, builds the observation
# driver against the pinned tree, compares the driver's per-case request
# observations with the tracked trace, reports the profile and transcription
# sites, and, when a trace executable is supplied, requires its protocol to
# equal the tracked trace byte for byte. It prints one PASS/FAIL/SKIP row per
# unit followed by a "<passed> passed, <failed> failed, <skipped> skipped"
# line.
#
# The contract observes the command's stdout, stderr and exit status only. The
# unmutated runs and the two no-mode composites drive the real tool at the
# repository root, read only. Each cut stages a copy tree (the tool, the
# observation driver, the six tracked fixtures, the pin tool and its two
# tables) under mktemp -d and drives it there with the real source tree, so the
# tracked files are never written. The tool, the driver, the six fixtures, the
# pin tables and the pin tool are digested before and after the run and must be
# byte-identical; a changed digest is reported on stderr and exits 2 rather
# than counting as an assertion. Where the repository root is a git work tree,
# `git status --porcelain` is compared before and after in the same way.
#
# The mode is new: a harness at the revision before the slice does not know
# --e2e. The capability probe below runs the tool's --help and reports an
# absent mode as a prerequisite-blocked exit 2 with a named diagnostic, so the
# pre-slice observation is never a silent pass.
#
# A1  Unmutated: exit 0; exactly twenty-two "PASS e2e/..." rows in the order
#     cases-schema, cases-ids, trace-schema, trace-coverage, trace-bytes,
#     trace-extent, trace-failures, profile, sites, then the eight case rows in
#     the trace's request order, then alloc, writeerr, control/swap-columns,
#     control/weakened-predicate and control/altered-bound; the single SKIP row
#     "SKIP e2e/trace: no --trace supplied"; last line exactly
#     "22 passed, 0 failed, 1 skipped", equal to the counts recomputed from
#     the printed rows.
# A2  Byte cut C1: with the driver's seprintf arguments swapped, exit 1;
#     exactly nine FAIL rows, e2e/e2e-distinct, e2e/e2e-hex, e2e/e2e-max,
#     e2e/e2e-two-rows, e2e/e2e-upper-edge and e2e/writeerr each with its
#     exact "expected bytes ..." detail (the write record carries
#     e2e-distinct's bytes), plus the three control rows, whose
#     unmutated-green precondition fails against the swapped base driver and
#     lists the six observed ids; thirteen PASS e2e/ rows; the SKIP row; last
#     line exactly "13 passed, 9 failed, 1 skipped".
# A3  Rejection cut C2: with the request rejection output formatted as an
#     accepted observation, exit 1; exactly e2e/e2e-count-zero and
#     e2e/e2e-syntax FAIL with detail "expected outcome rejected, observed ok",
#     and the three control rows fail the same precondition listing those two
#     ids; the mandated write rejection line is untouched; seventeen PASS e2e/
#     rows; the SKIP row; last line exactly
#     "17 passed, 5 failed, 1 skipped".
# A4  Trace route: four generated doubles. A protocol-only double and a
#     protocol-plus-stderr-log double each make e2e/trace PASS with the exact
#     "23 passed, 0 failed, 0 skipped"; a double with one extra stdout line
#     fails e2e/trace with detail "trace output differs from
#     tests/newuidmap/differential/e2e.trace.tsv", and a double exiting 3 fails
#     it with detail "trace executable exited non-zero"; each failing run is
#     exactly "22 passed, 1 failed, 0 skipped" with exit 1.
# A5  Sites cut C3: with one comment line carrying the format literal again,
#     exit 1; exactly e2e/sites FAIL with detail "transcription site occurs 2
#     times in tests/newuidmap/differential/e2e.c: "%lu %lu %lu\n""; the three
#     control rows stay green because the appended comment changes no
#     behaviour; twenty-one PASS e2e/ rows; the SKIP row; last line exactly
#     "21 passed, 1 failed, 1 skipped".
# A6  Boundary conditions: a copy without e2e.cases.tsv and a copy without
#     e2e.trace.tsv each exit 2 under --e2e with no PASS, FAIL or SKIP row and
#     no summary line, and carry "cannot read fixture file: <the affected
#     path>" on stderr; the two no-mode composites at the real root print
#     exactly "13 passed, 0 failed, 0 skipped" and "41 passed, 0 failed, 2
#     skipped" with no e2e/ row. Every run is performed twice with
#     byte-identical stdout and the same exit status (stderr too for the setup
#     errors); the tracked footprint is byte-identical before and after; git
#     status is unchanged where the root is a git work tree. Temporary trees
#     live under mktemp -d and are removed when every assertion holds.
#
# Exit status: 0 when every assertion held, 1 at the first unmet assertion
# (with the observed and expected rows printed), 2 for the contract's own usage
# or setup errors, including an unreadable or changed tracked input and a
# harness that does not implement --e2e.

export LC_ALL=C
export TZ=UTC

PROG=s7-e2e-rows.sh

usage() {
  cat <<'EOF'
usage: bash tests/newuidmap/differential/scenarios/s7-e2e-rows.sh

Observes the end-to-end rows gate of tools/newuidmap_differential.sh at the
command line, at the repository root and in temporary copies of the tool, the
observation driver, the six tracked fixtures and the pin inputs.

Prints PASS S7 <assertion> or FAIL S7 <assertion>: <problems> for the six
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

tmp=$(mktemp -d "${TMPDIR:-/tmp}/newuidmap-s7.XXXXXX") ||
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
  local out=$1.1.out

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
}

check_failing_run() { # BASE SUMMARY PASS_COUNT FAIL_COUNT SKIP_COUNT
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
  printf 'FAIL S7 %s: %s\n' "$1" "$problem"
  printf '  expected: %s\n' "$3"
  printf '  observed exit statuses: %d and %d\n' "$STATUS1" "$STATUS2"
  show_run "$2"
  printf '  temporary copies were kept under: %s\n' "$tmp"
  exit 1
}

pass_assertion() { # LABEL
  printf 'PASS S7 %s\n' "$1"
  PASSES=$((PASSES + 1))
}

# --- cut helpers --------------------------------------------------------

# Replace exactly one occurrence of a literal fragment inside a disposable
# copy, and verify the result: one line rewritten, the old fragment gone, the
# new fragment present NEW_COUNT times (default 1), and the line count
# unchanged. The swapped-column cut lands on the #else arm of the driver's
# format switch, so its rewritten line carries the same text as the mutant
# arm's line and the new fragment is expected twice. The fragment passes
# through the environment so that backslashes are taken literally.
rewrite_fragment() { # FILE OLD NEW [NEW_COUNT]
  local file=$1 old=$2 new=$3 want=${4:-1} before after

  before=$(wc -l < "$file") || return 1
  OLD=$old NEW=$new awk '
    {
      i = index($0, ENVIRON["OLD"])
      if (i > 0) {
        print substr($0, 1, i - 1) ENVIRON["NEW"] \
          substr($0, i + length(ENVIRON["OLD"]))
        n++
      } else {
        print
      }
    }
    END { if (n != 1) exit 1 }
  ' "$file" >"$file.mut" || { rm -f -- "$file.mut"; return 1; }
  mv -- "$file.mut" "$file" || return 1
  after=$(wc -l < "$file") || return 1
  [ "$before" -eq "$after" ] || return 1
  [ "$(grep -Fc -- "$old" "$file" || true)" -eq 0 ] || return 1
  [ "$(grep -Fc -- "$new" "$file" || true)" -eq "$want" ]
}

append_line() { # FILE LINE
  local file=$1 before after

  before=$(wc -l < "$file") || return 1
  printf '%s\n' "$2" >> "$file" || return 1
  after=$(wc -l < "$file") || return 1
  [ $((before + 1)) -eq "$after" ] || return 1
  [ "$(grep -Fxc -- "$2" "$file" || true)" -eq 1 ]
}

literal_count() { # FILE LITERAL
  local n

  n=$(grep -F -o -- "$2" "$1" | wc -l | tr -d ' ')
  printf '%s\n' "${n:-0}"
}

# The protocol doubles are temporary executables, never Lean: each answers the
# argv the harness passes and prints the tracked trace on stdout.
make_trace_doubles() { # DIR REF
  local dir=$1 ref=$2 name

  mkdir -p -- "$dir" || return 1
  cat >"$dir/protocol-only.sh" <<EOF || return 1
#!/usr/bin/env bash
cat '$ref'
EOF
  cat >"$dir/protocol-stderr.sh" <<EOF || return 1
#!/usr/bin/env bash
cat '$ref'
printf 'trace: build log line\n' >&2
EOF
  cat >"$dir/extra-stdout.sh" <<EOF || return 1
#!/usr/bin/env bash
cat '$ref'
printf 'trace\tnote\n'
EOF
  cat >"$dir/exit-3.sh" <<EOF || return 1
#!/usr/bin/env bash
cat '$ref'
exit 3
EOF
  for name in protocol-only protocol-stderr extra-stdout exit-3; do
    chmod +x -- "$dir/$name.sh" || return 1
  done
}

# --- A1: the unmutated rows ---------------------------------------------

problem=
run_pair "$TOOL" "$tmp/unmutated" --e2e --source "$SOURCE"
check_green_e2e "$tmp/unmutated"

if [ -n "$problem" ]; then
  fail_assertion 'A1 unmutated rows are green' "$tmp/unmutated" \
    'exit 0, the twenty-two PASS e2e/ rows in order, the SKIP row for e2e/trace, last line "22 passed, 0 failed, 1 skipped"'
fi
pass_assertion 'A1 unmutated rows are green'

# --- A2: the swapped-column cut -----------------------------------------

# The staged control proves the copy tree is faithful before any cut: the
# first cut's failure set is only meaningful against a green copy.
problem=
dest=$tmp/a2-control
stage_copy "$dest" || die_setup "cannot stage the A2 control copy"
run_pair "$dest/tools/newuidmap_differential.sh" "$tmp/a2-control" \
  --e2e --source "$SOURCE"
check_green_e2e "$tmp/a2-control"
if [ -n "$problem" ]; then
  fail_assertion 'A2 swapped columns fail exactly six case rows and the three controls' "$tmp/a2-control" \
    'the unmutated control copy is green before any cut'
fi

problem=
dest=$tmp/cut-c1
stage_copy "$dest" || die_setup "cannot stage the C1 copy"
rewrite_fragment "$dest/$E2E_C_REL" \
  'mappings[k].upper, mappings[k].lower,' \
  'mappings[k].lower, mappings[k].upper,' 2 ||
  die_setup "cannot swap the seprintf columns in the driver copy"
run_pair "$dest/tools/newuidmap_differential.sh" "$tmp/cut-c1" \
  --e2e --source "$SOURCE"
check_failing_run "$tmp/cut-c1" '13 passed, 9 failed, 1 skipped' 13 9 1
out=$tmp/cut-c1.1.out
check_fail_line "$out" 'FAIL e2e/e2e-distinct: expected bytes 31323334352036373820390a, observed 36373820313233343520390a'
check_fail_line "$out" 'FAIL e2e/e2e-hex: expected bytes 3136203020310a, observed 3020313620310a'
check_fail_line "$out" 'FAIL e2e/e2e-two-rows: expected bytes 31203220330a34303030203520360a, observed 32203120330a35203430303020360a'
check_fail_line "$out" 'FAIL e2e/e2e-max: expected bytes 34323934393637323933203432393439363732393420310a, observed 34323934393637323934203432393439363732393320310a'
check_fail_line "$out" 'FAIL e2e/e2e-upper-edge: expected bytes 34323934393637323934203020310a, observed 30203432393439363732393420310a'
check_fail_line "$out" 'FAIL e2e/writeerr: expected bytes 31323334352036373820390a, observed 36373820313233343520390a'
CONTROL_C1_DETAIL='the unmutated driver did not compare green against tests/newuidmap/differential/e2e.trace.tsv (e2e/e2e-distinct e2e/e2e-hex e2e/e2e-max e2e/e2e-two-rows e2e/e2e-upper-edge e2e/writeerr)'
check_fail_line "$out" "FAIL e2e/control/swap-columns: $CONTROL_C1_DETAIL"
check_fail_line "$out" "FAIL e2e/control/weakened-predicate: $CONTROL_C1_DETAIL"
check_fail_line "$out" "FAIL e2e/control/altered-bound: $CONTROL_C1_DETAIL"
if [ -n "$problem" ]; then
  fail_assertion 'A2 swapped columns fail exactly six case rows and the three controls' "$tmp/cut-c1" \
    'exit 1, the six named FAIL rows with their expected-bytes details, the three control rows failing their unmutated-green precondition with the six observed ids, thirteen PASS e2e/ rows, the SKIP row, last line "13 passed, 9 failed, 1 skipped"'
fi
pass_assertion 'A2 swapped columns fail exactly six case rows and the three controls'

# --- A3: the rejection-output cut ---------------------------------------

problem=
dest=$tmp/cut-c2
stage_copy "$dest" || die_setup "cannot stage the C2 copy"
rewrite_fragment "$dest/$E2E_C_REL" \
  'request\t%s\trejected\t-\t-\t-' \
  'request\t%s\tok\t30\t1\t67' ||
  die_setup "cannot rewrite the rejection output in the driver copy"
run_pair "$dest/tools/newuidmap_differential.sh" "$tmp/cut-c2" \
  --e2e --source "$SOURCE"
check_failing_run "$tmp/cut-c2" '17 passed, 5 failed, 1 skipped' 17 5 1
out=$tmp/cut-c2.1.out
check_fail_line "$out" 'FAIL e2e/e2e-count-zero: expected outcome rejected, observed ok'
check_fail_line "$out" 'FAIL e2e/e2e-syntax: expected outcome rejected, observed ok'
CONTROL_C2_DETAIL='the unmutated driver did not compare green against tests/newuidmap/differential/e2e.trace.tsv (e2e/e2e-count-zero e2e/e2e-syntax)'
check_fail_line "$out" "FAIL e2e/control/swap-columns: $CONTROL_C2_DETAIL"
check_fail_line "$out" "FAIL e2e/control/weakened-predicate: $CONTROL_C2_DETAIL"
check_fail_line "$out" "FAIL e2e/control/altered-bound: $CONTROL_C2_DETAIL"
if [ -n "$problem" ]; then
  fail_assertion 'A3 a rejection reported as acceptance fails both rejection rows' "$tmp/cut-c2" \
    'exit 1, e2e/e2e-count-zero and e2e/e2e-syntax FAIL with "expected outcome rejected, observed ok", the three control rows failing the same precondition with those ids, seventeen PASS e2e/ rows, last line "17 passed, 5 failed, 1 skipped"'
fi
pass_assertion 'A3 a rejection reported as acceptance fails both rejection rows'

# --- A4: the trace route ------------------------------------------------

problem=
make_trace_doubles "$tmp/doubles" "$ROOT/$E2E_TRACE_REL" ||
  die_setup "cannot generate the trace doubles"

run_pair "$TOOL" "$tmp/trace-protocol" \
  --e2e --source "$SOURCE" --trace "$tmp/doubles/protocol-only.sh"
check_stability "$tmp/trace-protocol"
out=$tmp/trace-protocol.1.out
[ "$STATUS1" -eq 0 ] || add_problem "protocol-only: exit $STATUS1 instead of 0"
if [ "$(count_rows '^PASS e2e/' "$out")" -ne 23 ]; then
  add_problem "protocol-only: $(count_rows '^PASS e2e/' "$out") PASS e2e/... row(s) instead of 23"
fi
if [ "$(count_rows '^FAIL ' "$out")" -ne 0 ]; then
  add_problem "protocol-only: $(count_rows '^FAIL ' "$out") FAIL row(s) instead of 0"
fi
if [ "$(count_rows '^SKIP ' "$out")" -ne 0 ]; then
  add_problem "protocol-only: $(count_rows '^SKIP ' "$out") SKIP row(s) instead of 0"
fi
grep -Fxq -- 'PASS e2e/trace' "$out" ||
  add_problem "protocol-only: no PASS row for e2e/trace"
check_summary "$out" '23 passed, 0 failed, 0 skipped'

run_pair "$TOOL" "$tmp/trace-stderr" \
  --e2e --source "$SOURCE" --trace "$tmp/doubles/protocol-stderr.sh"
check_stability "$tmp/trace-stderr"
out=$tmp/trace-stderr.1.out
[ "$STATUS1" -eq 0 ] || add_problem "protocol with stderr log: exit $STATUS1 instead of 0"
if [ "$(count_rows '^PASS e2e/' "$out")" -ne 23 ]; then
  add_problem "protocol with stderr log: $(count_rows '^PASS e2e/' "$out") PASS e2e/... row(s) instead of 23"
fi
if [ "$(count_rows '^FAIL ' "$out")" -ne 0 ]; then
  add_problem "protocol with stderr log: $(count_rows '^FAIL ' "$out") FAIL row(s) instead of 0"
fi
if [ "$(count_rows '^SKIP ' "$out")" -ne 0 ]; then
  add_problem "protocol with stderr log: $(count_rows '^SKIP ' "$out") SKIP row(s) instead of 0"
fi
grep -Fxq -- 'PASS e2e/trace' "$out" ||
  add_problem "protocol with stderr log: no PASS row for e2e/trace"
check_summary "$out" '23 passed, 0 failed, 0 skipped'

if [ -n "$problem" ]; then
  fail_assertion 'A4 a matching trace executable passes the trace row' "$tmp/trace-protocol" \
    'exit 0, twenty-three PASS e2e/ rows including e2e/trace, no SKIP row, last line "23 passed, 0 failed, 0 skipped"'
fi

problem=
run_pair "$TOOL" "$tmp/trace-extra" \
  --e2e --source "$SOURCE" --trace "$tmp/doubles/extra-stdout.sh"
check_failing_run "$tmp/trace-extra" '22 passed, 1 failed, 0 skipped' 22 1 0
check_fail_line "$tmp/trace-extra.1.out" \
  "FAIL e2e/trace: trace output differs from $E2E_TRACE_REL"

run_pair "$TOOL" "$tmp/trace-exit3" \
  --e2e --source "$SOURCE" --trace "$tmp/doubles/exit-3.sh"
check_failing_run "$tmp/trace-exit3" '22 passed, 1 failed, 0 skipped' 22 1 0
check_fail_line "$tmp/trace-exit3.1.out" \
  'FAIL e2e/trace: trace executable exited non-zero'

if [ -n "$problem" ]; then
  fail_assertion 'A4 a diverging trace executable fails the trace row' "$tmp/trace-extra" \
    'exit 1, one FAIL e2e/trace row naming the byte difference or the non-zero exit, twenty-two PASS e2e/ rows, last line "22 passed, 1 failed, 0 skipped"'
fi
pass_assertion 'A4 the trace route is pinned by the protocol doubles'

# --- A5: the duplicated-literal cut -------------------------------------

problem=
dest=$tmp/cut-c3
stage_copy "$dest" || die_setup "cannot stage the C3 copy"
append_line "$dest/$E2E_C_REL" '/* transcribed again: "%lu %lu %lu\n" */' ||
  die_setup "cannot append the duplicated format literal to the driver copy"
[ "$(literal_count "$dest/$E2E_C_REL" '"%lu %lu %lu\n"')" -eq 2 ] ||
  die_setup "the duplicated format literal does not occur twice after the cut"
run_pair "$dest/tools/newuidmap_differential.sh" "$tmp/cut-c3" \
  --e2e --source "$SOURCE"
check_failing_run "$tmp/cut-c3" '21 passed, 1 failed, 1 skipped' 21 1 1
check_fail_line "$tmp/cut-c3.1.out" \
  "FAIL e2e/sites: transcription site occurs 2 times in $E2E_C_REL: \"%lu %lu %lu\\n\""
if [ -n "$problem" ]; then
  fail_assertion 'A5 a duplicated format literal fails the sites row' "$tmp/cut-c3" \
    'exit 1, one FAIL e2e/sites row naming the twice-seen format literal, twenty-one PASS e2e/ rows with the three control rows green, last line "21 passed, 1 failed, 1 skipped"'
fi
pass_assertion 'A5 a duplicated format literal fails the sites row'

# --- A6: boundary conditions and invariants -----------------------------

problem=
dest=$tmp/missing-cases
stage_copy "$dest" || die_setup "cannot stage the missing-cases copy"
rm -f -- "$dest/$E2E_CASES_REL" ||
  die_setup "cannot remove e2e.cases.tsv from the copy"
run_pair "$dest/tools/newuidmap_differential.sh" "$tmp/missing-cases" \
  --e2e --source "$SOURCE"
check_stability "$tmp/missing-cases" stderr
check_setup_error "$tmp/missing-cases" "$E2E_CASES_REL"

dest=$tmp/missing-trace
stage_copy "$dest" || die_setup "cannot stage the missing-trace copy"
rm -f -- "$dest/$E2E_TRACE_REL" ||
  die_setup "cannot remove e2e.trace.tsv from the copy"
run_pair "$dest/tools/newuidmap_differential.sh" "$tmp/missing-trace" \
  --e2e --source "$SOURCE"
check_stability "$tmp/missing-trace" stderr
check_setup_error "$tmp/missing-trace" "$E2E_TRACE_REL"

if [ -n "$problem" ]; then
  fail_assertion 'A6 an unreadable e2e fixture is a setup error' "$tmp/missing-cases" \
    'exit 2, no PASS, FAIL or SKIP row and no summary line on stdout, stderr carrying "cannot read fixture file: <the affected path>"'
fi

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
  printf 'FAIL S7 A6 boundary conditions and tracked inputs are unchanged: %s\n' "$problem"
  printf '  temporary copies were kept under: %s\n' "$tmp"
  exit 1
fi
pass_assertion 'A6 boundary conditions and tracked inputs are unchanged'

printf '%d passed, 0 failed\n' "$PASSES"
exit 0
