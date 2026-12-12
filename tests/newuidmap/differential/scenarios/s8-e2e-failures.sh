#!/usr/bin/env bash
# usage: bash tests/newuidmap/differential/scenarios/s8-e2e-failures.sh
#
# Behavior contract for the end-to-end failure outcomes
#   bash tools/newuidmap_differential.sh --e2e --source DIR
# The check validates the tracked corpus and trace, builds the observation
# driver against the pinned tree, compares the driver's per-case request
# observations with the tracked trace, and requires the two failure rows: the
# alloc action dies at 13 with the model's extent under the wrapped allocator,
# and the write action hands a non-negative, never-writable descriptor to the
# supplied tree's write_full, which returns -1 with the traced bytes. It then
# rebuilds the command in a temporary copy with one failure mode removed each
# -- the allocator wrap dropped, the write target opened writable for that one
# row -- requiring each cut to fail exactly its own row. It prints one
# PASS/FAIL/SKIP row per unit followed by a
# "<passed> passed, <failed> failed, <skipped> skipped" line.
#
# The contract observes the command's stdout, stderr and exit status only, and
# reads the supplied tree's lib/idmapping.c without writing it. Each cut stages
# a copy of the tool, the observation driver, the six tracked fixtures, the pin
# tool and its two tables under mktemp -d and drives it there with the real
# source tree, so the tracked files are never written. The tool, the driver,
# the six fixtures, the pin tables and the pin tool are digested before and
# after the run and must be byte-identical; a changed digest is reported on
# stderr and exits 2 rather than counting as an assertion. Where the repository
# root is a git work tree, `git status --porcelain` is compared before and
# after in the same way.
#
# The two failure rows are new to this mode: a harness at the revision before
# the failure outcomes exist prints seventeen rows and neither row. The
# capability probe below runs the tool's --help and reports an absent mode as a
# prerequisite-blocked exit 2 with a named diagnostic, so the earlier
# observation is never a silent pass.
#
# A1  Unmutated: exit 0; exactly twenty-two "PASS e2e/..." rows in the order
#     cases-schema, cases-ids, trace-schema, trace-coverage, trace-bytes,
#     trace-extent, trace-failures, profile, sites, then the eight case rows in
#     the trace's request order, then alloc, writeerr, control/swap-columns,
#     control/weakened-predicate and control/altered-bound; the single SKIP row
#     "SKIP e2e/trace: no --trace supplied"; last line exactly
#     "22 passed, 0 failed, 1 skipped", equal to the counts recomputed from
#     the printed rows; both runs byte-identical. e2e/alloc PASS means the
#     driver exited 13 with the model's extent, and e2e/writeerr PASS means the
#     driver built the traced bytes and passed a non-negative descriptor whose
#     write_full returned -1.
# A2  Alloc cut: in a copy, the harness's e2e_compile loses the
#     -Wl,--wrap=reallocarray flag (one line fewer) and the driver's wrapped
#     allocator falls through to the real reallocarray, so the alloc action's
#     allocation succeeds, prints the extent and exits 0. Exit 1; exactly
#     e2e/alloc FAILs with "expected exit 13, observed 0 with extent 67"; the
#     other twenty-one rows PASS, including e2e/writeerr and the three control
#     rows; twenty-one PASS e2e/ rows; the SKIP row; last line exactly
#     "21 passed, 1 failed, 1 skipped"; both runs byte-identical.
# A3  Write cut, scoped to the write row: in a copy, cmd_write opens
#     /dev/null O_WRONLY when E2E_WRITE_WRITABLE is set and O_RDONLY otherwise,
#     and only the copied harness's run_e2e_writeerr invocation sets that
#     variable; the controls' write comparison does not set it, so their
#     unmutated-good precondition still sees -1. Exit 1; exactly e2e/writeerr
#     FAILs with "expected outcome writeError (res -1), observed res 0"; the
#     other twenty-one rows PASS, including e2e/alloc and the three control
#     rows; twenty-one PASS e2e/ rows; the SKIP row; last line exactly
#     "21 passed, 1 failed, 1 skipped"; both runs byte-identical. A blanket
#     O_RDONLY -> O_WRONLY change is not the cut: it would also redden the
#     controls' precondition.
# A4  Invariants: every run is performed twice with byte-identical stdout and
#     the same exit status; the supplied tree's lib/idmapping.c sha256 is
#     identical before and after every run; the tool, the driver, the six
#     fixtures, the pin tables and the pin tool are byte-identical before and
#     after; git status is unchanged where the root is a git work tree; the two
#     no-mode composites print exactly "13 passed, 0 failed, 0 skipped" and
#     "41 passed, 0 failed, 2 skipped" with no e2e/ row; the temporary tree is
#     removed.
#
# Exit status: 0 when every assertion held, 1 at the first unmet assertion
# (with the observed and expected rows printed), 2 for the contract's own usage
# or setup errors, including an unreadable or changed tracked input and a
# harness that does not implement --e2e.

export LC_ALL=C
export TZ=UTC

PROG=s8-e2e-failures.sh

usage() {
  cat <<'EOF'
usage: bash tests/newuidmap/differential/scenarios/s8-e2e-failures.sh

Observes the end-to-end allocation-failure and write-error outcomes of
tools/newuidmap_differential.sh at the command line, at the repository root,
and in temporary copies of the tool, the observation driver, the six tracked
fixtures and the pin inputs, with one failure mode removed per copy.

Prints PASS S8 <assertion> or FAIL S8 <assertion>: <problems> for the four
assertions, then "4 passed, 0 failed". Exits 0 when every assertion held, 1 at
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

tmp=$(mktemp -d "${TMPDIR:-/tmp}/newuidmap-s8.XXXXXX") ||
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
  printf 'FAIL S8 %s: %s\n' "$1" "$problem"
  printf '  expected: %s\n' "$3"
  printf '  observed exit statuses: %d and %d\n' "$STATUS1" "$STATUS2"
  show_run "$2"
  printf '  temporary copies were kept under: %s\n' "$tmp"
  exit 1
}

pass_assertion() { # LABEL
  printf 'PASS S8 %s\n' "$1"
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

# The unmutated run: every row green, both failure rows included, and the
# single SKIP.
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

check_summary_and_counts() { # BASE SUMMARY PASS_COUNT FAIL_COUNT SKIP_COUNT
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

# Exactly the named row fails: the other twenty-one PASS rows, in order, and
# one FAIL row carrying the expected detail.
check_single_row_cut() { # FILE FAILED_ID
  local out=$1 failed=$2 row i got=() want=()

  mapfile -t got < <(grep '^PASS ' "$out")
  for row in "${EXPECTED_ROWS[@]}"; do
    [ "$row" = "$failed" ] || want+=("PASS $row")
  done
  if [ "${#got[@]}" -ne "${#want[@]}" ]; then
    add_problem "the green rows are ${#got[@]} instead of ${#want[@]}"
  fi
  for i in "${!want[@]}"; do
    [ "$i" -lt "${#got[@]}" ] || break
    if [ "${got[$i]}" != "${want[$i]}" ]; then
      add_problem "green row $((i + 1)) is '${got[$i]}' instead of '${want[$i]}'"
    fi
  done
}

# --- cut helper ---------------------------------------------------------

# Replace exactly one occurrence of a literal block inside a disposable copy,
# and verify the result: the block occurs once beforehand, the line count
# changes by LINE_DELTA (-1 for a dropped line, 0 for a substitution), the old
# block is gone and, when the replacement is not empty, the new one is present
# exactly once. The blocks travel through the environment so that backslashes
# and dollar signs are taken literally.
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
      if (ENVIRON["NEW"] == "") m = 0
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
  if [ -n "$new" ]; then
    [ "$(count_block "$file" "$new")" -eq 1 ] || return 1
  fi
  return 0
}

# --- A1: the unmutated rows ---------------------------------------------

problem=
run_pair "$TOOL" "$tmp/unmutated" --e2e --source "$SOURCE"
check_green_e2e "$tmp/unmutated"

if [ -n "$problem" ]; then
  fail_assertion 'A1 the failure rows are green in the unmutated run' "$tmp/unmutated" \
    'exit 0, the twenty-two PASS e2e/ rows in order including e2e/alloc and e2e/writeerr, the SKIP row for e2e/trace, last line "22 passed, 0 failed, 1 skipped", both runs identical'
fi
pass_assertion 'A1 the failure rows are green in the unmutated run'

# --- A2: the alloc wrap removed -----------------------------------------

# With -Wl,--wrap=reallocarray dropped, the driver's wrapped allocator falls
# through to the real reallocarray: the extent-sized allocation succeeds, the
# action prints its observation and returns 0. The driver's __real reference
# is what the wrap flag resolves, so the copy names the real function directly;
# without that the link would fail rather than observe the outcome.
problem=
dest=$tmp/cut-alloc
stage_copy "$dest" || die_setup "cannot stage the alloc copy"
replace_block "$dest/tools/newuidmap_differential.sh" \
  '      -Wl,--wrap=reallocarray \' '' -1 ||
  die_setup "cannot drop the allocator wrap from the harness copy"
replace_block "$dest/$E2E_C_REL" \
  '	return __real_reallocarray(ptr, nmemb, size);' \
  '	return reallocarray(ptr, nmemb, size);' 0 ||
  die_setup "cannot name the real allocator in the driver copy"
if grep -Fq -- '--wrap=reallocarray' "$dest/tools/newuidmap_differential.sh"; then
  die_setup "the allocator wrap flag survived the cut"
fi
run_pair "$dest/tools/newuidmap_differential.sh" "$tmp/cut-alloc" \
  --e2e --source "$SOURCE"
check_summary_and_counts "$tmp/cut-alloc" '21 passed, 1 failed, 1 skipped' 21 1 1
out=$tmp/cut-alloc.1.out
check_fail_line "$out" \
  'FAIL e2e/alloc: expected exit 13, observed 0 with extent 67'
check_single_row_cut "$out" e2e/alloc
check_control_pass "$out" swap-columns
check_control_pass "$out" weakened-predicate
check_control_pass "$out" altered-bound
if [ -n "$problem" ]; then
  fail_assertion 'A2 a removable allocation failure fails its row' "$tmp/cut-alloc" \
    'exit 1, exactly e2e/alloc FAIL with "expected exit 13, observed 0 with extent 67", the other twenty-one rows PASS including e2e/writeerr and the three control rows, last line "21 passed, 1 failed, 1 skipped", both runs identical'
fi
pass_assertion 'A2 a removable allocation failure fails its row'

# --- A3: the write target opened writable for that row -------------------

# The copy's cmd_write opens /dev/null O_WRONLY only when E2E_WRITE_WRITABLE is
# set, and only the run_e2e_writeerr invocation sets it. The controls' write
# comparison keeps the variable unset, so their unmutated-good precondition
# still sees write_full's -1 and the three control rows stay green.
problem=
dest=$tmp/cut-write
stage_copy "$dest" || die_setup "cannot stage the write copy"
replace_block "$dest/$E2E_C_REL" \
  '	fd = open("/dev/null", O_RDONLY);' \
  '	fd = open("/dev/null",
	    getenv("E2E_WRITE_WRITABLE") ? O_WRONLY : O_RDONLY);' 1 ||
  die_setup "cannot make the write target conditional in the driver copy"
replace_block "$dest/tools/newuidmap_differential.sh" \
  '  "$E2E_DRIVER" write "$ROOT/$E2E_CASES_REL" "$id" \' \
  '  E2E_WRITE_WRITABLE=1 "$E2E_DRIVER" write "$ROOT/$E2E_CASES_REL" "$id" \' 0 ||
  die_setup "cannot scope the writable target to the write row in the harness copy"
if [ "$(grep -Fc -- 'E2E_WRITE_WRITABLE' "$dest/$E2E_C_REL")" -ne 1 ] ||
   [ "$(grep -Fc -- 'E2E_WRITE_WRITABLE' "$dest/tools/newuidmap_differential.sh")" -ne 1 ]; then
  die_setup "the write cut did not set the variable at exactly the driver and the one invocation"
fi
if [ "$(grep -Fc -- '  "$driver" write "$ROOT/$E2E_CASES_REL" "$E2E_TRACE_WRITE_CASE" \' \
    "$dest/tools/newuidmap_differential.sh")" -ne 1 ]; then
  die_setup "the write cut did not leave the controls' write invocation untouched"
fi
run_pair "$dest/tools/newuidmap_differential.sh" "$tmp/cut-write" \
  --e2e --source "$SOURCE"
check_summary_and_counts "$tmp/cut-write" '21 passed, 1 failed, 1 skipped' 21 1 1
out=$tmp/cut-write.1.out
check_fail_line "$out" \
  'FAIL e2e/writeerr: expected outcome writeError (res -1), observed res 0'
check_single_row_cut "$out" e2e/writeerr
check_control_pass "$out" swap-columns
check_control_pass "$out" weakened-predicate
check_control_pass "$out" altered-bound
if [ -n "$problem" ]; then
  fail_assertion 'A3 a writable write target fails its row' "$tmp/cut-write" \
    'exit 1, exactly e2e/writeerr FAIL with "expected outcome writeError (res -1), observed res 0", the other twenty-one rows PASS including e2e/alloc and the three control rows, last line "21 passed, 1 failed, 1 skipped", both runs identical'
fi
pass_assertion 'A3 a writable write target fails its row'

# --- A4: invariants -----------------------------------------------------

problem=
idmapping_after=$(idmapping_digest) ||
  add_problem "cannot digest the supplied tree's lib/idmapping.c after the runs"
if [ -n "$idmapping_after" ] && [ "$idmapping_after" != "$idmapping_before" ]; then
  add_problem "the supplied tree's lib/idmapping.c changed during the runs ($idmapping_before -> $idmapping_after)"
fi
case $tmp in
  "$ROOT"/*)
    add_problem "the temporary work tree is inside the repository: $tmp"
    ;;
esac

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
  printf 'FAIL S8 A4 invariants hold: %s\n' "$problem"
  printf '  temporary copies were kept under: %s\n' "$tmp"
  exit 1
fi

# The work tree is removed when every assertion holds, and its absence is the
# observation that the temporary trees did not outlive the run.
if ! rm -rf -- "$tmp" || [ -e "$tmp" ]; then
  printf 'FAIL S8 A4 invariants hold: the temporary tree %s could not be removed\n' "$tmp"
  exit 1
fi
tmp=
pass_assertion 'A4 invariants hold'

printf '%d passed, 0 failed\n' "$PASSES"
exit 0
