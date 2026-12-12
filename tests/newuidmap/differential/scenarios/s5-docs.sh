#!/usr/bin/env bash
# usage: bash tests/newuidmap/differential/scenarios/s5-docs.sh
#
# Behavior contract for the reader-facing page and its token check
#   bash tools/newuidmap_differential.sh --docs
# which requires each recorded token to appear literally in
# docs/planning/newuidmap-differential.md, prints one PASS row for the page and
# exits 0, and on a miss names the first missing token and exits 1.
#
# The contract observes the command's stdout, stderr and exit status only.
# Indexed inputs are read only: the four tracked fixtures and the page are
# digested before and after the run and must be byte-identical, and a changed
# or unreadable digest is a broken precondition reported on stderr with exit 2
# rather than counted as an assertion.
#
# A1  --docs: exit 0; exactly one PASS row, id "docs/tokens"; no FAIL and no
#     SKIP row; the last line is exactly "1 passed, 0 failed, 0 skipped" and
#     equal to the counts recomputed from the printed rows.
# A2  The check discriminates. In a throwaway copy tree, every occurrence of
#     the token "fmt-distinct" is removed from the copied page, with each
#     earlier token in the recorded order still present so the first missing
#     token is unambiguous; the copied tool's --docs exits 1 and prints exactly
#     one FAIL row, id "docs/tokens", detail exactly
#     "missing token in docs/planning/newuidmap-differential.md: fmt-distinct",
#     no PASS row and the summary "0 passed, 1 failed, 0 skipped". A copy of the
#     tool whose required-token array drops only that token passes over the
#     same scrubbed page (exit 0, PASS docs/tokens), so the real required list
#     is what rejects it. A copy tree holding the tool and no page prints the
#     unreadable-page row FAIL docs/tokens: cannot read
#     docs/planning/newuidmap-differential.md with the same zero-pass summary.
# A3  The composite runs the docs group last. With no arguments: exit 0, the
#     twelve fixtures rows plus "PASS docs/tokens", no FAIL and no SKIP row,
#     and a summary line equal to the recomputed counts. With --source DIR:
#     exit 0, the same docs row beside the fixtures, adapter, profile, conv,
#     fmt and control rows, exactly the two documented SKIP rows, no FAIL, and
#     a summary line equal to the recomputed counts. No total row count is
#     pinned beyond that recomputation, and in both runs the row immediately
#     before the summary line is "PASS docs/tokens", so the docs group's last
#     position is asserted rather than assumed.
# A4  Usage, determinism and invariants. --docs with --source, --reference or
#     --cc exits 2 naming the option and the mode; --docs twice is a duplicate
#     mode; --bogus is an unknown option; each prints no row and no summary and
#     names its diagnostic on stderr in both runs. Every run above is performed
#     twice and both runs print byte-identical stdout and stderr with the same
#     exit status. The four tracked fixtures and the page stay byte-identical,
#     and the repository's tracked-tree state is unchanged where the root is a
#     git work tree, a copy without one noting that on stderr and skipping only
#     that comparison.
#
# Temporary trees live under mktemp -d and are removed when every assertion
# holds. Exit status: 0 when every assertion held, 1 at the first unmet
# assertion (with the observed and expected rows printed), and 2 for the
# contract's own usage or setup errors.

export LC_ALL=C
export TZ=UTC

PROG=s5-docs.sh

usage() {
  cat <<'EOF'
usage: bash tests/newuidmap/differential/scenarios/s5-docs.sh

Observes the --docs mode of tools/newuidmap_differential.sh, and the docs
group of its composite run, from the repository root, against the pinned
source tree at /tmp/shadow-src.

Prints PASS S5 <assertion> or FAIL S5 <assertion>: <problems> for the four
assertions, then "4 passed, 0 failed". Exits 0 when every assertion held, 1 at
the first unmet assertion, and 2 for its own usage or setup errors, including
an absent pinned source tree, absent inputs, or indexed files that changed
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
[ -f "$TOOL" ] || die_setup "the harness is absent: $TOOL"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/newuidmap-s5.XXXXXX") ||
  die_setup "cannot create a temporary directory"

cleanup() {
  local status=$?

  if [ "$status" -eq 0 ] && [ -n "$tmp" ]; then
    rm -rf -- "$tmp"
  fi
}
trap cleanup EXIT

# --- capability probe ---------------------------------------------------

# The subject is the --docs mode. A tool whose help does not name it never
# reaches an assertion, so the run is prerequisite-blocked rather than a
# failed assertion.
PROBE_STATUS=0
(CDPATH= cd -- "$ROOT" && bash "$TOOL" --help) \
  >"$tmp/probe.out" 2>"$tmp/probe.err" || PROBE_STATUS=$?
if [ "$PROBE_STATUS" -ne 0 ]; then
  die_setup "the help invocation failed with exit $PROBE_STATUS (this run is prerequisite-blocked)"
fi
if ! grep -Fq -- '--docs' "$tmp/probe.out"; then
  die_setup "the --docs mode is absent from --help (this run is prerequisite-blocked)"
fi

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

[ -f "$ROOT/$DOCS_PAGE_REL" ] ||
  die_setup "the reader-facing page is absent: $ROOT/$DOCS_PAGE_REL (this run is prerequisite-blocked)"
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

# The required tokens in the recorded order. The first missing token is the
# first element a run does not find, so A2 relies on that order: it removes
# every occurrence of the ninth token and checks that each earlier one is
# still present in the scrubbed page.
DOCS_TOKENS=(
  'bash tools/newuidmap_differential.sh --fixtures'
  'bash tools/newuidmap_differential.sh --source "$SHADOW_SRC" --rows'
  'bash tools/newuidmap_differential.sh --source "$SHADOW_SRC" --controls'
  'bash tools/newuidmap_differential.sh --docs'
  'conversion.cases.tsv'
  'conversion.expected.tsv'
  'formatting.cases.tsv'
  'formatting.expected.tsv'
  'fmt-distinct'
  'conv-count-zero'
  'conv-upper-max'
  'SKIP'
)
SCRUB_TOKEN='fmt-distinct'
SCRUB_INDEX=8

# --- digests of the indexed inputs --------------------------------------

INDEXED_RELS=("${FIXTURE_RELS[@]}" "$DOCS_PAGE_REL")

digest_inputs() {
  (CDPATH= cd -- "$ROOT" && sha256sum -- "${INDEXED_RELS[@]}")
}

footprint_before=$(digest_inputs) ||
  die_setup "cannot digest the tracked fixtures and the page"

footprint_guard() {
  local now

  if ! now=$(digest_inputs); then
    printf '%s: cannot digest the tracked fixtures and the page\n' "$PROG" >&2
    return 1
  fi
  if [ "$now" != "$footprint_before" ]; then
    printf '%s: an indexed input changed during the run\n' "$PROG" >&2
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

PASSES=0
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
  if ! cmp -s -- "$1.1.err" "$1.2.err"; then
    add_problem "stderr differs between the two runs"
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
  printf '%s\n' "$last"
}

check_pass_row() { # FILE ID
  if ! grep -Fxq -- "PASS $2" "$1"; then
    add_problem "no PASS row with id '$2'"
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

check_docs_last() { # FILE
  local before

  before=$(tail -n 2 -- "$1" | head -n 1)
  [ "$before" = 'PASS docs/tokens' ] ||
    add_problem "the row before the summary is '$before' instead of 'PASS docs/tokens'"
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
  printf 'FAIL S5 %s: %s\n' "$label" "$problem"
  printf '  expected: %s\n' "$expected"
  printf '  observed %s\n' "$statuses"
  for base in "$@"; do
    show_run "$base"
  done
  printf '  temporary copies were kept under: %s\n' "$tmp"
  exit 1
}

pass_assertion() { # LABEL
  printf 'PASS S5 %s\n' "$1"
  PASSES=$((PASSES + 1))
}

# --- A1: --docs ---------------------------------------------------------

problem=
run_pair "$tmp/docs" "$ROOT" "$TOOL" --docs
check_stability "$tmp/docs"

out=$tmp/docs.1.out
[ "$STATUS1" -eq 0 ] || add_problem "exit $STATUS1 instead of 0"
if [ "$(count_rows '^PASS ' "$out")" -ne 1 ]; then
  add_problem "$(count_rows '^PASS ' "$out") PASS row(s) instead of 1"
fi
check_pass_row "$out" docs/tokens
check_no_fail_or_skip "$out"
last=$(check_summary "$out")
[ "$last" = '1 passed, 0 failed, 0 skipped' ] ||
  add_problem "last line '$last' instead of '1 passed, 0 failed, 0 skipped'"

if [ -n "$problem" ]; then
  fail_assertion '--docs' \
    'exit 0, exactly one PASS row with id docs/tokens, no FAIL and no SKIP row, last line exactly "1 passed, 0 failed, 0 skipped" and equal to the recomputed counts' \
    "exit statuses: $STATUS1 and $STATUS2" "$tmp/docs"
fi
pass_assertion '--docs'

# --- A2: the token check discriminates ----------------------------------

problem=

SCRUB=$tmp/scrub
SCRUB_TOOL=$SCRUB/tools/newuidmap_differential.sh
SCRUB_PAGE=$SCRUB/$DOCS_PAGE_REL

mkdir -p -- "$SCRUB/tools" "$SCRUB/${DOCS_PAGE_REL%/*}" ||
  die_setup "cannot stage the scrubbed copy tree"
cp -- "$TOOL" "$SCRUB_TOOL" || die_setup "cannot copy the harness"
cmp -s -- "$TOOL" "$SCRUB_TOOL" ||
  die_setup "the copied harness differs from the tracked one"
grep -v -F -- "$SCRUB_TOKEN" "$ROOT/$DOCS_PAGE_REL" > "$SCRUB_PAGE" ||
  die_setup "cannot scrub the copied page"

# The scrubbed page must lack every occurrence of the chosen token and keep
# each earlier token, which makes the first missing token unambiguous.
if grep -Fq -- "$SCRUB_TOKEN" "$SCRUB_PAGE"; then
  die_setup "the scrubbed page still carries '$SCRUB_TOKEN'"
fi
i=0
while [ "$i" -lt "$SCRUB_INDEX" ]; do
  grep -Fq -- "${DOCS_TOKENS[$i]}" "$SCRUB_PAGE" ||
    die_setup "the scrubbed page lost an earlier token: ${DOCS_TOKENS[$i]}"
  i=$((i + 1))
done

run_pair "$tmp/scrub-run" "$SCRUB" "$SCRUB_TOOL" --docs
SCRUB_STATUS1=$STATUS1
SCRUB_STATUS2=$STATUS2
check_stability "$tmp/scrub-run"

out=$tmp/scrub-run.1.out
[ "$SCRUB_STATUS1" -eq 1 ] || add_problem "scrubbed page: exit $SCRUB_STATUS1 instead of 1"
if [ "$(count_rows '^PASS ' "$out")" -ne 0 ]; then
  add_problem "scrubbed page: $(count_rows '^PASS ' "$out") PASS row(s) instead of 0"
fi
check_single_fail_row "$out" docs/tokens \
  'missing token in docs/planning/newuidmap-differential.md: fmt-distinct'
if [ "$(count_rows '^SKIP ' "$out")" -ne 0 ]; then
  add_problem "scrubbed page: $(count_rows '^SKIP ' "$out") SKIP row(s) instead of 0"
fi
last=$(check_summary "$out")
[ "$last" = '0 passed, 1 failed, 0 skipped' ] ||
  add_problem "scrubbed page: last line '$last' instead of '0 passed, 1 failed, 0 skipped'"

# The staged cut: the same harness with only the 'fmt-distinct' required-token
# line removed passes over the same scrubbed page, so the real required list is
# what rejects it. The copy differs from the tracked harness by exactly one
# line, which the scenario verifies.
CUT=$tmp/cut
CUT_TOOL=$CUT/tools/newuidmap_differential.sh
CUT_PAGE=$CUT/$DOCS_PAGE_REL

mkdir -p -- "$CUT/tools" "$CUT/${DOCS_PAGE_REL%/*}" ||
  die_setup "cannot stage the cut copy tree"
if [ "$(grep -Fxc -- "  '$SCRUB_TOKEN'" "$TOOL")" -ne 1 ]; then
  die_setup "the tracked harness does not carry exactly one '$SCRUB_TOKEN' token line"
fi
grep -v -F -- "  '$SCRUB_TOKEN'" "$TOOL" > "$CUT_TOOL" ||
  die_setup "cannot drop the token line from the cut copy"
if [ "$(grep -Fxc -- "  '$SCRUB_TOKEN'" "$CUT_TOOL")" -ne 0 ]; then
  die_setup "the cut copy still carries the '$SCRUB_TOKEN' token line"
fi
if [ "$(wc -l < "$TOOL")" -ne $(( $(wc -l < "$CUT_TOOL") + 1 )) ]; then
  die_setup "the cut copy did not lose exactly one line"
fi
changed=$(diff -- "$TOOL" "$CUT_TOOL" | grep -c '^[<>]' || true)
if [ "${changed:-0}" -ne 1 ]; then
  die_setup "the cut copy does not differ from the tracked harness by exactly one line"
fi
cp -- "$SCRUB_PAGE" "$CUT_PAGE" || die_setup "cannot copy the scrubbed page"
cmp -s -- "$SCRUB_PAGE" "$CUT_PAGE" ||
  die_setup "the cut copy's page differs from the scrubbed page"

run_pair "$tmp/cut-run" "$CUT" "$CUT_TOOL" --docs
CUT_STATUS1=$STATUS1
CUT_STATUS2=$STATUS2
check_stability "$tmp/cut-run"

out=$tmp/cut-run.1.out
[ "$STATUS1" -eq 0 ] || add_problem "cut copy: exit $STATUS1 instead of 0"
if [ "$(count_rows '^PASS ' "$out")" -ne 1 ]; then
  add_problem "cut copy: $(count_rows '^PASS ' "$out") PASS row(s) instead of 1"
fi
check_pass_row "$out" docs/tokens
check_no_fail_or_skip "$out"
last=$(check_summary "$out")
[ "$last" = '1 passed, 0 failed, 0 skipped' ] ||
  add_problem "cut copy: last line '$last' instead of '1 passed, 0 failed, 0 skipped'"

# A copy tree with the harness and no page: the unreadable-page row.
NOPAGE=$tmp/nopage
NOPAGE_TOOL=$NOPAGE/tools/newuidmap_differential.sh

mkdir -p -- "$NOPAGE/tools" ||
  die_setup "cannot stage the page-free copy tree"
cp -- "$TOOL" "$NOPAGE_TOOL" || die_setup "cannot copy the harness"
cmp -s -- "$TOOL" "$NOPAGE_TOOL" ||
  die_setup "the page-free harness copy differs from the tracked one"

run_pair "$tmp/nopage-run" "$NOPAGE" "$NOPAGE_TOOL" --docs
NP_STATUS1=$STATUS1
NP_STATUS2=$STATUS2
check_stability "$tmp/nopage-run"

out=$tmp/nopage-run.1.out
[ "$STATUS1" -eq 1 ] || add_problem "no page: exit $STATUS1 instead of 1"
if [ "$(count_rows '^PASS ' "$out")" -ne 0 ]; then
  add_problem "no page: $(count_rows '^PASS ' "$out") PASS row(s) instead of 0"
fi
check_single_fail_row "$out" docs/tokens \
  'cannot read docs/planning/newuidmap-differential.md'
if [ "$(count_rows '^SKIP ' "$out")" -ne 0 ]; then
  add_problem "no page: $(count_rows '^SKIP ' "$out") SKIP row(s) instead of 0"
fi
last=$(check_summary "$out")
[ "$last" = '0 passed, 1 failed, 0 skipped' ] ||
  add_problem "no page: last line '$last' instead of '0 passed, 1 failed, 0 skipped'"

if [ -n "$problem" ]; then
  fail_assertion 'the token check discriminates' \
    'the scrubbed page fails exactly docs/tokens naming fmt-distinct with summary 0/1/0, the one-token cut copy passes over it with 1/0/0, and a page-free copy fails exactly docs/tokens with the unreadable-page detail' \
    "exit statuses: scrubbed page $SCRUB_STATUS1 and $SCRUB_STATUS2; cut copy $CUT_STATUS1 and $CUT_STATUS2; no page $NP_STATUS1 and $NP_STATUS2" \
    "$tmp/scrub-run" "$tmp/cut-run" "$tmp/nopage-run"
fi
pass_assertion 'the token check discriminates'

# --- A3: the composite runs the docs group ------------------------------

problem=
run_pair "$tmp/no-args" "$ROOT" "$TOOL"
NOARGS_STATUS1=$STATUS1
NOARGS_STATUS2=$STATUS2
check_stability "$tmp/no-args"

out=$tmp/no-args.1.out
[ "$NOARGS_STATUS1" -eq 0 ] || add_problem "no arguments: exit $NOARGS_STATUS1 instead of 0"
for id in "${FIXTURE_IDS[@]}"; do
  check_pass_row "$out" "$id"
done
check_pass_row "$out" docs/tokens
check_no_group_rows "$out" conv/ fmt/ ref/ adapter/ profile/ control/
check_no_fail_or_skip "$out"
check_docs_last "$out"
check_summary "$out" >/dev/null

problem_noargs=$problem
problem=

run_pair "$tmp/source" "$ROOT" "$TOOL" --source "$SOURCE"
SRC_STATUS1=$STATUS1
SRC_STATUS2=$STATUS2
check_stability "$tmp/source"

out=$tmp/source.1.out
[ "$SRC_STATUS1" -eq 0 ] || add_problem "--source: exit $SRC_STATUS1 instead of 0"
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
for id in "${CONTROL_IDS[@]}"; do
  check_pass_row "$out" "$id"
done
check_pass_row "$out" docs/tokens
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
check_docs_last "$out"
check_summary "$out" >/dev/null

if [ -n "$problem_noargs" ]; then
  problem="${problem_noargs}${problem:+; $problem}"
fi

if [ -n "$problem" ]; then
  fail_assertion 'the composite runs the docs group' \
    'no arguments exits 0 with the twelve fixtures rows and PASS docs/tokens, no FAIL and no SKIP, summary equal to the recomputed counts; --source exits 0 with the same docs row, the fixtures, adapter, profile, conv, fmt and control rows, the two documented SKIP rows, and no FAIL' \
    "exit statuses: no arguments $NOARGS_STATUS1 and $NOARGS_STATUS2; --source $SRC_STATUS1 and $SRC_STATUS2" \
    "$tmp/no-args" "$tmp/source"
fi
pass_assertion 'the composite runs the docs group'

# --- A4: usage, determinism and invariants ------------------------------

problem=

usage_case() { # BASE LABEL FRAGMENT [ARGS...]
  local base=$1 label=$2 fragment=$3

  shift 3
  run_pair "$base" "$ROOT" "$TOOL" "$@"
  check_stability "$base"

  out=$base.1.out
  [ "$STATUS1" -eq 2 ] || add_problem "$label: exit $STATUS1 instead of 2"
  check_no_rows "$out"
  local run
  for run in 1 2; do
    grep -Fq -- "$fragment" "$base.$run.err" ||
      add_problem "$label: run $run stderr does not name '$fragment'"
  done
}

usage_case "$tmp/docs-source" '--docs --source' \
  '--source is not valid with --docs' --docs --source "$SOURCE"
usage_case "$tmp/docs-reference" '--docs --reference' \
  '--reference is not valid with --docs' --docs --reference "$REFERENCE_WRONG"
usage_case "$tmp/docs-cc" '--docs --cc' \
  '--cc is not valid with --docs' --docs --cc cc
usage_case "$tmp/docs-dup" '--docs --docs' \
  'duplicate mode: --docs' --docs --docs
usage_case "$tmp/bogus" '--bogus' \
  'unknown option: --bogus' --bogus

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
  fail_assertion 'usage, determinism and invariants' \
    '--docs with --source, --reference or --cc exits 2 naming the option and the mode; --docs twice exits 2 naming the duplicate mode; --bogus exits 2 naming the unknown option; each prints no row and no summary, both runs are byte-identical, and the indexed inputs and the tracked-tree state are unchanged' \
    'exit statuses: each usage case is reported in its stderr line above' \
    "$tmp/docs-source" "$tmp/docs-reference" "$tmp/docs-cc" \
    "$tmp/docs-dup" "$tmp/bogus"
fi
pass_assertion 'usage, determinism and invariants'

# --- footprint and summary ----------------------------------------------

if ! footprint_guard; then
  printf '%s: the run cannot be completed; temporary copies were kept under: %s\n' \
    "$PROG" "$tmp" >&2
  exit 2
fi

printf '%d passed, 0 failed\n' "$PASSES"
exit 0
