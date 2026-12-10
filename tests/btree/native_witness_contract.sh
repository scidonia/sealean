#!/usr/bin/env bash
# usage: bash tests/btree/native_witness_contract.sh [--root DIR] [--cc CC]
#
# Behavior contract for the advertised route
#   bash tools/btree_native.sh --cc CC --negative
# The route compiles the pinned projection c/sqlite-btree/btree_pin.c under
# ASan/UBSan, drives it over hand-built 512-byte page images in a pager-shaped
# allocation and in an exact 512-byte allocation, and with --negative compiles
# one mutant projection and requires it to fail the lookahead row.
#
# The contract observes the route's stdout, stderr and exit status only. It
# compiles nothing itself and reads none of the route's temporary files.
#
# H1  pager-shaped report: exit 0; exactly one PASS row for each of
#     B1_projection_digest..B11_negative; the whole lines
#     "btree: size page8100 131", "btree: size page8001 4", "btree: size
#     floor 4", the eight "btree: case" lines of the recorded fixtures and
#     "btree: case lookahead corrupt"; exactly one sanitizer summary line
#     "btree: asan exact-lookahead heap-buffer-overflow READ of size 1
#     512-byte region", positioned after PASS B8_lookahead_pager and before
#     PASS B10_lookahead_exact_asan; and the final line exactly
#     "btree: 11 passed, 0 failed".
# H2  negative control: the report carries exactly one FAIL row, exactly
#     "FAIL B8_lookahead_pager: the mutated projection accepts the lookahead
#     page"; no other FAIL row; the control rows are unchanged (every B1-B11
#     row appears once and every whole line of H1 is present); and the final
#     line is again "btree: 11 passed, 0 failed".
#
# Temporary output lives under mktemp -d and is removed when both assertions
# pass. Exit status: 0 when both assertions passed, 1 when an assertion
# failed, 2 for the contract's own usage or setup errors, including a route
# that reports a usage or setup error (exit 2).

export LC_ALL=C
export TZ=UTC

PROG=native_witness_contract.sh

usage() {
  cat <<'EOF'
usage: bash tests/btree/native_witness_contract.sh [--root DIR] [--cc CC]

  --root DIR  repository root holding tools/btree_native.sh, the projection and
              the harness (default: the repository root this script is in)
  --cc CC     C compiler passed to the route (default: cc)
  --help      print this usage

Prints PASS H1 <detail> or FAIL H1 <detail>: <problems>, the same for H2, then
"2 passed, 0 failed". Exits 0 when both assertions passed, 1 when an assertion
failed, and 2 for its own usage or setup errors.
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

ROOT=
CC=cc

while [ "$#" -gt 0 ]; do
  case "$1" in
    --help|-h)
      usage
      exit 0
      ;;
    --root)
      [ "$#" -ge 2 ] || die_usage "missing value for --root"
      ROOT=$2
      shift 2
      ;;
    --cc)
      [ "$#" -ge 2 ] || die_usage "missing value for --cc"
      CC=$2
      shift 2
      ;;
    --)
      shift
      [ "$#" -eq 0 ] || die_usage "unexpected argument: $1"
      ;;
    -*)
      die_usage "unknown option: $1"
      ;;
    *)
      die_usage "unexpected argument: $1"
      ;;
  esac
done

if [ -n "$ROOT" ]; then
  [ -d "$ROOT" ] || die_setup "root directory not found: $ROOT"
  ROOT=$(CDPATH= cd -- "$ROOT" && pwd -P) ||
    die_setup "cannot resolve --root: $ROOT"
else
  script_dir=${BASH_SOURCE[0]%/*}
  if [ "$script_dir" = "${BASH_SOURCE[0]}" ]; then
    script_dir=.
  fi
  ROOT=$(CDPATH= cd -- "$script_dir/../.." && pwd -P) ||
    die_setup "cannot resolve the repository root"
fi

TOOL=$ROOT/tools/btree_native.sh
[ -f "$TOOL" ] || die_setup "the advertised route is absent: $TOOL"

passed=0
failed=0
problem=
tmp=

cleanup() {
  local status=$?

  if [ "$status" -eq 0 ] && [ "$failed" -eq 0 ]; then
    [ -n "$tmp" ] && rm -rf "$tmp"
  fi
}
trap cleanup EXIT

tmp=$(mktemp -d "${TMPDIR:-/tmp}/btree-contract.XXXXXX") ||
  die_setup "cannot create a temporary directory"

route_out=$tmp/route.out
route_err=$tmp/route.err

# --- assertion helpers --------------------------------------------------

require_line() { # LINE
  if ! grep -Fxq -- "$1" "$route_out"; then
    problem="${problem:+$problem; }no line '$1'"
  fi
}

require_one_pass_row() { # ID
  local count
  count=$(grep -Fxc -- "PASS $1" "$route_out" || true)
  count=${count:-0}
  if [ "$count" -ne 1 ]; then
    problem="${problem:+$problem; }PASS $1 row count $count instead of 1"
  fi
}

finish_assertion() { # NUMBER DETAIL
  if [ -z "$problem" ]; then
    printf 'PASS H%s %s\n' "$1" "$2"
    passed=$((passed + 1))
  else
    printf 'FAIL H%s %s: %s\n' "$1" "$2" "$problem"
    failed=$((failed + 1))
  fi
  problem=
}

# --- one route run feeds H1 and H2 --------------------------------------

route_status=0
bash "$TOOL" --cc "$CC" --negative >"$route_out" 2>"$route_err" ||
  route_status=$?

if [ "$route_status" -eq 2 ]; then
  printf '%s: the route reported a usage or setup error (exit 2)\n' "$PROG" >&2
  printf '%s: route output: %s\n' "$PROG" "$route_out" >&2
  tail -n 40 "$route_out" >&2
  tail -n 40 "$route_err" >&2
  exit 2
fi

fixture_cases=(
  'btree: case leaf-table-ok ok'
  'btree: case bad-flag corrupt'
  'btree: case ncell-overflow corrupt'
  'btree: case cell-pointer-below-first corrupt'
  'btree: case cell-pointer-above-last corrupt'
  'btree: case cell-size-overruns corrupt'
  'btree: case interior-child ok'
  'btree: case cell-pointer-unchecked ok'
)
fixture_sizes=(
  'btree: size page8100 131'
  'btree: size page8001 4'
  'btree: size floor 4'
)
check_ids=(
  B1_projection_digest
  B2_compile
  B3_bounds
  B4_decode_cases
  B5_page8100
  B6_page8001
  B7_floor
  B8_lookahead_pager
  B9_exact_good_control
  B10_lookahead_exact_asan
  B11_negative
)
summary_line='btree: asan exact-lookahead heap-buffer-overflow READ of size 1 512-byte region'
mutant_fail='FAIL B8_lookahead_pager: the mutated projection accepts the lookahead page'
summary_count=0

# --- H1: the pager-shaped report ----------------------------------------

if [ "$route_status" -ne 0 ]; then
  problem="exit $route_status instead of 0"
fi

for id in "${check_ids[@]}"; do
  require_one_pass_row "$id"
done

for line in "${fixture_sizes[@]}" "${fixture_cases[@]}" 'btree: case lookahead corrupt'; do
  require_line "$line"
done

summary_count=$(grep -Fxc -- "$summary_line" "$route_out" || true)
summary_count=${summary_count:-0}
if [ "$summary_count" -ne 1 ]; then
  problem="${problem:+$problem; }sanitizer summary line count $summary_count instead of 1"
else
  b8_line=$(grep -Fxn -- 'PASS B8_lookahead_pager' "$route_out" | cut -d: -f1)
  b10_line=$(grep -Fxn -- 'PASS B10_lookahead_exact_asan' "$route_out" | cut -d: -f1)
  summary_at=$(grep -Fxn -- "$summary_line" "$route_out" | cut -d: -f1)
  if [ -z "$b8_line" ] || [ -z "$b10_line" ] || [ -z "$summary_at" ]; then
    problem="${problem:+$problem; }the summary line cannot be positioned"
  elif [ "$summary_at" -le "$b8_line" ] || [ "$summary_at" -ge "$b10_line" ]; then
    problem="${problem:+$problem; }the summary line is at $summary_at, not between B8 ($b8_line) and B10 ($b10_line)"
  fi
fi

h1_last=$(tail -n 1 "$route_out")
if [ "$h1_last" != 'btree: 11 passed, 0 failed' ]; then
  problem="${problem:+$problem; }last line '$h1_last' instead of 'btree: 11 passed, 0 failed'"
fi

finish_assertion 1 'pager-shaped report'

# --- H2: the negative control -------------------------------------------

fail_rows=$(grep -c '^FAIL ' "$route_out" || true)
fail_rows=${fail_rows:-0}
if [ "$fail_rows" -ne 1 ]; then
  problem="$fail_rows FAIL row(s) instead of 1"
else
  fail_row=$(grep '^FAIL ' "$route_out")
  if [ "$fail_row" != "$mutant_fail" ]; then
    problem="FAIL row '$fail_row' instead of '$mutant_fail'"
  fi
fi

for id in "${check_ids[@]}"; do
  require_one_pass_row "$id"
done

for line in "${fixture_sizes[@]}" "${fixture_cases[@]}" 'btree: case lookahead corrupt'; do
  require_line "$line"
done

h2_last=$(tail -n 1 "$route_out")
if [ "$h2_last" != 'btree: 11 passed, 0 failed' ]; then
  problem="${problem:+$problem; }last line '$h2_last' instead of 'btree: 11 passed, 0 failed'"
fi

finish_assertion 2 'negative control'

# --- summary ------------------------------------------------------------

if [ "$failed" -gt 0 ]; then
  printf '%s: %d assertion(s) failed; route output: %s\n' \
    "$PROG" "$failed" "$route_out" >&2
fi

printf '%d passed, %d failed\n' "$passed" "$failed"

if [ "$failed" -gt 0 ]; then
  exit 1
fi
exit 0
