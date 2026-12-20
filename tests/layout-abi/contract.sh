#!/usr/bin/env bash
# usage: bash tests/layout-abi/contract.sh [--root DIR] [--cc CC] [--help] [A1 ... A6]
#
# Behavior contract for the layout ABI harness CLI tools/layout_abi.sh, its
# downstream fixture tests/layout-abi/fixture.sh, the committed table
# tests/layout-abi/sync_sem_t.layout, and the documentation page
# docs/planning/layout-abi.md.
#
# A1  a matching temp table exits 0 with the compiler/target/flags identity
#     lines, the four sync_sem_t PASS rows, the final summary line and a
#     byte-identical --record file; --help exits 0 and names --layout FILE.
# A2  a temp table claiming size 36 exits 1 with the compiler/target/flags
#     identity lines, exactly one FAIL row
#     "FAIL sync_sem_t size: expected 36, got 40", the other three rows PASS,
#     summary "layout-abi: 3 passed, 1 failed" and a byte-identical --record
#     file.
# A3  a temp table claiming len offset 34 exits 1 with the
#     compiler/target/flags identity lines, exactly one FAIL row
#     "FAIL sync_sem_t.len offset: expected 34, got 32", the other three rows
#     PASS, summary "layout-abi: 3 passed, 1 failed" and a byte-identical
#     --record file.
# A4  the fixture exits 0 with the harness identity lines, the four PASS rows,
#     the summary line and a final "layout-abi fixture: PASS sync_sem_t"; its
#     record is byte-identical to fixture stdout with that final line removed;
#     the committed layout table parses to the four sync_sem_t declarations.
# A5  docs/planning/layout-abi.md exists and its whitespace-normalized text
#     carries the three required ABI-assumption and trusted-input sentences.
# A6  a temp table claiming alignment 4 exits 1 with the
#     compiler/target/flags identity lines, exactly one FAIL row
#     "FAIL sync_sem_t align: expected 4, got 8", the other three rows PASS,
#     summary "layout-abi: 3 passed, 1 failed" and a byte-identical --record
#     file.
#
# Temporary tables and records live under mktemp -d and are removed when every
# selected scenario passes. The script observes only route stdout, stderr, exit
# status and the --record file it requested; it writes nothing in the
# repository and reaches no network, model, clock or Lean toolchain.
# Exit status: 0 when every selected scenario passed, 1 when a scenario's
# assertion failed, 2 for the script's own usage or setup errors, including a
# route reported as exit 2.

export LC_ALL=C
export TZ=UTC

PROG=contract.sh
FLAGS_LINE='-std=c11 -O2 -Wall -Wextra -Werror'

usage() {
  cat <<'EOF'
usage: bash tests/layout-abi/contract.sh [--root DIR] [--cc CC] [--help] [A1 ... A6]

  --root DIR  repository root holding tools/layout_abi.sh, tests/layout-abi
              and docs/planning/layout-abi.md (default: the repository root
              this script is in)
  --cc CC     C compiler passed to the route and fixture (default: $CC, else cc)
  --help      print this usage
  A1 ... A6   scenarios to run once each in the given order (default: A1-A6)

Prints PASS A<n> <detail> or FAIL A<n> <detail>: <problems>, then
"N passed, M failed". Exits 0 when every selected scenario passed, 1 when a
scenario failed, and 2 for its own usage or setup errors.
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
CC=${CC:-cc}
SELECTED=()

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
      while [ "$#" -gt 0 ]; do
        case "$1" in
          A1|A2|A3|A4|A5|A6) SELECTED+=("$1") ;;
          *) die_usage "unexpected argument: $1" ;;
        esac
        shift
      done
      ;;
    -*)
      die_usage "unknown option: $1"
      ;;
    *)
      case "$1" in
        A1|A2|A3|A4|A5|A6) SELECTED+=("$1") ;;
        *) die_usage "unexpected argument: $1" ;;
      esac
      shift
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

command -v "$CC" >/dev/null 2>&1 || die_setup "compiler not found: $CC"

if [ "${#SELECTED[@]}" -eq 0 ]; then
  SELECTED=(A1 A2 A3 A4 A5 A6)
fi

declare -A chosen=()
ORDER=()
for id in "${SELECTED[@]}"; do
  if [ -z "${chosen[$id]+x}" ]; then
    chosen[$id]=1
    ORDER+=("$id")
  fi
done

expected_compiler=$("$CC" --version 2>/dev/null | head -n 1 || true)
[ -n "$expected_compiler" ] || expected_compiler=unknown
expected_target=$("$CC" -dumpmachine 2>/dev/null | head -n 1 || true)
[ -n "$expected_target" ] || expected_target=unknown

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

tmp=$(mktemp -d "${TMPDIR:-/tmp}/layout-abi-contract.XXXXXX") ||
  die_setup "cannot create a temporary directory"

# --- assertion helpers --------------------------------------------------

add_problem() { # TEXT
  if [ -z "$problem" ]; then
    problem=$1
  else
    problem="$problem; $1"
  fi
}

require_line() { # FILE LINE
  if ! grep -Fxq -- "$2" "$1"; then
    add_problem "no line '$2'"
  fi
}

require_last_line() { # FILE LINE
  local last
  last=$(tail -n 1 "$1")
  if [ "$last" != "$2" ]; then
    add_problem "last line '$last' instead of '$2'"
  fi
}

count_lines() { # FILE REGEX
  local n
  n=$(grep -Ec -- "$2" "$1" || true)
  printf '%s' "${n:-0}"
}

route_setup_error() { # OUT ERR
  printf '%s: the route reported a usage or setup error (exit 2)\n' "$PROG" >&2
  printf '%s: route output: %s\n' "$PROG" "$1" >&2
  tail -n 40 "$1" >&2
  printf '%s: route stderr: %s\n' "$PROG" "$2" >&2
  tail -n 40 "$2" >&2
  exit 2
}

finish_assertion() { # ID DETAIL
  if [ -z "$problem" ]; then
    printf 'PASS %s %s\n' "$1" "$2"
    passed=$((passed + 1))
  else
    printf 'FAIL %s %s: %s\n' "$1" "$2" "$problem"
    failed=$((failed + 1))
  fi
  problem=
}

parse_layout_table() { # FILE
  awk '
    /^[ \t\r]*$/ { next }
    /^[ \t]*#/ { next }
    {
      line = $0
      sub(/^[ \t]+/, "", line)
      sub(/[ \t\r]+$/, "", line)
      n = split(line, a, /[ \t]+/)
      if (a[1] == "struct" && n == 4) {
        print "struct " a[2] " " a[3] " " a[4]
      } else if (a[1] == "field" && n == 5) {
        print "field " a[2] " " a[3] " " a[4] " " a[5]
      } else {
        print "malformed " line
      }
    }
  ' "$1"
}

# --- A1: matching layout accepted with identity and record -------------

scenario_a1() {
  problem=
  local detail='matching layout accepted with compiler/target/flags identity'
  local tool=$ROOT/tools/layout_abi.sh

  if [ ! -f "$tool" ]; then
    add_problem "the layout ABI harness is absent: $tool"
    finish_assertion A1 "$detail"
    return
  fi

  local table=$tmp/a1.layout
  local record=$tmp/a1.record
  local out=$tmp/a1.out
  local err=$tmp/a1.err
  local help_out=$tmp/a1.help
  local help_err=$tmp/a1.help.err

  printf '%s\n' \
    'struct sync_sem_t 40 8' \
    'field sync_sem_t limbs 0 array:u64:4' \
    'field sync_sem_t len 32 u32' > "$table" ||
    die_setup "cannot write temporary layout table: $table"

  local status=0
  bash "$tool" --layout "$table" --cc "$CC" --record "$record" >"$out" 2>"$err" ||
    status=$?

  if [ "$status" -eq 2 ]; then
    route_setup_error "$out" "$err"
  fi

  if [ "$status" -ne 0 ]; then
    add_problem "exit $status instead of 0"
  fi

  require_line "$out" "layout-abi: layout $table"
  require_line "$out" "layout-abi: compiler $expected_compiler"
  require_line "$out" "layout-abi: target $expected_target"
  require_line "$out" "layout-abi: flags $FLAGS_LINE"

  local rows=(
    'PASS sync_sem_t size 40'
    'PASS sync_sem_t align 8'
    'PASS sync_sem_t.limbs offset 0'
    'PASS sync_sem_t.len offset 32'
  )
  local row
  for row in "${rows[@]}"; do
    require_line "$out" "$row"
  done

  local pass_rows fail_rows
  pass_rows=$(count_lines "$out" '^PASS ')
  if [ "$pass_rows" -ne 4 ]; then
    add_problem "$pass_rows PASS row(s) instead of 4"
  fi
  fail_rows=$(count_lines "$out" '^FAIL ')
  if [ "$fail_rows" -ne 0 ]; then
    add_problem "$fail_rows FAIL row(s) instead of 0"
  fi

  require_last_line "$out" 'layout-abi: 4 passed, 0 failed'

  if [ ! -f "$record" ]; then
    add_problem "no record file '$record'"
  elif ! cmp -s -- "$out" "$record"; then
    add_problem 'the record file differs from stdout'
  fi

  local help_status=0
  bash "$tool" --help >"$help_out" 2>"$help_err" || help_status=$?
  if [ "$help_status" -eq 2 ]; then
    route_setup_error "$help_out" "$help_err"
  fi
  if [ "$help_status" -ne 0 ]; then
    add_problem "--help exit $help_status instead of 0"
  fi
  if ! grep -Fq -- '--layout FILE' "$help_out"; then
    add_problem "--help does not name --layout FILE"
  fi

  finish_assertion A1 "$detail"
}

# --- A2: deliberately wrong size rejected with named mismatch ----------

scenario_a2() {
  problem=
  local detail='deliberately wrong size rejected with named mismatch'
  local tool=$ROOT/tools/layout_abi.sh

  if [ ! -f "$tool" ]; then
    add_problem "the layout ABI harness is absent: $tool"
    finish_assertion A2 "$detail"
    return
  fi

  local table=$tmp/a2.layout
  local record=$tmp/a2.record
  local out=$tmp/a2.out
  local err=$tmp/a2.err

  printf '%s\n' \
    'struct sync_sem_t 36 8' \
    'field sync_sem_t limbs 0 array:u64:4' \
    'field sync_sem_t len 32 u32' > "$table" ||
    die_setup "cannot write temporary layout table: $table"

  local status=0
  bash "$tool" --layout "$table" --cc "$CC" --record "$record" >"$out" 2>"$err" ||
    status=$?

  if [ "$status" -eq 2 ]; then
    route_setup_error "$out" "$err"
  fi

  if [ "$status" -ne 1 ]; then
    add_problem "exit $status instead of 1"
  fi

  require_line "$out" "layout-abi: layout $table"
  require_line "$out" "layout-abi: compiler $expected_compiler"
  require_line "$out" "layout-abi: target $expected_target"
  require_line "$out" "layout-abi: flags $FLAGS_LINE"

  local fail_rows
  fail_rows=$(count_lines "$out" '^FAIL ')
  if [ "$fail_rows" -ne 1 ]; then
    add_problem "$fail_rows FAIL row(s) instead of 1"
  fi
  require_line "$out" 'FAIL sync_sem_t size: expected 36, got 40'

  local pass_rows
  pass_rows=$(count_lines "$out" '^PASS ')
  if [ "$pass_rows" -ne 3 ]; then
    add_problem "$pass_rows PASS row(s) instead of 3"
  fi
  require_line "$out" 'PASS sync_sem_t align 8'
  require_line "$out" 'PASS sync_sem_t.limbs offset 0'
  require_line "$out" 'PASS sync_sem_t.len offset 32'

  require_last_line "$out" 'layout-abi: 3 passed, 1 failed'

  if [ ! -f "$record" ]; then
    add_problem "no record file '$record'"
  elif ! cmp -s -- "$out" "$record"; then
    add_problem 'the record file differs from stdout'
  fi

  finish_assertion A2 "$detail"
}

# --- A3: deliberately wrong offset rejected with named mismatch --------

scenario_a3() {
  problem=
  local detail='deliberately wrong offset rejected with named mismatch'
  local tool=$ROOT/tools/layout_abi.sh

  if [ ! -f "$tool" ]; then
    add_problem "the layout ABI harness is absent: $tool"
    finish_assertion A3 "$detail"
    return
  fi

  local table=$tmp/a3.layout
  local record=$tmp/a3.record
  local out=$tmp/a3.out
  local err=$tmp/a3.err

  printf '%s\n' \
    'struct sync_sem_t 40 8' \
    'field sync_sem_t limbs 0 array:u64:4' \
    'field sync_sem_t len 34 u32' > "$table" ||
    die_setup "cannot write temporary layout table: $table"

  local status=0
  bash "$tool" --layout "$table" --cc "$CC" --record "$record" >"$out" 2>"$err" ||
    status=$?

  if [ "$status" -eq 2 ]; then
    route_setup_error "$out" "$err"
  fi

  if [ "$status" -ne 1 ]; then
    add_problem "exit $status instead of 1"
  fi

  require_line "$out" "layout-abi: layout $table"
  require_line "$out" "layout-abi: compiler $expected_compiler"
  require_line "$out" "layout-abi: target $expected_target"
  require_line "$out" "layout-abi: flags $FLAGS_LINE"

  local fail_rows
  fail_rows=$(count_lines "$out" '^FAIL ')
  if [ "$fail_rows" -ne 1 ]; then
    add_problem "$fail_rows FAIL row(s) instead of 1"
  fi
  require_line "$out" 'FAIL sync_sem_t.len offset: expected 34, got 32'

  local pass_rows
  pass_rows=$(count_lines "$out" '^PASS ')
  if [ "$pass_rows" -ne 3 ]; then
    add_problem "$pass_rows PASS row(s) instead of 3"
  fi
  require_line "$out" 'PASS sync_sem_t size 40'
  require_line "$out" 'PASS sync_sem_t align 8'
  require_line "$out" 'PASS sync_sem_t.limbs offset 0'

  require_last_line "$out" 'layout-abi: 3 passed, 1 failed'

  if [ ! -f "$record" ]; then
    add_problem "no record file '$record'"
  elif ! cmp -s -- "$out" "$record"; then
    add_problem 'the record file differs from stdout'
  fi

  finish_assertion A3 "$detail"
}

# --- A4: sync_sem_t fixture, record and committed table ----------------

scenario_a4() {
  problem=
  local detail='fixture checks sync_sem_t table and records compiler/target/flags'
  local fixture=$ROOT/tests/layout-abi/fixture.sh
  local layout=$ROOT/tests/layout-abi/sync_sem_t.layout
  local tool=$ROOT/tools/layout_abi.sh

  local absent=0
  if [ ! -f "$fixture" ]; then
    add_problem "the fixture is absent: $fixture"
    absent=1
  fi
  if [ ! -f "$layout" ]; then
    add_problem "the fixture layout table is absent: $layout"
    absent=1
  fi
  if [ ! -f "$tool" ]; then
    add_problem "the layout ABI harness is absent: $tool"
    absent=1
  fi
  if [ "$absent" -ne 0 ]; then
    finish_assertion A4 "$detail"
    return
  fi

  local record=$tmp/a4.record
  local out=$tmp/a4.out
  local err=$tmp/a4.err

  local status=0
  bash "$fixture" --root "$ROOT" --cc "$CC" --record "$record" >"$out" 2>"$err" ||
    status=$?

  if [ "$status" -eq 2 ]; then
    route_setup_error "$out" "$err"
  fi

  if [ "$status" -ne 0 ]; then
    add_problem "fixture exit $status instead of 0"
  fi

  require_line "$out" 'layout-abi: layout tests/layout-abi/sync_sem_t.layout'
  require_line "$out" "layout-abi: compiler $expected_compiler"
  require_line "$out" "layout-abi: target $expected_target"
  require_line "$out" "layout-abi: flags $FLAGS_LINE"

  local rows=(
    'PASS sync_sem_t size 40'
    'PASS sync_sem_t align 8'
    'PASS sync_sem_t.limbs offset 0'
    'PASS sync_sem_t.len offset 32'
  )
  local row
  for row in "${rows[@]}"; do
    require_line "$out" "$row"
  done

  local pass_rows fail_rows
  pass_rows=$(count_lines "$out" '^PASS ')
  if [ "$pass_rows" -ne 4 ]; then
    add_problem "$pass_rows PASS row(s) instead of 4"
  fi
  fail_rows=$(count_lines "$out" '^FAIL ')
  if [ "$fail_rows" -ne 0 ]; then
    add_problem "$fail_rows FAIL row(s) instead of 0"
  fi

  require_line "$out" 'layout-abi: 4 passed, 0 failed'
  require_last_line "$out" 'layout-abi fixture: PASS sync_sem_t'

  if [ ! -f "$record" ]; then
    add_problem "no record file '$record'"
  else
    require_line "$record" "layout-abi: compiler $expected_compiler"
    require_line "$record" "layout-abi: target $expected_target"
    require_line "$record" "layout-abi: flags $FLAGS_LINE"
    for row in "${rows[@]}"; do
      require_line "$record" "$row"
    done
    local record_pass record_fail
    record_pass=$(count_lines "$record" '^PASS ')
    if [ "$record_pass" -ne 4 ]; then
      add_problem "record has $record_pass PASS row(s) instead of 4"
    fi
    record_fail=$(count_lines "$record" '^FAIL ')
    if [ "$record_fail" -ne 0 ]; then
      add_problem "record has $record_fail FAIL row(s) instead of 0"
    fi
  fi

  if [ -f "$record" ]; then
    local harness_out=$tmp/a4.harness_out
    head -n -1 "$out" > "$harness_out" ||
      die_setup "cannot write expected harness output: $harness_out"
    if ! cmp -s -- "$harness_out" "$record"; then
      add_problem 'the record file differs from fixture stdout without its final line'
    fi
  fi

  local expected=$tmp/a4.expected
  local parsed=$tmp/a4.parsed
  printf '%s\n' \
    'struct sync_sem_t 40 8' \
    'field sync_sem_t limbs 0 array:u64:4' \
    'field sync_sem_t len 32 u32' | LC_ALL=C sort > "$expected"
  parse_layout_table "$layout" | LC_ALL=C sort > "$parsed"
  if ! cmp -s -- "$expected" "$parsed"; then
    local got
    got=$(tr '\n' ';' < "$parsed")
    add_problem "the parsed layout-table declarations differ from the expected sync_sem_t declarations (got: $got)"
  fi

  finish_assertion A4 "$detail"
}

# --- A5: documentation states the ABI assumption and trust boundary ----

scenario_a5() {
  problem=
  local detail='documentation states the ABI assumption and trusted-input boundary'
  local doc=$ROOT/docs/planning/layout-abi.md

  if [ ! -f "$doc" ]; then
    add_problem "the layout ABI documentation is absent: $doc"
    finish_assertion A5 "$detail"
    return
  fi

  local normalized=$tmp/a5.normalized
  tr -s '[:space:]' ' ' < "$doc" | sed 's/^ //; s/ $//' > "$normalized" ||
    die_setup "cannot normalize documentation: $doc"

  local sentences=(
    "The harness records the compiler, target and flags and checks that the compiler's sizeof, _Alignof and offsetof results for the supplied table match its recorded values; passing it is an ABI assumption about that compiler and target, not a proof of the Lean layout table."
    "Lean layout tables (LayoutRegistry, shippedRegistry and supplied registries) remain trusted inputs to typing and layoutOK; the harness neither checks nor extends structInfo."
    "The sync_sem_t fixture table records size 40, alignment 8, limbs (u64[4]) at offset 0 and len (u32) at offset 32, matching the supplied sync_sem_t registry in tests/layout/LayoutFixture.lean; the shipped structInfo table still has no sync_sem_t entry."
  )
  local names=(
    'ABI-assumption'
    'trusted-input'
    'sync_sem_t-fixture'
  )

  local i
  for i in 0 1 2; do
    if ! grep -Fq -- "${sentences[$i]}" "$normalized"; then
      add_problem "missing required ${names[$i]} sentence"
    fi
  done

  finish_assertion A5 "$detail"
}

# --- A6: deliberately wrong alignment rejected with named mismatch -----

scenario_a6() {
  problem=
  local detail='deliberately wrong alignment rejected with named mismatch'
  local tool=$ROOT/tools/layout_abi.sh

  if [ ! -f "$tool" ]; then
    add_problem "the layout ABI harness is absent: $tool"
    finish_assertion A6 "$detail"
    return
  fi

  local table=$tmp/a6.layout
  local record=$tmp/a6.record
  local out=$tmp/a6.out
  local err=$tmp/a6.err

  printf '%s\n' \
    'struct sync_sem_t 40 4' \
    'field sync_sem_t limbs 0 array:u64:4' \
    'field sync_sem_t len 32 u32' > "$table" ||
    die_setup "cannot write temporary layout table: $table"

  local status=0
  bash "$tool" --layout "$table" --cc "$CC" --record "$record" >"$out" 2>"$err" ||
    status=$?

  if [ "$status" -eq 2 ]; then
    route_setup_error "$out" "$err"
  fi

  if [ "$status" -ne 1 ]; then
    add_problem "exit $status instead of 1"
  fi

  require_line "$out" "layout-abi: layout $table"
  require_line "$out" "layout-abi: compiler $expected_compiler"
  require_line "$out" "layout-abi: target $expected_target"
  require_line "$out" "layout-abi: flags $FLAGS_LINE"

  local fail_rows
  fail_rows=$(count_lines "$out" '^FAIL ')
  if [ "$fail_rows" -ne 1 ]; then
    add_problem "$fail_rows FAIL row(s) instead of 1"
  fi
  require_line "$out" 'FAIL sync_sem_t align: expected 4, got 8'

  local pass_rows
  pass_rows=$(count_lines "$out" '^PASS ')
  if [ "$pass_rows" -ne 3 ]; then
    add_problem "$pass_rows PASS row(s) instead of 3"
  fi
  require_line "$out" 'PASS sync_sem_t size 40'
  require_line "$out" 'PASS sync_sem_t.limbs offset 0'
  require_line "$out" 'PASS sync_sem_t.len offset 32'

  require_last_line "$out" 'layout-abi: 3 passed, 1 failed'

  if [ ! -f "$record" ]; then
    add_problem "no record file '$record'"
  elif ! cmp -s -- "$out" "$record"; then
    add_problem 'the record file differs from stdout'
  fi

  finish_assertion A6 "$detail"
}

# --- select and run scenarios -------------------------------------------

for id in "${ORDER[@]}"; do
  case "$id" in
    A1) scenario_a1 ;;
    A2) scenario_a2 ;;
    A3) scenario_a3 ;;
    A4) scenario_a4 ;;
    A5) scenario_a5 ;;
    A6) scenario_a6 ;;
  esac
done

if [ "$failed" -gt 0 ]; then
  printf '%s: %d assertion(s) failed; temporary files under %s\n' \
    "$PROG" "$failed" "$tmp" >&2
fi

printf '%d passed, %d failed\n' "$passed" "$failed"

if [ "$failed" -gt 0 ]; then
  exit 1
fi
exit 0
