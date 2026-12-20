#!/usr/bin/env bash
# Behavior contract checks for the split Lake build targets. B1 checks that
# target SealeanCore resolves and schedules exactly the 50 core modules. B2
# checks that target SealeanAll and the bare default resolve and schedule all
# 136 tracked modules. Each scenario copies the build inputs into a fresh
# temporary directory outside the repository and invokes Lake with --no-build,
# so no Lean module is compiled and the checkout is not modified.
#
# usage: check.sh [B1 | B2 | --help]
#
# With no scenario id both B1 and B2 run. Exit 0 when every requested scenario
# passed; 1 on a scenario assertion failure; 2 on a usage or setup error.
set -uo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd) || exit 2

usage() {
  cat <<'EOF'
usage: check.sh [B1 | B2 | --help]
  B1         require target SealeanCore to resolve and schedule exactly the
             50 core modules
  B2         require target SealeanAll and the bare default to resolve and
             schedule all 136 tracked modules
  (no args)  run both B1 and B2
  --help     show this message
EOF
}

if [ $# -eq 0 ]; then
  scenarios=(B1 B2)
elif [ $# -eq 1 ]; then
  case "$1" in
    --help|-h)
      usage
      exit 0
      ;;
    B1|B2)
      scenarios=("$1")
      ;;
    *)
      usage >&2
      exit 2
      ;;
  esac
else
  usage >&2
  exit 2
fi

lake_bin=${LAKE:-lake}
if ! command -v "$lake_bin" >/dev/null 2>&1; then
  echo "FAIL setup: lake binary not found: $lake_bin (set LAKE or use the dev shell)" >&2
  exit 2
fi

for input in lakefile.toml lean-toolchain Sealean.lean; do
  if [ ! -f "$root/$input" ]; then
    echo "FAIL setup: missing $root/$input" >&2
    exit 2
  fi
done
if [ ! -d "$root/Sealean" ]; then
  echo "FAIL setup: missing $root/Sealean" >&2
  exit 2
fi

core_modules=(
  Sealean.Core.Basic
  Sealean.Core.Expr
  Sealean.Core.Mem
  Sealean.Core.OTy
  Sealean.Core.ObjMem
  Sealean.Core.Stmt
  Sealean.Core.Ty
  Sealean.Core.Val
  Sealean.Semantics.Alloc
  Sealean.Semantics.Call
  Sealean.Semantics.Eval
  Sealean.Semantics.Extern
  Sealean.Semantics.ExternBridge
  Sealean.Semantics.ExternFd
  Sealean.Semantics.ExternInventory
  Sealean.Semantics.ExternProcess
  Sealean.Semantics.ExternString
  Sealean.Semantics.ExternWorld
  Sealean.Semantics.Run
  Sealean.Semantics.Step
  Sealean.Proofs.Facts
  Sealean.Proofs.Hoare
  Sealean.Proofs.While
  Sealean.Contracts.Assertion
  Sealean.Contracts.Contract
  Sealean.Contracts.Extern
  Sealean.Contracts.Footprint
  Sealean.Contracts.Frame
  Sealean.Contracts.Safety
  Sealean.External
  Sealean.External.Compose
  Sealean.External.Contract
  Sealean.External.Inputs
  Sealean.C.Frontend.Cabs
  Sealean.C.Frontend.Lexer
  Sealean.C.Frontend.Parser
  Sealean.C.Frontend.Translate
  Sealean.C.Source.Abi
  Sealean.C.Source.Candidate
  Sealean.C.Source.Exec
  Sealean.C.Source.ExternContract
  Sealean.C.Source.ExternSig
  Sealean.C.Source.ExternStep
  Sealean.C.Source.Fragment
  Sealean.C.Source.PinnedSlice
  Sealean.C.Source.Program
  Sealean.C.Source.SourceRun
  Sealean.C.Source.Syntax
  Sealean.C.Source.Typeof
  Sealean.C.Source.Typing
)

forbidden_re='^(Sealean$|Sealean\.Checks$|Sealean\.(Json|Examples|Newuidmap|Sqlite|Pillow)\.|Sealean\.C\.(Digit|GrammarTable|Lex|Literal|SourceSemantics|String)$|Sealean\.C\.Frontend$|Sealean\.C\.Frontend\.(ClangAst|ClangImport)$|Sealean\.C\.Source\.(Theorem|CallPath|Compose|HelperRuns|Public|Progress)$|Sealean\.C\.Source\.Admission\.)'

created_dirs=()
cleanup() {
  local dir
  for dir in "${created_dirs[@]}"; do
    chmod -R u+w "$dir" 2>/dev/null || true
    rm -rf "$dir" 2>/dev/null || true
  done
  return 0
}
trap cleanup EXIT INT TERM

WORK=""
fresh_copy() {
  local base dir
  base=${TMPDIR:-/tmp}
  case "$base" in
    "$root"|"$root"/*) base=/tmp ;;
  esac
  dir=$(mktemp -d "$base/sealean-targets.XXXXXX") || {
    echo "FAIL setup: cannot create temporary directory under $base" >&2
    exit 2
  }
  created_dirs+=("$dir")
  cp "$root/lakefile.toml" "$dir/lakefile.toml" || {
    echo "FAIL setup: cannot copy lakefile.toml" >&2
    exit 2
  }
  cp "$root/lean-toolchain" "$dir/lean-toolchain" || {
    echo "FAIL setup: cannot copy lean-toolchain" >&2
    exit 2
  }
  cp "$root/Sealean.lean" "$dir/Sealean.lean" || {
    echo "FAIL setup: cannot copy Sealean.lean" >&2
    exit 2
  }
  cp -R "$root/Sealean" "$dir/Sealean" || {
    echo "FAIL setup: cannot copy Sealean/" >&2
    exit 2
  }
  chmod -R a-w "$dir/Sealean" || {
    echo "FAIL setup: cannot make copied Sealean/ read-only" >&2
    exit 2
  }
  WORK=$dir
}

module_captions() {
  local log=$1
  awk '{
    for (i = 1; i < NF; i++) {
      if (($i == "Building" || $i == "Ran") &&
          $(i + 1) ~ /^Sealean(\.[A-Za-z_][A-Za-z0-9_]*)*$/) {
        print $(i + 1)
      }
    }
  }' "$log" | LC_ALL=C sort -u
}

emit_log_context() {
  local log=$1 hits
  hits=$(grep -E 'error:|unknown target' "$log" | head -n 10)
  if [ -n "$hits" ]; then
    printf '%s\n' "$hits" | sed 's/^/  | /' >&2
  else
    tail -n 5 "$log" | sed 's/^/  | /' >&2
  fi
}

compare_module_sets() {
  local expected=$1 actual=$2 label=$3 missing unexpected
  missing=$(LC_ALL=C comm -23 "$expected" "$actual")
  unexpected=$(LC_ALL=C comm -13 "$expected" "$actual")
  if [ -n "$missing" ] || [ -n "$unexpected" ]; then
    {
      echo "FAIL $label: scheduled module set differs (expected $(wc -l < "$expected" | tr -d ' ') modules, scheduled $(wc -l < "$actual" | tr -d ' '))"
      if [ -n "$missing" ]; then
        echo "  missing:"
        printf '%s\n' "$missing" | sed 's/^/    - /'
      fi
      if [ -n "$unexpected" ]; then
        echo "  unexpected:"
        printf '%s\n' "$unexpected" | sed 's/^/    - /'
      fi
    } >&2
    return 1
  fi
  return 0
}

scenario_B1() {
  local work expected actual log rc fail=0 bad_actual
  fresh_copy
  work=$WORK
  expected="$work/expected-b1.txt"
  actual="$work/actual-b1.txt"
  log="$work/lake-b1.log"
  printf '%s\n' "${core_modules[@]}" | LC_ALL=C sort -u > "$expected"

  ( cd "$work" && "$lake_bin" build --no-build -v --no-ansi SealeanCore ) >"$log" 2>&1
  rc=$?
  module_captions "$log" > "$actual"

  if [ "$rc" -ne 3 ]; then
    {
      echo "FAIL B1: lake build --no-build -v --no-ansi SealeanCore exited $rc, expected 3 (out-of-date schedule)"
      emit_log_context "$log"
    } >&2
    fail=1
  else
    bad_actual=$(grep -E "$forbidden_re" "$actual" || true)
    if [ -n "$bad_actual" ]; then
      {
        echo "FAIL B1: scheduled modules include parser/JSON, pilot, example or check modules:"
        printf '%s\n' "$bad_actual" | sed 's/^/  - /'
      } >&2
      fail=1
    fi
    compare_module_sets "$expected" "$actual" "B1" || fail=1
  fi

  if [ "$fail" -ne 0 ]; then
    return 1
  fi
  echo "PASS B1"
  return 0
}

scenario_B2() {
  local work expected actual_all actual_default log_all log_default
  local rc_all rc_default fail=0 count
  fresh_copy
  work=$WORK
  expected="$work/expected-b2.txt"
  actual_all="$work/actual-b2-all.txt"
  actual_default="$work/actual-b2-default.txt"
  log_all="$work/lake-b2-all.log"
  log_default="$work/lake-b2-default.log"

  {
    printf '%s\n' "Sealean"
    ( cd "$work" && find Sealean -type f -name '*.lean' -print ) \
      | sed 's/\.lean$//; s#/#.#g'
  } | LC_ALL=C sort -u > "$expected"

  count=$(wc -l < "$expected" | tr -d ' ')
  if [ "$count" -ne 136 ]; then
    echo "FAIL B2: fixture tree has $count tracked modules, expected 136" >&2
    fail=1
  fi

  ( cd "$work" && "$lake_bin" build --no-build -v --no-ansi SealeanAll ) >"$log_all" 2>&1
  rc_all=$?
  module_captions "$log_all" > "$actual_all"
  if [ "$rc_all" -ne 3 ]; then
    {
      echo "FAIL B2: lake build --no-build -v --no-ansi SealeanAll exited $rc_all, expected 3 (out-of-date schedule)"
      emit_log_context "$log_all"
    } >&2
    fail=1
  else
    compare_module_sets "$expected" "$actual_all" "B2 (SealeanAll)" || fail=1
  fi

  ( cd "$work" && "$lake_bin" build --no-build -v --no-ansi ) >"$log_default" 2>&1
  rc_default=$?
  module_captions "$log_default" > "$actual_default"
  if [ "$rc_default" -ne 3 ]; then
    {
      echo "FAIL B2: bare lake build --no-build -v --no-ansi exited $rc_default, expected 3 (out-of-date schedule)"
      emit_log_context "$log_default"
    } >&2
    fail=1
  else
    compare_module_sets "$expected" "$actual_default" "B2 (bare default)" || fail=1
    if [ "$rc_all" -eq 3 ] && ! LC_ALL=C cmp -s "$actual_all" "$actual_default"; then
      {
        echo "FAIL B2: bare default schedule differs from SealeanAll schedule"
        echo "  SealeanAll only:"
        LC_ALL=C comm -23 "$actual_all" "$actual_default" | sed 's/^/    - /'
        echo "  bare default only:"
        LC_ALL=C comm -13 "$actual_all" "$actual_default" | sed 's/^/    - /'
      } >&2
      fail=1
    fi
  fi

  if [ "$fail" -ne 0 ]; then
    return 1
  fi
  echo "PASS B2"
  return 0
}

status=0
for scenario in "${scenarios[@]}"; do
  case "$scenario" in
    B1) scenario_B1 || status=1 ;;
    B2) scenario_B2 || status=1 ;;
  esac
done
exit "$status"
