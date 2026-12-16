#!/usr/bin/env bash
# Build the front-end modules and run the newuidmap grammar driver.
#
# usage: check.sh [--admit | --refusals | --exec | --docs | --axioms | --help]
#
# With no argument the driver runs the four row groups and prints
# `22 passed, 0 failed`. `--axioms` elaborates Check.lean and requires one
# axiom report per source-typing theorem, naming only the repository's allowed
# axioms with no `sorryAx`. Exit status: 0 when every selected row passed, 1 on
# a row failure and 2 on a usage or setup error. The script writes only a
# temporary file and `.lake`.
set -uo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$root" || exit 2

usage() {
  cat <<'EOF'
usage: check.sh [--admit | --refusals | --exec | --docs | --axioms | --help]
  --admit     translate units/check.c.i and units/format.c.i
  --refusals  refuse refusal/*.c.i per the manifest and check their twins
  --exec      assert a varargs argument passes through at its own type
  --docs      require docs/planning/newuidmap-grammar.md to state the slice
  --axioms    print the source-typing theorems' axiom reports
  (no args)   run the four row groups
  --help      show this message
EOF
}

case "${1:-}" in
  --help|-h)
    [ $# -eq 1 ] || { usage >&2; exit 2; }
    usage
    exit 0
    ;;
  --admit|--refusals|--exec|--docs|--axioms)
    [ $# -eq 1 ] || { usage >&2; exit 2; }
    ;;
  "")
    ;;
  *)
    usage >&2
    exit 2
    ;;
esac

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
else
  LAKE=${LAKE:-lake}
fi

if ! "$LAKE" build Sealean.C.Frontend.Parser Sealean.C.Frontend.Translate \
    Sealean.C.Source.Exec Sealean.C.Source.Program; then
  exit 2
fi

if [ "${1:-}" = "--axioms" ]; then
  out=$(mktemp) || exit 2
  trap 'rm -f "$out"' EXIT
  if ! "$LAKE" env lean tests/newuidmap/grammar/Check.lean > "$out" 2>&1; then
    cat "$out"
    exit 2
  fi
  passed=0
  failed=0
  check_axioms() {
    local name=$1 line list bad
    line=$(grep -F "'Sealean.C.Source.$name'" "$out" | head -1)
    if [ -z "$line" ]; then
      echo "FAIL axiom $name: no report"
      failed=$((failed + 1))
      return
    fi
    if printf '%s\n' "$line" | grep -q 'sorryAx'; then
      echo "FAIL axiom $name: sorryAx"
      failed=$((failed + 1))
      return
    fi
    if printf '%s\n' "$line" | grep -q 'does not depend on any axioms'; then
      echo "PASS axiom $name"
      passed=$((passed + 1))
      return
    fi
    list=$(printf '%s\n' "$line" | sed -n 's/.*depends on axioms: \[\(.*\)\]$/\1/p')
    if [ -z "$list" ]; then
      echo "FAIL axiom $name: unparsed report"
      failed=$((failed + 1))
      return
    fi
    bad=$(printf '%s\n' "$list" | tr ',' '\n' |
      sed 's/^ *//;s/ *$//' |
      grep -v -E '^(propext|Classical\.choice|Quot\.sound)$' || true)
    if [ -n "$bad" ]; then
      echo "FAIL axiom $name: unexpected axioms: $(printf '%s' "$bad" | tr '\n' ' ')"
      failed=$((failed + 1))
      return
    fi
    echo "PASS axiom $name"
    passed=$((passed + 1))
  }
  for name in libAssignable_sound checkVarArgs_sound checkLibArgs_sound \
      checkExpr_sound checkStmt_sound offsetofCheck_sound; do
    check_axioms "$name"
  done
  echo "$passed passed, $failed failed"
  [ "$failed" -eq 0 ] || exit 1
  exit 0
fi

"$LAKE" env lean --run tests/newuidmap/grammar/GrammarRun.lean "$@"
status=$?
exit "$status"
