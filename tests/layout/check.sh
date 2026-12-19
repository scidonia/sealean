#!/usr/bin/env bash
# Build the layout-registry modules, stage LayoutFixture, run the layout rows,
# scan the owned Lean files for `sorry`, and require the axiom census.
#
# usage: check.sh [--help]
#
# Exit 0 when every row passed and the census is within
# `{propext, Classical.choice, Quot.sound}` with no `sorryAx`; 1 on a row,
# sorry-scan or axiom failure; 2 on a usage or setup error. It writes only a
# temporary stage directory and `.lake`.
set -uo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root" || exit 2

usage() {
  cat <<'EOF'
usage: check.sh [--help]
  (no args)  build the modules, run LayoutRun.lean rows, scan for sorry, and
             run AxiomCheck.lean
  --help     show this message
EOF
}

case "${1:-}" in
  --help|-h)
    [ $# -eq 1 ] || { usage >&2; exit 2; }
    usage
    exit 0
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

stage=$(mktemp -d) || exit 2
trap 'rm -rf "$stage"' EXIT

mkdir -p "$stage/leanlib"

if ! "$LAKE" build Sealean.C.Source.Typing Sealean.C.Frontend.Translate \
    Sealean.C.Frontend.Parser; then
  exit 2
fi

owned_lean=(
  Sealean/C/Source/Typing.lean
  Sealean/C/Frontend/Translate.lean
  tests/layout/LayoutFixture.lean
  tests/layout/LayoutRun.lean
  tests/layout/AxiomCheck.lean
)
for f in "${owned_lean[@]}"; do
  if [ ! -f "$f" ]; then
    echo "setup: missing $f" >&2
    exit 2
  fi
done

if ! "$LAKE" env lean -R tests/layout \
    -o "$stage/leanlib/LayoutFixture.olean" \
    -i "$stage/leanlib/LayoutFixture.ilean" \
    tests/layout/LayoutFixture.lean; then
  exit 2
fi

lean_path="$stage/leanlib:$("$LAKE" env printenv LEAN_PATH)"
status=0

# The source with `--` line comments and nested `/- -/` block comments removed,
# so a prose mention of a scan token cannot be read as a declaration.
code_only() {
  awk '
    BEGIN { depth = 0 }
    {
      line = $0; out = ""; i = 1
      while (i <= length(line)) {
        two = substr(line, i, 2)
        if (depth > 0) {
          if (two == "/-") { depth++; i += 2; continue }
          if (two == "-/") { depth--; i += 2; continue }
          i++; continue
        }
        if (two == "--") { break }
        if (two == "/-") { depth++; i += 2; continue }
        out = out substr(line, i, 1); i++
      }
      print out
    }' "$1"
}

sorry_hits=0
for f in "${owned_lean[@]}"; do
  hits=$(code_only "$f" | grep -nE '(^|[^A-Za-z0-9_])sorry([^A-Za-z0-9_]|$)' || true)
  if [ -n "$hits" ]; then
    echo "FAIL sorry-scan: sorry in $f" >&2
    printf '%s\n' "$hits" | sed "s|^|$f:|" >&2
    sorry_hits=1
  fi
done
if [ "$sorry_hits" -eq 0 ]; then
  echo "PASS sorry-scan"
else
  status=1
fi

LEAN_PATH="$lean_path" "$LAKE" env lean --run tests/layout/LayoutRun.lean
rows_rc=$?
if [ "$rows_rc" -eq 2 ]; then
  exit 2
elif [ "$rows_rc" -ne 0 ]; then
  status=1
fi

census=(
  Sealean.C.Source.layoutError?_none_iff
  Sealean.C.Source.fieldCheckWith_sound
  Sealean.C.Source.addrFieldCheckWith_sound
  Sealean.C.Source.decayCheckWith_sound
  Sealean.C.Source.offsetofCheckWith_sound
  Sealean.C.Source.checkExprWith_sound
  Sealean.C.Source.checkLValueWith_sound
  Sealean.C.Source.checkArgsWith_sound
  Sealean.C.Source.checkVarArgsWith_sound
  Sealean.C.Source.checkLibArgsWith_sound
  Sealean.C.Source.initTypingBWith_sound
  Sealean.C.Source.checkStmtWith_sound
  Sealean.C.Source.checkProgramWith_sound
  layoutOK_syncSem
  layoutOK_rejects_outOfBounds
  layoutOK_rejects_misaligned
  layoutOK_rejects_nonMultiple
  registries_coexist
  checkExprWith_syncSem
  sliceProgram_checks_syncSem
  shipped_registry_rejects_syncSem
  inferExprWith_wrongOffset_refused
  inferExprWith_wrongSize_refused
  layoutOK_gates_field_check
)

if ! ax_out=$(LEAN_PATH="$lean_path" "$LAKE" env lean tests/layout/AxiomCheck.lean 2>&1); then
  printf '%s\n' "$ax_out"
  echo "FAIL axioms: AxiomCheck.lean failed to elaborate" >&2
  status=1
else
  printf '%s\n' "$ax_out"
  ax_ok=1
  for name in "${census[@]}"; do
    count=$(grep -cF "'${name}'" <<<"$ax_out" || true)
    if [ "$count" -ne 1 ]; then
      echo "FAIL axioms-${name}: expected exactly one report, found $count" >&2
      ax_ok=0
    fi
  done
  while IFS= read -r line; do
    names_part=${line#*\[}
    names_part=${names_part%\]}
    IFS=',' read -ra parts <<<"$names_part"
    for part in "${parts[@]}"; do
      ax=$(printf '%s' "$part" | tr -d '[:space:]')
      case "$ax" in
        ""|propext|Classical.choice|Quot.sound) ;;
        *)
          echo "FAIL axioms: unexpected axiom '${ax}' in: ${line}" >&2
          ax_ok=0
          ;;
      esac
    done
  done < <(grep "depends on axioms:" <<<"$ax_out" || true)
  if grep -q "sorryAx" <<<"$ax_out"; then
    echo "FAIL axioms: sorryAx present" >&2
    ax_ok=0
  fi
  if [ "$ax_ok" -eq 1 ]; then
    echo "PASS axioms"
  else
    status=1
  fi
fi

exit "$status"
