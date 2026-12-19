#!/usr/bin/env bash
# Build the field-store modules, stage FieldStoreFixture, run the field-store
# rows, scan the covered Lean files for `sorry`, and require the axiom census.
#
# usage: check.sh [--help]
#
# Exit 0 when every row passed and the census is within
# `{propext, Classical.choice, Quot.sound}` with no `sorryAx`; 1 on a row,
# sorry-scan or axiom failure; 2 on a usage or setup error. It writes only a
# temporary stage directory and `.lake`.
set -uo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$root" || exit 2

usage() {
  cat <<'EOF'
usage: check.sh [--help]
  (no args)  build the modules, run FieldStoreRun.lean rows, scan for sorry,
             and run AxiomCheck.lean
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
  tests/frontend/field-store/FieldStoreFixture.lean
  tests/frontend/field-store/FieldStoreRun.lean
  tests/frontend/field-store/AxiomCheck.lean
)
for f in "${owned_lean[@]}"; do
  if [ ! -f "$f" ]; then
    echo "setup: missing $f" >&2
    exit 2
  fi
done

if ! "$LAKE" env lean -R tests/frontend/field-store \
    -o "$stage/leanlib/FieldStoreFixture.olean" \
    -i "$stage/leanlib/FieldStoreFixture.ilean" \
    tests/frontend/field-store/FieldStoreFixture.lean; then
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

LEAN_PATH="$lean_path" "$LAKE" env lean --run tests/frontend/field-store/FieldStoreRun.lean
rows_rc=$?
if [ "$rows_rc" -eq 2 ]; then
  exit 2
elif [ "$rows_rc" -ne 0 ]; then
  status=1
fi

census=(
  Sealean.C.Source.inferExprWith_addrOfField_lowers
  Sealean.C.Source.inferLValueWith_field_lowers
  Sealean.C.Source.inferExprWith_checks
  Sealean.C.Source.inferLValueWith_checks
  Sealean.C.Source.inferExprWith_sound
  Sealean.C.Source.inferLValueWith_sound
  fieldStore_inferLValue
  fieldAddr_inferExpr
  unknownField_refusal_named
  syncSlice_prog_checks
  syncSlice_prog_typed
  shipped_progs_check
  shipped_progs_typed
  mutation_changes_term
)

if ! ax_out=$(LEAN_PATH="$lean_path" "$LAKE" env lean tests/frontend/field-store/AxiomCheck.lean 2>&1); then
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
