#!/usr/bin/env bash
# Build Sealean.External, check the E3 opaque route fixture imports and
# no-manual-AST scan with controls, stage and elaborate OpaqueRouteFixture.lean,
# run the E3 declaration-contract check, the controlled axiom census and the
# three E3 behavior rows, and check the required rows and count.
#
# usage: check-e3.sh [--help]
#
# Exit 0 when every check passed; 1 on a row or check failure; 2 on a usage,
# setup or build error. It writes only a temporary stage directory and `.lake`.
set -uo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root" || exit 2

usage() {
  cat <<'EOF'
usage: check-e3.sh [--help]
  (no args)  build Sealean.External, check the E3 fixture imports and the
             no-manual-AST scan with controls, stage OpaqueRouteFixture.lean,
             run OpaqueRouteDeclarationCheck.lean, the controlled axiom census
             for OpaqueRouteAxiomCheck.lean, and OpaqueRouteRun.lean, and
             check the required E3 rows and count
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

export LEAN_NUM_THREADS=1

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
else
  LAKE=${LAKE:-lake}
fi
export LAKE

required=(
  tests/external/OpaqueRouteFixture.lean
  tests/external/OpaqueRouteDeclarationCheck.lean
  tests/external/OpaqueRouteAxiomCheck.lean
  tests/external/OpaqueRouteRun.lean
  tests/external/fixtures/opaque_helper.c.i
  tests/external/fixtures/opaque_candidate.c.i
  Sealean/External.lean
  Sealean/External/Inputs.lean
  Sealean/C/Source/PinnedSlice.lean
  Sealean/C/Source/Candidate.lean
  Sealean/C/Frontend/Translate.lean
)
for f in "${required[@]}"; do
  if [ ! -f "$f" ]; then
    echo "setup: missing $f" >&2
    exit 2
  fi
done

stage=$(mktemp -d) || exit 2
trap 'rm -rf "$stage"' EXIT

mkdir -p "$stage/leanlib" "$stage/controls"

if ! build_out=$("$LAKE" build Sealean.External 2>&1); then
  printf '%s\n' "$build_out" >&2
  exit 2
fi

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

manual_ast_scan_file() {
  code_only "$1" | grep -nE \
    '(^|[^A-Za-z0-9_])(externCall|funcs[[:space:]]*:=|Program[[:space:]]*\.[[:space:]]*mk)([^A-Za-z0-9_]|$)' \
    || true
}

axiom_census=(
  RoutePinnedHelper_check
  RoutePinnedHelper_mutant_check
  RouteCandidateHelper_check
  RouteCandidateBound_check
  RoutePinnedHelper_typed
  RoutePinnedHelper_mutant_typed
  RouteCandidateHelper_typed
  RouteCandidateBound_typed
  RoutePinnedHelper_mutation
)

# Check one axiom census report against the expected declaration names.
axiom_census_check() {
  local report=$1
  shift
  local expected=("$@")
  local ok=1
  local name count line names_part part ax
  for name in "${expected[@]}"; do
    count=$(grep -cF "'${name}'" <<<"$report" || true)
    if [ "$count" -ne 1 ]; then
      echo "FAIL e3-axioms-${name}: expected exactly one report, found $count" >&2
      ok=0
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
          echo "FAIL e3-axioms: unexpected axiom '${ax}' in: ${line}" >&2
          ok=0
          ;;
      esac
    done
  done < <(grep "depends on axioms:" <<<"$report" || true)
  if grep -q "sorryAx" <<<"$report"; then
    echo "FAIL e3-axioms: sorryAx present" >&2
    ok=0
  fi
  [ "$ok" -eq 1 ]
}

fixture_imports_of() {
  grep -E '^[[:space:]]*import[[:space:]]' "$1" \
    | sed 's/^[[:space:]]*//; s/[[:space:]]*$//' || true
}

fixture_imports=$(fixture_imports_of tests/external/OpaqueRouteFixture.lean)
if [ "$fixture_imports" = "import Sealean.External" ]; then
  echo "PASS e3-fixture-imports"
else
  echo "FAIL e3-fixture-imports: OpaqueRouteFixture.lean must import only Sealean.External (got: ${fixture_imports:-none})" >&2
  status=1
fi

printf '%s\n' 'def bad : Program := { funcs := [{ name := "helper", ret := .void, params := [], body := SStmt.externCall "external_opaque_add" [] none }] }' \
  > "$stage/controls/manual_hit.lean"
printf '%s\n' 'def clean : Nat := 1' > "$stage/controls/manual_clean.lean"
printf '%s\n' '-- externCall' '/- externCall -/' > "$stage/controls/manual_comment.lean"
if [ -n "$(manual_ast_scan_file "$stage/controls/manual_hit.lean")" ] \
    && [ -z "$(manual_ast_scan_file "$stage/controls/manual_clean.lean")" ] \
    && [ -z "$(manual_ast_scan_file "$stage/controls/manual_comment.lean")" ]; then
  echo "PASS e3-control-manual-ast-scan"
else
  echo "FAIL e3-control-manual-ast-scan: synthetic manual-AST hit or clean/comment controls behaved unexpectedly" >&2
  status=1
fi

fixture_ast_hits=$(manual_ast_scan_file tests/external/OpaqueRouteFixture.lean)
if [ -z "$fixture_ast_hits" ]; then
  echo "PASS e3-no-manual-externcall-ast"
else
  echo "FAIL e3-no-manual-externcall-ast: manual AST construction in tests/external/OpaqueRouteFixture.lean" >&2
  printf '%s\n' "$fixture_ast_hits" | sed "s|^|tests/external/OpaqueRouteFixture.lean:|" >&2
  status=1
fi

fixture_ok=1
if ! fixture_out=$("$LAKE" env lean -R tests/external \
    -o "$stage/leanlib/OpaqueRouteFixture.olean" \
    -i "$stage/leanlib/OpaqueRouteFixture.ilean" \
    tests/external/OpaqueRouteFixture.lean 2>&1); then
  printf '%s\n' "$fixture_out" >&2
  echo "FAIL e3-fixture: OpaqueRouteFixture.lean failed to elaborate" >&2
  fixture_ok=0
  status=1
else
  echo "PASS e3-fixture"
fi

if [ "$fixture_ok" -eq 1 ]; then
  lean_path="$stage/leanlib:$("$LAKE" env printenv LEAN_PATH)"

  if ! decl_out=$(LEAN_PATH="$lean_path" "$LAKE" env lean \
      tests/external/OpaqueRouteDeclarationCheck.lean 2>&1); then
    printf '%s\n' "$decl_out"
    echo "FAIL e3-declaration-contract: OpaqueRouteDeclarationCheck.lean failed to elaborate" >&2
    status=1
  else
    printf '%s\n' "$decl_out"
    if ! printf '%s' "$decl_out" | grep -Fq -- "PASS e3-declaration-contract"; then
      echo "FAIL e3-declaration-contract: expected output containing PASS e3-declaration-contract" >&2
      status=1
    fi
  fi

  printf '%s\n' \
    "'Decl.a' depends on axioms: [propext, Classical.choice, Quot.sound]" \
    "'Decl.b' depends on axioms: [propext]" > "$stage/controls/axioms_clean.txt"
  printf '%s\n' \
    "'Decl.a' depends on axioms: [propext]" \
    "'Decl.b' depends on axioms: [propext, mysteryAx]" > "$stage/controls/axioms_unexpected.txt"
  printf '%s\n' \
    "'Decl.a' depends on axioms: [sorryAx]" \
    "'Decl.b' depends on axioms: [propext]" > "$stage/controls/axioms_sorry.txt"
  printf '%s\n' \
    "'Decl.a' depends on axioms: [propext]" > "$stage/controls/axioms_missing.txt"
  printf '%s\n' \
    "'Decl.a' depends on axioms: [propext]" \
    "'Decl.a' depends on axioms: [propext]" \
    "'Decl.b' depends on axioms: [propext]" > "$stage/controls/axioms_duplicate.txt"
  if axiom_census_check "$(cat "$stage/controls/axioms_clean.txt")" Decl.a Decl.b \
        >/dev/null 2>&1 \
      && ! axiom_census_check "$(cat "$stage/controls/axioms_unexpected.txt")" Decl.a Decl.b \
        >/dev/null 2>&1 \
      && ! axiom_census_check "$(cat "$stage/controls/axioms_sorry.txt")" Decl.a Decl.b \
        >/dev/null 2>&1 \
      && ! axiom_census_check "$(cat "$stage/controls/axioms_missing.txt")" Decl.a Decl.b \
        >/dev/null 2>&1 \
      && ! axiom_census_check "$(cat "$stage/controls/axioms_duplicate.txt")" Decl.a Decl.b \
        >/dev/null 2>&1; then
    echo "PASS e3-control-axiom-census"
  else
    echo "FAIL e3-control-axiom-census: a synthetic census report was classified unexpectedly" >&2
    status=1
  fi

  if ! axiom_out=$(LEAN_PATH="$lean_path" "$LAKE" env lean \
      tests/external/OpaqueRouteAxiomCheck.lean 2>&1); then
    printf '%s\n' "$axiom_out"
    echo "FAIL e3-axioms: OpaqueRouteAxiomCheck.lean failed to elaborate" >&2
    status=1
  else
    printf '%s\n' "$axiom_out"
    if axiom_census_check "$axiom_out" "${axiom_census[@]}"; then
      echo "PASS e3-axioms"
    else
      status=1
    fi
  fi

  rows_out=$(LEAN_PATH="$lean_path" "$LAKE" env lean --run \
      tests/external/OpaqueRouteRun.lean 2>&1)
  rows_rc=$?
  printf '%s\n' "$rows_out"
  if [ "$rows_rc" -eq 2 ]; then
    exit 2
  elif [ "$rows_rc" -ne 0 ]; then
    status=1
  fi
  if [ "$rows_rc" -eq 0 ] \
      && printf '%s' "$rows_out" | grep -qx "PASS e3-pinned-route" \
      && printf '%s' "$rows_out" | grep -qx "PASS e3-candidate-route" \
      && printf '%s' "$rows_out" | grep -qx "PASS e3-api-wrappers" \
      && printf '%s' "$rows_out" | grep -qx "3 passed, 0 failed"; then
    echo "PASS e3-rows-coverage"
  else
    echo "FAIL e3-rows-coverage: expected PASS e3-pinned-route, PASS e3-candidate-route, PASS e3-api-wrappers and 3 passed, 0 failed" >&2
    status=1
  fi
fi

exit "$status"
