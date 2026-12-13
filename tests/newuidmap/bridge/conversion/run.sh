#!/usr/bin/env bash
# The newuidmap C-semantics bridge census and axiom gate.
#
# Builds the two bridge modules, elaborates Check.lean (which runs the
# `#print axioms` census and the evaluator-level fixture rows), and checks the
# five census rows that measure the source layer's program inventory, the
# construct gap on both sides, the errno projection and the page counts.
#
# usage: run.sh [--only name[,name...]]
#
#   --only   require an axiom report only for the named declarations (a
#            narrower re-check); Check.lean is elaborated in full either way.
#
# Exit 0 when every row passed, 1 when one failed, 2 on a usage error.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd) || exit 2
cd "$root"

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
else
  LAKE=${LAKE:-lake}
fi

usage() {
  cat <<'EOF'
usage: run.sh [--only name[,name...]]
  --only   require an axiom report only for the named declarations
EOF
}

only=""
while [ $# -gt 0 ]; do
  case "$1" in
    --only)
      if [ $# -lt 2 ] || [ -z "$2" ]; then
        echo "run.sh: --only needs a comma-separated name list" >&2
        exit 2
      fi
      only=$2
      shift 2
      ;;
    --only=*)
      only=${1#--only=}
      if [ -z "$only" ]; then
        echo "run.sh: --only needs a comma-separated name list" >&2
        exit 2
      fi
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "run.sh: unknown argument: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

theorems=(
  returned_eq_some
  ExecBridge.obs_unique
  twoStmt_halts
  twoStmt_returns
  twoStmtBridge
  shippedProgram_no_conversion
  extern_layer_strtoumax
  sStep_strtoumax_externCall
  strtoumax_contract_base_zero
  contractCall_strtoumax_base_zero
  memOfWorld_errno_blind
  evalAddr_local_faults
  externContractsHold_memcpy
  not_externContractsHold_unregistered
)

if [ -n "$only" ]; then
  IFS=',' read -ra requested <<<"$only"
  theorems=()
  for name in "${requested[@]}"; do
    name=${name#Sealean.Newuidmap.Bridge.}
    name=${name//[[:space:]]/}
    if [ -z "$name" ]; then
      echo "run.sh: empty name in --only list" >&2
      exit 2
    fi
    theorems+=("$name")
  done
  if [ "${#theorems[@]}" -eq 0 ]; then
    echo "run.sh: --only list is empty" >&2
    exit 2
  fi
fi

"$LAKE" build Sealean.Newuidmap.Bridge.Interface Sealean.Newuidmap.Bridge.Conversion

if ! out=$("$LAKE" env lean tests/newuidmap/bridge/conversion/Check.lean 2>&1); then
  printf '%s\n' "$out"
  echo "run.sh: Check.lean failed to elaborate" >&2
  exit 1
fi
printf '%s\n' "$out"

if ! fixtures=$("$LAKE" env lean tests/newuidmap/bridge/conversion/Fixtures.lean 2>&1); then
  printf '%s\n' "$fixtures"
  echo "run.sh: Fixtures.lean failed to elaborate" >&2
  exit 1
fi
printf '%s\n' "$fixtures"

status=0
fail() {
  echo "FAIL $1: $2" >&2
  status=1
}
pass() {
  echo "PASS $1"
}

# B1: the bridge directory holds at least the two S0 modules. Sibling
# bridge modules (Authorization, Serialization, Write, Environment, Pilot)
# are added by the parallel bridge items, so this is a containment check.
bridge_files=$(find Sealean/Newuidmap/Bridge -maxdepth 1 -type f -name '*.lean' \
  -printf '%f\n' | sort)
missing=""
for f in Conversion.lean Interface.lean; do
  printf '%s\n' "$bridge_files" | grep -qx "$f" || missing="$missing $f"
done
if [ -n "$missing" ]; then
  fail census-b1 "missing bridge module(s):$missing"
else
  pass census-b1
fi

# B2: the source layer emits exactly one translation unit, the JSON reader.
emitted=$(grep -c '^sourceProgram (' Sealean/C/Source/Program.lean || true)
if [ "$emitted" != "1" ]; then
  fail census-b2 "expected one sourceProgram command, got $emitted"
else
  cs=$(grep -o 'include_str "[^"]*\.c"' Sealean/C/Source/Program.lean || true)
  hs=$(grep -o 'include_str "[^"]*\.h"' Sealean/C/Source/Program.lean || true)
  if printf '%s\n' "$cs" | grep -qv 'c/json_parser\.c"' || \
     printf '%s\n' "$hs" | grep -qv 'c/json_parser\.h"'; then
    fail census-b2 "unexpected include: $cs $hs"
  else
    pass census-b2
  fi
fi

# B3: the construct gap on both sides, with an affirmative control.
b3=0
grep -q '| generic' Sealean/C/Source/Admission/IR.lean || b3=1
grep -q '| stmtExpr' Sealean/C/Source/Admission/IR.lean || b3=1
grep -q 'CabsEgeneric' Sealean/C/Frontend/Translate.lean || b3=1
grep -q 'CabsEgcc_statement' Sealean/C/Frontend/Translate.lean || b3=1
sx=$(sed -n '/^inductive SExpr where/,/^deriving/p' Sealean/C/Source/Syntax.lean)
ss=$(sed -n '/^inductive SStmt where/,/^deriving/p' Sealean/C/Source/Syntax.lean)
printf '%s\n' "$sx" | grep -q '| index' || b3=1
printf '%s\n' "$ss" | grep -q '| externCall' || b3=1
if printf '%s\n' "$sx" | grep -q 'generic'; then b3=1; fi
if printf '%s\n' "$ss" | grep -q 'stmtExpr'; then b3=1; fi
# The addressable-local form exists in the source vocabulary but the frontend
# never emits it; both halves of the gap are measured here.
grep -q '| declCell' Sealean/C/Source/Syntax.lean || b3=1
grep -q '| declCell' Sealean/C/Source/Typing.lean || b3=1
if grep -q 'declCell' Sealean/C/Frontend/Translate.lean; then b3=1; fi
ng=$(awk -F'\t' '$1=="generic-selection" && $2=="get_map_ranges"' \
  c/newuidmap/admission/constructs.tsv | wc -l)
ns=$(awk -F'\t' '$1=="stmt-expr" && $2=="get_map_ranges"' \
  c/newuidmap/admission/constructs.tsv | wc -l)
[ "$ng" = 3 ] || b3=1
[ "$ns" = 4 ] || b3=1
for a in 49 59 66 73; do
  awk -F'\t' '$1=="stmt-expr" && $2=="get_map_ranges"' \
    c/newuidmap/admission/constructs.tsv | grep -q "lib/idmapping.c:$a" || b3=1
done
for a in 59 66 73; do
  awk -F'\t' '$1=="generic-selection" && $2=="get_map_ranges"' \
    c/newuidmap/admission/constructs.tsv | grep -q "lib/idmapping.c:$a" || b3=1
done
if [ "$b3" -ne 0 ]; then
  fail census-b3 "construct census differs (admission IR, Translate, Syntax or constructs.tsv)"
else
  pass census-b3
fi

# B4: errno is absent from the source state and present in the contract world.
b4=0
sstate=$(sed -n '/^structure SState where/,/^$/p' Sealean/C/Source/Exec.lean)
world=$(sed -n '/^structure World where/,/^$/p' Sealean/Semantics/ExternWorld.lean)
printf '%s\n' "$sstate" | grep -q 'errno' && b4=1
printf '%s\n' "$sstate" | grep -q 'mem : Mem' || b4=1
printf '%s\n' "$world" | grep -q 'errno' || b4=1
grep -q 'Except Fault (Mem × Val)' Sealean/C/Source/Exec.lean || b4=1
if [ "$b4" -ne 0 ]; then
  fail census-b4 "errno/projection census differs (SState, World or Exec)"
else
  pass census-b4
fi

# B5: the page's declared counts match this run and Check.lean.
page=docs/planning/newuidmap-semantics.md
b5=0
[ -f "$page" ] || b5=1
if [ "$b5" -eq 0 ]; then
  census=$(grep -oE 'census rows: [0-9]+' "$page" | awk '{print $3}')
  guards=$(grep -oE 'guard rows: [0-9]+' "$page" | awk '{print $3}')
  [ "$census" = "5" ] || b5=1
  [ "$guards" = "5" ] || b5=1
  actual=$(grep -cE '^[[:space:]]*#guard' tests/newuidmap/bridge/conversion/Fixtures.lean || true)
  [ "$actual" = "5" ] || b5=1
fi
if [ "$b5" -ne 0 ]; then
  fail census-b5 "page counts or Check.lean guard rows differ"
else
  pass census-b5
fi

# Axiom census: exactly one report per listed name, allowed set only, no sorryAx.
for name in "${theorems[@]}"; do
  count=$(grep -c "^'Sealean.Newuidmap.Bridge.${name}'" <<<"$out" || true)
  if [ "$count" -ne 1 ]; then
    fail "axioms-${name}" "expected exactly one report, found ${count}"
  fi
done

reports=$out
if [ -n "$only" ]; then
  reports=""
  while IFS= read -r line; do
    for name in "${theorems[@]}"; do
      case "$line" in
        "'Sealean.Newuidmap.Bridge.${name}'"*) reports+="${line}"$'\n'; break ;;
      esac
    done
  done <<<"$out"
fi

while IFS= read -r line; do
  names=${line#*\[}
  names=${names%\]}
  IFS=',' read -ra parts <<<"$names"
  for part in "${parts[@]}"; do
    ax=$(printf '%s' "$part" | tr -d '[:space:]')
    case "$ax" in
      propext|Classical.choice|Quot.sound) ;;
      *)
        fail axioms "unexpected axiom '$ax' in: $line"
        ;;
    esac
  done
done < <(grep "depends on axioms:" <<<"$reports")

if grep -q "sorryAx" <<<"$reports"; then
  fail axioms "sorryAx present"
fi

exit "$status"
