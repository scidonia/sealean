#!/usr/bin/env bash
# The authorization bridge gate: the kernel axiom census over the module's
# declarations, the no-`sorry` scan, the truth-table rows Check.lean evaluates,
# the gate's negative controls, and the item page.
#
# usage: run.sh [MODE...] [--only name[,name...]] [--help]
#
# Modes (the default is --axioms):
#   --axioms     build the authorization and tentative-global modules,
#                elaborate Check.lean, require exactly one `#print axioms`
#                report per census name, allowed axioms only, no sorryAx, and
#                exactly 11 `#guard` rows
#   --nosorry    scan the authorization module, the tentative-global module and
#                the directory's Lean files for a proof hole
#   --negative   mutate a copy's expected value and expected token and require
#                each to be rejected
#   --docs       require every token (17) in required-docs.txt in the item page
#   --bodies     import the closure's units, pin the rendered bodies and run the
#                executor rows (needs --dumps, --source and --build); combine
#                with --negative for the pinned table's two-sided control
#
# Options:
#   --dumps DIR    the admission dump root (--bodies)
#   --source DIR   the pinned shadow-utils tree (--bodies)
#   --build DIR    the configured build directory (--bodies)
#   --nss DIR      the shim-nss.sh output directory (--bodies; built from
#                  --source/--build when omitted)
#   --only name[,name...]  require an axiom report only for the named
#                          declarations (a narrower re-check; Check.lean is
#                          elaborated in full either way)
#   --help                 print this text
#
# Exit 0 when every selected row passed, 1 when one failed, 2 on a usage error.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd) || exit 2
cd "$root"

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
elif [ -z "${LAKE:-}" ] && [ -x "${HOME}/lean-bin/lake" ]; then
  LAKE="${HOME}/lean-bin/lake"
else
  LAKE=${LAKE:-lake}
fi

dir=tests/newuidmap/bridge/authorization
module=Sealean/Newuidmap/Bridge/Authorization.lean
tentative=Sealean/C/Source/Admission/Tentative.lean
check=$dir/Check.lean
page=docs/planning/newuidmap-semantics-authorization.md
docs_required=$dir/required-docs.txt

theorems=(
  Sealean.Newuidmap.Bridge.BackendAnswers
  Sealean.Newuidmap.Bridge.BackendAgrees
  Sealean.Newuidmap.Bridge.cVerifyRangeWith
  Sealean.Newuidmap.Bridge.cVerifyRangesWith
  Sealean.Newuidmap.Bridge.cVerifyRangeWith_eq
  Sealean.Newuidmap.Bridge.cVerifyRangeWith_refines
  Sealean.Newuidmap.Bridge.cVerifyRangeWith_accept_authorized
  Sealean.Newuidmap.Bridge.cVerifyRangeWith_backend_covers
  Sealean.Newuidmap.Bridge.cVerifyRangeWith_zero
  Sealean.Newuidmap.Bridge.verifyRange_zero
  Sealean.Newuidmap.Bridge.zeroCount_backend_positive
  Sealean.Newuidmap.Bridge.cVerifyRangeWith_reject_negative
  Sealean.Newuidmap.Bridge.verifyRange_reject_negative
  Sealean.Newuidmap.Bridge.cVerifyRangeWith_reject_singleton_other
  Sealean.Newuidmap.Bridge.cVerifyRangeWith_singleton_selfmap
  Sealean.Newuidmap.Bridge.cVerifyRangeWith_is_answer
  Sealean.Newuidmap.Bridge.cVerifyRangesWith_eq
  Sealean.Newuidmap.Bridge.cVerifyRangesWith_reject_failstop
  Sealean.Newuidmap.Bridge.haveSubUids_libSig
  Sealean.Newuidmap.Bridge.haveSubUids_no_row
  Sealean.Newuidmap.Bridge.externExec_haveSubUids
  Sealean.Newuidmap.Bridge.externStep_unregistered_faults
  Sealean.Newuidmap.Bridge.externStep_haveSubUids_faults
  Sealean.Newuidmap.Bridge.haveSubUidsDeclPrefix
  Sealean.Newuidmap.Bridge.haveSubUids_frame_fits
  Sealean.Newuidmap.Bridge.funcAt?_libFuncBlock
  Sealean.Newuidmap.Bridge.callWith_indirect_faults
  Sealean.Newuidmap.Bridge.callWith_indirect_libFunc_faults
  Sealean.C.Source.Admission.fileScopeObjectDecl
  Sealean.C.Source.Admission.ZeroObjectAt
  Sealean.C.Source.Admission.zeroBytesAt
  Sealean.C.Source.Admission.zeroObjectWith
  Sealean.C.Source.Admission.allocateGlobals
  Sealean.C.Source.Admission.Zeroable
  Sealean.C.Source.Admission.FieldsZeroable
  Sealean.C.Source.Admission.fileScopeObjectDecl_classification
  Sealean.C.Source.Admission.zeroObjectWith_spec
  Sealean.C.Source.Admission.allocateGlobals_zero_typed
  Sealean.C.Source.Admission.fileScopeObjectDecl_tentative_examples
  Sealean.C.Source.Admission.zeroObjectWith_ptr_null
  Sealean.C.Source.Admission.zeroObjectWith_integer_zero
  Sealean.C.Source.Admission.zeroObjectWith_array_components
  Sealean.C.Source.Admission.zeroObjectWith_record_components
  Sealean.C.Source.Admission.allocateGlobals_tentative_nss
  Sealean.C.Source.Admission.load_ptr_null_of_zeroObjectAt
  Sealean.C.Source.Admission.load_u8_zero_of_zeroObjectAt
  Sealean.C.Source.Admission.zeroable_nss_types
)

usage() {
  cat <<'EOF'
usage: run.sh [--axioms] [--nosorry] [--negative] [--docs] [--bodies]
              [--dumps DIR] [--source DIR] [--build DIR] [--nss DIR]
              [--only name[,name...]] [--help]
  --bodies needs --dumps, --source and --build; combine it with --negative for
  the pinned table's two-sided control
EOF
}

axioms=0 nosorry=0 negative=0 docs=0 bodies=0
only="" dumps= source= build= nss=""
while [ $# -gt 0 ]; do
  case "$1" in
    --axioms) axioms=1; shift ;;
    --nosorry) nosorry=1; shift ;;
    --negative) negative=1; shift ;;
    --docs) docs=1; shift ;;
    --bodies) bodies=1; shift ;;
    --dumps)
      [ $# -ge 2 ] && [ -n "$2" ] || { echo "run.sh: --dumps needs a value" >&2; exit 2; }
      dumps=$2; shift 2 ;;
    --source)
      [ $# -ge 2 ] && [ -n "$2" ] || { echo "run.sh: --source needs a value" >&2; exit 2; }
      source=$2; shift 2 ;;
    --build)
      [ $# -ge 2 ] && [ -n "$2" ] || { echo "run.sh: --build needs a value" >&2; exit 2; }
      build=$2; shift 2 ;;
    --nss)
      [ $# -ge 2 ] && [ -n "$2" ] || { echo "run.sh: --nss needs a value" >&2; exit 2; }
      nss=$2; shift 2 ;;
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
    -h|--help) usage; exit 0 ;;
    *) echo "run.sh: unknown argument: $1" >&2; usage >&2; exit 2 ;;
  esac
done

if [ "$axioms" -eq 0 ] && [ "$nosorry" -eq 0 ] && [ "$negative" -eq 0 ] && [ "$docs" -eq 0 ] && [ "$bodies" -eq 0 ]; then
  axioms=1
fi
if [ "$bodies" -eq 1 ]; then
  [ -n "$dumps" ] || { echo "run.sh: --bodies needs --dumps DIR" >&2; exit 2; }
  [ -n "$source" ] || { echo "run.sh: --bodies needs --source DIR" >&2; exit 2; }
  [ -n "$build" ] || { echo "run.sh: --bodies needs --build DIR" >&2; exit 2; }
fi
if [ -n "$only" ] && [ "$axioms" -eq 0 ]; then
  echo "run.sh: --only applies to the --axioms census" >&2
  exit 2
fi

selected=("${theorems[@]}")
if [ -n "$only" ]; then
  IFS=',' read -ra requested <<<"$only"
  selected=()
  for name in "${requested[@]}"; do
    name=${name//[[:space:]]/}
    if [ -z "$name" ]; then
      echo "run.sh: empty name in --only list" >&2
      exit 2
    fi
    case "$name" in
      Sealean.C.Source.Admission.*)
        selected+=("$name") ;;
      *)
        name=${name#Sealean.Newuidmap.Bridge.}
        selected+=("Sealean.Newuidmap.Bridge.${name}") ;;
    esac
  done
  if [ "${#selected[@]}" -eq 0 ]; then
    echo "run.sh: --only list is empty" >&2
    exit 2
  fi
fi

scratch=$(mktemp -d) || {
  echo "FAIL setup: cannot create a scratch directory" >&2
  exit 2
}
trap 'rm -rf "$scratch"' EXIT

passed=0
failed=0
pass() { echo "PASS $*"; passed=$((passed + 1)); }
fail() { echo "FAIL $*"; failed=$((failed + 1)); }

# --- the axiom census -------------------------------------------------------
census_names=( "${selected[@]}" )

census_check() {
  local out=$1 ok=1 name count line names_part part ax
  local -a parts
  for name in "${census_names[@]}"; do
    count=$(grep -c "^'${name}'" <<<"$out" || true)
    if [ "$count" -ne 1 ]; then
      fail "axioms ${name}: expected exactly one report, found ${count}"
      ok=0
    fi
  done
  while IFS= read -r line; do
    names_part=${line#*\[}
    names_part=${names_part%\]*}
    IFS=',' read -ra parts <<<"$names_part"
    for part in "${parts[@]}"; do
      ax=$(printf '%s' "$part" | tr -d '[:space:]')
      case "$ax" in
        ""|propext|Classical.choice|Quot.sound) ;;
        *) fail "axioms: unexpected axiom '${ax}' in: ${line}"; ok=0 ;;
      esac
    done
  done < <(grep "depends on axioms:" <<<"$out" || true)
  if grep -q "sorryAx" <<<"$out"; then
    fail "axioms: sorryAx present"
    ok=0
  fi
  if [ "$ok" -eq 1 ]; then
    pass "axioms (${#census_names[@]} reports)"
  fi
  [ "$ok" -eq 1 ]
}

axioms_mode() {
  local out guards
  if ! "$LAKE" build Sealean.Newuidmap.Bridge.Authorization \
      Sealean.C.Source.Admission.Tentative > "$scratch/build.log" 2>&1; then
    fail "build Sealean.Newuidmap.Bridge.Authorization Sealean.C.Source.Admission.Tentative"
    tail -40 "$scratch/build.log" >&2
    return 1
  fi
  pass "build Sealean.Newuidmap.Bridge.Authorization Sealean.C.Source.Admission.Tentative"
  if ! out=$("$LAKE" env lean "$check" 2>&1); then
    fail "axioms: Check.lean failed to elaborate"
    printf '%s\n' "$out" | tail -40 >&2
    return 1
  fi
  printf '%s\n' "$out"
  census_check "$out" || true
  guards=$(grep -cE '^[[:space:]]*#guard' "$check" || true)
  if [ "$guards" -eq 11 ]; then
    pass "guards (${guards} rows)"
  else
    fail "guards: expected 11 #guard rows, found ${guards}"
  fi
}

# --- the no-`sorry` scan ----------------------------------------------------
nosorry_mode() {
  local hits
  if hits=$(grep -rnE '\bsorry\b' "$module" "$tentative" "$dir" --include='*.lean' 2>/dev/null); then
    fail "no-sorry: $(tr '\n' ';' <<<"$hits")"
    return 1
  fi
  pass "no-sorry"
}

# --- the negative controls --------------------------------------------------
negative_mode() {
  local ok=1 value=$scratch/Check-value.lean token=$scratch/Check-token.lean
  if "$LAKE" env lean "$check" > "$scratch/check-control.log" 2>&1; then
    pass "negative-check-control"
  else
    fail "negative-check-control: the unmutated Check.lean failed to elaborate"
    ok=0
  fi
  sed 's/#guard decide (cVerifyRangeWith (fun _ _ => true) 1000 ⟨1000, 100, 2⟩ = true)/#guard decide (cVerifyRangeWith (fun _ _ => true) 1000 ⟨1000, 100, 2⟩ = false)/' \
    "$check" > "$value"
  if cmp -s "$check" "$value"; then
    fail "negative-value: the expected-value mutation did not apply"
    ok=0
  elif "$LAKE" env lean "$value" > "$scratch/value.log" 2>&1; then
    fail "negative-value: the mutated expected value was accepted"
    ok=0
  else
    echo "REJECT negative-value"
    pass "negative-value"
  fi
  sed 's/Sealean.Newuidmap.Bridge.cVerifyRangeWith_is_answer$/Sealean.Newuidmap.Bridge.cVerifyRangeWith_is_answer_mutated/' \
    "$check" > "$token"
  if cmp -s "$check" "$token"; then
    fail "negative-token: the expected-token mutation did not apply"
    ok=0
  elif "$LAKE" env lean "$token" > "$scratch/token.log" 2>&1; then
    fail "negative-token: the mutated expected token was accepted"
    ok=0
  else
    echo "REJECT negative-token"
    pass "negative-token"
  fi
  [ "$ok" -eq 1 ]
}

# --- the imported bodies and executor rows ----------------------------------
bodies_shim() {
  [ -n "$nss" ] && return 0
  nss=$scratch/shim
  if bash tests/newuidmap/refinement/admission/shim-nss.sh \
      --source "$source" --build "$build" --out "$nss" > "$scratch/shim.log" 2>&1; then
    return 0
  fi
  fail "bodies: shim-nss.sh did not produce its dumps"
  tail -20 "$scratch/shim.log" >&2
  return 1
}

bodies_run() {
  local table=$1 label=$2 status=0
  if "$LAKE" env lean --run "$dir/BodyRun.lean" --dumps "$dumps" \
      --source "$source" --build "$build" --nss "$nss" --table "$table" \
      > "$scratch/bodies.log" 2>&1; then
    status=0
  else
    status=$?
  fi
  grep -E '^(OBS|INFO|PASS|FAIL)' "$scratch/bodies.log" || true
  tail -1 "$scratch/bodies.log" | grep -q 'failed' && printf '%s\n' "run.sh: $label: $(tail -1 "$scratch/bodies.log")"
  return "$status"
}

bodies_mode() {
  local ok=1
  if ! "$LAKE" build Sealean.C.Source.Admission.Check \
      Sealean.C.Source.Admission.Init Sealean.C.Frontend.ClangImport \
      > "$scratch/bodies-build.log" 2>&1; then
    fail "bodies: the import modules did not build"
    tail -30 "$scratch/bodies-build.log" >&2
    return 1
  fi
  bodies_shim || return 1
  if bodies_run "$dir/bodies.tsv" unmutated; then
    pass "bodies"
  else
    fail "bodies: BodyRun rejected a pinned row"
    ok=0
  fi
  [ "$ok" -eq 1 ]
}

# The pinned table's two-sided control: a changed body token, E1's changed
# expected value and E2's changed expected value must each be rejected, while
# the unmutated table passes.
bodies_negative() {
  local ok=1
  bodies_shim || return 1
  if bodies_run "$dir/bodies.tsv" unmutated > /dev/null; then
    pass "negative-bodies-control"
  else
    fail "negative-bodies-control: the unmutated table did not pass"
    ok=0
  fi
  sed 's/map_range@16/map_range@17/' "$dir/bodies.tsv" > "$scratch/bodies-token.tsv"
  if cmp -s "$dir/bodies.tsv" "$scratch/bodies-token.tsv"; then
    fail "negative-bodies-token: the mutation did not apply"
    ok=0
  elif bodies_run "$scratch/bodies-token.tsv" token > /dev/null; then
    fail "negative-bodies-token: the mutated body token was accepted"
    ok=0
  else
    echo "REJECT negative-bodies-token"
    pass "negative-bodies-token"
  fi
  sed 's/^row\tE1\tok int 0$/row\tE1\tok int 1/' "$dir/bodies.tsv" > "$scratch/bodies-value.tsv"
  if cmp -s "$dir/bodies.tsv" "$scratch/bodies-value.tsv"; then
    fail "negative-bodies-value: the mutation did not apply"
    ok=0
  elif bodies_run "$scratch/bodies-value.tsv" value > /dev/null; then
    fail "negative-bodies-value: the mutated expected value was accepted"
    ok=0
  else
    echo "REJECT negative-bodies-value"
    pass "negative-bodies-value"
  fi
  sed 's/^row\tE2\tok int 1$/row\tE2\tok int 0/' "$dir/bodies.tsv" > "$scratch/bodies-e2-value.tsv"
  if cmp -s "$dir/bodies.tsv" "$scratch/bodies-e2-value.tsv"; then
    fail "negative-bodies-e2-value: the mutation did not apply"
    ok=0
  elif bodies_run "$scratch/bodies-e2-value.tsv" e2-value > /dev/null; then
    fail "negative-bodies-e2-value: the mutated expected value was accepted"
    ok=0
  else
    echo "REJECT negative-bodies-e2-value"
    pass "negative-bodies-e2-value"
  fi
  [ "$ok" -eq 1 ]
}

# --- the item page ----------------------------------------------------------
docs_mode() {
  local missing=0 token
  if [ ! -f "$page" ] || [ ! -s "$page" ]; then
    fail "docs-page: ${page} is missing or empty"
    return 1
  fi
  pass "docs-page"
  while IFS= read -r token; do
    [ -n "$token" ] || continue
    if ! grep -Fq -- "$token" "$page"; then
      fail "docs-tokens: missing '${token}'"
      missing=1
    fi
  done < "$docs_required"
  if [ "$missing" -eq 0 ]; then
    pass "docs-tokens"
  fi
  [ "$missing" -eq 0 ]
}

[ "$axioms" -eq 1 ] && { axioms_mode || true; }
[ "$nosorry" -eq 1 ] && { nosorry_mode || true; }
[ "$negative" -eq 1 ] && { negative_mode || true; }
[ "$bodies" -eq 1 ] && { bodies_mode || true; }
[ "$bodies" -eq 1 ] && [ "$negative" -eq 1 ] && { bodies_negative || true; }
[ "$docs" -eq 1 ] && { docs_mode || true; }

if [ "$failed" -ne 0 ]; then
  exit 1
fi
exit 0
