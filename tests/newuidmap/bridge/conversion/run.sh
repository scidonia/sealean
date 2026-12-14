#!/usr/bin/env bash
# The newuidmap C-semantics bridge census and axiom gate.
#
# Builds the two bridge modules, elaborates Check.lean (which runs the
# `#print axioms` census and the evaluator-level fixture rows), Fixtures.lean and
# ContractFixtures.lean, and checks the five S0 census rows plus the D3a
# contract rows B6/B7, the module source scan and the negative controls.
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
  byteDenotes_iff_denotes
  base0Accepts_iff_accepts
  base0_parseRef_ok_iff
  parseRowsBytes_sound
  parseRowsBytes_accepts
  a2iRefBytes_eq_zero_iff
  a2iRefBytes_eq_neg_one_iff
  a2iErrnoBytes_eq_range_iff
  strtoumaxBase0_hex_witness
  strtoumaxBase0_octal_witness
  strtoumaxBase0_negative_witness
  strtoumaxBase0_overflow_witness
  strtoimaxBase0_min_witness
  strtoimaxBase0_overflow_witness
  externStep_base0_post
  witnessOracle_base0_witnessArgs
  pinned_conversion_externStep
  pinned_conversion_consumer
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

if ! contract_fixtures=$("$LAKE" env lean tests/newuidmap/bridge/conversion/ContractFixtures.lean 2>&1); then
  printf '%s\n' "$contract_fixtures"
  echo "run.sh: ContractFixtures.lean failed to elaborate" >&2
  exit 1
fi
printf '%s\n' "$contract_fixtures"

status=0
fail() {
  echo "FAIL $1: $2" >&2
  status=1
}
pass() {
  echo "PASS $1"
}

conversion_module=Sealean/Newuidmap/Bridge/Conversion.lean
conversion_page=docs/planning/newuidmap-semantics-conversion.md
conversion_page_tokens=(
  StrtoumaxBase0Post
  StrtoimaxBase0Post
  Base0OracleContract
  externStep_base0_post
  base0_parseRef_ok_iff
  parseRowsBytes_sound
  a2iRefBytes_eq_zero_iff
  a2iErrnoBytes_eq_range_iff
  pinned_conversion_consumer
)
module_required_tokens=(
  bytesToChars
  ByteDenotes
  ByteAccepts
  Base0Pre
  Base0End
  Base0ScanAt
  strtoumaxBase0Value
  strtoimaxBase0Value
  StrtoumaxBase0Post
  StrtoimaxBase0Post
  Base0Post
  Base0OracleContract
  ByteRowInputs
  parseRowsBytes
  byteDenotes_iff_denotes
  base0Accepts_iff_accepts
  base0_parseRef_ok_iff
  parseRowsBytes_sound
  parseRowsBytes_accepts
  a2iRefBytes_eq_zero_iff
  a2iRefBytes_eq_neg_one_iff
  a2iErrnoBytes_eq_range_iff
  strtoumaxBase0_hex_witness
  strtoumaxBase0_octal_witness
  strtoumaxBase0_negative_witness
  strtoumaxBase0_overflow_witness
  strtoimaxBase0_min_witness
  strtoimaxBase0_overflow_witness
  externStep_base0_post
  witnessOracle_base0_witnessArgs
  pinned_conversion_externStep
  pinned_conversion_consumer
)

# The source with `--` line comments and nested `/- -/` block comments removed,
# so a prose mention of an axiom-policy token cannot be read as a declaration.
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

page_failure=""
conversion_page_ok() {
  local file=$1 module_sha tok
  page_failure=""
  if [ ! -f "$file" ]; then
    page_failure="$file missing"
    return 1
  fi
  module_sha=$(sha256sum "$conversion_module" | awk '{print $1}')
  if ! grep -qF 'contract rows: 18' "$file"; then
    page_failure="contract rows: 18 missing"
    return 1
  fi
  if ! grep -qF 'guard rows: 8' "$file"; then
    page_failure="guard rows: 8 missing"
    return 1
  fi
  if ! grep -qF 'axioms: 32' "$file"; then
    page_failure="axioms: 32 missing"
    return 1
  fi
  if ! grep -qF "module digest: sha256:$module_sha" "$file"; then
    page_failure="module digest does not match sha256:$module_sha"
    return 1
  fi
  for tok in "${conversion_page_tokens[@]}"; do
    if ! grep -qF -- "$tok" "$file"; then
      page_failure="missing token $tok"
      return 1
    fi
  done
  return 0
}

run_negatives() {
  local tmp injected_out rc

  # (a) injected sorry axiom, after the baseline census check above.
  if grep -q "sorryAx" <<<"$out"; then
    fail negative-sorryAx "baseline Check.lean reports sorryAx"
  else
    tmp=$(mktemp -d)
    cp tests/newuidmap/bridge/conversion/Check.lean "$tmp/Check.lean"
    cat >> "$tmp/Check.lean" <<'EOF'

theorem injected_sorry : True := by sorry
#print axioms injected_sorry
EOF
    if ! grep -q 'injected_sorry' "$tmp/Check.lean"; then
      fail negative-sorryAx "mutation did not apply"
    else
      set +e
      injected_out=$("$LAKE" env lean "$tmp/Check.lean" 2>&1)
      rc=$?
      set -e
      if [ "$rc" -eq 0 ] && ! grep -q 'sorryAx' <<<"$injected_out"; then
        fail negative-sorryAx "injected sorry not reported"
      else
        pass negative-sorryAx
      fi
    fi
    rm -rf "$tmp"
  fi

  # (b) page guard-row count mutation, after baseline acceptance.
  if [ ! -f "$conversion_page" ]; then
    fail negative-page-count "baseline page missing: $conversion_page"
  else
    tmp=$(mktemp -d)
    cp "$conversion_page" "$tmp/page.md"
    sed -i 's/guard rows: 8/guard rows: 9/g' "$tmp/page.md"
    if grep -q 'guard rows: 8' "$tmp/page.md" || ! grep -q 'guard rows: 9' "$tmp/page.md"; then
      fail negative-page-count "mutation did not apply"
    elif ! conversion_page_ok "$conversion_page"; then
      fail negative-page-count "baseline page rejected: $page_failure"
    elif conversion_page_ok "$tmp/page.md"; then
      fail negative-page-count "mutated page not rejected"
    else
      pass negative-page-count
    fi
    rm -rf "$tmp"
  fi

  # (c) required token removed, after baseline acceptance.
  if [ ! -f "$conversion_page" ]; then
    fail negative-page-token "baseline page missing: $conversion_page"
  else
    tmp=$(mktemp -d)
    cp "$conversion_page" "$tmp/page.md"
    sed -i 's/externStep_base0_post//g' "$tmp/page.md"
    if grep -qF 'externStep_base0_post' "$tmp/page.md"; then
      fail negative-page-token "mutation did not apply"
    elif ! conversion_page_ok "$conversion_page"; then
      fail negative-page-token "baseline page rejected: $page_failure"
    elif conversion_page_ok "$tmp/page.md"; then
      fail negative-page-token "mutated page not rejected"
    else
      pass negative-page-token
    fi
    rm -rf "$tmp"
  fi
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

# B6: the new conversion page's declared counts, digest and required tokens.
if conversion_page_ok "$conversion_page"; then
  pass census-b6
else
  fail census-b6 "$page_failure"
fi

# B7: the contract fixtures and contract declarations are present, with an
# affirmative control on a known declaration in the same module.
b7=0
if [ ! -f tests/newuidmap/bridge/conversion/ContractFixtures.lean ]; then
  fail census-b7 "ContractFixtures.lean missing"
  b7=1
else
  contract_guards=$(grep -cE '^[[:space:]]*#guard' \
    tests/newuidmap/bridge/conversion/ContractFixtures.lean || true)
  if [ "$contract_guards" != "8" ]; then
    fail census-b7 "ContractFixtures guard rows: expected 8, got ${contract_guards:-0}"
    b7=1
  fi
fi
if [ ! -f "$conversion_module" ]; then
  fail census-b7 "missing module $conversion_module"
  b7=1
else
  if ! grep -qE '^[[:space:]]*theorem[[:space:]]+sStep_strtoumax_externCall([[:space:]:]|$)' \
      "$conversion_module"; then
    fail census-b7 "affirmative control: sStep_strtoumax_externCall not found"
    b7=1
  fi
  for tok in "${module_required_tokens[@]}"; do
    if ! grep -qE "^[[:space:]]*(def|theorem|structure)[[:space:]]+${tok}([[:space:]:]|$)" \
        "$conversion_module"; then
      fail census-b7 "missing contract declaration: $tok"
      b7=1
    fi
  done
fi
if [ "$b7" -eq 0 ]; then
  pass census-b7
fi

# Module source scan: no declaration-position sorry, axiom or native_decide.
if [ ! -f "$conversion_module" ]; then
  fail module-scan "missing module $conversion_module"
else
  scan=0
  if code_only "$conversion_module" | \
      grep -qE '(^|[^[:alnum:]_])sorry([^[:alnum:]_]|$)'; then
    fail module-scan "sorry present in Conversion.lean"
    scan=1
  fi
  if code_only "$conversion_module" | \
      grep -qE '(^|[^[:alnum:]_])native_decide([^[:alnum:]_]|$)'; then
    fail module-scan "native_decide present in Conversion.lean"
    scan=1
  fi
  if code_only "$conversion_module" | \
      grep -qE '^[[:space:]]*axiom[[:space:]]'; then
    fail module-scan "axiom declaration in Conversion.lean"
    scan=1
  fi
  if [ "$scan" -eq 0 ]; then
    pass module-scan
  fi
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

run_negatives

exit "$status"
