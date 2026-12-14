#!/usr/bin/env bash
# The serialization bridge's census, guard-row and admitted-body gate.
#
# Builds Sealean.Newuidmap.Bridge.Serialization, elaborates Check.lean (one
# `#print axioms` report per censused declaration) and Fixtures.lean (the
# evaluator-level guard rows), then checks the five census rows: the module
# and this directory's contents, the seven committed-table gap rows, the guard
# row count, the thirty-six-name axiom census, and the page's declared
# tokens. Without `--dumps` the admitted-body row is the explicit SKIP; with
# the three dump roots it runs BodyRun.lean over the recorded `idmapping` AST.
#
# usage: run.sh [--only name[,name...]] [--negative]
#                [--dumps DIR --source DIR --build DIR]
#
#   --only      require an axiom report only for the named declarations (a
#               narrower re-check); Check.lean is elaborated in full either way
#   --negative  run only the three negative controls, each after an affirmative
#               control that the same detector accepts the unmodified input
#   --dumps     run BodyRun.lean and the h2-write-mapping row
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

harness=tests/newuidmap/bridge/serialization
module=Sealean/Newuidmap/Bridge/Serialization.lean
page=docs/planning/newuidmap-semantics-serialization.md

page_required_tokens=(
  formatRowBytes
  FormatRowPost
  FormatterOracleContract
  formatRowPost_unique
  formatRowPost_implies_vsnprintfPost
  formatRowPost_exact_bytes
  externStep_vsnprintf_post
  executorFormatRow_of_externStep
  witnessOracle_formatterContract
  pinned_serialization_consumer
)

usage() {
  cat <<'EOF'
usage: run.sh [--only name[,name...]] [--negative]
              [--dumps DIR --source DIR --build DIR]
  --only      require an axiom report only for the named declarations
  --negative  run only the three negative controls
  --dumps     run BodyRun.lean and the h2-write-mapping row
EOF
}

need_value() {
  local flag=$1 value=$2
  if [ -z "$value" ]; then
    echo "run.sh: $flag needs a value" >&2
    exit 2
  fi
}

only=""
negative_only=0
dumps="" source="" build=""
while [ $# -gt 0 ]; do
  case "$1" in
    --only)
      if [ $# -lt 2 ]; then
        echo "run.sh: --only needs a comma-separated name list" >&2
        exit 2
      fi
      only=$2
      shift 2
      ;;
    --only=*)
      only=${1#--only=}
      shift
      ;;
    --negative)
      negative_only=1
      shift
      ;;
    --dumps)
      if [ $# -lt 2 ]; then
        echo "run.sh: --dumps needs a directory" >&2
        exit 2
      fi
      dumps=$2
      shift 2
      ;;
    --source)
      if [ $# -lt 2 ]; then
        echo "run.sh: --source needs a directory" >&2
        exit 2
      fi
      source=$2
      shift 2
      ;;
    --build)
      if [ $# -lt 2 ]; then
        echo "run.sh: --build needs a directory" >&2
        exit 2
      fi
      build=$2
      shift 2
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

if [ -n "$dumps" ] || [ -n "$source" ] || [ -n "$build" ]; then
  if [ -z "$dumps" ] || [ -z "$source" ] || [ -z "$build" ]; then
    echo "run.sh: --dumps, --source and --build are required together" >&2
    exit 2
  fi
fi

if [ "$negative_only" -eq 1 ] && [ -n "$dumps" ]; then
  echo "run.sh: --negative does not take the dump options" >&2
  exit 2
fi

# The twenty-seven theorem declarations of the module.
new_theorems=(
  seprintfStep_some_iff
  bytesAt_length
  memBytesEq_memWriteBytes
  bytesAt_memWriteBytes
  bytesAt_memWriteBytes_disjoint
  bytesAt_of_BytesAt
  sourceRequestBytes_of_executor
  emptyRequest_run
  emptyRequest_refines
  executorRequestBytes_nil
  sourceRequestBytes_nil
  vsnprintfPost_underdetermined
  externExec_seprintf
  externCallExec_seprintf_ne_ok
  sStep_seprintf_faults
  seprintf_not_a_row
  vsnprintf_is_a_row
  executorBytes_of_externStep
  mallocMem_fresh_ne_errnoCell
  formatRowPost_unique
  formatRowPost_implies_vsnprintfPost
  formatRowArgs_bytesAt_decode
  formatRowPost_exact_bytes
  externStep_vsnprintf_post
  executorFormatRow_of_externStep
  witnessOracle_formatterContract
  pinned_serialization_consumer
)

# The nine inherited carriers of the module's import closure. `loopEncode_overflow`
# is cited on the page but is outside that closure, so it is not censused.
carriers=(
  Sealean.C.Source.Admission.ExecutorRefines
  Sealean.C.Source.Admission.externStep_post
  Sealean.Extern.memWriteBytes_cell_self
  Sealean.Extern.memWriteBytes_cell_out
  Sealean.C.Obj.storeScalar_frame
  Sealean.Newuidmap.loopEncode_from_zero
  Sealean.Newuidmap.loopEncode_rows
  Sealean.Newuidmap.bytesAt_writeBytes
  Sealean.C.Source.Admission.executorRefines_witness
)

all_names=()
for t in "${new_theorems[@]}"; do
  all_names+=("Sealean.Newuidmap.Bridge.$t")
done
all_names+=("${carriers[@]}")

names=("${all_names[@]}")
if [ -n "$only" ]; then
  IFS=',' read -ra requested <<<"$only"
  names=()
  for req in "${requested[@]}"; do
    req=${req//[[:space:]]/}
    if [ -z "$req" ]; then
      echo "run.sh: empty name in --only list" >&2
      exit 2
    fi
    found=""
    for cand in "${all_names[@]}"; do
      if [ "$cand" = "$req" ] || [ "${cand##*.}" = "$req" ]; then
        found=$cand
        break
      fi
    done
    if [ -z "$found" ]; then
      echo "run.sh: --only name is not censused: $req" >&2
      exit 2
    fi
    names+=("$found")
  done
  if [ "${#names[@]}" -eq 0 ]; then
    echo "run.sh: --only list is empty" >&2
    exit 2
  fi
fi

status=0
fail_line() {
  echo "FAIL $*" >&2
  status=1
}
pass() {
  echo "PASS $*"
}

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

# Check the axiom reports of one elaboration's output. On failure the first
# reason is left in `axiom_failure`; nothing is printed.
axiom_failure=""
axioms_ok() {
  local out=$1 name count line listed part ax
  axiom_failure=""
  for name in "${names[@]}"; do
    count=$(grep -c "^'${name}'" <<<"$out" || true)
    if [ "$count" -ne 1 ]; then
      axiom_failure="axioms-${name##*.}: expected exactly one report, found ${count}"
      return 1
    fi
  done
  if grep -q "sorryAx" <<<"$out"; then
    axiom_failure="census-b4 axioms: sorryAx present"
    return 1
  fi
  while IFS= read -r line; do
    listed=${line#*\[}
    listed=${listed%\]}
    IFS=',' read -ra parts <<<"$listed"
    for part in "${parts[@]}"; do
      ax=$(printf '%s' "$part" | tr -d '[:space:]')
      case "$ax" in
        ""|propext|Classical.choice|Quot.sound) ;;
        *)
          axiom_failure="axioms: unexpected axiom '$ax' in: $line"
          return 1
          ;;
      esac
    done
  done < <(grep "depends on axioms:" <<<"$out")
  return 0
}

# Check one page's declared tokens. On failure the first reason is left in
# `page_failure`; nothing is printed.
page_failure=""
page_ok() {
  local file=$1 census guards axioms digest module_sha
  page_failure=""
  if [ ! -f "$file" ]; then
    page_failure="census-b5 page tokens: $file missing"
    return 1
  fi
  census=$(grep -oE 'census rows: [0-9]+' "$file" | awk '{print $3}' | head -1)
  guards=$(grep -oE 'guard rows: [0-9]+' "$file" | awk '{print $3}' | head -1)
  axioms=$(grep -oE '^axioms: [0-9]+' "$file" | awk '{print $2}' | head -1)
  digest=$(grep -oE 'module digest: sha256:[0-9a-f]+' "$file" \
    | awk '{print $3}' | head -1)
  module_sha=$(sha256sum "$module" | awk '{print $1}')
  if [ "$census" != "5" ]; then
    page_failure="census-b5 page tokens: census rows: ${census:-missing}"
    return 1
  fi
  if [ "$guards" != "18" ]; then
    page_failure="census-b5 page tokens: guard rows: ${guards:-missing}"
    return 1
  fi
  if [ "$axioms" != "36" ]; then
    page_failure="census-b5 page tokens: axioms: ${axioms:-missing}"
    return 1
  fi
  for tok in "${page_required_tokens[@]}"; do
    if ! grep -qF -- "$tok" "$file"; then
      page_failure="census-b5 page tokens: missing token $tok"
      return 1
    fi
  done
  if [ "$digest" != "sha256:$module_sha" ]; then
    page_failure="census-b5 page tokens: module digest: ${digest:-missing} (module sha256:$module_sha)"
    return 1
  fi
  return 0
}

# Run the three negative controls, each behind the affirmative control that the
# same detector accepts the unmodified input.
run_negatives() {
  local real_out injected_out tmp rc

  if ! real_out=$("$LAKE" env lean "$harness/Check.lean" 2>&1); then
    fail_line "negative sorryAx: baseline Check.lean failed to elaborate"
    return
  fi
  if ! axioms_ok "$real_out"; then
    fail_line "negative sorryAx: baseline Check.lean rejected: $axiom_failure"
    return
  fi

  tmp=$(mktemp -d)
  cp "$harness/Check.lean" "$tmp/Check.lean"
  cat >> "$tmp/Check.lean" <<'EOF'

theorem injected_sorry : True := by sorry
#print axioms injected_sorry
EOF
  set +e
  injected_out=$("$LAKE" env lean "$tmp/Check.lean" 2>&1)
  rc=$?
  set -e
  rm -rf "$tmp"
  if [ "$rc" -ne 0 ] || ! grep -q 'sorryAx' <<<"$injected_out"; then
    fail_line "negative sorryAx: injected sorry not rejected"
  elif axioms_ok "$injected_out"; then
    fail_line "negative sorryAx: injected sorry not rejected"
  else
    pass "negative sorryAx"
  fi

  tmp=$(mktemp -d)
  cp "$page" "$tmp/page.md"
  sed -i 's/^axioms: 36$/axioms: 37/' "$tmp/page.md"
  if ! grep -qx 'axioms: 37' "$tmp/page.md"; then
    fail_line "negative page-count: mutation did not apply"
  elif ! page_ok "$page"; then
    fail_line "negative page-count: baseline page rejected: $page_failure"
  elif page_ok "$tmp/page.md"; then
    fail_line "negative page-count: mutated page not rejected"
  else
    pass "negative page-count"
  fi
  rm -rf "$tmp"

  tmp=$(mktemp -d)
  cp "$page" "$tmp/page.md"
  sed -i 's/formatRowPost_unique//g' "$tmp/page.md"
  if grep -qF 'formatRowPost_unique' "$tmp/page.md"; then
    fail_line "negative page-token: mutation did not apply"
    rm -rf "$tmp"
    return
  fi
  if ! page_ok "$page"; then
    fail_line "negative page-token: baseline page rejected: $page_failure"
  elif page_ok "$tmp/page.md"; then
    fail_line "negative page-token: mutated page not rejected"
  else
    pass "negative page-token"
  fi
  rm -rf "$tmp"
}

if ! build_out=$("$LAKE" build Sealean.Newuidmap.Bridge.Serialization 2>&1); then
  printf '%s\n' "$build_out"
  fail_line "build: lake build failed"
  exit 1
fi
pass build

if [ "$negative_only" -eq 1 ]; then
  run_negatives
  exit "$status"
fi

if ! out=$("$LAKE" env lean "$harness/Check.lean" 2>&1); then
  printf '%s\n' "$out"
  echo "run.sh: Check.lean failed to elaborate" >&2
  exit 1
fi
printf '%s\n' "$out"

if ! fixtures=$("$LAKE" env lean "$harness/Fixtures.lean" 2>&1); then
  printf '%s\n' "$fixtures"
  echo "run.sh: Fixtures.lean failed to elaborate" >&2
  exit 1
fi
printf '%s\n' "$fixtures"

# b1: the module exists and this directory holds exactly the four harness files.
found=$(find "$harness" -maxdepth 1 -type f -printf '%f\n' | sort)
expected=$'BodyRun.lean\nCheck.lean\nFixtures.lean\nrun.sh'
if [ ! -f "$module" ]; then
  fail_line "census-b1 files: module $module missing; found: ${found//$'\n'/, }"
elif [ "$found" != "$expected" ]; then
  fail_line "census-b1 files: expected BodyRun.lean Check.lean Fixtures.lean run.sh, got: ${found//$'\n'/, }"
else
  pass "census-b1 files"
fi

# b2: the seven committed-table gap rows, each with an affirmative control.
b2=0
row_token() {
  local file=$1 line=$2 token=$3 n=$4
  if ! sed -n "${line}p" "$file" | grep -qF "$token"; then
    fail_line "census-b2 row $n: $token"
    b2=1
  fi
}
row_token Sealean/Semantics/ExternInventory.lean 301 \
  'mkRowC .symVsnprintf .stringFormat ⟨4, false⟩ vsnprintfCore,' 1
if grep -q 'seprintf' Sealean/Semantics/ExternInventory.lean; then
  fail_line "census-b2 row 2: seprintf present in ExternInventory.lean"
  b2=1
fi
row_token Sealean/C/Source/Typing.lean 484 \
  '| "seprintf" => some ([.objPtr, .objPtr, .objPtr, .varargs], .ptr .u8)' 3
row_token c/newuidmap/admission/calls.tsv 131 \
  $'seprintf\tinternal\tclosure\tlib/string/sprintf/seprintf.h\t1\t1\tlib/idmapping.c:200' 4
row_token c/newuidmap/admission/calls.tsv 191 \
  $'write_mapping\tinternal\tclosure\tlib/idmapping.h\t1\t1\tsrc/newuidmap.c:146' 5
row_token c/newuidmap/admission/closure.tsv 10 \
  $'tu\tseprintf\tlib/string/sprintf/seprintf.c\tlibshadow.a' 6
stmt_row=$(awk -F'\t' '$1=="stmt-expr" && $2=="write_mapping" && $5=="lib/idmapping.c:193" && $6=="2"' \
  c/newuidmap/admission/constructs.tsv | wc -l)
lit_row=$(awk -F'\t' '$1=="string-literal" && $2=="write_mapping" && $6=="11"' \
  c/newuidmap/admission/constructs.tsv | wc -l)
if [ "$stmt_row" -ne 1 ]; then
  fail_line "census-b2 row 7: stmt-expr write_mapping count 2 at lib/idmapping.c:193"
  b2=1
fi
if [ "$lit_row" -ne 1 ]; then
  fail_line "census-b2 row 7: string-literal write_mapping count 11"
  b2=1
fi
if [ "$b2" -eq 0 ]; then
  pass "census-b2 gap rows 7"
fi

# b3: eighteen guard rows in Fixtures.lean, matching the page's declared count.
page_guards=$(grep -oE 'guard rows: [0-9]+' "$page" | awk '{print $3}' | head -1)
fixture_guards=$(grep -cE '^[[:space:]]*#guard' "$harness/Fixtures.lean" || true)
if [ "$page_guards" != "18" ] || [ "$fixture_guards" != "18" ] || \
   [ "$fixture_guards" != "$page_guards" ]; then
  fail_line "census-b3 guard rows ${page_guards:-missing} != $fixture_guards"
else
  pass "census-b3 guard rows 18"
fi

# b4: one axiom report per censused name, allow-list only, no sorryAx; and no
# declaration-position sorry, axiom or native_decide in the module.
b4=0
if code_only "$module" | grep -qE '(^|[^[:alnum:]_])sorry([^[:alnum:]_]|$)'; then
  fail_line "census-b4 axioms: sorry present in module"
  b4=1
fi
if code_only "$module" | grep -qE '(^|[^[:alnum:]_])native_decide([^[:alnum:]_]|$)'; then
  fail_line "census-b4 axioms: native_decide present in module"
  b4=1
fi
if code_only "$module" | grep -qE '^[[:space:]]*axiom[[:space:]]'; then
  fail_line "census-b4 axioms: axiom declaration in module"
  b4=1
fi
if axioms_ok "$out"; then
  if [ "$b4" -eq 0 ]; then
    pass "census-b4 axioms ${#names[@]}"
  fi
else
  fail_line "$axiom_failure"
fi

# b5: the page's declared tokens and the module digest.
if page_ok "$page"; then
  pass "census-b5 page tokens"
else
  fail_line "$page_failure"
fi

# h2: the admitted write_mapping body's formatting-loop shape.
if [ -z "$dumps" ]; then
  echo "SKIP h2-write-mapping: no --dumps"
else
  set +e
  h2=$("$LAKE" env lean --run "$harness/BodyRun.lean" \
    --dumps "$dumps" --source "$source" --build "$build" 2>&1)
  h2_status=$?
  set -e
  printf '%s\n' "$h2"
  if [ "$h2_status" -eq 2 ]; then
    # BodyRun's usage or input error: a setup failure, not a failed row.
    exit 2
  fi
  if [ "$h2_status" -ne 0 ] || \
     ! grep -qx 'PASS h2-write-mapping args=upper,lower,count' <<<"$h2"; then
    if ! grep -q '^FAIL h2-write-mapping:' <<<"$h2"; then
      fail_line "h2-write-mapping: BodyRun exited $h2_status without a row"
    fi
    status=1
  fi
fi

run_negatives

summary_axioms=36
if [ -n "$only" ]; then
  summary_axioms=${#names[@]}
fi
echo "run.sh: census rows 5, guard rows 18, axioms $summary_axioms"

exit "$status"
