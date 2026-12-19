#!/usr/bin/env bash
# Build the pinned-slice module, stage FieldStoreFixture and SliceFixtures, run
# the declaration-contract check, the slice behavior rows, the command refusal
# fixtures, the shell source-pin helper rows, the sorry scan, the axiom census,
# the default source pin (tools/check_parser_source.sh), and the targeted
# shipped-program axiom census (ShippedProgramCheck.lean). The --docs mode
# checks the documentation page only.
#
# usage: check.sh [--docs | --help]
#
# Exit 0 when every check passed; 1 on a row or check failure; 2 on a usage or
# setup error. It writes only a temporary stage directory and `.lake`.
set -uo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root" || exit 2

usage() {
  cat <<'EOF'
usage: check.sh [--docs | --help]
  (no args)  build the modules, run DeclarationCheck.lean contracts and
             SliceRun.lean rows and the command refusal fixtures, run the
             source-pin shell helper rows, scan for sorry, require the axiom
             census, run the default source pin (tools/check_parser_source.sh),
             and require the targeted ShippedProgramCheck.lean axiom census
  --docs     require docs/pinned-slice.md to state the recorded tokens
  --help     show this message
EOF
}

mode=default
case "${1:-}" in
  --help|-h)
    [ $# -eq 1 ] || { usage >&2; exit 2; }
    usage
    exit 0
    ;;
  --docs)
    [ $# -eq 1 ] || { usage >&2; exit 2; }
    mode=docs
    ;;
  "")
    ;;
  *)
    usage >&2
    exit 2
    ;;
esac

export LEAN_NUM_THREADS=1

if [ "$mode" = docs ]; then
  docs=docs/pinned-slice.md
  tokens=(
    pinnedSliceProgram
    readPinnedSlice
    PinnedSliceRequest
    SliceInputs
    SliceType
    SliceMacro
    SliceMutation
    SliceErrorKind
    missingFunction
    missingType
    missingMacro
    missingLayout
    mutationNotApplied
    mutationAmbiguous
    mutationNoChange
    translateError
    checkProgramWith
    emitProgramExpr
    LayoutRegistry
    sync_sem_t
    field-store/slice.c
    source_pin_check_map
    source_pin_mutate_once
    tools/source_pin_common.sh
    tools/check_parser_source.sh
    tests/source-slice/check.sh
  )
  if [ ! -f "$docs" ]; then
    echo "FAIL docs-coverage: cannot read $docs" >&2
    exit 1
  fi
  text=$(cat "$docs") || {
    echo "FAIL docs-coverage: cannot read $docs" >&2
    exit 1
  }
  missing=()
  for tok in "${tokens[@]}"; do
    if [[ "$text" != *"$tok"* ]]; then
      missing+=("$tok")
    fi
  done
  if [ "${#missing[@]}" -ne 0 ]; then
    echo "FAIL docs-coverage: $docs is missing ${missing[*]}" >&2
    exit 1
  fi
  first=${tokens[0]}
  cut=${text//$first/}
  cut_missing=()
  for tok in "${tokens[@]}"; do
    if [[ "$cut" != *"$tok"* ]]; then
      cut_missing+=("$tok")
    fi
  done
  if [ "${#cut_missing[@]}" -ne 1 ] || [ "${cut_missing[0]}" != "$first" ]; then
    echo "FAIL docs-coverage: deletion control reported [${cut_missing[*]}], expected [$first]" >&2
    exit 1
  fi
  echo "PASS docs-coverage"
  exit 0
fi

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
else
  LAKE=${LAKE:-lake}
fi
export LAKE

stage=$(mktemp -d) || exit 2
trap 'rm -rf "$stage"' EXIT

mkdir -p "$stage/leanlib"

if ! "$LAKE" build Sealean.C.Source.PinnedSlice; then
  exit 2
fi

owned_lean=(
  Sealean/C/Source/PinnedSlice.lean
  tests/source-slice/SliceFixtures.lean
  tests/source-slice/DeclarationCheck.lean
  tests/source-slice/SliceRun.lean
  tests/source-slice/AxiomCheck.lean
  tests/source-slice/ShippedProgramCheck.lean
  tests/source-slice/RefusalMissingFunction.lean
  tests/source-slice/RefusalMissingType.lean
  tests/source-slice/RefusalMissingMacro.lean
  tests/source-slice/RefusalMissingLayout.lean
  tests/source-slice/RefusalMutationNotApplied.lean
  tests/source-slice/RefusalMutationAmbiguous.lean
  tests/source-slice/RefusalMutationNoChange.lean
)
for f in "${owned_lean[@]}"; do
  if [ ! -f "$f" ]; then
    echo "setup: missing $f" >&2
    exit 2
  fi
done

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

base_lean_path=$("$LAKE" env printenv LEAN_PATH)
lean_path="$stage/leanlib:$base_lean_path"

if ! LEAN_PATH="$stage/leanlib:$base_lean_path" "$LAKE" env lean \
    -R tests/frontend/field-store \
    -o "$stage/leanlib/FieldStoreFixture.olean" \
    -i "$stage/leanlib/FieldStoreFixture.ilean" \
    tests/frontend/field-store/FieldStoreFixture.lean; then
  echo "FAIL slice-fixtures: staging FieldStoreFixture.lean failed" >&2
  exit 2
fi

fixtures_ok=1
if ! LEAN_PATH="$lean_path" "$LAKE" env lean -R tests/source-slice \
    -o "$stage/leanlib/SliceFixtures.olean" \
    -i "$stage/leanlib/SliceFixtures.ilean" \
    tests/source-slice/SliceFixtures.lean; then
  echo "FAIL slice-fixtures: SliceFixtures.lean failed to elaborate" >&2
  fixtures_ok=0
  status=1
else
  echo "PASS slice-fixtures"
fi

if [ "$fixtures_ok" -eq 1 ]; then
  if ! decl_out=$(LEAN_PATH="$lean_path" "$LAKE" env lean \
      tests/source-slice/DeclarationCheck.lean 2>&1); then
    printf '%s\n' "$decl_out"
    echo "FAIL declaration-contract: DeclarationCheck.lean failed to elaborate" >&2
    status=1
  else
    printf '%s\n' "$decl_out"
    if ! printf '%s' "$decl_out" | grep -Fq -- "PASS declaration-contract"; then
      echo "FAIL declaration-contract: expected output containing PASS declaration-contract" >&2
      status=1
    fi
  fi
fi

if [ "$fixtures_ok" -eq 1 ]; then
  LEAN_PATH="$lean_path" "$LAKE" env lean --run tests/source-slice/SliceRun.lean
  rows_rc=$?
  if [ "$rows_rc" -eq 2 ]; then
    exit 2
  elif [ "$rows_rc" -ne 0 ]; then
    status=1
  fi
fi

run_refusal() {
  local name=$1 file=$2 expected=$3 out rc
  out=$(LEAN_PATH="$lean_path" "$LAKE" env lean "$file" 2>&1)
  rc=$?
  if [ "$rc" -eq 0 ]; then
    echo "FAIL refusal-$name: $file elaborated successfully; expected refusal" >&2
    status=1
    return
  fi
  if printf '%s' "$out" | grep -Fq -- "$expected"; then
    echo "PASS refusal-$name"
  else
    printf '%s\n' "$out" | sed "s|^|$file: |" >&2
    echo "FAIL refusal-$name: expected output containing: $expected" >&2
    status=1
  fi
}

run_refusal missing-function tests/source-slice/RefusalMissingFunction.lean \
  "pinnedSliceProgram RefuseMissingFunction: missing function 'entry'"
run_refusal missing-type tests/source-slice/RefusalMissingType.lean \
  "pinnedSliceProgram RefuseMissingType: missing type '__cerbty_uint32_t'"
run_refusal missing-macro tests/source-slice/RefusalMissingMacro.lean \
  "pinnedSliceProgram RefuseMissingMacro: missing macro 'SCALE'"
run_refusal missing-layout tests/source-slice/RefusalMissingLayout.lean \
  "pinnedSliceProgram RefuseMissingLayout: missing layout for struct 'sync_sem_t'"
run_refusal mutation-not-applied tests/source-slice/RefusalMutationNotApplied.lean \
  "pinnedSliceProgram RefuseMutationNotApplied: mutation did not apply: 'missing line' not found"
run_refusal mutation-ambiguous tests/source-slice/RefusalMutationAmbiguous.lean \
  "pinnedSliceProgram RefuseMutationAmbiguous: mutation is ambiguous: 'uint64_t' occurs more than once"
run_refusal mutation-no-change tests/source-slice/RefusalMutationNoChange.lean \
  "pinnedSliceProgram RefuseMutationNoChange: mutation did not change the emitted program"

if bash tests/source-slice/source_pin_common_check.sh; then
  echo "PASS source-pin-common"
else
  echo "FAIL source-pin-common" >&2
  status=1
fi

if [ "$fixtures_ok" -eq 1 ]; then
  census=(
    SliceA_check
    SliceA_typed
    SliceA_mutant_check
    SliceA_mutant_typed
    SliceA_mutation
    SliceB_check
    SliceB_typed
    SliceB_mutant_check
    SliceB_mutant_typed
    SliceB_mutation
    FieldStoreSlice_check
    FieldStoreSlice_typed
    FieldStoreSlice_mutant_check
    FieldStoreSlice_mutant_typed
    FieldStoreSlice_mutation
  )
  if ! ax_out=$(LEAN_PATH="$lean_path" "$LAKE" env lean \
      tests/source-slice/AxiomCheck.lean 2>&1); then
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
fi

if bash tools/check_parser_source.sh; then
  echo "PASS shipped-pin"
else
  echo "FAIL shipped-pin" >&2
  status=1
fi

shipped_census=(
  shippedProgram_wellFormed
  shippedProgram_entry
  shippedProgram_functions
  shippedProgram_calls
  shippedProgram_census
  shippedProgram_typed_check
  shippedProgram_typed
  illTyped_not_check
)
if ! ship_out=$(LEAN_PATH="$lean_path" "$LAKE" env lean \
    tests/source-slice/ShippedProgramCheck.lean 2>&1); then
  printf '%s\n' "$ship_out"
  echo "FAIL shipped-axioms: ShippedProgramCheck.lean failed to elaborate" >&2
  status=1
else
  printf '%s\n' "$ship_out"
  ship_ok=1
  for name in "${shipped_census[@]}"; do
    count=$(grep -cF "'Sealean.C.Source.${name}'" <<<"$ship_out" || true)
    if [ "$count" -ne 1 ]; then
      echo "FAIL shipped-axioms-${name}: expected exactly one report, found $count" >&2
      ship_ok=0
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
          echo "FAIL shipped-axioms: unexpected axiom '${ax}' in: ${line}" >&2
          ship_ok=0
          ;;
      esac
    done
  done < <(grep "depends on axioms:" <<<"$ship_out" || true)
  if grep -q "sorryAx" <<<"$ship_out"; then
    echo "FAIL shipped-axioms: sorryAx present" >&2
    ship_ok=0
  fi
  if [ "$ship_ok" -eq 1 ]; then
    echo "PASS shipped-axioms"
  else
    status=1
  fi
fi

exit "$status"
