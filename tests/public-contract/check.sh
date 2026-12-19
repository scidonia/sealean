#!/usr/bin/env bash
# Build the parameterized source-contract modules, scan the owned Lean files
# for `sorry`, stage CandidateProgram, run the CandidateRun rows, and require
# the axiom census. The --docs mode checks the normative documentation tokens
# with a deletion control. The --gate mode delegates to the source gate.
#
# usage: check.sh [--docs | --gate | --help]
#
# Exit 0 when every check passed; 1 on a row, scan, census or docs failure; 2
# on a usage or setup error. It writes only a temporary stage directory and
# `.lake`.
set -uo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root" || exit 2

usage() {
  cat <<'EOF'
usage: check.sh [--docs | --gate | --help]
  (no args)  build the modules, scan for sorry, stage and elaborate
             CandidateProgram.lean, run CandidateRun.lean rows, and require
             the axiom census
  --docs     require docs/c-json-parser.md to state the recorded tokens with
             a deletion control
  --gate     run tools/check_parser_source.sh --gate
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
  --gate)
    [ $# -eq 1 ] || { usage >&2; exit 2; }
    mode=gate
    ;;
  "")
    ;;
  *)
    usage >&2
    exit 2
    ;;
esac

export LEAN_NUM_THREADS=1

if [ "$mode" = gate ]; then
  bash tools/check_parser_source.sh --gate
  exit $?
fi

if [ "$mode" = docs ]; then
  docs=docs/c-json-parser.md
  tokens=(
    PublicContract
    EntryCompositionShape
    jsonParseBody
    ShippedJsonParseCCorrect
    sourceSummarySteps_holds
    sourceSummarySteps_CReturns
    SourceSummarySteps
    sourceHelperRuns_shipped
    publicContract_of_helper_runs
    shipped_json_parse_c_correct
    tests/public-contract/check.sh
    candidateProgram
    SourceHelperRuns
    propext
    Classical.choice
    Quot.sound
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

stage=$(mktemp -d) || exit 2
trap 'rm -rf "$stage"' EXIT

mkdir -p "$stage/leanlib"

if ! "$LAKE" build Sealean.C.Source.Theorem Sealean.C.Source.Compose \
    Sealean.C.Source.Public; then
  exit 2
fi

owned_lean=(
  Sealean/C/Source/Compose.lean
  Sealean/C/Source/Theorem.lean
  Sealean/C/Source/Public.lean
  tests/public-contract/CandidateProgram.lean
  tests/public-contract/CandidateRun.lean
  tests/public-contract/AxiomCheck.lean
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

if ! candidate_out=$("$LAKE" env lean -R tests/public-contract \
    -o "$stage/leanlib/CandidateProgram.olean" \
    -i "$stage/leanlib/CandidateProgram.ilean" \
    tests/public-contract/CandidateProgram.lean 2>&1); then
  printf '%s\n' "$candidate_out"
  echo "FAIL candidate-program: CandidateProgram.lean failed to elaborate" >&2
  exit 2
else
  echo "PASS candidate-program"
fi

lean_path="$stage/leanlib:$("$LAKE" env printenv LEAN_PATH)"

LEAN_PATH="$lean_path" "$LAKE" env lean --run tests/public-contract/CandidateRun.lean
rows_rc=$?
if [ "$rows_rc" -eq 2 ]; then
  exit 2
elif [ "$rows_rc" -ne 0 ]; then
  status=1
fi

census=(
  Sealean.C.Source.entryCompositionShape_shipped
  Sealean.C.Source.sourceSummarySteps_holds
  Sealean.C.Source.sourceSummarySteps_CReturns
  Sealean.C.Source.sourceEntry_halts_of_helper_runs
  Sealean.C.Source.sourceSummarySteps_witness
  Sealean.C.Source.sourceEntry_witness
  Sealean.C.Source.publicContract_of_helper_runs
  Sealean.C.Source.shipped_json_parse_c_correct
  Sealean.C.Source.shipped_json_parse_c_public_decode
  Sealean.C.Source.shipped_json_parse_c_reference_agreement
  Sealean.C.Source.shipped_json_parse_c_witness
  PublicContractCandidate.candidate_entry_shape
  PublicContractCandidate.candidate_program_ne_shipped
  PublicContractCandidate.candidate_changed_helpers
  PublicContractCandidate.candidate_entry_changed_not_entry_shape
  PublicContractCandidate.candidate_public_contract
)

if ! ax_out=$(LEAN_PATH="$lean_path" "$LAKE" env lean \
    tests/public-contract/AxiomCheck.lean 2>&1); then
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
