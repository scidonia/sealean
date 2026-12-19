#!/usr/bin/env bash
# Build Sealean.External, scan the external library and fixture Lean sources,
# stage Fixture.lean, run the declaration-contract check, the E1/E2 behavior
# rows, the axiom census, and the token/import/lakefile scans. The --docs mode
# checks README.md and docs/contract-interface.md with deletion controls.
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
  (no args)  build Sealean.External, scan for sorry and forbidden tokens and
             imports, stage Fixture.lean, run DeclarationCheck.lean contracts,
             ExternalRun.lean rows, and the axiom census
  --docs     require README.md and docs/contract-interface.md to state the
             recorded tokens with deletion controls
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
  check_docs_page() {
    local page=$1
    shift
    local tokens=("$@")
    if [ ! -f "$page" ]; then
      echo "FAIL docs-coverage: cannot read $page" >&2
      exit 1
    fi
    local text
    text=$(cat "$page") || {
      echo "FAIL docs-coverage: cannot read $page" >&2
      exit 1
    }
    local missing=()
    local tok
    for tok in "${tokens[@]}"; do
      if [[ "$text" != *"$tok"* ]]; then
        missing+=("$tok")
      fi
    done
    if [ "${#missing[@]}" -ne 0 ]; then
      echo "FAIL docs-coverage: $page is missing ${missing[*]}" >&2
      exit 1
    fi
    local first=${tokens[0]}
    local cut=${text//$first/}
    local cut_missing=()
    for tok in "${tokens[@]}"; do
      if [[ "$cut" != *"$tok"* ]]; then
        cut_missing+=("$tok")
      fi
    done
    if [ "${#cut_missing[@]}" -ne 1 ] || [ "${cut_missing[0]}" != "$first" ]; then
      echo "FAIL docs-coverage: $page deletion control reported [${cut_missing[*]}], expected [$first]" >&2
      exit 1
    fi
  }

  docs_tokens=(
    Sealean.External
    ExternalInputs
    SliceInputs
    LayoutRegistry
    shippedRegistry
    LayoutRegistry.extend
    pinnedSliceProgram
    readPinnedSlice
    importCandidate
    OpaquePrimitive
    declareOpaque
    addOpaque
    ExternContract.Realized
    AssumptionId
    TrustLabel
    TrustBoundary
    trustBoundary
    NamedAssumption
    SingleThreadTheorem
    AllMaximalSourceRunsReturn
    CReturns
    ComposedResult
    composeExternal
    checkProgramWith
    README.md
    docs/contract-interface.md
    tests/external/check.sh
    propext
    Classical.choice
    Quot.sound
    concurrency
    thread
    weak
    memory
    runtime
    assumption
    compiler
  )
  readme_tokens=(
    Sealean.External
    docs/contract-interface.md
    tests/external/check.sh
    ExternalInputs
    OpaquePrimitive
    SingleThreadTheorem
    NamedAssumption
    TrustBoundary
    concurrency
    thread
    weak
    memory
    runtime
    assumption
    compiler
  )
  check_docs_page docs/contract-interface.md "${docs_tokens[@]}"
  check_docs_page README.md "${readme_tokens[@]}"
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

if ! "$LAKE" build Sealean.External; then
  exit 2
fi

library_lean=(
  Sealean/External.lean
  Sealean/External/Inputs.lean
  Sealean/External/Contract.lean
  Sealean/External/Compose.lean
)
owned_lean=(
  "${library_lean[@]}"
  tests/external/Fixture.lean
  tests/external/DeclarationCheck.lean
  tests/external/Run.lean
  tests/external/AxiomCheck.lean
)
for f in "${owned_lean[@]}" tests/external/fixtures/body.c.i \
    tests/external/external.contract.md tests/external/check.sh; do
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

scan_lean=("${library_lean[@]}" tests/external/Fixture.lean)
forbidden_hits=0
for f in "${scan_lean[@]}"; do
  hits=$(code_only "$f" | grep -nE \
    '(^|[^A-Za-z0-9_])(IO|ST|Task|Thread|unsafe|native_decide|thread|atomic|volatile|concurrency|concurrent|runtime|mutex|race|Mutex|Atomic|Volatile|Concurrency|Concurrent|Runtime|Race)([^A-Za-z0-9_]|$)' || true)
  if [ -n "$hits" ]; then
    echo "FAIL forbidden-scan: forbidden token in $f" >&2
    printf '%s\n' "$hits" | sed "s|^|$f:|" >&2
    forbidden_hits=1
  fi
done

import_hits=0
for f in "${library_lean[@]}"; do
  bad=$(awk '/^[[:space:]]*import[[:space:]]/ {
      if ($0 !~ /^[[:space:]]*import[[:space:]]+(Sealean\.|Lean($|\.))/) print NR ":" $0
    }' "$f")
  if [ -n "$bad" ]; then
    echo "FAIL import-scan: import outside Sealean/Lean in $f" >&2
    printf '%s\n' "$bad" | sed "s|^|$f:|" >&2
    import_hits=1
  fi
done
fixture_imports=$(grep -E '^[[:space:]]*import[[:space:]]' tests/external/Fixture.lean | sed 's/^[[:space:]]*//; s/[[:space:]]*$//' || true)
if [ "$fixture_imports" != "import Sealean.External" ]; then
  echo "FAIL import-scan: Fixture.lean must import only Sealean.External (got: ${fixture_imports:-none})" >&2
  import_hits=1
fi
if [ "$forbidden_hits" -eq 0 ] && [ "$import_hits" -eq 0 ]; then
  echo "PASS forbidden-scan"
else
  status=1
fi

lake_hits=0
if grep -nEi '(^|[^A-Za-z0-9_])(require|git|url|rev|dependency|dependencies)([^A-Za-z0-9_]|$)' lakefile.toml; then
  lake_hits=1
fi
if ! grep -Fq 'globs = ["Sealean", "Sealean.*"]' lakefile.toml; then
  lake_hits=1
fi
if [ "$lake_hits" -eq 0 ]; then
  echo "PASS lakefile-dependency-scan"
else
  echo "FAIL lakefile-dependency-scan: lakefile.toml adds a dependency or changes the module globs" >&2
  status=1
fi

fixture_ok=1
if ! "$LAKE" env lean -R tests/external \
    -o "$stage/leanlib/Fixture.olean" \
    -i "$stage/leanlib/Fixture.ilean" \
    tests/external/Fixture.lean; then
  echo "FAIL fixture: Fixture.lean failed to elaborate" >&2
  fixture_ok=0
  status=1
else
  echo "PASS fixture"
fi

lean_path="$stage/leanlib:$("$LAKE" env printenv LEAN_PATH)"

if [ "$fixture_ok" -eq 1 ]; then
  if ! decl_out=$(LEAN_PATH="$lean_path" "$LAKE" env lean \
      tests/external/DeclarationCheck.lean 2>&1); then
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

if [ "$fixture_ok" -eq 1 ]; then
  rows_out=$(LEAN_PATH="$lean_path" "$LAKE" env lean --run tests/external/Run.lean 2>&1)
  rows_rc=$?
  printf '%s\n' "$rows_out"
  if [ "$rows_rc" -eq 2 ]; then
    exit 2
  elif [ "$rows_rc" -ne 0 ]; then
    status=1
  fi
  if ! printf '%s' "$rows_out" | grep -q '^PASS e1-'; then
    echo "FAIL rows-coverage: expected at least one PASS e1- row" >&2
    status=1
  fi
  if ! printf '%s' "$rows_out" | grep -q '^PASS e2-'; then
    echo "FAIL rows-coverage: expected at least one PASS e2- row" >&2
    status=1
  fi
fi

census=(
  Sealean.External.declareOpaque_shape
  Sealean.External.addOpaque_assumptions
  Sealean.External.addOpaque_lookup
  Sealean.External.trustBoundary_assumptions
  Sealean.External.trustBoundary_opaque_mem
  Sealean.External.modeled_entry_no_assumption
  Sealean.External.opaque_entry_no_transition
  Sealean.External.trustBoundary_modeled_mem
  Sealean.External.NamedAssumption.trust_label
  Sealean.External.NamedAssumption.assumption_id?
  Sealean.External.NamedAssumption.post
  Sealean.External.composed_single_thread
  Sealean.External.composed_assumption_visible
  Sealean.External.composed_assumption_post
  Sealean.External.composed_modeled_no_assumption
  Sealean.External.composed_opaque_no_transition
  ExternalBody_check
  ExternalBody_typed
  ExternalBody_mutant_check
  ExternalBody_mutant_typed
  ExternalBody_mutation
  ExternalBody_single_thread
  externalOpaqueAdd_trust
  externalOpaqueAdd_realized
  externalOpaqueAddEntry_shape
  externalRegistry_assumptions_eq
  externalComposed_single_thread_eq
  externalComposed_inputs_eq
  externalComposed_registry_eq
  externalComposed_boundary_eq
  externalComposed_assumptions_eq
  externalComposedBoundaryAssumptions
  externalNamedAssumptionFacts
  externalNamedAssumptionPost
  externalComposedPostWitness
  externalAccessorFacts
)

if [ "$fixture_ok" -eq 1 ]; then
  if ! ax_out=$(LEAN_PATH="$lean_path" "$LAKE" env lean \
      tests/external/AxiomCheck.lean 2>&1); then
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

exit "$status"
