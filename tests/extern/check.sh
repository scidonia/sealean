#!/usr/bin/env bash
# Build the typed-call extern registry modules, scan the owned Lean files for
# `sorry`, stage Fixture and Negative, run the ExternRun rows, and require the
# axiom census. The --docs mode checks the normative documentation tokens with
# a deletion control.
#
# usage: check.sh [--docs | --help]
#
# Exit 0 when every check passed; 1 on a row, scan, census or docs failure; 2
# on a usage or setup error. It writes only a temporary stage directory and
# `.lake`.
set -uo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root" || exit 2

usage() {
  cat <<'EOF'
usage: check.sh [--docs | --help]
  (no args)  build the modules, scan for sorry, elaborate Negative.lean, run
             ExternRun.lean rows, and require the axiom census
  --docs     require docs/c-semantics.md to state the recorded tokens with a
             deletion control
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
  docs=docs/c-semantics.md
  tokens=(
    ExternContract
    ExternRegistry
    resolveTypedCall
    checkCallTypes
    defaultExternRegistry
    ExternEntry
    TrustLabel
    OwnershipEffect
    FailureEffect
    AssumedCall
    SStepWith
    Realized
    assumption
    realloc
    memcpy
    memcpyPre
    bufferWrites
    externCallFault
    "void *"
    libSig
    87
    85
    World
    Extern.rows
    undefinedValue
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

if ! "$LAKE" build Sealean.C.Source.ExternContract Sealean.C.Source.Typing \
    Sealean.C.Source.Exec Sealean.C.Source.ExternStep Sealean.C.Source.ExternSig; then
  exit 2
fi

owned_lean=(
  Sealean/C/Source/ExternContract.lean
  Sealean/C/Source/Typing.lean
  Sealean/C/Source/Exec.lean
  Sealean/C/Source/ExternSig.lean
  Sealean/C/Source/ExternStep.lean
  tests/extern/Fixture.lean
  tests/extern/Negative.lean
  tests/extern/ExternRun.lean
  tests/extern/AxiomCheck.lean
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

fixture_ok=1
if ! "$LAKE" env lean -R tests/extern \
    -o "$stage/leanlib/Fixture.olean" \
    -i "$stage/leanlib/Fixture.ilean" \
    tests/extern/Fixture.lean; then
  echo "FAIL fixture: Fixture.lean failed to elaborate" >&2
  fixture_ok=0
  status=1
else
  echo "PASS fixture"
fi

lean_path="$stage/leanlib:$("$LAKE" env printenv LEAN_PATH)"

negative_ok=1
if [ "$fixture_ok" -eq 1 ]; then
  if ! neg_out=$(LEAN_PATH="$lean_path" "$LAKE" env lean -R tests/extern \
      -o "$stage/leanlib/Negative.olean" \
      -i "$stage/leanlib/Negative.ilean" \
      tests/extern/Negative.lean 2>&1); then
    printf '%s\n' "$neg_out"
    echo "FAIL negative: Negative.lean failed to elaborate" >&2
    negative_ok=0
    status=1
  else
    echo "PASS negative"
  fi
else
  negative_ok=0
fi

if [ "$fixture_ok" -eq 1 ]; then
  LEAN_PATH="$lean_path" "$LAKE" env lean --run tests/extern/ExternRun.lean
  rows_rc=$?
  if [ "$rows_rc" -eq 2 ]; then
    exit 2
  elif [ "$rows_rc" -ne 0 ]; then
    status=1
  fi
fi

census=(
  Sealean.C.Source.ExternRegistry.lookup_extend
  Sealean.C.Source.ExternRegistry.assumptions_extend
  Sealean.C.Source.kernel_satisfies_exec
  Sealean.C.Source.ExternEntry.toKernel
  Sealean.C.Source.opaque_entry_shape
  Sealean.C.Source.ResolveError.message_names_symbol
  Sealean.C.Source.mallocKernel_satisfies
  Sealean.C.Source.mallocPost_fresh
  "Sealean.C.Source.freePost_release'"
  Sealean.C.Source.calloc_satisfies
  Sealean.C.Source.callocPost_ownership
  Sealean.C.Source.realloc_satisfies
  Sealean.C.Source.reallocPost_ownership
  Sealean.C.Source.memcpy_satisfies
  Sealean.C.Source.memcpyPost_result
  Sealean.C.Source.opaque_call_under_assumption
  Sealean.C.Source.defaultExternRegistry_assumptions
  Sealean.C.Source.defaultExternRegistry_all_modeled
  Sealean.C.Source.assignable_sound
  Sealean.C.Source.void_ptr_assignable
  Sealean.C.Source.resolveTypedCall_sound
  Sealean.C.Source.checkStmtWithExtern_sound
  Sealean.C.Source.checkProgramWithExtern_sound
  Sealean.C.Source.externExecWith_modeled_post
  Sealean.C.Source.externOpaque_step_under_realized
  Sealean.C.Source.memcpyPost_footprint
  Sealean.C.Source.allocPost_not_CallEffect_Holds
  Sealean.C.Source.libSig_realloc_none
  Sealean.C.Source.registry_signatures_agree_frozen
  Sealean.C.Source.libSig_covers_rows
  Sealean.C.Source.libSig_agrees_signatures
  Sealean.C.Source.externSigTable_length
  Sealean.C.Source.externSigTable_frozen_length
  Sealean.C.Source.externSigTable_names_nodup
  Sealean.C.Source.libSig_witness_getpwnam
  Sealean.C.Source.libSig_witness_memcpy_unchanged
  acme_registered_and_assumed
  acme_call_under_assumption
  acme_registration_usable
  malloc_dest_typed
  acme_program_checks
  acme_program_typed
  witnessOpaqueContract_realized
  witness_opaque_step
  negative_resolution_failures
  negative_diagnostics_name_symbol
)

if [ "$fixture_ok" -eq 1 ] && [ "$negative_ok" -eq 1 ]; then
  if ! ax_out=$(LEAN_PATH="$lean_path" "$LAKE" env lean \
      tests/extern/AxiomCheck.lean 2>&1); then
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
else
  status=1
fi

exit "$status"
