#!/usr/bin/env bash
# The consolidated admission gate: one front end over the admitted closure's
# tables, the typed units imported from the recorded dumps, the signature
# registry, the witness execution, the mutation controls and the admission
# page, plus the kernel axiom census the contracts rest on.
#
# usage: run.sh [MODE...] [OPTIONS]
#
# Modes (repeated flags are one selection; several modes may be combined):
#   --closure   AdmitRun --scope over the three tables, then ClosureRun
#   --import    shim-nss.sh, then TypeRun on every unit twice, comparing runs
#   --registry  RegistryRun over the committed signature table
#   --witness   EvalRun, then ExecRun over the shim output
#   --negative  AdmitRun --negative, the five mutation controls
#   --docs      AdmitRun --docs over the admission page
#
# Options:
#   --dumps DIR   the recorded dump root (--import, --witness)
#   --source DIR  the pinned shadow-utils tree (--import, --registry, --witness)
#   --build DIR   the configured build directory (--import, --witness)
#   --units LIST  TypeRun's selector for --import (default: all)
#   --help        print this text
#
# Every invocation builds the gate's Lean modules once and runs the axiom
# census. Each selected mode prints one `PASS mode <name>` or `FAIL mode <name>`
# line; a mode fails when one of its steps or the axiom census failed.
#
# Exit 0 when every selected mode passed, 1 when one failed, 2 on a usage error.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd) || exit 2
cd "$root"

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/lean-bin/lake" ]; then
  LAKE="${HOME}/lean-bin/lake"
elif [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
else
  LAKE=${LAKE:-lake}
fi

usage() {
  cat <<'USAGE'
usage: run.sh [MODE...] [OPTIONS]
  --closure   AdmitRun --scope, then ClosureRun
  --import    shim-nss.sh, then TypeRun twice over all units
  --registry  RegistryRun over the committed signature table
  --witness   EvalRun, then ExecRun over the shim output
  --negative  AdmitRun --negative (five mutation controls)
  --docs      AdmitRun --docs over the admission page
  --dumps DIR --source DIR --build DIR   the recorded inputs
  --units LIST   TypeRun's selector for --import (default: all)
  --help
USAGE
}

admission=tests/newuidmap/refinement/admission
closure=c/newuidmap/admission/closure.tsv
target=c/newuidmap/admission/target.tsv
scope=$admission/scope.tsv
signatures=$admission/signatures.tsv
layouts=$admission/system-layouts.tsv
page=docs/planning/newuidmap-refinement-admission.md

modes=()
dumps= source= build= units=

have_mode() {
  local m
  for m in "${modes[@]}"; do
    [ "$m" = "$1" ] && return 0
  done
  return 1
}

add_mode() {
  have_mode "$1" || modes+=("$1")
}

need_value() {
  [ $# -ge 2 ] && [ -n "$2" ] || {
    echo "run.sh: $1 needs a value" >&2
    usage >&2
    exit 2
  }
}

while [ $# -gt 0 ]; do
  case "$1" in
    --closure|--import|--registry|--witness|--negative|--docs)
      add_mode "${1#--}"
      shift
      ;;
    --dumps)
      need_value "$1" "${2:-}"
      dumps=$2
      shift 2
      ;;
    --source)
      need_value "$1" "${2:-}"
      source=$2
      shift 2
      ;;
    --build)
      need_value "$1" "${2:-}"
      build=$2
      shift 2
      ;;
    --units)
      need_value "$1" "${2:-}"
      units=$2
      shift 2
      ;;
    --help|-h)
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

[ ${#modes[@]} -gt 0 ] || {
  echo "run.sh: no mode selected" >&2
  usage >&2
  exit 2
}

if [ -n "$units" ] && ! have_mode import; then
  echo "run.sh: --units is only meaningful with --import" >&2
  exit 2
fi

if have_mode import || have_mode witness; then
  [ -n "$dumps" ] || { echo "run.sh: --dumps DIR is required by --import and --witness" >&2; exit 2; }
  [ -n "$source" ] || { echo "run.sh: --source DIR is required by --import and --witness" >&2; exit 2; }
  [ -n "$build" ] || { echo "run.sh: --build DIR is required by --import and --witness" >&2; exit 2; }
fi

# The gate's Lean modules, built once. The axiom census needs the signature and
# extern-step modules its names live in; they are built here as well.
if ! "$LAKE" build \
    Sealean.C.Source.Admission.Check \
    Sealean.C.Source.Admission.Exec \
    Sealean.C.Source.Admission.Init \
    Sealean.C.Source.Admission.Link \
    Sealean.C.Source.ExternSig \
    Sealean.C.Source.ExternStep; then
  echo "FAIL build: lake build failed"
  exit 1
fi

# The extern step's kernel checks are not imported by the rows-only driver, so
# they are elaborated here under the same axiom policy as the census.
esc_out=$("$LAKE" env lean "$admission/ExternStepCheck.lean" 2>&1) || {
  echo "FAIL build: ExternStepCheck.lean did not elaborate"
  exit 1
}
if grep -q "sorryAx" <<<"$esc_out"; then
  echo "FAIL build: ExternStepCheck.lean reports sorryAx"
  exit 1
fi
while IFS= read -r line; do
  esc_names=${line#*\[}
  esc_names=${esc_names%\]*}
  IFS=',' read -ra esc_parts <<<"$esc_names"
  for esc_part in "${esc_parts[@]}"; do
    esc_ax=$(printf '%s' "$esc_part" | tr -d '[:space:]')
    case "$esc_ax" in
      ""|propext|Classical.choice|Quot.sound) ;;
      *)
        echo "FAIL build: ExternStepCheck.lean reports unexpected axiom '$esc_ax'"
        exit 1
        ;;
    esac
  done
done < <(grep "depends on axioms:" <<<"$esc_out")

axiom_names=(
  Sealean.C.Source.libSig_covers_rows
  Sealean.C.Source.libSig_agrees_signatures
  Sealean.C.Source.externSigTable_length
  Sealean.C.Source.externSigTable_frozen_length
  Sealean.C.Source.externSigTable_names_nodup
  Sealean.C.Source.libSig_witness_getpwnam
  Sealean.C.Source.libSig_witness_memcpy_unchanged
  Sealean.C.Source.memOfWorld_worldOf
  Sealean.C.Source.contractCall_post
  Sealean.C.Source.contractCall_faithful
  Sealean.C.Source.externCallExecC_unregistered
  Sealean.C.Source.externCallExecC_registered
  Sealean.C.Source.externCallExecO_faithful
  Sealean.C.Source.externCallExecO_unregistered
  Sealean.C.Source.contractCall_witness_malloc
  Sealean.C.Source.adaptArgs_open_short
  Sealean.C.Source.adaptArgs_open_full
  Sealean.C.Source.adaptArgs_getpwuid_r
  Sealean.C.Source.adaptArgs_getpwnam_r
  Sealean.C.Source.adaptArgs_memcpy
  Sealean.C.Source.adaptArgs_sscanf
  Sealean.C.Source.Admission.closureUnits_length
  Sealean.C.Source.Admission.closureUnits_nodup
  Sealean.C.Source.Admission.closureUnits_eq_pinned
  Sealean.C.Source.Admission.targetUnits_subset
  Sealean.C.Source.Admission.closureUnits_subset
)

# Exactly one `#print axioms` report per required name, each naming only the
# three kernel axioms the development admits, and no `sorryAx`.
axiom_census() {
  local out detail=() name count part ax line names_part
  local -a parts
  local failed=0
  if ! out=$("$LAKE" env lean "$admission/AxiomCheck.lean" 2>&1); then
    echo "FAIL axioms: AxiomCheck.lean failed to elaborate"
    printf '%s\n' "$out" | tail -40 >&2
    return 1
  fi
  for name in "${axiom_names[@]}"; do
    count=$(grep -c "^'${name}'" <<<"$out" || true)
    if [ "$count" -ne 1 ]; then
      detail+=("expected exactly one report for $name, found $count")
      failed=1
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
        *) detail+=("unexpected axiom '$ax' in: $line"); failed=1 ;;
      esac
    done
  done < <(grep "depends on axioms:" <<<"$out" || true)
  if grep -q "sorryAx" <<<"$out"; then
    detail+=("sorryAx present")
    failed=1
  fi
  if [ "$failed" -eq 0 ]; then
    echo "PASS axioms"
    return 0
  else
    local joined
    joined=$(printf '%s; ' "${detail[@]}")
    echo "FAIL axioms: ${joined%; }"
    return 1
  fi
}

axioms_ok=1
if axiom_census; then axioms_ok=1; else axioms_ok=0; fi

scratch=$(mktemp -d) || {
  echo "FAIL setup: cannot create a scratch directory" >&2
  exit 2
}
trap 'rm -rf "$scratch"' EXIT
shim_built=0

ensure_shim() {
  [ "$shim_built" -eq 1 ] && return 0
  if bash "$admission/shim-nss.sh" --source "$source" --build "$build" \
      --out "$scratch/shim"; then
    shim_built=1
    return 0
  else
    echo "FAIL shim: shim-nss.sh did not produce its dumps"
    return 1
  fi
}

mode_closure() {
  local ok=1
  "$LAKE" env lean --run "$admission/AdmitRun.lean" --scope \
    --closure "$closure" --target "$target" --scope-file "$scope" || ok=0
  "$LAKE" env lean --run "$admission/ClosureRun.lean" \
    --closure "$closure" --target "$target" || ok=0
  [ "$ok" -eq 1 ]
}

mode_import() {
  local ok=1
  ensure_shim || ok=0
  if [ "$ok" -eq 1 ]; then
    local sel=${units:-all}
    local s1=0 s2=0
    "$LAKE" env lean --run "$admission/TypeRun.lean" --units "$sel" \
      --dumps "$dumps" --source "$source" --build "$build" \
      --system-layouts "$layouts" --nss "$scratch/shim" \
      > "$scratch/type-run-1.txt" 2>&1 || s1=$?
    "$LAKE" env lean --run "$admission/TypeRun.lean" --units "$sel" \
      --dumps "$dumps" --source "$source" --build "$build" \
      --system-layouts "$layouts" --nss "$scratch/shim" \
      > "$scratch/type-run-2.txt" 2>&1 || s2=$?
    cat "$scratch/type-run-1.txt"
    [ "$s1" -eq 0 ] || ok=0
    [ "$s2" -eq 0 ] || ok=0
    if cmp -s "$scratch/type-run-1.txt" "$scratch/type-run-2.txt"; then
      echo "PASS import-deterministic"
    else
      echo "FAIL import-deterministic: outputs differ"
      ok=0
    fi
  fi
  [ "$ok" -eq 1 ]
}

mode_registry() {
  if [ -n "$source" ]; then
    "$LAKE" env lean --run "$admission/RegistryRun.lean" \
      --signatures "$signatures" --source "$source"
  else
    "$LAKE" env lean --run "$admission/RegistryRun.lean" \
      --signatures "$signatures"
  fi
}

mode_witness() {
  local ok=1
  ensure_shim || ok=0
  if [ "$ok" -eq 1 ]; then
    "$LAKE" env lean --run "$admission/EvalRun.lean" || ok=0
    "$LAKE" env lean --run "$admission/ExecRun.lean" --dumps "$dumps" \
      --source "$source" --build "$build" --nss "$scratch/shim" || ok=0
  fi
  [ "$ok" -eq 1 ]
}

mode_negative() {
  "$LAKE" env lean --run "$admission/AdmitRun.lean" --negative \
    --closure "$closure" --target "$target" --scope-file "$scope"
}

mode_docs() {
  "$LAKE" env lean --run "$admission/AdmitRun.lean" --docs --page "$page"
}

status=0
for m in "${modes[@]}"; do
  ok=1
  "mode_$m" || ok=0
  if [ "$ok" -eq 1 ] && [ "$axioms_ok" -eq 1 ]; then
    echo "PASS mode $m"
  else
    echo "FAIL mode $m"
    status=1
  fi
done

exit "$status"
