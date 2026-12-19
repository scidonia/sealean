#!/usr/bin/env bash
# Build the reachability and progress module, scan the owned Lean sources for
# `sorry`, require the absence of the shipped-program identifier in
# Progress.lean with a positive control, and require the axiom census.
#
# usage: check.sh [--help]
#
# Exit 0 when every check passed; 1 on a scan or census failure; 2 on a usage
# or setup error. It writes only `.lake`.
set -uo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root" || exit 2

usage() {
  cat <<'EOF'
usage: check.sh [--help]
  (no args)  build Sealean.C.Source.Progress, scan the owned Lean files for
             sorry, require the shipped-program identifier to be absent from
             Progress.lean with a positive control, elaborate AxiomCheck.lean
             and require one axiom report per theorem within
             {propext, Classical.choice, Quot.sound}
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

if ! "$LAKE" build Sealean.C.Source.Progress; then
  exit 2
fi

owned_lean=(
  Sealean/C/Source/Progress.lean
  tests/progress/AxiomCheck.lean
)
for f in "${owned_lean[@]}"; do
  if [ ! -f "$f" ]; then
    echo "setup: missing $f" >&2
    exit 2
  fi
done

status=0

# Remove `--` line comments, nested `/- -/` block comments and string
# literals so a prose mention of a scan token cannot be read as code.
code_only() {
  awk '
    BEGIN { depth = 0; in_str = 0 }
    {
      line = $0; out = ""; i = 1
      while (i <= length(line)) {
        c = substr(line, i, 1)
        two = substr(line, i, 2)
        if (depth > 0) {
          if (two == "/-") { depth++; i += 2; continue }
          if (two == "-/") { depth--; i += 2; continue }
          i++; continue
        }
        if (in_str) {
          if (c == "\\") { i += 2; continue }
          if (c == "\"") { in_str = 0 }
          i++; continue
        }
        if (two == "--") { break }
        if (two == "/-") { depth++; i += 2; continue }
        if (c == "\"") { in_str = 1; i++; continue }
        out = out c; i++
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

progress=Sealean/C/Source/Progress.lean
control=Sealean/C/Source/Program.lean
if [ ! -f "$control" ]; then
  echo "setup: missing $control" >&2
  exit 2
fi
forbidden=shippedProgram
owned_hits=$(grep -cF "$forbidden" "$progress" || true)
control_hits=$(grep -cF "$forbidden" "$control" || true)
if [ "$owned_hits" -ne 0 ]; then
  echo "FAIL non-hardcoding: $progress mentions $forbidden" >&2
  grep -nF "$forbidden" "$progress" >&2 || true
  status=1
elif [ "$control_hits" -le 0 ]; then
  echo "FAIL non-hardcoding: positive control $control does not mention $forbidden" >&2
  status=1
else
  echo "PASS non-hardcoding"
fi

census=(
  Sealean.C.Source.stmtTyping_retSafe
  Sealean.C.Source.funcTyping_retSafe
  Sealean.C.Source.programTyping_retSafe
  Sealean.C.Source.programTyping_lookup_retSafe
  Sealean.C.Source.initState_stateSafe
  Sealean.C.Source.admittedEntry_stateSafe
  Sealean.C.Source.SResume_safe
  Sealean.C.Source.SResumeRet_safe
  Sealean.C.Source.resume_step_stateSafe
  Sealean.C.Source.resumeRet_step_stateSafe
  Sealean.C.Source.loopEnter_step_stateSafe
  Sealean.C.Source.SStep_safe
  Sealean.C.Source.stuck_shape
  Sealean.C.Source.stuck_of_retNone
  Sealean.C.Source.safe_has_step
  Sealean.C.Source.safe_terminal_or_step
  Sealean.C.Source.reach_stateSafe
  Sealean.C.Source.reachable_progress
  Sealean.C.Source.reachable_step_closed
  Sealean.C.Source.call_step_stateSafe
  Sealean.C.Source.return_step_stateSafe
  Sealean.C.Source.admittedEntry_progress
  Sealean.C.Source.admittedEntry_not_stuck
  Sealean.C.Source.no_step_SRunN
  Sealean.C.Source.stuck_not_halts
  Sealean.C.Source.stuck_not_diverges
  Sealean.C.Source.halting_not_diverging
  Sealean.C.Source.SHaltsTo_exists_step
  Sealean.C.Source.returning_not_stuck
  Sealean.C.Source.faulting_not_stuck
  Sealean.C.Source.diverging_not_stuck
  Sealean.C.Source.returning_not_diverging
  Sealean.C.Source.faulting_not_diverging
  Sealean.C.Source.returning_not_faulting
  Sealean.C.Source.faulting_not_returning
  Sealean.C.Source.stuckState_stuck
  Sealean.C.Source.stuckState_not_halts
  Sealean.C.Source.stuckState_not_diverges
  Sealean.C.Source.stuckState_not_admitted
  Sealean.C.Source.callStuck_step
  Sealean.C.Source.callStuckReached_stuck
  Sealean.C.Source.callStuck_reachable_stuck
  Sealean.C.Source.callStuck_unadmitted
  Sealean.C.Source.spinProg_check
  Sealean.C.Source.spin_admitted
  Sealean.C.Source.spinState_diverges
  Sealean.C.Source.spinState_not_halts
  Sealean.C.Source.twoStmt_returning
  Sealean.C.Source.unresolved_faulting
  Sealean.C.Source.unresolved_not_returning
  Sealean.C.Source.twoStmt_not_faulting
  Sealean.C.Source.four_witnesses_distinct
  Sealean.C.Source.twoStmtProg_check
  Sealean.C.Source.twoStmtProg_not_wellFormed
  Sealean.C.Source.spinProg_not_wellFormed
  Sealean.C.Source.unresolvedProg_not_check
  Sealean.C.Source.returnState_admitted
  Sealean.C.Source.faultState_not_admitted
  Sealean.C.Source.four_witnesses_pairwise_distinct
)

if ax_out=$("$LAKE" env lean tests/progress/AxiomCheck.lean 2>&1); then
  ax_rc=0
else
  ax_rc=$?
fi
printf '%s\n' "$ax_out"

if [ "$ax_rc" -ne 0 ]; then
  echo "FAIL axioms: AxiomCheck.lean failed to elaborate" >&2
  status=1
else
  ax_ok=1
  for name in "${census[@]}"; do
    count=$(grep -cF "'${name}'" <<<"$ax_out" || true)
    if [ "$count" -ne 1 ]; then
      echo "FAIL axioms-${name}: expected exactly one report, found $count" >&2
      ax_ok=0
    elif ! grep -F "'${name}'" <<<"$ax_out" | grep -qE "depends on axioms:|does not depend on any axioms"; then
      echo "FAIL axioms-${name}: unexpected report form" >&2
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
  if grep -qF "sorryAx" <<<"$ax_out"; then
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
