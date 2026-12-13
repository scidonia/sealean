#!/usr/bin/env bash
# The semantics-coverage gate. Modes: the committed construct ladder, the
# dump-based closure replay, the page check and the kernel axiom census.
#
# usage: run.sh [MODE...] [--negative] [--help]
#
# Modes (several may be combined; each selected mode prints one
# `PASS mode <name>` or `FAIL mode <name>` line):
#   --ladder    build Sealean.C.Source.Admission.Coverage, then run
#               CoverageRun.lean over c/newuidmap/admission/constructs.tsv and
#               tests/frontend/semantics-coverage/ladder.tsv
#   --replay    build Sealean.C.Frontend.ClangImport, then run the admission
#               gate's --import and --witness modes twice over the recorded
#               dumps and require byte-identical reports
#   --docs      check docs/planning/newuidmap-semantics-coverage.md for the
#               wording the record owes (no Lean evaluation)
#   --axioms    build Coverage, Reconcile and Refinement, then elaborate
#               AxiomCheck.lean: one axiom report per theorem, allowed set only
#   --negative  with --ladder, mutate a copy of the ladder; with --replay,
#               delete an AST dump from a copy and require a rejection
#
# --replay needs --dumps, --source and --build. --ladder and --docs read only
# committed files. The driver's exit status is propagated.
#
# Exit 0 when every selected mode passed, 1 when one failed, 2 on a usage error.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd) || exit 2
cd "$root"

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/lean-bin/lake" ]; then
  LAKE="${HOME}/lean-bin/lake"
elif [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
else
  LAKE=${LAKE:-lake}
fi

coverage=tests/frontend/semantics-coverage

scratch=
cleanup_scratch() {
  [ -n "$scratch" ] && rm -rf "$scratch"
  return 0
}
trap cleanup_scratch EXIT

usage() {
  cat <<'USAGE'
usage: run.sh [MODE...] [--negative] [--help]
  --ladder    check the committed ladder against the committed construct census
  --replay    run the admitted closure's import and witness modes twice over
              the recorded dumps and compare the reports
  --docs      check the coverage page for the required wording
  --axioms    the kernel axiom census over the new theorem modules
  --negative  with --ladder or --replay, require a perturbation to be rejected
  --dumps DIR --source DIR --build DIR   --replay's recorded inputs
  --help
USAGE
}

modes=()
dumps= source= build=
negative=0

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
    --ladder|--replay|--docs|--axioms)
      add_mode "${1#--}"
      shift
      ;;
    --negative)
      negative=1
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

if [ "$negative" -eq 1 ] && ! have_mode ladder && ! have_mode replay; then
  echo "run.sh: --negative needs --ladder or --replay" >&2
  usage >&2
  exit 2
fi

for opt in dumps source build; do
  if [ -n "${!opt}" ] && ! have_mode replay; then
    echo "run.sh: --$opt is only meaningful with --replay" >&2
    exit 2
  fi
done

if have_mode replay; then
  [ -n "$dumps" ] || {
    echo "run.sh: --replay needs --dumps DIR" >&2
    usage >&2
    exit 2
  }
  [ -n "$source" ] || {
    echo "run.sh: --replay needs --source DIR" >&2
    usage >&2
    exit 2
  }
  [ -n "$build" ] || {
    echo "run.sh: --replay needs --build DIR" >&2
    usage >&2
    exit 2
  }
fi

# The committed ladder against the committed census. This mode reads only
# committed files and takes no dump, source or build argument.
mode_ladder() {
  if ! "$LAKE" build Sealean.C.Source.Admission.Coverage; then
    echo "FAIL mode ladder: lake build Sealean.C.Source.Admission.Coverage failed"
    exit 1
  fi

  local -a driver_args=()
  local status=0
  if [ "$negative" -eq 1 ]; then
    driver_args+=(--negative)
  fi

  "$LAKE" env lean --run "$coverage/CoverageRun.lean" \
    --ladder-file "$coverage/ladder.tsv" \
    --constructs-file c/newuidmap/admission/constructs.tsv \
    "${driver_args[@]}" || status=$?

  if [ "$status" -ne 0 ]; then
    echo "FAIL mode ladder"
    exit "$status"
  fi
}

# The whole admitted closure over the recorded dumps. The admission gate's
# --import and --witness modes are run twice; the two reports must agree byte
# for byte and must carry the closure's unit, initialisation and mode rows.
mode_replay() {
  local d
  for d in "$dumps" "$source" "$build"; do
    if [ ! -d "$d" ]; then
      echo "FAIL replay-deterministic: directory not found: $d"
      return 1
    fi
  done

  # The admission drivers import ClangImport; a stale or absent olean there is
  # a failure of the replay, so build it in this mode before the runs.
  if ! "$LAKE" build Sealean.C.Frontend.ClangImport; then
    echo "FAIL mode replay: lake build Sealean.C.Frontend.ClangImport failed"
    return 1
  fi

  if ! scratch=$(mktemp -d); then
    echo "FAIL mode replay: cannot create a scratch directory"
    return 1
  fi
  local tmp=$scratch

  local rc1=0 rc2=0
  bash tests/newuidmap/refinement/admission/run.sh --import --witness \
    --dumps "$dumps" --source "$source" --build "$build" \
    > "$tmp/run-1.txt" 2>&1 || rc1=$?
  bash tests/newuidmap/refinement/admission/run.sh --import --witness \
    --dumps "$dumps" --source "$source" --build "$build" \
    > "$tmp/run-2.txt" 2>&1 || rc2=$?

  if [ "$rc1" -ne 0 ] || [ "$rc2" -ne 0 ]; then
    echo "FAIL replay-deterministic: run 1 exit $rc1, run 2 exit $rc2"
    tail -20 "$tmp/run-1.txt" >&2 || true
    return 1
  fi
  if ! cmp -s "$tmp/run-1.txt" "$tmp/run-2.txt"; then
    echo "FAIL replay-deterministic: the two runs' reports differ"
    return 1
  fi
  if ! grep -qx 'PASS import-deterministic' "$tmp/run-1.txt"; then
    echo "FAIL replay-deterministic: the admission run did not report PASS import-deterministic"
    return 1
  fi
  echo "PASS replay-deterministic"

  local types inits
  types=$(grep -c '^PASS type ' "$tmp/run-1.txt" || true)
  inits=$(grep -c '^PASS init ' "$tmp/run-1.txt" || true)

  if [ "$types" -eq 18 ]; then
    echo "PASS replay-closure"
  else
    echo "FAIL replay-closure: expected 18 'PASS type' rows, found $types"
    return 1
  fi
  if [ "$inits" -eq 19 ]; then
    echo "PASS replay-init"
  else
    echo "FAIL replay-init: expected 19 'PASS init' rows, found $inits"
    return 1
  fi

  local m
  for m in import witness; do
    if ! grep -qx "PASS mode $m" "$tmp/run-1.txt"; then
      echo "FAIL mode replay: the admission run did not report PASS mode $m"
      return 1
    fi
  done

  # Mutation control: copy the dump tree, delete one unit's AST dump, and run
  # the same replay against the copy. The deletion is the perturbation.
  if [ "$negative" -eq 1 ]; then
    local neg="$tmp/dumps"
    if ! cp -a "$dumps" "$neg"; then
      echo "FAIL negative-replay: cannot copy the dump tree"
      return 1
    fi
    local victim=
    if [ -f "$neg/commonio.ast.txt" ]; then
      victim=$neg/commonio.ast.txt
    else
      victim=$(find "$neg" -type f -name '*.ast.txt' | head -n 1 || true)
    fi
    if [ -z "$victim" ]; then
      echo "FAIL negative-replay: no AST dump to delete in $dumps"
      return 1
    fi
    rm -f "$victim"

    local rcn=0
    bash tests/newuidmap/refinement/admission/run.sh --import --witness \
      --dumps "$neg" --source "$source" --build "$build" \
      > "$tmp/run-negative.txt" 2>&1 || rcn=$?
    if [ "$rcn" -ne 0 ] || ! cmp -s "$tmp/run-1.txt" "$tmp/run-negative.txt"; then
      echo "REJECT negative-replay"
      echo "PASS negative-replay"
    else
      echo "FAIL negative-replay: the perturbed dump tree reproduced the passing report"
      return 1
    fi
  fi
}

# The record check: the coverage page must carry the route, mode, residual,
# reconciliation and heap-limit wording this item owes. No Lean evaluation.
# The page's prose is line-wrapped and a token may begin a sentence, so the
# text is folded to one line and matched case-insensitively as a fixed string.
docs_tokens=(
  'executor-refinement branch'
  'IR is **retained**'
  '--ladder'
  '--replay'
  '--docs'
  '--axioms'
  'PASS census residuals=1'
  'row-faithful oracle'
  'the observable is the returned value'
  'not equated'
  'externStep_post'
  'executorRefines_witness'
)

mode_docs() {
  local page=docs/planning/newuidmap-semantics-coverage.md
  local text token
  if [ ! -f "$page" ]; then
    echo "FAIL mode docs: page not found: $page"
    return 1
  fi
  text=$(tr '\n' ' ' < "$page")
  for token in "${docs_tokens[@]}"; do
    if grep -Fiq -- "$token" <<<"$text"; then
      echo "PASS docs-$token"
    else
      echo "FAIL docs-$token: token missing from $page"
      return 1
    fi
  done
}

# The kernel census. `ExecutorRefines` is a def, not a theorem, and is not
# censused; every name below must report exactly once.
axiom_names=(
  Sealean.C.Source.Admission.ladder_length
  Sealean.C.Source.Admission.ladder_nodup
  Sealean.C.Source.Admission.ladder_covers
  Sealean.C.Source.Admission.ladder_no_orphan
  Sealean.C.Source.Admission.ladder_reasoned
  Sealean.C.Source.Admission.ladder_no_unowned_residual
  Sealean.C.Source.Admission.errnoOfCode_errnoCodeOf
  Sealean.C.Source.Admission.readErrno_writeErrno
  Sealean.C.Source.Admission.externStep_post
  Sealean.C.Source.Admission.externStep_malloc_reconciled
  Sealean.C.Source.Admission.executorRefines_witness
)

mode_axioms() {
  if ! "$LAKE" build \
      Sealean.C.Source.Admission.Coverage \
      Sealean.C.Source.Admission.Reconcile \
      Sealean.C.Source.Admission.Refinement; then
    echo "FAIL axioms: lake build of Coverage, Reconcile and Refinement failed"
    return 1
  fi

  local out
  if ! out=$("$LAKE" env lean "$coverage/AxiomCheck.lean" 2>&1); then
    echo "FAIL axioms: AxiomCheck.lean failed to elaborate"
    printf '%s\n' "$out" | tail -40 >&2
    return 1
  fi

  local -a detail=()
  local failed=0 name count line names_part part ax
  local -a parts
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
        *)
          detail+=("unexpected axiom '$ax' in: $line")
          failed=1
          ;;
      esac
    done
  done < <(grep "depends on axioms:" <<<"$out" || true)
  if grep -q "sorryAx" <<<"$out"; then
    detail+=("sorryAx present")
    failed=1
  fi

  if [ "$failed" -ne 0 ]; then
    local joined
    joined=$(printf '%s; ' "${detail[@]}")
    echo "FAIL axioms: ${joined%; }"
    return 1
  fi
  echo "PASS axioms"
}

status=0
for m in "${modes[@]}"; do
  ok=1
  "mode_$m" || ok=0
  if [ "$ok" -eq 1 ]; then
    echo "PASS mode $m"
  else
    echo "FAIL mode $m"
    status=1
  fi
done

exit "$status"
