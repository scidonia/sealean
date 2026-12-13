#!/usr/bin/env bash
# The pilot flow gate: the kernel axiom census over the flow's 23 theorems, the
# no-`sorry` scan, the source digest, the frozen transcription census over the
# recorded dumps, the gate's negative controls, and the pilot page.
#
# usage: run.sh [--group pilot]... [MODE...] [OPTIONS]
#
# Groups (the axiom census filter; the default is `pilot`):
#   --group pilot
#
# Modes:
#   --transcript   read the recorded dumps and compare the per-function census
#   --docs         check the pilot page against required-docs.txt
#   --digest       accepted for symmetry; the digest always runs
#
# Options:
#   --dumps DIR    the recorded dump root (--transcript)
#   --source DIR   the pinned shadow-utils tree (--transcript)
#   --build DIR    the configured build directory (--transcript)
#   --nss DIR      the shim-nss.sh output directory (--transcript; built
#                  automatically from --source/--build when omitted)
#   --help         print this text
#
# Every invocation builds the module, runs the axiom census, the no-`sorry`
# scan and the digest. `--transcript` first re-runs the units gate's transcript
# mode, so the reused call-graph rows are checked by their owner, then runs the
# pilot driver and checks the flow's own frozen rows and the five controls.
# A selected group prints one `PASS mode <group>` row. Exit 0 every row passed,
# 1 one failed, 2 a usage error.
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

dir=tests/newuidmap/refinement/pilot
module=Sealean/Newuidmap/RefinementPilot.lean
layouts=tests/newuidmap/refinement/admission/system-layouts.tsv
page=docs/planning/newuidmap-refinement-pilot.md
table=$dir/transcripts.tsv
digest=$dir/source-digest.tsv
docs_required=$dir/required-docs.txt

usage() {
  cat <<'USAGE'
usage: run.sh [--group pilot] [--transcript] [--docs] [--digest]
  --group pilot
  --transcript --docs --digest
  --dumps DIR --source DIR --build DIR [--nss DIR]
  --help
USAGE
}

census_pilot=(
  Sealean.Newuidmap.callerSnapshot_uid
  Sealean.Newuidmap.callerSnapshot_name
  Sealean.Newuidmap.cGetMyPwent_none_iff
  Sealean.Newuidmap.cGetMyPwent_uid
  Sealean.Newuidmap.cGetMyPwent_caller
  Sealean.Newuidmap.cRangeCount_eq
  Sealean.Newuidmap.cRangeCount_shape
  Sealean.Newuidmap.cRangeCount_reject
  Sealean.Newuidmap.cRangeCount_of_shape
  Sealean.Newuidmap.cGetMapRanges_entry_reject
  Sealean.Newuidmap.cEntry_readShape
  Sealean.Newuidmap.cLoopEncode_rows
  Sealean.Newuidmap.cPilotFlow_delivered_of_verify
  Sealean.Newuidmap.cPilotFlow_delivered
  Sealean.Newuidmap.cPilotFlow_parseReject
  Sealean.Newuidmap.cPilotFlow_verifyReject
  Sealean.Newuidmap.cPilotFlow_scanReject
  Sealean.Newuidmap.cPilotFlow_mapAllocReject
  Sealean.Newuidmap.cPilotFlow_allocFailure
  Sealean.Newuidmap.cPilotFlow_writeFailure
  Sealean.Newuidmap.pilotFlow_write_witness
  Sealean.Newuidmap.pilotFlow_selfmap_request
  Sealean.Newuidmap.pilotFlow_reject_gapped
)

groups=()
transcript=0
docs=0
dumps= source= build= nss=

add_group() {
  local g
  for g in "${groups[@]:-}"; do
    [ "$g" = "$1" ] && return 0
  done
  groups+=("$1")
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
    --group)
      need_value "$1" "${2:-}"
      case "$2" in
        pilot) add_group pilot ;;
        *) echo "run.sh: unknown group: $2" >&2; usage >&2; exit 2 ;;
      esac
      shift 2
      ;;
    --transcript) transcript=1; shift ;;
    --docs) docs=1; shift ;;
    --digest) shift ;;
    --dumps) need_value "$1" "${2:-}"; dumps=$2; shift 2 ;;
    --source) need_value "$1" "${2:-}"; source=$2; shift 2 ;;
    --build) need_value "$1" "${2:-}"; build=$2; shift 2 ;;
    --nss) need_value "$1" "${2:-}"; nss=$2; shift 2 ;;
    --help|-h) usage; exit 0 ;;
    *) echo "run.sh: unknown argument: $1" >&2; usage >&2; exit 2 ;;
  esac
done

[ ${#groups[@]} -gt 0 ] || groups=(pilot)

if [ "$transcript" -eq 1 ]; then
  [ -n "$dumps" ] || { echo "run.sh: --dumps DIR is required by --transcript" >&2; exit 2; }
  [ -n "$source" ] || { echo "run.sh: --source DIR is required by --transcript" >&2; exit 2; }
  [ -n "$build" ] || { echo "run.sh: --build DIR is required by --transcript" >&2; exit 2; }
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

# --- the module build -------------------------------------------------------
if "$LAKE" build Sealean.Newuidmap.RefinementPilot > "$scratch/build.log" 2>&1; then
  pass build Sealean.Newuidmap.RefinementPilot
else
  fail build Sealean.Newuidmap.RefinementPilot
  tail -40 "$scratch/build.log" >&2
fi

# --- the no-`sorry` scan ----------------------------------------------------
if grep -nE '\bsorry\b' "$module" > "$scratch/sorry.log" 2>/dev/null; then
  echo "FAIL no-sorry: $(tr '\n' ';' < "$scratch/sorry.log")"
  failed=$((failed + 1))
else
  pass no-sorry
fi

# --- the axiom census -------------------------------------------------------
check_axioms() {
  local g=$1
  local -a names
  case "$g" in
    pilot) names=("${census_pilot[@]}") ;;
  esac
  local out detail=() name count part ax line names_part bad=0
  local -a parts
  if ! out=$("$LAKE" env lean "$dir/Check.lean" 2>&1); then
    echo "FAIL axioms $g: Check.lean failed to elaborate"
    printf '%s\n' "$out" | tail -40 >&2
    failed=$((failed + 1))
    return 1
  fi
  for name in "${names[@]}"; do
    count=$(grep -c "^'${name}'" <<<"$out" || true)
    if [ "$count" -ne 1 ]; then
      detail+=("expected exactly one report for $name, found $count")
      bad=1
    fi
  done
  while IFS= read -r line; do
    names_part=${line#*\[}
    names_part=${names_part%\]*}
    local lname=${line#\'}
    lname=${lname%%\'*}
    local selected=0 n
    for n in "${names[@]}"; do
      [ "$n" = "$lname" ] && selected=1
    done
    [ "$selected" -eq 1 ] || continue
    IFS=',' read -ra parts <<<"$names_part"
    for part in "${parts[@]}"; do
      ax=$(printf '%s' "$part" | tr -d '[:space:]')
      case "$ax" in
        ""|propext|Classical.choice|Quot.sound) ;;
        *) detail+=("unexpected axiom '$ax' in: $line"); bad=1 ;;
      esac
    done
  done < <(grep "depends on axioms:" <<<"$out" || true)
  if [ "$bad" -eq 0 ]; then
    pass "axioms $g (${#names[@]} reports)"
    return 0
  else
    local joined
    joined=$(printf '%s; ' "${detail[@]}")
    echo "FAIL axioms $g: ${joined%; }"
    failed=$((failed + 1))
    return 1
  fi
}
for g in "${groups[@]}"; do
  check_axioms "$g" || true
done

# The axiom gate's negative control: a stub `lake` whose `env lean` fails must
# make the census fail this gate with exit status 1.
axioms_control() {
  local stub=$scratch/lake-stub out status
  cat > "$stub" <<'STUB'
#!/usr/bin/env bash
if [ "$1" = env ]; then
  echo "stub lake: forced Check.lean elaboration failure" >&2
  exit 1
fi
exit 0
STUB
  chmod +x "$stub"
  if out=$(LAKE=$stub PILOT_AXIOMS_CONTROL=1 bash "$dir/run.sh" --group pilot 2>&1); then
    status=0
  else
    status=$?
  fi
  if [ "$status" -eq 1 ] && grep -Fq "FAIL axioms pilot" <<<"$out"; then
    pass negative-axioms
  else
    fail "negative-axioms: a failing Check.lean elaboration did not fail the gate (exit $status)"
  fi
}
[ "${PILOT_AXIOMS_CONTROL:-0}" -eq 1 ] || axioms_control

# --- the source digest ------------------------------------------------------
if [ -f "$digest" ] && sha256sum -c "$digest" > "$scratch/digest.log" 2>&1; then
  pass digest
else
  fail digest
  cat "$scratch/digest.log" 2>/dev/null || true
fi

# --- the transcription census ----------------------------------------------
ast_dump() { printf '%s/ast/%s.ast.txt' "$dumps" "$1"; }

# Compare the observed TABLE rows with a transcript table. The nine compared
# columns are the TABLE payload (unit, function, expressions, statements,
# parameters, variadic, calls, globals, indirect); the anchor column is the
# tenth and is checked against the dump text instead. Rows whose expression
# column is `-` are macros and are checked by their anchor only.
table_matches() {
  local file=$1
  awk -F'\t' 'NR>1 && $3!="-"{print $1"\t"$2"\t"$3"\t"$4"\t"$5"\t"$6"\t"$7"\t"$8"\t"$9}' "$file" \
    | sort > "$scratch/expected.nine"
  sort "$scratch/observed.nine" > "$scratch/observed.sorted"
  cmp -s "$scratch/expected.nine" "$scratch/observed.sorted"
}

emit_rows() {
  local file=$1
  while IFS=$'\t' read -r u f e s p v calls globals indirect anchor; do
    [ -n "${u:-}" ] || continue
    [ "$u" = "unit" ] && continue
    if [ "$e" = "-" ]; then
      if [ -n "${anchor:-}" ] && grep -Fq -- "$anchor" "$(ast_dump "$u")"; then
        pass "transcript-macro $u/$f"
      else
        fail "transcript-macro $u/$f: anchor not found in $(ast_dump "$u")"
      fi
      continue
    fi
    if [ -n "${anchor:-}" ] && ! grep -Fq -- "$anchor" "$(ast_dump "$u")"; then
      fail "transcript $u/$f: anchor not found in $(ast_dump "$u")"
      continue
    fi
    if grep -Fxq "$u	$f	$e	$s	$p	$v	$calls	$globals	$indirect" "$scratch/observed.nine"; then
      pass "transcript $u/$f"
    else
      fail "transcript $u/$f: frozen row not in the observed census"
    fi
  done < "$file"
}

transcript_mode() {
  local ok=1
  if [ -z "$nss" ]; then
    nss=$scratch/shim
    if ! bash tests/newuidmap/refinement/admission/shim-nss.sh \
        --source "$source" --build "$build" --out "$nss" > "$scratch/shim.log" 2>&1; then
      echo "FAIL transcript: shim-nss.sh did not produce its dumps"
      tail -20 "$scratch/shim.log" >&2
      return 1
    fi
  fi
  if ! "$LAKE" build Sealean.C.Source.Admission.Check \
      Sealean.C.Frontend.ClangImport > "$scratch/transcript-build.log" 2>&1; then
    echo "FAIL transcript: the gate's Lean modules did not build"
    tail -30 "$scratch/transcript-build.log" >&2
    return 1
  fi
  if ! "$LAKE" env lean --run "$dir/TranscriptRunPilot.lean" \
      --dumps "$dumps" --source "$source" --build "$build" --nss "$nss" \
      --system-layouts "$layouts" > "$scratch/transcript.log" 2>&1; then
    echo "FAIL transcript: TranscriptRunPilot.lean exited nonzero"
    tail -40 "$scratch/transcript.log" >&2
    return 1
  fi
  grep -E '^(FAIL|NOTE)' "$scratch/transcript.log" || true
  awk -F'\t' '/^TABLE /{sub(/^TABLE /,""); print $1"\t"$2"\t"$3"\t"$4"\t"$5"\t"$6"\t"$7"\t"$8"\t"$9}' \
    "$scratch/transcript.log" > "$scratch/observed.nine"

  if table_matches "$table"; then
    emit_rows "$table"
  else
    echo "FAIL transcript-set: the observed census differs from $table"
    diff "$scratch/expected.nine" "$scratch/observed.sorted" || true
    ok=0
  fi

  # The five negative controls: a dropped row, an added row, a changed frozen
  # construct count, a changed call signature, and a changed global signature
  # must each be rejected.
  local control
  for control in drop-row add-row change-count change-call change-global; do
    cp "$table" "$scratch/negative.tsv"
    case "$control" in
      drop-row)
        awk -F'\t' 'NR==1{print; next} $3=="-"{print; next} !done{done=1; next} {print}' \
          "$table" > "$scratch/negative.tsv"
        ;;
      add-row)
        printf 'TABLE\tghost\t1\t1\t1\tfalse\tghost:lib:1\tnone\t0\tghost-anchor\n' \
          >> "$scratch/negative.tsv"
        ;;
      change-count)
        awk -F'\t' 'BEGIN{OFS="\t"} NR>1 && $3!="-" && !done{$3=$3+1; done=1} {print}' \
          "$table" > "$scratch/negative.tsv"
        ;;
      change-call)
        awk -F'\t' 'BEGIN{OFS="\t"} NR>1 && $3!="-" && !done{$7="ghost:lib:1"; done=1} {print}' \
          "$table" > "$scratch/negative.tsv"
        ;;
      change-global)
        awk -F'\t' 'BEGIN{OFS="\t"} NR>1 && $3!="-" && !done{$8="ghost:1"; done=1} {print}' \
          "$table" > "$scratch/negative.tsv"
        ;;
    esac
    if table_matches "$scratch/negative.tsv"; then
      echo "FAIL negative-$control: the mutated table was accepted"
      ok=0
    else
      echo "REJECT negative-$control"
      pass "negative-$control"
    fi
  done
  [ "$ok" -eq 1 ]
}

if [ "$transcript" -eq 1 ]; then
  if [ -z "$nss" ]; then
    nss=$scratch/shim
    if ! bash tests/newuidmap/refinement/admission/shim-nss.sh \
        --source "$source" --build "$build" --out "$nss" > "$scratch/shim.log" 2>&1; then
      fail "transcript-units: shim-nss.sh did not produce its dumps"
      tail -20 "$scratch/shim.log" >&2
    fi
  fi
  if bash tests/newuidmap/refinement/units/run.sh --transcript \
      --dumps "$dumps" --source "$source" --build "$build" \
      ${nss:+--nss "$nss"} > "$scratch/units.log" 2>&1; then
    pass transcript-units
  else
    fail "transcript-units: the units gate did not exit 0"
    tail -40 "$scratch/units.log" >&2
  fi
  if ! transcript_mode; then
    failed=$((failed + 1))
  fi
fi

# --- the pilot page ---------------------------------------------------------
if [ "$docs" -eq 1 ]; then
  if [ -f "$page" ] && [ -s "$page" ]; then
    pass docs-page
  else
    fail "docs-page: $page is missing or empty"
  fi
  docs_ok=1
  while IFS= read -r token; do
    [ -n "$token" ] || continue
    if ! grep -Fq -- "$token" "$page"; then
      echo "FAIL docs-tokens: missing '$token'"
      docs_ok=0
    fi
  done < "$docs_required"
  if [ "$docs_ok" -eq 1 ]; then
    pass docs-tokens
  else
    failed=$((failed + 1))
  fi
fi

# --- summary ----------------------------------------------------------------
echo "$passed passed, $failed failed"
status=0
for g in "${groups[@]}"; do
  if [ "$failed" -eq 0 ]; then
    echo "PASS mode $g"
  else
    echo "FAIL mode $g"
    status=1
  fi
done
exit "$status"
