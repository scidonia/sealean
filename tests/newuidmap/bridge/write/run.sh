#!/usr/bin/env bash
# The write-request bridge census and receipt gate.
#
# usage: run.sh [MODE...]
#
#   --axioms    build Sealean.Newuidmap.Bridge.Write, scan it for `sorry`, and
#               require one axiom report per census declaration, in the
#               repository's allowed set
#   --fixtures  elaborate the `#guard` fixture rows
#   --digest    check source-digest.tsv over the module and the harness
#   --gaps      re-derive the measured-gap rows from the committed tables
#   --docs      check the item page against required-docs.txt and its counts
#   --negative  the gap, page and axiom negative controls
#   --all       every mode above; the same as naming no mode
#   --help      print this text
#
# With no mode every mode above runs, so the default invocation is the whole
# gate. A selected mode prints one `PASS`/`FAIL` row per check and the summary
# names each selected mode's status.
#
# Exit 0 when every selected row passed, 1 when one failed, 2 on a usage error.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd) || exit 2
cd "$root"

dir=tests/newuidmap/bridge/write
module=Sealean/Newuidmap/Bridge/Write.lean
check=$dir/Check.lean
fixtures=$dir/Fixtures.lean
digest=$dir/source-digest.tsv
docs_required=$dir/required-docs.txt
page=${WRITE_PAGE:-docs/planning/newuidmap-semantics-write.md}
closure=c/newuidmap/admission/closure.tsv
transcripts=${WRITE_TRANSCRIPTS:-tests/newuidmap/refinement/units/transcripts.tsv}

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
elif [ -z "${LAKE:-}" ] && [ -x "${HOME}/lean-bin/lake" ]; then
  LAKE="${HOME}/lean-bin/lake"
else
  LAKE=${LAKE:-lake}
fi

census=(
  cWriteFull_bytes_spec
  cWriteFullGo_eintr
  eintr_is_not_eio
  writePost_outcome
  writePost_failure_errno
  writeFullKernel_post_heap
  allocation_failure_caller_side
  writeAdmitted
  writeRequest_observable
  shippedProgram_no_write_full
  externStep_write_full
  externStep_write_eio
  executorRefines_transfer
  seven_run_ok
  executorRefines_transfer_seven
  cWriteFull_not_value_determined
  seven_frame_block_outside_source_heap
  writeTranscribe_witness
)

usage() {
  cat <<'USAGE'
usage: run.sh [MODE...]
  --axioms --fixtures --digest --gaps --docs --negative --all --help
With no mode, or with --all, every mode except --help runs.
USAGE
}

want_axioms=0 want_fixtures=0 want_digest=0 want_gaps=0 want_docs=0 want_negative=0
selected=0
while [ $# -gt 0 ]; do
  case "$1" in
    --axioms) want_axioms=1; selected=1 ;;
    --fixtures) want_fixtures=1; selected=1 ;;
    --digest) want_digest=1; selected=1 ;;
    --gaps) want_gaps=1; selected=1 ;;
    --docs) want_docs=1; selected=1 ;;
    --negative) want_negative=1; selected=1 ;;
    --all)
      want_axioms=1 want_fixtures=1 want_digest=1 want_gaps=1 want_docs=1
      want_negative=1; selected=1 ;;
    --help|-h) usage; exit 0 ;;
    *) echo "run.sh: unknown argument: $1" >&2; usage >&2; exit 2 ;;
  esac
  shift
done
if [ "$selected" -eq 0 ]; then
  want_axioms=1 want_fixtures=1 want_digest=1 want_gaps=1 want_docs=1 want_negative=1
fi

scratch=$(mktemp -d) || { echo "run.sh: cannot create a scratch directory" >&2; exit 2; }
trap 'rm -rf "$scratch"' EXIT

passed=0
failed=0
pass() { echo "PASS $*"; passed=$((passed + 1)); }
fail() { echo "FAIL $*"; failed=$((failed + 1)); }

# --- the axiom census ------------------------------------------------------
check_axioms() {
  local out count name line part ax names_part bad=0
  local -a parts
  if ! "$LAKE" build Sealean.Newuidmap.Bridge.Write > "$scratch/build.log" 2>&1; then
    fail "axioms-build: Sealean.Newuidmap.Bridge.Write did not build"
    tail -30 "$scratch/build.log" >&2
    return 1
  fi
  pass "axioms-build $(basename "$module")"
  if grep -nE '\bsorry\b' "$module" > "$scratch/sorry.log" 2>/dev/null; then
    fail "no-sorry: $(tr '\n' ';' < "$scratch/sorry.log")"
    return 1
  fi
  pass no-sorry
  if ! out=$("$LAKE" env lean "$check" 2>&1); then
    fail "axioms: Check.lean failed to elaborate"
    printf '%s\n' "$out" | tail -30 >&2
    return 1
  fi
  for name in "${census[@]}"; do
    count=$(grep -c "^'Sealean.Newuidmap.Bridge.${name}'" <<<"$out" || true)
    if [ "$count" -ne 1 ]; then
      fail "axioms-${name}: expected exactly one report, found ${count}"
      bad=1
    fi
  done
  while IFS= read -r line; do
    names_part=${line#*\[}
    names_part=${names_part%\]*}
    local lname=${line#\'}
    lname=${lname%%\'*}
    local hit=0 n
    for n in "${census[@]}"; do
      [ "Sealean.Newuidmap.Bridge.${n}" = "$lname" ] && hit=1
    done
    [ "$hit" -eq 1 ] || continue
    IFS=',' read -ra parts <<<"$names_part"
    for part in "${parts[@]}"; do
      ax=$(printf '%s' "$part" | tr -d '[:space:]')
      case "$ax" in
        ""|propext|Classical.choice|Quot.sound) ;;
        *) fail "axioms: unexpected axiom '$ax' in: $line"; bad=1 ;;
      esac
    done
  done < <(grep "depends on axioms:" <<<"$out" || true)
  if grep -q "sorryAx" <<<"$out"; then
    fail "axioms: sorryAx present"
    bad=1
  fi

  # The page's per-declaration table must be the report this run parsed: a
  # stale table would let the page certify an axiom set the build no longer has.
  local docs_ok=1 rline report cell page_set
  if [ ! -s "$page" ]; then
    fail "docs-axioms: $page is missing or empty"
    bad=1
  else
    for name in "${census[@]}"; do
      rline=$(grep -F "'Sealean.Newuidmap.Bridge.${name}'" <<<"$out" \
        | grep -E "depends on axioms:|does not depend" | head -1 || true)
      report=$(printf '%s' "$rline" | awk -F'[][]' '{print $2}' \
        | tr ',' '\n' | tr -d '[:space:]' | sed '/^$/d' | sort | tr '\n' ' ')
      cell=$(awk -F'|' -v n="$name" '$2 ~ ("`" n "`") \
        { gsub(/^[ \t]+|[ \t]+$/, "", $3); print $3; exit }' "$page")
      if [ -z "$cell" ]; then
        fail "docs-axioms: ${name} page=absent report='${report}'"
        docs_ok=0
        continue
      fi
      if [ "$cell" = "none" ]; then
        page_set=""
      else
        page_set=$(printf '%s' "$cell" | sed 's/`//g' | tr ',' '\n' \
          | tr -d '[:space:]' | sed '/^$/d' | sort | tr '\n' ' ')
      fi
      if [ "$page_set" != "$report" ]; then
        fail "docs-axioms: ${name} page='${cell}' report='${report}'"
        docs_ok=0
      fi
    done
    if [ "$docs_ok" -eq 1 ]; then
      pass docs-axioms
    else
      bad=1
    fi
  fi

  [ "$bad" -eq 0 ] || return 1
  pass "axioms (${#census[@]} reports)"
}

# --- the fixture rows ------------------------------------------------------
check_fixtures() {
  local out actual
  if ! out=$("$LAKE" env lean "$fixtures" 2>&1); then
    fail "fixtures: Fixtures.lean failed to elaborate"
    printf '%s\n' "$out" | tail -30 >&2
    return 1
  fi
  actual=$(grep -cE '^[[:space:]]*#guard' "$fixtures" || true)
  pass "fixtures (${actual} guard rows)"
}

# --- the source digest -----------------------------------------------------
check_digest() {
  if [ ! -f "$digest" ]; then
    fail "digest: $digest is missing"
    return 1
  fi
  if sha256sum -c "$digest" > "$scratch/digest.log" 2>&1; then
    pass digest
  else
    fail "digest: source-digest.tsv does not match"
    cat "$scratch/digest.log" >&2
    return 1
  fi
}

# --- the measured-gap census ----------------------------------------------
# Every row is re-derived from the committed table that carries it, and the
# emitted-program row has an affirmative control (the closure does name the
# unit) beside its negative one (the program does not emit it).
gap_census() {
  local table=$1 ok=0 n c h
  n=$(awk -F'\t' '$1=="tu" && $2=="write_full" && $3=="lib/write_full.c"' \
    "$closure" | wc -l)
  if [ "$n" -eq 1 ]; then
    pass gaps-closure
  else
    echo "FAIL gaps-closure: expected one 'tu write_full lib/write_full.c' row, found $n"
    ok=1
  fi
  n=$(awk -F'\t' '$1=="write_full" && $2=="write_full" && $3=="31" && $4=="15" \
    && $5=="3" && $6=="false" \
    && $7=="__errno_location:lib:1 write:lib:1" && $8=="none" && $9=="0" \
    && $10=="write_full"' "$table" | wc -l)
  if [ "$n" -eq 1 ]; then
    pass gaps-transcript
  else
    echo "FAIL gaps-transcript: expected one write_full transcript row, found $n"
    ok=1
  fi
  n=$(grep -c '^sourceProgram (' Sealean/C/Source/Program.lean || true)
  if [ "$n" -eq 1 ]; then
    c=$(grep -o 'include_str "[^"]*\.c"' Sealean/C/Source/Program.lean || true)
    h=$(grep -o 'include_str "[^"]*\.h"' Sealean/C/Source/Program.lean || true)
    if [ "$c" = 'include_str "../../../c/json_parser.c"' ] && \
       [ "$h" = 'include_str "../../../c/json_parser.h"' ]; then
      pass gaps-program
    else
      echo "FAIL gaps-program: unexpected includes: $c $h"
      ok=1
    fi
  else
    echo "FAIL gaps-program: expected one sourceProgram command, found $n"
    ok=1
  fi
  n=$(grep -c 'write_full' Sealean/C/Source/Program.lean || true)
  if [ "$n" -eq 0 ]; then
    pass gaps-program-negative
  else
    echo "FAIL gaps-program-negative: the emitted program names write_full"
    ok=1
  fi
  return "$ok"
}

# --- the item page ---------------------------------------------------------
docs_check() {
  local doc=$1 ok=1 token census_rows guard_rows gap_rows actual
  if [ ! -s "$doc" ]; then
    fail "docs-page: $doc is missing or empty"
    return 1
  fi
  pass "docs-page $(basename "$doc")"
  while IFS= read -r token; do
    [ -n "$token" ] || continue
    if grep -Fq -- "$token" "$doc"; then
      pass "docs-tokens: '${token}'"
    else
      fail "docs-tokens: missing '${token}'"
      ok=0
    fi
  done < "$docs_required"
  census_rows=$(grep -oE 'census rows: [0-9]+' "$doc" | head -1 | awk '{print $3}')
  guard_rows=$(grep -oE 'guard rows: [0-9]+' "$doc" | head -1 | awk '{print $3}')
  actual=$(grep -cE '^[[:space:]]*#guard' "$fixtures" || true)
  gap_rows=$(grep -cE '^\| G[0-9]+ \|' "$doc" || true)
  if [ "$gap_rows" = "3" ]; then
    pass "docs-residuals (${gap_rows} rows)"
  else
    fail "docs-residuals: page has ${gap_rows} measured-gap rows, expected 3"
    ok=0
  fi
  if [ "$census_rows" = "${#census[@]}" ]; then
    pass "docs-census (${#census[@]} rows)"
  else
    fail "docs-census: page says 'census rows: ${census_rows:-none}', the census has ${#census[@]}"
    ok=0
  fi
  if [ "$guard_rows" = "$actual" ]; then
    pass "docs-guards (${actual} rows)"
  else
    fail "docs-guards: page says 'guard rows: ${guard_rows:-none}', Fixtures.lean has $actual"
    ok=0
  fi
  return "$((1 - ok))"
}

# --- the negative controls -------------------------------------------------
negative_controls() {
  local ok=0 out status page_copy stub

  # The gap census rejects a transcript row whose call signature moved.
  awk -F'\t' 'BEGIN{OFS="\t"} $1=="write_full"{$7="__errno_location:lib:1 write:lib:2"} {print}' \
    "$transcripts" > "$scratch/transcripts.tsv"
  if out=$(WRITE_TRANSCRIPTS=$scratch/transcripts.tsv bash "$dir/run.sh" --gaps 2>&1); then
    echo "FAIL negative-gaps: the mutated transcript table was accepted"
    ok=1
  else
    if grep -Fq "FAIL gaps-transcript" <<<"$out"; then
      pass negative-gaps
    else
      echo "FAIL negative-gaps: the gate failed for the wrong reason"
      ok=1
    fi
  fi

  # The page check rejects a page that lost a required token, and accepts the
  # same page with every token present.
  page_copy=$scratch/page-with-tokens.md
  {
    while IFS= read -r token; do
      [ -n "$token" ] || continue
      printf '%s\n' "$token"
    done < "$docs_required"
    printf 'census rows: %s\nguard rows: %s\n' "${#census[@]}" \
      "$(grep -cE '^[[:space:]]*#guard' "$fixtures" || true)"
    printf '| G1 | synthetic |\n| G2 | synthetic |\n| G3 | synthetic |\n'
  } > "$page_copy"
  if ! WRITE_PAGE=$page_copy bash "$dir/run.sh" --docs > /dev/null 2>&1; then
    echo "FAIL negative-docs-positive: a page carrying every token was rejected"
    ok=1
  fi
  grep -v -x -F "$(tail -n 2 "$docs_required" | head -1)" "$page_copy" \
    > "$scratch/page-missing-token.md" || true
  if out=$(WRITE_PAGE=$scratch/page-missing-token.md bash "$dir/run.sh" --docs 2>&1); then
    echo "FAIL negative-docs: a page missing a required token was accepted"
    ok=1
  else
    if grep -Fq "FAIL docs-tokens" <<<"$out"; then
      pass negative-docs
    else
      echo "FAIL negative-docs: the gate failed for the wrong reason"
      ok=1
    fi
  fi

  # The page's axiom table is compared with the report the build produced, so a
  # page that carries a different set must fail that comparison.
  awk -F'|' 'BEGIN{OFS="|"} $2 ~ "`writePost_outcome`" \
      {$3=" `propext`, `Quot.sound` "} {print}' "$page" \
    > "$scratch/page-bad-axioms.md"
  if out=$(WRITE_PAGE=$scratch/page-bad-axioms.md bash "$dir/run.sh" --axioms 2>&1); then
    echo "FAIL negative-docs-axioms: a page with a stale axiom set was accepted"
    ok=1
  else
    if grep -Fq "FAIL docs-axioms: writePost_outcome" <<<"$out"; then
      pass negative-docs-axioms
    else
      echo "FAIL negative-docs-axioms: the gate failed for the wrong reason"
      ok=1
    fi
  fi

  # A `lake` whose `env lean` fails must fail the axiom census.
  stub=$scratch/lake-stub
  cat > "$stub" <<'STUB'
#!/usr/bin/env bash
if [ "$1" = env ]; then
  echo "stub lake: forced Check.lean elaboration failure" >&2
  exit 1
fi
exit 0
STUB
  chmod +x "$stub"
  if out=$(LAKE=$stub bash "$dir/run.sh" --axioms 2>&1); then
    status=0
  else
    status=$?
  fi
  if [ "$status" -eq 1 ] && grep -Fq "FAIL axioms" <<<"$out"; then
    pass negative-axioms
  else
    echo "FAIL negative-axioms: a failing Check.lean elaboration did not fail the gate (exit $status)"
    ok=1
  fi
  return "$ok"
}

run_mode() {
  local name=$1
  shift
  if "$@"; then
    pass "mode ${name}"
  else
    fail "mode ${name}"
  fi
}

if [ "$want_axioms" -eq 1 ]; then run_mode axioms check_axioms; fi
if [ "$want_fixtures" -eq 1 ]; then run_mode fixtures check_fixtures; fi
if [ "$want_digest" -eq 1 ]; then run_mode digest check_digest; fi
if [ "$want_gaps" -eq 1 ]; then run_mode gaps gap_census "$transcripts"; fi
if [ "$want_docs" -eq 1 ]; then run_mode docs docs_check "$page"; fi
if [ "$want_negative" -eq 1 ]; then run_mode negative negative_controls; fi

echo "$passed passed, $failed failed"
if [ "$failed" -eq 0 ]; then exit 0; fi
exit 1
