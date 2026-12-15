#!/usr/bin/env bash
# The pinned write-request formalization gate: module build, forbidden-token
# scan, kernel axiom census, fixture guards, source digest, page checks and
# positive-control-guarded negative controls.
#
# usage: run.sh [MODE...]
#
#   --axioms    build Sealean.Newuidmap.Bridge.WriteRequest, scan
#               WriteRequest.lean, Write.lean, Eval.lean and Exec.lean, and require exactly one
#               axiom report per census declaration, in the repository's
#               allowed set, with the page's table matching the reports
#   --fixtures  elaborate the `#guard` fixture rows and enforce their count
#   --digest    check source-digest.tsv over the four modules and the harness
#   --docs      check the item page against required-docs.txt and its counts
#   --negative  the mutation controls, each with a positive control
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

dir=tests/newuidmap/bridge/writereq
module=Sealean/Newuidmap/Bridge/WriteRequest.lean
write_module=Sealean/Newuidmap/Bridge/Write.lean
eval_module=Sealean/C/Source/Admission/Eval.lean
exec_module=Sealean/C/Source/Admission/Exec.lean
check=$dir/Check.lean
fixtures=$dir/Fixtures.lean
digest=$dir/source-digest.tsv
docs_required=$dir/required-docs.txt
page=${WRITEREQ_PAGE:-docs/planning/newuidmap-semantics-failure-paths.md}

expected_guards=33

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
elif [ -z "${LAKE:-}" ] && [ -x "${HOME}/lean-bin/lake" ]; then
  LAKE="${HOME}/lean-bin/lake"
else
  LAKE=${LAKE:-lake}
fi

census=(
  requestBytes_decode
  writeRequest_request_full
  writeRequest_rejected_no_request
  writeRequest_allocFailure_no_request
  MapRangeRecordAt
  MappingArrayRows
  ParsedMappingArray
  WriteCallObserved
  OutputInitializedPrefix
  WriteOracleContract
  EntryShape
  PinnedWriteRequest
  writeProbeMarker
  CapturedPre
  CapturedOutcome
  CapturedWriteCall
  captureBufferInitializedB
  captureBufferInitializedB_iff
  captureBufBlockPresentB
  captureBufExtentFitB
  observedPre
  observedOutcome
  observedCapture
  expectedPreWith
  expectedCaptureWith
  expectedPre
  encodeBoolU8
  encodeNatU8
  encodeIntU8
  encodeValU8
  encodeErrnoOptionU8
  writeCallCaptureEntries
  writeCallCaptureEntries_length
  writeCallCaptureEntries_injective
  writeCallOutcomeValidB
  writeCallOutcomeValidB_iff
  writeCallCaptureOracle
  writeCallCaptureOracle_target
  writeCallFaultOracle
  writeAllocFailOracle
  PinnedRunNoTargetWrite
  PinnedWriteMappingNoCall
  PinnedWriteMappingReach
  CallerPasswdBound
  CallerBound
  PinnedWriteRequestRealizes
  CapturedMapFileTargetBound
  CapturedInitializedPrefix
  WriteCallBoundaryObserved
  WriteCallOutcomeObserved
  witnessGrantInputs
  witnessBridgeParsedRow
  refusalInputs
  capturedPre_mem_equiv
  writeCall_captured_post
  parsedMappingArray_consumers
  pinned_shared_array_verify
  writeCall_boundary_observes
  cVerifyRangesWith_true_iff
  pinned_write_request_boundary
  pinned_write_request_decode_authorized
  pinned_write_request_initialized_prefix
  pinned_verify_refusal_no_request
  pinned_refusal_excludes_realization
  pinned_refusal_no_realized_request
  pinned_no_call_no_reach
  pinned_parse_refusal_no_request
  pinned_parse_refusal_no_boundary
  pinned_parse_refusal_no_realized_request
  pinned_allocation_failure_no_request
  pinned_row_allocation_refusal_no_request
  pinned_request_fault_free
  witness_fuel_bound
  pinned_exit_no_target_write
  pinned_ok_no_target_write
  pinned_refusal_exit_no_write
  pinned_allocation_exit_no_write
  witness_get_map_ranges_alloc_refusal
  pinned_write_request_witness
  pinned_selfmap_witness
  pinned_refusal_witness
  convertFrom
  convertFrom_i32_i64_neg_one
  applyBin_eq_i64_i32_neg_one
  exitBoundaryBlock
  exitBoundaryVal
  isExitBoundaryVal
  ExitBoundaryResult
  isExitBoundaryVal_eq_some_iff
  formatBlockLive
  ErrorReportPost
  ErrorReportOracleContract
  ExitBoundaryPost
  ExitBoundaryOracleContract
  failurePathOracle
  failurePathOracle_contracts
  witnessFailureBuf
  writeEioFailureOracle
  writeFullFailureOracle
  WriteFailureFirstAnswer
  refusalOracle
  allocFailureOracle
  malformedUpperBytes
  malformedInputs
  malformedBaseOracle
  malformedOracle
  failureWitnessState
  malformedWitnessState
  malformedArgvBlock
  pinned_write_full_failure_witness
  pinned_refusal_exit_boundary_witness
  pinned_row_allocation_failure_witness
  pinned_malformed_input_refusal_witness
  pinned_buffer_allocation_exit_boundary_witness
  pinned_exercised_paths_defined
)

usage() {
  cat <<'USAGE'
usage: run.sh [MODE...]
  --axioms --fixtures --digest --docs --negative --all --help
With no mode, or with --all, every mode except --help runs.
USAGE
}

want_axioms=0 want_fixtures=0 want_digest=0 want_docs=0 want_negative=0
selected=0
while [ $# -gt 0 ]; do
  case "$1" in
    --axioms) want_axioms=1; selected=1 ;;
    --fixtures) want_fixtures=1; selected=1 ;;
    --digest) want_digest=1; selected=1 ;;
    --docs) want_docs=1; selected=1 ;;
    --negative) want_negative=1; selected=1 ;;
    --all)
      want_axioms=1 want_fixtures=1 want_digest=1 want_docs=1
      want_negative=1; selected=1 ;;
    --help|-h) usage; exit 0 ;;
    *) echo "run.sh: unknown argument: $1" >&2; usage >&2; exit 2 ;;
  esac
  shift
done
if [ "$selected" -eq 0 ]; then
  want_axioms=1 want_fixtures=1 want_digest=1 want_docs=1 want_negative=1
fi

scratch=$(mktemp -d) || { echo "run.sh: cannot create a scratch directory" >&2; exit 2; }
trap 'rm -rf "$scratch"' EXIT

passed=0
failed=0
pass() { echo "PASS $*"; passed=$((passed + 1)); }
fail() { echo "FAIL $*"; failed=$((failed + 1)); }

fixtures_count() {
  grep -cE '^[[:space:]]*#guard' "$1" || true
}

# --- the forbidden-token scan ----------------------------------------------
forbidden_scan_status() {
  local file hits bad=0
  for file in "$@"; do
    if hits=$(grep -nE '\b(sorry|sorryAx|native_decide|axiom)\b' "$file" 2>/dev/null); then
      echo "forbidden: $(basename "$file"): $(tr '\n' ';' <<<"$hits")" >&2
      bad=1
    fi
  done
  return "$bad"
}

# --- the census declarations ------------------------------------------------
qualify_name() {
  case "$1" in
    convertFrom|convertFrom_i32_i64_neg_one)
      printf 'Sealean.C.Source.Admission.CTy.%s' "$1" ;;
    applyBin_eq_i64_i32_neg_one|exitBoundaryBlock|exitBoundaryVal|isExitBoundaryVal|ExitBoundaryResult|isExitBoundaryVal_eq_some_iff)
      printf 'Sealean.C.Source.Admission.%s' "$1" ;;
    *) printf 'Sealean.Newuidmap.Bridge.%s' "$1" ;;
  esac
}

census_status() {
  local name count total=0 bad=0
  for name in "${census[@]}"; do
    count=$(grep -hEc "^(theorem|def|structure) ${name}([[:space:]]|$)" \
      "$module" "$write_module" "$eval_module" "$exec_module" 2>/dev/null | awk '{s+=$1} END {print s+0}')
    if [ "$count" -ne 1 ]; then
      fail "census-${name}: expected one declaration, found ${count}"
      bad=1
    fi
    total=$((total + 1))
  done
  if [ "$bad" -eq 0 ]; then
    pass "census (${total} declarations)"
  fi
  return "$bad"
}

# --- the axiom reports ------------------------------------------------------
axioms_report_status() {
  local out_file=$1 out flat name count axline names_part ax bad=0 total rcount
  local -a parts
  out=$(cat "$out_file")
  flat=$(printf '%s' "$out" | tr '\n' ' ')
  local q
  for name in "${census[@]}"; do
    q=$(qualify_name "$name")
    count=$(grep -c "^'${q}'" <<<"$out" || true)
    if [ "$count" -ne 1 ]; then
      fail "axioms-${name}: expected exactly one report, found ${count}"
      bad=1
    fi
  done
  total=$(grep -c "^'Sealean\." <<<"$out" || true)
  if [ "$total" -ne "${#census[@]}" ]; then
    fail "axioms: expected ${#census[@]} reports, found ${total}"
    bad=1
  fi
  while IFS= read -r axline; do
    [ -n "$axline" ] || continue
    names_part=${axline#*\[}
    names_part=${names_part%\]*}
    IFS=',' read -ra parts <<<"$names_part"
    for part in "${parts[@]}"; do
      ax=$(printf '%s' "$part" | tr -d '[:space:]')
      case "$ax" in
        ""|propext|Classical.choice|Quot.sound) ;;
        *) fail "axioms: unexpected axiom '$ax' in: $axline"; bad=1 ;;
      esac
    done
  done < <(printf '%s\n' "$flat" | grep -oE 'depends on axioms: \[[^]]*\]' || true)
  if grep -q "sorryAx" <<<"$out"; then
    fail "axioms: sorryAx present"
    bad=1
  fi
  local q qre
  for name in "${census[@]}"; do
    q=$(qualify_name "$name")
    qre=$(printf '%s' "$q" | sed 's/\./\\./g')
    rcount=$(printf '%s\n' "$flat" | grep -oE \
      "'${qre}' (depends on axioms: \\[[^]]*\\]|does not depend on any axioms)" \
      | wc -l | tr -d ' ')
    if [ "$rcount" -ne 1 ]; then
      fail "axioms-${name}: malformed report (${rcount})"
      bad=1
    fi
  done
  if [ "$bad" -eq 0 ]; then
    pass "axioms (${#census[@]} reports)"
  fi
  return "$bad"
}

elaborate_status() {
  local check_file=$1 out_file=$2
  "$LAKE" env lean "$check_file" > "$out_file" 2>&1
}

axioms_status() {
  local check_file=$1 out_file=$scratch/axioms-status.out
  if ! elaborate_status "$check_file" "$out_file"; then
    fail "axioms-env: ${check_file} failed to elaborate"
    tail -30 "$out_file" >&2
    return 1
  fi
  axioms_report_status "$out_file"
}

# The page's per-declaration table must be the report this run parsed: a stale
# table would let the page certify an axiom set the build no longer has.
docs_axioms_status() {
  local page_file=$1 out_file=$2 name report cell page_set rline flat docs_ok=1
  [ -s "$page_file" ] || { fail "docs-axioms: $page_file is missing or empty"; return 1; }
  flat=$(printf '%s' "$(cat "$out_file")" | tr '\n' ' ')
  local q qre
  for name in "${census[@]}"; do
    q=$(qualify_name "$name")
    qre=$(printf '%s' "$q" | sed 's/\./\\./g')
    rline=$(printf '%s\n' "$flat" | grep -oE \
      "'${qre}' (depends on axioms: \\[[^]]*\\]|does not depend on any axioms)" \
      | head -1 || true)
    if [ -z "$rline" ]; then
      fail "docs-axioms: ${name} has no single report"
      docs_ok=0
      continue
    fi
    if [[ "$rline" == *"does not depend"* ]]; then
      report=""
    else
      report=$(printf '%s' "$rline" | sed 's/.*\[//; s/\].*//' \
        | tr ',' '\n' | tr -d '[:space:]' | sed '/^$/d' | sort | tr '\n' ' ')
    fi
    cell=$(awk -F'|' -v n="$name" '$2 ~ ("`" n "`") \
      { gsub(/^[ \t]+|[ \t]+$/, "", $3); print $3; exit }' "$page_file")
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
  fi
  return "$((1 - docs_ok))"
}

check_axioms() {
  local out_file=$scratch/check.out bad=0
  if ! "$LAKE" build Sealean.Newuidmap.Bridge.WriteRequest > "$scratch/build.log" 2>&1; then
    fail "axioms-build: Sealean.Newuidmap.Bridge.WriteRequest did not build"
    tail -30 "$scratch/build.log" >&2
    return 1
  fi
  pass "axioms-build $(basename "$module")"
  if forbidden_scan_status "$module" "$write_module" "$eval_module" "$exec_module" > "$scratch/forbidden.log" 2>&1; then
    pass "no-forbidden (WriteRequest.lean Write.lean Eval.lean Exec.lean)"
  else
    fail "no-forbidden: $(tr '\n' ';' < "$scratch/forbidden.log")"
    bad=1
  fi
  if ! census_status; then
    bad=1
  fi
  if elaborate_status "$check" "$out_file"; then
    if ! axioms_report_status "$out_file"; then
      bad=1
    fi
    if ! docs_axioms_status "$page" "$out_file"; then
      bad=1
    fi
  else
    fail "axioms-env: Check.lean failed to elaborate"
    tail -30 "$out_file" >&2
    bad=1
  fi
  return "$bad"
}

# --- the fixture rows ------------------------------------------------------
check_fixtures() {
  local actual
  if ! "$LAKE" env lean "$fixtures" > "$scratch/fixtures.log" 2>&1; then
    fail "fixtures: Fixtures.lean failed to elaborate"
    tail -30 "$scratch/fixtures.log" >&2
    return 1
  fi
  actual=$(fixtures_count "$fixtures")
  if [ "$actual" -ne "$expected_guards" ]; then
    fail "fixtures: expected ${expected_guards} #guard rows, found ${actual}"
    return 1
  fi
  pass "fixtures (${actual} guard rows)"
}

# --- the source digest -----------------------------------------------------
digest_status() {
  local digest_file=$1
  [ -f "$digest_file" ] || return 1
  sha256sum -c "$digest_file" > "$scratch/digest.log" 2>&1
}

check_digest() {
  if [ ! -f "$digest" ]; then
    fail "digest: $digest is missing"
    return 1
  fi
  if digest_status "$digest"; then
    pass digest
  else
    fail "digest: source-digest.tsv does not match"
    cat "$scratch/digest.log" >&2
    return 1
  fi
}

# --- the item page ---------------------------------------------------------
docs_tokens_status() {
  local page_file=$1 token
  while IFS= read -r token; do
    [ -n "$token" ] || continue
    grep -Fq -- "$token" "$page_file" || return 1
  done < "$docs_required"
  return 0
}

docs_counts_status() {
  local page_file=$1 fixture_file=$2 ce ge ce_n ge_n actual
  actual=$(fixtures_count "$fixture_file")
  [ "$actual" -eq "$expected_guards" ] || return 1
  ce_n=$(grep -oE 'writereq census rows: [0-9]+' "$page_file" | wc -l | tr -d ' ' || true)
  ge_n=$(grep -oE 'writereq guard rows: [0-9]+' "$page_file" | wc -l | tr -d ' ' || true)
  [ "$ce_n" -eq 1 ] || return 1
  [ "$ge_n" -eq 1 ] || return 1
  ce=$(grep -oE 'writereq census rows: [0-9]+' "$page_file" | awk '{print $4}')
  ge=$(grep -oE 'writereq guard rows: [0-9]+' "$page_file" | awk '{print $4}')
  [ "$ce" = "${#census[@]}" ] || return 1
  [ "$ge" = "$actual" ] || return 1
  [ "$ge" = "$expected_guards" ] || return 1
  return 0
}

docs_status() {
  docs_tokens_status "$1" && docs_counts_status "$1" "$fixtures"
}

check_docs() {
  local token ok=1
  if [ ! -s "$page" ]; then
    fail "docs-page: $page is missing or empty"
    return 1
  fi
  pass "docs-page $(basename "$page")"
  while IFS= read -r token; do
    [ -n "$token" ] || continue
    if grep -Fq -- "$token" "$page"; then
      pass "docs-token: '${token}'"
    else
      fail "docs-token: missing '${token}'"
      ok=0
    fi
  done < "$docs_required"
  if docs_counts_status "$page" "$fixtures"; then
    pass "docs-counts (census ${#census[@]}, guards ${expected_guards})"
  else
    fail "docs-counts: page counts or fixture guard count differ"
    ok=0
  fi
  [ "$ok" -eq 1 ]
}

# --- the negative controls -------------------------------------------------
check_negative() {
  local ok=0 mut stub stub_out stub_status stub_missing log tok
  if ! "$LAKE" build Sealean.Newuidmap.Bridge.WriteRequest > "$scratch/negative-build.log" 2>&1; then
    fail "negative-build: Sealean.Newuidmap.Bridge.WriteRequest did not build"
    tail -20 "$scratch/negative-build.log" >&2
    return 1
  fi

  # (1) a duplicated census report must fail the axiom census; the unmutated
  # copy is the positive control for the same elaboration and report check.
  mut=$scratch/neg-check
  mkdir -p "$mut"
  cp "$check" "$mut/Check.lean"
  if ( axioms_status "$mut/Check.lean" ) > "$scratch/neg-check-clean.log" 2>&1; then
    printf '#print axioms requestBytes_decode\n' >> "$mut/Check.lean"
    if ( axioms_status "$mut/Check.lean" ) > "$scratch/neg-check.log" 2>&1; then
      fail "negative-check: a duplicated census report was accepted"
      ok=1
    else
      if grep -Fq "expected exactly one report" "$scratch/neg-check.log"; then
        pass negative-check
      else
        fail "negative-check: rejected for the wrong reason"
        ok=1
      fi
    fi
  else
    fail "negative-check: the unmutated Check.lean copy did not pass"
    ok=1
  fi

  # (2) a falsified guard must fail elaboration; the unmutated copy is the
  # positive control for the same out-of-tree elaboration path.
  mut=$scratch/neg-fixtures
  mkdir -p "$mut"
  cp "$fixtures" "$mut/Fixtures.lean"
  if "$LAKE" env lean "$mut/Fixtures.lean" > "$scratch/neg-fixtures-clean.log" 2>&1; then
    sed -i 's/#guard witnessFuel = 1024/#guard witnessFuel = 999/' "$mut/Fixtures.lean"
    if "$LAKE" env lean "$mut/Fixtures.lean" > "$scratch/neg-fixtures.log" 2>&1; then
      fail "negative-fixtures: the falsified guard was accepted"
      ok=1
    else
      pass negative-fixtures
    fi
  else
    fail "negative-fixtures: the unmutated copy did not elaborate"
    ok=1
  fi

  # (2b) a falsified probe guard must fail elaboration; the unmutated copy
  # above is the positive control for the same out-of-tree elaboration path.
  mut=$scratch/neg-fixtures-probe
  mkdir -p "$mut"
  cp "$fixtures" "$mut/Fixtures.lean"
  sed -i 's/\[87, 82, 73, 84, 69\]/[87, 82, 73, 84, 70]/' "$mut/Fixtures.lean"
  if "$LAKE" env lean "$mut/Fixtures.lean" > "$scratch/neg-fixtures-probe.log" 2>&1; then
    fail "negative-fixtures-probe: the falsified probe guard was accepted"
    ok=1
  else
    pass negative-fixtures-probe
  fi

  # (2c) a falsified new failure-path guard must fail elaboration; the
  # unmutated copy is the positive control for the same out-of-tree path.
  mut=$scratch/neg-fixtures-exit
  mkdir -p "$mut"
  cp "$fixtures" "$mut/Fixtures.lean"
  if "$LAKE" env lean "$mut/Fixtures.lean" > "$scratch/neg-fixtures-exit-clean.log" 2>&1; then
    if grep -Fq 'isExitBoundaryVal (exitBoundaryVal 1) == some 1' "$mut/Fixtures.lean"; then
      sed -i 's/isExitBoundaryVal (exitBoundaryVal 1) == some 1/isExitBoundaryVal (exitBoundaryVal 1) == some 2/' "$mut/Fixtures.lean"
      if "$LAKE" env lean "$mut/Fixtures.lean" > "$scratch/neg-fixtures-exit.log" 2>&1; then
        fail "negative-fixtures-exit: the falsified exit-boundary guard was accepted"
        ok=1
      else
        pass negative-fixtures-exit
      fi
    else
      fail "negative-fixtures-exit: the target guard row was not found"
      ok=1
    fi
  else
    fail "negative-fixtures-exit: the unmutated copy did not elaborate"
    ok=1
  fi

  # (3) a page missing a required token or carrying a stale count must fail;
  # the unmutated page is the positive control for the same page check.
  if docs_status "$page"; then
    mut=$scratch/neg-page-token
    mkdir -p "$mut"
    cp "$page" "$mut/page.md"
    sed -i 's/WriteRequest\.lean/WRONGFILE.lean/g' "$mut/page.md"
    if docs_status "$mut/page.md"; then
      fail "negative-docs-token: a page missing a required token was accepted"
      ok=1
    else
      pass negative-docs-token
    fi

    mut=$scratch/neg-page-census
    mkdir -p "$mut"
    cp "$page" "$mut/page.md"
    sed -i "s/writereq census rows: ${#census[@]}/writereq census rows: 47/" "$mut/page.md"
    if docs_status "$mut/page.md"; then
      fail "negative-docs-census: a page with a stale census count was accepted"
      ok=1
    else
      pass negative-docs-census
    fi

    mut=$scratch/neg-page-guards
    mkdir -p "$mut"
    cp "$page" "$mut/page.md"
    sed -i "s/writereq guard rows: ${expected_guards}/writereq guard rows: 14/" "$mut/page.md"
    if docs_status "$mut/page.md"; then
      fail "negative-docs-guards: a page with a stale guard count was accepted"
      ok=1
    else
      pass negative-docs-guards
    fi

    # (3b) a stale token specific to the new failure-paths page must fail; the
    # unmutated page above is the positive control.
    mut=$scratch/neg-page-newtoken
    mkdir -p "$mut"
    cp "$page" "$mut/page.md"
    sed -i 's/CTy\.convertFrom/CTy.WRONG/g' "$mut/page.md"
    if docs_status "$mut/page.md"; then
      fail "negative-docs-newtoken: a page missing the new conversion token was accepted"
      ok=1
    else
      pass negative-docs-newtoken
    fi

    # (3c) a stale page axiom cell must fail the report/table comparison; the
    # unmutated page and the elaborated Check.lean report are the positive
    # control for the same comparison.
    if elaborate_status "$check" "$scratch/neg-docs-axioms-check.out"; then
      if ( docs_axioms_status "$page" "$scratch/neg-docs-axioms-check.out" ) > "$scratch/neg-docs-axioms-clean.log" 2>&1; then
        mut=$scratch/neg-page-axioms
        mkdir -p "$mut"
        awk -F'|' 'BEGIN{OFS="|"} $2 ~ "`convertFrom`" {$3=" `wrongAxiom` "} {print}' "$page" > "$mut/page.md"
        if ( docs_axioms_status "$mut/page.md" "$scratch/neg-docs-axioms-check.out" ) > "$scratch/neg-docs-axioms.log" 2>&1; then
          fail "negative-docs-axioms: a page with a stale axiom cell was accepted"
          ok=1
        else
          pass negative-docs-axioms
        fi
      else
        fail "negative-docs-axioms-control: the unmutated page did not pass the axiom table check"
        ok=1
      fi
    else
      fail "negative-docs-axioms-control: Check.lean did not elaborate"
      ok=1
    fi
  else
    fail "negative-docs-control: the unmutated page did not pass"
    ok=1
  fi

  # (4) a mutated source digest must fail; the unmutated digest is the
  # positive control for the same check.
  mut=$scratch/neg-digest.tsv
  cp "$digest" "$mut"
  if digest_status "$mut"; then
    sed -i '1s/^[0-9a-f]\{64\}/0000000000000000000000000000000000000000000000000000000000000000/' "$mut"
    if digest_status "$mut"; then
      fail "negative-digest: a mutated source digest was accepted"
      ok=1
    else
      pass negative-digest
    fi
  else
    fail "negative-digest-control: the unmutated digest did not pass"
    ok=1
  fi

  # (5) an injected forbidden token must fail the scan; the unmutated module
  # copy is the positive control for the same scan path.
  mut=$scratch/neg-scan.lean
  cp "$module" "$mut"
  if forbidden_scan_status "$mut" > "$scratch/neg-scan-clean.log" 2>&1; then
    for tok in sorry sorryAx native_decide axiom; do
      cp "$module" "$mut"
      case "$tok" in
        sorry) printf '\ntheorem injectedSorry : True := sorry\n' >> "$mut" ;;
        sorryAx) printf '\n#check sorryAx\n' >> "$mut" ;;
        native_decide) printf '\nexample : True := by native_decide\n' >> "$mut" ;;
        axiom) printf '\naxiom injectedAxiom : True\n' >> "$mut" ;;
      esac
      if forbidden_scan_status "$mut" > "$scratch/neg-scan-${tok}.log" 2>&1; then
        fail "negative-forbidden-${tok}: the injected token was accepted"
        ok=1
      else
        pass "negative-forbidden-${tok}"
      fi
    done
  else
    fail "negative-scan-control: the unmutated module copy did not scan clean"
    ok=1
  fi

  # (6) a stub lake whose `env lean` fails must fail --axioms; the real
  # Check.lean is the positive control for the same census.
  if "$LAKE" env lean "$check" > "$scratch/neg-axioms-control.log" 2>&1; then
    pass negative-axioms-control
  else
    fail "negative-axioms-control: the real Check.lean did not elaborate"
    ok=1
  fi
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
  if stub_out=$(LAKE=$stub bash "${BASH_SOURCE[0]}" --axioms 2>&1); then
    stub_status=0
  else
    stub_status=$?
  fi
  stub_missing=""
  grep -Fq "FAIL axioms-env" <<<"$stub_out" || stub_missing+=" FAIL-axioms-env"
  grep -Fq "PASS axioms-build" <<<"$stub_out" || stub_missing+=" PASS-build"
  if [ "$stub_status" -eq 1 ] && [ -z "$stub_missing" ]; then
    pass negative-axioms
  else
    fail "negative-axioms: the stub lake did not fail the census as required (exit $stub_status, missing:${stub_missing:-none})"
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
if [ "$want_docs" -eq 1 ]; then run_mode docs check_docs; fi
if [ "$want_negative" -eq 1 ]; then run_mode negative check_negative; fi

echo "$passed passed, $failed failed"
if [ "$failed" -eq 0 ]; then exit 0; fi
exit 1
