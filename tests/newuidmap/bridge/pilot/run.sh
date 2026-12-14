#!/usr/bin/env bash
# The pilot flow bridge gate: the module build, the no-`sorry` scan, the fixture
# elaboration, the kernel axiom census, the source digest, the page, and the
# mutation controls.
#
# usage: run.sh [MODE...]
#
#   --axioms    build Sealean.Newuidmap.Bridge.Pilot, scan it for `sorry`, and
#               require exactly one axiom report per census declaration, in the
#               repository's allowed set, and the page's table to match
#   --fixtures  elaborate the `#guard` fixture rows
#   --digest    check source-digest.tsv over the module, Check.lean, Fixtures.lean
#               and this script
#   --docs      check the item page against required-docs.txt and its counts
#   --negative  the four mutation controls, each with a positive control
#   --all       every mode above
#   --help      print this text
#
# With no mode, every mode runs. Each check runs only under its own mode flag;
# no row is unconditional.
#
# Exit 0 when every selected row passed, 1 when one failed, 2 on a usage error.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd) || exit 2
cd "$root"

dir=tests/newuidmap/bridge/pilot
module=Sealean/Newuidmap/Bridge/Pilot.lean
check=$dir/Check.lean
fixtures=$dir/Fixtures.lean
digest=$dir/source-digest.tsv
docs_required=$dir/required-docs.txt
page=${PILOT_PAGE:-docs/planning/newuidmap-semantics-pilot.md}

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
elif [ -z "${LAKE:-}" ] && [ -x "${HOME}/lean-bin/lake" ]; then
  LAKE="${HOME}/lean-bin/lake"
else
  LAKE=${LAKE:-lake}
fi

census=(
  flow_getMapRanges
  flow_verify_of_decision
  flow_delivered
  flow_auth_reject
  flow_parse_reject
  flow_row_alloc_reject
  flow_buffer_alloc_failure
  flow_write_failure
  shippedProgram_no_flow
  flow_externs_unrouted
  haveSubUids_frame_shortfall
  flow_delivered_emptyRequest
  flow_auth_reject_gapped
  flow_buffer_alloc_failure_occupiedHeap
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

# The census's names must be the module's, one declaration each.
census_status() {
  local r=$1 m=$2 name count
  [ -f "$r/$m" ] || return 1
  for name in "${census[@]}"; do
    count=$(grep -cE "^theorem ${name}([[:space:]]|$)" "$r/$m" || true)
    [ "$count" = 1 ] || return 1
  done
}

# Axiom reports: one per census name, allowed set only, no sorryAx.
axioms_status() {
  local check_file=$1 out name count part ax axline names_part bad=0 flat
  local -a parts
  if ! out=$("$LAKE" env lean "$check_file" 2>&1); then
    fail "axioms env: $check_file failed to elaborate"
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
  # A long declaration name wraps the axiom list across lines, so the reports
  # are flattened before the lists are read.
  flat=$(printf '%s' "$out" | tr '\n' ' ')
  while IFS= read -r axline; do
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
  done < <(printf '%s' "$flat" | grep -oE 'depends on axioms: \[[^]]*\]' || true)
  if grep -q "sorryAx" <<<"$out"; then
    fail "axioms: sorryAx present"
    bad=1
  fi
  [ "$bad" -eq 0 ]
}

# The page's per-declaration table must be the report this run parsed.
docs_axioms_status() {
  local page_file=$1 reports=$2 name report cell page_set rline flat
  local docs_ok=1
  [ -s "$page_file" ] || { fail "docs-axioms: page missing"; return 1; }
  flat=$(printf '%s' "$reports" | tr '\n' ' ')
  for name in "${census[@]}"; do
    rline=$(printf '%s' "$flat" | grep -oE \
      "'Sealean\\.Newuidmap\\.Bridge\\.${name}' (depends on axioms: \\[[^]]*\\]|does not depend on any axioms)" \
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
        | tr ',' '\n' | tr -d ' \t' | sed '/^$/d' | sort | tr '\n' ' ')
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
        | tr -d ' \t' | sed '/^$/d' | sort | tr '\n' ' ')
    fi
    if [ "$page_set" != "$report" ]; then
      fail "docs-axioms: ${name} page='${cell}' report='${report}'"
      docs_ok=0
    fi
  done
  [ "$docs_ok" -eq 1 ]
}

check_axioms() {
  local out bad=0
  if ! "$LAKE" build Sealean.Newuidmap.Bridge.Pilot > "$scratch/build.log" 2>&1; then
    fail "axioms-build: Sealean.Newuidmap.Bridge.Pilot did not build"
    tail -30 "$scratch/build.log" >&2
    return 1
  fi
  pass "axioms-build $(basename "$module")"
  if grep -nE '\bsorry\b' "$module" > "$scratch/sorry.log" 2>/dev/null; then
    fail "no-sorry: $(tr '\n' ';' < "$scratch/sorry.log")"
    return 1
  fi
  pass no-sorry
  if ! census_status "$root" "$module"; then
    fail "census: the module does not declare exactly the census names"
    bad=1
  else
    pass "census (${#census[@]} declarations)"
  fi
  if out=$("$LAKE" env lean "$check" 2>&1); then
    if axioms_status "$check" <<<"$out"; then
      pass "axioms (${#census[@]} reports)"
    else
      bad=1
    fi
    if docs_axioms_status "$page" "$out"; then
      pass docs-axioms
    else
      bad=1
    fi
  else
    fail "axioms env: Check.lean failed to elaborate"
    printf '%s\n' "$out" | tail -30 >&2
    bad=1
  fi
  [ "$bad" -eq 0 ]
}

fixtures_status() {
  local fixture_file=$1
  "$LAKE" env lean "$fixture_file" > "$scratch/fixtures.log" 2>&1
}

fixtures_count() {
  grep -cE '^[[:space:]]*#guard' "$1" || true
}

check_fixtures() {
  local actual
  if ! fixtures_status "$fixtures"; then
    fail "fixtures: Fixtures.lean failed to elaborate"
    tail -30 "$scratch/fixtures.log" >&2
    return 1
  fi
  actual=$(fixtures_count "$fixtures")
  if [ "$actual" = 13 ]; then
    pass "fixtures (13 guard rows)"
  else
    fail "fixtures: expected 13 #guard rows, found $actual"
    return 1
  fi
}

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

# The page's required tokens and its declared counts.
docs_status() {
  local page_file=$1 fixture_file=$2 token ge ga gape gapea ce
  [ -s "$page_file" ] || return 1
  while IFS= read -r token; do
    [ -n "$token" ] || continue
    grep -Fq -- "$token" "$page_file" || return 1
  done < "$docs_required"
  ce=$(grep -oE 'census rows: [0-9]+' "$page_file" | awk '{print $3}' || true)
  [ "$(printf '%s\n' "$ce" | grep -c . || true)" -eq 1 ] || return 1
  [ "$ce" = "${#census[@]}" ] || return 1
  ge=$(grep -oE 'guard rows: [0-9]+' "$page_file" | awk '{print $3}' || true)
  [ "$(printf '%s\n' "$ge" | grep -c . || true)" -eq 1 ] || return 1
  ga=$(fixtures_count "$fixture_file")
  [ "$ge" = "$ga" ] || return 1
  gape=$(grep -oE 'obstruction rows: [0-9]+' "$page_file" | awk '{print $3}' || true)
  [ "$(printf '%s\n' "$gape" | grep -c . || true)" -eq 1 ] || return 1
  gapea=$(grep -cE '^\| O[1-9] \|' "$page_file" || true)
  [ "$gape" = "$gapea" ] || return 1
}

check_docs() {
  local token ok=1
  if [ ! -s "$page" ]; then
    fail "docs-page: $page is missing or empty"
    return 1
  fi
  while IFS= read -r token; do
    [ -n "$token" ] || continue
    if grep -Fq -- "$token" "$page"; then
      pass "docs $token"
    else
      fail "docs: missing '$token'"
      ok=0
    fi
  done < "$docs_required"
  if docs_status "$page" "$fixtures"; then
    pass docs-counts
  else
    fail "docs: declared counts differ from the page or the fixtures"
    ok=0
  fi
  [ "$ok" -eq 1 ]
}

check_negative() {
  local neg=$scratch/negative mut stub stub_out stub_status stub_missing
  # The controls elaborate Check.lean and copies, so the module must be built
  # for a standalone `--negative` invocation.
  "$LAKE" build Sealean.Newuidmap.Bridge.Pilot > "$scratch/negative-build.log" 2>&1 || {
    fail "negative-build: Sealean.Newuidmap.Bridge.Pilot did not build"
    tail -20 "$scratch/negative-build.log" >&2
    return 1
  }

  # (1) a census name mutated in a copied Check.lean must fail the census, and
  # the unmutated copy is the positive control.
  mut=$neg/check
  mkdir -p "$mut"
  cp "$check" "$mut/Check.lean"
  if ! ( axioms_status "$mut/Check.lean" ) > "$scratch/neg-check-clean.log" 2>&1; then
    fail "negative-check: the unmutated copy did not pass the census"
  else
    sed -i '0,/#print axioms flow_delivered$/s//#print axioms flow_parse_reject/' "$mut/Check.lean"
    if ( axioms_status "$mut/Check.lean" ) > "$scratch/neg-check.log" 2>&1; then
      fail "negative-check: a duplicated census name was accepted"
    else
      echo "REJECT negative-check"
      pass negative-check
    fi
  fi

  # (2) a page missing one required token is rejected; a page carrying every
  # token is the positive control.
  mut=$neg/page
  mkdir -p "$mut"
  cp "$page" "$mut/page.md"
  sed -i 's/cPilotFlow/flow-observable/g' "$mut/page.md"
  if docs_status "$mut/page.md" "$fixtures"; then
    fail "negative-docs: the mutated page was accepted"
  else
    echo "REJECT negative-docs"
    pass negative-docs
  fi
  if docs_status "$page" "$fixtures"; then
    pass negative-docs-control
  else
    fail "negative-docs-control: the unmutated page was rejected"
  fi

  # (3) a falsified fixture guard is rejected by elaboration; the unmutated
  # copy is the positive control for the same out-of-tree elaboration path.
  mut=$neg/fixtures
  mkdir -p "$mut"
  cp "$fixtures" "$mut/Fixtures.lean"
  if fixtures_status "$mut/Fixtures.lean"; then
    sed -i '0,/#guard decide (Mem.nextFresh Mem.empty = true)/s//#guard decide (Mem.nextFresh Mem.empty = false)/' \
      "$mut/Fixtures.lean"
    if fixtures_status "$mut/Fixtures.lean"; then
      fail "negative-fixtures: the falsified guard was accepted"
    else
      echo "REJECT negative-fixtures"
      pass negative-fixtures
    fi
  else
    fail "negative-fixtures: the unmutated copy did not elaborate"
  fi

  # (4) a stub `lake` whose `env lean` fails must fail --axioms; the real
  # Check.lean is the positive control for the same census.
  if "$LAKE" env lean "$check" > "$scratch/neg-axioms-control.log" 2>&1; then
    pass negative-axioms-control
  else
    fail "negative-axioms-control: the real Check.lean did not elaborate"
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
  grep -Fq "FAIL axioms env" <<<"$stub_out" || stub_missing+=" FAIL-axioms-env"
  grep -Fq "PASS axioms-build" <<<"$stub_out" || stub_missing+=" PASS-build"
  if [ "$stub_status" -eq 1 ] && [ -z "$stub_missing" ]; then
    echo "REJECT negative-axioms"
    pass negative-axioms
  else
    fail "negative-axioms: the stub lake did not fail the census as required (exit $stub_status, missing:${stub_missing:-none})"
  fi
}

# --- the selected modes -----------------------------------------------------

status=0
for m in axioms fixtures digest docs negative; do
  case "$m" in
    axioms) on=$want_axioms; fn=check_axioms ;;
    fixtures) on=$want_fixtures; fn=check_fixtures ;;
    digest) on=$want_digest; fn=check_digest ;;
    docs) on=$want_docs; fn=check_docs ;;
    negative) on=$want_negative; fn=check_negative ;;
  esac
  [ "$on" -eq 1 ] || continue
  before=$failed
  "$fn" || true
  if [ "$failed" -eq "$before" ]; then
    echo "PASS mode $m"
  else
    echo "FAIL mode $m"
    status=1
  fi
done
exit "$status"
