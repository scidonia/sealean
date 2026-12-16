#!/usr/bin/env bash
# The allocation and backend-agreement bridge gate: the module build, the
# no-`sorry` scan, the fixture guards, the kernel axiom census, the declaration
# census, the source digest, the page and the mutation controls.
#
# usage: run.sh [--docs] [--negative] [--only name[,name...]] [--all] [--help]
#
# The build, no-`sorry` scan, fixture guards, declaration census, axiom census
# and source digest run on every invocation.
#
# Modes (each adds its rows and one `PASS mode <name>` summary row):
#   --docs      the page's required tokens and declared counts
#   --negative  the six mutation controls, each outside the repository
#   --only      require an axiom report only for the named declarations
#               (Check.lean is elaborated in full either way)
#   --all       select both --docs and --negative
#
# Exit 0 when every row passed, 1 when one failed, 2 on a usage error.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd) || exit 2
cd "$root"

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
elif [ -z "${LAKE:-}" ] && [ -x "${HOME}/lean-bin/lake" ]; then
  LAKE="${HOME}/lean-bin/lake"
else
  LAKE=${LAKE:-lake}
fi

dir=tests/newuidmap/bridge/backend
module=Sealean/Newuidmap/Bridge/Authorization.lean
envmodule=Sealean/Newuidmap/Bridge/Environment.lean
page=docs/planning/newuidmap-semantics-backend.md
digest=$dir/source-digest.tsv
docs_required=$dir/required-docs.txt
check=$dir/Check.lean
fixtures=$dir/Fixtures.lean

census=(
  HeapValid
  WorldValid
  heapValid_nextFresh
  calloc_validHeap_success
  xmalloc_validHeap_success
  calloc_validWorld_outcomes
  malloc_validWorld_outcomes
  realloc_validWorld_resourceFailure
  haveSubUidsAnswer
  haveSubUidsAnswer_agrees
  stableSnapshotAnswer
  stableVerifier
  stableVerifier_backendAgrees
  stableVerifier_sound
  stableVerifier_accept_authorized
  stableVerifier_kernel_post_covers
  stableVerifier_kernel_post_authorized
)

mutation_controls=6

usage() {
  cat <<'EOF'
usage: run.sh [--docs] [--negative] [--only name[,name...]] [--all] [--help]
  --docs      check the page's tokens and declared counts
  --negative  run the six mutation controls
  --only      require an axiom report only for the named declarations
  --all       select both --docs and --negative
EOF
}

docs=0
negative=0
modes=()
only=""

add_mode() {
  local m
  for m in "${modes[@]:-}"; do
    [ "$m" = "$1" ] && return 0
  done
  modes+=("$1")
}

while [ $# -gt 0 ]; do
  case "$1" in
    --docs) docs=1; add_mode docs; shift ;;
    --negative) negative=1; add_mode negative; shift ;;
    --all)
      docs=1; negative=1; add_mode docs; add_mode negative; shift ;;
    --only)
      if [ $# -lt 2 ] || [ -z "$2" ]; then
        echo "run.sh: --only needs a comma-separated name list" >&2
        exit 2
      fi
      only=$2
      shift 2
      ;;
    --only=*)
      only=${1#--only=}
      if [ -z "$only" ]; then
        echo "run.sh: --only needs a comma-separated name list" >&2
        exit 2
      fi
      shift
      ;;
    -h|--help) usage; exit 0 ;;
    *) echo "run.sh: unknown argument: $1" >&2; usage >&2; exit 2 ;;
  esac
done

if [ "${#modes[@]}" -eq 0 ]; then
  modes=(base)
fi

requested=("${census[@]}")
if [ -n "$only" ]; then
  requested=()
  IFS=',' read -ra asked <<<"$only"
  for name in "${asked[@]}"; do
    name=${name#Sealean.Newuidmap.Bridge.}
    name=${name//[[:space:]]/}
    if [ -z "$name" ]; then
      echo "run.sh: empty name in --only list" >&2
      exit 2
    fi
    requested+=("$name")
  done
  if [ "${#requested[@]}" -eq 0 ]; then
    echo "run.sh: --only list is empty" >&2
    exit 2
  fi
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

# --- the base rows ----------------------------------------------------------

# The module declares each census declaration exactly once.
census_module_status() {
  local r=$1 m=$2 name count
  [ -f "$r/$m" ] || return 1
  for name in "${census[@]}"; do
    count=$(grep -cE "^(theorem|def) ${name}([[:space:]]|$|<|:|\\()" "$r/$m" || true)
    [ "$count" = 1 ] || return 1
  done
}

# The axiom report file has exactly one report per requested name, allowed
# axioms only and no sorryAx.
census_report_status() {
  local log=$1 name count line flat axline names_part part ax bad=0
  local -a parts
  [ -f "$log" ] || return 1
  for name in "${requested[@]}"; do
    count=$(grep -c "^'Sealean.Newuidmap.Bridge.${name}'" "$log" || true)
    if [ "$count" -ne 1 ]; then
      echo "FAIL axioms ${name}: expected exactly one report, found ${count}"
      bad=1
    fi
  done
  flat=$(tr '\n' ' ' < "$log")
  while IFS= read -r axline; do
    names_part=${axline#*\[}
    names_part=${names_part%\]*}
    IFS=',' read -ra parts <<<"$names_part"
    for part in "${parts[@]}"; do
      ax=$(printf '%s' "$part" | tr -d '[:space:]')
      case "$ax" in
        ""|propext|Classical.choice|Quot.sound) ;;
        *)
          echo "FAIL axioms: unexpected axiom '$ax' in: $axline"
          bad=1
          ;;
      esac
    done
  done < <(printf '%s' "$flat" | grep -oE 'depends on axioms: \[[^]]*\]' || true)
  if grep -q "sorryAx" "$log"; then
    echo "FAIL axioms: sorryAx present"
    bad=1
  fi
  [ "$bad" -eq 0 ]
}

digest_status() {
  local d=$1
  [ -f "$d" ] || return 1
  sha256sum -c "$d" > "$scratch/digest.log" 2>&1
}

if "$LAKE" build Sealean.Newuidmap.Bridge.Authorization > "$scratch/build.log" 2>&1; then
  pass build Sealean.Newuidmap.Bridge.Authorization
else
  fail build Sealean.Newuidmap.Bridge.Authorization
  tail -40 "$scratch/build.log" >&2
fi

if [ -f "$root/$module" ] && [ -f "$root/$envmodule" ]; then
  if grep -nE '\bsorry\b' "$module" "$envmodule" > "$scratch/sorry.log" 2>/dev/null; then
    fail "no-sorry: $(tr '\n' ';' < "$scratch/sorry.log")"
  else
    pass no-sorry
  fi
else
  fail no-sorry
fi

if "$LAKE" env lean "$fixtures" > "$scratch/fixtures.log" 2>&1; then
  pass fixtures
else
  fail fixtures
  tail -30 "$scratch/fixtures.log" >&2
fi

guards=$(grep -cE '^[[:space:]]*#guard' "$fixtures" || true)
if [ "$guards" = 8 ]; then
  pass "guards (8)"
else
  fail "guards: expected 8 #guard rows, found $guards"
fi

if census_module_status "$root" "$module"; then
  pass "census (${#census[@]} declarations)"
else
  fail "census: the module does not declare the ${#census[@]} census declarations once each"
fi

axioms_out=$scratch/axioms.out
if "$LAKE" env lean "$check" > "$axioms_out" 2>&1; then
  if census_report_status "$axioms_out"; then
    pass "axioms backend (${#requested[@]} reports)"
  else
    fail "axioms backend: report census failed"
  fi
else
  fail "axioms env: Check.lean failed to elaborate"
  tail -30 "$axioms_out" >&2
fi

if digest_status "$digest"; then
  pass digest
else
  fail digest
  cat "$scratch/digest.log" 2>/dev/null || true
fi

# --- the docs rows ----------------------------------------------------------

docs_status() {
  local p=$1 fx=$2 token ce ge ga mc
  [ -s "$p" ] || return 1
  while IFS= read -r token; do
    [ -n "$token" ] || continue
    grep -Fq -- "$token" "$p" || return 1
  done < "$docs_required"
  ce=$(grep -oE 'census rows: [0-9]+' "$p" | awk '{print $3}' || true)
  [ "$(printf '%s\n' "$ce" | grep -c . || true)" -eq 1 ] || return 1
  [ "$ce" = "${#census[@]}" ] || return 1
  ge=$(grep -oE 'guard rows: [0-9]+' "$p" | awk '{print $3}' || true)
  [ "$(printf '%s\n' "$ge" | grep -c . || true)" -eq 1 ] || return 1
  ga=$(grep -cE '^[[:space:]]*#guard' "$fx" || true)
  [ "$ge" = "$ga" ] || return 1
  mc=$(grep -oE 'mutation controls: [0-9]+' "$p" | awk '{print $3}' || true)
  [ "$(printf '%s\n' "$mc" | grep -c . || true)" -eq 1 ] || return 1
  [ "$mc" = "$mutation_controls" ]
}

docs_axioms_status() {
  local page_file=$1 report_file=$2 name report cell page_set rline flat docs_ok=1
  [ -s "$page_file" ] || return 1
  flat=$(tr '\n' ' ' < "$report_file")
  for name in "${census[@]}"; do
    rline=$(printf '%s' "$flat" | grep -oE \
      "'Sealean\\.Newuidmap\\.Bridge\\.${name}' (depends on axioms: \\[[^]]*\\]|does not depend on any axioms)" \
      | head -1 || true)
    if [ -z "$rline" ]; then
      echo "FAIL docs-axioms: ${name} has no single report"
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
      echo "FAIL docs-axioms: ${name} page=absent report='${report}'"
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
      echo "FAIL docs-axioms: ${name} page='${cell}' report='${report}'"
      docs_ok=0
    fi
  done
  [ "$docs_ok" -eq 1 ]
}

docs_mode() {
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
  if [ -s "$axioms_out" ] && docs_axioms_status "$page" "$axioms_out"; then
    pass docs-axioms
  else
    fail "docs-axioms: the page's axiom table differs from the reports"
    ok=0
  fi
  [ "$ok" -eq 1 ]
}

# --- the negative controls --------------------------------------------------

negative_mode() {
  local ok=1 neg=$scratch/negative
  mkdir -p "$neg"

  # (1) A renamed census declaration in a copied module is rejected; the real
  # module is the positive control.
  if census_module_status "$root" "$module"; then
    pass negative-declaration-control
  else
    fail "negative-declaration-control: the real module failed the census"
    ok=0
  fi
  local mut=$neg/declaration
  mkdir -p "$mut/Sealean/Newuidmap/Bridge"
  cp "$module" "$mut/$module"
  sed -i 's/^theorem heapValid_nextFresh /theorem heapValid_nextFresh_renamed /' "$mut/$module"
  if census_module_status "$mut" "$module"; then
    fail "negative-declaration: the renamed declaration was accepted"
    ok=0
  else
    echo "REJECT negative-declaration"
    pass negative-declaration
  fi

  # (2) Axiom census mutations: the real Check.lean is the positive control; a
  # copied Check.lean with a duplicated `#print axioms` name is rejected, and a
  # stub `lake` whose `env lean` fails fails the axiom row.
  local axioms_ok=1
  if "$LAKE" env lean "$check" > "$scratch/neg-check-control.log" 2>&1 &&
      census_report_status "$scratch/neg-check-control.log"; then
    pass negative-axioms-control
  else
    fail "negative-axioms-control: the real Check.lean failed the census"
    ok=0
  fi
  local dup=$neg/Check-dup.lean
  cp "$check" "$dup"
  printf '\n#print axioms Sealean.Newuidmap.Bridge.stableVerifier_sound\n' >> "$dup"
  if "$LAKE" env lean "$dup" > "$scratch/neg-check-dup.log" 2>&1; then
    if census_report_status "$scratch/neg-check-dup.log" > "$scratch/neg-check-dup-census.log" 2>&1; then
      fail "negative-axioms: the duplicated report name was accepted"
      ok=0
      axioms_ok=0
    fi
  else
    fail "negative-axioms: the mutated Check.lean failed to elaborate"
    ok=0
    axioms_ok=0
  fi
  local stub=$scratch/lake-stub
  cat > "$stub" <<'STUB'
#!/usr/bin/env bash
if [ "$1" = env ]; then
  echo "stub lake: forced Check.lean elaboration failure" >&2
  exit 1
fi
exit 0
STUB
  chmod +x "$stub"
  if stub_out=$(LAKE=$stub bash "${BASH_SOURCE[0]}" 2>&1); then
    stub_status=0
  else
    stub_status=$?
  fi
  if [ "$stub_status" -eq 1 ] && grep -Fq "FAIL axioms env" <<<"$stub_out"; then
    if [ "$axioms_ok" -eq 1 ]; then
      echo "REJECT negative-axioms"
      pass negative-axioms
    fi
  else
    fail "negative-axioms: the stub lake did not fail the census as required (exit $stub_status)"
    ok=0
  fi

  # (3) A falsified fixture guard is rejected by elaboration; the unmutated
  # copy is the positive control for the same out-of-tree elaboration path.
  mut=$neg/fixtures
  mkdir -p "$mut"
  cp "$fixtures" "$mut/Fixtures.lean"
  if "$LAKE" env lean "$mut/Fixtures.lean" > "$scratch/neg-fixtures-control.log" 2>&1; then
    sed -i '0,/#guard decide (Mem.nextFresh Mem.empty = true)/s//#guard decide (Mem.nextFresh Mem.empty = false)/' \
      "$mut/Fixtures.lean"
    if "$LAKE" env lean "$mut/Fixtures.lean" > "$scratch/neg-fixtures.log" 2>&1; then
      fail "negative-fixtures: the falsified guard was accepted"
      ok=0
    else
      echo "REJECT negative-fixtures"
      pass negative-fixtures
    fi
  else
    fail "negative-fixtures: the unmutated copy did not elaborate"
    ok=0
  fi

  # (4) A page declaring sixteen census rows instead of seventeen is rejected;
  # the real page is the positive control.
  if docs_status "$page" "$fixtures"; then
    pass negative-docs-count-control
  else
    fail "negative-docs-count-control: the real page was rejected"
    ok=0
  fi
  mut=$neg/page-count
  mkdir -p "$mut"
  cp "$page" "$mut/page.md"
  sed -i 's/census rows: 17/census rows: 16/' "$mut/page.md"
  if docs_status "$mut/page.md" "$fixtures"; then
    fail "negative-docs-count: the mutated page was accepted"
    ok=0
  else
    echo "REJECT negative-docs-count"
    pass negative-docs-count
  fi

  # (5) A page missing a required token is rejected; the real page is the
  # positive control.
  if docs_status "$page" "$fixtures"; then
    pass negative-docs-token-control
  else
    fail "negative-docs-token-control: the real page was rejected"
    ok=0
  fi
  mut=$neg/page-token
  mkdir -p "$mut"
  cp "$page" "$mut/page.md"
  sed -i '/BackendAgrees/d' "$mut/page.md"
  if docs_status "$mut/page.md" "$fixtures"; then
    fail "negative-docs-token: the page without the required token was accepted"
    ok=0
  else
    echo "REJECT negative-docs-token"
    pass negative-docs-token
  fi

  # (6) A mutated source digest is rejected; the real digest is the positive
  # control.
  if digest_status "$digest"; then
    pass negative-digest-control
  else
    fail "negative-digest-control: the real digest was rejected"
    ok=0
  fi
  mut=$neg/source-digest.tsv
  cp "$digest" "$mut"
  sed -i '1s/^./0/' "$mut"
  if digest_status "$mut"; then
    fail "negative-digest: the mutated digest was accepted"
    ok=0
  else
    echo "REJECT negative-digest"
    pass negative-digest
  fi

  [ "$ok" -eq 1 ]
}

# --- the selected modes -----------------------------------------------------

if [ "$docs" -eq 1 ]; then
  docs_mode || true
fi
if [ "$negative" -eq 1 ]; then
  negative_mode || true
fi

status=0
for m in "${modes[@]}"; do
  if [ "$failed" -eq 0 ]; then
    echo "PASS mode $m"
  else
    echo "FAIL mode $m"
    status=1
  fi
done
exit "$status"
