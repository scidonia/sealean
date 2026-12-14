#!/usr/bin/env bash
# The environment bridge gate: the module build, the no-`sorry` scan, the
# fixture elaboration, the kernel axiom census, the source digest, the five
# census rows, the page and the negative controls.
#
# usage: run.sh [--census] [--docs] [--negative] [--only name[,name...]]
#
# The build, no-`sorry` scan, fixture guards, axiom census, digest and the five
# census rows run on every invocation.
#
# Modes (each adds its rows and one `PASS mode <name>` summary row):
#   --census    accepted for compatibility; selects the `PASS mode census`
#               summary row and changes no other row
#   --docs      the page's required tokens and declared counts
#   --negative  the seven mutation controls, each outside the repository, plus
#               a stub `lake` that fails the axiom census
#   --only      require an axiom report only for the named declarations
#               (Check.lean is elaborated in full either way)
#
# Exit 0 when every row passed, 1 when one failed, 2 on a usage error.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd) || exit 2
cd "$root"

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
else
  LAKE=${LAKE:-lake}
fi

dir=tests/newuidmap/bridge/environment
module=Sealean/Newuidmap/Bridge/Environment.lean
page=docs/planning/newuidmap-semantics-environment.md
digest=$dir/source-digest.tsv
docs_required=$dir/required-docs.txt
fixtures=$dir/Fixtures.lean

theorems=(
  envRows_eq
  envObs_eq
  executor_env_bridge
  envObs_numeric_two_sided
  envObs_no_uniform_correspondence
  shippedProgram_no_env
  extern_layer_env
  closure_env_units
  stableSnapshot_coherent
  stableSnapshot_lookupSound
  stableSnapshot_lookupCovers
  stableSnapshot_scan_sound
  stableSnapshot_scan_complete
  stableSnapshot_haveRange_sound
  stableSnapshot_haveRange_complete
  stableSnapshot_cHaveRange_covers
)

census_names=(
  census-module
  census-no-committed-unit
  census-value-only
  census-source-frontend
  census-gap-table
)

usage() {
  cat <<'EOF'
usage: run.sh [--census] [--docs] [--negative] [--only name[,name...]]
  --census    accepted for compatibility; selects the PASS mode census row
  --docs      check the page's tokens and declared counts
  --negative  run the seven mutation controls
  --only      require an axiom report only for the named declarations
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
    --census) add_mode census; shift ;;
    --docs) docs=1; add_mode docs; shift ;;
    --negative) negative=1; add_mode negative; shift ;;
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
  modes=(census)
fi

requested=("${theorems[@]}")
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

# --- the census rows --------------------------------------------------------

# The module declares exactly the sixteen public theorems, one `^theorem <name>`
# each and no seventeenth.
census_module_check() {
  local r=$1 m=$2 total name count
  [ -f "$r/$m" ] || return 1
  total=$(grep -cE '^theorem ' "$r/$m" || true)
  [ "$total" = 16 ] || return 1
  for name in "${theorems[@]}"; do
    count=$(grep -cE "^theorem ${name} " "$r/$m" || true)
    [ "$count" = 1 ] || return 1
  done
}

# No committed typed unit for the environment, with the shared witness unit as
# the affirmative control for the same detector. The detector reads only the
# `unit` field of a `TypedUnit` definition; a `TGlobal`'s unit label in a pinned
# witness context is not a typed unit.
census_no_committed_unit() {
  local r=$1 hits
  hits=$(grep -rEl ': TypedUnit' "$r/Sealean" 2>/dev/null | while IFS= read -r f; do
    awk '
      function envunit(s) {
        return s ~ /unit := "(subordinateio|xgetpwnam|xgetpwuid|commonio)"/
      }
      {
        if (!inunit) {
          if ($0 ~ /^[[:space:]]*(private[[:space:]]+|protected[[:space:]]+|noncomputable[[:space:]]+)*(def|abbrev)[[:space:]].*:[[:space:]]*TypedUnit/) {
            if (envunit($0)) { print FILENAME; exit }
            if ($0 !~ /unit := "/) { inunit = 1 }
          }
        } else {
          if (envunit($0)) { print FILENAME; exit }
          if ($0 ~ /unit := "/) { inunit = 0 }
          else if ($0 ~ /^[[:space:]]*(def|theorem|private|protected|abbrev|structure|inductive|section|namespace|end)[[:space:]]/) { inunit = 0 }
        }
      }' "$f"
  done)
  [ -z "$hits" ] || return 1
  grep -rEq 'unit := "seven"' "$r/Sealean"
}

# The refinement predicate equates the returned value only, and the file does
# speak about memory (the control).
census_value_only() {
  local f=$1/Sealean/C/Source/Admission/Refinement.lean count
  [ -f "$f" ] || return 1
  count=$(grep -c 'r\.mem' "$f" || true)
  [ "$count" = 0 ] || return 1
  count=$(grep -c 'r\.v = v' "$f" || true)
  [ "$count" = 1 ] || return 1
  count=$(grep -c 'obj\.mem' "$f" || true)
  [ "$count" -ge 1 ]
}

# The source frontend refuses the environment unit's constructs: the emitted
# program, the construct rows, the refusal names, and the addressable-local
# form the source vocabulary has and the frontend never emits.
census_source_frontend() {
  local r=$1 ok=0 tsv emitted ng ns a
  local p=$r/Sealean/C/Source/Program.lean
  local ir=$r/Sealean/C/Source/Admission/IR.lean
  local tr=$r/Sealean/C/Frontend/Translate.lean
  emitted=$(grep -c '^sourceProgram (' "$p" || true)
  [ "$emitted" = 1 ] || ok=1
  grep -q 'include_str "[^"]*c/json_parser\.c"' "$p" || ok=1
  grep -q 'include_str "[^"]*c/json_parser\.h"' "$p" || ok=1
  tsv=$r/c/newuidmap/admission/constructs.tsv
  [ -f "$tsv" ] || return 1
  ng=$(awk -F'\t' '$1=="generic-selection" && $2=="subordinate_parse"' "$tsv" | wc -l)
  ns=$(awk -F'\t' '$1=="stmt-expr" && $2=="subordinate_parse"' "$tsv" | wc -l)
  [ "$ng" = 2 ] || ok=1
  [ "$ns" = 2 ] || ok=1
  for a in 121 123; do
    awk -F'\t' '$1=="generic-selection" && $2=="subordinate_parse"' "$tsv" \
      | grep -q "lib/subordinateio.c:$a" || ok=1
    awk -F'\t' '$1=="stmt-expr" && $2=="subordinate_parse"' "$tsv" \
      | grep -q "lib/subordinateio.c:$a" || ok=1
  done
  grep -q 'CabsEgeneric' "$tr" || ok=1
  grep -q 'CabsEgcc_statement' "$tr" || ok=1
  grep -q '| generic' "$ir" || ok=1
  grep -q '| stmtExpr' "$ir" || ok=1
  grep -q '| declCell' "$r/Sealean/C/Source/Syntax.lean" || ok=1
  grep -q '| declCell' "$r/Sealean/C/Source/Typing.lean" || ok=1
  if grep -q 'declCell' "$tr"; then ok=1; fi
  [ "$ok" -eq 0 ]
}

# The page carries six ladder rows and declares their count.
census_gap_table() {
  local p=$1 count
  [ -f "$p" ] || return 1
  count=$(grep -cE '^\| [1-6] \|' "$p" || true)
  [ "$count" = 6 ] || return 1
  grep -q 'gap rows: 6' "$p"
}

# --- the axiom census -------------------------------------------------------

check_axioms() {
  local out name count part ax line names_part selected n bad=0
  local -a parts
  if ! out=$("$LAKE" env lean "$dir/Check.lean" 2>&1); then
    echo "FAIL axioms env: Check.lean failed to elaborate"
    printf '%s\n' "$out" | tail -20 >&2
    failed=$((failed + 1))
    return 1
  fi
  for name in "${requested[@]}"; do
    count=$(grep -c "^'Sealean.Newuidmap.Bridge.${name}'" <<<"$out" || true)
    if [ "$count" -ne 1 ]; then
      echo "FAIL axioms ${name}: expected exactly one report, found ${count}"
      bad=1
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
          echo "FAIL axioms: unexpected axiom '$ax' in: $line"
          bad=1
          ;;
      esac
    done
  done < <(grep "depends on axioms:" <<<"$out" || true)
  if grep -q "sorryAx" <<<"$out"; then
    echo "FAIL axioms: sorryAx present"
    bad=1
  fi
  if [ "$bad" -eq 0 ]; then
    pass "axioms env (${#requested[@]} reports)"
    return 0
  fi
  failed=$((failed + 1))
  return 1
}

# --- the docs rows ----------------------------------------------------------

# Silent: the page's tokens and the three declared counts.
docs_status() {
  local p=$1 fx=$2 token ge ga gape gapea ce
  [ -s "$p" ] || return 1
  while IFS= read -r token; do
    [ -n "$token" ] || continue
    grep -Fq -- "$token" "$p" || return 1
  done < "$docs_required"
  ge=$(grep -oE 'guard rows: [0-9]+' "$p" | awk '{print $3}' || true)
  [ "$(printf '%s\n' "$ge" | grep -c . || true)" -eq 1 ] || return 1
  ga=$(grep -cE '^[[:space:]]*#guard' "$fx" || true)
  [ "$ge" = "$ga" ] || return 1
  gape=$(grep -oE 'gap rows: [0-9]+' "$p" | awk '{print $3}' || true)
  [ "$(printf '%s\n' "$gape" | grep -c . || true)" -eq 1 ] || return 1
  gapea=$(grep -cE '^\| [1-6] \|' "$p" || true)
  [ "$gape" = "$gapea" ] || return 1
  ce=$(grep -oE 'census rows: [0-9]+' "$p" | awk '{print $3}' || true)
  [ "$(printf '%s\n' "$ce" | grep -c . || true)" -eq 1 ] || return 1
  [ "$ce" = "${#census_names[@]}" ]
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
  if ! docs_status "$page" "$fixtures"; then
    fail "docs: declared counts differ from the page or the fixtures"
    ok=0
  fi
  [ "$ok" -eq 1 ]
}

# --- the base rows ----------------------------------------------------------

if "$LAKE" build Sealean.Newuidmap.Bridge.Environment > "$scratch/build.log" 2>&1; then
  pass build Sealean.Newuidmap.Bridge.Environment
else
  fail build Sealean.Newuidmap.Bridge.Environment
  tail -40 "$scratch/build.log" >&2
fi

if "$LAKE" env lean "$fixtures" > "$scratch/fixtures.log" 2>&1; then
  pass fixtures
else
  fail fixtures
  tail -30 "$scratch/fixtures.log" >&2
fi

guards=$(grep -cE '^[[:space:]]*#guard' "$fixtures" || true)
if [ "$guards" = 11 ]; then
  pass "guards (11)"
else
  fail "guards: expected 11 #guard rows, found $guards"
fi

if grep -nE '\bsorry\b' "$module" > "$scratch/sorry.log" 2>/dev/null; then
  echo "FAIL no-sorry: $(tr '\n' ';' < "$scratch/sorry.log")"
  failed=$((failed + 1))
else
  pass no-sorry
fi

check_axioms || true

if [ -f "$digest" ] && sha256sum -c "$digest" > "$scratch/digest.log" 2>&1; then
  pass digest
else
  fail digest
  cat "$scratch/digest.log" 2>/dev/null || true
fi

# --- the census rows (every invocation) -------------------------------------

if census_module_check "$root" "$module"; then
  pass census-module
else
  fail "census-module: the module does not declare exactly the sixteen theorems"
fi
if census_no_committed_unit "$root"; then
  pass census-no-committed-unit
else
  fail "census-no-committed-unit: an environment unit literal or its control is absent"
fi
if census_value_only "$root"; then
  pass census-value-only
else
  fail "census-value-only: the refinement predicate no longer states the value-only observable"
fi
if census_source_frontend "$root"; then
  pass census-source-frontend
else
  fail "census-source-frontend: the emitted program or the construct census differs"
fi
if census_gap_table "$page"; then
  pass census-gap-table
else
  fail "census-gap-table: the page's ladder rows or declared count differ"
fi

# --- the docs mode ----------------------------------------------------------

if [ "$docs" -eq 1 ]; then
  docs_mode || true
fi

# --- the negative controls --------------------------------------------------

if [ "$negative" -eq 1 ]; then
  neg=$scratch/negative
  mkdir -p "$neg"

  # A committed environment unit literal is rejected, and the copied control
  # (`unit := "seven"`) is present.
  mut=$neg/committed-unit
  mkdir -p "$mut/Sealean/C/Source/Admission"
  cp Sealean/C/Source/Admission/Refinement.lean "$mut/Sealean/C/Source/Admission/Refinement.lean"
  printf '\ndef ghostUnit : TypedUnit := { sevenUnit with unit := "subordinateio" }\n' \
    >> "$mut/Sealean/C/Source/Admission/Refinement.lean"
  if census_no_committed_unit "$mut"; then
    fail "negative-committed-unit: the mutated copy was accepted"
  else
    echo "REJECT negative-committed-unit"
    pass negative-committed-unit
  fi

  # A stub `lake` whose `env lean` fails must make the axiom census fail.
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
  if stub_out=$(LAKE=$stub bash "${BASH_SOURCE[0]}" --census 2>&1); then
    stub_status=0
  else
    stub_status=$?
  fi
  stub_missing=""
  grep -Fq "FAIL axioms env" <<<"$stub_out" || stub_missing+=" FAIL-axioms"
  for name in "${census_names[@]}"; do
    grep -Fq "PASS $name" <<<"$stub_out" || stub_missing+=" PASS-$name"
  done
  grep -Fq "PASS guards (11)" <<<"$stub_out" || stub_missing+=" PASS-guards"
  if [ "$stub_status" -eq 1 ] && [ -z "$stub_missing" ]; then
    echo "REJECT negative-axioms"
    pass negative-axioms
  else
    fail "negative-axioms: the stub lake did not fail the census as required (exit $stub_status, missing:${stub_missing:-none})"
  fi

  # A page declaring ten guard rows instead of eleven is rejected.
  mut=$neg/docs
  mkdir -p "$mut"
  cp "$page" "$mut/page.md"
  sed -i 's/guard rows: 11/guard rows: 10/' "$mut/page.md"
  if docs_status "$mut/page.md" "$fixtures"; then
    fail "negative-docs: the mutated page was accepted"
  else
    echo "REJECT negative-docs"
    pass negative-docs
  fi

  # A module missing one of the sixteen theorem names is rejected.
  mut=$neg/module
  mkdir -p "$mut/Sealean/Newuidmap/Bridge"
  cp "$module" "$mut/$module"
  sed -i 's/^theorem envRows_eq /theorem envRows_eq_renamed /' "$mut/$module"
  if census_module_check "$mut" "$module"; then
    fail "negative-module: the mutated module was accepted"
  else
    echo "REJECT negative-module"
    pass negative-module
  fi

  # A page without the environment-observable interface token is rejected.
  mut=$neg/interface
  mkdir -p "$mut"
  cp "$page" "$mut/page.md"
  sed -i '/environment-observable interface/d' "$mut/page.md"
  if docs_status "$mut/page.md" "$fixtures"; then
    fail "negative-interface: the mutated page was accepted"
  else
    echo "REJECT negative-interface"
    pass negative-interface
  fi

  # A falsified fixture guard is rejected by elaboration; the unmutated copy
  # is the affirmative control for the same out-of-tree elaboration path.
  mut=$neg/guard
  mkdir -p "$mut"
  cp "$fixtures" "$mut/Fixtures.lean"
  if "$LAKE" env lean "$mut/Fixtures.lean" > "$scratch/negative-guard-clean.log" 2>&1; then
    sed -i '0,/⟨"alice", 100, 2⟩/s//⟨"alice", 101, 2⟩/' "$mut/Fixtures.lean"
    if "$LAKE" env lean "$mut/Fixtures.lean" > "$scratch/negative-guard.log" 2>&1; then
      fail "negative-guard: the falsified guard was accepted"
    else
      echo "REJECT negative-guard"
      pass negative-guard
    fi
  else
    fail "negative-guard: the unmutated copy did not elaborate"
  fi

  # A construct census missing a `subordinate_parse` row is rejected.
  mut=$neg/frontend
  mkdir -p "$mut/Sealean/C/Source/Admission" "$mut/Sealean/C/Frontend" \
    "$mut/c/newuidmap/admission"
  cp Sealean/C/Source/Program.lean "$mut/Sealean/C/Source/Program.lean"
  cp Sealean/C/Source/Admission/IR.lean "$mut/Sealean/C/Source/Admission/IR.lean"
  cp Sealean/C/Source/Syntax.lean Sealean/C/Source/Typing.lean "$mut/Sealean/C/Source/"
  cp Sealean/C/Frontend/Translate.lean "$mut/Sealean/C/Frontend/Translate.lean"
  awk -F'\t' 'BEGIN{OFS="\t"}
    $1=="generic-selection" && $2=="subordinate_parse" && !done {done=1; next}
    {print}' c/newuidmap/admission/constructs.tsv \
    > "$mut/c/newuidmap/admission/constructs.tsv"
  if census_source_frontend "$mut"; then
    fail "negative-frontend: the mutated construct census was accepted"
  else
    echo "REJECT negative-frontend"
    pass negative-frontend
  fi
fi

# --- summary ----------------------------------------------------------------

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
