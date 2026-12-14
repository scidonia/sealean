#!/usr/bin/env bash
# Checks the pinned typed-unit artifact and its kernel facts.
#
# usage: run.sh MODE... [INPUT...]
# modes: --axioms --nosorry --pin --regenerate --docs --negative --witness-axioms --witness --witness-negative --help
# inputs: --dumps DIR --nss DIR --source-checkout DIR --source-root PATH
#         --build-root PATH
# --pin uses the recorded worker input paths by default. --regenerate requires
# all five input arguments and performs the full manifest check before compare.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd) || exit 2
cd "$root"

dir=tests/newuidmap/bridge/pinned
module=Sealean/C/Source/Admission/Pinned.lean
check=$dir/Check.lean
regenerate=$dir/Regenerate.lean
manifest=$dir/pin.tsv
required_docs=$dir/required-docs.txt
artifact=$dir/closure.typed.txt
page=docs/planning/newuidmap-semantics-pinned.md

expected_source_root=/home/sa_109093299163291667573/shadow-bootstrap
expected_build_root=/home/sa_109093299163291667573/build-shadow-r0
expected_source_commit=038dee1daf6f100f1c5f290d70c0f2aff79c6b37
expected_config_digest=c777337edf57a995bc636b034c7d33ae3204749c4aa2fb8cc43bd8dc9103600c

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
else
  LAKE=${LAKE:-lake}
fi

dumps=/tmp/dumps
nss=/tmp/nss
source_checkout=/tmp/shadow-src
source_root=$expected_source_root
build_root=$expected_build_root
explicit_dumps=0 explicit_nss=0 explicit_checkout=0 explicit_source_root=0 explicit_build_root=0
want_axioms=0 want_nosorry=0 want_pin=0 want_regenerate=0 want_docs=0 want_negative=0
want_witness_axioms=0 want_witness=0 want_witness_negative=0
selected=0

usage() {
  cat <<'USAGE'
usage: run.sh MODE... [INPUT...]
  modes: --axioms --nosorry --pin --regenerate --docs --negative --witness-axioms --witness --witness-negative --help
  inputs: --dumps DIR --nss DIR --source-checkout DIR --source-root PATH --build-root PATH
  --pin defaults to /tmp/dumps, /tmp/nss and /tmp/shadow-src.
  --regenerate requires all five input arguments and runs a manifest-checked byte comparison.
USAGE
}

while [ $# -gt 0 ]; do
  case "$1" in
    --axioms) want_axioms=1; selected=1; shift ;;
    --nosorry) want_nosorry=1; selected=1; shift ;;
    --pin) want_pin=1; selected=1; shift ;;
    --regenerate) want_regenerate=1; selected=1; shift ;;
    --docs) want_docs=1; selected=1; shift ;;
    --negative) want_negative=1; selected=1; shift ;;
    --witness-axioms) want_witness_axioms=1; selected=1; shift ;;
    --witness) want_witness=1; selected=1; shift ;;
    --witness-negative) want_witness_negative=1; selected=1; shift ;;
    --dumps)
      [ $# -ge 2 ] || { echo "run.sh: --dumps needs a directory" >&2; exit 2; }
      dumps=$2; explicit_dumps=1; shift 2 ;;
    --nss)
      [ $# -ge 2 ] || { echo "run.sh: --nss needs a directory" >&2; exit 2; }
      nss=$2; explicit_nss=1; shift 2 ;;
    --source-checkout)
      [ $# -ge 2 ] || { echo "run.sh: --source-checkout needs a directory" >&2; exit 2; }
      source_checkout=$2; explicit_checkout=1; shift 2 ;;
    --source-root)
      [ $# -ge 2 ] || { echo "run.sh: --source-root needs a path prefix" >&2; exit 2; }
      source_root=$2; explicit_source_root=1; shift 2 ;;
    --build-root)
      [ $# -ge 2 ] || { echo "run.sh: --build-root needs a path prefix" >&2; exit 2; }
      build_root=$2; explicit_build_root=1; shift 2 ;;
    --help|-h) usage; exit 0 ;;
    *) echo "run.sh: unknown argument: $1" >&2; usage >&2; exit 2 ;;
  esac
done
[ "$selected" -eq 1 ] || { usage >&2; exit 2; }
if { [ "$explicit_dumps" -eq 1 ] || [ "$explicit_nss" -eq 1 ] ||
     [ "$explicit_checkout" -eq 1 ] || [ "$explicit_source_root" -eq 1 ] ||
     [ "$explicit_build_root" -eq 1 ]; } &&
   [ "$want_pin$want_regenerate$want_negative$want_witness_axioms$want_witness$want_witness_negative" = "000000" ]; then
  echo "run.sh: input arguments are unused without --pin, --regenerate or --negative" >&2
  exit 2
fi
if [ "$want_regenerate" -eq 1 ] &&
   { [ "$explicit_dumps" -ne 1 ] || [ "$explicit_nss" -ne 1 ] ||
     [ "$explicit_checkout" -ne 1 ] || [ "$explicit_source_root" -ne 1 ] ||
     [ "$explicit_build_root" -ne 1 ]; }; then
  echo "run.sh: --regenerate requires --dumps, --nss, --source-checkout, --source-root and --build-root" >&2
  exit 2
fi

scratch=$(mktemp -d) || { echo "run.sh: cannot create scratch directory" >&2; exit 2; }
trap 'rm -rf "$scratch"' EXIT
passed=0
failed=0
pass() { echo "PASS $*"; passed=$((passed + 1)); }
fail() { echo "FAIL $*" >&2; failed=$((failed + 1)); }

sha256_file() {
  [ -f "$1" ] || return 1
  sha256sum -- "$1" | awk '{print $1}'
}

# Validate the complete manifest inventory and every byte binding. This uses
# the source checkout only for git identity; AST path filters are separate rows.
check_pin() {
  local manifest_file=${1:-$manifest} line kind key value extra id actual profile_config head
  local -A values=() seen_paths=()
  local -a units=(newuidmap get_pid getdef idmapping fprintf myname pwmem shadowlog seprintf stprintf subordinateio write_full xgetpwnam xgetpwuid commonio open nss aprintf)
  local -a expected_fixed=(
    $'source\tcommit'
    $'config\tconfig.h'
    $'pin\tc/newuidmap/admission/closure.tsv'
    $'pin\tc/newuidmap/admission/profile.tsv'
    $'shim\ttests/newuidmap/refinement/admission/atomic-shim.h'
    $'shim\ttests/newuidmap/refinement/admission/shim-nss.sh'
    $'root\tsource'
    $'root\tbuild'
    $'artifact\ttests/newuidmap/bridge/pinned/closure.typed.txt'
  )
  local -a dump_keys=()
  [ -s "$manifest_file" ] || { fail "pin: manifest missing or empty: $manifest_file"; return 1; }
  IFS= read -r line < "$manifest_file" || true
  [ "$line" = $'kind\tkey\tvalue' ] || { fail "pin: expected exact three-column header"; return 1; }
  if ! awk -F '\t' 'NR == 1 { if (NF != 3 || $1 != "kind" || $2 != "key" || $3 != "value") exit 1; next } NF != 3 || $1 == "" || $2 == "" || $3 == "" { exit 1 } { k=$1 "\034" $2; if (seen[k]++) exit 1 } END { if (NR < 2) exit 1 }' "$manifest_file"; then
    fail "pin: malformed row or duplicate (kind,key)"
    return 1
  fi
  while IFS=$'\t' read -r kind key value extra || [ -n "${kind:-}" ]; do
    [ "$kind" = kind ] && continue
    [ -z "${extra:-}" ] || { fail "pin: extra field in $kind $key"; return 1; }
    id="$kind|$key"
    values["$id"]=$value
    if [ "$kind" = dump ]; then dump_keys+=("$key"); fi
  done < "$manifest_file"

  for id in "${expected_fixed[@]}"; do
    kind=${id%%$'\t'*}; key=${id#*$'\t'}
    [ -n "${values[$kind|$key]+x}" ] || { fail "pin: missing $kind $key"; return 1; }
  done
  [ "${#dump_keys[@]}" -eq 38 ] || { fail "pin: expected 38 dump rows, got ${#dump_keys[@]}"; return 1; }
  [ "${values[source|commit]}" = "$expected_source_commit" ] || { fail "pin: wrong source commit row"; return 1; }
  [ "${values[config|config.h]}" = "$expected_config_digest" ] || { fail "pin: config fingerprint differs from recorded profile value"; return 1; }
  [ "${values[root|source]}" = "$expected_source_root" ] || { fail "pin: wrong Clang source-root filter"; return 1; }
  [ "${values[root|build]}" = "$expected_build_root" ] || { fail "pin: wrong Clang build-root filter"; return 1; }
  [ "$source_root" = "${values[root|source]}" ] || { fail "pin: supplied --source-root differs from pinned filter"; return 1; }
  [ "$build_root" = "${values[root|build]}" ] || { fail "pin: supplied --build-root differs from pinned filter"; return 1; }
  [ "$nss" = /tmp/nss ] || { fail "pin: shim dump root must be /tmp/nss as recorded"; return 1; }

  head=$(git -C "$source_checkout" rev-parse HEAD 2>"$scratch/git.err") || {
    fail "pin: cannot read source checkout HEAD at $source_checkout: $(cat "$scratch/git.err")"
    return 1
  }
  [ "$head" = "${values[source|commit]}" ] || { fail "pin: source checkout HEAD is $head"; return 1; }
  profile_config=$(awk -F '\t' '$1 == "digest" && $2 == "config.h" { print $3 }' c/newuidmap/admission/profile.tsv)
  [ "$(printf '%s\n' "$profile_config" | grep -c . || true)" -eq 1 ] || { fail "pin: profile must contain one config.h digest row"; return 1; }
  [ "$profile_config" = "${values[config|config.h]}" ] || { fail "pin: profile's config.h fingerprint differs from manifest"; return 1; }

  local -a local_pin_paths=(
    'pin|c/newuidmap/admission/closure.tsv|c/newuidmap/admission/closure.tsv'
    'pin|c/newuidmap/admission/profile.tsv|c/newuidmap/admission/profile.tsv'
    'shim|tests/newuidmap/refinement/admission/atomic-shim.h|tests/newuidmap/refinement/admission/atomic-shim.h'
    'shim|tests/newuidmap/refinement/admission/shim-nss.sh|tests/newuidmap/refinement/admission/shim-nss.sh'
    'artifact|tests/newuidmap/bridge/pinned/closure.typed.txt|tests/newuidmap/bridge/pinned/closure.typed.txt'
  )
  local item path
  for item in "${local_pin_paths[@]}"; do
    IFS='|' read -r kind key path <<< "$item"
    actual=$(sha256_file "$path") || { fail "pin: missing pinned file $path"; return 1; }
    [ "$actual" = "${values[$kind|$key]}" ] || { fail "pin: digest mismatch for $path"; return 1; }
  done

  local unit form relative resolved hash_key
  local -a forms=(ast layout)
  for unit in "${units[@]}"; do
    for form in "${forms[@]}"; do
      if [ "$form" = ast ]; then relative="ast/$unit.ast.txt"; else relative="layout/$unit.layout.txt"; fi
      hash_key="regular:$unit:$form:$relative"
      id="dump|$hash_key"
      [ -n "${values[$id]+x}" ] || { fail "pin: missing dump key $hash_key"; return 1; }
      resolved="$dumps/$relative"
      [ -z "${seen_paths[$resolved]+x}" ] || { fail "pin: duplicate dump path $resolved"; return 1; }
      seen_paths["$resolved"]=1
      actual=$(sha256_file "$resolved") || { fail "pin: missing dump input $resolved"; return 1; }
      [ "$actual" = "${values[$id]}" ] || { fail "pin: dump digest mismatch for $resolved"; return 1; }
    done
  done
  for form in ast layout; do
    if [ "$form" = ast ]; then resolved="$nss/nss.ast.txt"; else resolved="$nss/nss.layout.txt"; fi
    hash_key="shim-nss:nss:$form:$resolved"
    id="dump|$hash_key"
    [ -n "${values[$id]+x}" ] || { fail "pin: missing shim dump key $hash_key"; return 1; }
    [ -z "${seen_paths[$resolved]+x}" ] || { fail "pin: duplicate dump path $resolved"; return 1; }
    seen_paths["$resolved"]=1
    actual=$(sha256_file "$resolved") || { fail "pin: missing shim dump input $resolved"; return 1; }
    [ "$actual" = "${values[$id]}" ] || { fail "pin: shim dump digest mismatch for $resolved"; return 1; }
  done
  [ "${#seen_paths[@]}" -eq 38 ] || { fail "pin: expected 38 distinct dump paths, got ${#seen_paths[@]}"; return 1; }

  # Reject unknown rows and dump keys that do not exactly cover the required
  # regular provenance and shim import paths.
  for id in "${!values[@]}"; do
    case "$id" in
      source\|commit|config\|config.h|pin\|c/newuidmap/admission/closure.tsv|pin\|c/newuidmap/admission/profile.tsv|shim\|tests/newuidmap/refinement/admission/atomic-shim.h|shim\|tests/newuidmap/refinement/admission/shim-nss.sh|root\|source|root\|build|artifact\|tests/newuidmap/bridge/pinned/closure.typed.txt) ;;
      dump\|regular:*:ast:ast/*.ast.txt|dump\|regular:*:layout:layout/*.layout.txt|dump\|shim-nss:nss:ast:/tmp/nss/nss.ast.txt|dump\|shim-nss:nss:layout:/tmp/nss/nss.layout.txt) ;;
      *) fail "pin: unexpected manifest row $id"; return 1 ;;
    esac
  done
  actual=$(sha256_file c/newuidmap/admission/closure.tsv) || return 1
  [ "$actual" = "${values[pin|c/newuidmap/admission/closure.tsv]}" ] || { fail "pin: closure table digest mismatch"; return 1; }
  actual=$(sha256_file c/newuidmap/admission/profile.tsv) || return 1
  [ "$actual" = "${values[pin|c/newuidmap/admission/profile.tsv]}" ] || { fail "pin: profile table digest mismatch"; return 1; }
  actual=$(sha256_file tests/newuidmap/refinement/admission/atomic-shim.h) || return 1
  [ "$actual" = "${values[shim|tests/newuidmap/refinement/admission/atomic-shim.h]}" ] || { fail "pin: atomic shim digest mismatch"; return 1; }
  actual=$(sha256_file tests/newuidmap/refinement/admission/shim-nss.sh) || return 1
  [ "$actual" = "${values[shim|tests/newuidmap/refinement/admission/shim-nss.sh]}" ] || { fail "pin: nss shim script digest mismatch"; return 1; }
  actual=$(sha256_file "$artifact") || return 1
  [ "$actual" = "${values[artifact|tests/newuidmap/bridge/pinned/closure.typed.txt]}" ] || { fail "pin: artifact digest mismatch"; return 1; }

  grep -Fxq "def pinnedSourceCommit : String := \"${values[source|commit]}\"" "$module" || { fail "pin: pinnedSourceCommit disagrees with manifest"; return 1; }
  grep -Fxq "def pinnedConfigDigest : String := \"${values[config|config.h]}\"" "$module" || { fail "pin: pinnedConfigDigest disagrees with manifest"; return 1; }
  grep -Fxq "def pinnedArtifactDigest : String := \"${values[artifact|tests/newuidmap/bridge/pinned/closure.typed.txt]}\"" "$module" || { fail "pin: pinnedArtifactDigest disagrees with manifest"; return 1; }
  grep -Fxq "def pinnedClosureDigest : String := \"${values[pin|c/newuidmap/admission/closure.tsv]}\"" "$module" || { fail "pin: pinnedClosureDigest disagrees with manifest"; return 1; }
  pass "pin (source, profile, tables, shim, 38 unique dumps and artifact)"
}

run_check() {
  local out guard_count name count flat axline ax rest bad=0
  local -a reports=(
    Sealean.C.Source.Admission.pinned_units_closure
    Sealean.C.Source.Admission.pinned_nss_tentative_globals
    Sealean.C.Source.Admission.pinned_nss_globals_zero
    Sealean.C.Source.Admission.pinned_witness_layout
  )
  guard_count=$(grep -cE '^[[:space:]]*#guard([[:space:]]|$)' "$check" || true)
  [ "$guard_count" -eq 7 ] || { fail "axioms: expected seven pinned-artifact guards, found $guard_count"; return 1; }
  if ! "$LAKE" build Sealean.C.Source.Admission.Pinned >"$scratch/build.log" 2>&1; then
    fail "axioms-build: Sealean.C.Source.Admission.Pinned did not build"
    tail -30 "$scratch/build.log" >&2
    return 1
  fi
  if ! out=$("$LAKE" env lean "$check" 2>&1); then
    fail "axioms-check: Check.lean did not elaborate"
    printf '%s\n' "$out" | tail -30 >&2
    return 1
  fi
  for name in "${reports[@]}"; do
    count=$(grep -F -c "'$name'" <<<"$out" || true)
    if [ "$count" -ne 1 ]; then
      fail "axioms-$name: expected exactly one report, found $count"
      bad=1
    fi
  done
  flat=$(printf '%s' "$out" | tr '\n' ' ')
  while IFS= read -r axline; do
    rest=${axline#*\[}
    rest=${rest%\]*}
    IFS=',' read -ra parts <<< "$rest"
    for ax in "${parts[@]}"; do
      ax=$(printf '%s' "$ax" | tr -d '[:space:]')
      case "$ax" in
        ''|propext|Classical.choice|Quot.sound) ;;
        *) fail "axioms: unexpected axiom '$ax' in $axline"; bad=1 ;;
      esac
    done
  done < <(printf '%s' "$flat" | grep -oE 'depends on axioms: \[[^]]*\]' || true)
  if grep -q 'sorryAx' <<<"$out"; then fail "axioms: sorryAx present"; bad=1; fi
  [ "$bad" -eq 0 ] || return 1
  pass "axioms (4 theorem reports; seven approved guards)"
}

check_no_sorry() {
  local bad=0 file
  for file in "$module" "$check" "$regenerate" \
      Sealean/Newuidmap/Bridge/Pinned.lean \
      "$dir/WitnessCheck.lean" "$dir/WitnessRun.lean" \
      "$dir/SemanticsCheck.lean"; do
    if grep -nE '(^|[^[:alnum:]_])(sorry|sorryAx|native_decide)([^[:alnum:]_]|$)' "$file" >"$scratch/nosorry.log"; then
      fail "nosorry: forbidden proof token in $file"
      cat "$scratch/nosorry.log" >&2
      bad=1
    fi
  done
  [ "$bad" -eq 0 ] || return 1
  pass nosorry
}

run_regenerator() {
  local compare=$1
  "$LAKE" env lean --run "$regenerate" \
    --dumps "$dumps" --nss "$nss" \
    --source-checkout "$source_checkout" \
    --source-root "$source_root" --build-root "$build_root" \
    --compare "$compare"
}

check_regenerate() {
  check_pin "$manifest" || return 1
  if run_regenerator "$artifact" >"$scratch/regenerate.log" 2>&1; then
    cat "$scratch/regenerate.log"
    pass regenerate
  else
    fail "regenerate: importer output differs or regeneration failed"
    cat "$scratch/regenerate.log" >&2
    return 1
  fi
}

check_docs() {
  local token ok=1
  [ -s "$page" ] || { fail "docs: page is missing: $page"; return 1; }
  while IFS= read -r token; do
    [ -n "$token" ] || continue
    if grep -Fq -- "$token" "$page"; then pass "docs $token"; else fail "docs: missing '$token'"; ok=0; fi
  done < "$required_docs"
  [ "$ok" -eq 1 ]
}

check_negative() {
  local mutated="$scratch/closure-mutated.typed.txt" mutated_pin="$scratch/pin-mutated.tsv" zeros
  # The checked artifact is the positive control before the byte mutation.
  check_pin "$manifest" || { fail "negative: unmutated pin positive control failed"; return 1; }
  if ! run_regenerator "$artifact" >"$scratch/negative-compare-control.log" 2>&1; then
    fail "negative: unmutated artifact comparison positive control failed"
    cat "$scratch/negative-compare-control.log" >&2
    return 1
  fi
  if ! run_check >"$scratch/negative-codec-control.log" 2>&1; then
    fail "negative: canonicality guard positive controls failed"
    cat "$scratch/negative-codec-control.log" >&2
    return 1
  fi
  cp -- "$artifact" "$mutated"
  printf X | dd of="$mutated" bs=1 seek=0 conv=notrunc status=none
  if run_regenerator "$mutated" >"$scratch/negative-artifact.log" 2>&1; then
    fail "negative-artifact: byte-mutated artifact was accepted"
    return 1
  fi
  pass negative-artifact

  cp -- "$manifest" "$mutated_pin"
  zeros=$(printf '%064d' 0)
  if ! awk -F '\t' -v OFS='\t' -v z="$zeros" '$1 == "artifact" { $3 = z } { print }' "$mutated_pin" >"$scratch/pin-mutated.new"; then
    fail "negative-manifest: could not create scratch mutation"
    return 1
  fi
  mv -- "$scratch/pin-mutated.new" "$mutated_pin"
  if ( check_pin "$mutated_pin" ) >"$scratch/negative-manifest.log" 2>&1; then
    fail "negative-manifest: mutated artifact digest was accepted"
    return 1
  fi
  pass negative-manifest
  pass "negative-codec (invalid byte/text mutations rejected; positive controls passed)"
}


witness_module=Sealean/Newuidmap/Bridge/Pinned.lean
witness_check=$dir/WitnessCheck.lean
witness_run=$dir/WitnessRun.lean
semantics_check=$dir/SemanticsCheck.lean
witness_trace=$dir/trace.tsv
witness_names=(
  witness_imported_bodies
  witnessState_ready
  witness_verify_ranges_dispatch
  witnessOracle_realizes
  witness_stages
  witness_continuous
  have_range_grant_reachable
  selfmap_branch_reachable
  verify_range_refusal_reachable
  witness_row_encoding
  pinned_witness_delivery
)

witness_axioms_file() {
  local check_file=$1 out name count flat axline ax rest bad=0
  local -a parts
  if ! "$LAKE" build Sealean.Newuidmap.Bridge.Pinned >"$scratch/witness-build.log" 2>&1; then
    fail "witness-axioms-build: Sealean.Newuidmap.Bridge.Pinned did not build"
    tail -30 "$scratch/witness-build.log" >&2
    return 1
  fi
  if ! out=$("$LAKE" env lean "$check_file" 2>&1); then
    fail "witness-axioms-check: $(basename "$check_file") did not elaborate"
    printf '%s\n' "$out" | tail -30 >&2
    return 1
  fi
  for name in "${witness_names[@]}"; do
    count=$(grep -F -c "'Sealean.Newuidmap.Bridge.${name}'" <<<"$out" || true)
    if [ "$count" -ne 1 ]; then
      fail "witness-axioms-${name}: expected exactly one report, found $count"
      bad=1
    fi
  done
  flat=$(printf '%s' "$out" | tr '\n' ' ')
  while IFS= read -r axline; do
    rest=${axline#*\[}
    rest=${rest%\]*}
    IFS=',' read -ra parts <<< "$rest"
    for ax in "${parts[@]}"; do
      ax=$(printf '%s' "$ax" | tr -d '[:space:]')
      case "$ax" in
        ''|propext|Classical.choice|Quot.sound) ;;
        *) fail "witness-axioms: unexpected axiom '$ax' in $axline"; bad=1 ;;
      esac
    done
  done < <(printf '%s' "$flat" | grep -oE 'depends on axioms: \[[^]]*\]' || true)
  if grep -q 'sorryAx' <<<"$out"; then fail "witness-axioms: sorryAx present"; bad=1; fi
  [ "$bad" -eq 0 ] || return 1
}

run_witness_axioms() {
  local guard_count
  guard_count=$(grep -cE '^[[:space:]]*#guard([[:space:]]|$)' "$witness_check" || true)
  [ "$guard_count" -eq 8 ] || { fail "witness-axioms: expected eight witness guards, found $guard_count"; return 1; }
  witness_axioms_file "$witness_check" || return 1
  pass "witness-axioms (11 theorem reports; eight witness guards)"
}

run_witness_trace() {
  local trace_file=$1 out count key
  local -a keys=(C1 V1 V2 V3 F1 W1 R1)
  if ! out=$("$LAKE" env lean --run "$witness_run" --trace "$trace_file" 2>&1); then
    fail "witness: WitnessRun did not complete"
    printf '%s\n' "$out" | tail -30 >&2
    return 1
  fi
  for key in "${keys[@]}"; do
    count=$(grep -c "^PASS row ${key}$" <<<"$out" || true)
    if [ "$count" -ne 1 ]; then
      fail "witness: expected one PASS row $key, found $count"
      return 1
    fi
  done
  count=$(grep -c '^PASS row ' <<<"$out" || true)
  [ "$count" -eq 7 ] || { fail "witness: expected seven trace rows, found $count"; return 1; }
  pass "witness (7 trace rows)"
}

run_semantics_check() {
  local guard_count out
  guard_count=$(grep -cE '^[[:space:]]*#guard([[:space:]]|$)' "$semantics_check" || true)
  [ "$guard_count" -eq 9 ] || { fail "semantics-check: expected nine guards, found $guard_count"; return 1; }
  if ! out=$("$LAKE" env lean "$semantics_check" 2>&1); then
    fail "semantics-check: SemanticsCheck.lean did not elaborate"
    printf '%s\n' "$out" | tail -30 >&2
    return 1
  fi
  pass "semantics-check (nine guards)"
}

check_witness() {
  run_semantics_check && run_witness_trace "$witness_trace"
}

check_witness_negative() {
  local mut
  # positive controls
  run_witness_axioms >"$scratch/witness-axioms-pos.log" 2>&1 || {
    fail "witness-negative: witness-axioms positive control failed"
    cat "$scratch/witness-axioms-pos.log" >&2
    return 1
  }
  run_witness_trace "$witness_trace" >"$scratch/witness-pos.log" 2>&1 || {
    fail "witness-negative: witness trace positive control failed"
    cat "$scratch/witness-pos.log" >&2
    return 1
  }
  pass "witness-negative-control"
  # (a) duplicate axiom report hides a census name
  mut=$scratch/WitnessCheck-duplicate.lean
  cp -- "$witness_check" "$mut"
  sed -i 's/#print axioms witness_continuous/#print axioms witness_stages/' "$mut"
  if ( witness_axioms_file "$mut" ) >"$scratch/witness-neg-axioms.log" 2>&1; then
    fail "witness-negative-axioms: duplicated report was accepted"
    return 1
  fi
  echo "REJECT witness-negative-axioms"
  pass witness-negative-axioms
  # (b) falsified guard is rejected by elaboration
  mut=$scratch/WitnessCheck-guard.lean
  cp -- "$witness_check" "$mut"
  sed -i '0,/witnessRowUpper == 1000/s//witnessRowUpper == 1001/' "$mut"
  if "$LAKE" env lean "$mut" >"$scratch/witness-neg-guard.log" 2>&1; then
    fail "witness-negative-guard: falsified guard elaborated"
    return 1
  fi
  echo "REJECT witness-negative-guard"
  pass witness-negative-guard
  # (c) mutated pinned trace row is rejected
  mut=$scratch/trace-mutated.tsv
  cp -- "$witness_trace" "$mut"
  awk -F '\t' -v OFS='\t' '$1 == "row" && $2 == "F1" { $3 = "format=1000 100001 1\\n,write_len=14" } { print }' "$witness_trace" > "$mut"
  if ( run_witness_trace "$mut" ) >"$scratch/witness-neg-trace.log" 2>&1; then
    fail "witness-negative-trace: mutated trace was accepted"
    return 1
  fi
  echo "REJECT witness-negative-trace"
  pass witness-negative-trace
  pass "witness-negative (positive controls and three mutation rejections)"
}

status=0
for mode in axioms nosorry pin regenerate docs negative witness-axioms witness witness-negative; do
  case "$mode" in
    axioms) on=$want_axioms; fn=run_check ;;
    nosorry) on=$want_nosorry; fn=check_no_sorry ;;
    pin) on=$want_pin; fn=check_pin ;;
    regenerate) on=$want_regenerate; fn=check_regenerate ;;
    docs) on=$want_docs; fn=check_docs ;;
    negative) on=$want_negative; fn=check_negative ;;
    witness-axioms) on=$want_witness_axioms; fn=run_witness_axioms ;;
    witness) on=$want_witness; fn=check_witness ;;
    witness-negative) on=$want_witness_negative; fn=check_witness_negative ;;
  esac

  [ "$on" -eq 1 ] || continue
  before=$failed
  "$fn" || true
  if [ "$failed" -eq "$before" ]; then
    echo "PASS mode $mode"
  else
    echo "FAIL mode $mode"
    status=1
  fi
done
printf '%s passed, %s failed\n' "$passed" "$failed"
exit "$status"
