#!/usr/bin/env bash
# usage: tools/check_parser_source.sh [--source PATH] [--header PATH] [--no-digest]
#        tools/check_parser_source.sh --gate
#        tools/check_parser_source.sh --negative
#
# Default: sha256 pin of the shipped source and header, the entry declaration
# and ABI revision line in the header, and every canonical body line as an
# exact whole line; the removed flat store, length guard, input-length and
# token-count macros, and overflow sentinel must stay absent.
#
# --gate: the default pins, then re-elaborate Sealean/C/SourceSemantics.lean and
#         Sealean/C/Source/Program.lean so the C file is read again (a plain
#         `lake build` does not track it), require an axiom report for every
#         theorem within {propext, Classical.choice, Quot.sound}, with no
#         `sorryAx`, and re-elaborate the source-body modules.
#
# --negative: the default pins, then four fixtures in a temporary tree outside
#         the repository: the control must elaborate; replacing the entry's
#         ternary header store with `tape[1] = 0;` must fail with
#         "source gate: json_parse"; changing `if (w % 4 == 1)` to
#         `if (w % 4 == 0)` must fail with "source gate: json_machine"; a copy
#         of the reader over the mutated source must fail with
#         "sourceProgram: the reader no longer distinguishes a changed body line".
#
# exit 0 on success, 1 on a failing item, and 2 on usage.
set -u

SOURCE=c/json_parser.c
HEADER=c/json_parser.h
USE_DIGEST=1
MODE=check

SOURCE_SHA256=ca08baf444f2ae191521589d4be899881e9fdd440988ac7685944d6a9daa7b37
HEADER_SHA256=00fe41c0dc9c2c8d81d8777331f78c1979a25428e980994643492b29ea9cdf47

LAKE_BIN=${LAKE:-lake}

usage() {
  sed -n '2,25p' "$0" | sed 's/^# \{0,1\}//' >&2
  exit 2
}

while [ $# -gt 0 ]; do
  case "$1" in
    --source)
      [ $# -ge 2 ] || usage
      SOURCE=$2
      shift 2
      ;;
    --header)
      [ $# -ge 2 ] || usage
      HEADER=$2
      shift 2
      ;;
    --no-digest)
      USE_DIGEST=0
      shift
      ;;
    --gate)
      [ "$MODE" = check ] || usage
      MODE=gate
      shift
      ;;
    --negative)
      [ "$MODE" = check ] || usage
      MODE=negative
      shift
      ;;
    *)
      echo "unknown argument: $1" >&2
      usage
      ;;
  esac
done

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
cd "$ROOT" || exit 2

for f in "$SOURCE" "$HEADER"; do
  if [ ! -f "$f" ]; then
    echo "missing input: $f" >&2
    exit 2
  fi
done

DIGEST_TOOL=
if command -v sha256sum >/dev/null 2>&1; then
  DIGEST_TOOL=sha256sum
elif command -v shasum >/dev/null 2>&1; then
  DIGEST_TOOL="shasum -a 256"
elif command -v python3 >/dev/null 2>&1; then
  DIGEST_TOOL=python3
fi

digest_of() {
  case "$DIGEST_TOOL" in
    sha256sum) sha256sum "$1" | awk '{print $1}' ;;
    "shasum -a 256") shasum -a 256 "$1" | awk '{print $1}' ;;
    python3) python3 -c 'import hashlib, sys; print(hashlib.sha256(open(sys.argv[1], "rb").read()).hexdigest())' "$1" ;;
    *)
      echo "no sha256 tool available (tried sha256sum, shasum, python3)" >&2
      return 1
      ;;
  esac
}

fail=0
SOURCE_DIGEST=skipped
HEADER_DIGEST=skipped

if [ "$USE_DIGEST" -eq 1 ]; then
  SOURCE_DIGEST=$(digest_of "$SOURCE") || exit 2
  HEADER_DIGEST=$(digest_of "$HEADER") || exit 2
  if [ "$SOURCE_DIGEST" != "$SOURCE_SHA256" ]; then
    echo "digest mismatch: $SOURCE" >&2
    echo "  observed: $SOURCE_DIGEST" >&2
    echo "  pin:      $SOURCE_SHA256" >&2
    fail=1
  fi
  if [ "$HEADER_DIGEST" != "$HEADER_SHA256" ]; then
    echo "digest mismatch: $HEADER" >&2
    echo "  observed: $HEADER_DIGEST" >&2
    echo "  pin:      $HEADER_SHA256" >&2
    fail=1
  fi
else
  DIGEST_TOOL=skipped
fi

check_line() {
  # file, line, label
  if ! grep -Fqx -- "$2" "$1"; then
    echo "missing $3 in $1:" >&2
    printf '  %s\n' "$2" >&2
    fail=1
  fi
}

check_absent() {
  # file, line, label
  if grep -Fqx -- "$2" "$1"; then
    echo "unexpected $3 in $1:" >&2
    printf '  %s\n' "$2" >&2
    fail=1
  fi
}

ENTRY_DECL='uint64_t json_parse(const uint8_t *data, uint64_t n, uint64_t *tape, uint64_t cap);'
ENTRY_DEF='uint64_t json_parse(const uint8_t *data, uint64_t n, uint64_t *tape, uint64_t cap) {'
ABI_LINE='/* ABI revision 2: cap counts 64-bit tape words, at least the two header'

check_line "$HEADER" "$ENTRY_DECL" "entry declaration"
check_line "$HEADER" "$ABI_LINE" "ABI revision line"

HEADER_PINS=(
  '#define JSON_MAX_DEPTH ((uint64_t)8)'
  '#define JSON_STATUS_OK ((uint64_t)0)'
  '#define JSON_STATUS_INVALID ((uint64_t)1)'
  '#define JSON_STATUS_INPUT_TOO_LONG ((uint64_t)2)'
  '#define JSON_STATUS_DEPTH_EXCEEDED ((uint64_t)3)'
  '#define JSON_STATUS_OUT_OF_CAPACITY ((uint64_t)4)'
  "$ENTRY_DECL"
  "$ABI_LINE"
  '   from tape + 2. The input is n < 2^30 bytes and nesting is limited to'
  '   depth 8 (JSON_MAX_DEPTH). The caller owns the tape; the entry writes'
  '   only its two header words and at most cap - 2 record words. */'
)
for line in "${HEADER_PINS[@]}"; do
  check_line "$HEADER" "$line" "header contract line"
done

check_line "$SOURCE" "$ENTRY_DEF" "entry definition"

BODY_LINES=(
  '#include "json_parser.h"'
  "$ENTRY_DEF"
  'static uint64_t scan_string(const uint8_t *p, uint64_t start, uint64_t n) {'
  '  uint64_t bad = 0;'
  '  while (i < n && bad == 0) {'
  '    if (p[i] == 34) { bad = 2; i = i + 1; }'
  '    else if (p[i] == 92) {'
  '        else if (p[i+1] == 117) {'
  '    else if (p[i] < 32) { bad = 1; i = 0; }'
  '    else if (p[i] < 128) { i = i + 1; }'
  '    else if (p[i] < 194) { bad = 1; i = 0; }'
  '    else if (p[i] < 224) {'
  '    else if (p[i] < 240) {'
  '    else if (p[i] < 245) {'
  '  if (bad == 2) { return i; }'
  'static uint64_t literal(const uint8_t *p, uint64_t i, uint64_t n) {'
  '  uint64_t r = 0;'
  '  else if (i < n && p[i] == 116 && i + 4 <= n && p[i+1] == 114 && p[i+2] == 117 && p[i+3] == 101) { r = i + 4; }'
  '  else if (i < n && p[i] == 102 && i + 5 <= n && p[i+1] == 97 && p[i+2] == 108 && p[i+3] == 115 && p[i+4] == 101) { r = i + 5; }'
  'static uint64_t scan_number(const uint8_t *data, uint64_t n, uint64_t i) {'
  '  while (i < n && 48 <= data[i] && data[i] <= 57) { i = i + 1; }'
  '  return i;'
  'static uint64_t rfc_number(const uint8_t *data, uint64_t i, uint64_t n) {'
  '  uint64_t s = i;'
  '  if (s < n && data[s] == 45) { s = s + 1; }'
  '  if (!(s < n && 48 <= data[s] && data[s] <= 57)) { return 0; }'
  '  d = scan_number(data, n, s);'
  '  if (data[s] == 48 && d > s + 1) { return 0; }'
  '  if (e < n && data[e] == 46) {'
  '    if (!(e + 1 < n && 48 <= data[e+1] && data[e+1] <= 57)) { return 0; }'
  '    d = scan_number(data, n, e + 1);'
  '  if (e < n && (data[e] == 101 || data[e] == 69)) {'
  '    if (e < n && (data[e] == 43 || data[e] == 45)) { e = e + 1; }'
  '  if (e < n && data[e] != 34 && data[e] != 44 && data[e] != 58 && data[e] != 91 && data[e] != 93 &&'
  'static uint64_t scan_token(const uint8_t *p, uint64_t i, uint64_t n) {'
  '  uint64_t r = 0;'
  '  if (i < n && p[i] == 91) { r = (i + 1) * 16; }'
  '  else if (i < n && p[i] == 93) { r = (i + 1) * 16 + 1; }'
  '  else if (i < n && p[i] == 123) { r = (i + 1) * 16 + 2; }'
  '  else if (i < n && p[i] == 125) { r = (i + 1) * 16 + 3; }'
  '  else if (i < n && p[i] == 44) { r = (i + 1) * 16 + 4; }'
  '  else if (i < n && p[i] == 58) { r = (i + 1) * 16 + 5; }'
  '  else if (i < n && p[i] == 34) {'
  '    r = scan_string(p, i, n);'
  '    if (r != 0) { r = r * 16 + 10; }'
  '  }'
  '  else if (i < n && (p[i] == 110 || p[i] == 116 || p[i] == 102)) {'
  '    r = literal(p, i, n);'
  '    if (r != 0 && (r == n || p[r] == 34 || p[r] == 44 || p[r] == 58 ||'
  '        p[r] == 91 || p[r] == 93 || p[r] == 123 || p[r] == 125 ||'
  '        p[r] == 32 || p[r] == 9 || p[r] == 10 || p[r] == 13)) {'
  '      r = r * 16 + 6 + (p[i] != 110) * (1 + (p[i] == 102));'
  '    } else { r = 0; }'
  '  }'
  '  else if (i < n && (p[i] == 45 || (48 <= p[i] && p[i] <= 57))) {'
  '    r = rfc_number(p, i, n);'
  '    if (r != 0) { r = r * 16 + 9; }'
  '  }'
  '  return r;'
  '}'
  'static uint64_t grammar_step(uint64_t st, uint64_t tag) {'
  '  uint64_t r = 0;'
  '  if (st == 0) {'
  '    if (6 <= tag && tag <= 10) { r = 1 + 4 * 1; }'
  '    else if (tag == 0) { r = 2 + 4 * 1 + 64 * 2; }'
  '    else if (tag == 2) { r = 2 + 4 * 1 + 64 * 5; }'
  '  } else if (st == 2) {'
  '    if (6 <= tag && tag <= 10) { r = 1 + 4 * 4; }'
  '    else if (tag == 0) { r = 2 + 4 * 4 + 64 * 2; }'
  '    else if (tag == 2) { r = 2 + 4 * 4 + 64 * 5; }'
  '    else if (tag == 1) { r = 3; }'
  '  } else if (st == 3) {'
  '    if (6 <= tag && tag <= 10) { r = 1 + 4 * 4; }'
  '    else if (tag == 0) { r = 2 + 4 * 4 + 64 * 2; }'
  '    else if (tag == 2) { r = 2 + 4 * 4 + 64 * 5; }'
  '  } else if (st == 4) {'
  '    if (tag == 4) { r = 1 + 4 * 3; }'
  '    else if (tag == 1) { r = 3; }'
  '  } else if (st == 5) {'
  '    if (tag == 10) { r = 1 + 4 * 7; }'
  '    else if (tag == 3) { r = 3; }'
  '  } else if (st == 6) {'
  '    if (tag == 10) { r = 1 + 4 * 7; }'
  '  } else if (st == 7) {'
  '    if (tag == 5) { r = 1 + 4 * 8; }'
  '  } else if (st == 8) {'
  '    if (6 <= tag && tag <= 10) { r = 1 + 4 * 9; }'
  '    else if (tag == 0) { r = 2 + 4 * 9 + 64 * 2; }'
  '    else if (tag == 2) { r = 2 + 4 * 9 + 64 * 5; }'
  '  } else if (st == 9) {'
  '    if (tag == 4) { r = 1 + 4 * 6; }'
  '    else if (tag == 3) { r = 3; }'
  '  }'
  '  return r;'
  '}'
  'static uint64_t json_lex(const uint8_t *data, uint64_t n, uint64_t *tape, uint64_t cap) {'
  '  uint64_t i = 0;'
  '  uint64_t k = 0;'
  '  uint64_t r = 0;'
  '  while (i < n) {'
  '    while (i < n && (data[i] == 32 || data[i] == 9 || data[i] == 10 || data[i] == 13)) { i = i + 1; }'
  '    if (i < n) {'
  '      r = scan_token(data, i, n);'
  '      if (r == 0) { return k * 16 + 1; }'
  '      if (k + 2 >= cap) { return k * 16 + 4; }'
  '      tape[2 + k] = r % 16 + i * 16 + (r / 16) * 17179869184;'
  '      k = k + 1;'
  '      i = r / 16;'
  '    }'
  '  }'
  '  return k * 16;'
  '}'
  'static uint64_t json_machine(const uint64_t *tape, uint64_t count) {'
  '  uint64_t k = 0;'
  '  uint64_t stk = 0;'
  '  uint64_t sp = 1;'
  '  uint64_t w = 0;'
  '  while (k < count) {'
  '    w = grammar_step(stk % 16, tape[2 + k] % 16);'
  '    if (w == 0) { return 1; }'
  '    if (w % 4 == 1) { stk = stk - stk % 16 + (w / 4) % 16; }'
  '    else if (w % 4 == 2) {'
  '      if (sp < 9) { stk = (stk - stk % 16 + (w / 4) % 16) * 16 + (w / 64) % 16; sp = sp + 1; }'
  '      else { return 3; }'
  '    } else { stk = stk / 16; sp = sp - 1; }'
  '    k = k + 1;'
  '  }'
  '  if (sp == 1 && stk % 16 == 1) { return 0; }'
  '  return 1;'
  '}'
  'uint64_t json_parse(const uint8_t *data, uint64_t n, uint64_t *tape, uint64_t cap) {'
  '  uint64_t r = 0;'
  '  uint64_t s = 0;'
  '  r = json_lex(data, n, tape, cap);'
  '  s = r % 16;'
  '  if (s == 0) { s = json_machine(tape, r / 16); }'
  '  tape[0] = s;'
  '  tape[1] = s == 0 ? r / 16 : 0;'
  '  return s;'
  '}'
)
for line in "${BODY_LINES[@]}"; do
  check_line "$SOURCE" "$line" "canonical body line"
done

# The ABI revision-1 flat store, its exact replacement line, the eight-byte
# guard, the input-length and token-count macros, and the number overflow
# sentinel must not return.
check_absent "$SOURCE" '  tape[0] = s; tape[1] = 0;' "flat header store"
check_absent "$SOURCE" '  tape[1] = 0;' "unconditional count store"
check_absent "$SOURCE" '  if (n > JSON_MAX_INPUT) { tape[0] = 2; tape[1] = 0; return 2; }' "input-length guard"
check_absent "$SOURCE" '#define JSON_MAX_INPUT ((uint64_t)8)' "input-length macro"
check_absent "$HEADER" '#define JSON_MAX_INPUT ((uint64_t)8)' "input-length macro"
check_absent "$SOURCE" '#define JSON_MAX_TOKENS ((uint64_t)8)' "token-count macro"
check_absent "$HEADER" '#define JSON_MAX_TOKENS ((uint64_t)8)' "token-count macro"
check_absent "$SOURCE" '  return i * (1 - over);' "number overflow sentinel"

# The proof targets are named by the packed status policy; a rename fails here.
PROOF=Sealean/Examples/ParserFull.lean
check_line "$PROOF" 'def machineStatus (toks : List Json.Token) : Json.Status :=' "machineStatus target"
check_line "$PROOF" 'def refStatus (bs : Json.Bytes) (cap : Nat) : Json.Status :=' "refStatus target"
check_line "$PROOF" 'theorem jsonFull_totalCorrect :' "entry totality target"

if [ "$fail" -ne 0 ]; then
  echo "source check FAILED" >&2
  exit 1
fi

# --- source gate: re-elaborate the semantic boundary on the current bytes ---

NAMESPACE=Sealean.C.SourceSemantics
EXPECTED_THEOREMS=(
  source_json_parse_eq
  source_json_lex_eq
  source_json_machine_eq
  source_grammar_step_eq
  source_scan_number_eq
  elaboration_certificate
  eval_andThen_assoc
  u8_compare_promotion
  packed_record_fits
  source_index_scale
  target_facts
  jsonFull_has_ternary
  jsonLex_census
  jsonMachine_has_mod4
  grammarStep_census
  number_has_digit_bound
)

run_gate() {
  local log name line axs ax ok=0
  if ! "$LAKE_BIN" build Sealean.C.Frontend >/dev/null 2>&1; then
    echo "gate: cannot build Sealean.C.Frontend" >&2
    return 1
  fi
  if ! log=$("$LAKE_BIN" env lean ./Sealean/C/SourceSemantics.lean 2>&1); then
    printf '%s\n' "$log" >&2
    echo "gate: re-elaborating Sealean/C/SourceSemantics.lean failed" >&2
    return 1
  fi
  for name in "${EXPECTED_THEOREMS[@]}"; do
    line=$(printf '%s\n' "$log" | grep -F "'$NAMESPACE.$name'" | head -n 1)
    if [ -z "$line" ]; then
      echo "gate: no axiom report for $NAMESPACE.$name" >&2
      ok=1
      continue
    fi
    case "$line" in
      *"does not depend on any axioms"*) ;;
      *"depends on axioms:"*)
        axs=$(printf '%s\n' "$line" | sed -n 's/.*depends on axioms: \[\(.*\)\].*/\1/p')
        if [ -z "$axs" ]; then
          echo "gate: cannot parse the axiom report for $name" >&2
          ok=1
          continue
        fi
        for ax in $(printf '%s\n' "$axs" | tr ',' ' '); do
          case "$ax" in
            propext|Classical.choice|Quot.sound) ;;
            *)
              echo "gate: disallowed axiom '$ax' in $NAMESPACE.$name" >&2
              ok=1
              ;;
          esac
        done
        ;;
      *)
        echo "gate: unexpected report for $name: $line" >&2
        ok=1
        ;;
    esac
  done
  if ! "$LAKE_BIN" build Sealean.C.Source.Syntax Sealean.C.Source.Typing >/dev/null 2>&1; then
    echo "gate: cannot build the reader's imports" >&2
    return 1
  fi
  if ! log=$("$LAKE_BIN" env lean ./Sealean/C/Source/Program.lean 2>&1); then
    printf '%s\n' "$log" >&2
    echo "gate: re-elaborating ./Sealean/C/Source/Program.lean failed" >&2
    return 1
  fi
  for m in String Literal Digit GrammarTable Lex; do
    if ! "$LAKE_BIN" env lean "./Sealean/C/$m.lean" >/dev/null 2>&1; then
      echo "gate: re-elaborating Sealean/C/$m.lean failed" >&2
      return 1
    fi
  done
  if [ "$ok" -ne 0 ]; then
    echo "source gate FAILED" >&2
    return 1
  fi
  echo "source gate OK (C revision $SOURCE_SHA256)"
  echo "  re-elaborated ./Sealean/C/SourceSemantics.lean, ./Sealean/C/Source/Program.lean and the source-body modules"
  echo "  ${#EXPECTED_THEOREMS[@]} axiom reports within {propext, Classical.choice, Quot.sound}"
  return 0
}

write_gate() {
  # path, namespace suffix
  cat > "$1" <<EOF
import Sealean.C.Frontend
open Lean Elab Command
namespace Sealean.C.Gate$2
c_source_gate (include_str "json_parser.c") (include_str "json_parser.h")
end Sealean.C.Gate$2
EOF
}

run_negative() {
  local tmp dir log old_store new_store old_branch new_branch count
  tmp=$(mktemp -d) || { echo "negative: mktemp failed" >&2; return 1; }
  trap 'rm -rf "'"$tmp"'"' EXIT
  if ! "$LAKE_BIN" build Sealean.C.Frontend >/dev/null 2>&1; then
    echo "negative: cannot build Sealean.C.Frontend" >&2
    return 1
  fi

  # control: the unmutated bytes must elaborate
  dir="$tmp/control"
  mkdir -p "$dir"
  cp "$SOURCE" "$dir/json_parser.c"
  cp "$HEADER" "$dir/json_parser.h"
  write_gate "$dir/Gate.lean" Control
  if ! ( cd "$ROOT" && "$LAKE_BIN" env lean "$dir/Gate.lean" > "$dir/log" 2>&1 ); then
    echo "negative: control elaboration failed" >&2
    cat "$dir/log" >&2
    return 1
  fi
  echo "negative gate: control elaborated"

  # store mutation: the exact ABI-2 ternary store becomes the flat zero store
  dir="$tmp/store"
  mkdir -p "$dir"
  cp "$HEADER" "$dir/json_parser.h"
  old_store='  tape[1] = s == 0 ? r / 16 : 0;'
  new_store='  tape[1] = 0;'
  if ! grep -Fqx -- "$old_store" "$SOURCE"; then
    echo "negative: store line is not present in the source" >&2
    return 1
  fi
  sed 's|^  tape\[1\] = s == 0 ? r / 16 : 0;$|  tape[1] = 0;|' "$SOURCE" > "$dir/json_parser.c"
  if grep -Fqx -- "$old_store" "$dir/json_parser.c"; then
    echo "negative: store mutation did not replace the store line" >&2
    return 1
  fi
  if ! grep -Fqx -- "$new_store" "$dir/json_parser.c"; then
    echo "negative: store mutation did not write the new store line" >&2
    return 1
  fi
  write_gate "$dir/Gate.lean" Store
  if ( cd "$ROOT" && "$LAKE_BIN" env lean "$dir/Gate.lean" > "$dir/log" 2>&1 ); then
    echo "negative: store mutation elaborated (expected the equality to fail)" >&2
    return 1
  fi
  if ! grep -Fq 'source gate: json_parse' "$dir/log"; then
    echo "negative: store mutation failed without the json_parse marker" >&2
    cat "$dir/log" >&2
    return 1
  fi
  echo "negative gate: store mutation rejected (source gate: json_parse)"

  # branch mutation: one dispatch test changes
  dir="$tmp/branch"
  mkdir -p "$dir"
  cp "$HEADER" "$dir/json_parser.h"
  old_branch='if (w % 4 == 1)'
  new_branch='if (w % 4 == 0)'
  count=$(grep -Fc -- "$old_branch" "$SOURCE" || true)
  if [ "$count" -ne 1 ]; then
    echo "negative: branch test does not occur exactly once (found $count)" >&2
    return 1
  fi
  sed 's|if (w % 4 == 1)|if (w % 4 == 0)|' "$SOURCE" > "$dir/json_parser.c"
  if grep -Fq -- "$old_branch" "$dir/json_parser.c"; then
    echo "negative: branch mutation did not replace the branch test" >&2
    return 1
  fi
  if ! grep -Fq -- "$new_branch" "$dir/json_parser.c"; then
    echo "negative: branch mutation did not write the new branch test" >&2
    return 1
  fi
  write_gate "$dir/Gate.lean" Branch
  if ( cd "$ROOT" && "$LAKE_BIN" env lean "$dir/Gate.lean" > "$dir/log" 2>&1 ); then
    echo "negative: branch mutation elaborated (expected the equality to fail)" >&2
    return 1
  fi
  if ! grep -Fq 'source gate: json_machine' "$dir/log"; then
    echo "negative: branch mutation failed without the json_machine marker" >&2
    cat "$dir/log" >&2
    return 1
  fi
  echo "negative gate: branch mutation rejected (source gate: json_machine)"

  # reader control: the reader must reject a changed body line itself, rather
  # than emit a program from a cached elaboration
  dir="$tmp/reader"
  mkdir -p "$dir/Sealean/C/Source" "$dir/c"
  cp "$HEADER" "$dir/c/json_parser.h"
  sed 's|^  tape\[1\] = s == 0 ? r / 16 : 0;$|  tape[1] = 0;|' "$SOURCE" > "$dir/c/json_parser.c"
  if grep -Fqx -- "$old_store" "$dir/c/json_parser.c"; then
    echo "negative: reader mutation did not replace the store line" >&2
    return 1
  fi
  if ! grep -Fqx -- "$new_store" "$dir/c/json_parser.c"; then
    echo "negative: reader mutation did not write the new store line" >&2
    return 1
  fi
  cp Sealean/C/Source/Program.lean "$dir/Sealean/C/Source/Program.lean"
  if ! "$LAKE_BIN" build Sealean.C.Source.Syntax Sealean.C.Source.Typing >/dev/null 2>&1; then
    echo "negative: cannot build the reader's imports" >&2
    return 1
  fi
  if ( cd "$ROOT" && "$LAKE_BIN" env lean "$dir/Sealean/C/Source/Program.lean" > "$dir/log" 2>&1 ); then
    echo "negative: reader mutation elaborated (expected the reader control to fail)" >&2
    return 1
  fi
  if ! grep -Fq 'sourceProgram: the reader no longer distinguishes a changed body line' "$dir/log"; then
    echo "negative: reader mutation failed without the reader control marker" >&2
    cat "$dir/log" >&2
    return 1
  fi
  echo "negative gate: reader control rejected the mutated body (sourceProgram: ...)"
  return 0
}

case "$MODE" in
  gate)
    run_gate || exit 1
    ;;
  negative)
    run_negative || exit 1
    ;;
  *)
    echo "source check OK (digest tool: $DIGEST_TOOL)"
    echo "  $SOURCE  sha256 $SOURCE_DIGEST  (${#BODY_LINES[@]} canonical body lines present)"
    echo "  $HEADER  sha256 $HEADER_DIGEST  (${#HEADER_PINS[@]} header contract lines present)"
    echo "  entry: $ENTRY_DECL"
    ;;
esac
exit 0
