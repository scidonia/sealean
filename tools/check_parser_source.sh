#!/usr/bin/env bash
# usage: tools/check_parser_source.sh [--source PATH] [--header PATH] [--no-digest]
# gates: sha256 pin of source and header; entry declaration line in the header;
#        every canonical body line present as an exact whole line.
# exit 0 on success, 1 on a digest or line failure with the failing item named,
# and 2 on usage.
set -u

SOURCE=c/json_parser.c
HEADER=c/json_parser.h
USE_DIGEST=1

SOURCE_SHA256=8312010c67d0d3e34a49ea29346ab4b90b7e362ff111235df708b70dc5325ba9
HEADER_SHA256=af3aeb50795f76b856b47731789382caadbcf545cfd5ec2e2f4968a696d55992

usage() {
  sed -n '2,6p' "$0" | sed 's/^# \{0,1\}//' >&2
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

check_line "$HEADER" "$ENTRY_DECL" "entry declaration"

HEADER_PINS=(
  '#define JSON_MAX_DEPTH ((uint64_t)8)'
  '#define JSON_MAX_TOKENS ((uint64_t)8)'
  '#define JSON_STATUS_OK ((uint64_t)0)'
  '#define JSON_STATUS_INVALID ((uint64_t)1)'
  '#define JSON_STATUS_INPUT_TOO_LONG ((uint64_t)2)'
  '#define JSON_STATUS_DEPTH_EXCEEDED ((uint64_t)3)'
  '#define JSON_STATUS_OUT_OF_CAPACITY ((uint64_t)4)'
  "$ENTRY_DECL"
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
  '  tape[0] = s; tape[1] = 0;'
  '  return s;'
  '}'
)
for line in "${BODY_LINES[@]}"; do
  check_line "$SOURCE" "$line" "canonical body line"
done

# The eight-byte guard, its macro and the number overflow sentinel must not return.
check_absent "$SOURCE" '  if (n > JSON_MAX_INPUT) { tape[0] = 2; tape[1] = 0; return 2; }' "input-length guard"
check_absent "$SOURCE" '#define JSON_MAX_INPUT ((uint64_t)8)' "input-length macro"
check_absent "$HEADER" '#define JSON_MAX_INPUT ((uint64_t)8)' "input-length macro"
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

echo "source check OK (digest tool: $DIGEST_TOOL)"
echo "  $SOURCE  sha256 $SOURCE_DIGEST  (${#BODY_LINES[@]} canonical body lines present)"
echo "  $HEADER  sha256 $HEADER_DIGEST  (${#HEADER_PINS[@]} header contract lines present)"
echo "  entry: $ENTRY_DECL"
exit 0
