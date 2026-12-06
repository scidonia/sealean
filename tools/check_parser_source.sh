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

SOURCE_SHA256=486ed7b723a003682e2abafe3a5f36bbdfa1a77fa6f5dd2534760701f91008ca
HEADER_SHA256=fc0d48b4fc2a65417e8bf57d4f0dd8de89dd382f2124bd7a8efcbed782dbf6f1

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

ENTRY_DECL='uint64_t json_parse(const uint8_t *data, uint64_t n, uint64_t *tape, uint64_t cap);'
ENTRY_DEF='uint64_t json_parse(const uint8_t *data, uint64_t n, uint64_t *tape, uint64_t cap) {'

check_line "$HEADER" "$ENTRY_DECL" "entry declaration"

HEADER_PINS=(
  '#define JSON_MAX_INPUT ((uint64_t)8)'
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
  '  uint64_t i = 0;'
  '  if (n > JSON_MAX_INPUT) { tape[0] = 2; tape[1] = 0; return 2; }'
  '  while (i < n && (data[i] == 32 || data[i] == 9 || data[i] == 10 || data[i] == 13)) { i = i + 1; }'
  '  if (i + 4 <= n && data[i] == 110 && data[i+1] == 117 && data[i+2] == 108 && data[i+3] == 108) {'
  '    if (cap < 3) { tape[0] = 4; tape[1] = 0; return 4; }'
  '    tape[0] = 0; tape[1] = 0; tape[2] = 6 + i * 16 + (i + 4) * 17179869184; return 0;'
  '  }'
  '  tape[0] = 1; tape[1] = 0; return 1;'
  '}'
)
for line in "${BODY_LINES[@]}"; do
  check_line "$SOURCE" "$line" "canonical body line"
done

if [ "$fail" -ne 0 ]; then
  echo "source check FAILED" >&2
  exit 1
fi

echo "source check OK (digest tool: $DIGEST_TOOL)"
echo "  $SOURCE  sha256 $SOURCE_DIGEST  (${#BODY_LINES[@]} canonical body lines present)"
echo "  $HEADER  sha256 $HEADER_DIGEST  (${#HEADER_PINS[@]} header contract lines present)"
echo "  entry: $ENTRY_DECL"
exit 0
