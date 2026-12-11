#!/usr/bin/env bash
#
# Protocol test double for the harness's narrow --reference route.
#
# It reports the tracked expected rows for the cases in FILE, except that
# conv-count-zero is reported as `ok 1000 0 0 -` instead of the pinned
# rejection.  It is a fixture for the reference comparison only: it is never
# evidence for the conversion or formatting behaviour of N2 or N6, and it must
# not be used to validate the implementation.
#
# Usage: reference_wrong.sh conv FILE
#        reference_wrong.sh fmt FILE
set -u
export LC_ALL=C

PROG=$(basename -- "$0")
TAB=$'\t'

die_usage() {
  printf '%s: %s\n' "$PROG" "$1" >&2
  exit 2
}

[ "$#" -eq 2 ] || die_usage "usage: $PROG conv FILE | $PROG fmt FILE"
OP=$1
FILE=$2
case $OP in
  conv|fmt) ;;
  *) die_usage "unknown class: $OP" ;;
esac
[ -r "$FILE" ] || die_usage "cannot read cases file: $FILE"

DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P) || die_usage "cannot resolve script directory"

case $OP in
  conv) EXPECTED=$DIR/conversion.expected.tsv ;;
  fmt) EXPECTED=$DIR/formatting.expected.tsv ;;
esac
[ -r "$EXPECTED" ] || die_usage "cannot read expected file: $EXPECTED"

declare -A ROWS=()
n=0
while IFS= read -r line || [ -n "$line" ]; do
  n=$((n + 1))
  [ "$n" -eq 1 ] && continue
  id=${line%%"$TAB"*}
  ROWS[$id]=${line#*"$TAB"}
done < "$EXPECTED"

ids=()
n=0
while IFS= read -r line || [ -n "$line" ]; do
  n=$((n + 1))
  [ "$n" -eq 1 ] && continue
  ids+=("${line%%"$TAB"*}")
done < "$FILE"

if [ "$OP" = conv ]; then
  for id in "${ids[@]}"; do
    [ -n "${ROWS[$id]+set}" ] || die_usage "no expected row for case: $id"
    if [ "$id" = conv-count-zero ]; then
      printf 'conv\t%s\tok\t1000\t0\t0\t-\n' "$id"
      continue
    fi
    printf 'conv\t%s\t%s\n' "$id" "${ROWS[$id]}"
  done
else
  previous=
  for id in "${ids[@]}"; do
    [ "$id" = "$previous" ] && continue
    [ -n "${ROWS[$id]+set}" ] || die_usage "no expected row for case: $id"
    previous=$id
    rest=${ROWS[$id]}
    printf 'fmt\t%s\t%s\t%s\n' "$id" "${rest%%"$TAB"*}" "${rest#*"$TAB"}"
  done
fi
