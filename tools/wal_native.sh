#!/usr/bin/env bash
# usage: bash tools/wal_native.sh --source DIR [--tarball PATH] [--cc CC]
#                                 [--negative] [--help]
#
# Verify a pinned SQLite 3.55.0 source tree and run
# tests/wal/native_reference.c against the pinned projection. The harness is
# compiled from the tracked projection, so the projection is first
# regenerated from the source tree and compared with c/sqlite/wal_pin.c byte
# for byte; the 3.55.0 release identity, the pinned src/wal.c and src/util.c
# digests, any supplied tarball digest, and the projection regeneration are
# checked before anything is compiled.
#
# The default mode prints the compile command, the verified source identity
# and the harness's case lines. With --negative, the unmutated control must
# pass first; then the swapped-loop accumulator line in a temporary copy of
# the projection is changed to read its own first operand, and the harness
# must reject the mutant at cksum-be-56-wrap-b.
#
# Exit status: 0 when every check passed, 1 on a digest or projection
# mismatch, a compile failure, a failed case, a passed mutant, or a missing
# negative marker, and 2 for a usage or setup error or a broken mutation
# fixture.

set -euo pipefail

export LC_ALL=C
export TZ=UTC

VERSION=3.55.0
GIT_COMMIT=65ceee7c97b1ec3db2c2e76a78f3c254abc1d473
TARBALL_SHA=52ea19ed0b7bf8db7b9423e316567475cfbc0c223a20a55fc756d88d63b6bf2b
WAL_SHA=baff5a6c5a312412b9efe0895c12fe5e9d4cb3be38cd0bb33ae0e9fc4e250db3
UTIL_SHA=a871a2ea2c4a4579ae1f16059ca1a2f3efea729b6bec918f3a1e67bf0b7dcc1d

PROG=wal_native.sh

script_dir=${BASH_SOURCE[0]%/*}
if [ "$script_dir" = "${BASH_SOURCE[0]}" ]; then
  script_dir=.
fi
root=$(cd "$script_dir/.." && pwd)
cd "$root"

CC=${CC:-cc}

usage() {
  cat <<'EOF'
usage: bash tools/wal_native.sh --source DIR [--tarball PATH] [--cc CC]
                                [--negative] [--help]

  --source DIR    SQLite 3.55.0 source tree (contains VERSION and src/)
  --tarball PATH  source tarball whose sha256 must match the pin
  --cc CC         C compiler (default: $CC, else cc)
  --negative      run the control, then require the mutant to be rejected
  --help          print this usage
EOF
}

die_usage() {
  printf '%s: %s\n' "$PROG" "$1" >&2
  usage >&2
  exit 2
}

die_setup() {
  printf '%s: %s\n' "$PROG" "$1" >&2
  exit 2
}

fail_source() {
  printf 'wal: source %s\n' "$1" >&2
  exit 1
}

sha256_of() {
  sha256sum -- "$1" | cut -d' ' -f1
}

SOURCE=
TARBALL=
negative=0

while [ "$#" -gt 0 ]; do
  case "$1" in
    --source)
      [ "$#" -ge 2 ] || die_usage "missing value for --source"
      SOURCE=$2
      shift 2
      ;;
    --tarball)
      [ "$#" -ge 2 ] || die_usage "missing value for --tarball"
      TARBALL=$2
      shift 2
      ;;
    --cc)
      [ "$#" -ge 2 ] || die_usage "missing value for --cc"
      CC=$2
      shift 2
      ;;
    --negative)
      negative=1
      shift
      ;;
    --help)
      usage
      exit 0
      ;;
    *)
      die_usage "unknown argument: $1"
      ;;
  esac
done

[ -n "$SOURCE" ] || die_usage "--source DIR is required"
[ -d "$SOURCE" ] || die_setup "source directory not found: $SOURCE"
[ -f "$SOURCE/VERSION" ] || die_setup "source VERSION file not found: $SOURCE/VERSION"
[ -d "$SOURCE/src" ] || die_setup "source src directory not found: $SOURCE/src"
command -v "$CC" >/dev/null 2>&1 || die_setup "compiler not found: $CC"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# --- pinned source identity ---------------------------------------------

[ "$(cat "$SOURCE/VERSION")" = "$VERSION" ] ||
  fail_source "VERSION is not $VERSION"

[ -f "$SOURCE/src/wal.c" ] || fail_source "src/wal.c is missing"
[ "$(sha256_of "$SOURCE/src/wal.c")" = "$WAL_SHA" ] ||
  fail_source "src/wal.c sha256 differs from the pin"

[ -f "$SOURCE/src/util.c" ] || fail_source "src/util.c is missing"
[ "$(sha256_of "$SOURCE/src/util.c")" = "$UTIL_SHA" ] ||
  fail_source "src/util.c sha256 differs from the pin"

tarball_digest=not-supplied
if [ -n "$TARBALL" ]; then
  [ -f "$TARBALL" ] || die_setup "tarball not found: $TARBALL"
  [ "$(sha256_of "$TARBALL")" = "$TARBALL_SHA" ] ||
    fail_source "tarball sha256 differs from the pin"
  tarball_digest=$TARBALL_SHA
fi

# The compiled bytes are the tracked projection, not an independently sliced
# tree, so the projection must regenerate byte for byte from the source.
if ! bash tools/wal_source_pin.sh --print-projection --source "$SOURCE" \
  > "$tmp/wal_pin.c"; then
  fail_source "could not regenerate the projection from $SOURCE"
fi
cmp -s "$tmp/wal_pin.c" c/sqlite/wal_pin.c ||
  fail_source "regenerated projection differs from c/sqlite/wal_pin.c"

# --- control build and run ----------------------------------------------

build_args=(-std=c11 -O2 -Wall -Wextra -Werror -Wno-unused-function
  tests/wal/native_reference.c -o "$tmp/native_reference")

printf 'wal: command'
printf ' %q' "$CC" "${build_args[@]}"
printf '\n'

printf 'wal: source sqlite-%s git %s VERSION %s tarball sha256 %s src/wal.c sha256 %s src/util.c sha256 %s\n' \
  "$VERSION" "$GIT_COMMIT" "$VERSION" "$tarball_digest" "$WAL_SHA" "$UTIL_SHA"

if ! "$CC" "${build_args[@]}"; then
  printf 'wal: failed: the harness did not compile\n' >&2
  exit 1
fi

if ! "$tmp/native_reference"; then
  printf 'wal: failed: the native reference cases did not pass\n' >&2
  exit 1
fi

if [ "$negative" -eq 0 ]; then
  exit 0
fi

# --- negative control ----------------------------------------------------

old_line='      s1 += BYTESWAP32(aData[0]) + s2;'
new_line='      s1 += BYTESWAP32(aData[0]) + s1;'

mkdir -p "$tmp/negative"
cp "$tmp/wal_pin.c" "$tmp/negative/wal_pin.c"

count=$(grep -Fxc -- "$old_line" "$tmp/negative/wal_pin.c" || true)
if [ "$count" -ne 1 ]; then
  printf 'wal: negative fixture: expected exactly one accumulator line, found %s\n' \
    "$count" >&2
  exit 2
fi

sed 's|^      s1 += BYTESWAP32(aData\[0\]) + s2;$|      s1 += BYTESWAP32(aData[0]) + s1;|' \
  "$tmp/negative/wal_pin.c" > "$tmp/negative/wal_pin.c.new"
mv "$tmp/negative/wal_pin.c.new" "$tmp/negative/wal_pin.c"

if grep -Fqx -- "$old_line" "$tmp/negative/wal_pin.c"; then
  printf 'wal: negative fixture: the accumulator line survived the substitution\n' >&2
  exit 2
fi
if ! grep -Fqx -- "$new_line" "$tmp/negative/wal_pin.c"; then
  printf 'wal: negative fixture: the replacement accumulator line is absent\n' >&2
  exit 2
fi

neg_args=(-std=c11 -O2 -Wall -Wextra -Werror -Wno-unused-function
  -DWAL_PIN_C="\"$tmp/negative/wal_pin.c\""
  tests/wal/native_reference.c -o "$tmp/native_reference_negative")

if ! "$CC" "${neg_args[@]}"; then
  printf 'wal: failed: the mutated harness did not compile\n' >&2
  exit 1
fi

neg_status=0
neg_out=$("$tmp/native_reference_negative" 2>&1) || neg_status=$?
if [ "$neg_status" -eq 0 ]; then
  printf '%s\n' "$neg_out"
  printf 'wal: failed: the mutated projection passed the harness\n' >&2
  exit 1
fi
if ! grep -Fq -- 'wal: FAIL cksum-be-56-wrap-b:' <<<"$neg_out"; then
  printf '%s\n' "$neg_out"
  printf 'wal: failed: the mutated projection did not fail cksum-be-56-wrap-b\n' >&2
  exit 1
fi

printf '%s\n' "$neg_out"
printf 'wal: negative control rejected the accumulator mutation\n'
exit 0
