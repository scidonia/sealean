#!/usr/bin/env bash
# Exercise the shared source-pin shell helpers in tools/source_pin_common.sh:
# resolve the repository root, validate the tracked WAL source map, reject a
# corrupted temporary map, and apply and refuse one-line mutations on temporary
# copies while leaving the sources unchanged.
#
# usage: source_pin_common_check.sh [--help]
#
# Exit 0 when every row passed, 1 on a row failure, 2 on a usage or setup
# error. It writes only a temporary directory outside the repository.
set -uo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
root_abs=$(cd "$root" && pwd -P)
cd "$root" || exit 2

usage() {
  cat <<'EOF'
usage: source_pin_common_check.sh [--help]
  (no args)  source tools/source_pin_common.sh and run the map-validation
             and mutation-copy rows on tracked fixtures and temporary copies
  --help     show this message
EOF
}

case "${1:-}" in
  --help|-h)
    [ $# -eq 1 ] || { usage >&2; exit 2; }
    usage
    exit 0
    ;;
  "")
    ;;
  *)
    usage >&2
    exit 2
    ;;
esac

lib=tools/source_pin_common.sh
if ! . "$root/$lib"; then
  echo "source_pin_common_check.sh: cannot source $lib" >&2
  exit 2
fi
for fn in source_pin_check_map source_pin_mutate_once; do
  if ! declare -F "$fn" >/dev/null 2>&1; then
    echo "source_pin_common_check.sh: $lib does not define $fn" >&2
    exit 2
  fi
done

projection=c/sqlite/wal_pin.c
map=c/sqlite/source-map.tsv
field_slice=tests/frontend/field-store/slice.c.i
for f in "$projection" "$map" "$field_slice"; do
  if [ ! -f "$f" ]; then
    echo "setup: missing $f" >&2
    exit 2
  fi
done

digest_file() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$1" | awk '{print $1}'
  else
    echo "setup: no sha256 tool" >&2
    exit 2
  fi
}

tmp=$(mktemp -d) || exit 2
trap 'rm -rf "$tmp"' EXIT

status=0
pass() {
  echo "PASS $1"
}
fail() {
  echo "FAIL $1: $2" >&2
  status=1
}

hash_projection=$(digest_file "$projection")
hash_map=$(digest_file "$map")
hash_fixture=$(digest_file "$field_slice")

src_copy="$tmp/slice.c.i"
cp "$field_slice" "$src_copy" || exit 2
src_hash_before=$(digest_file "$src_copy")

# s8-check-map-tracked
if out=$(source_pin_check_map "$projection" "$map" 2>&1); then
  pass "s8-check-map-tracked"
else
  fail "s8-check-map-tracked" "expected success, got: $out"
fi

# s8-check-map-corrupt
bad_map="$tmp/bad-map.tsv"
awk -F'\t' 'BEGIN { OFS = "\t" }
  NR == 1 { print; next }
  $1 == "3" { $5 = "99"; print; next }
  { print }' "$map" > "$bad_map" || exit 2
if cmp -s "$map" "$bad_map"; then
  fail "s8-check-map-corrupt" "corrupted map copy is identical to the tracked map"
elif map_out=$(source_pin_check_map "$projection" "$bad_map" 2>&1); then
  fail "s8-check-map-corrupt" "corrupted map accepted; expected a refusal"
else
  if ! grep -Eq '(row|out_line)[^A-Za-z0-9]*3|3[^A-Za-z0-9]*(row|out_line)' <<<"$map_out"; then
    fail "s8-check-map-corrupt" "diagnostic does not name offending row/out_line 3: $map_out"
  else
    pass "s8-check-map-corrupt"
  fi
fi

# s8-mutate-valid
valid_out="$tmp/slice_mutated.c.i"
expected_out="$tmp/slice_expected.c.i"
content=$(cat "$src_copy"; printf x)
content=${content%x}
expected=${content//sem->len = n;/sem->len = 0;}
printf '%s' "$expected" > "$expected_out"
if mutate_out=$(source_pin_mutate_once "$src_copy" "sem->len = n;" "sem->len = 0;" "$valid_out" 2>&1); then
  src_hash_after=$(digest_file "$src_copy")
  if [ "$src_hash_before" != "$src_hash_after" ]; then
    fail "s8-mutate-valid" "SRC changed during mutation"
  elif [ ! -f "$valid_out" ]; then
    fail "s8-mutate-valid" "OUT was not written"
  elif cmp -s "$src_copy" "$valid_out"; then
    fail "s8-mutate-valid" "OUT equals SRC"
  elif ! cmp -s "$expected_out" "$valid_out"; then
    fail "s8-mutate-valid" "OUT does not equal the expected one-line substitution"
  else
    pass "s8-mutate-valid"
  fi
else
  fail "s8-mutate-valid" "expected success, got: $mutate_out"
fi

# s8-mutate-missing
missing_out="$tmp/slice_missing.c.i"
if mutate_out=$(source_pin_mutate_once "$src_copy" "missing line" "replacement line" "$missing_out" 2>&1); then
  fail "s8-mutate-missing" "mutation applied although the original is absent"
elif [ -e "$missing_out" ]; then
  fail "s8-mutate-missing" "OUT was written on refusal"
elif ! grep -Fq "missing line" <<<"$mutate_out"; then
  fail "s8-mutate-missing" "diagnostic does not name the refused fragment: $mutate_out"
else
  pass "s8-mutate-missing"
fi

# s8-mutate-ambiguous
ambiguous_out="$tmp/slice_ambiguous.c.i"
if mutate_out=$(source_pin_mutate_once "$src_copy" "sem->len" "sem->field" "$ambiguous_out" 2>&1); then
  fail "s8-mutate-ambiguous" "mutation applied although the original occurs more than once"
elif [ -e "$ambiguous_out" ]; then
  fail "s8-mutate-ambiguous" "OUT was written on refusal"
elif ! grep -Fq "sem->len" <<<"$mutate_out"; then
  fail "s8-mutate-ambiguous" "diagnostic does not name the refused fragment: $mutate_out"
else
  pass "s8-mutate-ambiguous"
fi

# s8-mutate-multiline
multiline_out="$tmp/slice_multiline.c.i"
multiline_old=$'sem->len = n;\nsem->len += n;'
if mutate_out=$(source_pin_mutate_once "$src_copy" "$multiline_old" "x" "$multiline_out" 2>&1); then
  fail "s8-mutate-multiline" "multiline original was accepted"
elif [ -e "$multiline_out" ]; then
  fail "s8-mutate-multiline" "OUT was written on refusal"
elif ! grep -Eqi 'multiline|multi-line|newline|single.line|single line' <<<"$mutate_out"; then
  fail "s8-mutate-multiline" "diagnostic does not name the multiline fragment: $mutate_out"
else
  pass "s8-mutate-multiline"
fi

# s8-sha256-valid
if sha_out=$(source_pin_sha256 "$field_slice" 2>&1); then
  if [ "$sha_out" = "$(digest_file "$field_slice")" ]; then
    pass "s8-sha256-valid"
  else
    fail "s8-sha256-valid" "digest '$sha_out' does not equal expected '$(digest_file "$field_slice")'"
  fi
else
  fail "s8-sha256-valid" "expected success, got: $sha_out"
fi

# s8-sha256-failure
binsha="$tmp/binsha"
mkdir -p "$binsha" || exit 2
cat > "$binsha/sha256sum" <<'EOF'
#!/usr/bin/env bash
printf 'deadbeef\n'
exit 1
EOF
chmod +x "$binsha/sha256sum" || exit 2
sha_err="$tmp/sha_failure.err"
if sha_out=$(PATH="$binsha:$PATH" source_pin_sha256 "$field_slice" 2>"$sha_err"); then
  fail "s8-sha256-failure" "digest-tool failure returned success with output: $sha_out"
elif [ -n "$sha_out" ]; then
  fail "s8-sha256-failure" "digest emitted output on digest-tool failure: $sha_out"
else
  pass "s8-sha256-failure"
fi

# s8-mutate-read-failure
bincat="$tmp/bincat"
mkdir -p "$bincat" || exit 2
cat > "$bincat/cat" <<'EOF'
#!/usr/bin/env bash
printf 'sem->len = n;'
exit 1
EOF
chmod +x "$bincat/cat" || exit 2
readfail_out="$tmp/slice_readfail.c.i"
if mutate_out=$(PATH="$bincat:$PATH" source_pin_mutate_once "$src_copy" "sem->len = n;" "sem->len = 0;" "$readfail_out" 2>&1); then
  fail "s8-mutate-read-failure" "mutation succeeded although reading SRC failed: $mutate_out"
elif [ -e "$readfail_out" ]; then
  fail "s8-mutate-read-failure" "OUT was written although reading SRC failed"
elif ! grep -Eqi 'read|cat' <<<"$mutate_out"; then
  fail "s8-mutate-read-failure" "diagnostic does not name a read/cat failure: $mutate_out"
else
  pass "s8-mutate-read-failure"
fi

# s8-root-success
if out=$(source_pin_root "$root/tests/source-slice/check.sh" 2>&1); then
  if [ "$out" = "$root_abs" ]; then
    pass "s8-root-success"
  else
    fail "s8-root-success" "output '$out' does not equal '$root_abs'"
  fi
else
  fail "s8-root-success" "expected success, got: $out"
fi

# s8-root-usage
if out=$(source_pin_root 2>&1); then
  fail "s8-root-usage" "missing argument accepted; expected a usage refusal"
elif ! grep -qi 'usage' <<<"$out"; then
  fail "s8-root-usage" "diagnostic does not mention usage: $out"
else
  pass "s8-root-usage"
fi

# s8-root-not-found
mkdir -p "$tmp/outside" || exit 2
if out=$(source_pin_root "$tmp/outside/file" 2>&1); then
  fail "s8-root-not-found" "path outside repository accepted; expected a refusal"
elif ! grep -qi 'root' <<<"$out"; then
  fail "s8-root-not-found" "diagnostic does not mention root: $out"
else
  pass "s8-root-not-found"
fi

# s8-src-unchanged
src_hash_final=$(digest_file "$src_copy")
if [ "$src_hash_before" != "$src_hash_final" ]; then
  fail "s8-src-unchanged" "temporary SRC changed during the run"
elif [ "$hash_projection" != "$(digest_file "$projection")" ] ||
     [ "$hash_map" != "$(digest_file "$map")" ] ||
     [ "$hash_fixture" != "$(digest_file "$field_slice")" ]; then
  fail "s8-src-unchanged" "tracked fixture changed during the run"
else
  pass "s8-src-unchanged"
fi

exit "$status"
