#!/usr/bin/env bash
# Compare the emitted symbol table with the frozen call and role tables.
#
#   inventory-check.sh --table FILE --calls FILE --roles FILE [--mutate MODE]
#
# `FILE` holds one `TABLE<TAB>symbol<TAB>role` line per row, as the inventory
# module prints it. The expected set is the `external` and `extern-project` rows
# of `calls.tsv` deduplicated by symbol; the role map is `roles.tsv`. A
# successful comparison prints
#   INVENTORY: OK (85 symbols; 83 external + 2 compiler-builtin)
# and exits 0.
#
# `--mutate drop|extra|role|duplicate` applies one mutation to the actual set
# before comparing. The mutated set must be rejected; the script then prints the
# reason, a fixed `INVENTORY: REJECT <mode>` line, and exits 1.
set -euo pipefail

EXPECTED_EXTERNAL=83
EXPECTED_EXTERN_PROJECT=4
EXPECTED_SYMBOLS=85
EXPECTED_ROLES=85

die() {
  echo "inventory-check: $*" >&2
  exit 2
}

table= calls= roles= mutate=none
while [ $# -gt 0 ]; do
  case "$1" in
    --table) [ $# -ge 2 ] || die "--table needs a value"; table=$2; shift 2 ;;
    --calls) [ $# -ge 2 ] || die "--calls needs a value"; calls=$2; shift 2 ;;
    --roles) [ $# -ge 2 ] || die "--roles needs a value"; roles=$2; shift 2 ;;
    --mutate) [ $# -ge 2 ] || die "--mutate needs a value"; mutate=$2; shift 2 ;;
    *) die "unknown argument: $1" ;;
  esac
done

[ -n "$table" ] || die "--table is required"
[ -n "$calls" ] || die "--calls is required"
[ -n "$roles" ] || die "--roles is required"
case "$mutate" in
  none|drop|extra|role|duplicate) ;;
  *) die "unknown mutation: $mutate" ;;
esac
[ -r "$table" ] || die "cannot read table: $table"
[ -r "$calls" ] || die "cannot read calls table: $calls"
[ -r "$roles" ] || die "cannot read role table: $roles"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
problems="$tmp/problems"
: > "$problems"

# The expected symbol set: calls.tsv's external and extern-project rows, with the
# frozen row counts. Symbols are deduplicated because the two extern-project
# builtins each appear twice (two declaring headers).
if ! awk -F'\t' \
    -v want_external="$EXPECTED_EXTERNAL" \
    -v want_project="$EXPECTED_EXTERN_PROJECT" \
    -v want_symbols="$EXPECTED_SYMBOLS" \
    -v problems="$problems" \
    -v out="$tmp/expected_symbols" '
  NR == 1 { next }
  $2 == "external"       { n_external++; symbols[$1] = 1; next }
  $2 == "extern-project" { n_project++;  symbols[$1] = 1; next }
  END {
    bad = 0
    if (n_external != want_external) {
      print "INVENTORY: calls.tsv holds " n_external " external rows, expected " want_external >> problems
      bad = 1
    }
    if (n_project != want_project) {
      print "INVENTORY: calls.tsv holds " n_project " extern-project rows, expected " want_project >> problems
      bad = 1
    }
    symbols_n = 0
    for (s in symbols) symbols_n++
    if (symbols_n != want_symbols) {
      print "INVENTORY: calls.tsv yields " symbols_n " unique external symbols, expected " want_symbols >> problems
      bad = 1
    }
    if (bad) exit 1
    for (s in symbols) print s >> out
  }' "$calls"; then
  cat "$problems"
  exit 1
fi

# The role map: every non-comment, non-blank line after the header, with no
# repeated symbol.
if ! awk -F'\t' \
    -v want_roles="$EXPECTED_ROLES" \
    -v problems="$problems" \
    -v out="$tmp/role_map" '
  $1 == "symbol" && $2 == "role" { next }
  /^#/ { next }
  $0 ~ /^[ \t]*$/ { next }
  {
    if ($1 == "") {
      print "INVENTORY: roles.tsv has a row with no symbol: " $0 >> problems
      bad = 1
      next
    }
    if ($1 in seen) {
      print "INVENTORY: roles.tsv repeats symbol: " $1 >> problems
      bad = 1
      next
    }
    seen[$1] = 1
    n++
    print $1 "\t" $2 >> out
  }
  END {
    if (n != want_roles) {
      print "INVENTORY: roles.tsv holds " n " symbol rows, expected " want_roles >> problems
      bad = 1
    }
    if (bad) exit 1
  }' "$roles"; then
  cat "$problems"
  exit 1
fi

# Attach the role to each expected symbol; a symbol without a role, or a role
# entry outside the expected set, is an input inconsistency.
if ! awk -F'\t' -v problems="$problems" -v out="$tmp/expected" '
  FNR == NR { role[$1] = $2; next }
  {
    if (!($1 in role)) {
      print "INVENTORY: roles.tsv has no entry for " $1 >> problems
      bad = 1
      next
    }
    print $1 "\t" role[$1] >> out
  }
  END { if (bad) exit 1 }' "$tmp/role_map" "$tmp/expected_symbols"; then
  cat "$problems"
  exit 1
fi

if ! awk -F'\t' -v problems="$problems" '
  FNR == NR { expected[$1] = 1; next }
  !($1 in expected) {
    print "INVENTORY: roles.tsv names " $1 ", which calls.tsv does not classify as external or extern-project" >> problems
    bad = 1
  }
  END { if (bad) exit 1 }' "$tmp/expected_symbols" "$tmp/role_map"; then
  cat "$problems"
  exit 1
fi

# Apply the requested mutation to the emitted table before validating it, so a
# duplicate row is caught by duplicate detection rather than by set difference.
case "$mutate" in
  none) cp "$table" "$tmp/table.mut" ;;
  drop) tail -n +2 "$table" > "$tmp/table.mut" ;;
  extra)
    cp "$table" "$tmp/table.mut"
    printf 'TABLE\t__synthetic_external\tprocess\n' >> "$tmp/table.mut"
    ;;
  role)
    awk -F'\t' 'NR == 1 { print $1 "\t" $2 "\tprocess"; next } { print }' \
      "$table" > "$tmp/table.mut"
    ;;
  duplicate)
    cp "$table" "$tmp/table.mut"
    head -n 1 "$table" >> "$tmp/table.mut"
    ;;
esac

# The actual set: `TABLE<TAB>symbol<TAB>role`, no malformed row, no repeated
# symbol, no symbol outside the expected set.
if ! awk -F'\t' -v problems="$problems" -v out="$tmp/actual" '
  FNR == NR { expected[$1] = 1; next }
  $0 == "" { next }
  $1 != "TABLE" || NF != 3 || $2 == "" || $3 == "" {
    print "INVENTORY: malformed table row: " $0 >> problems
    bad = 1
    next
  }
  {
    if ($2 in seen) {
      print "INVENTORY: duplicate symbol: " $2 >> problems
      bad = 1
      next
    }
    if (!($2 in expected)) {
      print "INVENTORY: extra symbol: " $2 " is not in calls.tsv" >> problems
      bad = 1
      next
    }
    seen[$2] = 1
    print $2 "\t" $3 >> out
  }
  END { if (bad) exit 1 }' "$tmp/expected_symbols" "$tmp/table.mut"; then
  :
fi

# The exact comparison, only when the actual set is structurally sound.
if [ ! -s "$problems" ]; then
  LC_ALL=C sort -t $'\t' -k1,1 "$tmp/expected" > "$tmp/expected.sorted"
  LC_ALL=C sort -t $'\t' -k1,1 "$tmp/actual" > "$tmp/actual.sorted"
  cut -f1 "$tmp/expected.sorted" > "$tmp/expected_symbols.sorted"
  cut -f1 "$tmp/actual.sorted" > "$tmp/actual_symbols"

  while IFS= read -r sym; do
    [ -n "$sym" ] || continue
    printf 'INVENTORY: missing symbol: %s\n' "$sym" >> "$problems"
  done < <(LC_ALL=C comm -23 "$tmp/expected_symbols.sorted" "$tmp/actual_symbols")

  while IFS= read -r sym; do
    [ -n "$sym" ] || continue
    printf 'INVENTORY: extra symbol: %s is not in calls.tsv\n' "$sym" >> "$problems"
  done < <(LC_ALL=C comm -13 "$tmp/expected_symbols.sorted" "$tmp/actual_symbols")

  LC_ALL=C join -t $'\t' "$tmp/expected.sorted" "$tmp/actual.sorted" |
    awk -F'\t' '$2 != $3 {
      print "INVENTORY: role mismatch: " $1 " (expected " $2 ", table " $3 ")"
    }' >> "$problems"
fi

if [ -s "$problems" ]; then
  cat "$problems"
  if [ "$mutate" != none ]; then
    echo "INVENTORY: REJECT $mutate"
  fi
  exit 1
fi

if [ "$mutate" != none ]; then
  # A mutation the comparison accepts means the comparator is not doing its job:
  # fail without claiming a rejection that did not happen.
  echo "INVENTORY: MUTATION-ACCEPTED $mutate"
  exit 1
fi

echo "INVENTORY: OK (85 symbols; 83 external + 2 compiler-builtin)"
