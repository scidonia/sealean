#!/usr/bin/env bash
# Derive the public declaration census for Sealean.Newuidmap.Bridge.Totality
# and, with --write, refresh Check.lean, the run.sh census array and the page's
# axiom-table rows and census count. With --axioms-report FILE, also fill each
# page row from a saved `lake env lean Check.lean` output.
#
# usage: census.sh [--write] [--axioms-report FILE] | --help
#
# Read-only by default: prints the derived declaration count and names.
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd) || exit 2
cd "$root"

dir=tests/newuidmap/bridge/totality
module=Sealean/Newuidmap/Bridge/Totality.lean
check=$dir/Check.lean
runsh=$dir/run.sh
page=${TOTALITY_PAGE:-docs/planning/newuidmap-semantics-totality.md}

usage() {
  cat <<'USAGE'
usage: census.sh [--write] [--axioms-report FILE] | --help
  --write                refresh Check.lean, run.sh census and the page table
  --axioms-report FILE   with --write, fill table cells from a Check.lean output
  --help                 print this text
USAGE
}

write=0 report=""
while [ $# -gt 0 ]; do
  case "$1" in
    --write) write=1 ;;
    --axioms-report)
      shift
      [ $# -gt 0 ] || { echo "census.sh: --axioms-report needs a file" >&2; exit 2; }
      report=$1 ;;
    --help|-h) usage; exit 0 ;;
    *) echo "census.sh: unknown argument: $1" >&2; usage >&2; exit 2 ;;
  esac
  shift
done

scratch=$(mktemp -d) || { echo "census.sh: cannot create a scratch directory" >&2; exit 2; }
trap 'rm -rf "$scratch"' EXIT
names=$scratch/names.txt

ns_start=$(grep -n '^namespace VerifyLemmas$' "$module" 2>/dev/null | head -1 | cut -d: -f1 || true)
ns_end=$(grep -n '^end VerifyLemmas$' "$module" 2>/dev/null | head -1 | cut -d: -f1 || true)
grep -nE '^(noncomputable[[:space:]]+)?(protected[[:space:]]+)?(theorem|def|structure|inductive|abbrev|lemma|opaque)[[:space:]]' \
    "$module" 2>/dev/null \
  | while IFS=: read -r line_no rest; do
      name=$(printf '%s' "$rest" | sed -E 's/^(noncomputable[[:space:]]+)?(protected[[:space:]]+)?(theorem|def|structure|inductive|abbrev|lemma|opaque)[[:space:]]+([A-Za-z0-9_'"'"'.?]+).*/\4/')
      if [ -n "$ns_start" ] && [ -n "$ns_end" ] && [ "$line_no" -gt "$ns_start" ] && [ "$line_no" -lt "$ns_end" ]; then
        printf 'VerifyLemmas.%s\n' "$name"
      else
        printf '%s\n' "$name"
      fi
    done > "$names" || true
count=$(wc -l < "$names" | tr -d ' ')

if [ "$write" -eq 0 ]; then
  echo "totality census: ${count} declarations"
  cat "$names"
  exit 0
fi

if [ -n "$report" ] && [ ! -f "$report" ]; then
  echo "census.sh: axiom report not found: $report" >&2
  exit 2
fi

# --- Check.lean -------------------------------------------------------------
{
  cat <<'HEADER'
/-
The axiom census for the all-input totality and fault-freedom formalization.

`run.sh` builds `Sealean.Newuidmap.Bridge.Totality`, scans that module for
forbidden tokens, elaborates this file and `Fixtures.lean`, and requires
exactly one `#print axioms` report per listed declaration, naming only the
repository's allowed axioms with no `sorryAx`. The fixture rows live in
`Fixtures.lean`; the kernel-checked statements live in the module and their
reports are the evidence.

Regenerate this file and the harness census with `census.sh --write` when the
module's public declarations change.
-/
import Sealean.Newuidmap.Bridge.Totality

open Sealean.Newuidmap.Bridge

HEADER
  while IFS= read -r name; do
    [ -n "$name" ] || continue
    printf '#print axioms Sealean.Newuidmap.Bridge.%s\n' "$name"
  done < "$names"
} > "$check"

# --- run.sh census array ----------------------------------------------------
awk -v nf="$names" '
  /^# BEGIN CENSUS$/ {
    print
    print "census=("
    while ((getline line < nf) > 0) print "  " line
    close(nf)
    print ")"
    skip=1
    next
  }
  /^# END CENSUS$/ { skip=0; print; next }
  skip { next }
  { print }
' "$runsh" > "$scratch/run.sh.next"
cat "$scratch/run.sh.next" > "$runsh"

# --- page table and count ---------------------------------------------------
if [ -f "$page" ]; then
  flat=""
  if [ -n "$report" ]; then
    flat=$(tr '\n' ' ' < "$report")
  fi
  table=$scratch/table.md
  {
    echo '<!-- BEGIN AXIOM TABLE -->'
    echo '| declaration | axioms |'
    echo '| --- | --- |'
    while IFS= read -r name; do
      [ -n "$name" ] || continue
      cell=$(awk -F'|' -v n="\`$name\`" \
        '{ l=$2; gsub(/^[ \t]+|[ \t]+$/, "", l); if (l == n) { c=$3; gsub(/^[ \t]+|[ \t]+$/, "", c); print c; exit } }' "$page")
      if [ -n "$report" ]; then
        q="Sealean.Newuidmap.Bridge.${name}"
        qre=$(printf '%s' "$q" | sed 's/\./\\./g; s/?/\\?/g')
        rline=$(printf '%s\n' "$flat" | grep -oE \
          "'${qre}' (depends on axioms: \\[[^]]*\\]|does not depend on any axioms)" \
          | head -1 || true)
        if [ -n "$rline" ]; then
          if [[ "$rline" == *"does not depend"* ]]; then
            cell="none"
          else
            cell=$(printf '%s' "$rline" | sed 's/.*\[//; s/\].*//' \
              | tr ',' '\n' | sed 's/[[:space:]]//g' | sed '/^$/d' \
              | sed 's/.*/`&`/' | paste -sd, - | sed 's/,/, /g')
            [ -n "$cell" ] || cell="none"
          fi
        fi
      fi
      [ -n "$cell" ] || cell="pending"
      printf '| `%s` | %s |\n' "$name" "$cell"
    done < "$names"
    echo '<!-- END AXIOM TABLE -->'
  } > "$table"
  awk -v tf="$table" '
    /^<!-- BEGIN AXIOM TABLE -->$/ {
      while ((getline line < tf) > 0) print line
      close(tf)
      skip=1
      next
    }
    /^<!-- END AXIOM TABLE -->$/ { skip=0; next }
    skip { next }
    { print }
  ' "$page" > "$scratch/page.next"
  cat "$scratch/page.next" > "$page"
  sed -i -E "s/totality census rows: [0-9]+/totality census rows: ${count}/g" "$page"
fi

echo "updated census: ${count} declarations"
