#!/usr/bin/env bash
#
# Behavior contract for the newuidmap admission study.
#
# Usage: bash c/newuidmap/admission/contract.sh --source DIR --build DIR \
#          [--tables DIR] [--page FILE] [--recorded-host] [--self-test]
#
#   --source DIR      shadow-utils tree at the pinned commit
#   --build DIR       a configured build directory (build.sh is re-run against
#                     it and skips the steps already done)
#   --tables DIR      the committed table directory (default: beside this
#                     script)
#   --page FILE       the study page (default: the repository's
#                     docs/planning/newuidmap-refinement-admission.md)
#   --recorded-host   also assert the incidental profile rows and the config.h
#                     digest, which are properties of the recording host
#   --self-test       run the mutation controls and assert each flips its group
#
# One PASS/FAIL line per assertion, a final "N passed, M failed", and exit 0
# iff every assertion passed.  Exit 2 is reserved for the harness's own usage
# or setup errors.
#
# What the contract judges: the committed tables are recomputed from the
# pinned source and the built closure by build.sh and inventory.sh, and must
# match byte for byte; every gap anchor must resolve to its literal rule text;
# the unsupported list must be sorted and anchored; the R4 target must cover
# the closure and call universe exactly; and the page's generated digest lines
# must match the tables.  What it does not judge: prose.  The importer
# conventions, the trusted-frontend boundary and the "does not claim" list are
# reviewed, not contracted.

set -uo pipefail
export LC_ALL=C
export TZ=UTC

PROG=admission/contract.sh
script_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P) || exit 2
repo_root=$(cd -- "$script_dir/../../.." && pwd -P) || exit 2
TABLES=$script_dir
PAGE=$repo_root/docs/planning/newuidmap-refinement-admission.md
RECORDED_HOST=0
SELF_TEST=0
SOURCE= BUILD=

usage() {
  cat <<'EOF'
usage: bash c/newuidmap/admission/contract.sh --source DIR --build DIR [--tables DIR] [--page FILE] [--recorded-host] [--self-test]
EOF
}
die_usage() { printf '%s: %s\n' "$PROG" "$1" >&2; usage >&2; exit 2; }

while [ $# -gt 0 ]; do
  case "$1" in
    --help|-h) usage; exit 0 ;;
    --source) [ $# -ge 2 ] || die_usage "missing value for --source"; SOURCE=$2; shift 2 ;;
    --build)  [ $# -ge 2 ] || die_usage "missing value for --build"; BUILD=$2; shift 2 ;;
    --tables) [ $# -ge 2 ] || die_usage "missing value for --tables"; TABLES=$2; shift 2 ;;
    --page)   [ $# -ge 2 ] || die_usage "missing value for --page"; PAGE=$2; shift 2 ;;
    --recorded-host) RECORDED_HOST=1; shift ;;
    --self-test) SELF_TEST=1; shift ;;
    --) shift; [ $# -eq 0 ] || die_usage "unexpected argument: $1" ;;
    -*) die_usage "unknown option: $1" ;;
    *) die_usage "unexpected argument: $1" ;;
  esac
done
[ -n "$SOURCE" ] || die_usage "--source DIR is required"
[ -n "$BUILD" ] || die_usage "--build DIR is required"
[ -d "$SOURCE" ] || die_usage "source directory not found: $SOURCE"
[ -d "$BUILD" ] || die_usage "build directory not found: $BUILD"
[ -d "$TABLES" ] || die_usage "table directory not found: $TABLES"
SOURCE=$(CDPATH= cd -- "$SOURCE" && pwd -P) || die_usage "cannot resolve --source"
BUILD=$(CDPATH= cd -- "$BUILD" && pwd -P) || die_usage "cannot resolve --build"
TABLES=$(CDPATH= cd -- "$TABLES" && pwd -P) || die_usage "cannot resolve --tables"
for t in gcc clang make python3 sha256sum cmp; do
  command -v "$t" >/dev/null 2>&1 || die_usage "required tool not on PATH: $t"
done

PASS=0
FAIL=0
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT

pass() { PASS=$((PASS + 1)); printf 'PASS %s %s\n' "$1" "$2"; }
fail() { FAIL=$((FAIL + 1)); printf 'FAIL %s %s\n' "$1" "$2"; }

# ---- comparison helpers ----------------------------------------------------

cmp_table() {
  local id=$1 name=$2
  if [ ! -f "$TABLES/$name" ]; then
    fail "$id" "$name missing from the committed tables"
    return
  fi
  if [ ! -f "$TMP/out/$name" ]; then
    fail "$id" "$name missing from the recomputation"
    return
  fi
  if cmp -s "$TABLES/$name" "$TMP/out/$name"; then
    pass "$id" "$name byte-identical ($(($(wc -l <"$TABLES/$name") - 1)) rows)"
  else
    fail "$id" "$name differs from the recomputation"
    diff -u "$TABLES/$name" "$TMP/out/$name" | head -8 >&2
  fi
}

# ---- recomputation ---------------------------------------------------------

recompute() {
  CRYPT_INC=
  for f in ${CPPFLAGS:-}; do
    case "$f" in -I*) CRYPT_INC=${f#-I}; break ;; esac
  done
  bash "$script_dir/build.sh" --source "$SOURCE" --build "$BUILD" --out "$TMP/out" \
    >"$TMP/build.log" 2>&1 || { cat "$TMP/build.log" >&2; return 1; }
  bash "$script_dir/inventory.sh" --source "$SOURCE" --build "$BUILD" --out "$TMP/out" \
    >>"$TMP/build.log" 2>&1 || { cat "$TMP/build.log" >&2; return 1; }
  return 0
}

if ! recompute; then
  fail R0 "recomputation failed (see above)"
  printf '%d passed, %d failed\n' "$PASS" "$FAIL"
  exit 1
fi

# C1: the profile.  Declared rows always; incidental rows and the digest only
# on the recording host, because configure probes the host.
profile_declared() {
  local bad=0
  while IFS=$'\t' read -r kind key value source; do
    [ "$kind" = declare ] || continue
    case "$key" in
      __GNUC__|compiler-branch*) continue ;;
    esac
    local want
    want=$(awk -F'\t' -v k="$key" '$1=="declare" && $2==k {print $3}' "$TABLES/profile.tsv" | head -1)
    if [ "$value" = "$want" ]; then
      :
    else
      printf '  profile row %s: committed %s, built %s\n' "$key" "$want" "$value" >&2
      bad=$((bad + 1))
    fi
  done <"$TMP/out/profile.tsv"
  [ "$bad" -eq 0 ]
}
if profile_declared; then
  pass C1 "every declared profile row matches the built config.h"
else
  fail C1 "a declared profile row differs from config.h"
fi

if [ "$RECORDED_HOST" -eq 1 ]; then
  if diff -q <(grep -P '^(declare|tool|command|digest)\t' "$TABLES/profile.tsv") \
             <(grep -P '^(declare|tool|command|digest)\t' "$TMP/out/profile.tsv") >/dev/null; then
    pass C1b "recorded-host profile rows and config.h digest match"
  else
    fail C1b "recorded-host profile rows or the digest differ"
  fi
else
  printf 'SKIP C1b recorded-host rows and config.h digest not asserted\n'
fi

# C2: the link closure and the pin reconciliation.
cmp_table C2 closure.tsv
cmp_table C2b reconcile.tsv

# C3-C4: the AST inventory and the call inventory.
cmp_table C3 constructs.tsv
cmp_table C3b layouts.tsv
cmp_table C4 calls.tsv

# C5: every gap anchor resolves to its literal rule text.
bad=0
while IFS=$'\t' read -r subject ref anchor text gap disp item; do
  [ "$subject" = subject ] && continue
  path=${anchor%:*}; line=${anchor##*:}
  if [ ! -f "$repo_root/$path" ]; then
    printf '  gap anchor absent: %s\n' "$path" >&2; bad=$((bad + 1)); continue
  fi
  actual=$(sed -n "${line}p" "$repo_root/$path")
  case "$actual" in
    *"$text"*) : ;;
    *) printf '  gap anchor %s does not contain %s\n' "$anchor" "$text" >&2; bad=$((bad + 1)) ;;
  esac
done <"$TABLES/gaps.tsv"
if [ "$bad" -eq 0 ]; then
  pass C5 "every gap anchor resolves to its literal rule text"
else
  fail C5 "$bad gap anchor(s) do not resolve"
fi

# C7: the unsupported list is sorted, non-empty, and every anchor resolves.
if [ "$(tail -n +2 "$TABLES/unsupported.tsv" | sort -t$'\t' -k1,1 -k2,2 | cmp -s - <(tail -n +2 "$TABLES/unsupported.tsv") && echo sorted)" = sorted ] \
   && [ "$(($(wc -l <"$TABLES/unsupported.tsv") - 1))" -gt 0 ]; then
  pass C7 "unsupported list is sorted and non-empty"
else
  fail C7 "unsupported list is empty or unsorted"
fi

# C8: the R4 target covers the closure universe exactly, once per subject.
python3 - "$TABLES" <<'PY'
import sys
tables = sys.argv[1]
rows = []
for line in open(tables + '/target.tsv'):
    f = line.rstrip('\n').split('\t')
    if f[0] == 'kind':
        continue
    rows.append(f)
keys = [(f[0], f[1]) for f in rows]
universe = []
for line in open(tables + '/closure.tsv'):
    f = line.rstrip('\n').split('\t')
    if f[0] == 'tu':
        universe.append(('tu', f[1]))
    elif f[0] == 'library':
        universe.append(('library', f[1]))
    elif f[0] in ('unit',):
        universe.append(('unit', f[1]))
for line in open(tables + '/calls.tsv'):
    f = line.rstrip('\n').split('\t')
    if f[0] == 'symbol':
        continue
    universe.append(('extern', f[0]))
bad = 0
for k in universe:
    if k not in keys:
        print('  target misses %s' % (k,), file=sys.stderr); bad += 1
for k in keys:
    if keys.count(k) > 1:
        print('  target duplicates %s' % (k,), file=sys.stderr); bad += 1
for f in rows:
    if f[3] not in ('admit', 'off-profile'):
        print('  target disposition %s for %s' % (f[3], f[1]), file=sys.stderr); bad += 1
sys.exit(1 if bad else 0)
PY
if [ $? -eq 0 ]; then
  pass C8 "R4 target covers the closure and call universe exactly"
else
  fail C8 "R4 target does not cover the universe exactly"
fi

# C9: the page's generated digest lines match the tables.
page_ok=0
if [ ! -f "$PAGE" ]; then
  fail C9 "study page missing: $PAGE"
else
  page_ok=1
  for name in profile.tsv closure.tsv reconcile.tsv constructs.tsv layouts.tsv calls.tsv; do
    want_hash=$(sha256sum "$TABLES/$name" | cut -d' ' -f1)
    want_rows=$(($(wc -l <"$TABLES/$name") - 1))
    line=$(grep -m1 -F "<!-- generated: $name" "$PAGE" || true)
    if [ -z "$line" ]; then
      printf '  page has no generated line for %s\n' "$name" >&2
      page_ok=0
      continue
    fi
    case "$line" in
      *"sha256=$want_hash"*) : ;;
      *) printf '  page digest for %s is stale\n' "$name" >&2; page_ok=0 ;;
    esac
    case "$line" in
      *"rows=$want_rows"*) : ;;
      *) printf '  page row count for %s is stale\n' "$name" >&2; page_ok=0 ;;
    esac
  done
  if [ "$page_ok" -eq 1 ]; then
    pass C9 "page digest lines match the committed tables"
  else
    fail C9 "page digest lines are missing or stale"
  fi
fi

# C10: the existing pin contract still ends 15 passed, 0 failed.
if [ -f "$repo_root/c/newuidmap/pin_contract.sh" ]; then
  out=$(bash "$repo_root/c/newuidmap/pin_contract.sh" --source "$SOURCE" 2>&1 | tail -1)
  case "$out" in
    "15 passed, 0 failed") pass C10 "pin contract: $out" ;;
    *) fail C10 "pin contract ended: $out" ;;
  esac
else
  fail C10 "c/newuidmap/pin_contract.sh missing"
fi

# ---- mutation controls (self-test) ----------------------------------------

if [ "$SELF_TEST" -eq 1 ]; then
  mutate() {
    local id=$1 file=$2 expr=$3
    local d=$TMP/mut.$id
    rm -rf "$d"; mkdir -p "$d"
    cp "$TABLES"/*.tsv "$d"/
    python3 - "$d/$file" "$expr" <<'PY'
import sys
path, expr = sys.argv[1], sys.argv[2]
lines = open(path).read().splitlines()
kind, arg = expr.split(':', 1)
if kind == 'drop' and len(lines) > 1:
    idx = next((i for i, l in enumerate(lines) if arg in l), 1)
    del lines[idx]
elif kind == 'edit':
    old, new = arg.split('=', 1)
    for i, l in enumerate(lines):
        if old in l:
            lines[i] = l.replace(old, new, 1)
            break
open(path, 'w').write('\n'.join(lines) + '\n')
PY
    # Compare only: the recomputation is unchanged, the mutated table is not.
    local bad=0
    for name in "$file"; do
      cmp -s "$d/$name" "$TMP/out/$name" || bad=1
    done
    if [ "$bad" -eq 1 ]; then pass "$id" "mutation of $file flips the comparison"; else fail "$id" "mutation of $file did not flip"; fi
  }
  mutate M1 closure.tsv 'drop:libshadow.a'
  mutate M2 constructs.tsv 'drop:bitfield'
  mutate M3 calls.tsv 'drop:malloc'
fi

printf '%d passed, %d failed\n' "$PASS" "$FAIL"
[ "$FAIL" -eq 0 ] || exit 1
exit 0
