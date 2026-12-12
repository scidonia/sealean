#!/usr/bin/env bash
#
# Behavior contract for the newuidmap admission study.
#
# Usage: bash c/newuidmap/admission/contract.sh --source DIR --build DIR \
#          [--tables DIR] [--page FILE] [--recorded-host] [--update-page] [--self-test]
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
#   --update-page     rewrite the page's generated digest lines from the
#                     committed tables; a no-op on an up-to-date page
#   --self-test       run one mutation control per assertion group and require
#                     each to flip its own group (C10 is not mutated; C2, C5
#                     and C7 each add a second control)
#
# One PASS/FAIL line per assertion, a final "N passed, M failed", and exit 0
# iff every assertion passed.  Exit 2 is reserved for the harness's own usage
# or setup errors.
#
# What the contract judges: the committed tables are recomputed from the
# pinned source and the built closure by build.sh and inventory.sh, and must
# match byte for byte; every gap anchor resolves to its literal rule text and
# every inventory reference names a row that exists; the unsupported list is
# sorted, covers every external call, every non-admitted unit and every
# blocking gap, and every anchor resolves; the R4 target covers the closure and
# call universe exactly in both directions; and the page's generated digest
# lines match the tables.  What it does not judge: prose.  The importer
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
UPDATE_PAGE=0
SOURCE= BUILD=

usage() {
  cat <<'EOF'
usage: bash c/newuidmap/admission/contract.sh --source DIR --build DIR [--tables DIR] [--page FILE] [--recorded-host] [--update-page] [--self-test]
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
    --update-page) UPDATE_PAGE=1; shift ;;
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

# ---- shared helpers --------------------------------------------------------

table_rows() { printf '%d' "$(($(wc -l <"$1") - 1))"; }

cmp_table_at() {
  local t=$1 id=$2 name=$3
  if [ ! -f "$t/$name" ]; then
    printf '  %s missing from the tables\n' "$name" >&2
    return 1
  fi
  if [ ! -f "$TMP/out/$name" ]; then
    printf '  %s missing from the recomputation\n' "$name" >&2
    return 1
  fi
  if cmp -s "$t/$name" "$TMP/out/$name"; then
    return 0
  fi
  diff -u "$t/$name" "$TMP/out/$name" | head -8 >&2
  return 1
}

# A reference is either `table:token`, where the token must name a row, kind,
# class, role or symbol of that table, or `path` / `path:line` under the
# repository, or `none` for a row that has no inventory row behind it.
resolve_ref() {
  local ref=$1 t=${2:-$TABLES} tok rec fld path line n found
  case "$ref" in
    none) return 0 ;;
    constructs.tsv:*)
      tok=${ref#constructs.tsv:}
      found=$(awk -F'\t' -v k="$tok" 'NR > 1 && ($1 == k || $2 == k) { print 1; exit }' "$t/constructs.tsv")
      [ -n "$found" ] ;;
    layouts.tsv:*)
      tok=${ref#layouts.tsv:}; rec=${tok%%/*}
      if [ "$rec" = "$tok" ]; then
        found=$(awk -F'\t' -v k="$rec" 'NR > 1 && $1 == k { print 1; exit }' "$t/layouts.tsv")
      else
        fld=${tok#*/}
        found=$(awk -F'\t' -v r="$rec" -v f="$fld" 'NR > 1 && $1 == r && $5 == f { print 1; exit }' "$t/layouts.tsv")
      fi
      [ -n "$found" ] ;;
    calls.tsv:*)
      tok=${ref#calls.tsv:}
      found=$(awk -F'\t' -v k="$tok" 'NR > 1 && ($1 == k || $2 == k || $3 == k) { print 1; exit }' "$t/calls.tsv")
      [ -n "$found" ] ;;
    closure.tsv:*)
      tok=${ref#closure.tsv:}
      found=$(awk -F'\t' -v k="$tok" 'NR > 1 && ($1 == k || $2 == k) { print 1; exit }' "$t/closure.tsv")
      [ -n "$found" ] ;;
    *:*)
      local base=
      path=${ref%:*}; line=${ref##*:}
      if [ -f "$repo_root/$path" ]; then base=$repo_root
      elif [ -f "$SOURCE/$path" ]; then base=$SOURCE
      else return 1; fi
      if [[ $line =~ ^[0-9]+$ ]]; then
        n=$(wc -l <"$base/$path")
        [ "$line" -le "$n" ] || return 1
      fi
      return 0 ;;
    *)
      if [ -f "$repo_root/$ref" ] || [ -f "$SOURCE/$ref" ]; then return 0; fi
      return 1 ;;
  esac
}

# ---- assertion groups ------------------------------------------------------
#
# Each group reads a table directory (and, for C9, a page) and returns 0 on
# success.  The normal run reports one PASS/FAIL line per group; --self-test
# re-runs a group against a mutated copy and requires it to fail.

c1_check() {
  local t=$1
  diff -q <(grep -P '^(declare|tool)\t' "$t/profile.tsv" | sort) \
          <(grep -P '^(declare|tool)\t' "$TMP/out/profile.tsv" | sort) >/dev/null
}

c1b_check() {
  local t=$1
  diff -q <(grep -P '^(declare|tool|command|digest)\t' "$t/profile.tsv") \
          <(grep -P '^(declare|tool|command|digest)\t' "$TMP/out/profile.tsv") >/dev/null
}

c2_units_check() {
  local t=$1 kind subject path origin note ln line flag f bad=0
  while IFS=$'\t' read -r kind subject path origin note; do
    [ "$kind" = unit ] || continue
    case "$note" in
      *lib/Makefile.am:*) f=lib/Makefile.am ;;
      *src/Makefile.am:*) f=src/Makefile.am ;;
      *) printf '  unit %s: note cites no Makefile.am line\n' "$subject" >&2
         bad=$((bad + 1)); continue ;;
    esac
    ln=${note#*Makefile.am:}; ln=${ln%%[!0-9]*}
    line=$(sed -n "${ln}p" "$SOURCE/$f")
    if [ "$f" = src/Makefile.am ]; then
      case "$line" in
        *newuidmap_LDADD*) : ;;
        *) printf '  unit %s: src/Makefile.am:%s is not the link line\n' "$subject" "$ln" >&2
           bad=$((bad + 1)) ;;
      esac
      continue
    fi
    flag=$(printf '%s' "$note" | grep -oE 'WITH_[A-Z_]+|USE_[A-Z_]+|ENABLE_[A-Z_]+' | head -1 || true)
    case "$line" in
      *"$subject"*) : ;;
      *"$flag"*) : ;;
      *) printf '  unit %s: lib/Makefile.am:%s does not name it or %s\n' "$subject" "$ln" "$flag" >&2
         bad=$((bad + 1)) ;;
    esac
  done <"$t/closure.tsv"
  [ "$bad" -eq 0 ]
}
c2_check() { cmp_table_at "$1" C2 closure.tsv && c2_units_check "$1"; }
c2b_check() { cmp_table_at "$1" C2b reconcile.tsv; }
c2c_check() { cmp_table_at "$1" C2c includes.tsv; }
c3_check()  { cmp_table_at "$1" C3 constructs.tsv; }
c3b_check() { cmp_table_at "$1" C3b layouts.tsv; }
c4_check()  { cmp_table_at "$1" C4 calls.tsv; }

c5_check() {
  local t=$1 subject ref anchor text bad=0 path line actual
  while IFS=$'\t' read -r subject ref anchor text _; do
    [ "$subject" = subject ] && continue
    if ! resolve_ref "${ref%% *}" "$t"; then
      printf '  gap %s: inventory reference does not resolve: %s\n' "$subject" "${ref%% *}" >&2
      bad=$((bad + 1))
    fi
    path=${anchor%:*}; line=${anchor##*:}
    if [ ! -f "$repo_root/$path" ]; then
      printf '  gap anchor absent: %s\n' "$path" >&2; bad=$((bad + 1)); continue
    fi
    actual=$(sed -n "${line}p" "$repo_root/$path")
    case "$actual" in
      *"$text"*) : ;;
      *) printf '  gap anchor %s does not contain %s\n' "$anchor" "$text" >&2; bad=$((bad + 1)) ;;
    esac
  done <"$t/gaps.tsv"
  [ "$bad" -eq 0 ]
}

c7_check() {
  local t=$1 bad=0 kind subject anchor why disp close
  [ "$(table_rows "$t/unsupported.tsv")" -gt 0 ] || { printf '  unsupported list is empty\n' >&2; bad=$((bad + 1)); }
  if ! diff -q <(tail -n +2 "$t/unsupported.tsv" | sort -t$'\t' -k1,1 -k2,2) \
               <(tail -n +2 "$t/unsupported.tsv") >/dev/null; then
    printf '  unsupported list is not sorted\n' >&2; bad=$((bad + 1))
  fi
  while IFS=$'\t' read -r kind subject anchor why disp close; do
    [ "$kind" = kind ] && continue
    case "$disp" in
      'day-one unsupported'|'off-profile'|'deferred to a later item') : ;;
      *) printf '  unsupported %s: bad disposition %s\n' "$subject" "$disp" >&2; bad=$((bad + 1)) ;;
    esac
    [ -n "$close" ] || { printf '  unsupported %s: no closing item\n' "$subject" >&2; bad=$((bad + 1)); }
    resolve_ref "${anchor%% *}" "$t" || {
      printf '  unsupported %s: anchor does not resolve: %s\n' "$subject" "${anchor%% *}" >&2
      bad=$((bad + 1))
    }
    if [ "$disp" = off-profile ] && { [ "$kind" = unit ] || [ "$kind" = 'profile feature' ]; }; then
      case "$subject $anchor $why" in
        *WITH_*|*USE_*|*ENABLE_*|*.c*) : ;;
        *) printf '  off-profile %s: names no flag or unit\n' "$subject" >&2; bad=$((bad + 1)) ;;
      esac
    fi
  done <"$t/unsupported.tsv"
  # Every external or builtin symbol has exactly one extern row.
  while IFS=$'\t' read -r sym cls _; do
    [ "$sym" = symbol ] && continue
    case "$cls" in external|extern-project) : ;; *) continue ;; esac
    n=$(awk -F'\t' -v s="$sym" 'NR > 1 && $1 == "extern" && $2 == s { c++ } END { print c + 0 }' "$t/unsupported.tsv")
    [ "$n" -eq 1 ] || { printf '  external %s has %s unsupported rows\n' "$sym" "$n" >&2; bad=$((bad + 1)); }
  done <"$t/calls.tsv"
  # Every non-admitted closure unit has one unit row.
  while IFS=$'\t' read -r kind subject _; do
    [ "$kind" = unit ] || continue
    n=$(awk -F'\t' -v s="$subject" 'NR > 1 && $1 == "unit" && $2 == s { c++ } END { print c + 0 }' "$t/unsupported.tsv")
    [ "$n" -eq 1 ] || { printf '  unit %s has %s unsupported rows\n' "$subject" "$n" >&2; bad=$((bad + 1)); }
  done <"$t/closure.tsv"
  # Every non-covered gap has one unsupported row with the same subject.
  while IFS=$'\t' read -r subject _ _ _ _ disp _; do
    [ "$subject" = subject ] && continue
    [ "$disp" = covered ] && continue
    n=$(awk -F'\t' -v s="$subject" 'NR > 1 && $2 == s { c++ } END { print c + 0 }' "$t/unsupported.tsv")
    [ "$n" -ge 1 ] || { printf '  gap %s has no unsupported row\n' "$subject" >&2; bad=$((bad + 1)); }
  done <"$t/gaps.tsv"
  [ "$bad" -eq 0 ]
}

c8_check() {
  local t=$1
  python3 - "$t" <<'PY'
import sys
t = sys.argv[1]
rows = []
for line in open(t + '/target.tsv'):
    f = line.rstrip('\n').split('\t')
    if f[0] == 'kind':
        continue
    rows.append(f)
universe = set()
for line in open(t + '/closure.tsv'):
    f = line.rstrip('\n').split('\t')
    if f[0] == 'tu':
        universe.add(('tu', f[1]))
    elif f[0] == 'library':
        universe.add(('library', f[1]))
    elif f[0] == 'unit':
        universe.add(('unit', f[1]))
for line in open(t + '/calls.tsv'):
    f = line.rstrip('\n').split('\t')
    if f[0] == 'symbol':
        continue
    universe.add(('extern', f[0]))
keys = [(f[0], f[1]) for f in rows]
bad = 0
seen = set()
for k in keys:
    if k in seen:
        print('  target duplicates %s' % (k,), file=sys.stderr); bad += 1
    seen.add(k)
for k in sorted(universe - seen):
    print('  target misses %s' % (k,), file=sys.stderr); bad += 1
for k in sorted(seen - universe):
    print('  target has extra subject %s' % (k,), file=sys.stderr); bad += 1
for f in rows:
    if f[3] not in ('admit', 'off-profile'):
        print('  target disposition %s for %s' % (f[3], f[1]), file=sys.stderr); bad += 1
sys.exit(1 if bad else 0)
PY
}

c9_check() {
  local t=$1 page=$2 name want_hash want_rows line page_ok=1
  [ -f "$page" ] || { printf '  study page missing: %s\n' "$page" >&2; return 1; }
  for name in profile.tsv closure.tsv reconcile.tsv constructs.tsv layouts.tsv calls.tsv; do
    want_hash=$(sha256sum "$t/$name" | cut -d' ' -f1)
    want_rows=$(table_rows "$t/$name")
    line=$(grep -m1 -F "<!-- generated: $name" "$page" || true)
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
  [ "$page_ok" -eq 1 ]
}

c10_check() {
  local out
  [ -f "$repo_root/c/newuidmap/pin_contract.sh" ] || { printf '  c/newuidmap/pin_contract.sh missing\n' >&2; return 1; }
  out=$(bash "$repo_root/c/newuidmap/pin_contract.sh" --source "$SOURCE" 2>&1 | tail -1)
  [ "$out" = "15 passed, 0 failed" ] || { printf '  pin contract ended: %s\n' "$out" >&2; return 1; }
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

if [ "$UPDATE_PAGE" -eq 1 ]; then
  [ -f "$PAGE" ] || { printf '%s: page missing: %s\n' "$PROG" "$PAGE" >&2; exit 2; }
  python3 - "$TABLES" "$PAGE" <<'PY'
import hashlib, re, sys
tables, page = sys.argv[1], sys.argv[2]
text = open(page).read()
for name in ('profile.tsv', 'closure.tsv', 'reconcile.tsv',
             'constructs.tsv', 'layouts.tsv', 'calls.tsv'):
    data = open(tables + '/' + name, 'rb').read()
    digest = hashlib.sha256(data).hexdigest()
    rows = data.count(b'\n') - 1
    pat = re.compile(r'<!-- generated: ' + re.escape(name) + r'[^>]*-->')
    line = '<!-- generated: %s sha256=%s rows=%d -->' % (name, digest, rows)
    if pat.search(text):
        text = pat.sub(line, text, count=1)
    else:
        sys.stderr.write('no generated line for %s\n' % name)
        sys.exit(1)
open(page, 'w').write(text)
PY
  printf 'updated page digest lines from %s\n' "$TABLES"
fi

if ! recompute; then
  fail R0 "recomputation failed (see above)"
  printf '%d passed, %d failed\n' "$PASS" "$FAIL"
  exit 1
fi

report() {
  local id=$1 desc=$2
  shift 2
  if "$@"; then pass "$id" "$desc"; else fail "$id" "$desc"; fi
}

report C1 "every declared and tool profile row matches the built profile" c1_check "$TABLES"
if [ "$RECORDED_HOST" -eq 1 ]; then
  report C1b "recorded-host profile rows and config.h digest match" c1b_check "$TABLES"
else
  printf 'SKIP C1b recorded-host rows and config.h digest not asserted\n'
fi
report C2 "closure.tsv byte-identical ($(table_rows "$TABLES/closure.tsv") rows) and each excluded unit names its Makefile.am line" c2_check "$TABLES"
report C2b "reconcile.tsv byte-identical ($(table_rows "$TABLES/reconcile.tsv") rows)" c2b_check "$TABLES"
report C2c "includes.tsv byte-identical ($(table_rows "$TABLES/includes.tsv") rows)" c2c_check "$TABLES"
report C3 "constructs.tsv byte-identical ($(table_rows "$TABLES/constructs.tsv") rows)" c3_check "$TABLES"
report C3b "layouts.tsv byte-identical ($(table_rows "$TABLES/layouts.tsv") rows)" c3b_check "$TABLES"
report C4 "calls.tsv byte-identical ($(table_rows "$TABLES/calls.tsv") rows)" c4_check "$TABLES"
report C5 "every gap anchor and inventory reference resolves" c5_check "$TABLES"
report C7 "unsupported list is sorted, complete and anchored ($(table_rows "$TABLES/unsupported.tsv") rows)" c7_check "$TABLES"
report C8 "R4 target covers the closure and call universe exactly ($(table_rows "$TABLES/target.tsv") rows)" c8_check "$TABLES"
report C9 "page digest lines match the committed tables" c9_check "$TABLES" "$PAGE"
report C10 "pin contract still ends 15 passed, 0 failed" c10_check

# ---- mutation controls (self-test) ----------------------------------------

mut_dir() {
  local d=$TMP/mut.$1
  rm -rf "$d"; mkdir -p "$d"; cp "$TABLES"/*.tsv "$d"/
  printf '%s' "$d"
}

  mut_py() {
    local file=$1 expr=$2
    python3 - "$file" "$expr" <<'PY'
import sys
path, expr = sys.argv[1], sys.argv[2]
expr = expr.replace('\\t', '\t')
kind, arg = expr.split(':', 1)
lines = open(path).read().splitlines(True)
if kind == 'drop':
    for i, l in enumerate(lines):
        if i and arg in l:
            del lines[i]; break
elif kind == 'dup':
    for i, l in enumerate(lines):
        if i and arg in l:
            lines.append(l); break
elif kind == 'edit':
    old, new = arg.split('=', 1)
    for i, l in enumerate(lines):
        if i and old in l:
            lines[i] = l.replace(old, new, 1); break
open(path, 'w').writelines(lines)
PY
}

expect_flip() {
  local id=$1 desc=$2
  shift 2
  if "$@" >/dev/null 2>&1; then
    fail "$id" "mutation did not flip $desc"
  else
    pass "$id" "mutation flips $desc"
  fi
}

if [ "$SELF_TEST" -eq 1 ]; then
  d=$(mut_dir c1);  mut_py "$d/profile.tsv" 'edit:\tENABLE_SUBIDS\t1\t=\tENABLE_SUBIDS\t2\t'
  expect_flip M1 "C1" c1_check "$d"
  d=$(mut_dir c1b); mut_py "$d/profile.tsv" 'edit:command\tmake-lib\t=command\tmake-other\t'
  if [ "$RECORDED_HOST" -eq 1 ]; then
    expect_flip M1b "C1b" c1b_check "$d"
  fi
  d=$(mut_dir c2);  mut_py "$d/closure.tsv" 'drop:tu\tget_pid'
  expect_flip M2 "C2" c2_check "$d"
  d=$(mut_dir c2u); mut_py "$d/closure.tsv" 'edit:(src/Makefile.am:92)=(src/Makefile.am:93)'
  expect_flip M2b "C2 citation" c2_units_check "$d"
  d=$(mut_dir c2b); mut_py "$d/reconcile.tsv" 'edit:\tincluded header\t=\tnot linked\t'
  expect_flip M3 "C2b" c2b_check "$d"
  d=$(mut_dir c2c); mut_py "$d/includes.tsv" 'drop:lib/'
  expect_flip M3b "C2c" c2c_check "$d"
  d=$(mut_dir c3);  mut_py "$d/constructs.tsv" 'drop:stmt-expr\t'
  expect_flip M4 "C3" c3_check "$d"
  d=$(mut_dir c3b); mut_py "$d/layouts.tsv" 'edit:\tline\t0\t=\tline\t8\t'
  expect_flip M5 "C3b" c3b_check "$d"
  d=$(mut_dir c4);  mut_py "$d/calls.tsv" 'edit:\tfd/file\t=\talloc\t'
  expect_flip M6 "C4" c4_check "$d"
  d=$(mut_dir c5);  mut_py "$d/gaps.tsv" 'edit:plain or signed char is outside the source subset=no such rule text'
  expect_flip M7 "C5" c5_check "$d"
  d=$(mut_dir c5b); mut_py "$d/gaps.tsv" 'edit:constructs.tsv:varargs-fn=constructs.tsv:no-such-kind'
  expect_flip M7b "C5 reference" c5_check "$d"
  d=$(mut_dir c7a); mut_py "$d/unsupported.tsv" 'drop:unit\tutmp.c'
  expect_flip M8 "C7 coverage" c7_check "$d"
  d=$(mut_dir c7b); mut_py "$d/unsupported.tsv" 'dup:extern\t__assert_fail'
  expect_flip M9 "C7 duplicate" c7_check "$d"
  d=$(mut_dir c8);  mut_py "$d/target.tsv" 'drop:tu\tget_pid'
  expect_flip M10 "C8" c8_check "$d"
  d=$(mut_dir c9);  cp "$PAGE" "$d/page.md"
  python3 - "$d/page.md" "$TABLES/profile.tsv" <<'PY'
import hashlib, re, sys
page, table = sys.argv[1:3]
data = open(table, 'rb').read()
good = hashlib.sha256(data).hexdigest()
text = open(page).read()
text = re.sub(r'(<!-- generated: profile\.tsv sha256=)[0-9a-f]+', r'\g<1>' + '0' * 64, text, count=1)
open(page, 'w').write(text)
PY
  expect_flip M11 "C9" c9_check "$d" "$d/page.md"
fi

printf '%d passed, %d failed\n' "$PASS" "$FAIL"
[ "$FAIL" -eq 0 ] || exit 1
exit 0
