#!/usr/bin/env bash
#
# Inventory the Clang AST of the built newuidmap link closure, and reconcile
# the pinned source closure against that link.
#
# Usage: bash c/newuidmap/admission/inventory.sh --source DIR --build DIR \
#          [--out DIR] [--roles FILE]
#
#   --source DIR   shadow-utils tree at the pinned commit (pristine)
#   --build DIR    the directory build.sh configured and built
#   --out DIR      table output directory (default: the build directory)
#   --roles FILE   symbol-to-role allowlist (default: roles.tsv beside this
#                  script)
#
# Preprocessing uses the build's own gcc command line, so the profile's
# compiler branches (typeof, [[gnu::malloc]]) are the built ones.  Clang only
# parses the preprocessed text; its own predefined macros select nothing.
# Two shims make gcc-preprocessed glibc text parseable by Clang, and both are
# recorded on the page: GCC's _FloatN/_FloatNx spellings become their C
# equivalents (no project type uses them), and Clang is told the C23 language
# mode the build's gcc default selected.
#
# Writes, under --out:
#   constructs.tsv  kind, subject, detail, units, anchor, count
#   layouts.tsv     record, kind, size, align, field, offset, type, bit, width
#   calls.tsv       symbol, class, role, declaring_header, units, calls, anchor
#   reconcile.tsv   path, state, reason
#   includes.tsv    path, unit  (project headers each unit really included)
#
# Exit status: 0 when every table was produced and every external symbol has a
# role, 1 when a step failed or a symbol is unclassified, 2 on a usage error.

set -uo pipefail
export LC_ALL=C
export TZ=UTC

PROG=admission/inventory.sh
script_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P) || exit 2
ROLES_DEFAULT=$script_dir/roles.tsv

usage() {
  cat <<'EOF'
usage: bash c/newuidmap/admission/inventory.sh --source DIR --build DIR [--out DIR] [--roles FILE]
  --source DIR   shadow-utils tree at the pinned commit
  --build DIR    configured build directory from build.sh
  --out DIR      table output directory (default: the build directory)
  --roles FILE   symbol-to-role allowlist (default: roles.tsv beside the script)
EOF
}

die_usage() { printf '%s: %s\n' "$PROG" "$1" >&2; usage >&2; exit 2; }
die() { printf '%s: %s\n' "$PROG" "$1" >&2; exit 1; }

SOURCE= BUILD= OUT= ROLES=
while [ $# -gt 0 ]; do
  case "$1" in
    --help|-h) usage; exit 0 ;;
    --source) [ $# -ge 2 ] || die_usage "missing value for --source"; SOURCE=$2; shift 2 ;;
    --build)  [ $# -ge 2 ] || die_usage "missing value for --build"; BUILD=$2; shift 2 ;;
    --out)    [ $# -ge 2 ] || die_usage "missing value for --out"; OUT=$2; shift 2 ;;
    --roles)  [ $# -ge 2 ] || die_usage "missing value for --roles"; ROLES=$2; shift 2 ;;
    --) shift; [ $# -eq 0 ] || die_usage "unexpected argument: $1" ;;
    -*) die_usage "unknown option: $1" ;;
    *) die_usage "unexpected argument: $1" ;;
  esac
done
[ -n "$SOURCE" ] || die_usage "--source DIR is required"
[ -n "$BUILD" ] || die_usage "--build DIR is required"
[ -d "$SOURCE" ] || die_usage "source directory not found: $SOURCE"
[ -f "$BUILD/config.h" ] || die_usage "no config.h in --build: $BUILD"
[ -x "$BUILD/src/newuidmap" ] || die_usage "no built newuidmap in --build: $BUILD"
SOURCE=$(CDPATH= cd -- "$SOURCE" && pwd -P) || die_usage "cannot resolve --source"
BUILD=$(CDPATH= cd -- "$BUILD" && pwd -P) || die_usage "cannot resolve --build"
OUT=${OUT:-$BUILD}
mkdir -p -- "$OUT" || die "cannot create --out: $OUT"
OUT=$(CDPATH= cd -- "$OUT" && pwd -P) || die_usage "cannot resolve --out"
ROLES=${ROLES:-$ROLES_DEFAULT}
[ -f "$ROLES" ] || die "no role allowlist: $ROLES"
for t in gcc clang make python3; do
  command -v "$t" >/dev/null 2>&1 || die "required tool not on PATH: $t"
done

WORK=$BUILD/admission
mkdir -p -- "$WORK/pp" "$WORK/ast" "$WORK/layout" || die "cannot create $WORK"
CRYPT_INC=
for f in ${CPPFLAGS:-}; do
  case "$f" in -I*) CRYPT_INC=${f#-I}; break ;; esac
done
LIB_FLAGS=(-I"$BUILD/lib" -I"$SOURCE/lib" -I"$BUILD" -I"$SOURCE" -g -O2)
SRC_FLAGS=(-DHAVE_CONFIG_H -I"$BUILD/src" -I"$SOURCE/src" -I"$BUILD" -I"$SOURCE/lib" -I"$SOURCE" -g -O2)
if [ -n "$CRYPT_INC" ]; then
  LIB_FLAGS+=(-I"$CRYPT_INC")
  SRC_FLAGS+=(-I"$CRYPT_INC")
fi

# 1. The archive members the link pulled, and their source paths, plus the
#    program's own object.
awk '/^Archive member included/{f=1;next} /^Merging object attributes/{f=0} f' "$BUILD/newuidmap.map" |
  sed -n 's|^\.\./lib/\.libs/libshadow\.a(\(libshadow_la-[^)]*\.o\))$|\1|p' |
  while read -r member; do
    base=${member#libshadow_la-}; base=${base%.o}
    path=$(find "$SOURCE/lib" -name "$base.c" -type f | head -1)
    [ -n "$path" ] || { echo "unmapped archive member: $member" >&2; exit 1; }
    printf '%s\t%s\n' "$base" "${path#"$SOURCE"/}"
  done >"$WORK/members.tsv" || die "cannot map the archive members"
[ -s "$WORK/members.tsv" ] || die "the linker map named no libshadow member"
printf 'newuidmap\tsrc/newuidmap.c\n' >>"$WORK/members.tsv"

# 2. Preprocess each linked unit with the build's flags.
while IFS=$'\t' read -r name path; do
  if [ "$name" = newuidmap ]; then
    gcc "${SRC_FLAGS[@]}" -E "$SOURCE/$path" -o "$WORK/pp/$name.i" \
      2>"$WORK/pp/$name.err" || die "preprocessing failed: $path"
  else
    gcc "${LIB_FLAGS[@]}" -E "$SOURCE/$path" -o "$WORK/pp/$name.i" \
      2>"$WORK/pp/$name.err" || die "preprocessing failed: $path"
  fi
done <"$WORK/members.tsv"

# 3. Clang parses the preprocessed text: the text AST carries presumed
#    locations, and the layout dump carries the LP64 offsets.
for i in "$WORK/pp"/*.i; do
  n=$(basename "$i" .i)
  sed -E 's/\b_Float32x\b/double/g; s/\b_Float64x\b/long double/g;
          s/\b_Float128x\b/long double/g; s/\b_Float32\b/float/g;
          s/\b_Float64\b/double/g; s/\b_Float128\b/long double/g' \
    "$i" >"$WORK/pp/$n.fixed.i"
  clang -x c -std=gnu2x -fsyntax-only -Xclang -ast-dump \
    "$WORK/pp/$n.fixed.i" >"$WORK/ast/$n.ast.txt" 2>"$WORK/ast/$n.err"
  clang -x c -std=gnu2x -fsyntax-only -Xclang -fdump-record-layouts-complete \
    "$WORK/pp/$n.fixed.i" >"$WORK/layout/$n.layout.txt" 2>/dev/null
done

# 4. Project headers each linked unit really included, from the line markers.
python3 - "$WORK" "$SOURCE" >"$OUT/includes.tsv" <<'PY' || die "includes extraction failed"
import sys, os, re, glob
work, src = sys.argv[1], os.path.realpath(sys.argv[2]) + '/'
print('path\tunit')
for i in sorted(glob.glob(work + '/pp/*.i')):
    if i.endswith('.fixed.i'):
        continue
    n = os.path.basename(i)[:-2]
    seen = set()
    for line in open(i, encoding='utf-8', errors='replace'):
        m = re.match(r'^#\s+\d+\s+"([^"]+)"', line)
        if m:
            f = m.group(1)
            if f.startswith(src):
                seen.add(f[len(src):])
    for p in sorted(seen):
        print('%s\t%s' % (p, n))
PY

# 5. The AST walker: construct rows (C), definitions (D) and calls (X).
cat >"$WORK/invtext.py" <<'PY'
import re, sys, os, collections

srcroot, unit, path = sys.argv[1], sys.argv[2], sys.argv[3]
buildroot = sys.argv[4]
srcdir = os.path.realpath(srcroot) + '/'
builddir = os.path.realpath(buildroot) + '/'
LINE = re.compile(r'^([|`\- ]*)([A-Z][A-Za-z]*) ')
LOC = re.compile(r'<([^<>]*)>')
QELEM = re.compile(r"([A-Za-z_]\w*) '([^']*)'")

rows = collections.Counter()
decls = []
declfile = {}
cur_file = None
cur_line = None
stack = []

def rel(f):
    if not f or not os.path.isabs(f):
        return None
    f = os.path.realpath(f)
    if f.startswith(srcdir):
        return f[len(srcdir):]
    if f.startswith(builddir):
        # A header configure generates from a pinned template (for example
        # libsubid/subid.h from libsubid/subid.h.in) is part of the compiled
        # unit.  Its anchor is the build-relative generated path, the same
        # form normdecl uses for a declaring header.
        return 'generated/' + f[len(builddir):]
    return None

def parse_loc(line):
    global cur_file, cur_line
    m = LOC.search(line)
    if not m:
        return None
    content = m.group(1)
    if content in ('built-in', 'invalid sloc') or content.startswith('scratch space'):
        return None
    first = content.split(',')[0].strip()
    mc = re.match(r'^col:(\d+)$', first)
    if mc:
        r = rel(cur_file) if cur_file else None
        return ('%s:%d' % (r, cur_line)) if (r and cur_line) else None
    mm = re.match(r'^(.*):(\d+):(\d+)$', first)
    if not mm:
        return None
    f, ln = mm.group(1), int(mm.group(2))
    if f == 'line':
        cur_line = ln
    elif f == 'col':
        pass
    elif f.startswith('/'):
        cur_file = f
        cur_line = ln
    else:
        return None
    r = rel(cur_file) if cur_file else None
    return ('%s:%d' % (r, cur_line)) if (r and cur_line) else None

def enclosing(kind):
    for _, k, n in reversed(stack):
        if k == kind:
            return n
    return '-'

def add(cat, subj, anchor):
    if anchor:
        rows[(cat, subj.replace('\t', ' '), unit, anchor)] += 1

lines = open(path, encoding='utf-8', errors='replace').read().splitlines()
calls = []
for idx, line in enumerate(lines):
    m = LINE.match(line)
    if not m:
        continue
    depth = len(m.group(1))
    kind = m.group(2)
    while stack and stack[-1][0] >= depth:
        stack.pop()
    anchor = parse_loc(line)
    q = QELEM.findall(line)
    name = q[-1][0] if q else None
    qtype = q[-1][1] if q else ''
    if kind == 'FunctionDecl' and name:
        declfile.setdefault(name, '-' if 'built-in' in line or not LOC.search(line) else cur_file)
        if anchor:
            for j in range(idx + 1, min(idx + 8, len(lines))):
                mm = LINE.match(lines[j])
                if not mm:
                    continue
                if len(mm.group(1)) <= depth:
                    break
                if mm.group(2) == 'CompoundStmt':
                    decls.append((name, anchor))
                    break
    if anchor:
        if kind == 'RecordDecl':
            mm = re.search(r'\b(union|struct)\s+([A-Za-z_]\w*)\s+definition\b', line) \
                 or re.search(r'\b(union|struct)\s+definition\b', line)
            if mm:
                if mm.lastindex == 2:
                    add('union' if mm.group(1) == 'union' else 'struct-def', mm.group(2), anchor)
                else:
                    add('union' if mm.group(1) == 'union' else 'struct-def',
                        '(anonymous in %s)' % enclosing('RecordDecl'), anchor)
        elif kind == 'FieldDecl':
            if re.search(r"'[^']*:\d+'", line) and name:
                add('bitfield', enclosing('RecordDecl') + '.' + name, anchor)
            if '(*' in qtype:
                add('function-pointer', 'FieldDecl %s' % (name or '-'), anchor)
        elif kind == 'EnumDecl':
            tail = line.split('>')[-1].strip()
            mm = re.search(r'([A-Za-z_]\w*)\s*$', tail)
            if mm and mm.group(1) not in ('enum', 'definition'):
                add('enum', mm.group(1), anchor)
        elif kind == 'EnumConstantDecl' and name:
            add('enum-constant', enclosing('EnumDecl') + '.' + name, anchor)
        elif kind in ('TypedefDecl', 'VarDecl', 'ParmVarDecl') and '(*' in qtype:
            add('function-pointer', '%s %s' % (kind, name or '-'), anchor)
        elif kind == 'FunctionDecl' and '...' in qtype:
            add('varargs-fn', name or '-', anchor)
            if re.search(r'\binline\b', line):
                add('inline-def', name or '-', anchor)
        elif kind == 'FunctionDecl' and re.search(r'\binline\b', line):
            add('inline-def', name or '-', anchor)
        elif kind == 'VAArgExpr':
            add('va-arg', enclosing('FunctionDecl'), anchor)
        elif kind == 'CompoundLiteralExpr':
            add('compound-literal', qtype, anchor)
        elif kind == 'StmtExpr':
            add('stmt-expr', enclosing('FunctionDecl'), anchor)
        elif kind == 'GenericSelectionExpr':
            add('generic-selection', enclosing('FunctionDecl'), anchor)
        elif kind in ('TypeOfExprType', 'TypeOfType'):
            add('typeof-node', kind, anchor)
        elif kind == 'DesignatedInitExpr':
            add('designated-init', enclosing('FunctionDecl'), anchor)
        elif kind == 'InitListExpr':
            add('init-list', qtype, anchor)
        elif kind == 'SwitchStmt':
            add('switch', enclosing('FunctionDecl'), anchor)
        elif kind == 'GotoStmt':
            add('goto', enclosing('FunctionDecl'), anchor)
        elif kind == 'LabelStmt':
            mm = re.search(r"'([A-Za-z_]\w*)'", line)
            add('label', mm.group(1) if mm else '-', anchor)
        elif kind == 'BreakStmt':
            add('break', enclosing('FunctionDecl'), anchor)
        elif kind == 'ContinueStmt':
            add('continue', enclosing('FunctionDecl'), anchor)
        elif kind == 'AtomicExpr':
            add('atomic-expr', enclosing('FunctionDecl'), anchor)
        elif kind in ('GCCAsmStmt', 'MSAsmStmt'):
            add('asm', enclosing('FunctionDecl'), anchor)
        elif kind == 'StaticAssertDecl':
            add('static-assert', enclosing('FunctionDecl'), anchor)
        elif kind == 'ParmVarDecl' and 'restrict' in qtype:
            add('restrict', enclosing('FunctionDecl') + '.' + (name or '-'), anchor)
        elif kind == 'ParmVarDecl' and '[' in qtype:
            add('array-param', enclosing('FunctionDecl') + '.' + (name or '-') + ' ' + qtype, anchor)
        elif kind == 'StringLiteral':
            add('string-literal', enclosing('FunctionDecl'), anchor)
        elif kind == 'ImplicitCastExpr':
            mm = re.search(r'<([A-Za-z]+)>$', line)
            add('implicit-cast', mm.group(1) if mm else qtype, anchor)
        elif kind == 'CStyleCastExpr':
            add('cstyle-cast', qtype, anchor)
        elif kind == 'MemberExpr':
            add('member-arrow' if re.search(r'\s->[A-Za-z_]', line) else 'member-dot',
                enclosing('FunctionDecl'), anchor)
        elif kind == 'CompoundAssignOperator':
            add('compound-assign', qtype, anchor)
        elif kind == 'VariableArrayType':
            add('vla', enclosing('FunctionDecl'), anchor)
        if 'typeof' in qtype and kind in ('TypedefDecl', 'VarDecl', 'FieldDecl', 'ParmVarDecl'):
            add('typeof-decl', '%s %s' % (kind, name or '-'), anchor)
        if kind.endswith('Attr'):
            add('attribute', kind + ':' + enclosing('FunctionDecl'), anchor)
    if kind == 'CallExpr':
        callee = None
        ckind = None
        for j in range(idx + 1, min(idx + 10, len(lines))):
            mm = LINE.match(lines[j])
            if not mm:
                continue
            if len(mm.group(1)) <= depth:
                break
            k2 = mm.group(2)
            if k2 == 'DeclRefExpr':
                if ' Function ' in lines[j]:
                    ckind = 'Function'
                elif ' Var ' in lines[j]:
                    ckind = 'Var'
                r2 = re.search(r"(?:Function|Var) 0x[0-9a-f]+ '([^']*)'", lines[j])
                if r2:
                    callee = r2.group(1)
                else:
                    q2 = QELEM.findall(lines[j])
                    callee = q2[-1][0] if q2 else None
                break
            if k2 in ('CallExpr', 'CXXMemberCallExpr'):
                break
        if anchor:
            calls.append((callee or '-', ckind or '-', unit, anchor))
    stack.append((depth, kind, name or '-'))

for (cat, subj, u, anchor), c in sorted(rows.items()):
    print('C\t%s\t%s\t%s\t%s\t%d' % (cat, subj, u, anchor, c))
for name, anchor in sorted(set(decls)):
    print('D\t%s\t%s\t%s\t-' % (name, unit, anchor))
for callee, ckind, u, anchor in sorted(calls):
    df = declfile.get(callee) or '-'
    print('X\t%s\t%s\t%s\t%s\t%s' % (callee, ckind, df, u, anchor))
PY

: >"$WORK/raw.tsv"
while IFS=$'\t' read -r name path; do
  python3 "$WORK/invtext.py" "$SOURCE" "$name" "$WORK/ast/$name.ast.txt" "$BUILD" \
    >>"$WORK/raw.tsv" || die "AST walk failed: $name"
done <"$WORK/members.tsv"

# 6. The functions the closure itself defines, then constructs.tsv and
#    calls.tsv.
awk -F'\t' '$1=="D"{print $2}' "$WORK/raw.tsv" | sort -u >"$WORK/defined.txt"
python3 - "$WORK" "$OUT" "$ROLES" "$SOURCE" "$BUILD" <<'PY' || die "table aggregation failed"
import sys, os, re, collections
work, out, roles_path = sys.argv[1], sys.argv[2], sys.argv[3]
srcroot, buildroot = os.path.realpath(sys.argv[4]), os.path.realpath(sys.argv[5])
roles = {}
for line in open(roles_path, encoding='utf-8'):
    line = line.rstrip('\n')
    if not line or line.startswith('#'):
        continue
    f = line.split('\t')
    if len(f) >= 2 and f[0] != 'symbol':
        roles[f[0]] = f[1]

def normdecl(f):
    if not f or f == '-':
        return '-'
    f = os.path.realpath(f)
    if f.startswith(srcroot + '/'):
        return f[len(srcroot) + 1:]
    if f.startswith(buildroot + '/'):
        return 'generated/' + f[len(buildroot) + 1:]
    m = re.match(r'^/nix/store/[^/]+/include/(.*)$', f)
    if m:
        return '<' + m.group(1) + '>'
    return '<system>'

defined = {l.strip() for l in open(os.path.join(work, 'defined.txt')) if l.strip()}
calls = collections.Counter()
cunits = collections.defaultdict(set)
canchor = {}
unclassified = set()
for line in open(os.path.join(work, 'raw.tsv'), encoding='utf-8'):
    f = line.rstrip('\n').split('\t')
    if not f or f[0] != 'X' or len(f) < 6:
        continue
    _, sym, ckind, decl, unit, anchor = f[:6]
    if sym == '-':
        continue
    decl = normdecl(decl)
    if ckind == 'Var' or decl == '-':
        cls = 'indirect'
    elif sym in defined:
        cls = 'internal'
    elif decl.startswith('<'):
        cls = 'external'
    else:
        cls = 'extern-project'
    role = roles.get(sym)
    if role is None:
        if cls == 'indirect':
            role = 'indirect-call'
        elif cls == 'internal':
            role = 'closure'
        else:
            role = 'unclassified'
            if cls != 'internal':
                unclassified.add(sym)
    key = (sym, cls, role, decl)
    calls[key] += 1
    cunits[key].add(unit)
    canchor.setdefault(key, anchor)

with open(os.path.join(out, 'calls.tsv'), 'w') as f:
    print('symbol\tclass\trole\tdeclaring_header\tunits\tcalls\tanchor', file=f)
    for k in sorted(calls):
        print('%s\t%s\t%s\t%s\t%d\t%d\t%s' % (
            k[0], k[1], k[2], k[3], len(cunits[k]), calls[k], canchor[k]), file=f)
if unclassified:
    for s in sorted(unclassified):
        print('inventory.sh: unclassified external symbol: %s' % s, file=sys.stderr)
    sys.exit(1)

CHUNK = {'implicit-cast', 'cstyle-cast', 'member-arrow', 'member-dot',
         'string-literal', 'attribute', 'init-list'}
agg = collections.Counter()
units = collections.defaultdict(set)
for line in open(os.path.join(work, 'raw.tsv'), encoding='utf-8'):
    f = line.rstrip('\n').split('\t')
    if not f or f[0] != 'C' or len(f) < 6:
        continue
    _, kind, subj, unit, anchor, count = f[:6]
    key = (kind, subj, '-', '-' if kind in CHUNK else anchor)
    agg[key] += int(count)
    units[key].add(unit)

def order(k):
    return (k[0], k[1], k[2], k[3])

with open(os.path.join(out, 'constructs.tsv'), 'w') as f:
    print('kind\tsubject\tdetail\tunits\tanchor\tcount', file=f)
    for k in sorted(agg, key=order):
        print('%s\t%s\t%s\t%d\t%s\t%d' % (k[0], k[1], k[2], len(units[k]), k[3], agg[k]), file=f)
PY

# 7. layouts.tsv: project records and their field offsets; then the bitfield
#    rows, which are a layout fact (Clang's text AST does not mark FieldDecl).
python3 - "$WORK" "$OUT" <<'PY' || die "layout extraction failed"
import sys, os, re, collections
work, out = sys.argv[1], sys.argv[2]

def blocks(fn):
    text = open(fn, encoding='utf-8', errors='replace').read().splitlines()
    i = 0
    while i < len(text):
        if not text[i].startswith('*** Dumping AST Record Layout'):
            i += 1
            continue
        j = i + 1
        while j < len(text) and text[j].strip():
            j += 1
        yield text[i + 1:j]
        i = j

proj = set()
for line in open(os.path.join(out, 'constructs.tsv'), encoding='utf-8').read().splitlines()[1:]:
    f = line.split('\t')
    if f[0] == 'struct-def' and not f[1].startswith('(anonymous'):
        proj.add(f[1])

rows = []
seen = set()
for fn in sorted(os.listdir(os.path.join(work, 'layout'))):
    for block in blocks(os.path.join(work, 'layout', fn)):
        if not block:
            continue
        m = re.match(r'\s*(\d+) \| (struct|union) ([A-Za-z_]\w*)\s*$', block[0])
        if not m:
            continue
        rec, kind = m.group(3), m.group(2)
        if rec not in proj:
            continue
        size = align = ''
        body = []
        for ln in block:
            mm = re.search(r'sizeof=(\d+), align=(\d+)', ln)
            if mm:
                size, align = mm.group(1), mm.group(2)
                continue
            fm = re.match(r'\s*(\d+)(?::(\d+)-(\d+))? \|(\s+)(.*)$', ln)
            if not fm:
                continue
            off, lo, hi, sp, rest = fm.groups()
            if len(sp) - 1 != 2:
                continue
            parts = rest.strip().split()
            if not parts:
                continue
            fname, ftype = parts[-1], ' '.join(parts[:-1])
            bit = int(lo) if lo else int(off) * 8
            width = str(int(hi) - int(lo) + 1) if lo else ''
            body.append((fname, off, ftype, str(bit), width))
        key = (rec, kind, size, align, tuple(body))
        if key in seen:
            continue
        seen.add(key)
        rows.append(key)

with open(os.path.join(out, 'layouts.tsv'), 'w') as f:
    print('record\tkind\tsize\talign\tfield\toffset\ttype\tbit\twidth', file=f)
    for rec, kind, size, align, body in sorted(rows):
        for fname, off, ftype, bit, width in body:
            print('%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s' %
                  (rec, kind, size, align, fname, off, ftype, bit, width), file=f)

anchors = {}
lines = open(os.path.join(out, 'constructs.tsv'), encoding='utf-8').read().splitlines()
for line in lines[1:]:
    f = line.split('\t')
    if f[0] in ('struct-def', 'union'):
        anchors.setdefault(f[1], f[4])
bf = set()
for rec, kind, size, align, body in rows:
    for fname, off, ftype, bit, width in body:
        if width:
            bf.add((rec, fname, '%s bits at bit %s' % (width, bit), anchors.get(rec, '-')))
with open(os.path.join(out, 'constructs.tsv'), 'a') as f:
    for rec, fname, detail, anchor in sorted(bf):
        print('bitfield\t%s.%s\t%s\t1\t%s\t1' % (rec, fname, detail, anchor), file=f)
PY
{
  head -1 "$OUT/constructs.tsv"
  tail -n +2 "$OUT/constructs.tsv" | sort -t$'\t' -k1,1 -k2,2 -k4,4 -k5,5
} >"$WORK/constructs.sorted"
mv "$WORK/constructs.sorted" "$OUT/constructs.tsv"

# 8. reconcile.tsv: every pinned path's state against the real link.
PINS=$script_dir/../pins.tsv
[ -f "$PINS" ] || die "no pins.tsv beside the script: $PINS"
python3 - "$PINS" "$OUT" "$WORK" <<'PY' || die "reconcile failed"
import sys, os, collections
pins, out, work = sys.argv[1], sys.argv[2], sys.argv[3]
linked = set()
for line in open(os.path.join(work, 'members.tsv')):
    linked.add(line.rstrip('\n').split('\t')[1])
included = collections.defaultdict(set)
for line in open(os.path.join(out, 'includes.tsv')):
    f = line.rstrip('\n').split('\t')
    if f[0] == 'path':
        continue
    included[f[0]].add(f[1])
rows = []
for line in open(pins, encoding='utf-8'):
    if line.startswith('role\t') or not line.strip():
        continue
    role, path, sha = line.rstrip('\n').split('\t')[:3]
    if path == 'configure.ac':
        state, reason = 'build input', 'read by configure, not a translation unit'
    elif path.endswith('.in'):
        state, reason = 'template', 'generated header source'
    elif path in linked:
        state, reason = 'linked unit', 'archive member pulled by newuidmap'
    elif path in included:
        state, reason = 'included header', 'included by %d linked unit(s)' % len(included[path])
    elif path.endswith('.c'):
        state, reason = 'not linked', 'archive member not pulled'
    else:
        state, reason = 'not included', 'no linked unit includes it'
    rows.append((path, state, reason))
with open(os.path.join(out, 'reconcile.tsv'), 'w') as f:
    print('path\tstate\treason', file=f)
    for r in sorted(rows):
        print('%s\t%s\t%s' % r, file=f)
PY

rows=$(( $(wc -l <"$OUT/constructs.tsv") - 1 ))
layoutrows=$(( $(wc -l <"$OUT/layouts.tsv") - 1 ))
callrows=$(( $(wc -l <"$OUT/calls.tsv") - 1 ))
recrows=$(( $(wc -l <"$OUT/reconcile.tsv") - 1 ))
printf 'inventory.sh: %s construct rows, %s layout rows, %s call rows, %s pinned paths\n' \
  "$rows" "$layoutrows" "$callrows" "$recrows"
