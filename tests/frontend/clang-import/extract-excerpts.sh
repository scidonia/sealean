#!/usr/bin/env bash
# Regenerate the committed AST and layout excerpts under fixtures/.
#
# usage: extract-excerpts.sh --astdir DIR [--layoutdir DIR] [--source DIR]
#                            [--build DIR] [--out DIR]
#
# --astdir names a directory of `<unit>.ast.txt` dumps produced by R0's
# inventory (`c/newuidmap/admission/inventory.sh`), and --layoutdir the matching
# `<unit>.layout.txt` dumps (default: the `layout` directory beside --astdir).
# --source and --build default to "$HOME/shadow-src" and "$HOME/r0-build2", the
# roots those dumps were recorded under; the script rewrites both to the
# synthetic roots /src and /build, so a committed excerpt carries no
# recording-host path. --out defaults to the fixtures directory beside this
# script.
#
# An extracted excerpt is the translation unit's own first line plus a node
# subtree (or a run of subtrees) from one dump. A subtree's first printed
# location is relative to the file the whole dump established earlier, so the
# script rewrites that first endpoint to the resolved absolute path the dump was
# reading; every later relative endpoint inherits it. The extraction is
# therefore byte-faithful modulo the two root substitutions and that one
# absolute anchor.
#
# The crafted excerpts are written, not extracted: nested-project.ast.txt, the
# anonymous-field refusal and its twin, the `typeof` declaration and its plain
# twin, and the two system-typedef fixtures. They are labelled `crafted` in the
# manifest. The `typeof` type spelling is copied from the dump rather than
# retyped.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
astdir=""
layoutdir=""
source_dir="${HOME}/shadow-src"
build_dir="${HOME}/r0-build2"
out="$here/fixtures"

usage() {
  sed -n '2,21p' "$0" | sed 's/^# \{0,1\}//'
}

while [ $# -gt 0 ]; do
  case "$1" in
    --astdir) astdir=${2:?--astdir needs a directory}; shift 2 ;;
    --layoutdir) layoutdir=${2:?--layoutdir needs a directory}; shift 2 ;;
    --source) source_dir=${2:?--source needs a directory}; shift 2 ;;
    --build) build_dir=${2:?--build needs a directory}; shift 2 ;;
    --out) out=${2:?--out needs a directory}; shift 2 ;;
    --help|-h) usage; exit 0 ;;
    *) echo "usage: extract-excerpts.sh --astdir DIR [--layoutdir DIR] [--source DIR] [--build DIR] [--out DIR]" >&2; exit 2 ;;
  esac
done

[ -n "$astdir" ] || { echo "extract-excerpts.sh: --astdir is required" >&2; exit 2; }
layoutdir=${layoutdir:-$(dirname "$astdir")/layout}
src=$(cd "$source_dir" && pwd -P) || exit 2
build=$(cd "$build_dir" && pwd -P) || exit 2
mkdir -p "$out"

# The last line of the subtree that starts at line $2 of file $1.
subtree_end() {
  awk -v start="$2" '
    function depth(s,   n, c) {
      n = 0
      while ((c = substr(s, 1, 1)) == "|" || c == "`" || c == "-" || c == " ") {
        n++
        s = substr(s, 2)
      }
      return n
    }
    NR == start { d = depth($0); next }
    NR > start {
      if (depth($0) <= d) exit
      last = NR
    }
    END { print (last ? last : start) }
  ' "$1"
}

# The absolute file the dump has established at line $2 of file $1.
abs_file_at() {
  awk -v want="$2" '
    {
      s = $0
      while (match(s, /<[^<>]*>/)) {
        g = substr(s, RSTART + 1, RLENGTH - 2)
        m = split(g, parts, ",")
        for (i = 1; i <= m; i++) {
          p = parts[i]
          gsub(/^ +| +$/, "", p)
          if (p ~ /^\//) { last = p; sub(/:[0-9]+:[0-9]+$/, "", last) }
        }
        s = substr(s, RSTART + RLENGTH)
      }
      if (NR == want) { print last; exit }
    }
  ' "$1"
}

# Rewrite the first node line's leading `line:L:C` endpoint to an absolute one,
# so the excerpt establishes the file its later relative endpoints inherit.
anchor_line() {
  awk -v file="$2" '
    {
      if (!done && NR > 1 && match($0, /<line:[0-9]+:[0-9]+/)) {
        seg = substr($0, RSTART + 6, RLENGTH - 6)
        $0 = substr($0, 1, RSTART - 1) "<" file ":" seg substr($0, RSTART + RLENGTH)
        done = 1
      }
      print
    }
  ' "$1"
}

substitute() {
  sed -e "s|$src|/src|g" -e "s|$build|/build|g"
}

# The number of nodes in an excerpt whose resolved location lies under /src or
# /build. A node counts when it prints a location endpoint; `<invalid sloc>`
# and the type-only nodes (`BuiltinType`, `Typedef`) do not.
count_project() {
  awk '
    BEGIN { src = "/src"; bld = "/build"; last = "" }
    {
      s = $0
      while (match(s, /<[^<>]*>/)) {
        g = substr(s, RSTART + 1, RLENGTH - 2)
        m = split(g, parts, ",")
        for (i = 1; i <= m; i++) {
          p = parts[i]
          gsub(/^ +| +$/, "", p)
          if (p ~ /^\//) { last = p; sub(/:[0-9]+:[0-9]+$/, "", last) }
        }
        s = substr(s, RSTART + RLENGTH)
      }
      body = $0
      sub(/^[|` -]+/, "", body)
      kind = body
      sub(/[^A-Za-z_].*/, "", kind)
      located = ($0 ~ /<(col:|line:|\/)/)
      proj = (last == src || index(last, src "/") == 1 || last == bld || index(last, bld "/") == 1)
      if (kind ~ /^[A-Za-z_]/ && located && proj) total++
    }
    END { print total + 0 }
  ' "$1"
}

tu_line() {
  awk 'NR == 1 { print; exit }' "$1"
}

# extract_one OUT UNIT SELECTOR REGEX_END
# Start at the first line matching SELECTOR, end at that subtree's last line or,
# when REGEX_END is non-empty, at the subtree of the first later line matching
# it. The translation unit's first line is prepended.
extract_one() {
  local dest="$1" unit="$2" selector="$3" endsel="$4"
  local file="$astdir/$unit.ast.txt"
  [ -f "$file" ] || { echo "extract-excerpts.sh: no $file" >&2; exit 2; }
  local start end
  start=$(awk -v re="$selector" '$0 ~ re { print NR; exit }' "$file")
  [ -n "$start" ] || { echo "extract-excerpts.sh: no $selector in $file" >&2; exit 2; }
  if [ -n "$endsel" ]; then
    local endline
    endline=$(awk -v re="$endsel" -v from="$start" 'NR > from && $0 ~ re { print NR; exit }' "$file")
    [ -n "$endline" ] || { echo "extract-excerpts.sh: no $endsel after $selector in $file" >&2; exit 2; }
    end=$(subtree_end "$file" "$endline")
  else
    end=$(subtree_end "$file" "$start")
  fi
  local absfile
  absfile=$(abs_file_at "$file" "$start" | sed -e "s|$src|/src|g" -e "s|$build|/build|g")
  local stem
  stem=$(mktemp) || exit 2
  {
    tu_line "$file"
    sed -n "${start},${end}p" "$file"
  } | substitute | anchor_line /dev/stdin "$absfile" > "$stem"
  mv "$stem" "$dest"
  echo "$dest lines $start-$end ($unit)"
}

# A four-node excerpt: the selector line and the next three lines, so a
# typedef's loc-less type children are present without their own subtrees.
extract_four() {
  local dest="$1" unit="$2" selector="$3"
  local file="$astdir/$unit.ast.txt"
  [ -f "$file" ] || { echo "extract-excerpts.sh: no $file" >&2; exit 2; }
  local start end absfile stem
  start=$(awk -v re="$selector" '$0 ~ re { print NR; exit }' "$file")
  [ -n "$start" ] || { echo "extract-excerpts.sh: no $selector in $file" >&2; exit 2; }
  end=$((start + 3))
  absfile=$(abs_file_at "$file" "$start" | sed -e "s|$src|/src|g" -e "s|$build|/build|g")
  stem=$(mktemp) || exit 2
  {
    tu_line "$file"
    sed -n "${start},${end}p" "$file"
  } | substitute | anchor_line /dev/stdin "$absfile" > "$stem"
  mv "$stem" "$dest"
  echo "$dest lines $start-$end ($unit)"
}

# The layout block whose header is the record's tag: the `***` marker line
# before the header through the `[sizeof=…]` trailer.
extract_layout() {
  local dest="$1" unit="$2" tag="$3"
  local file="$layoutdir/$unit.layout.txt"
  [ -f "$file" ] || { echo "extract-excerpts.sh: no $file" >&2; exit 2; }
  local header
  header=$(awk -v tag="$tag" '$0 ~ /^[ ]*[0-9]+ \| (struct |union |class )/ && $0 ~ (" " tag "$") { print NR; exit }' "$file")
  [ -n "$header" ] || { echo "extract-excerpts.sh: no layout block for $tag in $file" >&2; exit 2; }
  local start end
  start=$header
  if [ "$header" -gt 1 ] && sed -n "$((header - 1))p" "$file" | grep -q '^\*\*\*'; then
    start=$((header - 1))
  fi
  end=$(awk -v from="$header" 'NR > from && $0 ~ /\|[ ]*\[sizeof=/ { print NR; exit }' "$file")
  [ -n "$end" ] || end=$header
  sed -n "${start},${end}p" "$file" > "$dest"
  echo "$dest lines $start-$end ($unit layout)"
}

# The S1 excerpt: the dump's first line through the declaration's subtree.
extract_prefix() {
  local dest="$1" unit="$2" selector="$3"
  local file="$astdir/$unit.ast.txt"
  [ -f "$file" ] || { echo "extract-excerpts.sh: no $file" >&2; exit 2; }
  local start end
  start=$(awk -v re="$selector" '$0 ~ re { print NR; exit }' "$file")
  [ -n "$start" ] || { echo "extract-excerpts.sh: no $selector in $file" >&2; exit 2; }
  end=$(subtree_end "$file" "$start")
  sed -n "1,${end}p" "$file" | substitute > "$dest"
  echo "$dest lines 1-$end ($unit)"
}

# --- extracted excerpts ---

extract_prefix "$out/open-decls.ast.txt" open \
  '^[|]-FunctionDecl .* samedev_openat '
extract_one "$out/commonio-entry.ast.txt" commonio \
  '^[|]-RecordDecl .* struct commonio_entry definition$' ""
extract_layout "$out/commonio-entry.layout.txt" commonio commonio_entry
extract_four "$out/typedef-decl.ast.txt" commonio \
  '^[|]-TypedefDecl .* cleanup_function '
extract_one "$out/prototypes-typedef.ast.txt" commonio \
  '^[|]-TypedefDecl .* cleanup_function ' '^[|]-FunctionDecl .* del_cleanup '
extract_one "$out/mallocarray.ast.txt" commonio \
  '^[|]-FunctionDecl .* mallocarray ' ""
extract_one "$out/subid-enums.ast.txt" subordinateio \
  '^[|]-EnumDecl .* subid_type$' '^[|]-EnumDecl .* subid_status$'
extract_one "$out/open-body.ast.txt" open \
  '^[|]-FunctionDecl .* <line:31:1, line:41:1> line:32:1 samedev_openat ' ""
extract_one "$out/getnum-generic.ast.txt" subordinateio \
  '^[|]-FunctionDecl .* <line:278:1, line:289:1> line:279:1 used append_range ' ""
extract_one "$out/expr-members.ast.txt" getdef \
  '^[|]-FunctionDecl .* <line:222:1, line:236:1> line:222:6 getdef_bool ' ""
extract_one "$out/gnu-cond.ast.txt" subordinateio \
  '^[|]-FunctionDecl .* <line:35:1, line:45:1> line:36:1 used reallocarrayf ' ""

# --- crafted excerpts ---

cat > "$out/nested-project.ast.txt" <<'EOF'
TranslationUnitDecl 0x1000 <<invalid sloc>> <invalid sloc>
|-TypedefDecl 0x1001 </usr/include/types.h:31:1, col:23> col:23 __u_char 'unsigned char'
| `-FunctionDecl 0x1002 </src/lib/nested/nested.c:5:1, col:10> col:5 nested_open 'int (void)'
EOF

cat > "$out/field-anonymous.ast.txt" <<'EOF'
TranslationUnitDecl 0x1000 <<invalid sloc>> <invalid sloc>
|-RecordDecl 0x1001 </src/lib/prototypes.h:20:1, line:23:1> line:20:8 struct anon_holder definition
| `-FieldDecl 0x1002 <line:21:2, col:38> col:36 value 'struct (unnamed struct at /src/lib/prototypes.h:21:9)'
EOF

cat > "$out/field-named.ast.txt" <<'EOF'
TranslationUnitDecl 0x1000 <<invalid sloc>> <invalid sloc>
|-RecordDecl 0x1001 </src/lib/prototypes.h:20:1, line:23:1> line:20:8 struct anon_holder definition
| `-FieldDecl 0x1002 <line:21:2, col:38> col:36 value 'struct anon_inner'
EOF

typeof_type=$(awk -F"'" '/ endp_ .typeof \(/ { print $2; exit }' "$astdir/commonio.ast.txt")
[ -n "$typeof_type" ] || { echo "extract-excerpts.sh: no endp_ typeof spelling in commonio.ast.txt" >&2; exit 2; }

cat > "$out/getnum-typeof.ast.txt" <<EOF
TranslationUnitDecl 0x1000 <<invalid sloc>> <invalid sloc>
|-VarDecl 0x1001 </src/lib/atoi/getnum.h:32:2, col:18> col:160 used endp_ '${typeof_type}'
EOF

cat > "$out/getnum-plain.ast.txt" <<'EOF'
TranslationUnitDecl 0x1000 <<invalid sloc>> <invalid sloc>
|-VarDecl 0x1001 </src/lib/atoi/getnum.h:32:2, col:18> col:160 used endp_ 'int'
EOF

cat > "$out/getnum-operand-refusal.ast.txt" <<'EOF'
TranslationUnitDecl 0x1000 <<invalid sloc>> <invalid sloc>
|-VarDecl 0x1001 </src/lib/atoi/getnum.h:33:2, col:20> col:14 used endp_ 'typeof (sizeof (int)) **'
EOF

cat > "$out/getnum-operand-twin.ast.txt" <<'EOF'
TranslationUnitDecl 0x1000 <<invalid sloc>> <invalid sloc>
|-VarDecl 0x1001 </src/lib/atoi/getnum.h:33:2, col:20> col:14 used endp_ 'typeof (gidstr) **'
EOF

cat > "$out/association.ast.txt" <<'EOF'
TranslationUnitDecl 0x1000 <<invalid sloc>> <invalid sloc>
|-VarDecl 0x1001 </src/lib/xtest.c:20:1, col:30> col:12 g 'int' cinit
| `-ImplicitCastExpr 0x1002 <col:16> 'int' <LValueToRValue>
|   `-GenericSelectionExpr 0x1003 <col:16, col:40> 'int'
|     |-DeclRefExpr 0x1004 <col:25> 'int' lvalue Var 0x1001 'g' 'int'
|     `-case  'int' selected
|       `-IntegerLiteral 0x1005 <col:30> 'int' 1
EOF

cat > "$out/for-multi-decl.ast.txt" <<'EOF'
TranslationUnitDecl 0x1000 <<invalid sloc>> <invalid sloc>
|-FunctionDecl 0x1001 </src/lib/xtest.c:5:1, col:22> col:6 for_multi 'void ()'
| `-CompoundStmt 0x1002 </src/lib/xtest.c:5:24, col:58>
|   `-ForStmt 0x1003 <line:6:3, col:36>
|     |-DeclStmt 0x1004 <col:8, col:24>
|     | |-VarDecl 0x1005 <col:8, col:11> col:11 used i 'int' cinit
|     | | `-IntegerLiteral 0x1006 <col:13> 'int' 0
|     | `-VarDecl 0x1007 <col:16, col:21> col:21 used j 'int' cinit
|     |   `-IntegerLiteral 0x1008 <col:23> 'int' 1
|     |-<<<NULL>>>
|     |-BinaryOperator 0x1009 <col:27, col:32> 'int' '<'
|     | |-ImplicitCastExpr 0x100a <col:27> 'int' <LValueToRValue>
|     | | `-DeclRefExpr 0x100b <col:27> 'int' lvalue Var 0x1005 'i' 'int'
|     | `-IntegerLiteral 0x100c <col:31> 'int' 2
|     |-UnaryOperator 0x100d <col:34, col:36> 'int' postfix '++'
|     | `-DeclRefExpr 0x100e <col:34> 'int' lvalue Var 0x1005 'i' 'int'
|     `-CompoundStmt 0x100f <col:38, col:39>
EOF

cat > "$out/system-typedef.ast.txt" <<'EOF'
TranslationUnitDecl 0x1000 <<invalid sloc>> <invalid sloc>
|-TypedefDecl 0x1001 </usr/include/x86_64-linux-gnu/sys/capability.h:35:1, col:23> col:23 cap_user_data_t 'struct __user_cap_data_struct *'
|-TypedefDecl 0x1002 </usr/include/stdio.h:35:1, col:19> col:19 FILE 'struct _IO_FILE'
|-VarDecl 0x1003 </src/lib/xtest.c:10:1, col:14> col:14 data 'cap_user_data_t *'
|-VarDecl 0x1004 </src/lib/xtest.c:11:1, col:14> col:14 fp 'FILE *'
EOF

cat > "$out/system-typedef-project.ast.txt" <<'EOF'
TranslationUnitDecl 0x1000 <<invalid sloc>> <invalid sloc>
|-TypedefDecl 0x1001 </src/lib/prototypes.h:66:1, col:45> col:16 referenced cleanup_function 'void (*)(void *)'
|-VarDecl 0x1002 </src/lib/xtest.c:12:1, col:24> col:24 cleanup 'cleanup_function'
EOF

# Re-indent a node line by a depth shift: the crafted wrapper above, plus the
# normal two characters per level, produces the excerpt's own prefix.
reindent_shift() {
  awk -v sh="$1" '
    function depth(s,   n, c) {
      n = 0
      while ((c = substr(s, 1, 1)) == "|" || c == "`" || c == "-" || c == " ") {
        n++
        s = substr(s, 2)
      }
      return n
    }
    {
      d = depth($0) / 2 + sh
      body = $0
      sub(/^[|` -]+/, "", body)
      pre = ""
      for (i = 0; i < d - 1; i++) pre = pre "| "
      print pre "|-" body
    }
  '
}

# The nss RecoveryExpr subtree, in a crafted return statement. Its location is
# the dump's own, re-indented from its depth in the original subtree (the
# enclosing statement is on source line 41, which the wrapper establishes).
recovery_lines=$(sed -n '9254,9261p' "$astdir/nss.ast.txt" | substitute | reindent_shift -3)
cat > "$out/refusal-recovery.ast.txt" <<EOF
TranslationUnitDecl 0x1000 <<invalid sloc>> <invalid sloc>
|-FunctionDecl 0x3001 </src/lib/nss.c:40:1, col:12> col:6 recovery_holder 'void (void)'
| \`-CompoundStmt 0x3002 </src/lib/nss.c:40:14, line:42:1>
|   \`-ReturnStmt 0x3003 </src/lib/nss.c:41:2, col:10>
${recovery_lines}
EOF

cat > "$out/twin-recovery.ast.txt" <<'EOF'
TranslationUnitDecl 0x1000 <<invalid sloc>> <invalid sloc>
|-FunctionDecl 0x3001 </src/lib/nss.c:40:1, col:12> col:6 recovery_holder 'void (void)'
| `-CompoundStmt 0x3002 </src/lib/nss.c:40:14, line:42:1>
|   `-ReturnStmt 0x3003 </src/lib/nss.c:41:2, col:10>
EOF

# The commonio `__PRETTY_FUNCTION__` node and its StringLiteral child, in a
# crafted VarDecl initializer so the excerpt is a well-formed unit. The node
# lines are the dump's own, re-indented from their depth in the original
# subtree; only the wrapper is written.
predef_lines=$(sed -n '13073,13074p' "$astdir/commonio.ast.txt" | substitute | reindent_shift -13)
cat > "$out/predefined-value.ast.txt" <<EOF
TranslationUnitDecl 0x1000 <<invalid sloc>> <invalid sloc>
|-VarDecl 0x1001 </src/lib/commonio.c:817:1, col:84> col:10 used v 'const char *' cinit
| \`-ImplicitCastExpr 0x1002 <col:84> 'const char *' <ArrayToPointerDecay>
${predef_lines}
EOF

# The nss AtomicExpr subtree, in a crafted return statement. Its depth already
# matches the wrapper's return statement.
atomic_lines=$(sed -n '9315,9319p' "$astdir/nss.ast.txt" | substitute)
cat > "$out/refusal-atomic.ast.txt" <<EOF
TranslationUnitDecl 0x1000 <<invalid sloc>> <invalid sloc>
|-FunctionDecl 0x2001 </src/lib/nss.c:60:1, col:12> col:6 atomic_holder 'void (void)'
| \`-CompoundStmt 0x2002 </src/lib/nss.c:60:14, col:20>
|   \`-ReturnStmt 0x2003 </src/lib/nss.c:61:2, col:10>
${atomic_lines}
EOF

cat > "$out/twin-atomic.ast.txt" <<'EOF'
TranslationUnitDecl 0x1000 <<invalid sloc>> <invalid sloc>
|-FunctionDecl 0x2001 </src/lib/nss.c:60:1, col:12> col:6 atomic_holder 'void (void)'
| `-CompoundStmt 0x2002 </src/lib/nss.c:60:14, col:20>
|   `-ReturnStmt 0x2003 </src/lib/nss.c:61:2, col:10>
EOF

cat > "$out/refusal-unknown.ast.txt" <<'EOF'
TranslationUnitDecl 0x1000 <<invalid sloc>> <invalid sloc>
|-FunctionDecl 0x1001 </src/lib/xtest.c:5:1, col:12> col:6 unknown_holder 'void (void)'
| `-CompoundStmt 0x1002 </src/lib/xtest.c:5:14, col:30>
|   `-ReturnStmt 0x1003 </src/lib/xtest.c:6:3, col:20>
|     `-FloatingLiteral 0x1004 </src/lib/xtest.c:6:10> 'double' 1.5
EOF

cat > "$out/twin-unknown.ast.txt" <<'EOF'
TranslationUnitDecl 0x1000 <<invalid sloc>> <invalid sloc>
|-FunctionDecl 0x1001 </src/lib/xtest.c:5:1, col:12> col:6 unknown_holder 'void (void)'
| `-CompoundStmt 0x1002 </src/lib/xtest.c:5:14, col:30>
|   `-ReturnStmt 0x1003 </src/lib/xtest.c:6:3, col:20>
EOF

# --- manifest ---

manifest_row() {
  local fixture="$1" unit="$2" selector="$3" lines="$4" project substitution
  project=$(count_project "$out/$fixture")
  if [ "$unit" = crafted ]; then substitution=-; else substitution="source->/src,build->/build"; fi
  printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$fixture" "$unit" "$selector" "$lines" \
    "$substitution" "$project" >> "$out/manifest.tsv"
}

layout_range() {
  local unit="$1" tag="$2"
  local file="$layoutdir/$unit.layout.txt"
  local header start end
  header=$(awk -v tag="$tag" '$0 ~ /^[ ]*[0-9]+ \| (struct |union |class )/ && $0 ~ (" " tag "$") { print NR; exit }' "$file")
  start=$header
  if [ "$header" -gt 1 ] && sed -n "$((header - 1))p" "$file" | grep -q '^\*\*\*'; then
    start=$((header - 1))
  fi
  end=$(awk -v from="$header" 'NR > from && $0 ~ /\|[ ]*\[sizeof=/ { print NR; exit }' "$file")
  printf '%s-%s' "$start" "${end:-$header}"
}

{
  printf '# fixture\tunit\tselector\tlines\tsubstitution\tproject_nodes\n'
  printf '# a layout excerpt has no AST nodes; its project_nodes column is -\n'
} > "$out/manifest.tsv"

manifest_row open-decls.ast.txt open "FunctionDecl samedev_openat" "$(printf '1-%s' "$(wc -l < "$out/open-decls.ast.txt")")"
manifest_row nested-project.ast.txt crafted "TypedefDecl with a project FunctionDecl child" -
manifest_row commonio-entry.ast.txt commonio "RecordDecl struct commonio_entry definition" "$(printf '1-%s' "$(wc -l < "$out/commonio-entry.ast.txt")")"
printf 'commonio-entry.layout.txt\tcommonio\tlayout block struct commonio_entry\t%s\tsource->/src,build->/build\t-\n' "$(layout_range commonio commonio_entry)" >> "$out/manifest.tsv"
manifest_row prototypes-typedef.ast.txt commonio "TypedefDecl cleanup_function through FunctionDecl del_cleanup" "$(printf '1-%s' "$(wc -l < "$out/prototypes-typedef.ast.txt")")"
manifest_row mallocarray.ast.txt commonio "FunctionDecl mallocarray prototype" "$(printf '1-%s' "$(wc -l < "$out/mallocarray.ast.txt")")"
manifest_row subid-enums.ast.txt subordinateio "EnumDecl subid_type through EnumDecl subid_status" "$(printf '1-%s' "$(wc -l < "$out/subid-enums.ast.txt")")"
manifest_row field-anonymous.ast.txt crafted "record with an anonymous struct field (refusal)" -
manifest_row field-named.ast.txt crafted "same record with a named struct field (twin)" -
manifest_row getnum-typeof.ast.txt crafted "file-scope VarDecl with the dump's typeof spelling" -
manifest_row getnum-plain.ast.txt crafted "same declaration with an int type (twin)" -
manifest_row typedef-decl.ast.txt commonio "TypedefDecl cleanup_function and its loc-less type children" "$(printf '1-%s' "$(wc -l < "$out/typedef-decl.ast.txt")")"
manifest_row getnum-operand-refusal.ast.txt crafted "typeof operand outside the printed grammar (a sizeof expression)" -
manifest_row getnum-operand-twin.ast.txt crafted "same declaration with an in-grammar identifier operand (twin)" -
manifest_row association.ast.txt crafted "project GenericSelectionExpr with a loc-less case association" -
manifest_row for-multi-decl.ast.txt crafted "a for-initializer with two declarators" -
manifest_row system-typedef.ast.txt crafted "chained system typedef in a larger type and an opaque FILE *" -
manifest_row system-typedef-project.ast.txt crafted "the same shape carrying the project typedef cleanup_function" -
manifest_row open-body.ast.txt open "FunctionDecl samedev_openat definition" "$(printf '1-%s' "$(wc -l < "$out/open-body.ast.txt")")"
manifest_row getnum-generic.ast.txt subordinateio "FunctionDecl append_range definition (getnum.h expansion)" "$(printf '1-%s' "$(wc -l < "$out/getnum-generic.ast.txt")")"
manifest_row expr-members.ast.txt getdef "FunctionDecl getdef_bool definition" "$(printf '1-%s' "$(wc -l < "$out/expr-members.ast.txt")")"
manifest_row gnu-cond.ast.txt subordinateio "FunctionDecl reallocarrayf definition" "$(printf '1-%s' "$(wc -l < "$out/gnu-cond.ast.txt")")"
manifest_row refusal-recovery.ast.txt nss "RecoveryExpr subtree in a crafted return statement" -
manifest_row twin-recovery.ast.txt crafted "the same crafted function without the RecoveryExpr subtree" -
manifest_row predefined-value.ast.txt commonio "PredefinedExpr __PRETTY_FUNCTION__ and its StringLiteral child in a crafted initializer" -
manifest_row refusal-atomic.ast.txt nss "AtomicExpr subtree in a crafted return statement" -
manifest_row twin-atomic.ast.txt crafted "the same crafted function without the AtomicExpr subtree" -
manifest_row refusal-unknown.ast.txt crafted "a FloatingLiteral outside the table in a crafted function" -
manifest_row twin-unknown.ast.txt crafted "the same crafted function without the unknown node" -

echo "wrote $out ($(ls "$out" | wc -l) files, manifest.tsv)"
