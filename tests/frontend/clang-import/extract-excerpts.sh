#!/usr/bin/env bash
# Regenerate the committed AST excerpts under fixtures/.
#
# usage: extract-excerpts.sh --astdir DIR [--source DIR] [--build DIR] [--out DIR]
#
# --astdir names a directory of `<unit>.ast.txt` dumps produced by R0's
# inventory (`c/newuidmap/admission/inventory.sh`). --source and --build
# default to "$HOME/shadow-src" and "$HOME/r0-build2", the roots those dumps
# were recorded under; the script rewrites both to the synthetic roots /src and
# /build, so a committed excerpt carries no recording-host path. --out defaults
# to the fixtures directory beside this script.
#
# open-decls.ast.txt is extracted: the translation unit's implicit typedefs and
# the first `samedev_openat` declaration from open.ast.txt. The trailing
# `manifest.tsv` records the dump, selector, line range, substitution and the
# excerpt's project-node count.
#
# nested-project.ast.txt is crafted, not extracted: a project FunctionDecl
# nested under a system TypedefDecl, so the reader's project-descendant
# violation is exercised by a shape the pinned dumps do not contain.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
astdir=""
source_dir="${HOME}/shadow-src"
build_dir="${HOME}/r0-build2"
out="$here/fixtures"

usage() {
  sed -n '2,17p' "$0" | sed 's/^# \{0,1\}//'
}

while [ $# -gt 0 ]; do
  case "$1" in
    --astdir) astdir=${2:?--astdir needs a directory}; shift 2 ;;
    --source) source_dir=${2:?--source needs a directory}; shift 2 ;;
    --build) build_dir=${2:?--build needs a directory}; shift 2 ;;
    --out) out=${2:?--out needs a directory}; shift 2 ;;
    --help|-h) usage; exit 0 ;;
    *) echo "usage: extract-excerpts.sh --astdir DIR [--source DIR] [--build DIR] [--out DIR]" >&2; exit 2 ;;
  esac
done

[ -n "$astdir" ] || { echo "extract-excerpts.sh: --astdir is required" >&2; exit 2; }
file="$astdir/open.ast.txt"
[ -f "$file" ] || { echo "extract-excerpts.sh: no $file" >&2; exit 2; }
src=$(cd "$source_dir" && pwd -P) || exit 2
build=$(cd "$build_dir" && pwd -P) || exit 2
mkdir -p "$out"

# The first top-level samedev_openat declaration (the header prototype, not the
# later definition).
start=$(awk '/^\|-FunctionDecl .* samedev_openat / { print NR; exit }' "$file")
[ -n "$start" ] || { echo "extract-excerpts.sh: no samedev_openat declaration in $file" >&2; exit 2; }

# End at the last line of the declaration's subtree: the next line at the same
# or a shallower tree depth.
end=$(awk -v start="$start" '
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
' "$file")

sed -n "1,${end}p" "$file" \
  | sed -e "s|$src|/src|g" -e "s|$build|/build|g" \
  > "$out/open-decls.ast.txt"

cat > "$out/nested-project.ast.txt" <<'EOF'
TranslationUnitDecl 0x1000 <<invalid sloc>> <invalid sloc>
|-TypedefDecl 0x1001 </usr/include/types.h:31:1, col:23> col:23 __u_char 'unsigned char'
| `-FunctionDecl 0x1002 </src/lib/nested/nested.c:5:1, col:10> col:5 nested_open 'int (void)'
EOF

{
  printf '# fixture\tunit\tselector\tlines\tsubstitution\tproject_nodes\n'
  printf 'open-decls.ast.txt\topen\tFunctionDecl samedev_openat\t1-%s\tsource->/src,build->/build\t4\n' "$end"
  printf 'nested-project.ast.txt\tcrafted\tTypedefDecl with a project FunctionDecl child\t-\t-\t1\n'
} > "$out/manifest.tsv"

echo "wrote $out/open-decls.ast.txt (open.ast.txt lines 1-$end)"
echo "wrote $out/nested-project.ast.txt (crafted)"
echo "wrote $out/manifest.tsv"
