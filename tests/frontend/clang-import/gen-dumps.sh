#!/usr/bin/env bash
# usage: gen-dumps.sh [OUT_DIR]    (OUT_DIR defaults to the fixtures directory)
# Produces eq-<stem>.ast.txt from the three committed .i inputs. Needs clang.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$root"
out=${1:-tests/frontend/clang-import/fixtures}
man="$out/equivalence.manifest.tsv"
cmd='clang -x c -std=gnu2x -fsyntax-only -Xclang -ast-dump'
command -v clang >/dev/null 2>&1 || { echo "gen-dumps: clang not on PATH" >&2; exit 2; }
tmpman=$(mktemp "$out/.equivalence.manifest.XXXXXX")
trap 'rm -f "$tmpman"' EXIT
printf '# fixture\tinput\tpresumed\tcommand\tnormalization\tlines\n' > "$tmpman"
for stem in signature admitted refused; do
  case "$stem" in
    signature)          src="tests/frontend/units/signature.c.i"
                        presumed="/src/signature.c" ;;
    admitted)           src="tests/frontend/clang-import/fixtures/eq-admitted.c.i"
                        presumed="/src/admitted.c" ;;
    refused)            src="tests/frontend/clang-import/fixtures/eq-refused.c.i"
                        presumed="/src/eq-refused.c" ;;
  esac
  tmp=$(mktemp); trap 'rm -f "$tmp" "$tmpman"' EXIT
  # Rewrite only the first cpp line marker's path so Clang prints /src paths.
  awk -v m="$presumed" 'NR==1 && /^# 1 "/ { print "# 1 \"" m "\""; next } { print }' "$src" > "$tmp"
  # Dump, then normalize every space-prefixed heap address to 0x0.
  clang -x c -std=gnu2x -fsyntax-only -Xclang -ast-dump "$tmp" \
    | sed -E 's/ 0x[0-9a-f]+/ 0x0/g' \
    > "$out/eq-$stem.ast.txt"
  [ -s "$out/eq-$stem.ast.txt" ] || { echo "gen-dumps: empty dump for $stem" >&2; exit 2; }
  # The dump must be hermetic: a leaked temp or host path is a producer defect.
  if grep -qE '/(tmp|home|nix)/' "$out/eq-$stem.ast.txt"; then
    echo "gen-dumps: $stem dump carries a machine-local path" >&2; exit 2
  fi
  printf 'eq-%s.ast.txt\t%s\t%s\t%s\tmarker->/src,addresses->0x0\t%s\n' \
    "$stem" "$src" "$presumed" "$cmd" "$(wc -l < "$out/eq-$stem.ast.txt")" >> "$tmpman"
  rm -f "$tmp"
done
mv "$tmpman" "$man"
