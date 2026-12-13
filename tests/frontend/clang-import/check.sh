#!/usr/bin/env bash
# Build the Clang printed-text-AST importer and run the importer harness.
#
# usage: check.sh [--read] [--decls] [--exprs] [--refusals]
#                 [--corpus --dumps DIR --source DIR --build DIR]
#                 [--equivalence --dumps DIR] [--docs] [--help]
#
# The script builds `Sealean.C.Frontend.ClangImport` (which builds the reader
# and the vendored Cabs syntax), runs `ImportRun.lean`, prints the driver's
# rows, and exits 0 when every selected row passed, 1 on a row failure and 2 on
# a usage or setup error. It writes only `.lake` and one temporary file; every
# fixture it reads is committed under fixtures/, except the corpus's unit dumps,
# which `--dumps` names.
set -uo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$root" || exit 2

usage() {
  cat <<'USAGE'
usage: check.sh [--read] [--decls] [--exprs] [--refusals]
                [--corpus --dumps DIR --source DIR --build DIR]
                [--equivalence --dumps DIR] [--docs] [--help]
  --read        read the committed excerpts and check the reader's five rows
  --decls       read the committed declaration excerpts and check the S2 rows
  --exprs       read the expression and statement excerpts and check the S3 rows
  --refusals    read the refusal excerpts and check the S3 refusal rows
  --corpus      import the 18 units named by c/newuidmap/admission/closure.tsv
                and check the corpus, census and signature rows; requires the
                three directories below
  --equivalence import the three committed equivalence dumps and check that
                the import route and the hand parser translate to the same
                program, or refuse at the same position; requires --dumps
  --docs        check that the item page states every required token derived
                from census.tsv and the harness vocabulary
  --dumps DIR   with --corpus, the R0 dump directory holding ast/<unit>.ast.txt,
                layout/<unit>.layout.txt and pp/<unit>.i; with --equivalence,
                the directory holding eq-signature.ast.txt,
                eq-admitted.ast.txt and eq-refused.ast.txt
  --source DIR  the source tree the corpus dumps' presumed locations point into
  --build DIR   the build tree the corpus dumps' presumed locations point into
  --help        show this message
  (no args)     run --read
The independent census used by --corpus runs ast-census.py; set PYTHON to a
python3 executable when `python3` is not on PATH. --source and --build are
corpus-only. Selecting --corpus and --equivalence together needs one --dumps
directory holding both sets; the R0 directory does not, so run the modes
separately.
USAGE
}

modes=()
corpus=0
equivalence=0
dumps_dir=""
source_dir=""
build_dir=""

while [ $# -gt 0 ]; do
  case "$1" in
    --read|--decls|--exprs|--refusals|--docs) modes+=("$1"); shift ;;
    --corpus) corpus=1; modes+=("$1"); shift ;;
    --equivalence) equivalence=1; modes+=("$1"); shift ;;
    --dumps)
      [ $# -ge 2 ] || { usage >&2; exit 2; }
      dumps_dir=$2; shift 2 ;;
    --source)
      [ $# -ge 2 ] || { usage >&2; exit 2; }
      source_dir=$2; shift 2 ;;
    --build)
      [ $# -ge 2 ] || { usage >&2; exit 2; }
      build_dir=$2; shift 2 ;;
    --help|-h)
      [ $# -eq 1 ] || { usage >&2; exit 2; }
      usage
      exit 0 ;;
    *) usage >&2; exit 2 ;;
  esac
done

require_dir() {
  # require_dir <flag> <value>
  if [ -z "$2" ]; then
    echo "setup: --$1 requires a directory argument: --$1 DIR" >&2
    exit 2
  fi
  if [ ! -d "$2" ]; then
    echo "setup: --$1 is not a directory: $2" >&2
    exit 2
  fi
}

if [ "$corpus" -eq 1 ]; then
  require_dir dumps "$dumps_dir"
  require_dir source "$source_dir"
  require_dir build "$build_dir"
  if [ ! -d "$dumps_dir/ast" ] || [ ! -d "$dumps_dir/layout" ] \
      || [ ! -d "$dumps_dir/pp" ]; then
    echo "setup: --dumps must hold ast/, layout/ and pp/: $dumps_dir" >&2
    exit 2
  fi
fi

if [ "$equivalence" -eq 1 ]; then
  if [ "$corpus" -eq 0 ] && [ -n "$source_dir$build_dir" ]; then
    usage >&2
    exit 2
  fi
  require_dir dumps "$dumps_dir"
  for stem in signature admitted refused; do
    f="$dumps_dir/eq-$stem.ast.txt"
    [ -f "$f" ] || {
      echo "setup: --dumps has no eq-$stem.ast.txt: $f" >&2
      exit 2
    }
  done
elif [ "$corpus" -eq 0 ] && [ -n "$dumps_dir$source_dir$build_dir" ]; then
  echo "setup: --dumps, --source and --build require --corpus or --equivalence" >&2
  exit 2
fi

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
else
  LAKE=${LAKE:-lake}
fi

if ! "$LAKE" build Sealean.C.Frontend.ClangImport; then
  echo "setup: the importer build failed" >&2
  exit 2
fi

args=("${modes[@]}")

if [ "$corpus" -eq 1 ]; then
  PYTHON=${PYTHON:-python3}
  if ! command -v "$PYTHON" >/dev/null 2>&1; then
    echo "setup: the corpus census needs python3; set PYTHON to a python3 executable" >&2
    exit 2
  fi
  reference=$(mktemp) || exit 2
  trap 'rm -f "$reference"' EXIT
  if ! "$PYTHON" tests/frontend/clang-import/ast-census.py \
      "$source_dir" "$build_dir" "$dumps_dir/ast" --tsv > "$reference"; then
    echo "setup: ast-census.py could not read the dumps" >&2
    exit 2
  fi
  args+=(--dumps "$dumps_dir" --source "$source_dir" --build "$build_dir"
    --reference "$reference")
elif [ "$equivalence" -eq 1 ]; then
  args+=(--dumps "$dumps_dir")
fi

"$LAKE" env lean --run tests/frontend/clang-import/ImportRun.lean "${args[@]}"
status=$?
exit "$status"
