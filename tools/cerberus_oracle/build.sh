#!/usr/bin/env bash
#
# Build the pinned Cerberus C-to-Cabs JSON driver from the pinned source slice.
#
# The source slice is the pinned archive (or a checkout of the pinned commit),
# filtered to the OCaml driver's inputs and then edited by five deterministic
# transforms so that the upstream Lem package can regenerate the frontend. The
# identities this script verifies are recorded in pins.tsv and versions.tsv,
# next to this script; README.md states the interface and
# docs/planning/cerberus-oracle.md is the normative page.
#
# Exit status: 0 when every row passed, 1 when a build step failed, 2 on a
# usage error, a version mismatch or a source-identity mismatch.

set -uo pipefail
export LC_ALL=C
export TZ=UTC

PROG=cerberus_oracle/build.sh
script_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P) || exit 2
repo_root=$(cd -- "$script_dir/../.." && pwd -P) || exit 2
PINS=$script_dir/pins.tsv
VERSIONS=$script_dir/versions.tsv
PINS_HEADER=$(printf 'kind\trole\tpath\tsha256')
VERSIONS_HEADER=$(printf 'kind\tname\tversion')

# The nixpkgs attributes that make up the pinned toolchain. Each contributes
# its bin/ directory to PATH and its site-lib directories to OCAMLPATH; the
# versions next to them in versions.tsv are what the build was observed with.
PACKAGES=(
  gnumake
  ocamlPackages.ocaml
  ocamlPackages.dune_3
  ocamlPackages.menhir
  ocamlPackages.menhirLib
  ocamlPackages.lem
  ocamlPackages.zarith
  ocamlPackages.num
  ocamlPackages.ppxlib
  ocamlPackages.yojson
  ocamlPackages.ppx_sexp_conv
  ocamlPackages.sexplib
  ocamlPackages.sexplib0
  ocamlPackages.parsexp
  ocamlPackages.cmdliner
  ocamlPackages.ppx_deriving
  ocamlPackages.sha
  ocamlPackages.pprint
  ocamlPackages.result
  ocamlPackages.findlib
  ocamlPackages.stdlib-shims
  ocamlPackages.ocaml-compiler-libs
  ocamlPackages.ppx_derivers
  ocamlPackages.ppxlib_jane
  ocamlPackages.base
  ocamlPackages.ocaml_intrinsics_kernel
  binutils
  gcc
)

source_dir=
tarball=
work=
nixpkgs=
check_only=0
passed=0
failed=0
n_tools=0
n_libs=0
toolchain_source=
error_detail=
PINS_COUNTS=
cleanup_dirs=()

usage() {
  cat <<'EOF'
usage: bash tools/cerberus_oracle/build.sh --tarball PATH [--work DIR] [--nixpkgs DIR] [--check-only]
       bash tools/cerberus_oracle/build.sh --source DIR  [--work DIR] [--nixpkgs DIR] [--check-only]

Build the pinned OCaml Cerberus driver, which prints Cabs JSON with --cabs-json.

  --source DIR    unpatched source tree: a checkout of the pinned fork commit
  --tarball PATH  archive of that tree, e.g. a `git archive` of the pinned commit
  --work DIR      build directory; the filtered slice is staged in DIR/src and
                  the driver is built there (required unless --check-only)
  --nixpkgs DIR   resolved nixpkgs checkout the toolchain is taken from, resolved
                  offline; without it the toolchain must already be on PATH and
                  its libraries on OCAMLPATH
  --check-only    verify the versions, the pinned files and the tree digest of the
                  supplied input without building; the input is never copied into
                  --work and nothing is written
  --help          print this usage

Exit status: 0 when every row passed, 1 when a build step failed, 2 on a usage
error, a version mismatch or a source-identity mismatch.
EOF
}

die_usage() {
  printf '%s: %s\n' "$PROG" "$1" >&2
  usage >&2
  exit 2
}

cleanup() {
  local dir
  for dir in "${cleanup_dirs[@]}"; do
    rm -rf -- "$dir"
  done
}
trap cleanup EXIT

pass_row() {
  printf 'PASS %s\n' "$1"
  passed=$((passed + 1))
}

fail_row() {
  printf 'FAIL %s: %s\n' "$1" "$2"
  failed=$((failed + 1))
}

summarize() {
  printf '%d passed, %d failed\n' "$passed" "$failed"
}

valid_table() {
  local file=$1 header=$2
  [ -f "$file" ] || return 1
  [ "$(head -n 1 "$file")" = "$header" ] || return 1
  [ "$(tail -n +2 "$file" | sort)" = "$(tail -n +2 "$file")" ] || return 1
  return 0
}

resolve_toolchain() {
  local attr path newpath= ocamlpath= dir nixpkgs_abs
  local -a paths=()
  if [ -n "$nixpkgs" ]; then
    nixpkgs_abs=$(cd -- "$nixpkgs" 2>/dev/null && pwd -P) ||
      { error_detail="cannot resolve --nixpkgs $nixpkgs"; return 1; }
    command -v nix >/dev/null 2>&1 ||
      { error_detail="nix is not on PATH, so --nixpkgs $nixpkgs_abs cannot be resolved"; return 1; }
    for attr in "${PACKAGES[@]}"; do
      path=$(nix eval --offline --raw "path:$nixpkgs_abs#$attr.outPath" 2>/dev/null)
      if [ -z "$path" ]; then
        error_detail="cannot resolve $attr from --nixpkgs $nixpkgs_abs offline"
        return 1
      fi
      if [ ! -e "$path" ]; then
        if ! nix build --offline --no-link "path:$nixpkgs_abs#$attr" >/dev/null 2>&1; then
          error_detail="cannot realise $attr from --nixpkgs $nixpkgs_abs offline"
          return 1
        fi
      fi
      paths+=("$path")
    done
    for path in "${paths[@]}"; do
      [ -d "$path/bin" ] && newpath=$newpath$path/bin:
      for dir in "$path"/lib/ocaml/*/site-lib; do
        [ -d "$dir" ] && ocamlpath=$ocamlpath$dir:
      done
    done
    PATH=$newpath$PATH
    OCAMLPATH=$ocamlpath
    export PATH OCAMLPATH
    toolchain_source="--nixpkgs $nixpkgs_abs"
  else
    for attr in ocaml dune menhir make gcc ld lem ocamlfind; do
      if ! command -v "$attr" >/dev/null 2>&1; then
        error_detail="$attr is not on PATH; pass --nixpkgs DIR or put the pinned toolchain on PATH and OCAMLPATH"
        return 1
      fi
    done
    toolchain_source="PATH and OCAMLPATH"
  fi
  return 0
}

tool_version() {
  case $1 in
    ocaml) ocaml -version 2>/dev/null | awk '{ print $NF }' ;;
    dune) dune --version 2>/dev/null | awk '{ print $NF }' ;;
    menhir) menhir --version 2>/dev/null | awk '{ print $NF }' ;;
    make) make --version 2>/dev/null | awk 'NR == 1 { print $NF }' ;;
    gcc) gcc -dumpversion 2>/dev/null | awk '{ print $NF }' ;;
    ld) ld --version 2>/dev/null | awk 'NR == 1 { print $NF }' ;;
    lem) lem -v 2>/dev/null | awk '{ print $NF }' ;;
    *) return 1 ;;
  esac
}

# A findlib package's version is the version component of the installed
# package's site-lib path, so lem (whose META carries no version) is pinned by
# the same rule as the rest.
lib_version() {
  local name=$1 query top base
  query=$(ocamlfind query "$name" 2>/dev/null) || return 0
  [ -n "$query" ] || return 0
  top=${query%%/lib/ocaml/*}
  base=${top##*/}
  case $base in
    *-"$name"-*) printf '%s\n' "${base##*-"$name"-}" ;;
  esac
}

check_versions() {
  local kind name want got
  n_tools=0
  n_libs=0
  while IFS=$'\t' read -r kind name want; do
    case $kind in
      tool)
        n_tools=$((n_tools + 1))
        if ! got=$(tool_version "$name"); then
          error_detail="versions.tsv names an unknown tool: $name"
          return 1
        fi
        ;;
      lib)
        n_libs=$((n_libs + 1))
        got=$(lib_version "$name")
        ;;
      *)
        error_detail="versions.tsv has an unknown kind: $kind"
        return 1
        ;;
    esac
    if [ "$got" != "$want" ]; then
      error_detail="$name: expected $want, got ${got:-<absent>}"
      return 1
    fi
  done < <(tail -n +2 "$VERSIONS")
  return 0
}

check_pins_table() {
  local kind role path sha nsrc=0 nref=0 ntree=0 nrecipe=0
  while IFS=$'\t' read -r kind role path sha; do
    if [ "$kind" != pinned ]; then
      error_detail="row kind '$kind' is not 'pinned'"
      return 1
    fi
    if [ -z "$path" ]; then
      error_detail="a row has an empty path"
      return 1
    fi
    if [[ ! $sha =~ ^[0-9a-f]{64}$ ]]; then
      error_detail="$path: '$sha' is not a lowercase sha256"
      return 1
    fi
    case $role in
      source) nsrc=$((nsrc + 1)) ;;
      reference) nref=$((nref + 1)) ;;
      tree) ntree=$((ntree + 1)) ;;
      recipe) nrecipe=$((nrecipe + 1)) ;;
      *)
        error_detail="unknown role '$role'"
        return 1
        ;;
    esac
  done < <(tail -n +2 "$PINS")
  if [ "$ntree" -ne 1 ]; then
    error_detail="expected exactly one tree row, found $ntree"
    return 1
  fi
  PINS_COUNTS="$nsrc source, $nref reference, $ntree tree, $nrecipe recipe rows"
  return 0
}

# One filter, one code path: the excluded trees are not part of the OCaml
# driver slice, and the tree digest is taken over what this function emits, so
# a full checkout and the trimmed archive produce the same digest.
slice_paths() {
  local root=$1
  (
    cd -- "$root" || exit 1
    find . -mindepth 1 \
      \( -path ./.git -o -path ./coq -o -path ./lean_frontend -o -path ./tests \
         -o -path ./docs -o -path ./_build -o -path ./public \
         -o -path ./generated_tex -o -path ./backend/playground/tests \
         -o -path ./memory/cheri-coq -o -path ./ocaml_frontend/generated \
         -o -path ./sibylfs/generated -o -path ./docker_entry_point.sh \
         -o -name coq \) -prune -o -print
  )
}

stage_slice() {
  local src=$1 dst=$2 list
  if ! mkdir -p -- "$dst"; then
    error_detail="cannot create $dst"
    return 1
  fi
  # The path list lives inside the destination, so a build writes nothing
  # outside --work and a check-only run writes nothing outside its own
  # temporary directory. It is removed before the tree digest is taken.
  list=$dst/.cerberus_oracle-slice-paths
  if ! slice_paths "$src" | sort > "$list"; then
    rm -f -- "$list"
    error_detail="cannot list the source slice in $src"
    return 1
  fi
  if ! tar -C "$src" -cf - --no-recursion -T "$list" 2>/dev/null | tar -C "$dst" -xf - 2>/dev/null; then
    rm -f -- "$list"
    error_detail="cannot copy the source slice from $src to $dst"
    return 1
  fi
  rm -f -- "$list"
  return 0
}

tree_digest() {
  local root=$1
  (
    cd -- "$root" || exit 1
    find . -type f -printf '%P\n' | sort | while IFS= read -r path; do
      printf '%s  %s\n' "$(sha256sum -- "$path" | cut -d' ' -f1)" "$path"
    done
  ) | sha256sum | cut -d' ' -f1
}

count_files() {
  find "$1" -type f | wc -l | tr -d ' '
}

# The supplied input must be the unpatched pinned tree. A tree that already
# carries the transforms is refused here, before any per-file comparison, so
# the post-build work tree gets a reason instead of a list of mismatches.
slice_is_patched() {
  local root=$1 line
  if [ -f "$root/dune" ]; then
    line=$(grep -E '^[[:space:]]*\(dirs([[:space:]]|$)' "$root/dune" | head -n 1)
    if [ -n "$line" ]; then
      case $line in *coq*) ;; *) return 0 ;; esac
      case $line in *runtime*) ;; *) return 0 ;; esac
    fi
  fi
  if [ -f "$root/ocaml_frontend/dune" ]; then
    line=$(grep -E '^[[:space:]]*\(libraries([[:space:]]|$)' "$root/ocaml_frontend/dune" | head -n 1)
    if [ -n "$line" ]; then
      case $line in *monomorphic*) ;; *) return 0 ;; esac
    fi
  fi
  return 1
}

preflight() {
  local input_root=$1 staged=$2 kind role path sha digest files remaining
  local ref_checked=0 ref_missing=0

  if slice_is_patched "$staged"; then
    fail_row tree "the input already carries the five transforms; check-only and the build require the unpatched pinned tree"
    return 2
  fi
  if [ -n "$(find "$staged" -type l -print -quit)" ]; then
    fail_row tree "the source slice carries symbolic links, which the tree digest does not cover"
    return 2
  fi

  while IFS=$'\t' read -r kind role path sha; do
    [ "$role" = source ] || continue
    if [ ! -f "$input_root/$path" ]; then
      fail_row "source $path" "the pinned input does not carry this file"
      return 2
    fi
    if [ "$(sha256sum -- "$input_root/$path" | cut -d' ' -f1)" != "$sha" ]; then
      fail_row "source $path" "digest mismatch: expected $sha"
      return 2
    fi
    pass_row "source $path $sha"
  done < <(tail -n +2 "$PINS")

  digest=$(tree_digest "$staged")
  files=$(count_files "$staged")
  sha=$(awk -F'\t' '$2 == "tree" { print $4 }' "$PINS" | head -n 1)
  if [ "$digest" != "$sha" ]; then
    fail_row tree "digest mismatch: expected $sha, computed $digest over $files files"
    return 2
  fi
  pass_row "tree $digest ($files files)"

  while IFS=$'\t' read -r kind role path sha; do
    [ "$role" = reference ] || continue
    if [ -f "$input_root/$path" ]; then
      if [ "$(sha256sum -- "$input_root/$path" | cut -d' ' -f1)" != "$sha" ]; then
        fail_row "reference $path" "digest mismatch: expected $sha"
        return 2
      fi
      ref_checked=$((ref_checked + 1))
    else
      ref_missing=$((ref_missing + 1))
    fi
  done < <(tail -n +2 "$PINS")
  pass_row "reference checked=$ref_checked not-carried=$ref_missing"

  while IFS=$'\t' read -r kind role path sha; do
    [ "$role" = recipe ] || continue
    if [ ! -f "$repo_root/$path" ]; then
      fail_row "recipe $path" "the pinned recipe file is missing"
      return 2
    fi
    if [ "$(sha256sum -- "$repo_root/$path" | cut -d' ' -f1)" != "$sha" ]; then
      fail_row "recipe $path" "digest mismatch: expected $sha"
      return 2
    fi
    pass_row "recipe $path"
  done < <(tail -n +2 "$PINS")

  return 0
}

# Transform 1: delete every .lem line whose first token is `declare {lean}` or
# `declare lean`. The upstream Lem package has no Lean backend.
run_transform_1() {
  local file count total=0 files=0 tmp
  while IFS= read -r -d '' file; do
    tmp=$file.cerberus_oracle.tmp
    count=$(awk '/^[ \t]*declare[ \t]+([{]lean[}]|lean)([ \t]|$)/ { n++; next }
                 { print }
                 END { print (n + 0) > "/dev/stderr" }' "$file" 2>&1 > "$tmp")
    case $count in
      ''|*[!0-9]*)
        rm -f -- "$tmp"
        fail_row transform-1 "cannot count the declare lines of $file"
        return 1
        ;;
    esac
    mv -- "$tmp" "$file" || { fail_row transform-1 "cannot rewrite $file"; return 1; }
    total=$((total + count))
    files=$((files + 1))
  done < <(find . -name '*.lem' -type f -print0 | sort -z)
  if [ "$files" -eq 0 ]; then
    fail_row transform-1 "the source slice carries no .lem files"
    return 1
  fi
  if [ "$total" -eq 0 ]; then
    fail_row transform-1 "no declare {lean} or declare lean line matched"
    return 1
  fi
  pass_row "transform-1 deleted $total declare lines in $files .lem files"
}

# Transform 2: remove `lean` from the target sets of .lem declarations, which
# are `{name; name; ...}` groups outside `(* ... *)` comments. Comments are
# copied verbatim, so a `{lean}` quoted inside one is not a target set.
T2_EDIT_AWK='
function trim(s) { sub(/^[ \t]+/, "", s); sub(/[ \t]+$/, "", s); return s }
function isident(s) { return s ~ /^[A-Za-z_][A-Za-z0-9_]*$/ }
function xform(text,   out, i, j, pre, content, post, n, parts, k, ok, joined, m) {
  out = ""
  while ((i = index(text, "{")) > 0) {
    pre = substr(text, 1, i - 1)
    j = index(substr(text, i + 1), "}")
    if (j == 0) return out text
    content = substr(text, i + 1, j - 1)
    post = substr(text, i + 1 + j)
    n = split(content, parts, ";")
    ok = (n >= 1)
    for (k = 1; k <= n; k++) if (!isident(trim(parts[k]))) ok = 0
    if (ok) {
      m = 0; joined = ""
      for (k = 1; k <= n; k++) {
        if (trim(parts[k]) == "lean") { removed++; continue }
        joined = (m++ ? joined ";" : "") parts[k]
      }
      out = out pre "{" joined "}"
    } else {
      out = out pre "{" content "}"
    }
    text = post
  }
  return out text
}
{
  line = $0; out = ""; i = 1; L = length(line)
  while (i <= L) {
    if (cdepth > 0) {
      a = index(substr(line, i), "(*"); b = index(substr(line, i), "*)")
      if (a == 0 && b == 0) { out = out substr(line, i); i = L + 1 }
      else if (a > 0 && (b == 0 || a < b)) { out = out substr(line, i, a + 1); i += a + 1; cdepth++ }
      else { out = out substr(line, i, b + 1); i += b + 1; cdepth-- }
    } else {
      a = index(substr(line, i), "(*")
      if (a == 0) { out = out xform(substr(line, i)); i = L + 1 }
      else { out = out xform(substr(line, i, a - 1)) "(*"; i += a + 1; cdepth = 1 }
    }
  }
  print out
}
END { print (removed + 0) > "/dev/stderr" }
'

# Count `{lean}` target groups outside comments in the already edited tree.
T2_CHECK_AWK='
function countlean(text,   n, i, j, content) {
  n = 0
  while ((i = index(text, "{")) > 0) {
    j = index(substr(text, i + 1), "}")
    if (j == 0) break
    content = substr(text, i + 1, j - 1)
    if (content ~ /^[ \t]*lean[ \t]*$/) n++
    text = substr(text, i + 1 + j)
  }
  return n
}
{
  line = $0; i = 1; L = length(line)
  while (i <= L) {
    if (cdepth > 0) {
      a = index(substr(line, i), "(*"); b = index(substr(line, i), "*)")
      if (a == 0 && b == 0) { i = L + 1 }
      else if (a > 0 && (b == 0 || a < b)) { i += a + 1; cdepth++ }
      else { i += b + 1; cdepth-- }
    } else {
      a = index(substr(line, i), "(*")
      if (a == 0) { total += countlean(substr(line, i)); i = L + 1 }
      else { total += countlean(substr(line, i, a - 1)); i += a + 1; cdepth = 1 }
    }
  }
}
END { print (total + 0) }
'

run_transform_2() {
  local file count total=0 remaining=0 tmp
  while IFS= read -r -d '' file; do
    tmp=$file.cerberus_oracle.tmp
    count=$(awk "$T2_EDIT_AWK" "$file" 2>&1 > "$tmp")
    case $count in
      ''|*[!0-9]*)
        rm -f -- "$tmp"
        fail_row transform-2 "cannot count the target sets of $file"
        return 1
        ;;
    esac
    mv -- "$tmp" "$file" || { fail_row transform-2 "cannot rewrite $file"; return 1; }
    total=$((total + count))
  done < <(find . -name '*.lem' -type f -print0 | sort -z)
  while IFS= read -r -d '' file; do
    count=$(awk "$T2_CHECK_AWK" "$file")
    case $count in
      ''|*[!0-9]*)
        fail_row transform-2 "cannot check the target sets of $file"
        return 1
        ;;
    esac
    remaining=$((remaining + count))
  done < <(find . -name '*.lem' -type f -print0 | sort -z)
  if [ "$total" -eq 0 ]; then
    fail_row transform-2 "no lean member matched a target set"
    return 1
  fi
  if [ "$remaining" -ne 0 ]; then
    fail_row transform-2 "$remaining lean target sets remain outside comments"
    return 1
  fi
  pass_row "transform-2 removed $total lean target-set members; $remaining remain outside comments"
}

# Transform 3: the OCaml build has no Coq or runtime dune project, so both
# leave the top-level (dirs ...) list.
run_transform_3() {
  local lines removed tmp=dune.cerberus_oracle.tmp
  if [ ! -f dune ]; then
    fail_row transform-3 "the top-level dune file is missing"
    return 1
  fi
  lines=$(grep -cE '^[ \t]*\(dirs([ \t]|$)' dune)
  if [ "$lines" -ne 1 ]; then
    fail_row transform-3 "expected one top-level (dirs ...) line, found $lines"
    return 1
  fi
  removed=$(awk '
    /^[ \t]*\(dirs([ \t]|$)/ {
      lp = index($0, "(")
      rp = lp + index(substr($0, lp), ")") - 1
      head = substr($0, 1, lp - 1)
      inner = substr($0, lp + 1, rp - lp - 1)
      tail = substr($0, rp)
      n = split(inner, token, /[ \t]+/)
      out = ""
      for (k = 1; k <= n; k++) {
        if (token[k] == "") continue
        if (token[k] == "coq" || token[k] == "runtime") { removed++; continue }
        out = (out == "" ? token[k] : out " " token[k])
      }
      print head "(" out tail
      next
    }
    { print }
    END { print (removed + 0) > "/dev/stderr" }
  ' dune 2>&1 > "$tmp")
  if [ "$removed" != 2 ]; then
    rm -f -- "$tmp"
    fail_row transform-3 "removed $removed of the 2 expected dirs entries (coq, runtime)"
    return 1
  fi
  mv -- "$tmp" dune || { fail_row transform-3 "cannot rewrite dune"; return 1; }
  pass_row "transform-3 removed coq and runtime from the top-level dune (dirs ...) line"
}

# Transform 4: ocaml_frontend does not link the unused monomorphic library.
run_transform_4() {
  local file=ocaml_frontend/dune
  local lines removed
  local tmp=$file.cerberus_oracle.tmp
  if [ ! -f "$file" ]; then
    fail_row transform-4 "$file is missing"
    return 1
  fi
  lines=$(grep -cE '^[ \t]*\(libraries([ \t]|$)' "$file")
  if [ "$lines" -ne 1 ]; then
    fail_row transform-4 "expected one (libraries ...) line in $file, found $lines"
    return 1
  fi
  removed=$(awk '
    /^[ \t]*\(libraries([ \t]|$)/ {
      lp = index($0, "(")
      rp = lp + index(substr($0, lp), ")") - 1
      head = substr($0, 1, lp - 1)
      inner = substr($0, lp + 1, rp - lp - 1)
      tail = substr($0, rp)
      n = split(inner, token, /[ \t]+/)
      out = ""
      for (k = 1; k <= n; k++) {
        if (token[k] == "") continue
        if (token[k] == "monomorphic") { removed++; continue }
        out = (out == "" ? token[k] : out " " token[k])
      }
      print head "(" out tail
      next
    }
    { print }
    END { print (removed + 0) > "/dev/stderr" }
  ' "$file" 2>&1 > "$tmp")
  if [ "$removed" != 1 ]; then
    rm -f -- "$tmp"
    fail_row transform-4 "removed $removed of the one expected libraries entry (monomorphic)"
    return 1
  fi
  mv -- "$tmp" "$file" || { fail_row transform-4 "cannot rewrite $file"; return 1; }
  pass_row "transform-4 removed monomorphic from the ocaml_frontend (libraries ...) line"
}

# Transform 5: the Makefile parses the Lean copy manifest before any target
# runs and fails closed without it; the OCaml build copies no Lean file.
run_transform_5() {
  local file=lean_frontend/handwritten_copy.manifest
  local tmp=$file.cerberus_oracle.tmp
  if ! mkdir -p lean_frontend; then
    fail_row transform-5 "cannot create lean_frontend"
    return 1
  fi
  if ! printf 'Main.lean\n' > "$tmp" || ! mv -- "$tmp" "$file"; then
    rm -f -- "$tmp"
    fail_row transform-5 "cannot create $file"
    return 1
  fi
  if [ "$(cat "$file")" != Main.lean ]; then
    fail_row transform-5 "$file does not contain Main.lean"
    return 1
  fi
  pass_row "transform-5 created $file"
}

run_build() {
  cd -- "$work/src" || { fail_row build "cannot enter $work/src"; return 1; }

  run_transform_1 || return 1
  run_transform_2 || return 1
  run_transform_3 || return 1
  run_transform_4 || return 1
  run_transform_5 || return 1

  if make prelude-src > "$work/prelude.log" 2>&1; then
    pass_row "prelude-src regenerated ocaml_frontend/generated and sibylfs/generated (log $work/prelude.log)"
  else
    fail_row prelude-src "make prelude-src failed; see $work/prelude.log"
    return 1
  fi

  if dune build backend/driver/main.exe > "$work/dune.log" 2>&1; then
    local conflicts sentences
    conflicts=$(grep -c 'was arbitrarily resolved' "$work/dune.log")
    sentences=$(sed -n 's/^Read \([0-9][0-9]*\) sample input sentences.*/\1/p' "$work/dune.log" | head -n 1)
    pass_row "dune-build built backend/driver/main.exe with $conflicts menhir conflict warnings, ${sentences:-0} sample sentences (log $work/dune.log)"
  else
    fail_row dune-build "dune build backend/driver/main.exe failed; see $work/dune.log"
    return 1
  fi

  local exe=$work/src/_build/default/backend/driver/main.exe size digest
  if [ ! -f "$exe" ]; then
    fail_row binary "dune reported success but $exe is missing"
    return 1
  fi
  size=$(stat -c %s "$exe")
  digest=$(sha256sum -- "$exe" | cut -d' ' -f1)
  pass_row "binary $exe $size bytes sha256 $digest"
  return 0
}

main() {
  local input_root staged rc

  while [ "$#" -gt 0 ]; do
    case $1 in
      --source)
        [ "$#" -ge 2 ] || die_usage "missing value for --source"
        source_dir=$2
        shift 2
        ;;
      --tarball)
        [ "$#" -ge 2 ] || die_usage "missing value for --tarball"
        tarball=$2
        shift 2
        ;;
      --work)
        [ "$#" -ge 2 ] || die_usage "missing value for --work"
        work=$2
        shift 2
        ;;
      --nixpkgs)
        [ "$#" -ge 2 ] || die_usage "missing value for --nixpkgs"
        nixpkgs=$2
        shift 2
        ;;
      --check-only)
        check_only=1
        shift
        ;;
      --help|-h)
        usage
        exit 0
        ;;
      *)
        die_usage "unknown argument: $1"
        ;;
    esac
  done

  if [ -n "$source_dir" ] && [ -n "$tarball" ]; then
    die_usage "give exactly one of --source and --tarball"
  fi
  if [ -z "$source_dir" ] && [ -z "$tarball" ]; then
    die_usage "give one of --source and --tarball"
  fi
  if [ -n "$source_dir" ] && [ ! -d "$source_dir" ]; then
    die_usage "--source $source_dir is not a directory"
  fi
  if [ -n "$tarball" ] && [ ! -f "$tarball" ]; then
    die_usage "--tarball $tarball is not a file"
  fi
  if [ -n "$nixpkgs" ] && [ ! -d "$nixpkgs" ]; then
    die_usage "--nixpkgs $nixpkgs is not a directory"
  fi
  if [ "$check_only" -eq 1 ] && [ -n "$work" ]; then
    die_usage "--work is not used with --check-only"
  fi
  if [ "$check_only" -eq 0 ] && [ -z "$work" ]; then
    die_usage "--work DIR is required unless --check-only is given"
  fi

  if ! valid_table "$VERSIONS" "$VERSIONS_HEADER"; then
    fail_row versions "versions.tsv is missing its header or is not sorted under LC_ALL=C"
    summarize
    exit 2
  fi
  if ! resolve_toolchain; then
    fail_row versions "$error_detail"
    summarize
    exit 2
  fi
  if ! check_versions; then
    fail_row versions "$error_detail"
    summarize
    exit 2
  fi
  pass_row "versions $n_tools tools, $n_libs libs (source: $toolchain_source)"

  if ! valid_table "$PINS" "$PINS_HEADER"; then
    fail_row pins "pins.tsv is missing its header or is not sorted under LC_ALL=C"
    summarize
    exit 2
  fi
  if ! check_pins_table; then
    fail_row pins "$error_detail"
    summarize
    exit 2
  fi
  pass_row "pins $PINS_COUNTS"

  if [ "$check_only" -eq 1 ]; then
    input_root=$(mktemp -d) || { fail_row input "cannot create a temporary directory"; summarize; exit 2; }
    cleanup_dirs+=("$input_root")
  else
    mkdir -p -- "$work" || { fail_row build "cannot create $work"; summarize; exit 2; }
    input_root=$work/input
    rm -rf -- "$input_root"
  fi
  if [ -n "$tarball" ]; then
    if ! mkdir -p -- "$input_root"; then
      fail_row input "cannot create $input_root"
      summarize
      exit 2
    fi
    if ! tar -xf "$tarball" -C "$input_root"; then
      fail_row input "cannot extract $tarball"
      summarize
      exit 2
    fi
  else
    input_root=$source_dir
  fi

  if [ "$check_only" -eq 1 ]; then
    staged=$(mktemp -d) || { fail_row tree "cannot create a temporary directory"; summarize; exit 2; }
    cleanup_dirs+=("$staged")
  else
    staged=$work/src
    rm -rf -- "$staged"
  fi

  if ! stage_slice "$input_root" "$staged"; then
    fail_row tree "$error_detail"
    summarize
    exit 2
  fi

  preflight "$input_root" "$staged"
  rc=$?
  if [ "$rc" -ne 0 ]; then
    summarize
    exit 2
  fi

  if [ "$check_only" -eq 1 ]; then
    summarize
    exit 0
  fi

  if [ -n "$tarball" ]; then
    rm -rf -- "$work/input"
  fi

  if ! run_build; then
    summarize
    exit 1
  fi

  summarize
  exit 0
}

main "$@"
