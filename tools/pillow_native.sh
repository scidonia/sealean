#!/usr/bin/env bash
# usage: bash tools/pillow_native.sh --check --pillow-12 DIR --pillow-13 DIR --libjpeg DIR
#                                     [--root DIR] [--work DIR] [--cc CC] [--python PYTHON] [--keep]
#        bash tools/pillow_native.sh --help
#
# Verify the pinned Pillow 12.3.0 and 13.0.0 trees and the pinned
# libjpeg-turbo 3.1.4 tree against c/pillow/pins.tsv, build libjpeg with
# AddressSanitizer and UndefinedBehaviorSanitizer, build both Pillow trees
# against that library, and drive the SOF3 witness and the geometry probe
# through the instrumented decoder.
#
# Five identity groups are checked before anything is built: the two Pillow
# trees, libjpeg, the cmake-generated jconfig.h and the two witness fixtures.
# The build steps are libjpeg-turbo, Pillow 12.3.0 and Pillow 13.0.0. The
# geometry probe shows that the SOF3 stream asks for a 1/2 scale and libjpeg
# ignores it (output 1200x1100), while the baseline DCT stream honours it
# (output 600x550). The witness legs then show Pillow 12.3.0 aborting with an
# AddressSanitizer heap-buffer-overflow on the SOF3 stream, Pillow 13.0.0
# rejecting the same stream in its geometry guard, Pillow 12.3.0 decoding the
# baseline DCT stream 600x550, and Pillow 13.0.0 decoding the SOF3 stream
# 1200x1100 when the draft asks for the full size, all with no report on the
# two 13.0.0 legs.
#
# The tool is offline: it never fetches, and it writes only under the work
# directory. A --work directory is reused across runs and is never removed;
# the default temporary directory is removed on exit unless --keep is given.
#
# Exit status: 0 when every check passed, 1 when a check failed, 2 for a usage
# or setup error.

set -euo pipefail

export LC_ALL=C
export TZ=UTC
export PYTHONDONTWRITEBYTECODE=1

PILLOW12_VERSION=12.3.0
PILLOW13_VERSION=13.0.0
LIBJPEG_VERSION=3.1.4
JPEGLIB_ABI=6.2
SANITIZER_FLAGS='-fsanitize=address,undefined -fno-omit-frame-pointer -g -O1'
SANITIZER_FLAG_ARGS=(-fsanitize=address,undefined -fno-omit-frame-pointer -g -O1)

# The report the 12.3.0 SOF3 leg must carry, as observed on the pinned trees.
ASAN_NEEDLES=(
  'ERROR: AddressSanitizer: heap-buffer-overflow'
  'WRITE of size 1200'
  'jcopy_sample_rows'
  'jutils.c:121'
  'sep_upsample'
  'jdsample.c:100'
  'process_data_simple_main'
  'jdmainct.c:317'
  'jpeg_read_scanlines'
  'jdapistd.c:359'
  'ImagingJpegDecode'
  'JpegDecode.c:252'
  '_setimage'
  'decode.c:230'
  '600-byte region'
  '0 bytes after'
)

PROG=pillow_native.sh

script_dir=${BASH_SOURCE[0]%/*}
if [ "$script_dir" = "${BASH_SOURCE[0]}" ]; then
  script_dir=.
fi
root=$(cd "$script_dir/.." && pwd -P)

CC=${CC:-cc}
PYTHON=${PYTHON:-python3}
CHECK=0
KEEP=0
WORK=
ROOT_OPT=
PILLOW12=
PILLOW13=
LIBJEG=

usage() {
  cat <<'EOF'
usage: bash tools/pillow_native.sh --check --pillow-12 DIR --pillow-13 DIR --libjpeg DIR
                                   [--root DIR] [--work DIR] [--cc CC] [--python PYTHON] [--keep]
       bash tools/pillow_native.sh --help

  --check         required: run the identity, build, geometry and witness checks
  --pillow-12 DIR Pillow 12.3.0 source tree (contains src/PIL/_version.py)
  --pillow-13 DIR Pillow 13.0.0 source tree
  --libjpeg DIR   libjpeg-turbo 3.1.4 source tree (contains CMakeLists.txt)
  --root DIR      repository root holding c/pillow and tests/pillow
                  (default: the parent of this script's directory)
  --work DIR      work directory to build in and reuse (default: a new
                  temporary directory); a named directory is never removed
  --cc CC         C compiler for libjpeg and the probe (default: $CC, else cc)
  --python PY     Python interpreter for Pillow and the harness
                  (default: $PYTHON, else python3)
  --keep          keep the default temporary work directory on exit
  --help          print this usage

The tool never fetches anything and writes only under the work directory. The
Pillow trees are copied before they are built, so the supplied trees stay
pristine; libjpeg is built out of tree against a staged prefix.

Exit status: 0 when every check passed, 1 when a check failed, 2 for a usage
or setup error.
EOF
}

die_usage() {
  printf '%s: %s\n' "$PROG" "$1" >&2
  usage >&2
  exit 2
}

die_setup() {
  printf '%s: %s\n' "$PROG" "$1" >&2
  exit 2
}

sha256_of() {
  sha256sum -- "$1" | cut -d' ' -f1
}

info() {
  printf 'pillow-native: %s\n' "$1"
}

passed=0
failed=0

pass_line() {
  printf 'PASS %s\n' "$1"
  passed=$((passed + 1))
}

fail_line() {
  printf 'FAIL %s\n' "$1"
  failed=$((failed + 1))
}

finish() {
  printf '%d passed, %d failed\n' "$passed" "$failed"
  if [ "$failed" -gt 0 ]; then
    exit 1
  fi
  exit 0
}

# --- command line -------------------------------------------------------

while [ "$#" -gt 0 ]; do
  case "$1" in
    --check)
      CHECK=1
      shift
      ;;
    --pillow-12)
      [ "$#" -ge 2 ] || die_usage "missing value for --pillow-12"
      PILLOW12=$2
      shift 2
      ;;
    --pillow-13)
      [ "$#" -ge 2 ] || die_usage "missing value for --pillow-13"
      PILLOW13=$2
      shift 2
      ;;
    --libjpeg)
      [ "$#" -ge 2 ] || die_usage "missing value for --libjpeg"
      LIBJEG=$2
      shift 2
      ;;
    --root)
      [ "$#" -ge 2 ] || die_usage "missing value for --root"
      ROOT_OPT=$2
      shift 2
      ;;
    --work)
      [ "$#" -ge 2 ] || die_usage "missing value for --work"
      WORK=$2
      shift 2
      ;;
    --cc)
      [ "$#" -ge 2 ] || die_usage "missing value for --cc"
      CC=$2
      shift 2
      ;;
    --python)
      [ "$#" -ge 2 ] || die_usage "missing value for --python"
      PYTHON=$2
      shift 2
      ;;
    --keep)
      KEEP=1
      shift
      ;;
    --help)
      usage
      exit 0
      ;;
    *)
      die_usage "unknown argument: $1"
      ;;
  esac
done

[ "$CHECK" -eq 1 ] || die_usage "--check is required"
[ -n "$PILLOW12" ] || die_usage "--pillow-12 DIR is required"
[ -n "$PILLOW13" ] || die_usage "--pillow-13 DIR is required"
[ -n "$LIBJEG" ] || die_usage "--libjpeg DIR is required"

[ -d "$PILLOW12" ] || die_setup "Pillow 12.3.0 source directory not found: $PILLOW12"
[ -d "$PILLOW13" ] || die_setup "Pillow 13.0.0 source directory not found: $PILLOW13"
[ -d "$LIBJEG" ] || die_setup "libjpeg-turbo source directory not found: $LIBJEG"
PILLOW12=$(cd "$PILLOW12" && pwd -P)
PILLOW13=$(cd "$PILLOW13" && pwd -P)
LIBJEG=$(cd "$LIBJEG" && pwd -P)

if [ -n "$ROOT_OPT" ]; then
  [ -d "$ROOT_OPT" ] || die_setup "root directory not found: $ROOT_OPT"
  root=$(cd "$ROOT_OPT" && pwd -P)
fi

PINS=$root/c/pillow/pins.tsv
WITNESS=$root/tests/pillow/native_witness.py
PROBE_SRC=$root/tests/pillow/jpeg_geometry.c
FIXTURE_SOF3=$root/c/pillow/witness/sof3_1200x1100.jpg
FIXTURE_BASELINE=$root/c/pillow/witness/baseline_dct_1200x1100.jpg

[ -f "$PINS" ] || die_setup "pins file not found: $PINS"
[ -f "$WITNESS" ] || die_setup "witness harness not found: $WITNESS"
[ -f "$PROBE_SRC" ] || die_setup "geometry probe not found: $PROBE_SRC"

# --- work directory -----------------------------------------------------

ephemeral=0
work=

cleanup() {
  if [ "$ephemeral" -eq 1 ] && [ "$KEEP" -eq 0 ] && [ -n "$work" ]; then
    rm -rf "$work"
  fi
}
trap cleanup EXIT

if [ -n "$WORK" ]; then
  work=$(realpath -m -- "$WORK")
  case "$work" in
    "$root" | "$root"/*)
      die_setup "--work must be outside the repository root: $work"
      ;;
  esac
  mkdir -p "$work" || die_setup "cannot create work directory: $work"
  work=$(cd "$work" && pwd -P)
else
  work=$(mktemp -d "${TMPDIR:-/tmp}/pillow-native.XXXXXX") ||
    die_setup "cannot create a temporary work directory"
  ephemeral=1
fi

LOG=$work/logs
mkdir -p "$LOG"
info "work $work"

# --- preflight ----------------------------------------------------------

command -v "$CC" >/dev/null 2>&1 || die_setup "compiler not found: $CC"
command -v cmake >/dev/null 2>&1 || die_setup "cmake not found"
command -v "$PYTHON" >/dev/null 2>&1 || die_setup "python not found: $PYTHON"

if ! "$PYTHON" -c 'import setuptools, pybind11' >"$LOG/python-imports.log" 2>&1; then
  cat "$LOG/python-imports.log" >&2
  die_setup "python cannot import setuptools and pybind11; set PYTHONPATH to their site-packages"
fi

python_include=$("$PYTHON" -c 'import sysconfig; print(sysconfig.get_paths().get("include", ""))')
if [ -z "$python_include" ] || [ ! -f "$python_include/Python.h" ]; then
  die_setup "Python headers not found (sysconfig include: ${python_include:-none})"
fi

libasan=$("$CC" -print-file-name=libasan.so)
[ -f "$libasan" ] || die_setup "libasan.so not found for $CC (got: $libasan)"

symbolizer=$(command -v llvm-symbolizer || true)

cc_version=$("$CC" --version 2>&1 || true)
cc_version=${cc_version%%$'\n'*}
cmake_version=$(cmake --version 2>&1 || true)
cmake_version=${cmake_version%%$'\n'*}
python_version=$("$PYTHON" -V 2>&1 || true)

info "cc $cc_version"
info "cmake $cmake_version"
info "python $python_version"
info "asan $libasan"
info "asan-symbolizer ${symbolizer:-none}"
info "sanitizer $SANITIZER_FLAGS"

# --- identity -----------------------------------------------------------

pin_digest() { # ROLE GROUP PATH
  awk -F'\t' -v role="$1" -v group="$2" -v path="$3" \
    '$1 == role && $2 == group && $3 == path {print $4; exit}' "$PINS"
}

verify_group() { # GROUP TREE CATEGORY
  local group=$1 tree=$2 category=$3
  local role root_name path sha rows=0 file found

  while IFS=$'\t' read -r role root_name path sha; do
    [ "$role" = "pinned" ] || continue
    [ "$root_name" = "$group" ] || continue
    rows=$((rows + 1))
    file=$tree/$path
    if [ ! -f "$file" ]; then
      printf 'FAIL identity %s %s: missing\n' "$category" "$path"
      failed=$((failed + 1))
      return 1
    fi
    found=$(sha256_of "$file")
    if [ "$found" != "$sha" ]; then
      printf 'FAIL identity %s %s: sha256 mismatch (expected %s, found %s)\n' \
        "$category" "$path" "$sha" "$found"
      failed=$((failed + 1))
      return 1
    fi
  done <"$PINS"

  if [ "$rows" -eq 0 ]; then
    die_setup "pins.tsv has no pinned rows for $group"
  fi
  return 0
}

verify_pillow_tree() { # GROUP CATEGORY TREE VERSION
  local group=$1 category=$2 tree=$3 version=$4
  local file found

  info "pillow $version $tree"
  verify_group "$group" "$tree" "$category" || return 1

  file=$tree/src/PIL/_version.py
  if [ ! -f "$file" ]; then
    printf 'FAIL identity %s src/PIL/_version.py: missing\n' "$category"
    failed=$((failed + 1))
    return 1
  fi
  found=$(awk -F'"' '/^__version__ = "/ {print $2; exit}' "$file")
  if [ "$found" != "$version" ]; then
    printf 'FAIL identity %s src/PIL/_version.py: version mismatch (expected %s, found %s)\n' \
      "$category" "$version" "${found:-absent}"
    failed=$((failed + 1))
    return 1
  fi

  pass_line "identity $category"
}

verify_libjpeg_tree() { # TREE
  local tree=$1
  local file=$tree/CMakeLists.txt found

  info "libjpeg libjpeg-turbo $LIBJPEG_VERSION $tree"
  verify_group libjpeg "$tree" libjpeg-turbo || return 1

  if [ ! -f "$file" ]; then
    printf 'FAIL identity libjpeg-turbo CMakeLists.txt: missing\n'
    failed=$((failed + 1))
    return 1
  fi
  if ! grep -Fxq -- "set(VERSION $LIBJPEG_VERSION)" "$file"; then
    found=$(awk -F'[()]' '/^set\(VERSION / {print $2; exit}' "$file")
    printf 'FAIL identity libjpeg-turbo CMakeLists.txt: version mismatch (expected %s, found %s)\n' \
      "$LIBJPEG_VERSION" "${found:-absent}"
    failed=$((failed + 1))
    return 1
  fi

  pass_line "identity libjpeg-turbo"
}

verify_jconfig() { # BUILD_DIR
  local build=$1
  local file=$build/jconfig.h expected found

  expected=$(pin_digest generated libjpeg-build jconfig.h)
  [ -n "$expected" ] || die_setup "pins.tsv has no generated jconfig.h row"

  if [ ! -f "$file" ]; then
    printf 'FAIL identity libjpeg-config %s: missing\n' "$file"
    failed=$((failed + 1))
    return 1
  fi
  found=$(sha256_of "$file")
  if [ "$found" != "$expected" ]; then
    printf 'FAIL identity libjpeg-config %s: sha256 mismatch (expected %s, found %s)\n' \
      "$file" "$expected" "$found"
    failed=$((failed + 1))
    return 1
  fi

  pass_line "identity libjpeg-config"
}

verify_fixtures() {
  local role group path sha rows=0 file found

  while IFS=$'\t' read -r role group path sha; do
    [ "$role" = "fixture" ] || continue
    [ "$group" = "repo" ] || continue
    rows=$((rows + 1))
    file=$root/$path
    if [ ! -f "$file" ]; then
      printf 'FAIL identity fixtures %s: missing\n' "$path"
      failed=$((failed + 1))
      return 1
    fi
    found=$(sha256_of "$file")
    if [ "$found" != "$sha" ]; then
      printf 'FAIL identity fixtures %s: sha256 mismatch (expected %s, found %s)\n' \
        "$path" "$sha" "$found"
      failed=$((failed + 1))
      return 1
    fi
    info "fixture $path $(wc -c <"$file") bytes"
  done <"$PINS"

  if [ "$rows" -eq 0 ]; then
    die_setup "pins.tsv has no fixture rows"
  fi

  pass_line "identity fixtures"
}

if ! verify_pillow_tree pillow123 pillow-12.3.0 "$PILLOW12" "$PILLOW12_VERSION"; then
  finish
fi
if ! verify_pillow_tree pillow130 pillow-13.0.0 "$PILLOW13" "$PILLOW13_VERSION"; then
  finish
fi
if ! verify_libjpeg_tree "$LIBJEG"; then
  finish
fi

# --- libjpeg configuration and build ------------------------------------

build_dir=$work/libjpeg-build
prefix=$work/prefix
mkdir -p "$build_dir" "$prefix"

if [ -f "$build_dir/CMakeCache.txt" ]; then
  cached_source=$(awk -F= '/^CMAKE_HOME_DIRECTORY:/ {print $2; exit}' "$build_dir/CMakeCache.txt")
  if [ -n "$cached_source" ] && [ "$cached_source" != "$LIBJEG" ]; then
    info "discard $build_dir (configured for $cached_source)"
    rm -rf "$build_dir"
    mkdir -p "$build_dir"
  fi
fi

if ! cmake -S "$LIBJEG" -B "$build_dir" \
  -DCMAKE_BUILD_TYPE=RelWithDebInfo \
  -DCMAKE_POSITION_INDEPENDENT_CODE=ON \
  -DENABLE_SHARED=OFF \
  -DWITH_SIMD=OFF \
  -DCMAKE_INSTALL_PREFIX="$prefix" \
  -DCMAKE_C_FLAGS="$SANITIZER_FLAGS" \
  -DCMAKE_CXX_FLAGS="$SANITIZER_FLAGS" \
  >"$LOG/configure-libjpeg.log" 2>&1; then
  fail_line "build libjpeg-turbo cmake-configure: see $LOG/configure-libjpeg.log"
  finish
fi

if ! verify_jconfig "$build_dir"; then
  finish
fi
if ! verify_fixtures; then
  finish
fi

if ! cmake --build "$build_dir" --target jpeg-static --parallel \
  >"$LOG/build-libjpeg.log" 2>&1; then
  fail_line "build libjpeg-turbo cmake-build: see $LOG/build-libjpeg.log"
  finish
fi
stage_missing=
stage_libjpeg() {
  local archive header

  archive=$(find "$build_dir" -maxdepth 2 -name libjpeg.a -print -quit)
  if [ -z "$archive" ]; then
    stage_missing="libjpeg.a under $build_dir"
    return 1
  fi
  if [ ! -f "$build_dir/jconfig.h" ]; then
    stage_missing="jconfig.h under $build_dir"
    return 1
  fi
  for header in jerror.h jmorecfg.h jpeglib.h; do
    if [ ! -f "$LIBJEG/src/$header" ]; then
      stage_missing="src/$header"
      return 1
    fi
  done

  mkdir -p "$prefix/lib" "$prefix/include"
  if ! cp "$archive" "$prefix/lib/libjpeg.a"; then
    stage_missing="copy of $archive"
    return 1
  fi
  cp "$LIBJEG/src/jpeglib.h" "$LIBJEG/src/jmorecfg.h" "$LIBJEG/src/jerror.h" \
    "$build_dir/jconfig.h" "$prefix/include/"
  return 0
}

if ! stage_libjpeg; then
  fail_line "build libjpeg-turbo stage: missing installed $stage_missing"
  finish
fi
pass_line "build libjpeg-turbo"

# --- Pillow copies and builds -------------------------------------------

group_mismatch_path=
group_mismatch_kind=

check_group_digests() { # GROUP TREE
  local group=$1 tree=$2 role root_name path sha found rows=0

  group_mismatch_path=
  group_mismatch_kind=
  while IFS=$'\t' read -r role root_name path sha; do
    [ "$role" = "pinned" ] || continue
    [ "$root_name" = "$group" ] || continue
    rows=$((rows + 1))
    if [ ! -f "$tree/$path" ]; then
      group_mismatch_path=$path
      group_mismatch_kind=missing
      return 1
    fi
    found=$(sha256_of "$tree/$path")
    if [ "$found" != "$sha" ]; then
      group_mismatch_path=$path
      group_mismatch_kind="sha256 mismatch (expected $sha, found $found)"
      return 1
    fi
  done <"$PINS"

  if [ "$rows" -eq 0 ]; then
    group_mismatch_path=$group
    group_mismatch_kind="pins.tsv has no pinned rows"
    return 1
  fi
  return 0
}

copy_detail=
prepare_pillow() { # SRC DST GROUP
  local src=$1 dst=$2 group=$3

  copy_detail=
  if [ -d "$dst" ] && check_group_digests "$group" "$dst"; then
    info "reuse $dst"
    return 0
  fi

  rm -rf "$dst"
  mkdir -p "$dst"
  if ! cp -a "$src/." "$dst/"; then
    copy_detail="copy of $src failed"
    return 1
  fi
  rm -rf "$dst/build" "$dst/dist"
  rm -rf "$dst"/src/*.egg-info
  rm -f "$dst"/src/PIL/*.so

  if ! check_group_digests "$group" "$dst"; then
    copy_detail="${group_mismatch_path:-copy}: ${group_mismatch_kind:-digest mismatch}"
    return 1
  fi
  info "copied $dst"
  return 0
}

build_detail=
build_pillow() { # DIR CATEGORY
  local dir=$1 category=$2 candidate ext=

  build_detail=
  if ! (
    cd "$dir" &&
      env \
        CFLAGS="$SANITIZER_FLAGS" \
        CXXFLAGS="$SANITIZER_FLAGS" \
        LDFLAGS="$SANITIZER_FLAGS -L$prefix/lib -L$prefix/lib64" \
        CPPFLAGS="-I$prefix/include" \
        CC="$CC" \
        JPEG_ROOT="$prefix" \
        PKG_CONFIG_PATH="$prefix/lib/pkgconfig:$prefix/lib64/pkgconfig" \
        "$PYTHON" setup.py build_clib build_ext --inplace \
        --disable-zlib --disable-freetype
  ) >"$LOG/build-$category.log" 2>&1; then
    build_detail="setup.py failed: see $LOG/build-$category.log"
    return 1
  fi

  for candidate in "$dir"/src/PIL/_imaging*.so; do
    if [ -e "$candidate" ]; then
      ext=$candidate
      break
    fi
  done
  if [ -z "$ext" ]; then
    build_detail="no _imaging extension built: see $LOG/build-$category.log"
    return 1
  fi
  return 0
}

if ! prepare_pillow "$PILLOW12" "$work/pillow-12.3.0" pillow123; then
  fail_line "build pillow-12.3.0 ${copy_detail:-copy failed}"
  finish
fi
if ! build_pillow "$work/pillow-12.3.0" pillow-12.3.0; then
  fail_line "build pillow-12.3.0 ${build_detail:-build failed}"
  finish
fi
pass_line "build pillow-12.3.0"

if ! prepare_pillow "$PILLOW13" "$work/pillow-13.0.0" pillow130; then
  fail_line "build pillow-13.0.0 ${copy_detail:-copy failed}"
  finish
fi
if ! build_pillow "$work/pillow-13.0.0" pillow-13.0.0; then
  fail_line "build pillow-13.0.0 ${build_detail:-build failed}"
  finish
fi
pass_line "build pillow-13.0.0"

# --- geometry probe -----------------------------------------------------

if ! "$CC" -std=c11 -Wall -Wextra "${SANITIZER_FLAG_ARGS[@]}" \
  -I"$prefix/include" "$PROBE_SRC" \
  -o "$work/jpeg_geometry" -L"$prefix/lib" -L"$prefix/lib64" -ljpeg -lm \
  >"$LOG/compile-jpeg_geometry.log" 2>&1; then
  fail_line "geometry probe-compile: see $LOG/compile-jpeg_geometry.log"
  finish
fi

probe_status=0
probe_image=
probe_output=
probe_components=

run_probe() { # NAME FIXTURE
  local name=$1 fixture=$2
  local out=$LOG/probe-$name.out
  local err=$LOG/probe-$name.err
  local status=0

  env LD_PRELOAD="$libasan" ASAN_OPTIONS=detect_leaks=0 \
    "$work/jpeg_geometry" "$fixture" 2 >"$out" 2>"$err" || status=$?

  if [ -s "$out" ]; then
    cat "$out"
  fi
  if [ -s "$err" ]; then
    sed 's/^/geometry-probe: /' "$err"
  fi

  probe_status=$status
  probe_image=$(awk '{for (i = 1; i < NF; i++) if ($i == "image") {print $(i + 1); exit}}' "$out")
  probe_output=$(awk '{for (i = 1; i < NF; i++) if ($i == "output") {print $(i + 1); exit}}' "$out")
  probe_components=$(awk '{for (i = 1; i < NF; i++) if ($i == "components") {print $(i + 1); exit}}' "$out")
}

run_probe sof3 "$FIXTURE_SOF3"
sof3_probe_status=$probe_status
sof3_image=$probe_image
sof3_output=$probe_output
sof3_components=$probe_components

run_probe baseline "$FIXTURE_BASELINE"
baseline_probe_status=$probe_status
baseline_image=$probe_image
baseline_output=$probe_output
baseline_components=$probe_components

# --- witness legs -------------------------------------------------------

leg_ok=0
leg_detail=
leg_result=
leg_pillow=
leg_jpeglib=
leg_turbo=
leg_size=
leg_draft=
leg_asan=0

run_leg() { # ID PILLOW_DIR WITNESS MODE EXPECTATION EXPECTED_PILLOW [SIZE]
  local id=$1 dir=$2 witness=$3 mode=$4 expectation=$5 expected_pillow=$6
  local size=${7:-512}
  local out=$LOG/leg-$id.out
  local err=$LOG/leg-$id.err
  local status=0 identity fields=() i why=

  env LD_PRELOAD="$libasan" ASAN_OPTIONS=detect_leaks=0 \
    PYTHONPATH="$dir/src" \
    "$PYTHON" "$WITNESS" --witness "$witness" --mode "$mode" --size "$size" \
    >"$out" 2>"$err" || status=$?

  if [ -s "$out" ]; then
    cat "$out"
  fi

  leg_ok=0
  leg_detail=
  leg_result=
  leg_pillow=
  leg_jpeglib=
  leg_turbo=
  leg_size=$(awk '/^size / {print $2; exit}' "$out")
  leg_draft=$(awk '/^draft / {print $2; exit}' "$out")
  leg_asan=$(grep -c -- 'ERROR: AddressSanitizer' "$err" || true)
  leg_asan=${leg_asan:-0}

  identity=$(awk '/^sof3_witness:/ {print; exit}' "$out")
  read -r -a fields <<<"$identity"
  for ((i = 0; i + 1 < ${#fields[@]}; i++)); do
    case "${fields[i]}" in
      pillow) leg_pillow=${fields[i + 1]} ;;
      jpeglib) leg_jpeglib=${fields[i + 1]} ;;
      libjpeg-turbo) leg_turbo=${fields[i + 1]} ;;
    esac
  done

  case "$expectation" in
    asan)
      leg_result=asan-abort
      if [ "$status" -eq 0 ]; then
        why="exit 0 instead of the sanitizer abort"
      fi
      if [ "$leg_pillow" != "$expected_pillow" ]; then
        why="${why:+$why; }pillow ${leg_pillow:-absent} instead of $expected_pillow"
      fi
      if [ "$leg_jpeglib" != "$JPEGLIB_ABI" ]; then
        why="${why:+$why; }jpeglib ${leg_jpeglib:-absent} instead of $JPEGLIB_ABI"
      fi
      if [ "$leg_turbo" != "$LIBJPEG_VERSION" ]; then
        why="${why:+$why; }libjpeg-turbo ${leg_turbo:-absent} instead of $LIBJPEG_VERSION"
      fi
      if [ "$leg_size" != "1200x1100" ]; then
        why="${why:+$why; }size ${leg_size:-absent} instead of 1200x1100"
      fi
      if [ "$leg_draft" != "600x550" ]; then
        why="${why:+$why; }draft ${leg_draft:-absent} instead of 600x550"
      fi
      if [ "$leg_asan" -lt 1 ]; then
        why="${why:+$why; }no AddressSanitizer report"
      fi
      local needle
      for needle in "${ASAN_NEEDLES[@]}"; do
        if ! grep -Fq -- "$needle" "$err"; then
          why="${why:+$why; }report lacks '$needle'"
        fi
      done
      ;;
    reject)
      leg_result="guard-rejected OSError broken-data-stream"
      if [ "$status" -ne 0 ]; then
        why="exit $status instead of 0"
      fi
      if [ "$leg_pillow" != "$expected_pillow" ]; then
        why="${why:+$why; }pillow ${leg_pillow:-absent} instead of $expected_pillow"
      fi
      if [ "$leg_jpeglib" != "$JPEGLIB_ABI" ]; then
        why="${why:+$why; }jpeglib ${leg_jpeglib:-absent} instead of $JPEGLIB_ABI"
      fi
      if [ "$leg_turbo" != "$LIBJPEG_VERSION" ]; then
        why="${why:+$why; }libjpeg-turbo ${leg_turbo:-absent} instead of $LIBJPEG_VERSION"
      fi
      if [ "$leg_size" != "1200x1100" ]; then
        why="${why:+$why; }size ${leg_size:-absent} instead of 1200x1100"
      fi
      if [ "$leg_draft" != "600x550" ]; then
        why="${why:+$why; }draft ${leg_draft:-absent} instead of 600x550"
      fi
      if ! grep -Fq -- 'guard-rejected OSError' "$out"; then
        why="${why:+$why; }no guard-rejected line"
      fi
      if ! grep -Fq -- 'broken data stream' "$out"; then
        why="${why:+$why; }no broken-data-stream message"
      fi
      if [ "$leg_asan" -ne 0 ]; then
        why="${why:+$why; }$leg_asan AddressSanitizer report(s)"
      fi
      ;;
    decode)
      leg_result="decoded 600x550 L 330000"
      if [ "$status" -ne 0 ]; then
        why="exit $status instead of 0"
      fi
      if [ "$leg_pillow" != "$expected_pillow" ]; then
        why="${why:+$why; }pillow ${leg_pillow:-absent} instead of $expected_pillow"
      fi
      if [ "$leg_jpeglib" != "$JPEGLIB_ABI" ]; then
        why="${why:+$why; }jpeglib ${leg_jpeglib:-absent} instead of $JPEGLIB_ABI"
      fi
      if [ "$leg_turbo" != "$LIBJPEG_VERSION" ]; then
        why="${why:+$why; }libjpeg-turbo ${leg_turbo:-absent} instead of $LIBJPEG_VERSION"
      fi
      if [ "$leg_size" != "1200x1100" ]; then
        why="${why:+$why; }size ${leg_size:-absent} instead of 1200x1100"
      fi
      if [ "$leg_draft" != "600x550" ]; then
        why="${why:+$why; }draft ${leg_draft:-absent} instead of 600x550"
      fi
      if ! grep -Fq -- 'decoded 600x550 L 330000' "$out"; then
        why="${why:+$why; }no decoded 600x550 L 330000 line"
      fi
      if [ "$leg_asan" -ne 0 ]; then
        why="${why:+$why; }$leg_asan AddressSanitizer report(s)"
      fi
      ;;
    decode-full)
      leg_result="decoded 1200x1100 L 1320000"
      if [ "$status" -ne 0 ]; then
        why="exit $status instead of 0"
      fi
      if [ "$leg_pillow" != "$expected_pillow" ]; then
        why="${why:+$why; }pillow ${leg_pillow:-absent} instead of $expected_pillow"
      fi
      if [ "$leg_jpeglib" != "$JPEGLIB_ABI" ]; then
        why="${why:+$why; }jpeglib ${leg_jpeglib:-absent} instead of $JPEGLIB_ABI"
      fi
      if [ "$leg_turbo" != "$LIBJPEG_VERSION" ]; then
        why="${why:+$why; }libjpeg-turbo ${leg_turbo:-absent} instead of $LIBJPEG_VERSION"
      fi
      if [ "$leg_size" != "1200x1100" ]; then
        why="${why:+$why; }size ${leg_size:-absent} instead of 1200x1100"
      fi
      if [ "$leg_draft" != "1200x1100" ]; then
        why="${why:+$why; }draft ${leg_draft:-absent} instead of 1200x1100"
      fi
      if ! grep -Fq -- 'decoded 1200x1100 L 1320000' "$out"; then
        why="${why:+$why; }no decoded 1200x1100 L 1320000 line"
      fi
      if [ "$leg_asan" -ne 0 ]; then
        why="${why:+$why; }$leg_asan AddressSanitizer report(s)"
      fi
      ;;
  esac

  if [ -n "$why" ]; then
    leg_detail=$why
    leg_result=unexpected
  else
    leg_ok=1
  fi

  printf 'leg %s pillow %s jpeglib %s libjpeg-turbo %s size %s draft %s result %s\n' \
    "$id" "${leg_pillow:-unknown}" "${leg_jpeglib:-unknown}" "${leg_turbo:-unknown}" \
    "${leg_size:-unknown}" "${leg_draft:-unknown}" "${leg_result:-unexpected}"
  printf 'asan-count %s %s\n' "$id" "$leg_asan"

  if [ "$expectation" = "asan" ]; then
    local matched
    for matched in \
      'ERROR: AddressSanitizer' \
      'WRITE of size' \
      'jcopy_sample_rows' \
      'sep_upsample' \
      'process_data_simple_main' \
      'jpeg_read_scanlines' \
      'ImagingJpegDecode' \
      '600-byte region' \
      '0 bytes after' \
      'allocated by thread' \
      '_setimage' \
      'SUMMARY: AddressSanitizer'; do
      grep -Fm1 -- "$matched" "$err" | sed 's/^/asan-report /' || true
    done
  fi
}

run_leg 12.3.0-sof3 "$work/pillow-12.3.0" "$FIXTURE_SOF3" overflow asan "$PILLOW12_VERSION"
red_ok=$leg_ok
red_detail=$leg_detail
red_draft=$leg_draft

run_leg 13.0.0-sof3 "$work/pillow-13.0.0" "$FIXTURE_SOF3" reject reject "$PILLOW13_VERSION"
green_ok=$leg_ok
green_detail=$leg_detail

run_leg 12.3.0-baseline-dct "$work/pillow-12.3.0" "$FIXTURE_BASELINE" decode decode "$PILLOW12_VERSION"
baseline_ok=$leg_ok
baseline_detail=$leg_detail

run_leg 13.0.0-sof3-clean "$work/pillow-13.0.0" "$FIXTURE_SOF3" decode decode-full "$PILLOW13_VERSION" 1200
clean_ok=$leg_ok
clean_detail=$leg_detail

# --- geometry verdict ---------------------------------------------------

geometry_ok=1
geometry_reason=

if [ "$sof3_probe_status" -ne 0 ]; then
  geometry_ok=0
  geometry_reason="sof3 probe exit $sof3_probe_status"
fi
if [ "$sof3_image" != "1200x1100" ]; then
  geometry_ok=0
  geometry_reason="${geometry_reason:+$geometry_reason; }sof3 image ${sof3_image:-absent} instead of 1200x1100"
fi
if [ "$sof3_output" != "1200x1100" ]; then
  geometry_ok=0
  geometry_reason="${geometry_reason:+$geometry_reason; }sof3 output ${sof3_output:-absent} instead of 1200x1100"
fi
if [ "$sof3_components" != "1" ]; then
  geometry_ok=0
  geometry_reason="${geometry_reason:+$geometry_reason; }sof3 components ${sof3_components:-absent} instead of 1"
fi
if [ "$baseline_probe_status" -ne 0 ]; then
  geometry_ok=0
  geometry_reason="${geometry_reason:+$geometry_reason; }baseline probe exit $baseline_probe_status"
fi
if [ "$baseline_image" != "1200x1100" ]; then
  geometry_ok=0
  geometry_reason="${geometry_reason:+$geometry_reason; }baseline image ${baseline_image:-absent} instead of 1200x1100"
fi
if [ "$baseline_output" != "600x550" ]; then
  geometry_ok=0
  geometry_reason="${geometry_reason:+$geometry_reason; }baseline output ${baseline_output:-absent} instead of 600x550"
fi
if [ "$baseline_components" != "1" ]; then
  geometry_ok=0
  geometry_reason="${geometry_reason:+$geometry_reason; }baseline components ${baseline_components:-absent} instead of 1"
fi
if [ "$red_draft" != "600x550" ]; then
  geometry_ok=0
  geometry_reason="${geometry_reason:+$geometry_reason; }draft ${red_draft:-absent} instead of 600x550"
fi

if [ "$geometry_ok" -eq 1 ]; then
  # The draft tile is 8-bit grayscale, so Pillow's decoder row buffer is one
  # byte per draft pixel; libjpeg's scanline copy writes output_width bytes.
  draft_width=${red_draft%x*}
  output_width=${sof3_output%x*}
  buffer=$draft_width
  write=$((output_width * sof3_components))
  printf 'pillow-native: geometry sof3 image %s draft %s buffer %s output %s write %s\n' \
    "$sof3_image" "$red_draft" "$buffer" "$sof3_output" "$write"
  pass_line "geometry sof3-output-1200x1100 baseline-output-600x550"
else
  fail_line "geometry sof3-output-${sof3_output:-absent} baseline-output-${baseline_output:-absent}: $geometry_reason"
fi

# --- witness verdicts ---------------------------------------------------

if [ "$red_ok" -eq 1 ]; then
  pass_line "12.3.0-sof3 asan-heap-buffer-overflow write-1200 region-600 offset-0 jcopy-sample-rows"
else
  fail_line "12.3.0-sof3 ${red_detail:-unexpected}"
fi

if [ "$green_ok" -eq 1 ]; then
  pass_line "13.0.0-sof3 guard-rejected-oserror-broken-data-stream no-asan"
else
  fail_line "13.0.0-sof3 ${green_detail:-unexpected}"
fi

if [ "$baseline_ok" -eq 1 ]; then
  pass_line "12.3.0-baseline-dct decoded-600x550-no-asan"
else
  fail_line "12.3.0-baseline-dct ${baseline_detail:-unexpected}"
fi

if [ "$clean_ok" -eq 1 ]; then
  pass_line "13.0.0-sof3-clean decoded-1200x1100-no-asan"
else
  fail_line "13.0.0-sof3-clean ${clean_detail:-unexpected}"
fi

finish
