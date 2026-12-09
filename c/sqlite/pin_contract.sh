#!/usr/bin/env bash
#
# Behavior contract for the pinned SQLite source, target profile and
# projection.
#
# Usage: bash c/sqlite/pin_contract.sh --source DIR --build DIR [--cc CC]
#
# Nine independent assertions P1-P9, one PASS/FAIL line each, a final
# "N passed, M failed" line, and exit 0 iff every assertion passed. Exit 2
# is reserved for the harness's own usage or setup errors. Every temporary
# copy lives under mktemp -d and is removed on exit; nothing is written
# inside the repository.

export LC_ALL=C
export TZ=UTC

PROG=pin_contract.sh

usage() {
  cat <<'EOF'
usage: bash c/sqlite/pin_contract.sh --source DIR --build DIR [--cc CC]

  --source DIR   pinned SQLite source tree (contains VERSION and src/)
  --build DIR    configured build directory with the generated headers
  --cc CC        C compiler (default: cc)

Prints one PASS <id> <detail> or FAIL <id> <detail> line for each of the
nine assertions P1-P9 and a final "N passed, M failed" line. Exits 0 iff
all nine passed, 1 when an assertion failed, and 2 only for its own usage
or setup errors.
EOF
}

die_usage() {
  printf '%s: %s\n' "$PROG" "$1" >&2
  usage >&2
  exit 2
}

SOURCE=
BUILD=
CC=cc

while [ $# -gt 0 ]; do
  case "$1" in
    --help|-h)
      usage
      exit 0
      ;;
    --source)
      [ $# -ge 2 ] || die_usage "missing value for --source"
      SOURCE=$2
      shift 2
      ;;
    --build)
      [ $# -ge 2 ] || die_usage "missing value for --build"
      BUILD=$2
      shift 2
      ;;
    --cc)
      [ $# -ge 2 ] || die_usage "missing value for --cc"
      CC=$2
      shift 2
      ;;
    --)
      shift
      [ $# -eq 0 ] || die_usage "unexpected argument: $1"
      ;;
    -*)
      die_usage "unknown option: $1"
      ;;
    *)
      die_usage "unexpected argument: $1"
      ;;
  esac
done

[ -n "$SOURCE" ] || die_usage "--source DIR is required"
[ -n "$BUILD" ] || die_usage "--build DIR is required"
[ -d "$SOURCE" ] || die_usage "source directory not found: $SOURCE"
[ -d "$BUILD" ] || die_usage "build directory not found: $BUILD"
command -v "$CC" >/dev/null 2>&1 || die_usage "C compiler not found: $CC"

SOURCE=$(CDPATH= cd -- "$SOURCE" && pwd -P) ||
  die_usage "cannot resolve --source: $SOURCE"
BUILD=$(CDPATH= cd -- "$BUILD" && pwd -P) ||
  die_usage "cannot resolve --build: $BUILD"

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd -P) ||
  die_usage "cannot resolve the repository root"
[ -d "$ROOT" ] || die_usage "repository root not found: $ROOT"

TMP_W=$(mktemp -d) || die_usage "cannot create a temporary directory"
cleanup() { rm -rf -- "$TMP_W"; }
trap cleanup EXIT

PASSED=0
FAILED=0
pass() { PASSED=$((PASSED + 1)); printf 'PASS %s %s\n' "$1" "$2"; }
fail() { FAILED=$((FAILED + 1)); printf 'FAIL %s %s\n' "$1" "$2"; }

PINS=$ROOT/c/sqlite/pins.tsv
PROJ=$ROOT/c/sqlite/wal_pin.c
MAP=$ROOT/c/sqlite/source-map.tsv
PROBE=$ROOT/c/sqlite/layout_probe.c
PIN_SCRIPT=$ROOT/tools/wal_source_pin.sh

WAL_C_SHA=baff5a6c5a312412b9efe0895c12fe5e9d4cb3be38cd0bb33ae0e9fc4e250db3

ROLE_HEADER=$(printf 'role\troot\tpath\tsha256')
MAP_HEADER=$(printf 'out_line\tfile\tspan_start\tspan_end\tsource_line')

sha_of() {
  local out
  out=$(sha256sum -- "$1") || return 1
  printf '%s\n' "${out%%[[:space:]]*}"
}

# P1: every manifest row's digest matches the file under its declared root,
# with src/wal.c at the recorded digest and VERSION containing 3.55.0.
check_p1() {
  if [ ! -e "$PINS" ]; then
    fail P1 "pins: c/sqlite/pins.tsv is absent"
    return
  fi

  local err= header role root path sha h rows=0 wal_pinned=0 version_pinned=0
  IFS= read -r header < "$PINS"
  if [ "$header" != "$ROLE_HEADER" ]; then
    err="header is not role/root/path/sha256"
  fi

  while IFS=$'\t' read -r role root path sha || [ -n "$role" ]; do
    if [ -z "$role$root$path$sha" ]; then
      continue
    fi
    rows=$((rows + 1))
    local file
    case "$role" in
      pinned)
        if [ "$root" != source ]; then
          [ -n "$err" ] || err="row $path has root $root, expected source"
        fi
        file=$SOURCE/$path
        if [ "$path" = src/wal.c ] && [ "$sha" = "$WAL_C_SHA" ]; then
          wal_pinned=1
        fi
        if [ "$path" = VERSION ]; then
          version_pinned=1
        fi
        ;;
      generated)
        if [ "$root" != build ]; then
          [ -n "$err" ] || err="row $path has root $root, expected build"
        fi
        file=$BUILD/$path
        ;;
      *)
        [ -n "$err" ] || err="row $path has unknown role $role"
        continue
        ;;
    esac
    if [ ! -f "$file" ]; then
      [ -n "$err" ] || err="$role $path is missing"
      continue
    fi
    if ! h=$(sha_of "$file"); then
      [ -n "$err" ] || err="$role $path cannot be hashed"
      continue
    fi
    if [ "$h" != "$sha" ]; then
      [ -n "$err" ] || err="$role $path sha256 mismatch (expected $sha, found $h)"
    fi
  done < <(tail -n +2 -- "$PINS")

  if [ "$rows" -ne 22 ]; then
    [ -n "$err" ] || err="expected 22 data rows, found $rows"
  fi
  if [ "$version_pinned" -eq 0 ]; then
    [ -n "$err" ] || err="VERSION is not a pinned row"
  fi
  if [ "$wal_pinned" -eq 0 ]; then
    [ -n "$err" ] || err="src/wal.c is not pinned to $WAL_C_SHA"
  fi
  if [ -f "$SOURCE/VERSION" ]; then
    if ! grep -q '3\.55\.0' "$SOURCE/VERSION"; then
      [ -n "$err" ] || err="VERSION does not contain 3.55.0"
    fi
  else
    [ -n "$err" ] || err="VERSION is absent"
  fi

  if [ -n "$err" ]; then
    fail P1 "pins: $err"
  else
    pass P1 "pins: 22 rows, exact header, every digest, src/wal.c and VERSION"
  fi
}

# P2: every project-local path named by the recorded preprocessor query is
# a manifest row of the matching role, and the seven declared extras are
# present. Containment only; no set equality.
check_p2() {
  if [ ! -e "$PINS" ]; then
    fail P2 "closure: c/sqlite/pins.tsv is absent"
    return
  fi

  local -A pinned_rows=() generated_rows=()
  local role root path sha
  while IFS=$'\t' read -r role root path sha || [ -n "$role" ]; do
    [ -n "$role" ] || continue
    case "$role" in
      pinned) pinned_rows[$path]=1 ;;
      generated) generated_rows[$path]=1 ;;
    esac
  done < "$PINS"

  if [ ! -f "$SOURCE/src/wal.c" ]; then
    fail P2 "closure: $SOURCE/src/wal.c is absent"
    return
  fi

  local raw rc
  raw=$( cd -- "$BUILD" && "$CC" -MM \
    -DNDEBUG -fPIC -O2 -g \
    -DSQLITE_ENABLE_MATH_FUNCTIONS -DSQLITE_ENABLE_PERCENTILE \
    -DSQLITE_HAVE_ZLIB=1 -DSQLITE_THREADSAFE=1 \
    -D_HAVE_SQLITE_CONFIG_H -DBUILD_sqlite \
    -I"$BUILD" -I"$SOURCE/src" "$SOURCE/src/wal.c" 2>"$TMP_W/p2.err" )
  rc=$?
  if [ "$rc" -ne 0 ]; then
    fail P2 "closure: cc -MM exited $rc"
    return
  fi

  local joined tok rel err=
  joined=$(printf '%s\n' "$raw" | sed -e 's/\\$//' | tr '\n' ' ')
  for tok in $joined; do
    case "$tok" in
      *:) continue ;;
    esac
    if [ "${tok#"$SOURCE"/}" != "$tok" ]; then
      rel=${tok#"$SOURCE"/}
      if [ -z "${pinned_rows[$rel]+set}" ]; then
        [ -n "$err" ] || err="source token $rel is not a pinned row"
      fi
    elif [ "${tok#"$BUILD"/}" != "$tok" ]; then
      rel=${tok#"$BUILD"/}
      if [ -z "${generated_rows[$rel]+set}" ]; then
        [ -n "$err" ] || err="build token $rel is not a generated row"
      fi
    else
      [ -n "$err" ] || err="token outside the source and build roots: $tok"
    fi
  done

  local extra
  for extra in VERSION src/wal.c src/util.c src/sqlite.h.in src/parse.y \
               src/msvc.h src/vxworks.h; do
    if [ -z "${pinned_rows[$extra]+set}" ]; then
      [ -n "$err" ] || err="declared extra $extra is not a pinned row"
    fi
  done

  if [ -n "$err" ]; then
    fail P2 "closure: $err"
  else
    pass P2 "closure: cc -MM targets contained; seven declared extras present"
  fi
}

# P3: the projection regenerates byte-identically and has 253 records.
check_p3() {
  if [ ! -e "$PIN_SCRIPT" ]; then
    fail P3 "projection: tools/wal_source_pin.sh is absent"
    return
  fi

  local rc
  bash "$PIN_SCRIPT" --print-projection --source "$SOURCE" \
    >"$TMP_W/p3.proj" 2>"$TMP_W/p3.err"
  rc=$?
  if [ "$rc" -ne 0 ]; then
    fail P3 "projection: wal_source_pin.sh --print-projection exited $rc"
    return
  fi
  if [ ! -e "$PROJ" ]; then
    fail P3 "projection: c/sqlite/wal_pin.c is absent"
    return
  fi
  if ! cmp -s "$TMP_W/p3.proj" "$PROJ"; then
    fail P3 "projection: --print-projection is not byte-identical to c/sqlite/wal_pin.c"
    return
  fi

  local records
  records=$(awk 'END { print NR + 0 }' "$PROJ")
  if [ "$records" -ne 253 ]; then
    fail P3 "projection: expected 253 records, found $records"
    return
  fi

  pass P3 "projection: 253 records, byte-identical to --print-projection"
}

# P4: the map regenerates byte-identically and satisfies its structural
# invariants; every projection line equals the source line it names.
check_p4() {
  if [ ! -e "$PIN_SCRIPT" ]; then
    fail P4 "map: tools/wal_source_pin.sh is absent"
    return
  fi

  local rc
  bash "$PIN_SCRIPT" --print-map --source "$SOURCE" \
    >"$TMP_W/p4.map" 2>"$TMP_W/p4.err"
  rc=$?
  if [ "$rc" -ne 0 ]; then
    fail P4 "map: wal_source_pin.sh --print-map exited $rc"
    return
  fi
  if [ ! -e "$MAP" ]; then
    fail P4 "map: c/sqlite/source-map.tsv is absent"
    return
  fi
  if ! cmp -s "$TMP_W/p4.map" "$MAP"; then
    fail P4 "map: --print-map is not byte-identical to c/sqlite/source-map.tsv"
    return
  fi

  local err= header
  IFS= read -r header < "$MAP"
  if [ "$header" != "$MAP_HEADER" ]; then
    err="unexpected header row"
  fi

  local -a O=() F=() S=() E=() L=()
  local o f s e l
  while IFS=$'\t' read -r o f s e l || [ -n "$o" ]; do
    [ -n "$o$f$s$e$l" ] || continue
    O+=("$o")
    F+=("$f")
    S+=("$s")
    E+=("$e")
    L+=("$l")
  done < <(tail -n +2 -- "$MAP")

  local n=${#O[@]}
  if [ "$n" -ne 253 ]; then
    [ -n "$err" ] || err="expected 253 data rows, found $n"
  fi

  local i
  if [ -z "$err" ]; then
    for ((i = 0; i < n; i++)); do
      if ! [[ "${O[$i]}" =~ ^[0-9]+$ ]] || [ "${O[$i]}" -ne $((i + 1)) ]; then
        err="out_line ${O[$i]} at row $((i + 1)) is not dense"
        break
      fi
    done
  fi

  local -A seen=()
  local span_key block_key j
  if [ -z "$err" ]; then
    i=0
    while [ "$i" -lt "$n" ]; do
      f=${F[$i]}
      s=${S[$i]}
      e=${E[$i]}
      if ! [[ "$s" =~ ^[0-9]+$ && "$e" =~ ^[0-9]+$ ]]; then
        err="row $((i + 1)) has a non-numeric span"
        break
      fi
      span_key="$f|$s|$e"
      if [ -n "${seen[$span_key]+set}" ]; then
        err="span $f:$s-$e appears more than once"
        break
      fi
      seen[$span_key]=1
      j=$i
      while [ "$j" -lt "$n" ] &&
            [ "${F[$j]}" = "$f" ] &&
            [ "${S[$j]}" = "$s" ] &&
            [ "${E[$j]}" = "$e" ]; do
        if ! [[ "${L[$j]}" =~ ^[0-9]+$ ]]; then
          err="source_line at out_line $((j + 1)) is not numeric"
          break
        fi
        if [ "${L[$j]}" -ne $((s + j - i)) ]; then
          err="source_line ${L[$j]} at out_line $((j + 1)) is not $((s + j - i))"
          break
        fi
        j=$((j + 1))
      done
      [ -z "$err" ] || break
      if [ $((j - i)) -ne $((e - s + 1)) ]; then
        err="span $f:$s-$e has $((j - i)) rows, expected $((e - s + 1))"
        break
      fi
      i=$j
    done
  fi

  if [ -z "$err" ]; then
    if [ ! -f "$PROJ" ]; then
      err="c/sqlite/wal_pin.c is absent"
    else
      local -a projection=()
      mapfile -t projection < "$PROJ"
      if [ "${#projection[@]}" -ne 253 ]; then
        err="projection has ${#projection[@]} lines, expected 253"
      else
        local src
        for ((i = 0; i < n; i++)); do
          src=$(sed -n "${L[$i]}p" "$SOURCE/${F[$i]}")
          if [ "$src" != "${projection[${O[$i]} - 1]}" ]; then
            err="out_line ${O[$i]} (${F[$i]}:${L[$i]}) differs from projection line ${O[$i]}"
            break
          fi
        done
      fi
    fi
  fi

  if [ -n "$err" ]; then
    fail P4 "map: $err"
  else
    pass P4 "map: 253 rows, byte-identical regeneration, spans and per-row projection relation hold"
  fi
}

# The expected layout facts, in the probe's fixed order.
layout_expected() {
  cat <<'EOF'
width	u8	1
width	u16	2
width	u32	4
width	u64	8
width	i16	2
width	i64	8
width	int	4
width	long	8
width	voidptr	8
type	Wal.size	144
type	Wal.align	8
field	Wal.pVfs	0
field	Wal.pDbFd	8
field	Wal.pWalFd	16
field	Wal.iCallback	24
field	Wal.mxWalSize	32
field	Wal.nWiData	40
field	Wal.szFirstBlock	44
field	Wal.apWiData	48
field	Wal.szPage	56
field	Wal.readLock	60
field	Wal.syncFlags	62
field	Wal.exclusiveMode	63
field	Wal.writeLock	64
field	Wal.ckptLock	65
field	Wal.readOnly	66
field	Wal.truncateOnCommit	67
field	Wal.syncHeader	68
field	Wal.padToSectorBoundary	69
field	Wal.bShmUnreliable	70
field	Wal.hdr	72
field	Wal.minFrame	120
field	Wal.iReCksum	124
field	Wal.zWalName	128
field	Wal.nCkpt	136
type	WalIndexHdr.size	48
type	WalIndexHdr.align	4
field	WalIndexHdr.iVersion	0
field	WalIndexHdr.unused	4
field	WalIndexHdr.iChange	8
field	WalIndexHdr.isInit	12
field	WalIndexHdr.bigEndCksum	13
field	WalIndexHdr.szPage	14
field	WalIndexHdr.mxFrame	16
field	WalIndexHdr.nPage	20
field	WalIndexHdr.aFrameCksum	24
field	WalIndexHdr.aSalt	32
field	WalIndexHdr.aCksum	40
EOF
}

# P5: the probe compiles (its _Static_asserts are the compile-time facts)
# and its printed rows equal the expected table by (kind, name).
check_p5() {
  if [ ! -e "$PROJ" ]; then
    fail P5 "layout: c/sqlite/wal_pin.c is absent"
    return
  fi
  if [ ! -e "$PROBE" ]; then
    fail P5 "layout: c/sqlite/layout_probe.c is absent"
    return
  fi

  local bin=$TMP_W/layout_probe
  if ! "$CC" -std=c11 -Wall -Wextra -I "$ROOT/c/sqlite" \
      -o "$bin" "$PROBE" 2>"$TMP_W/p5.err"; then
    fail P5 "layout: compile failed: $(head -n 1 -- "$TMP_W/p5.err")"
    return
  fi
  if ! "$bin" >"$TMP_W/p5.out" 2>"$TMP_W/p5.run.err"; then
    fail P5 "layout: probe exited nonzero"
    return
  fi

  local -A want=() got=()
  local k name value key
  while IFS=$'\t' read -r k name value; do
    [ -n "$k" ] || continue
    key="$k|$name"
    want[$key]=$value
  done < <(layout_expected)

  local rows=0 err=
  while IFS=$'\t' read -r k name value || [ -n "$k" ]; do
    [ -n "$k" ] || continue
    rows=$((rows + 1))
    key="$k|$name"
    if [ -z "${want[$key]+set}" ]; then
      [ -n "$err" ] || err="unexpected row $k/$name"
      continue
    fi
    if [ -n "${got[$key]+set}" ]; then
      [ -n "$err" ] || err="duplicate row $k/$name"
      continue
    fi
    got[$key]=$value
    if [ "$value" != "${want[$key]}" ]; then
      [ -n "$err" ] || err="$k/$name is $value, expected ${want[$key]}"
    fi
  done < "$TMP_W/p5.out"

  if [ "$rows" -ne 48 ]; then
    [ -n "$err" ] || err="expected 48 rows, found $rows"
  fi
  if [ "${#got[@]}" -ne 48 ]; then
    [ -n "$err" ] || err="expected 48 distinct (kind,name) rows, found ${#got[@]}"
  fi

  if [ -n "$err" ]; then
    fail P5 "layout: $err"
  else
    pass P5 "layout: 48 rows match the expected table by (kind, name)"
  fi
}

# P6: the projection compiles cleanly with the recorded flags.
check_p6() {
  if [ ! -e "$PROJ" ]; then
    fail P6 "projection compiles: c/sqlite/wal_pin.c is absent"
    return
  fi

  if "$CC" -std=c11 -Wall -Wextra -Werror -Wno-unused-function \
      -c "$PROJ" -o "$TMP_W/wal_pin.o" 2>"$TMP_W/p6.err"; then
    if [ -s "$TMP_W/p6.err" ]; then
      fail P6 "projection compiles: non-empty stderr: $(head -n 1 -- "$TMP_W/p6.err")"
    else
      pass P6 "projection compiles: exit 0 with empty stderr"
    fi
  else
    fail P6 "projection compiles: compile failed: $(head -n 1 -- "$TMP_W/p6.err")"
  fi
}

run_pin_check() {
  bash "$1/tools/wal_source_pin.sh" --check --root "$1" \
    --source "$2" --build "$BUILD" >"$3" 2>&1
}

copy_pinned_source() {
  local dst=$1 role root path sha
  mkdir -p -- "$dst" || return 1
  while IFS=$'\t' read -r role root path sha || [ -n "$role" ]; do
    [ "$role" = pinned ] || continue
    [ -n "$path" ] || continue
    mkdir -p -- "$dst/$(dirname -- "$path")" || return 1
    cp -- "$SOURCE/$path" "$dst/$path" || return 1
  done < "$PINS"
}

# P7: the checks are sensitive. Mutating the projection and mutating a
# pinned source file each make --check fail for the named reason, while the
# unmutated copies pass (the affirmative controls).
check_p7() {
  if [ ! -e "$PIN_SCRIPT" ] || [ ! -e "$PINS" ] ||
     [ ! -e "$PROJ" ] || [ ! -e "$MAP" ]; then
    fail P7 "sensitivity: cannot establish the pristine control"
    return
  fi

  local base=$TMP_W/p7
  mkdir -p -- "$base/repoA/c" "$base/repoB/c" ||
    { fail P7 "sensitivity: cannot create the temporary copy"; return; }
  if ! cp -a -- "$ROOT/c/sqlite" "$base/repoA/c/" ||
     ! cp -a -- "$ROOT/tools" "$base/repoA/" ||
     ! cp -a -- "$ROOT/c/sqlite" "$base/repoB/c/" ||
     ! cp -a -- "$ROOT/tools" "$base/repoB/"; then
    fail P7 "sensitivity: cannot copy the repository artifacts"
    return
  fi
  if ! copy_pinned_source "$base/src"; then
    fail P7 "sensitivity: cannot copy the pinned source"
    return
  fi

  # (i) projection mutation, with the unmutated copy as the control.
  if ! run_pin_check "$base/repoA" "$SOURCE" "$base/control-a.out"; then
    fail P7 "sensitivity: the pristine projection control did not pass"
    return
  fi
  if ! printf '#' | dd of="$base/repoA/c/sqlite/wal_pin.c" bs=1 seek=0 \
      conv=notrunc 2>/dev/null; then
    fail P7 "sensitivity: cannot mutate the projection copy"
    return
  fi
  if run_pin_check "$base/repoA" "$SOURCE" "$base/mutated-a.out"; then
    fail P7 "sensitivity: mutating c/sqlite/wal_pin.c did not fail --check"
    return
  fi
  if ! grep -q 'wal_pin\.c' "$base/mutated-a.out"; then
    fail P7 "sensitivity: the projection mutation failed without naming wal_pin.c"
    return
  fi

  # (ii) pinned-source mutation, with the unmutated source copy as control.
  if ! run_pin_check "$base/repoB" "$base/src" "$base/control-b.out"; then
    fail P7 "sensitivity: the pristine source control did not pass"
    return
  fi
  if ! printf '#' | dd of="$base/src/src/util.c" bs=1 seek=0 \
      conv=notrunc 2>/dev/null; then
    fail P7 "sensitivity: cannot mutate the source copy"
    return
  fi
  if run_pin_check "$base/repoB" "$base/src" "$base/mutated-b.out"; then
    fail P7 "sensitivity: mutating src/util.c did not fail --check"
    return
  fi
  if ! grep -q 'pinned src/util\.c' "$base/mutated-b.out"; then
    fail P7 "sensitivity: the util.c mutation failed without naming its pinned digest"
    return
  fi

  pass P7 "sensitivity: wal_pin.c and src/util.c mutations fail --check; pristine controls pass"
}

# P8: projection output is deterministic, including under a different
# locale and time zone.
check_p8() {
  if [ ! -e "$PIN_SCRIPT" ]; then
    fail P8 "determinism: tools/wal_source_pin.sh is absent"
    return
  fi

  local base=$TMP_W/p8
  mkdir -p -- "$base" ||
    { fail P8 "determinism: cannot create a temporary directory"; return; }
  if ! bash "$PIN_SCRIPT" --print-projection --source "$SOURCE" \
      >"$base/one" 2>"$base/one.err"; then
    fail P8 "determinism: --print-projection exited nonzero"
    return
  fi
  if ! bash "$PIN_SCRIPT" --print-projection --source "$SOURCE" \
      >"$base/two" 2>"$base/two.err"; then
    fail P8 "determinism: --print-projection exited nonzero on the second run"
    return
  fi
  if ! LC_ALL=C.UTF-8 TZ=Pacific/Kiritimati \
      bash "$PIN_SCRIPT" --print-projection --source "$SOURCE" \
      >"$base/three" 2>"$base/three.err"; then
    fail P8 "determinism: --print-projection exited nonzero under a varied locale"
    return
  fi

  if ! cmp -s "$base/one" "$base/two"; then
    fail P8 "determinism: two runs produced different projections"
    return
  fi
  if ! cmp -s "$base/one" "$base/three"; then
    fail P8 "determinism: the varied-locale run produced a different projection"
    return
  fi

  pass P8 "determinism: repeated and locale/zone-varied projections are identical"
}

# P9: the manifest regenerates byte-identically from the declared inputs.
check_p9() {
  if [ ! -f "$PIN_SCRIPT" ]; then
    fail P9 "manifest: tools/wal_source_pin.sh is absent"
    return
  fi

  local rc
  bash "$PIN_SCRIPT" --manifest --source "$SOURCE" --build "$BUILD" \
    >"$TMP_W/p9.manifest" 2>"$TMP_W/p9.err"
  rc=$?
  if [ "$rc" -ne 0 ]; then
    fail P9 "manifest: wal_source_pin.sh --manifest exited $rc"
    return
  fi
  if [ ! -e "$PINS" ]; then
    fail P9 "manifest: c/sqlite/pins.tsv is absent"
    return
  fi
  if ! cmp -s "$TMP_W/p9.manifest" "$PINS"; then
    fail P9 "manifest: --manifest output is not byte-identical to c/sqlite/pins.tsv"
    return
  fi

  pass P9 "manifest: byte-identical to c/sqlite/pins.tsv"
}

check_p1
check_p2
check_p3
check_p4
check_p5
check_p6
check_p7
check_p8
check_p9

printf '%d passed, %d failed\n' "$PASSED" "$FAILED"
if [ "$FAILED" -eq 0 ]; then
  exit 0
fi
exit 1
