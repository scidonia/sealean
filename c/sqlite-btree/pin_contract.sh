#!/usr/bin/env bash
#
# Behavior contract for the pinned SQLite btree source projection, target
# profile, layout record and projected decoder.
#
# Usage: bash c/sqlite-btree/pin_contract.sh --source DIR [--cc CC]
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
usage: bash c/sqlite-btree/pin_contract.sh --source DIR [--cc CC]

  --source DIR   pinned SQLite source tree (contains VERSION and src/)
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
[ -d "$SOURCE" ] || die_usage "source directory not found: $SOURCE"
[ -f "$SOURCE/VERSION" ] || die_usage "source directory has no VERSION: $SOURCE"
command -v "$CC" >/dev/null 2>&1 || die_usage "C compiler not found: $CC"

SOURCE=$(CDPATH= cd -- "$SOURCE" && pwd -P) ||
  die_usage "cannot resolve --source: $SOURCE"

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

PINS=$ROOT/c/sqlite-btree/pins.tsv
PROJ=$ROOT/c/sqlite-btree/btree_pin.c
MAP=$ROOT/c/sqlite-btree/source-map.tsv
PROBE=$ROOT/c/sqlite-btree/layout_probe.c
PIN_SCRIPT=$ROOT/tools/btree_source_pin.sh
DOC=$ROOT/docs/planning/btree-source-pin.md

ROLE_HEADER=$(printf 'role\troot\tpath\tsha256')
MAP_HEADER=$(printf 'out_line\tfile\tspan_start\tspan_end\tsource_line')

sha_of() {
  local out
  out=$(sha256sum -- "$1") || return 1
  printf '%s\n' "${out%%[[:space:]]*}"
}

# P1: every manifest row's digest matches the file under its declared root,
# and VERSION contains 3.55.0.
check_p1() {
  if [ ! -e "$PINS" ]; then
    fail P1_pins "c/sqlite-btree/pins.tsv is absent"
    return
  fi

  local err= header role root path sha h rows=0 version_pinned=0
  IFS= read -r header < "$PINS"
  if [ "$header" != "$ROLE_HEADER" ]; then
    err="header is not role/root/path/sha256"
  fi

  while IFS=$'\t' read -r role root path sha || [ -n "$role" ]; do
    if [ -z "$role$root$path$sha" ]; then
      continue
    fi
    rows=$((rows + 1))
    if [ "$role" != pinned ]; then
      [ -n "$err" ] || err="row $path has role $role, expected pinned"
      continue
    fi
    if [ "$root" != source ]; then
      [ -n "$err" ] || err="row $path has root $root, expected source"
    fi
    if [ "$path" = VERSION ]; then
      version_pinned=1
    fi
    if [ ! -f "$SOURCE/$path" ]; then
      [ -n "$err" ] || err="pinned $path is missing"
      continue
    fi
    if ! h=$(sha_of "$SOURCE/$path"); then
      [ -n "$err" ] || err="pinned $path cannot be hashed"
      continue
    fi
    if [ "$h" != "$sha" ]; then
      [ -n "$err" ] || err="pinned $path sha256 mismatch (expected $sha, found $h)"
    fi
  done < <(tail -n +2 -- "$PINS")

  if [ "$rows" -ne 11 ]; then
    [ -n "$err" ] || err="expected 11 data rows, found $rows"
  fi
  if [ "$version_pinned" -eq 0 ]; then
    [ -n "$err" ] || err="VERSION is not a pinned row"
  fi
  if ! grep -q '3\.55\.0' "$SOURCE/VERSION"; then
    [ -n "$err" ] || err="VERSION does not contain 3.55.0"
  fi

  if [ -n "$err" ]; then
    fail P1_pins "$err"
  else
    pass P1_pins "11 rows, exact header, every digest, VERSION 3.55.0"
  fi
}

# P2: the projection re-derived from the checked-in map rows is
# byte-identical to btree_pin.c. This path does not consult the span table.
check_p2() {
  if [ ! -e "$MAP" ] || [ ! -e "$PROJ" ]; then
    fail P2_projection "map or projection is absent"
    return
  fi

  local err= o f s e l
  local header
  IFS= read -r header < "$MAP"
  if [ "$header" != "$MAP_HEADER" ]; then
    err="map header is not out_line/file/span_start/span_end/source_line"
  fi

  : > "$TMP_W/p2.rederived"
  local rows=0
  while IFS=$'\t' read -r o f s e l || [ -n "$o" ]; do
    [ -n "$o$f$s$e$l" ] || continue
    rows=$((rows + 1))
    if ! [[ "$o" =~ ^[0-9]+$ && "$l" =~ ^[0-9]+$ ]]; then
      [ -n "$err" ] || err="row $rows has a non-numeric out_line or source_line"
      continue
    fi
    if [ ! -f "$SOURCE/$f" ]; then
      [ -n "$err" ] || err="source file $f is absent"
      continue
    fi
    sed -n "${l}p" "$SOURCE/$f" >> "$TMP_W/p2.rederived"
  done < <(tail -n +2 -- "$MAP")

  if [ "$rows" -ne 945 ]; then
    [ -n "$err" ] || err="expected 945 map rows, found $rows"
  fi
  if [ -z "$err" ] && ! cmp -s "$TMP_W/p2.rederived" "$PROJ"; then
    err="the map re-derivation differs from c/sqlite-btree/btree_pin.c"
  fi

  if [ -n "$err" ]; then
    fail P2_projection "$err"
  else
    pass P2_projection "945 rows re-derive c/sqlite-btree/btree_pin.c byte-identically"
  fi
}

# P3: the map header, dense ascending out_line, one contiguous block per
# span, the source_line arithmetic, and every projection line equal to the
# source line it maps.
check_p3() {
  if [ ! -e "$MAP" ] || [ ! -e "$PROJ" ]; then
    fail P3_map "map or projection is absent"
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
  if [ "$n" -ne 945 ]; then
    [ -n "$err" ] || err="expected 945 data rows, found $n"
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
  local span_key j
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
    local -a projection=()
    mapfile -t projection < "$PROJ"
    if [ "${#projection[@]}" -ne 945 ]; then
      err="projection has ${#projection[@]} lines, expected 945"
    else
      local src
      for ((i = 0; i < n; i++)); do
        if [ ! -f "$SOURCE/${F[$i]}" ]; then
          err="source file ${F[$i]} is absent"
          break
        fi
        src=$(sed -n "${L[$i]}p" "$SOURCE/${F[$i]}")
        if [ "$src" != "${projection[${O[$i]} - 1]}" ]; then
          err="out_line ${O[$i]} (${F[$i]}:${L[$i]}) differs from projection line ${O[$i]}"
          break
        fi
      done
    fi
  fi

  if [ -n "$err" ]; then
    fail P3_map "$err"
  else
    pass P3_map "945 rows, 66 contiguous spans, dense out_line, per-row source relation"
  fi
}

# P4: the projection compiles as a scratch translation unit holding the
# harness preamble and the projection.
check_p4() {
  if [ ! -e "$PROJ" ]; then
    fail P4_compile "c/sqlite-btree/btree_pin.c is absent"
    return
  fi

  {
    printf '#define SQLITE_BYTEORDER 1234\n'
    printf '#define GCC_VERSION 13003000\n'
    printf 'struct sqlite3 { unsigned flags; };\n'
    printf '#include "%s"\n' "$PROJ"
  } > "$TMP_W/p4.c"

  if "$CC" -std=c11 -Wall -Wextra -Werror -Wno-unused-function \
      -O0 -DNDEBUG -c "$TMP_W/p4.c" -o "$TMP_W/p4.o" 2>"$TMP_W/p4.err"; then
    if [ -s "$TMP_W/p4.err" ]; then
      fail P4_compile "non-empty stderr: $(head -n 1 -- "$TMP_W/p4.err")"
    else
      pass P4_compile "scratch TU compiles with the recorded flags"
    fi
  else
    fail P4_compile "compile failed: $(head -n 1 -- "$TMP_W/p4.err")"
  fi
}

# Build and run the layout/decode probe; prints its output to $1.
build_probe() {
  local out=$1
  if [ ! -e "$PROBE" ]; then
    return 1
  fi
  if ! "$CC" -std=c11 -Wall -Wextra -Werror -Wno-unused-function \
      -O0 -DNDEBUG -I "$ROOT/c/sqlite-btree" \
      -o "$TMP_W/probe" "$PROBE" 2>"$TMP_W/probe.err"; then
    return 1
  fi
  "$TMP_W/probe" > "$out" 2>"$TMP_W/probe.run.err" || return 1
  return 0
}

# P5: the probe compiles, links and exits 0, and every printed layout row
# equals the doc's row exactly, in order.
check_p5() {
  if [ ! -e "$PROBE" ]; then
    fail P5_layout "c/sqlite-btree/layout_probe.c is absent"
    return
  fi
  if [ ! -e "$DOC" ]; then
    fail P5_layout "docs/planning/btree-source-pin.md is absent"
    return
  fi
  if ! build_probe "$TMP_W/p5.out"; then
    fail P5_layout "probe did not compile, link and exit 0"
    return
  fi

  grep '^layout ' "$TMP_W/p5.out" > "$TMP_W/p5.probe" || true
  grep '^layout ' "$DOC" > "$TMP_W/p5.doc" || true

  local pn dn
  pn=$(awk 'END { print NR + 0 }' "$TMP_W/p5.probe")
  dn=$(awk 'END { print NR + 0 }' "$TMP_W/p5.doc")
  if [ "$pn" -eq 0 ]; then
    fail P5_layout "the probe printed no layout rows"
    return
  fi
  if [ "$pn" -ne "$dn" ]; then
    fail P5_layout "the probe printed $pn layout rows, the doc records $dn"
    return
  fi
  if ! cmp -s "$TMP_W/p5.probe" "$TMP_W/p5.doc"; then
    fail P5_layout "a layout row differs from the doc: $(diff "$TMP_W/p5.doc" "$TMP_W/p5.probe" | head -n 1)"
    return
  fi
  pass P5_layout "$pn layout rows equal the doc's rows in order"
}

# P6: every printed decode row equals the doc's recorded outcome, in order.
check_p6() {
  if [ ! -e "$PROBE" ]; then
    fail P6_decode "c/sqlite-btree/layout_probe.c is absent"
    return
  fi
  if [ ! -e "$DOC" ]; then
    fail P6_decode "docs/planning/btree-source-pin.md is absent"
    return
  fi
  if ! build_probe "$TMP_W/p6.out"; then
    fail P6_decode "probe did not compile, link and exit 0"
    return
  fi

  grep '^decode ' "$TMP_W/p6.out" > "$TMP_W/p6.probe" || true
  grep '^decode ' "$DOC" > "$TMP_W/p6.doc" || true

  local pn dn
  pn=$(awk 'END { print NR + 0 }' "$TMP_W/p6.probe")
  dn=$(awk 'END { print NR + 0 }' "$TMP_W/p6.doc")
  if [ "$pn" -eq 0 ]; then
    fail P6_decode "the probe printed no decode rows"
    return
  fi
  if [ "$pn" -ne "$dn" ]; then
    fail P6_decode "the probe printed $pn decode rows, the doc records $dn"
    return
  fi
  if ! cmp -s "$TMP_W/p6.probe" "$TMP_W/p6.doc"; then
    fail P6_decode "a decode row differs from the doc: $(diff "$TMP_W/p6.doc" "$TMP_W/p6.probe" | head -n 1)"
    return
  fi
  pass P6_decode "$pn decode rows equal the doc's outcomes in order"
}

# Copy the pinned closure into $1, preserving directories.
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

# Copy the tracked artifact set into a temporary repository root $1.
copy_repo() {
  local dst=$1
  mkdir -p -- "$dst/c/sqlite-btree" "$dst/c/sqlite" || return 1
  cp -- "$ROOT/c/sqlite-btree/btree_pin.c" "$dst/c/sqlite-btree/" || return 1
  cp -- "$ROOT/c/sqlite-btree/source-map.tsv" "$dst/c/sqlite-btree/" || return 1
  cp -- "$ROOT/c/sqlite-btree/pins.tsv" "$dst/c/sqlite-btree/" || return 1
  cp -- "$ROOT/c/sqlite/pins.tsv" "$dst/c/sqlite/" || return 1
}

run_check() {
  bash "$PIN_SCRIPT" --check --root "$1" --source "$2" \
    >"$3" 2>&1
}

# P7: mutating the unique in-span anchor pc<iCellFirst makes
# --print-projection differ from the tracked projection and --check exit 1
# with a FAIL projection row; the unmutated copy is the affirmative control.
check_p7() {
  if [ ! -e "$PINS" ] || [ ! -e "$PROJ" ] || [ ! -e "$MAP" ] ||
     [ ! -e "$PIN_SCRIPT" ]; then
    fail P7_inspan_mutation "cannot establish the pristine control"
    return
  fi
  if [ ! -f "$ROOT/c/sqlite/pins.tsv" ]; then
    fail P7_inspan_mutation "c/sqlite/pins.tsv is absent"
    return
  fi

  local base=$TMP_W/p7
  mkdir -p -- "$base" || { fail P7_inspan_mutation "cannot create a temporary directory"; return; }
  if ! copy_pinned_source "$base/src"; then
    fail P7_inspan_mutation "cannot copy the pinned source"
    return
  fi
  if ! copy_repo "$base/repo"; then
    fail P7_inspan_mutation "cannot copy the tracked artifacts"
    return
  fi

  local count
  count=$(grep -Fc 'pc<iCellFirst' "$base/src/src/btree.c" || true)
  if [ "$count" -ne 1 ]; then
    fail P7_inspan_mutation "the in-span anchor occurs $count times, expected 1"
    return
  fi

  if ! run_check "$base/repo" "$base/src" "$base/control.out"; then
    fail P7_inspan_mutation "the pristine source control did not pass --check"
    return
  fi

  if ! sed -i 's/pc<iCellFirst/pc>iCellFirst/' "$base/src/src/btree.c"; then
    fail P7_inspan_mutation "cannot mutate the in-span anchor"
    return
  fi

  if ! bash "$PIN_SCRIPT" --print-projection \
      --root "$base/repo" --source "$base/src" >"$base/mutated.proj" 2>"$base/mutated.err"; then
    fail P7_inspan_mutation "--print-projection exited nonzero after the mutation"
    return
  fi
  if cmp -s "$base/mutated.proj" "$PROJ"; then
    fail P7_inspan_mutation "the in-span mutation did not change --print-projection"
    return
  fi
  if run_check "$base/repo" "$base/src" "$base/mutated.out"; then
    fail P7_inspan_mutation "--check still passed after the in-span mutation"
    return
  fi
  if ! grep -q '^FAIL projection' "$base/mutated.out"; then
    fail P7_inspan_mutation "--check failed without a FAIL projection row"
    return
  fi

  pass P7_inspan_mutation "pc<iCellFirst mutation changes the projection and fails --check at projection"
}

# P8: mutating the exact, unprojected line
# static const char zMagicHeader[] = SQLITE_FILE_HEADER;
# leaves --print-projection unchanged while --check exits 1 on the pinned
# src/btree.c digest; the unmutated copy is the affirmative control.
check_p8() {
  if [ ! -e "$PINS" ] || [ ! -e "$PROJ" ] || [ ! -e "$MAP" ] ||
     [ ! -e "$PIN_SCRIPT" ]; then
    fail P8_outspan_mutation "cannot establish the pristine control"
    return
  fi
  if [ ! -f "$ROOT/c/sqlite/pins.tsv" ]; then
    fail P8_outspan_mutation "c/sqlite/pins.tsv is absent"
    return
  fi

  local base=$TMP_W/p8
  mkdir -p -- "$base" || { fail P8_outspan_mutation "cannot create a temporary directory"; return; }
  if ! copy_pinned_source "$base/src"; then
    fail P8_outspan_mutation "cannot copy the pinned source"
    return
  fi
  if ! copy_repo "$base/repo"; then
    fail P8_outspan_mutation "cannot copy the tracked artifacts"
    return
  fi

  local anchor='static const char zMagicHeader[] = SQLITE_FILE_HEADER;'
  local count
  count=$(grep -Fxc "$anchor" "$base/src/src/btree.c" || true)
  if [ "$count" -ne 1 ]; then
    fail P8_outspan_mutation "the unprojected anchor occurs $count times, expected 1"
    return
  fi

  if ! run_check "$base/repo" "$base/src" "$base/control.out"; then
    fail P8_outspan_mutation "the pristine source control did not pass --check"
    return
  fi

  if ! sed -i 's/zMagicHeader\[\] = SQLITE_FILE_HEADER;/zMagicHeadeq[] = SQLITE_FILE_HEADER;/' \
      "$base/src/src/btree.c"; then
    fail P8_outspan_mutation "cannot mutate the unprojected anchor"
    return
  fi

  if ! bash "$PIN_SCRIPT" --print-projection \
      --root "$base/repo" --source "$base/src" >"$base/mutated.proj" 2>"$base/mutated.err"; then
    fail P8_outspan_mutation "--print-projection exited nonzero after the mutation"
    return
  fi
  if ! cmp -s "$base/mutated.proj" "$PROJ"; then
    fail P8_outspan_mutation "the unprojected mutation changed --print-projection"
    return
  fi
  if run_check "$base/repo" "$base/src" "$base/mutated.out"; then
    fail P8_outspan_mutation "--check still passed after the unprojected mutation"
    return
  fi
  if ! grep -q '^FAIL pinned src/btree\.c' "$base/mutated.out"; then
    fail P8_outspan_mutation "--check failed without a FAIL pinned src/btree.c row"
    return
  fi

  pass P8_outspan_mutation "unprojected anchor leaves the projection intact and fails --check at the src/btree.c digest"
}

# P9: the doc's pinned-digest table rows equal the manifest rows,
# path-for-path.
check_p9() {
  if [ ! -e "$DOC" ]; then
    fail P9_doc_digests "docs/planning/btree-source-pin.md is absent"
    return
  fi
  if [ ! -e "$PINS" ]; then
    fail P9_doc_digests "c/sqlite-btree/pins.tsv is absent"
    return
  fi

  grep -e $'^pinned\t' "$PINS" > "$TMP_W/p9.pins" || true
  grep -e $'^pinned\t' "$DOC" > "$TMP_W/p9.doc" || true

  local pn dn
  pn=$(awk 'END { print NR + 0 }' "$TMP_W/p9.pins")
  dn=$(awk 'END { print NR + 0 }' "$TMP_W/p9.doc")
  if [ "$pn" -eq 0 ]; then
    fail P9_doc_digests "the manifest has no pinned rows"
    return
  fi
  if [ "$pn" -ne "$dn" ]; then
    fail P9_doc_digests "the manifest has $pn pinned rows, the doc records $dn"
    return
  fi
  if ! cmp -s "$TMP_W/p9.pins" "$TMP_W/p9.doc"; then
    fail P9_doc_digests "a doc digest row differs from the manifest: $(diff "$TMP_W/p9.doc" "$TMP_W/p9.pins" | head -n 1)"
    return
  fi
  pass P9_doc_digests "$pn pinned digest rows equal the manifest path-for-path"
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
