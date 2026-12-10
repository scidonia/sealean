#!/usr/bin/env bash
#
# Behavior contract for the pinned Pillow JPEG decoder projections, their
# source map and the digest manifest.
#
# Usage: bash c/pillow/pin_contract.sh --pillow-12 DIR --pillow-13 DIR \
#            --libjpeg DIR --libjpeg-build DIR [--cc CC] [--python-include DIR]
#
# Seven independent assertions, one PASS/FAIL line each, a final
# "N passed, M failed" line, and exit 0 iff every assertion passed. Exit 2
# is reserved for the harness's own usage or setup errors. Every temporary
# tree and repository copy lives under mktemp -d and is removed on exit;
# nothing is written inside the repository.
#
# The subject is the advertised route, tools/pillow_source_pin.sh --check.
# The assertions with a defective-input case drive that route against a
# throwaway copy of the fetched tree or of the repository's artifacts and
# require the precise FAIL line and exit status; the projection assertions
# read the tracked projections directly.

export LC_ALL=C
export TZ=UTC

PROG=pin_contract.sh

usage() {
  cat <<'EOF'
usage: bash c/pillow/pin_contract.sh --pillow-12 DIR --pillow-13 DIR \
           --libjpeg DIR --libjpeg-build DIR [--cc CC] [--python-include DIR]

  --pillow-12 DIR       Pillow 12.3.0 source tree
  --pillow-13 DIR       Pillow 13.0.0 source tree
  --libjpeg DIR         libjpeg-turbo 3.1.4 source tree
  --libjpeg-build DIR   configured libjpeg-turbo build directory
  --cc CC               C compiler passed to the checker (default: cc)
  --python-include DIR  Python include directory passed to the checker
                        (default: python3-config --includes)

Prints PASS <id> <detail> or FAIL <id> <detail> for each of pins,
projection, map, manifest, guard-discrimination, layout and sensitivity,
then "N passed, M failed". Exits 0 iff all seven passed, 1 when an
assertion failed, and 2 only for its own usage or setup errors.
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

P12=
P13=
LJ=
LJB=
CC=
PYINC=

while [ $# -gt 0 ]; do
  case "$1" in
    --help|-h)
      usage
      exit 0
      ;;
    --pillow-12)
      [ $# -ge 2 ] || die_usage "missing value for --pillow-12"
      P12=$2
      shift 2
      ;;
    --pillow-13)
      [ $# -ge 2 ] || die_usage "missing value for --pillow-13"
      P13=$2
      shift 2
      ;;
    --libjpeg)
      [ $# -ge 2 ] || die_usage "missing value for --libjpeg"
      LJ=$2
      shift 2
      ;;
    --libjpeg-build)
      [ $# -ge 2 ] || die_usage "missing value for --libjpeg-build"
      LJB=$2
      shift 2
      ;;
    --cc)
      [ $# -ge 2 ] || die_usage "missing value for --cc"
      CC=$2
      shift 2
      ;;
    --python-include)
      [ $# -ge 2 ] || die_usage "missing value for --python-include"
      PYINC=$2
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

[ -n "$P12" ] || die_usage "--pillow-12 DIR is required"
[ -n "$P13" ] || die_usage "--pillow-13 DIR is required"
[ -n "$LJ" ] || die_usage "--libjpeg DIR is required"
[ -n "$LJB" ] || die_usage "--libjpeg-build DIR is required"

[ -d "$P12" ] || die_usage "Pillow 12.3.0 directory not found: $P12"
[ -d "$P13" ] || die_usage "Pillow 13.0.0 directory not found: $P13"
[ -d "$LJ" ] || die_usage "libjpeg-turbo directory not found: $LJ"
[ -d "$LJB" ] || die_usage "libjpeg-turbo build directory not found: $LJB"
[ -z "$PYINC" ] || [ -d "$PYINC" ] ||
  die_usage "Python include directory not found: $PYINC"

P12=$(CDPATH= cd -- "$P12" && pwd -P) ||
  die_usage "cannot resolve --pillow-12: $P12"
P13=$(CDPATH= cd -- "$P13" && pwd -P) ||
  die_usage "cannot resolve --pillow-13: $P13"
LJ=$(CDPATH= cd -- "$LJ" && pwd -P) ||
  die_usage "cannot resolve --libjpeg: $LJ"
LJB=$(CDPATH= cd -- "$LJB" && pwd -P) ||
  die_usage "cannot resolve --libjpeg-build: $LJB"

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd -P) ||
  die_setup "cannot resolve the repository root"
CHECK=$ROOT/tools/pillow_source_pin.sh
[ -f "$CHECK" ] ||
  die_setup "the advertised checker is absent: $CHECK"

PINS=$ROOT/c/pillow/pins.tsv
MAP=$ROOT/c/pillow/source-map.tsv
PROJ_DIR=$ROOT/c/pillow

TMP=$(mktemp -d) || die_setup "cannot create a temporary directory"
cleanup() { rm -rf -- "$TMP"; }
trap cleanup EXIT

PASSED=0
FAILED=0
pass() { PASSED=$((PASSED + 1)); printf 'PASS %s %s\n' "$1" "$2"; }
fail() { FAILED=$((FAILED + 1)); printf 'FAIL %s %s\n' "$1" "$2"; }

tmp_n=0
make_dir() {
  tmp_n=$((tmp_n + 1))
  printf '%s\n' "$TMP/d$tmp_n"
}

# A throwaway repository root carrying every delivered artifact the checker
# reads under --root: the whole c/pillow directory (projections, map, pins,
# layout probe and any later witness or generator file) and the checker
# itself under tools/. Missing artifacts are left missing so the checker
# reports them; only a copy failure is a harness error.
repo_copy() {
  local dir
  dir=$(make_dir)
  mkdir -p -- "$dir/c" "$dir/tools" || die_setup "cannot create $dir"
  for f in c/pillow tools/pillow_source_pin.sh; do
    [ -e "$ROOT/$f" ] || continue
    cp -R -- "$ROOT/$f" "$(dirname -- "$dir/$f")/" ||
      die_setup "cannot copy $f"
  done
  printf '%s\n' "$dir"
}

tree_n=0
# A hardlinked copy of a fetched tree. Mutations replace the file at the copy
# path (a new inode), so the fetched tree is never written through.
tree_copy() {
  local src dir
  src=$1
  tree_n=$((tree_n + 1))
  dir=$TMP/tree$tree_n
  if ! cp -al -- "$src" "$dir" 2>/dev/null; then
    rm -rf -- "$dir"
    cp -a -- "$src" "$dir" || die_setup "cannot copy tree $src"
  fi
  printf '%s\n' "$dir"
}

# Append one byte without writing through a hardlink.
append_byte() {
  local f=$1
  cp -- "$f" "$f.mut" && printf 'X' >> "$f.mut" && mv -- "$f.mut" "$f" ||
    die_setup "cannot mutate $f"
}

CHECK_ARGS=(--check)
[ -n "$CC" ] && CHECK_ARGS+=(--cc "$CC")
[ -n "$PYINC" ] && CHECK_ARGS+=(--python-include "$PYINC")

RC=0
route() {
  local log=$1 p12=$2 p13=$3 lj=$4 ljb=$5 root=$6
  bash "$CHECK" "${CHECK_ARGS[@]}" --pillow-12 "$p12" --pillow-13 "$p13" \
    --libjpeg "$lj" --libjpeg-build "$ljb" --root "$root" >"$log" 2>&1
  RC=$?
}

has_line() { grep -Eq -- "$2" "$1"; }

pinned_digest() {
  awk -F'\t' -v r="$1" -v p="$2" \
    '$1 == "pinned" && $2 == r && $3 == p { print $4; exit }' "$PINS"
}

# pins: an appended byte in a pinned 13.0.0 file yields exit 1 and the FAIL
# line naming that file and the expected digest; the pristine tree yields 0.
check_pins() {
  local repo p13 want rc_ctrl rc_mut err=

  repo=$(repo_copy)
  route "$TMP/pins-control.log" "$P12" "$P13" "$LJ" "$LJB" "$repo"
  rc_ctrl=$RC

  p13=$(tree_copy "$P13")
  append_byte "$p13/src/PIL/JpegImagePlugin.py"
  route "$TMP/pins-mutated.log" "$P12" "$p13" "$LJ" "$LJB" "$repo"
  rc_mut=$RC

  want=$(pinned_digest pillow130 src/PIL/JpegImagePlugin.py)

  [ "$rc_ctrl" -eq 0 ] ||
    err="pristine control exited $rc_ctrl, expected 0"
  if [ -z "$want" ]; then
    [ -n "$err" ] || err="c/pillow/pins.tsv has no pillow130 src/PIL/JpegImagePlugin.py row"
  fi
  [ "$rc_mut" -eq 1 ] ||
    err="${err:+$err; }mutated tree exited $rc_mut, expected 1"
  if [ -n "$want" ] && ! has_line "$TMP/pins-mutated.log" \
      "^FAIL pinned pillow130 src/PIL/JpegImagePlugin\\.py: sha256 mismatch \\(expected $want, found [0-9a-f]{64}\\)$"; then
    err="${err:+$err; }no FAIL line naming $want for the mutated path"
  fi
  if has_line "$TMP/pins-mutated.log" \
      '^PASS pinned pillow130 src/PIL/JpegImagePlugin\.py$'; then
    err="${err:+$err; }a PASS line was printed for the mutated path"
  fi

  if [ -n "$err" ]; then
    fail pins "$err"
  else
    pass pins "pristine control exits 0; one appended byte exits 1 with FAIL pinned pillow130 src/PIL/JpegImagePlugin.py"
  fi
}

# projection: changing the 13.0.0 guard comparison yields exit 1, a FAIL for
# the tracked projection, and map invariant 3 naming projection line 208.
check_projection() {
  local repo p13 srcf line247 err=

  repo=$(repo_copy)
  p13=$(tree_copy "$P13")
  srcf=$p13/src/libImaging/JpegDecode.c
  [ -f "$srcf" ] || { fail projection "$srcf is absent in the copied tree"; return; }

  line247=$(sed -n '247p' "$srcf")
  case "$line247" in
    *' > '*) ;;
    *) die_setup "cannot construct the projection defect: line 247 of $srcf has no ' > '" ;;
  esac
  sed -i '247s/ > / >= /' "$srcf" || die_setup "cannot rewrite line 247 of $srcf"
  [ "$(sed -n '247p' "$srcf")" != "$line247" ] ||
    die_setup "line 247 of $srcf did not change"

  route "$TMP/projection.log" "$P12" "$p13" "$LJ" "$LJB" "$repo"

  [ "$RC" -eq 1 ] ||
    err="mutated source exited $RC, expected 1"
  has_line "$TMP/projection.log" \
    '^FAIL projection jpegdecode_13: c/pillow/jpegdecode_13\.c differs$' ||
    err="${err:+$err; }no FAIL projection jpegdecode_13 line"
  has_line "$TMP/projection.log" \
    '^FAIL map invariant 3: jpegdecode_13 out_line 208 \(pillow130 src/libImaging/JpegDecode\.c:247\) differs from projection line 208$' ||
    err="${err:+$err; }no map invariant 3 line naming out_line 208"

  if [ -n "$err" ]; then
    fail projection "$err"
  else
    pass projection "line 247 changed to >= exits 1 with FAIL projection jpegdecode_13 and map invariant 3 at out_line 208"
  fi
}

# map: one checked-in row's source_line changed yields exit 1, the byte
# comparison naming source-map.tsv, and invariant 2 naming the row.
check_map() {
  local repo mapf row proj out root file start end src first_out delta mut err=

  repo=$(repo_copy)
  mapf=$repo/c/pillow/source-map.tsv
  [ -f "$mapf" ] || { fail map "c/pillow/source-map.tsv is absent"; return; }

  row=$(awk -F'\t' '$1 == "jpegdecode_13" && $2 == "208" { print; exit }' "$mapf")
  [ -n "$row" ] ||
    { fail map "c/pillow/source-map.tsv has no jpegdecode_13 out_line 208 row"; return; }
  IFS=$'\t' read -r proj out root file start end src <<<"$row"

  first_out=$(awk -F'\t' -v p="$proj" -v s="$start" -v e="$end" \
    '$1 == p && $5 == s && $6 == e {
       if (min == "" || $2 + 0 < min) min = $2 + 0
     }
     END { print min }' "$mapf")
  delta=$((out - first_out))
  mut=$((src + 1))

  awk -F'\t' -v p="$proj" -v o="$out" -v m="$mut" \
    'BEGIN { OFS = "\t" } $1 == p && $2 == o { $7 = m } { print }' \
    "$mapf" >"$mapf.new" && mv -- "$mapf.new" "$mapf" ||
    die_setup "cannot rewrite $mapf"

  route "$TMP/map.log" "$P12" "$P13" "$LJ" "$LJB" "$repo"

  [ "$RC" -eq 1 ] ||
    err="mutated map exited $RC, expected 1"
  has_line "$TMP/map.log" \
    '^FAIL map regenerates byte-identically: c/pillow/source-map\.tsv differs$' ||
    err="${err:+$err; }no FAIL naming c/pillow/source-map.tsv"
  has_line "$TMP/map.log" \
    "^FAIL map invariant 2: source_line $mut at out_line $out is not ${start}\\+${delta}$" ||
    err="${err:+$err; }no map invariant 2 line for out_line $out"

  if [ -n "$err" ]; then
    fail map "$err"
  else
    pass map "out_line $out source_line $src changed to $mut exits 1 with FAIL map regenerates byte-identically and FAIL map invariant 2"
  fi
}

# manifest: one pins.tsv digest changed yields exit 1 and the manifest
# regeneration FAIL naming pins.tsv.
check_manifest() {
  local repo pinsf rows err=

  repo=$(repo_copy)
  pinsf=$repo/c/pillow/pins.tsv
  [ -f "$pinsf" ] || { fail manifest "c/pillow/pins.tsv is absent"; return; }
  rows=$(awk 'END { print NR }' "$pinsf")
  [ "$rows" -ge 2 ] ||
    { fail manifest "c/pillow/pins.tsv has no data rows"; return; }

  awk -F'\t' 'BEGIN { OFS = "\t" }
    NR == 1 { print; next }
    NR == 2 { c = substr($4, 1, 1); r = (c == "0") ? "1" : "0"; $4 = r substr($4, 2); print; next }
    { print }' "$pinsf" >"$pinsf.new" && mv -- "$pinsf.new" "$pinsf" ||
    die_setup "cannot rewrite $pinsf"

  route "$TMP/manifest.log" "$P12" "$P13" "$LJ" "$LJB" "$repo"

  [ "$RC" -eq 1 ] ||
    err="mutated manifest exited $RC, expected 1"
  has_line "$TMP/manifest.log" \
    '^FAIL manifest regenerates byte-identically: c/pillow/pins\.tsv differs$' ||
    err="${err:+$err; }no FAIL manifest regenerates byte-identically naming c/pillow/pins.tsv"

  if [ -n "$err" ]; then
    fail manifest "$err"
  else
    pass manifest "one changed digest exits 1 with FAIL manifest regenerates byte-identically"
  fi
}

# guard-discrimination: the tracked 13.0.0 projection carries the exact
# geometry guard at 205-214 and the 12.3.0 projection does not; the read
# sites and the row-buffer allocation are at their recorded lines.
check_guard() {
  local g13 g12 ds12 ds13 expected actual line208 l13 l12 c13 c12 a12 a13 err=

  g13=$PROJ_DIR/jpegdecode_13.c
  g12=$PROJ_DIR/jpegdecode_12.c
  ds12=$PROJ_DIR/decode_setimage_12.c
  ds13=$PROJ_DIR/decode_setimage_13.c

  for f in "$g13" "$g12" "$ds12" "$ds13"; do
    [ -f "$f" ] || { fail guard-discrimination "$f is absent"; return; }
  done

  expected=$TMP/guard.expected
  actual=$TMP/guard.actual
  cat >"$expected" <<'EOF'
            /* The scanline buffer was sized from the tile extents and the
               unpacker, not from the JPEG header, so make sure the lines
               libjpeg is about to produce actually fit in it. */
            if (context->cinfo.output_width > (JDIMENSION)state->xsize ||
                (size_t)context->cinfo.output_components * context->cinfo.output_width >
                    (size_t)state->bytes) {
                jpeg_destroy_decompress(&context->cinfo);
                state->errcode = IMAGING_CODEC_BROKEN;
                return -1;
            }
EOF
  sed -n '205,214p' "$g13" >"$actual"
  cmp -s "$expected" "$actual" ||
    err="jpegdecode_13.c lines 205-214 are not the recorded guard block"

  line208=$(sed -n '208p' "$g13")
  case "$line208" in
    *'output_width > (JDIMENSION)state->xsize'*) ;;
    *) err="${err:+$err; }line 208 lacks output_width > (JDIMENSION)state->xsize" ;;
  esac

  grep -Fq 'output_width > (JDIMENSION)state->xsize' "$g12" &&
    err="${err:+$err; }jpegdecode_12.c contains the guard width comparison"
  grep -Fq '(size_t)state->bytes' "$g12" &&
    err="${err:+$err; }jpegdecode_12.c contains the guard bytes comparison"

  l13=$(grep -nF 'jpeg_read_scanlines(' "$g13" | cut -d: -f1)
  c13=$(grep -cF 'jpeg_read_scanlines(' "$g13")
  [ "$c13" -eq 1 ] && [ "$l13" = 224 ] ||
    err="${err:+$err; }jpeg_read_scanlines in jpegdecode_13.c is at ${l13:-nowhere} (count $c13), expected 224"
  l12=$(grep -nF 'jpeg_read_scanlines(' "$g12" | cut -d: -f1)
  c12=$(grep -cF 'jpeg_read_scanlines(' "$g12")
  [ "$c12" -eq 1 ] && [ "$l12" = 213 ] ||
    err="${err:+$err; }jpeg_read_scanlines in jpegdecode_12.c is at ${l12:-nowhere} (count $c12), expected 213"

  a12=$(sed -n '43p' "$ds12")
  a13=$(sed -n '49p' "$ds13")
  case "$a12" in
    *'state->bytes = (state->bits * state->xsize + 7) / 8;'*) ;;
    *) err="${err:+$err; }decode_setimage_12.c line 43 lacks the recorded allocation expression" ;;
  esac
  case "$a13" in
    *'state->bytes = (state->bits * state->xsize + 7) / 8;'*) ;;
    *) err="${err:+$err; }decode_setimage_13.c line 49 lacks the recorded allocation expression" ;;
  esac

  if [ -n "$err" ]; then
    fail guard-discrimination "$err"
  else
    pass guard-discrimination "guard text at 205-214 (comparison at 208), absent from 12; read sites 224/213; allocation expression in both"
  fi
}

# layout: the advertised route compiles the tracked probe in both views and
# requires the 51 recorded rows. A throwaway probe whose printed
# output_width row reads 132 exits 1 with the FAIL line naming
# field.jpeg_decompress_struct.output_width, and a repository copy without
# c/pillow/layout_probe.c exits 1 with the checker's two absent-file FAIL
# lines; neither may print a layout PASS line.
check_layout() {
  local repo repo_bad repo_noprobe probe line err=

  if [ -z "$PYINC" ] &&
      { ! command -v python3-config >/dev/null 2>&1 ||
        [ -z "$(python3-config --includes 2>/dev/null)" ]; }; then
    die_setup "no Python include directory: pass --python-include DIR or provide python3-config --includes"
  fi

  repo=$(repo_copy)
  route "$TMP/layout-control.log" "$P12" "$P13" "$LJ" "$LJB" "$repo"

  [ "$RC" -eq 0 ] ||
    err="pristine control exited $RC, expected 0"
  has_line "$TMP/layout-control.log" '^PASS layout probe$' ||
    err="${err:+$err; }no PASS layout probe line"
  has_line "$TMP/layout-control.log" '^PASS layout probe \(internal view\)$' ||
    err="${err:+$err; }no PASS layout probe (internal view) line"

  repo_bad=$(repo_copy)
  probe=$repo_bad/c/pillow/layout_probe.c
  [ -f "$probe" ] ||
    { fail layout "c/pillow/layout_probe.c is absent from the repository copy"; return; }
  line=$(grep -nF 'printf("field\tjpeg_decompress_struct.output_width\t%zu\n",' \
      "$probe" | cut -d: -f1)
  [ -n "$line" ] ||
    die_setup "cannot construct the layout defect: $probe has no printed output_width row"
  sed -n "$((line + 1))p" "$probe" |
      grep -Fq 'offsetof(struct jpeg_decompress_struct, output_width)' ||
    die_setup "cannot construct the layout defect: the printed output_width row of $probe is not where expected"
  sed -i "$((line + 1))s/.*/         (size_t)132);/" "$probe" ||
    die_setup "cannot rewrite the printed output_width row of $probe"

  route "$TMP/layout-defect.log" "$P12" "$P13" "$LJ" "$LJB" "$repo_bad"

  [ "$RC" -eq 1 ] ||
    err="${err:+$err; }defective probe exited $RC, expected 1"
  has_line "$TMP/layout-defect.log" \
    '^FAIL layout probe: row [0-9]+ field\.jpeg_decompress_struct\.output_width is 132, expected 136$' ||
    err="${err:+$err; }no FAIL line naming field.jpeg_decompress_struct.output_width"
  has_line "$TMP/layout-defect.log" '^PASS layout probe$' &&
    err="${err:+$err; }a layout PASS line was printed for the defective probe"
  has_line "$TMP/layout-defect.log" '^PASS layout probe \(internal view\)$' &&
    err="${err:+$err; }an internal-view layout PASS line was printed for the defective probe"

  repo_noprobe=$(repo_copy)
  probe=$repo_noprobe/c/pillow/layout_probe.c
  rm -f -- "$probe" || die_setup "cannot remove $probe"
  [ ! -e "$probe" ] || die_setup "$probe still exists"

  route "$TMP/layout-absent.log" "$P12" "$P13" "$LJ" "$LJB" "$repo_noprobe"

  [ "$RC" -eq 1 ] ||
    err="${err:+$err; }absent probe exited $RC, expected 1"
  has_line "$TMP/layout-absent.log" \
    '^FAIL layout probe: c/pillow/layout_probe\.c is absent$' ||
    err="${err:+$err; }no FAIL layout probe line naming the absent c/pillow/layout_probe.c"
  has_line "$TMP/layout-absent.log" \
    '^FAIL layout probe \(internal view\): c/pillow/layout_probe\.c is absent$' ||
    err="${err:+$err; }no FAIL layout probe (internal view) line naming the absent c/pillow/layout_probe.c"
  has_line "$TMP/layout-absent.log" '^PASS layout probe$' &&
    err="${err:+$err; }a layout PASS line was printed for the absent probe"
  has_line "$TMP/layout-absent.log" '^PASS layout probe \(internal view\)$' &&
    err="${err:+$err; }an internal-view layout PASS line was printed for the absent probe"

  if [ -n "$err" ]; then
    fail layout "$err"
  else
    pass layout "control exits 0 with PASS layout probe and PASS layout probe (internal view); printed output_width 132 exits 1 with FAIL naming field.jpeg_decompress_struct.output_width; absent c/pillow/layout_probe.c exits 1 with FAIL layout probe and FAIL layout probe (internal view)"
  fi
}

# sensitivity: --check exits 0 on the controls, and a one-byte change to
# either the tracked projection or the pinned 13.0.0 source is named.
check_sensitivity() {
  local repo repo_p p13 want rc_ctrl rc_proj rc_src err=

  repo=$(repo_copy)
  route "$TMP/sensitivity-control.log" "$P12" "$P13" "$LJ" "$LJB" "$repo"
  rc_ctrl=$RC

  repo_p=$(repo_copy)
  append_byte "$repo_p/c/pillow/jpegdecode_13.c"
  route "$TMP/sensitivity-projection.log" "$P12" "$P13" "$LJ" "$LJB" "$repo_p"
  rc_proj=$RC

  p13=$(tree_copy "$P13")
  append_byte "$p13/src/libImaging/JpegDecode.c"
  route "$TMP/sensitivity-source.log" "$P12" "$p13" "$LJ" "$LJB" "$repo"
  rc_src=$RC

  want=$(pinned_digest pillow130 src/libImaging/JpegDecode.c)

  [ "$rc_ctrl" -eq 0 ] ||
    err="pristine control exited $rc_ctrl, expected 0"
  [ "$rc_proj" -eq 1 ] ||
    err="${err:+$err; }mutated projection exited $rc_proj, expected 1"
  has_line "$TMP/sensitivity-projection.log" \
    '^FAIL projection jpegdecode_13: c/pillow/jpegdecode_13\.c differs$' ||
    err="${err:+$err; }no FAIL naming c/pillow/jpegdecode_13.c"
  [ "$rc_src" -eq 1 ] ||
    err="${err:+$err; }mutated source exited $rc_src, expected 1"
  if [ -z "$want" ]; then
    err="${err:+$err; }c/pillow/pins.tsv has no pillow130 src/libImaging/JpegDecode.c row"
  elif ! has_line "$TMP/sensitivity-source.log" \
      "^FAIL pinned pillow130 src/libImaging/JpegDecode\\.c: sha256 mismatch \\(expected $want, found [0-9a-f]{64}\\)$"; then
    err="${err:+$err; }no FAIL naming pillow130 src/libImaging/JpegDecode.c"
  fi

  if [ -n "$err" ]; then
    fail sensitivity "$err"
  else
    pass sensitivity "control exits 0; a byte in jpegdecode_13.c and a byte in the pinned JpegDecode.c each exit 1 naming the artifact"
  fi
}

check_pins
check_projection
check_map
check_manifest
check_guard
check_layout
check_sensitivity

printf '%d passed, %d failed\n' "$PASSED" "$FAILED"
[ "$FAILED" -eq 0 ]
