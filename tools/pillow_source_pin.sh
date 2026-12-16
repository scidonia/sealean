#!/usr/bin/env bash
#
# Generate and verify the pinned Pillow JPEG decoder projections, the
# libjpeg-turbo decompression contract excerpts, the decompression layout and
# the SOF3 witness material.
#
# The ordered span table below is the authority for slicing. Every projection,
# the source map and the digest manifest are regenerated from it; the
# checked-in map is never the input to slicing.
#
# Exit status: 0 when every executed check passed, 1 when a check failed,
# 2 for a usage or setup error.

export LC_ALL=C
export TZ=UTC

PROG=pillow_source_pin.sh

# The SOF3 witness is a function of the generator's constants; its digest is
# the recorded output of the generator this one reproduces.
WITNESS_SHA256=75b1b73205970f4f4ef86a1098ae29bb5744355b06303de58b23df4863852151

PROJECTIONS=(
  jpegdecode_13
  jpegdecode_12
  decode_setimage_13
  decode_setimage_12
  jpeg_state
  imaging_codec_state
  imaging_codec_state_12
  libjpeg_contract
)

usage() {
  cat <<'EOF'
usage: pillow_source_pin.sh --help
       pillow_source_pin.sh --pillow-12 DIR --pillow-13 DIR --libjpeg DIR --libjpeg-build DIR [--root DIR] --manifest
       pillow_source_pin.sh [--pillow-12 DIR] [--pillow-13 DIR] [--libjpeg DIR] --print-projection NAME
       pillow_source_pin.sh --print-map
       pillow_source_pin.sh [--pillow-12 DIR] [--pillow-13 DIR] [--libjpeg DIR] [--libjpeg-build DIR] [--root DIR] [--cc CC] [--python-include DIR] --check

  --pillow-12 DIR       Pillow 12.3.0 source tree (root pillow123)
  --pillow-13 DIR       Pillow 13.0.0 source tree (root pillow130)
  --libjpeg DIR         libjpeg-turbo 3.1.4 source tree (root libjpeg)
  --libjpeg-build DIR   configured libjpeg-turbo build directory (root libjpeg-build)
  --root DIR            repository root (default: parent of this script's dir)
  --cc CC               C compiler for the compiled checks (default: cc)
  --python-include DIR  Python include directory (default: python3-config --includes)
  --manifest            write c/pillow/pins.tsv to stdout
  --print-projection NAME
                        write one projection to stdout
  --print-map           write c/pillow/source-map.tsv to stdout
  --check               verify digests, regeneration, the map invariants and
                        the layout probe

Projection names: jpegdecode_13 jpegdecode_12 decode_setimage_13
decode_setimage_12 jpeg_state imaging_codec_state imaging_codec_state_12
libjpeg_contract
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

# The ordered span table: projection, root, file, span_start, span_end.
span_table() {
  cat <<'EOF'
jpegdecode_13	pillow130	src/libImaging/JpegDecode.c	1	22
jpegdecode_13	pillow130	src/libImaging/JpegDecode.c	24	24
jpegdecode_13	pillow130	src/libImaging/JpegDecode.c	26	26
jpegdecode_13	pillow130	src/libImaging/JpegDecode.c	28	35
jpegdecode_13	pillow130	src/libImaging/JpegDecode.c	37	37
jpegdecode_13	pillow130	src/libImaging/JpegDecode.c	67	111
jpegdecode_13	pillow130	src/libImaging/JpegDecode.c	113	125
jpegdecode_13	pillow130	src/libImaging/JpegDecode.c	131	299
jpegdecode_13	pillow130	src/libImaging/JpegDecode.c	301	314
jpegdecode_13	pillow130	src/libImaging/JpegDecode.c	316	316
jpegdecode_12	pillow123	src/libImaging/JpegDecode.c	1	22
jpegdecode_12	pillow123	src/libImaging/JpegDecode.c	24	24
jpegdecode_12	pillow123	src/libImaging/JpegDecode.c	26	26
jpegdecode_12	pillow123	src/libImaging/JpegDecode.c	28	35
jpegdecode_12	pillow123	src/libImaging/JpegDecode.c	37	37
jpegdecode_12	pillow123	src/libImaging/JpegDecode.c	67	111
jpegdecode_12	pillow123	src/libImaging/JpegDecode.c	113	125
jpegdecode_12	pillow123	src/libImaging/JpegDecode.c	131	288
jpegdecode_12	pillow123	src/libImaging/JpegDecode.c	290	304
jpegdecode_12	pillow123	src/libImaging/JpegDecode.c	306	306
decode_setimage_13	pillow130	src/decode.c	1	28
decode_setimage_13	pillow130	src/decode.c	215	243
decode_setimage_12	pillow123	src/decode.c	1	28
decode_setimage_12	pillow123	src/decode.c	213	234
jpeg_state	pillow130	src/libImaging/Jpeg.h	1	52
imaging_codec_state	pillow130	src/libImaging/Imaging.h	597	597
imaging_codec_state	pillow130	src/libImaging/Imaging.h	694	694
imaging_codec_state	pillow130	src/libImaging/Imaging.h	714	728
imaging_codec_state_12	pillow123	src/libImaging/Imaging.h	597	597
imaging_codec_state_12	pillow123	src/libImaging/Imaging.h	694	694
imaging_codec_state_12	pillow123	src/libImaging/Imaging.h	714	726
libjpeg_contract	libjpeg	src/jmorecfg.h	1	18
libjpeg_contract	libjpeg	src/jmorecfg.h	156	156
libjpeg_contract	libjpeg	src/jmorecfg.h	265	266
libjpeg_contract	libjpeg	src/jpeglib.h	1	19
libjpeg_contract	libjpeg	src/jpeglib.h	521	770
libjpeg_contract	libjpeg	src/jdmaster.c	1	20
libjpeg_contract	libjpeg	src/jdmaster.c	524	532
libjpeg_contract	libjpeg	src/jdlossls.c	1	15
libjpeg_contract	libjpeg	src/jdlossls.c	16	21
libjpeg_contract	libjpeg	src/jdlossls.c	241	272
EOF
}

# Pinned closure in manifest order: role, root, path. Within a root the paths
# are sorted under LC_ALL=C.
pinned_files() {
  cat <<'EOF'
pillow123	LICENSE
pillow123	src/PIL/ImageFile.py
pillow123	src/PIL/JpegImagePlugin.py
pillow123	src/decode.c
pillow123	src/libImaging/Imaging.h
pillow123	src/libImaging/Jpeg.h
pillow123	src/libImaging/JpegDecode.c
pillow130	LICENSE
pillow130	src/PIL/ImageFile.py
pillow130	src/PIL/JpegImagePlugin.py
pillow130	src/decode.c
pillow130	src/libImaging/Imaging.h
pillow130	src/libImaging/Jpeg.h
pillow130	src/libImaging/JpegDecode.c
pillow130	src/libImaging/Unpack.c
libjpeg	LICENSE.md
libjpeg	README.ijg
libjpeg	src/jdlossls.c
libjpeg	src/jdmaster.c
libjpeg	src/jmorecfg.h
libjpeg	src/jpeglib.h
EOF
}

# Generated closure in manifest order: role, root, path.
generated_files() {
  cat <<'EOF'
libjpeg-build	jconfig.h
EOF
}

# Committed fixture closure in manifest order: root, path. Fixture bytes are
# read under the repository root.
fixture_files() {
  cat <<'EOF'
repo	c/pillow/witness/sof3_1200x1100.jpg
repo	c/pillow/witness/baseline_dct_1200x1100.jpg
EOF
}

# The recorded layout of the pinned profile, in the probe's fixed order:
# kind, name, value. The probe asserts the same facts at compile time; the
# layout checks compare its printed rows with this table.
layout_expected() {
  cat <<'EOF'
size	JDIMENSION	4
size	boolean	4
size	JSAMPLE	1
type	JPEGSTATE.size	1080
type	JPEGSTATE.align	8
field	JPEGSTATE.jpegmode	0
field	JPEGSTATE.rawmode	4
field	JPEGSTATE.draft	8
field	JPEGSTATE.scale	12
field	JPEGSTATE.cinfo	16
field	JPEGSTATE.error	648
field	JPEGSTATE.source	1016
type	ImagingCodecStateInstance.size	88
field	ImagingCodecStateInstance.count	0
field	ImagingCodecStateInstance.state	4
field	ImagingCodecStateInstance.errcode	8
field	ImagingCodecStateInstance.y	16
field	ImagingCodecStateInstance.xsize	24
field	ImagingCodecStateInstance.ysize	28
field	ImagingCodecStateInstance.xoff	32
field	ImagingCodecStateInstance.yoff	36
field	ImagingCodecStateInstance.shuffle	40
field	ImagingCodecStateInstance.bits	48
field	ImagingCodecStateInstance.bytes	52
field	ImagingCodecStateInstance.planes	56
field	ImagingCodecStateInstance.buffer	64
field	ImagingCodecStateInstance.context	72
type	jpeg_decompress_struct.size	632
type	jpeg_decompress_struct.align	8
macro	JPEG_LIB_VERSION	62
macro	LIBJPEG_TURBO_VERSION	3.1.4
macro	LIBJPEG_TURBO_VERSION_NUMBER	3001004
enum	JCS_GRAYSCALE	1
enum	JCS_RGB	2
enum	JCS_YCbCr	3
enum	JCS_CMYK	4
enum	JCS_YCCK	5
field	jpeg_decompress_struct.image_width	48
field	jpeg_decompress_struct.image_height	52
field	jpeg_decompress_struct.num_components	56
field	jpeg_decompress_struct.jpeg_color_space	60
field	jpeg_decompress_struct.out_color_space	64
field	jpeg_decompress_struct.scale_num	68
field	jpeg_decompress_struct.scale_denom	72
field	jpeg_decompress_struct.output_width	136
field	jpeg_decompress_struct.output_height	140
field	jpeg_decompress_struct.out_color_components	144
field	jpeg_decompress_struct.output_components	148
field	jpeg_decompress_struct.rec_outbuf_height	152
field	jpeg_decompress_struct.output_scanline	168
field	jpeg_decompress_struct.data_precision	296
EOF
}

# The recorded 12.3.0 codec-state layout, in the second probe's fixed order.
# The probe asserts the same facts at compile time; the layout check compares
# its printed rows with this table.
layout_expected_12() {
  cat <<'EOF'
type	ImagingCodecStateInstance.size	80
type	ImagingCodecStateInstance.align	8
field	ImagingCodecStateInstance.count	0
field	ImagingCodecStateInstance.state	4
field	ImagingCodecStateInstance.errcode	8
field	ImagingCodecStateInstance.y	16
field	ImagingCodecStateInstance.xsize	24
field	ImagingCodecStateInstance.ysize	28
field	ImagingCodecStateInstance.xoff	32
field	ImagingCodecStateInstance.yoff	36
field	ImagingCodecStateInstance.shuffle	40
field	ImagingCodecStateInstance.bits	48
field	ImagingCodecStateInstance.bytes	52
field	ImagingCodecStateInstance.buffer	56
field	ImagingCodecStateInstance.context	64
field	ImagingCodecStateInstance.fd	72
EOF
}

# Print the first row at which the probe's output differs from the expected
# table, naming the fact; print nothing when every row matches.
layout_first_diff() {
  awk -F '\t' '
    NR == FNR {
      n = FNR
      ekind[n] = $1; ename[n] = $2; eval[n] = $3
      next
    }
    {
      if (FNR > n) {
        printf "row %d is unexpected: %s\n", FNR, $0
        exit
      }
      if ($1 != ekind[FNR] || $2 != ename[FNR] || $3 != eval[FNR]) {
        printf "row %d %s.%s is %s, expected %s\n", FNR, ekind[FNR], ename[FNR], $3, eval[FNR]
        exit
      }
    }
    END {
      if (FNR < n)
        printf "row %d %s.%s is missing, expected %s\n", FNR + 1, ekind[FNR + 1], ename[FNR + 1], eval[FNR + 1]
    }
  ' "$1" "$2"
}

root_flag() {
  case "$1" in
    pillow123) printf '%s\n' --pillow-12 ;;
    pillow130) printf '%s\n' --pillow-13 ;;
    libjpeg) printf '%s\n' --libjpeg ;;
    libjpeg-build) printf '%s\n' --libjpeg-build ;;
    repo) printf '%s\n' --root ;;
    *) return 1 ;;
  esac
}

root_dir() {
  case "$1" in
    pillow123) printf '%s\n' "$P12" ;;
    pillow130) printf '%s\n' "$P13" ;;
    libjpeg) printf '%s\n' "$LJ" ;;
    libjpeg-build) printf '%s\n' "$LJB" ;;
    repo) printf '%s\n' "$ROOT" ;;
    *) return 1 ;;
  esac
}

projection_file() {
  case "$1" in
    jpegdecode_13) printf '%s\n' c/pillow/jpegdecode_13.c ;;
    jpegdecode_12) printf '%s\n' c/pillow/jpegdecode_12.c ;;
    decode_setimage_13) printf '%s\n' c/pillow/decode_setimage_13.c ;;
    decode_setimage_12) printf '%s\n' c/pillow/decode_setimage_12.c ;;
    jpeg_state) printf '%s\n' c/pillow/jpeg_state.h ;;
    imaging_codec_state) printf '%s\n' c/pillow/imaging_codec_state.h ;;
    imaging_codec_state_12) printf '%s\n' c/pillow/imaging_codec_state_12.h ;;
    libjpeg_contract) printf '%s\n' c/pillow/libjpeg_contract.c ;;
    *) return 1 ;;
  esac
}

resolve_root() {
  local d
  d=$(dirname -- "$0")
  (CDPATH= cd -- "$d/.." && pwd -P)
}

MODE=
P12=
P13=
LJ=
LJB=
ROOT_OPT=
ROOT=
CC=cc
PYINC=
PROJ_NAME=

need_value() {
  [ $# -ge 2 ] || die_usage "missing value for $1"
}

while [ $# -gt 0 ]; do
  case "$1" in
    --help)
      usage
      exit 0
      ;;
    --pillow-12)
      need_value "$@"; P12=$2; shift 2 ;;
    --pillow-13)
      need_value "$@"; P13=$2; shift 2 ;;
    --libjpeg)
      need_value "$@"; LJ=$2; shift 2 ;;
    --libjpeg-build)
      need_value "$@"; LJB=$2; shift 2 ;;
    --root)
      need_value "$@"; ROOT_OPT=$2; shift 2 ;;
    --cc)
      need_value "$@"; CC=$2; shift 2 ;;
    --python-include)
      need_value "$@"; PYINC=$2; shift 2 ;;
    --manifest|--print-map|--check)
      [ -z "$MODE" ] || die_usage "more than one mode selected"
      MODE=$1
      shift
      ;;
    --print-projection)
      [ -z "$MODE" ] || die_usage "more than one mode selected"
      need_value "$@"
      MODE=$1
      PROJ_NAME=$2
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

[ -n "$MODE" ] || die_usage "no mode selected"

for opt in P12 P13 LJ LJB; do
  eval "d=\${$opt}"
  [ -z "$d" ] || [ -d "$d" ] || die_setup "directory not found: $d"
done

if [ -n "$ROOT_OPT" ]; then
  ROOT=$ROOT_OPT
else
  ROOT=$(resolve_root) || die_setup "cannot resolve repository root"
fi
[ -d "$ROOT" ] || die_setup "repository root not found: $ROOT"

if [ "$MODE" = --manifest ]; then
  [ -n "$P12" ] || die_usage "--manifest requires --pillow-12 DIR"
  [ -n "$P13" ] || die_usage "--manifest requires --pillow-13 DIR"
  [ -n "$LJ" ] || die_usage "--manifest requires --libjpeg DIR"
  [ -n "$LJB" ] || die_usage "--manifest requires --libjpeg-build DIR"
fi

if [ "$MODE" = --print-projection ]; then
  found=0
  for name in "${PROJECTIONS[@]}"; do
    [ "$name" = "$PROJ_NAME" ] && found=1
  done
  [ "$found" -eq 1 ] || die_usage "unknown projection: $PROJ_NAME"
  while IFS=$'\t' read -r proj root file start end; do
    [ "$proj" = "$PROJ_NAME" ] || continue
    d=$(root_dir "$root") || die_setup "unknown root: $root"
    [ -n "$d" ] || die_setup "projection $PROJ_NAME requires $(root_flag "$root") DIR"
  done < <(span_table)
fi

file_lines() {
  awk 'END { print NR }' "$1"
}

# Every span must fit inside its file. This is a setup property of the pinned
# source trees, not a pin assertion. Spans whose root is not supplied are
# skipped.
check_spans() {
  local proj root file start end d n
  while IFS=$'\t' read -r proj root file start end; do
    [ -n "$proj" ] || continue
    d=$(root_dir "$root") || continue
    [ -n "$d" ] || continue
    [ -f "$d/$file" ] || die_setup "missing source file: $d/$file"
    n=$(file_lines "$d/$file") || die_setup "cannot read $d/$file"
    if [ "$end" -gt "$n" ]; then
      die_setup "span $proj $root $file:$start-$end exceeds $file ($n lines)"
    fi
  done < <(span_table)
}

# Records are LF-terminated; awk terminates the last record of a file that
# lacks a trailing LF, which is exactly the byte rule the projection needs.
emit_projection() {
  local name=$1 proj root file start end d
  while IFS=$'\t' read -r proj root file start end; do
    [ "$proj" = "$name" ] || continue
    d=$(root_dir "$root")
    [ -n "$d" ] || die_setup "projection $name requires root $root"
    awk -v s="$start" -v e="$end" 'NR >= s && NR <= e' "$d/$file"
  done < <(span_table)
}

emit_map() {
  local proj root file start end cur= out=1 line
  printf 'projection\tout_line\troot\tfile\tspan_start\tspan_end\tsource_line\n'
  while IFS=$'\t' read -r proj root file start end; do
    [ -n "$proj" ] || continue
    if [ "$proj" != "$cur" ]; then
      cur=$proj
      out=1
    fi
    line=$start
    while [ "$line" -le "$end" ]; do
      printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' \
        "$proj" "$out" "$root" "$file" "$start" "$end" "$line"
      out=$((out + 1))
      line=$((line + 1))
    done
  done < <(span_table)
}

digest_of() {
  local sum
  sum=$(sha256sum -- "$1") || return 1
  printf '%s\n' "${sum%%[[:space:]]*}"
}

emit_manifest() {
  local root path d h
  printf 'role\troot\tpath\tsha256\n'
  while IFS=$'\t' read -r root path; do
    [ -n "$root" ] || continue
    d=$(root_dir "$root")
    [ -n "$d" ] || die_setup "no directory supplied for root $root"
    h=$(digest_of "$d/$path") || die_setup "cannot hash $d/$path"
    printf 'pinned\t%s\t%s\t%s\n' "$root" "$path" "$h"
  done < <(pinned_files)
  while IFS=$'\t' read -r root path; do
    [ -n "$root" ] || continue
    d=$(root_dir "$root")
    [ -n "$d" ] || die_setup "no directory supplied for root $root"
    h=$(digest_of "$d/$path") || die_setup "cannot hash $d/$path"
    printf 'generated\t%s\t%s\t%s\n' "$root" "$path" "$h"
  done < <(generated_files)
  while IFS=$'\t' read -r root path; do
    [ -n "$root" ] || continue
    d=$(root_dir "$root")
    [ -n "$d" ] || die_setup "no directory supplied for root $root"
    h=$(digest_of "$d/$path") || die_setup "cannot hash $d/$path"
    printf 'fixture\t%s\t%s\t%s\n' "$root" "$path" "$h"
  done < <(fixture_files)
}

run_check() {
  local tmpd
  tmpd=$(mktemp -d) || die_setup "cannot create a temporary directory"
  trap 'rm -rf -- "$tmpd"' EXIT

  local pass_n=0 fail_n=0 skip_n=0
  pass_c() { pass_n=$((pass_n + 1)); printf 'PASS %s\n' "$1"; }
  fail_c() { fail_n=$((fail_n + 1)); printf 'FAIL %s\n' "$1" >&2; }
  skip_c() { skip_n=$((skip_n + 1)); printf 'SKIP %s\n' "$1"; }

  local pins="$ROOT/c/pillow/pins.tsv"
  local map="$ROOT/c/pillow/source-map.tsv"

  # --- span table and its expected record sequence --------------------
  local -a t_proj=() t_root=() t_file=() t_start=() t_end=()
  local a b c d e
  while IFS=$'\t' read -r a b c d e; do
    [ -n "$a" ] || continue
    t_proj+=("$a"); t_root+=("$b"); t_file+=("$c")
    t_start+=("$d"); t_end+=("$e")
  done < <(span_table)

  local -a e_proj=() e_out=()
  local i k ln cur= cnt=0
  for i in "${!t_start[@]}"; do
    ln=$((t_end[i] - t_start[i] + 1))
    for ((k = 0; k < ln; k++)); do
      if [ "${t_proj[$i]}" != "$cur" ]; then
        cur=${t_proj[$i]}
        cnt=1
      else
        cnt=$((cnt + 1))
      fi
      e_proj+=("$cur")
      e_out+=("$cnt")
    done
  done
  local expected_rows=${#e_proj[@]}

  # --- manifest structure ---------------------------------------------
  local -a mrole=() mroot=() mpath=() mdigest=()
  local rows=0 manifest_ok=1 manifest_detail= header=
  if [ ! -f "$pins" ]; then
    manifest_ok=0
    manifest_detail="c/pillow/pins.tsv is absent"
  else
    {
      IFS= read -r header || header=
      if [ "$header" != "$(printf 'role\troot\tpath\tsha256')" ]; then
        manifest_ok=0
        manifest_detail="unexpected header row"
      fi
      local role root path sha
      while IFS=$'\t' read -r role root path sha || [ -n "$role" ]; do
        [ -n "$role$root$path$sha" ] || continue
        rows=$((rows + 1))
        mrole+=("$role"); mroot+=("$root")
        mpath+=("$path"); mdigest+=("$sha")
      done
    } < "$pins"
  fi

  if [ "$manifest_ok" -eq 1 ]; then
    local -a xrole=() xroot=() xpath=()
    while IFS=$'\t' read -r root path; do
      [ -n "$root" ] || continue
      xrole+=(pinned); xroot+=("$root"); xpath+=("$path")
    done < <(pinned_files)
    while IFS=$'\t' read -r root path; do
      [ -n "$root" ] || continue
      xrole+=(generated); xroot+=("$root"); xpath+=("$path")
    done < <(generated_files)
    while IFS=$'\t' read -r root path; do
      [ -n "$root" ] || continue
      xrole+=(fixture); xroot+=("$root"); xpath+=("$path")
    done < <(fixture_files)

    if [ "$rows" -ne "${#xrole[@]}" ]; then
      manifest_ok=0
      manifest_detail="expected ${#xrole[@]} data rows, found $rows"
    else
      for i in "${!xrole[@]}"; do
        if [ "${mrole[$i]}" != "${xrole[$i]}" ] ||
           [ "${mroot[$i]}" != "${xroot[$i]}" ] ||
           [ "${mpath[$i]}" != "${xpath[$i]}" ]; then
          manifest_ok=0
          manifest_detail="row $((i + 1)) is ${mrole[$i]}/${mroot[$i]}/${mpath[$i]}, expected ${xrole[$i]}/${xroot[$i]}/${xpath[$i]}"
          break
        fi
      done
    fi
    if [ "$manifest_ok" -eq 1 ]; then
      for i in "${!mdigest[@]}"; do
        [[ "${mdigest[$i]}" =~ ^[0-9a-f]{64}$ ]] || {
          manifest_ok=0
          manifest_detail="digest at row $((i + 1)) is not 64 lowercase hex"
          break
        }
      done
    fi
  fi
  if [ "$manifest_ok" -eq 1 ]; then
    pass_c "manifest structure"
  else
    fail_c "manifest structure: $manifest_detail"
  fi

  # --- pinned digests --------------------------------------------------
  local any_pinned=0 r p want dir flag h
  for i in "${!mrole[@]}"; do
    [ "${mrole[$i]}" = pinned ] || continue
    any_pinned=1
    r=${mroot[$i]}
    p=${mpath[$i]}
    want=${mdigest[$i]}
    if ! flag=$(root_flag "$r"); then
      fail_c "pinned $r $p: unknown root"
      continue
    fi
    dir=$(root_dir "$r")
    if [ -z "$dir" ]; then
      skip_c "pinned $r $p (no $flag)"
      continue
    fi
    if [ ! -f "$dir/$p" ]; then
      fail_c "pinned $r $p: missing under $dir"
      continue
    fi
    if ! h=$(digest_of "$dir/$p"); then
      fail_c "pinned $r $p: cannot hash"
      continue
    fi
    if [ "$h" = "$want" ]; then
      pass_c "pinned $r $p"
    else
      fail_c "pinned $r $p: sha256 mismatch (expected $want, found $h)"
    fi
  done
  if [ "$any_pinned" -eq 0 ] && [ "$manifest_ok" -eq 1 ]; then
    fail_c "pinned digests: no pinned rows in the manifest"
  fi

  # --- generated digests ----------------------------------------------
  local any_gen=0
  for i in "${!mrole[@]}"; do
    [ "${mrole[$i]}" = generated ] || continue
    any_gen=1
    r=${mroot[$i]}
    p=${mpath[$i]}
    want=${mdigest[$i]}
    if ! flag=$(root_flag "$r"); then
      fail_c "generated $p: unknown root $r"
      continue
    fi
    dir=$(root_dir "$r")
    if [ -z "$dir" ]; then
      skip_c "generated $p (no $flag)"
      continue
    fi
    if [ ! -f "$dir/$p" ]; then
      fail_c "generated $p: missing under $dir"
      continue
    fi
    if ! h=$(digest_of "$dir/$p"); then
      fail_c "generated $p: cannot hash"
      continue
    fi
    if [ "$h" = "$want" ]; then
      pass_c "generated $p"
    else
      fail_c "generated $p: sha256 mismatch (expected $want, found $h)"
    fi
  done
  if [ "$any_gen" -eq 0 ] && [ "$manifest_ok" -eq 1 ]; then
    fail_c "generated digests: no generated rows in the manifest"
  fi

  # --- fixture digests -------------------------------------------------
  local any_fix=0
  for i in "${!mrole[@]}"; do
    [ "${mrole[$i]}" = fixture ] || continue
    any_fix=1
    r=${mroot[$i]}
    p=${mpath[$i]}
    want=${mdigest[$i]}
    if ! flag=$(root_flag "$r"); then
      fail_c "fixture $p: unknown root $r"
      continue
    fi
    dir=$(root_dir "$r")
    if [ -z "$dir" ]; then
      fail_c "fixture $p: no directory for root $r"
      continue
    fi
    if [ ! -f "$dir/$p" ]; then
      fail_c "fixture $p: missing under $dir"
      continue
    fi
    if ! h=$(digest_of "$dir/$p"); then
      fail_c "fixture $p: cannot hash"
      continue
    fi
    if [ "$h" = "$want" ]; then
      pass_c "fixture $p"
    else
      fail_c "fixture $p: sha256 mismatch (expected $want, found $h)"
    fi
  done
  if [ "$any_fix" -eq 0 ] && [ "$manifest_ok" -eq 1 ]; then
    fail_c "fixture digests: no fixture rows in the manifest"
  fi

  # --- projection regeneration ----------------------------------------
  local name missing pf found
  for name in "${PROJECTIONS[@]}"; do
    missing=
    found=0
    for i in "${!t_proj[@]}"; do
      [ "${t_proj[$i]}" = "$name" ] || continue
      found=1
      r=${t_root[$i]}
      if [ -z "$(root_dir "$r")" ]; then
        missing=$r
        break
      fi
    done
    if [ "$found" -eq 0 ]; then
      fail_c "projection $name: no span table rows"
      continue
    fi
    if [ -n "$missing" ]; then
      skip_c "projection $name (no $(root_flag "$missing"))"
      continue
    fi
    emit_projection "$name" > "$tmpd/projection" ||
      die_setup "cannot regenerate projection $name"
    pf=$(projection_file "$name")
    if [ ! -f "$ROOT/$pf" ]; then
      fail_c "projection $name: $pf is absent"
    elif cmp -s "$tmpd/projection" "$ROOT/$pf"; then
      pass_c "projection $name"
    else
      fail_c "projection $name: $pf differs"
    fi
  done

  # --- regenerated map and manifest -----------------------------------
  emit_map > "$tmpd/map" || die_setup "cannot regenerate the map"
  if [ ! -f "$map" ]; then
    fail_c "map regenerates byte-identically: c/pillow/source-map.tsv is absent"
  elif cmp -s "$tmpd/map" "$map"; then
    pass_c "map regenerates byte-identically"
  else
    fail_c "map regenerates byte-identically: c/pillow/source-map.tsv differs"
  fi

  if [ -z "$P12" ] || [ -z "$P13" ] || [ -z "$LJ" ] || [ -z "$LJB" ]; then
    if [ -z "$P12" ]; then missing=--pillow-12
    elif [ -z "$P13" ]; then missing=--pillow-13
    elif [ -z "$LJ" ]; then missing=--libjpeg
    else missing=--libjpeg-build
    fi
    skip_c "manifest regenerates byte-identically (no $missing)"
  else
    emit_manifest > "$tmpd/manifest" || die_setup "cannot regenerate the manifest"
    if [ ! -f "$pins" ]; then
      fail_c "manifest regenerates byte-identically: c/pillow/pins.tsv is absent"
    elif cmp -s "$tmpd/manifest" "$pins"; then
      pass_c "manifest regenerates byte-identically"
    else
      fail_c "manifest regenerates byte-identically: c/pillow/pins.tsv differs"
    fi
  fi

  # --- the checked-in map ---------------------------------------------
  local -a mo=() mp=() mr=() mf=() ms=() me_=() ml=()
  local map_present=1 map_header_bad=0
  if [ ! -f "$map" ]; then
    map_present=0
  else
    {
      IFS= read -r header || header=
      if [ "$header" != "$(printf 'projection\tout_line\troot\tfile\tspan_start\tspan_end\tsource_line')" ]; then
        map_header_bad=1
      fi
      local x1 x2 x3 x4 x5 x6 x7
      while IFS=$'\t' read -r x1 x2 x3 x4 x5 x6 x7 || [ -n "$x1" ]; do
        [ -n "$x1$x2$x3$x4$x5$x6$x7" ] || continue
        mp+=("$x1"); mo+=("$x2"); mr+=("$x3"); mf+=("$x4")
        ms+=("$x5"); me_+=("$x6"); ml+=("$x7")
      done
    } < "$map"
  fi
  local n=${#mp[@]}

  # invariant 1: fixed projection order, dense per-projection out_line
  local inv1_ok=1 inv1_detail=
  if [ "$map_present" -ne 1 ]; then
    inv1_ok=0
    inv1_detail="c/pillow/source-map.tsv is absent"
  elif [ "$map_header_bad" -eq 1 ]; then
    inv1_ok=0
    inv1_detail="unexpected header row"
  elif [ "$n" -ne "$expected_rows" ]; then
    inv1_ok=0
    inv1_detail="expected $expected_rows data rows, found $n"
  else
    for i in "${!mp[@]}"; do
      if [ "${mp[$i]}" != "${e_proj[$i]}" ]; then
        inv1_ok=0
        inv1_detail="row $((i + 1)) is projection ${mp[$i]}, expected ${e_proj[$i]}"
        break
      fi
      if ! [[ "${mo[$i]}" =~ ^[0-9]+$ ]] || [ "${mo[$i]}" -ne "${e_out[$i]}" ]; then
        inv1_ok=0
        inv1_detail="out_line ${mo[$i]} at row $((i + 1)) of ${mp[$i]}, expected ${e_out[$i]}"
        break
      fi
    done
  fi
  if [ "$inv1_ok" -eq 1 ]; then
    pass_c "map invariant 1: $expected_rows rows in projection order with dense out_line"
  else
    fail_c "map invariant 1: $inv1_detail"
  fi

  # invariant 2: one contiguous block per span in table order
  local inv2_ok=1 inv2_detail= idx=0 first_out delta
  if [ "$map_present" -ne 1 ]; then
    inv2_ok=0
    inv2_detail="c/pillow/source-map.tsv is absent"
  else
    for i in "${!t_start[@]}"; do
      ln=$((t_end[i] - t_start[i] + 1))
      if [ "$idx" -ge "$n" ]; then
        inv2_ok=0
        inv2_detail="map ends inside span ${t_proj[$i]} ${t_root[$i]}:${t_file[$i]}:${t_start[$i]}-${t_end[$i]}"
        break
      fi
      first_out=${mo[$idx]}
      if ! [[ "$first_out" =~ ^[0-9]+$ ]]; then
        inv2_ok=0
        inv2_detail="non-numeric out_line at row $((idx + 1))"
        break
      fi
      for ((k = 0; k < ln; k++)); do
        local j=$((idx + k))
        if [ "$j" -ge "$n" ]; then
          inv2_ok=0
          inv2_detail="map ends inside span ${t_proj[$i]} ${t_root[$i]}:${t_file[$i]}:${t_start[$i]}-${t_end[$i]}"
          break
        fi
        if [ "${mr[$j]}" != "${t_root[$i]}" ] ||
           [ "${mf[$j]}" != "${t_file[$i]}" ] ||
           [ "${ms[$j]}" != "${t_start[$i]}" ] ||
           [ "${me_[$j]}" != "${t_end[$i]}" ]; then
          inv2_ok=0
          inv2_detail="block at out_line ${mo[$j]} is ${mr[$j]}:${mf[$j]}:${ms[$j]}-${me_[$j]}, expected ${t_root[$i]}:${t_file[$i]}:${t_start[$i]}-${t_end[$i]}"
          break
        fi
        if ! [[ "${mo[$j]}" =~ ^[0-9]+$ ]] || ! [[ "${ml[$j]}" =~ ^[0-9]+$ ]]; then
          inv2_ok=0
          inv2_detail="non-numeric out_line or source_line at row $((j + 1))"
          break
        fi
        delta=$(( ${mo[$j]} - first_out ))
        if [ "${ml[$j]}" -ne $((t_start[i] + delta)) ]; then
          inv2_ok=0
          inv2_detail="source_line ${ml[$j]} at out_line ${mo[$j]} is not ${t_start[$i]}+$delta"
          break
        fi
      done
      [ "$inv2_ok" -eq 1 ] || break
      idx=$((idx + ln))
    done
    if [ "$inv2_ok" -eq 1 ] && [ "$idx" -ne "$n" ]; then
      inv2_ok=0
      inv2_detail="map has $((n - idx)) rows beyond the last span"
    fi
  fi
  if [ "$inv2_ok" -eq 1 ]; then
    pass_c "map invariant 2: one contiguous block per span in table order"
  else
    fail_c "map invariant 2: $inv2_detail"
  fi

  # invariant 3: every projection line equals its source line
  local src_missing=
  for r in pillow123 pillow130 libjpeg; do
    if [ -z "$(root_dir "$r")" ]; then
      src_missing=$r
      break
    fi
  done
  if [ -n "$src_missing" ]; then
    skip_c "map invariant 3 (no $(root_flag "$src_missing"))"
  else
    local inv3_ok=1 inv3_detail=
    local cur_proj= cur_pf= plines_n=0 src=
    local -a plines=()
    for i in "${!mp[@]}"; do
      if [ "${mp[$i]}" != "$cur_proj" ]; then
        cur_proj=${mp[$i]}
        cur_pf=$(projection_file "$cur_proj")
        if [ -z "$cur_pf" ]; then
          inv3_ok=0
          inv3_detail="unknown projection ${mp[$i]}"
          break
        fi
        if [ ! -f "$ROOT/$cur_pf" ]; then
          inv3_ok=0
          inv3_detail="$cur_pf is absent"
          break
        fi
        mapfile -t plines < "$ROOT/$cur_pf"
        plines_n=${#plines[@]}
      fi
      if ! [[ "${mo[$i]}" =~ ^[0-9]+$ ]] || ! [[ "${ml[$i]}" =~ ^[0-9]+$ ]]; then
        inv3_ok=0
        inv3_detail="non-numeric out_line or source_line at row $((i + 1))"
        break
      fi
      if [ "${mo[$i]}" -lt 1 ] || [ "${mo[$i]}" -gt "$plines_n" ]; then
        inv3_ok=0
        inv3_detail="out_line ${mo[$i]} of ${cur_proj} exceeds $plines_n lines"
        break
      fi
      dir=$(root_dir "${mr[$i]}")
      if [ ! -f "$dir/${mf[$i]}" ]; then
        inv3_ok=0
        inv3_detail="${mr[$i]}/${mf[$i]} is absent"
        break
      fi
      src=$(sed -n "${ml[$i]}p" "$dir/${mf[$i]}")
      if [ "$src" != "${plines[$((mo[$i] - 1))]}" ]; then
        inv3_ok=0
        inv3_detail="${cur_proj} out_line ${mo[$i]} (${mr[$i]} ${mf[$i]}:${ml[$i]}) differs from projection line ${mo[$i]}"
        break
      fi
    done
    if [ "$inv3_ok" -eq 1 ]; then
      pass_c "map invariant 3: every projection line equals its source line"
    else
      fail_c "map invariant 3: $inv3_detail"
    fi
  fi

  # invariant 4: every (root, file) is a pinned row, and every projection
  # file exists with exactly its record count
  local inv4_ok=1 inv4_detail=
  local -A pin_set=() map_pairs=() map_counts=()
  for i in "${!mrole[@]}"; do
    [ "${mrole[$i]}" = pinned ] || continue
    pin_set["${mroot[$i]}/${mpath[$i]}"]=1
  done
  for i in "${!mp[@]}"; do
    map_pairs["${mr[$i]}/${mf[$i]}"]=1
    map_counts["${mp[$i]}"]=$(( ${map_counts["${mp[$i]}"]:-0} + 1 ))
  done
  local key
  for key in "${!map_pairs[@]}"; do
    if [ -z "${pin_set[$key]+set}" ]; then
      inv4_ok=0
      inv4_detail="map uses $key, which has no pinned row of that root"
      break
    fi
  done
  if [ "$inv4_ok" -eq 1 ]; then
    local want_n nlines
    for name in "${PROJECTIONS[@]}"; do
      pf=$(projection_file "$name")
      if [ ! -f "$ROOT/$pf" ]; then
        inv4_ok=0
        inv4_detail="$pf is absent"
        break
      fi
      want_n=0
      for i in "${!t_proj[@]}"; do
        [ "${t_proj[$i]}" = "$name" ] || continue
        want_n=$((want_n + t_end[i] - t_start[i] + 1))
      done
      nlines=$(file_lines "$ROOT/$pf")
      if [ "$nlines" -ne "$want_n" ]; then
        inv4_ok=0
        inv4_detail="$pf has $nlines lines, expected $want_n"
        break
      fi
    done
  fi
  if [ "$inv4_ok" -eq 1 ]; then
    pass_c "map invariant 4: every file is pinned and every projection has its record count"
  else
    fail_c "map invariant 4: $inv4_detail"
  fi

  # --- independent re-derivation from the checked-in map --------------
  if [ -n "$src_missing" ]; then
    skip_c "projection re-derived from the checked-in map (no $(root_flag "$src_missing"))"
  else
    local red_ok=1 red_detail= row_found
    for name in "${PROJECTIONS[@]}"; do
      : > "$tmpd/rederived"
      row_found=0
      for i in "${!mp[@]}"; do
        [ "${mp[$i]}" = "$name" ] || continue
        row_found=1
        if ! [[ "${ml[$i]}" =~ ^[0-9]+$ ]]; then
          red_ok=0
          red_detail="$name has a non-numeric source line"
          break 2
        fi
        dir=$(root_dir "${mr[$i]}")
        if [ -z "$dir" ]; then
          red_ok=0
          red_detail="$name uses root ${mr[$i]} with no directory"
          break 2
        fi
        sed -n "${ml[$i]}p" "$dir/${mf[$i]}" >> "$tmpd/rederived"
      done
      if [ "$row_found" -eq 0 ]; then
        red_ok=0
        red_detail="$name has no map rows"
        break
      fi
      pf=$(projection_file "$name")
      if [ ! -f "$ROOT/$pf" ]; then
        red_ok=0
        red_detail="$pf is absent"
        break
      fi
      if ! cmp -s "$tmpd/rederived" "$ROOT/$pf"; then
        red_ok=0
        red_detail="$name differs from $pf"
        break
      fi
    done
    if [ "$red_ok" -eq 1 ]; then
      pass_c "projection re-derived from the checked-in map"
    else
      fail_c "projection re-derived from the checked-in map: $red_detail"
    fi
  fi

  # --- witness generator ----------------------------------------------
  # The generator must reproduce the committed witness exactly. Three emits
  # are compared byte for byte: two under the harness's own locale and zone,
  # and one under a different locale and a zone far from UTC, so a dependence
  # on either would show as a difference rather than as a coincidence.
  local gen_src=$ROOT/c/pillow/make_sof3_witness.c
  local gen_bin=$tmpd/make_sof3_witness
  local witness=$ROOT/c/pillow/witness/sof3_1200x1100.jpg
  local baseline=$ROOT/c/pillow/witness/baseline_dct_1200x1100.jpg
  local gen_err=
  command -v "$CC" >/dev/null 2>&1 || die_setup "C compiler not found: $CC"
  if [ ! -f "$gen_src" ]; then
    gen_err="c/pillow/make_sof3_witness.c is absent"
  elif ! "$CC" -std=c11 -Wall -Wextra -Werror -o "$gen_bin" "$gen_src" \
      2>"$tmpd/witness.build.err"; then
    gen_err="compile failed: $(head -n 1 -- "$tmpd/witness.build.err")"
  fi

  if [ -n "$gen_err" ]; then
    fail_c "witness generator: $gen_err"
  else
    local emit_a=$tmpd/witness-1.jpg emit_b=$tmpd/witness-2.jpg
    local emit_c=$tmpd/witness-3.jpg
    local w_err= w_h=
    if ! "$gen_bin" --emit "$emit_a"; then
      w_err="the first emit failed"
    elif ! "$gen_bin" --emit "$emit_b"; then
      w_err="the second emit failed"
    elif ! LC_ALL=C.UTF-8 TZ=Pacific/Kiritimati "$gen_bin" --emit "$emit_c"; then
      w_err="the emit under LC_ALL=C.UTF-8 TZ=Pacific/Kiritimati failed"
    elif ! cmp -s "$emit_a" "$emit_b"; then
      w_err="the first and second emits differ"
    elif ! cmp -s "$emit_a" "$emit_c"; then
      w_err="the emit under LC_ALL=C.UTF-8 TZ=Pacific/Kiritimati differs"
    elif ! w_h=$(digest_of "$emit_a"); then
      w_err="cannot hash the emitted bytes"
    elif [ "$w_h" != "$WITNESS_SHA256" ]; then
      w_err="sha256 mismatch (expected $WITNESS_SHA256, found $w_h)"
    elif [ ! -f "$witness" ]; then
      w_err="c/pillow/witness/sof3_1200x1100.jpg is absent"
    elif ! cmp -s "$emit_a" "$witness"; then
      w_err="emitted bytes differ from c/pillow/witness/sof3_1200x1100.jpg"
    fi
    if [ -n "$w_err" ]; then
      fail_c "witness generator: $w_err"
    else
      pass_c "witness generator"
    fi
  fi

  # --- fixture markers -------------------------------------------------
  # The witness must classify as lossless SOF3 with predictor 1, and the
  # baseline control as DCT SOF0 with Ss=0 and Se=63.
  local -a marker_name=(witness baseline)
  local -a marker_path=("$witness" "$baseline")
  local -a marker_want=(
    "SOF3 P=8 1200x1100 components=1 Ss=1 Se=0"
    "SOF0 P=8 1200x1100 components=1 Ss=0 Se=63"
  )
  local mi= m_got=
  for mi in 0 1; do
    if [ -n "$gen_err" ]; then
      fail_c "fixture ${marker_name[$mi]} markers: $gen_err"
      continue
    fi
    if [ ! -f "${marker_path[$mi]}" ]; then
      fail_c "fixture ${marker_name[$mi]} markers: ${marker_path[$mi]#"$ROOT"/} is absent"
      continue
    fi
    if ! m_got=$("$gen_bin" --describe "${marker_path[$mi]}" \
        2>"$tmpd/markers.$mi.err"); then
      fail_c "fixture ${marker_name[$mi]} markers: --describe failed: $(head -n 1 -- "$tmpd/markers.$mi.err")"
      continue
    fi
    if [ "$m_got" = "${marker_want[$mi]}" ]; then
      pass_c "fixture ${marker_name[$mi]} markers"
    else
      fail_c "fixture ${marker_name[$mi]} markers: expected '${marker_want[$mi]}', found '$m_got'"
    fi
  done

  # --- layout probe ----------------------------------------------------
  # Both views compile the tracked probe against the pinned headers. The
  # consumer view reads the library as a user of jpeglib.h; the internal view
  # adds -DJPEG_INTERNAL_OPTIONS, under which jmorecfg.h defines
  # D_LOSSLESS_SUPPORTED, and its rows must equal the consumer view's.
  local pyinc= layout_reason=
  local -a pyflags=()
  if [ -n "$PYINC" ]; then
    pyinc=$PYINC
    pyflags=(-I"$PYINC")
  elif command -v python3-config >/dev/null 2>&1; then
    pyinc=$(python3-config --includes 2>/dev/null) || pyinc=
    if [ -n "$pyinc" ]; then
      read -r -a pyflags <<<"$pyinc"
    fi
  fi

  if [ -z "$P13" ]; then
    layout_reason="(no --pillow-13)"
  elif [ -z "$LJ" ]; then
    layout_reason="(no --libjpeg)"
  elif [ -z "$LJB" ]; then
    layout_reason="(no --libjpeg-build)"
  elif [ -z "$pyinc" ]; then
    layout_reason="(no --python-include or python3-config --includes)"
  fi

  if [ -n "$layout_reason" ]; then
    skip_c "layout probe $layout_reason"
    skip_c "layout probe (internal view) $layout_reason"
  else
    command -v "$CC" >/dev/null 2>&1 ||
      die_setup "C compiler not found: $CC"
    local probe=$ROOT/c/pillow/layout_probe.c
    if [ ! -f "$probe" ]; then
      fail_c "layout probe: c/pillow/layout_probe.c is absent"
      fail_c "layout probe (internal view): c/pillow/layout_probe.c is absent"
    else
      layout_expected > "$tmpd/layout.expected"

      local build_rc=0 probe_rc=0 consumer_ok=0
      "$CC" -std=c11 -Wall -Wextra -Werror -Wno-ignored-qualifiers \
        -I "$ROOT/c/pillow" -I "$P13/src/libImaging" -I "$LJ/src" \
        -I "$LJB" "${pyflags[@]}" -o "$tmpd/layout_probe" "$probe" \
        2>"$tmpd/layout.consumer.err"
      build_rc=$?
      if [ "$build_rc" -ne 0 ]; then
        fail_c "layout probe: compile failed: $(head -n 1 -- "$tmpd/layout.consumer.err")"
      else
        "$tmpd/layout_probe" >"$tmpd/layout.consumer" \
          2>"$tmpd/layout.consumer.run.err"
        probe_rc=$?
        if [ "$probe_rc" -ne 0 ]; then
          fail_c "layout probe: probe exited $probe_rc"
        elif ! cmp -s "$tmpd/layout.expected" "$tmpd/layout.consumer"; then
          fail_c "layout probe: $(layout_first_diff "$tmpd/layout.expected" "$tmpd/layout.consumer")"
        else
          consumer_ok=1
          pass_c "layout probe"
        fi
      fi

      "$CC" -std=c11 -Wall -Wextra -Werror -Wno-ignored-qualifiers \
        -DJPEG_INTERNAL_OPTIONS \
        -I "$ROOT/c/pillow" -I "$P13/src/libImaging" -I "$LJ/src" \
        -I "$LJB" "${pyflags[@]}" -o "$tmpd/layout_probe_internal" "$probe" \
        2>"$tmpd/layout.internal.err"
      build_rc=$?
      if [ "$build_rc" -ne 0 ]; then
        fail_c "layout probe (internal view): compile failed: $(head -n 1 -- "$tmpd/layout.internal.err")"
      else
        "$tmpd/layout_probe_internal" >"$tmpd/layout.internal" \
          2>"$tmpd/layout.internal.run.err"
        probe_rc=$?
        if [ "$probe_rc" -ne 0 ]; then
          fail_c "layout probe (internal view): probe exited $probe_rc"
        elif [ "$consumer_ok" -eq 1 ]; then
          if cmp -s "$tmpd/layout.consumer" "$tmpd/layout.internal"; then
            pass_c "layout probe (internal view)"
          else
            fail_c "layout probe (internal view): rows differ from the consumer view: $(layout_first_diff "$tmpd/layout.consumer" "$tmpd/layout.internal")"
          fi
        elif cmp -s "$tmpd/layout.expected" "$tmpd/layout.internal"; then
          pass_c "layout probe (internal view)"
        else
          fail_c "layout probe (internal view): $(layout_first_diff "$tmpd/layout.expected" "$tmpd/layout.internal")"
        fi
      fi
    fi
  fi

  # --- layout probe (12.3.0) -------------------------------------------
  # The 12.3.0 codec state is Pillow's own struct and has no libjpeg view, so
  # one probe compiles the pinned 12.3.0 Imaging.h and its 16 printed rows
  # must equal the recorded table.
  local p12_reason=
  if [ -z "$P12" ]; then
    p12_reason="(no --pillow-12)"
  elif [ -z "$pyinc" ]; then
    p12_reason="(no --python-include or python3-config --includes)"
  fi

  if [ -n "$p12_reason" ]; then
    skip_c "layout probe (12.3.0) $p12_reason"
  else
    command -v "$CC" >/dev/null 2>&1 ||
      die_setup "C compiler not found: $CC"
    local probe12=$ROOT/c/pillow/layout_probe_12.c
    if [ ! -f "$probe12" ]; then
      fail_c "layout probe (12.3.0): c/pillow/layout_probe_12.c is absent"
    else
      layout_expected_12 > "$tmpd/layout12.expected"
      build_rc=0 probe_rc=0
      "$CC" -std=c11 -Wall -Wextra -Werror -Wno-ignored-qualifiers \
        -I "$ROOT/c/pillow" -I "$P12/src/libImaging" "${pyflags[@]}" \
        -o "$tmpd/layout_probe_12" "$probe12" \
        2>"$tmpd/layout12.err"
      build_rc=$?
      if [ "$build_rc" -ne 0 ]; then
        fail_c "layout probe (12.3.0): compile failed: $(head -n 1 -- "$tmpd/layout12.err")"
      else
        "$tmpd/layout_probe_12" >"$tmpd/layout12.out" \
          2>"$tmpd/layout12.run.err"
        probe_rc=$?
        if [ "$probe_rc" -ne 0 ]; then
          fail_c "layout probe (12.3.0): probe exited $probe_rc"
        elif ! cmp -s "$tmpd/layout12.expected" "$tmpd/layout12.out"; then
          fail_c "layout probe (12.3.0): $(layout_first_diff "$tmpd/layout12.expected" "$tmpd/layout12.out")"
        else
          pass_c "layout probe (12.3.0)"
        fi
      fi
    fi
  fi

  printf '%d passed, %d failed, %d skipped\n' "$pass_n" "$fail_n" "$skip_n"
  [ "$fail_n" -eq 0 ]
}

check_spans

case "$MODE" in
  --print-projection)
    emit_projection "$PROJ_NAME"
    ;;
  --print-map)
    emit_map
    ;;
  --manifest)
    emit_manifest
    ;;
  --check)
    run_check
    exit $?
    ;;
esac
