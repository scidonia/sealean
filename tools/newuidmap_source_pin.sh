#!/usr/bin/env bash
#
# Generate and verify the pinned shadow-utils source closure and source map.
#
# The closure and map tables below are the authority. The tracked files
# c/newuidmap/pins.tsv and c/newuidmap/source-map.tsv are always regenerated
# from them and compared byte for byte; neither tracked file is the input to
# regeneration.
#
# Exit status: 0 when every executed check passed, 1 when a check failed,
# 2 for a usage or setup error.

set -u

export LC_ALL=C
export TZ=UTC

PROG=newuidmap_source_pin.sh

usage() {
  cat <<'EOF'
usage: newuidmap_source_pin.sh --help
       newuidmap_source_pin.sh --print-map
       newuidmap_source_pin.sh --manifest --source DIR
       newuidmap_source_pin.sh --check --source DIR

  --source DIR   shadow-utils source tree at the pinned commit
  --manifest     write c/newuidmap/pins.tsv to stdout
  --print-map    write c/newuidmap/source-map.tsv to stdout
  --check        verify digests, regeneration, map invariants and the
                 quoted-include closure
  --help         print this usage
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

# Manifest-order closure: role and path, tab separated. Sorted by (role,
# path) under LC_ALL=C, so the single config row is first, the 55 pinned rows
# follow in path order, and the template row is last.
closure_table() {
  cat <<'EOF'
config	configure.ac
pinned	lib/alloc/calloc.c
pinned	lib/alloc/calloc.h
pinned	lib/alloc/malloc.c
pinned	lib/alloc/malloc.h
pinned	lib/alloc/reallocf.c
pinned	lib/alloc/reallocf.h
pinned	lib/atoi/a2i.c
pinned	lib/atoi/a2i.h
pinned	lib/atoi/getnum.h
pinned	lib/atoi/strtoi/strtoi.c
pinned	lib/atoi/strtoi/strtoi.h
pinned	lib/atoi/strtoi/strtou.c
pinned	lib/atoi/strtoi/strtou.h
pinned	lib/atoi/strtoi/strtou_noneg.c
pinned	lib/atoi/strtoi/strtou_noneg.h
pinned	lib/attr.h
pinned	lib/cast.h
pinned	lib/commonio.c
pinned	lib/commonio.h
pinned	lib/defines.h
pinned	lib/exit_if_null.h
pinned	lib/fs/mkstemp/fmkomstemp.h
pinned	lib/fs/mkstemp/mkomstemp.h
pinned	lib/fs/open/open.h
pinned	lib/getdef.h
pinned	lib/idmapping.c
pinned	lib/idmapping.h
pinned	lib/io/fprintf.h
pinned	lib/io/syslog.h
pinned	lib/macro.h
pinned	lib/memory/memdup/memdup.h
pinned	lib/memory/memset/memzero.h
pinned	lib/nscd.h
pinned	lib/nss.c
pinned	lib/prototypes.h
pinned	lib/shadow/gshadow/sgrp.h
pinned	lib/shadow/passwd/getpw.h
pinned	lib/shadowlog.h
pinned	lib/sizeof.h
pinned	lib/sssd.h
pinned	lib/string/ctype/isascii.h
pinned	lib/string/sprintf/aprintf.h
pinned	lib/string/sprintf/seprintf.h
pinned	lib/string/sprintf/stprintf.h
pinned	lib/string/strcmp/strcaseprefix.h
pinned	lib/string/strcmp/streq.h
pinned	lib/string/strcmp/strprefix.h
pinned	lib/string/strspn/stpspn.h
pinned	lib/string/strtok/stpsep.h
pinned	lib/string/strtok/strsep2arr.h
pinned	lib/subordinateio.c
pinned	lib/subordinateio.h
pinned	lib/typetraits.h
pinned	libsubid/api.c
pinned	src/newuidmap.c
template	libsubid/subid.h.in
EOF
}

# Source map: consumer, path, start, end, anchor, tab separated. Sorted by
# (consumer, path, numeric start). Spans are locating windows, not construct
# bounds; each anchor occurs literally in its inclusive slice.
map_table() {
  cat <<'EOF'
N2	lib/atoi/a2i.h	19	42	#define a2i
N2	lib/atoi/getnum.h	21	47	get_uid
N2	lib/atoi/strtoi/strtoi.h	21	61	strtoi_
N2	lib/atoi/strtoi/strtou.h	21	61	strtou_
N2	lib/atoi/strtoi/strtou_noneg.h	20	37	strtou_noneg
N2	lib/idmapping.c	56	80	a2i(unsigned long
N2	lib/subordinateio.c	121	128	a2i(unsigned long
N3	lib/alloc/calloc.h	16	28	calloc_T(n, T)
N3	lib/alloc/malloc.h	17	43	xmalloc_T
N3	lib/alloc/reallocf.h	17	46	reallocf_T
N3	lib/exit_if_null.h	1	47	exit_if_null
N3	lib/idmapping.c	49	59	calloc_T(ranges
N3	lib/idmapping.c	192	194	xmalloc_T(bufsize
N3	lib/idmapping.c	226	228	free(buf)
N3	lib/subordinateio.c	45	68	malloc_T(1, struct subordinate_range)
N3	lib/subordinateio.c	946	981	reallocf_T
N4	lib/idmapping.c	1	228	#include "config.h"
N4	lib/subordinateio.c	1	1175	#include "config.h"
N4	src/newuidmap.c	1	151	#include "config.h"
N5	lib/commonio.c	537	665	commonio_open
N5	lib/commonio.c	835	960	commonio_close
N5	lib/commonio.c	1158	1166	commonio_rewind
N5	lib/commonio.c	1173	1197	commonio_next
N5	lib/idmapping.c	112	115	my_capset
N5	lib/idmapping.c	117	228	write_mapping
N5	lib/nss.c	54	171	nss_init
N5	lib/prototypes.h	223	284	struct subid_nss_ops
N5	lib/subordinateio.c	560	606	have_range
N5	lib/subordinateio.c	638	651	have_sub_uids
N5	lib/subordinateio.c	714	721	want_subuid_file
N5	libsubid/api.c	1	115	subid_get_uid_ranges
N5	src/newuidmap.c	31	46	verify_range
N5	src/newuidmap.c	77	151	main
N6	lib/idmapping.c	85	93	ULONG_DIGITS
N6	lib/idmapping.c	197	207	seprintf
N6	lib/idmapping.c	216	222	write_full
N8	lib/commonio.c	537	665	commonio_open
N8	lib/commonio.c	835	960	commonio_close
N8	lib/commonio.c	1158	1166	commonio_rewind
N8	lib/commonio.c	1173	1197	commonio_next
N8	lib/subordinateio.c	162	179	is_same_user
N8	lib/subordinateio.c	189	198	range_exists
N8	lib/subordinateio.c	211	273	find_range
N8	lib/subordinateio.c	560	606	have_range
EOF
}

digest_of() {
  local sum
  sum=$(sha256sum -- "$1") || return 1
  printf '%s\n' "${sum%%[[:space:]]*}"
}

emit_manifest() {
  local role path h
  printf 'role\tpath\tsha256\n'
  while IFS=$'\t' read -r role path; do
    [ -n "$path" ] || continue
    h=$(digest_of "$SOURCE/$path") || return 1
    printf '%s\t%s\t%s\n' "$role" "$path" "$h"
  done < <(closure_table)
}

emit_map() {
  printf 'consumer\tpath\tstart\tend\tanchor\n'
  map_table
}

require_closure_sources() {
  local role path
  while IFS=$'\t' read -r role path; do
    [ -n "$path" ] || continue
    [ -f "$SOURCE/$path" ] || die_setup "missing closure file: $SOURCE/$path"
  done < <(closure_table)
}

resolve_root() {
  local d
  d=$(dirname -- "$0")
  (CDPATH= cd -- "$d/.." && pwd -P)
}

MODE=
TMPD=
SOURCE=
SOURCE_SET=0

while [ $# -gt 0 ]; do
  case "$1" in
    --help)
      usage
      exit 0
      ;;
    --source)
      [ $# -ge 2 ] || die_usage "missing value for --source"
      SOURCE=$2
      SOURCE_SET=1
      shift 2
      ;;
    --check|--manifest|--print-map)
      [ -z "$MODE" ] || die_usage "more than one mode selected"
      MODE=$1
      shift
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

if [ "$MODE" = --print-map ]; then
  [ "$SOURCE_SET" -eq 0 ] || die_usage "--print-map does not accept --source"
  emit_map
  exit 0
fi

[ -n "$SOURCE" ] || die_usage "--source DIR is required"
[ -d "$SOURCE" ] || die_setup "source directory not found: $SOURCE"

ROOT=$(resolve_root) || die_setup "cannot resolve repository root"
[ -d "$ROOT" ] || die_setup "repository root not found: $ROOT"

if [ "$MODE" = --manifest ]; then
  require_closure_sources
  emit_manifest || die_setup "cannot hash a closure file under $SOURCE"
  exit 0
fi

# The six translation units whose quoted includes define the closure.
TU_FILES=(
  src/newuidmap.c
  lib/idmapping.c
  lib/subordinateio.c
  libsubid/api.c
  lib/nss.c
  lib/commonio.c
)

# Pinned source files that no other file includes: they exist only to carry
# external definitions for the headers' inline functions. lib/alloc/calloc.c
# and lib/atoi/a2i.c carry no external definition of their own; they are
# pinned because they are closure members with the same shape.
HELPER_TUS=(
  lib/alloc/calloc.c
  lib/alloc/malloc.c
  lib/alloc/reallocf.c
  lib/atoi/a2i.c
  lib/atoi/strtoi/strtoi.c
  lib/atoi/strtoi/strtou.c
  lib/atoi/strtoi/strtou_noneg.c
)

# Walk the quoted includes from the translation units. Each target resolves
# against the includer's directory, then lib/, libsubid/, src/ and the source
# root; the result is normalized before it is classified. config.h and
# libsubid/subid.h are generated by configure and are the only allowed
# non-source targets. Success leaves the reached set in CLOSURE_DETAIL as a
# decimal count; failure leaves a message there and returns 1.
include_closure() {
  local src_norm
  src_norm=$(readlink -f -- "$SOURCE") || { CLOSURE_DETAIL="cannot resolve source directory"; return 1; }

  local -A role_of=() expected=() seen=() helper=()
  local role path
  while IFS=$'\t' read -r role path; do
    [ -n "$path" ] || continue
    role_of[$path]=$role
  done < <(closure_table)

  local h
  for h in "${HELPER_TUS[@]}"; do
    helper[$h]=1
  done

  local expected_n=0
  for path in "${!role_of[@]}"; do
    if [ "${role_of[$path]}" = pinned ] && [ -z "${helper[$path]+set}" ]; then
      expected[$path]=1
      expected_n=$((expected_n + 1))
    fi
  done
  if [ "$expected_n" -ne 48 ]; then
    CLOSURE_DETAIL="closure authority has $expected_n include-reachable paths, expected 48"
    return 1
  fi

  local -a queue=("${TU_FILES[@]}")
  local i=0 f target cand norm rel resolved
  while [ "$i" -lt "${#queue[@]}" ]; do
    f=${queue[$i]}
    i=$((i + 1))
    seen[$f]=1
    if [ ! -f "$SOURCE/$f" ]; then
      CLOSURE_DETAIL="missing translation unit: $f"
      return 1
    fi
    while IFS= read -r target; do
      [ -n "$target" ] || continue
      resolved=0
      for cand in "$(dirname -- "$f")/$target" "lib/$target" "libsubid/$target" "src/$target" "$target"; do
        norm=$(readlink -f -- "$SOURCE/$cand") || continue
        if [ "$norm" = "$src_norm/config.h" ] || [ "$norm" = "$src_norm/libsubid/subid.h" ]; then
          resolved=1
          break
        fi
        if [ -f "$norm" ]; then
          case "$norm" in
            "$src_norm"/*)
              rel=${norm#"$src_norm"/}
              ;;
            *)
              CLOSURE_DETAIL="include \"$target\" in $f resolves outside the source tree"
              return 1
              ;;
          esac
          if [ -z "${role_of[$rel]+set}" ]; then
            CLOSURE_DETAIL="include \"$target\" in $f resolves to $rel, outside the closure"
            return 1
          fi
          if [ "${role_of[$rel]}" != pinned ]; then
            CLOSURE_DETAIL="include \"$target\" in $f resolves to non-pinned $rel"
            return 1
          fi
          if [ -z "${seen[$rel]+set}" ]; then
            queue+=("$rel")
          fi
          resolved=1
          break
        fi
      done
      if [ "$resolved" -ne 1 ]; then
        CLOSURE_DETAIL="unresolved quoted include \"$target\" in $f"
        return 1
      fi
    done < <(awk '
      /^[[:space:]]*#[[:space:]]*include[[:space:]]*"/ {
        s = $0
        sub(/^[[:space:]]*#[[:space:]]*include[[:space:]]*"/, "", s)
        sub(/".*/, "", s)
        print s
      }' "$SOURCE/$f")
  done

  for path in "${!expected[@]}"; do
    if [ -z "${seen[$path]+set}" ]; then
      CLOSURE_DETAIL="expected path not reached: $path"
      return 1
    fi
  done
  for path in "${!seen[@]}"; do
    if [ -z "${expected[$path]+set}" ]; then
      CLOSURE_DETAIL="reached path outside the expected set: $path"
      return 1
    fi
  done

  CLOSURE_DETAIL=${#seen[@]}
  return 0
}

run_check() {
  local pins="$ROOT/c/newuidmap/pins.tsv"
  local map="$ROOT/c/newuidmap/source-map.tsv"

  local pass_n=0 fail_n=0 skip_n=0
  pass_c() { pass_n=$((pass_n + 1)); printf 'PASS %s\n' "$1"; }
  fail_c() { fail_n=$((fail_n + 1)); printf 'FAIL %s\n' "$1" >&2; }
  skip_c() { skip_n=$((skip_n + 1)); printf 'SKIP %s\n' "$1"; }

  local -a e_role=() e_path=()
  local r p
  while IFS=$'\t' read -r r p; do
    [ -n "$p" ] || continue
    e_role+=("$r")
    e_path+=("$p")
  done < <(closure_table)

  # --- manifest -------------------------------------------------------
  local -a m_role=() m_path=() m_sha=()
  local m_header_ok=0 m_rows=0 m_blank=0 m_fields=0 m_rolebad=0
  local m_dup=0 m_sha_bad=0 m_sort_bad=0
  local m_config=0 m_pinned=0 m_template=0
  local m_config_path= m_template_path=
  local -A m_seen_path=()

  if [ ! -f "$pins" ]; then
    fail_c "manifest header: c/newuidmap/pins.tsv is absent"
    fail_c "manifest structure: c/newuidmap/pins.tsv is absent"
  else
    local header= line= role path sha extra ntab
    local prev_role= prev_path=
    {
      IFS= read -r header || header=
      if [ "$header" = "$(printf 'role\tpath\tsha256')" ]; then
        m_header_ok=1
      else
        fail_c "manifest header: expected role<TAB>path<TAB>sha256"
      fi
      while IFS= read -r line || [ -n "$line" ]; do
        if [ -z "$line" ]; then
          m_blank=1
          continue
        fi
        m_rows=$((m_rows + 1))
        role= path= sha= extra=
        IFS=$'\t' read -r role path sha extra <<< "$line"
        ntab=$(printf '%s' "$line" | tr -cd '\t' | wc -c)
        [ "$ntab" -eq 2 ] || m_fields=1
        [ -z "$extra" ] || m_fields=1
        case "$role" in
          config)
            m_config=$((m_config + 1))
            [ "$path" = configure.ac ] || m_rolebad=1
            m_config_path=$path
            ;;
          pinned)
            m_pinned=$((m_pinned + 1))
            ;;
          template)
            m_template=$((m_template + 1))
            [ "$path" = libsubid/subid.h.in ] || m_rolebad=1
            m_template_path=$path
            ;;
          *)
            m_rolebad=1
            ;;
        esac
        [ -n "$path" ] && [ -n "$role" ] || m_fields=1
        [[ "$sha" =~ ^[0-9a-f]{64}$ ]] || m_sha_bad=1
        if [ -n "${m_seen_path[$path]+set}" ]; then
          m_dup=1
        fi
        m_seen_path[$path]=1
        if [ -n "$prev_role" ]; then
          if [[ "$role" < "$prev_role" ]]; then
            m_sort_bad=1
          elif [ "$role" = "$prev_role" ] && [[ "$path" < "$prev_path" ]]; then
            m_sort_bad=1
          elif [ "$role" = "$prev_role" ] && [ "$path" = "$prev_path" ]; then
            m_dup=1
          fi
        fi
        prev_role=$role
        prev_path=$path
        m_role+=("$role")
        m_path+=("$path")
        m_sha+=("$sha")
      done
    } < "$pins"

    if [ "$m_header_ok" -eq 1 ]; then
      pass_c "manifest header"
    fi

    local struct_ok=1 detail=
    if [ "$m_rows" -ne 57 ]; then
      struct_ok=0; detail="expected 57 data rows, found $m_rows"
    elif [ "$m_blank" -eq 1 ] || [ "$m_fields" -ne 0 ]; then
      struct_ok=0; detail="a row is blank or does not have exactly three fields"
    elif [ "$m_rolebad" -ne 0 ] || [ "$m_config" -ne 1 ] || [ "$m_template" -ne 1 ] || [ "$m_pinned" -ne 55 ]; then
      struct_ok=0; detail="role vocabulary or role counts are invalid"
    elif [ "$m_dup" -ne 0 ]; then
      struct_ok=0; detail="a path is repeated"
    elif [ "$m_sha_bad" -ne 0 ]; then
      struct_ok=0; detail="a digest is not 64 lowercase hex digits"
    elif [ "$m_sort_bad" -ne 0 ]; then
      struct_ok=0; detail="rows are not sorted by (role, path) under LC_ALL=C"
    elif [ "${#m_role[@]}" -ne "${#e_role[@]}" ]; then
      struct_ok=0; detail="row count differs from the closure authority"
    else
      local i
      for i in "${!m_role[@]}"; do
        if [ "${m_role[$i]}" != "${e_role[$i]}" ] || [ "${m_path[$i]}" != "${e_path[$i]}" ]; then
          struct_ok=0
          detail="row $((i + 2)) is ${m_role[$i]} ${m_path[$i]}, expected ${e_role[$i]} ${e_path[$i]}"
          break
        fi
      done
    fi
    if [ "$struct_ok" -eq 1 ]; then
      pass_c "manifest structure"
    else
      fail_c "manifest structure: $detail"
    fi
  fi

  # --- one digest row per manifest row, in manifest order -------------
  local i h
  if [ "${#m_path[@]}" -eq 0 ]; then
    :
  else
    for i in "${!m_path[@]}"; do
      r=${m_role[$i]}
      p=${m_path[$i]}
      h=${m_sha[$i]}
      if [ ! -f "$SOURCE/$p" ]; then
        fail_c "digest $r $p: missing under source"
        continue
      fi
      local got=
      if ! got=$(digest_of "$SOURCE/$p"); then
        fail_c "digest $r $p: cannot hash"
        continue
      fi
      if [ "$got" = "$h" ]; then
        pass_c "digest $r $p"
      else
        fail_c "digest $r $p: sha256 mismatch (expected $h, found $got)"
      fi
    done
  fi

  # --- map -------------------------------------------------------------
  local -a d_consumer=() d_path=() d_start=() d_end=() d_anchor=()
  local map_header_ok=0 map_rows=0 map_blank=0 map_fields=0 map_num_bad=0
  local map_sort_bad=0 map_consumer_bad=0
  local -A consumers=()
  local consumer vocab_seen=0
  for consumer in N2 N3 N4 N5 N6 N8; do
    consumers[$consumer]=0
  done

  if [ ! -f "$map" ]; then
    fail_c "map header: c/newuidmap/source-map.tsv is absent"
    fail_c "map structure: c/newuidmap/source-map.tsv is absent"
  else
    local header= line= a b c d e extra ntab
    local prev_c= prev_p= prev_s=
    {
      IFS= read -r header || header=
      if [ "$header" = "$(printf 'consumer\tpath\tstart\tend\tanchor')" ]; then
        map_header_ok=1
      else
        fail_c "map header: expected consumer<TAB>path<TAB>start<TAB>end<TAB>anchor"
      fi
      while IFS= read -r line || [ -n "$line" ]; do
        if [ -z "$line" ]; then
          map_blank=1
          continue
        fi
        map_rows=$((map_rows + 1))
        a= b= c= d= e= extra=
        IFS=$'\t' read -r a b c d e extra <<< "$line"
        ntab=$(printf '%s' "$line" | tr -cd '\t' | wc -c)
        [ "$ntab" -eq 4 ] || map_fields=1
        [ -z "$extra" ] || map_fields=1
        [ -n "$a" ] && [ -n "$b" ] && [ -n "$c" ] && [ -n "$d" ] && [ -n "$e" ] || map_fields=1
        [[ "$c" =~ ^[0-9]+$ ]] && [[ "$d" =~ ^[0-9]+$ ]] || map_num_bad=1
        if [ -n "${consumers[$a]+set}" ]; then
          consumers[$a]=$((consumers[$a] + 1))
        else
          map_consumer_bad=1
        fi
        if [ -n "$prev_c" ]; then
          if [[ "$a" < "$prev_c" ]]; then
            map_sort_bad=1
          elif [ "$a" = "$prev_c" ] && [[ "$b" < "$prev_p" ]]; then
            map_sort_bad=1
          elif [ "$a" = "$prev_c" ] && [ "$b" = "$prev_p" ] &&
               [[ "$c" =~ ^[0-9]+$ ]] && [[ "$prev_s" =~ ^[0-9]+$ ]] &&
               [ "$c" -lt "$prev_s" ]; then
            map_sort_bad=1
          fi
        fi
        prev_c=$a
        prev_p=$b
        prev_s=$c
        d_consumer+=("$a")
        d_path+=("$b")
        d_start+=("$c")
        d_end+=("$d")
        d_anchor+=("$e")
      done
    } < "$map"

    if [ "$map_header_ok" -eq 1 ]; then
      pass_c "map header"
    fi

    for consumer in "${!consumers[@]}"; do
      [ "${consumers[$consumer]}" -gt 0 ] || vocab_seen=1
    done

    local map_struct_ok=1 map_detail=
    if [ "$map_rows" -ne 44 ]; then
      map_struct_ok=0; map_detail="expected 44 data rows, found $map_rows"
    elif [ "$map_blank" -eq 1 ] || [ "$map_fields" -ne 0 ]; then
      map_struct_ok=0; map_detail="a row is blank or does not have exactly five fields"
    elif [ "$map_num_bad" -ne 0 ]; then
      map_struct_ok=0; map_detail="start or end is not a decimal number"
    elif [ "$map_consumer_bad" -ne 0 ]; then
      map_struct_ok=0; map_detail="a consumer is outside N2/N3/N4/N5/N6/N8"
    elif [ "$vocab_seen" -ne 0 ]; then
      map_struct_ok=0; map_detail="not every consumer appears at least once"
    elif [ "$map_sort_bad" -ne 0 ]; then
      map_struct_ok=0; map_detail="rows are not sorted by (consumer, path, numeric start)"
    fi
    if [ "$map_struct_ok" -eq 1 ]; then
      pass_c "map structure"
    else
      fail_c "map structure: $map_detail"
    fi
  fi

  # --- spans and anchors ----------------------------------------------
  local -A file_lines=()
  local spans_ok=1 spans_detail= anchors_ok=1 anchors_detail=
  local j n
  if [ "${#d_path[@]}" -eq 0 ]; then
    spans_ok=0; spans_detail="no map rows"
    anchors_ok=0; anchors_detail="no map rows"
  else
    for j in "${!d_path[@]}"; do
      p=${d_path[$j]}
      local s=${d_start[$j]} t=${d_end[$j]}
      if ! [[ "$s" =~ ^[0-9]+$ && "$t" =~ ^[0-9]+$ ]]; then
        spans_ok=0; spans_detail="row $((j + 2)) has a non-numeric bound"
        anchors_ok=0; anchors_detail="row $((j + 2)) has a non-numeric bound"
        continue
      fi
      if [ ! -f "$SOURCE/$p" ]; then
        spans_ok=0; spans_detail="$p is missing under source"
        anchors_ok=0; anchors_detail="$p is missing under source"
        continue
      fi
      if [ -z "${file_lines[$p]+set}" ]; then
        n=$(awk 'END { print NR }' "$SOURCE/$p") || n=
        [ -n "$n" ] || { spans_ok=0; spans_detail="cannot read $p"; anchors_ok=0; anchors_detail="cannot read $p"; continue; }
        file_lines[$p]=$n
      fi
      n=${file_lines[$p]}
      if [ "$s" -lt 1 ] || [ "$s" -gt "$t" ] || [ "$t" -gt "$n" ]; then
        spans_ok=0
        spans_detail="$p:$s-$t is outside 1..$n"
      fi
      if ! sed -n "${s},${t}p" "$SOURCE/$p" | grep -Fq -- "${d_anchor[$j]}"; then
        anchors_ok=0
        anchors_detail="anchor \"${d_anchor[$j]}\" is not in $p:$s-$t"
      fi
    done
  fi
  if [ "$spans_ok" -eq 1 ]; then
    pass_c "map spans"
  else
    fail_c "map spans: $spans_detail"
  fi
  if [ "$anchors_ok" -eq 1 ]; then
    pass_c "map anchors"
  else
    fail_c "map anchors: $anchors_detail"
  fi

  # --- regeneration ----------------------------------------------------
  TMPD=$(mktemp -d) || die_setup "cannot create a temporary directory"
  trap 'rm -rf -- "${TMPD:-}"' EXIT

  if emit_map > "$TMPD/source-map.tsv"; then
    if [ ! -f "$map" ]; then
      fail_c "map regenerates byte-identically: c/newuidmap/source-map.tsv is absent"
    elif cmp -s "$TMPD/source-map.tsv" "$map"; then
      pass_c "map regenerates byte-identically"
    else
      fail_c "map regenerates byte-identically: c/newuidmap/source-map.tsv differs"
    fi
  else
    fail_c "map regenerates byte-identically: cannot emit the map"
  fi

  if emit_manifest > "$TMPD/pins.tsv"; then
    if [ ! -f "$pins" ]; then
      fail_c "manifest regenerates byte-identically: c/newuidmap/pins.tsv is absent"
    elif cmp -s "$TMPD/pins.tsv" "$pins"; then
      pass_c "manifest regenerates byte-identically"
    else
      fail_c "manifest regenerates byte-identically: c/newuidmap/pins.tsv differs"
    fi
  else
    fail_c "manifest regenerates byte-identically: a closure file is missing under source"
  fi

  # --- map paths are pinned closure members ---------------------------
  local pinned_ok=1 pinned_detail= found k
  if [ "${#d_path[@]}" -eq 0 ]; then
    pinned_ok=0; pinned_detail="no map rows"
  elif [ "${#m_role[@]}" -eq 0 ]; then
    pinned_ok=0; pinned_detail="no manifest rows"
  else
    for j in "${!d_path[@]}"; do
      p=${d_path[$j]}
      found=0
      for k in "${!m_path[@]}"; do
        if [ "${m_role[$k]}" = pinned ] && [ "${m_path[$k]}" = "$p" ]; then
          found=1
          break
        fi
      done
      if [ "$found" -ne 1 ]; then
        pinned_ok=0
        pinned_detail="map path $p has no pinned manifest row"
        break
      fi
    done
  fi
  if [ "$pinned_ok" -eq 1 ]; then
    pass_c "map paths are pinned closure members"
  else
    fail_c "map paths are pinned closure members: $pinned_detail"
  fi

  # --- quoted-include closure -----------------------------------------
  CLOSURE_DETAIL=
  if include_closure; then
    pass_c "include closure"
  else
    fail_c "include closure: $CLOSURE_DETAIL"
  fi

  skip_c "generated config.h (configure output, not pinned as source)"
  skip_c "generated libsubid/subid.h (generated from libsubid/subid.h.in)"

  printf '%d passed, %d failed, %d skipped\n' "$pass_n" "$fail_n" "$skip_n"
  [ "$fail_n" -eq 0 ]
}

run_check
