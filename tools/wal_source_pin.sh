#!/usr/bin/env bash
#
# Generate and verify the pinned SQLite source projection.
#
# The ordered span table below is the authority for slicing. The projection
# and its line map are always regenerated from it; the checked-in map is
# never the input to slicing.
#
# Exit status: 0 when every executed check passed, 1 when a check failed,
# 2 for a usage or setup error.

export LC_ALL=C
export TZ=UTC

PROG=wal_source_pin.sh

usage() {
  cat <<'EOF'
usage: wal_source_pin.sh --help
       wal_source_pin.sh --source DIR [--build DIR] [--root DIR] --check
       wal_source_pin.sh --source DIR --build DIR --manifest
       wal_source_pin.sh --source DIR --print-projection
       wal_source_pin.sh --source DIR --print-map

  --source DIR         pinned SQLite source tree (contains VERSION and src/)
  --build DIR          configured build directory with the generated headers
  --root DIR           repository root (default: parent of this script's dir)
  --manifest           write c/sqlite/pins.tsv to stdout
  --print-projection   write c/sqlite/wal_pin.c to stdout
  --print-map          write c/sqlite/source-map.tsv to stdout
  --check              verify digests, regeneration and the map invariants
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

# The ordered span table. file, span_start, span_end (tab separated).
span_table() {
  cat <<'EOF'
src/wal.h	1	15
src/wal.h	56	56
src/sqliteInt.h	249	249
src/sqliteInt.h	666	668
src/sqliteInt.h	111	115
src/sqlite.h.in	275	275
src/sqlite.h.in	304	305
src/sqlite.h.in	747	747
src/sqlite.h.in	1522	1522
src/sqliteInt.h	852	852
src/sqliteInt.h	859	859
src/sqliteInt.h	866	866
src/sqliteInt.h	873	873
src/sqliteInt.h	885	890
src/sqliteInt.h	1024	1024
src/sqliteInt.h	1043	1044
src/wal.c	303	303
src/wal.c	321	333
src/wal.c	477	477
src/wal.c	511	554
src/wal.c	874	877
src/wal.c	879	944
src/util.c	1763	1784
src/wal.c	1027	1085
EOF
}

# Pinned closure, sorted by path under LC_ALL=C.
pinned_files() {
  cat <<'EOF'
VERSION
src/btree.h
src/hash.h
src/msvc.h
src/mutex.h
src/os.h
src/os_setup.h
src/pager.h
src/parse.y
src/pcache.h
src/sqlite.h.in
src/sqliteInt.h
src/sqliteLimit.h
src/util.c
src/vdbe.h
src/vxworks.h
src/wal.c
src/wal.h
EOF
}

# Generated closure, sorted by path under LC_ALL=C.
generated_files() {
  cat <<'EOF'
opcodes.h
parse.h
sqlite3.h
sqlite_cfg.h
EOF
}

resolve_root() {
  local d
  d=$(dirname -- "$0")
  (CDPATH= cd -- "$d/.." && pwd -P)
}

MODE=
SOURCE=
BUILD=
ROOT_OPT=

while [ $# -gt 0 ]; do
  case "$1" in
    --help)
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
    --root)
      [ $# -ge 2 ] || die_usage "missing value for --root"
      ROOT_OPT=$2
      shift 2
      ;;
    --check|--manifest|--print-projection|--print-map)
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
[ -n "$SOURCE" ] || die_usage "--source DIR is required"
[ -d "$SOURCE" ] || die_setup "source directory not found: $SOURCE"
[ -f "$SOURCE/VERSION" ] || die_setup "source directory has no VERSION: $SOURCE"
[ -d "$SOURCE/src" ] || die_setup "source directory has no src/: $SOURCE"

if [ -n "$ROOT_OPT" ]; then
  ROOT=$ROOT_OPT
else
  ROOT=$(resolve_root) || die_setup "cannot resolve repository root"
fi
[ -d "$ROOT" ] || die_setup "repository root not found: $ROOT"

[ -z "$BUILD" ] || [ -d "$BUILD" ] || die_setup "build directory not found: $BUILD"

if [ "$MODE" = --manifest ] && [ -z "$BUILD" ]; then
  die_usage "--manifest requires --build DIR"
fi

declare -A FILE_LINES=()

# Every span must fit inside its file. This is a setup property of the
# pinned source tree, not a pin assertion.
check_spans() {
  local file start end n
  while IFS=$'\t' read -r file start end; do
    [ -n "$file" ] || continue
    [ -f "$SOURCE/$file" ] || die_setup "missing source file: $SOURCE/$file"
    if [ -z "${FILE_LINES[$file]+set}" ]; then
      n=$(awk 'END { print NR }' "$SOURCE/$file") || die_setup "cannot read $SOURCE/$file"
      FILE_LINES[$file]=$n
    fi
    if [ "$end" -gt "${FILE_LINES[$file]}" ]; then
      die_setup "span $file:$start-$end exceeds $file (${FILE_LINES[$file]} lines)"
    fi
  done < <(span_table)
}

require_pinned_sources() {
  local f
  while IFS= read -r f; do
    [ -n "$f" ] || continue
    [ -f "$SOURCE/$f" ] || die_setup "missing pinned source file: $SOURCE/$f"
  done < <(pinned_files)
}

require_generated_sources() {
  local f
  while IFS= read -r f; do
    [ -n "$f" ] || continue
    [ -f "$BUILD/$f" ] || die_setup "missing generated file: $BUILD/$f"
  done < <(generated_files)
}

# Records are LF-terminated; awk terminates the last record of a file that
# lacks a trailing LF, which is exactly the byte rule the projection needs.
emit_projection() {
  local file start end
  while IFS=$'\t' read -r file start end; do
    [ -n "$file" ] || continue
    awk -v s="$start" -v e="$end" 'NR >= s && NR <= e' "$SOURCE/$file"
  done < <(span_table)
}

emit_map() {
  local file start end out line
  out=1
  printf 'out_line\tfile\tspan_start\tspan_end\tsource_line\n'
  while IFS=$'\t' read -r file start end; do
    [ -n "$file" ] || continue
    line=$start
    while [ "$line" -le "$end" ]; do
      printf '%s\t%s\t%s\t%s\t%s\n' "$out" "$file" "$start" "$end" "$line"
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
  local f h
  printf 'role\troot\tpath\tsha256\n'
  while IFS= read -r f; do
    [ -n "$f" ] || continue
    h=$(digest_of "$SOURCE/$f") || die_setup "cannot hash $SOURCE/$f"
    printf 'pinned\tsource\t%s\t%s\n' "$f" "$h"
  done < <(pinned_files)
  while IFS= read -r f; do
    [ -n "$f" ] || continue
    h=$(digest_of "$BUILD/$f") || die_setup "cannot hash $BUILD/$f"
    printf 'generated\tbuild\t%s\t%s\n' "$f" "$h"
  done < <(generated_files)
}

run_check() {
  local tmpd
  tmpd=$(mktemp -d) || die_setup "cannot create a temporary directory"
  trap 'rm -rf -- "$tmpd"' EXIT

  local pass_n=0 fail_n=0 skip_n=0
  pass_c() { pass_n=$((pass_n + 1)); printf 'PASS %s\n' "$1"; }
  fail_c() { fail_n=$((fail_n + 1)); printf 'FAIL %s\n' "$1" >&2; }
  skip_c() { skip_n=$((skip_n + 1)); printf '%s\n' "$1"; }

  local pins="$ROOT/c/sqlite/pins.tsv"
  local proj="$ROOT/c/sqlite/wal_pin.c"
  local map="$ROOT/c/sqlite/source-map.tsv"

  # Span table in arrays, for the structural mapping invariant.
  local -a sf=() ss=() se=()
  local a b c
  while IFS=$'\t' read -r a b c; do
    [ -n "$a" ] || continue
    sf+=("$a")
    ss+=("$b")
    se+=("$c")
  done < <(span_table)

  # --- manifest -------------------------------------------------------
  local -a pin_paths=() pin_digests=() gen_paths=() gen_digests=()
  local header
  if [ ! -f "$pins" ]; then
    fail_c "manifest: c/sqlite/pins.tsv is absent"
  else
    {
      IFS= read -r header
      if [ "$header" = "$(printf 'role\troot\tpath\tsha256')" ]; then
        pass_c "manifest header"
      else
        fail_c "manifest header: expected role/root/path/sha256"
      fi
      local role root path sha
      local rows=0 stage=0 prev_p= prev_g=
      local bad_role=0 bad_sort=0 bad_sha=0 dup=0 blank=0
      while IFS=$'\t' read -r role root path sha || [ -n "$role" ]; do
        if [ -z "$role$root$path$sha" ]; then
          blank=1
          continue
        fi
        rows=$((rows + 1))
        case "$role" in
          pinned)
            [ "$root" = source ] || bad_role=1
            [ "$stage" -eq 0 ] || bad_sort=1
            if [ -n "$prev_p" ]; then
              if [ "$path" = "$prev_p" ]; then
                dup=1
              elif [[ "$path" < "$prev_p" ]]; then
                bad_sort=1
              fi
            fi
            prev_p=$path
            pin_paths+=("$path")
            pin_digests+=("$sha")
            ;;
          generated)
            stage=1
            [ "$root" = build ] || bad_role=1
            if [ -n "$prev_g" ]; then
              if [ "$path" = "$prev_g" ]; then
                dup=1
              elif [[ "$path" < "$prev_g" ]]; then
                bad_sort=1
              fi
            fi
            prev_g=$path
            gen_paths+=("$path")
            gen_digests+=("$sha")
            ;;
          *)
            bad_role=1
            ;;
        esac
        [[ "$sha" =~ ^[0-9a-f]{64}$ ]] || bad_sha=1
      done
    } < "$pins"

    if [ "$rows" -ne 22 ]; then
      fail_c "manifest structure: expected 22 data rows, found $rows"
    elif [ "$blank" -eq 1 ] || [ "$dup" -eq 1 ] || [ "$bad_role" -eq 1 ] ||
         [ "$bad_sort" -eq 1 ] || [ "$bad_sha" -eq 1 ]; then
      fail_c "manifest structure: role/root, sort order, duplicate or digest format is invalid"
    else
      pass_c "manifest structure"
    fi
  fi

  # --- pinned digests --------------------------------------------------
  local i p d h
  if [ "${#pin_paths[@]}" -eq 0 ]; then
    skip_c "SKIP pinned digests (no manifest)"
  else
    for i in "${!pin_paths[@]}"; do
      p=${pin_paths[$i]}
      d=${pin_digests[$i]}
      if [ ! -f "$SOURCE/$p" ]; then
        fail_c "pinned $p: missing under source"
        continue
      fi
      if ! h=$(digest_of "$SOURCE/$p"); then
        fail_c "pinned $p: cannot hash"
        continue
      fi
      if [ "$h" = "$d" ]; then
        pass_c "pinned $p"
      else
        fail_c "pinned $p: sha256 mismatch (expected $d, found $h)"
      fi
    done
  fi

  # --- generated digests ----------------------------------------------
  if [ "${#gen_paths[@]}" -eq 0 ]; then
    skip_c "SKIP generated digests (no manifest)"
  else
    for i in "${!gen_paths[@]}"; do
      p=${gen_paths[$i]}
      d=${gen_digests[$i]}
      if [ -z "$BUILD" ]; then
        skip_c "SKIP generated $p (no --build)"
        continue
      fi
      if [ ! -f "$BUILD/$p" ]; then
        fail_c "generated $p: missing under build"
        continue
      fi
      if ! h=$(digest_of "$BUILD/$p"); then
        fail_c "generated $p: cannot hash"
        continue
      fi
      if [ "$h" = "$d" ]; then
        pass_c "generated $p"
      else
        fail_c "generated $p: sha256 mismatch (expected $d, found $h)"
      fi
    done
  fi

  # --- regenerated projection and map ---------------------------------
  emit_projection > "$tmpd/projection" || die_setup "cannot regenerate the projection"
  emit_map > "$tmpd/map" || die_setup "cannot regenerate the map"

  if [ ! -f "$proj" ]; then
    fail_c "projection: c/sqlite/wal_pin.c is absent"
  elif cmp -s "$tmpd/projection" "$proj"; then
    pass_c "projection regenerates byte-identically"
  else
    fail_c "projection regenerates byte-identically: c/sqlite/wal_pin.c differs"
  fi

  if [ ! -f "$map" ]; then
    fail_c "map: c/sqlite/source-map.tsv is absent"
  elif cmp -s "$tmpd/map" "$map"; then
    pass_c "map regenerates byte-identically"
  else
    fail_c "map regenerates byte-identically: c/sqlite/source-map.tsv differs"
  fi

  # --- mapping invariants on the checked-in map -----------------------
  local -a m_o=() m_f=() m_s=() m_e=() m_l=()
  local map_rows=0 map_header_ok=1
  if [ -f "$map" ]; then
    {
      IFS= read -r header
      if [ "$header" != "$(printf 'out_line\tfile\tspan_start\tspan_end\tsource_line')" ]; then
        fail_c "map header: unexpected header row"
        map_header_ok=0
      fi
      while IFS=$'\t' read -r a b c d e || [ -n "$a" ]; do
        [ -n "$a$b$c$d$e" ] || continue
        m_o+=("$a")
        m_f+=("$b")
        m_s+=("$c")
        m_e+=("$d")
        m_l+=("$e")
        map_rows=$((map_rows + 1))
      done
    } < "$map"
    if [ "$map_header_ok" -eq 1 ]; then
      pass_c "map header"
    fi
  fi

  local n=${#m_o[@]}
  local inv1_ok=1
  if [ ! -f "$map" ]; then
    inv1_ok=0
  elif [ "$n" -ne 253 ]; then
    inv1_ok=0
  else
    for ((i = 0; i < n; i++)); do
      [[ "${m_o[$i]}" =~ ^[0-9]+$ ]] || { inv1_ok=0; break; }
      [ "${m_o[$i]}" -eq $((i + 1)) ] || { inv1_ok=0; break; }
    done
  fi
  if [ "$inv1_ok" -eq 1 ]; then
    pass_c "map invariant 1: out_line 1..253 dense and ascending"
  else
    fail_c "map invariant 1: expected 253 dense ascending out_line rows, found $n"
  fi

  local inv2_ok=1 inv2_detail=
  if [ "$inv1_ok" -ne 1 ]; then
    inv2_ok=0
    inv2_detail="rows are not a dense sequence"
  else
    local bi=0 idx=0 j want
    while [ "$idx" -lt "$n" ]; do
      if [ "$bi" -ge "${#sf[@]}" ]; then
        inv2_ok=0
        inv2_detail="more blocks than spans"
        break
      fi
      if [ "${m_f[$idx]}" != "${sf[$bi]}" ] ||
         [ "${m_s[$idx]}" != "${ss[$bi]}" ] ||
         [ "${m_e[$idx]}" != "${se[$bi]}" ]; then
        inv2_ok=0
        inv2_detail="block at out_line $((idx + 1)) is ${m_f[$idx]}:${m_s[$idx]}-${m_e[$idx]}, expected ${sf[$bi]}:${ss[$bi]}-${se[$bi]}"
        break
      fi
      want=$((se[bi] - ss[bi] + 1))
      j=$idx
      while [ "$j" -lt "$n" ] &&
            [ "${m_f[$j]}" = "${sf[$bi]}" ] &&
            [ "${m_s[$j]}" = "${ss[$bi]}" ] &&
            [ "${m_e[$j]}" = "${se[$bi]}" ]; do
        [[ "${m_l[$j]}" =~ ^[0-9]+$ ]] || { inv2_ok=0; break; }
        if [ "${m_l[$j]}" -ne $((ss[bi] + j - idx)) ]; then
          inv2_ok=0
          inv2_detail="source_line ${m_l[$j]} at out_line $((j + 1)) is not ${ss[$bi]}+$((j - idx))"
          break
        fi
        j=$((j + 1))
      done
      [ "$inv2_ok" -eq 1 ] || break
      if [ $((j - idx)) -ne "$want" ]; then
        inv2_ok=0
        inv2_detail="block ${sf[$bi]}:${ss[$bi]}-${se[$bi]} has $((j - idx)) rows, expected $want"
        break
      fi
      idx=$j
      bi=$((bi + 1))
    done
    if [ "$inv2_ok" -eq 1 ] && [ "$bi" -ne "${#sf[@]}" ]; then
      inv2_ok=0
      inv2_detail="fewer blocks than spans"
    fi
  fi
  if [ "$inv2_ok" -eq 1 ]; then
    pass_c "map invariant 2: one contiguous block per span in table order"
  else
    fail_c "map invariant 2: $inv2_detail"
  fi

  local inv4_ok=1 inv4_detail=
  local -A map_files=()
  for ((i = 0; i < n; i++)); do
    map_files[${m_f[$i]}]=1
  done
  local f g found pfound
  for f in "${!map_files[@]}"; do
    found=0
    for g in "${sf[@]}"; do
      if [ "$f" = "$g" ]; then
        found=1
        break
      fi
    done
    if [ "$found" -eq 0 ]; then
      inv4_ok=0
      inv4_detail="$f is not a projected translation unit"
      break
    fi
    pfound=0
    for g in "${pin_paths[@]}"; do
      if [ "$f" = "$g" ]; then
        pfound=1
        break
      fi
    done
    if [ "$pfound" -eq 0 ]; then
      inv4_ok=0
      inv4_detail="$f has no pinned row"
      break
    fi
  done
  if [ "$n" -eq 0 ]; then
    inv4_ok=0
    inv4_detail="no map rows"
  fi
  if [ "$inv4_ok" -eq 1 ]; then
    pass_c "map invariant 4: every file is a pinned translation unit"
  else
    fail_c "map invariant 4: $inv4_detail"
  fi

  local inv3_ok=1 inv3_detail=
  if [ ! -f "$proj" ] || [ "$inv1_ok" -ne 1 ]; then
    inv3_ok=0
    inv3_detail="projection or map rows unavailable"
  else
    local -a proj_lines=()
    mapfile -t proj_lines < "$proj"
    if [ "${#proj_lines[@]}" -ne "$n" ]; then
      inv3_ok=0
      inv3_detail="projection has ${#proj_lines[@]} lines, map has $n rows"
    else
      local o sl src
      for ((i = 0; i < n; i++)); do
        o=${m_o[$i]}
        sl=${m_l[$i]}
        [[ "$o" =~ ^[0-9]+$ && "$sl" =~ ^[0-9]+$ ]] || { inv3_ok=0; inv3_detail="non-numeric row"; break; }
        if [ -z "${FILE_LINES[${m_f[$i]}]+set}" ]; then
          FILE_LINES[${m_f[$i]}]=$(awk 'END { print NR }' "$SOURCE/${m_f[$i]}")
        fi
        if [ "$sl" -gt "${FILE_LINES[${m_f[$i]}]}" ]; then
          inv3_ok=0
          inv3_detail="${m_f[$i]}:$sl exceeds the file"
          break
        fi
        src=$(sed -n "${sl}p" "$SOURCE/${m_f[$i]}")
        if [ "$src" != "${proj_lines[$((o - 1))]}" ]; then
          inv3_ok=0
          inv3_detail="out_line $o (${m_f[$i]}:$sl) differs from projection line $o"
          break
        fi
      done
    fi
  fi
  if [ "$inv3_ok" -eq 1 ]; then
    pass_c "map invariant 3: every projection line equals its source line"
  else
    fail_c "map invariant 3: $inv3_detail"
  fi

  # --- independent re-derivation from the checked-in map ---------------
  if [ -f "$proj" ] && [ "$inv1_ok" -eq 1 ] && [ "$map_header_ok" -eq 1 ]; then
    : > "$tmpd/rederived"
    for ((i = 0; i < n; i++)); do
      sed -n "${m_l[$i]}p" "$SOURCE/${m_f[$i]}" >> "$tmpd/rederived"
    done
    if cmp -s "$tmpd/rederived" "$proj"; then
      pass_c "projection re-derived from the checked-in map"
    else
      fail_c "projection re-derived from the checked-in map: differs from c/sqlite/wal_pin.c"
    fi
  else
    skip_c "SKIP projection re-derivation (map or projection unavailable)"
  fi

  printf '%d passed, %d failed, %d skipped\n' "$pass_n" "$fail_n" "$skip_n"
  [ "$fail_n" -eq 0 ]
}

check_spans

case "$MODE" in
  --print-projection)
    emit_projection
    ;;
  --print-map)
    emit_map
    ;;
  --manifest)
    require_pinned_sources
    require_generated_sources
    emit_manifest
    ;;
  --check)
    require_pinned_sources
    run_check
    exit $?
    ;;
esac
