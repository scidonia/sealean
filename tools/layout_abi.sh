#!/usr/bin/env bash
# usage: bash tools/layout_abi.sh --layout FILE [--cc CC] [--record FILE] [--help]
#
# Compile a standalone C11 probe for a supplied ABI layout table and compare
# the compiler's sizeof, _Alignof and offsetof results against the table.
#
# A layout table holds `struct NAME SIZE ALIGN` and
# `field STRUCT FIELD OFFSET TYPE` lines, with blank lines and `#` comment
# lines ignored. TYPE is one of u8, u32, u64, int, long, void, ptr:T,
# array:T:n, or struct:NAME:SIZE:ALIGN.
#
# The probe is generated in a temporary directory and removed on exit; no
# repository file is written except an optional --record path selected by the
# caller. Every invocation with a valid table and located compiler records the
# layout path, compiler, target and fixed compile flags before its result rows.
#
# Exit status: 0 when every row matches, 1 on a row mismatch or a compile
# failure, and 2 for a usage, setup, or layout-table error.

set -euo pipefail

export LC_ALL=C
export TZ=UTC

PROG=layout_abi.sh
FLAGS=(-std=c11 -O2 -Wall -Wextra -Werror)
FLAGS_LINE='-std=c11 -O2 -Wall -Wextra -Werror'

usage() {
  cat <<'EOF'
usage: bash tools/layout_abi.sh --layout FILE [--cc CC] [--record FILE] [--help]

  --layout FILE   layout table to check
  --cc CC         C compiler (default: $CC, else cc)
  --record FILE   write the run's stdout lines to FILE
  --help, -h      print this usage

Layout table lines:
  struct NAME SIZE ALIGN
  field STRUCT FIELD OFFSET TYPE

TYPE is one of:
  u8, u32, u64, int, long, void, ptr:T, array:T:n,
  struct:NAME:SIZE:ALIGN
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

LAYOUT=
CC=${CC:-cc}
RECORD=

while [ "$#" -gt 0 ]; do
  case "$1" in
    --layout)
      [ "$#" -ge 2 ] || die_usage "missing value for --layout"
      LAYOUT=$2
      shift 2
      ;;
    --cc)
      [ "$#" -ge 2 ] || die_usage "missing value for --cc"
      CC=$2
      shift 2
      ;;
    --record)
      [ "$#" -ge 2 ] || die_usage "missing value for --record"
      RECORD=$2
      shift 2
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

[ -n "$LAYOUT" ] || die_usage "--layout FILE is required"
[ -f "$LAYOUT" ] || die_setup "layout file not found: $LAYOUT"
[ -r "$LAYOUT" ] || die_setup "layout file not readable: $LAYOUT"
command -v "$CC" >/dev/null 2>&1 || die_setup "compiler not found: $CC"

norm_uint() {
  local s=$1
  while [ "${s#0}" != "$s" ] && [ "$s" != "0" ]; do
    s=${s#0}
  done
  printf '%s' "$s"
}

declare -A struct_index=()
struct_name=()
struct_size=()
struct_align=()
struct_line=()

field_struct=()
field_name=()
field_offset=()
field_type=()
field_base=()
field_ops=()
field_ref_name=()
field_ref_size=()
field_ref_align=()
field_ref_complete=()
field_line=()
declare -A field_seen=()

LINE=0
TYPE=

TPARTS=()
T_base=
T_ops=()
T_struct_name=
T_struct_size=
T_struct_align=
T_needs_complete=0
T_bare=0
T_void=0
T_idx=0

parse_type() {
  local idx=$1
  if [ "$idx" -ge "${#TPARTS[@]}" ]; then
    die_setup "line $LINE: invalid type token $TYPE: missing type component"
  fi
  local tok=${TPARTS[$idx]}
  case "$tok" in
    u8)
      T_base=uint8_t
      T_struct_name=
      T_struct_size=
      T_struct_align=
      T_needs_complete=0
      T_bare=0
      T_void=0
      T_idx=$((idx + 1))
      ;;
    u32)
      T_base=uint32_t
      T_struct_name=
      T_struct_size=
      T_struct_align=
      T_needs_complete=0
      T_bare=0
      T_void=0
      T_idx=$((idx + 1))
      ;;
    u64)
      T_base=uint64_t
      T_struct_name=
      T_struct_size=
      T_struct_align=
      T_needs_complete=0
      T_bare=0
      T_void=0
      T_idx=$((idx + 1))
      ;;
    int)
      T_base=int
      T_struct_name=
      T_struct_size=
      T_struct_align=
      T_needs_complete=0
      T_bare=0
      T_void=0
      T_idx=$((idx + 1))
      ;;
    long)
      T_base=long
      T_struct_name=
      T_struct_size=
      T_struct_align=
      T_needs_complete=0
      T_bare=0
      T_void=0
      T_idx=$((idx + 1))
      ;;
    void)
      T_base=void
      T_struct_name=
      T_struct_size=
      T_struct_align=
      T_needs_complete=0
      T_bare=1
      T_void=1
      T_idx=$((idx + 1))
      ;;
    ptr)
      parse_type $((idx + 1))
      if [ "$T_void" -eq 1 ]; then
        T_void=0
        T_bare=0
        T_needs_complete=0
      elif [ -n "$T_struct_name" ]; then
        if [ "$T_bare" -eq 1 ]; then
          T_needs_complete=0
        fi
        T_bare=0
      else
        T_bare=0
      fi
      T_ops+=("P")
      ;;
    array)
      parse_type $((idx + 1))
      local j=$T_idx
      if [ "$j" -ge "${#TPARTS[@]}" ]; then
        die_setup "line $LINE: invalid type token $TYPE: array needs a length"
      fi
      local count_str=${TPARTS[$j]}
      if ! [[ "$count_str" =~ ^[0-9]+$ ]] || [[ "$count_str" =~ ^0+$ ]]; then
        die_setup "line $LINE: invalid type token $TYPE: array length must be a positive decimal integer: $count_str"
      fi
      if [ "$T_void" -eq 1 ]; then
        die_setup "line $LINE: invalid type token $TYPE: void is not allowed as an array element"
      fi
      T_bare=0
      T_ops+=("A:$(norm_uint "$count_str")")
      T_idx=$((j + 1))
      ;;
    struct)
      if [ $((idx + 3)) -ge "${#TPARTS[@]}" ]; then
        die_setup "line $LINE: invalid type token $TYPE: struct needs NAME:SIZE:ALIGN"
      fi
      local sname=${TPARTS[$((idx + 1))]}
      local ssize=${TPARTS[$((idx + 2))]}
      local salign=${TPARTS[$((idx + 3))]}
      [[ "$sname" =~ ^[A-Za-z_][A-Za-z0-9_]*$ ]] ||
        die_setup "line $LINE: invalid type token $TYPE: invalid struct name: $sname"
      [[ "$ssize" =~ ^[0-9]+$ ]] ||
        die_setup "line $LINE: invalid type token $TYPE: invalid struct size: $ssize"
      [[ "$salign" =~ ^[0-9]+$ ]] ||
        die_setup "line $LINE: invalid type token $TYPE: invalid struct alignment: $salign"
      T_base="struct $sname"
      T_struct_name=$sname
      T_struct_size=$(norm_uint "$ssize")
      T_struct_align=$(norm_uint "$salign")
      T_needs_complete=1
      T_bare=1
      T_void=0
      T_idx=$((idx + 4))
      ;;
    *)
      die_setup "line $LINE: invalid type token $TYPE: unknown component: $tok"
      ;;
  esac
}

lineno=0
while IFS= read -r line || [ -n "$line" ]; do
  lineno=$((lineno + 1))
  LINE=$lineno
  toks=()
  read -r -a toks <<< "$line" || true
  [ "${#toks[@]}" -gt 0 ] || continue
  case "${toks[0]}" in
    \#*) continue ;;
  esac
  case "${toks[0]}" in
    struct)
      [ "${#toks[@]}" -eq 4 ] ||
        die_setup "line $lineno: struct directive expects: struct NAME SIZE ALIGN"
      name=${toks[1]}
      size=${toks[2]}
      align=${toks[3]}
      [[ "$name" =~ ^[A-Za-z_][A-Za-z0-9_]*$ ]] ||
        die_setup "line $lineno: invalid struct name: $name"
      [[ "$size" =~ ^[0-9]+$ ]] ||
        die_setup "line $lineno: invalid struct size: $size"
      [[ "$align" =~ ^[0-9]+$ ]] ||
        die_setup "line $lineno: invalid struct alignment: $align"
      if [ -n "${struct_index[$name]+x}" ]; then
        die_setup "line $lineno: duplicate struct: $name"
      fi
      idx=${#struct_name[@]}
      struct_index[$name]=$idx
      struct_name+=("$name")
      struct_size+=("$(norm_uint "$size")")
      struct_align+=("$(norm_uint "$align")")
      struct_line+=("$lineno")
      ;;
    field)
      [ "${#toks[@]}" -eq 5 ] ||
        die_setup "line $lineno: field directive expects: field STRUCT FIELD OFFSET TYPE"
      sname=${toks[1]}
      fname=${toks[2]}
      offset=${toks[3]}
      TYPE=${toks[4]}
      [[ "$sname" =~ ^[A-Za-z_][A-Za-z0-9_]*$ ]] ||
        die_setup "line $lineno: invalid struct name: $sname"
      [[ "$fname" =~ ^[A-Za-z_][A-Za-z0-9_]*$ ]] ||
        die_setup "line $lineno: invalid field name: $fname"
      [[ "$offset" =~ ^[0-9]+$ ]] ||
        die_setup "line $lineno: invalid field offset: $offset"
      if [ -z "${struct_index[$sname]+x}" ]; then
        die_setup "line $lineno: field references undeclared struct: $sname"
      fi
      if [ -n "${field_seen[$sname/$fname]+x}" ]; then
        die_setup "line $lineno: duplicate field $fname in struct $sname"
      fi
      field_seen[$sname/$fname]=1

      TPARTS=()
      rest=$TYPE
      while :; do
        if [[ "$rest" == *:* ]]; then
          TPARTS+=("${rest%%:*}")
          rest=${rest#*:}
        else
          TPARTS+=("$rest")
          break
        fi
      done

      T_base=
      T_ops=()
      T_struct_name=
      T_struct_size=
      T_struct_align=
      T_needs_complete=0
      T_bare=0
      T_void=0
      T_idx=0
      parse_type 0
      if [ "$T_idx" -ne "${#TPARTS[@]}" ]; then
        die_setup "line $lineno: invalid type token $TYPE: trailing components"
      fi
      if [ "$T_void" -eq 1 ]; then
        die_setup "line $lineno: invalid type token $TYPE: void is not a field type"
      fi

      field_struct+=("$sname")
      field_name+=("$fname")
      field_offset+=("$(norm_uint "$offset")")
      field_type+=("$TYPE")
      field_base+=("$T_base")
      field_ops+=("${T_ops[*]}")
      field_ref_name+=("$T_struct_name")
      field_ref_size+=("$T_struct_size")
      field_ref_align+=("$T_struct_align")
      field_ref_complete+=("$T_needs_complete")
      field_line+=("$lineno")
      ;;
    *)
      die_setup "line $lineno: unknown directive: ${toks[0]}"
      ;;
  esac
done < "$LAYOUT"

if [ "${#struct_name[@]}" -eq 0 ]; then
  die_setup "layout table has no struct declarations: $LAYOUT"
fi

for ((i = 0; i < ${#struct_name[@]}; i++)); do
  field_count=0
  for ((j = 0; j < ${#field_struct[@]}; j++)); do
    if [ "${field_struct[$j]}" = "${struct_name[$i]}" ]; then
      field_count=$((field_count + 1))
    fi
  done
  if [ "$field_count" -eq 0 ]; then
    die_setup "line ${struct_line[$i]}: struct ${struct_name[$i]} has no fields"
  fi
done

for ((j = 0; j < ${#field_struct[@]}; j++)); do
  ref=${field_ref_name[$j]}
  [ -n "$ref" ] || continue
  if [ -z "${struct_index[$ref]+x}" ]; then
    die_setup "line ${field_line[$j]}: field type references undeclared struct: $ref"
  fi
  ridx=${struct_index[$ref]}
  if [ "${field_ref_size[$j]}" != "${struct_size[$ridx]}" ] ||
    [ "${field_ref_align[$j]}" != "${struct_align[$ridx]}" ]; then
    die_setup "line ${field_line[$j]}: field type struct $ref size/alignment (${field_ref_size[$j]}/${field_ref_align[$j]}) does not match its declaration (${struct_size[$ridx]}/${struct_align[$ridx]})"
  fi
  if [ "${field_ref_complete[$j]}" -eq 1 ]; then
    cidx=${struct_index[${field_struct[$j]}]}
    if [ "${struct_line[$ridx]}" -ge "${struct_line[$cidx]}" ]; then
      die_setup "line ${field_line[$j]}: by-value struct $ref must be declared before ${field_struct[$j]}"
    fi
  fi
done

if [ -n "$RECORD" ]; then
  if ! : > "$RECORD" 2>/dev/null; then
    die_setup "cannot write record file: $RECORD"
  fi
fi

tmp=$(mktemp -d) || die_setup "cannot create temporary directory"
trap 'rm -rf "$tmp"' EXIT

probe_src=$tmp/probe.c
probe_exe=$tmp/probe

render_decl() {
  local idx=$1
  local n=${#OPS[@]}
  if [ "$idx" -ge "$n" ]; then
    printf '@'
    return
  fi
  local op=${OPS[$idx]}
  local rest
  rest=$(render_decl $((idx + 1)))
  case "$op" in
    P)
      printf '*%s' "$rest"
      ;;
    A:*)
      local cnt=${op#A:}
      if [ $((idx + 1)) -lt "$n" ] && [ "${OPS[$((idx + 1))]}" = "P" ]; then
        printf '(%s)[%s]' "$rest" "$cnt"
      else
        printf '%s[%s]' "$rest" "$cnt"
      fi
      ;;
  esac
}

{
  printf '#include <stddef.h>\n'
  printf '#include <stdint.h>\n'
  printf '#include <stdio.h>\n\n'
  for ((i = 0; i < ${#struct_name[@]}; i++)); do
    printf 'struct %s;\n' "${struct_name[$i]}"
  done
  printf '\n'
  for ((i = 0; i < ${#struct_name[@]}; i++)); do
    s=${struct_name[$i]}
    printf 'struct %s {\n' "$s"
    for ((j = 0; j < ${#field_struct[@]}; j++)); do
      if [ "${field_struct[$j]}" = "$s" ]; then
        OPS=()
        if [ -n "${field_ops[$j]}" ]; then
          read -r -a OPS <<< "${field_ops[$j]}"
        fi
        decl=$(render_decl 0)
        fname=${field_name[$j]}
        decl=${decl//@/$fname}
        printf '    %s %s;\n' "${field_base[$j]}" "$decl"
      fi
    done
    printf '};\n\n'
  done
  printf 'int main(void) {\n'
  for ((i = 0; i < ${#struct_name[@]}; i++)); do
    s=${struct_name[$i]}
    printf '    printf("%%zu\\n", sizeof(struct %s));\n' "$s"
    printf '    printf("%%zu\\n", (size_t)_Alignof(struct %s));\n' "$s"
    for ((j = 0; j < ${#field_struct[@]}; j++)); do
      if [ "${field_struct[$j]}" = "$s" ]; then
        fname=${field_name[$j]}
        printf '    printf("%%zu\\n", offsetof(struct %s, %s));\n' "$s" "$fname"
      fi
    done
  done
  printf '    return 0;\n}\n'
} > "$probe_src"

compiler_out=$("$CC" --version 2>/dev/null || true)
compiler_line=${compiler_out%%$'\n'*}
[ -n "$compiler_line" ] || compiler_line=unknown
target_out=$("$CC" -dumpmachine 2>/dev/null || true)
target_line=${target_out%%$'\n'*}
[ -n "$target_line" ] || target_line=unknown

out=(
  "layout-abi: layout $LAYOUT"
  "layout-abi: compiler $compiler_line"
  "layout-abi: target $target_line"
  "layout-abi: flags $FLAGS_LINE"
)

emit_stdout() {
  printf '%s\n' "${out[@]}"
  if [ -n "$RECORD" ]; then
    if ! printf '%s\n' "${out[@]}" > "$RECORD"; then
      die_setup "cannot write record file: $RECORD"
    fi
  fi
}

if ! "$CC" "${FLAGS[@]}" "$probe_src" -o "$probe_exe" 1>&2; then
  emit_stdout
  exit 1
fi

if ! "$probe_exe" > "$tmp/probe.out"; then
  printf '%s: generated probe failed\n' "$PROG" >&2
  emit_stdout
  exit 1
fi

actual_lines=()
mapfile -t actual_lines < "$tmp/probe.out"

pos=0
passed=0
failed=0
for ((i = 0; i < ${#struct_name[@]}; i++)); do
  s=${struct_name[$i]}

  actual=${actual_lines[$pos]:-}
  pos=$((pos + 1))
  expected=${struct_size[$i]}
  if [ "$actual" = "$expected" ]; then
    out+=("PASS $s size $expected")
    passed=$((passed + 1))
  else
    out+=("FAIL $s size: expected $expected, got $actual")
    failed=$((failed + 1))
  fi

  actual=${actual_lines[$pos]:-}
  pos=$((pos + 1))
  expected=${struct_align[$i]}
  if [ "$actual" = "$expected" ]; then
    out+=("PASS $s align $expected")
    passed=$((passed + 1))
  else
    out+=("FAIL $s align: expected $expected, got $actual")
    failed=$((failed + 1))
  fi

  for ((j = 0; j < ${#field_struct[@]}; j++)); do
    if [ "${field_struct[$j]}" = "$s" ]; then
      fname=${field_name[$j]}
      actual=${actual_lines[$pos]:-}
      pos=$((pos + 1))
      expected=${field_offset[$j]}
      if [ "$actual" = "$expected" ]; then
        out+=("PASS $s.$fname offset $expected")
        passed=$((passed + 1))
      else
        out+=("FAIL $s.$fname offset: expected $expected, got $actual")
        failed=$((failed + 1))
      fi
    fi
  done
done

out+=("layout-abi: $passed passed, $failed failed")
emit_stdout

if [ "$failed" -eq 0 ]; then
  exit 0
fi
exit 1
