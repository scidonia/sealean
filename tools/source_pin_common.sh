#!/usr/bin/env bash
# Shared source-pin helpers: repository-root resolution, sha256 digest,
# source-map validation, and one-line mutation copies.
#
# Source this file; it performs no work on its own, fetches nothing, compiles
# nothing, and never modifies the repository.

# source_pin_root SCRIPT_PATH
# Print the repository root resolved by walking up from SCRIPT_PATH (a file or
# directory) until a directory holding lakefile.toml or .git is found.
source_pin_root() {
  if [ "$#" -ne 1 ] || [ -z "${1:-}" ]; then
    printf '%s\n' "source_pin_root: usage: source_pin_root SCRIPT_PATH" >&2
    return 2
  fi
  local p=$1 dir
  if [ -d "$p" ]; then
    dir=$p
  else
    dir=$(dirname -- "$p") || return 1
  fi
  dir=$(CDPATH= cd -- "$dir" 2>/dev/null && pwd) || {
    printf 'source_pin_root: cannot resolve directory of %s\n' "$p" >&2
    return 1
  }
  while :; do
    if [ -f "$dir/lakefile.toml" ] || [ -e "$dir/.git" ]; then
      printf '%s\n' "$dir"
      return 0
    fi
    [ "$dir" = "/" ] && break
    dir=$(dirname -- "$dir") || return 1
  done
  printf 'source_pin_root: cannot locate repository root from %s\n' "$1" >&2
  return 1
}

# source_pin_sha256 FILE
# Print the sha256 hex digest of FILE.
source_pin_sha256() {
  if [ "$#" -ne 1 ] || [ -z "${1:-}" ]; then
    printf '%s\n' "source_pin_sha256: usage: source_pin_sha256 FILE" >&2
    return 2
  fi
  local f=$1
  if [ ! -f "$f" ]; then
    printf 'source_pin_sha256: file not found: %s\n' "$f" >&2
    return 1
  fi
  local out
  if command -v sha256sum >/dev/null 2>&1; then
    if ! out=$(sha256sum -- "$f"); then
      printf 'source_pin_sha256: hashing failed: %s\n' "$f" >&2
      return 1
    fi
  elif command -v shasum >/dev/null 2>&1; then
    if ! out=$(shasum -a 256 -- "$f"); then
      printf 'source_pin_sha256: hashing failed: %s\n' "$f" >&2
      return 1
    fi
  elif command -v python3 >/dev/null 2>&1; then
    if ! out=$(python3 -c 'import hashlib, sys; print(hashlib.sha256(open(sys.argv[1], "rb").read()).hexdigest())' "$f"); then
      printf 'source_pin_sha256: hashing failed: %s\n' "$f" >&2
      return 1
    fi
  else
    printf '%s\n' "source_pin_sha256: no sha256 tool available" >&2
    return 1
  fi
  local digest=${out%%[[:space:]]*}
  if [ -z "$digest" ]; then
    printf 'source_pin_sha256: empty digest for %s\n' "$f" >&2
    return 1
  fi
  case "$digest" in
    *[!0-9a-fA-F]*)
      printf 'source_pin_sha256: invalid digest for %s\n' "$f" >&2
      return 1
      ;;
  esac
  if [ "${#digest}" -ne 64 ]; then
    printf 'source_pin_sha256: unexpected digest length for %s\n' "$f" >&2
    return 1
  fi
  printf '%s\n' "$digest"
}

# source_pin_check_map PROJECTION MAP
# Validate the five-column source map (out_line, file, span_start, span_end,
# source_line): exact header, dense ascending out_line from 1, one contiguous
# block per span in table order with source_line = span_start + row offset, and
# a projection with exactly one line per map row. Returns nonzero with a
# diagnostic naming the offending row/out_line on any failure.
source_pin_check_map() {
  if [ "$#" -ne 2 ] || [ -z "${1:-}" ] || [ -z "${2:-}" ]; then
    printf '%s\n' "source_pin_check_map: usage: source_pin_check_map PROJECTION MAP" >&2
    return 2
  fi
  local proj=$1 map=$2
  if [ ! -f "$proj" ]; then
    printf 'source_pin_check_map: projection not found: %s\n' "$proj" >&2
    return 1
  fi
  if [ ! -f "$map" ]; then
    printf 'source_pin_check_map: map not found: %s\n' "$map" >&2
    return 1
  fi
  local expected_header=$'out_line\tfile\tspan_start\tspan_end\tsource_line'
  local first=1 row=0 line
  local cur_file="" cur_start=0 cur_end=0 cur_count=0
  local -A seen=()
  while IFS= read -r line || [ -n "$line" ]; do
    if [ "$first" -eq 1 ]; then
      first=0
      if [ "$line" != "$expected_header" ]; then
        printf 'source_pin_check_map: header mismatch in %s (expected out_line<TAB>file<TAB>span_start<TAB>span_end<TAB>source_line)\n' "$map" >&2
        return 1
      fi
      continue
    fi
    row=$((row + 1))
    local no_tabs=${line//$'\t'/}
    local tab_count=$(( ${#line} - ${#no_tabs} ))
    if [ "$tab_count" -ne 4 ]; then
      printf 'source_pin_check_map: row %s (out_line %s): expected 5 tab-separated columns, found %s tabs\n' "$row" "$row" "$tab_count" >&2
      return 1
    fi
    local out file start end src
    IFS=$'\t' read -r out file start end src <<<"$line"
    case "$out" in
      ''|*[!0-9]*)
        printf "source_pin_check_map: row %s: non-numeric out_line '%s'\n" "$row" "$out" >&2
        return 1
        ;;
    esac
    local out_n=$((10#$out))
    if [ "$out_n" -ne "$row" ]; then
      printf 'source_pin_check_map: row %s (out_line %s): expected out_line %s\n' "$row" "$out" "$row" >&2
      return 1
    fi
    if [ -z "$file" ]; then
      printf 'source_pin_check_map: row out_line %s: empty file column\n' "$out" >&2
      return 1
    fi
    local field_name field_val field_n
    for field_name in span_start span_end source_line; do
      case "$field_name" in
        span_start) field_val=$start ;;
        span_end) field_val=$end ;;
        *) field_val=$src ;;
      esac
      case "$field_val" in
        ''|*[!0-9]*)
          printf "source_pin_check_map: row out_line %s: non-numeric %s '%s'\n" "$out" "$field_name" "$field_val" >&2
          return 1
          ;;
      esac
    done
    local start_n=$((10#$start))
    local end_n=$((10#$end))
    local src_n=$((10#$src))
    if [ "$row" -eq 1 ] || [ "$file" != "$cur_file" ] ||
       [ "$start_n" -ne "$cur_start" ] || [ "$end_n" -ne "$cur_end" ]; then
      if [ "$row" -gt 1 ]; then
        local prev_expected=$((cur_end - cur_start + 1))
        if [ "$cur_count" -ne "$prev_expected" ]; then
          printf 'source_pin_check_map: row out_line %s: span %s:%s-%s has %s rows, expected %s\n' \
            "$out" "$cur_file" "$cur_start" "$cur_end" "$cur_count" "$prev_expected" >&2
          return 1
        fi
      fi
      local key="${file}"$'\x1f'"${start_n}"$'\x1f'"${end_n}"
      if [ -n "${seen[$key]+set}" ]; then
        printf 'source_pin_check_map: row out_line %s: span %s:%s-%s appears in more than one block\n' \
          "$out" "$file" "$start_n" "$end_n" >&2
        return 1
      fi
      seen[$key]=1
      if [ "$start_n" -gt "$end_n" ]; then
        printf 'source_pin_check_map: row out_line %s: span_start %s exceeds span_end %s for %s\n' \
          "$out" "$start_n" "$end_n" "$file" >&2
        return 1
      fi
      cur_file=$file
      cur_start=$start_n
      cur_end=$end_n
      cur_count=0
    fi
    cur_count=$((cur_count + 1))
    local expected_src=$((cur_start + cur_count - 1))
    if [ "$src_n" -ne "$expected_src" ]; then
      printf 'source_pin_check_map: row out_line %s: source_line %s does not match span %s:%s-%s (expected %s)\n' \
        "$out" "$src_n" "$cur_file" "$cur_start" "$cur_end" "$expected_src" >&2
      return 1
    fi
  done < "$map"
  if [ "$row" -eq 0 ]; then
    printf 'source_pin_check_map: row out_line 1: map %s has no data rows\n' "$map" >&2
    return 1
  fi
  local final_expected=$((cur_end - cur_start + 1))
  if [ "$cur_count" -ne "$final_expected" ]; then
    printf 'source_pin_check_map: row out_line %s: span %s:%s-%s has %s rows, expected %s\n' \
      "$row" "$cur_file" "$cur_start" "$cur_end" "$cur_count" "$final_expected" >&2
    return 1
  fi
  local proj_lines
  proj_lines=$(awk 'END { print NR }' "$proj") || {
    printf 'source_pin_check_map: cannot count lines of %s\n' "$proj" >&2
    return 1
  }
  if [ "$proj_lines" -ne "$row" ]; then
    printf 'source_pin_check_map: row out_line %s: projection %s has %s lines, map %s has %s rows\n' \
      "$row" "$proj" "$proj_lines" "$map" "$row" >&2
    return 1
  fi
  return 0
}

# source_pin_mutate_once SRC OLD NEW OUT
# Apply an exactly-once single-line textual replacement of OLD with NEW in SRC
# and write the result to OUT, never modifying SRC. Refuses empty or multiline
# fragments, zero occurrences, more than one occurrence, and OUT equal to SRC;
# OUT is written only on success.
source_pin_mutate_once() {
  if [ "$#" -ne 4 ]; then
    printf '%s\n' "source_pin_mutate_once: usage: source_pin_mutate_once SRC OLD NEW OUT" >&2
    return 2
  fi
  local src=$1 old=$2 new=$3 out=$4
  if [ -z "$src" ] || [ -z "$out" ]; then
    printf '%s\n' "source_pin_mutate_once: SRC and OUT must be non-empty paths" >&2
    return 2
  fi
  if [ ! -f "$src" ]; then
    printf 'source_pin_mutate_once: source not found: %s\n' "$src" >&2
    return 1
  fi
  if [ "$out" = "$src" ] || { [ -e "$out" ] && [ "$src" -ef "$out" ]; }; then
    printf 'source_pin_mutate_once: OUT must differ from SRC: %s\n' "$src" >&2
    return 1
  fi
  if [ -z "$old" ] || [ -z "$new" ]; then
    printf '%s\n' "source_pin_mutate_once: empty mutation fragment; both original and replacement must be non-empty single lines" >&2
    return 1
  fi
  case "$old" in
    *$'\n'*|*$'\r'*)
      printf '%s\n' "source_pin_mutate_once: multiline original fragment is not allowed; fragments must be single lines" >&2
      return 1
      ;;
  esac
  case "$new" in
    *$'\n'*|*$'\r'*)
      printf '%s\n' "source_pin_mutate_once: multiline replacement fragment is not allowed; fragments must be single lines" >&2
      return 1
      ;;
  esac
  if [ ! -r "$src" ]; then
    printf 'source_pin_mutate_once: cannot read %s\n' "$src" >&2
    return 1
  fi
  local content
  if ! content=$({ cat -- "$src" && printf x; }); then
    printf 'source_pin_mutate_once: cannot read %s\n' "$src" >&2
    return 1
  fi
  content=${content%x}
  local count=0 rest=$content
  while [[ "$rest" == *"$old"* ]]; do
    count=$((count + 1))
    if [ "$count" -gt 1 ]; then
      break
    fi
    rest=${rest#*"$old"}
  done
  if [ "$count" -eq 0 ]; then
    printf "source_pin_mutate_once: mutation did not apply: '%s' not found in %s\n" "$old" "$src" >&2
    return 1
  fi
  if [ "$count" -gt 1 ]; then
    printf "source_pin_mutate_once: mutation is ambiguous: '%s' occurs more than once in %s\n" "$old" "$src" >&2
    return 1
  fi
  local mutated=${content/"$old"/"$new"}
  if ! printf '%s' "$mutated" > "$out"; then
    printf 'source_pin_mutate_once: cannot write %s\n' "$out" >&2
    return 1
  fi
  return 0
}
