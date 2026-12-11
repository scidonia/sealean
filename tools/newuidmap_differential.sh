#!/usr/bin/env bash
#
# Differential harness for the newuidmap conversion and formatting fixtures.
#
# --fixtures validates the tracked fixture corpus: schema, case-id agreement,
# canonical order, byte hygiene, required boundary cases and canonical bytes.
# Every check prints `PASS <row>` or `FAIL <row>: <detail>`; the script
# resolves the repository root from its own location, works in a fresh
# temporary directory (or the one named by --work), and exits 0 when every row
# passed, 1 when a row failed, and 2 on a usage or setup error.
set -u
export LC_ALL=C
export TZ=UTC

PROG=newuidmap_differential.sh

DIFF_DIR=tests/newuidmap/differential
CONV_CASES_REL=$DIFF_DIR/conversion.cases.tsv
CONV_EXPECTED_REL=$DIFF_DIR/conversion.expected.tsv
FMT_CASES_REL=$DIFF_DIR/formatting.cases.tsv
FMT_EXPECTED_REL=$DIFF_DIR/formatting.expected.tsv

FIXTURE_RELS=("$CONV_CASES_REL" "$CONV_EXPECTED_REL" "$FMT_CASES_REL" "$FMT_EXPECTED_REL")

TAB=$'\t'

USAGE="usage: $PROG --help
       $PROG --fixtures [--work DIR]
       $PROG --rows --source DIR [--reference EXE] [--cc CMD] [--work DIR]
       $PROG --rows --reference EXE [--work DIR]

  --fixtures       validate the tracked conversion and formatting fixture corpus
  --rows           compare conversion and formatting observations with the
                   tracked expected rows
  --source DIR     shadow-utils source tree at the pinned commit
  --reference EXE  executable that prints the observation protocol
  --cc CMD         C compiler command for the adapter (default: cc)
  --work DIR       use DIR as the work directory instead of a fresh temporary one
  --help           show this help"

usage() {
  printf '%s\n' "$USAGE"
}

die_usage() {
  printf '%s: %s\n' "$PROG" "$1" >&2
  usage >&2
  exit 2
}

resolve_root() {
  local d
  d=$(dirname -- "$0")
  (CDPATH= cd -- "$d/.." && pwd -P)
}

PASSES=0
FAILS=0
SKIPS=0

row_pass() {
  printf 'PASS %s\n' "$1"
  PASSES=$((PASSES + 1))
}

row_fail() {
  printf 'FAIL %s: %s\n' "$1" "$2"
  FAILS=$((FAILS + 1))
}

row_skip() {
  printf 'SKIP %s: %s\n' "$1" "$2"
  SKIPS=$((SKIPS + 1))
}

setup_error() {
  printf '%s: %s\n' "$PROG" "$1" >&2
  exit 2
}

ADAPTER_C_REL=$DIFF_DIR/adapter.c

# Split one line into FIELDS on tabs, preserving empty first, middle and last
# fields. The fields are used verbatim; nothing is trimmed or unquoted.
split_tabs() {
  local line=$1
  FIELDS=()
  while [[ $line == *"$TAB"* ]]; do
    FIELDS+=("${line%%"$TAB"*}")
    line=${line#*"$TAB"}
  done
  FIELDS+=("$line")
}

ROOT=$(resolve_root)
if [ -z "$ROOT" ] || [ ! -d "$ROOT" ]; then
  printf '%s: cannot resolve the repository root from %s\n' "$PROG" "$0" >&2
  exit 2
fi

MODE=
WORK_ARG=
SOURCE_ARG=
REFERENCE_ARG=
CC_ARG=
HELP=0
while [ "$#" -gt 0 ]; do
  case $1 in
    --help)
      HELP=1
      shift
      ;;
    --fixtures)
      [ -z "$MODE" ] || die_usage "duplicate mode: $1"
      MODE=fixtures
      shift
      ;;
    --rows)
      [ -z "$MODE" ] || die_usage "duplicate mode: $1"
      MODE=rows
      shift
      ;;
    --work)
      [ "$#" -ge 2 ] || die_usage "option --work requires a directory"
      WORK_ARG=$2
      shift 2
      ;;
    --work=*)
      WORK_ARG=${1#--work=}
      shift
      ;;
    --source)
      [ "$#" -ge 2 ] || die_usage "option --source requires a directory"
      SOURCE_ARG=$2
      shift 2
      ;;
    --source=*)
      SOURCE_ARG=${1#--source=}
      shift
      ;;
    --reference)
      [ "$#" -ge 2 ] || die_usage "option --reference requires an executable"
      REFERENCE_ARG=$2
      shift 2
      ;;
    --reference=*)
      REFERENCE_ARG=${1#--reference=}
      shift
      ;;
    --cc)
      [ "$#" -ge 2 ] || die_usage "option --cc requires a command"
      CC_ARG=$2
      shift 2
      ;;
    --cc=*)
      CC_ARG=${1#--cc=}
      shift
      ;;
    -*)
      die_usage "unknown option: $1"
      ;;
    *)
      die_usage "unexpected argument: $1"
      ;;
  esac
done

if [ "$HELP" -eq 1 ]; then
  usage
  exit 0
fi

if [ -z "$MODE" ]; then
  die_usage "no mode selected"
fi

if [ "$MODE" = rows ]; then
  if [ -z "$SOURCE_ARG" ] && [ -z "$REFERENCE_ARG" ]; then
    die_usage "--rows requires --source or --reference"
  fi
  if [ -n "$CC_ARG" ] && [ -z "$SOURCE_ARG" ]; then
    die_usage "--cc requires --source"
  fi
else
  if [ -n "$SOURCE_ARG" ] || [ -n "$REFERENCE_ARG" ] || [ -n "$CC_ARG" ]; then
    die_usage "--source, --reference and --cc require --rows"
  fi
fi

if [ -n "$WORK_ARG" ]; then
  if [ ! -d "$WORK_ARG" ]; then
    die_usage "--work: not a directory: $WORK_ARG"
  fi
  if [ ! -w "$WORK_ARG" ]; then
    die_usage "--work: directory is not writable: $WORK_ARG"
  fi
  WORK=$WORK_ARG
else
  WORK=$(mktemp -d "${TMPDIR:-/tmp}/newuidmap-differential.XXXXXX") || {
    printf '%s: cannot create a temporary work directory\n' "$PROG" >&2
    exit 2
  }
  trap 'rm -rf -- "$WORK"' EXIT
fi


detail_missing() {
  printf '%s: %s: fixture file cannot be read\n' "$1" "$2"
}

check_schema_conversion_cases() {
  local rel=$CONV_CASES_REL file=$ROOT/$CONV_CASES_REL
  local line n=0 id field
  [ -f "$file" ] || { detail_missing "$rel" schema-conversion-cases; return 1; }
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    if [ "$n" -eq 1 ]; then
      if [ "$line" != $'case\tupper\tlower\tcount' ]; then
        printf '%s: schema-conversion-cases: case <header>: expected header case<TAB>upper<TAB>lower<TAB>count\n' "$rel"
        return 1
      fi
      continue
    fi
    split_tabs "$line"
    id=${FIELDS[0]}
    [ -n "$id" ] || id="<line $n>"
    if [ "${#FIELDS[@]}" -ne 4 ]; then
      printf '%s: schema-conversion-cases: case %s: expected 4 fields, found %d\n' "$rel" "$id" "${#FIELDS[@]}"
      return 1
    fi
    if [[ ! $id =~ ^conv-[a-z0-9-]+$ ]]; then
      printf '%s: schema-conversion-cases: case %s: case id must match ^conv-[a-z0-9-]+\$\n' "$rel" "$id"
      return 1
    fi
    for field in "${FIELDS[@]}"; do
      case $field in
        *\"*|*\'*)
          printf '%s: schema-conversion-cases: case %s: quoted field is not permitted\n' "$rel" "$id"
          return 1
          ;;
      esac
    done
  done < "$file"
  if [ "$n" -eq 0 ]; then
    printf '%s: schema-conversion-cases: case <header>: empty fixture file\n' "$rel"
    return 1
  fi
  return 0
}

check_schema_conversion_expected() {
  local rel=$CONV_EXPECTED_REL file=$ROOT/$CONV_EXPECTED_REL
  local line n=0 id status i value
  [ -f "$file" ] || { detail_missing "$rel" schema-conversion-expected; return 1; }
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    if [ "$n" -eq 1 ]; then
      if [ "$line" != $'case\tstatus\tupper\tlower\tcount\tfield' ]; then
        printf '%s: schema-conversion-expected: case <header>: expected header case<TAB>status<TAB>upper<TAB>lower<TAB>count<TAB>field\n' "$rel"
        return 1
      fi
      continue
    fi
    split_tabs "$line"
    id=${FIELDS[0]}
    [ -n "$id" ] || id="<line $n>"
    if [ "${#FIELDS[@]}" -ne 6 ]; then
      printf '%s: schema-conversion-expected: case %s: expected 6 fields, found %d\n' "$rel" "$id" "${#FIELDS[@]}"
      return 1
    fi
    status=${FIELDS[1]}
    case $status in
      ok)
        for i in 2 3 4; do
          value=${FIELDS[$i]}
          if [[ ! $value =~ ^(0|[1-9][0-9]*)$ ]]; then
            printf '%s: schema-conversion-expected: case %s: ok row field %d is not an unsigned decimal: %s\n' "$rel" "$id" "$i" "$value"
            return 1
          fi
        done
        if [ "${FIELDS[5]}" != "-" ]; then
          printf '%s: schema-conversion-expected: case %s: ok row field must be '-'\n' "$rel" "$id"
          return 1
        fi
        ;;
      err)
        for i in 2 3 4; do
          if [ "${FIELDS[$i]}" != "-" ]; then
            printf '%s: schema-conversion-expected: case %s: err row must carry three '-'\n' "$rel" "$id"
            return 1
          fi
        done
        case ${FIELDS[5]} in
          upper|lower|count) ;;
          *)
            printf '%s: schema-conversion-expected: case %s: err field must be upper, lower or count: %s\n' "$rel" "$id" "${FIELDS[5]}"
            return 1
            ;;
        esac
        ;;
      *)
        printf '%s: schema-conversion-expected: case %s: status must be ok or err: %s\n' "$rel" "$id" "$status"
        return 1
        ;;
    esac
  done < "$file"
  if [ "$n" -eq 0 ]; then
    printf '%s: schema-conversion-expected: case <header>: empty fixture file\n' "$rel"
    return 1
  fi
  return 0
}

check_schema_formatting_cases() {
  local rel=$FMT_CASES_REL file=$ROOT/$FMT_CASES_REL
  local line n=0 id previous= field
  local -A seen=()
  [ -f "$file" ] || { detail_missing "$rel" schema-formatting-cases; return 1; }
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    if [ "$n" -eq 1 ]; then
      if [ "$line" != $'case\tupper\tlower\tcount' ]; then
        printf '%s: schema-formatting-cases: case <header>: expected header case<TAB>upper<TAB>lower<TAB>count\n' "$rel"
        return 1
      fi
      continue
    fi
    split_tabs "$line"
    id=${FIELDS[0]}
    [ -n "$id" ] || id="<line $n>"
    if [ "${#FIELDS[@]}" -ne 4 ]; then
      printf '%s: schema-formatting-cases: case %s: expected 4 fields, found %d\n' "$rel" "$id" "${#FIELDS[@]}"
      return 1
    fi
    if [[ ! $id =~ ^fmt-[a-z0-9-]+$ ]]; then
      printf '%s: schema-formatting-cases: case %s: case id must match ^fmt-[a-z0-9-]+\$\n' "$rel" "$id"
      return 1
    fi
    if [ "$id" != "$previous" ]; then
      if [ -n "${seen[$id]+set}" ]; then
        printf '%s: schema-formatting-cases: case %s: case rows are not contiguous or appear twice\n' "$rel" "$id"
        return 1
      fi
      seen[$id]=1
      previous=$id
    fi
    for field in "${FIELDS[@]}"; do
      case $field in
        *\"*|*\'*)
          printf '%s: schema-formatting-cases: case %s: quoted field is not permitted\n' "$rel" "$id"
          return 1
          ;;
      esac
    done
  done < "$file"
  if [ "$n" -eq 0 ]; then
    printf '%s: schema-formatting-cases: case <header>: empty fixture file\n' "$rel"
    return 1
  fi
  return 0
}

check_schema_formatting_expected() {
  local rel=$FMT_EXPECTED_REL file=$ROOT/$FMT_EXPECTED_REL
  local line n=0 id
  [ -f "$file" ] || { detail_missing "$rel" schema-formatting-expected; return 1; }
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    if [ "$n" -eq 1 ]; then
      if [ "$line" != $'case\tbytes\tbufsize' ]; then
        printf '%s: schema-formatting-expected: case <header>: expected header case<TAB>bytes<TAB>bufsize\n' "$rel"
        return 1
      fi
      continue
    fi
    split_tabs "$line"
    id=${FIELDS[0]}
    [ -n "$id" ] || id="<line $n>"
    if [ "${#FIELDS[@]}" -ne 3 ]; then
      printf '%s: schema-formatting-expected: case %s: expected 3 fields, found %d\n' "$rel" "$id" "${#FIELDS[@]}"
      return 1
    fi
    if [[ ! ${FIELDS[1]} =~ ^([0-9a-f]{2})+$ ]]; then
      printf '%s: schema-formatting-expected: case %s: bytes must be even-length lowercase hex\n' "$rel" "$id"
      return 1
    fi
    if [[ ! ${FIELDS[2]} =~ ^[0-9]+$ ]]; then
      printf '%s: schema-formatting-expected: case %s: bufsize must be decimal\n' "$rel" "$id"
      return 1
    fi
  done < "$file"
  if [ "$n" -eq 0 ]; then
    printf '%s: schema-formatting-expected: case <header>: empty fixture file\n' "$rel"
    return 1
  fi
  return 0
}

check_ids_conversion() {
  local line n id
  local -A cases=() expected=()
  [ -f "$ROOT/$CONV_CASES_REL" ] || { detail_missing "$CONV_CASES_REL" ids-conversion; return 1; }
  [ -f "$ROOT/$CONV_EXPECTED_REL" ] || { detail_missing "$CONV_EXPECTED_REL" ids-conversion; return 1; }

  n=0
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    [ "$n" -eq 1 ] && continue
    split_tabs "$line"
    id=${FIELDS[0]}
    if [ -z "$id" ]; then
      printf '%s: ids-conversion: case <line %d>: empty case id\n' "$CONV_CASES_REL" "$n"
      return 1
    fi
    if [ -n "${cases[$id]+set}" ]; then
      printf '%s: ids-conversion: case %s: duplicate case id\n' "$CONV_CASES_REL" "$id"
      return 1
    fi
    cases[$id]=1
  done < "$ROOT/$CONV_CASES_REL"

  n=0
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    [ "$n" -eq 1 ] && continue
    split_tabs "$line"
    id=${FIELDS[0]}
    if [ -z "$id" ]; then
      printf '%s: ids-conversion: case <line %d>: empty case id\n' "$CONV_EXPECTED_REL" "$n"
      return 1
    fi
    if [ -n "${expected[$id]+set}" ]; then
      printf '%s: ids-conversion: case %s: duplicate case id\n' "$CONV_EXPECTED_REL" "$id"
      return 1
    fi
    expected[$id]=1
  done < "$ROOT/$CONV_EXPECTED_REL"

  for id in "${!cases[@]}"; do
    if [ -z "${expected[$id]+set}" ]; then
      printf '%s: ids-conversion: case %s: case id is missing from the expected file\n' "$CONV_EXPECTED_REL" "$id"
      return 1
    fi
  done
  for id in "${!expected[@]}"; do
    if [ -z "${cases[$id]+set}" ]; then
      printf '%s: ids-conversion: case %s: case id is missing from the cases file\n' "$CONV_CASES_REL" "$id"
      return 1
    fi
  done
  return 0
}

check_ids_formatting() {
  local line n id
  local previous=
  local -A cases=() expected=()
  [ -f "$ROOT/$FMT_CASES_REL" ] || { detail_missing "$FMT_CASES_REL" ids-formatting; return 1; }
  [ -f "$ROOT/$FMT_EXPECTED_REL" ] || { detail_missing "$FMT_EXPECTED_REL" ids-formatting; return 1; }

  n=0
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    [ "$n" -eq 1 ] && continue
    split_tabs "$line"
    id=${FIELDS[0]}
    if [ -z "$id" ]; then
      printf '%s: ids-formatting: case <line %d>: empty case id\n' "$FMT_CASES_REL" "$n"
      return 1
    fi
    if [ "$id" != "$previous" ]; then
      if [ -n "${cases[$id]+set}" ]; then
        printf '%s: ids-formatting: case %s: case rows are not contiguous or appear twice\n' "$FMT_CASES_REL" "$id"
        return 1
      fi
      cases[$id]=1
      previous=$id
    fi
  done < "$ROOT/$FMT_CASES_REL"

  n=0
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    [ "$n" -eq 1 ] && continue
    split_tabs "$line"
    id=${FIELDS[0]}
    if [ -z "$id" ]; then
      printf '%s: ids-formatting: case <line %d>: empty case id\n' "$FMT_EXPECTED_REL" "$n"
      return 1
    fi
    if [ -n "${expected[$id]+set}" ]; then
      printf '%s: ids-formatting: case %s: duplicate case id\n' "$FMT_EXPECTED_REL" "$id"
      return 1
    fi
    expected[$id]=1
  done < "$ROOT/$FMT_EXPECTED_REL"

  for id in "${!cases[@]}"; do
    if [ -z "${expected[$id]+set}" ]; then
      printf '%s: ids-formatting: case %s: case id is missing from the expected file\n' "$FMT_EXPECTED_REL" "$id"
      return 1
    fi
  done
  for id in "${!expected[@]}"; do
    if [ -z "${cases[$id]+set}" ]; then
      printf '%s: ids-formatting: case %s: case id is missing from the cases file\n' "$FMT_CASES_REL" "$id"
      return 1
    fi
  done
  return 0
}

check_order_conversion() {
  local line n id i previous=
  local -a cases=() expected=()
  [ -f "$ROOT/$CONV_CASES_REL" ] || { detail_missing "$CONV_CASES_REL" order-conversion; return 1; }
  [ -f "$ROOT/$CONV_EXPECTED_REL" ] || { detail_missing "$CONV_EXPECTED_REL" order-conversion; return 1; }

  n=0
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    [ "$n" -eq 1 ] && continue
    split_tabs "$line"
    id=${FIELDS[0]}
    if [ -z "$id" ]; then
      printf '%s: order-conversion: case <line %d>: empty case id\n' "$CONV_CASES_REL" "$n"
      return 1
    fi
    cases+=("$id")
  done < "$ROOT/$CONV_CASES_REL"

  n=0
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    [ "$n" -eq 1 ] && continue
    split_tabs "$line"
    id=${FIELDS[0]}
    if [ -z "$id" ]; then
      printf '%s: order-conversion: case <line %d>: empty case id\n' "$CONV_EXPECTED_REL" "$n"
      return 1
    fi
    expected+=("$id")
  done < "$ROOT/$CONV_EXPECTED_REL"

  for id in "${cases[@]}"; do
    if [ -n "$previous" ] && ! [[ $previous < $id ]]; then
      printf '%s: order-conversion: case %s: case ids are not strictly ascending\n' "$CONV_CASES_REL" "$id"
      return 1
    fi
    previous=$id
  done
  previous=
  for id in "${expected[@]}"; do
    if [ -n "$previous" ] && ! [[ $previous < $id ]]; then
      printf '%s: order-conversion: case %s: case ids are not strictly ascending\n' "$CONV_EXPECTED_REL" "$id"
      return 1
    fi
    previous=$id
  done

  if [ "${#cases[@]}" -ne "${#expected[@]}" ]; then
    printf '%s: order-conversion: case <whole-file>: expected %d rows, found %d\n' "$CONV_EXPECTED_REL" "${#cases[@]}" "${#expected[@]}"
    return 1
  fi
  for i in "${!cases[@]}"; do
    if [ "${cases[$i]}" != "${expected[$i]}" ]; then
      printf '%s: order-conversion: case %s: case order differs from the cases file\n' "$CONV_EXPECTED_REL" "${expected[$i]}"
      return 1
    fi
  done
  return 0
}

check_order_formatting() {
  local line n id i previous=
  local -a cases=() expected=()
  [ -f "$ROOT/$FMT_CASES_REL" ] || { detail_missing "$FMT_CASES_REL" order-formatting; return 1; }
  [ -f "$ROOT/$FMT_EXPECTED_REL" ] || { detail_missing "$FMT_EXPECTED_REL" order-formatting; return 1; }

  n=0
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    [ "$n" -eq 1 ] && continue
    split_tabs "$line"
    id=${FIELDS[0]}
    if [ -z "$id" ]; then
      printf '%s: order-formatting: case <line %d>: empty case id\n' "$FMT_CASES_REL" "$n"
      return 1
    fi
    if [ "$id" != "$previous" ]; then
      cases+=("$id")
      previous=$id
    fi
  done < "$ROOT/$FMT_CASES_REL"

  n=0
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    [ "$n" -eq 1 ] && continue
    split_tabs "$line"
    id=${FIELDS[0]}
    if [ -z "$id" ]; then
      printf '%s: order-formatting: case <line %d>: empty case id\n' "$FMT_EXPECTED_REL" "$n"
      return 1
    fi
    expected+=("$id")
  done < "$ROOT/$FMT_EXPECTED_REL"

  previous=
  for id in "${expected[@]}"; do
    if [ -n "$previous" ] && ! [[ $previous < $id ]]; then
      printf '%s: order-formatting: case %s: expected case ids are not strictly ascending\n' "$FMT_EXPECTED_REL" "$id"
      return 1
    fi
    previous=$id
  done

  if [ "${#cases[@]}" -ne "${#expected[@]}" ]; then
    printf '%s: order-formatting: case <whole-file>: expected %d case groups, found %d\n' "$FMT_EXPECTED_REL" "${#expected[@]}" "${#cases[@]}"
    return 1
  fi
  for i in "${!cases[@]}"; do
    if [ "${cases[$i]}" != "${expected[$i]}" ]; then
      printf '%s: order-formatting: case %s: group order differs from the expected file\n' "$FMT_CASES_REL" "${cases[$i]}"
      return 1
    fi
  done
  return 0
}

check_bytes() {
  local rel file line n=0 id field size last penultimate
  for rel in "${FIXTURE_RELS[@]}"; do
    file=$ROOT/$rel
    [ -f "$file" ] || { detail_missing "$rel" bytes; return 1; }
    size=$(wc -c < "$file")
    if [ "$size" -eq 0 ]; then
      printf '%s: bytes: case <header>: empty fixture file\n' "$rel"
      return 1
    fi
    last=$(tail -c 1 -- "$file" | od -An -tu1 | tr -d ' \n')
    if [ "$last" != "10" ]; then
      printf '%s: bytes: case <last line>: file does not end with a newline\n' "$rel"
      return 1
    fi
    if [ "$size" -ge 2 ]; then
      penultimate=$(tail -c 2 -- "$file" | head -c 1 | od -An -tu1 | tr -d ' \n')
      if [ "$penultimate" = "10" ]; then
        printf '%s: bytes: case <last line>: file ends with a blank line\n' "$rel"
        return 1
      fi
    fi
    n=0
    while IFS= read -r line || [ -n "$line" ]; do
      n=$((n + 1))
      split_tabs "$line"
      id=${FIELDS[0]}
      id=${id%$'\r'}
      [ -n "$id" ] || id="<line $n>"
      if [[ $line == *$'\r'* ]]; then
        printf '%s: bytes: case %s: carriage return is not permitted\n' "$rel" "$id"
        return 1
      fi
      if [ -z "$line" ]; then
        printf '%s: bytes: case <line %d>: blank line is not permitted\n' "$rel" "$n"
        return 1
      fi
      for field in "${FIELDS[@]}"; do
        if [[ $field == ' '* ]]; then
          printf '%s: bytes: case %s: field begins with a space\n' "$rel" "$id"
          return 1
        fi
        if [[ $field == *' ' ]]; then
          printf '%s: bytes: case %s: field ends with a space\n' "$rel" "$id"
          return 1
        fi
      done
    done < "$file"
  done
  return 0
}

check_boundary_conversion() {
  local line n=0 id required
  local -A have=()
  local -a required_ids=(
    conv-zero-triple
    conv-upper-just-under
    conv-upper-max
    conv-lower-max
    conv-count-zero
    conv-count-max
    conv-count-overflow
    conv-count-bound-lower
  )
  [ -f "$ROOT/$CONV_CASES_REL" ] || { detail_missing "$CONV_CASES_REL" boundary-conversion; return 1; }
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    [ "$n" -eq 1 ] && continue
    split_tabs "$line"
    id=${FIELDS[0]}
    if [ -z "$id" ]; then
      printf '%s: boundary-conversion: case <line %d>: empty case id\n' "$CONV_CASES_REL" "$n"
      return 1
    fi
    have[$id]=1
  done < "$ROOT/$CONV_CASES_REL"
  for required in "${required_ids[@]}"; do
    if [ -z "${have[$required]+set}" ]; then
      printf '%s: boundary-conversion: case %s: required boundary case is missing\n' "$CONV_CASES_REL" "$required"
      return 1
    fi
  done
  return 0
}

check_boundary_formatting() {
  local line n=0 id required
  local -A have=()
  local -a required_ids=(
    fmt-single-zero
    fmt-single-one
    fmt-single-max
    fmt-count-max
    fmt-distinct
    fmt-two-rows
  )
  [ -f "$ROOT/$FMT_CASES_REL" ] || { detail_missing "$FMT_CASES_REL" boundary-formatting; return 1; }
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    [ "$n" -eq 1 ] && continue
    split_tabs "$line"
    id=${FIELDS[0]}
    if [ -z "$id" ]; then
      printf '%s: boundary-formatting: case <line %d>: empty case id\n' "$FMT_CASES_REL" "$n"
      return 1
    fi
    have[$id]=1
  done < "$ROOT/$FMT_CASES_REL"
  for required in "${required_ids[@]}"; do
    if [ -z "${have[$required]+set}" ]; then
      printf '%s: boundary-formatting: case %s: required boundary case is missing\n' "$FMT_CASES_REL" "$required"
      return 1
    fi
  done
  return 0
}

check_canonical() {
  local rel file out line n last joined i
  for rel in "${FIXTURE_RELS[@]}"; do
    file=$ROOT/$rel
    [ -f "$file" ] || { detail_missing "$rel" canonical; return 1; }
    out=$WORK/canonical.$(basename -- "$file")
    : > "$out"
    n=0
    last="<header>"
    while IFS= read -r line || [ -n "$line" ]; do
      n=$((n + 1))
      split_tabs "$line"
      joined=${FIELDS[0]}
      for ((i = 1; i < ${#FIELDS[@]}; i++)); do
        joined+=$'\t'"${FIELDS[$i]}"
      done
      printf '%s\n' "$joined" >> "$out"
      if [ "$n" -gt 1 ]; then
        last=${FIELDS[0]}
        [ -n "$last" ] || last="<line $n>"
      fi
    done < "$file"
    if ! cmp -s -- "$file" "$out"; then
      printf '%s: canonical: case %s: canonical bytes differ from the tracked file\n' "$rel" "$last"
      return 1
    fi
  done
  return 0
}

run_check() {
  local row=$1 check=$2 detail
  if detail=$("$check"); then
    row_pass "$row"
  else
    [ -n "$detail" ] || detail="check failed"
    row_fail "$row" "$detail"
  fi
}

run_fixtures() {
  run_check fixtures/schema-conversion-cases check_schema_conversion_cases
  run_check fixtures/schema-conversion-expected check_schema_conversion_expected
  run_check fixtures/schema-formatting-cases check_schema_formatting_cases
  run_check fixtures/schema-formatting-expected check_schema_formatting_expected
  run_check fixtures/ids-conversion check_ids_conversion
  run_check fixtures/ids-formatting check_ids_formatting
  run_check fixtures/order-conversion check_order_conversion
  run_check fixtures/order-formatting check_order_formatting
  run_check fixtures/bytes check_bytes
  run_check fixtures/boundary-conversion check_boundary_conversion
  run_check fixtures/boundary-formatting check_boundary_formatting
  run_check fixtures/canonical check_canonical
}

# --- --rows: adapter build and observation comparison ---------------------

ADAPTER=$WORK/adapter
EXPECTED_LOADED=0

declare -A EXP_STATUS=() EXP_UPPER=() EXP_LOWER=() EXP_COUNT=() EXP_FIELD=()
declare -A EXP_HEX=() EXP_BUF=()
declare -a CONV_ORDER=() FMT_ORDER=()
declare -A OBS_STATUS=() OBS_UPPER=() OBS_LOWER=() OBS_COUNT=() OBS_FIELD=()
declare -A OBS_HEX=() OBS_BUF=()

reset_obs() {
  OBS_STATUS=()
  OBS_UPPER=()
  OBS_LOWER=()
  OBS_COUNT=()
  OBS_FIELD=()
  OBS_HEX=()
  OBS_BUF=()
}

setup_adapter() {
  local out
  local -a cc=(cc)

  if [ -n "$CC_ARG" ]; then
    read -r -a cc <<< "$CC_ARG"
    [ "${#cc[@]}" -gt 0 ] || setup_error "--cc: empty compiler command"
  fi

  if ! out=$(bash "$ROOT/tools/newuidmap_source_pin.sh" --check \
      --source "$SOURCE_ARG" 2>&1); then
    [ -n "$out" ] && printf '%s\n' "$out" >&2
    exit 2
  fi

  printf '%s\n' '/* generated for the differential adapter: no configuration macros */' \
    > "$WORK/config.h" ||
    setup_error "cannot write $WORK/config.h"

  if ! out=$("${cc[@]}" -std=gnu2x -O2 -Wall -Wextra \
      -I"$WORK" -I"$SOURCE_ARG/lib" -I"$SOURCE_ARG" \
      -o "$ADAPTER" "$ROOT/$ADAPTER_C_REL" \
      "$SOURCE_ARG/lib/atoi/strtoi/strtoi.c" \
      "$SOURCE_ARG/lib/atoi/strtoi/strtou.c" \
      "$SOURCE_ARG/lib/atoi/strtoi/strtou_noneg.c" \
      "$SOURCE_ARG/lib/string/sprintf/seprintf.c" \
      "$SOURCE_ARG/lib/string/sprintf/stprintf.c" 2>&1); then
    [ -n "$out" ] && printf '%s\n' "$out" >&2
    exit 2
  fi
}

check_adapter_sites() {
  local file=$SOURCE_ARG/lib/idmapping.c lit count
  local -a literals=(
    'a2i(unsigned long, &m->upper, argv[i + 0], NULL, 0, 0, UINT_MAX - 1)'
    'a2i(unsigned long, &m->lower, argv[i + 1], NULL, 0, 0, UINT_MAX - 1)'
    'a2i(unsigned long, &m->count, argv[i + 2], NULL, 0, 1, UINT_MAX - MAX(m->lower, m->upper))'
    '"%lu %lu %lu\n"'
    '(ULONG_DIGITS + 1) * 3 * ranges + 1'
  )
  [ -f "$file" ] || { printf 'missing pinned source file: %s' "$file"; return 1; }
  for lit in "${literals[@]}"; do
    count=$(grep -F -o -- "$lit" "$file" | wc -l | tr -d ' ')
    if [ "$count" -ne 1 ]; then
      printf 'transcription site occurs %s times in lib/idmapping.c: %s' \
        "$count" "$lit"
      return 1
    fi
  done
  return 0
}

run_profile() {
  local prof bits
  prof=$("$ADAPTER" profile 2>&1) || setup_error "adapter profile failed: $prof"
  case $prof in
    profile"$TAB"*) bits=${prof#*"$TAB"} ;;
    *) setup_error "adapter profile: unparseable output: $prof" ;;
  esac
  if [ "$bits" != "64" ]; then
    setup_error "profile/ulong-64: expected 64, observed $bits"
  fi
  row_pass profile/ulong-64
}

load_expected() {
  local line file n=0 id
  [ "$EXPECTED_LOADED" -eq 1 ] && return 0

  file=$ROOT/$CONV_EXPECTED_REL
  [ -f "$file" ] || setup_error "expected file cannot be read: $CONV_EXPECTED_REL"
  n=0
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    [ "$n" -eq 1 ] && continue
    split_tabs "$line"
    [ "${#FIELDS[@]}" -eq 6 ] ||
      setup_error "malformed expected row in $CONV_EXPECTED_REL"
    id=${FIELDS[0]}
    CONV_ORDER+=("$id")
    EXP_STATUS[$id]=${FIELDS[1]}
    EXP_UPPER[$id]=${FIELDS[2]}
    EXP_LOWER[$id]=${FIELDS[3]}
    EXP_COUNT[$id]=${FIELDS[4]}
    EXP_FIELD[$id]=${FIELDS[5]}
  done < "$file"

  file=$ROOT/$FMT_EXPECTED_REL
  [ -f "$file" ] || setup_error "expected file cannot be read: $FMT_EXPECTED_REL"
  n=0
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    [ "$n" -eq 1 ] && continue
    split_tabs "$line"
    [ "${#FIELDS[@]}" -eq 3 ] ||
      setup_error "malformed expected row in $FMT_EXPECTED_REL"
    id=${FIELDS[0]}
    FMT_ORDER+=("$id")
    EXP_HEX[$id]=${FIELDS[1]}
    EXP_BUF[$id]=${FIELDS[2]}
  done < "$file"

  EXPECTED_LOADED=1
  return 0
}

# Parse an observation stream of CLASS (conv or fmt) from FILE.  A duplicate
# id, a malformed line or an id the expected files do not carry is a setup
# error; a missing id is reported later as a failed row.
parse_obs() {
  local file=$1 class=$2 line n=0 id
  local -A seen=()

  [ -f "$file" ] || setup_error "observation output cannot be read: $file"
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    split_tabs "$line"
    if [ "$class" = conv ]; then
      [ "${#FIELDS[@]}" -eq 7 ] && [ "${FIELDS[0]}" = conv ] ||
        setup_error "unparseable conv observation line: $line"
      id=${FIELDS[1]}
      [ -n "$id" ] || setup_error "unparseable conv observation line: $line"
      [ -z "${seen[$id]+set}" ] ||
        setup_error "duplicate conv case id in observation: $id"
      seen[$id]=1
      [ -n "${EXP_STATUS[$id]+set}" ] ||
        setup_error "unexpected conv case id in observation: $id"
      OBS_STATUS[$id]=${FIELDS[2]}
      OBS_UPPER[$id]=${FIELDS[3]}
      OBS_LOWER[$id]=${FIELDS[4]}
      OBS_COUNT[$id]=${FIELDS[5]}
      OBS_FIELD[$id]=${FIELDS[6]}
    else
      [ "${#FIELDS[@]}" -eq 4 ] && [ "${FIELDS[0]}" = fmt ] ||
        setup_error "unparseable fmt observation line: $line"
      id=${FIELDS[1]}
      [ -n "$id" ] || setup_error "unparseable fmt observation line: $line"
      [ -z "${seen[$id]+set}" ] ||
        setup_error "duplicate fmt case id in observation: $id"
      seen[$id]=1
      [ -n "${EXP_HEX[$id]+set}" ] ||
        setup_error "unexpected fmt case id in observation: $id"
      OBS_HEX[$id]=${FIELDS[2]}
      OBS_BUF[$id]=${FIELDS[3]}
    fi
  done < "$file"
}

compare_conv() {
  local prefix=$1 missing=$2 id field exp obs bad
  for id in "${CONV_ORDER[@]}"; do
    if [ -z "${OBS_STATUS[$id]+set}" ]; then
      row_fail "$prefix/$id" "$missing"
      continue
    fi
    bad=
    for field in status upper lower count field; do
      case $field in
        status) exp=${EXP_STATUS[$id]}; obs=${OBS_STATUS[$id]} ;;
        upper) exp=${EXP_UPPER[$id]}; obs=${OBS_UPPER[$id]} ;;
        lower) exp=${EXP_LOWER[$id]}; obs=${OBS_LOWER[$id]} ;;
        count) exp=${EXP_COUNT[$id]}; obs=${OBS_COUNT[$id]} ;;
        field) exp=${EXP_FIELD[$id]}; obs=${OBS_FIELD[$id]} ;;
      esac
      if [ "$exp" != "$obs" ]; then
        bad=$field
        row_fail "$prefix/$id" "expected $field $exp, observed $obs"
        break
      fi
    done
    [ -n "$bad" ] || row_pass "$prefix/$id"
  done
}

compare_fmt() {
  local prefix=$1 missing=$2 id
  for id in "${FMT_ORDER[@]}"; do
    if [ -z "${OBS_HEX[$id]+set}" ]; then
      row_fail "$prefix/$id" "$missing"
      continue
    fi
    if [ "${EXP_HEX[$id]}" != "${OBS_HEX[$id]}" ]; then
      row_fail "$prefix/$id" \
        "expected bytes ${EXP_HEX[$id]}, observed ${OBS_HEX[$id]}"
      continue
    fi
    if [ "${EXP_BUF[$id]}" != "${OBS_BUF[$id]}" ]; then
      row_fail "$prefix/$id" \
        "expected bufsize ${EXP_BUF[$id]}, observed ${OBS_BUF[$id]}"
      continue
    fi
    row_pass "$prefix/$id"
  done
}

run_rows() {
  local detail

  if [ -n "$SOURCE_ARG" ]; then
    setup_adapter
    if detail=$(check_adapter_sites); then
      row_pass adapter/sites
    else
      row_fail adapter/sites "$detail"
    fi
    run_profile
    load_expected

    reset_obs
    "$ADAPTER" conv "$ROOT/$CONV_CASES_REL" > "$WORK/conv.obs" 2>&1 ||
      setup_error "adapter conv failed"
    parse_obs "$WORK/conv.obs" conv
    compare_conv conv "adapter reported no row"

    reset_obs
    "$ADAPTER" fmt "$ROOT/$FMT_CASES_REL" > "$WORK/fmt.obs" 2>&1 ||
      setup_error "adapter fmt failed"
    parse_obs "$WORK/fmt.obs" fmt
    compare_fmt fmt "adapter reported no row"
  fi

  if [ -n "$REFERENCE_ARG" ]; then
    [ -x "$REFERENCE_ARG" ] ||
      setup_error "reference is not executable: $REFERENCE_ARG"
    load_expected

    reset_obs
    "$REFERENCE_ARG" conv "$ROOT/$CONV_CASES_REL" > "$WORK/ref.conv" 2>/dev/null ||
      setup_error "reference conv failed: $REFERENCE_ARG"
    parse_obs "$WORK/ref.conv" conv
    compare_conv ref/conv "reference reported no row"

    reset_obs
    "$REFERENCE_ARG" fmt "$ROOT/$FMT_CASES_REL" > "$WORK/ref.fmt" 2>/dev/null ||
      setup_error "reference fmt failed: $REFERENCE_ARG"
    parse_obs "$WORK/ref.fmt" fmt
    compare_fmt ref/fmt "reference reported no row"
  else
    row_skip ref/conv "no --reference supplied"
    row_skip ref/fmt "no --reference supplied"
  fi
}

case $MODE in
  fixtures)
    run_fixtures
    ;;
  rows)
    run_rows
    ;;
esac

printf '%d passed, %d failed, %d skipped\n' "$PASSES" "$FAILS" "$SKIPS"

if [ "$FAILS" -ne 0 ]; then
  exit 1
fi
exit 0
