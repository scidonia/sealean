#!/usr/bin/env bash
#
# Differential harness for the newuidmap conversion and formatting fixtures.
#
# With no mode, every group whose inputs are available runs in this order:
# --fixtures always; --rows when --source or --reference is given; --controls
# when --source is given; --docs always. --fixtures validates the tracked
# fixture corpus:
# schema, case-id agreement, canonical order, byte hygiene, required boundary
# cases and canonical bytes. --e2e-fixtures validates the tracked end-to-end
# corpus and its generated trace without a source tree. Every check prints
# `PASS <row>`, `FAIL <row>: <detail>` or `SKIP <row>: <detail>`; the script
# resolves the repository root from its own location, works in a fresh
# temporary directory (or the one named by --work), prints one summary line,
# and exits 0 when no row failed, 1 when a row failed, and 2 on a usage or
# setup error.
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

E2E_CASES_REL=$DIFF_DIR/e2e.cases.tsv
E2E_TRACE_REL=$DIFF_DIR/e2e.trace.tsv
E2E_C_REL=$DIFF_DIR/e2e.c

DOCS_REL=docs/planning/newuidmap-differential.md
DOCS_TOKENS=(
  'bash tools/newuidmap_differential.sh --fixtures'
  'bash tools/newuidmap_differential.sh --source "$SHADOW_SRC" --rows'
  'bash tools/newuidmap_differential.sh --source "$SHADOW_SRC" --controls'
  'bash tools/newuidmap_differential.sh --docs'
  'conversion.cases.tsv'
  'conversion.expected.tsv'
  'formatting.cases.tsv'
  'formatting.expected.tsv'
  'fmt-distinct'
  'conv-count-zero'
  'conv-upper-max'
  'SKIP'
  'bash tools/newuidmap_differential.sh --e2e-fixtures'
  'bash tools/newuidmap_differential.sh --e2e --source "$SHADOW_SRC"'
  'bash tools/newuidmap_differential.sh --e2e --source "$SHADOW_SRC" --trace tests/newuidmap/differential/trace/live.sh'
  'tests/newuidmap/differential/e2e.cases.tsv'
  'tests/newuidmap/differential/e2e.trace.tsv'
  'tests/newuidmap/differential/e2e.c'
  'tests/newuidmap/differential/trace/Trace.lean'
  'e2e/control/swap-columns'
  'e2e/control/weakened-predicate'
  'e2e/control/altered-bound'
  'e2e-single'
  'boundary-mismatch'
  'SKIP e2e/trace: no --trace supplied'
  'bash tests/newuidmap/differential/scenarios/s8-e2e-failures.sh'
)

TAB=$'\t'

USAGE="usage: $PROG --help
       $PROG [--source DIR] [--reference EXE] [--cc CMD] [--work DIR]
       $PROG --fixtures [--work DIR]
       $PROG --rows --source DIR [--reference EXE] [--cc CMD] [--work DIR]
       $PROG --rows --reference EXE [--work DIR]
       $PROG --controls --source DIR [--cc CMD] [--work DIR]
       $PROG --docs [--work DIR]
       $PROG --e2e-fixtures [--work DIR]
       $PROG --e2e --source DIR [--trace EXE] [--cc CMD] [--work DIR]

  With no mode, every group whose inputs are available runs in this order: the
  fixtures group always; the rows group when --source or --reference is given;
  the controls group when --source is given; the docs group always.

  --fixtures       validate the tracked conversion and formatting fixture corpus
  --rows           compare conversion and formatting observations with the
                   tracked expected rows
  --controls       apply the expected-side mutations to temporary copies and
                   require each to fail exactly the case it names (requires
                   --source)
  --docs           check that docs/planning/newuidmap-differential.md records
                   the harness's commands, fixture files and control case ids
  --e2e-fixtures   validate the tracked end-to-end corpus and trace
  --e2e            compare the end-to-end byte observations with the tracked
                   trace (requires --source)
  --trace EXE      executable that prints the live trace protocol; valid only
                   with --e2e and required to equal the tracked trace
  --source DIR     shadow-utils source tree at the pinned commit
  --reference EXE  executable that prints the observation protocol; not valid
                   with --controls, which compares the adapter's own
                   observations
  --cc CMD         C compiler command for the adapter (default: cc); requires
                   --source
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
TRACE_ARG=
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
    --controls)
      [ -z "$MODE" ] || die_usage "duplicate mode: $1"
      MODE=controls
      shift
      ;;
    --docs)
      [ -z "$MODE" ] || die_usage "duplicate mode: $1"
      MODE=docs
      shift
      ;;
    --e2e-fixtures)
      [ -z "$MODE" ] || die_usage "duplicate mode: $1"
      MODE=e2e-fixtures
      shift
      ;;
    --e2e)
      [ -z "$MODE" ] || die_usage "duplicate mode: $1"
      MODE=e2e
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
    --trace)
      [ "$#" -ge 2 ] || die_usage "option --trace requires an executable"
      TRACE_ARG=$2
      shift 2
      ;;
    --trace=*)
      TRACE_ARG=${1#--trace=}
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
  MODE=all
fi

if [ -n "$TRACE_ARG" ] && [ "$MODE" != e2e ] && [ "$MODE" != e2e-fixtures ]; then
  die_usage "--trace requires --e2e"
fi

if [ "$MODE" = docs ]; then
  if [ -n "$SOURCE_ARG" ]; then
    die_usage "--source is not valid with --docs"
  fi
  if [ -n "$REFERENCE_ARG" ]; then
    die_usage "--reference is not valid with --docs"
  fi
  if [ -n "$CC_ARG" ]; then
    die_usage "--cc is not valid with --docs"
  fi
elif [ "$MODE" = rows ]; then
  if [ -z "$SOURCE_ARG" ] && [ -z "$REFERENCE_ARG" ]; then
    die_usage "--rows requires --source or --reference"
  fi
  if [ -n "$CC_ARG" ] && [ -z "$SOURCE_ARG" ]; then
    die_usage "--cc requires --source"
  fi
elif [ "$MODE" = controls ]; then
  if [ -z "$SOURCE_ARG" ]; then
    die_usage "--controls requires --source"
  fi
  if [ -n "$REFERENCE_ARG" ]; then
    die_usage "--reference is not valid with --controls"
  fi
elif [ "$MODE" = e2e-fixtures ]; then
  if [ -n "$SOURCE_ARG" ]; then
    die_usage "--source is not valid with --e2e-fixtures"
  fi
  if [ -n "$REFERENCE_ARG" ]; then
    die_usage "--reference is not valid with --e2e-fixtures"
  fi
  if [ -n "$CC_ARG" ]; then
    die_usage "--cc is not valid with --e2e-fixtures"
  fi
  if [ -n "$TRACE_ARG" ]; then
    die_usage "--trace is not valid with --e2e-fixtures"
  fi
elif [ "$MODE" = e2e ]; then
  if [ -z "$SOURCE_ARG" ]; then
    die_usage "--e2e requires --source"
  fi
  if [ -n "$REFERENCE_ARG" ]; then
    die_usage "--reference is not valid with --e2e"
  fi
elif [ "$MODE" = all ]; then
  if [ -n "$CC_ARG" ] && [ -z "$SOURCE_ARG" ]; then
    die_usage "--cc requires --source"
  fi
else
  if [ -n "$SOURCE_ARG" ] || [ -n "$REFERENCE_ARG" ] || [ -n "$CC_ARG" ]; then
    die_usage "--source, --reference and --cc are not valid with --fixtures"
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


# A tracked fixture file must be present and readable before a check reads it.
# A missing or unreadable file is a setup error, not a failed row: the
# diagnostic goes to stderr and the harness exits 2 without a row or summary.
require_fixture() { # REL
  local file=$ROOT/$1
  if [ ! -f "$file" ] || [ ! -r "$file" ]; then
    setup_error "cannot read fixture file: $1"
  fi
}

check_schema_conversion_cases() {
  local rel=$CONV_CASES_REL file=$ROOT/$CONV_CASES_REL
  local line n=0 id field
  require_fixture "$rel"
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
  require_fixture "$rel"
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
  require_fixture "$rel"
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
  require_fixture "$rel"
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
  require_fixture "$CONV_CASES_REL"
  require_fixture "$CONV_EXPECTED_REL"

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
  require_fixture "$FMT_CASES_REL"
  require_fixture "$FMT_EXPECTED_REL"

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
  require_fixture "$CONV_CASES_REL"
  require_fixture "$CONV_EXPECTED_REL"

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
  require_fixture "$FMT_CASES_REL"
  require_fixture "$FMT_EXPECTED_REL"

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
    require_fixture "$rel"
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
  require_fixture "$CONV_CASES_REL"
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
  require_fixture "$FMT_CASES_REL"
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
    require_fixture "$rel"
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
  local row=$1 check=$2 detail status
  detail=$("$check")
  status=$?
  if [ "$status" -eq 0 ]; then
    row_pass "$row"
  elif [ "$status" -eq 2 ]; then
    # The check ran in a subshell, so its setup error did not leave the
    # script; repeat the exit here without printing a row or the summary.
    exit 2
  else
    [ -n "$detail" ] || detail="check failed"
    row_fail "$row" "$detail"
  fi
}

# --- --docs: the reader-facing page --------------------------------------

check_docs_tokens() {
  local rel=$DOCS_REL file=$ROOT/$DOCS_REL token

  if [ ! -f "$file" ] || [ ! -r "$file" ]; then
    printf 'cannot read %s' "$rel"
    return 1
  fi
  for token in "${DOCS_TOKENS[@]}"; do
    if ! grep -F -q -- "$token" "$file"; then
      printf 'missing token in %s: %s' "$rel" "$token"
      return 1
    fi
  done
  return 0
}

run_docs() {
  run_check docs/tokens check_docs_tokens
}

# --- --fixtures: the tracked corpus --------------------------------------

run_fixtures() {
  local rel

  # The whole corpus is validated before the first row is printed, so an
  # unreadable tracked file exits 2 with nothing on stdout.  The open probe
  # catches a file that passes the access checks but cannot be opened.
  for rel in "${FIXTURE_RELS[@]}"; do
    require_fixture "$rel"
    { : <"$ROOT/$rel"; } 2>/dev/null || setup_error "cannot read fixture file: $rel"
  done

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
ADAPTER_BUILT=0
EXPECTED_LOADED=0

declare -A EXP_STATUS=() EXP_UPPER=() EXP_LOWER=() EXP_COUNT=() EXP_FIELD=()
declare -A EXP_HEX=() EXP_BUF=()
declare -a CONV_ORDER=() FMT_ORDER=()
declare -A OBS_STATUS=() OBS_UPPER=() OBS_LOWER=() OBS_COUNT=() OBS_FIELD=()
declare -A OBS_HEX=() OBS_BUF=()

COMPARE_QUIET=0
COMPARE_TOTAL=0
COMPARE_PASSES=0
COMPARE_STATUS=0
declare -a COMPARE_FAILED_IDS=() COMPARE_PASSED_IDS=()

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

  [ "$ADAPTER_BUILT" -eq 0 ] || return 0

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
  ADAPTER_BUILT=1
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

check_profile() {
  local prof bits
  prof=$("$ADAPTER" profile 2>&1) || setup_error "adapter profile failed: $prof"
  case $prof in
    profile"$TAB"*) bits=${prof#*"$TAB"} ;;
    *) setup_error "adapter profile: unparseable output: $prof" ;;
  esac
  if [ "$bits" != "64" ]; then
    setup_error "profile/ulong-64: expected 64, observed $bits"
  fi
}

run_profile() {
  check_profile
  row_pass profile/ulong-64
}

reset_expected() {
  EXPECTED_LOADED=0
  EXP_STATUS=()
  EXP_UPPER=()
  EXP_LOWER=()
  EXP_COUNT=()
  EXP_FIELD=()
  EXP_HEX=()
  EXP_BUF=()
  CONV_ORDER=()
  FMT_ORDER=()
}

# Open a file a check is about to read.  FILE is the path actually opened; REL
# is the name the diagnostic prints, which for the tracked corpus is the
# root-relative path and for a control's temporary copy is that copy's path.
require_readable_file() { # FILE REL
  if [ ! -f "$1" ] || [ ! -r "$1" ]; then
    setup_error "cannot read fixture file: $2"
  fi
  { : <"$1"; } 2>/dev/null || setup_error "cannot read fixture file: $2"
}

load_expected_files() {
  local conv_file=$1 fmt_file=$2 line n=0 id conv_rel fmt_rel

  conv_rel=${conv_file#"$ROOT"/}
  require_readable_file "$conv_file" "$conv_rel"
  n=0
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    [ "$n" -eq 1 ] && continue
    split_tabs "$line"
    [ "${#FIELDS[@]}" -eq 6 ] ||
      setup_error "malformed expected row in $conv_file"
    id=${FIELDS[0]}
    CONV_ORDER+=("$id")
    EXP_STATUS[$id]=${FIELDS[1]}
    EXP_UPPER[$id]=${FIELDS[2]}
    EXP_LOWER[$id]=${FIELDS[3]}
    EXP_COUNT[$id]=${FIELDS[4]}
    EXP_FIELD[$id]=${FIELDS[5]}
  done < "$conv_file"

  fmt_rel=${fmt_file#"$ROOT"/}
  require_readable_file "$fmt_file" "$fmt_rel"
  n=0
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    [ "$n" -eq 1 ] && continue
    split_tabs "$line"
    [ "${#FIELDS[@]}" -eq 3 ] ||
      setup_error "malformed expected row in $fmt_file"
    id=${FIELDS[0]}
    FMT_ORDER+=("$id")
    EXP_HEX[$id]=${FIELDS[1]}
    EXP_BUF[$id]=${FIELDS[2]}
  done < "$fmt_file"

  EXPECTED_LOADED=1
  return 0
}

load_expected() {
  [ "$EXPECTED_LOADED" -eq 1 ] && return 0
  load_expected_files "$ROOT/$CONV_EXPECTED_REL" "$ROOT/$FMT_EXPECTED_REL"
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

compare_result() {
  local status=$1 id=$2 detail=${3-}

  COMPARE_TOTAL=$((COMPARE_TOTAL + 1))
  if [ "$status" = pass ]; then
    COMPARE_PASSES=$((COMPARE_PASSES + 1))
    COMPARE_PASSED_IDS+=("$id")
    [ "$COMPARE_QUIET" -eq 1 ] || row_pass "$id"
  else
    COMPARE_FAILED_IDS+=("$id")
    [ "$COMPARE_QUIET" -eq 1 ] || row_fail "$id" "$detail"
  fi
}

reset_compare() {
  COMPARE_TOTAL=0
  COMPARE_PASSES=0
  COMPARE_STATUS=0
  COMPARE_FAILED_IDS=()
  COMPARE_PASSED_IDS=()
}

compare_conv() {
  local prefix=$1 missing=$2 id field exp obs bad
  for id in "${CONV_ORDER[@]}"; do
    if [ -z "${OBS_STATUS[$id]+set}" ]; then
      compare_result fail "$prefix/$id" "$missing"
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
        compare_result fail "$prefix/$id" "expected $field $exp, observed $obs"
        break
      fi
    done
    [ -n "$bad" ] || compare_result pass "$prefix/$id"
  done
}

compare_fmt() {
  local prefix=$1 missing=$2 id
  for id in "${FMT_ORDER[@]}"; do
    if [ -z "${OBS_HEX[$id]+set}" ]; then
      compare_result fail "$prefix/$id" "$missing"
      continue
    fi
    if [ "${EXP_HEX[$id]}" != "${OBS_HEX[$id]}" ]; then
      compare_result fail "$prefix/$id" \
        "expected bytes ${EXP_HEX[$id]}, observed ${OBS_HEX[$id]}"
      continue
    fi
    if [ "${EXP_BUF[$id]}" != "${OBS_BUF[$id]}" ]; then
      compare_result fail "$prefix/$id" \
        "expected bufsize ${EXP_BUF[$id]}, observed ${OBS_BUF[$id]}"
      continue
    fi
    compare_result pass "$prefix/$id"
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

# --- --controls: expected-side mutation controls ------------------------

# Count the lines of FILE whose complete text equals LINE.
exact_line_count() {
  awk -v line="$2" '$0 == line { n++ } END { print n + 0 }' "$1"
}

expected_digest() {
  sha256sum -- "$ROOT/$CONV_EXPECTED_REL" "$ROOT/$FMT_EXPECTED_REL"
}

# Compare the adapter observations captured for the control run against the
# expected rows in CONV_FILE and FMT_FILE.  No rows are printed and the global
# counters are untouched; the outcome is in the COMPARE_* arrays.
compare_expected_files() {
  reset_expected
  load_expected_files "$1" "$2"
  COMPARE_QUIET=1
  reset_compare
  compare_conv conv "adapter reported no row"
  compare_fmt fmt "adapter reported no row"
  COMPARE_QUIET=0
  if [ "${#COMPARE_FAILED_IDS[@]}" -eq 0 ]; then
    COMPARE_STATUS=0
  else
    COMPARE_STATUS=1
  fi
}

run_control() { # NAME REL CASE_ID ORIGINAL MUTATED REQUIRED_ID
  local name=$1 rel=$2 case_id=$3 original=$4 mutated=$5 required=$6
  local dir target tmp
  local conv_file fmt_file detail
  local lines_before lines_after old_before new_before old_after new_after
  local expected_total found passed_required id
  local -a missing=() unexpected=()

  if [[ $original != "$case_id"$'\t'* ]]; then
    row_fail "control/$name" "original literal does not begin with case id $case_id"
    return
  fi

  dir=$WORK/controls/$name
  conv_file=$dir/conversion.expected.tsv
  fmt_file=$dir/formatting.expected.tsv

  if ! mkdir -p -- "$dir"; then
    row_fail "control/$name" "cannot create $dir"
    return
  fi
  if ! cp -- "$ROOT/$CONV_EXPECTED_REL" "$conv_file"; then
    row_fail "control/$name" "cannot copy $CONV_EXPECTED_REL"
    return
  fi
  if ! cp -- "$ROOT/$FMT_EXPECTED_REL" "$fmt_file"; then
    row_fail "control/$name" "cannot copy $FMT_EXPECTED_REL"
    return
  fi

  compare_expected_files "$conv_file" "$fmt_file"
  expected_total=$(( ${#CONV_ORDER[@]} + ${#FMT_ORDER[@]} ))
  if [ "${#COMPARE_FAILED_IDS[@]}" -ne 0 ] ||
     [ "$COMPARE_TOTAL" -ne "$expected_total" ] ||
     [ "$COMPARE_PASSES" -ne "$expected_total" ] ||
     [ "$COMPARE_STATUS" -ne 0 ]; then
    detail="unmutated expected copy did not compare green"
    detail+=" (${COMPARE_PASSES}/${expected_total} rows passed"
    detail+=", ${#COMPARE_FAILED_IDS[@]} failed"
    if [ "${#COMPARE_FAILED_IDS[@]}" -gt 0 ]; then
      detail+=": ${COMPARE_FAILED_IDS[*]}"
    fi
    detail+=")"
    row_fail "control/$name" "$detail"
    return
  fi

  target=$dir/$(basename -- "$rel")
  lines_before=$(wc -l < "$target")
  old_before=$(exact_line_count "$target" "$original")
  new_before=$(exact_line_count "$target" "$mutated")
  if [ "$old_before" -ne 1 ]; then
    row_fail "control/$name" \
      "original literal occurs $old_before times in $(basename -- "$rel"), expected exactly 1"
    return
  fi
  if [ "$new_before" -ne 0 ]; then
    row_fail "control/$name" \
      "mutated literal already occurs $new_before times in $(basename -- "$rel"), expected 0"
    return
  fi

  tmp=$target.mut
  if ! awk -v old="$original" -v new="$mutated" '
      $0 == old { print new; n++; next }
      { print }
      END { exit (n == 1 ? 0 : 3) }
    ' "$target" > "$tmp"; then
    rm -f -- "$tmp"
    row_fail "control/$name" \
      "mutation did not rewrite exactly one line in $(basename -- "$rel")"
    return
  fi
  lines_after=$(wc -l < "$tmp")
  old_after=$(exact_line_count "$tmp" "$original")
  new_after=$(exact_line_count "$tmp" "$mutated")
  if [ "$old_after" -ne 0 ] || [ "$new_after" -ne 1 ] ||
     [ "$lines_after" -ne "$lines_before" ]; then
    rm -f -- "$tmp"
    row_fail "control/$name" \
      "mutation verification failed: original $old_after, mutated $new_after, lines $lines_after/$lines_before"
    return
  fi
  if ! mv -- "$tmp" "$target"; then
    rm -f -- "$tmp"
    row_fail "control/$name" "cannot replace the mutated copy"
    return
  fi

  compare_expected_files "$conv_file" "$fmt_file"
  expected_total=$(( ${#CONV_ORDER[@]} + ${#FMT_ORDER[@]} ))

  found=0
  passed_required=0
  for id in "${COMPARE_FAILED_IDS[@]}"; do
    [ "$id" = "$required" ] && found=1
  done
  for id in "${COMPARE_PASSED_IDS[@]}"; do
    [ "$id" = "$required" ] && passed_required=1
  done
  for id in "${COMPARE_FAILED_IDS[@]}"; do
    [ "$id" = "$required" ] || unexpected+=("$id")
  done
  if [ "$found" -eq 0 ]; then
    missing+=("$required")
  fi

  if [ "${#missing[@]}" -eq 0 ] &&
     [ "${#unexpected[@]}" -eq 0 ] &&
     [ "$found" -eq 1 ] &&
     [ "$passed_required" -eq 0 ] &&
     [ "${#COMPARE_FAILED_IDS[@]}" -eq 1 ] &&
     [ "$COMPARE_TOTAL" -eq "$expected_total" ] &&
     [ "$COMPARE_STATUS" -eq 1 ]; then
    row_pass "control/$name"
    return
  fi

  detail="missing ids: "
  if [ "${#missing[@]}" -gt 0 ]; then
    detail+="${missing[*]}"
  else
    detail+="<none>"
  fi
  detail+="; unexpected ids: "
  if [ "${#unexpected[@]}" -gt 0 ]; then
    detail+="${unexpected[*]}"
  else
    detail+="<none>"
  fi
  detail+="; observed failure rows: ${#COMPARE_FAILED_IDS[@]}"
  if [ "${#COMPARE_FAILED_IDS[@]}" -gt 0 ]; then
    detail+=" (${COMPARE_FAILED_IDS[*]})"
  fi
  row_fail "control/$name" "$detail"
}

run_controls() {
  local digest_before digest_after sites_detail

  if ! digest_before=$(expected_digest); then
    setup_error "cannot hash the tracked expected files before the control run"
  fi

  setup_adapter
  if ! sites_detail=$(check_adapter_sites); then
    printf '%s: adapter/sites: %s\n' "$PROG" "$sites_detail" >&2
    exit 2
  fi
  check_profile

  load_expected
  reset_obs
  "$ADAPTER" conv "$ROOT/$CONV_CASES_REL" > "$WORK/conv.obs" 2>&1 ||
    setup_error "adapter conv failed"
  parse_obs "$WORK/conv.obs" conv
  "$ADAPTER" fmt "$ROOT/$FMT_CASES_REL" > "$WORK/fmt.obs" 2>&1 ||
    setup_error "adapter fmt failed"
  parse_obs "$WORK/fmt.obs" fmt

  run_control swap-columns "$FMT_EXPECTED_REL" fmt-distinct \
    $'fmt-distinct\t31323334352036373820390a\t67' \
    $'fmt-distinct\t36373820313233343520390a\t67' \
    fmt/fmt-distinct

  run_control weakened-count "$CONV_EXPECTED_REL" conv-count-zero \
    $'conv-count-zero\terr\t-\t-\t-\tcount' \
    $'conv-count-zero\tok\t1000\t0\t0\t-' \
    conv/conv-count-zero

  run_control altered-bound "$CONV_EXPECTED_REL" conv-upper-max \
    $'conv-upper-max\terr\t-\t-\t-\tupper' \
    $'conv-upper-max\tok\t4294967295\t0\t1\t-' \
    conv/conv-upper-max

  if ! digest_after=$(expected_digest); then
    setup_error "cannot hash the tracked expected files after the control run"
  fi
  if [ "$digest_before" != "$digest_after" ]; then
    setup_error "a tracked expected file changed during the control run"
  fi
}

# --- --e2e-fixtures: the tracked end-to-end corpus and trace -------------

declare -a E2E_CASE_IDS=()
declare -A E2E_CASE_RANGES=()
declare -A E2E_CASE_KNOWN=()

# Load the cases file into E2E_CASE_IDS (case groups in file order, taken from
# the well-formed four-field rows), E2E_CASE_RANGES (well-formed rows per case)
# and E2E_CASE_KNOWN (every case id the file mentions). A row with a different
# field count is the schema check's to report; it contributes no row to the
# extent but still names its case, so one malformed row changes only that row.
load_e2e_cases() {
  local line n=0 id previous=
  E2E_CASE_IDS=()
  E2E_CASE_RANGES=()
  E2E_CASE_KNOWN=()
  require_fixture "$E2E_CASES_REL"
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    [ "$n" -eq 1 ] && continue
    split_tabs "$line"
    id=${FIELDS[0]}
    [ -n "$id" ] || continue
    E2E_CASE_KNOWN[$id]=1
    [ "${#FIELDS[@]}" -eq 4 ] || continue
    if [ "$id" != "$previous" ]; then
      E2E_CASE_IDS+=("$id")
      previous=$id
    fi
    E2E_CASE_RANGES[$id]=$(( ${E2E_CASE_RANGES[$id]:-0} + 1 ))
  done < "$ROOT/$E2E_CASES_REL"
}

# The end-of-file shape shared by the two e2e fixtures: nonempty, LF-only,
# exactly one trailing newline and no blank line. Return 1 with a diagnostic
# naming REL and CHECK.
check_e2e_file_bytes() { # REL CHECK
  local rel=$1 check=$2 file=$ROOT/$1 size last penultimate

  size=$(wc -c < "$file")
  if [ "$size" -eq 0 ]; then
    printf '%s: %s: case <header>: empty fixture file\n' "$rel" "$check"
    return 1
  fi
  last=$(tail -c 1 -- "$file" | od -An -tu1 | tr -d ' \n')
  if [ "$last" != "10" ]; then
    printf '%s: %s: case <last line>: file does not end with a newline\n' "$rel" "$check"
    return 1
  fi
  if [ "$size" -ge 2 ]; then
    penultimate=$(tail -c 2 -- "$file" | head -c 1 | od -An -tu1 | tr -d ' \n')
    if [ "$penultimate" = "10" ]; then
      printf '%s: %s: case <last line>: file ends with a blank line\n' "$rel" "$check"
      return 1
    fi
  fi
  return 0
}

check_e2e_cases_schema() {
  local rel=$E2E_CASES_REL file=$ROOT/$E2E_CASES_REL
  local line n=0 id field
  require_fixture "$rel"
  check_e2e_file_bytes "$rel" schema-e2e-cases || return 1
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    if [ "$n" -eq 1 ]; then
      if [ "$line" != $'case\tupper\tlower\tcount' ]; then
        printf '%s: schema-e2e-cases: case <header>: expected header case<TAB>upper<TAB>lower<TAB>count\n' "$rel"
        return 1
      fi
      continue
    fi
    if [[ $line == *$'\r'* ]]; then
      printf '%s: schema-e2e-cases: case <line %d>: carriage return is not permitted\n' "$rel" "$n"
      return 1
    fi
    split_tabs "$line"
    id=${FIELDS[0]}
    [ -n "$id" ] || id="<line $n>"
    if [ "${#FIELDS[@]}" -ne 4 ]; then
      printf '%s: schema-e2e-cases: case %s: expected 4 fields, found %d\n' "$rel" "$id" "${#FIELDS[@]}"
      return 1
    fi
    for field in "${FIELDS[@]}"; do
      case $field in
        *\"*|*\'*)
          printf '%s: schema-e2e-cases: case %s: quoted field is not permitted\n' "$rel" "$id"
          return 1
          ;;
      esac
      if [[ $field == ' '* ]]; then
        printf '%s: schema-e2e-cases: case %s: field begins with a space\n' "$rel" "$id"
        return 1
      fi
      if [[ $field == *' ' ]]; then
        printf '%s: schema-e2e-cases: case %s: field ends with a space\n' "$rel" "$id"
        return 1
      fi
    done
  done < "$file"
  return 0
}

check_e2e_cases_ids() {
  local rel=$E2E_CASES_REL file=$ROOT/$E2E_CASES_REL
  local line n=0 id previous= last_group= groups=0
  local -A seen=()
  require_fixture "$rel"
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    [ "$n" -eq 1 ] && continue
    split_tabs "$line"
    [ "${#FIELDS[@]}" -eq 4 ] || continue
    id=${FIELDS[0]}
    if [ -z "$id" ]; then
      printf '%s: ids-e2e-cases: case <line %d>: empty case id\n' "$rel" "$n"
      return 1
    fi
    if [[ ! $id =~ ^e2e-[a-z0-9-]+$ ]]; then
      printf '%s: ids-e2e-cases: case %s: case id must match ^e2e-[a-z0-9-]+\$\n' "$rel" "$id"
      return 1
    fi
    if [ "$id" != "$previous" ]; then
      if [ -n "${seen[$id]+set}" ]; then
        printf '%s: ids-e2e-cases: case %s: case rows are not contiguous or appear twice\n' "$rel" "$id"
        return 1
      fi
      if [ -n "$last_group" ] && ! [[ $last_group < $id ]]; then
        printf '%s: ids-e2e-cases: case %s: case ids are not strictly ascending\n' "$rel" "$id"
        return 1
      fi
      seen[$id]=1
      last_group=$id
      previous=$id
      groups=$((groups + 1))
    fi
  done < "$file"
  if [ "$groups" -eq 0 ]; then
    printf '%s: ids-e2e-cases: case <whole-file>: the cases file names no case\n' "$rel"
    return 1
  fi
  return 0
}

check_e2e_trace_schema() {
  local rel=$E2E_TRACE_REL file=$ROOT/$E2E_TRACE_REL
  local line n=0 record id outcome bytes length bufsize fd
  require_fixture "$rel"
  check_e2e_file_bytes "$rel" schema-e2e-trace || return 1
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    if [ "$n" -eq 1 ]; then
      if [ "$line" != $'record\tcase\toutcome\tbytes\tlength\tbufsize\tfd' ]; then
        printf '%s: schema-e2e-trace: case <header>: expected header record<TAB>case<TAB>outcome<TAB>bytes<TAB>length<TAB>bufsize<TAB>fd\n' "$rel"
        return 1
      fi
      continue
    fi
    if [[ $line == *$'\r'* ]]; then
      printf '%s: schema-e2e-trace: case <line %d>: carriage return is not permitted\n' "$rel" "$n"
      return 1
    fi
    split_tabs "$line"
    if [ "${#FIELDS[@]}" -ne 7 ]; then
      printf '%s: schema-e2e-trace: case <line %d>: expected 7 fields, found %d\n' "$rel" "$n" "${#FIELDS[@]}"
      return 1
    fi
    record=${FIELDS[0]}
    id=${FIELDS[1]}
    outcome=${FIELDS[2]}
    bytes=${FIELDS[3]}
    length=${FIELDS[4]}
    bufsize=${FIELDS[5]}
    fd=${FIELDS[6]}
    [ -n "$id" ] || { printf '%s: schema-e2e-trace: case <line %d>: empty case id\n' "$rel" "$n"; return 1; }
    case $record in
      request|alloc|write) ;;
      *)
        printf '%s: schema-e2e-trace: case %s: record must be request, alloc or write: %s\n' "$rel" "$id" "$record"
        return 1
        ;;
    esac
    case $outcome in
      ok|rejected|allocFailure|writeError|boundary-mismatch) ;;
      *)
        printf '%s: schema-e2e-trace: case %s: unpermitted outcome: %s\n' "$rel" "$id" "$outcome"
        return 1
        ;;
    esac
    if [ "$bytes" != "-" ] && [[ ! $bytes =~ ^([0-9a-f]{2})+$ ]]; then
      printf '%s: schema-e2e-trace: case %s: bytes must be even-length lowercase hex or '-'\n' "$rel" "$id"
      return 1
    fi
    if [ "$length" != "-" ] && [[ ! $length =~ ^[0-9]+$ ]]; then
      printf '%s: schema-e2e-trace: case %s: length must be decimal or '-'\n' "$rel" "$id"
      return 1
    fi
    if [ "$bufsize" != "-" ] && [[ ! $bufsize =~ ^[0-9]+$ ]]; then
      printf '%s: schema-e2e-trace: case %s: bufsize must be decimal or '-'\n' "$rel" "$id"
      return 1
    fi
    if [ "$fd" != "-" ] && [[ ! $fd =~ ^[0-9]+$ ]]; then
      printf '%s: schema-e2e-trace: case %s: fd must be a non-negative decimal or '-'\n' "$rel" "$id"
      return 1
    fi
    if [ "$record" = write ] && [ "$fd" = "-" ]; then
      printf '%s: schema-e2e-trace: case %s: the write record must carry a descriptor\n' "$rel" "$id"
      return 1
    fi
    if [ "$record" != write ] && [ "$fd" != "-" ]; then
      printf '%s: schema-e2e-trace: case %s: only the write record carries a descriptor\n' "$rel" "$id"
      return 1
    fi
  done < "$file"
  return 0
}

check_e2e_trace_coverage() {
  local rel=$E2E_TRACE_REL file=$ROOT/$E2E_TRACE_REL
  local line n=0 rec id outcome i
  local alloc_count=0 write_count=0 alloc_case= write_case=
  local -A req_count=() req_outcome=()
  local -a req_order=()
  require_fixture "$rel"
  load_e2e_cases
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    [ "$n" -eq 1 ] && continue
    split_tabs "$line"
    [ "${#FIELDS[@]}" -eq 7 ] || continue
    rec=${FIELDS[0]}
    id=${FIELDS[1]}
    outcome=${FIELDS[2]}
    case $rec in
      request)
        req_count[$id]=$(( ${req_count[$id]:-0} + 1 ))
        req_outcome[$id]=$outcome
        req_order+=("$id")
        ;;
      alloc)
        alloc_count=$((alloc_count + 1))
        alloc_case=$id
        ;;
      write)
        write_count=$((write_count + 1))
        write_case=$id
        ;;
    esac
  done < "$file"
  for id in "${E2E_CASE_IDS[@]}"; do
    if [ "${req_count[$id]:-0}" -ne 1 ]; then
      printf '%s: coverage-e2e-trace: case %s: found %s request records, expected 1\n' "$rel" "$id" "${req_count[$id]:-0}"
      return 1
    fi
  done
  for id in "${!req_count[@]}"; do
    if [ -z "${E2E_CASE_KNOWN[$id]+set}" ]; then
      printf '%s: coverage-e2e-trace: case %s: request record names no case in the cases file\n' "$rel" "$id"
      return 1
    fi
  done
  if [ "${#req_order[@]}" -eq "${#E2E_CASE_IDS[@]}" ]; then
    for i in "${!E2E_CASE_IDS[@]}"; do
      if [ "${req_order[$i]}" != "${E2E_CASE_IDS[$i]}" ]; then
        printf '%s: coverage-e2e-trace: request records are not in cases-file order at position %d: expected %s, found %s\n' \
          "$rel" "$((i + 1))" "${E2E_CASE_IDS[$i]}" "${req_order[$i]}"
        return 1
      fi
    done
  fi
  if [ "$alloc_count" -ne 1 ]; then
    printf '%s: coverage-e2e-trace: case <alloc>: found %d alloc records, expected 1\n' "$rel" "$alloc_count"
    return 1
  fi
  if [ "$write_count" -ne 1 ]; then
    printf '%s: coverage-e2e-trace: case <write>: found %d write records, expected 1\n' "$rel" "$write_count"
    return 1
  fi
  if [ -z "${E2E_CASE_KNOWN[$alloc_case]+set}" ]; then
    printf '%s: coverage-e2e-trace: case %s: alloc record names no case in the cases file\n' "$rel" "$alloc_case"
    return 1
  fi
  if [ "${req_outcome[$alloc_case]:-}" != ok ]; then
    printf '%s: coverage-e2e-trace: case %s: alloc record names a case whose request record is not ok\n' "$rel" "$alloc_case"
    return 1
  fi
  if [ -z "${E2E_CASE_KNOWN[$write_case]+set}" ]; then
    printf '%s: coverage-e2e-trace: case %s: write record names no case in the cases file\n' "$rel" "$write_case"
    return 1
  fi
  if [ "${req_outcome[$write_case]:-}" != ok ]; then
    printf '%s: coverage-e2e-trace: case %s: write record names a case whose request record is not ok\n' "$rel" "$write_case"
    return 1
  fi
  return 0
}

check_e2e_trace_bytes() {
  local rel=$E2E_TRACE_REL file=$ROOT/$E2E_TRACE_REL
  local line n=0 rec id outcome bytes length expected
  local -A req_hex=()
  require_fixture "$rel"
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    [ "$n" -eq 1 ] && continue
    split_tabs "$line"
    [ "${#FIELDS[@]}" -eq 7 ] || continue
    if [ "${FIELDS[0]}" = request ] && [ "${FIELDS[2]}" = ok ]; then
      req_hex[${FIELDS[1]}]=${FIELDS[3]}
    fi
  done < "$file"
  n=0
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    [ "$n" -eq 1 ] && continue
    split_tabs "$line"
    [ "${#FIELDS[@]}" -eq 7 ] || continue
    rec=${FIELDS[0]}
    id=${FIELDS[1]}
    outcome=${FIELDS[2]}
    bytes=${FIELDS[3]}
    length=${FIELDS[4]}
    case $rec in
      request)
        if [ "$outcome" = ok ]; then
          if [ "$bytes" = "-" ] || [ -z "$bytes" ]; then
            printf '%s: bytes-e2e-trace: case %s: ok request record has no bytes\n' "$rel" "$id"
            return 1
          fi
          if [ "$length" != "$(( ${#bytes} / 2 ))" ]; then
            printf '%s: bytes-e2e-trace: case %s: length %s is not half the hex length %d\n' \
              "$rel" "$id" "$length" "${#bytes}"
            return 1
          fi
          if [ "${FIELDS[5]}" = "-" ]; then
            printf '%s: bytes-e2e-trace: case %s: ok request record has no extent\n' "$rel" "$id"
            return 1
          fi
        elif [ "$outcome" = rejected ]; then
          if [ "$bytes" != "-" ] || [ "$length" != "-" ] ||
             [ "${FIELDS[5]}" != "-" ] || [ "${FIELDS[6]}" != "-" ]; then
            printf '%s: bytes-e2e-trace: case %s: rejected request fields are not all '-'\n' "$rel" "$id"
            return 1
          fi
        fi
        ;;
      write)
        if [ "$outcome" = writeError ] || [ "$outcome" = boundary-mismatch ]; then
          expected=${req_hex[$id]:-}
          if [ -z "$expected" ]; then
            printf '%s: bytes-e2e-trace: case %s: write record has no ok request record to compare with\n' "$rel" "$id"
            return 1
          fi
          if [ "$bytes" != "$expected" ]; then
            printf '%s: bytes-e2e-trace: case %s: write bytes differ from the request record\n' "$rel" "$id"
            return 1
          fi
          if [ "$length" != "$(( ${#bytes} / 2 ))" ]; then
            printf '%s: bytes-e2e-trace: case %s: write length %s is not half the hex length %d\n' \
              "$rel" "$id" "$length" "${#bytes}"
            return 1
          fi
        fi
        ;;
    esac
  done < "$file"
  return 0
}

check_e2e_trace_extent() {
  local rel=$E2E_TRACE_REL file=$ROOT/$E2E_TRACE_REL
  local line n=0 rec id outcome bufsize ranges expected
  require_fixture "$rel"
  load_e2e_cases
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    [ "$n" -eq 1 ] && continue
    split_tabs "$line"
    [ "${#FIELDS[@]}" -eq 7 ] || continue
    rec=${FIELDS[0]}
    id=${FIELDS[1]}
    outcome=${FIELDS[2]}
    bufsize=${FIELDS[5]}
    [ -n "${E2E_CASE_RANGES[$id]:-}" ] || continue
    case $rec in
      request) [ "$outcome" = ok ] || continue ;;
      alloc|write) ;;
      *) continue ;;
    esac
    ranges=${E2E_CASE_RANGES[$id]}
    expected=$(( 66 * ranges + 1 ))
    if [ "$bufsize" != "$expected" ]; then
      printf '%s: extent-e2e-trace: case %s: %s extent %s, expected %d for %d row(s)\n' \
        "$rel" "$id" "$rec" "$bufsize" "$expected" "$ranges"
      return 1
    fi
  done < "$file"
  return 0
}

check_e2e_trace_failures() {
  local rel=$E2E_TRACE_REL file=$ROOT/$E2E_TRACE_REL
  local line n=0 rec id outcome bytes length bufsize fd
  require_fixture "$rel"
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    [ "$n" -eq 1 ] && continue
    split_tabs "$line"
    [ "${#FIELDS[@]}" -eq 7 ] || continue
    rec=${FIELDS[0]}
    id=${FIELDS[1]}
    outcome=${FIELDS[2]}
    bytes=${FIELDS[3]}
    length=${FIELDS[4]}
    bufsize=${FIELDS[5]}
    fd=${FIELDS[6]}
    case $rec in
      request)
        case $outcome in
          ok) ;;
          rejected)
            if [ "$bytes" != "-" ] || [ "$length" != "-" ] ||
               [ "$bufsize" != "-" ] || [ "$fd" != "-" ]; then
              printf '%s: failures-e2e-trace: case %s: rejected request fields are not all '-'\n' "$rel" "$id"
              return 1
            fi
            ;;
          *)
            printf '%s: failures-e2e-trace: case %s: request outcome %s, expected ok or rejected\n' "$rel" "$id" "$outcome"
            return 1
            ;;
        esac
        ;;
      alloc)
        if [ "$outcome" != allocFailure ]; then
          printf '%s: failures-e2e-trace: case %s: alloc outcome %s, expected allocFailure\n' "$rel" "$id" "$outcome"
          return 1
        fi
        if [ "$bytes" != "-" ] || [ "$length" != "-" ] ||
           [ "$bufsize" = "-" ] || [ "$fd" != "-" ]; then
          printf '%s: failures-e2e-trace: case %s: alloc record must carry an extent and no bytes or descriptor\n' "$rel" "$id"
          return 1
        fi
        ;;
      write)
        if [ "$outcome" != writeError ]; then
          printf '%s: failures-e2e-trace: case %s: write outcome %s, expected writeError\n' "$rel" "$id" "$outcome"
          return 1
        fi
        if [ "$bytes" = "-" ] || [ "$length" = "-" ] ||
           [ "$bufsize" = "-" ] || [ "$fd" = "-" ]; then
          printf '%s: failures-e2e-trace: case %s: write record must carry bytes, a length, an extent and a descriptor\n' "$rel" "$id"
          return 1
        fi
        ;;
    esac
  done < "$file"
  return 0
}

run_e2e_fixtures() {
  local rel

  # Both fixtures are validated before the first row is printed, so an
  # unreadable file exits 2 with nothing on stdout. A malformed row is a
  # failed row of its schema check, not a setup error.
  for rel in "$E2E_CASES_REL" "$E2E_TRACE_REL"; do
    require_fixture "$rel"
    { : <"$ROOT/$rel"; } 2>/dev/null || setup_error "cannot read fixture file: $rel"
  done

  run_check e2e/cases-schema check_e2e_cases_schema
  run_check e2e/cases-ids check_e2e_cases_ids
  run_check e2e/trace-schema check_e2e_trace_schema
  run_check e2e/trace-coverage check_e2e_trace_coverage
  run_check e2e/trace-bytes check_e2e_trace_bytes
  run_check e2e/trace-extent check_e2e_trace_extent
  run_check e2e/trace-failures check_e2e_trace_failures
}

# --- --e2e: the end-to-end byte comparison ------------------------------

E2E_DRIVER=$WORK/e2e
E2E_BUILT=0

declare -a E2E_TRACE_CASES=()
declare -A E2E_TRACE_OUTCOME=() E2E_TRACE_HEX=() E2E_TRACE_LEN=()
declare -A E2E_TRACE_BUF=()
E2E_TRACE_ALLOC_CASE=
E2E_TRACE_ALLOC_OUTCOME=
E2E_TRACE_ALLOC_BUF=
E2E_TRACE_WRITE_CASE=
E2E_TRACE_WRITE_OUTCOME=
E2E_TRACE_WRITE_HEX=
E2E_TRACE_WRITE_LEN=
E2E_TRACE_WRITE_BUF=

declare -A E2E_OBS_OUTCOME=() E2E_OBS_HEX=() E2E_OBS_LEN=()
declare -A E2E_OBS_BUF=()

# Read the tracked trace into E2E_TRACE_*: the request cases in file order,
# their reported outcome, bytes, length and extent, and the case ids the alloc
# and write records name. A line that is not a seven-field record is skipped;
# the fixtures group reports it.
load_e2e_trace() {
  local line n=0 rec id

  E2E_TRACE_CASES=()
  E2E_TRACE_OUTCOME=()
  E2E_TRACE_HEX=()
  E2E_TRACE_LEN=()
  E2E_TRACE_BUF=()
  E2E_TRACE_ALLOC_CASE=
  E2E_TRACE_ALLOC_OUTCOME=
  E2E_TRACE_ALLOC_BUF=
  E2E_TRACE_WRITE_CASE=
  E2E_TRACE_WRITE_OUTCOME=
  E2E_TRACE_WRITE_HEX=
  E2E_TRACE_WRITE_LEN=
  E2E_TRACE_WRITE_BUF=
  require_fixture "$E2E_TRACE_REL"
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    [ "$n" -eq 1 ] && continue
    split_tabs "$line"
    [ "${#FIELDS[@]}" -eq 7 ] || continue
    rec=${FIELDS[0]}
    id=${FIELDS[1]}
    case $rec in
      request)
        E2E_TRACE_CASES+=("$id")
        E2E_TRACE_OUTCOME[$id]=${FIELDS[2]}
        E2E_TRACE_HEX[$id]=${FIELDS[3]}
        E2E_TRACE_LEN[$id]=${FIELDS[4]}
        E2E_TRACE_BUF[$id]=${FIELDS[5]}
        ;;
      alloc)
        E2E_TRACE_ALLOC_CASE=$id
        E2E_TRACE_ALLOC_OUTCOME=${FIELDS[2]}
        E2E_TRACE_ALLOC_BUF=${FIELDS[5]}
        ;;
      write)
        E2E_TRACE_WRITE_CASE=$id
        E2E_TRACE_WRITE_OUTCOME=${FIELDS[2]}
        E2E_TRACE_WRITE_HEX=${FIELDS[3]}
        E2E_TRACE_WRITE_LEN=${FIELDS[4]}
        E2E_TRACE_WRITE_BUF=${FIELDS[5]}
        ;;
    esac
  done < "$ROOT/$E2E_TRACE_REL"
}

E2E_CC=()
E2E_CC_READY=0

# Establish the compiler command and the generated headers the driver needs.
# The pinned-tree check runs once, before any driver is built.
setup_e2e_toolchain() {
  local out

  [ "$E2E_CC_READY" -eq 0 ] || return 0

  E2E_CC=(cc)
  if [ -n "$CC_ARG" ]; then
    read -r -a E2E_CC <<< "$CC_ARG"
    [ "${#E2E_CC[@]}" -gt 0 ] || setup_error "--cc: empty compiler command"
  fi

  if ! out=$(bash "$ROOT/tools/newuidmap_source_pin.sh" --check \
      --source "$SOURCE_ARG" 2>&1); then
    [ -n "$out" ] && printf '%s\n' "$out" >&2
    exit 2
  fi

  printf '%s\n' '/* generated for the differential e2e driver: no configuration macros */' \
    > "$WORK/config.h" ||
    setup_error "cannot write $WORK/config.h"

  printf '%s\n' \
    '#ifndef NEWUIDMAP_E2E_PROTO_H' \
    '#define NEWUIDMAP_E2E_PROTO_H' \
    '' \
    '#include <stddef.h>' \
    '' \
    '#define _(String) (String)' \
    '' \
    'int write_full(int fd, const void *buf, size_t count);' \
    '' \
    '#endif' \
    > "$WORK/proto.h" ||
    setup_error "cannot write $WORK/proto.h"

  E2E_CC_READY=1
}

# Compile the observation driver against IDMAPPING in place of the supplied
# tree's lib/idmapping.c, with any extra compiler flags. A build failure is a
# setup error.
e2e_compile() { # OUT IDMAPPING [EXTRA...]
  local driver_out=$1 idmap=$2
  shift 2
  local out

  if ! out=$("${E2E_CC[@]}" -std=gnu2x -O2 -Wall -Wextra \
      "$@" \
      -Wl,--wrap=reallocarray \
      -D_PROTOTYPES_H -include "$WORK/proto.h" \
      -I"$WORK" -I"$SOURCE_ARG/lib" -I"$SOURCE_ARG" \
      -o "$driver_out" "$ROOT/$E2E_C_REL" \
      "$idmap" \
      "$SOURCE_ARG/lib/write_full.c" \
      "$SOURCE_ARG/lib/io/fprintf.c" \
      "$SOURCE_ARG/lib/atoi/strtoi/strtoi.c" \
      "$SOURCE_ARG/lib/atoi/strtoi/strtou.c" \
      "$SOURCE_ARG/lib/atoi/strtoi/strtou_noneg.c" \
      "$SOURCE_ARG/lib/string/sprintf/seprintf.c" \
      "$SOURCE_ARG/lib/string/sprintf/stprintf.c" 2>&1); then
    [ -n "$out" ] && printf '%s\n' "$out" >&2
    return 1
  fi
  return 0
}

# Build the observation driver against the supplied tree with the recipe the
# driver was written for: the pinned get_map_ranges, write_full and the
# formatting units, with a generated config.h and force-included proto.h.
setup_e2e() {
  [ "$E2E_BUILT" -eq 0 ] || return 0
  setup_e2e_toolchain
  e2e_compile "$E2E_DRIVER" "$SOURCE_ARG/lib/idmapping.c" ||
    setup_error "cannot build the e2e observation driver"
  E2E_BUILT=1
}

# The driver transcribes write_mapping's glue; its format literal and extent
# expression must occur exactly once, and lib/idmapping.c's five anchors must
# each occur exactly once in the supplied tree.
check_e2e_sites() {
  local detail file=$ROOT/$E2E_C_REL lit count
  local -a literals=(
    '"%lu %lu %lu\n"'
    '(ULONG_DIGITS + 1) * 3 * ranges + 1'
  )

  if ! detail=$(check_adapter_sites); then
    printf '%s' "$detail"
    return 1
  fi
  [ -f "$file" ] || {
    printf 'missing driver source file: %s' "$E2E_C_REL"
    return 1
  }
  for lit in "${literals[@]}"; do
    count=$(grep -F -o -- "$lit" "$file" | wc -l | tr -d ' ')
    if [ "$count" -ne 1 ]; then
      printf 'transcription site occurs %s times in %s: %s' \
        "$count" "$E2E_C_REL" "$lit"
      return 1
    fi
  done
  return 0
}

check_e2e_profile() {
  local out bits

  out=$("$E2E_DRIVER" profile 2>&1) || {
    printf 'e2e profile failed: %s' "$out"
    return 1
  }
  case $out in
    profile"$TAB"*) bits=${out#*"$TAB"} ;;
    *)
      printf 'e2e profile: unparseable output: %s' "$out"
      return 1
      ;;
  esac
  if [ "$bits" != 64 ]; then
    printf 'e2e profile: expected 64, observed %s' "$bits"
    return 1
  fi
  return 0
}

# Parse the driver's request observations. A malformed line, a duplicate case
# id or a case id the trace does not carry is a setup error.
parse_e2e_obs() { # FILE
  local file=$1 line id
  local -A seen=()

  [ -f "$file" ] || setup_error "observation output cannot be read: $file"
  E2E_OBS_OUTCOME=()
  E2E_OBS_HEX=()
  E2E_OBS_LEN=()
  E2E_OBS_BUF=()
  while IFS= read -r line || [ -n "$line" ]; do
    split_tabs "$line"
    { [ "${#FIELDS[@]}" -eq 7 ] &&
      [ "${FIELDS[0]}" = e2e ] &&
      [ "${FIELDS[1]}" = request ]; } ||
      setup_error "unparseable e2e observation line: $line"
    id=${FIELDS[2]}
    [ -n "$id" ] || setup_error "unparseable e2e observation line: $line"
    [ -z "${seen[$id]+set}" ] ||
      setup_error "duplicate e2e case id in observation: $id"
    seen[$id]=1
    [ -n "${E2E_TRACE_OUTCOME[$id]+set}" ] ||
      setup_error "unexpected e2e case id in observation: $id"
    E2E_OBS_OUTCOME[$id]=${FIELDS[3]}
    E2E_OBS_HEX[$id]=${FIELDS[4]}
    E2E_OBS_LEN[$id]=${FIELDS[5]}
    E2E_OBS_BUF[$id]=${FIELDS[6]}
  done < "$file"
}

compare_e2e_request() { # CASE
  local id=$1 exp obs

  if [ -z "${E2E_OBS_OUTCOME[$id]+set}" ]; then
    row_fail "e2e/$id" "driver reported no row"
    return
  fi
  exp=${E2E_TRACE_OUTCOME[$id]}
  obs=${E2E_OBS_OUTCOME[$id]}
  if [ "$exp" != "$obs" ]; then
    row_fail "e2e/$id" "expected outcome $exp, observed $obs"
    return
  fi
  case $exp in
    ok)
      if [ "${E2E_TRACE_HEX[$id]}" != "${E2E_OBS_HEX[$id]}" ]; then
        row_fail "e2e/$id" \
          "expected bytes ${E2E_TRACE_HEX[$id]}, observed ${E2E_OBS_HEX[$id]}"
        return
      fi
      if [ "${E2E_TRACE_LEN[$id]}" != "${E2E_OBS_LEN[$id]}" ]; then
        row_fail "e2e/$id" \
          "expected length ${E2E_TRACE_LEN[$id]}, observed ${E2E_OBS_LEN[$id]}"
        return
      fi
      if [ "${E2E_TRACE_BUF[$id]}" != "${E2E_OBS_BUF[$id]}" ]; then
        row_fail "e2e/$id" \
          "expected extent ${E2E_TRACE_BUF[$id]}, observed ${E2E_OBS_BUF[$id]}"
        return
      fi
      ;;
    rejected)
      if [ "${E2E_OBS_HEX[$id]}" != "-" ] ||
         [ "${E2E_OBS_LEN[$id]}" != "-" ] ||
         [ "${E2E_OBS_BUF[$id]}" != "-" ]; then
        row_fail "e2e/$id" \
          "rejected row must carry no bytes, length or extent"
        return
      fi
      ;;
    *)
      row_fail "e2e/$id" "trace request outcome $exp is not ok or rejected"
      return
      ;;
  esac
  row_pass "e2e/$id"
}

run_e2e_requests() {
  local id

  "$E2E_DRIVER" request "$ROOT/$E2E_CASES_REL" \
    > "$WORK/e2e.obs" 2> "$WORK/e2e.err" ||
    setup_error "e2e request driver failed"
  parse_e2e_obs "$WORK/e2e.obs"
  for id in "${E2E_TRACE_CASES[@]}"; do
    compare_e2e_request "$id"
  done
}

# The alloc record names the case the model computed allocFailure for and the
# extent it computed; the driver prints that extent and then dies at 13 under
# the wrapped allocator. A rejected case is compared by outcome.
run_e2e_alloc() {
  local id=$E2E_TRACE_ALLOC_CASE status=0 line count

  if [ -z "$id" ]; then
    row_fail e2e/alloc "trace has no alloc record"
    return
  fi

  "$E2E_DRIVER" alloc "$ROOT/$E2E_CASES_REL" "$id" \
    > "$WORK/e2e.alloc" 2> "$WORK/e2e.alloc.err"
  status=$?

  count=$(wc -l < "$WORK/e2e.alloc" | tr -d ' ')
  if [ "$count" -ne 1 ]; then
    row_fail e2e/alloc "expected one stdout line, observed $count"
    return
  fi
  line=$(cat "$WORK/e2e.alloc")
  split_tabs "$line"
  if [ "${#FIELDS[@]}" -ne 4 ] ||
     [ "${FIELDS[0]}" != e2e ] ||
     [ "${FIELDS[1]}" != alloc ] ||
     [ "${FIELDS[2]}" != "$id" ]; then
    row_fail e2e/alloc "unparseable alloc observation: $line"
    return
  fi
  if [ "$E2E_TRACE_ALLOC_OUTCOME" = rejected ]; then
    if [ "$status" -ne 0 ]; then
      row_fail e2e/alloc "expected exit 0, observed $status"
      return
    fi
    if [ "${FIELDS[3]}" != rejected ]; then
      row_fail e2e/alloc "expected outcome rejected, observed ${FIELDS[3]}"
      return
    fi
    row_pass e2e/alloc
    return
  fi
  if [ "$status" -ne 13 ]; then
    row_fail e2e/alloc \
      "expected exit 13, observed $status with extent ${FIELDS[3]}"
    return
  fi
  if [ "${FIELDS[3]}" != "$E2E_TRACE_ALLOC_BUF" ]; then
    row_fail e2e/alloc \
      "expected extent $E2E_TRACE_ALLOC_BUF, observed ${FIELDS[3]} (status $status)"
    return
  fi
  row_pass e2e/alloc
}

# The write record names the case the model computed writeError for, its
# request bytes, length and extent. The driver reports write_full's return
# value, the buffer it built and the non-negative descriptor it passed; the
# model's precondition constrains only 0 <= fd, so the descriptor's exact
# value is not compared with the trace's. A rejected case is compared by
# outcome.
run_e2e_writeerr() {
  local id=$E2E_TRACE_WRITE_CASE status=0 line count
  local res hex len buf fd

  if [ -z "$id" ]; then
    row_fail e2e/writeerr "trace has no write record"
    return
  fi

  "$E2E_DRIVER" write "$ROOT/$E2E_CASES_REL" "$id" \
    > "$WORK/e2e.write" 2> "$WORK/e2e.write.err"
  status=$?

  count=$(wc -l < "$WORK/e2e.write" | tr -d ' ')
  if [ "$count" -ne 1 ]; then
    row_fail e2e/writeerr "expected one stdout line, observed $count"
    return
  fi
  line=$(cat "$WORK/e2e.write")
  split_tabs "$line"
  if [ "$status" -ne 0 ]; then
    row_fail e2e/writeerr "expected exit 0, observed $status"
    return
  fi
  if [ "${#FIELDS[@]}" -ne 8 ] ||
     [ "${FIELDS[0]}" != e2e ] ||
     [ "${FIELDS[1]}" != write ] ||
     [ "${FIELDS[2]}" != "$id" ]; then
    row_fail e2e/writeerr "unparseable write observation: $line"
    return
  fi
  if [ "$E2E_TRACE_WRITE_OUTCOME" = rejected ]; then
    if [ "${FIELDS[3]}" != rejected ]; then
      row_fail e2e/writeerr "expected outcome rejected, observed ${FIELDS[3]}"
      return
    fi
    row_pass e2e/writeerr
    return
  fi
  if [ "$E2E_TRACE_WRITE_OUTCOME" != writeError ]; then
    row_fail e2e/writeerr \
      "trace write outcome $E2E_TRACE_WRITE_OUTCOME is not writeError"
    return
  fi

  res=${FIELDS[3]}
  hex=${FIELDS[4]}
  len=${FIELDS[5]}
  buf=${FIELDS[6]}
  fd=${FIELDS[7]}
  if [ "$res" != -1 ]; then
    row_fail e2e/writeerr "expected outcome writeError (res -1), observed res $res"
    return
  fi
  if [ "$hex" != "$E2E_TRACE_WRITE_HEX" ]; then
    row_fail e2e/writeerr \
      "expected bytes $E2E_TRACE_WRITE_HEX, observed $hex"
    return
  fi
  if [ "$len" != "$E2E_TRACE_WRITE_LEN" ]; then
    row_fail e2e/writeerr \
      "expected length $E2E_TRACE_WRITE_LEN, observed $len"
    return
  fi
  if [ "$buf" != "$E2E_TRACE_WRITE_BUF" ]; then
    row_fail e2e/writeerr \
      "expected extent $E2E_TRACE_WRITE_BUF, observed $buf"
    return
  fi
  case $fd in
    ''|*[!0-9]*)
      row_fail e2e/writeerr "expected a non-negative descriptor, observed $fd"
      return
      ;;
  esac
  row_pass e2e/writeerr
}

# --- --e2e: subject-side mutation controls ------------------------------

# The controls rebuild the subject with one defect each and require the
# comparison to reject exactly the named rows. These comparisons print no row
# and leave the global counters untouched; the outcome is in the CONTROL_*
# arrays.
declare -a CONTROL_FAILED_IDS=()
declare -A CONTROL_KIND=() CONTROL_DETAIL=()
CONTROL_STATUS=0
CONTROL_PARSE_ERROR=

control_reset() {
  CONTROL_FAILED_IDS=()
  CONTROL_KIND=()
  CONTROL_DETAIL=()
  CONTROL_STATUS=0
  CONTROL_PARSE_ERROR=
}

control_fail() { # ID KIND DETAIL
  CONTROL_FAILED_IDS+=("$1")
  CONTROL_KIND[$1]=$2
  CONTROL_DETAIL[$1]=$3
  CONTROL_STATUS=1
}

# Parse the driver's request observations into E2E_OBS_*. Returns 1 with
# CONTROL_PARSE_ERROR set on a malformed line, a duplicate id or an id the
# trace does not carry.
control_parse_request() { # FILE
  local file=$1 line id
  local -A seen=()

  E2E_OBS_OUTCOME=()
  E2E_OBS_HEX=()
  E2E_OBS_LEN=()
  E2E_OBS_BUF=()
  if [ ! -f "$file" ]; then
    CONTROL_PARSE_ERROR="observation output cannot be read: $file"
    return 1
  fi
  while IFS= read -r line || [ -n "$line" ]; do
    split_tabs "$line"
    if [ "${#FIELDS[@]}" -ne 7 ] ||
       [ "${FIELDS[0]}" != e2e ] ||
       [ "${FIELDS[1]}" != request ] ||
       [ -z "${FIELDS[2]}" ]; then
      CONTROL_PARSE_ERROR="unparseable e2e observation line: $line"
      return 1
    fi
    id=${FIELDS[2]}
    if [ -n "${seen[$id]+set}" ]; then
      CONTROL_PARSE_ERROR="duplicate e2e case id in observation: $id"
      return 1
    fi
    seen[$id]=1
    if [ -z "${E2E_TRACE_OUTCOME[$id]+set}" ]; then
      CONTROL_PARSE_ERROR="unexpected e2e case id in observation: $id"
      return 1
    fi
    E2E_OBS_OUTCOME[$id]=${FIELDS[3]}
    E2E_OBS_HEX[$id]=${FIELDS[4]}
    E2E_OBS_LEN[$id]=${FIELDS[5]}
    E2E_OBS_BUF[$id]=${FIELDS[6]}
  done < "$file"
  return 0
}

# Run DRIVER's request action and parse the result. Returns 1 with
# CONTROL_PARSE_ERROR set when the action exits non-zero or its output is
# malformed.
control_observe_requests() { # DRIVER
  local driver=$1 status

  "$driver" request "$ROOT/$E2E_CASES_REL" \
    > "$WORK/e2e.control.obs" 2> "$WORK/e2e.control.obs.err"
  status=$?
  if [ "$status" -ne 0 ]; then
    CONTROL_PARSE_ERROR="request action exited $status"
    return 1
  fi
  control_parse_request "$WORK/e2e.control.obs"
}

control_compare_request() { # ID
  local id=$1 exp obs

  if [ -z "${E2E_OBS_OUTCOME[$id]+set}" ]; then
    control_fail "e2e/$id" missing "driver reported no row"
    return
  fi
  exp=${E2E_TRACE_OUTCOME[$id]}
  obs=${E2E_OBS_OUTCOME[$id]}
  if [ "$exp" != "$obs" ]; then
    control_fail "e2e/$id" outcome "expected outcome $exp, observed $obs"
    return
  fi
  case $exp in
    ok)
      if [ "${E2E_TRACE_HEX[$id]}" != "${E2E_OBS_HEX[$id]}" ]; then
        control_fail "e2e/$id" bytes \
          "expected bytes ${E2E_TRACE_HEX[$id]}, observed ${E2E_OBS_HEX[$id]}"
        return
      fi
      if [ "${E2E_TRACE_LEN[$id]}" != "${E2E_OBS_LEN[$id]}" ]; then
        control_fail "e2e/$id" length \
          "expected length ${E2E_TRACE_LEN[$id]}, observed ${E2E_OBS_LEN[$id]}"
        return
      fi
      if [ "${E2E_TRACE_BUF[$id]}" != "${E2E_OBS_BUF[$id]}" ]; then
        control_fail "e2e/$id" extent \
          "expected extent ${E2E_TRACE_BUF[$id]}, observed ${E2E_OBS_BUF[$id]}"
        return
      fi
      ;;
    rejected)
      if [ "${E2E_OBS_HEX[$id]}" != "-" ] ||
         [ "${E2E_OBS_LEN[$id]}" != "-" ] ||
         [ "${E2E_OBS_BUF[$id]}" != "-" ]; then
        control_fail "e2e/$id" rejected-fields \
          "rejected row must carry no bytes, length or extent"
        return
      fi
      ;;
    *)
      control_fail "e2e/$id" trace \
        "trace request outcome $exp is not ok or rejected"
      return
      ;;
  esac
}

control_compare_requests() {
  local id

  for id in "${E2E_TRACE_CASES[@]}"; do
    control_compare_request "$id"
  done
}

# Run DRIVER's write action for the trace's write case and compare it
# quietly, reporting any failure as e2e/writeerr.
control_compare_write() { # DRIVER
  local driver=$1 status=0 line count res hex len buf fd

  if [ -z "$E2E_TRACE_WRITE_CASE" ]; then
    control_fail e2e/writeerr trace "trace has no write record"
    return
  fi
  "$driver" write "$ROOT/$E2E_CASES_REL" "$E2E_TRACE_WRITE_CASE" \
    > "$WORK/e2e.control.write" 2> "$WORK/e2e.control.write.err"
  status=$?
  if [ "$status" -ne 0 ]; then
    control_fail e2e/writeerr status "expected exit 0, observed $status"
    return
  fi
  count=$(wc -l < "$WORK/e2e.control.write" | tr -d ' ')
  if [ "$count" -ne 1 ]; then
    control_fail e2e/writeerr unparseable \
      "expected one stdout line, observed $count"
    return
  fi
  line=$(cat "$WORK/e2e.control.write")
  split_tabs "$line"
  if [ "${#FIELDS[@]}" -ne 8 ] ||
     [ "${FIELDS[0]}" != e2e ] ||
     [ "${FIELDS[1]}" != write ] ||
     [ "${FIELDS[2]}" != "$E2E_TRACE_WRITE_CASE" ]; then
    control_fail e2e/writeerr unparseable \
      "unparseable write observation: $line"
    return
  fi
  if [ "$E2E_TRACE_WRITE_OUTCOME" = rejected ]; then
    if [ "${FIELDS[3]}" != rejected ]; then
      control_fail e2e/writeerr outcome \
        "expected outcome rejected, observed ${FIELDS[3]}"
    fi
    return
  fi
  if [ "$E2E_TRACE_WRITE_OUTCOME" != writeError ]; then
    control_fail e2e/writeerr trace \
      "trace write outcome $E2E_TRACE_WRITE_OUTCOME is not writeError"
    return
  fi
  res=${FIELDS[3]}
  hex=${FIELDS[4]}
  len=${FIELDS[5]}
  buf=${FIELDS[6]}
  fd=${FIELDS[7]}
  if [ "$res" != -1 ]; then
    control_fail e2e/writeerr res \
      "expected outcome writeError (res -1), observed res $res"
    return
  fi
  if [ "$hex" != "$E2E_TRACE_WRITE_HEX" ]; then
    control_fail e2e/writeerr bytes \
      "expected bytes $E2E_TRACE_WRITE_HEX, observed $hex"
    return
  fi
  if [ "$len" != "$E2E_TRACE_WRITE_LEN" ]; then
    control_fail e2e/writeerr length \
      "expected length $E2E_TRACE_WRITE_LEN, observed $len"
    return
  fi
  if [ "$buf" != "$E2E_TRACE_WRITE_BUF" ]; then
    control_fail e2e/writeerr extent \
      "expected extent $E2E_TRACE_WRITE_BUF, observed $buf"
    return
  fi
  case $fd in
    ''|*[!0-9]*)
      control_fail e2e/writeerr fd \
        "expected a non-negative descriptor, observed $fd"
      return
      ;;
  esac
}

# The required failing set for one control: id -> expected detail class, and
# optionally the exact detail text.
declare -A CONTROL_EXPECT_KIND=() CONTROL_EXPECT_DETAIL=()

control_expect() { # ID KIND [DETAIL]
  CONTROL_EXPECT_KIND[$1]=$2
  if [ "$#" -ge 3 ]; then
    CONTROL_EXPECT_DETAIL[$1]=$3
  fi
}

control_verdict() { # NAME
  local name=$1 id detail
  local -a missing=() unexpected=()

  for id in "${!CONTROL_EXPECT_KIND[@]}"; do
    if [ -z "${CONTROL_KIND[$id]+set}" ]; then
      missing+=("$id")
      continue
    fi
    if [ "${CONTROL_KIND[$id]}" != "${CONTROL_EXPECT_KIND[$id]}" ]; then
      missing+=("$id: ${CONTROL_KIND[$id]} (expected ${CONTROL_EXPECT_KIND[$id]})")
      continue
    fi
    if [ -n "${CONTROL_EXPECT_DETAIL[$id]:-}" ] &&
       [ "${CONTROL_DETAIL[$id]}" != "${CONTROL_EXPECT_DETAIL[$id]}" ]; then
      missing+=("$id: ${CONTROL_DETAIL[$id]}")
    fi
  done
  for id in "${CONTROL_FAILED_IDS[@]}"; do
    if [ -z "${CONTROL_EXPECT_KIND[$id]+set}" ]; then
      unexpected+=("$id")
    fi
  done

  if [ "${#missing[@]}" -eq 0 ] && [ "${#unexpected[@]}" -eq 0 ] &&
     [ "${#CONTROL_FAILED_IDS[@]}" -eq "${#CONTROL_EXPECT_KIND[@]}" ]; then
    row_pass "e2e/control/$name"
    return
  fi
  detail="missing or mismatched: "
  if [ "${#missing[@]}" -gt 0 ]; then
    detail+="${missing[*]}"
  else
    detail+="<none>"
  fi
  detail+="; unexpected: "
  if [ "${#unexpected[@]}" -gt 0 ]; then
    detail+="${unexpected[*]}"
  else
    detail+="<none>"
  fi
  detail+="; observed failures: ${#CONTROL_FAILED_IDS[@]}"
  if [ "${#CONTROL_FAILED_IDS[@]}" -gt 0 ]; then
    detail+=" (${CONTROL_FAILED_IDS[*]})"
  fi
  row_fail "e2e/control/$name" "$detail"
}

# Rewrite exactly one line of COPY, the line matching ANCHOR: ORIGINAL must
# occur exactly once on it and MUTATED replaces it. PINNED is the unmodified
# file the copy came from, used to confirm exactly one line differs. NOVEL=1
# additionally requires MUTATED to be absent from the whole file beforehand.
# On success returns 0; on failure prints the detail and returns 1.
mutate_copy_line() { # COPY PINNED ORIGINAL MUTATED ANCHOR NOVEL
  local copy=$1 pinned=$2 original=$3 mutated=$4 anchor=$5 novel=$6
  local base matched count oldline newline oc
  local lines_before lines_after old_before new_before old_after new_after
  local sub_before sub_after msub_before msub_after changed tmp

  base=$(basename -- "$copy")
  if ! matched=$(grep -n -F -- "$anchor" "$copy"); then
    printf 'the %s anchor matches no line in %s, expected exactly 1' \
      "$anchor" "$base"
    return 1
  fi
  count=$(printf '%s\n' "$matched" | wc -l | tr -d ' ')
  if [ "$count" -ne 1 ]; then
    printf 'the %s anchor matches %s lines in %s, expected exactly 1' \
      "$anchor" "$count" "$base"
    return 1
  fi
  oldline=${matched#*:}
  oc=$(printf '%s\n' "$oldline" | grep -F -o -- "$original" | wc -l | tr -d ' ')
  if [ "$oc" -ne 1 ]; then
    printf 'the %s line carries %s %s times in %s, expected exactly 1' \
      "$anchor" "$original" "$oc" "$base"
    return 1
  fi
  newline=${oldline/"$original"/"$mutated"}

  lines_before=$(wc -l < "$copy" | tr -d ' ')
  old_before=$(exact_line_count "$copy" "$oldline")
  new_before=$(exact_line_count "$copy" "$newline")
  sub_before=$(grep -F -o -- "$original" "$copy" | wc -l | tr -d ' ')
  msub_before=$(grep -F -o -- "$mutated" "$copy" | wc -l | tr -d ' ')
  if [ "$old_before" -ne 1 ]; then
    printf 'the original line occurs %s times in %s, expected exactly 1' \
      "$old_before" "$base"
    return 1
  fi
  if [ "$new_before" -ne 0 ]; then
    printf 'the mutated line already occurs %s times in %s, expected 0' \
      "$new_before" "$base"
    return 1
  fi
  if [ "$novel" -eq 1 ] && [ "$msub_before" -ne 0 ]; then
    printf 'the mutated literal %s already occurs %s times in %s, expected 0' \
      "$mutated" "$msub_before" "$base"
    return 1
  fi

  tmp=$copy.mut
  if ! awk -v old="$oldline" -v new="$newline" '
      $0 == old { print new; n++; next }
      { print }
      END { exit (n == 1 ? 0 : 3) }
    ' "$copy" > "$tmp"; then
    rm -f -- "$tmp"
    printf 'the %s rewrite did not change exactly one line in %s' \
      "$anchor" "$base"
    return 1
  fi
  changed=$(diff --old-line-format='-%L' --new-line-format='+%L' \
    --unchanged-line-format='' "$pinned" "$tmp" | wc -l | tr -d ' ')
  lines_after=$(wc -l < "$tmp" | tr -d ' ')
  old_after=$(exact_line_count "$tmp" "$oldline")
  new_after=$(exact_line_count "$tmp" "$newline")
  sub_after=$(grep -F -o -- "$original" "$tmp" | wc -l | tr -d ' ')
  msub_after=$(grep -F -o -- "$mutated" "$tmp" | wc -l | tr -d ' ')
  if [ "$changed" -ne 2 ] ||
     [ "$lines_after" -ne "$lines_before" ] ||
     [ "$old_after" -ne 0 ] || [ "$new_after" -ne 1 ] ||
     [ "$sub_after" -ne $((sub_before - 1)) ] ||
     [ "$msub_after" -ne $((msub_before + 1)) ]; then
    rm -f -- "$tmp"
    printf 'mutation verification failed in %s: changed lines %s, original line %s, mutated line %s, literal %s/%s, lines %s/%s' \
      "$base" "$changed" "$old_after" "$new_after" "$sub_after" "$sub_before" \
      "$lines_after" "$lines_before"
    return 1
  fi
  if ! mv -- "$tmp" "$copy"; then
    rm -f -- "$tmp"
    printf 'cannot replace the mutated copy %s' "$copy"
    return 1
  fi
  return 0
}

run_e2e_control_swap() { # UNMUTATED_OK DETAIL
  local ok=$1 detail=$2 driver=$WORK/mut/e2e-swap

  if [ "$ok" -ne 1 ]; then
    row_fail e2e/control/swap-columns "$detail"
    return
  fi
  e2e_compile "$driver" "$SOURCE_ARG/lib/idmapping.c" \
    -DE2E_MUT_SWAP_COLUMNS ||
    setup_error "cannot build the swapped-column mutant"

  control_reset
  if ! control_observe_requests "$driver"; then
    row_fail e2e/control/swap-columns "$CONTROL_PARSE_ERROR"
    return
  fi
  control_compare_requests
  control_compare_write "$driver"

  CONTROL_EXPECT_KIND=()
  CONTROL_EXPECT_DETAIL=()
  control_expect e2e/e2e-distinct bytes
  control_expect e2e/e2e-hex bytes
  control_expect e2e/e2e-two-rows bytes
  control_expect e2e/e2e-max bytes
  control_expect e2e/e2e-upper-edge bytes
  control_expect e2e/writeerr bytes
  control_verdict swap-columns
}

run_e2e_control_weakened() { # UNMUTATED_OK DETAIL
  local ok=$1 detail=$2 driver=$WORK/mut/e2e-weakened
  local dir=$WORK/mut/weakened copy=$WORK/mut/weakened/idmapping.c

  if [ "$ok" -ne 1 ]; then
    row_fail e2e/control/weakened-predicate "$detail"
    return
  fi
  mkdir -p -- "$dir" || setup_error "cannot create $dir"
  cp -- "$SOURCE_ARG/lib/idmapping.c" "$copy" ||
    setup_error "cannot copy the supplied tree's lib/idmapping.c"
  cmp -s -- "$SOURCE_ARG/lib/idmapping.c" "$copy" ||
    setup_error "cannot copy the supplied tree's lib/idmapping.c faithfully"
  if ! detail=$(mutate_copy_line "$copy" "$SOURCE_ARG/lib/idmapping.c" \
      'NULL, 0, 1,' 'NULL, 0, 0,' '&m->count' 0); then
    row_fail e2e/control/weakened-predicate "$detail"
    return
  fi
  e2e_compile "$driver" "$copy" ||
    setup_error "cannot build the weakened-predicate mutant"

  control_reset
  if ! control_observe_requests "$driver"; then
    row_fail e2e/control/weakened-predicate "$CONTROL_PARSE_ERROR"
    return
  fi
  control_compare_requests

  CONTROL_EXPECT_KIND=()
  CONTROL_EXPECT_DETAIL=()
  control_expect e2e/e2e-count-zero outcome \
    'expected outcome rejected, observed ok'
  control_verdict weakened-predicate
}

run_e2e_control_altered() { # UNMUTATED_OK DETAIL
  local ok=$1 detail=$2 driver=$WORK/mut/e2e-altered
  local dir=$WORK/mut/altered copy=$WORK/mut/altered/idmapping.c

  if [ "$ok" -ne 1 ]; then
    row_fail e2e/control/altered-bound "$detail"
    return
  fi
  mkdir -p -- "$dir" || setup_error "cannot create $dir"
  cp -- "$SOURCE_ARG/lib/idmapping.c" "$copy" ||
    setup_error "cannot copy the supplied tree's lib/idmapping.c"
  cmp -s -- "$SOURCE_ARG/lib/idmapping.c" "$copy" ||
    setup_error "cannot copy the supplied tree's lib/idmapping.c faithfully"
  if ! detail=$(mutate_copy_line "$copy" "$SOURCE_ARG/lib/idmapping.c" \
      'UINT_MAX - 1' 'UINT_MAX - 2' '&m->upper' 1); then
    row_fail e2e/control/altered-bound "$detail"
    return
  fi
  e2e_compile "$driver" "$copy" ||
    setup_error "cannot build the altered-bound mutant"

  control_reset
  if ! control_observe_requests "$driver"; then
    row_fail e2e/control/altered-bound "$CONTROL_PARSE_ERROR"
    return
  fi
  control_compare_requests

  CONTROL_EXPECT_KIND=()
  CONTROL_EXPECT_DETAIL=()
  control_expect e2e/e2e-upper-edge outcome \
    'expected outcome ok, observed rejected'
  control_verdict altered-bound
}

run_e2e_controls() {
  local digest_before digest_after unmutated_ok=0 unmutated_detail=

  digest_before=$(sha256sum -- "$SOURCE_ARG/lib/idmapping.c") ||
    setup_error "cannot hash the supplied tree's lib/idmapping.c"
  mkdir -p -- "$WORK/mut" || setup_error "cannot create $WORK/mut"

  # The unmutated driver must compare green before any mutant is judged.
  control_reset
  if control_observe_requests "$E2E_DRIVER"; then
    control_compare_requests
    control_compare_write "$E2E_DRIVER"
    if [ "$CONTROL_STATUS" -eq 0 ]; then
      unmutated_ok=1
    else
      unmutated_detail="the unmutated driver did not compare green against $E2E_TRACE_REL"
      unmutated_detail+=" (${CONTROL_FAILED_IDS[*]})"
    fi
  else
    unmutated_detail=$CONTROL_PARSE_ERROR
  fi

  run_e2e_control_swap "$unmutated_ok" "$unmutated_detail"
  run_e2e_control_weakened "$unmutated_ok" "$unmutated_detail"
  run_e2e_control_altered "$unmutated_ok" "$unmutated_detail"

  digest_after=$(sha256sum -- "$SOURCE_ARG/lib/idmapping.c") ||
    setup_error "cannot hash the supplied tree's lib/idmapping.c after the control run"
  if [ "$digest_before" != "$digest_after" ]; then
    setup_error "the supplied tree's lib/idmapping.c changed during the control run"
  fi
}

run_e2e_trace() {
  if [ -z "$TRACE_ARG" ]; then
    row_skip e2e/trace "no --trace supplied"
    return
  fi
  [ -x "$TRACE_ARG" ] || setup_error "trace is not executable: $TRACE_ARG"
  if ! "$TRACE_ARG" "$ROOT/$E2E_CASES_REL" \
      "$E2E_TRACE_ALLOC_CASE" "$E2E_TRACE_WRITE_CASE" \
      > "$WORK/e2e.trace" 2> "$WORK/e2e.trace.err"; then
    row_fail e2e/trace "trace executable exited non-zero"
    return
  fi
  if ! cmp -s -- "$ROOT/$E2E_TRACE_REL" "$WORK/e2e.trace"; then
    row_fail e2e/trace "trace output differs from $E2E_TRACE_REL"
    return
  fi
  row_pass e2e/trace
}

run_e2e() {
  local rel

  for rel in "$E2E_CASES_REL" "$E2E_TRACE_REL"; do
    require_fixture "$rel"
    { : <"$ROOT/$rel"; } 2>/dev/null || setup_error "cannot read fixture file: $rel"
  done

  setup_e2e
  load_e2e_trace

  run_e2e_fixtures
  run_check e2e/profile check_e2e_profile
  run_check e2e/sites check_e2e_sites
  run_e2e_requests
  run_e2e_alloc
  run_e2e_writeerr
  run_e2e_controls
  run_e2e_trace
}

# --- no mode: every group whose inputs are available --------------------

run_all() {
  run_fixtures
  if [ -n "$SOURCE_ARG" ] || [ -n "$REFERENCE_ARG" ]; then
    run_rows
  fi
  if [ -n "$SOURCE_ARG" ]; then
    run_controls
  fi
  run_docs
}

case $MODE in
  fixtures)
    run_fixtures
    ;;
  rows)
    run_rows
    ;;
  controls)
    run_controls
    ;;
  docs)
    run_docs
    ;;
  e2e-fixtures)
    run_e2e_fixtures
    ;;
  e2e)
    run_e2e
    ;;
  all)
    run_all
    ;;
esac

printf '%d passed, %d failed, %d skipped\n' "$PASSES" "$FAILS" "$SKIPS"

if [ "$FAILS" -ne 0 ]; then
  exit 1
fi
exit 0
