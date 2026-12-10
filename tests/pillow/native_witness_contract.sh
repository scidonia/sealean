#!/usr/bin/env bash
# usage: bash tests/pillow/native_witness_contract.sh --pillow-12 DIR --pillow-13 DIR \
#            --libjpeg DIR [--root DIR] [--work DIR] [--cc CC] [--python PYTHON]
#
# Behavior contract for the advertised route tools/pillow_native.sh --check,
# driven over the pinned Pillow 12.3.0 and 13.0.0 trees and the pinned
# libjpeg-turbo 3.1.4 tree. One route run feeds A1-A7; A8 runs the route once
# more against a throwaway repository copy whose SOF3 witness has one byte
# appended.
#
# A1  the five identity PASS lines and the three build PASS lines
# A2  the geometry verdict and the recorded buffer/write measurement
# A3  the 12.3.0 SOF3 leg: its PASS line, the asan-abort result, the stable
#     report frames, the 1200-byte write past the 600-byte region and at least
#     one sanitizer report
# A4  the 13.0.0 SOF3 leg: the guard rejection and no sanitizer report
# A5  the 12.3.0 baseline DCT leg: the 600x550 decode and no sanitizer report
# A6  the 13.0.0 clean leg: the full-size 1200x1100 decode and no report
# A7  the last line is "13 passed, 0 failed" and the route exits 0
# A8  a mutated witness copy: exit 1, the fixtures sha256 mismatch, and no
#     build started
#
# The PASS, leg and summary lines are matched whole with grep -Fx. The
# AddressSanitizer excerpt is matched as fixed text rather than whole lines:
# the tool prefixes each reported line with "asan-report ", and the addresses
# and indentation around the stable frames differ between runs.
#
# The contract never builds or fetches anything itself: it runs the tool,
# which builds only under the work directory. Temporary trees live under
# mktemp -d and a work directory the contract creates is removed on success.
# Exit status: 0 when all eight assertions passed, 1 when an assertion failed,
# 2 for the contract's own usage or setup errors.

export LC_ALL=C
export TZ=UTC

PROG=native_witness_contract.sh

usage() {
  cat <<'EOF'
usage: bash tests/pillow/native_witness_contract.sh --pillow-12 DIR --pillow-13 DIR \
           --libjpeg DIR [--root DIR] [--work DIR] [--cc CC] [--python PYTHON]

  --pillow-12 DIR  Pillow 12.3.0 source tree
  --pillow-13 DIR  Pillow 13.0.0 source tree
  --libjpeg DIR    libjpeg-turbo 3.1.4 source tree
  --root DIR       repository root holding tools/pillow_native.sh, c/pillow and
                   tests/pillow (default: the repository root this script is in)
  --work DIR       work directory to build in and reuse for the defect run
                   (default: a new temporary directory)
  --cc CC          C compiler passed to the tool (default: the tool's default)
  --python PY      Python interpreter passed to the tool
                   (default: the tool's default)

Prints PASS A<n> <detail> or FAIL A<n> <detail> for A1-A8, then
"N passed, M failed". Exits 0 iff all eight passed, 1 when an assertion
failed, and 2 for its own usage or setup errors.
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
ROOT=
WORK=
CC=
PYTHON=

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
    --root)
      [ $# -ge 2 ] || die_usage "missing value for --root"
      ROOT=$2
      shift 2
      ;;
    --work)
      [ $# -ge 2 ] || die_usage "missing value for --work"
      WORK=$2
      shift 2
      ;;
    --cc)
      [ $# -ge 2 ] || die_usage "missing value for --cc"
      CC=$2
      shift 2
      ;;
    --python)
      [ $# -ge 2 ] || die_usage "missing value for --python"
      PYTHON=$2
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

[ -d "$P12" ] || die_usage "Pillow 12.3.0 directory not found: $P12"
[ -d "$P13" ] || die_usage "Pillow 13.0.0 directory not found: $P13"
[ -d "$LJ" ] || die_usage "libjpeg-turbo directory not found: $LJ"

P12=$(CDPATH= cd -- "$P12" && pwd -P) ||
  die_usage "cannot resolve --pillow-12: $P12"
P13=$(CDPATH= cd -- "$P13" && pwd -P) ||
  die_usage "cannot resolve --pillow-13: $P13"
LJ=$(CDPATH= cd -- "$LJ" && pwd -P) ||
  die_usage "cannot resolve --libjpeg: $LJ"

if [ -n "$ROOT" ]; then
  [ -d "$ROOT" ] || die_setup "root directory not found: $ROOT"
  ROOT=$(CDPATH= cd -- "$ROOT" && pwd -P) ||
    die_setup "cannot resolve --root: $ROOT"
else
  script_dir=${BASH_SOURCE[0]%/*}
  if [ "$script_dir" = "${BASH_SOURCE[0]}" ]; then
    script_dir=.
  fi
  ROOT=$(CDPATH= cd -- "$script_dir/../.." && pwd -P) ||
    die_setup "cannot resolve the repository root"
fi

TOOL=$ROOT/tools/pillow_native.sh
PINS=$ROOT/c/pillow/pins.tsv
WITNESS=$ROOT/tests/pillow/native_witness.py
PROBE=$ROOT/tests/pillow/jpeg_geometry.c
FIXTURES=$ROOT/c/pillow/witness

[ -f "$TOOL" ] || die_setup "the advertised route is absent: $TOOL"
[ -f "$PINS" ] || die_setup "pins file not found: $PINS"
[ -f "$WITNESS" ] || die_setup "witness harness not found: $WITNESS"
[ -f "$PROBE" ] || die_setup "geometry probe not found: $PROBE"
[ -d "$FIXTURES" ] || die_setup "witness directory not found: $FIXTURES"

passed=0
failed=0
problem=
tmp=
defect_root=
ephemeral=0

cleanup() {
  local status=$?

  if [ "$status" -eq 0 ] && [ "$failed" -eq 0 ]; then
    [ -n "$tmp" ] && rm -rf "$tmp"
    [ -n "$defect_root" ] && rm -rf "$defect_root"
    if [ "$ephemeral" -eq 1 ] && [ -n "$WORK" ]; then
      rm -rf "$WORK"
    fi
  fi
}
trap cleanup EXIT

tmp=$(mktemp -d "${TMPDIR:-/tmp}/pillow-contract.XXXXXX") ||
  die_setup "cannot create a temporary directory"

if [ -z "$WORK" ]; then
  WORK=$(mktemp -d "${TMPDIR:-/tmp}/pillow-contract-work.XXXXXX") ||
    die_setup "cannot create a temporary work directory"
  ephemeral=1
fi

tool_log=$tmp/route.log

# --- assertion helpers --------------------------------------------------

require_line() { # LINE
  if ! grep -Fxq -- "$1" "$tool_log"; then
    problem="${problem:+$problem; }no line '$1'"
  fi
}

require_text() { # TEXT
  if ! grep -Fq -- "$1" "$tool_log"; then
    problem="${problem:+$problem; }no text '$1'"
  fi
}

finish_assertion() { # NUMBER DETAIL
  if [ -z "$problem" ]; then
    printf 'PASS A%s %s\n' "$1" "$2"
    passed=$((passed + 1))
  else
    printf 'FAIL A%s %s: %s\n' "$1" "$2" "$problem"
    failed=$((failed + 1))
  fi
  problem=
}

# --- A1-A7: one route run ----------------------------------------------

route_args=(--check --root "$ROOT" --pillow-12 "$P12" --pillow-13 "$P13"
  --libjpeg "$LJ" --work "$WORK")
[ -n "$CC" ] && route_args+=(--cc "$CC")
[ -n "$PYTHON" ] && route_args+=(--python "$PYTHON")

route_status=0
bash "$TOOL" "${route_args[@]}" >"$tool_log" 2>&1 || route_status=$?

if [ "$route_status" -eq 2 ]; then
  printf '%s: the route reported a usage or setup error (exit 2)\n' "$PROG" >&2
  printf '%s: route output: %s\n' "$PROG" "$tool_log" >&2
  tail -n 40 "$tool_log" >&2
  exit 2
fi

# A1: identity and build lines.
require_line 'PASS identity pillow-12.3.0'
require_line 'PASS identity pillow-13.0.0'
require_line 'PASS identity libjpeg-turbo'
require_line 'PASS identity libjpeg-config'
require_line 'PASS identity fixtures'
require_line 'PASS build libjpeg-turbo'
require_line 'PASS build pillow-12.3.0'
require_line 'PASS build pillow-13.0.0'
finish_assertion 1 'identity and build lines'

# A2: geometry verdict and the buffer/write measurement.
require_line 'PASS geometry sof3-output-1200x1100 baseline-output-600x550'
require_line 'pillow-native: geometry sof3 image 1200x1100 draft 600x550 buffer 600 output 1200x1100 write 1200'
finish_assertion 2 'geometry verdict and measurement'

# A3: 12.3.0 SOF3 overflows.
require_line 'PASS 12.3.0-sof3 asan-heap-buffer-overflow write-1200 region-600 offset-0 jcopy-sample-rows'
require_line 'leg 12.3.0-sof3 pillow 12.3.0 jpeglib 6.2 libjpeg-turbo 3.1.4 size 1200x1100 draft 600x550 result asan-abort'
for needle in \
  'ERROR: AddressSanitizer' \
  'WRITE of size 1200' \
  'jcopy_sample_rows' \
  'sep_upsample' \
  'jpeg_read_scanlines' \
  'ImagingJpegDecode' \
  '600-byte region' \
  '0 bytes after' \
  '_setimage'; do
  require_text "$needle"
done
asan_red=$(awk '$1 == "asan-count" && $2 == "12.3.0-sof3" {print $3; exit}' "$tool_log")
case "$asan_red" in
  '' | *[!0-9]*)
    problem="${problem:+$problem; }no numeric asan-count for 12.3.0-sof3"
    ;;
  *)
    if [ "$asan_red" -lt 1 ]; then
      problem="${problem:+$problem; }asan-count 12.3.0-sof3 is $asan_red, want at least 1"
    fi
    ;;
esac
finish_assertion 3 '12.3.0-sof3 overflows'

# A4: 13.0.0 SOF3 is rejected without a report.
require_line 'PASS 13.0.0-sof3 guard-rejected-oserror-broken-data-stream no-asan'
require_line 'leg 13.0.0-sof3 pillow 13.0.0 jpeglib 6.2 libjpeg-turbo 3.1.4 size 1200x1100 draft 600x550 result guard-rejected OSError broken-data-stream'
require_line 'asan-count 13.0.0-sof3 0'
finish_assertion 4 '13.0.0-sof3 rejects without a report'

# A5: 12.3.0 baseline DCT decodes cleanly.
require_line 'PASS 12.3.0-baseline-dct decoded-600x550-no-asan'
require_line 'leg 12.3.0-baseline-dct pillow 12.3.0 jpeglib 6.2 libjpeg-turbo 3.1.4 size 1200x1100 draft 600x550 result decoded 600x550 L 330000'
require_line 'asan-count 12.3.0-baseline-dct 0'
require_line 'decoded 600x550 L 330000'
finish_assertion 5 '12.3.0-baseline-dct decodes cleanly'

# A6: 13.0.0 clean full-size SOF3 decode.
require_line 'PASS 13.0.0-sof3-clean decoded-1200x1100-no-asan'
require_line 'leg 13.0.0-sof3-clean pillow 13.0.0 jpeglib 6.2 libjpeg-turbo 3.1.4 size 1200x1100 draft 1200x1100 result decoded 1200x1100 L 1320000'
require_line 'asan-count 13.0.0-sof3-clean 0'
require_line 'decoded 1200x1100 L 1320000'
finish_assertion 6 '13.0.0-sof3-clean decodes full size'

# A7: the run's summary and exit status.
last_line=$(tail -n 1 "$tool_log")
if [ "$last_line" != '13 passed, 0 failed' ]; then
  problem="${problem:+$problem; }last line '$last_line' instead of '13 passed, 0 failed'"
fi
if [ "$route_status" -ne 0 ]; then
  problem="${problem:+$problem; }exit $route_status instead of 0"
fi
finish_assertion 7 'summary line and exit status'

# --- A8: mutated witness fails identity before any build ----------------

defect_log=$tmp/defect.log
defect_root=$(mktemp -d "${TMPDIR:-/tmp}/pillow-contract-defect.XXXXXX") ||
  die_setup "cannot create a temporary repository copy"

mkdir -p "$defect_root/tools" "$defect_root/tests" "$defect_root/c/pillow" ||
  die_setup "cannot populate $defect_root"
cp -- "$TOOL" "$defect_root/tools/pillow_native.sh" ||
  die_setup "cannot copy the route into $defect_root"
cp -a -- "$ROOT/tests/pillow" "$defect_root/tests/pillow" ||
  die_setup "cannot copy tests/pillow into $defect_root"
cp -- "$PINS" "$defect_root/c/pillow/pins.tsv" ||
  die_setup "cannot copy pins.tsv into $defect_root"
cp -a -- "$FIXTURES" "$defect_root/c/pillow/witness" ||
  die_setup "cannot copy the witness directory into $defect_root"

fixture_path=$(awk -F'\t' \
  '$1 == "fixture" && $2 == "repo" && $3 ~ /sof3_1200x1100[.]jpg$/ {print $3; exit}' \
  "$PINS")
fixture_sha=$(awk -F'\t' -v path="$fixture_path" \
  '$1 == "fixture" && $2 == "repo" && $3 == path {print $4; exit}' \
  "$PINS")
[ -n "$fixture_path" ] && [ -n "$fixture_sha" ] ||
  die_setup "pins.tsv has no fixture row for the SOF3 witness"

defect_fixture=$defect_root/$fixture_path
[ -f "$defect_fixture" ] || die_setup "the repository copy lacks $fixture_path"
printf 'X' >>"$defect_fixture" || die_setup "cannot mutate $defect_fixture"
defect_value=$(sha256sum -- "$defect_fixture" | cut -d' ' -f1)
[ "$defect_value" != "$fixture_sha" ] ||
  die_setup "the copied witness was not mutated"

defect_args=(--check --root "$defect_root" --pillow-12 "$P12" --pillow-13 "$P13"
  --libjpeg "$LJ" --work "$WORK")
[ -n "$CC" ] && defect_args+=(--cc "$CC")
[ -n "$PYTHON" ] && defect_args+=(--python "$PYTHON")

defect_status=0
bash "$defect_root/tools/pillow_native.sh" "${defect_args[@]}" >"$defect_log" 2>&1 ||
  defect_status=$?

if [ "$defect_status" -ne 1 ]; then
  problem="${problem:+$problem; }exit $defect_status instead of 1"
fi

fail_prefix="FAIL identity fixtures $fixture_path: sha256 mismatch (expected $fixture_sha, found "
fail_count=$(grep -c -F -- 'FAIL identity fixtures ' "$defect_log" || true)
fail_count=${fail_count:-0}
if [ "$fail_count" -eq 1 ]; then
  fail_line=$(grep -F -- 'FAIL identity fixtures ' "$defect_log")
  case "$fail_line" in
    "$fail_prefix"*)
      found=${fail_line#"$fail_prefix"}
      found=${found%)}
      case "$found" in
        '' | *[!0-9a-f]*)
          problem="${problem:+$problem; }found digest is not 64 hex: '$found'"
          ;;
        *)
          if [ "${#found}" -ne 64 ]; then
            problem="${problem:+$problem; }found digest is not 64 hex: '$found'"
          elif [ "$found" = "$fixture_sha" ]; then
            problem="${problem:+$problem; }found digest equals the pin"
          fi
          ;;
      esac
      ;;
    *)
      problem="${problem:+$problem; }unexpected failure line: $fail_line"
      ;;
  esac
else
  problem="${problem:+$problem; }$fail_count 'FAIL identity fixtures' line(s) instead of 1"
fi

if grep -Fq -- 'PASS build ' "$defect_log"; then
  problem="${problem:+$problem; }a build started"
fi
if grep -Fxq -- 'PASS identity fixtures' "$defect_log"; then
  problem="${problem:+$problem; }the mutated witness passed identity"
fi
finish_assertion 8 'mutated SOF3 witness fails identity before any build'

# --- summary ------------------------------------------------------------

if [ "$failed" -gt 0 ]; then
  printf '%s: %d assertion(s) failed; route output: %s\n' \
    "$PROG" "$failed" "$tool_log" >&2
  printf '%s: defect-run output: %s\n' "$PROG" "$defect_log" >&2
fi

printf '%d passed, %d failed\n' "$passed" "$failed"

if [ "$failed" -gt 0 ]; then
  exit 1
fi
exit 0
