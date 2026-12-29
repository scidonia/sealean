#!/usr/bin/env bash
#
# Shared compiler differential harness for the included C source subset.
#
# Compiles and runs the 31-row shared corpus under pinned gcc and clang flags,
# runs the same rows through the Lean source evaluator (`Compare.Shared.Differential`
# and the runtime runner), and compares the observations under the closed
# divergence vocabulary. The default mode is the positive control; --negative
# runs the positive control and then a throwaway mutated corpus copy where
# `ret_add.c` returns one more than the Lean evaluator, requiring the recorded
# `ret-add` row to fail with `return-value-mismatch` on both compilers.
#
# The manifest `c/differential/rows.tsv` is the single source of row inputs and
# expected tokens; the runner validates it against `Compare.rows`.
#
# Output: pinned gcc/clang record lines, one `ROW` line per row, one
# `PASS <row>` or `FAIL <row>: <detail>` line per row, and
# `<N> passed, <M> failed`.
#
# Exit status: 0 when every row passed (and, with --negative, the mutated row
# failed as required); 1 when a row failed or the negative control did not
# fail at the recorded row; 2 on a usage, toolchain, manifest, build or
# runner setup error.

set -uo pipefail
export LC_ALL=C

PROG=differential.sh
SCRIPT_DIR=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P) || exit 2
PKG_ROOT=$(cd -- "$SCRIPT_DIR/.." && pwd -P) || exit 2
REPO_ROOT=$(cd -- "$PKG_ROOT/../.." && pwd -P) || exit 2
CORPUS_DIR="$PKG_ROOT/c/differential/cases"
MANIFEST="$PKG_ROOT/c/differential/rows.tsv"
DRIVER="$PKG_ROOT/c/differential/driver.c"
RUNNER_REL="c/differential/runner.lean"

FLAGS=(-std=c11 -O0 -fwrapv -fno-strict-aliasing -fno-builtin -Wno-cpp)
FLAGS_TEXT="${FLAGS[*]}"
GCC_PIN="gcc (GCC) 16.2.0"
CLANG_PIN="clang version 21.1.8"
MACHINE_PIN="x86_64-unknown-linux-gnu"

usage() {
  cat <<'EOF'
usage: bash experiments/compare/scripts/differential.sh [--run | --negative | --help]

  --run       run the positive differential control (default)
  --negative  run the positive control, then compile and run the compiler
              side from a throwaway copy whose ret_add.c returns one more than
              the evaluated row, and require ret-add to fail with
              return-value-mismatch on both compilers
  --help      print this message

The pinned gcc and clang versions, machine triple and flags are checked before
the build; a missing compiler, wrong pin, malformed manifest, build failure,
runner error or bad usage exits 2. A failed row exits 1; all rows passing
exits 0.
EOF
}

die_setup() {
  printf '%s: %s\n' "$PROG" "$1" >&2
  exit 2
}

mode=run
if [[ $# -gt 1 ]]; then
  usage >&2
  exit 2
fi
case "${1:-}" in
  "")
    ;;
  --run)
    ;;
  --negative)
    mode=negative
    ;;
  --help)
    usage
    exit 0
    ;;
  *)
    usage >&2
    exit 2
    ;;
esac

for cmd in gcc clang lake; do
  command -v "$cmd" >/dev/null 2>&1 || die_setup "missing required command: $cmd"
done

[[ -f "$DRIVER" ]] || die_setup "missing $DRIVER"
[[ -f "$MANIFEST" ]] || die_setup "missing $MANIFEST"
[[ -f "$PKG_ROOT/$RUNNER_REL" ]] || die_setup "missing $PKG_ROOT/$RUNNER_REL"
[[ -d "$CORPUS_DIR" ]] || die_setup "missing $CORPUS_DIR"

gcc_line=$(gcc --version 2>/dev/null | sed -n '1p') || die_setup "gcc --version failed"
[[ "$gcc_line" == *"$GCC_PIN"* ]] ||
  die_setup "gcc version line '$gcc_line' does not contain '$GCC_PIN'"
gcc_machine=$(gcc -dumpmachine 2>/dev/null) || die_setup "gcc -dumpmachine failed"
[[ "$gcc_machine" == "$MACHINE_PIN" ]] ||
  die_setup "gcc machine '$gcc_machine' is not '$MACHINE_PIN'"
clang_line=$(clang --version 2>/dev/null | sed -n '1p') || die_setup "clang --version failed"
[[ "$clang_line" == *"$CLANG_PIN"* ]] ||
  die_setup "clang version line '$clang_line' does not contain '$CLANG_PIN'"
clang_triple=$(clang --print-target-triple 2>/dev/null) || die_setup "clang --print-target-triple failed"
[[ "$clang_triple" == "$MACHINE_PIN" ]] ||
  die_setup "clang triple '$clang_triple' is not '$MACHINE_PIN'"

printf 'pinned gcc: %s\n' "$gcc_line"
printf 'pinned gcc machine: %s\n' "$gcc_machine"
printf 'pinned gcc flags: %s\n' "$FLAGS_TEXT"
printf 'pinned clang: %s\n' "$clang_line"
printf 'pinned clang triple: %s\n' "$clang_triple"
printf 'pinned clang flags: %s\n' "$FLAGS_TEXT"

awk -F '\t' '
  function bad(msg) {
    printf "manifest: line %d: %s\n", NR, msg > "/dev/stderr"
    badflag = 1
  }
  NF != 6 { bad("expected 6 tab-separated fields"); next }
  {
    if ($1 !~ /^[a-z0-9-]+$/) bad("bad row id " $1)
    if ($2 !~ /^[a-z0-9_]+\.c$/) bad("bad file name " $2)
    if (seen[$1]++) bad("duplicate row id " $1)
    if ($3 != "-") {
      n = split($3, entries, ",")
      prev = 0
      for (i = 1; i <= n; i++) {
        m = split(entries[i], f, ":")
        if (m != 4) { bad("bad block entry " entries[i]); continue }
        if (f[1] !~ /^[0-9]+$/ || f[1] + 0 == 0) bad("bad block id in " entries[i])
        if (f[2] !~ /^[0-9]+$/ || f[2] + 0 == 0) bad("bad block size in " entries[i])
        if (f[3] != "rw" && f[3] != "ro") bad("bad block permission in " entries[i])
        if (f[4] !~ /^[0-9A-F]+$/) bad("block hex must be uppercase in " entries[i])
        if (length(f[4]) != 2 * (f[2] + 0)) bad("block hex length in " entries[i])
        if (f[1] + 0 <= prev) bad("block ids not ascending in " $3)
        prev = f[1] + 0
        if (f[3] == "ro" && !(f[1] == "1" && f[2] == "4" && f[4] == "07000000"))
          bad("read-only block must be exactly 1:4:ro:07000000")
      }
    }
    if ($4 !~ /^[0-9]+$/ || $4 + 0 > 4294967295) bad("bad n " $4)
    tokens = "agree|return-value-mismatch|memory-mismatch|fault-class-mismatch|lean-fault-compiler-return|lean-return-compiler-trap|compiler-observation-unclassified"
    if ($5 !~ ("^(" tokens ")$")) bad("bad expect_gcc token " $5)
    if ($6 !~ ("^(" tokens ")$")) bad("bad expect_clang token " $6)
  }
  END {
    if (badflag) exit 1
    if (NR != 31) {
      printf "manifest: expected 31 rows, found %d\n", NR > "/dev/stderr"
      exit 1
    }
  }
' "$MANIFEST" || die_setup "manifest $MANIFEST is malformed"

declare -a manifest_rows=()
declare -A row_file=() row_blocks=() row_n=() expect_g=() expect_c=()
while IFS=$'\t' read -r row file blocks n expect_gcc expect_clang; do
  [[ -z "${row:-}" ]] && continue
  manifest_rows+=("$row")
  row_file["$row"]="$file"
  row_blocks["$row"]="$blocks"
  row_n["$row"]="$n"
  expect_g["$row"]="$expect_gcc"
  expect_c["$row"]="$expect_clang"
  [[ -f "$CORPUS_DIR/$file" ]] || die_setup "missing corpus file $CORPUS_DIR/$file"
done < "$MANIFEST"
[[ "${#manifest_rows[@]}" -eq 31 ]] || die_setup "manifest did not yield 31 rows"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/sealean-differential.XXXXXX") ||
  die_setup "cannot create temporary directory"
cleanup() {
  rm -rf -- "$tmp"
}
trap cleanup EXIT

mkdir -p "$tmp/gcc" "$tmp/clang"

if ! (cd "$PKG_ROOT" && lake build Compare.Shared.Coverage Compare.Shared.Differential) \
  >"$tmp/lake-build.log" 2>&1; then
  cat "$tmp/lake-build.log" >&2
  die_setup "lake build Compare.Shared.Coverage Compare.Shared.Differential failed"
fi

parse_observation() {
  local row="$1"
  local status="$2"
  local outfile="$3"
  awk -v row="$row" -v status="$status" '
    { lines[++n] = $0 }
    END {
      if (n != 1) { print "unclassified"; exit 0 }
      line = lines[1]
      m = split(line, f, " ")
      if (m != 5) { print "unclassified"; exit 0 }
      if (f[1] != "ROW" || f[2] != row) { print "unclassified"; exit 0 }
      if (f[3] == "KIND=return") {
        if (status + 0 != 0) { print "unclassified"; exit 0 }
        if (f[4] !~ /^VALUE=[0-9]+$/ || f[5] !~ /^MEM=/) { print "unclassified"; exit 0 }
        v = substr(f[4], 7)
        if (v + 0 > 4294967295) { print "unclassified"; exit 0 }
        mem = substr(f[5], 5)
        if (mem == "") { print "unclassified"; exit 0 }
        print "ret:" v ":" mem
        exit 0
      }
      if (f[3] == "KIND=signal") {
        if (f[4] !~ /^SIG=[0-9]+$/ || f[5] !~ /^ADDR=0x[0-9a-fA-F]+$/) {
          print "unclassified"; exit 0
        }
        sig = substr(f[4], 5) + 0
        if (status + 0 != 128 + sig) { print "unclassified"; exit 0 }
        hex = substr(f[5], 8)
        val = 0
        for (i = 1; i <= length(hex); i++) {
          d = index("0123456789abcdef", tolower(substr(hex, i, 1))) - 1
          if (d < 0) { print "unclassified"; exit 0 }
          val = val * 16 + d
        }
        if (sig == 11) {
          if (val < 4096) print "trapped:segv-null"
          else print "trapped:segv-other"
        } else if (sig == 8) {
          print "trapped:sigfpe"
        } else {
          print "unclassified"
        }
        exit 0
      }
      print "unclassified"
    }
  ' "$outfile"
}

compile_and_observe() {
  local cc="$1"
  local row="$2"
  local n="$3"
  local blocks="$4"
  local case_path="$5"
  local dir="$6"
  if ! "$cc" "${FLAGS[@]}" "$DRIVER" "$case_path" -o "$dir/$row" \
    >"$dir/$row.build.log" 2>&1; then
    return 1
  fi
  local status=0
  "$dir/$row" --row "$row" --n "$n" --blocks "$blocks" \
    >"$dir/$row.out" 2>"$dir/$row.err" || status=$?
  parse_observation "$row" "$status" "$dir/$row.out"
}

run_differential() {
  local compiler_corpus="$1"
  local obs_file="$tmp/obs.$(date +%s%N).tsv"
  local -a gcc_tokens=() clang_tokens=()
  local -A build_fail_g=() build_fail_c=() verdict_g=() verdict_c=()
  : > "$obs_file"

  for row in "${manifest_rows[@]}"; do
    local file="${row_file[$row]}"
    local blocks="${row_blocks[$row]}"
    local n="${row_n[$row]}"
    local case_path="$compiler_corpus/$file"
    local gcc_tok="unclassified"
    local clang_tok="unclassified"
    build_fail_g["$row"]=0
    build_fail_c["$row"]=0
    if gcc_tok=$(compile_and_observe gcc "$row" "$n" "$blocks" "$case_path" "$tmp/gcc"); then
      :
    else
      build_fail_g["$row"]=1
      gcc_tok="unclassified"
    fi
    if clang_tok=$(compile_and_observe clang "$row" "$n" "$blocks" "$case_path" "$tmp/clang"); then
      :
    else
      build_fail_c["$row"]=1
      clang_tok="unclassified"
    fi
    [[ -n "$gcc_tok" ]] || gcc_tok="unclassified"
    [[ -n "$clang_tok" ]] || clang_tok="unclassified"
    printf '%s\t%s\t%s\n' "$row" "$gcc_tok" "$clang_tok" >> "$obs_file"
  done

  local runner_out="$tmp/runner.out"
  local runner_err="$tmp/runner.err"
  if ! (cd "$PKG_ROOT" && lake env lean --run "$RUNNER_REL" \
      --corpus-dir "$CORPUS_DIR" \
      --manifest "$MANIFEST" \
      --obs "$obs_file") >"$runner_out" 2>"$runner_err"; then
    cat "$runner_err" >&2
    die_setup "runner failed"
  fi

  local idx=0
  local line kw rid f_lean f_gcc f_clang f_vg f_vc extra
  while IFS= read -r line; do
    [[ -z "$line" ]] && continue
    extra=""
    read -r kw rid f_lean f_gcc f_clang f_vg f_vc extra <<<"$line"
    if [[ "$kw" != "ROW" || -n "$extra" ]]; then
      die_setup "malformed runner line: $line"
    fi
    local expected_id="${manifest_rows[$idx]:-}"
    if [[ -z "$expected_id" || "$rid" != "$expected_id" ]]; then
      die_setup "runner row set/order mismatch at index $idx (got '$rid', expected '$expected_id')"
    fi
    if [[ "$f_lean" != LEAN=* || "$f_gcc" != GCC=* || "$f_clang" != CLANG=* ||
      "$f_vg" != VERDICT_GCC=* || "$f_vc" != VERDICT_CLANG=* ]]; then
      die_setup "malformed runner line: $line"
    fi
    local lean_v="${f_lean#LEAN=}"
    local gcc_v="${f_gcc#GCC=}"
    local clang_v="${f_clang#CLANG=}"
    local vg_v="${f_vg#VERDICT_GCC=}"
    local vc_v="${f_vc#VERDICT_CLANG=}"
    if [[ -z "$lean_v" || -z "$gcc_v" || -z "$clang_v" || -z "$vg_v" || -z "$vc_v" ]]; then
      die_setup "malformed runner line: $line"
    fi
    case "$vg_v" in
      agree | return-value-mismatch | memory-mismatch | fault-class-mismatch | lean-fault-compiler-return | lean-return-compiler-trap | compiler-observation-unclassified) ;;
      *) die_setup "runner emitted unknown verdict token '$vg_v'" ;;
    esac
    case "$vc_v" in
      agree | return-value-mismatch | memory-mismatch | fault-class-mismatch | lean-fault-compiler-return | lean-return-compiler-trap | compiler-observation-unclassified) ;;
      *) die_setup "runner emitted unknown verdict token '$vc_v'" ;;
    esac
    printf '%s\n' "$line"
    verdict_g["$rid"]="$vg_v"
    verdict_c["$rid"]="$vc_v"
    idx=$((idx + 1))
  done < "$runner_out"
  if [[ "$idx" -ne "${#manifest_rows[@]}" ]]; then
    die_setup "runner emitted $idx rows, manifest has ${#manifest_rows[@]}"
  fi

  local passed=0
  local failed=0
  for row in "${manifest_rows[@]}"; do
    if [[ "${build_fail_g[$row]:-0}" -eq 1 || "${build_fail_c[$row]:-0}" -eq 1 ]]; then
      local detail=""
      if [[ "${build_fail_g[$row]:-0}" -eq 1 && "${build_fail_c[$row]:-0}" -eq 1 ]]; then
        detail="gcc build failed; clang build failed"
      elif [[ "${build_fail_g[$row]:-0}" -eq 1 ]]; then
        detail="gcc build failed"
      else
        detail="clang build failed"
      fi
      printf 'FAIL %s: %s\n' "$row" "$detail"
      failed=$((failed + 1))
    elif [[ "${verdict_g[$row]:-}" == "${expect_g[$row]}" &&
      "${verdict_c[$row]:-}" == "${expect_c[$row]}" ]]; then
      printf 'PASS %s\n' "$row"
      passed=$((passed + 1))
    else
      printf 'FAIL %s: gcc=%s expected=%s; clang=%s expected=%s\n' \
        "$row" "${verdict_g[$row]:-}" "${expect_g[$row]}" \
        "${verdict_c[$row]:-}" "${expect_c[$row]}"
      failed=$((failed + 1))
    fi
  done
  printf '%d passed, %d failed\n' "$passed" "$failed"
  if [[ "$failed" -eq 0 ]]; then
    return 0
  fi
  return 1
}

if [[ "$mode" == "run" ]]; then
  run_differential "$CORPUS_DIR"
  exit $?
fi

run_differential "$CORPUS_DIR"
positive_status=$?
if [[ "$positive_status" -ne 0 ]]; then
  exit "$positive_status"
fi

neg_dir="$tmp/negative-corpus"
mkdir -p "$neg_dir"
cp "$CORPUS_DIR"/*.c "$neg_dir/" || die_setup "cannot copy corpus to $neg_dir"
target="$neg_dir/ret_add.c"
[[ -f "$target" ]] || die_setup "missing $target in throwaway copy"
old_line='  return a[0] + n;'
new_line='  return a[0] + n + 1;'
old_count=$(grep -Fxc -- "$old_line" "$target" || true)
if [[ "$old_count" -ne 1 ]]; then
  die_setup "expected exactly one mutation line in $target, found $old_count"
fi
awk -v old="$old_line" -v new="$new_line" '
  $0 == old { print new; next }
  { print }
' "$target" >"$target.tmp" || die_setup "cannot write mutated $target"
mv "$target.tmp" "$target" || die_setup "cannot install mutated $target"
new_count=$(grep -Fxc -- "$new_line" "$target" || true)
remaining_count=$(grep -Fxc -- "$old_line" "$target" || true)
if [[ "$new_count" -ne 1 || "$remaining_count" -ne 0 ]]; then
  die_setup "mutation check failed (new=$new_count old=$remaining_count)"
fi

neg_out="$tmp/negative.out"
neg_err="$tmp/negative.err"
neg_status=0
run_differential "$neg_dir" >"$neg_out" 2>"$neg_err" || neg_status=$?
cat "$neg_out"
if [[ -s "$neg_err" ]]; then
  cat "$neg_err" >&2
fi
if [[ "$neg_status" -eq 2 ]]; then
  exit 2
fi
if [[ "$neg_status" -ne 1 ]]; then
  printf '%s: mutated differential exited %d, expected a row failure (1)\n' "$PROG" "$neg_status" >&2
  exit 1
fi
if ! grep -Eq '^FAIL ret-add: .*gcc=return-value-mismatch.*clang=return-value-mismatch' "$neg_out"; then
  printf '%s: mutated differential did not fail ret-add with return-value-mismatch on both compilers\n' "$PROG" >&2
  exit 1
fi
if ! grep -Eq '^ROW ret-add .*VERDICT_GCC=return-value-mismatch VERDICT_CLANG=return-value-mismatch$' "$neg_out"; then
  printf '%s: mutated ret-add observations did not carry both return-value-mismatch verdicts\n' "$PROG" >&2
  exit 1
fi
if ! grep -Fxq '30 passed, 1 failed' "$neg_out"; then
  printf '%s: mutated differential summary was not 30 passed, 1 failed\n' "$PROG" >&2
  exit 1
fi
if [[ "$(grep -c '^PASS ' "$neg_out" || true)" -ne 30 ||
  "$(grep -c '^FAIL ' "$neg_out" || true)" -ne 1 ]]; then
  printf '%s: mutated differential did not pass 30 rows and fail 1 row\n' "$PROG" >&2
  exit 1
fi
printf 'negative control: ret-add failed as expected\n'
exit 0
