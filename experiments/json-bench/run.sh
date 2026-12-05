#!/usr/bin/env bash
# Run the three arms on the flat corpus and write one TSV row per measurement.
#
# Process CPU time is the clock: the host this was recorded on was heavily
# loaded, and wall time was dominated by descheduling. CPU time still contains
# frequency scaling and cache contention, so the ratios are a same-session
# comparison, not a portable absolute.
#
# Environment:
#   WORK     build directory (default: build/)
#   CORPUS   flat corpus directory (default: the sibling lean-llvm checkout)
#   REPS     timed repetitions per call (default: 11)
#   ROUNDS   rounds per document (default: 3)
#   CPU      taskset CPU (default: 0)
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
work=${WORK:-$here/build}
lean=${LEAN_LLVM:-$(cd "$here/../../../lean-llvm" && pwd)}
corpus=${CORPUS:-$lean/probes/bench/flat/corpus}
reps=${REPS:-11}
rounds=${ROUNDS:-3}
cpu=${CPU:-0}
docs=${DOCS:-"api-64k config-16k dense-1m escaped-1m escaped-32k geo-64k log-64k nested-1m numeric-1m unicode-32k"}

[ -x "$work/bench_flat" ] || { echo "run: build first (bash build.sh)" >&2; exit 2; }
[ -x "$work/bench_simdjson" ] || { echo "run: build first (bash build.sh)" >&2; exit 2; }
[ -x "$work/bench_yyjson" ] || { echo "run: build first (bash build.sh)" >&2; exit 2; }

printf 'doc\tarm\tround\tns\n'
for d in $docs; do
  [ -f "$corpus/$d.json" ] || { echo "run: absent $corpus/$d.json" >&2; exit 2; }
  for r in $(seq 1 "$rounds"); do
    for arm in flat simdjson yyjson; do
      case $arm in
        flat) line=$(taskset -c "$cpu" "$work/bench_flat" "$corpus/$d.json" "$reps") ;;
        simdjson) line=$(taskset -c "$cpu" "$work/bench_simdjson" "$corpus/$d.json" "$reps") ;;
        yyjson) line=$(taskset -c "$cpu" "$work/bench_yyjson" "$corpus/$d.json" "$reps") ;;
      esac
      ns=$(sed -n 's/.*ns\/call=\([0-9.]*\)/\1/p' <<<"$line")
      [ -n "$ns" ] || { echo "run: no timing in: $line" >&2; exit 2; }
      printf '%s\t%s\t%s\t%s\n' "$d" "$arm" "$r" "$ns"
    done
  done
done
