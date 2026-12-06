#!/usr/bin/env bash
# Reproduce the flat arm of the recorded JSON benchmark, and only that arm.
#
# The producer is read from lean-llvm git objects at the recorded revision with
# `git archive`; the working tree of the sibling checkout is never read, so a
# modified checkout cannot change the result. The corpus is taken from the same
# revision unless CORPUS names an extracted directory. No simdjson or yyjson
# arm is built, nothing is fetched, and the only file written inside this
# repository is results/flat-repro.tsv.
#
# Run it under the recorded toolchain so the binary is the recorded binary:
#
#   LEAN_LLVM=/path/to/lean-llvm nix shell nixpkgs#clang --command \
#     bash experiments/json-bench/reproduce-flat.sh
#
# Environment:
#   LEAN_LLVM       lean-llvm checkout (default: the sibling checkout, as
#                   build.sh resolves it)
#   LEAN_LLVM_REV   revision carrying tape_flat (default: 649ec5b)
#   WORK            build directory (default: ${TMPDIR:-/tmp}/sealean-flat-repro)
#   CORPUS          extracted flat corpus directory (default: archived from the
#                   recorded revision into WORK/corpus)
#   OUT             TSV path (default: experiments/json-bench/results/flat-repro.tsv)
#   CC              compiler (default: clang)
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
work=${WORK:-${TMPDIR:-/tmp}/sealean-flat-repro}
lean=${LEAN_LLVM:-$(cd "$here/../../../lean-llvm" && pwd)}
rev=${LEAN_LLVM_REV:-649ec5b}
corpus=${CORPUS:-}
out=${OUT:-$here/results/flat-repro.tsv}
cc=${CC:-clang}

docs="api-64k config-16k dense-1m escaped-1m escaped-32k geo-64k log-64k nested-1m numeric-1m unicode-32k"
reps=1

die() { printf 'reproduce-flat: %s\n' "$*" >&2; exit 2; }

[ -d "$lean/.git" ] || die "no lean-llvm checkout at $lean (set LEAN_LLVM)"
command -v "$cc" >/dev/null || die "no $cc on PATH (run under: nix shell nixpkgs#clang)"
command -v sha256sum >/dev/null || die "no sha256sum on PATH"

mkdir -p "$work/src" "$(dirname "$out")"

# --- the measured flat producer, from the recorded revision's git objects ---
git -C "$lean" archive "$rev" kernel/json |
  tar -x -C "$work/src" --strip-components=2 ||
  die "cannot archive $rev:kernel/json"

src=$work/src
kflags=(-O3 -march=x86-64-v3 -mpclmul -std=gnu11
        -falign-loops=64 -falign-functions=64 -I "$src")
for f in s1_block entry escape utf8 tape_native; do
  "$cc" "${kflags[@]}" -c "$src/$f.c" -o "$work/$f.o" || die "$f.c did not build"
done
"$cc" "${kflags[@]}" \
  -DFLAT_INLINE_S1=1 -DFLAT_ESCLIST_GATE=1 -DFLAT_ASCII_UTF8_SKIP=1 \
  -DFLAT_EMIT_POS8=0 -DFLAT_EMIT_AUTO=1 -DFLAT_EMPTY_WALK=1 \
  -c "$src/tape_flat.c" -o "$work/tape_flat.o" || die "tape_flat.c did not build"
walk=(-DFLAT_SEP=1 -DFLAT_SKIP_EXPANDER=1 -DFLAT_VALIDATE_ONLY=1
      -DFLAT_BODYVAL_TABLE=1 -DFLAT_PADDED_BASE=1 -DFLAT_FAST_NUM=1
      -DFLAT_RUNTIME_NOESC=0)
"$cc" "${kflags[@]}" "${walk[@]}" -DFLAT_WALK_NAME=leanllvm_json_walk_flat_nopol \
  -DFLAT_STAGE2_NAME=stage2_flat_nopol -DFLAT_POLICY=0 \
  -c "$src/tape_flat_walk.c" -o "$work/walk_nopol.o" || die "walk nopol did not build"
"$cc" "${kflags[@]}" "${walk[@]}" -DFLAT_WALK_NAME=leanllvm_json_walk_flat_pol \
  -DFLAT_STAGE2_NAME=stage2_flat_pol -DFLAT_POLICY=1 \
  -c "$src/tape_flat_walk.c" -o "$work/walk_pol.o" || die "walk pol did not build"
"$cc" "${kflags[@]}" "${walk[@]}" -DFLAT_POLICY=0 \
  -DFLAT_WALK_SECTION=1 -DFLAT_WALK_ALIGN=4096 \
  -c "$src/tape_flat_walk_empty.c" -o "$work/walk_empty.o" || die "empty walk did not build"
"$cc" "${kflags[@]}" "$here/bench_flat.c" \
  "$work"/s1_block.o "$work"/entry.o "$work"/escape.o "$work"/utf8.o \
  "$work"/tape_native.o "$work"/tape_flat.o "$work"/walk_nopol.o \
  "$work"/walk_pol.o "$work"/walk_empty.o -o "$work/bench_flat" ||
  die "flat arm did not link"

bin=$work/bench_flat
[ -x "$bin" ] || die "no executable at $bin"

# --- corpus: extracted from the same record, or supplied -------------------
if [ -z "$corpus" ]; then
  corpus=$work/corpus
  mkdir -p "$corpus"
  git -C "$lean" archive "$rev" probes/bench/flat/corpus |
    tar -x -C "$corpus" --strip-components=4 ||
    die "cannot archive $rev:probes/bench/flat/corpus"
fi
for d in $docs; do
  [ -f "$corpus/$d.json" ] || die "absent $corpus/$d.json"
done

# --- run the ten documents, one repetition each ----------------------------
printf 'doc\tstatus\tcount\tdigest\tns\n' > "$out"
for d in $docs; do
  line=$("$bin" "$corpus/$d.json" "$reps") || die "$d did not run: $line"
  status=$(sed -n 's/.*status=\([0-9]*\).*/\1/p' <<<"$line")
  count=$(sed -n 's/.*count=\([0-9]*\).*/\1/p' <<<"$line")
  digest=$(sed -n 's/.*digest=\([0-9a-f]*\).*/\1/p' <<<"$line")
  ns=$(sed -n 's/.*ns\/call=\([0-9.]*\).*/\1/p' <<<"$line")
  [ -n "$status" ] && [ -n "$count" ] && [ -n "$digest" ] && [ -n "$ns" ] ||
    die "unparsable output for $d: $line"
  printf '%s\t%s\t%s\t%s\t%s\n' "$d" "$status" "$count" "$digest" "$ns" >> "$out"
done

printf 'binary %s\n' "$bin"
printf 'binary.sha256 %s\n' "$(sha256sum "$bin" | cut -d' ' -f1)"
printf 'corpus %s\n' "$corpus"
printf 'toolchain %s\n' "$("$cc" --version | head -1)"
printf 'rerun %s\n' "$out"
