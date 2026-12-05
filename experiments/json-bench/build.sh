#!/usr/bin/env bash
# Build the three benchmark arms:
#   ours      -- lean-llvm's flat validate-only C producer, plus a tape fold
#   simdjson  -- simdjson DOM parse and recursive digest
#   yyjson    -- yyjson 0.13.0 parse and recursive digest
#
# The lean-llvm producer is taken from the revision that still carries the
# measured flat lane (`kernel/json/tape_flat.c`). The sibling checkout is read
# with `git archive`; nothing in it is modified.
#
# Environment:
#   LEAN_LLVM       lean-llvm checkout (default: ../lean-llvm)
#   LEAN_LLVM_REV   revision carrying tape_flat (default: 649ec5b)
#   WORK            build directory (default: this directory's build/)
#   CC, CXX         compilers (default: clang, clang++)
#   SIMDJSON_DEV, SIMDJSON_LIB   simdjson outputs; realised with `nix build`
#                                when unset
set -euo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
work=${WORK:-$here/build}
lean=${LEAN_LLVM:-$(cd "$here/../../../lean-llvm" && pwd)}
rev=${LEAN_LLVM_REV:-649ec5b}
cc=${CC:-clang}
cxx=${CXX:-clang++}

die() { printf 'build: %s\n' "$*" >&2; exit 2; }

[ -d "$lean/.git" ] || die "no lean-llvm checkout at $lean (set LEAN_LLVM)"
command -v "$cc" >/dev/null || die "no $cc on PATH (set CC)"
command -v "$cxx" >/dev/null || die "no $cxx on PATH (set CXX)"

mkdir -p "$work/src" "$work/yyjson"

# --- lean-llvm's measured flat producer, from the named revision -----------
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
  die "our arm did not link"

# --- simdjson --------------------------------------------------------------
dev=${SIMDJSON_DEV:-}
lib=${SIMDJSON_LIB:-}
if [ -z "$dev" ] || [ -z "$lib" ]; then
  dev=$(nix build --no-link --print-out-paths 'nixpkgs#simdjson.dev') ||
    die "cannot realise simdjson.dev; set SIMDJSON_DEV"
  lib=$(nix build --no-link --print-out-paths 'nixpkgs#simdjson') ||
    die "cannot realise simdjson; set SIMDJSON_LIB"
fi
[ -f "$dev/include/simdjson.h" ] || die "absent $dev/include/simdjson.h"
[ -f "$lib/lib/libsimdjson.so" ] || die "absent $lib/lib/libsimdjson.so"
for arm in bench_simdjson bench_simdjson_od; do
  "$cxx" -O3 -march=x86-64-v3 -mpclmul -std=c++17 \
    -falign-loops=64 -falign-functions=64 -I"$dev/include" \
    "$here/$arm.cc" -L"$lib/lib" -lsimdjson -Wl,-rpath,"$lib/lib" \
    -o "$work/$arm" || die "$arm.cc did not build"
done

# --- yyjson 0.13.0 ---------------------------------------------------------
tarball=$work/yyjson/yyjson-0.13.0.tar.gz
want=34e0f62a2bc11ab20d601e8ca1cc2b2079503aa45119a19133d89d19b94a0fae
if [ ! -d "$work/yyjson/src" ]; then
  curl -sL https://github.com/ibireme/yyjson/archive/refs/tags/0.13.0.tar.gz \
    -o "$tarball" || die "cannot fetch yyjson 0.13.0"
  got=$(sha256sum "$tarball" | cut -d' ' -f1)
  [ "$got" = "$want" ] || die "yyjson tarball sha256 $got != $want"
  tar -xzf "$tarball" -C "$work/yyjson" --strip-components=1
fi
"$cc" -O3 -DNDEBUG -std=c11 -I "$work/yyjson/src" \
  -c "$work/yyjson/src/yyjson.c" -o "$work/yyjson.o" || die "yyjson.c did not build"
"$cc" -O3 -march=x86-64-v3 -std=gnu11 -I "$work/yyjson/src" \
  "$here/bench_yyjson.c" "$work/yyjson.o" -o "$work/bench_yyjson" ||
  die "yyjson arm did not link"

printf 'built under %s\n' "$work"
