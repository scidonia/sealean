#!/usr/bin/env bash
# Build the source rules and the source-pinned pack kernel, scan the owned
# Lean files for `sorry`, pin the fixture SHA-256, run the optional Clang
# width/signedness diagnostic at LP64, and require the axiom census within
# {propext, Classical.choice, Quot.sound}.
#
# usage: check.sh [--help]
#
# Exit 0 when every check passed; 1 on a scan, fixture, diagnostic or axiom
# failure; 2 on a usage or setup error. It writes only a temporary directory
# and `.lake`.
set -uo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root" || exit 2

usage() {
  cat <<'EOF'
usage: check.sh [--help]
  build Sealean.C.Source.Rules and Sealean.C.Source.PackNonzero, scan for
  sorry, verify the pinned fixture SHA-256, run the Clang LP64 width and
  signedness diagnostic, and require the axiom census
  --help     show this message
EOF
}

case "${1:-}" in
  --help|-h)
    [ $# -eq 1 ] || { usage >&2; exit 2; }
    usage
    exit 0
    ;;
  "")
    ;;
  *)
    usage >&2
    exit 2
    ;;
esac

export LEAN_NUM_THREADS=1

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
else
  LAKE=${LAKE:-lake}
fi
export LAKE

stage=$(mktemp -d) || exit 2
trap 'rm -rf "$stage"' EXIT

if ! "$LAKE" build Sealean.C.Source.Rules Sealean.C.Source.PackNonzero; then
  exit 2
fi

owned_lean=(
  Sealean/C/Source/Rules.lean
  Sealean/C/Source/PackNonzero.lean
  tests/pack/AxiomCheck.lean
)
for f in "${owned_lean[@]}"; do
  if [ ! -f "$f" ]; then
    echo "setup: missing $f" >&2
    exit 2
  fi
done

status=0

# The source with `--` line comments and nested `/- -/` block comments removed,
# so a prose mention of a scan token cannot be read as a declaration.
code_only() {
  awk '
    BEGIN { depth = 0 }
    {
      line = $0; out = ""; i = 1
      while (i <= length(line)) {
        two = substr(line, i, 2)
        if (depth > 0) {
          if (two == "/-") { depth++; i += 2; continue }
          if (two == "-/") { depth--; i += 2; continue }
          i++; continue
        }
        if (two == "--") { break }
        if (two == "/-") { depth++; i += 2; continue }
        out = out substr(line, i, 1); i++
      }
      print out
    }' "$1"
}

sorry_hits=0
for f in "${owned_lean[@]}"; do
  hits=$(code_only "$f" | grep -nE '(^|[^A-Za-z0-9_])sorry([^A-Za-z0-9_]|$)' || true)
  if [ -n "$hits" ]; then
    echo "FAIL sorry-scan: sorry in $f" >&2
    printf '%s\n' "$hits" | sed "s|^|$f:|" >&2
    sorry_hits=1
  fi
done
if [ "$sorry_hits" -eq 0 ]; then
  echo "PASS sorry-scan"
else
  status=1
fi

fixture=c/pack_nonzero.c
fixture_sha=ed7792fd2a849c17a67ee59b8d25c239291417abbdd1f5fc4f7d585f5f598444
if [ ! -f "$fixture" ]; then
  echo "FAIL fixture-sha256: missing $fixture" >&2
  status=1
else
  actual_sha=$(sha256sum "$fixture" | awk '{print $1}')
  if [ "$actual_sha" = "$fixture_sha" ]; then
    echo "PASS fixture-sha256 $actual_sha"
  else
    echo "FAIL fixture-sha256: got $actual_sha, expected $fixture_sha" >&2
    status=1
  fi
  if head -n 1 "$fixture" | grep -Fq '# 1 "c/pack_nonzero.c"'; then
    echo "PASS fixture-marker"
  else
    echo "FAIL fixture-marker: expected '# 1 \"c/pack_nonzero.c\"'" >&2
    status=1
  fi
fi

if ! clang=$(command -v clang 2>/dev/null); then
  echo "SKIP clang-lp64: clang not found"
else
  clang_version=$(clang --version | head -n 1)
  flags=(-std=c11 -m64 -fsyntax-only -Wall -Wextra)
  cat > "$stage/clang_lp64.c" <<'EOF'
typedef unsigned char uint8_t;
typedef unsigned long uint64_t;
_Static_assert(sizeof(uint8_t) == 1, "uint8_t is one byte");
_Static_assert(sizeof(uint64_t) == 8, "uint64_t is eight bytes");
_Static_assert((uint8_t)-1 == 255, "uint8_t is unsigned");
_Static_assert((uint64_t)-1 == 18446744073709551615UL, "uint64_t is unsigned");
EOF
  if clang "${flags[@]}" -x c "$stage/clang_lp64.c" 2>"$stage/clang.err"; then
    echo "PASS clang-lp64: $clang_version flags=${flags[*]}"
  else
    cat "$stage/clang.err" >&2
    echo "FAIL clang-lp64: $clang_version flags=${flags[*]}" >&2
    status=1
  fi
  if clang "${flags[@]}" -x c "$fixture" 2>"$stage/clang_fixture.err"; then
    echo "PASS clang-fixture: $clang_version flags=${flags[*]}"
  else
    cat "$stage/clang_fixture.err" >&2
    echo "FAIL clang-fixture: $clang_version flags=${flags[*]}" >&2
    status=1
  fi
fi

census=(
  Sealean.C.Source.cPackProgram_check
  Sealean.C.Source.cPackProgram_typed
  Sealean.C.Source.cPack_satisfies
  Sealean.C.Source.cPack_result
  Sealean.C.Source.sRunN_append
  Sealean.C.Source.plugK
  Sealean.C.Source.SResume_not_ret
  Sealean.C.Source.SResume_plug_step
  Sealean.C.Source.SResumeRet_plug_step
  Sealean.C.Source.SStep_plug_step
  Sealean.C.Source.SRunN_plug_step
  Sealean.C.Source.sStep_seq
  Sealean.C.Source.sStep_block
  Sealean.C.Source.sStep_ite_true
  Sealean.C.Source.sStep_ite_false
  Sealean.C.Source.sStep_decl_seq
  Sealean.C.Source.sStep_assignLocal_seq
  Sealean.C.Source.sStep_assignHeap_seq
  Sealean.C.Source.sStep_retSome_stop
  Sealean.C.Source.sStep_loop_true
  Sealean.C.Source.sStep_loop_false
  Sealean.C.Source.sRunN_loop_iterations_from
  Sealean.C.Source.sRunN_loop_counted
  Sealean.C.Source.sRunN_loop_exit
)

if ! ax_out=$("$LAKE" env lean tests/pack/AxiomCheck.lean 2>&1); then
  printf '%s\n' "$ax_out"
  echo "FAIL axioms: AxiomCheck.lean failed to elaborate" >&2
  status=1
else
  printf '%s\n' "$ax_out"
  ax_ok=1
  for name in "${census[@]}"; do
    count=$(grep -cF "'${name}'" <<<"$ax_out" || true)
    if [ "$count" -ne 1 ]; then
      echo "FAIL axioms-${name}: expected exactly one report, found $count" >&2
      ax_ok=0
    fi
  done
  while IFS= read -r line; do
    names_part=${line#*\[}
    names_part=${names_part%\]}
    IFS=',' read -ra parts <<<"$names_part"
    for part in "${parts[@]}"; do
      ax=$(printf '%s' "$part" | tr -d '[:space:]')
      case "$ax" in
        ""|propext|Classical.choice|Quot.sound) ;;
        *)
          echo "FAIL axioms: unexpected axiom '${ax}' in: ${line}" >&2
          ax_ok=0
          ;;
      esac
    done
  done < <(grep "depends on axioms:" <<<"$ax_out" || true)
  if grep -q "sorryAx" <<<"$ax_out"; then
    echo "FAIL axioms: sorryAx present" >&2
    ax_ok=0
  fi
  if [ "$ax_ok" -eq 1 ]; then
    echo "PASS axioms"
  else
    status=1
  fi
fi

exit "$status"
