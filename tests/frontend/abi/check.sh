#!/usr/bin/env bash
# Build the object-model modules and run the ABI driver.
#
# usage: check.sh [--layouts | --laws | --controls | --docs | --help]
#
# With no argument every group runs, including the axiom census of `Check.lean`.
# With explicit flags only the named groups run. The layouts group emits the
# model's rows and diffs them against the projection of the frozen
# `c/newuidmap/admission/layouts.tsv`; the other groups run `AbiRun.lean`. The
# script writes only a temporary stage directory and `.lake`, and exits 0 when
# every selected row passed, 1 on a row failure and 2 on a usage or setup error.
set -uo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$root" || exit 2

usage() {
  cat <<'EOF'
usage: check.sh [--layouts | --laws | --controls | --docs | --help]
  --layouts   diff the model's packed rows against the frozen layouts.tsv
  --laws      run the concrete layout and memory witnesses
  --controls  mutate one datum per row and require the same checker to refuse
  --docs      require the page's literal assumption and exclusion phrases
  (no args)   run every group and the Check.lean axiom census
  --help      show this message
EOF
}

layouts=0
laws=0
controls=0
docs=0
selected=0

for arg in "$@"; do
  case "$arg" in
    --layouts)  layouts=1;  selected=1 ;;
    --laws)     laws=1;     selected=1 ;;
    --controls) controls=1; selected=1 ;;
    --docs)     docs=1;     selected=1 ;;
    --help|-h)
      if [ "$#" -ne 1 ]; then
        usage >&2
        exit 2
      fi
      usage
      exit 0
      ;;
    *)
      usage >&2
      exit 2
      ;;
  esac
done

census=0
if [ "$selected" -eq 0 ]; then
  layouts=1
  laws=1
  controls=1
  docs=1
  census=1
fi

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
else
  LAKE=${LAKE:-lake}
fi

stage=$(mktemp -d) || exit 2
trap 'rm -rf "$stage"' EXIT

if ! "$LAKE" build Sealean.C.Source.Abi Sealean.C.Source.Typeof; then
  exit 2
fi

status=0

if [ "$layouts" -eq 1 ]; then
  if ! "$LAKE" env lean --run tests/frontend/abi/AbiRun.lean --layouts \
      > "$stage/model.tsv"; then
    echo "FAIL layouts: the driver did not emit rows" >&2
    status=1
  else
    rows=$(wc -l < "$stage/model.tsv")
    awk -F'\t' 'NR > 1 { printf "%s\t%s\t%s\t%s\t%s\n", $1, $5, $6, $8, $9 }' \
      c/newuidmap/admission/layouts.tsv | sort > "$stage/pinned.tsv"
    sort "$stage/model.tsv" > "$stage/model.sorted"
    if [ "$rows" -ne 44 ]; then
      echo "FAIL layouts: model emitted $rows rows, expected 44" >&2
      status=1
    fi
    if diff -u "$stage/pinned.tsv" "$stage/model.sorted" > "$stage/layout.diff"; then
      echo "PASS layouts: 44 rows match c/newuidmap/admission/layouts.tsv"
    else
      echo "FAIL layouts: model rows differ from c/newuidmap/admission/layouts.tsv" >&2
      sed -n '1,80p' "$stage/layout.diff" >&2
      status=1
    fi
  fi
fi

run_driver() {
  local flag=$1
  "$LAKE" env lean --run tests/frontend/abi/AbiRun.lean "$flag"
  if [ "$?" -ne 0 ]; then
    status=1
  fi
}

if [ "$laws" -eq 1 ]; then
  run_driver --laws
fi

if [ "$controls" -eq 1 ]; then
  run_driver --controls
fi

if [ "$docs" -eq 1 ]; then
  run_driver --docs
fi

if [ "$census" -eq 1 ]; then
  if ! out=$("$LAKE" env lean tests/frontend/abi/Check.lean 2>&1); then
    printf '%s\n' "$out" >&2
    echo "FAIL axioms: Check.lean did not elaborate" >&2
    status=1
  else
    printf '%s\n' "$out"
    census_ok=1
    theorems=(
      Sealean.C.Obj.packStruct_sound
      Sealean.C.Obj.packStruct_nonoverlap
      Sealean.C.Obj.packUnion_sound
      Sealean.C.Obj.storeScalar_eff
      Sealean.C.Obj.storeScalar_load
      Sealean.C.Obj.storeScalar_load_canonical
      Sealean.C.Obj.byteView_storeScalar
      Sealean.C.Obj.storeScalar_frame
      Sealean.C.Obj.storeBit_loadBit
      Sealean.C.Obj.storeBit_frame
      Sealean.C.Obj.enum_store_load
      Sealean.C.Obj.enum_store_load_canonical
      Sealean.C.Obj.funcPtr_store_load
      Sealean.C.Obj.initRecord_zero
      Sealean.C.Obj.initRecord_designated
      Sealean.C.Obj.initRecord_designated_canonical
      Sealean.C.Obj.compoundLit_fresh
      Sealean.C.Obj.vaArg_advance
      Sealean.C.Obj.vaArg_exhausted
      Sealean.C.Source.abiLayoutPins
      Sealean.C.Source.ofSTy_size
      Sealean.C.Source.ofSTy_align
      Sealean.C.Source.abiRecord_coverage
      Sealean.C.Source.resolveType_named
      Sealean.C.Source.resolveType_typeof
      Sealean.C.Source.resolveType_sound
      Sealean.C.Source.checkTypeofLocal_sound
      Sealean.C.Source.checkTypeofLocal_typeof
      Sealean.C.Source.checkTypeofImport_sound
      Sealean.C.Source.checkTypeofLocal_objTy
    )
    for name in "${theorems[@]}"; do
      count=$(grep -c "^'${name}'" <<<"$out" || true)
      if [ "$count" -ne 1 ]; then
        echo "FAIL axioms: expected exactly one report for ${name}, found ${count}" >&2
        census_ok=0
      fi
    done
    while IFS= read -r line; do
      names=${line#*\[}
      names=${names%\]}
      IFS=',' read -ra parts <<<"$names"
      for part in "${parts[@]}"; do
        ax=$(printf '%s' "$part" | tr -d '[:space:]')
        case "$ax" in
          propext|Classical.choice|Quot.sound) ;;
          *)
            echo "FAIL axioms: unexpected axiom '$ax' in: $line" >&2
            census_ok=0
            ;;
        esac
      done
    done < <(grep "depends on axioms:" <<<"$out" || true)
    if grep -q "sorryAx" <<<"$out"; then
      echo "FAIL axioms: sorryAx present" >&2
      census_ok=0
    fi
    if [ "$census_ok" -eq 1 ]; then
      echo "PASS axioms: 30 reports within {propext, Classical.choice, Quot.sound}"
    else
      status=1
    fi
  fi
fi

exit "$status"
