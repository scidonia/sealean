#!/usr/bin/env bash
# Build the newuidmap allocation module and require every theorem's axiom
# report to name only the repository's allowed axioms, with no `sorryAx`.
#
# Run from anywhere; the script locates the project root. `LAKE` may name the
# pinned lake executable (for an elan install, ~/.elan/bin/lake).
set -euo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$root"

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
else
  LAKE=${LAKE:-lake}
fi

"$LAKE" build Sealean.Newuidmap.Alloc
out=$("$LAKE" env lean tests/newuidmap/alloc/Check.lean 2>&1)
printf '%s\n' "$out"

theorems=(
  Sealean.Chunk.encodeInt_length
  Sealean.Chunk.encodeInt_all_bytes
  Sealean.Chunk.encode_u64_int_bytes
  Sealean.Alloc.zeroed_initialized
  Sealean.Alloc.prefixOf_size
  Sealean.Alloc.prefixOf_data_lt
  Sealean.Alloc.prefixOf_data_ge
  Sealean.Alloc.prefixOf_data_src_le
  Sealean.Alloc.writeBytes_size
  Sealean.Alloc.writeRange_bytes
  Sealean.Alloc.writeRange_initialized
  Sealean.Alloc.initialized_of_cells
  Sealean.Alloc.writeBytes_bytes
  Sealean.Mem.allocPrefix_next
  Sealean.Mem.allocPrefix_block
  Sealean.Mem.allocPrefix_blocks_self
  Sealean.Mem.allocPrefix_blocks_other
  Sealean.Mem.releaseBlock_zero
  Sealean.Mem.releaseBlock_ne
  Sealean.Mem.releaseBlock_next
  Sealean.Mem.releaseBlock_blocks_self
  Sealean.Mem.releaseBlock_blocks_other
  Sealean.Mem.reallocTo_next
  Sealean.Mem.reallocTo_blocks_new
  Sealean.Mem.reallocTo_blocks_new_null
  Sealean.Mem.reallocTo_blocks_other
  Sealean.Mem.reallocTo_cell_new
  Sealean.Mem.initializedRange_of_cells
  Sealean.Mem.initializedRange_size_le
  Sealean.Mem.store_u64_bytes
  Sealean.Mem.load_of_bytes
  Sealean.Mem.writeBytes_bytes
  Sealean.Mem.nextFresh_pos
  Sealean.Mem.nextFresh_blocks
  Sealean.Mem.allocZeroed_blocks_self
  Sealean.Mem.allocZeroed_next
  Sealean.Mem.allocZeroed_blocks_other
  Sealean.Mem.allocZeroed_block
  Sealean.freeTarget_eq_some
  Sealean.Owned.of_freeTarget
  Sealean.Newuidmap.mapRange_element_field_aligned
  Sealean.Newuidmap.mapRange_extent_covers_field
  Sealean.Newuidmap.mapRange_field_fits
  Sealean.Newuidmap.mapRange_field_load
  Sealean.Newuidmap.mapRange_record_load
  Sealean.Newuidmap.mapRange_store_preserves
  Sealean.Newuidmap.rangesOf_eq_c
  Sealean.Newuidmap.rangesOf_bound
  Sealean.Newuidmap.mapRangeArrayExtent_le_u64Max
  Sealean.Newuidmap.ulongDigits_eq
  Sealean.Newuidmap.bufSize_eq
  Sealean.Newuidmap.bufSize_int_bound
  Sealean.Newuidmap.bufSize_u64_bound
  Sealean.Newuidmap.bufSize_int_bound_of_argc
  Sealean.Newuidmap.callocKernel_satisfies
  Sealean.Newuidmap.calloc_success
  Sealean.Newuidmap.calloc_step
  Sealean.Newuidmap.calloc_refusal
  Sealean.Newuidmap.calloc_refusal_step
  Sealean.Newuidmap.calloc_zero_size
  Sealean.Newuidmap.xmallocKernel_satisfies
  Sealean.Newuidmap.xmalloc_exec_pre
  Sealean.Newuidmap.xmalloc_normal
  Sealean.Newuidmap.xmalloc_step
  Sealean.Newuidmap.xmalloc_exit_step
  Sealean.Newuidmap.xmalloc_exit_no_return
  Sealean.Newuidmap.freeC_exec_null
  Sealean.Newuidmap.freeC_exec_live
  Sealean.Newuidmap.freeCPre_live
  Sealean.Newuidmap.freeCKernel_satisfies
  Sealean.Newuidmap.freeC_null_step
  Sealean.Newuidmap.freeC_live_step
  Sealean.Newuidmap.free_consumes
  Sealean.Newuidmap.free_preserves_other
  Sealean.Newuidmap.reallocfSource_null
  Sealean.Newuidmap.reallocfSource_live
  Sealean.Newuidmap.reallocfKernel_satisfies
  Sealean.Newuidmap.reallocf_success
  Sealean.Newuidmap.reallocf_prefix
  Sealean.Newuidmap.reallocf_aliases_invalid
  Sealean.Newuidmap.reallocf_failure
  Sealean.Newuidmap.reallocf_releases_original
  Sealean.Newuidmap.reallocf_null_input
  Sealean.Newuidmap.reallocf_zero_size
  Sealean.Newuidmap.buffer_map_blocks_distinct
  Sealean.Newuidmap.buffer_map_frame
  Sealean.Newuidmap.calloc_refusal_witness
  Sealean.Newuidmap.xmalloc_failure_witness
  Sealean.Newuidmap.allocWriteFree_trace
)

status=0
for name in "${theorems[@]}"; do
  count=$(grep -c "^'${name}'" <<<"$out" || true)
  if [ "$count" -ne 1 ]; then
    echo "axioms: expected exactly one report for ${name}, found ${count}" >&2
    status=1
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
        echo "axioms: unexpected axiom '$ax' in: $line" >&2
        status=1
        ;;
    esac
  done
done < <(grep "depends on axioms:" <<<"$out")

if grep -q "sorryAx" <<<"$out"; then
  echo "axioms: sorryAx present" >&2
  status=1
fi

exit "$status"
