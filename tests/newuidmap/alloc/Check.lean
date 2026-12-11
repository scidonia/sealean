/-
The axiom census for the newuidmap allocation layer.

Every theorem the allocation page and the four helper contracts rest on is
reported here, including the internal encoding, heap and reallocation helpers.
`run.sh` elaborates this file and requires each report to name only the
repository's allowed axioms, with no `sorryAx`.
-/
import Sealean.Newuidmap.Alloc

#print axioms Sealean.Chunk.encodeInt_length
#print axioms Sealean.Chunk.encodeInt_all_bytes
#print axioms Sealean.Chunk.encode_u64_int_bytes
#print axioms Sealean.Alloc.zeroed_initialized
#print axioms Sealean.Alloc.prefixOf_size
#print axioms Sealean.Alloc.prefixOf_data_lt
#print axioms Sealean.Alloc.prefixOf_data_ge
#print axioms Sealean.Alloc.prefixOf_data_src_le
#print axioms Sealean.Alloc.writeBytes_size
#print axioms Sealean.Alloc.writeRange_bytes
#print axioms Sealean.Alloc.writeRange_initialized
#print axioms Sealean.Alloc.initialized_of_cells
#print axioms Sealean.Alloc.writeBytes_bytes
#print axioms Sealean.Mem.allocPrefix_next
#print axioms Sealean.Mem.allocPrefix_block
#print axioms Sealean.Mem.allocPrefix_blocks_self
#print axioms Sealean.Mem.allocPrefix_blocks_other
#print axioms Sealean.Mem.releaseBlock_zero
#print axioms Sealean.Mem.releaseBlock_ne
#print axioms Sealean.Mem.releaseBlock_next
#print axioms Sealean.Mem.releaseBlock_blocks_self
#print axioms Sealean.Mem.releaseBlock_blocks_other
#print axioms Sealean.Mem.reallocTo_next
#print axioms Sealean.Mem.reallocTo_blocks_new
#print axioms Sealean.Mem.reallocTo_blocks_new_null
#print axioms Sealean.Mem.reallocTo_blocks_other
#print axioms Sealean.Mem.reallocTo_cell_new
#print axioms Sealean.Mem.initializedRange_of_cells
#print axioms Sealean.Mem.initializedRange_size_le
#print axioms Sealean.Mem.store_u64_bytes
#print axioms Sealean.Mem.load_of_bytes
#print axioms Sealean.Mem.writeBytes_bytes
#print axioms Sealean.Mem.nextFresh_pos
#print axioms Sealean.Mem.nextFresh_blocks
#print axioms Sealean.Mem.allocZeroed_blocks_self
#print axioms Sealean.Mem.allocZeroed_next
#print axioms Sealean.Mem.allocZeroed_blocks_other
#print axioms Sealean.Mem.allocZeroed_block
#print axioms Sealean.freeTarget_eq_some
#print axioms Sealean.Owned.of_freeTarget
#print axioms Sealean.Newuidmap.mapRange_element_field_aligned
#print axioms Sealean.Newuidmap.mapRange_extent_covers_field
#print axioms Sealean.Newuidmap.mapRange_field_fits
#print axioms Sealean.Newuidmap.mapRange_field_load
#print axioms Sealean.Newuidmap.mapRange_record_load
#print axioms Sealean.Newuidmap.mapRange_store_preserves
#print axioms Sealean.Newuidmap.rangesOf_eq_c
#print axioms Sealean.Newuidmap.rangesOf_bound
#print axioms Sealean.Newuidmap.mapRangeArrayExtent_le_u64Max
#print axioms Sealean.Newuidmap.ulongDigits_eq
#print axioms Sealean.Newuidmap.bufSize_eq
#print axioms Sealean.Newuidmap.bufSize_int_bound
#print axioms Sealean.Newuidmap.bufSize_u64_bound
#print axioms Sealean.Newuidmap.bufSize_int_bound_of_argc
#print axioms Sealean.Newuidmap.callocKernel_satisfies
#print axioms Sealean.Newuidmap.calloc_success
#print axioms Sealean.Newuidmap.calloc_step
#print axioms Sealean.Newuidmap.calloc_refusal
#print axioms Sealean.Newuidmap.calloc_refusal_step
#print axioms Sealean.Newuidmap.calloc_zero_size
#print axioms Sealean.Newuidmap.xmallocKernel_satisfies
#print axioms Sealean.Newuidmap.xmalloc_exec_pre
#print axioms Sealean.Newuidmap.xmalloc_normal
#print axioms Sealean.Newuidmap.xmalloc_step
#print axioms Sealean.Newuidmap.xmalloc_exit_step
#print axioms Sealean.Newuidmap.xmalloc_exit_no_return
#print axioms Sealean.Newuidmap.freeC_exec_null
#print axioms Sealean.Newuidmap.freeC_exec_live
#print axioms Sealean.Newuidmap.freeCPre_live
#print axioms Sealean.Newuidmap.freeCKernel_satisfies
#print axioms Sealean.Newuidmap.freeC_null_step
#print axioms Sealean.Newuidmap.freeC_live_step
#print axioms Sealean.Newuidmap.free_consumes
#print axioms Sealean.Newuidmap.free_preserves_other
#print axioms Sealean.Newuidmap.reallocfSource_null
#print axioms Sealean.Newuidmap.reallocfSource_live
#print axioms Sealean.Newuidmap.reallocfKernel_satisfies
#print axioms Sealean.Newuidmap.reallocf_success
#print axioms Sealean.Newuidmap.reallocf_prefix
#print axioms Sealean.Newuidmap.reallocf_aliases_invalid
#print axioms Sealean.Newuidmap.reallocf_failure
#print axioms Sealean.Newuidmap.reallocf_releases_original
#print axioms Sealean.Newuidmap.reallocf_null_input
#print axioms Sealean.Newuidmap.reallocf_zero_size
#print axioms Sealean.Newuidmap.buffer_map_blocks_distinct
#print axioms Sealean.Newuidmap.buffer_map_frame
#print axioms Sealean.Newuidmap.calloc_refusal_witness
#print axioms Sealean.Newuidmap.xmalloc_failure_witness
#print axioms Sealean.Newuidmap.allocWriteFree_trace
