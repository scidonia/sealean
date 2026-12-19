/-
Negative command fixture: a mutation that changes only source whitespace and
produces the same emitted program must fail elaboration reporting no change.
-/
import Sealean.C.Source.PinnedSlice

open Sealean.C.Source

private def sliceLayout : LayoutRegistry :=
  LayoutRegistry.extend shippedRegistry (fun _ => none)

pinnedSliceProgram RefuseMutationNoChange
  (entry := "entry")
  (sig := ([.u64], .u64))
  (prelude := "")
  (types := [SliceType.mk "uint64_t" "unsigned long"])
  (macros := [])
  (layout := sliceLayout)
  (mutation := SliceMutation.mk "return n + 1;" "return  n + 1;")
  (src := include_str "fixtures/slice_a.c.i")
