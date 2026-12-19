/-
Negative command fixture: a mutation whose original text occurs more than once
in the projection must fail elaboration reporting that it is ambiguous.
-/
import Sealean.C.Source.PinnedSlice

open Sealean.C.Source

private def sliceLayout : LayoutRegistry :=
  LayoutRegistry.extend shippedRegistry (fun _ => none)

pinnedSliceProgram RefuseMutationAmbiguous
  (entry := "entry")
  (sig := ([.u64], .u64))
  (prelude := "")
  (types := [SliceType.mk "uint64_t" "unsigned long"])
  (macros := [])
  (layout := sliceLayout)
  (mutation := SliceMutation.mk "uint64_t" "unsigned long")
  (src := include_str "fixtures/slice_a.c.i")
