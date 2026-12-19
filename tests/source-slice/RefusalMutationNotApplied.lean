/-
Negative command fixture: a mutation whose original text does not occur in the
projection must fail elaboration reporting that it did not apply.
-/
import Sealean.C.Source.PinnedSlice

open Sealean.C.Source

private def sliceLayout : LayoutRegistry :=
  LayoutRegistry.extend shippedRegistry (fun _ => none)

pinnedSliceProgram RefuseMutationNotApplied
  (entry := "entry")
  (sig := ([.u64], .u64))
  (prelude := "")
  (types := [SliceType.mk "uint64_t" "unsigned long"])
  (macros := [])
  (layout := sliceLayout)
  (mutation := SliceMutation.mk "missing line" "missing line")
  (src := include_str "fixtures/slice_a.c.i")
