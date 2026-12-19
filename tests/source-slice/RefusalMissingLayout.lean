/-
Negative command fixture: reading a unit whose struct tag is absent from the
supplied layout registry must fail elaboration naming the missing layout.
-/
import Sealean.C.Source.PinnedSlice

open Sealean.C.Source

private def sliceLayout : LayoutRegistry :=
  LayoutRegistry.extend shippedRegistry (fun _ => none)

pinnedSliceProgram RefuseMissingLayout
  (entry := "readLen")
  (sig := ([.ptr (.struct "sync_sem_t" 40 8), .u32], .u32))
  (prelude := "")
  (types := [SliceType.mk "uint32_t" "unsigned int"])
  (macros := [])
  (layout := sliceLayout)
  (mutation := SliceMutation.mk "*sem" "*s")
  (src := include_str "fixtures/missing_layout.c.i")
