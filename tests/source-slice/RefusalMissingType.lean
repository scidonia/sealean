/-
Negative command fixture: reading a unit whose typedef is not supplied must
fail elaboration naming the missing type.
-/
import Sealean.C.Source.PinnedSlice

open Sealean.C.Source

private def sliceLayout : LayoutRegistry :=
  LayoutRegistry.extend shippedRegistry (fun _ => none)

pinnedSliceProgram RefuseMissingType
  (entry := "entry")
  (sig := ([.u32], .u32))
  (prelude := "")
  (types := [])
  (macros := [])
  (layout := sliceLayout)
  (mutation := SliceMutation.mk "return n;" "return n + 1;")
  (src := include_str "fixtures/missing_type.c.i")
