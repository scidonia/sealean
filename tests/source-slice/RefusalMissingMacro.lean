/-
Negative command fixture: reading a unit that calls an uppercase identifier not
supplied as a macro must fail elaboration naming the missing macro.
-/
import Sealean.C.Source.PinnedSlice

open Sealean.C.Source

private def sliceLayout : LayoutRegistry :=
  LayoutRegistry.extend shippedRegistry (fun _ => none)

pinnedSliceProgram RefuseMissingMacro
  (entry := "entry")
  (sig := ([.u64], .u64))
  (prelude := "")
  (types := [SliceType.mk "uint64_t" "unsigned long"])
  (macros := [])
  (layout := sliceLayout)
  (mutation := SliceMutation.mk "return SCALE(n);" "return SCALE(n) + 1;")
  (src := include_str "fixtures/missing_macro.c.i")
