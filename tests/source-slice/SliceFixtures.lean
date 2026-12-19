/-
The pinned-slice declarations staged for the behavior rows: two named slices
importing the same C function name, one with an explicit macro expansion, and
the existing field-store pinned slice expressed through the reader with its
existing mutation control.
-/
import Sealean.C.Source.PinnedSlice
import FieldStoreFixture

open Sealean.C.Source

/-- The explicit registry layered over the shipped registry without adding a
struct entry. -/
def sliceLayout : LayoutRegistry :=
  LayoutRegistry.extend shippedRegistry (fun _ => none)

/-- The unchanged field-store slice bytes, read from the existing fixture. -/
def fieldStoreSliceSrc : String :=
  include_str "../frontend/field-store/slice.c.i"

pinnedSliceProgram SliceA
  (entry := "entry")
  (sig := ([.u64], .u64))
  (prelude := "")
  (types := [SliceType.mk "uint64_t" "unsigned long"])
  (macros := [])
  (layout := sliceLayout)
  (mutation := SliceMutation.mk "return n + 1;" "return n + 2;")
  (src := include_str "fixtures/slice_a.c.i")

pinnedSliceProgram SliceB
  (entry := "entry")
  (sig := ([.u64], .u64))
  (prelude := "")
  (types := [SliceType.mk "uint64_t" "unsigned long"])
  (macros := [SliceMacro.mk "TWICE" ["x"] "((x) + (x))"])
  (layout := sliceLayout)
  (mutation := SliceMutation.mk "return TWICE(n) + 1;" "return TWICE(n) + 2;")
  (src := include_str "fixtures/slice_b.c.i")

pinnedSliceProgram FieldStoreSlice
  (entry := "syncSet")
  (sig := ([.ptr (.struct "sync_sem_t" 40 8), .u32], .void))
  (prelude := "")
  (types := [])
  (macros := [])
  (layout := syncSemRegistry)
  (mutation := SliceMutation.mk "sem->len = n;" "sem->len = 0;")
  (src := fieldStoreSliceSrc)
