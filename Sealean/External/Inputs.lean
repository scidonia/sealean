/-
The explicit external inputs accepted by the stable downstream contract
interface.

A downstream proof layer supplies a prelude, generated typedef entries,
single-line macro definitions and a `LayoutRegistry`; `ExternalInputs` carries
them unchanged and `ExternalInputs.toSliceInputs` converts them to the
existing `Sealean.C.Source.SliceInputs` shape for `readPinnedSlice` and the
`pinnedSliceProgram` command. No layout derivation, preprocessing or macro
expansion is added: those remain the pinned-slice reader's explicit inputs.
-/
import Sealean.C.Source.PinnedSlice

namespace Sealean.External

open Sealean.C.Source

/-- Explicit inputs to an external body import: a supplied layout registry,
a verbatim prelude, generated typedef entries and single-line macro
definitions. -/
structure ExternalInputs where
  layout : LayoutRegistry
  prelude : String := ""
  types : List SliceType := []
  macros : List SliceMacro := []

/-- Convert external inputs to the pinned-slice reader's input shape without
changing any supplied value. -/
def ExternalInputs.toSliceInputs (inputs : ExternalInputs) : SliceInputs :=
  { prelude := inputs.prelude
    types := inputs.types
    macros := inputs.macros
    layout := inputs.layout }

end Sealean.External
