/-
The stable downstream contract interface for external proof layers.

A downstream Lean library imports this facade to supply explicit layout and
prelude inputs, declare opaque primitive contracts, import a small admitted C
body through the existing pinned-slice/candidate readers, and consume and
compose its sequential single-thread theorem with named assumptions and
trust-boundary metadata, without editing SeaLean source.

The interface reuses the existing source-registry, typing, pinned-slice and
theorem surfaces unchanged. It adds no new semantics or Lake dependency, and
no compiler or C-source correspondence claim. Opaque contracts remain
explicit assumptions.
-/
import Sealean.External.Inputs
import Sealean.External.Contract
import Sealean.External.Compose
