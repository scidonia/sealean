/-
The downstream external C-text route fixture: it imports only `Sealean.External`,
supplies its own layout registry and typedef, declares the opaque primitive
`external_opaque_add`, and imports local C helper bytes through the public
registry-aware pinned-slice and candidate commands and API wrappers.
-/
import Sealean.External

open Sealean
open Sealean.External
open Sealean.C.Source

/-- The layout registry used by the C-text routes. -/
def routeLayout : LayoutRegistry := shippedRegistry

/-- The supplied typedef entry for `uint64_t`. -/
def routeTypes : List SliceType :=
  [SliceType.mk "uint64_t" "unsigned long"]

/-- The explicit external inputs supplied to the pinned-slice API wrapper. -/
def routeInputs : ExternalInputs where
  layout := routeLayout
  prelude := ""
  types := routeTypes
  macros := []

/-- The opaque primitive's precondition. -/
def routeOpaqueAddPre (_args : List Val) (_m : Mem) : Bool := true

/-- The opaque primitive's postcondition. -/
def routeOpaqueAddPost (_args : List Val) (_m : Mem) (_v : Val) (_m' : Mem) : Prop :=
  True

/-- The caller-supplied opaque primitive `external_opaque_add`. -/
def routeOpaqueAdd : OpaquePrimitive where
  name := "external_opaque_add"
  params := [.size, .size]
  result := .u64
  pre := routeOpaqueAddPre
  post := routeOpaqueAddPost
  effect := {}
  assumptionId := "external.assumption.opaque_add"

/-- The effective registry: the opaque primitive layered over the shipped
default registry. -/
def routeRegistry : ExternRegistry :=
  addOpaque defaultExternRegistry routeOpaqueAdd

/- The pinned helper emitted through the registry-aware pinned-slice command. -/
pinnedSliceProgramWithExtern RoutePinnedHelper
  (entry := "helper")
  (sig := ([.u64], .void))
  (prelude := "")
  (types := routeTypes)
  (macros := [])
  (layout := routeLayout)
  (extern := routeRegistry)
  (mutation := SliceMutation.mk "external_opaque_add(x, 7)" "external_opaque_add(x, 8)")
  (src := include_str "fixtures/opaque_helper.c.i")

/- The candidate helper emitted through the registry-aware candidate command. -/
candidateProgramWithExtern RouteCandidateHelper
  (entry := "helper")
  (sig := ([.u64], .void))
  (layout := routeLayout)
  (extern := routeRegistry)
  (src := include_str "fixtures/opaque_candidate.c.i")

/- The candidate bound-result function emitted through the registry-aware
candidate command. -/
candidateProgramWithExtern RouteCandidateBound
  (entry := "bound")
  (sig := ([.u64], .u64))
  (layout := routeLayout)
  (extern := routeRegistry)
  (src := include_str "fixtures/opaque_candidate.c.i")

/-! ## Public API wrappers -/

/-- The pinned-slice request passed to `readExternalPinnedSlice`. -/
def routePinnedRequest : PinnedSliceRequest where
  entry := "helper"
  sig := ([.u64], .void)
  inputs := routeInputs.toSliceInputs
  mutation := SliceMutation.mk "external_opaque_add(x, 7)" "external_opaque_add(x, 8)"
  file := "<slice>"
  src := include_str "fixtures/opaque_helper.c.i"

/-- The pinned helper read through the public external API wrapper. -/
def routePinnedRead : Except SliceError PinnedSliceResult :=
  readExternalPinnedSlice routeRegistry routePinnedRequest

/-- The candidate source bytes used by the public API wrappers. -/
def routeCandidateSrc : String :=
  include_str "fixtures/opaque_candidate.c.i"

/-- The candidate helper imported through the public external API wrapper. -/
def routeCandidateImport : Except CandidateError Program :=
  importExternalCandidate routeRegistry routeLayout "helper" ([.u64], .void)
    routeCandidateSrc

/-- The candidate bound function imported through the public external API
wrapper. -/
def routeCandidateBoundImport : Except CandidateError Program :=
  importExternalCandidate routeRegistry routeLayout "bound" ([.u64], .u64)
    routeCandidateSrc
