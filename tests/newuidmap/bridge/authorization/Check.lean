/-
The axiom census and executable witnesses for the authorization bridge.

`run.sh` builds the bridge module, elaborates this file, and requires exactly one
`#print axioms` report per listed declaration, naming only the repository's
allowed axioms with no `sorryAx`. The `#guard` rows are diagnostics over the
decision's truth table and the frozen tables, not kernel evidence; the kernel
statements live in `Sealean/Newuidmap/Bridge/Authorization.lean`. The trailing
`example`s are the witnesses the ledger names: both inhabitants of the backend
agreement premise, the two-sided decisions, the singleton self-map at the empty
backend, and the `funcAt?`/`callWith` instantiations on a concrete state.
-/
import Sealean.Newuidmap.Bridge.Authorization

open Sealean
open Sealean.C.Source
open Sealean.C.Source.Admission
open Sealean.Newuidmap.Bridge
open Sealean.Newuidmap

/-! ## Axiom census -/

#print axioms Sealean.Newuidmap.Bridge.BackendAnswers
#print axioms Sealean.Newuidmap.Bridge.BackendAgrees
#print axioms Sealean.Newuidmap.Bridge.cVerifyRangeWith
#print axioms Sealean.Newuidmap.Bridge.cVerifyRangesWith
#print axioms Sealean.Newuidmap.Bridge.cVerifyRangeWith_eq
#print axioms Sealean.Newuidmap.Bridge.cVerifyRangeWith_refines
#print axioms Sealean.Newuidmap.Bridge.cVerifyRangeWith_accept_authorized
#print axioms Sealean.Newuidmap.Bridge.cVerifyRangeWith_backend_covers
#print axioms Sealean.Newuidmap.Bridge.cVerifyRangeWith_zero
#print axioms Sealean.Newuidmap.Bridge.verifyRange_zero
#print axioms Sealean.Newuidmap.Bridge.zeroCount_backend_positive
#print axioms Sealean.Newuidmap.Bridge.cVerifyRangeWith_reject_negative
#print axioms Sealean.Newuidmap.Bridge.verifyRange_reject_negative
#print axioms Sealean.Newuidmap.Bridge.cVerifyRangeWith_reject_singleton_other
#print axioms Sealean.Newuidmap.Bridge.cVerifyRangeWith_singleton_selfmap
#print axioms Sealean.Newuidmap.Bridge.cVerifyRangeWith_is_answer
#print axioms Sealean.Newuidmap.Bridge.cVerifyRangesWith_eq
#print axioms Sealean.Newuidmap.Bridge.cVerifyRangesWith_reject_failstop
#print axioms Sealean.Newuidmap.Bridge.haveSubUids_libSig
#print axioms Sealean.Newuidmap.Bridge.haveSubUids_no_row
#print axioms Sealean.Newuidmap.Bridge.externExec_haveSubUids
#print axioms Sealean.Newuidmap.Bridge.externStep_unregistered_faults
#print axioms Sealean.Newuidmap.Bridge.externStep_haveSubUids_faults
#print axioms Sealean.Newuidmap.Bridge.haveSubUidsDeclPrefix
#print axioms Sealean.Newuidmap.Bridge.haveSubUids_frame_fits
#print axioms Sealean.Newuidmap.Bridge.funcAt?_libFuncBlock
#print axioms Sealean.Newuidmap.Bridge.callWith_indirect_faults
#print axioms Sealean.Newuidmap.Bridge.callWith_indirect_libFunc_faults

/-! ## Executable fixtures -/

-- The branch truth table: a positive answer accepts, a negative answer rejects,
-- the empty request is refused whatever the answer, and the singleton self-map
-- is accepted whatever the answer.
#guard decide (cVerifyRangeWith (fun _ _ => true) 1000 ⟨1000, 100, 2⟩ = true)
#guard decide (cVerifyRangeWith (fun _ _ => false) 1000 ⟨1000, 100, 2⟩ = false)
#guard decide (cVerifyRangeWith (fun _ _ => true) 1000 ⟨1000, 100, 0⟩ = false)
#guard decide (cVerifyRangeWith (fun _ _ => false) 1000 ⟨1000, 1000, 1⟩ = true)
-- A singleton row whose lower endpoint is not the caller's uid is rejected.
#guard decide (cVerifyRangeWith (fun _ _ => false) 7 ⟨8, 8, 1⟩ = false)
-- The frozen inventory's spellings exclude `have_sub_uids`.
#guard decide (Sealean.Extern.rows.all
  (fun r => decide (r.sym.toString ≠ "have_sub_uids")) = true)
-- The signature table registers the name.
#guard decide (Sealean.C.Source.libSig "have_sub_uids" =
  some ([.objPtr, .size, .size], .u8))
-- The all-zero traversal is rejected at the decision level.
#guard decide (cVerifyRangesWith (fun _ _ => true) 1000
  [⟨1000, 1000, 0⟩, ⟨1001, 1002, 0⟩] = false)

/-! ## Witnesses -/

-- The premise has an inhabitant at either backend shape: the file backend
-- (`twoRowVerifier`, `emptyVerifier`) and the plugin (`nssVerifier`).
example : BackendAgrees twoRowVerifier
    (haveSubUids twoRowVerifier.nss twoRowVerifier.file twoRowVerifier.owner) :=
  fun _ _ => rfl

example : BackendAgrees nssVerifier
    (haveSubUids nssVerifier.nss nssVerifier.file nssVerifier.owner) :=
  fun _ _ => rfl

example : BackendAgrees emptyVerifier
    (haveSubUids emptyVerifier.nss emptyVerifier.file emptyVerifier.owner) :=
  fun _ _ => rfl

-- Acceptance at the two-row file backend is `Authorized`, and a positive answer
-- covers the interval by snapshot-owned rows.
example : Authorized twoRowVerifier.rows twoRowVerifier.snap
    (MapRange.ofC ⟨1000, 100, 2⟩) :=
  cVerifyRangeWith_accept_authorized (v := twoRowVerifier)
    (ans := haveSubUids twoRowVerifier.nss twoRowVerifier.file twoRowVerifier.owner)
    (hans := fun _ _ => rfl) (r := ⟨1000, 100, 2⟩) (by decide)

example : Covers twoRowVerifier.rows twoRowVerifier.snap ⟨0, 100, 2⟩ :=
  cVerifyRangeWith_backend_covers (v := twoRowVerifier)
    (ans := haveSubUids twoRowVerifier.nss twoRowVerifier.file twoRowVerifier.owner)
    (hans := fun _ _ => rfl) (r := ⟨1000, 100, 2⟩) (by decide)

-- The singleton self-map is `Authorized` at the empty backend, and the decision
-- is the same answer for both answer functions on a non-empty non-self-map row.
example : Authorized emptyVerifier.rows emptyVerifier.snap selfMapRange :=
  Authorized.selfMap (ds := emptyVerifier.rows) (snap := emptyVerifier.snap)
    (m := selfMapRange) (by decide) (by decide)

example : cVerifyRangeWith (fun _ _ => true) 0 ⟨5, 100, 2⟩ = true := by decide

example : cVerifyRangeWith (fun _ _ => false) 0 ⟨5, 100, 2⟩ = false := by decide

-- The designator and an unknown value are both outside the function table, so
-- an indirect call through either faults `invalidPointer` in a concrete state.
def emptyCtx : ExecCtx :=
  { units := [], funcTable := [], globalDecls := [], enums := [], records := [] }

def noOracle : ExternOracle :=
  fun (_w : Sealean.Extern.World) (_name : String) (_vs : List Val) =>
    (none : Option (Sealean.Extern.World × Val))

def probeState : WState where
  obj := ⟨Mem.empty, fun _ _ => none⟩
  world := Sealean.Extern.World.heapOnly Mem.empty
  globals := []
  frames := []
  strings := []
  unit := none

example : emptyCtx.funcAt? (.ptr libFuncBlockBase 0) = none :=
  funcAt?_libFuncBlock emptyCtx (by simp [emptyCtx])

example (m : Machine) (fuel : Nat) :
    callWith emptyCtx noOracle m (fuel + 1) (.indirect .undef) [] .void probeState
      = .error .invalidPointer :=
  callWith_indirect_faults emptyCtx noOracle m fuel .undef [] .void (by rfl)
    probeState

example (m : Machine) (fuel : Nat) :
    callWith emptyCtx noOracle m (fuel + 1)
        (.indirect (.ptr libFuncBlockBase 0)) [] .void probeState
      = .error .invalidPointer :=
  callWith_indirect_libFunc_faults emptyCtx noOracle m fuel [] .void
    (by simp [emptyCtx]) probeState

