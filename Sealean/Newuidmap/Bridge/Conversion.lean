/-
The conversion pilot's measured gap: seven kernel-checked facts about the
emitted source program, the extern layer and the registered conversion
contract.

The emitted translation unit is the JSON reader's, and holds no conversion
function, so `a2i` has no return in the bridge's vocabulary. The source
execution has no address for a register local, so the `a2i` call sites stop at
`&v`. The extern layer gives `strtoumax` a signature and no transition, so a
`strtoumax` call step can only fault. The registered contract is base-10 only
in both halves and its dispatch yields nothing at base 0, and the source layer
projects only the heap out of the contract world, so `errno` is not observable.
-/
import Sealean.Newuidmap.Bridge.Interface
import Sealean.C.Source.Program
import Sealean.C.Source.Theorem
import Sealean.C.Source.ExternStep
import Sealean.Semantics.ExternString

set_option maxRecDepth 1000000

namespace Sealean.Newuidmap.Bridge

open Sealean.C.Source

/-! ## The emitted program holds no conversion function -/

/-- The emitted translation unit has no conversion function, and `a2i` never
returns on it: the conversion chain is not a function of the emitted program. -/
theorem shippedProgram_no_conversion (args : List Val) (m : Mem)
    (r : SourceResult) :
    programLookup shippedProgram "a2i" = none ∧
      programLookup shippedProgram "strtou_noneg" = none ∧
      programLookup shippedProgram "strtou_" = none ∧
      programLookup shippedProgram "strtoi_" = none ∧
      programLookup shippedProgram "strtoumax" = none ∧
      ¬ CReturns shippedProgram "a2i" args m r := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨f, hf, -⟩
  have h : Program.lookup shippedProgram "a2i" = none := by decide
  rw [h] at hf
  cases hf

/-! ## The extern layer -/

/-- `strtoumax` has a registered signature and no transition: the extern
transition table has one entry (`memcpy`), and every other name faults. -/
theorem extern_layer_strtoumax :
    libSig "strtoumax" = some ([.objPtr, .objPtr, .size], .u64) ∧
      (∀ (name : String), name ≠ "memcpy" → ∀ (m : Mem) (vs : List Val),
        externExec name m vs = .error .undefinedValue) := by
  constructor
  · decide
  · intro name h m vs
    simp [externExec, h]

/-- A state at a `strtoumax` call can only fault: no continuation ever reads a
parse result from the call. -/
theorem sStep_strtoumax_externCall {env : Env} {m : Mem} {p : Program}
    {retTy : STy} {args : List SExpr} {dest : Option (VarName × STy)}
    {k : SCont} {o : SOutcome}
    (h : SStep ⟨env, m, p, retTy, .externCall "strtoumax" args dest, k⟩ o) :
    ∃ f : Fault, o = .fault f := by
  have hs := extern_layer_strtoumax.1
  have hex : ∃ f : Fault, externCallExec env m "strtoumax" args = .error f := by
    simp only [externCallExec, hs]
    cases hh : evalLibArgs env m args [.objPtr, .objPtr, .size] with
    | error f => exact ⟨f, rfl⟩
    | ok vs =>
        exact ⟨.undefinedValue,
          extern_layer_strtoumax.2 "strtoumax" (by decide) m vs⟩
  obtain ⟨f, hf⟩ := hex
  cases h with
  | externOk _ hx _ _ => rw [hx] at hf; cases hf
  | externCallFault _ _ => exact ⟨_, rfl⟩
  | externDestCastFault _ _ _ => exact ⟨_, rfl⟩
  | externUnresolved _ => exact ⟨_, rfl⟩

/-! ## The registered contract is base-10 only -/

/-- The registered `strtoumax` row covers neither half of a base-0 call: its
precondition and both postcondition branches require the base-10 argument. -/
theorem strtoumax_contract_base_zero (w w' : Sealean.Extern.World) (v : Val)
    (b : Block) (o : Offset) (eb : Block) (eo : Offset) :
    Sealean.Extern.strtoPre w [.ptr b o, .ptr eb eo, .int 0] = false ∧
      ¬ Sealean.Extern.strtoumaxPost w [.ptr b o, .ptr eb eo, .int 0] w' v := by
  constructor
  · simp [Sealean.Extern.strtoPre]
  · intro h
    rcases h with ⟨_, _, _, _, _, _, _, hargs, _⟩ |
      ⟨_, _, _, _, _, _, _, hargs, _⟩
    · exact absurd hargs (by simp)
    · exact absurd hargs (by simp)

/-- The contract dispatch, not only the predicates, yields nothing at base 0. -/
theorem contractCall_strtoumax_base_zero (w : Sealean.Extern.World)
    (b : Block) (o : Offset) (eb : Block) (eo : Offset) :
    contractCall Sealean.Extern.strtoumaxContract w
      [.ptr b o, .ptr eb eo, .int 0] = none := by
  simp [contractCall, Sealean.Extern.strtoumaxContract,
    Sealean.Extern.strtoumaxCore, Sealean.Extern.Core.toContract,
    Sealean.Extern.strtoPre]

/-- The source layer's extern projection forgets `errno`: every
contract-dispatched result reaches the execution heap through `memOfWorld`,
which reads only `mem`. -/
theorem memOfWorld_errno_blind (w : Sealean.Extern.World)
    (e : Option Sealean.Extern.Errno) :
    memOfWorld { w with errno := e } = memOfWorld w := by
  rfl

/-! ## A local has no address -/

/-- A register local has no address in the source execution: `evalAddr` on a
variable faults `addressOfLocal`, so an address-taken scalar local stops a run. -/
theorem evalAddr_local_faults (env : Env) (m : Mem) (x : VarName) (t : STy) :
    Sealean.C.Source.evalAddr env m (.var x t) = .error .addressOfLocal := by
  rfl

end Sealean.Newuidmap.Bridge
