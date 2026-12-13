/-
The environment bridge: the observable shared by the transcription, the
environment layer and the admission executor, and the theorems that relate
them.

The observable is the loaded delegation rows, the owner resolution at one
field, and the covering decision for one request (`EnvObs`). The
transcription's side (`cEnvObs`) computes it from the C parse, load and owner
resolution; the environment layer's side (`theoryEnvObs`) is the theory's
`rowsOf`/`resolveName`/`FileBackend.scan` observable. `envRows_eq` and
`envObs_eq` relate the two for every input in the non-numeric regime, with the
rows and owner components unconditional and only the covering decision
conditional. `executor_env_bridge` transfers a successful executor run to a
source run whose observable is the transcription's, under S1's
`ExecutorRefines` and the explicitly named heap-and-value agreement.
`envObs_numeric_two_sided` and `envObs_no_uniform_correspondence` restate the
numeric-login-name disposition at this observable. The remaining three
theorems pin the measured gaps the tree cannot yet discharge: no emitted source
program carries the environment entry points, the source extern transition
faults the environment library calls, and the environment units are in the
admitted closure whose typed bodies arrive only at gate time.
-/

import Sealean.Newuidmap.RefinementEnv
import Sealean.C.Source.Admission.Refinement
import Sealean.C.Source.Admission.Link
import Sealean.C.Source.Program
import Sealean.C.Source.Theorem

set_option maxRecDepth 1000000

namespace Sealean.Newuidmap.Bridge

open Sealean.C.Source Sealean.C.Source.Admission

/-- The environment observable: the loaded delegations, the owner resolution
at one field, and the covering decision for one request. -/
structure EnvObs where
  rows : List Delegation
  owner : Option Principal
  covers : Bool
  deriving DecidableEq, Repr

/-- The transcription's loaded rows. -/
def cEnvRows (db : List PwEntry) (ls : List (List Char)) : List Delegation :=
  (cLoadRows ls).filterMap (fun r =>
    (cResolveName db r.ownerField).map (fun p => (⟨p, r.start, r.count⟩ : Delegation)))

/-- The transcription's owner resolution at one field. -/
def cEnvOwner (db : List PwEntry) (field : String) : Option Principal :=
  cResolveName db field

/-- The transcription's observable. -/
def cEnvObs (db : List PwEntry) (ls : List (List Char)) (field owner : String)
    (start count : Nat) : EnvObs where
  rows := cEnvRows db ls
  owner := cEnvOwner db field
  covers := cHaveRange db ls owner start count

/-- The environment layer's observable. -/
def theoryEnvObs (db : List PwEntry) (ls : List (List Char)) (u : Nat)
    (field owner : String) (start count : Nat) : EnvObs where
  rows := rowsOf db ls
  owner := resolveName db field
  covers := (FileBackend.scan (snapOf db u) (rowsOf db ls)).hasRange owner start count

/-- The executor-side environment bridge: a successful run whose executor
heap reads the transcription's observable under the named projection, and
every source result the refinement predicate would match agrees with that
executor heap on the projection. -/
def EnvExecutorBridge (readEnv : Mem → Option EnvObs) (ctx : ExecCtx)
    (o : Sealean.C.Source.ExternOracle) (entry : String) (fuel : Nat)
    (st : WState) (p : Program) (args : List Val) (a : EnvObs) : Prop :=
  ∃ st' v, runProgram ctx o entry fuel st args = .ok (st', v) ∧
    readEnv st'.obj.mem = some a ∧
      ∀ r : SourceResult, CReturns p entry args st.obj.mem r →
        AllMaximalSourceRunsReturn p entry args st.obj.mem r →
          r.v = v → readEnv r.mem = readEnv st'.obj.mem

/-- The source outcome's environment observable, read out of the returned
heap by the explicit projection. -/
def obsEnv (readEnv : Mem → Option EnvObs) : SOutcome → Option EnvObs
  | .ret _ m => readEnv m
  | _ => none

/-- The source relation realizes the environment observable: the entry returns,
every maximal run returns the same result, and that result's heap reads the
observable. -/
def SourceEnvRealizes (p : Program) (entry : String) (args : List Val) (mem0 : Mem)
    (readEnv : Mem → Option EnvObs) (a : EnvObs) : Prop :=
  ∃ r : SourceResult, CReturns p entry args mem0 r ∧
    AllMaximalSourceRunsReturn p entry args mem0 r ∧
      obsEnv readEnv (.ret r.v r.mem) = some a

theorem envRows_eq (db : List PwEntry) (ls : List (List Char)) : cEnvRows db ls = rowsOf db ls := by
  sorry

theorem envObs_eq {db : List PwEntry} {ls : List (List Char)} {u : Nat} (hdb : PwNamesUnique db) (hn : NonNumericNames db) (ho : NonNumericOwners db ls) {owner : String} (howner : owner ∈ (snapOf db u).names) (field : String) (start count : Nat) : cEnvObs db ls field owner start count = theoryEnvObs db ls u field owner start count := by
  sorry

theorem executor_env_bridge {ctx : ExecCtx} {o : Sealean.C.Source.ExternOracle} {entry : String} {fuel : Nat} {st : WState} {p : Program} {args : List Val} {a : EnvObs} (readEnv : Mem → Option EnvObs) : EnvExecutorBridge readEnv ctx o entry fuel st p args a → ExecutorRefines ctx o entry fuel st p args → SourceEnvRealizes p entry args st.obj.mem readEnv a := by
  sorry

theorem envObs_numeric_two_sided : ((cEnvObs numericDb [numericLineOwner] "1000" "1000" 100 2).covers = true ∧ (theoryEnvObs numericDb [numericLineOwner] 7 "1000" "1000" 100 2).covers = false) ∧ ((cEnvObs numericDb [numericLineUid] "1000" "1000" 100 2).covers = false ∧ (theoryEnvObs numericDb [numericLineUid] 7 "1000" "1000" 100 2).covers = true) := by
  sorry

theorem envObs_no_uniform_correspondence : ¬ (∀ (db : List PwEntry) (ls : List (List Char)) (u : Nat) (field owner : String) (start count : Nat), PwNamesUnique db → owner ∈ (snapOf db u).names → (cEnvObs db ls field owner start count).covers = (theoryEnvObs db ls u field owner start count).covers) := by
  sorry

theorem shippedProgram_no_env : programLookup shippedProgram "subordinate_parse" = none ∧ programLookup shippedProgram "find_range" = none ∧ programLookup shippedProgram "have_range" = none ∧ programLookup shippedProgram "commonio_next" = none ∧ programLookup shippedProgram "getpw_uid_or_nam" = none := by
  sorry

theorem extern_layer_env : (∀ (m : Mem) (vs : List Val), externExec "getpwnam" m vs = .error .undefinedValue) ∧ (∀ (m : Mem) (vs : List Val), externExec "getpwuid" m vs = .error .undefinedValue) := by
  sorry

theorem closure_env_units : ["subordinateio", "xgetpwnam", "xgetpwuid", "commonio"].all (fun u => closureUnits.contains u) = true := by
  sorry

end Sealean.Newuidmap.Bridge
