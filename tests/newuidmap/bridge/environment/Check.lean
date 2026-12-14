/-
The kernel census and the checked witnesses of the environment bridge.

`tests/newuidmap/bridge/environment/run.sh` requires exactly one
`#print axioms` report per theorem below, each naming only `propext`,
`Classical.choice` and `Quot.sound`, and no `sorryAx` anywhere. The `example`s
instantiate each statement at a concrete input, including the executor-side
composition over the shared witness program. This file defines no bridge
function; it is elaborated with `lake env lean`.
-/
import Sealean.Newuidmap.Bridge.Environment

namespace Sealean.Newuidmap.Bridge

open Sealean.C.Source Sealean.C.Source.Admission

/-! ## The census -/

#print axioms envRows_eq
#print axioms envObs_eq
#print axioms executor_env_bridge
#print axioms envObs_numeric_two_sided
#print axioms envObs_no_uniform_correspondence
#print axioms shippedProgram_no_env
#print axioms extern_layer_env
#print axioms closure_env_units

/-! ## Fixture values -/

def aliceDb : List PwEntry := [⟨"alice", 1000⟩]

def line (s : String) : List Char := s.toList

/-! ## The witnesses -/

example :
    cEnvRows aliceDb [line "alice:100:2"] =
      rowsOf aliceDb [line "alice:100:2"] :=
  envRows_eq aliceDb [line "alice:100:2"]

example :
    cEnvObs aliceDb [] "alice" "alice" 100 2 =
      theoryEnvObs aliceDb [] 1000 "alice" "alice" 100 2 :=
  envObs_eq (db := aliceDb) (ls := []) (u := 1000) (owner := "alice")
    (field := "alice") (start := 100) (count := 2)
    (by
      intro e1 h1 e2 h2 hname
      simp only [aliceDb, List.mem_cons, List.mem_nil_iff, or_false] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all)
    (by
      intro e he
      simp only [aliceDb, List.mem_cons, List.mem_nil_iff, or_false] at he
      subst he
      decide)
    (by
      intro r hr
      simp [loadRows] at hr)
    (by decide)

example :
    SourceEnvRealizes sevenProg "seven" [] sevenState.obj.mem
      (fun _ => some (⟨[], none, false⟩ : EnvObs)) ⟨[], none, false⟩ := by
  have hrunmatch := executorRefines_witness.2
  cases h : runProgram sevenCtx noExternOracle "seven" sevenFuel sevenState [] with
  | error e =>
      rw [h] at hrunmatch
      cases hrunmatch
  | ok p =>
      obtain ⟨st', v⟩ := p
      exact executor_env_bridge _ ⟨[], [], "", "", 0, 0⟩
        ⟨st', v, h, rfl, by intro r _ _ _; rfl⟩
        executorRefines_witness.1

example : (cEnvObs numericDb [numericLineOwner] "1000" "1000" 100 2).covers = true :=
  envObs_numeric_two_sided.1.1

example : (theoryEnvObs numericDb [numericLineUid] 7 "1000" "1000" 100 2).covers = true :=
  envObs_numeric_two_sided.2.2

example : ¬ (∀ (db : List PwEntry) (ls : List (List Char)) (u : Nat)
    (field owner : String) (start count : Nat), PwNamesUnique db →
      owner ∈ (snapOf db u).names →
      (cEnvObs db ls field owner start count).covers =
        (theoryEnvObs db ls u field owner start count).covers) :=
  envObs_no_uniform_correspondence

example : programLookup shippedProgram "json_parse" ≠ none := by decide

example : externExec "getpwnam" Mem.empty [] = .error .undefinedValue :=
  (extern_layer_env.1 Mem.empty [])

example : closureUnits.contains "subordinateio" = true := by decide

end Sealean.Newuidmap.Bridge
