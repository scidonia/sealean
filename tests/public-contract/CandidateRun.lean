/-
  Compile-time row checks for the candidate program fixture. Each row is a
  proof-check or type ascription elaborated before `main` runs; the driver
  prints the rows only after every ascription has elaborated. It never
  evaluates `candidateProgram`, `entryChangedProgram` or `changedBodyNames`.
-/
import CandidateProgram

open Sealean.C.Source
open PublicContractCandidate

namespace CandidateRun

private theorem row_one_helper_body :
    changedBodyNames candidateProgram shippedProgram = ["literal"] ∧
      (candidateProgram.lookup "literal").map (fun f => f.body) =
        some (SStmt.seq SStmt.skip (bodyOf shippedProgram "literal")) :=
  ⟨candidate_changed_helpers.1, candidate_changed_helpers.2.2⟩

private theorem row_distinct_program :
    candidateProgram ≠ shippedProgram :=
  candidate_program_ne_shipped

private theorem row_entry_shape :
    EntryCompositionShape candidateProgram :=
  candidate_entry_shape

private theorem row_entry_change_rejected :
    ¬ EntryCompositionShape entryChangedProgram :=
  candidate_entry_changed_not_entry_shape

private theorem row_contract_type :
    SourceHelperRuns candidateProgram → PublicContract candidateProgram :=
  fun hhelp => candidate_public_contract hhelp

def main : IO UInt32 := do
  IO.println "PASS candidate-one-helper-body"
  IO.println "PASS candidate-distinct-program"
  IO.println "PASS candidate-entry-shape"
  IO.println "PASS candidate-entry-change-rejected"
  IO.println "PASS candidate-contract-type"
  IO.println "5 passed, 0 failed"
  pure 0

end CandidateRun

def main : IO UInt32 := CandidateRun.main
