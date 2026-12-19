import Sealean.C.Source.Public

open Sealean.C.Source

namespace PublicContractCandidate

def changedBodyNames (p q : Program) : List String :=
  p.funcs.filterMap fun f =>
    match q.lookup f.name with
    | some g => if g.body = f.body then none else some f.name
    | none => some f.name

noncomputable def candidateProgram : Program :=
  { funcs := shippedProgram.funcs.map fun f =>
      if f.name = "literal" then
        { f with body := SStmt.seq SStmt.skip f.body }
      else f }

noncomputable def entryChangedProgram : Program :=
  { funcs := shippedProgram.funcs.map fun f =>
      if f.name = "json_parse" then
        { f with body := SStmt.seq SStmt.skip f.body }
      else f }

theorem candidate_entry_shape :
    EntryCompositionShape candidateProgram := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨f, hf⟩ : ∃ g, candidateProgram.lookup "json_parse" = some g := ⟨_, rfl⟩
    refine ⟨f, hf, ?_, ?_, ?_⟩
    · have h : (candidateProgram.lookup "json_parse").map (fun f => f.params) =
          some lexParams := by decide
      rw [hf] at h
      exact Option.some.inj h
    · have h : (candidateProgram.lookup "json_parse").map (fun f => f.ret) =
          some .u64 := by decide
      rw [hf] at h
      exact Option.some.inj h
    · have h : (candidateProgram.lookup "json_parse").map (fun f => f.body) =
          some jsonParseBody := by decide
      rw [hf] at h
      exact Option.some.inj h
  · obtain ⟨f, hf⟩ : ∃ g, candidateProgram.lookup "json_lex" = some g := ⟨_, rfl⟩
    refine ⟨f, hf, ?_, ?_⟩
    · have h : (candidateProgram.lookup "json_lex").map (fun f => f.params) =
          some lexParams := by decide
      rw [hf] at h
      exact Option.some.inj h
    · have h : (candidateProgram.lookup "json_lex").map (fun f => f.ret) =
          some .u64 := by decide
      rw [hf] at h
      exact Option.some.inj h
  · obtain ⟨f, hf⟩ : ∃ g, candidateProgram.lookup "json_machine" = some g := ⟨_, rfl⟩
    refine ⟨f, hf, ?_, ?_⟩
    · have h : (candidateProgram.lookup "json_machine").map (fun f => f.params) =
          some machineParams := by decide
      rw [hf] at h
      exact Option.some.inj h
    · have h : (candidateProgram.lookup "json_machine").map (fun f => f.ret) =
          some .u64 := by decide
      rw [hf] at h
      exact Option.some.inj h

theorem candidate_program_ne_shipped :
    candidateProgram ≠ shippedProgram := by
  intro h
  have hL : candidateProgram.lookup "literal" = shippedProgram.lookup "literal" :=
    congrArg (fun q : Program => q.lookup "literal") h
  have hcand : (candidateProgram.lookup "literal").map (fun f => f.body) =
      some (SStmt.seq SStmt.skip (bodyOf shippedProgram "literal")) := by decide
  have hship : (shippedProgram.lookup "literal").map (fun f => f.body) =
      some (bodyOf shippedProgram "literal") := rfl
  rw [hL, hship] at hcand
  have hneq : SStmt.seq SStmt.skip (bodyOf shippedProgram "literal") ≠
      bodyOf shippedProgram "literal" := by decide
  exact hneq (Option.some.inj hcand).symm

theorem candidate_changed_helpers :
    changedBodyNames candidateProgram shippedProgram = ["literal"] ∧
      candidateProgram.funcs.map (fun f => f.name) =
        shippedProgram.funcs.map (fun f => f.name) ∧
      (candidateProgram.lookup "literal").map (fun f => f.body) =
        some (SStmt.seq SStmt.skip (bodyOf shippedProgram "literal")) := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · decide

theorem candidate_entry_changed_not_entry_shape :
    ¬ EntryCompositionShape entryChangedProgram := by
  intro h
  obtain ⟨f, hf, -, -, hbody⟩ := h.1
  have hlook : (entryChangedProgram.lookup "json_parse").map (fun g => g.body) =
      some (SStmt.seq SStmt.skip (bodyOf shippedProgram "json_parse")) := by decide
  rw [hf] at hlook
  have hfbody : f.body = SStmt.seq SStmt.skip (bodyOf shippedProgram "json_parse") :=
    Option.some.inj hlook
  have hneq : SStmt.seq SStmt.skip (bodyOf shippedProgram "json_parse") ≠
      jsonParseBody := by decide
  exact hneq (hfbody.symm.trans hbody)

theorem candidate_public_contract (hhelp : SourceHelperRuns candidateProgram) :
    PublicContract candidateProgram :=
  publicContract_of_helper_runs candidateProgram candidate_entry_shape hhelp

end PublicContractCandidate
