/-
The first admitted call-and-return path through the independent source
semantics, for the shipped parser's entry on two leading spaces followed by
`null` at capacity three: the entry's `json_lex` call (the whitespace skip, the
nested `scan_token` and `literal` calls, and the committed `null` record at tape
word 2), its `json_machine` call (with the nested `grammar_step` step), both
header stores at tape words 0 and 1, the return to the caller, and the public
decode of the committed tape.

The theorems name the concrete argument lists, the concrete heap after each
store, and the caller-frame relation, and relate the source run to the model's
public observation of the same input.
-/

import Sealean.C.Source.Theorem
import Sealean.Json.CBoundary
import Sealean.Examples.ParserFull
import Sealean.Examples.ParserSlice
import Sealean.Examples.Emit

set_option maxRecDepth 1000000

namespace Sealean.C.Source

open Sealean (Val Mem Block Offset Env Fault)
open Sealean.Json (Bytes)
open Sealean.Examples

/-- The input: two spaces then `null`. -/
def wsNull : Bytes := [0x20, 0x20, 0x6E, 0x75, 0x6C, 0x6C]

/-- The admitted entry call's arguments. -/
def callArgs : List Val := [.ptr 1 0, .int 6, .ptr 2 0, .int 3]

/-- The caller's initial heap: the input in block 1, a three-word tape in block 2. -/
def callInit : Mem := fullWitnessMem wsNull 3

/-- `literal`'s arguments at the `null` branch of `scan_token`. -/
def literalArgs : List Val := [.ptr 1 0, .int 2, .int 6]

/-- `scan_token`'s arguments at the cursor past the leading spaces. -/
def scanArgs : List Val := [.ptr 1 0, .int 2, .int 6]

/-- `grammar_step`'s arguments at the machine's first step. -/
def grammarArgs : List Val := [.int 0, .int 6]

/-- `json_machine`'s arguments from the lexer's `r = 16`. -/
def machineArgs : List Val := [.ptr 2 0, .int 1]

/-- The parameter list of `literal` and `scan_token`. -/
def dataParams : List (String × STy) :=
  [("p", .ptr .u8), ("i", .u64), ("n", .u64)]

/-- The parameter list of `json_lex` and `json_parse`. -/
def lexParams : List (String × STy) :=
  [("data", .ptr .u8), ("n", .u64), ("tape", .ptr .u64), ("cap", .u64)]

/-- The parameter list of `grammar_step`. -/
def grammarParams : List (String × STy) := [("st", .u64), ("tag", .u64)]

/-- The parameter list of `json_machine`. -/
def machineParams : List (String × STy) :=
  [("tape", .ptr .u64), ("count", .u64)]

/-- A successful `u64` store; the initial heap is returned if the store faults. -/
def storeU64 (m : Mem) (b : Block) (o : Offset) (w : Int) : Mem :=
  match m.store .u64 b o (.int w) with
  | .ok m' => m'
  | .error _ => m

/-- The heap after the lexer commits the packed `null` record at tape word 2. -/
def lexMem : Mem := storeU64 callInit 2 16 103079215142

/-- The heap after the entry's status store at tape word 0. -/
def headerMem : Mem := storeU64 lexMem 2 0 0

/-- The heap after the entry's count store at tape word 1. -/
def finalMem : Mem := storeU64 headerMem 2 8 1

/-- The observable source-to-model relation: same returned value, same public
decode at the caller's tape. The type is shared, so this is the identity on the
`(Val, Mem)` pair as far as the model theorem determines it. -/
def SourceModelAgrees (r : SourceResult) (v : Val) (m' : Mem) : Prop :=
  r.v = v ∧
    Json.decodePublicResult r.mem 2 0 = Json.decodePublicResult m' 2 0

theorem sRunN_append {s s' : SState} {n : Nat}
    (h : SRunN s n (.step s')) {n' : Nat} {o : SOutcome}
    (h' : SRunN s' n' o) : SRunN s (n + n') o := by
  have general : ∀ (s : SState) (n : Nat) (o' : SOutcome),
      SRunN s n o' → ∀ (s' : SState) (n' : Nat) (o : SOutcome),
      o' = .step s' → SRunN s' n' o → SRunN s (n + n') o := by
    intro s n o' hrun
    induction hrun with
    | zero s =>
        intro s' n' o heq h'
        cases heq
        simpa using h'
    | ret hstep =>
        intro s' n' o heq h'
        cases heq
    | fault hstep =>
        intro s' n' o heq h'
        cases heq
    | step hstep ht ih =>
        intro s' n' o heq h'
        subst heq
        have hrec := ih s' n' o rfl h'
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using SRunN.step hstep hrec
  exact general s n (.step s') h s' n' o rfl h'

theorem call_admitted :
    SourceAdmittedCall shippedProgram callArgs callInit wsNull 3 := by
  refine ⟨shippedProgram_entry, ?_⟩
  simpa [callArgs, callInit, wsNull] using
    Json.fullWitnessSourceCall wsNull 3 (by decide) (by decide) (by decide)

theorem wsNull_reference :
    Sealean.Examples.refStatus wsNull 3 = .ok ∧
      Sealean.Examples.refLex wsNull = [⟨.null, 2, 6⟩] ∧
      Json.cEntryObservation wsNull 3 =
        { status := .ok, refusal := none, tokens := [⟨.null, 2, 6⟩] } ∧
      Sealean.Examples.refStatus wsNull 2 = .outOfCapacity ∧
      Json.cEntryObservation wsNull 2 =
        { status := .outOfCapacity, refusal := some ⟨0, 0, 0, 0⟩, tokens := [] } := by
  have htok : Sealean.Json.Walk.tokenize wsNull = some [⟨.null, 2, 6⟩] := by
    have h0 : Sealean.Json.Walk.tokenizeFrom wsNull 0 =
        (Sealean.Json.Walk.tokenizeFrom wsNull 6).map
          (fun rest => ⟨.null, 2, 6⟩ :: rest) :=
      Sealean.Json.Walk.tokenizeFrom_step (bs := wsNull) (i := 0)
        (tk := ⟨.null, 2, 6⟩) (by rw [wsNull]; decide) (by rw [wsNull]; decide)
    have h6 : Sealean.Json.Walk.tokenizeFrom wsNull 6 = some [] :=
      Sealean.Json.Walk.tokenizeFrom_end wsNull (i := 6) (by rw [wsNull]; decide)
    rw [Sealean.Json.Walk.tokenize, h0, h6]
    rfl
  have hlex : Sealean.Examples.refLex wsNull = [⟨.null, 2, 6⟩] :=
    Sealean.Examples.refLex_eq_of_tokenize htok
  have hstatus : Sealean.Examples.refStatus wsNull 3 = .ok := by
    unfold Sealean.Examples.refStatus
    rw [if_neg (by rw [wsNull]; decide)]
    rw [if_neg (by rw [hlex]; decide)]
    rw [if_neg (by rw [htok]; simp)]
    rw [hlex]
    decide
  have hstatus2 : Sealean.Examples.refStatus wsNull 2 = .outOfCapacity := by
    rw [Sealean.Examples.refStatus_outOfCapacity_iff]
    refine ⟨by rw [wsNull]; decide, ?_⟩
    rw [hlex]
    decide
  refine ⟨hstatus, hlex, ?_, hstatus2, ?_⟩
  · simp [Json.cEntryObservation, hstatus, hlex]
  · simp [Json.cEntryObservation, hstatus2]

theorem literal_body_run (k : SCont) :
    ∃ (n : Nat) (env' : Env),
      SRunN ⟨bindParams dataParams literalArgs, callInit, shippedProgram,
          .u64, bodyOf shippedProgram "literal", k⟩ n
        (.step ⟨env', callInit, shippedProgram, .u64,
          .ret (some (.var "r" .u64)), k⟩) ∧
      evalExpr env' callInit (.var "r" .u64) = .ok (.int 6) := by
  apply Exists.intro
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.iteTrue rfl
    apply SRunN.step
    · exact SStep.assignLocal (v := .int 6) (v' := .int 6) rfl rfl SResume.seq
    exact SRunN.zero _
  · rfl

theorem scan_token_body_run (k : SCont) :
    ∃ (n : Nat) (env' : Env),
      SRunN ⟨bindParams dataParams scanArgs, callInit, shippedProgram,
          .u64, bodyOf shippedProgram "scan_token", k⟩ n
        (.step ⟨env', callInit, shippedProgram, .u64,
          .ret (some (.var "r" .u64)), k⟩) ∧
      evalExpr env' callInit (.var "r" .u64) = .ok (.int 102) := by
  apply Exists.intro
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.iteFalse rfl
    apply SRunN.step
    · exact SStep.iteFalse rfl
    apply SRunN.step
    · exact SStep.iteFalse rfl
    apply SRunN.step
    · exact SStep.iteFalse rfl
    apply SRunN.step
    · exact SStep.iteFalse rfl
    apply SRunN.step
    · exact SStep.iteFalse rfl
    apply SRunN.step
    · exact SStep.iteFalse rfl
    apply SRunN.step
    · exact SStep.iteTrue rfl
    apply SRunN.step
    · exact SStep.seqStep
    obtain ⟨fn, hfn⟩ : ∃ g, shippedProgram.lookup "literal" = some g := ⟨_, rfl⟩
    have hparams : fn.params = dataParams := by
      have h : (shippedProgram.lookup "literal").map (fun f => f.params) =
          some dataParams := by decide
      rw [hfn] at h
      exact Option.some.inj h
    have hret : fn.ret = .u64 := by
      have h : (shippedProgram.lookup "literal").map (fun f => f.ret) = some .u64 := by
        decide
      rw [hfn] at h
      exact Option.some.inj h
    have hbody : fn.body = bodyOf shippedProgram "literal" := by
      simp [bodyOf, hfn]
    apply SRunN.step
    · refine SStep.call (fn := fn) (vs := literalArgs) hfn ?_
      rw [hparams]
      rfl
    rw [hparams, hret, hbody]
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.iteTrue rfl
    apply SRunN.step
    · exact SStep.assignLocal (v := .int 6) (v' := .int 6) rfl rfl SResume.seq
    apply SRunN.step
    · refine SStep.retSome (v := .int 6) (v' := .int 6) rfl rfl ?_
      exact SResumeRet.frameSome rfl SResume.seq
    apply SRunN.step
    · exact SStep.iteTrue rfl
    apply SRunN.step
    · exact SStep.assignLocal (v := .int 102) (v' := .int 102) rfl rfl SResume.seq
    exact SRunN.zero _
  · rfl

theorem json_lex_body_run (k : SCont) :
    ∃ (n : Nat) (env' : Env),
      SRunN ⟨bindParams lexParams callArgs, callInit, shippedProgram,
          .u64, bodyOf shippedProgram "json_lex", k⟩ n
        (.step ⟨env', lexMem, shippedProgram, .u64,
          .ret (some (.arith .mul (.var "k" .u64) (.num 16 .int) .u64)), k⟩) ∧
      evalExpr env' lexMem
          (.arith .mul (.var "k" .u64) (.num 16 .int) .u64) = .ok (.int 16) := by
  apply Exists.intro
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.loopEnter (SResume.loopTrue rfl)
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.loopEnter (SResume.loopTrue rfl)
    apply SRunN.step
    · exact SStep.assignLocal (v := .int 1) (v' := .int 1) rfl rfl
        (SResume.loopTrue rfl)
    apply SRunN.step
    · exact SStep.assignLocal (v := .int 2) (v' := .int 2) rfl rfl
        (SResume.loopFalse rfl SResume.seq)
    apply SRunN.step
    · exact SStep.iteTrue rfl
    apply SRunN.step
    · exact SStep.seqStep
    obtain ⟨fn, hfn⟩ : ∃ g, shippedProgram.lookup "scan_token" = some g := ⟨_, rfl⟩
    have hparams : fn.params = dataParams := by
      have h : (shippedProgram.lookup "scan_token").map (fun f => f.params) =
          some dataParams := by decide
      rw [hfn] at h
      exact Option.some.inj h
    have hret : fn.ret = .u64 := by
      have h : (shippedProgram.lookup "scan_token").map (fun f => f.ret) = some .u64 := by
        decide
      rw [hfn] at h
      exact Option.some.inj h
    have hbody : fn.body = bodyOf shippedProgram "scan_token" := by
      simp [bodyOf, hfn]
    apply SRunN.step
    · refine SStep.call (fn := fn) (vs := scanArgs) hfn ?_
      rw [hparams]
      rfl
    rw [hparams, hret, hbody]
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.iteFalse rfl
    apply SRunN.step
    · exact SStep.iteFalse rfl
    apply SRunN.step
    · exact SStep.iteFalse rfl
    apply SRunN.step
    · exact SStep.iteFalse rfl
    apply SRunN.step
    · exact SStep.iteFalse rfl
    apply SRunN.step
    · exact SStep.iteFalse rfl
    apply SRunN.step
    · exact SStep.iteFalse rfl
    apply SRunN.step
    · exact SStep.iteTrue rfl
    apply SRunN.step
    · exact SStep.seqStep
    obtain ⟨fn2, hfn2⟩ : ∃ g, shippedProgram.lookup "literal" = some g := ⟨_, rfl⟩
    have hparams2 : fn2.params = dataParams := by
      have h : (shippedProgram.lookup "literal").map (fun f => f.params) =
          some dataParams := by decide
      rw [hfn2] at h
      exact Option.some.inj h
    have hret2 : fn2.ret = .u64 := by
      have h : (shippedProgram.lookup "literal").map (fun f => f.ret) = some .u64 := by
        decide
      rw [hfn2] at h
      exact Option.some.inj h
    have hbody2 : fn2.body = bodyOf shippedProgram "literal" := by
      simp [bodyOf, hfn2]
    apply SRunN.step
    · refine SStep.call (fn := fn2) (vs := literalArgs) hfn2 ?_
      rw [hparams2]
      rfl
    rw [hparams2, hret2, hbody2]
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.iteTrue rfl
    apply SRunN.step
    · exact SStep.assignLocal (v := .int 6) (v' := .int 6) rfl rfl SResume.seq
    apply SRunN.step
    · refine SStep.retSome (v := .int 6) (v' := .int 6) rfl rfl ?_
      exact SResumeRet.frameSome rfl SResume.seq
    apply SRunN.step
    · exact SStep.iteTrue rfl
    apply SRunN.step
    · exact SStep.assignLocal (v := .int 102) (v' := .int 102) rfl rfl SResume.seq
    apply SRunN.step
    · refine SStep.retSome (v := .int 102) (v' := .int 102) rfl rfl ?_
      exact SResumeRet.frameSome rfl SResume.seq
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.iteFalse rfl
    apply SRunN.step
    · exact SStep.skipStep SResume.seq
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.iteFalse rfl
    apply SRunN.step
    · exact SStep.skipStep SResume.seq
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.assignHeap (v := .int 103079215142) rfl rfl SResume.seq
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.assignLocal (v := .int 1) (v' := .int 1) rfl rfl SResume.seq
    apply SRunN.step
    · exact SStep.assignLocal (v := .int 6) (v' := .int 6) rfl rfl
        (SResume.loopFalse rfl SResume.seq)
    exact SRunN.zero _
  · rfl

theorem grammar_step_body_run (k : SCont) :
    ∃ (n : Nat) (env' : Env),
      SRunN ⟨bindParams grammarParams grammarArgs, lexMem, shippedProgram,
          .u64, bodyOf shippedProgram "grammar_step", k⟩ n
        (.step ⟨env', lexMem, shippedProgram, .u64,
          .ret (some (.var "r" .u64)), k⟩) ∧
      evalExpr env' lexMem (.var "r" .u64) = .ok (.int 5) := by
  apply Exists.intro
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.iteTrue rfl
    apply SRunN.step
    · exact SStep.iteTrue rfl
    apply SRunN.step
    · exact SStep.assignLocal (v := .int 5) (v' := .int 5) rfl rfl SResume.seq
    exact SRunN.zero _
  · rfl

theorem json_machine_body_run (k : SCont) :
    ∃ (n : Nat) (env' : Env),
      SRunN ⟨bindParams machineParams machineArgs, lexMem, shippedProgram,
          .u64, bodyOf shippedProgram "json_machine", k⟩ n
        (.step ⟨env', lexMem, shippedProgram, .u64,
          .ret (some (.num 0 .int)),
          .seq (SStmt.ret (some (SExpr.num 1 STy.int))) k⟩) ∧
      evalExpr env' lexMem (.num 0 .int) = .ok (.int 0) := by
  apply Exists.intro
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.declOk (v := .int 1) (v' := .int 1) rfl rfl SResume.seq
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.loopEnter (SResume.loopTrue rfl)
    apply SRunN.step
    · exact SStep.seqStep
    obtain ⟨fn, hfn⟩ : ∃ g, shippedProgram.lookup "grammar_step" = some g := ⟨_, rfl⟩
    have hparams : fn.params = grammarParams := by
      have h : (shippedProgram.lookup "grammar_step").map (fun f => f.params) =
          some grammarParams := by decide
      rw [hfn] at h
      exact Option.some.inj h
    have hret : fn.ret = .u64 := by
      have h : (shippedProgram.lookup "grammar_step").map (fun f => f.ret) = some .u64 := by
        decide
      rw [hfn] at h
      exact Option.some.inj h
    have hbody : fn.body = bodyOf shippedProgram "grammar_step" := by
      simp [bodyOf, hfn]
    apply SRunN.step
    · refine SStep.call (fn := fn) (vs := grammarArgs) hfn ?_
      rw [hparams]
      rfl
    rw [hparams, hret, hbody]
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.iteTrue rfl
    apply SRunN.step
    · exact SStep.iteTrue rfl
    apply SRunN.step
    · exact SStep.assignLocal (v := .int 5) (v' := .int 5) rfl rfl SResume.seq
    apply SRunN.step
    · refine SStep.retSome (v := .int 5) (v' := .int 5) rfl rfl ?_
      exact SResumeRet.frameSome rfl SResume.seq
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.iteFalse rfl
    apply SRunN.step
    · exact SStep.skipStep SResume.seq
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.iteTrue rfl
    apply SRunN.step
    · exact SStep.assignLocal (v := .int 1) (v' := .int 1) rfl rfl SResume.seq
    apply SRunN.step
    · exact SStep.assignLocal (v := .int 1) (v' := .int 1) rfl rfl
        (SResume.loopFalse rfl SResume.seq)
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.iteTrue rfl
    exact SRunN.zero _
  · rfl

theorem json_lex_run_exact (env : Env) (rest : SStmt) (k : SCont)
    (hargs : evalArgs env callInit
      [.var "data" (.ptr .u8), .var "n" .u64, .var "tape" (.ptr .u64),
        .var "cap" .u64]
      (lexParams.map (·.2)) = .ok callArgs) :
    ∃ n : Nat,
      SRunN ⟨env, callInit, shippedProgram, .u64,
          .call "json_lex" [.var "data" (.ptr .u8), .var "n" .u64,
            .var "tape" (.ptr .u64), .var "cap" .u64]
            (some ("r", .u64)), .seq rest k⟩ n
        (.step ⟨Env.update env "r" (.int 16), lexMem, shippedProgram, .u64,
          rest, k⟩) := by
  obtain ⟨fn, hfn⟩ : ∃ g, shippedProgram.lookup "json_lex" = some g := ⟨_, rfl⟩
  have hparams : fn.params = lexParams := by
    have h : (shippedProgram.lookup "json_lex").map (fun f => f.params) =
        some lexParams := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hret : fn.ret = .u64 := by
    have h : (shippedProgram.lookup "json_lex").map (fun f => f.ret) =
        some .u64 := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hbody : fn.body = bodyOf shippedProgram "json_lex" := by
    simp [bodyOf, hfn]
  obtain ⟨n6, env6, hrun6, heval6⟩ :=
    json_lex_body_run (k := .frame env (some ("r", .u64)) .u64 (.seq rest k))
  refine ⟨(n6 + 1) + 1, ?_⟩
  apply SRunN.step
  · refine SStep.call (fn := fn) (vs := callArgs) hfn ?_
    rw [hparams]
    exact hargs
  rw [hparams, hret, hbody]
  refine sRunN_append hrun6 ?_
  apply SRunN.step
  · refine SStep.retSome (v := .int 16) (v' := .int 16) heval6 rfl ?_
    exact SResumeRet.frameSome rfl SResume.seq
  exact SRunN.zero _

theorem json_machine_run_exact (env : Env) (rest : SStmt) (k : SCont)
    (hargs : evalArgs env lexMem
      [.var "tape" (.ptr .u64),
        .arith .div (.var "r" .u64) (.num 16 .int) .u64]
      (machineParams.map (·.2)) = .ok machineArgs) :
    ∃ n : Nat,
      SRunN ⟨env, lexMem, shippedProgram, .u64,
          .call "json_machine"
            [.var "tape" (.ptr .u64),
              .arith .div (.var "r" .u64) (.num 16 .int) .u64]
            (some ("s", .u64)), .seq rest k⟩ n
        (.step ⟨Env.update env "s" (.int 0), lexMem, shippedProgram, .u64,
          rest, k⟩) := by
  obtain ⟨fn, hfn⟩ : ∃ g, shippedProgram.lookup "json_machine" = some g := ⟨_, rfl⟩
  have hparams : fn.params = machineParams := by
    have h : (shippedProgram.lookup "json_machine").map (fun f => f.params) =
        some machineParams := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hret : fn.ret = .u64 := by
    have h : (shippedProgram.lookup "json_machine").map (fun f => f.ret) =
        some .u64 := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hbody : fn.body = bodyOf shippedProgram "json_machine" := by
    simp [bodyOf, hfn]
  obtain ⟨n8, env8, hrun8, heval8⟩ :=
    json_machine_body_run (k := .frame env (some ("s", .u64)) .u64 (.seq rest k))
  refine ⟨(n8 + 1) + 1, ?_⟩
  apply SRunN.step
  · refine SStep.call (fn := fn) (vs := machineArgs) hfn ?_
    rw [hparams]
    exact hargs
  rw [hparams, hret, hbody]
  refine sRunN_append hrun8 ?_
  apply SRunN.step
  · refine SStep.retSome (v := .int 0) (v' := .int 0) heval8 rfl ?_
    refine SResumeRet.seq ?_
    exact SResumeRet.frameSome rfl SResume.seq
  exact SRunN.zero _

theorem json_parse_first_call :
    CReturns shippedProgram "json_parse" callArgs callInit ⟨.int 0, finalMem⟩ ∧
      finalMem.load .u64 2 0 = .ok (.int 0) ∧
      finalMem.load .u64 2 8 = .ok (.int 1) ∧
      finalMem.load .u64 2 16 =
        .ok (.int (encodeRecord .null 2 6 : Int)) ∧
      DecodePublicResult callArgs ⟨.int 0, finalMem⟩ =
        some (Json.cEntryObservation wsNull 3) ∧
      InputAndCallerFramePreserved callArgs callInit finalMem
  := by
  obtain ⟨jf, hjf⟩ : ∃ g, shippedProgram.lookup "json_parse" = some g := ⟨_, rfl⟩
  have hparams : jf.params = lexParams := by
    have h : (shippedProgram.lookup "json_parse").map (fun f => f.params) =
        some lexParams := by decide
    rw [hjf] at h
    exact Option.some.inj h
  have hret : jf.ret = .u64 := by
    have h : (shippedProgram.lookup "json_parse").map (fun f => f.ret) =
        some .u64 := by decide
    rw [hjf] at h
    exact Option.some.inj h
  have hbody : jf.body = bodyOf shippedProgram "json_parse" := by
    simp [bodyOf, hjf]
  have hinit : initState jf shippedProgram callArgs callInit =
      ⟨bindParams lexParams callArgs, callInit, shippedProgram, .u64,
        bodyOf shippedProgram "json_parse", .stop⟩ := by
    simp [initState, hparams, hret, hbody]
  have hst : Sealean.Examples.refStatus wsNull 3 = .ok := wsNull_reference.1
  have hlex : Sealean.Examples.refLex wsNull = [⟨.null, 2, 6⟩] :=
    wsNull_reference.2.1
  have hcnt : Sealean.Examples.refLexCount wsNull 3 = 1 := by
    unfold Sealean.Examples.refLexCount
    rw [hlex]
    decide
  have hargsLex : evalArgs
      (Env.update (Env.update (bindParams lexParams callArgs) "r" (.int 0))
        "s" (.int 0)) callInit
      [.var "data" (.ptr .u8), .var "n" .u64, .var "tape" (.ptr .u64),
        .var "cap" .u64]
      (lexParams.map (·.2)) = .ok callArgs := by
    rfl
  have hmod : evalExpr
      (Env.update (Env.update (Env.update (bindParams lexParams callArgs)
        "r" (.int 0)) "s" (.int 0)) "r" (.int 16)) lexMem
      (.arith .mod (.var "r" .u64) (.num 16 .int) .u64) = .ok (.int 0) := by
    rfl
  have hcast0 : castVal .u64 .u64 (.int 0) = .ok (.int 0) := by rfl
  have hcond : evalCond
      (Env.update (Env.update (Env.update (Env.update (bindParams lexParams callArgs)
        "r" (.int 0)) "s" (.int 0)) "r" (.int 16)) "s" (.int 0)) lexMem
      (.cmp .eq (.var "s" .u64) (.num 0 .int)) = .ok true := by
    rfl
  have hargsMach : evalArgs
      (Env.update (Env.update (Env.update (Env.update (bindParams lexParams callArgs)
        "r" (.int 0)) "s" (.int 0)) "r" (.int 16)) "s" (.int 0)) lexMem
      [.var "tape" (.ptr .u64),
        .arith .div (.var "r" .u64) (.num 16 .int) .u64]
      (machineParams.map (·.2)) = .ok machineArgs := by
    rfl
  have heS0 : evalExpr
      (Env.update (Env.update (Env.update (Env.update (Env.update
        (bindParams lexParams callArgs) "r" (.int 0)) "s" (.int 0)) "r" (.int 16))
        "s" (.int 0)) "s" (.int 0))
      lexMem (.var "s" .u64) = .ok (.int 0) := by rfl
  have heS2 : evalExpr
      (Env.update (Env.update (Env.update (Env.update (Env.update
        (bindParams lexParams callArgs) "r" (.int 0)) "s" (.int 0)) "r" (.int 16))
        "s" (.int 0)) "s" (.int 0))
      finalMem (.var "s" .u64) = .ok (.int 0) := by rfl
  have heCond : evalExpr
      (Env.update (Env.update (Env.update (Env.update (Env.update
        (bindParams lexParams callArgs) "r" (.int 0)) "s" (.int 0)) "r" (.int 16))
        "s" (.int 0)) "s" (.int 0))
      headerMem
      (SExpr.cond (SExpr.cmp SCmpOp.eq (SExpr.var "s" STy.u64) (SExpr.num 0 STy.int))
        (SExpr.arith SArithOp.div (SExpr.var "r" STy.u64) (SExpr.num 16 STy.int) STy.u64)
        (SExpr.num 0 STy.int) STy.u64) = .ok (.int 1) := by
    rfl
  have hs0 : storeLValue
      (Env.update (Env.update (Env.update (Env.update (Env.update
        (bindParams lexParams callArgs) "r" (.int 0)) "s" (.int 0)) "r" (.int 16))
        "s" (.int 0)) "s" (.int 0))
      lexMem (.index (.var "tape" (.ptr .u64)) (.num 0 .int) .u64) .u64 (.int 0) =
        .ok headerMem := by
    rfl
  have hs1 : storeLValue
      (Env.update (Env.update (Env.update (Env.update (Env.update
        (bindParams lexParams callArgs) "r" (.int 0)) "s" (.int 0)) "r" (.int 16))
        "s" (.int 0)) "s" (.int 0))
      headerMem (.index (.var "tape" (.ptr .u64)) (.num 1 .int) .u64) .u64 (.int 1) =
        .ok finalMem := by
    rfl
  have hdec : Json.decodePublicResult finalMem 2 0 =
      some (Json.cEntryObservation wsNull 3) := by
    have hw0 : finalMem.load .u64 2 0 = .ok (.int 0) := by rfl
    have hw8 : finalMem.load .u64 2 8 = .ok (.int 1) := by rfl
    have hwords : Json.publicWords finalMem 2 0 wsNull 3 := by
      refine ⟨?_, ?_⟩
      · rw [hw0]
        simp [Json.publicHeader, hst, Sealean.Json.Abi.statusWord,
          Sealean.Json.Abi.statusCode]
      · show finalMem.load .u64 2 8 =
          .ok (.int (Json.publicCount wsNull 3 : Int))
        rw [hw8]
        have hpc : Json.publicCount wsNull 3 = 1 := by
          unfold Json.publicCount Sealean.Examples.tapeCountWord
          rw [hst]
          simpa using hcnt
        rw [hpc]
        rfl
    have hrec : tapeRecords finalMem 2 (0 + 16)
        ((Sealean.Examples.refLex wsNull).take
          (Sealean.Examples.refLexCount wsNull 3)) := by
      rw [hlex, hcnt]
      intro k tk hk
      cases k with
      | zero => cases hk; rfl
      | succ k => exact absurd hk (by simp [List.get?])
    exact Json.decodePublicResult_public_ok (bs := wsNull) (cap := 3)
      (by rw [wsNull]; decide) hst hwords hrec
  refine ⟨⟨jf, hjf, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hinit]
    obtain ⟨nLex, hLex⟩ := json_lex_run_exact
      (Env.update (Env.update (bindParams lexParams callArgs) "r" (.int 0))
        "s" (.int 0))
      (SStmt.seq
        (SStmt.assign (SLValue.var "s" STy.u64)
          (SExpr.arith SArithOp.mod (SExpr.var "r" STy.u64) (SExpr.num 16 STy.int) STy.u64))
        (SStmt.seq
          (SStmt.ite
            (SExpr.cmp SCmpOp.eq (SExpr.var "s" STy.u64) (SExpr.num 0 STy.int))
            (SStmt.call "json_machine"
              [SExpr.var "tape" STy.u64.ptr,
                SExpr.arith SArithOp.div (SExpr.var "r" STy.u64) (SExpr.num 16 STy.int) STy.u64]
              (some ("s", STy.u64)))
            SStmt.skip)
          (SStmt.seq
            (SStmt.assign
              (SLValue.index (SExpr.var "tape" STy.u64.ptr) (SExpr.num 0 STy.int) STy.u64)
              (SExpr.var "s" STy.u64))
            (SStmt.seq
              (SStmt.assign
                (SLValue.index (SExpr.var "tape" STy.u64.ptr) (SExpr.num 1 STy.int) STy.u64)
                (SExpr.cond
                  (SExpr.cmp SCmpOp.eq (SExpr.var "s" STy.u64) (SExpr.num 0 STy.int))
                  (SExpr.arith SArithOp.div (SExpr.var "r" STy.u64) (SExpr.num 16 STy.int) STy.u64)
                  (SExpr.num 0 STy.int) STy.u64))
              (SStmt.ret (some (SExpr.var "s" STy.u64)))))))
      .stop hargsLex
    obtain ⟨nMach, hMach⟩ := json_machine_run_exact
      (Env.update (Env.update (Env.update (Env.update (bindParams lexParams callArgs)
        "r" (.int 0)) "s" (.int 0)) "r" (.int 16)) "s" (.int 0))
      (SStmt.seq
        (SStmt.assign
          (SLValue.index (SExpr.var "tape" STy.u64.ptr) (SExpr.num 0 STy.int) STy.u64)
          (SExpr.var "s" STy.u64))
        (SStmt.seq
          (SStmt.assign
            (SLValue.index (SExpr.var "tape" STy.u64.ptr) (SExpr.num 1 STy.int) STy.u64)
            (SExpr.cond
              (SExpr.cmp SCmpOp.eq (SExpr.var "s" STy.u64) (SExpr.num 0 STy.int))
              (SExpr.arith SArithOp.div (SExpr.var "r" STy.u64) (SExpr.num 16 STy.int) STy.u64)
              (SExpr.num 0 STy.int) STy.u64))
          (SStmt.ret (some (SExpr.var "s" STy.u64)))))
      .stop hargsMach
    exact SHaltsTo.ret (SRunN.step SStep.seqStep
      (SRunN.step (SStep.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq)
        (SRunN.step SStep.seqStep
          (SRunN.step (SStep.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq)
            (SRunN.step SStep.seqStep
              (sRunN_append hLex
                (SRunN.step SStep.seqStep
                  (SRunN.step
                    (SStep.assignLocal (v := .int 0) (v' := .int 0) hmod hcast0 SResume.seq)
                    (SRunN.step SStep.seqStep
                      (SRunN.step (SStep.iteTrue hcond)
                        (sRunN_append hMach
                          (SRunN.step SStep.seqStep
                            (SRunN.step
                              (SStep.assignHeap (v := .int 0) heS0 hs0 SResume.seq)
                              (SRunN.step SStep.seqStep
                                (SRunN.step
                                  (SStep.assignHeap (v := .int 1) heCond hs1 SResume.seq)
                                  (SRunN.ret
                                    (SStep.retSome (v := .int 0) (v' := .int 0)
                                      heS2 hcast0
                                      (SResumeRet.stop (.int 0)))))))))))))))))))
  · rfl
  · rfl
  · rfl
  · simpa [DecodePublicResult, callArgs] using hdec
  · let blk0 : Alloc :=
      { size := 8 * 3, data := fun _ => .byte 0, writable := fun _ => true }
    have hblk0 : callInit.blocks 2 = some blk0 := rfl
    have hLexMem : lexMem = storedU64 callInit blk0 2 16 103079215142 := by
      unfold lexMem storeU64
      rw [storeU64_eq_stored hblk0 (by decide) (by decide) (by decide)]
    let blk1 : Alloc :=
      blk0.writeRange 16 (Chunk.encode .u64 (.int 103079215142))
    have hblk1 : lexMem.blocks 2 = some blk1 := by
      rw [hLexMem]
      rfl
    have hHeaderMem : headerMem = storedU64 lexMem blk1 2 0 0 := by
      unfold headerMem storeU64
      rw [storeU64_eq_stored hblk1 (by decide) (by decide) (by decide)]
    let blk1' : Alloc := blk1.writeRange 0 (Chunk.encode .u64 (.int 0))
    have hblk1' : headerMem.blocks 2 = some blk1' := by
      rw [hHeaderMem]
      rfl
    have hFinalMem : finalMem = storedU64 headerMem blk1' 2 8 1 := by
      unfold finalMem storeU64
      rw [storeU64_eq_stored hblk1' (by decide) (by decide) (by decide)]
    have hf0 : jsonFrame callInit callInit 2 0 (8 * 3) :=
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    have hf1 : jsonFrame callInit lexMem 2 0 (8 * 3) := by
      rw [hLexMem]
      exact jsonFrame_store hf0 hblk0 (by decide)
    have hf2 : jsonFrame callInit headerMem 2 0 (8 * 3) := by
      rw [hHeaderMem]
      exact jsonFrame_store hf1 hblk1 (by decide)
    have hf3 : jsonFrame callInit finalMem 2 0 (8 * 3) := by
      rw [hFinalMem]
      exact jsonFrame_store hf2 hblk1' (by decide)
    refine ⟨1, 2, 0, 0, 6, 3, rfl, hf3, ?_⟩
    intro i _
    exact Json.jsonFrame_other_cells hf3 1 (0 + i) (by decide)

theorem source_model_relation :
    ∃ (r : SourceResult) (v : Val) (m' : Mem),
      CReturns shippedProgram "json_parse" callArgs callInit r ∧
      Sealean.HaltsTo (Sealean.Contracts.initState
          Sealean.C.SourceSemantics.sourceJsonParse callArgs callInit)
        (.ret v m') ∧
      SourceModelAgrees r v m' ∧
      r.v = .int (Json.Abi.statusCode (Sealean.Examples.refStatus wsNull 3) : Int) ∧
      Json.decodePublicResult r.mem 2 0 = some (Json.cEntryObservation wsNull 3) ∧
      Json.decodePublicResult m' 2 0 = some (Json.cEntryObservation wsNull 3)
  := by
  have hcall : Json.sourceAdmittedCall 3 wsNull callArgs callInit :=
    call_admitted.2
  obtain ⟨_, db, tb, do', to', n, v, m', hargs, hn, hhalts, _, _, hv, _,
    _, _, hdecM, _, _, _⟩ :=
    Json.json_parse_c_total_correct 3 wsNull callArgs callInit hcall
  have hargs0 : callArgs =
      [.ptr 1 0, .int (6 : Int), .ptr 2 0, .int (3 : Int)] := rfl
  rw [hargs0] at hargs
  cases hargs
  have hdecLocal : Json.decodePublicResult finalMem 2 0 =
      some (Json.cEntryObservation wsNull 3) := by
    simpa [DecodePublicResult, callArgs] using json_parse_first_call.2.2.2.2.1
  refine ⟨⟨.int 0, finalMem⟩, v, m', json_parse_first_call.1, hhalts, ?_,
    ?_, ?_, hdecM⟩
  · refine ⟨?_, ?_⟩
    · rw [hv, wsNull_reference.1]
      rfl
    · change Json.decodePublicResult finalMem 2 0 =
        Json.decodePublicResult m' 2 0
      rw [hdecLocal, hdecM]
  · rw [wsNull_reference.1]
    rfl
  · simpa using hdecLocal

theorem call_path_nonvacuous :
    (¬ Json.sourceAdmittedCall 1 wsNull
        [.ptr 1 0, .int 6, .ptr 2 0, .int 1]
        (fullWitnessMem wsNull 1)) ∧
      (Json.cEntryObservation wsNull 2).status = .outOfCapacity ∧
      (Json.cEntryObservation wsNull 3).status = .ok ∧
      (Json.cEntryObservation wsNull 3).tokens = [⟨.null, 2, 6⟩] ∧
      (Json.decodePublicResult callInit 2 0).map (fun o => o.tokens.length) = some 0
  := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact absurd (Json.sourceAdmittedCall_cap_two h) (by decide)
  · simp [wsNull_reference.2.2.2.2]
  · simp [wsNull_reference.2.2.1]
  · simp [wsNull_reference.2.2.1]
  · have hdr : Json.decodePublicHeader callInit 2 0 = some (okHeader, 0) := by
      unfold callInit fullWitnessMem
      decide
    exact Json.decodePublicResult_zeroCount hdr rfl

theorem literal_call_run (env : Env) (rest : SStmt) (k : SCont)
    (hargs : evalArgs env callInit
      [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64]
      (dataParams.map (·.2)) = .ok literalArgs) :
    ∃ (n : Nat) (env' : Env),
      SRunN ⟨env, callInit, shippedProgram, .u64,
          .call "literal" [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64]
            (some ("r", .u64)), .seq rest k⟩ n
        (.step ⟨env', callInit, shippedProgram, .u64, rest, k⟩) ∧
      env' "r" = some (.int 6) := by
  obtain ⟨fn, hfn⟩ : ∃ g, shippedProgram.lookup "literal" = some g := ⟨_, rfl⟩
  have hparams : fn.params = dataParams := by
    have h : (shippedProgram.lookup "literal").map (fun f => f.params) =
        some dataParams := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hret : fn.ret = .u64 := by
    have h : (shippedProgram.lookup "literal").map (fun f => f.ret) = some .u64 := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have hbody : fn.body = bodyOf shippedProgram "literal" := by
    simp [bodyOf, hfn]
  obtain ⟨n4, env4, hrun4, heval4⟩ :=
    literal_body_run (k := .frame env (some ("r", .u64)) .u64 (.seq rest k))
  refine ⟨(n4 + 1) + 1, ?_⟩
  refine ⟨Env.update env "r" (.int 6), ?_⟩
  refine ⟨?_, ?_⟩
  · apply SRunN.step
    · refine SStep.call (fn := fn) (vs := literalArgs) hfn ?_
      rw [hparams]
      exact hargs
    rw [hparams, hret, hbody]
    refine sRunN_append hrun4 ?_
    apply SRunN.step
    · refine SStep.retSome (v := .int 6) (v' := .int 6) heval4 rfl ?_
      exact SResumeRet.frameSome rfl SResume.seq
    exact SRunN.zero _
  · simp [Env.update]

theorem scan_token_call_run (env : Env) (rest : SStmt) (k : SCont)
    (hargs : evalArgs env callInit
      [.var "data" (.ptr .u8), .var "i" .u64, .var "n" .u64]
      (dataParams.map (·.2)) = .ok scanArgs) :
    ∃ (n : Nat) (env' : Env),
      SRunN ⟨env, callInit, shippedProgram, .u64,
          .call "scan_token" [.var "data" (.ptr .u8), .var "i" .u64,
            .var "n" .u64] (some ("r", .u64)), .seq rest k⟩ n
        (.step ⟨env', callInit, shippedProgram, .u64, rest, k⟩) ∧
      env' "r" = some (.int 102) := by
  obtain ⟨fn, hfn⟩ : ∃ g, shippedProgram.lookup "scan_token" = some g := ⟨_, rfl⟩
  have hparams : fn.params = dataParams := by
    have h : (shippedProgram.lookup "scan_token").map (fun f => f.params) =
        some dataParams := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hret : fn.ret = .u64 := by
    have h : (shippedProgram.lookup "scan_token").map (fun f => f.ret) = some .u64 := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have hbody : fn.body = bodyOf shippedProgram "scan_token" := by
    simp [bodyOf, hfn]
  obtain ⟨n5, env5, hrun5, heval5⟩ :=
    scan_token_body_run (k := .frame env (some ("r", .u64)) .u64 (.seq rest k))
  refine ⟨(n5 + 1) + 1, ?_⟩
  refine ⟨Env.update env "r" (.int 102), ?_⟩
  refine ⟨?_, ?_⟩
  · apply SRunN.step
    · refine SStep.call (fn := fn) (vs := scanArgs) hfn ?_
      rw [hparams]
      exact hargs
    rw [hparams, hret, hbody]
    refine sRunN_append hrun5 ?_
    apply SRunN.step
    · refine SStep.retSome (v := .int 102) (v' := .int 102) heval5 rfl ?_
      exact SResumeRet.frameSome rfl SResume.seq
    exact SRunN.zero _
  · simp [Env.update]

theorem json_lex_call_run (env : Env) (rest : SStmt) (k : SCont)
    (hargs : evalArgs env callInit
      [.var "data" (.ptr .u8), .var "n" .u64, .var "tape" (.ptr .u64),
        .var "cap" .u64]
      (lexParams.map (·.2)) = .ok callArgs) :
    ∃ (n : Nat) (env' : Env),
      SRunN ⟨env, callInit, shippedProgram, .u64,
          .call "json_lex" [.var "data" (.ptr .u8), .var "n" .u64,
            .var "tape" (.ptr .u64), .var "cap" .u64]
            (some ("r", .u64)), .seq rest k⟩ n
        (.step ⟨env', lexMem, shippedProgram, .u64, rest, k⟩) ∧
      env' "r" = some (.int 16) := by
  obtain ⟨fn, hfn⟩ : ∃ g, shippedProgram.lookup "json_lex" = some g := ⟨_, rfl⟩
  have hparams : fn.params = lexParams := by
    have h : (shippedProgram.lookup "json_lex").map (fun f => f.params) =
        some lexParams := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hret : fn.ret = .u64 := by
    have h : (shippedProgram.lookup "json_lex").map (fun f => f.ret) = some .u64 := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have hbody : fn.body = bodyOf shippedProgram "json_lex" := by
    simp [bodyOf, hfn]
  obtain ⟨n6, env6, hrun6, heval6⟩ :=
    json_lex_body_run (k := .frame env (some ("r", .u64)) .u64 (.seq rest k))
  refine ⟨(n6 + 1) + 1, ?_⟩
  refine ⟨Env.update env "r" (.int 16), ?_⟩
  refine ⟨?_, ?_⟩
  · apply SRunN.step
    · refine SStep.call (fn := fn) (vs := callArgs) hfn ?_
      rw [hparams]
      exact hargs
    rw [hparams, hret, hbody]
    refine sRunN_append hrun6 ?_
    apply SRunN.step
    · refine SStep.retSome (v := .int 16) (v' := .int 16) heval6 rfl ?_
      exact SResumeRet.frameSome rfl SResume.seq
    exact SRunN.zero _
  · simp [Env.update]

theorem grammar_step_call_run (env : Env) (rest : SStmt) (k : SCont)
    (hargs : evalArgs env lexMem
      [.arith .mod (.var "stk" .u64) (.num 16 .int) .u64,
        .arith .mod
          (.index (.var "tape" (.ptr .u64))
            (.arith .add (.num 2 .int) (.var "k" .u64) .u64) .u64)
          (.num 16 .int) .u64]
      (grammarParams.map (·.2)) = .ok grammarArgs) :
    ∃ (n : Nat) (env' : Env),
      SRunN ⟨env, lexMem, shippedProgram, .u64,
          .call "grammar_step"
            [.arith .mod (.var "stk" .u64) (.num 16 .int) .u64,
              .arith .mod
                (.index (.var "tape" (.ptr .u64))
                  (.arith .add (.num 2 .int) (.var "k" .u64) .u64) .u64)
                (.num 16 .int) .u64]
            (some ("w", .u64)), .seq rest k⟩ n
        (.step ⟨env', lexMem, shippedProgram, .u64, rest, k⟩) ∧
      env' "w" = some (.int 5) := by
  obtain ⟨fn, hfn⟩ : ∃ g, shippedProgram.lookup "grammar_step" = some g := ⟨_, rfl⟩
  have hparams : fn.params = grammarParams := by
    have h : (shippedProgram.lookup "grammar_step").map (fun f => f.params) =
        some grammarParams := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hret : fn.ret = .u64 := by
    have h : (shippedProgram.lookup "grammar_step").map (fun f => f.ret) = some .u64 := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have hbody : fn.body = bodyOf shippedProgram "grammar_step" := by
    simp [bodyOf, hfn]
  obtain ⟨n7, env7, hrun7, heval7⟩ :=
    grammar_step_body_run (k := .frame env (some ("w", .u64)) .u64 (.seq rest k))
  refine ⟨(n7 + 1) + 1, ?_⟩
  refine ⟨Env.update env "w" (.int 5), ?_⟩
  refine ⟨?_, ?_⟩
  · apply SRunN.step
    · refine SStep.call (fn := fn) (vs := grammarArgs) hfn ?_
      rw [hparams]
      exact hargs
    rw [hparams, hret, hbody]
    refine sRunN_append hrun7 ?_
    apply SRunN.step
    · refine SStep.retSome (v := .int 5) (v' := .int 5) heval7 rfl ?_
      exact SResumeRet.frameSome rfl SResume.seq
    exact SRunN.zero _
  · simp [Env.update]

theorem json_machine_call_run (env : Env) (rest : SStmt) (k : SCont)
    (hargs : evalArgs env lexMem
      [.var "tape" (.ptr .u64),
        .arith .div (.var "r" .u64) (.num 16 .int) .u64]
      (machineParams.map (·.2)) = .ok machineArgs) :
    ∃ (n : Nat) (env' : Env),
      SRunN ⟨env, lexMem, shippedProgram, .u64,
          .call "json_machine"
            [.var "tape" (.ptr .u64),
              .arith .div (.var "r" .u64) (.num 16 .int) .u64]
            (some ("s", .u64)), .seq rest k⟩ n
        (.step ⟨env', lexMem, shippedProgram, .u64, rest, k⟩) ∧
      env' "s" = some (.int 0) := by
  obtain ⟨fn, hfn⟩ : ∃ g, shippedProgram.lookup "json_machine" = some g := ⟨_, rfl⟩
  have hparams : fn.params = machineParams := by
    have h : (shippedProgram.lookup "json_machine").map (fun f => f.params) =
        some machineParams := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hret : fn.ret = .u64 := by
    have h : (shippedProgram.lookup "json_machine").map (fun f => f.ret) = some .u64 := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have hbody : fn.body = bodyOf shippedProgram "json_machine" := by
    simp [bodyOf, hfn]
  obtain ⟨n8, env8, hrun8, heval8⟩ :=
    json_machine_body_run (k := .frame env (some ("s", .u64)) .u64 (.seq rest k))
  refine ⟨(n8 + 1) + 1, ?_⟩
  refine ⟨Env.update env "s" (.int 0), ?_⟩
  refine ⟨?_, ?_⟩
  · apply SRunN.step
    · refine SStep.call (fn := fn) (vs := machineArgs) hfn ?_
      rw [hparams]
      exact hargs
    rw [hparams, hret, hbody]
    refine sRunN_append hrun8 ?_
    apply SRunN.step
    · refine SStep.retSome (v := .int 0) (v' := .int 0) heval8 rfl ?_
      refine SResumeRet.seq ?_
      exact SResumeRet.frameSome rfl SResume.seq
    exact SRunN.zero _
  · simp [Env.update]

/-! ## Axiom census -/

#print axioms json_parse_first_call
#print axioms source_model_relation
#print axioms call_path_nonvacuous

end Sealean.C.Source
