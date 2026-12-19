/-
The composition layer of the independent source semantics: the computable step
and run functions and their agreement with the relational semantics, the
determinism and termination facts, the generic call-site composition lemma, the
source summary relation, and the entry composition of the shipped parser.

`SStep` is relational and has no summary constructor, so a call site is replaced
by a derived run only when the callee's body is executed from its own
precondition. The generic call-site lemma turns a callee body run into a
caller-level run that resumes at the matching continuation with the destination
converted and the callee's memory; `BodyRun` names that callee run generically
in the continuation. `SourceSummarySteps` states the entry's summary at the
independent semantics, mirroring the model's own summary relation, and
`sourceSummarySteps_CReturns` executes the entry body from it.

`SourceHelperRuns` states the eight universal helper body runs as one interface.
This module defines that interface and derives the entry composition
conditionally on it; the eight universal runs themselves are stated, not proved,
here, and the unconditional entry-level result of this module is the
witness-level `sourceEntry_witness` on the `null` input at capacity three. The
lexer conjunct takes `jsonLexPreTape`, the tape preparation `jsonLexPre` does
not carry, since the returned heap must satisfy `jsonTapePre` and a store never
changes write permission.
-/

import Sealean.C.Source.Theorem
import Sealean.C.Source.Fragment
import Sealean.C.Source.CallPath

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Sealean.C.Source

open Sealean (Val Mem Block Offset Env Fault Chunk)
open Sealean.Json
open Sealean.Examples

/-! ## The computable step function -/

/-- An outcome cannot be continued exactly when it is a `.step`. -/
def SOutcome.isTerminal : SOutcome → Prop
  | .step _ => False
  | .ret _ _ => True
  | .fault _ => True

/-- Resuming a continuation is total and deterministic, so it is a function. -/
def sResumeFun (env : Env) (m : Mem) (p : Program) (retTy : STy) : SCont → SOutcome
  | .stop => .fault .fellOffEnd
  | .seq b k => .step ⟨env, m, p, retTy, b, k⟩
  | .loop c body k =>
      match evalCond env m c with
      | .ok true => .step ⟨env, m, p, retTy, body, .loop c body k⟩
      | .ok false => sResumeFun env m p retTy k
      | .error f => .fault f
  | .frame _ _ _ _ => .fault .fellOffEnd

/-- Returning into a continuation is total and deterministic, so it is a
function. -/
def sResumeRetFun (env : Env) (m : Mem) (p : Program) (retTy : STy) :
    SCont → Val → SOutcome
  | .stop, v => .ret v m
  | .seq _ k, v => sResumeRetFun env m p retTy k v
  | .loop _ _ k, v => sResumeRetFun env m p retTy k v
  | .frame env' (some (x, t)) retTy' k, v =>
      match castVal retTy t v with
      | .ok v' => sResumeFun (Env.update env' x v') m p retTy' k
      | .error f => .fault f
  | .frame env' none retTy' k, _ => sResumeFun env' m p retTy' k

/-- The function agrees with the resumption relation. -/
theorem SResume_iff_sResumeFun (env : Env) (m : Mem) (p : Program)
    (retTy : STy) (k : SCont) (o : SOutcome) :
    SResume env m p retTy k o ↔ sResumeFun env m p retTy k = o := by
  induction k with
  | stop =>
      constructor
      · intro h; cases h; rfl
      · intro h; rw [← h]; exact SResume.stop
  | seq b k ih =>
      constructor
      · intro h; cases h; rfl
      · intro h; rw [← h]; exact SResume.seq
  | frame env' dest retTy' k ih =>
      constructor
      · intro h; cases h; rfl
      · intro h; rw [← h]; exact SResume.frame
  | loop c body k ih =>
      constructor
      · intro h
        cases h with
        | loopTrue hc => simp only [sResumeFun, hc]
        | loopFalse hc hk =>
            have hih : sResumeFun env m p retTy k = o := ih.1 hk
            simp only [sResumeFun, hc, hih]
        | loopFault hc => simp only [sResumeFun, hc]
      · intro h
        cases hc : evalCond env m c with
        | ok b =>
            cases b with
            | false =>
                simp only [sResumeFun, hc] at h
                exact SResume.loopFalse hc (ih.2 h)
            | true =>
                simp only [sResumeFun, hc] at h
                rw [← h]
                exact SResume.loopTrue hc
        | error f =>
            simp only [sResumeFun, hc] at h
            rw [← h]
            exact SResume.loopFault hc

/-- The function agrees with the return relation. -/
theorem SResumeRet_iff_sResumeRetFun (env : Env) (m : Mem) (p : Program)
    (retTy : STy) (k : SCont) (v : Val) (o : SOutcome) :
    SResumeRet env m p retTy k v o ↔ sResumeRetFun env m p retTy k v = o := by
  induction k with
  | stop =>
      constructor
      · intro h; cases h; rfl
      · intro h; rw [← h]; exact SResumeRet.stop v
  | seq b k ih =>
      have hd : sResumeRetFun env m p retTy (.seq b k) v =
          sResumeRetFun env m p retTy k v := rfl
      rw [hd]
      constructor
      · intro h
        cases h with
        | seq h' => exact ih.1 h'
      · intro h
        exact SResumeRet.seq (ih.2 h)
  | loop c body k ih =>
      have hd : sResumeRetFun env m p retTy (.loop c body k) v =
          sResumeRetFun env m p retTy k v := rfl
      rw [hd]
      constructor
      · intro h
        cases h with
        | loop h' => exact ih.1 h'
      · intro h
        exact SResumeRet.loop (ih.2 h)
  | frame env' dest retTy' k ih =>
      cases dest with
      | none =>
          have hd : sResumeRetFun env m p retTy (.frame env' none retTy' k) v =
              sResumeFun env' m p retTy' k := rfl
          rw [hd]
          constructor
          · intro h
            cases h with
            | frameNone h' =>
                exact (SResume_iff_sResumeFun env' m p retTy' k _).1 h'
          · intro h
            exact SResumeRet.frameNone
              ((SResume_iff_sResumeFun env' m p retTy' k _).2 h)
      | some xt =>
          obtain ⟨x, t⟩ := xt
          constructor
          · intro h
            cases h with
            | frameSome hc' hres =>
                simp only [sResumeRetFun, hc']
                exact (SResume_iff_sResumeFun _ m p retTy' k _).1 hres
            | frameCastFault hc' =>
                simp only [sResumeRetFun, hc']
          · intro h
            rw [← h]
            cases hc : castVal retTy t v with
            | ok v' =>
                simp only [sResumeRetFun, hc]
                exact SResumeRet.frameSome hc
                  ((SResume_iff_sResumeFun _ m p retTy' k _).2 rfl)
            | error f =>
                simp only [sResumeRetFun, hc]
                exact SResumeRet.frameCastFault hc

/-- The step relation as a computable function. It returns `none` exactly at the
stuck value-less return in a non-`void` function. -/
def sStepFun (s : SState) : Option SOutcome :=
  match s.stmt with
  | .skip => some (sResumeFun s.env s.mem s.prog s.retTy s.k)
  | .seq a b => some (.step ⟨s.env, s.mem, s.prog, s.retTy, a, .seq b s.k⟩)
  | .block body =>
      some (.step ⟨s.env, s.mem, s.prog, s.retTy, body, s.k⟩)
  | .decl x t e =>
      match evalExpr s.env s.mem e with
      | .ok v =>
          match castVal e.ty t v with
          | .ok v' => some (sResumeFun (Env.update s.env x v') s.mem s.prog s.retTy s.k)
          | .error f => some (.fault f)
      | .error f => some (.fault f)
  | .declCell x t =>
      let r := Mem.alloc s.mem (STy.sizeOf t)
      some (sResumeFun (Env.update s.env x (.ptr r.2 0)) r.1 s.prog s.retTy s.k)
  | .declArray x t n init =>
      match declArrayExec s.env s.mem x t n init with
      | .error f => some (.fault f)
      | .ok (env', m') => some (sResumeFun env' m' s.prog s.retTy s.k)
  | .assign lv e =>
      match lv with
      | .var x t =>
          match evalExpr s.env s.mem e with
          | .ok v =>
              match castVal e.ty t v with
              | .ok v' =>
                  some (sResumeFun (Env.update s.env x v') s.mem s.prog s.retTy s.k)
              | .error f => some (.fault f)
          | .error f => some (.fault f)
      | .index _ _ _ =>
          match evalExpr s.env s.mem e with
          | .ok v =>
              match storeLValue s.env s.mem lv e.ty v with
              | .ok m' => some (sResumeFun s.env m' s.prog s.retTy s.k)
              | .error f => some (.fault f)
          | .error f => some (.fault f)
  | .ite c t e =>
      match evalCond s.env s.mem c with
      | .ok true => some (.step ⟨s.env, s.mem, s.prog, s.retTy, t, s.k⟩)
      | .ok false => some (.step ⟨s.env, s.mem, s.prog, s.retTy, e, s.k⟩)
      | .error f => some (.fault f)
  | .loop c body => some (sResumeFun s.env s.mem s.prog s.retTy (.loop c body s.k))
  | .ret none =>
      if s.retTy = .void then
        some (sResumeRetFun s.env s.mem s.prog s.retTy s.k .undef)
      else none
  | .ret (some e) =>
      match evalExpr s.env s.mem e with
      | .ok v =>
          match castVal e.ty s.retTy v with
          | .ok v' => some (sResumeRetFun s.env s.mem s.prog s.retTy s.k v')
          | .error f => some (.fault f)
      | .error f => some (.fault f)
  | .call fname argsText dest =>
      match s.prog.lookup fname with
      | some fn =>
          match evalArgs s.env s.mem argsText (fn.params.map (·.2)) with
          | .ok vs => some (.step ⟨bindParams fn.params vs, s.mem, s.prog, fn.ret,
              fn.body, .frame s.env dest s.retTy s.k⟩)
          | .error f => some (.fault f)
      | none => some (.fault .unboundVariable)
  | .externCall name args dest =>
      match libSig name with
      | none => some (.fault .unboundVariable)
      | some (ps, ret) =>
          match externCallExec s.env s.mem name args with
          | .error f => some (.fault f)
          | .ok (m', r) =>
              match externBind s.env dest ret r with
              | .error f => some (.fault f)
              | .ok env' => some (sResumeFun env' m' s.prog s.retTy s.k)

/-- The function is the graph of the step relation. -/
theorem SStep_iff_sStepFun (s : SState) (o : SOutcome) :
    SStep s o ↔ sStepFun s = some o := by
  have hsome : ∀ (s : SState) (o : SOutcome), sStepFun s = some o → SStep s o := by
    intro s o h
    obtain ⟨env, m, p, retTy, stmt, k⟩ := s
    cases stmt with
    | skip =>
        simp only [sStepFun, Option.some.injEq] at h
        rw [← h]
        exact SStep.skipStep ((SResume_iff_sResumeFun env m p retTy k _).2 rfl)
    | seq a b =>
        simp only [sStepFun, Option.some.injEq] at h
        rw [← h]
        exact SStep.seqStep
    | block body =>
        simp only [sStepFun, Option.some.injEq] at h
        rw [← h]
        exact SStep.blockStep
    | decl x t e =>
        simp only [sStepFun] at h
        cases he : evalExpr env m e with
        | error f =>
            simp only [he, Option.some.injEq] at h
            rw [← h]
            exact SStep.declFault he
        | ok v =>
            cases hc : castVal e.ty t v with
            | error f =>
                simp only [he, hc, Option.some.injEq] at h
                rw [← h]
                exact SStep.declCastFault he hc
            | ok v' =>
                simp only [he, hc, Option.some.injEq] at h
                rw [← h]
                exact SStep.declOk he hc
                  ((SResume_iff_sResumeFun (Env.update env x v') m p retTy k _).2 rfl)
    | declCell x t =>
        simp only [sStepFun] at h
        cases hr : Mem.alloc m (STy.sizeOf t) with
        | mk m' b =>
            simp only [hr, Option.some.injEq] at h
            rw [← h]
            exact SStep.declCell hr
              ((SResume_iff_sResumeFun (Env.update env x (.ptr b 0)) m' p retTy k _).2 rfl)
    | declArray x t n init =>
        simp only [sStepFun] at h
        cases hx : declArrayExec env m x t n init with
        | error f =>
            simp only [hx, Option.some.injEq] at h
            rw [← h]
            exact SStep.declArrayFault hx
        | ok em =>
            obtain ⟨env', m'⟩ := em
            simp only [hx, Option.some.injEq] at h
            rw [← h]
            exact SStep.declArrayOk hx
              ((SResume_iff_sResumeFun env' m' p retTy k _).2 rfl)
    | assign lv e =>
        cases lv with
        | var x t =>
            simp only [sStepFun] at h
            cases he : evalExpr env m e with
            | error f =>
                simp only [he, Option.some.injEq] at h
                rw [← h]
                exact SStep.assignLocalFault he
            | ok v =>
                cases hc : castVal e.ty t v with
                | error f =>
                    simp only [he, hc, Option.some.injEq] at h
                    rw [← h]
                    exact SStep.assignLocalCastFault he hc
                | ok v' =>
                    simp only [he, hc, Option.some.injEq] at h
                    rw [← h]
                    exact SStep.assignLocal he hc
                      ((SResume_iff_sResumeFun (Env.update env x v') m p retTy k _).2 rfl)
        | index a i t =>
            simp only [sStepFun] at h
            cases he : evalExpr env m e with
            | error f =>
                simp only [he, Option.some.injEq] at h
                rw [← h]
                exact SStep.assignHeapEvalFault he
            | ok v =>
                cases hs : storeLValue env m (.index a i t) e.ty v with
                | error f =>
                    simp only [he, hs, Option.some.injEq] at h
                    rw [← h]
                    exact SStep.assignHeapStoreFault he hs
                | ok m' =>
                    simp only [he, hs, Option.some.injEq] at h
                    rw [← h]
                    exact SStep.assignHeap he hs
                      ((SResume_iff_sResumeFun env m' p retTy k _).2 rfl)
    | ite c t e =>
        simp only [sStepFun] at h
        cases hc : evalCond env m c with
        | ok b =>
            cases b with
            | false =>
                simp only [hc, Option.some.injEq] at h
                rw [← h]
                exact SStep.iteFalse hc
            | true =>
                simp only [hc, Option.some.injEq] at h
                rw [← h]
                exact SStep.iteTrue hc
        | error f =>
            simp only [hc, Option.some.injEq] at h
            rw [← h]
            exact SStep.iteFault hc
    | loop c body =>
        simp only [sStepFun, Option.some.injEq] at h
        rw [← h]
        exact SStep.loopEnter
          ((SResume_iff_sResumeFun env m p retTy (.loop c body k) _).2 rfl)
    | ret e =>
        cases e with
        | none =>
            simp only [sStepFun] at h
            by_cases hv : retTy = .void
            · rw [if_pos hv] at h
              simp only [Option.some.injEq] at h
              rw [← h]
              exact SStep.retNone hv
                ((SResumeRet_iff_sResumeRetFun env m p retTy k .undef _).2 rfl)
            · rw [if_neg hv] at h
              simp at h
        | some e' =>
            simp only [sStepFun] at h
            cases he : evalExpr env m e' with
            | error f =>
                simp only [he, Option.some.injEq] at h
                rw [← h]
                exact SStep.retFault he
            | ok v =>
                cases hc : castVal e'.ty retTy v with
                | error f =>
                    simp only [he, hc, Option.some.injEq] at h
                    rw [← h]
                    exact SStep.retCastFault he hc
                | ok v' =>
                    simp only [he, hc, Option.some.injEq] at h
                    rw [← h]
                    exact SStep.retSome he hc
                      ((SResumeRet_iff_sResumeRetFun env m p retTy k v' _).2 rfl)
    | call fname args dest =>
        simp only [sStepFun] at h
        cases hf : p.lookup fname with
        | none =>
            simp only [hf, Option.some.injEq] at h
            rw [← h]
            exact SStep.callUnresolved hf
        | some fn =>
            cases ha : evalArgs env m args (fn.params.map (·.2)) with
            | error f =>
                simp only [hf, ha, Option.some.injEq] at h
                rw [← h]
                exact SStep.callFault hf ha
            | ok vs =>
                simp only [hf, ha, Option.some.injEq] at h
                rw [← h]
                exact SStep.call hf ha
    | externCall name args dest =>
        simp only [sStepFun] at h
        cases hs : libSig name with
        | none =>
            simp only [hs, Option.some.injEq] at h
            rw [← h]
            exact SStep.externUnresolved hs
        | some psret =>
            obtain ⟨ps, ret⟩ := psret
            simp only [hs] at h
            cases hx : externCallExec env m name args with
            | error f =>
                simp only [hx, Option.some.injEq] at h
                rw [← h]
                exact SStep.externCallFault hs hx
            | ok mrv =>
                obtain ⟨m', r⟩ := mrv
                simp only [hx] at h
                cases hb : externBind env dest ret r with
                | error f =>
                    simp only [hb, Option.some.injEq] at h
                    rw [← h]
                    exact SStep.externDestCastFault hs hx hb
                | ok env' =>
                    simp only [hb, Option.some.injEq] at h
                    rw [← h]
                    exact SStep.externOk hs hx hb
                      ((SResume_iff_sResumeFun env' m' p retTy k _).2 rfl)
  constructor
  · intro hstep
    cases hstep with
    | skipStep hres =>
        simp only [sStepFun, Option.some.injEq]
        exact (SResume_iff_sResumeFun _ _ _ _ _ _).1 hres
    | seqStep =>
        simp only [sStepFun]
    | blockStep =>
        simp only [sStepFun]
    | declOk he hc hres =>
        simp only [sStepFun, he, hc, Option.some.injEq]
        exact (SResume_iff_sResumeFun _ _ _ _ _ _).1 hres
    | declFault he =>
        simp only [sStepFun, he]
    | declCastFault he hc =>
        simp only [sStepFun, he, hc]
    | declCell ha hres =>
        simp only [sStepFun, ha, Option.some.injEq]
        exact (SResume_iff_sResumeFun _ _ _ _ _ _).1 hres
    | declArrayOk hx hres =>
        simp only [sStepFun, hx, Option.some.injEq]
        exact (SResume_iff_sResumeFun _ _ _ _ _ _).1 hres
    | declArrayFault hx =>
        simp only [sStepFun, hx]
    | assignLocal he hc hres =>
        simp only [sStepFun, he, hc, Option.some.injEq]
        exact (SResume_iff_sResumeFun _ _ _ _ _ _).1 hres
    | assignLocalFault he =>
        simp only [sStepFun, he]
    | assignLocalCastFault he hc =>
        simp only [sStepFun, he, hc]
    | assignHeap he hs hres =>
        simp only [sStepFun, he, hs, Option.some.injEq]
        exact (SResume_iff_sResumeFun _ _ _ _ _ _).1 hres
    | assignHeapEvalFault he =>
        simp only [sStepFun, he]
    | assignHeapStoreFault he hs =>
        simp only [sStepFun, he, hs]
    | iteTrue hc =>
        simp only [sStepFun, hc]
    | iteFalse hc =>
        simp only [sStepFun, hc]
    | iteFault hc =>
        simp only [sStepFun, hc]
    | loopEnter hres =>
        simp only [sStepFun, Option.some.injEq]
        exact (SResume_iff_sResumeFun _ _ _ _ _ _).1 hres
    | retNone hrt hres =>
        simp only [sStepFun]
        rw [if_pos hrt]
        simp only [Option.some.injEq]
        exact (SResumeRet_iff_sResumeRetFun _ _ _ _ _ _ _).1 hres
    | retSome he hc hres =>
        simp only [sStepFun, he, hc, Option.some.injEq]
        exact (SResumeRet_iff_sResumeRetFun _ _ _ _ _ _ _).1 hres
    | retFault he =>
        simp only [sStepFun, he]
    | retCastFault he hc =>
        simp only [sStepFun, he, hc]
    | call hf ha =>
        simp only [sStepFun, hf, ha]
    | callFault hf ha =>
        simp only [sStepFun, hf, ha]
    | callUnresolved hf =>
        simp only [sStepFun, hf]
    | externOk hsig hx hb hres =>
        simp only [sStepFun, hsig, hx, hb, Option.some.injEq]
        exact (SResume_iff_sResumeFun _ _ _ _ _ _).1 hres
    | externCallFault hsig hx =>
        simp only [sStepFun, hsig, hx]
    | externDestCastFault hsig hx hb =>
        simp only [sStepFun, hsig, hx, hb]
    | externUnresolved hsig =>
        simp only [sStepFun, hsig]
  · exact hsome s o

/-- Stuck is exactly the absence of a step. -/
theorem sStepFun_none_iff (s : SState) :
    sStepFun s = none ↔ ¬ ∃ o, SStep s o := by
  have hsome : ∀ (s : SState) (o : SOutcome), sStepFun s = some o → SStep s o :=
    fun s o h => (SStep_iff_sStepFun s o).2 h
  have hshape : ∀ (s : SState), sStepFun s = none →
      s.stmt = .ret none ∧ s.retTy ≠ .void := by
    intro s h
    obtain ⟨env, m, p, retTy, stmt, k⟩ := s
    cases stmt with
    | skip =>
        simp only [sStepFun] at h
        simp at h
    | seq a b =>
        simp only [sStepFun] at h
        simp at h
    | block body =>
        simp only [sStepFun] at h
        simp at h
    | decl x t e =>
        simp only [sStepFun] at h
        cases he : evalExpr env m e with
        | error f => simp only [he] at h; cases h
        | ok v =>
            cases hc : castVal e.ty t v with
            | error f => simp only [he, hc] at h; cases h
            | ok v' => simp only [he, hc] at h; cases h
    | declCell x t =>
        simp only [sStepFun] at h
        simp at h
    | declArray x t n init =>
        simp only [sStepFun] at h
        cases hx : declArrayExec env m x t n init with
        | error f => simp only [hx] at h; cases h
        | ok em =>
            obtain ⟨env', m'⟩ := em
            simp only [hx] at h; cases h
    | assign lv e =>
        cases lv with
        | var x t =>
            simp only [sStepFun] at h
            cases he : evalExpr env m e with
            | error f => simp only [he] at h; cases h
            | ok v =>
                cases hc : castVal e.ty t v with
                | error f => simp only [he, hc] at h; cases h
                | ok v' => simp only [he, hc] at h; cases h
        | index a i t =>
            simp only [sStepFun] at h
            cases he : evalExpr env m e with
            | error f => simp only [he] at h; cases h
            | ok v =>
                cases hs : storeLValue env m (.index a i t) e.ty v with
                | error f => simp only [he, hs] at h; cases h
                | ok m' => simp only [he, hs] at h; cases h
    | ite c t e =>
        simp only [sStepFun] at h
        cases hc : evalCond env m c with
        | ok b => cases b <;> (simp only [hc] at h; cases h)
        | error f => simp only [hc] at h; cases h
    | loop c body =>
        simp only [sStepFun] at h
        simp at h
    | ret e =>
        cases e with
        | none =>
            simp only [sStepFun] at h
            constructor
            · rfl
            · intro hv
              rw [if_pos hv] at h
              simp at h
        | some e' =>
            simp only [sStepFun] at h
            cases he : evalExpr env m e' with
            | error f => simp only [he] at h; cases h
            | ok v =>
                cases hc : castVal e'.ty retTy v with
                | error f => simp only [he, hc] at h; cases h
                | ok v' => simp only [he, hc] at h; cases h
    | call fname args dest =>
        simp only [sStepFun] at h
        cases hf : p.lookup fname with
        | none => simp only [hf] at h; cases h
        | some fn =>
            cases ha : evalArgs env m args (fn.params.map (·.2)) with
            | error f => simp only [hf, ha] at h; cases h
            | ok vs => simp only [hf, ha] at h; cases h
    | externCall name args dest =>
        simp only [sStepFun] at h
        cases hs : libSig name with
        | none => simp only [hs] at h; cases h
        | some psret =>
            obtain ⟨ps, ret⟩ := psret
            simp only [hs] at h
            cases hx : externCallExec env m name args with
            | error f => simp only [hx] at h; cases h
            | ok mrv =>
                obtain ⟨m', r⟩ := mrv
                simp only [hx] at h
                cases hb : externBind env dest ret r with
                | error f => simp only [hb] at h; cases h
                | ok env' => simp only [hb] at h; cases h
  constructor
  · intro h hx
    obtain ⟨env, m, p, retTy, stmt, k⟩ := s
    obtain ⟨hstmt, hrt⟩ := hshape ⟨env, m, p, retTy, stmt, k⟩ h
    subst hstmt
    obtain ⟨o, hstep⟩ := hx
    cases hstep with
    | retNone hrt' _ => exact hrt hrt'
  · intro h
    cases hs : sStepFun s with
    | none => rfl
    | some o => exact absurd ⟨o, hsome s o hs⟩ h

/-- One step has a single outcome. -/
theorem SStep_deterministic {s : SState} {o o' : SOutcome}
    (h : SStep s o) (h' : SStep s o') : o = o' := by
  have h1 : sStepFun s = some o := (SStep_iff_sStepFun s o).1 h
  have h2 : sStepFun s = some o' := (SStep_iff_sStepFun s o').1 h'
  rw [h1] at h2
  exact Option.some.inj h2

/-! ## The computable runner -/

/-- `n` steps from a state, as a computable function. Fuel `0` is the state
itself; a terminal outcome is reached at fuel `1` and has no later value. -/
def sRunFun : Nat → SState → Option SOutcome
  | 0, s => some (.step s)
  | 1, s => sStepFun s
  | n + 2, s =>
      match sStepFun s with
      | some (.step s') => sRunFun (n + 1) s'
      | _ => none

/-- The runner is the graph of `SRunN` at the same fuel. -/
theorem SRunN_iff_sRunFun (s : SState) (n : Nat) (o : SOutcome) :
    SRunN s n o ↔ sRunFun n s = some o := by
  have combine : ∀ (k : Nat) (st : SState) (o : SOutcome) (s' : SState),
      sStepFun st = some (.step s') → sRunFun k s' = some o →
      sRunFun (k + 1) st = some o := by
    intro k
    induction k with
    | zero =>
        intro st o s' hfun hrec
        show sStepFun st = some o
        rw [hfun]
        exact hrec
    | succ k ih =>
        intro st o s' hfun hrec
        have hd : sRunFun (k + 2) st = (match sStepFun st with
            | some (.step s'') => sRunFun (k + 1) s''
            | _ => none) := rfl
        rw [hd, hfun]
        exact hrec
  constructor
  · intro hrun
    induction hrun with
    | zero => rfl
    | ret hstep => exact (SStep_iff_sStepFun _ (.ret _ _)).1 hstep
    | fault hstep => exact (SStep_iff_sStepFun _ (.fault _)).1 hstep
    | step hstep ht ih =>
        exact combine _ _ _ _ ((SStep_iff_sStepFun _ (.step _)).1 hstep) ih
  · intro h
    revert s
    refine Nat.strongRecOn n (motive := fun n => ∀ (s : SState),
      sRunFun n s = some o → SRunN s n o) ?_
    intro n ih s h
    rcases n with _ | n
    · have ho : (SOutcome.step s) = o := Option.some.inj h
      subst ho
      exact SRunN.zero s
    · rcases n with _ | m
      · have hstep : SStep s o := (SStep_iff_sStepFun s o).2 h
        cases o with
        | step s' => exact SRunN.step hstep (SRunN.zero s')
        | ret v mm => exact SRunN.ret hstep
        | fault f => exact SRunN.fault hstep
      · have hd : sRunFun (Nat.succ (Nat.succ m)) s =
            (match sStepFun s with
              | some (.step s') => sRunFun (Nat.succ m) s'
              | _ => none) := rfl
        rw [hd] at h
        cases hs : sStepFun s with
        | none =>
            rw [hs] at h
            simp at h
        | some o' =>
            cases o' with
            | step s' =>
                have hrec : sRunFun (Nat.succ m) s' = some o := by
                  rw [hs] at h
                  exact h
                exact SRunN.step ((SStep_iff_sStepFun s (.step s')).2 hs)
                  (ih (Nat.succ m) (by omega) s' hrec)
            | ret v mm =>
                rw [hs] at h
                simp at h
            | fault f =>
                rw [hs] at h
                simp at h

/-- Same-fuel runs have a single outcome. -/
theorem SRunN_deterministic {s : SState} {n : Nat} {o o' : SOutcome}
    (h : SRunN s n o) (h' : SRunN s n o') : o = o' := by
  have h1 : sRunFun n s = some o := (SRunN_iff_sRunFun s n o).1 h
  have h2 : sRunFun n s = some o' := (SRunN_iff_sRunFun s n o').1 h'
  rw [h1] at h2
  exact Option.some.inj h2

/-- A failed run is not resurrected by more fuel. -/
theorem sRunFun_none_succ {s : SState} {n : Nat}
    (h : sRunFun n s = none) : sRunFun (n + 1) s = none := by
  have key : ∀ k : Nat, ∀ (s : SState),
      sRunFun k s = none → sRunFun (k + 1) s = none := by
    intro k
    refine Nat.strongRecOn k (motive := fun k => ∀ (s : SState),
      sRunFun k s = none → sRunFun (k + 1) s = none) ?_
    intro k ih s h
    rcases k with _ | k
    · simp only [sRunFun] at h
      simp at h
    · rcases k with _ | m
      · simp only [sRunFun] at h
        simp only [sRunFun]
        simp only [h]
      · have hd : sRunFun (Nat.succ (Nat.succ m)) s =
            (match sStepFun s with
              | some (.step s') => sRunFun (Nat.succ m) s'
              | _ => none) := rfl
        have hd3 : sRunFun (Nat.succ (Nat.succ (Nat.succ m))) s =
            (match sStepFun s with
              | some (.step s') => sRunFun (Nat.succ (Nat.succ m)) s'
              | _ => none) := rfl
        rw [hd] at h
        rw [hd3]
        cases hs : sStepFun s with
        | none => rfl
        | some o' =>
            cases o' with
            | step s' =>
                have hrec : sRunFun (Nat.succ m) s' = none := by
                  rw [hs] at h
                  exact h
                have hih : sRunFun (Nat.succ (Nat.succ m)) s' = none :=
                  ih (Nat.succ m) (by omega) s' hrec
                exact hih
            | ret v mm => rfl
            | fault f => rfl
  exact key n s h

/-- A terminal outcome ends the run one fuel later. -/
theorem sRunFun_terminal_succ {s : SState} {n : Nat} {o : SOutcome}
    (h : sRunFun n s = some o) (ht : o.isTerminal) :
    sRunFun (n + 1) s = none := by
  have key : ∀ k : Nat, ∀ (s : SState) (o : SOutcome),
      sRunFun k s = some o → o.isTerminal → sRunFun (k + 1) s = none := by
    intro k
    refine Nat.strongRecOn k (motive := fun k => ∀ (s : SState) (o : SOutcome),
      sRunFun k s = some o → o.isTerminal → sRunFun (k + 1) s = none) ?_
    intro k ih s o h ht
    rcases k with _ | k
    · simp only [sRunFun, Option.some.injEq] at h
      rw [← h] at ht
      simp [SOutcome.isTerminal] at ht
    · rcases k with _ | m
      · simp only [sRunFun] at h
        simp only [sRunFun]
        rw [h]
        cases o with
        | step s' => simp [SOutcome.isTerminal] at ht
        | ret v mm => rfl
        | fault f => rfl
      · have hd : sRunFun (Nat.succ (Nat.succ m)) s =
            (match sStepFun s with
              | some (.step s') => sRunFun (Nat.succ m) s'
              | _ => none) := rfl
        have hd3 : sRunFun (Nat.succ (Nat.succ (Nat.succ m))) s =
            (match sStepFun s with
              | some (.step s') => sRunFun (Nat.succ (Nat.succ m)) s'
              | _ => none) := rfl
        rw [hd] at h
        rw [hd3]
        cases hs : sStepFun s with
        | none => rfl
        | some o' =>
            cases o' with
            | step s' =>
                have hrec : sRunFun (Nat.succ m) s' = some o := by
                  rw [hs] at h
                  exact h
                have hih : sRunFun (Nat.succ (Nat.succ m)) s' = none :=
                  ih (Nat.succ m) (by omega) s' o hrec ht
                exact hih
            | ret v mm => rfl
            | fault f => rfl
  exact key n s o h ht

/-- A terminal outcome at some fuel has no value at any later fuel. -/
theorem sRunFun_terminal_no_later {s : SState} {n : Nat} {o : SOutcome}
    (h : sRunFun n s = some o) (ht : o.isTerminal) :
    ∀ k : Nat, sRunFun (n + k + 1) s = none := by
  have h1 : sRunFun (n + 1) s = none := sRunFun_terminal_succ h ht
  have hiter : ∀ k : Nat, sRunFun (n + 1 + k) s = none := by
    intro k
    induction k with
    | zero => simpa using h1
    | succ j ih =>
        have := sRunFun_none_succ ih
        simpa [Nat.add_assoc] using this
  intro k
  rw [show n + k + 1 = n + 1 + k by omega]
  exact hiter k

/-- Halting has a single outcome. -/
theorem SHaltsTo_deterministic {s : SState} {o o' : SOutcome}
    (h : SHaltsTo s o) (h' : SHaltsTo s o') : o = o' := by
  have key : ∀ {o : SOutcome}, SHaltsTo s o → ∃ n : Nat,
      sRunFun n s = some o ∧ o.isTerminal := by
    intro o hh
    cases hh with
    | ret hrun => exact ⟨_, (SRunN_iff_sRunFun s _ _).1 hrun, trivial⟩
    | fault hrun => exact ⟨_, (SRunN_iff_sRunFun s _ _).1 hrun, trivial⟩
  obtain ⟨n, hn, htn⟩ := key h
  obtain ⟨n', hn', htn'⟩ := key h'
  have agree : ∀ {a b : Nat} {v v' : SOutcome}, sRunFun a s = some v → v.isTerminal →
      a ≤ b → sRunFun b s = some v' → v' = v ∧ b = a := by
    intro a b v v' ha htv hle hb
    rcases Nat.lt_or_ge a b with hlt | hge
    · exfalso
      obtain ⟨k, hk⟩ : ∃ k, b = a + k + 1 := ⟨b - a - 1, by omega⟩
      rw [hk, sRunFun_terminal_no_later ha htv k] at hb
      cases hb
    · have hab : a = b := by omega
      subst hab
      exact ⟨(Option.some.inj (by rw [ha] at hb; exact hb)).symm, rfl⟩
  rcases Nat.le_total n n' with hle | hle
  · exact (agree hn htn hle hn').1.symm
  · exact (agree hn' htn' hle hn).1

/-- A divergent state does not halt. -/
theorem SDiverges_not_halts {s : SState} (hd : SDiverges s)
    {o : SOutcome} (h : SHaltsTo s o) : False := by
  have key : ∀ {o : SOutcome}, SHaltsTo s o → ∃ n : Nat,
      sRunFun n s = some o ∧ o.isTerminal := by
    intro o hh
    cases hh with
    | ret hrun => exact ⟨_, (SRunN_iff_sRunFun s _ _).1 hrun, trivial⟩
    | fault hrun => exact ⟨_, (SRunN_iff_sRunFun s _ _).1 hrun, trivial⟩
  obtain ⟨n, hn, htn⟩ := key h
  obtain ⟨s', hs'⟩ := hd n
  have h1 : sRunFun (n + 1) s = some (.step s') :=
    (SRunN_iff_sRunFun s (n + 1) (.step s')).1 hs'
  have h2 : sRunFun (n + 1) s = none := sRunFun_terminal_succ hn htn
  rw [h1] at h2
  cases h2

/-- `uint64_t spin(void) { while (1) ; }`: the smallest divergent program. -/
def spinFunc : SFunc where
  name := "spin"
  ret := .u64
  params := []
  body := .loop (.num 1 .int) .skip

/-- The divergent witness program. -/
def spinProg : Program := { funcs := [spinFunc] }

/-- The witness really diverges. -/
theorem spin_diverges : SDiverges (initState spinFunc spinProg [] Mem.empty) := by
  let s1 : SState := ⟨bindParams [] [], Mem.empty, spinProg, .u64, .skip,
    .loop (.num 1 .int) .skip .stop⟩
  have hcyc : SRunN (initState spinFunc spinProg [] Mem.empty) 1 (.step s1) :=
    SRunN.step (SStep.loopEnter (SResume.loopTrue rfl)) (SRunN.zero s1)
  have hstep : SStep s1 (.step s1) := SStep.skipStep (SResume.loopTrue rfl)
  have hmain : ∀ n : Nat,
      SRunN (initState spinFunc spinProg [] Mem.empty) (n + 1) (.step s1) := by
    intro n
    induction n with
    | zero => simpa using hcyc
    | succ j ih =>
        have h2 : SRunN s1 1 (.step s1) := SRunN.step hstep (SRunN.zero s1)
        exact sRunN_append ih h2
  intro n
  exact ⟨s1, hmain n⟩

/-- The witness really does not halt. -/
theorem spin_not_halts {o : SOutcome} :
    ¬ SHaltsTo (initState spinFunc spinProg [] Mem.empty) o := by
  intro h
  exact SDiverges_not_halts spin_diverges h

/-! ## The generic call-site composition -/

/-- A continuation wrapper that passes a return through to the caller's frame. -/
def RetPass (kw k : SCont) : Prop :=
  ∀ {env : Env} {m : Mem} {p : Program} {rt : STy} {v : Val} {o : SOutcome},
    SResumeRet env m p rt k v o → SResumeRet env m p rt kw v o

/-- A finite source run of a function body from its parameter binding, ending at
its `return` with a value the evaluator and the return conversion confirm. -/
def BodyRun (p : Program) (f : SFunc) (args : List Val) (m : Mem)
    (k : SCont) (v : Val) (m' : Mem) : Prop :=
  ∃ (n : Nat) (e : SExpr) (env' : Env) (kw : SCont),
    SRunN ⟨bindParams f.params args, m, p, f.ret, f.body, k⟩ n
      (.step ⟨env', m', p, f.ret, .ret (some e), kw⟩) ∧
    RetPass kw k ∧
    evalExpr env' m' e = .ok v ∧
    castVal e.ty f.ret v = .ok v

/-- A call site whose result is bound to a destination: the callee's body run,
the return conversion, the frame's destination conversion and the caller's
resumption. -/
theorem sStep_call_body_run_some
    {p : Program} {fname : String} {f : SFunc} {argsText : List SExpr}
    {env : Env} {m : Mem} {retTy : STy} {x : VarName} {t : STy}
    {rest : SStmt} {k : SCont} {vs : List Val} {n : Nat}
    {e : SExpr} {env' : Env} {kw : SCont} {v vRet v' : Val} {m' : Mem}
    (hfn : p.lookup fname = some f)
    (hargs : evalArgs env m argsText (f.params.map (·.2)) = .ok vs)
    (hbody : SRunN ⟨bindParams f.params vs, m, p, f.ret, f.body,
        .frame env (some (x, t)) retTy (.seq rest k)⟩ n
      (.step ⟨env', m', p, f.ret, .ret (some e), kw⟩))
    (hpass : RetPass kw (.frame env (some (x, t)) retTy (.seq rest k)))
    (he : evalExpr env' m' e = .ok v)
    (hretCast : castVal e.ty f.ret v = .ok vRet)
    (hcast : castVal f.ret t vRet = .ok v') :
    ∃ n' : Nat,
      SRunN ⟨env, m, p, retTy, .call fname argsText (some (x, t)), .seq rest k⟩ n'
        (.step ⟨Env.update env x v', m', p, retTy, rest, k⟩) := by
  have htail : ∃ n', SRunN ⟨env', m', p, f.ret, .ret (some e), kw⟩ n'
      (.step ⟨Env.update env x v', m', p, retTy, rest, k⟩) :=
    ⟨_, SRunN.step
      (SStep.retSome he hretCast (hpass (SResumeRet.frameSome hcast SResume.seq)))
      (SRunN.zero _)⟩
  obtain ⟨n', hn'⟩ := htail
  exact ⟨_, SRunN.step (SStep.call hfn hargs) (sRunN_append hbody hn')⟩

/-- A call site whose result is discarded: the callee's body run, the return
conversion, the frame without a destination and the caller's resumption. -/
theorem sStep_call_body_run_none
    {p : Program} {fname : String} {f : SFunc} {argsText : List SExpr}
    {env : Env} {m : Mem} {retTy : STy} {rest : SStmt} {k : SCont}
    {vs : List Val} {n : Nat} {e : SExpr} {env' : Env} {kw : SCont}
    {v vRet : Val} {m' : Mem}
    (hfn : p.lookup fname = some f)
    (hargs : evalArgs env m argsText (f.params.map (·.2)) = .ok vs)
    (hbody : SRunN ⟨bindParams f.params vs, m, p, f.ret, f.body,
        .frame env none retTy (.seq rest k)⟩ n
      (.step ⟨env', m', p, f.ret, .ret (some e), kw⟩))
    (hpass : RetPass kw (.frame env none retTy (.seq rest k)))
    (he : evalExpr env' m' e = .ok v)
    (hretCast : castVal e.ty f.ret v = .ok vRet) :
    ∃ n' : Nat,
      SRunN ⟨env, m, p, retTy, .call fname argsText none, .seq rest k⟩ n'
        (.step ⟨env, m', p, retTy, rest, k⟩) := by
  have htail : ∃ n', SRunN ⟨env', m', p, f.ret, .ret (some e), kw⟩ n'
      (.step ⟨env, m', p, retTy, rest, k⟩) :=
    ⟨_, SRunN.step
      (SStep.retSome he hretCast (hpass (SResumeRet.frameNone SResume.seq)))
      (SRunN.zero _)⟩
  obtain ⟨n', hn'⟩ := htail
  exact ⟨_, SRunN.step (SStep.call hfn hargs) (sRunN_append hbody hn')⟩

/-- A body run at the function boundary halts the whole function. -/
theorem bodyRun_halts {p : Program} {f : SFunc} {args : List Val} {m : Mem}
    {v : Val} {m' : Mem} (h : BodyRun p f args m .stop v m') :
    SHaltsTo (initState f p args m) (.ret v m') := by
  obtain ⟨n, e, env', kw, hrun, hpass, he, hcast⟩ := h
  have hstep : SStep ⟨env', m', p, f.ret, .ret (some e), kw⟩ (.ret v m') :=
    SStep.retSome he hcast (hpass (SResumeRet.stop v))
  exact SHaltsTo.ret (sRunN_append hrun (SRunN.ret hstep))

/-! ## Arithmetic, store, reference-status and load facts -/

/-- The status half of the packed lexer word. -/
theorem evalExpr_lexCode_mod16 {env : Env} {m : Mem} {st : Json.Status}
    {count : Nat}
    (hr : env "r" = some (.int (lexCode st count : Int)))
    (hc : Json.Abi.statusCode st < 16)
    (hb : lexCode st count < 2 ^ 64) :
    evalExpr env m (.arith .mod (.var "r" .u64) (.num 16 .int) .u64) =
      .ok (.int (Json.Abi.statusCode st : Int)) := by
  have hL0 : (0 : Int) ≤ (lexCode st count : Int) := Int.natCast_nonneg _
  have hcI : (Json.Abi.statusCode st : Int) < 16 := by exact_mod_cast hc
  have hc0 : (0 : Int) ≤ (Json.Abi.statusCode st : Int) := Int.natCast_nonneg _
  have hbI : (lexCode st count : Int) < 18446744073709551616 := by
    have h := Int.ofNat_lt.mpr hb
    simpa using h
  have hcanon : (lexCode st count : Int) % 18446744073709551616 =
      (lexCode st count : Int) := Int.emod_eq_of_lt hL0 hbI
  have h16 : (16 : Int) % 18446744073709551616 = 16 :=
    Int.emod_eq_of_lt (by decide) (by decide)
  have h32 : (16 : Int) % 4294967296 = 16 := Int.emod_eq_of_lt (by decide) (by decide)
  have h16ne : ¬ ((16 : Int) = 0) := by decide
  have htmod : (lexCode st count : Int).tmod 16 = (lexCode st count : Int) % 16 :=
    Int.tmod_eq_emod_of_nonneg hL0
  have hcast : (lexCode st count : Int) =
      (Json.Abi.statusCode st : Int) + 16 * (count : Int) := by
    unfold lexCode
    push_cast
    omega
  have hmod : (lexCode st count : Int) % 16 = (Json.Abi.statusCode st : Int) := by
    rw [hcast, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt hc0 (by omega)
  have hfin : (Json.Abi.statusCode st : Int) % 18446744073709551616 =
      (Json.Abi.statusCode st : Int) := Int.emod_eq_of_lt hc0 (by omega)
  simp [evalExpr, arithOpToVal, Val.arith, Val.ofSigned, hr, castVal, Val.cast, SExpr.ty,
    STy.target, Ty.interpret, Ty.isSigned, Ty.bitWidth, Ty.isInteger, Val.normalize,
    Val.signedValue, hcanon, h16, h32, h16ne, htmod, hmod, hfin]

/-- The count half of the packed lexer word. -/
theorem evalExpr_lexCode_div16 {env : Env} {m : Mem} {st : Json.Status}
    {count : Nat}
    (hr : env "r" = some (.int (lexCode st count : Int)))
    (hc : Json.Abi.statusCode st < 16)
    (hb : lexCode st count < 2 ^ 64) :
    evalExpr env m (.arith .div (.var "r" .u64) (.num 16 .int) .u64) =
      .ok (.int (count : Int)) := by
  have hL0 : (0 : Int) ≤ (lexCode st count : Int) := Int.natCast_nonneg _
  have hcI : (Json.Abi.statusCode st : Int) < 16 := by exact_mod_cast hc
  have hc0 : (0 : Int) ≤ (Json.Abi.statusCode st : Int) := Int.natCast_nonneg _
  have hcount0 : (0 : Int) ≤ (count : Int) := Int.natCast_nonneg _
  have hbI : (lexCode st count : Int) < 18446744073709551616 := by
    have h := Int.ofNat_lt.mpr hb
    simpa using h
  have hcanon : (lexCode st count : Int) % 18446744073709551616 =
      (lexCode st count : Int) := Int.emod_eq_of_lt hL0 hbI
  have h16 : (16 : Int) % 18446744073709551616 = 16 :=
    Int.emod_eq_of_lt (by decide) (by decide)
  have h32 : (16 : Int) % 4294967296 = 16 := Int.emod_eq_of_lt (by decide) (by decide)
  have h16ne : ¬ ((16 : Int) = 0) := by decide
  have htdiv : (lexCode st count : Int).tdiv 16 = (lexCode st count : Int) / 16 :=
    Int.tdiv_eq_ediv_of_nonneg hL0
  have hcast : (lexCode st count : Int) =
      (Json.Abi.statusCode st : Int) + 16 * (count : Int) := by
    unfold lexCode
    push_cast
    omega
  have hdiv : (lexCode st count : Int) / 16 = (count : Int) := by
    rw [hcast]
    rw [Int.add_mul_ediv_left (Json.Abi.statusCode st : Int) (count : Int)
      (by decide : (16 : Int) ≠ 0)]
    rw [Int.ediv_eq_zero_of_lt hc0 hcI]
    omega
  have hcount64 : (count : Int) < 18446744073709551616 := by
    have h1 : count ≤ lexCode st count := by
      unfold lexCode
      omega
    have h := Int.ofNat_lt.mpr (Nat.lt_of_le_of_lt h1 hb)
    simpa using h
  have hfin : (count : Int) % 18446744073709551616 = (count : Int) :=
    Int.emod_eq_of_lt hcount0 hcount64
  simp [evalExpr, arithOpToVal, Val.arith, Val.ofSigned, hr, castVal, Val.cast, SExpr.ty,
    STy.target, Ty.interpret, Ty.isSigned, Ty.bitWidth, Ty.isInteger, Val.normalize,
    Val.signedValue, hcanon, h16, h32, h16ne, htdiv, hdiv, hfin]

/-- The tape's first header word is storable. -/
theorem storeLValue_tape0 {env : Env} {m : Mem} {tb : Block} {to' : Offset}
    {cap : Nat} {x : Int}
    (henv : env "tape" = some (.ptr tb to'))
    (hpre : jsonTapePre m tb to' cap) :
    ∃ m', storeLValue env m
      (.index (.var "tape" (.ptr .u64)) (.num 0 .int) .u64) .u64 (.int x) = .ok m' := by
  obtain ⟨halign, hin, hwr, -, -, -⟩ := hpre
  cases hb : m.blocks tb with
  | none => simp [Mem.inBounds, hb] at hin
  | some blk =>
      have hbound : to' + 8 ≤ blk.size := by simpa [Mem.inBounds, hb] using hin
      have hle : to' ≤ blk.size := Nat.le_trans (Nat.le_add_right to' 8) hbound
      have h0 : ¬ ((to' : Int) < 0) := by omega
      have hcw : blk.canWrite to' 8 = true := by simpa [Mem.writable, hb] using hwr
      have hcast : castVal .u64 .u64 (.int x) = .ok (.int (x % 18446744073709551616)) := by
        simp [castVal, Val.cast, STy.target, Ty.interpret, Ty.isSigned, Ty.bitWidth,
          Ty.isInteger, Val.normalize]
      have haddr : evalAddr env m
          (.index (.var "tape" (.ptr .u64)) (.num 0 .int) .u64) = .ok (tb, to') := by
        simp [evalAddr, evalExpr, SExpr.ty, STy.target, henv, Ty.interpret, Ty.isSigned,
          Ty.bitWidth, Ty.isInteger, Val.normalize, Val.signedValue, Ty.sizeOf, Mem.ptrAdd,
          hb, hle, h0]
      have hstore : m.store .u64 tb to' (.int (x % 18446744073709551616)) =
          .ok (storedU64 m blk tb to' (x % 18446744073709551616)) :=
        storeU64_eq_stored hb hbound halign hcw
      refine ⟨storedU64 m blk tb to' (x % 18446744073709551616), ?_⟩
      simp [storeLValue, hcast, haddr, SLValue.ty, STy.target, Chunk.ofTy?, hstore]

/-- The tape's second header word is storable. -/
theorem storeLValue_tape1 {env : Env} {m : Mem} {tb : Block} {to' : Offset}
    {cap : Nat} {x : Int}
    (henv : env "tape" = some (.ptr tb to'))
    (hpre : jsonTapePre m tb to' cap) :
    ∃ m', storeLValue env m
      (.index (.var "tape" (.ptr .u64)) (.num 1 .int) .u64) .u64 (.int x) = .ok m' := by
  obtain ⟨halign, -, -, hin, hwr, -⟩ := hpre
  cases hb : m.blocks tb with
  | none => simp [Mem.inBounds, hb] at hin
  | some blk =>
      have hbound : to' + 8 + 8 ≤ blk.size := by simpa [Mem.inBounds, hb] using hin
      have hle : to' + 8 ≤ blk.size :=
        Nat.le_trans (Nat.le_add_right (to' + 8) 8) hbound
      have hleI : (to' : Int) + 8 ≤ (blk.size : Int) := by exact_mod_cast hle
      have h0 : ¬ ((to' : Int) + 8 < 0) := by omega
      have hcw : blk.canWrite (to' + 8) 8 = true := by simpa [Mem.writable, hb] using hwr
      have halign' : (to' + 8) % 8 = 0 := by
        have h1 : (to' + 8) % 8 = to' % 8 := by
          have h := Nat.add_mul_mod_self_left to' 8 1
          simpa using h
        rw [h1, halign]
      have hcast : castVal .u64 .u64 (.int x) = .ok (.int (x % 18446744073709551616)) := by
        simp [castVal, Val.cast, STy.target, Ty.interpret, Ty.isSigned, Ty.bitWidth,
          Ty.isInteger, Val.normalize]
      have htoNat : ((to' : Int) + 8).toNat = to' + 8 := by omega
      have haddr : evalAddr env m
          (.index (.var "tape" (.ptr .u64)) (.num 1 .int) .u64) = .ok (tb, to' + 8) := by
        simp [evalAddr, evalExpr, SExpr.ty, STy.target, henv, Ty.interpret, Ty.isSigned,
          Ty.bitWidth, Ty.isInteger, Val.normalize, Val.signedValue, Ty.sizeOf, Mem.ptrAdd,
          hb, hle, h0, htoNat, hleI]
      have hstore : m.store .u64 tb (to' + 8) (.int (x % 18446744073709551616)) =
          .ok (storedU64 m blk tb (to' + 8) (x % 18446744073709551616)) :=
        storeU64_eq_stored hb hbound halign' hcw
      refine ⟨storedU64 m blk tb (to' + 8) (x % 18446744073709551616), ?_⟩
      simp [storeLValue, hcast, haddr, SLValue.ty, STy.target, Chunk.ofTy?, hstore]

/-- A successful lexer status is the machine's status on the reference tokens. -/
theorem refStatus_eq_machineStatus_of_refLexStatus_ok
    {bs : Json.Bytes} {cap : Nat}
    (h30 : bs.length < 2 ^ 30) (h : refLexStatus bs cap = .ok) :
    refStatus bs cap = machineStatus (refLex bs) := by
  have h1 : ¬ (fullRefMaxTokens cap < (refLex bs).length) := by
    intro hc
    unfold refLexStatus at h
    rw [if_pos hc] at h
    simp at h
  have h2 : ¬ (Walk.tokenize bs = none) := by
    intro hc
    unfold refLexStatus at h
    rw [if_neg h1, if_pos hc] at h
    simp at h
  unfold refStatus
  rw [if_neg (by omega), if_neg h1, if_neg h2]

/-- An unsuccessful lexer status is the reference status itself. -/
theorem refStatus_eq_of_refLexStatus_ne_ok
    {bs : Json.Bytes} {cap : Nat}
    (h30 : bs.length < 2 ^ 30) (h : refLexStatus bs cap ≠ .ok) :
    refStatus bs cap = refLexStatus bs cap := by
  have h30' : ¬ (2 ^ 30 ≤ bs.length) := by omega
  by_cases h1 : fullRefMaxTokens cap < (refLex bs).length
  · simp only [refStatus, refLexStatus, h30', h1, if_true, if_false]
  · by_cases h2 : Walk.tokenize bs = none
    · simp only [refStatus, refLexStatus, h30', h1, h2, if_true, if_false]
    · simp only [refStatus, refLexStatus, h30', h1, h2, if_true, if_false] at h ⊢
      exact absurd rfl h

/-- A store does not disturb a disjoint eight-byte load. -/
theorem load_u64_of_store_disjoint {m m' : Mem} {b : Block} {o : Offset}
    {w : Int} {o' : Offset}
    (hstore : m.store .u64 b o (.int w) = .ok m')
    (hdisj : o' + 8 ≤ o ∨ o + 8 ≤ o') :
    m'.load .u64 b o' = m.load .u64 b o' := by
  have hstored : ∃ blk : Alloc, m.blocks b = some blk ∧ m' = storedU64 m blk b o w := by
    unfold Mem.store at hstore
    cases hb : m.blocks b with
    | none =>
        rw [hb] at hstore
        simp at hstore
    | some blk =>
        rw [hb] at hstore
        dsimp only at hstore
        split at hstore
        · simp at hstore
        · split at hstore
          · simp at hstore
          · split at hstore
            · simp at hstore
            · exact ⟨blk, rfl, by cases hstore; rfl⟩
  obtain ⟨blk, hblk, hm'⟩ := hstored
  rw [hm']
  exact storedU64_load_disjoint (c := .u64) hblk hdisj

/-- The two header stores extend the frame down to the tape's first word. -/
theorem jsonFrame_header_extend {m mLex m0 m1 : Mem} {tb : Block}
    {to' : Offset} {len : Nat} {w0 w1 : Int}
    (hframe : jsonFrame m mLex tb (to' + 16) len)
    (h0 : mLex.store .u64 tb to' (.int w0) = .ok m0)
    (h1 : m0.store .u64 tb (to' + 8) (.int w1) = .ok m1) :
    jsonFrame m m1 tb to' (16 + len) := by
  have hblocks : ∀ {M M' : Mem} {b : Block} {o : Offset} {w : Int},
      M.store .u64 b o (.int w) = .ok M' → ∀ b', b' ≠ b → M'.blocks b' = M.blocks b' := by
    intro M M' b o w h b' hne
    unfold Mem.store at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · cases h
            simp [hne]
  have hcell : ∀ {M M' : Mem} {b : Block} {o : Offset} {w : Int},
      M.store .u64 b o (.int w) = .ok M' → ∀ j, ¬ (o ≤ j ∧ j < o + 8) →
      M'.cell? b j = M.cell? b j := by
    intro M M' b o w h j hj
    exact Fragment.frag_mem_store_cell_same_out h (by simpa using hj)
  refine ⟨?_, ?_⟩
  · intro b hb
    rw [hblocks h1 b hb, hblocks h0 b hb]
    exact hframe.1 b hb
  · intro j hj
    rcases Nat.lt_or_ge j to' with hlt | hge
    · have hA : ¬ (to' + 8 ≤ j ∧ j < to' + 8 + 8) := by
        intro hcon
        exact Nat.not_le.mpr hlt (Nat.le_trans (Nat.le_add_right to' 8) hcon.1)
      have hB : ¬ (to' ≤ j ∧ j < to' + 8) := by
        intro hcon
        exact Nat.not_le.mpr hlt hcon.1
      have hC : ¬ (to' + 16 ≤ j ∧ j < to' + 16 + len) := by
        intro hcon
        exact Nat.not_le.mpr hlt (Nat.le_trans (Nat.le_add_right to' 16) hcon.1)
      rw [hcell (o := to' + 8) h1 j hA, hcell (o := to') h0 j hB, hframe.2 j hC]
    · have hge' : to' + (16 + len) ≤ j := Nat.not_lt.mp (fun hc => hj ⟨hge, hc⟩)
      have hassoc : (to' + 16) + len = to' + (16 + len) := Nat.add_assoc to' 16 len
      have hle16 : to' + 16 ≤ j :=
        Nat.le_trans (Nat.le_add_right (to' + 16) len) (hassoc ▸ hge')
      have h68 : to' + 8 + 8 = to' + 16 := by rw [Nat.add_assoc]
      have hA : ¬ (to' + 8 ≤ j ∧ j < to' + 8 + 8) := by
        intro hcon
        exact Nat.not_lt.mpr (h68 ▸ hle16) hcon.2
      have hB : ¬ (to' ≤ j ∧ j < to' + 8) := by
        intro hcon
        exact Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right (to' + 8) 8)
          (h68 ▸ hle16)) hcon.2
      have hC : ¬ (to' + 16 ≤ j ∧ j < to' + 16 + len) := by
        intro hcon
        exact Nat.not_lt.mpr hge' (hassoc ▸ hcon.2)
      rw [hcell (o := to' + 8) h1 j hA, hcell (o := to') h0 j hB, hframe.2 j hC]

/-! ## Continuation plugging, header stores and evaluator facts -/

/-- Replace the body-end `.stop` of a continuation by `k`. -/
noncomputable def plugK (k : SCont) : SCont → SCont :=
  SCont.rec k
    (fun b _ ih => .seq b ih)
    (fun c bo _ ih => .loop c bo ih)
    (fun env d rt _ ih => .frame env d rt ih)

theorem plugK_stop (k : SCont) : plugK k .stop = k := rfl

/-- A resumed statement never returns. -/
theorem SResume_not_ret :
    ∀ (env : Env) (m : Mem) (p : Program) (rt : STy) (c : SCont) {v : Val} {m' : Mem},
      ¬ SResume env m p rt c (.ret v m') := by
  intro env m p rt c
  induction c with
  | stop => intro v m' h; cases h
  | seq b k0 ih => intro v m' h; cases h
  | loop e bo k0 ih => intro v m' h; cases h with
      | loopFalse hc hk => exact ih hk
  | frame env' d rt' k0 ih => intro v m' h; cases h

/-- A resumption's step outcome survives the plugging of its continuation. -/
theorem SResume_plug_step (k : SCont) (env : Env) (m : Mem) (p : Program) (rt : STy) :
    ∀ (c : SCont) {o : SOutcome}, SResume env m p rt c o →
      ∀ (s' : SState), o = .step s' →
        SResume env m p rt (plugK k c) (.step { s' with k := plugK k s'.k }) := by
  intro c
  induction c with
  | stop =>
      intro o h s' heq
      cases h with
      | stop => exact absurd heq (by simp)
  | seq b k0 ih =>
      intro o h s' heq
      cases h with
      | seq => cases heq; exact SResume.seq
  | loop e bo k0 ih =>
      intro o h s' heq
      cases h with
      | loopTrue hc => cases heq; exact SResume.loopTrue hc
      | loopFalse hc hk => exact SResume.loopFalse hc (ih hk s' heq)
      | loopFault hc => exact absurd heq (by simp)
  | frame env' d rt' k0 ih =>
      intro o h s' heq
      cases h with
      | frame => exact absurd heq (by simp)

/-- A return's step outcome survives the plugging of its continuation. -/
theorem SResumeRet_plug_step (k : SCont) (env : Env) (m : Mem) (p : Program) (rt : STy)
    (v : Val) :
    ∀ (c : SCont) {o : SOutcome}, SResumeRet env m p rt c v o →
      ∀ (s' : SState), o = .step s' →
        SResumeRet env m p rt (plugK k c) v (.step { s' with k := plugK k s'.k }) := by
  intro c
  induction c with
  | stop =>
      intro o h s' heq
      cases h with
      | stop v0 => exact absurd heq (by simp)
  | seq b k0 ih =>
      intro o h s' heq
      cases h with
      | seq hk => exact SResumeRet.seq (ih hk s' heq)
  | loop e bo k0 ih =>
      intro o h s' heq
      cases h with
      | loop hk => exact SResumeRet.loop (ih hk s' heq)
  | frame env' d rt' k0 ih =>
      intro o h s' heq
      cases h with
      | frameSome hc hk =>
          exact SResumeRet.frameSome hc (SResume_plug_step k _ _ _ _ _ hk s' heq)
      | frameNone hk =>
          exact SResumeRet.frameNone (SResume_plug_step k _ _ _ _ _ hk s' heq)
      | frameCastFault hc => exact absurd heq (by simp)

/-- A step survives the plugging of its continuation. -/
theorem SStep_plug_step (k : SCont) {s s' : SState} (h : SStep s (.step s')) :
    SStep { s with k := plugK k s.k } (.step { s' with k := plugK k s'.k }) := by
  cases h with
  | skipStep hres => exact SStep.skipStep (SResume_plug_step k _ _ _ _ _ hres _ rfl)
  | seqStep => exact SStep.seqStep
  | blockStep => exact SStep.blockStep
  | declOk he hc hres =>
      exact SStep.declOk he hc (SResume_plug_step k _ _ _ _ _ hres _ rfl)
  | declCell ha hres =>
      exact SStep.declCell ha (SResume_plug_step k _ _ _ _ _ hres _ rfl)
  | declArrayOk hx hres =>
      exact SStep.declArrayOk hx (SResume_plug_step k _ _ _ _ _ hres _ rfl)
  | assignLocal he hc hres =>
      exact SStep.assignLocal he hc (SResume_plug_step k _ _ _ _ _ hres _ rfl)
  | assignHeap he hs hres =>
      exact SStep.assignHeap he hs (SResume_plug_step k _ _ _ _ _ hres _ rfl)
  | iteTrue hc => exact SStep.iteTrue hc
  | iteFalse hc => exact SStep.iteFalse hc
  | loopEnter hres =>
      exact SStep.loopEnter (SResume_plug_step k _ _ _ _ _ hres _ rfl)
  | retNone hrt hres =>
      exact SStep.retNone hrt (SResumeRet_plug_step k _ _ _ _ _ _ hres _ rfl)
  | retSome he hc hres =>
      exact SStep.retSome he hc (SResumeRet_plug_step k _ _ _ _ _ _ hres _ rfl)
  | call hfn hargs => exact SStep.call hfn hargs
  | externOk hsig hx hb hres =>
      exact SStep.externOk hsig hx hb (SResume_plug_step k _ _ _ _ _ hres _ rfl)

/-- A run ending at a `return` state survives the plugging of its continuation,
with the return's own continuation plugged too. -/
theorem SRunN_plug_step (k : SCont) (n : Nat) :
    ∀ (s : SState) (o : SOutcome), SRunN s n o →
      ∀ (env' : Env) (mem' : Mem) (p : Program) (rt : STy) (e : SExpr) (kw : SCont),
        o = .step ⟨env', mem', p, rt, .ret (some e), kw⟩ →
        SRunN { s with k := plugK k s.k } n
          (.step ⟨env', mem', p, rt, .ret (some e), plugK k kw⟩) := by
  intro s o h
  induction h with
  | zero s0 =>
      intro env' mem' p rt e kw heq
      cases heq
      exact SRunN.zero _
  | ret hstep => intro env' mem' p rt e kw heq; exact absurd heq (by simp)
  | fault hstep => intro env' mem' p rt e kw heq; exact absurd heq (by simp)
  | step hstep ht ih =>
      intro env' mem' p rt e kw heq
      exact SRunN.step (SStep_plug_step k hstep) (ih env' mem' p rt e kw heq)

/-- Filling a `.stop`-terminated continuation preserves return-passing. -/
theorem plugK_retpass : ∀ (kw : SCont), RetPass kw .stop →
    ∀ k : SCont, RetPass (plugK k kw) k := by
  intro kw
  induction kw with
  | stop =>
      intro _ k
      exact fun h => h
  | seq b c ih =>
      intro hpass k
      have hc : RetPass c .stop := by
        intro env m p rt v o h
        have h2 : SResumeRet env m p rt (.seq b c) v o := hpass h
        cases h2 with
        | seq h3 => exact h3
      intro env m p rt v o h
      exact SResumeRet.seq (ih hc k h)
  | loop c bo k0 ih =>
      intro hpass k
      have hc : RetPass k0 .stop := by
        intro env m p rt v o h
        have h2 : SResumeRet env m p rt (.loop c bo k0) v o := hpass h
        cases h2 with
        | loop h3 => exact h3
      intro env m p rt v o h
      exact SResumeRet.loop (ih hc k h)
  | frame env d rt c ih =>
      intro hpass k
      exfalso
      have h := hpass (SResumeRet.stop (env := env) (m := Mem.empty) (p := shippedProgram)
        (retTy := rt) (Val.undef))
      cases h with
      | frameSome hc hres => exact SResume_not_ret _ _ _ _ c hres
      | frameNone hres => exact SResume_not_ret _ _ _ _ c hres

theorem evalCond_s_eq_zero (env : Env) (m : Mem) (x : Int) (hx : env "s" = some (.int x))
    (h0 : 0 ≤ x) (h1 : x < 2 ^ 64) :
    evalCond env m (SExpr.cmp SCmpOp.eq (SExpr.var "s" STy.u64) (SExpr.num 0 STy.int)) =
      .ok (x = 0) := by
  have hmod : x % 18446744073709551616 = x := Int.emod_eq_of_lt h0 h1
  have hcast1 : castVal STy.u64 STy.u64 (.int x) = .ok (.int x) := by
    simp [castVal, Val.cast, STy.target, Ty.interpret, Ty.isSigned, Ty.bitWidth, Ty.isInteger,
      Val.normalize, hmod]
  have hcast2 : castVal STy.int STy.u64 (.int 0) = .ok (.int 0) := by
    simp [castVal, Val.cast, STy.target, Ty.interpret, Ty.isSigned, Ty.bitWidth, Ty.isInteger,
      Val.normalize, Val.signedValue]
  simp [evalCond, evalExpr, hx, STy.usualConversion, STy.usualArith, STy.promote, STy.rank,
    STy.isIntegral, STy.isSigned, hcast1, hcast2, Val.compare, Val.truthy, SExpr.ty, cmpOpToVal]

/-- The conditional expression's true branch. -/
theorem evalExpr_cond_true (env : Env) (m : Mem) (c a b : SExpr) (t : STy)
    (vc va v : Val)
    (hc : evalExpr env m c = .ok vc) (ht : Val.truthy vc = .ok true)
    (ha : evalExpr env m a = .ok va) (hcast : castVal a.ty t va = .ok v) :
    evalExpr env m (SExpr.cond c a b t) = .ok v := by
  dsimp only [evalExpr]
  rw [hc]
  dsimp only
  rw [ht]
  dsimp only
  rw [ha]
  dsimp only
  exact hcast

/-- The conditional expression's false branch. -/
theorem evalExpr_cond_false (env : Env) (m : Mem) (c a b : SExpr) (t : STy)
    (vc vb v : Val)
    (hc : evalExpr env m c = .ok vc) (ht : Val.truthy vc = .ok false)
    (hb : evalExpr env m b = .ok vb) (hcast : castVal b.ty t vb = .ok v) :
    evalExpr env m (SExpr.cond c a b t) = .ok v := by
  dsimp only [evalExpr]
  rw [hc]
  dsimp only
  rw [ht]
  dsimp only
  rw [hb]
  dsimp only
  exact hcast

/-- The `s == 0` comparison against zero: true exactly at zero. -/
theorem evalExpr_cmp_zero {env : Env} {m : Mem} {x : Nat}
    (hs : env "s" = some (.int (x : Int))) (hx : x < 2 ^ 64) :
    evalExpr env m (SExpr.cmp SCmpOp.eq (SExpr.var "s" STy.u64) (SExpr.num 0 STy.int)) =
      .ok (.int (if x = 0 then 1 else 0)) := by
  have hmod : (x : Int) % 18446744073709551616 = (x : Int) := by
    apply Int.emod_eq_of_lt
    · exact Int.natCast_nonneg _
    · simpa using Int.ofNat_lt.mpr hx
  by_cases hz : x = 0
  · subst hz
    have hcast0 : castVal STy.u64 STy.u64 (.int (0 : Int)) = .ok (.int 0) := by
      simp [castVal, Val.cast, STy.target, Ty.interpret, Ty.isSigned, Ty.bitWidth, Ty.isInteger,
        Val.normalize]
    have hcast2 : castVal STy.int STy.u64 (.int 0) = .ok (.int 0) := by
      simp [castVal, Val.cast, STy.target, Ty.interpret, Ty.isSigned, Ty.bitWidth, Ty.isInteger,
        Val.normalize, Val.signedValue]
    simp [evalExpr, hs, STy.usualConversion, STy.usualArith, STy.promote, STy.rank,
      STy.isIntegral, STy.isSigned, hcast0, hcast2, Val.compare, SExpr.ty, cmpOpToVal]
  · have hcast1 : castVal STy.u64 STy.u64 (.int (x : Int)) = .ok (.int (x : Int)) := by
      simp [castVal, Val.cast, STy.target, Ty.interpret, Ty.isSigned, Ty.bitWidth, Ty.isInteger,
        Val.normalize, hmod]
    have hcast2 : castVal STy.int STy.u64 (.int 0) = .ok (.int 0) := by
      simp [castVal, Val.cast, STy.target, Ty.interpret, Ty.isSigned, Ty.bitWidth, Ty.isInteger,
        Val.normalize, Val.signedValue]
    simp [evalExpr, hs, hz, STy.usualConversion, STy.usualArith, STy.promote, STy.rank,
      STy.isIntegral, STy.isSigned, hcast1, hcast2, Val.compare, SExpr.ty, cmpOpToVal]

/-- The fixed `json_parse` entry body shape: two `u64` zero initialisers, the
`json_lex` call bound to `r`, the `r % 16` status assignment, the conditional
`json_machine` call bound to `s`, the two tape header stores and the return of
`s`. -/
def jsonParseBody : SStmt :=
  SStmt.seq
    (SStmt.decl "r" STy.u64 (SExpr.num 0 STy.int))
    (SStmt.seq
      (SStmt.decl "s" STy.u64 (SExpr.num 0 STy.int))
      (SStmt.seq
        (SStmt.call "json_lex"
          [SExpr.var "data" (STy.ptr STy.u8), SExpr.var "n" STy.u64,
            SExpr.var "tape" (STy.ptr STy.u64), SExpr.var "cap" STy.u64]
          (some ("r", STy.u64)))
        (SStmt.seq
          (SStmt.assign (SLValue.var "s" STy.u64)
            (SExpr.arith SArithOp.mod (SExpr.var "r" STy.u64)
              (SExpr.num 16 STy.int) STy.u64))
          (SStmt.seq
            (SStmt.ite
              (SExpr.cmp SCmpOp.eq (SExpr.var "s" STy.u64) (SExpr.num 0 STy.int))
              (SStmt.call "json_machine"
                [SExpr.var "tape" (STy.ptr STy.u64),
                  SExpr.arith SArithOp.div (SExpr.var "r" STy.u64)
                    (SExpr.num 16 STy.int) STy.u64]
                (some ("s", STy.u64)))
              SStmt.skip)
            (SStmt.seq
              (SStmt.assign
                (SLValue.index (SExpr.var "tape" (STy.ptr STy.u64))
                  (SExpr.num 0 STy.int) STy.u64)
                (SExpr.var "s" STy.u64))
              (SStmt.seq
                (SStmt.assign
                  (SLValue.index (SExpr.var "tape" (STy.ptr STy.u64))
                    (SExpr.num 1 STy.int) STy.u64)
                  (SExpr.cond
                    (SExpr.cmp SCmpOp.eq (SExpr.var "s" STy.u64)
                      (SExpr.num 0 STy.int))
                    (SExpr.arith SArithOp.div (SExpr.var "r" STy.u64)
                      (SExpr.num 16 STy.int) STy.u64)
                    (SExpr.num 0 STy.int) STy.u64))
                (SStmt.ret (some (SExpr.var "s" STy.u64)))))))))

/-- The entry and summary-helper signature shape the entry composition uses:
`json_parse` has the four-argument ABI and the fixed `jsonParseBody`, and the
lexer and machine have the parameter and return types their call sites type. -/
def EntryCompositionShape (p : Program) : Prop :=
  (∃ f : SFunc, p.lookup "json_parse" = some f ∧
    f.params = lexParams ∧ f.ret = .u64 ∧ f.body = jsonParseBody) ∧
  (∃ f : SFunc, p.lookup "json_lex" = some f ∧
    f.params = lexParams ∧ f.ret = .u64) ∧
  (∃ f : SFunc, p.lookup "json_machine" = some f ∧
    f.params = machineParams ∧ f.ret = .u64)

/-- The entry's summary at the independent source semantics: the lexer's packed
word and its run, the machine's status word and its run on lexical success, and
the lexer's tape precondition. -/
def SourceSummarySteps (p : Program) (cap : Nat) (bs : Bytes)
    (args : List Val) (m : Mem) : Prop :=
  ∃ (db tb : Block) (do' to' : Offset) (n : Nat) (vLex : Val) (mLex : Mem),
    args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
    n = bs.length ∧
    vLex = .int (lexCode (refLexStatus bs cap) (refLexCount bs cap) : Int) ∧
    lexCode (refLexStatus bs cap) (refLexCount bs cap) / 16 = refLexCount bs cap ∧
    jsonTapePre mLex tb to' cap ∧
    (∃ fLex : SFunc, p.lookup "json_lex" = some fLex ∧
      jsonLexPost args m vLex mLex ∧
      ∀ k : SCont, BodyRun p fLex args m k vLex mLex) ∧
    (refLexStatus bs cap = .ok →
      ∃ fM : SFunc,
        p.lookup "json_machine" = some fM ∧
        jsonMachinePost [.ptr tb to', .int (refLexCount bs cap)] mLex
          (.int (Json.Abi.statusCode (machineStatus (refLex bs)) : Int)) mLex ∧
        ∀ k : SCont, BodyRun p fM
          [.ptr tb to', .int (refLexCount bs cap)] mLex k
          (.int (Json.Abi.statusCode (machineStatus (refLex bs)) : Int)) mLex)

/-- The lexer call's source precondition: `jsonLexPre` together with the
caller's tape prepared by `jsonTapePre`. `jsonLexPre` alone constrains only the
record words from index 2 on, so it admits a heap whose header words 0 and 1
are read-only; no source run can make them writable, because a store rewrites
cell contents and never `Alloc.writable`. The universal lexer conjunct below
therefore states this stronger precondition, and an admitted entry call
supplies it directly from `Json.sourceAdmittedCall`. -/
def jsonLexPreTape (args : List Val) (m : Mem) : Prop :=
  jsonLexPre args m ∧
    ∃ (db tb : Block) (do' to' : Offset) (n cap : Nat),
      args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
        jsonTapePre m tb to' cap

/-- The eight universal helper body runs, each from the model's own precondition
to its postcondition. The lexer call's precondition is `jsonLexPreTape`: the
plain `jsonLexPre` does not prepare the tape header words the postcondition
asks for. -/
def SourceHelperRuns (p : Program) : Prop :=
  (∀ (args : List Val) (m : Mem) (k : SCont), jsonLexPreTape args m →
    k.cellFree = true →
    ∃ (f : SFunc) (v : Val) (m' : Mem) (db tb : Block) (do' to' : Offset)
      (n cap : Nat),
      args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
      p.lookup "json_lex" = some f ∧ jsonLexPost args m v m' ∧
      jsonTapePre m' tb to' cap ∧ BodyRun p f args m k v m') ∧
  (∀ (args : List Val) (m : Mem) (k : SCont), jsonMachinePre args m →
    ∃ (f : SFunc) (v : Val) (m' : Mem),
      p.lookup "json_machine" = some f ∧ jsonMachinePost args m v m' ∧
        BodyRun p f args m k v m') ∧
  (∀ (args : List Val) (m : Mem) (k : SCont), scanTokenPre args m →
    ∃ (f : SFunc) (v : Val) (m' : Mem),
      p.lookup "scan_token" = some f ∧ scanTokenPost args m v m' ∧
        BodyRun p f args m k v m') ∧
  (∀ (bs : List UInt8) (args : List Val) (m : Mem) (k : SCont),
    scanPre bs args m →
    ∃ (f : SFunc) (v : Val) (m' : Mem),
      p.lookup "scan_string" = some f ∧ scanPost bs args m v m' ∧
        BodyRun p f args m k v m') ∧
  (∀ (args : List Val) (m : Mem) (k : SCont), literalPre args m →
    ∃ (f : SFunc) (v : Val) (m' : Mem),
      p.lookup "literal" = some f ∧ literalPost args m v m' ∧
        BodyRun p f args m k v m') ∧
  (∀ (bs : List UInt8) (args : List Val) (m : Mem) (k : SCont),
    rfcNumberPre bs args m →
    ∃ (f : SFunc) (v : Val) (m' : Mem),
      p.lookup "rfc_number" = some f ∧ rfcNumberPost bs args m v m' ∧
        BodyRun p f args m k v m') ∧
  (∀ (args : List Val) (m : Mem) (k : SCont), numberPre args m →
    ∃ (f : SFunc) (v : Val) (m' : Mem),
      p.lookup "scan_number" = some f ∧ numberPost args m v m' ∧
        BodyRun p f args m k v m') ∧
  (∀ (args : List Val) (m : Mem) (k : SCont), grammarStepPre args m →
    ∃ (f : SFunc) (v : Val) (m' : Mem),
      p.lookup "grammar_step" = some f ∧ grammarStepPost args m v m' ∧
        BodyRun p f args m k v m')

/-! ## Witness inputs and helper runs -/

/-- `"ab"` in quotes: the closing-quote branch of `scan_string`. -/
def scanStringBytes : Bytes := [0x22, 0x61, 0x62, 0x22]
/-- `scan_string`'s arguments on that input. -/
def scanStringArgs : List Val := [.ptr 1 0, .int 0, .int 4]
/-- The heap holding that input and a three-word tape. -/
def scanStringMem : Mem := fullWitnessMem scanStringBytes 3

/-- A digit followed by a comma: the `rfc_number` accepting branch. -/
def rfcBytes : Bytes := [0x31, 0x2C]
/-- `rfc_number`'s arguments on that input. -/
def rfcArgs : List Val := [.ptr 1 0, .int 0, .int 2]
/-- The heap holding that input and a three-word tape. -/
def rfcMem : Mem := fullWitnessMem rfcBytes 3

/-- A digit run ending at a non-digit. -/
def numberBytes : Bytes := [0x31, 0x32, 0x78]
/-- `scan_number`'s arguments on that input. -/
def numberArgs : List Val := [.ptr 1 0, .int 3, .int 0]
/-- The heap holding that input and a three-word tape. -/
def numberMem : Mem := fullWitnessMem numberBytes 3

/-- `literal`'s body run at the `null` branch. -/
theorem helper_run_literal (k : SCont) :
    ∃ f : SFunc, shippedProgram.lookup "literal" = some f ∧
      BodyRun shippedProgram f literalArgs callInit k (.int 6) callInit := by
  obtain ⟨fn, hfn⟩ : ∃ g, shippedProgram.lookup "literal" = some g := ⟨_, rfl⟩
  have hparams : fn.params = dataParams := by
    have h : (shippedProgram.lookup "literal").map (fun f => f.params) = some dataParams := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have hret : fn.ret = .u64 := by
    have h : (shippedProgram.lookup "literal").map (fun f => f.ret) = some .u64 := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have hbody : fn.body = bodyOf shippedProgram "literal" := by
    simp [bodyOf, hfn]
  obtain ⟨n, env', hrun, heval⟩ := literal_body_run k
  refine ⟨fn, hfn, n, .var "r" .u64, env', k, ?_, ?_, ?_, ?_⟩
  · rw [hparams, hret, hbody]
    exact hrun
  · exact fun h => h
  · exact heval
  · rw [hret]
    rfl

/-- `scan_token`'s body run at the `null` stop. -/
theorem helper_run_scan_token (k : SCont) :
    ∃ f : SFunc, shippedProgram.lookup "scan_token" = some f ∧
      BodyRun shippedProgram f scanArgs callInit k (.int 102) callInit := by
  obtain ⟨fn, hfn⟩ : ∃ g, shippedProgram.lookup "scan_token" = some g := ⟨_, rfl⟩
  have hparams : fn.params = dataParams := by
    have h : (shippedProgram.lookup "scan_token").map (fun f => f.params) = some dataParams := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have hret : fn.ret = .u64 := by
    have h : (shippedProgram.lookup "scan_token").map (fun f => f.ret) = some .u64 := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have hbody : fn.body = bodyOf shippedProgram "scan_token" := by
    simp [bodyOf, hfn]
  obtain ⟨n, env', hrun, heval⟩ := scan_token_body_run k
  refine ⟨fn, hfn, n, .var "r" .u64, env', k, ?_, ?_, ?_, ?_⟩
  · rw [hparams, hret, hbody]
    exact hrun
  · exact fun h => h
  · exact heval
  · rw [hret]
    rfl

/-- `json_lex`'s body run: the packed `null` record at tape word 2. -/
theorem helper_run_json_lex (k : SCont) :
    ∃ f : SFunc, shippedProgram.lookup "json_lex" = some f ∧
      BodyRun shippedProgram f callArgs callInit k (.int 16) lexMem := by
  obtain ⟨fn, hfn⟩ : ∃ g, shippedProgram.lookup "json_lex" = some g := ⟨_, rfl⟩
  have hparams : fn.params = lexParams := by
    have h : (shippedProgram.lookup "json_lex").map (fun f => f.params) = some lexParams := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have hret : fn.ret = .u64 := by
    have h : (shippedProgram.lookup "json_lex").map (fun f => f.ret) = some .u64 := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have hbody : fn.body = bodyOf shippedProgram "json_lex" := by
    simp [bodyOf, hfn]
  obtain ⟨n, env', hrun, heval⟩ := json_lex_body_run k
  refine ⟨fn, hfn, n, .arith .mul (.var "k" .u64) (.num 16 .int) .u64, env', k,
    ?_, ?_, ?_, ?_⟩
  · rw [hparams, hret, hbody]
    exact hrun
  · exact fun h => h
  · exact heval
  · rw [hret]
    rfl

/-- `grammar_step`'s body run at the machine's first step. -/
theorem helper_run_grammar_step (k : SCont) :
    ∃ f : SFunc, shippedProgram.lookup "grammar_step" = some f ∧
      BodyRun shippedProgram f grammarArgs lexMem k (.int 5) lexMem := by
  obtain ⟨fn, hfn⟩ : ∃ g, shippedProgram.lookup "grammar_step" = some g := ⟨_, rfl⟩
  have hparams : fn.params = grammarParams := by
    have h : (shippedProgram.lookup "grammar_step").map (fun f => f.params) = some grammarParams := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have hret : fn.ret = .u64 := by
    have h : (shippedProgram.lookup "grammar_step").map (fun f => f.ret) = some .u64 := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have hbody : fn.body = bodyOf shippedProgram "grammar_step" := by
    simp [bodyOf, hfn]
  obtain ⟨n, env', hrun, heval⟩ := grammar_step_body_run k
  refine ⟨fn, hfn, n, .var "r" .u64, env', k, ?_, ?_, ?_, ?_⟩
  · rw [hparams, hret, hbody]
    exact hrun
  · exact fun h => h
  · exact heval
  · rw [hret]
    rfl

/-- `json_machine`'s body run: the single `null` token is accepted. -/
theorem helper_run_json_machine (k : SCont) :
    ∃ f : SFunc, shippedProgram.lookup "json_machine" = some f ∧
      BodyRun shippedProgram f machineArgs lexMem k (.int 0) lexMem := by
  obtain ⟨fn, hfn⟩ : ∃ g, shippedProgram.lookup "json_machine" = some g := ⟨_, rfl⟩
  have hparams : fn.params = machineParams := by
    have h : (shippedProgram.lookup "json_machine").map (fun f => f.params) = some machineParams := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have hret : fn.ret = .u64 := by
    have h : (shippedProgram.lookup "json_machine").map (fun f => f.ret) = some .u64 := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have hbody : fn.body = bodyOf shippedProgram "json_machine" := by
    simp [bodyOf, hfn]
  obtain ⟨n, env', hrun, heval⟩ := json_machine_body_run k
  refine ⟨fn, hfn, n, .num 0 .int, env',
    .seq (.ret (some (.num 1 .int))) k, ?_, ?_, ?_, ?_⟩
  · rw [hparams, hret, hbody]
    exact hrun
  · exact fun h => SResumeRet.seq h
  · exact heval
  · rw [hret]
    rfl

/-- `scan_string`'s body run on `"ab"`. -/
theorem helper_run_scan_string (k : SCont) :
    ∃ f : SFunc, shippedProgram.lookup "scan_string" = some f ∧
      BodyRun shippedProgram f scanStringArgs scanStringMem k (.int 4) scanStringMem := by
  obtain ⟨fn, hfn⟩ : ∃ g, shippedProgram.lookup "scan_string" = some g := ⟨_, rfl⟩
  have hparams : fn.params = [("p", .ptr .u8), ("start", .u64), ("n", .u64)] := by
    have h : (shippedProgram.lookup "scan_string").map (fun f => f.params) =
        some [("p", .ptr .u8), ("start", .u64), ("n", .u64)] := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hret : fn.ret = .u64 := by
    have h : (shippedProgram.lookup "scan_string").map (fun f => f.ret) = some .u64 := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have hbody : fn.body = bodyOf shippedProgram "scan_string" := by
    simp [bodyOf, hfn]
  obtain ⟨n, env', hrun, heval⟩ :
      ∃ n env', SRunN
        ⟨bindParams fn.params scanStringArgs, scanStringMem, shippedProgram, fn.ret, fn.body, k⟩ n
        (.step ⟨env', scanStringMem, shippedProgram, fn.ret,
          .ret (some (.var "i" .u64)), .seq (.ret (some (.num 0 .int))) k⟩) ∧
        evalExpr env' scanStringMem (.var "i" .u64) = .ok (.int 4) := ⟨_, _, by
    rw [hparams, hret, hbody]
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
    · exact SStep.iteFalse rfl
    apply SRunN.step
    · exact SStep.iteFalse rfl
    apply SRunN.step
    · exact SStep.iteFalse rfl
    apply SRunN.step
    · exact SStep.iteTrue rfl
    apply SRunN.step
    · exact SStep.assignLocal (v := .int 2) (v' := .int 2) rfl rfl (SResume.loopTrue rfl)
    apply SRunN.step
    · exact SStep.iteFalse rfl
    apply SRunN.step
    · exact SStep.iteFalse rfl
    apply SRunN.step
    · exact SStep.iteFalse rfl
    apply SRunN.step
    · exact SStep.iteTrue rfl
    apply SRunN.step
    · exact SStep.assignLocal (v := .int 3) (v' := .int 3) rfl rfl (SResume.loopTrue rfl)
    apply SRunN.step
    · exact SStep.iteTrue rfl
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.assignLocal (v := .int 2) (v' := .int 2) rfl rfl SResume.seq
    apply SRunN.step
    · exact SStep.assignLocal (v := .int 4) (v' := .int 4) rfl rfl
        (SResume.loopFalse rfl SResume.seq)
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.iteTrue rfl
    exact SRunN.zero _, rfl⟩
  refine ⟨fn, hfn, n, .var "i" .u64, env', .seq (.ret (some (.num 0 .int))) k, hrun, ?_, heval, ?_⟩
  · exact fun h => SResumeRet.seq h
  · rw [hret]
    rfl

/-- `rfc_number`'s body run on `"1,"`, with the nested `scan_number` call. -/
theorem helper_run_rfc_number (k : SCont) :
    ∃ f : SFunc, shippedProgram.lookup "rfc_number" = some f ∧
      BodyRun shippedProgram f rfcArgs rfcMem k (.int 1) rfcMem := by
  obtain ⟨fn, hfn⟩ : ∃ g, shippedProgram.lookup "rfc_number" = some g := ⟨_, rfl⟩
  have hparams : fn.params = [("data", .ptr .u8), ("i", .u64), ("n", .u64)] := by
    have h : (shippedProgram.lookup "rfc_number").map (fun f => f.params) =
        some [("data", .ptr .u8), ("i", .u64), ("n", .u64)] := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hret : fn.ret = .u64 := by
    have h : (shippedProgram.lookup "rfc_number").map (fun f => f.ret) = some .u64 := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have hbody : fn.body = bodyOf shippedProgram "rfc_number" := by
    simp [bodyOf, hfn]
  obtain ⟨n, env', hrun, heval⟩ :
      ∃ n env', SRunN
        ⟨bindParams fn.params rfcArgs, rfcMem, shippedProgram, fn.ret, fn.body, k⟩ n
        (.step ⟨env', rfcMem, shippedProgram, fn.ret,
          .ret (some (.var "e" .u64)), k⟩) ∧
        evalExpr env' rfcMem (.var "e" .u64) = .ok (.int 1) := ⟨_, _, by
    rw [hparams, hret, hbody]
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
    · exact SStep.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq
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
    · refine SStep.call (vs := [.ptr 1 0, .int 2, .int 0]) rfl ?_
      rfl
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.loopEnter (SResume.loopTrue rfl)
    apply SRunN.step
    · exact SStep.assignLocal (v := .int 1) (v' := .int 1) rfl rfl
        (SResume.loopFalse rfl SResume.seq)
    apply SRunN.step
    · exact SStep.retSome rfl rfl (SResumeRet.frameSome rfl SResume.seq)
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
    · exact SStep.assignLocal (v := .int 1) (v' := .int 1) rfl rfl SResume.seq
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
    · exact SStep.iteFalse rfl
    apply SRunN.step
    · exact SStep.skipStep SResume.seq
    exact SRunN.zero _, rfl⟩
  refine ⟨fn, hfn, n, .var "e" .u64, env', k, hrun, ?_, heval, ?_⟩
  · exact fun h => h
  · rw [hret]
    rfl

/-- `scan_number`'s body run on `"12x"`. -/
theorem helper_run_scan_number (k : SCont) :
    ∃ f : SFunc, shippedProgram.lookup "scan_number" = some f ∧
      BodyRun shippedProgram f numberArgs numberMem k (.int 2) numberMem := by
  obtain ⟨fn, hfn⟩ : ∃ g, shippedProgram.lookup "scan_number" = some g := ⟨_, rfl⟩
  have hparams : fn.params = [("data", .ptr .u8), ("n", .u64), ("i", .u64)] := by
    have h : (shippedProgram.lookup "scan_number").map (fun f => f.params) =
        some [("data", .ptr .u8), ("n", .u64), ("i", .u64)] := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hret : fn.ret = .u64 := by
    have h : (shippedProgram.lookup "scan_number").map (fun f => f.ret) = some .u64 := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have hbody : fn.body = bodyOf shippedProgram "scan_number" := by
    simp [bodyOf, hfn]
  obtain ⟨n, env', hrun, heval⟩ :
      ∃ n env', SRunN
        ⟨bindParams fn.params numberArgs, numberMem, shippedProgram, fn.ret, fn.body, k⟩ n
        (.step ⟨env', numberMem, shippedProgram, fn.ret,
          .ret (some (.var "i" .u64)), k⟩) ∧
        evalExpr env' numberMem (.var "i" .u64) = .ok (.int 2) := ⟨_, _, by
    rw [hparams, hret, hbody]
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.loopEnter (SResume.loopTrue rfl)
    apply SRunN.step
    · exact SStep.assignLocal (v := .int 1) (v' := .int 1) rfl rfl (SResume.loopTrue rfl)
    apply SRunN.step
    · exact SStep.assignLocal (v := .int 2) (v' := .int 2) rfl rfl
        (SResume.loopFalse rfl SResume.seq)
    exact SRunN.zero _, rfl⟩
  refine ⟨fn, hfn, n, .var "i" .u64, env', k, hrun, ?_, heval, ?_⟩
  · exact fun h => h
  · rw [hret]
    rfl

/-- The `scan_token → scan_string` site: the caller resumes with `r = 4`. -/
theorem site_scan_string (env : Env) (rest : SStmt) (k : SCont)
    (hargs : evalArgs env scanStringMem
      [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64]
      ([.ptr .u8, .u64, .u64]) = .ok scanStringArgs) :
    ∃ n' : Nat,
      SRunN ⟨env, scanStringMem, shippedProgram, .u64,
        .call "scan_string"
          [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64]
          (some ("r", .u64)), .seq rest k⟩ n'
        (.step ⟨Env.update env "r" (.int 4), scanStringMem,
          shippedProgram, .u64, rest, k⟩) := by
  obtain ⟨fn, hfn, n, e, env', kw, hrun, hpass, he, hcast⟩ :=
    helper_run_scan_string (.frame env (some ("r", .u64)) .u64 (.seq rest k))
  have hret : fn.ret = .u64 := by
    have h : (shippedProgram.lookup "scan_string").map (fun f => f.ret) = some .u64 := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have htypes : fn.params.map (·.2) = [.ptr .u8, .u64, .u64] := by
    have h : (shippedProgram.lookup "scan_string").map (fun f => f.params.map (·.2)) =
        some [.ptr .u8, .u64, .u64] := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hargs' : evalArgs env scanStringMem [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64]
      (fn.params.map (·.2)) = .ok scanStringArgs := by
    simpa [htypes] using hargs
  obtain ⟨n', hrun'⟩ := sStep_call_body_run_some (p := shippedProgram) (fname := "scan_string")
    (argsText := [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64]) (env := env) (m := scanStringMem)
    (retTy := .u64) (x := "r") (t := .u64) (rest := rest) (k := k)
    (vs := scanStringArgs) (v := .int 4) (vRet := .int 4) (v' := .int 4)
    (m' := scanStringMem) hfn hargs' hrun hpass he hcast (by rw [hret]; rfl)
  exact ⟨n', hrun'⟩

/-- The `scan_token → rfc_number` site: the caller resumes with `r = 1`. -/
theorem site_rfc_number (env : Env) (rest : SStmt) (k : SCont)
    (hargs : evalArgs env rfcMem
      [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64]
      ([.ptr .u8, .u64, .u64]) = .ok rfcArgs) :
    ∃ n' : Nat,
      SRunN ⟨env, rfcMem, shippedProgram, .u64,
        .call "rfc_number"
          [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64]
          (some ("r", .u64)), .seq rest k⟩ n'
        (.step ⟨Env.update env "r" (.int 1), rfcMem,
          shippedProgram, .u64, rest, k⟩) := by
  obtain ⟨fn, hfn, n, e, env', kw, hrun, hpass, he, hcast⟩ :=
    helper_run_rfc_number (.frame env (some ("r", .u64)) .u64 (.seq rest k))
  have hret : fn.ret = .u64 := by
    have h : (shippedProgram.lookup "rfc_number").map (fun f => f.ret) = some .u64 := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have htypes : fn.params.map (·.2) = [.ptr .u8, .u64, .u64] := by
    have h : (shippedProgram.lookup "rfc_number").map (fun f => f.params.map (·.2)) =
        some [.ptr .u8, .u64, .u64] := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hargs' : evalArgs env rfcMem [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64]
      (fn.params.map (·.2)) = .ok rfcArgs := by
    simpa [htypes] using hargs
  obtain ⟨n', hrun'⟩ := sStep_call_body_run_some (p := shippedProgram) (fname := "rfc_number")
    (argsText := [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64]) (env := env) (m := rfcMem)
    (retTy := .u64) (x := "r") (t := .u64) (rest := rest) (k := k)
    (vs := rfcArgs) (v := .int 1) (vRet := .int 1) (v' := .int 1)
    (m' := rfcMem) hfn hargs' hrun hpass he hcast (by rw [hret]; rfl)
  exact ⟨n', hrun'⟩

/-- The `rfc_number → scan_number` site: the caller resumes with `d = 2`. -/
theorem site_scan_number (env : Env) (rest : SStmt) (k : SCont)
    (hargs : evalArgs env numberMem
      [.var "data" (.ptr .u8), .var "n" .u64, .var "i" .u64]
      ([.ptr .u8, .u64, .u64]) = .ok numberArgs) :
    ∃ n' : Nat,
      SRunN ⟨env, numberMem, shippedProgram, .u64,
        .call "scan_number"
          [.var "data" (.ptr .u8), .var "n" .u64, .var "i" .u64]
          (some ("d", .u64)), .seq rest k⟩ n'
        (.step ⟨Env.update env "d" (.int 2), numberMem,
          shippedProgram, .u64, rest, k⟩) := by
  obtain ⟨fn, hfn, n, e, env', kw, hrun, hpass, he, hcast⟩ :=
    helper_run_scan_number (.frame env (some ("d", .u64)) .u64 (.seq rest k))
  have hret : fn.ret = .u64 := by
    have h : (shippedProgram.lookup "scan_number").map (fun f => f.ret) = some .u64 := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have htypes : fn.params.map (·.2) = [.ptr .u8, .u64, .u64] := by
    have h : (shippedProgram.lookup "scan_number").map (fun f => f.params.map (·.2)) =
        some [.ptr .u8, .u64, .u64] := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hargs' : evalArgs env numberMem [.var "data" (.ptr .u8), .var "n" .u64, .var "i" .u64]
      (fn.params.map (·.2)) = .ok numberArgs := by
    simpa [htypes] using hargs
  obtain ⟨n', hrun'⟩ := sStep_call_body_run_some (p := shippedProgram) (fname := "scan_number")
    (argsText := [.var "data" (.ptr .u8), .var "n" .u64, .var "i" .u64]) (env := env) (m := numberMem)
    (retTy := .u64) (x := "d") (t := .u64) (rest := rest) (k := k)
    (vs := numberArgs) (v := .int 2) (vRet := .int 2) (v' := .int 2)
    (m' := numberMem) hfn hargs' hrun hpass he hcast (by rw [hret]; rfl)
  exact ⟨n', hrun'⟩

/-! ## The entry composition -/

/-- The shipped program has the fixed entry and helper signature shape. -/
theorem entryCompositionShape_shipped : EntryCompositionShape shippedProgram := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨f, hf⟩ : ∃ g, shippedProgram.lookup "json_parse" = some g := ⟨_, rfl⟩
    refine ⟨f, hf, ?_, ?_, ?_⟩
    · have h : (shippedProgram.lookup "json_parse").map (fun f => f.params) =
          some lexParams := by decide
      rw [hf] at h
      exact Option.some.inj h
    · have h : (shippedProgram.lookup "json_parse").map (fun f => f.ret) =
          some .u64 := by decide
      rw [hf] at h
      exact Option.some.inj h
    · have h : (shippedProgram.lookup "json_parse").map (fun f => f.body) =
          some jsonParseBody := by decide
      rw [hf] at h
      exact Option.some.inj h
  · obtain ⟨f, hf⟩ : ∃ g, shippedProgram.lookup "json_lex" = some g := ⟨_, rfl⟩
    refine ⟨f, hf, ?_, ?_⟩
    · have h : (shippedProgram.lookup "json_lex").map (fun f => f.params) =
          some lexParams := by decide
      rw [hf] at h
      exact Option.some.inj h
    · have h : (shippedProgram.lookup "json_lex").map (fun f => f.ret) =
          some .u64 := by decide
      rw [hf] at h
      exact Option.some.inj h
  · obtain ⟨f, hf⟩ : ∃ g, shippedProgram.lookup "json_machine" = some g := ⟨_, rfl⟩
    refine ⟨f, hf, ?_, ?_⟩
    · have h : (shippedProgram.lookup "json_machine").map (fun f => f.params) =
          some machineParams := by decide
      rw [hf] at h
      exact Option.some.inj h
    · have h : (shippedProgram.lookup "json_machine").map (fun f => f.ret) =
          some .u64 := by decide
      rw [hf] at h
      exact Option.some.inj h

/-- The summary relation is inhabited at the `null` input, capacity three. -/
theorem sourceSummarySteps_witness :
    SourceSummarySteps shippedProgram 3 wsNull callArgs callInit := by
  have hst : refLexStatus wsNull 3 = .ok := wsNull_reference.1
  have hlex : refLex wsNull = [(⟨.null, 2, 6⟩ : Json.Token)] := wsNull_reference.2.1
  have hcnt : refLexCount wsNull 3 = 1 := by
    unfold refLexCount
    rw [hlex]
    decide
  have htap : jsonTapePre lexMem 2 0 3 := by
    unfold jsonTapePre
    decide
  have hrec : tapeRecords lexMem 2 (0 + 16) [(⟨.null, 2, 6⟩ : Json.Token)] := by
    intro k tk hk
    cases k with
    | zero => cases hk; rfl
    | succ k => exact absurd hk (by simp [List.get?])
  have hblk : callInit.blocks 2 = some ⟨8 * 3, fun _ => MemVal.byte 0, fun _ => true⟩ := by
    simp [callInit, fullWitnessMem]
  have hfr0 : jsonFrame callInit callInit 2 16 8 := ⟨fun b _ => rfl, fun j _ => rfl⟩
  have hstq : callInit.store .u64 2 16 (.int 103079215142) =
      .ok (storedU64 callInit ⟨8 * 3, fun _ => MemVal.byte 0, fun _ => true⟩ 2 16
        103079215142) :=
    storeU64_eq_stored hblk (by decide) (by decide) (by decide)
  have hlexMem : lexMem = storedU64 callInit
      ⟨8 * 3, fun _ => MemVal.byte 0, fun _ => true⟩ 2 16 103079215142 := by
    simp [lexMem, storeU64, hstq]
  have hfr : jsonFrame callInit lexMem 2 (0 + 16) (8 * refLexCount wsNull 3) := by
    rw [hcnt, hlexMem]
    exact jsonFrame_store (m := callInit) (m' := callInit)
      (blk := ⟨8 * 3, fun _ => MemVal.byte 0, fun _ => true⟩) hfr0 hblk
      (by decide : 16 ≤ 16 ∧ 16 + 8 ≤ 16 + 8)
  have hpostLex : jsonLexPost callArgs callInit (.int 16) lexMem := by
    refine ⟨1, 2, 0, 0, 6, 3, wsNull, rfl, rfl, ?_, ?_, ?_, hfr⟩
    · exact Json.fullWitnessMem_bytes wsNull 3
    · rw [hst, hcnt]
      rfl
    · rw [hlex, hcnt]
      simpa using hrec
  have hlexf : ∃ f : SFunc, shippedProgram.lookup "json_lex" = some f ∧
      jsonLexPost callArgs callInit (.int 16) lexMem ∧
      ∀ k : SCont, BodyRun shippedProgram f callArgs callInit k (.int 16) lexMem := by
    obtain ⟨f, hf, hr⟩ := helper_run_json_lex SCont.stop
    refine ⟨f, hf, hpostLex, ?_⟩
    intro k
    obtain ⟨g, hg, hg2⟩ := helper_run_json_lex k
    rw [hf] at hg
    rw [← Option.some.inj hg] at hg2
    exact hg2
  have hms : machineStatus (refLex wsNull) = .ok := by
    rw [hlex]
    decide
  have hpostMach : jsonMachinePost [.ptr 2 0, .int (refLexCount wsNull 3)] lexMem
      (.int (Json.Abi.statusCode (machineStatus (refLex wsNull)) : Int)) lexMem := by
    rw [hcnt]
    refine ⟨2, 0, 1, [(⟨.null, 2, 6⟩ : Json.Token)], rfl, rfl, ?_, rfl, ?_⟩
    · exact hrec
    · rw [hms]
      rfl
  have hmachf : refLexStatus wsNull 3 = .ok →
      ∃ f : SFunc, shippedProgram.lookup "json_machine" = some f ∧
        jsonMachinePost [.ptr 2 0, .int (refLexCount wsNull 3)] lexMem
          (.int (Json.Abi.statusCode (machineStatus (refLex wsNull)) : Int)) lexMem ∧
        ∀ k : SCont, BodyRun shippedProgram f
          [.ptr 2 0, .int (refLexCount wsNull 3)] lexMem k
          (.int (Json.Abi.statusCode (machineStatus (refLex wsNull)) : Int)) lexMem := by
    intro _
    obtain ⟨f, hf, hr⟩ := helper_run_json_machine SCont.stop
    have hv : (Json.Abi.statusCode (machineStatus (refLex wsNull)) : Int) = 0 := by
      rw [hms]
      rfl
    refine ⟨f, hf, ?_, ?_⟩
    · rw [hv]
      exact hpostMach
    · intro k
      obtain ⟨g, hg, hg2⟩ := helper_run_json_machine k
      rw [hf] at hg
      rw [← Option.some.inj hg] at hg2
      simpa [hv, hcnt, machineArgs] using hg2
  exact ⟨1, 2, 0, 0, 6, .int 16, lexMem, rfl, rfl, by rw [hst, hcnt]; rfl,
    Json.lexCode_div16 _ _, htap, hlexf, hmachf⟩

/-- The eight helper runs yield the summary. -/
theorem sourceSummarySteps_holds (p : Program) (cap : Nat) (bs : Bytes)
    (args : List Val) (m : Mem) (hhelp : SourceHelperRuns p)
    (hcall : sourceAdmittedCall cap bs args m) :
    SourceSummarySteps p cap bs args m := by
  obtain ⟨db, tb, do', to', n, hargs, hn, h2, hcap64, htape, hrecpre, hinp, hdis,
    hbytes⟩ := hcall
  obtain ⟨h30, -, -⟩ := hinp
  have hdis' : db ≠ tb ∨ to' + 8 * cap ≤ do' ∨ do' + n ≤ to' + 16 := by
    rcases hdis with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Nat.le_trans h (Nat.le_add_right to' 16)))
  have hlexPre : jsonLexPre args m :=
    ⟨db, tb, do', to', n, cap, bs, hargs, hn, h30, hcap64, htape.1, hbytes, hrecpre,
      hdis'⟩
  have hlexPreTape : jsonLexPreTape args m :=
    ⟨hlexPre, db, tb, do', to', n, cap, hargs, htape⟩
  obtain ⟨fLex, vLex, mLex, dbL, tbL, doL, toL, nL, capL, hargsL, hlookup, hpost,
    htapeL, hbody⟩ := hhelp.1 args m .stop hlexPreTape (by decide)
  obtain ⟨db', tb', do'', to'', n', cap', bs', hargsP, hnP, hbytesP, hvP, hrecP,
    hframeP⟩ : jsonLexPost args m vLex mLex := hpost
  have hL : (([.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] : List Val) =
      [.ptr dbL doL, .int (nL : Int), .ptr tbL toL, .int (capL : Int)]) := by
    rw [← hargs, hargsL]
  have hP : (([.ptr dbL doL, .int (nL : Int), .ptr tbL toL, .int (capL : Int)] : List Val) =
      [.ptr db' do'', .int (n' : Int), .ptr tb' to'', .int (cap' : Int)]) := by
    rw [← hargsL, hargsP]
  simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, and_true] at hL hP
  obtain ⟨⟨e1, e2⟩, e3, ⟨e4, e5⟩, e6⟩ := hL
  obtain ⟨⟨e7, e8⟩, e9, ⟨e10, e11⟩, e12⟩ := hP
  have e3' : n = nL := by omega
  have e6' : cap = capL := by omega
  have e9' : nL = n' := by omega
  have e12' : capL = cap' := by omega
  subst e1; subst e2; subst e3'; subst e4; subst e5; subst e6'
  subst e7; subst e8; subst e9'; subst e10; subst e11; subst e12'
  have hbsEq : bs' = bs := bytes_unique hnP.symm hn.symm hbytesP hbytes
  rw [hbsEq] at hnP hbytesP hvP hrecP hframeP
  have hvP' : vLex = .int (lexCode (refLexStatus bs cap) (refLexCount bs cap) : Int) := hvP
  have hbodyAll : ∀ k : SCont, BodyRun p fLex args m k vLex mLex := by
    intro k
    obtain ⟨n0, e0, env0, kw0, hrun0, hpass0, he0, hcast0⟩ := hbody
    refine ⟨n0, e0, env0, plugK k kw0, ?_, plugK_retpass kw0 hpass0 k, he0, hcast0⟩
    have h1 := SRunN_plug_step k n0
      ⟨bindParams fLex.params args, m, p, fLex.ret, fLex.body, .stop⟩
      (.step ⟨env0, mLex, p, fLex.ret, .ret (some e0), kw0⟩)
      hrun0 env0 mLex p fLex.ret e0 kw0 rfl
    simpa [plugK_stop] using h1
  have hpost' : jsonLexPost args m vLex mLex :=
    ⟨db, tb, do', to', n, cap, bs, hargs, hn, hbytes, hvP', hrecP, hframeP⟩
  refine ⟨db, tb, do', to', n, vLex, mLex, hargs, hn, hvP', lexCode_div16 _ _, htapeL,
    ⟨fLex, hlookup, hpost', hbodyAll⟩, ?_⟩
  intro hst
  have hcnt : refLexCount bs cap = (refLex bs).length := refLexCount_eq_length hst
  have hle : (refLex bs).length ≤ bs.length := refLex_length_le bs
  have hc : refLexCount bs cap + 2 < 2 ^ 64 := by
    have hfr := frame_length_le_cap bs h2
    omega
  have hrecM : tapeRecords mLex tb (to' + 16) ((refLex bs).take (refLexCount bs cap)) :=
    hrecP
  have hmachPre : jsonMachinePre [.ptr tb to', .int (refLexCount bs cap)] mLex := by
    refine ⟨tb, to', refLexCount bs cap, (refLex bs).take (refLexCount bs cap), rfl,
      ?_, hc, htape.1, hrecM⟩
    rw [List.length_take, hcnt, Nat.min_self]
  obtain ⟨fM, vM, mM, hlookupM, hpostM, hbodyM⟩ :=
    hhelp.2.1 [.ptr tb to', .int (refLexCount bs cap)] mLex .stop hmachPre
  obtain ⟨tbM, toM, cntM, toksM, hargsM, hcntM, hrecM', hmemM, hvM⟩ := hpostM
  have hQM : (([.ptr tb to', .int (refLexCount bs cap)] : List Val) =
      [.ptr tbM toM, .int (cntM : Int)]) := hargsM
  simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, and_true] at hQM
  obtain ⟨⟨f1, f2⟩, f3⟩ := hQM
  have f3' : refLexCount bs cap = cntM := by omega
  subst f1; subst f2; subst f3'
  have hlenEq : toksM.length =
      ((refLex bs).take (refLexCount bs cap)).length := by
    rw [List.length_take, hcnt, Nat.min_self]
    omega
  have hkinds := tapeKinds_eq_of_tapeRecords hrecM' hrecM hlenEq
  have hmsEq : machineStatus toksM =
      machineStatus ((refLex bs).take (refLexCount bs cap)) :=
    machineStatus_eq_of_tapeKinds hkinds hlenEq
  have htake : (refLex bs).take (refLexCount bs cap) = refLex bs := by
    rw [hcnt]; exact List.take_length
  have hvM' : vM = .int (Json.Abi.statusCode (machineStatus (refLex bs)) : Int) := by
    rw [hvM, hmsEq, htake]
  have hpostM' : jsonMachinePost [.ptr tb to', .int (refLexCount bs cap)] mLex
      (.int (Json.Abi.statusCode (machineStatus (refLex bs)) : Int)) mLex :=
    ⟨tb, to', refLexCount bs cap, toksM, rfl, hcntM, hrecM', rfl, by rw [hmsEq, htake]⟩
  refine ⟨fM, hlookupM, hpostM', ?_⟩
  intro k
  obtain ⟨nM, eM, envM, kwM, hrunM, hpassM, heM, hcastM⟩ := hbodyM
  rw [hmemM] at hrunM
  have hrunM' := SRunN_plug_step k nM
    ⟨bindParams fM.params [.ptr tb to', .int (refLexCount bs cap)], mLex, p,
      fM.ret, fM.body, .stop⟩
    (.step ⟨envM, mLex, p, fM.ret, .ret (some eM), kwM⟩)
    hrunM envM mLex p fM.ret eM kwM rfl
  rw [hmemM] at heM
  rw [hvM'] at heM
  rw [hvM'] at hcastM
  refine ⟨nM, eM, envM, plugK k kwM, ?_, plugK_retpass kwM hpassM k, heM, hcastM⟩
  simpa [plugK_stop] using hrunM'

/-- The summary, consumed at the entry, yields a returning run with the policy's
status, maximal-run uniqueness, fault freedom, non-divergence and the related
memory. -/
theorem sourceSummarySteps_CReturns (p : Program) (cap : Nat) (bs : Bytes)
    (args : List Val) (m : Mem) (hentry : EntryCompositionShape p)
    (hcall : sourceAdmittedCall cap bs args m)
    (hsum : SourceSummarySteps p cap bs args m) :
    ∃ r : SourceResult,
      CReturns p "json_parse" args m r ∧
      r.v = .int (Json.Abi.statusCode (Sealean.Examples.refStatus bs cap) : Int) ∧
      AllMaximalSourceRunsReturn p "json_parse" args m r ∧
      (∃ (db tb : Block) (do' to' : Offset) (n : Nat),
        args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
        n = bs.length ∧
        jsonFrame m r.mem tb to' (16 + 8 * refLexCount bs cap) ∧
        (∀ i, i < n → r.mem.cell? db (do' + i) = m.cell? db (do' + i)) ∧
        (∀ (b : Block) (o : Offset), b ≠ tb → r.mem.cell? b o = m.cell? b o) ∧
        r.mem.load .u64 tb to' =
          .ok (.int (Json.Abi.statusCode (Sealean.Examples.refStatus bs cap) : Int)) ∧
        r.mem.load .u64 tb (to' + 8) =
          .ok (.int (Json.publicCount bs cap : Int)) ∧
        tapeRecords r.mem tb (to' + 16)
          ((refLex bs).take (refLexCount bs cap))) := by
  obtain ⟨db, tb, do', to', n, vLex, mLex, hargs, hn, hvLex, hdiv, htapeLex,
    ⟨fLex, hlookupLex, hlexPost, hbodyLex⟩, hmach⟩ := hsum
  obtain ⟨db2, tb2, do2, to2, n2, hargs2, hn2, h2, hcap64, htape, hrecpre, hinp, hdis,
    hbytes⟩ := hcall
  obtain ⟨h30, -, -⟩ := hinp
  -- unify the two argument decompositions
  have hA : (([.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] : List Val) =
      [.ptr db2 do2, .int (n2 : Int), .ptr tb2 to2, .int (cap : Int)]) := by
    rw [← hargs, hargs2]
  have eA0 : db = db2 ∧ do' = do2 := by
    have := congrArg (fun l : List Val => l[0]?) hA
    simpa using this
  have eA1 : n = n2 := by
    have := congrArg (fun l : List Val => l[1]?) hA
    have h : (n : Int) = (n2 : Int) := by simpa using this
    omega
  have eA2 : tb = tb2 ∧ to' = to2 := by
    have := congrArg (fun l : List Val => l[2]?) hA
    simpa using this
  obtain ⟨rfl, rfl⟩ := eA0
  obtain ⟨rfl, rfl⟩ := eA2
  subst eA1
  -- the lexer's post components
  obtain ⟨lb, ltb, ldo, lto, ln, lcap, lbs, largs, lhn, lhbytes, lhv, lhrec, lhframe⟩ := hlexPost
  have hB : (([.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] : List Val) =
      [.ptr lb ldo, .int (ln : Int), .ptr ltb lto, .int (lcap : Int)]) := by
    rw [← hargs, largs]
  have eB0 : db = lb ∧ do' = ldo := by
    have := congrArg (fun l : List Val => l[0]?) hB
    simpa using this
  have eB1 : n = ln := by
    have := congrArg (fun l : List Val => l[1]?) hB
    have h : (n : Int) = (ln : Int) := by simpa using this
    omega
  have eB2 : tb = ltb ∧ to' = lto := by
    have := congrArg (fun l : List Val => l[2]?) hB
    simpa using this
  have eB3 : cap = lcap := by
    have := congrArg (fun l : List Val => l[3]?) hB
    have h : (cap : Int) = (lcap : Int) := by simpa using this
    omega
  obtain ⟨rfl, rfl⟩ := eB0
  obtain ⟨rfl, rfl⟩ := eB2
  subst eB1
  subst eB3
  have hbsEq : lbs = bs := bytes_unique lhn.symm hn.symm lhbytes hbytes
  rw [hbsEq] at lhn lhbytes lhv lhrec lhframe
  -- the entry's definition
  obtain ⟨jf, hjf, hparams, hret, hbodyJ⟩ := hentry.1
  have hparamsLex : fLex.params = lexParams := by
    obtain ⟨g, hg, hgp, _⟩ := hentry.2.1
    have hEq : g = fLex := Option.some.inj (hg.symm.trans hlookupLex)
    rw [← hEq]
    exact hgp
  have hretLex : fLex.ret = .u64 := by
    obtain ⟨g, hg, _, hgr⟩ := hentry.2.1
    have hEq : g = fLex := Option.some.inj (hg.symm.trans hlookupLex)
    rw [← hEq]
    exact hgr
  have hbasics : initState jf p args m =
      ⟨bindParams lexParams [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)],
        m, p, .u64, jsonParseBody, .stop⟩ := by
    simp [initState, hparams, hret, hbodyJ, hargs]
  -- the abbreviations of the entry's remaining statements
  let restB : SStmt :=
    SStmt.seq
      (SStmt.assign (SLValue.index (SExpr.var "tape" STy.u64.ptr) (SExpr.num 0 STy.int) STy.u64)
        (SExpr.var "s" STy.u64))
      (SStmt.seq
        (SStmt.assign (SLValue.index (SExpr.var "tape" STy.u64.ptr) (SExpr.num 1 STy.int) STy.u64)
          (SExpr.cond (SExpr.cmp SCmpOp.eq (SExpr.var "s" STy.u64) (SExpr.num 0 STy.int))
            (SExpr.arith SArithOp.div (SExpr.var "r" STy.u64) (SExpr.num 16 STy.int) STy.u64)
            (SExpr.num 0 STy.int) STy.u64))
        (SStmt.ret (some (SExpr.var "s" STy.u64))))
  let iteS : SStmt :=
    SStmt.ite (SExpr.cmp SCmpOp.eq (SExpr.var "s" STy.u64) (SExpr.num 0 STy.int))
      (SStmt.call "json_machine"
        [SExpr.var "tape" STy.u64.ptr,
          SExpr.arith SArithOp.div (SExpr.var "r" STy.u64) (SExpr.num 16 STy.int) STy.u64]
        (some ("s", STy.u64)))
      SStmt.skip
  let restA : SStmt :=
    SStmt.seq
      (SStmt.assign (SLValue.var "s" STy.u64)
        (SExpr.arith SArithOp.mod (SExpr.var "r" STy.u64) (SExpr.num 16 STy.int) STy.u64))
      (SStmt.seq iteS restB)
  -- the argument environment
  let envDecl : Env := Env.update (Env.update (bindParams lexParams
    [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)]) "r" (.int 0)) "s" (.int 0)
  have hEdata : (bindParams lexParams [.ptr db do', .int (n : Int), .ptr tb to',
      .int (cap : Int)]) "data" = some (.ptr db do') := by
    simp [bindParams, lexParams]
  have hEn : (bindParams lexParams [.ptr db do', .int (n : Int), .ptr tb to',
      .int (cap : Int)]) "n" = some (.int (n : Int)) := by
    simp [bindParams, lexParams]
  have hEtape0 : (bindParams lexParams [.ptr db do', .int (n : Int), .ptr tb to',
      .int (cap : Int)]) "tape" = some (.ptr tb to') := by
    simp [bindParams, lexParams]
  have hEcap : (bindParams lexParams [.ptr db do', .int (n : Int), .ptr tb to',
      .int (cap : Int)]) "cap" = some (.int (cap : Int)) := by
    simp [bindParams, lexParams]
  -- bounds
  have hcntLe : refLexCount bs cap ≤ bs.length :=
    Nat.le_trans (refLexCount_le_length bs cap) (refLex_length_le bs)
  have hlex64 : lexCode (refLexStatus bs cap) (refLexCount bs cap) < 2 ^ 64 := by
    have h1 : refLexCount bs cap ≤ lexCode (refLexStatus bs cap) (refLexCount bs cap) := by
      unfold lexCode; omega
    have h2 : refLexCount bs cap ≤ bs.length := hcntLe
    omega
  have hcastPtr : ∀ (t : STy) (b : Block) (o : Offset),
      castVal (.ptr t) (.ptr t) (.ptr b o) = .ok (.ptr b o) := by
    intro t b o
    simp [castVal, Val.cast, STy.target, Ty.isPointer]
  have hcastU64I : ∀ (x : Int), 0 ≤ x → x < 2 ^ 64 →
      castVal .u64 .u64 (.int x) = .ok (.int x) := by
    intro x hx0 hx64
    have hmod : x % 18446744073709551616 = x := Int.emod_eq_of_lt hx0 hx64
    simp [castVal, Val.cast, STy.target, Ty.interpret, Ty.isSigned, Ty.bitWidth, Ty.isInteger,
      Val.normalize, hmod]
  have hcastU64 : ∀ (x : Nat), x < 2 ^ 64 → castVal .u64 .u64 (.int (x : Int)) = .ok (.int (x : Int)) := by
    intro x hx
    exact hcastU64I (x : Int) (Int.natCast_nonneg _) (by exact_mod_cast hx)
  have hcastU64n : castVal .u64 .u64 (.int (n : Int)) = .ok (.int (n : Int)) :=
    hcastU64 n (by omega)
  have hcastU64cap : castVal .u64 .u64 (.int (cap : Int)) = .ok (.int (cap : Int)) :=
    hcastU64 cap hcap64
  -- the lexer call's argument list
  have hargsLexEval : evalArgs envDecl m
      [SExpr.var "data" (STy.ptr STy.u8), SExpr.var "n" STy.u64,
        SExpr.var "tape" (STy.ptr STy.u64), SExpr.var "cap" STy.u64]
      (fLex.params.map (·.2)) = .ok [.ptr db do', .int (n : Int), .ptr tb to',
        .int (cap : Int)] := by
    rw [hparamsLex]
    simp [envDecl, evalArgs, evalExpr, lexParams, bindParams, Env.update, SExpr.ty,
      hcastPtr, hcastU64n, hcastU64cap]
  rw [hargs] at hbodyLex
  -- the lexer call
  obtain ⟨nLex, eLex, envLex, kwLex, hrunLex, hpassLex, heLex, hcastLex⟩ :=
    hbodyLex (SCont.frame envDecl (some ("r", STy.u64)) STy.u64 (SCont.seq restA SCont.stop))
  have hcastLex' : castVal fLex.ret STy.u64 vLex =
      .ok (.int (lexCode (refLexStatus bs cap) (refLexCount bs cap) : Int)) := by
    rw [hretLex, hvLex]
    exact hcastU64 _ hlex64
  obtain ⟨nLex', hLexRun'⟩ := sStep_call_body_run_some
    (p := p) (fname := "json_lex") (f := fLex)
    (argsText := [SExpr.var "data" (STy.ptr STy.u8), SExpr.var "n" STy.u64,
      SExpr.var "tape" (STy.ptr STy.u64), SExpr.var "cap" STy.u64])
    (env := envDecl)
    (m := m) (retTy := STy.u64) (x := "r") (t := STy.u64)
    (rest := restA) (k := SCont.stop)
    (vs := [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)])
    (v := vLex) (vRet := vLex)
    (v' := .int (lexCode (refLexStatus bs cap) (refLexCount bs cap) : Int))
    (m' := mLex) hlookupLex hargsLexEval hrunLex hpassLex heLex hcastLex hcastLex'
  -- the `s = r % 16` assignment
  have hrEnv : (Env.update envDecl "r"
      (.int (lexCode (refLexStatus bs cap) (refLexCount bs cap) : Int))) "r" =
      some (.int (lexCode (refLexStatus bs cap) (refLexCount bs cap) : Int)) := by
    simp [Env.update]
  have hmodEval : evalExpr (Env.update envDecl "r"
      (.int (lexCode (refLexStatus bs cap) (refLexCount bs cap) : Int))) mLex
      (SExpr.arith SArithOp.mod (SExpr.var "r" STy.u64) (SExpr.num 16 STy.int) STy.u64) =
      .ok (.int (Json.Abi.statusCode (refLexStatus bs cap) : Int)) :=
    evalExpr_lexCode_mod16 (m := mLex) hrEnv (statusCode_lt_sixteen _) hlex64
  have hsc : Json.Abi.statusCode (refLexStatus bs cap) < 2 ^ 64 := by
    have := statusCode_lt_sixteen (refLexStatus bs cap); omega
  have hmodCast : castVal STy.u64 STy.u64
      (.int (Json.Abi.statusCode (refLexStatus bs cap) : Int)) =
      .ok (.int (Json.Abi.statusCode (refLexStatus bs cap) : Int)) :=
    hcastU64 _ hsc
  -- the prefix run
  have hPre : ∃ N, SRunN ⟨bindParams lexParams [.ptr db do', .int (n : Int), .ptr tb to',
      .int (cap : Int)], m, p, STy.u64, jsonParseBody,
      SCont.stop⟩ N
      (.step ⟨Env.update (Env.update envDecl "r"
          (.int (lexCode (refLexStatus bs cap) (refLexCount bs cap) : Int)))
          "s" (.int (Json.Abi.statusCode (refLexStatus bs cap) : Int)),
        mLex, p, STy.u64, iteS, SCont.seq restB SCont.stop⟩) := by
    apply Exists.intro
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.declOk (e := SExpr.num 0 STy.int) (v := .int 0) (v' := .int 0) rfl rfl
        SResume.seq
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.declOk (e := SExpr.num 0 STy.int) (v := .int 0) (v' := .int 0) rfl rfl
        SResume.seq
    apply SRunN.step
    · exact SStep.seqStep
    apply sRunN_append
    · exact hLexRun'
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.assignLocal (v := .int (Json.Abi.statusCode (refLexStatus bs cap) : Int))
        (v' := .int (Json.Abi.statusCode (refLexStatus bs cap) : Int)) hmodEval hmodCast
        SResume.seq
    apply SRunN.step
    · exact SStep.seqStep
    exact SRunN.zero _
  -- environment after the `s = r % 16` assignment
  let env2 : Env := Env.update (Env.update envDecl "r"
    (.int (lexCode (refLexStatus bs cap) (refLexCount bs cap) : Int)))
    "s" (.int (Json.Abi.statusCode (refLexStatus bs cap) : Int))
  have hEs2 : env2 "s" = some (.int (Json.Abi.statusCode (refLexStatus bs cap) : Int)) := by
    simp [env2, Env.update]
  have hEr2 : env2 "r" =
      some (.int (lexCode (refLexStatus bs cap) (refLexCount bs cap) : Int)) := by
    simp [env2, Env.update]
  have hEt2 : env2 "tape" = some (.ptr tb to') := by
    simp [env2, envDecl, Env.update, bindParams, lexParams]
  -- the status code's zero test
  have hcode0 : ∀ (st : Json.Status), Json.Abi.statusCode st = 0 → st = .ok := by
    intro st h
    cases st with
    | ok => rfl
    | invalid => exact absurd h (by decide)
    | inputTooLong => exact absurd h (by decide)
    | depthExceeded => exact absurd h (by decide)
    | outOfCapacity => exact absurd h (by decide)
  have hcodeNe : ∀ (st : Json.Status), st ≠ .ok → Json.Abi.statusCode st ≠ 0 := by
    intro st hst h0
    exact hst (hcode0 st h0)
  have hpub : Json.publicCount bs cap =
      if Json.Abi.statusCode (refStatus bs cap) = 0 then refLexCount bs cap else 0 := by
    unfold Json.publicCount Examples.tapeCountWord
    by_cases h : refStatus bs cap = .ok
    · rw [if_pos h]
      have h0 : Json.Abi.statusCode (refStatus bs cap) = 0 := by rw [h]; rfl
      rw [if_pos h0]
    · rw [if_neg h]
      have h0 : Json.Abi.statusCode (refStatus bs cap) ≠ 0 := hcodeNe _ h
      rw [if_neg h0]
  -- the conditional expression's value
  have hcondEval : ∀ (env3 : Env) (sV : Nat),
      sV = Json.Abi.statusCode (refStatus bs cap) →
      env3 "s" = some (.int (sV : Int)) →
      env3 "r" = some (.int (lexCode (refLexStatus bs cap) (refLexCount bs cap) : Int)) →
      evalExpr env3 mLex (SExpr.cond
        (SExpr.cmp SCmpOp.eq (SExpr.var "s" STy.u64) (SExpr.num 0 STy.int))
        (SExpr.arith SArithOp.div (SExpr.var "r" STy.u64) (SExpr.num 16 STy.int) STy.u64)
        (SExpr.num 0 STy.int) STy.u64) = .ok (.int (Json.publicCount bs cap : Int)) := by
    intro env3 sV hsV hs3 hr3
    have hs64 : sV < 2 ^ 64 := by
      rw [hsV]
      have h := statusCode_lt_sixteen (refStatus bs cap)
      omega
    have hcmp := evalExpr_cmp_zero (env := env3) (m := mLex) (x := sV) hs3 hs64
    have hdiv := evalExpr_lexCode_div16 (m := mLex) (st := refLexStatus bs cap)
      (count := refLexCount bs cap) hr3 (statusCode_lt_sixteen _) hlex64
    have hrc64 : refLexCount bs cap < 2 ^ 64 := by omega
    have hc0 : castVal STy.int STy.u64 (.int (0 : Int)) = .ok (.int 0) := by
      simp [castVal, Val.cast, STy.target, Ty.interpret, Ty.isSigned, Ty.bitWidth, Ty.isInteger,
        Val.normalize, Val.signedValue]
    by_cases hz : sV = 0
    · have hpc : Json.publicCount bs cap = refLexCount bs cap := by
        rw [hpub, ← hsV, hz, if_pos rfl]
      rw [hpc]
      have hcmp1 : evalExpr env3 mLex
          (SExpr.cmp SCmpOp.eq (SExpr.var "s" STy.u64) (SExpr.num 0 STy.int)) = .ok (.int 1) := by
        simpa [hz] using hcmp
      exact evalExpr_cond_true env3 mLex _ _ _ _ (.int 1) (.int (refLexCount bs cap : Int))
        (.int (refLexCount bs cap : Int)) hcmp1 rfl hdiv (hcastU64 _ hrc64)
    · have hpc : Json.publicCount bs cap = 0 := by
        rw [hpub, ← hsV, if_neg hz]
      rw [hpc]
      have hcmp0 : evalExpr env3 mLex
          (SExpr.cmp SCmpOp.eq (SExpr.var "s" STy.u64) (SExpr.num 0 STy.int)) = .ok (.int 0) := by
        simpa [hz] using hcmp
      exact evalExpr_cond_false env3 mLex _ _ _ _ (.int 0) (.int 0) (.int 0)
        hcmp0 rfl rfl hc0
  -- the tape block and its header word bounds
  have hblkInfo : ∃ blk : Alloc, mLex.blocks tb = some blk ∧ to' + 8 ≤ blk.size ∧
      blk.canWrite to' 8 = true ∧ (to' + 8) % 8 = 0 ∧ to' + 8 + 8 ≤ blk.size ∧
      blk.canWrite (to' + 8) 8 = true := by
    obtain ⟨hal, hin1, hwr1, hin2, hwr2, -⟩ := htapeLex
    cases hb : mLex.blocks tb with
    | none => simp [Mem.inBounds, hb] at hin1
    | some blk =>
        have h1 : to' + 8 ≤ blk.size := by simpa [Mem.inBounds, hb] using hin1
        have h2 : to' + 8 + 8 ≤ blk.size := by simpa [Mem.inBounds, hb] using hin2
        have h3 : blk.canWrite to' 8 = true := by simpa [Mem.writable, hb] using hwr1
        have h4 : blk.canWrite (to' + 8) 8 = true := by simpa [Mem.writable, hb] using hwr2
        have h5 : (to' + 8) % 8 = 0 := by simp [Nat.add_mod, hal]
        exact ⟨blk, rfl, h1, h3, h5, h2, h4⟩
  -- the memory consequences of the two header stores
  have hMemFacts : ∀ (w0 w1 : Int) (m0 m1 : Mem),
      0 ≤ w0 → w0 < 2 ^ 64 → 0 ≤ w1 → w1 < 2 ^ 64 →
      mLex.store .u64 tb to' (.int w0) = .ok m0 →
      m0.store .u64 tb (to' + 8) (.int w1) = .ok m1 →
      jsonFrame m m1 tb to' (16 + 8 * refLexCount bs cap) ∧
      (∀ i, i < n → m1.cell? db (do' + i) = m.cell? db (do' + i)) ∧
      (∀ (b : Block) (o : Offset), b ≠ tb → m1.cell? b o = m.cell? b o) ∧
      m1.load .u64 tb to' = .ok (.int w0) ∧
      m1.load .u64 tb (to' + 8) = .ok (.int w1) ∧
      tapeRecords m1 tb (to' + 16) ((refLex bs).take (refLexCount bs cap)) := by
    intro w0 w1 m0 m1 hw0 hw0' hw1 hw1' hst0 hst1
    obtain ⟨blk, hblkEq, hb1, hcw1, hal8, hb2, hcw2⟩ := hblkInfo
    have hst0s : mLex.store .u64 tb to' (.int w0) =
        .ok (storedU64 mLex blk tb to' w0) :=
      storeU64_eq_stored hblkEq hb1 htapeLex.1 hcw1
    have hm0 : m0 = storedU64 mLex blk tb to' w0 := by
      rw [hst0s] at hst0
      exact (Except.ok.inj hst0).symm
    have hblk0 : m0.blocks tb = some (blk.writeRange to' (Chunk.encode .u64 (.int w0))) := by
      rw [hm0]; simp [storedU64]
    have hsize0 : to' + 8 + 8 ≤ (blk.writeRange to' (Chunk.encode .u64 (.int w0))).size := by
      rw [Alloc.writeRange_size]; exact hb2
    have hcw2' : (blk.writeRange to' (Chunk.encode .u64 (.int w0))).canWrite (to' + 8) 8 = true :=
      hcw2
    have hst1s : m0.store .u64 tb (to' + 8) (.int w1) =
        .ok (storedU64 m0 (blk.writeRange to' (Chunk.encode .u64 (.int w0))) tb (to' + 8) w1) :=
      storeU64_eq_stored hblk0 hsize0 hal8 hcw2'
    have hm1 : m1 = storedU64 m0 (blk.writeRange to' (Chunk.encode .u64 (.int w0))) tb
        (to' + 8) w1 := by
      rw [hst1s] at hst1
      exact (Except.ok.inj hst1).symm
    have hblk0' : (storedU64 mLex blk tb to' w0).blocks tb =
        some (blk.writeRange to' (Chunk.encode .u64 (.int w0))) := by
      simp [storedU64]
    have hload0 : m0.load .u64 tb to' = .ok (.int w0) := by
      rw [hm0]
      exact storedU64_load hblkEq hb1 htapeLex.1 hw0 hw0'
    have hload1 : m1.load .u64 tb (to' + 8) = .ok (.int w1) := by
      rw [hm1]
      exact storedU64_load hblk0 hsize0 hal8 hw1 hw1'
    have hload0' : m1.load .u64 tb to' = .ok (.int w0) := by
      rw [load_u64_of_store_disjoint (o := to' + 8) (o' := to') (hstore := hst1)
        (hdisj := Or.inl (Nat.le_refl _))]
      exact hload0
    have hframe : jsonFrame m m1 tb to' (16 + 8 * refLexCount bs cap) :=
      jsonFrame_header_extend (len := 8 * refLexCount bs cap) lhframe hst0 hst1
    have hinp' : ∀ i, i < n → m1.cell? db (do' + i) = m.cell? db (do' + i) :=
      Json.jsonFrame_input_preserved (h := hframe) (hlen := frame_length_le_cap bs h2)
        (hd := hdis)
    have hoth : ∀ (b : Block) (o : Offset), b ≠ tb → m1.cell? b o = m.cell? b o :=
      Json.jsonFrame_other_cells hframe
    have hrecs : tapeRecords m1 tb (to' + 16) ((refLex bs).take (refLexCount bs cap)) := by
      have s1 : tapeRecords (storedU64 mLex blk tb to' w0) tb (to' + 16)
          ((refLex bs).take (refLexCount bs cap)) :=
        tapeRecords_storedU64 (m := mLex) (blk := blk) (tb := tb) (base := to' + 16)
          (o := to') (w := w0) lhrec hblkEq (Nat.add_le_add_left (by decide : 8 ≤ 16) to')
      have s2 : tapeRecords (storedU64 (storedU64 mLex blk tb to' w0)
          (blk.writeRange to' (Chunk.encode .u64 (.int w0))) tb (to' + 8) w1) tb (to' + 16)
          ((refLex bs).take (refLexCount bs cap)) :=
        tapeRecords_storedU64 (m := storedU64 mLex blk tb to' w0)
          (blk := blk.writeRange to' (Chunk.encode .u64 (.int w0))) (tb := tb)
          (base := to' + 16) (o := to' + 8) (w := w1) s1 hblk0'
          (by rw [Nat.add_assoc]; exact Nat.le_refl _)
      rw [hm1, hm0]
      exact s2
    exact ⟨hframe, hinp', hoth, hload0', hload1, hrecs⟩
  -- the tail run: two header stores and the return
  have hTail : ∀ (env3 : Env) (w0 : Int) (m0 m1 : Mem),
      env3 "s" = some (.int w0) → env3 "tape" = some (.ptr tb to') →
      0 ≤ w0 → w0 < 2 ^ 64 →
      storeLValue env3 mLex (.index (.var "tape" (.ptr .u64)) (.num 0 .int) .u64) .u64
        (.int w0) = .ok m0 →
      evalExpr env3 mLex (SExpr.cond
        (SExpr.cmp SCmpOp.eq (SExpr.var "s" STy.u64) (SExpr.num 0 STy.int))
        (SExpr.arith SArithOp.div (SExpr.var "r" STy.u64) (SExpr.num 16 STy.int) STy.u64)
        (SExpr.num 0 STy.int) STy.u64) = .ok (.int (Json.publicCount bs cap : Int)) →
      storeLValue env3 m0 (.index (.var "tape" (.ptr .u64)) (.num 1 .int) .u64) .u64
        (.int (Json.publicCount bs cap : Int)) = .ok m1 →
      ∃ N, SRunN ⟨env3, mLex, p, STy.u64, restB, SCont.stop⟩ N
        (.ret (.int w0) m1) := by
    intro env3 w0 m0 m1 hs3 ht3 hw0 hw0' hstore0 hcondE hstore1
    have heS : evalExpr env3 mLex (SExpr.var "s" STy.u64) = .ok (.int w0) := by
      simp only [evalExpr, hs3]
    have hcastS : castVal STy.u64 STy.u64 (.int w0) = .ok (.int w0) :=
      hcastU64I w0 hw0 hw0'
    apply Exists.intro
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.assignHeap (e := SExpr.var "s" STy.u64) (v := .int w0) heS hstore0 SResume.seq
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.assignHeap (e := SExpr.cond
        (SExpr.cmp SCmpOp.eq (SExpr.var "s" STy.u64) (SExpr.num 0 STy.int))
        (SExpr.arith SArithOp.div (SExpr.var "r" STy.u64) (SExpr.num 16 STy.int) STy.u64)
        (SExpr.num 0 STy.int) STy.u64) (v := .int (Json.publicCount bs cap : Int)) hcondE hstore1
        SResume.seq
    exact SRunN.ret (SStep.retSome (v := .int w0) (v' := .int w0) heS hcastS
      (SResumeRet.stop (.int w0)))
  -- a `storeLValue` through a tape index is the corresponding `Mem.store`
  have hconv : ∀ (env3 : Env) (M M' : Mem) (k : Nat) (o : Offset) (x : Int),
      0 ≤ x → x < 2 ^ 64 →
      evalAddr env3 M (.index (.var "tape" (.ptr .u64)) (.num k .int) .u64) = .ok (tb, o) →
      storeLValue env3 M (.index (.var "tape" (.ptr .u64)) (.num k .int) .u64) .u64 (.int x) =
        .ok M' →
      M.store .u64 tb o (.int x) = .ok M' := by
    intro env3 M M' k o x hx0 hx64 haddr hst
    have hcast : castVal STy.u64 STy.u64 (.int x) = .ok (.int x) :=
      hcastU64I x hx0 hx64
    unfold storeLValue at hst
    simp only [SLValue.ty, STy.target] at hst
    rw [hcast] at hst
    simp only at hst
    rw [haddr] at hst
    simp only [Chunk.ofTy?] at hst
    exact hst
  have haddr0 : ∀ (env3 : Env) (M : Mem), env3 "tape" = some (.ptr tb to') →
      jsonTapePre M tb to' cap →
      evalAddr env3 M (.index (.var "tape" (.ptr .u64)) (.num 0 .int) .u64) = .ok (tb, to') := by
    intro env3 M henv hpre
    obtain ⟨hal, hin, -, -, -, -⟩ := hpre
    cases hb : M.blocks tb with
    | none => simp [Mem.inBounds, hb] at hin
    | some blk =>
        have hbound : to' + 8 ≤ blk.size := by simpa [Mem.inBounds, hb] using hin
        have hle : to' ≤ blk.size := Nat.le_trans (Nat.le_add_right to' 8) hbound
        have h0 : ¬ ((to' : Int) < 0) := by omega
        simp [evalAddr, evalExpr, SExpr.ty, STy.target, henv, Ty.interpret, Ty.isSigned,
          Ty.bitWidth, Ty.isInteger, Val.normalize, Val.signedValue, Ty.sizeOf, Mem.ptrAdd,
          hb, hle, h0]
  have haddr1 : ∀ (env3 : Env) (M : Mem), env3 "tape" = some (.ptr tb to') →
      jsonTapePre M tb to' cap →
      evalAddr env3 M (.index (.var "tape" (.ptr .u64)) (.num 1 .int) .u64) =
        .ok (tb, to' + 8) := by
    intro env3 M henv hpre
    obtain ⟨hal, -, -, hin, -, -⟩ := hpre
    cases hb : M.blocks tb with
    | none => simp [Mem.inBounds, hb] at hin
    | some blk =>
        have hbound : to' + 8 + 8 ≤ blk.size := by simpa [Mem.inBounds, hb] using hin
        have hle : to' + 8 ≤ blk.size :=
          Nat.le_trans (Nat.le_add_right (to' + 8) 8) hbound
        have hleI : (to' : Int) + 8 ≤ (blk.size : Int) := by exact_mod_cast hle
        have h0 : ¬ ((to' : Int) + 8 < 0) := by omega
        have htoNat : ((to' : Int) + 8).toNat = to' + 8 := by omega
        simp [evalAddr, evalExpr, SExpr.ty, STy.target, henv, Ty.interpret, Ty.isSigned,
          Ty.bitWidth, Ty.isInteger, Val.normalize, Val.signedValue, Ty.sizeOf, Mem.ptrAdd,
          hb, hle, h0, htoNat, hleI]
  have htapePres : ∀ (M M' : Mem) (o : Offset) (x : Int),
      M.store .u64 tb o (.int x) = .ok M' → jsonTapePre M tb to' cap →
      jsonTapePre M' tb to' cap := by
    intro M M' o x hst hpre
    obtain ⟨hal, h1, h2, h3, h4, h5⟩ := hpre
    refine ⟨hal, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Mem.store_inBounds_of_ok hst]; exact h1
    · rw [Mem.store_writable_of_ok hst]; exact h2
    · rw [Mem.store_inBounds_of_ok hst]; exact h3
    · rw [Mem.store_writable_of_ok hst]; exact h4
    · intro h3c
      exact ⟨by rw [Mem.store_inBounds_of_ok hst]; exact (h5 h3c).1,
        by rw [Mem.store_writable_of_ok hst]; exact (h5 h3c).2⟩
  -- the assembled result
  have hAssemble : ∀ (w0 : Int) (m0 m1 : Mem),
      (Json.Abi.statusCode (refStatus bs cap) : Int) = w0 →
      0 ≤ w0 → w0 < 2 ^ 64 →
      mLex.store .u64 tb to' (.int w0) = .ok m0 →
      m0.store .u64 tb (to' + 8) (.int (Json.publicCount bs cap : Int)) = .ok m1 →
      SHaltsTo (initState jf p args m) (.ret (.int w0) m1) →
      ∃ r : SourceResult,
        CReturns p "json_parse" args m r ∧
        r.v = .int (Json.Abi.statusCode (refStatus bs cap) : Int) ∧
        AllMaximalSourceRunsReturn p "json_parse" args m r ∧
        (∃ (db : Block) (tb : Block) (do' : Offset) (to' : Offset) (n : Nat),
          args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
          n = bs.length ∧
          jsonFrame m r.mem tb to' (16 + 8 * refLexCount bs cap) ∧
          (∀ i, i < n → r.mem.cell? db (do' + i) = m.cell? db (do' + i)) ∧
          (∀ (b : Block) (o : Offset), b ≠ tb → r.mem.cell? b o = m.cell? b o) ∧
          r.mem.load .u64 tb to' = .ok (.int (Json.Abi.statusCode (refStatus bs cap) : Int)) ∧
          r.mem.load .u64 tb (to' + 8) = .ok (.int (Json.publicCount bs cap : Int)) ∧
          tapeRecords r.mem tb (to' + 16) ((refLex bs).take (refLexCount bs cap))) := by
    intro w0 m0 m1 hw0eq hw0 hw0' hst0 hst1 hhalts
    have hpub0 : (0 : Int) ≤ (Json.publicCount bs cap : Int) := Int.natCast_nonneg _
    have hpub64 : (Json.publicCount bs cap : Int) < 2 ^ 64 := by
      have hle : Json.publicCount bs cap ≤ bs.length := by
        unfold Json.publicCount Examples.tapeCountWord
        split
        · exact hcntLe
        · exact Nat.zero_le _
      have hlt : bs.length < 2 ^ 30 := by rw [← hn]; exact h30
      omega
    obtain ⟨hframe, hinp', hoth, hload0', hload1, hrecs⟩ :=
      hMemFacts w0 (Json.publicCount bs cap : Int) m0 m1 hw0 hw0' hpub0 hpub64 hst0 hst1
    have hload0f : m1.load .u64 tb to' =
        .ok (.int (Json.Abi.statusCode (refStatus bs cap) : Int)) := by
      rw [hw0eq]; exact hload0'
    refine ⟨⟨.int w0, m1⟩, ⟨jf, hjf, hhalts⟩, ?_,
      ⟨jf, hjf, hhalts, ?_, ?_, ?_⟩,
      ⟨db, tb, do', to', n, hargs, hn, hframe, hinp', hoth, hload0f, hload1, hrecs⟩⟩
    · show (Val.int w0) = Val.int (Json.Abi.statusCode (refStatus bs cap))
      rw [hw0eq]
    · intro v' m' h'
      have hEq := SHaltsTo_deterministic h' hhalts
      cases hEq
      exact ⟨rfl, rfl⟩
    · intro fl hf
      have hEq := SHaltsTo_deterministic hf hhalts
      cases hEq
    · intro hd
      exact SDiverges_not_halts hd hhalts
  -- the two branches
  obtain ⟨nPre, hPreRun⟩ := hPre
  by_cases hst : refLexStatus bs cap = .ok
  · -- the lexer succeeded: the machine runs
    obtain ⟨fM, hlookupM, hpostM, hbodyM⟩ := hmach hst
    have hparamsM : fM.params = machineParams := by
      obtain ⟨g, hg, hgp, _⟩ := hentry.2.2
      have hEq : g = fM := Option.some.inj (hg.symm.trans hlookupM)
      rw [← hEq]
      exact hgp
    have hretM : fM.ret = .u64 := by
      obtain ⟨g, hg, _, hgr⟩ := hentry.2.2
      have hEq : g = fM := Option.some.inj (hg.symm.trans hlookupM)
      rw [← hEq]
      exact hgr
    have hz0 : Json.Abi.statusCode (refLexStatus bs cap) = 0 := by rw [hst]; rfl
    have hcondTrue : evalCond env2 mLex
        (SExpr.cmp SCmpOp.eq (SExpr.var "s" STy.u64) (SExpr.num 0 STy.int)) = .ok true := by
      have h := evalCond_s_eq_zero env2 mLex
        (Json.Abi.statusCode (refLexStatus bs cap) : Int) hEs2
        (Int.natCast_nonneg _) (by exact_mod_cast hsc)
      rw [hz0] at h
      simpa using h
    have hdivEval : evalExpr env2 mLex
        (SExpr.arith SArithOp.div (SExpr.var "r" STy.u64) (SExpr.num 16 STy.int) STy.u64) =
        .ok (.int (refLexCount bs cap : Int)) :=
      evalExpr_lexCode_div16 (m := mLex) hEr2 (statusCode_lt_sixteen _) hlex64
    have hrc64 : refLexCount bs cap < 2 ^ 64 := by omega
    have hEt2' : env2 "tape" = some (.ptr tb to') := hEt2
    have hargsMach : evalArgs env2 mLex
        [SExpr.var "tape" (STy.ptr STy.u64),
          SExpr.arith SArithOp.div (SExpr.var "r" STy.u64) (SExpr.num 16 STy.int) STy.u64]
        (fM.params.map (·.2)) = .ok [.ptr tb to', .int (refLexCount bs cap : Int)] := by
      rw [hparamsM]
      have hvarE : evalExpr env2 mLex (SExpr.var "tape" (STy.ptr STy.u64)) =
          .ok (.ptr tb to') := by
        simp only [evalExpr, hEt2']
      have hcastP : castVal (STy.ptr STy.u64) (STy.ptr STy.u64) (.ptr tb to') =
          .ok (.ptr tb to') :=
        hcastPtr STy.u64 tb to'
      have hcastDv : castVal STy.u64 STy.u64 (.int (refLexCount bs cap : Int)) =
          .ok (.int (refLexCount bs cap : Int)) := hcastU64 _ hrc64
      simp [machineParams, evalArgs, hvarE, hdivEval, hcastP, hcastDv, SExpr.ty]
    obtain ⟨nM, eM, envM, kwM, hrunM, hpassM, heM, hcastMr⟩ :=
      hbodyM (SCont.frame env2 (some ("s", STy.u64)) STy.u64 (SCont.seq restB SCont.stop))
    have hmstat64 : Json.Abi.statusCode (machineStatus (refLex bs)) < 2 ^ 64 := by
      have h := statusCode_lt_sixteen (machineStatus (refLex bs)); omega
    have hcastM : castVal fM.ret STy.u64
        (.int (Json.Abi.statusCode (machineStatus (refLex bs)) : Int)) =
        .ok (.int (Json.Abi.statusCode (machineStatus (refLex bs)) : Int)) := by
      rw [hretM]
      exact hcastU64 _ hmstat64
    obtain ⟨nMach, hMachRun⟩ := sStep_call_body_run_some
      (p := p) (fname := "json_machine") (f := fM)
      (argsText := [SExpr.var "tape" (STy.ptr STy.u64),
        SExpr.arith SArithOp.div (SExpr.var "r" STy.u64) (SExpr.num 16 STy.int) STy.u64])
      (env := env2) (m := mLex) (retTy := STy.u64) (x := "s") (t := STy.u64)
      (rest := restB) (k := SCont.stop)
      (vs := [.ptr tb to', .int (refLexCount bs cap : Int)])
      (v := .int (Json.Abi.statusCode (machineStatus (refLex bs)) : Int))
      (vRet := .int (Json.Abi.statusCode (machineStatus (refLex bs)) : Int))
      (v' := .int (Json.Abi.statusCode (machineStatus (refLex bs)) : Int))
      (m' := mLex) hlookupM hargsMach hrunM hpassM heM hcastMr hcastM
    let env3 : Env := Env.update env2 "s"
      (.int (Json.Abi.statusCode (machineStatus (refLex bs)) : Int))
    have hs3 : env3 "s" = some (.int (Json.Abi.statusCode (machineStatus (refLex bs)) : Int)) := by
      simp [env3, Env.update]
    have ht3 : env3 "tape" = some (.ptr tb to') := by
      simp [env3, Env.update, hEt2]
    have hr3 : env3 "r" =
        some (.int (lexCode (refLexStatus bs cap) (refLexCount bs cap) : Int)) := by
      simp [env3, Env.update, hEr2]
    have hsVeq : (Json.Abi.statusCode (refStatus bs cap) : Int) =
        (Json.Abi.statusCode (machineStatus (refLex bs)) : Int) := by
      have h30' : bs.length < 2 ^ 30 := by rw [← hn]; exact h30
      rw [refStatus_eq_machineStatus_of_refLexStatus_ok h30' hst]
    have hw0 : (0 : Int) ≤ (Json.Abi.statusCode (machineStatus (refLex bs)) : Int) :=
      Int.natCast_nonneg _
    obtain ⟨m0, hstore0LV⟩ := storeLValue_tape0 (env := env3) (m := mLex) (tb := tb)
      (to' := to') (cap := cap) (x := (Json.Abi.statusCode (machineStatus (refLex bs)) : Int))
      ht3 htapeLex
    have hst0 : mLex.store .u64 tb to'
        (.int (Json.Abi.statusCode (machineStatus (refLex bs)) : Int)) = .ok m0 :=
      hconv env3 mLex m0 0 to' _ hw0 (by exact_mod_cast hmstat64)
        (haddr0 env3 mLex ht3 htapeLex) hstore0LV
    have htapeM0 : jsonTapePre m0 tb to' cap :=
      htapePres mLex m0 to' _ hst0 htapeLex
    obtain ⟨m1, hstore1LV⟩ := storeLValue_tape1 (env := env3) (m := m0) (tb := tb)
      (to' := to') (cap := cap) (x := (Json.publicCount bs cap : Int)) ht3 htapeM0
    have hpub0 : (0 : Int) ≤ (Json.publicCount bs cap : Int) := Int.natCast_nonneg _
    have hpub64 : (Json.publicCount bs cap : Int) < 2 ^ 64 := by
      have hle : Json.publicCount bs cap ≤ bs.length := by
        unfold Json.publicCount Examples.tapeCountWord
        split
        · exact hcntLe
        · exact Nat.zero_le _
      have hlt : bs.length < 2 ^ 30 := by rw [← hn]; exact h30
      omega
    have hst1 : m0.store .u64 tb (to' + 8) (.int (Json.publicCount bs cap : Int)) = .ok m1 :=
      hconv env3 m0 m1 1 (to' + 8) _ hpub0 hpub64 (haddr1 env3 m0 ht3 htapeM0) hstore1LV
    have hsVeqN : Json.Abi.statusCode (machineStatus (refLex bs)) =
        Json.Abi.statusCode (refStatus bs cap) := by exact_mod_cast hsVeq.symm
    have hcondE := hcondEval env3 (Json.Abi.statusCode (machineStatus (refLex bs))) hsVeqN
      hs3 hr3
    obtain ⟨nTail, hTailRun⟩ := hTail env3 _ m0 m1 hs3 ht3 hw0 (by exact_mod_cast hmstat64)
      hstore0LV hcondE hstore1LV
    have hIteRun : ∃ N, SRunN ⟨env2, mLex, p, STy.u64, iteS,
        SCont.seq restB SCont.stop⟩ N
        (.step ⟨env3, mLex, p, STy.u64, restB, SCont.stop⟩) := by
      apply Exists.intro
      apply SRunN.step
      · exact SStep.iteTrue hcondTrue
      exact hMachRun
    obtain ⟨nIte, hIteRun'⟩ := hIteRun
    refine hAssemble _ m0 m1 hsVeq hw0 (by exact_mod_cast hmstat64) hst0 hst1 ?_
    rw [hbasics]
    exact SHaltsTo.ret (sRunN_append (sRunN_append hPreRun hIteRun') hTailRun)
  · -- the lexer refused: the `skip` branch
    have hne0 : Json.Abi.statusCode (refLexStatus bs cap) ≠ 0 := hcodeNe _ hst
    have hcondFalse : evalCond env2 mLex
        (SExpr.cmp SCmpOp.eq (SExpr.var "s" STy.u64) (SExpr.num 0 STy.int)) = .ok false := by
      have h := evalCond_s_eq_zero env2 mLex
        (Json.Abi.statusCode (refLexStatus bs cap) : Int) hEs2
        (Int.natCast_nonneg _) (by exact_mod_cast hsc)
      simpa [hne0] using h
    have hIteRun : ∃ N, SRunN ⟨env2, mLex, p, STy.u64, iteS,
        SCont.seq restB SCont.stop⟩ N
        (.step ⟨env2, mLex, p, STy.u64, restB, SCont.stop⟩) := by
      apply Exists.intro
      apply SRunN.step
      · exact SStep.iteFalse hcondFalse
      apply SRunN.step
      · exact SStep.skipStep SResume.seq
      exact SRunN.zero _
    obtain ⟨nIte, hIteRun'⟩ := hIteRun
    have hsVeq : (Json.Abi.statusCode (refStatus bs cap) : Int) =
        (Json.Abi.statusCode (refLexStatus bs cap) : Int) := by
      have h30' : bs.length < 2 ^ 30 := by rw [← hn]; exact h30
      rw [refStatus_eq_of_refLexStatus_ne_ok h30' hst]
    have hw0 : (0 : Int) ≤ (Json.Abi.statusCode (refLexStatus bs cap) : Int) :=
      Int.natCast_nonneg _
    obtain ⟨m0, hstore0LV⟩ := storeLValue_tape0 (env := env2) (m := mLex) (tb := tb)
      (to' := to') (cap := cap) (x := (Json.Abi.statusCode (refLexStatus bs cap) : Int))
      hEt2 htapeLex
    have hst0 : mLex.store .u64 tb to'
        (.int (Json.Abi.statusCode (refLexStatus bs cap) : Int)) = .ok m0 :=
      hconv env2 mLex m0 0 to' _ hw0 (by exact_mod_cast hsc)
        (haddr0 env2 mLex hEt2 htapeLex) hstore0LV
    have htapeM0 : jsonTapePre m0 tb to' cap := htapePres mLex m0 to' _ hst0 htapeLex
    obtain ⟨m1, hstore1LV⟩ := storeLValue_tape1 (env := env2) (m := m0) (tb := tb)
      (to' := to') (cap := cap) (x := (Json.publicCount bs cap : Int)) hEt2 htapeM0
    have hpub0 : (0 : Int) ≤ (Json.publicCount bs cap : Int) := Int.natCast_nonneg _
    have hpub64 : (Json.publicCount bs cap : Int) < 2 ^ 64 := by
      have hle : Json.publicCount bs cap ≤ bs.length := by
        unfold Json.publicCount Examples.tapeCountWord
        split
        · exact hcntLe
        · exact Nat.zero_le _
      have hlt : bs.length < 2 ^ 30 := by rw [← hn]; exact h30
      omega
    have hst1 : m0.store .u64 tb (to' + 8) (.int (Json.publicCount bs cap : Int)) = .ok m1 :=
      hconv env2 m0 m1 1 (to' + 8) _ hpub0 hpub64 (haddr1 env2 m0 hEt2 htapeM0) hstore1LV
    have hsVeqN : Json.Abi.statusCode (refLexStatus bs cap) =
        Json.Abi.statusCode (refStatus bs cap) := by exact_mod_cast hsVeq.symm
    have hcondE := hcondEval env2 (Json.Abi.statusCode (refLexStatus bs cap)) hsVeqN hEs2 hEr2
    obtain ⟨nTail, hTailRun⟩ := hTail env2 _ m0 m1 hEs2 hEt2 hw0 (by exact_mod_cast hsc)
      hstore0LV hcondE hstore1LV
    refine hAssemble _ m0 m1 hsVeq hw0 (by exact_mod_cast hsc) hst0 hst1 ?_
    rw [hbasics]
    exact SHaltsTo.ret (sRunN_append (sRunN_append hPreRun hIteRun') hTailRun)

/-- The entry halts with the policy's status on every admitted call, given the
eight helper runs. -/
theorem sourceEntry_halts_of_helper_runs (p : Program) (cap : Nat)
    (bs : Bytes) (args : List Val) (m : Mem)
    (hentry : EntryCompositionShape p)
    (hhelp : SourceHelperRuns p)
    (hcall : sourceAdmittedCall cap bs args m) :
    ∃ r : SourceResult,
      CReturns p "json_parse" args m r ∧
      r.v = .int (Json.Abi.statusCode (Sealean.Examples.refStatus bs cap) : Int) ∧
      AllMaximalSourceRunsReturn p "json_parse" args m r := by
  obtain ⟨r, h1, h2, h3, -⟩ :=
    sourceSummarySteps_CReturns p cap bs args m hentry hcall
      (sourceSummarySteps_holds p cap bs args m hhelp hcall)
  exact ⟨r, h1, h2, h3⟩

/-- The unconditional entry-level result at the `null` witness. -/
theorem sourceEntry_witness :
    ∃ r : SourceResult,
      CReturns shippedProgram "json_parse" callArgs callInit r ∧
      AllMaximalSourceRunsReturn shippedProgram "json_parse" callArgs callInit r ∧
      r.v = .int 0 := by
  obtain ⟨r, h1, h2, h3, -⟩ :=
    sourceSummarySteps_CReturns shippedProgram 3 wsNull callArgs callInit
      entryCompositionShape_shipped call_admitted.2 sourceSummarySteps_witness
  refine ⟨r, h1, h3, ?_⟩
  rw [h2, wsNull_reference.1]
  rfl

/-! ## Axiom census -/

#print axioms SResume_iff_sResumeFun
#print axioms SResumeRet_iff_sResumeRetFun
#print axioms SStep_iff_sStepFun
#print axioms sStepFun_none_iff
#print axioms SStep_deterministic
#print axioms SRunN_iff_sRunFun
#print axioms SRunN_deterministic
#print axioms sRunFun_none_succ
#print axioms sRunFun_terminal_no_later
#print axioms sRunFun_terminal_succ
#print axioms SHaltsTo_deterministic
#print axioms SDiverges_not_halts
#print axioms spin_diverges
#print axioms spin_not_halts
#print axioms sStep_call_body_run_some
#print axioms sStep_call_body_run_none
#print axioms bodyRun_halts
#print axioms Mem.store_inBounds_of_ok
#print axioms Mem.store_writable_of_ok
#print axioms evalExpr_lexCode_mod16
#print axioms evalExpr_lexCode_div16
#print axioms storeLValue_tape0
#print axioms storeLValue_tape1
#print axioms refStatus_eq_machineStatus_of_refLexStatus_ok
#print axioms refStatus_eq_of_refLexStatus_ne_ok
#print axioms load_u64_of_store_disjoint
#print axioms jsonFrame_header_extend
#print axioms helper_run_literal
#print axioms helper_run_scan_token
#print axioms helper_run_json_lex
#print axioms helper_run_grammar_step
#print axioms helper_run_json_machine
#print axioms helper_run_scan_string
#print axioms helper_run_rfc_number
#print axioms helper_run_scan_number
#print axioms site_scan_string
#print axioms site_rfc_number
#print axioms site_scan_number
#print axioms entryCompositionShape_shipped
#print axioms sourceSummarySteps_witness
#print axioms sourceSummarySteps_holds
#print axioms sourceSummarySteps_CReturns
#print axioms sourceEntry_halts_of_helper_runs
#print axioms sourceEntry_witness

end Sealean.C.Source
