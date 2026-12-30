/-
Reusable source-level proof helpers beside the independent C source
semantics: finite-run composition, continuation plugging, the statement step
rules, and the counted-loop invariant/variant rule. The relocated helpers keep
their full `Sealean.C.Source.*` names; `CallPath.lean` and `Compose.lean`
import this module and no longer carry their own copies.

The frame lemmas this module composes with live in `Sealean.Contracts.Frame`;
the determinism and termination facts for `SStep`/`SRunN` live in
`Sealean.C.Source.SourceRun`. This module states only generic source rules
over the independent semantics (`Sealean.C.Source.Exec.SStep`/`SRunN`), not
the core-model Hoare/while rules.
-/

import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun
import Sealean.Contracts.Frame

namespace Sealean.C.Source

open Sealean (Val Mem Block Offset Env Fault)

/-! ## Relocated run-composition and continuation helpers -/

/-- A finite run to a state composes with the rest of the run. -/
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

/-! ## Statement step rules -/

/-- The sequence rule: a sequence enters its first statement with the second as
continuation. -/
theorem sStep_seq {env : Env} {m : Mem} {p : Program} {rt : STy}
    {a b : SStmt} {k : SCont} :
    SStep ⟨env, m, p, rt, .seq a b, k⟩
      (.step ⟨env, m, p, rt, a, .seq b k⟩) :=
  SStep.seqStep

/-- The block rule: a block enters its body at the same continuation. -/
theorem sStep_block {env : Env} {m : Mem} {p : Program} {rt : STy}
    {body : SStmt} {k : SCont} :
    SStep ⟨env, m, p, rt, .block body, k⟩
      (.step ⟨env, m, p, rt, body, k⟩) :=
  SStep.blockStep

/-- The conditional rule when the condition holds: the then-branch runs. -/
theorem sStep_ite_true {env : Env} {m : Mem} {p : Program} {rt : STy}
    {c : SExpr} {t e : SStmt} {k : SCont}
    (h : evalCond env m c = .ok true) :
    SStep ⟨env, m, p, rt, .ite c t e, k⟩
      (.step ⟨env, m, p, rt, t, k⟩) :=
  SStep.iteTrue h

/-- The conditional rule when the condition is false: the else-branch runs. -/
theorem sStep_ite_false {env : Env} {m : Mem} {p : Program} {rt : STy}
    {c : SExpr} {t e : SStmt} {k : SCont}
    (h : evalCond env m c = .ok false) :
    SStep ⟨env, m, p, rt, .ite c t e, k⟩
      (.step ⟨env, m, p, rt, e, k⟩) :=
  SStep.iteFalse h

/-- A declaration with a succeeding conversion resumes the following
statement. -/
theorem sStep_decl_seq {env : Env} {m : Mem} {p : Program} {rt : STy}
    {x : VarName} {t : STy} {e : SExpr} {v v' : Val} {rest : SStmt} {k : SCont}
    (he : evalExpr env m e = .ok v)
    (hc : castVal e.ty t v = .ok v') :
    SStep ⟨env, m, p, rt, .decl x t e, .seq rest k⟩
      (.step ⟨Env.update env x v', m, p, rt, rest, k⟩) :=
  SStep.declOk he hc SResume.seq

/-- A local assignment with a succeeding conversion resumes the following
statement. -/
theorem sStep_assignLocal_seq {env : Env} {m : Mem} {p : Program} {rt : STy}
    {x : VarName} {t : STy} {e : SExpr} {v v' : Val} {rest : SStmt} {k : SCont}
    (he : evalExpr env m e = .ok v)
    (hc : castVal e.ty t v = .ok v') :
    SStep ⟨env, m, p, rt, .assign (.var x t) e, .seq rest k⟩
      (.step ⟨Env.update env x v', m, p, rt, rest, k⟩) :=
  SStep.assignLocal he hc SResume.seq

/-- A heap store with a succeeding store resumes the following statement. -/
theorem sStep_assignHeap_seq {env : Env} {m : Mem} {p : Program} {rt : STy}
    {a i : SExpr} {t : STy} {e : SExpr} {v : Val} {m' : Mem}
    {rest : SStmt} {k : SCont}
    (he : evalExpr env m e = .ok v)
    (hs : storeLValue env m (.index a i t) e.ty v = .ok m') :
    SStep ⟨env, m, p, rt, .assign (.index a i t) e, .seq rest k⟩
      (.step ⟨env, m', p, rt, rest, k⟩) :=
  SStep.assignHeap he hs SResume.seq

/-- A value return at the function body's boundary returns to the caller. -/
theorem sStep_retSome_stop {env : Env} {m : Mem} {p : Program} {rt : STy}
    {e : SExpr} {v v' : Val}
    (he : evalExpr env m e = .ok v)
    (hc : castVal e.ty rt v = .ok v') :
    SStep ⟨env, m, p, rt, .ret (some e), .stop⟩ (.ret v' m) :=
  SStep.retSome he hc (SResumeRet.stop v')

/-- A loop whose condition holds enters its body and re-tests afterwards. -/
theorem sStep_loop_true {env : Env} {m : Mem} {p : Program} {rt : STy}
    {c : SExpr} {body : SStmt} {k : SCont}
    (h : evalCond env m c = .ok true) :
    SStep ⟨env, m, p, rt, .loop c body, k⟩
      (.step ⟨env, m, p, rt, body, .loop c body k⟩) :=
  SStep.loopEnter (SResume.loopTrue h)

/-- A loop whose condition is false resumes its continuation. -/
theorem sStep_loop_false {env : Env} {m : Mem} {p : Program} {rt : STy}
    {c : SExpr} {body : SStmt} {k : SCont} {o : SOutcome}
    (h : evalCond env m c = .ok false) (hk : SResume env m p rt k o) :
    SStep ⟨env, m, p, rt, .loop c body, k⟩ o :=
  SStep.loopEnter (SResume.loopFalse h hk)

/-! ## Counted-loop invariant/variant rules -/

/-- One body-phase run per invariant index: starting from a body entry with
invariant `I j`, the body either lands at the next body entry with `I (j+1)`
(the loop condition holds again) or, on the final index, resumes the loop's
continuation with a false condition. The rule composes those runs into a
complete loop run from the body entry at index `j` to the exit outcome. -/
theorem sRunN_loop_iterations_from {p : Program} {rt : STy} {c : SExpr}
    {body : SStmt} {k : SCont}
    (I : Nat → Env → Mem → Prop) (total : Nat)
    (hstep : ∀ (j : Nat) (envj : Env) (mj : Mem), j < total → I j envj mj →
      ∃ (nj : Nat) (env' : Env) (m' : Mem),
        (j + 1 < total ∧
          evalCond env' m' c = .ok true ∧
          I (j + 1) env' m' ∧
          SRunN ⟨envj, mj, p, rt, body, .loop c body k⟩ nj
            (.step ⟨env', m', p, rt, body, .loop c body k⟩)) ∨
        (j + 1 = total ∧
          evalCond env' m' c = .ok false ∧
          I total env' m' ∧
          ∃ o : SOutcome,
            SResume env' m' p rt k o ∧
            SRunN ⟨envj, mj, p, rt, body, .loop c body k⟩ nj o))
    (j : Nat) (hj : j < total) {env : Env} {m : Mem} (hI : I j env m) :
    ∃ (n : Nat) (envN : Env) (mN : Mem) (o : SOutcome),
      I total envN mN ∧ evalCond envN mN c = .ok false ∧
      SResume envN mN p rt k o ∧
      SRunN ⟨env, m, p, rt, body, .loop c body k⟩ n o := by
  have key : ∀ (rem : Nat) (j : Nat) (env : Env) (m : Mem),
      total - j = rem → j < total → I j env m →
      ∃ (n : Nat) (envN : Env) (mN : Mem) (o : SOutcome),
        I total envN mN ∧ evalCond envN mN c = .ok false ∧
        SResume envN mN p rt k o ∧
        SRunN ⟨env, m, p, rt, body, .loop c body k⟩ n o := by
    intro rem
    induction rem using Nat.strongRecOn with
    | ind rem ih =>
        intro j env m hrem hj hIj
        obtain ⟨nj, env', m', hbranch⟩ := hstep j env m hj hIj
        rcases hbranch with ⟨hjlt, hcond, hI', hrun⟩ | ⟨heq, hcond, hIN, o, hres, hrun⟩
        · have hrem' : total - (j + 1) < rem := by omega
          obtain ⟨n', envN, mN, o, hIt, hcondN, hresN, hrun'⟩ :=
            ih (total - (j + 1)) hrem' (j + 1) env' m' rfl hjlt hI'
          exact ⟨nj + n', envN, mN, o, hIt, hcondN, hresN,
            sRunN_append hrun hrun'⟩
        · exact ⟨nj, env', m', o, hIN, hcond, hres, hrun⟩
  exact key (total - j) j env m rfl hj hI

/-- A loop run for a positive iteration count: from the loop state with a true
condition and invariant `I 0`, the counted rule runs `total` body iterations
and returns the final invariant state, the false loop condition, the resumed
continuation outcome and the complete run. -/
theorem sRunN_loop_counted {p : Program} {rt : STy} {c : SExpr}
    {body : SStmt} {k : SCont}
    (I : Nat → Env → Mem → Prop) {total : Nat} (hpos : 0 < total)
    {env0 : Env} {m0 : Mem}
    (hcond0 : evalCond env0 m0 c = .ok true)
    (h0 : I 0 env0 m0)
    (hstep : ∀ (j : Nat) (envj : Env) (mj : Mem), j < total → I j envj mj →
      ∃ (nj : Nat) (env' : Env) (m' : Mem),
        (j + 1 < total ∧
          evalCond env' m' c = .ok true ∧
          I (j + 1) env' m' ∧
          SRunN ⟨envj, mj, p, rt, body, .loop c body k⟩ nj
            (.step ⟨env', m', p, rt, body, .loop c body k⟩)) ∨
        (j + 1 = total ∧
          evalCond env' m' c = .ok false ∧
          I total env' m' ∧
          ∃ o : SOutcome,
            SResume env' m' p rt k o ∧
            SRunN ⟨envj, mj, p, rt, body, .loop c body k⟩ nj o)) :
    ∃ (n : Nat) (envN : Env) (mN : Mem) (o : SOutcome),
      I total envN mN ∧ evalCond envN mN c = .ok false ∧
      SResume envN mN p rt k o ∧
      SRunN ⟨env0, m0, p, rt, .loop c body, k⟩ n o := by
  obtain ⟨n', envN, mN, o, hIt, hcondN, hresN, hrun⟩ :=
    sRunN_loop_iterations_from I total hstep 0 hpos h0
  exact ⟨n' + 1, envN, mN, o, hIt, hcondN, hresN,
    SRunN.step (sStep_loop_true hcond0) hrun⟩

/-- A loop whose initial condition is false exits immediately through its
continuation. -/
theorem sRunN_loop_exit {env : Env} {m : Mem} {p : Program} {rt : STy}
    {c : SExpr} {body : SStmt} {k : SCont} {o : SOutcome}
    (hc : evalCond env m c = .ok false) (hk : SResume env m p rt k o) :
    ∃ n : Nat, SRunN ⟨env, m, p, rt, .loop c body, k⟩ n o := by
  have hstep : SStep ⟨env, m, p, rt, .loop c body, k⟩ o := sStep_loop_false hc hk
  cases o with
  | step s' => exact ⟨1, SRunN.step hstep (SRunN.zero s')⟩
  | ret v m' => exact ⟨1, SRunN.ret hstep⟩
  | fault f => exact ⟨1, SRunN.fault hstep⟩

end Sealean.C.Source
