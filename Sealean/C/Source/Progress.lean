/-
Reachability, progress and classification over the source semantics.

A state is an admitted entry when its program passes the generic checker and
its state is the initial state of the named function. A syntactic
return-safety invariant, implied by typing, excludes the single no-step shape
`.ret none` at a non-`void` return type, so every reachable state of an
admitted entry is terminal or has a continuing `SStep` successor. The stuck,
faulting, returning and diverging verdicts are classified over an arbitrary
`SState`, with distinct witnesses built from ordinary programs.
-/

import Sealean.C.Source.Compose

namespace Sealean.C.Source

/-! ## Return safety, admission and reachability -/

def StmtRetSafe (rt : STy) : SStmt → Prop
  | .skip => True
  | .seq a b => StmtRetSafe rt a ∧ StmtRetSafe rt b
  | .decl _ _ _ => True
  | .declCell _ _ => True
  | .declArray _ _ _ _ => True
  | .block body => StmtRetSafe rt body
  | .assign _ _ => True
  | .ite _ t e => StmtRetSafe rt t ∧ StmtRetSafe rt e
  | .loop _ body => StmtRetSafe rt body
  | .ret none => rt = .void
  | .ret (some _) => True
  | .call _ _ _ => True
  | .externCall _ _ _ => True

inductive ContRetSafe (p : Program) : STy → SCont → Prop where
  | stop : ContRetSafe p rt .stop
  | seq {rt b k} : StmtRetSafe rt b → ContRetSafe p rt k →
      ContRetSafe p rt (.seq b k)
  | loop {rt c body k} : StmtRetSafe rt body → ContRetSafe p rt k →
      ContRetSafe p rt (.loop c body k)
  | frame {rt env dest retTy' k} : ContRetSafe p retTy' k →
      ContRetSafe p rt (.frame env dest retTy' k)

def AdmittedEntryState (entry : String) (s : SState) : Prop :=
  ∃ (f : SFunc) (args : List Val) (m : Mem),
    checkProgram s.prog = true ∧ s.prog.lookup entry = some f ∧
      s = initState f s.prog args m

def StateSafe (s : SState) : Prop :=
  ProgramTyping s.prog ∧ StmtRetSafe s.retTy s.stmt ∧
    ContRetSafe s.prog s.retTy s.k

inductive Reach (s0 : SState) : SState → Prop where
  | refl : Reach s0 s0
  | tail {s s'} : Reach s0 s → SStep s (.step s') → Reach s0 s'

def StuckState (s : SState) : Prop := ¬ ∃ o, SStep s o

def ReturningState (s : SState) : Prop := ∃ v m, SHaltsTo s (.ret v m)

def FaultingState (s : SState) : Prop := ∃ f, SHaltsTo s (.fault f)

def DivergingState (s : SState) : Prop := SDiverges s

def TerminalState (s : SState) : Prop := (∃ v m, SStep s (.ret v m)) ∨ (∃ f, SStep s (.fault f))

/-! ## Typing implies return safety -/

theorem stmtTyping_retSafe {L : LayoutRegistry} {p : Program} {rt : STy} {Γ Γ' : EnvT} {stmt : SStmt} (h : StmtTypingWith L p rt Γ stmt Γ') : StmtRetSafe rt stmt := by
  induction h with
  | skip => trivial
  | seq _ _ iha ihb => exact ⟨iha, ihb⟩
  | decl _ _ _ => trivial
  | declCell _ => trivial
  | declArray _ _ _ _ => trivial
  | block _ _ ih => exact ih
  | assign _ _ _ => trivial
  | ite _ _ _ _ iht ihe => exact ⟨iht, ihe⟩
  | loop _ _ _ ih => exact ih
  | retNone h => exact h
  | retSome _ _ => trivial
  | callNone _ _ => trivial
  | callSome _ _ _ _ => trivial
  | externNone _ _ => trivial
  | externSome _ _ _ _ => trivial

theorem funcTyping_retSafe {L : LayoutRegistry} {p : Program} {f : SFunc} (h : FuncTypingWith L p f) : StmtRetSafe f.ret f.body := by
  cases h with
  | mk hb => exact stmtTyping_retSafe hb

theorem programTyping_retSafe {p : Program} (h : ProgramTyping p) : ∀ f ∈ p.funcs, StmtRetSafe f.ret f.body := by
  cases h with
  | mk hf => intro f hm; exact funcTyping_retSafe (hf f hm)

theorem programTyping_lookup_retSafe {p : Program} {fname : String} {fn : SFunc} (hp : ProgramTyping p) (hfn : p.lookup fname = some fn) : StmtRetSafe fn.ret fn.body := by
  exact programTyping_retSafe hp fn (List.mem_of_find?_eq_some hfn)

theorem initState_stateSafe {p : Program} {entry : String} {f : SFunc} {args : List Val} {m : Mem} (hp : ProgramTyping p) (hfn : p.lookup entry = some f) : StateSafe (initState f p args m) := by
  refine ⟨hp, programTyping_lookup_retSafe hp hfn, ContRetSafe.stop⟩

theorem admittedEntry_stateSafe {entry : String} {s : SState} (hadm : AdmittedEntryState entry s) : StateSafe s := by
  rcases hadm with ⟨f, args, m, hcheck, hfn, hs⟩
  rcases s with ⟨env, mem, p, retTy, stmt, k⟩
  simp only [initState] at hs
  cases hs
  have hp : ProgramTyping p := checkProgram_sound p hcheck
  simpa [initState] using initState_stateSafe hp hfn

/-! ## Resumption and step preservation -/

theorem SResume_safe {p : Program} {rt : STy} {k : SCont} : ∀ {env : Env} {m : Mem} {o : SOutcome}, SResume env m p rt k o → ContRetSafe p rt k → (∃ f, o = .fault f) ∨ ∃ s', o = .step s' ∧ s'.prog = p ∧ StmtRetSafe s'.retTy s'.stmt ∧ ContRetSafe p s'.retTy s'.k := by
  induction k with
  | stop =>
      intro env m o h hk
      cases h
      exact .inl ⟨.fellOffEnd, rfl⟩
  | seq b k ih =>
      intro env m o h hk
      cases h with
      | seq =>
          cases hk with
          | seq hb hk' => exact .inr ⟨_, rfl, rfl, hb, hk'⟩
  | loop c body k ih =>
      intro env m o h hk
      cases hk with
      | loop hb hk' =>
          cases h with
          | loopTrue hc => exact .inr ⟨_, rfl, rfl, hb, ContRetSafe.loop hb hk'⟩
          | loopFalse hc hres => exact ih hres hk'
          | loopFault hc => exact .inl ⟨_, rfl⟩
  | frame env' dest retTy' k ih =>
      intro env m o h hk
      cases h
      exact .inl ⟨.fellOffEnd, rfl⟩

theorem SResumeRet_safe {p : Program} {rt : STy} {k : SCont} : ∀ {env : Env} {m : Mem} {v : Val} {o : SOutcome}, SResumeRet env m p rt k v o → ContRetSafe p rt k → (∃ v' m', o = .ret v' m') ∨ (∃ f, o = .fault f) ∨ ∃ s', o = .step s' ∧ s'.prog = p ∧ StmtRetSafe s'.retTy s'.stmt ∧ ContRetSafe p s'.retTy s'.k := by
  induction k with
  | stop =>
      intro env m v o h hk
      cases h
      exact .inl ⟨_, _, rfl⟩
  | seq b k ih =>
      intro env m v o h hk
      cases h with
      | seq hres =>
          cases hk with
          | seq hb hk' => exact ih hres hk'
  | loop c body k ih =>
      intro env m v o h hk
      cases h with
      | loop hres =>
          cases hk with
          | loop hb hk' => exact ih hres hk'
  | frame env' dest retTy' k ih =>
      intro env m v o h hk
      cases hk with
      | frame hk' =>
          cases dest with
          | none =>
              cases h with
              | frameNone hres =>
                  rcases SResume_safe hres hk' with ⟨f, hf⟩ | ⟨s', hs', hp', hst', hk''⟩
                  · exact Or.inr (Or.inl ⟨f, hf⟩)
                  · exact Or.inr (Or.inr ⟨s', hs', hp', hst', hk''⟩)
          | some xt =>
              obtain ⟨x, t⟩ := xt
              cases h with
              | frameSome hc hres =>
                  rcases SResume_safe hres hk' with ⟨f, hf⟩ | ⟨s', hs', hp', hst', hk''⟩
                  · exact Or.inr (Or.inl ⟨f, hf⟩)
                  · exact Or.inr (Or.inr ⟨s', hs', hp', hst', hk''⟩)
              | frameCastFault hc => exact Or.inr (Or.inl ⟨_, rfl⟩)

theorem resume_step_stateSafe {p : Program} {rt : STy} {k : SCont} {env : Env} {m : Mem} {s' : SState} (hprog : ProgramTyping p) (hk : ContRetSafe p rt k) (h : SResume env m p rt k (.step s')) : StateSafe s' := by
  rcases SResume_safe h hk with ⟨f, hf⟩ | ⟨s0, heq, hp0, hst, hk0⟩
  · cases hf
  · injection heq with heq
    subst heq
    refine ⟨?_, hst, ?_⟩
    · rw [hp0]; exact hprog
    · rw [hp0]; exact hk0

theorem resumeRet_step_stateSafe {p : Program} {rt : STy} {k : SCont} {env : Env} {m : Mem} {v : Val} {s' : SState} (hprog : ProgramTyping p) (hk : ContRetSafe p rt k) (h : SResumeRet env m p rt k v (.step s')) : StateSafe s' := by
  rcases SResumeRet_safe h hk with ⟨v', m', hv⟩ | ⟨f, hf⟩ |
      ⟨s0, heq, hp0, hst, hk0⟩
  · cases hv
  · cases hf
  · injection heq with heq
    subst heq
    refine ⟨?_, hst, ?_⟩
    · rw [hp0]; exact hprog
    · rw [hp0]; exact hk0

theorem loopEnter_step_stateSafe {env : Env} {m : Mem} {p : Program} {rt : STy} {c : SExpr} {body : SStmt} {k : SCont} {s' : SState} (hprog : ProgramTyping p) (hst : StmtRetSafe rt (.loop c body)) (hk : ContRetSafe p rt k) (hres : SResume env m p rt (.loop c body k) (.step s')) : StateSafe s' := by
  have hb : StmtRetSafe rt body := hst
  exact resume_step_stateSafe (p := p) (rt := rt) (k := .loop c body k)
    hprog (ContRetSafe.loop (body := body) hb hk) hres

theorem SStep_safe {s s' : SState} (hs : StateSafe s) (h : SStep s (.step s')) : StateSafe s' := by
  rcases s with ⟨env, m, p, retTy, stmt, k⟩
  rcases hs with ⟨hprog, hst, hk⟩
  cases h with
  | skipStep hres =>
      exact resume_step_stateSafe (p := p) hprog hk hres
  | seqStep =>
      exact ⟨hprog, hst.1, ContRetSafe.seq hst.2 hk⟩
  | blockStep =>
      exact ⟨hprog, hst, hk⟩
  | declOk he hc hres =>
      exact resume_step_stateSafe (p := p) hprog hk hres
  | declCell ha hres =>
      exact resume_step_stateSafe (p := p) hprog hk hres
  | declArrayOk hx hres =>
      exact resume_step_stateSafe (p := p) hprog hk hres
  | assignLocal he hc hres =>
      exact resume_step_stateSafe (p := p) hprog hk hres
  | assignHeap he hs hres =>
      exact resume_step_stateSafe (p := p) hprog hk hres
  | iteTrue hc =>
      exact ⟨hprog, hst.1, hk⟩
  | iteFalse hc =>
      exact ⟨hprog, hst.2, hk⟩
  | loopEnter hres =>
      exact loopEnter_step_stateSafe hprog hst hk hres
  | retNone hrt hres =>
      exact resumeRet_step_stateSafe (p := p) hprog hk hres
  | retSome he hc hres =>
      exact resumeRet_step_stateSafe (p := p) hprog hk hres
  | call hfn hargs =>
      exact ⟨hprog, programTyping_lookup_retSafe hprog hfn,
        ContRetSafe.frame hk⟩
  | externOk hsig hx hb hres =>
      exact resume_step_stateSafe (p := p) hprog hk hres

/-! ## Stuck shape and progress -/

theorem stuck_shape {s : SState} (hs : StuckState s) : s.stmt = .ret none ∧ s.retTy ≠ .void := by
  have h : sStepFun s = none := (sStepFun_none_iff s).2 hs
  obtain ⟨env, m, p, retTy, stmt, k⟩ := s
  cases stmt with
  | skip =>
      simp only [sStepFun] at h; simp at h
  | seq a b =>
      simp only [sStepFun] at h; simp at h
  | block body =>
      simp only [sStepFun] at h; simp at h
  | decl x t e =>
      simp only [sStepFun] at h
      cases he : evalExpr env m e with
      | error f => simp only [he] at h; cases h
      | ok v =>
          cases hc : castVal e.ty t v with
          | error f => simp only [he, hc] at h; cases h
          | ok v' => simp only [he, hc] at h; cases h
  | declCell x t =>
      simp only [sStepFun] at h; simp at h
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
      simp only [sStepFun] at h; simp at h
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

theorem stuck_of_retNone {s : SState} (hstmt : s.stmt = .ret none) (hrt : s.retTy ≠ .void) : StuckState s := by
  intro h
  rcases h with ⟨o, ho⟩
  have hsome : sStepFun s = some o := (SStep_iff_sStepFun s o).1 ho
  have hnone : sStepFun s = none := by
    simp [sStepFun, hstmt, hrt]
  rw [hnone] at hsome
  cases hsome

theorem safe_has_step {s : SState} (hs : StateSafe s) : ∃ o, SStep s o := by
  rcases hs with ⟨hprog, hst, hk⟩
  cases hstep : sStepFun s with
  | some o => exact ⟨o, (SStep_iff_sStepFun s o).2 hstep⟩
  | none =>
      have hstuck : StuckState s := (sStepFun_none_iff s).1 hstep
      obtain ⟨hstmt, hrt⟩ := stuck_shape hstuck
      have hvoid : s.retTy = .void := by
        rw [hstmt] at hst
        simpa [StmtRetSafe] using hst
      exact absurd hvoid hrt

theorem safe_terminal_or_step {s : SState} (hs : StateSafe s) : TerminalState s ∨ ∃ s', SStep s (.step s') := by
  obtain ⟨o, ho⟩ := safe_has_step hs
  unfold TerminalState
  cases o with
  | ret v m => exact Or.inl (Or.inl ⟨v, m, ho⟩)
  | fault f => exact Or.inl (Or.inr ⟨f, ho⟩)
  | step s' => exact Or.inr ⟨s', ho⟩

theorem reach_stateSafe {s0 : SState} (h0 : StateSafe s0) : ∀ {s : SState}, Reach s0 s → StateSafe s := by
  intro s hr
  induction hr with
  | refl => exact h0
  | tail hr h ih => exact SStep_safe ih h

theorem reachable_progress {s0 : SState} (h0 : StateSafe s0) {s : SState} (hr : Reach s0 s) : TerminalState s ∨ ∃ s', SStep s (.step s') := by
  exact safe_terminal_or_step (reach_stateSafe h0 hr)

theorem reachable_step_closed {s0 s s' : SState} (hr : Reach s0 s) (h : SStep s (.step s')) : Reach s0 s' := by
  exact Reach.tail hr h

/-! ## Call and return boundaries -/

theorem call_step_stateSafe {env : Env} {m : Mem} {p : Program} {retTy : STy} {fname : String} {args : List SExpr} {dest : Option (VarName × STy)} {fn : SFunc} {vs : List Val} {k : SCont} (hprog : ProgramTyping p) (hfn : p.lookup fname = some fn) (hk : ContRetSafe p retTy k) : StateSafe (⟨bindParams fn.params vs, m, p, fn.ret, fn.body, .frame env dest retTy k⟩ : SState) := by
  exact ⟨hprog, programTyping_lookup_retSafe hprog hfn, ContRetSafe.frame hk⟩

theorem return_step_stateSafe {env : Env} {m : Mem} {p : Program} {retTy : STy} {k : SCont} {v : Val} {s' : SState} (hprog : ProgramTyping p) (hk : ContRetSafe p retTy k) (h : SResumeRet env m p retTy k v (.step s')) : StateSafe s' := by
  exact resumeRet_step_stateSafe hprog hk h

theorem admittedEntry_progress {entry : String} {s0 : SState} (hadm : AdmittedEntryState entry s0) {s : SState} (hr : Reach s0 s) : TerminalState s ∨ ∃ s', SStep s (.step s') := by
  exact reachable_progress (admittedEntry_stateSafe hadm) hr

theorem admittedEntry_not_stuck {entry : String} {s0 : SState} (hadm : AdmittedEntryState entry s0) {s : SState} (hr : Reach s0 s) : ¬ StuckState s := by
  intro hst
  obtain ⟨o, ho⟩ := safe_has_step (reach_stateSafe (admittedEntry_stateSafe hadm) hr)
  exact hst ⟨o, ho⟩

/-! ## Classification of halting, stuck and diverging states -/

theorem no_step_SRunN {s : SState} (hstuck : StuckState s) {n : Nat} {o : SOutcome} (hr : SRunN s n o) : o = .step s := by
  induction hr with
  | zero => rfl
  | ret h => exact absurd ⟨_, h⟩ hstuck
  | fault h => exact absurd ⟨_, h⟩ hstuck
  | step h _ => exact absurd ⟨_, h⟩ hstuck

theorem stuck_not_halts {s : SState} (hs : StuckState s) : ¬ ReturningState s ∧ ¬ FaultingState s := by
  constructor
  · rintro ⟨v, m, hr⟩
    cases hr with
    | ret hrun =>
        have h := no_step_SRunN hs hrun
        cases h
  · rintro ⟨f, hr⟩
    cases hr with
    | fault hrun =>
        have h := no_step_SRunN hs hrun
        cases h

theorem stuck_not_diverges {s : SState} (hs : StuckState s) : ¬ DivergingState s := by
  intro hd
  rcases hd 0 with ⟨s', hrun⟩
  cases hrun with
  | step h _ => exact hs ⟨_, h⟩

theorem halting_not_diverging {s : SState} {o : SOutcome} (h : SHaltsTo s o) : ¬ DivergingState s := by
  exact fun hd => SDiverges_not_halts hd h

theorem SHaltsTo_exists_step {s : SState} {o : SOutcome} (h : SHaltsTo s o) : ∃ o', SStep s o' := by
  cases h with
  | ret hrun =>
      cases hrun with
      | ret h => exact ⟨_, h⟩
      | step h _ => exact ⟨_, h⟩
  | fault hrun =>
      cases hrun with
      | fault h => exact ⟨_, h⟩
      | step h _ => exact ⟨_, h⟩

theorem returning_not_stuck {s : SState} (hr : ReturningState s) : ¬ StuckState s := by
  rcases hr with ⟨v, m, h⟩
  rcases SHaltsTo_exists_step h with ⟨o, hs⟩
  intro hst
  exact hst ⟨o, hs⟩

theorem faulting_not_stuck {s : SState} (hf : FaultingState s) : ¬ StuckState s := by
  rcases hf with ⟨f, h⟩
  rcases SHaltsTo_exists_step h with ⟨o, hs⟩
  intro hst
  exact hst ⟨o, hs⟩

theorem diverging_not_stuck {s : SState} (hd : DivergingState s) : ¬ StuckState s := by
  intro hs
  rcases hd 0 with ⟨s', hrun⟩
  cases hrun with
  | step h _ => exact hs ⟨_, h⟩

theorem returning_not_diverging {s : SState} (hr : ReturningState s) : ¬ DivergingState s := by
  rcases hr with ⟨v, m, h⟩
  exact halting_not_diverging h

theorem faulting_not_diverging {s : SState} (hf : FaultingState s) : ¬ DivergingState s := by
  rcases hf with ⟨f, h⟩
  exact halting_not_diverging h

theorem returning_not_faulting {s : SState} (hr : ReturningState s) : ¬ FaultingState s := by
  rintro ⟨f, hf⟩
  rcases hr with ⟨v, m, hv⟩
  have heq := SHaltsTo_deterministic hv hf
  cases heq

theorem faulting_not_returning {s : SState} (hf : FaultingState s) : ¬ ReturningState s := by
  intro hr
  exact returning_not_faulting hr hf

/-! ## Stuck witness -/

def stuckFunc : SFunc where
  name := "stuck"
  ret := .u64
  params := []
  body := .ret none

def stuckProg : Program := { funcs := [stuckFunc] }

def stuckState : SState := initState stuckFunc stuckProg [] Mem.empty

theorem stuckState_stuck : StuckState stuckState := by
  unfold StuckState
  rw [← sStepFun_none_iff]
  simp [sStepFun, stuckState, initState, stuckFunc]

theorem stuckState_not_halts : ¬ ReturningState stuckState ∧ ¬ FaultingState stuckState := by
  exact stuck_not_halts stuckState_stuck

theorem stuckState_not_diverges : ¬ DivergingState stuckState := by
  exact stuck_not_diverges stuckState_stuck

theorem stuckState_not_admitted : ¬ AdmittedEntryState "stuck" stuckState := by
  rintro ⟨f, args, m, hcheck, hfn, hs⟩
  have hcf : checkProgram stuckProg = false := by decide
  have hprog : stuckState.prog = stuckProg := rfl
  rw [hprog] at hcheck
  rw [hcf] at hcheck
  cases hcheck

/-! ## Reachable-stuck control -/

def callStuckFunc : SFunc where
  name := "caller"
  ret := .u64
  params := []
  body := .call "stuck" [] none

def callStuckProg : Program := { funcs := [callStuckFunc, stuckFunc] }

def callStuckInit : SState := initState callStuckFunc callStuckProg [] Mem.empty

def callStuckReached : SState := ⟨bindParams [] [], Mem.empty, callStuckProg, .u64, .ret none, .frame (fun _ => none) none .u64 .stop⟩

theorem callStuck_step : SStep callStuckInit (.step callStuckReached) := by
  have hargs : evalArgs (bindParams [] []) Mem.empty [] [] = .ok [] := by rfl
  have hlookup : callStuckProg.lookup "stuck" = some stuckFunc := by decide
  have hcall := SStep.call (env := bindParams [] []) (m := Mem.empty)
    (p := callStuckProg) (retTy := .u64) (fname := "stuck") (args := [])
    (dest := none) (fn := stuckFunc) (vs := []) (k := .stop) hlookup hargs
  simpa [callStuckInit, initState, callStuckReached, callStuckFunc, stuckFunc,
    bindParams] using hcall

theorem callStuckReached_stuck : StuckState callStuckReached := by
  unfold StuckState
  rw [← sStepFun_none_iff]
  simp [sStepFun, callStuckReached]

theorem callStuck_reachable_stuck : Reach callStuckInit callStuckReached := by
  exact Reach.tail Reach.refl callStuck_step

theorem callStuck_unadmitted : checkProgram callStuckProg = false := by
  decide

/-! ## Witness programs and verdicts -/

theorem spinProg_check : checkProgram spinProg = true := by
  decide

theorem spin_admitted : AdmittedEntryState "spin" (initState spinFunc spinProg [] Mem.empty) := by
  refine ⟨spinFunc, [], Mem.empty, spinProg_check, ?_, rfl⟩
  decide

theorem spinState_diverges : DivergingState (initState spinFunc spinProg [] Mem.empty) := by
  exact spin_diverges

theorem spinState_not_halts : ¬ ReturningState (initState spinFunc spinProg [] Mem.empty) ∧ ¬ FaultingState (initState spinFunc spinProg [] Mem.empty) := by
  constructor
  · rintro ⟨v, m, h⟩; exact spin_not_halts h
  · rintro ⟨f, h⟩; exact spin_not_halts h

theorem twoStmt_returning : ReturningState (initState twoStmtFunc twoStmtProg [] Mem.empty) := by
  exact ⟨.int 1, Mem.empty, source_step_inhabited.1⟩

theorem unresolved_faulting : FaultingState (initState unresolvedFunc unresolvedProg [] Mem.empty) := by
  exact ⟨.unboundVariable, source_step_inhabited.2⟩

theorem unresolved_not_returning : ¬ ReturningState (initState unresolvedFunc unresolvedProg [] Mem.empty) := by
  exact faulting_not_returning unresolved_faulting

theorem twoStmt_not_faulting : ¬ FaultingState (initState twoStmtFunc twoStmtProg [] Mem.empty) := by
  exact returning_not_faulting twoStmt_returning

theorem four_witnesses_distinct : StuckState stuckState ∧ FaultingState (initState unresolvedFunc unresolvedProg [] Mem.empty) ∧ ReturningState (initState twoStmtFunc twoStmtProg [] Mem.empty) ∧ DivergingState (initState spinFunc spinProg [] Mem.empty) := by
  exact ⟨stuckState_stuck, unresolved_faulting, twoStmt_returning, spinState_diverges⟩

theorem twoStmtProg_check : checkProgram twoStmtProg = true := by
  decide

theorem twoStmtProg_not_wellFormed : wellFormed twoStmtProg = false := by
  decide

theorem spinProg_not_wellFormed : wellFormed spinProg = false := by
  decide

theorem unresolvedProg_not_check : checkProgram unresolvedProg = false := by
  decide

theorem returnState_admitted : AdmittedEntryState "twoStmt" (initState twoStmtFunc twoStmtProg [] Mem.empty) := by
  refine ⟨twoStmtFunc, [], Mem.empty, twoStmtProg_check, ?_, rfl⟩
  decide

theorem faultState_not_admitted : ¬ AdmittedEntryState "unresolved" (initState unresolvedFunc unresolvedProg [] Mem.empty) := by
  rintro ⟨f, args, m, hcheck, hfn, hs⟩
  have hprog : (initState unresolvedFunc unresolvedProg [] Mem.empty).prog =
      unresolvedProg := rfl
  rw [hprog] at hcheck
  rw [unresolvedProg_not_check] at hcheck
  cases hcheck

theorem four_witnesses_pairwise_distinct :
    (StuckState stuckState ∧ ¬ ReturningState stuckState ∧
      ¬ FaultingState stuckState ∧ ¬ DivergingState stuckState) ∧
    (FaultingState (initState unresolvedFunc unresolvedProg [] Mem.empty) ∧
      ¬ ReturningState (initState unresolvedFunc unresolvedProg [] Mem.empty) ∧
      ¬ StuckState (initState unresolvedFunc unresolvedProg [] Mem.empty) ∧
      ¬ DivergingState (initState unresolvedFunc unresolvedProg [] Mem.empty)) ∧
    (ReturningState (initState twoStmtFunc twoStmtProg [] Mem.empty) ∧
      ¬ FaultingState (initState twoStmtFunc twoStmtProg [] Mem.empty) ∧
      ¬ StuckState (initState twoStmtFunc twoStmtProg [] Mem.empty) ∧
      ¬ DivergingState (initState twoStmtFunc twoStmtProg [] Mem.empty)) ∧
    (DivergingState (initState spinFunc spinProg [] Mem.empty) ∧
      ¬ ReturningState (initState spinFunc spinProg [] Mem.empty) ∧
      ¬ FaultingState (initState spinFunc spinProg [] Mem.empty) ∧
      ¬ StuckState (initState spinFunc spinProg [] Mem.empty)) := by
  refine ⟨⟨stuckState_stuck, stuckState_not_halts.1, stuckState_not_halts.2,
    stuckState_not_diverges⟩, ?_, ?_, ?_⟩
  · refine ⟨unresolved_faulting, unresolved_not_returning,
      faulting_not_stuck unresolved_faulting,
      faulting_not_diverging unresolved_faulting⟩
  · refine ⟨twoStmt_returning, twoStmt_not_faulting,
      returning_not_stuck twoStmt_returning,
      returning_not_diverging twoStmt_returning⟩
  · refine ⟨spinState_diverges, spinState_not_halts.1, spinState_not_halts.2,
      diverging_not_stuck spinState_diverges⟩

end Sealean.C.Source
