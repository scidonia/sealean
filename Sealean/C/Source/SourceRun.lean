/-
The JSON-free source-run contract shared by the shipped JSON theorem and the
external single-thread composition: a source run's result and the relational
run predicates over it.

The source semantics and the model share their value and memory layer
(`Sealean.Val`, `Sealean.Mem`), so a `SourceResult` is the model's value and
heap.
-/

import Sealean.C.Source.Program
import Sealean.C.Source.Exec

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Sealean.C.Source

/-- A source run's result: the returned value and the final heap. The source
semantics and the model share both layers, so this is also the model's
`(value, heap)` pair. -/
structure SourceResult where
  v : Val
  mem : Mem

/-- Some run of the named entry returns `r`. -/
def CReturns (p : Program) (entry : String) (args : List Val) (m : Mem)
    (r : SourceResult) : Prop :=
  ∃ f, Program.lookup p entry = some f ∧
    SHaltsTo (initState f p args m) (.ret r.v r.mem)

/-- Some run of the named entry faults with `fl`. -/
def CFaults (p : Program) (entry : String) (args : List Val) (m : Mem)
    (fl : Fault) : Prop :=
  ∃ f, Program.lookup p entry = some f ∧
    SHaltsTo (initState f p args m) (.fault fl)

/-- Every maximal run of the named entry returns `r`: existence, terminal
uniqueness, fault freedom, and no divergence. -/
def AllMaximalSourceRunsReturn (p : Program) (entry : String) (args : List Val)
    (m : Mem) (r : SourceResult) : Prop :=
  ∃ f, Program.lookup p entry = some f ∧
    SHaltsTo (initState f p args m) (.ret r.v r.mem) ∧
      (∀ v' m', SHaltsTo (initState f p args m) (.ret v' m') →
        v' = r.v ∧ m' = r.mem) ∧
      (∀ fl, ¬ SHaltsTo (initState f p args m) (.fault fl)) ∧
      ¬ SDiverges (initState f p args m)

/-! ## Registry-aware sequential source runs

`SStepWith` has, at a resolved opaque call with a bindable postcondition
witness, both the witness step and the refusal fault derivable. The
admissible-step predicate `CallStepAdmissible` excludes that refusal only
where a concrete bindable witness exists, so a helper that calls an opaque
primitive has a fault-free run vocabulary while legacy states and failing-bind
or precondition-false states keep the registry-aware steps unchanged. A call
whose contract declares the non-returning outcome on its evaluated,
precondition-satisfying arguments admits no outcome at all, for both opaque and
modeled-partial entries; a modeled-partial returning transition remains
admissible. -/

/-- At a resolved `.externCall` state whose arguments evaluate: an opaque call
whose contract declares the current arguments non-returning admits no outcome;
otherwise it admits an outcome exactly when either a bindable postcondition
witness resumes to it or no bindable witness exists. A modeled-partial call
whose contract declares the current arguments non-returning admits no outcome;
otherwise it imposes no restriction. Other states impose no restriction. -/
def CallStepAdmissible (R : ExternRegistry) (s : SState) (o : SOutcome) : Prop :=
  match s.stmt with
  | .externCall name args dest =>
      match resolveTypedCall R name with
      | .ok (ps, ret) =>
          match R.lookup name with
          | some e =>
              match e with
              | .opaque c _ _ =>
                  match evalLibArgs s.env s.mem args ps with
                  | .ok vs =>
                      ¬ (c.pre vs s.mem = true ∧ c.aborts vs s.mem) ∧
                        ((∃ v m' env', c.pre vs s.mem = true ∧
                            c.post vs s.mem v m' ∧
                            externBind s.env dest ret v = .ok env' ∧
                            SResume env' m' s.prog s.retTy s.k o) ∨
                          (¬ ∃ v m' env', c.pre vs s.mem = true ∧
                            c.post vs s.mem v m' ∧
                            externBind s.env dest ret v = .ok env'))
                  | .error _ => True
              | .modeledPartial c _ _ _ =>
                  match evalLibArgs s.env s.mem args ps with
                  | .ok vs => ¬ (c.pre vs s.mem = true ∧ c.aborts vs s.mem)
                  | .error _ => True
              | .modeled _ _ _ _ => True
          | none => True
      | .error _ => True
  | _ => True

/-- A state at a resolved opaque or modeled-partial extern call whose contract
declares its non-returning outcome on precondition-satisfying evaluated args. -/
def NonReturningCall (R : ExternRegistry) (s : SState) : Prop :=
  match s.stmt with
  | .externCall name args _ =>
      match resolveTypedCall R name with
      | .ok (ps, _) =>
          match R.lookup name with
          | some e =>
              match e with
              | .opaque c _ _ =>
                  match evalLibArgs s.env s.mem args ps with
                  | .ok vs => c.pre vs s.mem = true ∧ c.aborts vs s.mem
                  | .error _ => False
              | .modeledPartial c _ _ _ =>
                  match evalLibArgs s.env s.mem args ps with
                  | .ok vs => c.pre vs s.mem = true ∧ c.aborts vs s.mem
                  | .error _ => False
              | .modeled _ _ _ _ => False
          | none => False
      | .error _ => False
  | _ => False

/-- One admissible registry-aware step: a `SStepWith` step whose outcome
respects `CallStepAdmissible`. -/
def SStepAssumed (R : ExternRegistry) (s : SState) (o : SOutcome) : Prop :=
  SStepWith R s o ∧ CallStepAdmissible R s o

/-- Every admissible step projects to a registry-aware step. -/
theorem ssStepAssumed_of_step {R : ExternRegistry} {s : SState} {o : SOutcome}
    (h : SStepAssumed R s o) : SStepWith R s o :=
  h.1

/-- Every admissible step satisfies the call admissibility predicate. -/
theorem ssStepAssumed_admissible {R : ExternRegistry} {s : SState}
    {o : SOutcome} (h : SStepAssumed R s o) : CallStepAdmissible R s o :=
  h.2

/-- On a state whose statement is not an `.externCall`, call admissibility is
vacuous and the assumed step relation agrees with the registry-aware step
relation. -/
theorem ssStepAssumed_iff_sStepWith_of_not_externCall {R : ExternRegistry}
    {s : SState} {o : SOutcome}
    (h : ∀ name args dest, s.stmt ≠ .externCall name args dest) :
    SStepAssumed R s o ↔ SStepWith R s o := by
  constructor
  · exact ssStepAssumed_of_step
  · intro hs
    refine ⟨hs, ?_⟩
    rcases s with ⟨env, mem, prog, retTy, stmt, k⟩
    dsimp only [CallStepAdmissible]
    cases stmt with
    | externCall name args dest => exact False.elim (h name args dest rfl)
    | _ => trivial

/-- Some admissible run reaches a declared non-returning call state. -/
inductive SReachesNonReturningWith (R : ExternRegistry) : SState → Prop where
  | here {s : SState} (h : NonReturningCall R s) : SReachesNonReturningWith R s
  | step {s s' : SState} (h : SStepAssumed R s (.step s'))
      (ht : SReachesNonReturningWith R s') : SReachesNonReturningWith R s

/-- Some admissible run of the named entry reaches a declared non-returning call. -/
def AbortsWith (R : ExternRegistry) (p : Program) (entry : String)
    (args : List Val) (m : Mem) : Prop :=
  ∃ f, Program.lookup p entry = some f ∧
    SReachesNonReturningWith R (initState f p args m)

/-- At a resolved opaque `.externCall` state whose arguments evaluate, an
outcome is admissible exactly when the contract does not declare the current
arguments non-returning and either a bindable postcondition witness resumes to
it or no bindable witness exists. -/
theorem callStepAdmissible_opaque_iff {R : ExternRegistry} {env : Env}
    {m : Mem} {p : Program} {retTy : STy} {name : String} {args : List SExpr}
    {dest : Option (VarName × STy)} {ps : List LibParam} {ret : STy}
    {c : ExternContract} {id : AssumptionId} {h : c.trust = .assumed id}
    {vs : List Val} {k : SCont} {o : SOutcome}
    (hsig : resolveTypedCall R name = .ok (ps, ret))
    (hlookup : R.lookup name = some (.opaque c id h))
    (hargs : evalLibArgs env m args ps = .ok vs) :
    CallStepAdmissible R ⟨env, m, p, retTy, .externCall name args dest, k⟩ o ↔
      ¬ (c.pre vs m = true ∧ c.aborts vs m) ∧
        ((∃ v m' env', c.pre vs m = true ∧ c.post vs m v m' ∧
            externBind env dest ret v = .ok env' ∧
            SResume env' m' p retTy k o) ∨
          (¬ ∃ v m' env', c.pre vs m = true ∧ c.post vs m v m' ∧
            externBind env dest ret v = .ok env')) := by
  simp [CallStepAdmissible, hsig, hlookup, hargs]

/-- When a resolved opaque call has a bindable postcondition witness, any
admissible outcome is the resumption of that witness step. -/
theorem callStepAdmissible_opaque_witness {R : ExternRegistry} {env : Env}
    {m : Mem} {p : Program} {retTy : STy} {name : String} {args : List SExpr}
    {dest : Option (VarName × STy)} {ps : List LibParam} {ret : STy}
    {c : ExternContract} {id : AssumptionId} {h : c.trust = .assumed id}
    {vs : List Val} {k : SCont} {o : SOutcome}
    (hsig : resolveTypedCall R name = .ok (ps, ret))
    (hlookup : R.lookup name = some (.opaque c id h))
    (hargs : evalLibArgs env m args ps = .ok vs)
    (hbind : ∃ v m' env', c.pre vs m = true ∧ c.post vs m v m' ∧
      externBind env dest ret v = .ok env')
    (ho : CallStepAdmissible R
      ⟨env, m, p, retTy, .externCall name args dest, k⟩ o) :
    ∃ v m' env', c.pre vs m = true ∧ c.post vs m v m' ∧
      externBind env dest ret v = .ok env' ∧
      SResume env' m' p retTy k o := by
  rcases (callStepAdmissible_opaque_iff hsig hlookup hargs (o := o)).1 ho with ⟨_, h⟩
  rcases h with hw | hno
  · exact hw
  · exact False.elim (hno hbind)

/-- A resolved opaque call with a bindable witness and a resumption that
never faults in any bindable witness has no admissible fault step. -/
theorem no_fault_ssStepAssumed_of_opaque_witness {R : ExternRegistry}
    {env : Env} {m : Mem} {p : Program} {retTy : STy} {name : String}
    {args : List SExpr} {dest : Option (VarName × STy)} {ps : List LibParam}
    {ret : STy} {c : ExternContract} {id : AssumptionId}
    {h : c.trust = .assumed id} {vs : List Val} {k : SCont} {f : Fault}
    (hsig : resolveTypedCall R name = .ok (ps, ret))
    (hlookup : R.lookup name = some (.opaque c id h))
    (hargs : evalLibArgs env m args ps = .ok vs)
    (hbind : ∃ v m' env', c.pre vs m = true ∧ c.post vs m v m' ∧
      externBind env dest ret v = .ok env')
    (hres : ∀ v m' env', c.pre vs m = true → c.post vs m v m' →
      externBind env dest ret v = .ok env' →
      ¬ SResume env' m' p retTy k (.fault f)) :
    ¬ SStepAssumed R
      ⟨env, m, p, retTy, .externCall name args dest, k⟩ (.fault f) := by
  intro hstep
  obtain ⟨v, m', env', hpre, hpost, hb, hr⟩ :=
    callStepAdmissible_opaque_witness hsig hlookup hargs hbind
      (ssStepAssumed_admissible hstep)
  exact hres v m' env' hpre hpost hb hr

/-- An explicit opaque witness step with a successful bind and resumption is
an admissible step only when the contract does not declare that input
aborting. -/
theorem ssStepAssumed_of_externOpaque {R : ExternRegistry} {env : Env}
    {m : Mem} {p : Program} {retTy : STy} {name : String} {args : List SExpr}
    {ps : List LibParam} {ret : STy} {dest : Option (VarName × STy)}
    {vs : List Val} {m' : Mem} {r : Val} {env' : Env} {k : SCont}
    {o : SOutcome} {c : ExternContract} {id : AssumptionId}
    {h : c.trust = .assumed id}
    (hsig : resolveTypedCall R name = .ok (ps, ret))
    (hargs : evalLibArgs env m args ps = .ok vs)
    (hassumed : AssumedCall R name vs m r m')
    (hlookup : R.lookup name = some (.opaque c id h))
    (hnoab : ¬ (c.pre vs m = true ∧ c.aborts vs m))
    (hb : externBind env dest ret r = .ok env')
    (h : SResume env' m' p retTy k o) :
    SStepAssumed R ⟨env, m, p, retTy, .externCall name args dest, k⟩ o := by
  refine ⟨SStepWith.externOpaque hsig hargs hassumed hb h, ?_⟩
  cases hassumed with
  | mk hlookup' hpre hpost =>
      have hentry := Option.some.inj (hlookup.symm.trans hlookup')
      cases hentry
      rw [callStepAdmissible_opaque_iff hsig hlookup hargs (o := o)]
      exact ⟨hnoab, Or.inl ⟨r, m', env', hpre, hpost, hb, h⟩⟩

/-- A returning modeled-partial transition steps through the ordinary
`externOk` path and is admissible because the soundness proof certifies no
declared abort on the returning branch. -/
theorem ssStepAssumed_of_externModeledPartial {R : ExternRegistry} {env : Env} {m : Mem} {p : Program} {retTy : STy} {name : String} {args : List SExpr} {ps : List LibParam} {ret : STy} {dest : Option (VarName × STy)} {c : ExternContract} {h : c.trust = .modeled} {exec : List Val → Mem → Except Fault ExternRun} {sound : ∀ args m, c.pre args m = true → (exec args m = .ok .aborts ∧ c.aborts args m ∧ ¬ ∃ v m', c.post args m v m') ∨ (∃ v m', exec args m = .ok (.returns m' v) ∧ ¬ c.aborts args m ∧ c.post args m v m')} {vs : List Val} {m' : Mem} {r : Val} {env' : Env} {k : SCont} {o : SOutcome} (hsig : resolveTypedCall R name = .ok (ps, ret)) (hlookup : R.lookup name = some (.modeledPartial c h exec sound)) (hargs : evalLibArgs env m args ps = .ok vs) (hpre : c.pre vs m = true) (hret : exec vs m = .ok (.returns m' r)) (hb : externBind env dest ret r = .ok env') (h : SResume env' m' p retTy k o) : SStepAssumed R ⟨env, m, p, retTy, .externCall name args dest, k⟩ o := by
  have hnoab : ¬ c.aborts vs m := by
    rcases sound vs m hpre with ⟨hab, _, _⟩ | ⟨v0, m0, hret0, hno, _⟩
    · rw [hret] at hab
      cases hab
    · rw [hret] at hret0
      cases hret0
      exact hno
  have hno : ¬ (c.pre vs m = true ∧ c.aborts vs m) :=
    fun hp => hnoab hp.2
  have hx : externCallExecWith R env m name args = .ok (m', r) := by
    simp only [externCallExecWith, hsig, hargs, externExecWith, hlookup, hret]
  refine ⟨SStepWith.externOk hsig hx hb h, ?_⟩
  simp only [CallStepAdmissible, hsig, hlookup, hargs]
  exact hno

/-- A declared non-returning extern call state has no admissible outcome of any
kind. -/
theorem no_ssStepAssumed_of_nonReturningCall {R : ExternRegistry} {s : SState}
    {o : SOutcome} (h : NonReturningCall R s) : ¬ SStepAssumed R s o := by
  intro hstep
  have hadm : CallStepAdmissible R s o := ssStepAssumed_admissible hstep
  rcases s with ⟨env, mem, prog, retTy, stmt, k⟩
  cases stmt with
  | externCall name args dest =>
      simp only [NonReturningCall] at h
      simp only [CallStepAdmissible] at hadm
      cases hsig : resolveTypedCall R name with
      | error e =>
          simp only [hsig] at h
      | ok sig =>
          obtain ⟨ps, ret⟩ := sig
          cases hlook : R.lookup name with
          | none =>
              simp only [hsig, hlook] at h
          | some e =>
              cases e with
              | modeled c ht exec sound =>
                  simp only [hsig, hlook] at h
              | modeledPartial c ht exec sound =>
                  cases harg : evalLibArgs env mem args ps with
                  | error f =>
                      simp only [hsig, hlook, harg] at h
                  | ok vs =>
                      have hfab : c.pre vs mem = true ∧ c.aborts vs mem := by
                        simpa only [hsig, hlook, harg] using h
                      have hnot : ¬ (c.pre vs mem = true ∧ c.aborts vs mem) := by
                        simpa only [hsig, hlook, harg] using hadm
                      exact hnot hfab
              | «opaque» c id ht =>
                  cases harg : evalLibArgs env mem args ps with
                  | error f =>
                      simp only [hsig, hlook, harg] at h
                  | ok vs =>
                      have hfab : c.pre vs mem = true ∧ c.aborts vs mem := by
                        simpa only [hsig, hlook, harg] using h
                      have hnot : ¬ (c.pre vs mem = true ∧ c.aborts vs mem) := by
                        have hadm' := hadm
                        simp only [hsig, hlook, harg] at hadm'
                        exact hadm'.1
                      exact hnot hfab
  | _ =>
      simp only [NonReturningCall] at h

/-- `n` admissible steps from `s` reach `o`, mirroring `SRunN` over
`SStepAssumed`. -/
inductive SRunWith (R : ExternRegistry) : SState → Nat → SOutcome → Prop where
  /-- Zero steps reach the state, encoded as a step outcome. -/
  | zero (s : SState) : SRunWith R s 0 (.step s)
  /-- A state that returns in one admissible step. -/
  | ret {s : SState} {v : Val} {m : Mem}
      (h : SStepAssumed R s (.ret v m)) :
      SRunWith R s 1 (.ret v m)
  /-- A state that faults in one admissible step. -/
  | fault {s : SState} {f : Fault} (h : SStepAssumed R s (.fault f)) :
      SRunWith R s 1 (.fault f)
  /-- One continuing admissible step and the rest of the run. -/
  | step {s s' : SState} {o : SOutcome} {n : Nat}
      (h : SStepAssumed R s (.step s')) (ht : SRunWith R s' n o) :
      SRunWith R s (n + 1) o

/-- A state halts at a scalar return or at a fault along admissible steps. -/
inductive SHaltsToWith (R : ExternRegistry) : SState → SOutcome → Prop where
  /-- The run ends in a return. -/
  | ret {s : SState} {v : Val} {m : Mem} {n : Nat}
      (h : SRunWith R s n (.ret v m)) : SHaltsToWith R s (.ret v m)
  /-- The run ends in a fault. -/
  | fault {s : SState} {f : Fault} {n : Nat}
      (h : SRunWith R s n (.fault f)) : SHaltsToWith R s (.fault f)

/-- A state diverges along admissible steps: after every positive step count
there is a next state. -/
def SDivergesWith (R : ExternRegistry) (s : SState) : Prop :=
  ∀ n, ∃ s', SRunWith R s (n + 1) (.step s')

/-- Some admissible run of the named entry returns `r`. -/
def CReturnsWith (R : ExternRegistry) (p : Program) (entry : String)
    (args : List Val) (m : Mem) (r : SourceResult) : Prop :=
  ∃ f, Program.lookup p entry = some f ∧
    SHaltsToWith R (initState f p args m) (.ret r.v r.mem)

/-- Some admissible run of the named entry faults with `fl`. -/
def CFaultsWith (R : ExternRegistry) (p : Program) (entry : String)
    (args : List Val) (m : Mem) (fl : Fault) : Prop :=
  ∃ f, Program.lookup p entry = some f ∧
    SHaltsToWith R (initState f p args m) (.fault fl)

/-- Every maximal admissible run of the named entry returns `r`: existence,
terminal uniqueness, fault freedom, and no divergence. -/
def AllMaximalSourceRunsReturnWith (R : ExternRegistry) (p : Program)
    (entry : String) (args : List Val) (m : Mem) (r : SourceResult) : Prop :=
  ∃ f, Program.lookup p entry = some f ∧
    SHaltsToWith R (initState f p args m) (.ret r.v r.mem) ∧
      (∀ v' m', SHaltsToWith R (initState f p args m) (.ret v' m') →
        v' = r.v ∧ m' = r.mem) ∧
      (∀ fl, ¬ SHaltsToWith R (initState f p args m) (.fault fl)) ∧
      ¬ SDivergesWith R (initState f p args m)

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

private theorem sRunN_append_source {s s' : SState} {n : Nat}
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
        exact sRunN_append_source ih h2
  intro n
  exact ⟨s1, hmain n⟩

/-- The witness really does not halt. -/
theorem spin_not_halts {o : SOutcome} :
    ¬ SHaltsTo (initState spinFunc spinProg [] Mem.empty) o := by
  intro h
  exact SDiverges_not_halts spin_diverges h


end Sealean.C.Source
