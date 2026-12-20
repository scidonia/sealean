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
or precondition-false states keep the registry-aware steps unchanged. -/

/-- At a resolved opaque `.externCall` state whose arguments evaluate, an
outcome is admissible exactly when either a bindable postcondition witness
resumes to it, or no bindable witness exists at all. Other states impose no
restriction. -/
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
                      (∃ v m' env', c.pre vs s.mem = true ∧
                          c.post vs s.mem v m' ∧
                          externBind s.env dest ret v = .ok env' ∧
                          SResume env' m' s.prog s.retTy s.k o) ∨
                        (¬ ∃ v m' env', c.pre vs s.mem = true ∧
                          c.post vs s.mem v m' ∧
                          externBind s.env dest ret v = .ok env')
                  | .error _ => True
              | .modeled _ _ _ _ => True
          | none => True
      | .error _ => True
  | _ => True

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

/-- At a resolved opaque `.externCall` state whose arguments evaluate, an
outcome is admissible exactly when a bindable postcondition witness resumes
to it or no bindable witness exists. -/
theorem callStepAdmissible_opaque_iff {R : ExternRegistry} {env : Env}
    {m : Mem} {p : Program} {retTy : STy} {name : String} {args : List SExpr}
    {dest : Option (VarName × STy)} {ps : List LibParam} {ret : STy}
    {c : ExternContract} {id : AssumptionId} {h : c.trust = .assumed id}
    {vs : List Val} {k : SCont} {o : SOutcome}
    (hsig : resolveTypedCall R name = .ok (ps, ret))
    (hlookup : R.lookup name = some (.opaque c id h))
    (hargs : evalLibArgs env m args ps = .ok vs) :
    CallStepAdmissible R ⟨env, m, p, retTy, .externCall name args dest, k⟩ o ↔
      (∃ v m' env', c.pre vs m = true ∧ c.post vs m v m' ∧
          externBind env dest ret v = .ok env' ∧
          SResume env' m' p retTy k o) ∨
        (¬ ∃ v m' env', c.pre vs m = true ∧ c.post vs m v m' ∧
          externBind env dest ret v = .ok env') := by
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
  rcases (callStepAdmissible_opaque_iff hsig hlookup hargs (o := o)).1 ho with hw | hno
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
an admissible step. -/
theorem ssStepAssumed_of_externOpaque {R : ExternRegistry} {env : Env}
    {m : Mem} {p : Program} {retTy : STy} {name : String} {args : List SExpr}
    {ps : List LibParam} {ret : STy} {dest : Option (VarName × STy)}
    {vs : List Val} {m' : Mem} {r : Val} {env' : Env} {k : SCont}
    {o : SOutcome}
    (hsig : resolveTypedCall R name = .ok (ps, ret))
    (hargs : evalLibArgs env m args ps = .ok vs)
    (hassumed : AssumedCall R name vs m r m')
    (hb : externBind env dest ret r = .ok env')
    (h : SResume env' m' p retTy k o) :
    SStepAssumed R ⟨env, m, p, retTy, .externCall name args dest, k⟩ o := by
  refine ⟨SStepWith.externOpaque hsig hargs hassumed hb h, ?_⟩
  cases hassumed with
  | mk hlookup hpre hpost =>
      rw [callStepAdmissible_opaque_iff hsig hlookup hargs (o := o)]
      exact Or.inl ⟨r, m', env', hpre, hpost, hb, h⟩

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

end Sealean.C.Source
