/-
The downstream external sequential-contract fixture: it imports only
`Sealean.External`, defines its own uniquely named witness contracts over the
frozen local C fixture bytes, proves each helper slice's functional
postcondition, heap-footprint frame, empty fault list and visible assumption
pair, and normalizes them through `SequentialContract.toSingleThreadTheorem`
and `SequentialContract.toSingleThreadTheoremWith`.
-/
import Sealean.External

open Sealean
open Sealean.External
open Sealean.C.Source

/-! ## Legacy body fixture and its contract data -/

/-- The accessed fields of the supplied `sync_sem_t` layout. -/
def contractSyncSemFields : List Field :=
  [("limbs", 0, .array .u64 4), ("len", 32, .u32)]

/-- The supplied `sync_sem_t` layout layered over the shipped registry. -/
def contractLayout : LayoutRegistry :=
  LayoutRegistry.extend shippedRegistry
    (fun s =>
      if s = "sync_sem_t" then
        some (40, 8, contractSyncSemFields)
      else none)

/-- The verbatim prelude supplied to the pinned-slice input. -/
def contractPrelude : String := "typedef EXT_WIDTH uint32_t;\n"

/-- The supplied typedef entry. -/
def contractTypes : List SliceType :=
  [SliceType.mk "uint64_t" "unsigned long"]

/-- The supplied single-line macro participating in the prelude. -/
def contractMacros : List SliceMacro :=
  [SliceMacro.mk "EXT_WIDTH" [] "unsigned int"]

/-- The explicit external inputs supplied to the legacy body import. -/
def contractBodyInputs : ExternalInputs where
  layout := contractLayout
  prelude := contractPrelude
  types := contractTypes
  macros := contractMacros

/- The small admitted body imported with the explicit external inputs. -/
pinnedSliceProgram ContractBody
  (entry := "entry")
  (sig := ([.ptr (.struct "sync_sem_t" 40 8), .u32, .u64], .void))
  (prelude := contractPrelude)
  (types := contractTypes)
  (macros := contractMacros)
  (layout := contractLayout)
  (mutation := SliceMutation.mk "return;" "return; return;")
  (src := include_str "fixtures/body.c.i")

/-! ## Opaque primitive and registry -/

/-- The opaque primitive's precondition: two integer arguments. -/
def contractOpaqueAddPre (args : List Val) (_m : Mem) : Bool :=
  match args with
  | [.int _, .int _] => true
  | _ => false

/-- The opaque primitive's postcondition: the sum of the two integer arguments
on the unchanged heap. -/
def contractOpaqueAddPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) :
    Prop :=
  match args with
  | [.int a, .int b] => v = .int (a + b) ∧ m' = m
  | _ => False

/-- The caller-supplied opaque primitive `external_opaque_add`. -/
def contractOpaqueAdd : OpaquePrimitive where
  name := "external_opaque_add"
  params := [.size, .size]
  result := .u64
  pre := contractOpaqueAddPre
  post := contractOpaqueAddPost
  effect := {}
  assumptionId := "external.assumption.opaque_add"

/-- The registry entry produced by `declareOpaque` for the opaque primitive. -/
def contractOpaqueAddEntry : ExternEntry := declareOpaque contractOpaqueAdd

/-- The opaque primitive's contract. -/
def contractOpaqueAddContract : ExternContract :=
  contractOpaqueAddEntry.contract

/-- The effective registry: the opaque primitive layered over the shipped
default registry. -/
def contractOpaqueRegistry : ExternRegistry :=
  addOpaque defaultExternRegistry contractOpaqueAdd

/-- The opaque contract's trust label is its declared assumption id. -/
theorem contractOpaqueAdd_trust :
    contractOpaqueAddContract.trust =
      .assumed "external.assumption.opaque_add" :=
  rfl

/-- The effective registry displays the named assumption pair. -/
theorem contractOpaqueRegistry_assumptions_eq :
    contractOpaqueRegistry.assumptions =
      [("external_opaque_add", "external.assumption.opaque_add")] := by
  unfold contractOpaqueRegistry
  rw [addOpaque_assumptions, defaultExternRegistry_assumptions]
  rfl

/-- The shipped layout used by the registry-aware helper. -/
def contractHelperLayout : LayoutRegistry := shippedRegistry

/- The registry-aware helper imported through the pinned C-text command. -/
pinnedSliceProgramWithExtern ContractOpaqueHelper
  (entry := "helper")
  (sig := ([.u64], .void))
  (prelude := "")
  (types := contractTypes)
  (macros := [])
  (layout := contractHelperLayout)
  (extern := contractOpaqueRegistry)
  (mutation := SliceMutation.mk "external_opaque_add(x, 7)" "external_opaque_add(x, 8)")
  (src := include_str "fixtures/opaque_helper.c.i")

/-! ## Witness sequential contracts -/

/-- The witness sequential contract for the legacy admitted body. -/
def contractBodySequential : SequentialContract where
  pre := fun _ _ => True
  post := fun _ m v m' => v = .undef ∧ m' = m
  footprint := Sealean.Contracts.Footprint.empty
  faults := []
  assumptions := [("external_opaque_add", "external.assumption.opaque_add")]

/-- The witness sequential contract for the registry-aware helper. -/
def contractHelperSequential : SequentialContract where
  pre := fun args _ => ∃ k, args = [.int k]
  post := fun _ m v m' => v = .undef ∧ m' = m
  footprint := Sealean.Contracts.Footprint.empty
  faults := []
  assumptions := [("external_opaque_add", "external.assumption.opaque_add")]

/-! ## Legacy body helper proofs -/

private def contractBodyFunc : SFunc where
  name := "entry"
  ret := .void
  params := [("sem", .ptr (.struct "sync_sem_t" 40 8)), ("a", .u32), ("b", .u64)]
  body := .ret none

private theorem contractBody_step_eq {args : List Val} {m : Mem} {o : SOutcome}
    (h : SStep (initState contractBodyFunc ContractBody args m) o) :
    o = .ret .undef m := by
  unfold initState contractBodyFunc at h
  cases h with
  | retNone _ hres =>
      cases hres with
      | stop v => rfl

private theorem contractBody_run_eq {args : List Val} {m : Mem}
    {s : SState} (hs : s = initState contractBodyFunc ContractBody args m)
    {n : Nat} {o : SOutcome} (h : SRunN s n o) :
    (n = 0 ∧ o = .step s) ∨ o = .ret .undef m := by
  induction h with
  | zero st =>
      exact Or.inl ⟨rfl, rfl⟩
  | ret hstep =>
      rw [hs] at hstep
      exact Or.inr (contractBody_step_eq hstep)
  | fault hstep =>
      rw [hs] at hstep
      have ho := contractBody_step_eq hstep
      cases ho
  | step hstep _ _ =>
      rw [hs] at hstep
      have ho := contractBody_step_eq hstep
      cases ho

private theorem contractBody_returns (args : List Val) (m : Mem) :
    CReturns ContractBody "entry" args m ⟨.undef, m⟩ := by
  have hlookup : ContractBody.lookup "entry" = some contractBodyFunc := rfl
  have hstep : SStep (initState contractBodyFunc ContractBody args m)
      (.ret .undef m) :=
    SStep.retNone (retTy := .void)
      (env := bindParams contractBodyFunc.params args)
      (m := m) (p := ContractBody) (k := .stop) rfl
      (SResumeRet.stop .undef)
  have hhalt : SHaltsTo (initState contractBodyFunc ContractBody args m)
      (.ret .undef m) :=
    SHaltsTo.ret (SRunN.ret hstep)
  exact ⟨contractBodyFunc, hlookup, hhalt⟩

/-- Every admitted call of the legacy body returns `undef` on the unchanged
heap and meets its contract's postcondition. -/
theorem ContractBody_returns_undef_heap (args : List Val) (m : Mem)
    (_hpre : contractBodySequential.pre args m) :
    ∃ r : SourceResult,
      CReturns ContractBody "entry" args m r ∧
      contractBodySequential.post args m r.v r.mem ∧
      r.v = .undef ∧ r.mem = m := by
  refine ⟨⟨.undef, m⟩, contractBody_returns args m, ?_, rfl, rfl⟩
  exact ⟨rfl, rfl⟩

/-- No fault can halt the legacy body entry from its initial state. -/
theorem ContractBody_no_faults (args : List Val) (m : Mem) (fl : Fault) :
    ¬ CFaults ContractBody "entry" args m fl := by
  intro hfl
  obtain ⟨f, hlookup, hhalt⟩ := hfl
  have hf : f = contractBodyFunc := by
    have hlookup' : ContractBody.lookup "entry" = some contractBodyFunc := rfl
    rw [hlookup'] at hlookup
    exact (Option.some.inj hlookup).symm
  rw [hf] at hhalt
  cases hhalt with
  | fault hrun =>
      rcases contractBody_run_eq rfl hrun with ⟨_, heq⟩ | heq
      · cases heq
      · cases heq

/-- The legacy body's contract frame: the heap agrees with itself outside the
contract's footprint. -/
theorem ContractBody_frame (args : List Val) (m : Mem)
    (_hpre : contractBodySequential.pre args m) :
    Sealean.Contracts.agreesOutside m m contractBodySequential.footprint := by
  intro b o _
  rfl

/-- The legacy body's permitted fault list is empty. -/
theorem contractBodyFaults_empty : contractBodySequential.faults = [] := rfl

/-- The legacy body's assumptions are visible in the effective trust
boundary. -/
theorem contractBodyAssumptions_visible :
    ∀ pair, pair ∈ contractBodySequential.assumptions →
      pair ∈ (trustBoundary contractOpaqueRegistry).assumptions := by
  intro pair hpair
  rw [trustBoundary_assumptions, contractOpaqueRegistry_assumptions_eq]
  simpa [contractBodySequential] using hpair

/-- The legacy body's contract carries its named assumption pair. -/
theorem contractBodyAssumptions_pair :
    ("external_opaque_add", "external.assumption.opaque_add") ∈
        contractBodySequential.assumptions ∧
      ("external_opaque_add", "external.assumption.opaque_add") ∈
        (trustBoundary contractOpaqueRegistry).assumptions := by
  constructor
  · simp [contractBodySequential]
  · exact contractBodyAssumptions_visible _
      (by simp [contractBodySequential])

/-- The legacy body's assumption list is nonempty. -/
theorem contractBodyAssumptions_nonempty :
    contractBodySequential.assumptions ≠ [] := by
  intro h
  simp [contractBodySequential] at h

/-- The legacy body contract is satisfied by the legacy source semantics. -/
theorem contractBodySatisfies :
    contractBodySequential.Satisfies contractOpaqueRegistry ContractBody "entry" := by
  intro args m hpre
  obtain ⟨r, hcr, hpost, _hv, hm⟩ :=
    ContractBody_returns_undef_heap args m hpre
  refine ⟨r, hcr, hpost, ?_, ?_, ?_⟩
  · rw [hm]
    exact ContractBody_frame args m hpre
  · intro fl hfl
    rw [contractBodyFaults_empty]
    exact (ContractBody_no_faults args m fl hfl).elim
  · exact contractBodyAssumptions_visible

/-- The legacy body contract normalizes to the single-thread theorem. -/
theorem contractBodySingleThread :
    SingleThreadTheorem ContractBody "entry" contractBodySequential.pre :=
  SequentialContract.toSingleThreadTheorem contractBodySatisfies
    contractBodyFaults_empty

/-! ## Registry-aware helper proofs -/

private theorem contractOpaqueAddPre_pair (a b : Int) (m : Mem) :
    contractOpaqueAddContract.pre [.int a, .int b] m = true := by
  change contractOpaqueAddPre [.int a, .int b] m = true
  rfl

private theorem contractOpaqueAddPost_pair (a b : Int) (m : Mem) :
    contractOpaqueAddContract.post [.int a, .int b] m (.int (a + b)) m := by
  change contractOpaqueAddPost [.int a, .int b] m (.int (a + b)) m
  exact ⟨rfl, rfl⟩

private theorem contractOpaqueAddPost_heap_eq {args : List Val} {m : Mem}
    {v : Val} {m' : Mem} (h : contractOpaqueAddContract.post args m v m') :
    m' = m := by
  change contractOpaqueAddPost args m v m' at h
  unfold contractOpaqueAddPost at h
  split at h
  · exact h.2
  · cases h

private theorem contractHelperFuncs_ne_nil : ContractOpaqueHelper.funcs ≠ [] := by
  intro h
  have hlen : ContractOpaqueHelper.funcs.length = 1 := by decide
  rw [h] at hlen
  exact absurd hlen (by decide)

private def contractHelperFunc : SFunc :=
  match h : ContractOpaqueHelper.funcs with
  | f :: _ => f
  | [] => False.elim (contractHelperFuncs_ne_nil h)

private theorem contractHelperFunc_shape :
    contractHelperFunc.name = "helper" ∧
      contractHelperFunc.ret = .void ∧
      contractHelperFunc.params = [("x", .u64)] :=
  ⟨rfl, rfl, rfl⟩

private theorem contractHelper_lookup :
    ContractOpaqueHelper.lookup "helper" = some contractHelperFunc :=
  rfl

private def contractHelperFirst : SStmt :=
  match contractHelperFunc.body with
  | .seq a _ => a
  | other => other

private def contractHelperSecond : SStmt :=
  match contractHelperFunc.body with
  | .seq _ b => b
  | other => other

private theorem contractHelperFunc_body :
    contractHelperFunc.body = .seq contractHelperFirst contractHelperSecond :=
  rfl

private theorem contractHelperSecond_eq : contractHelperSecond = .ret none :=
  rfl

private theorem norm64_idem (x : Int) :
    Val.normalize 64 (Val.normalize 64 x) = Val.normalize 64 x := by
  simp only [Val.normalize]
  exact Int.emod_eq_of_lt (Int.emod_nonneg x (by decide))
    (Int.emod_lt_of_pos x (by decide))

private def contractHelperInitialState (k : Int) (m : Mem) : SState :=
  initState contractHelperFunc ContractOpaqueHelper [.int k] m

private def contractHelperCallState (k : Int) (m : Mem) : SState :=
  ⟨bindParams contractHelperFunc.params [.int k], m, ContractOpaqueHelper,
    contractHelperFunc.ret, contractHelperFirst,
    .seq contractHelperSecond .stop⟩

private def contractHelperReturnState (k : Int) (m : Mem) : SState :=
  ⟨bindParams contractHelperFunc.params [.int k], m, ContractOpaqueHelper,
    contractHelperFunc.ret, contractHelperSecond, .stop⟩

/-! ## Generic step inversion for the three concrete states -/

private theorem contract_sStepWith_seq_eq {R : ExternRegistry} {env : Env}
    {mem : Mem} {p : Program} {retTy : STy} {a b : SStmt} {k : SCont}
    {o : SOutcome} (h : SStepWith R ⟨env, mem, p, retTy, .seq a b, k⟩ o) :
    o = .step ⟨env, mem, p, retTy, a, .seq b k⟩ := by
  cases h with
  | seqStep => rfl

private theorem contract_sStepWith_retNone_stop_eq {R : ExternRegistry}
    {env : Env} {mem : Mem} {p : Program} {retTy : STy} {o : SOutcome}
    (hrt : retTy = .void)
    (h : SStepWith R ⟨env, mem, p, retTy, .ret none, .stop⟩ o) :
    o = .ret .undef mem := by
  cases hrt
  cases h with
  | retNone _ hres =>
      cases hres with
      | stop => rfl

private theorem contract_sResume_seq_eq {env : Env} {mem : Mem} {p : Program}
    {retTy : STy} {b : SStmt} {k : SCont} {o : SOutcome}
    (h : SResume env mem p retTy (.seq b k) o) :
    o = .step ⟨env, mem, p, retTy, b, k⟩ := by
  cases h with
  | seq => rfl

private theorem contractHelperInitial_step {k : Int} {m : Mem} {o : SOutcome}
    (h : SStepAssumed contractOpaqueRegistry
      (contractHelperInitialState k m) o) :
    o = .step (contractHelperCallState k m) := by
  have h1 : SStepWith contractOpaqueRegistry
      ⟨bindParams contractHelperFunc.params [.int k], m, ContractOpaqueHelper,
        contractHelperFunc.ret, .seq contractHelperFirst contractHelperSecond,
        .stop⟩ o := by
    simpa [contractHelperInitialState, initState, contractHelperFunc_body]
      using ssStepAssumed_of_step h
  have := contract_sStepWith_seq_eq h1
  simpa [contractHelperCallState] using this

private theorem contractHelperReturn_step {k : Int} {m : Mem} {o : SOutcome}
    (h : SStepAssumed contractOpaqueRegistry
      (contractHelperReturnState k m) o) :
    o = .ret .undef m := by
  have hrt : contractHelperFunc.ret = .void := contractHelperFunc_shape.2.1
  have h1 : SStepWith contractOpaqueRegistry
      ⟨bindParams contractHelperFunc.params [.int k], m, ContractOpaqueHelper,
        .void, .ret none, .stop⟩ o := by
    simpa [contractHelperReturnState, contractHelperSecond_eq, hrt]
      using ssStepAssumed_of_step h
  exact contract_sStepWith_retNone_stop_eq rfl h1

private theorem contractHelperCall_step {k : Int} {m : Mem} {o : SOutcome}
    (h : SStepAssumed contractOpaqueRegistry
      (contractHelperCallState k m) o) :
    o = .step (contractHelperReturnState k m) := by
  have hAdm := ssStepAssumed_admissible h
  dsimp only [contractHelperCallState, contractHelperFirst, contractHelperFunc,
    ContractOpaqueHelper] at hAdm
  obtain ⟨v, m', env', hpre, hpost, hb, hres⟩ :=
    callStepAdmissible_opaque_witness
      (R := contractOpaqueRegistry)
      (env := bindParams contractHelperFunc.params [.int k]) (m := m)
      (p := ContractOpaqueHelper) (retTy := contractHelperFunc.ret)
      (name := "external_opaque_add") (dest := none)
      (ps := [.size, .size]) (ret := .u64)
      (c := contractOpaqueAddContract) (id := "external.assumption.opaque_add")
      (h := contractOpaqueAdd_trust)
      (vs := [.int (Val.normalize 64 k), .int 7])
      (k := .seq contractHelperSecond .stop)
      (hsig := by rfl)
      (hlookup := by rfl)
      (hargs := by
        simp only [Sealean.C.Source.evalLibArgs, Sealean.C.Source.evalExpr,
          Sealean.C.Source.castVal, Sealean.C.Source.bindParams, SExpr.ty,
          STy.target, Ty.interpret, Ty.isSigned, Ty.isInteger, Ty.bitWidth,
          reduceIte, Bool.false_eq_true, Val.cast,
          Val.signedValue, contractHelperFunc_shape.2.2, norm64_idem]
        rfl)
      (hbind := ⟨.int (Val.normalize 64 k + 7), m,
        bindParams contractHelperFunc.params [.int k],
        contractOpaqueAddPre_pair (Val.normalize 64 k) 7 m,
        contractOpaqueAddPost_pair (Val.normalize 64 k) 7 m,
        by rfl⟩)
      hAdm
  have hres' : SResume env' m' ContractOpaqueHelper contractHelperFunc.ret
      (.seq contractHelperSecond .stop) o := hres
  have ho := contract_sResume_seq_eq hres'
  have henv' : env' = bindParams contractHelperFunc.params [.int k] := by
    simpa [externBind] using hb.symm
  have hm' := contractOpaqueAddPost_heap_eq hpost
  rw [ho]
  simp [contractHelperReturnState, henv', hm']

/-! ## Existence of the halting run -/

private theorem contractHelper_steps (k : Int) (m : Mem) :
    SStepAssumed contractOpaqueRegistry (contractHelperInitialState k m)
        (.step (contractHelperCallState k m)) ∧
      SStepAssumed contractOpaqueRegistry (contractHelperCallState k m)
        (.step (contractHelperReturnState k m)) ∧
      SStepAssumed contractOpaqueRegistry (contractHelperReturnState k m)
        (.ret .undef m) := by
  refine ⟨?_, ?_, ?_⟩
  · have hseq : SStepAssumed contractOpaqueRegistry
        ⟨bindParams contractHelperFunc.params [.int k], m, ContractOpaqueHelper,
          contractHelperFunc.ret, .seq contractHelperFirst contractHelperSecond,
          .stop⟩ (.step (contractHelperCallState k m)) :=
      ⟨SStepWith.seqStep, by trivial⟩
    simpa [contractHelperInitialState, initState, contractHelperFunc_body]
      using hseq
  · dsimp only [contractHelperCallState, contractHelperFirst, contractHelperFunc,
      ContractOpaqueHelper]
    refine ssStepAssumed_of_externOpaque (R := contractOpaqueRegistry)
      (env := bindParams contractHelperFunc.params [.int k]) (m := m)
      (p := ContractOpaqueHelper) (retTy := contractHelperFunc.ret)
      (name := "external_opaque_add") (dest := none)
      (ps := [.size, .size]) (ret := .u64)
      (vs := [.int (Val.normalize 64 k), .int 7])
      (m' := m) (r := .int (Val.normalize 64 k + 7))
      (env' := bindParams contractHelperFunc.params [.int k])
      (o := .step (contractHelperReturnState k m))
      (hsig := by rfl)
      (hargs := by
        simp only [Sealean.C.Source.evalLibArgs, Sealean.C.Source.evalExpr,
          Sealean.C.Source.castVal, Sealean.C.Source.bindParams, SExpr.ty,
          STy.target, Ty.interpret, Ty.isSigned, Ty.isInteger, Ty.bitWidth,
          reduceIte, Bool.false_eq_true, Val.cast,
          Val.signedValue, contractHelperFunc_shape.2.2, norm64_idem]
        rfl)
      (hassumed := AssumedCall.mk (by rfl)
        (contractOpaqueAddPre_pair (Val.normalize 64 k) 7 m)
        (contractOpaqueAddPost_pair (Val.normalize 64 k) 7 m))
      (hlookup := by rfl)
      (hnoab := fun h => h.2)
      (hb := by rfl)
      SResume.seq
  · have hret : SStepAssumed contractOpaqueRegistry
        ⟨bindParams contractHelperFunc.params [.int k], m, ContractOpaqueHelper,
          .void, .ret none, .stop⟩ (.ret .undef m) :=
      ⟨SStepWith.retNone rfl (SResumeRet.stop .undef), by trivial⟩
    simpa [contractHelperReturnState, contractHelperSecond_eq,
      contractHelperFunc_shape.2.1] using hret

private theorem contractHelper_halting {k : Int} {m : Mem} :
    SHaltsToWith contractOpaqueRegistry (contractHelperInitialState k m)
      (.ret .undef m) := by
  obtain ⟨h1, h2, h3⟩ := contractHelper_steps k m
  exact SHaltsToWith.ret (SRunWith.step h1 (SRunWith.step h2 (SRunWith.ret h3)))

/-! ## Run classification, uniqueness, fault freedom and non-divergence -/

private theorem contractHelperReturn_run_eq {k : Int} {m : Mem} {n : Nat}
    {o : SOutcome} (h : SRunWith contractOpaqueRegistry
      (contractHelperReturnState k m) n o) :
    (n = 0 ∧ o = .step (contractHelperReturnState k m)) ∨
      (n = 1 ∧ o = .ret .undef m) := by
  cases h with
  | zero s => exact Or.inl ⟨rfl, rfl⟩
  | ret hstep =>
      have ho := contractHelperReturn_step hstep
      exact Or.inr ⟨rfl, ho⟩
  | fault hstep =>
      have ho := contractHelperReturn_step hstep
      cases ho
  | step hstep _ =>
      have ho := contractHelperReturn_step hstep
      cases ho

private theorem contractHelperCall_run_eq {k : Int} {m : Mem} {n : Nat}
    {o : SOutcome} (h : SRunWith contractOpaqueRegistry
      (contractHelperCallState k m) n o) :
    (n = 0 ∧ o = .step (contractHelperCallState k m)) ∨
      (n = 1 ∧ o = .step (contractHelperReturnState k m)) ∨
      (n = 2 ∧ o = .ret .undef m) := by
  cases h with
  | zero s => exact Or.inl ⟨rfl, rfl⟩
  | ret hstep =>
      have ho := contractHelperCall_step hstep
      cases ho
  | fault hstep =>
      have ho := contractHelperCall_step hstep
      cases ho
  | step hstep ht =>
      have ho := contractHelperCall_step hstep
      injection ho with hs'
      subst hs'
      rcases contractHelperReturn_run_eq ht with ⟨h0, ho0⟩ | ⟨h1, ho1⟩
      · exact Or.inr (Or.inl ⟨by omega, by rw [ho0]⟩)
      · exact Or.inr (Or.inr ⟨by omega, by rw [ho1]⟩)

private theorem contractHelperInitial_run_eq {k : Int} {m : Mem} {n : Nat}
    {o : SOutcome} (h : SRunWith contractOpaqueRegistry
      (contractHelperInitialState k m) n o) :
    (n = 0 ∧ o = .step (contractHelperInitialState k m)) ∨
      (n = 1 ∧ o = .step (contractHelperCallState k m)) ∨
      (n = 2 ∧ o = .step (contractHelperReturnState k m)) ∨
      (n = 3 ∧ o = .ret .undef m) := by
  cases h with
  | zero s => exact Or.inl ⟨rfl, rfl⟩
  | ret hstep =>
      have ho := contractHelperInitial_step hstep
      cases ho
  | fault hstep =>
      have ho := contractHelperInitial_step hstep
      cases ho
  | step hstep ht =>
      have ho := contractHelperInitial_step hstep
      injection ho with hs'
      subst hs'
      rcases contractHelperCall_run_eq ht with ⟨h0, ho0⟩ | ⟨h1, ho1⟩ | ⟨h2, ho2⟩
      · exact Or.inr (Or.inl ⟨by omega, by rw [ho0]⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by rw [ho1]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by rw [ho2]⟩))

private theorem contractHelper_unique {k : Int} {m : Mem} {v' : Val} {m' : Mem}
    (h : SHaltsToWith contractOpaqueRegistry (contractHelperInitialState k m)
      (.ret v' m')) :
    v' = .undef ∧ m' = m := by
  cases h with
  | ret hrun =>
      rcases contractHelperInitial_run_eq hrun with
        ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩
      · cases ho
      · cases ho
      · cases ho
      · injection ho with hv hm
        exact ⟨hv, hm⟩

private theorem contractHelper_no_fault {k : Int} {m : Mem} {fl : Fault} :
    ¬ SHaltsToWith contractOpaqueRegistry (contractHelperInitialState k m)
        (.fault fl) := by
  intro h
  cases h with
  | fault hrun =>
      rcases contractHelperInitial_run_eq hrun with
        ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ <;> cases ho

private theorem contractHelper_no_diverge {k : Int} {m : Mem} :
    ¬ SDivergesWith contractOpaqueRegistry (contractHelperInitialState k m) := by
  intro hd
  obtain ⟨s', hrun⟩ := hd 3
  rcases contractHelperInitial_run_eq hrun with
    ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ <;> omega

/-- Every admitted call of the registry-aware helper returns `undef` on the
unchanged heap along every maximal admissible run and meets its contract's
postcondition. -/
theorem ContractOpaqueHelper_returns_undef_heap :
    ∀ args m, contractHelperSequential.pre args m →
      ∃ r : SourceResult,
        AllMaximalSourceRunsReturnWith contractOpaqueRegistry
            ContractOpaqueHelper "helper" args m r ∧
          contractHelperSequential.post args m r.v r.mem ∧
          r.v = .undef ∧ r.mem = m := by
  intro args m hpre
  obtain ⟨k, rfl⟩ := hpre
  have hret := contractHelper_halting (k := k) (m := m)
  refine ⟨⟨.undef, m⟩, ?_, ⟨rfl, rfl⟩, rfl, rfl⟩
  refine ⟨contractHelperFunc, contractHelper_lookup, hret, ?_, ?_, ?_⟩
  · intro v' m' hv
    exact contractHelper_unique hv
  · intro fl hfl
    exact contractHelper_no_fault hfl
  · intro hd
    exact contractHelper_no_diverge hd

/-- No admissible fault can halt the registry-aware helper entry. -/
theorem ContractOpaqueHelper_no_faults (args : List Val) (m : Mem)
    (fl : Fault) (hpre : contractHelperSequential.pre args m) :
    ¬ CFaultsWith contractOpaqueRegistry ContractOpaqueHelper
        "helper" args m fl := by
  obtain ⟨k, rfl⟩ := hpre
  intro hfl
  obtain ⟨f, hlookup, hhalt⟩ := hfl
  have hf : f = contractHelperFunc := by
    rw [contractHelper_lookup] at hlookup
    exact (Option.some.inj hlookup).symm
  rw [hf] at hhalt
  exact contractHelper_no_fault hhalt

/-- The registry-aware helper's contract frame: the heap agrees with itself
outside the contract's footprint. -/
theorem ContractOpaqueHelper_frame (args : List Val) (m : Mem)
    (_hpre : contractHelperSequential.pre args m) :
    Sealean.Contracts.agreesOutside m m contractHelperSequential.footprint := by
  intro b o _
  rfl

/-- The registry-aware helper's permitted fault list is empty. -/
theorem contractHelperFaults_empty : contractHelperSequential.faults = [] := rfl

/-- The registry-aware helper's assumptions are visible in the effective trust
boundary. -/
theorem contractHelperAssumptions_visible :
    ∀ pair, pair ∈ contractHelperSequential.assumptions →
      pair ∈ (trustBoundary contractOpaqueRegistry).assumptions := by
  intro pair hpair
  rw [trustBoundary_assumptions, contractOpaqueRegistry_assumptions_eq]
  simpa [contractHelperSequential] using hpair

/-- The registry-aware helper's contract carries its named assumption pair. -/
theorem contractHelperAssumptions_pair :
    ("external_opaque_add", "external.assumption.opaque_add") ∈
        contractHelperSequential.assumptions ∧
      ("external_opaque_add", "external.assumption.opaque_add") ∈
        (trustBoundary contractOpaqueRegistry).assumptions := by
  constructor
  · simp [contractHelperSequential]
  · exact contractHelperAssumptions_visible _
      (by simp [contractHelperSequential])

/-- The registry-aware helper's assumption list is nonempty. -/
theorem contractHelperAssumptions_nonempty :
    contractHelperSequential.assumptions ≠ [] := by
  intro h
  simp [contractHelperSequential] at h

/-- The registry-aware helper contract is satisfied by the registry-aware
source semantics. -/
theorem contractHelperSatisfiesWith :
    contractHelperSequential.SatisfiesWith contractOpaqueRegistry
      ContractOpaqueHelper "helper" := by
  intro args m hpre
  obtain ⟨r, hall, hpost, _hv, hm⟩ :=
    ContractOpaqueHelper_returns_undef_heap args m hpre
  refine ⟨r, hall, hpost, ?_, ?_, ?_⟩
  · rw [hm]
    exact ContractOpaqueHelper_frame args m hpre
  · intro fl hfl
    rw [contractHelperFaults_empty]
    exact (ContractOpaqueHelper_no_faults args m fl hpre hfl).elim
  · exact contractHelperAssumptions_visible

/-- The registry-aware helper contract normalizes to the registry-aware
single-thread theorem. -/
theorem contractHelperSingleThreadWith :
    SingleThreadTheoremWith contractOpaqueRegistry ContractOpaqueHelper
      "helper" contractHelperSequential.pre :=
  SequentialContract.toSingleThreadTheoremWith contractHelperSatisfiesWith

/-! ## E7 composed-result contract metadata retention -/

/-- The supplied external inputs for the registry-aware composition witness. -/
def contractHelperInputs : ExternalInputs where
  layout := contractHelperLayout
  prelude := ""
  types := contractTypes
  macros := []

/-- An explicit realization witness for the opaque contract. -/
theorem contractOpaqueAdd_realized :
    contractOpaqueAddContract.Realized := by
  intro args m hpre
  cases args with
  | nil =>
      simp [contractOpaqueAddContract, contractOpaqueAddEntry, declareOpaque,
        mkOpaque, ExternEntry.contract, contractOpaqueAdd,
        contractOpaqueAddPre] at hpre
  | cons v1 rest =>
      cases rest with
      | nil =>
          simp [contractOpaqueAddContract, contractOpaqueAddEntry, declareOpaque,
            mkOpaque, ExternEntry.contract, contractOpaqueAdd,
            contractOpaqueAddPre] at hpre
      | cons v2 rest2 =>
          cases rest2 with
          | nil =>
              cases v1 with
              | int a =>
                  cases v2 with
                  | int b =>
                      exact ⟨.int (a + b), m, by
                        simp [contractOpaqueAddContract, contractOpaqueAddEntry,
                          declareOpaque, mkOpaque, ExternEntry.contract,
                          contractOpaqueAdd, contractOpaqueAddPost]⟩
                  | ptr _ _ =>
                      simp [contractOpaqueAddContract, contractOpaqueAddEntry,
                        declareOpaque, mkOpaque, ExternEntry.contract,
                        contractOpaqueAdd, contractOpaqueAddPre] at hpre
                  | undef =>
                      simp [contractOpaqueAddContract, contractOpaqueAddEntry,
                        declareOpaque, mkOpaque, ExternEntry.contract,
                        contractOpaqueAdd, contractOpaqueAddPre] at hpre
              | ptr _ _ =>
                  simp [contractOpaqueAddContract, contractOpaqueAddEntry,
                    declareOpaque, mkOpaque, ExternEntry.contract,
                    contractOpaqueAdd, contractOpaqueAddPre] at hpre
              | undef =>
                  simp [contractOpaqueAddContract, contractOpaqueAddEntry,
                    declareOpaque, mkOpaque, ExternEntry.contract,
                    contractOpaqueAdd, contractOpaqueAddPre] at hpre
          | cons _ _ =>
              simp [contractOpaqueAddContract, contractOpaqueAddEntry,
                declareOpaque, mkOpaque, ExternEntry.contract,
                contractOpaqueAdd, contractOpaqueAddPre] at hpre

/-- A caller-visible named assumption carrying the opaque contract and its
explicit realization witness. -/
def contractNamedAssumption : NamedAssumption where
  name := "external_opaque_add"
  id := "external.assumption.opaque_add"
  contract := contractOpaqueAddContract
  realized := contractOpaqueAdd_realized
  trust := contractOpaqueAdd_trust

/-- The legacy body composition with the optional contract omitted. -/
def contractLegacyComposedDefault :
    ComposedResult ContractBody "entry" contractBodySequential.pre :=
  composeExternal ContractBody "entry" contractBodySequential.pre
    contractBodySingleThread contractBodyInputs contractOpaqueRegistry
    [contractNamedAssumption]
    (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hnil
      · exact ⟨rfl, rfl⟩
      · simp at hnil)

/-- The legacy body composition with the witness sequential contract
supplied. -/
def contractLegacyComposedSupplied :
    ComposedResult ContractBody "entry" contractBodySequential.pre :=
  composeExternal ContractBody "entry" contractBodySequential.pre
    contractBodySingleThread contractBodyInputs contractOpaqueRegistry
    [contractNamedAssumption]
    (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hnil
      · exact ⟨rfl, rfl⟩
      · simp at hnil)
    (contract := some contractBodySequential)

/-- The registry-aware helper composition with the optional contract
omitted. -/
def contractRegistryComposedDefault :
    ComposedResultWith contractOpaqueRegistry ContractOpaqueHelper "helper"
      contractHelperSequential.pre :=
  composeExternalWith contractOpaqueRegistry ContractOpaqueHelper "helper"
    contractHelperSequential.pre contractHelperSingleThreadWith
    contractHelperInputs [contractNamedAssumption]
    (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hnil
      · exact ⟨rfl, rfl⟩
      · simp at hnil)

/-- The registry-aware helper composition with the witness sequential contract
supplied. -/
def contractRegistryComposedSupplied :
    ComposedResultWith contractOpaqueRegistry ContractOpaqueHelper "helper"
      contractHelperSequential.pre :=
  composeExternalWith contractOpaqueRegistry ContractOpaqueHelper "helper"
    contractHelperSequential.pre contractHelperSingleThreadWith
    contractHelperInputs [contractNamedAssumption]
    (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hnil
      · exact ⟨rfl, rfl⟩
      · simp at hnil)
    (contract := some contractHelperSequential)

/-- Supplying the legacy witness contract retains it, its postcondition and
its footprint on the composed result. -/
theorem contractLegacySupplied_retention :
    contractLegacyComposedSupplied.contract = some contractBodySequential ∧
      composed_contract? contractLegacyComposedSupplied =
        some contractBodySequential ∧
      composed_contract_post? contractLegacyComposedSupplied =
        some contractBodySequential.post ∧
      composed_contract_footprint? contractLegacyComposedSupplied =
        some contractBodySequential.footprint :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Supplying the registry-aware witness contract retains it, its
postcondition and its footprint on the composed result. -/
theorem contractRegistrySupplied_retention :
    contractRegistryComposedSupplied.contract = some contractHelperSequential ∧
      composedWith_contract? contractRegistryComposedSupplied =
        some contractHelperSequential ∧
      composedWith_contract_post? contractRegistryComposedSupplied =
        some contractHelperSequential.post ∧
      composedWith_contract_footprint? contractRegistryComposedSupplied =
        some contractHelperSequential.footprint :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Omitting the optional contract keeps the contract metadata accessors and
every existing composed-result accessor unchanged on the legacy composition. -/
theorem contractLegacyDefault_compatibility :
    contractLegacyComposedDefault.contract = none ∧
      composed_contract? contractLegacyComposedDefault = none ∧
      composed_contract_post? contractLegacyComposedDefault = none ∧
      composed_contract_footprint? contractLegacyComposedDefault = none ∧
      composed_single_thread contractLegacyComposedDefault =
        contractBodySingleThread ∧
      contractLegacyComposedDefault.inputs = contractBodyInputs ∧
      contractLegacyComposedDefault.registry = contractOpaqueRegistry ∧
      contractLegacyComposedDefault.boundary =
        trustBoundary contractOpaqueRegistry ∧
      contractLegacyComposedDefault.assumptions =
        [contractNamedAssumption] ∧
      (contractNamedAssumption.name, contractNamedAssumption.id) ∈
        contractLegacyComposedDefault.boundary.assumptions := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact composed_assumption_visible (a := contractNamedAssumption)
    contractLegacyComposedDefault (by
      change contractNamedAssumption ∈ [contractNamedAssumption]
      exact List.mem_cons_self ..)

/-- Omitting the optional contract keeps the contract metadata accessors and
every existing registry-aware composed-result accessor unchanged. -/
theorem contractRegistryDefault_compatibility :
    contractRegistryComposedDefault.contract = none ∧
      composedWith_contract? contractRegistryComposedDefault = none ∧
      composedWith_contract_post? contractRegistryComposedDefault = none ∧
      composedWith_contract_footprint? contractRegistryComposedDefault = none ∧
      composedWith_single_thread contractRegistryComposedDefault =
        contractHelperSingleThreadWith ∧
      contractRegistryComposedDefault.inputs = contractHelperInputs ∧
      contractRegistryComposedDefault.registry = contractOpaqueRegistry ∧
      contractRegistryComposedDefault.boundary =
        trustBoundary contractOpaqueRegistry ∧
      contractRegistryComposedDefault.assumptions =
        [contractNamedAssumption] ∧
      (contractNamedAssumption.name, contractNamedAssumption.id) ∈
        contractRegistryComposedDefault.boundary.assumptions := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact composedWith_assumption_visible (a := contractNamedAssumption)
    contractRegistryComposedDefault (by
      change contractNamedAssumption ∈ [contractNamedAssumption]
      exact List.mem_cons_self ..)
