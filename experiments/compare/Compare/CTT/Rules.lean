import Compare.CTT.Proc
import Compare.Shared.Statements
import Compare.Shared.LowLevel
import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun
import Sealean.C.Source.Compose
import Sealean.Contracts.Footprint
import Sealean.Contracts.Assertion
import Sealean.External.Compose

namespace Compare.CTT
open Compare Sealean Sealean.C.Source Sealean.Contracts Sealean.External

structure CType where
  pre : SState → Prop
  post : SState → Val → Mem → Prop
  fp : Footprint

def CType.Member (T : CType) (s : SState) : Prop :=
  T.pre s ∧
    ∃ v m, SHaltsTo s (.ret v m) ∧ T.post s v m ∧
      WithinFootprint s.mem m T.fp

def ContractOutput (c : SequentialContract) : OutputSpec Unit :=
  { rel := fun args m v m' => c.post args m v m'
    writeFootprint := c.footprint
    policy := { observe := fun _ => () } }

def ContractTyping (P : Procedure) (c : SequentialContract) : Prop :=
  c.faults = [] ∧ c.assumptions = [] ∧
    ∀ args m, c.pre args m →
      (⟨args, m, Footprint.empty⟩ : Config) ∈ Proc P (ContractOutput c)

def wordMemWith (w : Nat) : Mem :=
  { blocks := fun b =>
      if b = 1 then
        some { size := 4
               data := fun j =>
                 if j < 4 then
                   (Chunk.encode .u32 (.int (w : Int))).getD j .undef
                 else .undef
               writable := fun _ => true }
      else none
    next := 2 }

def zeroWordMem : Mem := wordMemWith 0
def bindMem : Mem := zeroWordMem

def bindIncStmt : SStmt :=
  SStmt.assign
    (SLValue.index (SExpr.var "word" (STy.ptr STy.u32))
      (SExpr.num 0 STy.int) STy.u32)
    (SExpr.arith SArithOp.add
      (SExpr.index (SExpr.var "word" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32)
      (SExpr.num 1 STy.int) STy.u32)

def bindLoadStmt : SStmt :=
  SStmt.ret (some (SExpr.index (SExpr.var "word" (STy.ptr STy.u32))
    (SExpr.num 0 STy.int) STy.u32))

def bindOnceFunc : SFunc :=
  { name := "bind_once", ret := .u32,
    params := [("word", .ptr .u32)],
    body := .seq bindIncStmt bindLoadStmt }

def bindOnceProg : Program := { funcs := [bindOnceFunc] }

def bindDupFunc : SFunc :=
  { name := "bind_dup", ret := .u32,
    params := [("word", .ptr .u32)],
    body := .seq bindIncStmt (.seq bindIncStmt bindLoadStmt) }

def bindDupProg : Program := { funcs := [bindDupFunc] }

def bindDepFunc (n : Nat) : SFunc :=
  { name := "bind_dep", ret := .u32, params := [],
    body :=
      .seq (.decl "x" .u32 (.num n .int))
        (.seq (.decl "y" .u32
                (.arith .add (.var "x" .u32) (.num 1 .int) .u32))
          (.ret (some (.var "y" .u32)))) }

def bindDepProg (n : Nat) : Program := { funcs := [bindDepFunc n] }

def bindDepType (n : Nat) : CType :=
  { pre := fun s => s = initState (bindDepFunc n) (bindDepProg n) [] Mem.empty
    post := fun _ v m => v = .int ((n : Int) + 1) ∧ m = Mem.empty
    fp := Footprint.empty }

def clientFunc (callee : String) : SFunc :=
  { name := "client", ret := .u32, params := [],
    body :=
      .seq (.call callee [] (some ("r", .u32)))
        (.ret (some (.var "r" .u32))) }

def clientProgram (h : SFunc) : Program :=
  { funcs := [clientFunc h.name, h] }

def clientProcedure (h : SFunc) : Procedure :=
  { prog := clientProgram h, entry := "client" }

def clientBodyContinuation : SCont :=
  .frame (fun _ => none) (some ("r", .u32)) .u32
    (.seq (.ret (some (.var "r" .u32))) .stop)

def wordEnv : Env := fun x => if x = "word" then some (.ptr 1 0) else none

def clientWitnessHelper₁ : SFunc :=
  { name := "helper", ret := .u32, params := [],
    body := .ret (some (.num 5 STy.int)) }

def clientWitnessHelper₂ : SFunc :=
  { name := "helper", ret := .u32, params := [],
    body := .seq .skip (.ret (some (.num 5 STy.int))) }

def clientWitnessOut : OutputSpec Unit :=
  { rel := fun _ _ _ _ => True
    writeFootprint := Footprint.empty
    policy := { observe := fun _ => () } }

private theorem sRunN_cons_of_step :
    ∀ {s s' : SState} {n : Nat} {o : SOutcome},
      SRunN s n o → SStep s (.step s') → (∀ s'', o ≠ .step s'') →
        ∃ k, n = k + 1 ∧ SRunN s' k o := by
  intro s s' n o h
  induction h with
  | zero s =>
      intro _ hterm
      exact absurd rfl (hterm s)
  | ret h' =>
      intro hstep _
      have heq := SStep_deterministic h' hstep
      cases heq
  | fault h' =>
      intro hstep _
      have heq := SStep_deterministic h' hstep
      cases heq
  | step h0 ht _ =>
      intro hstep _
      have heq := SStep_deterministic h0 hstep
      injection heq with hs
      subst hs
      exact ⟨_, rfl, ht⟩

private theorem SHaltsTo_of_step {s s' : SState} {o : SOutcome}
    (hstep : SStep s (.step s')) (h : SHaltsTo s o) : SHaltsTo s' o := by
  cases h with
  | ret hrun =>
      obtain ⟨k, _, hk⟩ := sRunN_cons_of_step hrun hstep (fun s'' heq => by cases heq)
      exact SHaltsTo.ret hk
  | fault hrun =>
      obtain ⟨k, _, hk⟩ := sRunN_cons_of_step hrun hstep (fun s'' heq => by cases heq)
      exact SHaltsTo.fault hk

private theorem SHaltsTo_of_step_back {s s' : SState} {o : SOutcome}
    (hstep : SStep s (.step s')) (h : SHaltsTo s' o) : SHaltsTo s o := by
  cases h with
  | ret hrun => exact SHaltsTo.ret (SRunN.step hstep hrun)
  | fault hrun => exact SHaltsTo.fault (SRunN.step hstep hrun)

private theorem SHaltsTo_append_run {s s' : SState} {n : Nat} {o : SOutcome}
    (hrun : SRunN s n (.step s')) (h : SHaltsTo s' o) : SHaltsTo s o := by
  cases h with
  | ret h' => exact SHaltsTo.ret (sRunN_append hrun h')
  | fault h' => exact SHaltsTo.fault (sRunN_append hrun h')

private theorem castVal_u32_int (src : STy) (x : Int) :
    castVal src STy.u32 (.int x) = Val.cast src.target Ty.u32 (.int x) := rfl

private theorem val_cast_to_u32_int (src : Ty) (x : Int) :
    Val.cast src Ty.u32 (.int x) =
      .ok (.int (Val.normalize 32 (Ty.interpret src x))) := rfl

private theorem castVal_int_u32 (x : Int) :
    castVal STy.int STy.u32 (.int x) =
      .ok (.int (Val.normalize 32 (Ty.interpret Ty.i32 x))) := rfl

private theorem castVal_u32_ptr (src : STy) (b : Block) (o : Offset) :
    castVal src STy.u32 (.ptr b o) = .error .invalidCast := by
  cases src <;> rfl

private theorem castVal_u32_u32_int (x : Int) :
    castVal STy.u32 STy.u32 (.int x) =
      .ok (.int (Val.normalize 32 (Val.normalize 32 x))) := rfl

private theorem normalize_idem (w : Nat) (x : Int) :
    Val.normalize w (Val.normalize w x) = Val.normalize w x :=
  Int.emod_emod x ((2 : Int) ^ w)

private theorem castVal_u32_u32_of_range {x : Int} (h0 : 0 ≤ x)
    (hlt : x < (2 : Int) ^ 32) :
    castVal STy.u32 STy.u32 (.int x) = .ok (.int x) := by
  have hx : Val.normalize 32 x = x := Int.emod_eq_of_lt h0 hlt
  rw [castVal_u32_u32_int, normalize_idem, hx]

private theorem castVal_u32_self {src : STy} {v : Val}
    (h : castVal src STy.u32 v = .ok v) :
    castVal STy.u32 STy.u32 v = .ok v := by
  cases v with
  | undef => rfl
  | ptr b o =>
      rw [castVal_u32_ptr src b o] at h
      cases h
  | int x =>
      rw [castVal_u32_int src x, val_cast_to_u32_int] at h
      injection h with h'
      injection h' with hx
      rw [castVal_u32_u32_int, normalize_idem]
      have hnorm : Val.normalize 32 x = x := by
        rw [← hx]
        exact normalize_idem 32 (Ty.interpret src.target x)
      rw [hnorm]

private theorem castVal_int_u32_of_lt {n : Nat} (hn : n < 2 ^ 31) :
    castVal STy.int STy.u32 (.int (n : Int)) = .ok (.int (n : Int)) := by
  have h0 : 0 ≤ (n : Int) := Int.natCast_nonneg n
  have h31 : (n : Int) < (2 : Int) ^ 31 := by
    have h : (n : Int) < ((2 ^ 31 : Nat) : Int) := Int.ofNat_lt.mpr hn
    simpa using h
  have h32 : (n : Int) < (2 : Int) ^ 32 := by omega
  have hx32 : Val.normalize 32 (n : Int) = (n : Int) := Int.emod_eq_of_lt h0 h32
  have htr : Ty.interpret Ty.i32 (n : Int) = (n : Int) := by
    have hs : Val.signedValue 32 (n : Int) = (n : Int) := by
      unfold Val.signedValue
      rw [hx32]
      dsimp only
      split
      · rfl
      · rename_i hge
        exact absurd h31 hge
    simp [Ty.interpret, Ty.isSigned, Ty.bitWidth, hs]
  rw [castVal_int_u32, htr, hx32]

private theorem val_arith_add_u32_one {n : Nat} (hn : n < 2 ^ 31) :
    Val.arith Ty.u32 .add (.int (n : Int)) (.int 1) =
      .ok (.int ((n : Int) + 1)) := by
  have h0 : 0 ≤ (n : Int) := Int.natCast_nonneg n
  have h31 : (n : Int) < (2 : Int) ^ 31 := by
    have h : (n : Int) < ((2 ^ 31 : Nat) : Int) := Int.ofNat_lt.mpr hn
    simpa using h
  have h32 : (n : Int) < (2 : Int) ^ 32 := by omega
  have h32' : (n : Int) + 1 < (2 : Int) ^ 32 := by omega
  have hnrm : Val.normalize 32 (n : Int) = (n : Int) := Int.emod_eq_of_lt h0 h32
  have hx : Val.normalize 32 ((n : Int) + 1) = (n : Int) + 1 :=
    Int.emod_eq_of_lt (by omega) h32'
  have h1 : Val.normalize 32 (1 : Int) = 1 := Int.emod_eq_of_lt (by decide) (by decide)
  simp [Val.arith, Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.ofSigned, hnrm, h1, hx]

private theorem evalExpr_add_one {n : Nat} (hn : n < 2 ^ 31) :
    Sealean.C.Source.evalExpr
      (Env.update (Sealean.C.Source.bindParams [] []) "x" (.int (n : Int))) Mem.empty
      (SExpr.arith SArithOp.add (.var "x" STy.u32) (.num 1 STy.int) STy.u32)
      = .ok (.int ((n : Int) + 1)) := by
  have h0 : 0 ≤ (n : Int) := Int.natCast_nonneg n
  have h32 : (n : Int) < (2 : Int) ^ 32 := by omega
  have hc1 : castVal STy.u32 STy.u32 (.int (n : Int)) = .ok (.int (n : Int)) :=
    castVal_u32_u32_of_range h0 h32
  have hc2 : castVal STy.int STy.u32 (.int 1) = .ok (.int 1) :=
    castVal_int_u32_of_lt (n := 1) (by decide)
  have hvar : Sealean.C.Source.evalExpr
      (Env.update (Sealean.C.Source.bindParams [] []) "x" (.int (n : Int))) Mem.empty
      (.var "x" STy.u32) = .ok (.int (n : Int)) := rfl
  have h1 : castVal (SExpr.var "x" STy.u32).ty STy.u32 (.int (n : Int)) =
      .ok (.int (n : Int)) := hc1
  have h2 : castVal (SExpr.num 1 STy.int).ty STy.u32 (.int 1) =
      .ok (.int 1) := hc2
  have h3 : Val.arith STy.u32.target (arithOpToVal SArithOp.add)
      (.int (n : Int)) (.int 1) = .ok (.int ((n : Int) + 1)) :=
    val_arith_add_u32_one hn
  rw [Sealean.C.Source.Fragment.frag_evalExpr_arith
    (env := Env.update (Sealean.C.Source.bindParams [] []) "x" (.int (n : Int)))
    (m := Mem.empty) (op := .add) (a := .var "x" STy.u32) (b := .num 1 STy.int)
    (t := STy.u32) (va := .int (n : Int)) (vb := .int 1) hvar rfl]
  simp [h1, h2, h3]

private def bindMem₁ : Mem :=
  match bindMem.store .u32 1 0 (.int 1) with
  | .ok m' => m'
  | .error _ => bindMem

private def bindMem₂ : Mem :=
  match bindMem₁.store .u32 1 0 (.int 2) with
  | .ok m' => m'
  | .error _ => bindMem₁

private theorem run_of_halts_aux {p : Program} {entry : String}
    {args : List Val} {m : Mem} {v : Val} {m' : Mem} {f : SFunc}
    (hlookup : p.lookup entry = some f)
    (hhalts : SHaltsTo (initState f p args m) (.ret v m')) :
    Compare.Run p entry args m ⟨v, m'⟩ := by
  refine ⟨⟨f, hlookup, hhalts⟩, f, hlookup, hhalts, ?_, ?_, ?_⟩
  · intro v' m' h'
    have heq := SHaltsTo_deterministic h' hhalts
    cases heq
    exact ⟨rfl, rfl⟩
  · intro fl hfl
    have heq := SHaltsTo_deterministic hfl hhalts
    cases heq
  · intro hdiv
    exact SDiverges_not_halts hdiv hhalts

private theorem clientProgram_helper_lookup (h : SFunc) (hne : h.name ≠ "client") :
    (clientProgram h).lookup h.name = some h := by
  have hne' : ¬ (("client" : String) = h.name) := fun heq => hne heq.symm
  unfold clientProgram Program.lookup
  simp [clientFunc, hne']

private theorem clientRun_of_bodyRun {h : SFunc} {m : Mem} {v : Val} {m' : Mem}
    (hne : h.name ≠ "client") (hparams : h.params = [])
    (hret : h.ret = STy.u32)
    (hb : BodyRun (clientProgram h) h [] m clientBodyContinuation v m') :
    Compare.Run (clientProgram h) "client" [] m ⟨v, m'⟩ := by
  obtain ⟨n, e, env', kw, hbody, hpass, he, hcastV⟩ := hb
  have hfn : (clientProgram h).lookup h.name = some h := clientProgram_helper_lookup h hne
  have hargs : Sealean.C.Source.evalArgs (fun _ => none) m []
      (h.params.map (·.2)) = .ok [] := by
    rw [hparams]
    rfl
  have hcastV' : castVal e.ty STy.u32 v = .ok v := by
    rw [← hret]
    exact hcastV
  have hcast : castVal h.ret STy.u32 v = .ok v := by
    rw [hret]
    exact castVal_u32_self hcastV'
  obtain ⟨n', hrunCall⟩ := sStep_call_body_run_some
    (p := clientProgram h) (fname := h.name) (f := h)
    (argsText := []) (env := fun _ => none) (m := m) (retTy := STy.u32)
    (x := "r") (t := STy.u32)
    (rest := .ret (some (.var "r" STy.u32))) (k := SCont.stop)
    (vs := []) (n := n) (e := e) (env' := env') (kw := kw)
    (v := v) (vRet := v) (v' := v) (m' := m')
    hfn hargs hbody hpass he hcastV hcast
  have hstep1 : SStep (initState (clientFunc h.name) (clientProgram h) [] m)
      (.step ⟨Sealean.C.Source.bindParams [] [], m, clientProgram h, STy.u32,
        .call h.name [] (some ("r", STy.u32)),
        .seq (.ret (some (.var "r" STy.u32))) SCont.stop⟩) :=
    SStep.seqStep
  have hrun1 : SRunN (initState (clientFunc h.name) (clientProgram h) [] m) 1
      (.step ⟨Sealean.C.Source.bindParams [] [], m, clientProgram h, STy.u32,
        .call h.name [] (some ("r", STy.u32)),
        .seq (.ret (some (.var "r" STy.u32))) SCont.stop⟩) :=
    SRunN.step hstep1 (SRunN.zero _)
  have hrun2 : SRunN (initState (clientFunc h.name) (clientProgram h) [] m) (1 + n')
      (.step ⟨Env.update (fun _ => none) "r" v, m', clientProgram h, STy.u32,
        .ret (some (.var "r" STy.u32)), SCont.stop⟩) :=
    sRunN_append hrun1 hrunCall
  have hstepRet : SStep
      ⟨Env.update (fun _ => none) "r" v, m', clientProgram h, STy.u32,
        .ret (some (.var "r" STy.u32)), SCont.stop⟩ (.ret v m') :=
    SStep.retSome (v := v) (v' := v) rfl
      (castVal_u32_self (src := e.ty) hcastV') (SResumeRet.stop v)
  have hrunRet : SRunN
      ⟨Env.update (fun _ => none) "r" v, m', clientProgram h, STy.u32,
        .ret (some (.var "r" STy.u32)), SCont.stop⟩ 1 (.ret v m') :=
    SRunN.ret hstepRet
  have htotal : SRunN (initState (clientFunc h.name) (clientProgram h) [] m)
      (1 + n' + 1) (.ret v m') :=
    sRunN_append hrun2 hrunRet
  exact run_of_halts_aux (p := clientProgram h) (entry := "client")
    (args := []) (m := m) (v := v) (m' := m') (f := clientFunc h.name)
    rfl (SHaltsTo.ret htotal)

private theorem evalCond_ne_i_one {env : Env} {m : Mem}
    (henv : env "i" = some (.int 1)) :
    Sealean.C.Source.evalCond env m
      (.cmp SCmpOp.ne (.var "i" STy.u32) (.num 0 STy.int)) = .ok true := by
  have ha : Sealean.C.Source.evalExpr env m (.var "i" STy.u32) = .ok (.int 1) := by
    simp [Sealean.C.Source.evalExpr, henv]
  have hb : Sealean.C.Source.evalExpr env m (.num 0 STy.int) = .ok (.int 0) := rfl
  have hcmp := Sealean.C.Source.Fragment.frag_evalExpr_cmp
    (op := SCmpOp.ne) (a := .var "i" STy.u32) (b := .num 0 STy.int)
    (tc := STy.u32) (va := .int 1) (vb := .int 0) (env := env) (m := m)
    rfl ha hb
  unfold Sealean.C.Source.evalCond
  rw [hcmp]
  rfl

private theorem evalCond_ne_i_zero {env : Env} {m : Mem}
    (henv : env "i" = some (.int 0)) :
    Sealean.C.Source.evalCond env m
      (.cmp SCmpOp.ne (.var "i" STy.u32) (.num 0 STy.int)) = .ok false := by
  have ha : Sealean.C.Source.evalExpr env m (.var "i" STy.u32) = .ok (.int 0) := by
    simp [Sealean.C.Source.evalExpr, henv]
  have hb : Sealean.C.Source.evalExpr env m (.num 0 STy.int) = .ok (.int 0) := rfl
  have hcmp := Sealean.C.Source.Fragment.frag_evalExpr_cmp
    (op := SCmpOp.ne) (a := .var "i" STy.u32) (b := .num 0 STy.int)
    (tc := STy.u32) (va := .int 0) (vb := .int 0) (env := env) (m := m)
    rfl ha hb
  unfold Sealean.C.Source.evalCond
  rw [hcmp]
  rfl

private theorem retNone_halts (env : Env) :
    SHaltsTo ⟨env, Mem.empty, { funcs := [] }, STy.void, .ret none, SCont.stop⟩
      (.ret .undef Mem.empty) :=
  SHaltsTo.ret (SRunN.ret (SStep.retNone rfl (SResumeRet.stop .undef)))

theorem membership_implies_verified {P : Procedure} {c : SequentialContract} (h : ContractTyping P c) : Compare.Verified P.prog P.entry c := by
  obtain ⟨hfaults, hassume, hmem⟩ := h
  have hsatisfies : c.Satisfies [] P.prog P.entry := by
    intro args m hpre
    have hmemC : (⟨args, m, Footprint.empty⟩ : Config) ∈ Proc P (ContractOutput c) :=
      hmem args m hpre
    obtain ⟨_, r, hrun, hrel, hrest⟩ := Proc.member_iff.mp hmemC
    obtain ⟨hcr, hmax⟩ := hrun
    obtain ⟨f, hlookup, hhalts, _huniq, hnofault, _hnodiv⟩ := hmax
    refine ⟨r, hcr, hrel, hrest.1.1, ?_, ?_⟩
    · intro fl hfl
      obtain ⟨f', hlookup', hflhalts⟩ := hfl
      have hf' : f' = f := Option.some.inj (hlookup'.symm.trans hlookup)
      subst hf'
      exact (hnofault fl hflhalts).elim
    · intro pair hpair
      rw [hassume] at hpair
      cases hpair
  have hframe : ContractFrame P.prog P.entry c := by
    refine ⟨?_, ?_⟩
    · intro args m hpre r hret
      have hmemC : (⟨args, m, Footprint.empty⟩ : Config) ∈ Proc P (ContractOutput c) :=
        hmem args m hpre
      obtain ⟨_, r₀, hrun, _hrel, hrest⟩ := Proc.member_iff.mp hmemC
      obtain ⟨_hcr₀, hmax₀⟩ := hrun
      obtain ⟨f₀, hlookup₀, hhalts₀, _⟩ := hmax₀
      obtain ⟨f, hlookup, hhalts⟩ := hret
      have hf : f = f₀ := Option.some.inj (hlookup.symm.trans hlookup₀)
      subst hf
      have heq := SHaltsTo_deterministic hhalts hhalts₀
      injection heq with _ hm
      rw [hm]
      exact hrest
    · intro args m hpre fl hfl
      have hmemC : (⟨args, m, Footprint.empty⟩ : Config) ∈ Proc P (ContractOutput c) :=
        hmem args m hpre
      obtain ⟨_, r₀, hrun, _hrel, _hrest⟩ := Proc.member_iff.mp hmemC
      obtain ⟨_hcr₀, hmax₀⟩ := hrun
      obtain ⟨f₀, hlookup₀, _hhalts₀, _huniq, hnofault, _hnodiv⟩ := hmax₀
      obtain ⟨f, hlookup, hhalts⟩ := hfl
      have hf : f = f₀ := Option.some.inj (hlookup.symm.trans hlookup₀)
      subst hf
      exact (hnofault fl hhalts).elim
  exact ⟨hfaults, hassume, hsatisfies, hframe⟩

theorem rule_return (T : CType) (env : Env) (m : Mem) (p : Program) (retTy : STy) (e : SExpr) (v v' : Val) (he : evalExpr env m e = .ok v) (hc : castVal e.ty retTy v = .ok v') (hpre : T.pre ⟨env, m, p, retTy, .ret (some e), .stop⟩) (hpost : T.post ⟨env, m, p, retTy, .ret (some e), .stop⟩ v' m) : T.Member ⟨env, m, p, retTy, .ret (some e), .stop⟩ := by
  have hstep : SStep ⟨env, m, p, retTy, .ret (some e), SCont.stop⟩ (.ret v' m) :=
    SStep.retSome he hc (SResumeRet.stop v')
  exact ⟨hpre, v', m, SHaltsTo.ret (SRunN.ret hstep), hpost,
    WithinFootprint.refl m T.fp⟩

theorem rule_load (T : CType) (env : Env) (m m' : Mem) (p : Program) (retTy : STy) (x : VarName) (ty elemTy : STy) (a i : SExpr) (rest : SStmt) (k : SCont) (b b' : Block) (o o' : Offset) (j : Int) (c : Chunk) (v v' v'' : Val) (ha : evalExpr env m a = .ok (.ptr b o)) (hi : evalExpr env m i = .ok (.int j)) (hptr : m.ptrAdd (.ptr b o) (Ty.interpret i.ty.target j * (Ty.sizeOf elemTy.target : Int)) = .ok (.ptr b' o')) (hchunk : Chunk.ofTy? elemTy.target = some c) (hload : m.load c b' o' = .ok v) (hcast : castVal elemTy ty v = .ok v') (hcont : SHaltsTo ⟨Env.update env x v', m, p, retTy, rest, k⟩ (.ret v'' m')) (hpre : T.pre ⟨env, m, p, retTy, .seq (.decl x ty (.index a i elemTy)) rest, k⟩) (hpost : T.post ⟨env, m, p, retTy, .seq (.decl x ty (.index a i elemTy)) rest, k⟩ v'' m') (hfp : WithinFootprint m m' T.fp) : T.Member ⟨env, m, p, retTy, .seq (.decl x ty (.index a i elemTy)) rest, k⟩ := by
  have he : Sealean.C.Source.evalExpr env m (.index a i elemTy) = .ok v := by
    rw [Sealean.C.Source.Fragment.frag_evalExpr_index (t := elemTy) ha hi]
    simp [hptr, hchunk, hload]
  have hstep1 : SStep ⟨env, m, p, retTy,
      .seq (.decl x ty (.index a i elemTy)) rest, k⟩
      (.step ⟨env, m, p, retTy, .decl x ty (.index a i elemTy), .seq rest k⟩) :=
    SStep.seqStep
  have hstep2 : SStep ⟨env, m, p, retTy, .decl x ty (.index a i elemTy), .seq rest k⟩
      (.step ⟨Env.update env x v', m, p, retTy, rest, k⟩) :=
    SStep.declOk he hcast SResume.seq
  have hrun : SRunN ⟨env, m, p, retTy,
      .seq (.decl x ty (.index a i elemTy)) rest, k⟩ 2
      (.step ⟨Env.update env x v', m, p, retTy, rest, k⟩) :=
    SRunN.step hstep1 (SRunN.step hstep2 (SRunN.zero _))
  exact ⟨hpre, v'', m', SHaltsTo_append_run hrun hcont, hpost, hfp⟩

theorem rule_store (T : CType) (env : Env) (m m' m'' : Mem) (p : Program) (retTy : STy) (a i : SExpr) (elemTy : STy) (rhs : SExpr) (rest : SStmt) (k : SCont) (b b' : Block) (o o' : Offset) (j : Int) (c : Chunk) (v v' v'' : Val) (hrhs : evalExpr env m rhs = .ok v) (hcast : castVal rhs.ty elemTy v = .ok v') (ha : evalExpr env m a = .ok (.ptr b o)) (hi : evalExpr env m i = .ok (.int j)) (hptr : m.ptrAdd (.ptr b o) (Ty.interpret i.ty.target j * (Ty.sizeOf elemTy.target : Int)) = .ok (.ptr b' o')) (hchunk : Chunk.ofTy? elemTy.target = some c) (hstore : m.store c b' o' v' = .ok m') (hcont : SHaltsTo ⟨env, m', p, retTy, rest, k⟩ (.ret v'' m'')) (hsub : FootprintSubset (Footprint.range b' o' c.size) T.fp) (hfp : WithinFootprint m' m'' T.fp) (hpre : T.pre ⟨env, m, p, retTy, .seq (.assign (.index a i elemTy) rhs) rest, k⟩) (hpost : T.post ⟨env, m, p, retTy, .seq (.assign (.index a i elemTy) rhs) rest, k⟩ v'' m'') : T.Member ⟨env, m, p, retTy, .seq (.assign (.index a i elemTy) rhs) rest, k⟩ := by
  have haddr : Sealean.C.Source.evalAddr env m (SLValue.index a i elemTy) = .ok (b', o') := by
    rw [Sealean.C.Source.Fragment.frag_evalAddr_index (t := elemTy) ha hi]
    simp [hptr]
  have hs : Sealean.C.Source.storeLValue env m (SLValue.index a i elemTy) rhs.ty v = .ok m' := by
    have haddr' : Sealean.C.Source.evalAddr env m (SLValue.index a i elemTy) = .ok (b', o') :=
      haddr
    simp [Sealean.C.Source.storeLValue, SLValue.ty, hcast, haddr', hchunk, hstore]
  have hstep1 : SStep ⟨env, m, p, retTy,
      .seq (.assign (.index a i elemTy) rhs) rest, k⟩
      (.step ⟨env, m, p, retTy, .assign (.index a i elemTy) rhs, .seq rest k⟩) :=
    SStep.seqStep
  have hstep2 : SStep ⟨env, m, p, retTy, .assign (.index a i elemTy) rhs, .seq rest k⟩
      (.step ⟨env, m', p, retTy, rest, k⟩) :=
    SStep.assignHeap hrhs hs SResume.seq
  have hrun : SRunN ⟨env, m, p, retTy,
      .seq (.assign (.index a i elemTy) rhs) rest, k⟩ 2
      (.step ⟨env, m', p, retTy, rest, k⟩) :=
    SRunN.step hstep1 (SRunN.step hstep2 (SRunN.zero _))
  have hwf0 : WithinFootprint m m' T.fp :=
    WithinFootprint.mono (mem_store_withinFootprint hstore) hsub
  have hwf : WithinFootprint m m'' T.fp := WithinFootprint.trans hwf0 hfp
  exact ⟨hpre, v'', m'', SHaltsTo_append_run hrun hcont, hpost, hwf⟩

theorem rule_let (T : CType) (env : Env) (m m' : Mem) (p : Program) (retTy : STy) (x : VarName) (t : STy) (e : SExpr) (rest : SStmt) (k : SCont) (v v' v'' : Val) (he : evalExpr env m e = .ok v) (hc : castVal e.ty t v = .ok v') (hcont : SHaltsTo ⟨Env.update env x v', m, p, retTy, rest, k⟩ (.ret v'' m')) (hpre : T.pre ⟨env, m, p, retTy, .seq (.decl x t e) rest, k⟩) (hpost : T.post ⟨env, m, p, retTy, .seq (.decl x t e) rest, k⟩ v'' m') (hfp : WithinFootprint m m' T.fp) : T.Member ⟨env, m, p, retTy, .seq (.decl x t e) rest, k⟩ := by
  have hstep1 : SStep ⟨env, m, p, retTy, .seq (.decl x t e) rest, k⟩
      (.step ⟨env, m, p, retTy, .decl x t e, .seq rest k⟩) :=
    SStep.seqStep
  have hstep2 : SStep ⟨env, m, p, retTy, .decl x t e, .seq rest k⟩
      (.step ⟨Env.update env x v', m, p, retTy, rest, k⟩) :=
    SStep.declOk he hc SResume.seq
  have hrun : SRunN ⟨env, m, p, retTy, .seq (.decl x t e) rest, k⟩ 2
      (.step ⟨Env.update env x v', m, p, retTy, rest, k⟩) :=
    SRunN.step hstep1 (SRunN.step hstep2 (SRunN.zero _))
  exact ⟨hpre, v'', m', SHaltsTo_append_run hrun hcont, hpost, hfp⟩

theorem rule_bind (env : Env) (m : Mem) (p : Program) (retTy : STy) (a b : SStmt) (k : SCont) (o : SOutcome) : SHaltsTo ⟨env, m, p, retTy, .seq a b, k⟩ o ↔ SHaltsTo ⟨env, m, p, retTy, a, .seq b k⟩ o := by
  constructor
  · intro h
    exact SHaltsTo_of_step SStep.seqStep h
  · intro h
    exact SHaltsTo_of_step_back SStep.seqStep h

theorem bind_first_effect_once : ∃ (m₁ m₂ : Mem), SHaltsTo (initState bindOnceFunc bindOnceProg [.ptr 1 0] bindMem) (.ret (.int 1) m₁) ∧ SHaltsTo (initState bindDupFunc bindDupProg [.ptr 1 0] bindMem) (.ret (.int 2) m₂) ∧ wordAt m₁ ⟨1, 0, 4⟩ = some 1 ∧ wordAt m₂ ⟨1, 0, 4⟩ = some 2 := by
  have hstep1 : SStep (initState bindOnceFunc bindOnceProg [.ptr 1 0] bindMem)
      (.step ⟨Sealean.C.Source.bindParams bindOnceFunc.params [.ptr 1 0], bindMem,
        bindOnceProg, STy.u32, bindIncStmt, .seq bindLoadStmt SCont.stop⟩) :=
    SStep.seqStep
  have he1 : Sealean.C.Source.evalExpr
      (Sealean.C.Source.bindParams bindOnceFunc.params [.ptr 1 0]) bindMem
      (SExpr.arith SArithOp.add
        (SExpr.index (SExpr.var "word" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num 1 STy.int) STy.u32) = .ok (.int 1) := rfl
  have hs1 : storeLValue
      (Sealean.C.Source.bindParams bindOnceFunc.params [.ptr 1 0]) bindMem
      (.index (SExpr.var "word" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
      STy.u32 (.int 1) = .ok bindMem₁ := rfl
  have hstep2 : SStep
      ⟨Sealean.C.Source.bindParams bindOnceFunc.params [.ptr 1 0], bindMem,
        bindOnceProg, STy.u32, bindIncStmt, .seq bindLoadStmt SCont.stop⟩
      (.step ⟨Sealean.C.Source.bindParams bindOnceFunc.params [.ptr 1 0], bindMem₁,
        bindOnceProg, STy.u32, bindLoadStmt, SCont.stop⟩) :=
    SStep.assignHeap he1 hs1 SResume.seq
  have heL1 : Sealean.C.Source.evalExpr
      (Sealean.C.Source.bindParams bindOnceFunc.params [.ptr 1 0]) bindMem₁
      (SExpr.index (SExpr.var "word" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
      = .ok (.int 1) := rfl
  have hstep3 : SStep
      ⟨Sealean.C.Source.bindParams bindOnceFunc.params [.ptr 1 0], bindMem₁,
        bindOnceProg, STy.u32, bindLoadStmt, SCont.stop⟩ (.ret (.int 1) bindMem₁) :=
    SStep.retSome (v := .int 1) (v' := .int 1) heL1 rfl (SResumeRet.stop (.int 1))
  have hOnce : SHaltsTo (initState bindOnceFunc bindOnceProg [.ptr 1 0] bindMem)
      (.ret (.int 1) bindMem₁) :=
    SHaltsTo.ret (SRunN.step hstep1 (SRunN.step hstep2 (SRunN.ret hstep3)))
  have hstep1' : SStep (initState bindDupFunc bindDupProg [.ptr 1 0] bindMem)
      (.step ⟨Sealean.C.Source.bindParams bindDupFunc.params [.ptr 1 0], bindMem,
        bindDupProg, STy.u32, bindIncStmt,
        .seq (.seq bindIncStmt bindLoadStmt) SCont.stop⟩) :=
    SStep.seqStep
  have he1' : Sealean.C.Source.evalExpr
      (Sealean.C.Source.bindParams bindDupFunc.params [.ptr 1 0]) bindMem
      (SExpr.arith SArithOp.add
        (SExpr.index (SExpr.var "word" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num 1 STy.int) STy.u32) = .ok (.int 1) := rfl
  have hs1' : storeLValue
      (Sealean.C.Source.bindParams bindDupFunc.params [.ptr 1 0]) bindMem
      (.index (SExpr.var "word" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
      STy.u32 (.int 1) = .ok bindMem₁ := rfl
  have hstep2' : SStep
      ⟨Sealean.C.Source.bindParams bindDupFunc.params [.ptr 1 0], bindMem,
        bindDupProg, STy.u32, bindIncStmt,
        .seq (.seq bindIncStmt bindLoadStmt) SCont.stop⟩
      (.step ⟨Sealean.C.Source.bindParams bindDupFunc.params [.ptr 1 0], bindMem₁,
        bindDupProg, STy.u32, .seq bindIncStmt bindLoadStmt, SCont.stop⟩) :=
    SStep.assignHeap he1' hs1' SResume.seq
  have hstep3' : SStep
      ⟨Sealean.C.Source.bindParams bindDupFunc.params [.ptr 1 0], bindMem₁,
        bindDupProg, STy.u32, .seq bindIncStmt bindLoadStmt, SCont.stop⟩
      (.step ⟨Sealean.C.Source.bindParams bindDupFunc.params [.ptr 1 0], bindMem₁,
        bindDupProg, STy.u32, bindIncStmt, .seq bindLoadStmt SCont.stop⟩) :=
    SStep.seqStep
  have he2 : Sealean.C.Source.evalExpr
      (Sealean.C.Source.bindParams bindDupFunc.params [.ptr 1 0]) bindMem₁
      (SExpr.arith SArithOp.add
        (SExpr.index (SExpr.var "word" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
        (SExpr.num 1 STy.int) STy.u32) = .ok (.int 2) := rfl
  have hs2 : storeLValue
      (Sealean.C.Source.bindParams bindDupFunc.params [.ptr 1 0]) bindMem₁
      (.index (SExpr.var "word" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
      STy.u32 (.int 2) = .ok bindMem₂ := rfl
  have hstep4' : SStep
      ⟨Sealean.C.Source.bindParams bindDupFunc.params [.ptr 1 0], bindMem₁,
        bindDupProg, STy.u32, bindIncStmt, .seq bindLoadStmt SCont.stop⟩
      (.step ⟨Sealean.C.Source.bindParams bindDupFunc.params [.ptr 1 0], bindMem₂,
        bindDupProg, STy.u32, bindLoadStmt, SCont.stop⟩) :=
    SStep.assignHeap he2 hs2 SResume.seq
  have heL2 : Sealean.C.Source.evalExpr
      (Sealean.C.Source.bindParams bindDupFunc.params [.ptr 1 0]) bindMem₂
      (SExpr.index (SExpr.var "word" (STy.ptr STy.u32)) (SExpr.num 0 STy.int) STy.u32)
      = .ok (.int 2) := rfl
  have hstep5' : SStep
      ⟨Sealean.C.Source.bindParams bindDupFunc.params [.ptr 1 0], bindMem₂,
        bindDupProg, STy.u32, bindLoadStmt, SCont.stop⟩ (.ret (.int 2) bindMem₂) :=
    SStep.retSome (v := .int 2) (v' := .int 2) heL2 rfl (SResumeRet.stop (.int 2))
  have hDup : SHaltsTo (initState bindDupFunc bindDupProg [.ptr 1 0] bindMem)
      (.ret (.int 2) bindMem₂) :=
    SHaltsTo.ret (SRunN.step hstep1'
      (SRunN.step hstep2' (SRunN.step hstep3'
        (SRunN.step hstep4' (SRunN.ret hstep5')))))
  exact ⟨bindMem₁, bindMem₂, hOnce, hDup, rfl, rfl⟩

theorem bind_dependent_example (n : Nat) (hn : n < 2 ^ 31) : (bindDepType n).Member (initState (bindDepFunc n) (bindDepProg n) [] Mem.empty) := by
  have h0 : 0 ≤ (n : Int) := Int.natCast_nonneg n
  have h31 : (n : Int) < (2 : Int) ^ 31 := by
    have h : (n : Int) < ((2 ^ 31 : Nat) : Int) := Int.ofNat_lt.mpr hn
    simpa using h
  have h32 : (n : Int) < (2 : Int) ^ 32 := by omega
  have hcastX : castVal STy.int STy.u32 (.int (n : Int)) = .ok (.int (n : Int)) :=
    castVal_int_u32_of_lt hn
  have hcastY : castVal STy.u32 STy.u32 (.int ((n : Int) + 1)) =
      .ok (.int ((n : Int) + 1)) :=
    castVal_u32_u32_of_range (by omega) (by omega)
  have hstep1 : SStep (initState (bindDepFunc n) (bindDepProg n) [] Mem.empty)
      (.step ⟨Sealean.C.Source.bindParams [] [], Mem.empty, bindDepProg n, STy.u32,
        .decl "x" STy.u32 (.num n STy.int),
        .seq (.seq (.decl "y" STy.u32
            (.arith SArithOp.add (.var "x" STy.u32) (.num 1 STy.int) STy.u32))
          (.ret (some (.var "y" STy.u32)))) SCont.stop⟩) :=
    SStep.seqStep
  have hstep2 : SStep
      ⟨Sealean.C.Source.bindParams [] [], Mem.empty, bindDepProg n, STy.u32,
        .decl "x" STy.u32 (.num n STy.int),
        .seq (.seq (.decl "y" STy.u32
            (.arith SArithOp.add (.var "x" STy.u32) (.num 1 STy.int) STy.u32))
          (.ret (some (.var "y" STy.u32)))) SCont.stop⟩
      (.step ⟨Env.update (Sealean.C.Source.bindParams [] []) "x" (.int (n : Int)),
        Mem.empty, bindDepProg n, STy.u32,
        .seq (.decl "y" STy.u32
            (.arith SArithOp.add (.var "x" STy.u32) (.num 1 STy.int) STy.u32))
          (.ret (some (.var "y" STy.u32))), SCont.stop⟩) :=
    SStep.declOk (v := .int (n : Int)) (v' := .int (n : Int)) rfl hcastX SResume.seq
  have hstep3 : SStep
      ⟨Env.update (Sealean.C.Source.bindParams [] []) "x" (.int (n : Int)),
        Mem.empty, bindDepProg n, STy.u32,
        .seq (.decl "y" STy.u32
            (.arith SArithOp.add (.var "x" STy.u32) (.num 1 STy.int) STy.u32))
          (.ret (some (.var "y" STy.u32))), SCont.stop⟩
      (.step ⟨Env.update (Sealean.C.Source.bindParams [] []) "x" (.int (n : Int)),
        Mem.empty, bindDepProg n, STy.u32,
        .decl "y" STy.u32
          (.arith SArithOp.add (.var "x" STy.u32) (.num 1 STy.int) STy.u32),
        .seq (.ret (some (.var "y" STy.u32))) SCont.stop⟩) :=
    SStep.seqStep
  have hstep4 : SStep
      ⟨Env.update (Sealean.C.Source.bindParams [] []) "x" (.int (n : Int)),
        Mem.empty, bindDepProg n, STy.u32,
        .decl "y" STy.u32
          (.arith SArithOp.add (.var "x" STy.u32) (.num 1 STy.int) STy.u32),
        .seq (.ret (some (.var "y" STy.u32))) SCont.stop⟩
      (.step ⟨Env.update
          (Env.update (Sealean.C.Source.bindParams [] []) "x" (.int (n : Int)))
          "y" (.int ((n : Int) + 1)),
        Mem.empty, bindDepProg n, STy.u32,
        .ret (some (.var "y" STy.u32)), SCont.stop⟩) :=
    SStep.declOk (v := .int ((n : Int) + 1)) (v' := .int ((n : Int) + 1))
      (evalExpr_add_one hn) hcastY SResume.seq
  have heY : Sealean.C.Source.evalExpr
      (Env.update
        (Env.update (Sealean.C.Source.bindParams [] []) "x" (.int (n : Int)))
        "y" (.int ((n : Int) + 1)))
      Mem.empty (.var "y" STy.u32) = .ok (.int ((n : Int) + 1)) := rfl
  have hstep5 : SStep
      ⟨Env.update
          (Env.update (Sealean.C.Source.bindParams [] []) "x" (.int (n : Int)))
          "y" (.int ((n : Int) + 1)),
        Mem.empty, bindDepProg n, STy.u32,
        .ret (some (.var "y" STy.u32)), SCont.stop⟩
      (.ret (.int ((n : Int) + 1)) Mem.empty) :=
    SStep.retSome (v := .int ((n : Int) + 1)) (v' := .int ((n : Int) + 1))
      heY hcastY (SResumeRet.stop (.int ((n : Int) + 1)))
  have hrun : SRunN (initState (bindDepFunc n) (bindDepProg n) [] Mem.empty) 5
      (.ret (.int ((n : Int) + 1)) Mem.empty) :=
    SRunN.step hstep1 (SRunN.step hstep2 (SRunN.step hstep3
      (SRunN.step hstep4 (SRunN.ret hstep5))))
  exact ⟨rfl, .int ((n : Int) + 1), Mem.empty,
    SHaltsTo.ret hrun, ⟨rfl, rfl⟩, WithinFootprint.refl Mem.empty Footprint.empty⟩

theorem rule_consequence (T T' : CType) (s : SState) (hpre : ∀ s, T.pre s → T'.pre s) (hpost : ∀ s v m, T.post s v m → T'.post s v m) (hfp : FootprintSubset T.fp T'.fp) (h : T.Member s) : T'.Member s := by
  obtain ⟨hp, v, m, hhalts, hpo, hwf⟩ := h
  exact ⟨hpre s hp, v, m, hhalts, hpost s v m hpo, WithinFootprint.mono hwf hfp⟩

theorem rule_frame (T : CType) (s : SState) (F : Footprint) (h : T.Member s) : ({ T with fp := T.fp.union F }).Member s := by
  obtain ⟨hp, v, m, hhalts, hpo, hwf⟩ := h
  exact ⟨hp, v, m, hhalts, hpo,
    WithinFootprint.mono hwf (FootprintSubset.union_left T.fp F)⟩

theorem rule_frame_verified {p : Program} {entry : String} {c : SequentialContract} (h : Compare.Verified p entry c) (F : Footprint) : Compare.Verified p entry { c with footprint := c.footprint.union F } := by
  obtain ⟨hfaults, hassume, hsat, hframe⟩ := h
  refine ⟨hfaults, hassume, ?_, ?_⟩
  · intro args m hpre
    obtain ⟨r, hcr, hpost, hagree, hffault, hass⟩ := hsat args m hpre
    refine ⟨r, hcr, hpost, ?_, hffault, hass⟩
    intro b o hnot
    exact hagree b o (fun hmem =>
      hnot ((Footprint.mem_union c.footprint F ⟨b, o⟩).mpr (Or.inl hmem)))
  · refine ⟨?_, hframe.2⟩
    intro args m hpre r hcr
    exact WithinFootprint.mono (hframe.1 args m hpre r hcr)
      (FootprintSubset.union_left c.footprint F)

theorem frame_preserved {p : Program} {entry : String} {c : SequentialContract} (h : Compare.Verified p entry c) {args : List Val} {m : Mem} {r : SourceResult} (hpre : c.pre args m) (hret : CReturns p entry args m r) {l : Loc} (hnot : l ∉ c.footprint) : m.cell? l.block l.off = r.mem.cell? l.block l.off := by
  cases l with
  | mk b o =>
    have hwf : WithinFootprint m r.mem c.footprint :=
      h.2.2.2.1 args m hpre r hret
    exact hwf.1.1 b o (fun hmem => hnot hmem)

theorem rule_call (T : CType) (env : Env) (m m' m'' : Mem) (p : Program) (retTy : STy) (fname : String) (args : List SExpr) (x : VarName) (t : STy) (rest : SStmt) (k : SCont) (fn : SFunc) (vs : List Val) (e : SExpr) (env' : Env) (kw : SCont) (v vRet v' v'' : Val) (n : Nat) (hfn : p.lookup fname = some fn) (hargs : evalArgs env m args (fn.params.map (·.2)) = .ok vs) (hbody : SRunN ⟨bindParams fn.params vs, m, p, fn.ret, fn.body, .frame env (some (x, t)) retTy (.seq rest k)⟩ n (.step ⟨env', m', p, fn.ret, .ret (some e), kw⟩)) (hpass : RetPass kw (.frame env (some (x, t)) retTy (.seq rest k))) (he : evalExpr env' m' e = .ok v) (hretCast : castVal e.ty fn.ret v = .ok vRet) (hcast : castVal fn.ret t vRet = .ok v') (hcont : SHaltsTo ⟨Env.update env x v', m', p, retTy, rest, k⟩ (.ret v'' m'')) (hpre : T.pre ⟨env, m, p, retTy, .seq (.call fname args (some (x, t))) rest, k⟩) (hpost : T.post ⟨env, m, p, retTy, .seq (.call fname args (some (x, t))) rest, k⟩ v'' m'') (hfp : WithinFootprint m m'' T.fp) : T.Member ⟨env, m, p, retTy, .seq (.call fname args (some (x, t))) rest, k⟩ := by
  obtain ⟨n', hrunCall⟩ := sStep_call_body_run_some
    (p := p) (fname := fname) (f := fn) (argsText := args)
    (env := env) (m := m) (retTy := retTy) (x := x) (t := t)
    (rest := rest) (k := k) (vs := vs) (n := n) (e := e)
    (env' := env') (kw := kw) (v := v) (vRet := vRet) (v' := v')
    (m' := m') hfn hargs hbody hpass he hretCast hcast
  have hrunSeq : SRunN
      ⟨env, m, p, retTy, .seq (.call fname args (some (x, t))) rest, k⟩ 1
      (.step ⟨env, m, p, retTy, .call fname args (some (x, t)), .seq rest k⟩) :=
    SRunN.step SStep.seqStep (SRunN.zero _)
  have hrunJoin : SRunN
      ⟨env, m, p, retTy, .seq (.call fname args (some (x, t))) rest, k⟩ (1 + n')
      (.step ⟨Env.update env x v', m', p, retTy, rest, k⟩) :=
    sRunN_append hrunSeq hrunCall
  exact ⟨hpre, v'', m'', SHaltsTo_append_run hrunJoin hcont, hpost, hfp⟩

theorem rule_iteration (T : CType) (env0 : Env) (m0 : Mem) (p : Program) (retTy : STy) (c : SExpr) (body rest : SStmt) (Inv : Nat → Env → Mem → Prop) (N : Nat) (hpre : T.pre ⟨env0, m0, p, retTy, .loop c body, .seq rest .stop⟩) (hInv0 : Inv N env0 m0) (hGuard : ∀ n env m, Inv n env m → ∃ b : Bool, evalCond env m c = .ok b) (hFalse : ∀ n env m, Inv n env m → evalCond env m c = .ok false → ∃ v m', SHaltsTo ⟨env, m, p, retTy, rest, .stop⟩ (.ret v m') ∧ T.post ⟨env0, m0, p, retTy, .loop c body, .seq rest .stop⟩ v m' ∧ WithinFootprint m0 m' T.fp) (hTrue : ∀ n env m, Inv n env m → evalCond env m c = .ok true → ∃ (steps : Nat) (o : SOutcome), SRunN ⟨env, m, p, retTy, body, .loop c body (.seq rest .stop)⟩ steps o ∧ ((∃ env' m' n', n' < n ∧ Inv n' env' m' ∧ evalCond env' m' c = .ok true ∧ o = .step ⟨env', m', p, retTy, body, .loop c body (.seq rest .stop)⟩) ∨ (∃ v m', o = .ret v m' ∧ T.post ⟨env0, m0, p, retTy, .loop c body, .seq rest .stop⟩ v m' ∧ WithinFootprint m0 m' T.fp) ∨ (∃ env' m' v m'', o = .step ⟨env', m', p, retTy, rest, .stop⟩ ∧ SHaltsTo ⟨env', m', p, retTy, rest, .stop⟩ (.ret v m'') ∧ T.post ⟨env0, m0, p, retTy, .loop c body, .seq rest .stop⟩ v m'' ∧ WithinFootprint m0 m'' T.fp))) : T.Member ⟨env0, m0, p, retTy, .loop c body, .seq rest .stop⟩ := by
  have hbody : ∀ n env m, Inv n env m →
      evalCond env m c = .ok true →
      ∃ v m',
        SHaltsTo ⟨env, m, p, retTy, body, .loop c body (.seq rest .stop)⟩
          (.ret v m') ∧
        T.post ⟨env0, m0, p, retTy, .loop c body, .seq rest .stop⟩ v m' ∧
        WithinFootprint m0 m' T.fp := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro env m hinv hcond
      obtain ⟨steps, o, hrun, hcase⟩ := hTrue n env m hinv hcond
      rcases hcase with ⟨env', m', n', hn', hinv', hcond', ho⟩
        | ⟨v, m', ho, hpost, hfp⟩
        | ⟨env', m', v, m'', ho, hrest, hpost, hfp⟩
      · rw [ho] at hrun
        obtain ⟨v', m'', hbody', hpost', hfp'⟩ :=
          ih n' hn' env' m' hinv' hcond'
        exact ⟨v', m'', SHaltsTo_append_run hrun hbody', hpost', hfp'⟩
      · rw [ho] at hrun
        exact ⟨v, m', SHaltsTo.ret hrun, hpost, hfp⟩
      · rw [ho] at hrun
        exact ⟨v, m'', SHaltsTo_append_run hrun hrest, hpost, hfp⟩
  obtain ⟨b, hb⟩ := hGuard N env0 m0 hInv0
  cases b with
  | false =>
      obtain ⟨v, m', hrest, hpost, hfp⟩ := hFalse N env0 m0 hInv0 hb
      have hstep : SStep ⟨env0, m0, p, retTy, .loop c body, .seq rest .stop⟩
          (.step ⟨env0, m0, p, retTy, rest, .stop⟩) :=
        SStep.loopEnter (SResume.loopFalse hb SResume.seq)
      exact ⟨hpre, v, m', SHaltsTo_of_step_back hstep hrest, hpost, hfp⟩
  | true =>
      obtain ⟨v, m', hbh, hpost, hfp⟩ := hbody N env0 m0 hInv0 hb
      have hstep : SStep ⟨env0, m0, p, retTy, .loop c body, .seq rest .stop⟩
          (.step ⟨env0, m0, p, retTy, body, .loop c body (.seq rest .stop)⟩) :=
        SStep.loopEnter (SResume.loopTrue hb)
      exact ⟨hpre, v, m', SHaltsTo_of_step_back hstep hbh, hpost, hfp⟩

theorem typed_client_congruence (h₁ h₂ : SFunc) (Out : OutputSpec Unit) (hname : h₁.name = h₂.name) (hne₁ : h₁.name ≠ "client") (hparams₁ : h₁.params = []) (hparams₂ : h₂.params = []) (hret₁ : h₁.ret = .u32) (hret₂ : h₂.ret = .u32) (hruns : ∀ m₁ m₂ : Mem, ∃ v₁ m₁' v₂ m₂', BodyRun (clientProgram h₁) h₁ [] m₁ clientBodyContinuation v₁ m₁' ∧ BodyRun (clientProgram h₂) h₂ [] m₂ clientBodyContinuation v₂ m₂' ∧ Out.rel [] m₁ v₁ m₁' ∧ Out.rel [] m₂ v₂ m₂' ∧ Out.observe ⟨v₁, m₁'⟩ = Out.observe ⟨v₂, m₂'⟩ ∧ Restores Out m₁ ⟨v₁, m₁'⟩ ∧ Restores Out m₂ ⟨v₂, m₂'⟩) (x y : Config) (hxargs : x.args = []) (hyargs : y.args = []) (hxf : x.frame.Disjoint Out.writeFootprint) (hyf : y.frame.Disjoint Out.writeFootprint) : ProcPairRel (clientProcedure h₁) (clientProcedure h₂) Out x y := by
  have hne₂ : h₂.name ≠ "client" := by
    rw [← hname]
    exact hne₁
  obtain ⟨v₁, m₁', v₂, m₂', hb₁, hb₂, hrel₁, hrel₂, hobs, hres₁, hres₂⟩ :=
    hruns x.mem y.mem
  refine ⟨hxf, hyf, ⟨v₁, m₁'⟩, ⟨v₂, m₂'⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hxargs]
    exact clientRun_of_bodyRun hne₁ hparams₁ hret₁ hb₁
  · rw [hyargs]
    exact clientRun_of_bodyRun hne₂ hparams₂ hret₂ hb₂
  · rw [hxargs]
    exact hrel₁
  · rw [hyargs]
    exact hrel₂
  · exact hobs
  · exact hres₁
  · exact hres₂

theorem run_of_halts {p : Program} {entry : String} {args : List Val} {m : Mem} {v : Val} {m' : Mem} {f : SFunc} (hlookup : p.lookup entry = some f) (hhalts : SHaltsTo (initState f p args m) (.ret v m')) : Compare.Run p entry args m ⟨v, m'⟩ := by
  exact run_of_halts_aux hlookup hhalts

theorem not_verified_of_fault {p : Program} {entry : String} {c : SequentialContract} {args : List Val} {m : Mem} {fl : Fault} (hpre : c.pre args m) (hfl : CFaults p entry args m fl) : ¬ Compare.Verified p entry c := by
  intro hver
  obtain ⟨hfaults, _hassume, hsat, _hframe⟩ := hver
  obtain ⟨r, _hcr, _hpost, _hagree, hffault, _hass⟩ := hsat args m hpre
  have hmem : fl ∈ c.faults := hffault fl hfl
  rw [hfaults] at hmem
  cases hmem

theorem run_of_halts_witness :
    Compare.Run twoStmtProg "twoStmt" [] Mem.empty ⟨.int 1, Mem.empty⟩ := by
  exact run_of_halts (p := twoStmtProg) (entry := "twoStmt") (args := [])
    (m := Mem.empty) (v := .int 1) (m' := Mem.empty) (f := twoStmtFunc)
    rfl source_step_inhabited.1

theorem not_verified_of_fault_witness :
    ¬ Compare.Verified unresolvedProg "unresolved"
      { pre := fun _ _ => True
        post := fun _ _ _ _ => False
        footprint := Footprint.empty
        faults := []
        assumptions := [] } := by
  exact not_verified_of_fault (p := unresolvedProg) (entry := "unresolved")
    (c := { pre := fun _ _ => True
            post := fun _ _ _ _ => False
            footprint := Footprint.empty
            faults := []
            assumptions := [] })
    (args := []) (m := Mem.empty) (fl := .unboundVariable)
    trivial ⟨unresolvedFunc, rfl, source_step_inhabited.2⟩

theorem membership_implies_verified_witness :
    ContractTyping twoStmtProcedure twoStmtContract := by
  refine ⟨rfl, rfl, ?_⟩
  intro args m hpre
  obtain ⟨rfl, rfl⟩ := hpre
  rw [Proc.member_iff]
  refine ⟨?_, ⟨.int 1, Mem.empty⟩, Compare.twoStmtRun, trivial,
    WithinFootprint.refl Mem.empty Footprint.empty⟩
  intro l hl
  exact False.elim (Footprint.mem_empty l hl)

theorem rule_return_witness :
    CType.Member
      { pre := fun _ => True
        post := fun _ v m => v = .int 1 ∧ m = Mem.empty
        fp := Footprint.empty }
      ⟨fun _ => none, Mem.empty, { funcs := [] }, STy.u32,
       .ret (some (.num 1 STy.int)), SCont.stop⟩ := by
  exact rule_return
    { pre := fun _ => True
      post := fun _ v m => v = .int 1 ∧ m = Mem.empty
      fp := Footprint.empty }
    (fun _ => none) Mem.empty { funcs := [] } STy.u32
    (.num 1 STy.int) (.int 1) (.int 1) rfl rfl trivial ⟨rfl, rfl⟩

theorem rule_load_witness :
    CType.Member
      { pre := fun _ => True
        post := fun _ v m => v = .int 0 ∧ m = zeroWordMem
        fp := Footprint.empty }
      ⟨wordEnv, zeroWordMem, { funcs := [] }, STy.u32,
       .seq (.decl "x" STy.u32
         (.index (.var "word" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32))
         (.ret (some (.var "x" STy.u32))), SCont.stop⟩ := by
  have hcont : SHaltsTo
      ⟨Env.update wordEnv "x" (.int 0), zeroWordMem, { funcs := [] }, STy.u32,
        .ret (some (.var "x" STy.u32)), SCont.stop⟩
      (.ret (.int 0) zeroWordMem) :=
    SHaltsTo.ret (SRunN.ret
      (SStep.retSome (v := .int 0) (v' := .int 0) rfl rfl
        (SResumeRet.stop (.int 0))))
  refine rule_load
    { pre := fun _ => True
      post := fun _ v m => v = .int 0 ∧ m = zeroWordMem
      fp := Footprint.empty }
    wordEnv zeroWordMem zeroWordMem { funcs := [] } STy.u32
    "x" STy.u32 STy.u32
    (.var "word" (STy.ptr STy.u32)) (.num 0 STy.int)
    (.ret (some (.var "x" STy.u32))) SCont.stop
    1 1 0 0 0 Chunk.u32 (.int 0) (.int 0) (.int 0)
    rfl rfl rfl rfl rfl rfl hcont trivial ⟨rfl, rfl⟩
    (WithinFootprint.refl zeroWordMem Footprint.empty)

theorem rule_store_witness :
    CType.Member
      { pre := fun _ => True
        post := fun _ v _ => v = .int 0
        fp := Footprint.range 1 0 4 }
      ⟨wordEnv, zeroWordMem, { funcs := [] }, STy.u32,
       .seq (.assign
         (.index (.var "word" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32)
         (.num 7 STy.int))
         (.ret (some (.num 0 STy.int))), SCont.stop⟩ := by
  let ms : Mem :=
    match zeroWordMem.store .u32 1 0 (.int 7) with
    | .ok m' => m'
    | .error _ => zeroWordMem
  have hstore : zeroWordMem.store .u32 1 0 (.int 7) = .ok ms := rfl
  have hcont : SHaltsTo
      ⟨wordEnv, ms, { funcs := [] }, STy.u32,
        .ret (some (.num 0 STy.int)), SCont.stop⟩
      (.ret (.int 0) ms) :=
    SHaltsTo.ret (SRunN.ret
      (SStep.retSome (v := .int 0) (v' := .int 0) rfl rfl
        (SResumeRet.stop (.int 0))))
  refine rule_store
    { pre := fun _ => True
      post := fun _ v _ => v = .int 0
      fp := Footprint.range 1 0 4 }
    wordEnv zeroWordMem ms ms { funcs := [] } STy.u32
    (.var "word" (STy.ptr STy.u32)) (.num 0 STy.int) STy.u32
    (.num 7 STy.int) (.ret (some (.num 0 STy.int))) SCont.stop
    1 1 0 0 0 Chunk.u32 (.int 7) (.int 7) (.int 0)
    rfl rfl rfl rfl rfl rfl hstore hcont
    (FootprintSubset.refl (Footprint.range 1 0 Chunk.u32.size))
    (WithinFootprint.refl ms (Footprint.range 1 0 4))
    trivial rfl

theorem rule_let_witness :
    CType.Member
      { pre := fun _ => True
        post := fun _ v m => v = .int 5 ∧ m = Mem.empty
        fp := Footprint.empty }
      ⟨fun _ => none, Mem.empty, { funcs := [] }, STy.u32,
       .seq (.decl "x" STy.u32 (.num 5 STy.int))
         (.ret (some (.var "x" STy.u32))), SCont.stop⟩ := by
  have hcont : SHaltsTo
      ⟨Env.update (fun _ => none) "x" (.int 5), Mem.empty, { funcs := [] },
        STy.u32, .ret (some (.var "x" STy.u32)), SCont.stop⟩
      (.ret (.int 5) Mem.empty) :=
    SHaltsTo.ret (SRunN.ret
      (SStep.retSome (v := .int 5) (v' := .int 5) rfl rfl
        (SResumeRet.stop (.int 5))))
  refine rule_let
    { pre := fun _ => True
      post := fun _ v m => v = .int 5 ∧ m = Mem.empty
      fp := Footprint.empty }
    (fun _ => none) Mem.empty Mem.empty { funcs := [] } STy.u32
    "x" STy.u32 (.num 5 STy.int) (.ret (some (.var "x" STy.u32))) SCont.stop
    (.int 5) (.int 5) (.int 5) rfl rfl hcont trivial ⟨rfl, rfl⟩
    (WithinFootprint.refl Mem.empty Footprint.empty)

theorem rule_bind_witness :
    SHaltsTo ⟨fun _ => none, Mem.empty, { funcs := [] }, STy.u32,
      .seq (.ret (some (.num 0 STy.int))) .skip, SCont.stop⟩
      (.ret (.int 0) Mem.empty) ∧
    SHaltsTo ⟨fun _ => none, Mem.empty, { funcs := [] }, STy.u32,
      .ret (some (.num 0 STy.int)), .seq .skip SCont.stop⟩
      (.ret (.int 0) Mem.empty) := by
  have hright : SHaltsTo ⟨fun _ => none, Mem.empty, { funcs := [] }, STy.u32,
      .ret (some (.num 0 STy.int)), .seq .skip SCont.stop⟩
      (.ret (.int 0) Mem.empty) := by
    have hstep : SStep ⟨fun _ => none, Mem.empty, { funcs := [] }, STy.u32,
        .ret (some (.num 0 STy.int)), .seq .skip SCont.stop⟩
        (.ret (.int 0) Mem.empty) :=
      SStep.retSome (v := .int 0) (v' := .int 0) rfl rfl
        (SResumeRet.seq (SResumeRet.stop (.int 0)))
    exact SHaltsTo.ret (SRunN.ret hstep)
  have hbind := rule_bind (env := fun _ => none) (m := Mem.empty)
    (p := { funcs := [] }) (retTy := STy.u32)
    (a := .ret (some (.num 0 STy.int))) (b := .skip) (k := SCont.stop)
    (o := .ret (.int 0) Mem.empty)
  exact ⟨hbind.mpr hright, hright⟩

theorem rule_consequence_witness :
    CType.Member
      { pre := fun _ => True
        post := fun _ v m => v = .int 1 ∧ m = Mem.empty
        fp := Footprint.singleton ⟨0, 0⟩ }
      ⟨fun _ => none, Mem.empty, { funcs := [] }, STy.u32,
       .ret (some (.num 1 STy.int)), SCont.stop⟩ := by
  refine rule_consequence
    { pre := fun _ => True
      post := fun _ v m => v = .int 1 ∧ m = Mem.empty
      fp := Footprint.empty }
    { pre := fun _ => True
      post := fun _ v m => v = .int 1 ∧ m = Mem.empty
      fp := Footprint.singleton ⟨0, 0⟩ }
    ⟨fun _ => none, Mem.empty, { funcs := [] }, STy.u32,
      .ret (some (.num 1 STy.int)), SCont.stop⟩
    (fun _ _ => trivial) (fun _ _ _ hp => hp)
    (fun l hl => False.elim (Footprint.mem_empty l hl))
    rule_return_witness

theorem rule_frame_witness :
    CType.Member
      { pre := fun _ => True
        post := fun _ v m => v = .int 1 ∧ m = Mem.empty
        fp := Footprint.empty.union (Footprint.singleton ⟨0, 0⟩) }
      ⟨fun _ => none, Mem.empty, { funcs := [] }, STy.u32,
       .ret (some (.num 1 STy.int)), SCont.stop⟩ := by
  exact rule_frame
    { pre := fun _ => True
      post := fun _ v m => v = .int 1 ∧ m = Mem.empty
      fp := Footprint.empty }
    ⟨fun _ => none, Mem.empty, { funcs := [] }, STy.u32,
      .ret (some (.num 1 STy.int)), SCont.stop⟩
    (Footprint.singleton ⟨0, 0⟩)
    rule_return_witness

theorem rule_frame_verified_witness :
    Compare.Verified twoStmtProg "twoStmt"
      { twoStmtContract with
        footprint := twoStmtContract.footprint.union
          (Footprint.singleton ⟨0, 0⟩) } := by
  exact rule_frame_verified Compare.twoStmtVerified (Footprint.singleton ⟨0, 0⟩)

theorem frame_preserved_witness :
    twoStmtContract.pre [] Mem.empty ∧
    CReturns twoStmtProg "twoStmt" [] Mem.empty ⟨.int 1, Mem.empty⟩ ∧
    Loc.mk 0 0 ∉ twoStmtContract.footprint ∧
    Mem.empty.cell? 0 0 = Mem.empty.cell? 0 0 := by
  refine ⟨⟨rfl, rfl⟩, Compare.twoStmtRun.1, ?_, rfl⟩
  exact Footprint.mem_empty (Loc.mk 0 0)

theorem rule_call_witness :
    CType.Member
      { pre := fun _ => True
        post := fun _ v m => v = .int 5 ∧ m = Mem.empty
        fp := Footprint.empty }
      ⟨fun _ => none, Mem.empty, clientProgram clientWitnessHelper₁, STy.u32,
       .seq (.call "helper" [] (some ("r", STy.u32)))
         (.ret (some (.var "r" STy.u32))), SCont.stop⟩ := by
  have hbody : SRunN
      ⟨Sealean.C.Source.bindParams clientWitnessHelper₁.params [], Mem.empty,
        clientProgram clientWitnessHelper₁, clientWitnessHelper₁.ret,
        clientWitnessHelper₁.body,
        .frame (fun _ => none) (some ("r", STy.u32)) STy.u32
          (.seq (.ret (some (.var "r" STy.u32))) SCont.stop)⟩ 0
      (.step ⟨fun _ => none, Mem.empty, clientProgram clientWitnessHelper₁,
        clientWitnessHelper₁.ret, .ret (some (.num 5 STy.int)),
        clientBodyContinuation⟩) :=
    SRunN.zero _
  have hpass : RetPass clientBodyContinuation
      (.frame (fun _ => none) (some ("r", STy.u32)) STy.u32
        (.seq (.ret (some (.var "r" STy.u32))) SCont.stop)) :=
    fun h => h
  have hcont : SHaltsTo
      ⟨Env.update (fun _ => none) "r" (.int 5), Mem.empty,
        clientProgram clientWitnessHelper₁, STy.u32,
        .ret (some (.var "r" STy.u32)), SCont.stop⟩
      (.ret (.int 5) Mem.empty) :=
    SHaltsTo.ret (SRunN.ret
      (SStep.retSome (v := .int 5) (v' := .int 5) rfl rfl
        (SResumeRet.stop (.int 5))))
  refine rule_call
    { pre := fun _ => True
      post := fun _ v m => v = .int 5 ∧ m = Mem.empty
      fp := Footprint.empty }
    (fun _ => none) Mem.empty Mem.empty Mem.empty
    (clientProgram clientWitnessHelper₁) STy.u32
    "helper" [] "r" STy.u32
    (.ret (some (.var "r" STy.u32))) SCont.stop
    clientWitnessHelper₁ [] (.num 5 STy.int)
    (fun _ => none) clientBodyContinuation
    (.int 5) (.int 5) (.int 5) (.int 5) 0
    rfl rfl hbody hpass rfl rfl rfl hcont trivial ⟨rfl, rfl⟩
    (WithinFootprint.refl Mem.empty Footprint.empty)

theorem rule_iteration_witness :
    CType.Member
      { pre := fun _ => True
        post := fun _ v _ => v = .undef
        fp := Footprint.empty }
      ⟨fun x => if x = "i" then some (.int 1) else none, Mem.empty,
       { funcs := [] }, STy.void,
       .loop (.cmp SCmpOp.ne (.var "i" STy.u32) (.num 0 STy.int))
         (.assign (.var "i" STy.u32) (.num 0 STy.int)),
       .seq (.ret none) SCont.stop⟩ := by
  refine rule_iteration
    { pre := fun _ => True
      post := fun _ v _ => v = .undef
      fp := Footprint.empty }
    (fun x => if x = "i" then some (.int 1) else none) Mem.empty
    { funcs := [] } STy.void
    (.cmp SCmpOp.ne (.var "i" STy.u32) (.num 0 STy.int))
    (.assign (.var "i" STy.u32) (.num 0 STy.int))
    (.ret none)
    (fun n env m => (n = 1 ∧ env "i" = some (.int 1) ∧ m = Mem.empty) ∨
      (n = 0 ∧ env "i" = some (.int 0) ∧ m = Mem.empty))
    1
    trivial (Or.inl ⟨rfl, rfl, rfl⟩) ?_ ?_ ?_
  · intro n env m hinv
    rcases hinv with ⟨rfl, henv, rfl⟩ | ⟨rfl, henv, rfl⟩
    · exact ⟨true, evalCond_ne_i_one henv⟩
    · exact ⟨false, evalCond_ne_i_zero henv⟩
  · intro n env m hinv hcond
    rcases hinv with ⟨rfl, henv, rfl⟩ | ⟨rfl, henv, rfl⟩
    · rw [evalCond_ne_i_one henv] at hcond
      cases hcond
    · refine ⟨.undef, Mem.empty, ?_, rfl, ?_⟩
      · exact retNone_halts env
      · exact WithinFootprint.refl Mem.empty Footprint.empty
  · intro n env m hinv hcond
    rcases hinv with ⟨rfl, henv, rfl⟩ | ⟨rfl, henv, rfl⟩
    · have hstep : SStep
          ⟨env, Mem.empty, { funcs := [] }, STy.void,
            .assign (.var "i" STy.u32) (.num 0 STy.int),
            .loop (.cmp SCmpOp.ne (.var "i" STy.u32) (.num 0 STy.int))
              (.assign (.var "i" STy.u32) (.num 0 STy.int))
              (.seq (.ret none) SCont.stop)⟩
          (.step ⟨Env.update env "i" (.int 0), Mem.empty, { funcs := [] },
            STy.void, .ret none, SCont.stop⟩) := by
        refine SStep.assignLocal (v := .int 0) (v' := .int 0) rfl rfl ?_
        refine SResume.loopFalse ?_ SResume.seq
        exact evalCond_ne_i_zero (env := Env.update env "i" (.int 0))
          (m := Mem.empty) rfl
      have hrun : SRunN
          ⟨env, Mem.empty, { funcs := [] }, STy.void,
            .assign (.var "i" STy.u32) (.num 0 STy.int),
            .loop (.cmp SCmpOp.ne (.var "i" STy.u32) (.num 0 STy.int))
              (.assign (.var "i" STy.u32) (.num 0 STy.int))
              (.seq (.ret none) SCont.stop)⟩ 1
          (.step ⟨Env.update env "i" (.int 0), Mem.empty, { funcs := [] },
            STy.void, .ret none, SCont.stop⟩) :=
        SRunN.step hstep (SRunN.zero _)
      refine ⟨1, .step ⟨Env.update env "i" (.int 0), Mem.empty,
          { funcs := [] }, STy.void, .ret none, SCont.stop⟩, hrun,
        Or.inr (Or.inr ?_)⟩
      refine ⟨Env.update env "i" (.int 0), Mem.empty, .undef, Mem.empty,
        rfl, ?_, rfl, ?_⟩
      · exact retNone_halts (Env.update env "i" (.int 0))
      · exact WithinFootprint.refl Mem.empty Footprint.empty
    · rw [evalCond_ne_i_zero henv] at hcond
      cases hcond

theorem typed_client_congruence_witness :
    ProcPairRel (clientProcedure clientWitnessHelper₁)
      (clientProcedure clientWitnessHelper₂) clientWitnessOut
      ⟨[], Mem.empty, Footprint.empty⟩ ⟨[], Mem.empty, Footprint.empty⟩ := by
  refine typed_client_congruence clientWitnessHelper₁ clientWitnessHelper₂ clientWitnessOut
    rfl (by decide) rfl rfl rfl rfl ?_
    ⟨[], Mem.empty, Footprint.empty⟩ ⟨[], Mem.empty, Footprint.empty⟩
    rfl rfl ?_ ?_
  · intro m₁ m₂
    refine ⟨.int 5, m₁, .int 5, m₂, ?_, ?_, trivial, trivial, rfl, ?_, ?_⟩
    · refine ⟨0, .num 5 STy.int, Sealean.C.Source.bindParams [] [],
        clientBodyContinuation, ?_, ?_, rfl, rfl⟩
      · exact SRunN.zero _
      · exact fun h => h
    · refine ⟨2, .num 5 STy.int, Sealean.C.Source.bindParams [] [],
        clientBodyContinuation, ?_, ?_, rfl, rfl⟩
      · have hstep1 : SStep
            ⟨Sealean.C.Source.bindParams [] [], m₂, clientProgram clientWitnessHelper₂,
              STy.u32, .seq .skip (.ret (some (.num 5 STy.int))), clientBodyContinuation⟩
            (.step ⟨Sealean.C.Source.bindParams [] [], m₂, clientProgram clientWitnessHelper₂,
              STy.u32, .skip, .seq (.ret (some (.num 5 STy.int))) clientBodyContinuation⟩) :=
          SStep.seqStep
        have hstep2 : SStep
            ⟨Sealean.C.Source.bindParams [] [], m₂, clientProgram clientWitnessHelper₂,
              STy.u32, .skip, .seq (.ret (some (.num 5 STy.int))) clientBodyContinuation⟩
            (.step ⟨Sealean.C.Source.bindParams [] [], m₂, clientProgram clientWitnessHelper₂,
              STy.u32, .ret (some (.num 5 STy.int)), clientBodyContinuation⟩) :=
          SStep.skipStep SResume.seq
        exact SRunN.step hstep1 (SRunN.step hstep2 (SRunN.zero _))
      · exact fun h => h
    · exact WithinFootprint.refl m₁ Footprint.empty
    · exact WithinFootprint.refl m₂ Footprint.empty
  · intro l hl
    exact False.elim (Footprint.mem_empty l hl)
  · intro l hl
    exact False.elim (Footprint.mem_empty l hl)

theorem bind_dependent_example_witness :
    CType.Member (bindDepType 2)
      (initState (bindDepFunc 2) (bindDepProg 2) [] Mem.empty) := by
  exact bind_dependent_example 2 (by decide)
