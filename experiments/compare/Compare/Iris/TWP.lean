import Compare.Iris.StateInterp
import Compare.Iris.Adequacy
import Iris.ProofMode
import Iris.Algebra
import Iris.Algebra.IProp
import Iris.Instances.IProp.Instance
import Iris.ProgramLogic.WeakestPre
import Iris.ProgramLogic.TotalWeakestPre
import Iris.ProgramLogic.TotalLifting
import Iris.BI.BigOp.BigSepMap
import Iris.Std.PartialMap
import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun

namespace Compare.Iris

open Sealean Sealean.C.Source Sealean.Contracts
open Compare
open _root_.Iris _root_.Iris.BI _root_.Iris.Std _root_.Iris.Std.PartialMap
  _root_.Auth _root_.FromMathlib

private theorem agreesOn_mono {m m' : Mem} {fp fq : Footprint}
    (hsub : ∀ l, l ∈ fp → l ∈ fq) (h : AgreesOn m m' fq) : AgreesOn m m' fp := by
  rcases h with ⟨hn, hb, hc⟩
  exact ⟨hn, hb, fun l hl => hc l (hsub l hl)⟩

private theorem blockShapeAgree_refl (m : Mem) : BlockShapeAgree m m := by
  refine ⟨rfl, ?_⟩
  intro b
  cases h : m.block? b with
  | none => trivial
  | some blk => simp [h]

private theorem agreesOn_refl (m : Mem) (fp : Footprint) : AgreesOn m m fp := by
  refine ⟨rfl, blockShapeAgree_refl m, ?_⟩
  intro l _
  rfl

private theorem blockShapeAgree_trans {a b c : Mem}
    (hab : BlockShapeAgree a b) (hbc : BlockShapeAgree b c) : BlockShapeAgree a c := by
  obtain ⟨hbn, hbm⟩ := hab
  obtain ⟨hcn, hcm⟩ := hbc
  refine ⟨hcn.trans hbn, ?_⟩
  intro x
  have h1 := hbm x
  have h2 := hcm x
  cases ha : a.block? x with
  | none =>
      cases hb : b.block? x with
      | none =>
          cases hc : c.block? x with
          | none => trivial
          | some _ => simp [ha, hb, hc] at h2
      | some _ => simp [ha, hb] at h1
  | some a' =>
      cases hb : b.block? x with
      | none => simp [ha, hb] at h1
      | some b' =>
          cases hc : c.block? x with
          | none => simp [hb, hc] at h2
          | some c' =>
              have e1 := h1
              have e2 := h2
              simp only [ha, hb] at e1
              simp only [hb, hc] at e2
              simp only [ha, hc]
              exact ⟨e1.1.trans e2.1, fun o => (e1.2 o).trans (e2.2 o)⟩

private theorem agreesOn_of_heapAgreesOutside {m m' : Mem}
    (h : HeapAgreesOutside m m' Footprint.empty) (fp : Footprint) :
    AgreesOn m m' fp := by
  obtain ⟨hag, hn, hb⟩ := h
  refine ⟨hn.symm, ⟨hn, hb⟩, ?_⟩
  intro l _
  exact hag l.block l.off (Footprint.mem_empty l)

private theorem blockShapeAgree_cases {snap σ : Mem} (h : BlockShapeAgree snap σ)
    (b : Block) :
    (snap.block? b = none ∧ σ.block? b = none) ∨
    ∃ blk blk', snap.block? b = some blk ∧ σ.block? b = some blk' ∧
      blk.size = blk'.size ∧ ∀ o, blk.writable o = blk'.writable o := by
  have hb := h.2 b
  cases h1 : snap.block? b with
  | none =>
      cases h2 : σ.block? b with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some blk' => simp only [h1, h2] at hb
  | some blk =>
      cases h2 : σ.block? b with
      | none => simp only [h1, h2] at hb
      | some blk' =>
          simp only [h1, h2] at hb
          exact Or.inr ⟨blk, blk', rfl, rfl, hb.1, hb.2⟩

private theorem ptrAdd_eq_of_blockShapeAgree {m m' : Mem}
    (h : BlockShapeAgree m m') (p : Val) (k : Int) :
    m.ptrAdd p k = m'.ptrAdd p k := by
  cases p with
  | int x => rfl
  | undef => rfl
  | ptr b o =>
      rcases blockShapeAgree_cases h b with ⟨h1, h2⟩ | ⟨blk, blk', h1, h2, hsz, _⟩
      · have h1' : m.blocks b = none := h1
        have h2' : m'.blocks b = none := h2
        simp only [Mem.ptrAdd, h1', h2']
      · have h1' : m.blocks b = some blk := h1
        have h2' : m'.blocks b = some blk' := h2
        simp only [Mem.ptrAdd, h1', h2']
        by_cases hneg : (o : Int) + k < 0
        · simp only [hneg, if_true]
        · have hle : ((o : Int) + k).toNat ≤ blk.size ↔
              ((o : Int) + k).toNat ≤ blk'.size := by rw [hsz]
          by_cases hb : ((o : Int) + k).toNat ≤ blk.size
          · have hb' : ((o : Int) + k).toNat ≤ blk'.size := hle.mp hb
            simp only [hneg, if_false, hb, hb', if_true]
          · have hb' : ¬ ((o : Int) + k).toNat ≤ blk'.size :=
              fun hc => hb (hle.mpr hc)
            simp only [hneg, if_false, hb, hb', if_false]

private theorem load_eq_of_agreesOn {m m' : Mem} {c : Chunk} {b : Block} {o : Offset}
    (hbs : BlockShapeAgree m m')
    (hcells : ∀ l ∈ Footprint.range b o c.size,
      m.cell? l.block l.off = m'.cell? l.block l.off) :
    m.load c b o = m'.load c b o := by
  rcases blockShapeAgree_cases hbs b with ⟨h1, h2⟩ | ⟨blk, blk', h1, h2, hsz, _⟩
  · have h1' : m.blocks b = none := h1
    have h2' : m'.blocks b = none := h2
    simp only [Mem.load, h1', h2']
  · have h1' : m.blocks b = some blk := h1
    have h2' : m'.blocks b = some blk' := h2
    simp only [Mem.load, h1', h2']
    by_cases hout : o + c.size > blk.size
    · have hout' : o + c.size > blk'.size := by rw [← hsz]; exact hout
      simp only [hout, hout', if_true]
    · have hout' : ¬ o + c.size > blk'.size := by
        rw [← hsz]; exact hout
      by_cases hal : o % c.align ≠ 0
      · simp [hout, hout', hal]
      · simp only [hout, hout', hal, Bool.false_eq_true, if_false]
        have hle : o + c.size ≤ blk.size := Nat.le_of_not_gt hout
        have hlist : (List.range c.size).map (fun i => blk.data (o + i)) =
            (List.range c.size).map (fun i => blk'.data (o + i)) := by
          apply List.map_congr_left
          intro i hi
          have hilt : i < c.size := List.mem_range.mp hi
          have hlt : o + i < o + c.size := Nat.add_lt_add_left hilt o
          have hoilt : o + i < blk.size := Nat.lt_of_lt_of_le hlt hle
          have hoilt' : o + i < blk'.size := by
            rw [← hsz]; exact hoilt
          have hmem : Loc.mk b (o + i) ∈ Footprint.range b o c.size :=
            Footprint.mem_range_iff.mpr ⟨rfl, Nat.le_add_right o i, hlt⟩
          have hc1 : m.cell? b (o + i) = some (blk.data (o + i)) := by
            simp only [Mem.cell?, h1']
            exact if_pos hoilt
          have hc2 : m'.cell? b (o + i) = some (blk'.data (o + i)) := by
            simp only [Mem.cell?, h2']
            exact if_pos hoilt'
          have hcell := hcells (Loc.mk b (o + i)) hmem
          rw [hc1, hc2] at hcell
          exact Option.some.inj hcell
        simp only [hlist]

theorem exprReads_var (env : Env) (m : Mem) (x : VarName) (t : STy) :
    ExprReads env m (.var x t) Footprint.empty := by
  intro m' _
  rfl

theorem exprReads_num (env : Env) (m : Mem) (n : Nat) (t : STy) :
    ExprReads env m (.num n t) Footprint.empty := by
  intro m' _
  rfl

theorem exprReads_arith {env m op a b t Ra Rb}
    (ha : ExprReads env m a Ra) (hb : ExprReads env m b Rb) :
    ExprReads env m (.arith op a b t) (Ra.union Rb) := by
  intro m' hA
  have hRa : AgreesOn m m' Ra :=
    agreesOn_mono (fun l hl => (Footprint.mem_union Ra Rb l).mpr (Or.inl hl)) hA
  have hRb : AgreesOn m m' Rb :=
    agreesOn_mono (fun l hl => (Footprint.mem_union Ra Rb l).mpr (Or.inr hl)) hA
  simp only [Sealean.C.Source.evalExpr, ha m' hRa, hb m' hRb]

theorem exprReads_index {env m a i t Ra Ri b o k b' o' c}
    (ha : ExprReads env m a Ra) (hi : ExprReads env m i Ri)
    (hea : evalExpr env m a = .ok (.ptr b o))
    (hei : evalExpr env m i = .ok (.int k))
    (hpa : m.ptrAdd (.ptr b o)
        (Ty.interpret i.ty.target k * (Ty.sizeOf t.target : Int)) = .ok (.ptr b' o'))
    (hc : Chunk.ofTy? t.target = some c) :
    ExprReads env m (.index a i t)
      ((Ra.union Ri).union (Footprint.range b' o' c.size)) := by
  intro μ hA
  have hRa : AgreesOn m μ Ra :=
    agreesOn_mono (fun l hl =>
      (Footprint.mem_union (Ra.union Ri) (Footprint.range b' o' c.size) l).mpr
        (Or.inl ((Footprint.mem_union Ra Ri l).mpr (Or.inl hl)))) hA
  have hRi : AgreesOn m μ Ri :=
    agreesOn_mono (fun l hl =>
      (Footprint.mem_union (Ra.union Ri) (Footprint.range b' o' c.size) l).mpr
        (Or.inl ((Footprint.mem_union Ra Ri l).mpr (Or.inr hl)))) hA
  have hRr : AgreesOn m μ (Footprint.range b' o' c.size) :=
    agreesOn_mono (fun l hl =>
      (Footprint.mem_union (Ra.union Ri) (Footprint.range b' o' c.size) l).mpr
        (Or.inr hl)) hA
  have hbs : BlockShapeAgree m μ := hA.2.1
  have hpa' : μ.ptrAdd (.ptr b o)
      (Ty.interpret i.ty.target k * (Ty.sizeOf t.target : Int)) = .ok (.ptr b' o') := by
    rw [← ptrAdd_eq_of_blockShapeAgree hbs]
    exact hpa
  have hload : μ.load c b' o' = m.load c b' o' :=
    (load_eq_of_agreesOn hbs (fun l hl => hRr.2.2 l hl)).symm
  have ha' := ha μ hRa
  have hi' := hi μ hRi
  simp only [Sealean.C.Source.evalExpr, ha', hi', hea, hei, hpa, hpa', hc, hload]

theorem addrReads_index {env m a i t Ra Ri b o k b' o'}
    (ha : ExprReads env m a Ra) (hi : ExprReads env m i Ri)
    (hea : evalExpr env m a = .ok (.ptr b o))
    (hei : evalExpr env m i = .ok (.int k))
    (hpa : m.ptrAdd (.ptr b o)
        (Ty.interpret i.ty.target k * (Ty.sizeOf t.target : Int)) = .ok (.ptr b' o')) :
    AddrReads env m (.index a i t) (Ra.union Ri) := by
  intro μ hA
  have hRa : AgreesOn m μ Ra :=
    agreesOn_mono (fun l hl => (Footprint.mem_union Ra Ri l).mpr (Or.inl hl)) hA
  have hRi : AgreesOn m μ Ri :=
    agreesOn_mono (fun l hl => (Footprint.mem_union Ra Ri l).mpr (Or.inr hl)) hA
  have hbs : BlockShapeAgree m μ := hA.2.1
  have hpa' : μ.ptrAdd (.ptr b o)
      (Ty.interpret i.ty.target k * (Ty.sizeOf t.target : Int)) = .ok (.ptr b' o') := by
    rw [← ptrAdd_eq_of_blockShapeAgree hbs]
    exact hpa
  have ha' := ha μ hRa
  have hi' := hi μ hRi
  simp only [Sealean.C.Source.evalAddr, Sealean.C.Source.evalExpr,
    ha', hi', hea, hei, hpa, hpa']

theorem condReads_cmp {env m op a b Ra Rb}
    (ha : ExprReads env m a Ra) (hb : ExprReads env m b Rb) :
    CondReads env m (.cmp op a b) (Ra.union Rb) := by
  intro m' hA
  have hRa : AgreesOn m m' Ra :=
    agreesOn_mono (fun l hl => (Footprint.mem_union Ra Rb l).mpr (Or.inl hl)) hA
  have hRb : AgreesOn m m' Rb :=
    agreesOn_mono (fun l hl => (Footprint.mem_union Ra Rb l).mpr (Or.inr hl)) hA
  simp only [Sealean.C.Source.evalCond, Sealean.C.Source.evalExpr,
    ha m' hRa, hb m' hRb]

theorem argsReads_nil (env : Env) (m : Mem) (ts : List STy) :
    ArgsReads env m [] ts Footprint.empty := by
  intro m' _
  cases ts <;> rfl

theorem argsReads_cons {env : Env} {m : Mem} {a : SExpr} {as' : List SExpr}
    {t : STy} {ts : List STy} {Ra Ras : Footprint}
    (ha : ExprReads env m a Ra) (hts : ArgsReads env m as' ts Ras) :
    ArgsReads env m (a :: as') (t :: ts) (Ra.union Ras) := by
  intro m' hA
  have hRa : AgreesOn m m' Ra :=
    agreesOn_mono (fun l hl => (Footprint.mem_union Ra Ras l).mpr (Or.inl hl)) hA
  have hRas : AgreesOn m m' Ras :=
    agreesOn_mono (fun l hl => (Footprint.mem_union Ra Ras l).mpr (Or.inr hl)) hA
  simp only [Sealean.C.Source.evalArgs, Sealean.C.Source.evalExpr,
    ha m' hRa, hts m' hRas]

theorem SStep_unique {s : SState} {o o' : SOutcome} (h : SStep s o)
    (h' : SStep s o') : o = o' := by
  have h1 : sStepFun s = some o := (SStep_iff_sStepFun s o).mp h
  have h2 : sStepFun s = some o' := (SStep_iff_sStepFun s o').mp h'
  rw [h1] at h2
  exact Option.some.inj h2

private theorem sResumeFun_never_ret (env : Env) (m : Mem) (p : Program) (retTy : STy) :
    ∀ (k : SCont) (v : Val) (m' : Mem),
      sResumeFun env m p retTy k ≠ .ret v m' := by
  intro k
  induction k with
  | stop => intro v m' hEq; cases hEq
  | seq b k => intro v m' hEq; cases hEq
  | frame env' dest retTy' k => intro v m' hEq; cases hEq
  | loop c body k ih =>
      intro v m' hEq
      simp only [sResumeFun] at hEq
      cases hc : evalCond env m c with
      | ok b =>
          cases b with
          | true => simp only [hc] at hEq; cases hEq
          | false =>
              simp only [hc] at hEq
              exact ih v m' hEq
      | error f => simp only [hc] at hEq; cases hEq

private theorem sResume_not_ret {env : Env} {m : Mem} {p : Program} {retTy : STy}
    {k : SCont} {o : SOutcome} (h : SResume env m p retTy k o) :
    ∀ (v : Val) (m' : Mem), o ≠ .ret v m' := by
  intro v m' hEq
  have hfun : sResumeFun env m p retTy k = o :=
    (SResume_iff_sResumeFun env m p retTy k o).mp h
  exact sResumeFun_never_ret env m p retTy k v m' (hfun.trans hEq)

private theorem sResumeRetFun_ret_mem (env : Env) (m : Mem) (p : Program) (retTy : STy) :
    ∀ (k : SCont) (v v' : Val) (m' : Mem),
      sResumeRetFun env m p retTy k v = .ret v' m' → m' = m ∧ v' = v := by
  intro k
  induction k with
  | stop =>
      intro v v' m' hEq
      simp only [sResumeRetFun, SOutcome.ret.injEq] at hEq
      exact ⟨hEq.2.symm, hEq.1.symm⟩
  | seq b k ih => intro v v' m' hEq; exact ih v v' m' hEq
  | loop c body k ih => intro v v' m' hEq; exact ih v v' m' hEq
  | frame env' dest retTy' k ih =>
      intro v v' m' hEq
      cases dest with
      | none =>
          simp only [sResumeRetFun] at hEq
          exact False.elim (sResumeFun_never_ret env' m p retTy' k v' m' hEq)
      | some xt =>
          obtain ⟨x, t⟩ := xt
          simp only [sResumeRetFun] at hEq
          cases hc : castVal retTy t v with
          | error f => simp only [hc] at hEq; cases hEq
          | ok v'' =>
              simp only [hc] at hEq
              exact False.elim
                (sResumeFun_never_ret (Env.update env' x v'') m p retTy' k v' m' hEq)

private theorem sResumeRet_ret_mem {env : Env} {m : Mem} {p : Program} {retTy : STy}
    {k : SCont} {v : Val} {o : SOutcome}
    (h : SResumeRet env m p retTy k v o) :
    ∀ (v' : Val) (m' : Mem), o = .ret v' m' → m' = m ∧ v' = v := by
  intro v' m' hEq
  have hfun : sResumeRetFun env m p retTy k v = o :=
    (SResumeRet_iff_sResumeRetFun env m p retTy k v o).mp h
  exact sResumeRetFun_ret_mem env m p retTy k v v' m' (hfun.trans hEq)

private theorem sStep_ret_mem {s : SState} {v : Val} {m : Mem}
    (h : SStep s (.ret v m)) : m = s.mem := by
  cases h with
  | skipStep hres => exact False.elim (sResume_not_ret hres v m rfl)
  | declOk _ _ hres => exact False.elim (sResume_not_ret hres v m rfl)
  | declCell _ hres => exact False.elim (sResume_not_ret hres v m rfl)
  | declArrayOk _ hres => exact False.elim (sResume_not_ret hres v m rfl)
  | assignLocal _ _ hres => exact False.elim (sResume_not_ret hres v m rfl)
  | assignHeap _ _ hres => exact False.elim (sResume_not_ret hres v m rfl)
  | externOk _ _ _ hres => exact False.elim (sResume_not_ret hres v m rfl)
  | loopEnter hres => exact False.elim (sResume_not_ret hres v m rfl)
  | retNone _ hres => exact (sResumeRet_ret_mem hres v m rfl).1
  | retSome _ _ hres => exact (sResumeRet_ret_mem hres v m rfl).1

private theorem runningExpr_mem_update (s : SState) (m : Mem) :
    Expr.runningExpr { s with mem := m } = Expr.runningExpr s := by
  cases s
  rfl

private theorem SState.ext_running {s t : SState}
    (h : Expr.runningExpr s = Expr.runningExpr t) (hm : s.mem = t.mem) : s = t := by
  rcases s with ⟨env, mem, prog, retTy, stmt, k⟩
  rcases t with ⟨env', mem', prog', retTy', stmt', k'⟩
  simp only [Expr.runningExpr] at h
  injection h with h1 h2 h3 h4 h5
  subst h1
  subst h2
  subst h3
  subst h4
  subst h5
  simp only at hm
  subst hm
  rfl

private theorem heapAuth_own_eq {γ : GName} {Ma M : HeapMap} {priv : Footprint}
    (hdoma : CellDomain Ma priv) (hdom : CellDomain M priv) :
    (γ ↪●MAP Ma) ∗ heapOwn γ M ⊢ ⌜Ma = M⌝ := by
  unfold heapOwn at *
  iintro ⟨Hauth, Hown⟩
  ihave %hsub := Iris.ghost_map_lookup_big (GF := HeapGF) (K := Loc) (V := MemVal)
    (H := CellMapF) (γ := γ) (m := Ma) (m0 := M) $$ Hauth Hown
  ipureintro
  apply Std.LawfulPartialMap.equiv_iff_eq.mp
  intro l
  cases hMa : PartialMap.get? Ma l with
  | none =>
      cases hM : PartialMap.get? M l with
      | none => rfl
      | some v =>
          have hsomeM : (PartialMap.get? M l).isSome = true := by rw [hM]; rfl
          have hl : l ∈ priv := (hdom.2 l).mpr hsomeM
          have hsomeMa : (PartialMap.get? Ma l).isSome = true := (hdoma.2 l).mp hl
          rw [hMa] at hsomeMa
          simp at hsomeMa
  | some v =>
      have hsomeMa : (PartialMap.get? Ma l).isSome = true := by rw [hMa]; rfl
      have hl : l ∈ priv := (hdoma.2 l).mpr hsomeMa
      have hsomeM : (PartialMap.get? M l).isSome = true := (hdom.2 l).mp hl
      cases hM : PartialMap.get? M l with
      | none => rw [hM] at hsomeM; simp at hsomeM
      | some w =>
          have hv : PartialMap.get? Ma l = some w := hsub l w hM
          rw [hMa] at hv
          have hwv : v = w := Option.some.inj hv
          rw [hwv]

private theorem heapOwn_replace' {γ : GName} {M M' : HeapMap}
    (hdom : PartialMap.dom M = PartialMap.dom M') :
    (γ ↪●MAP M) ∗ heapOwn γ M ⊢ |==> ((γ ↪●MAP M') ∗ heapOwn γ M') := by
  simpa only [heapAuth] using heapOwn_replace (γ := γ) (M := M) (M' := M') hdom

private theorem stepAccess_read_step_step {s s' : SState} {μ : Mem}
    {hacc : StepAccess s (.step s')}
    (hA : AgreesOn s.mem μ (hacc.reads.union hacc.writes)) :
    ∃ b : SState,
      SStep { s with mem := μ } (.step b) ∧
      b.env = s'.env ∧ b.prog = s'.prog ∧ b.retTy = s'.retTy ∧
      b.stmt = s'.stmt ∧ b.k = s'.k ∧ b.mem.next = s'.mem.next ∧
      BlockShapeAgree s'.mem b.mem ∧
      (∀ l : Loc, l ∉ hacc.writes →
        s'.mem.cell? l.block l.off = s.mem.cell? l.block l.off) ∧
      (∀ l : Loc, l ∉ hacc.writes →
        b.mem.cell? l.block l.off = μ.cell? l.block l.off) ∧
      (∀ l : Loc, l ∈ hacc.writes →
        b.mem.cell? l.block l.off = s'.mem.cell? l.block l.off) := by
  obtain ⟨o', hs, ht⟩ := hacc.read_step μ hA
  unfold OutcomeTransport at ht
  cases o' with
  | step b =>
      rcases ht with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      exact ⟨b, hs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  | ret v m => exact False.elim ht
  | fault f => exact False.elim ht

private theorem stepAccess_read_step_ret {s : SState} {v : Val} {m' μ : Mem}
    {hacc : StepAccess s (.ret v m')}
    (hA : AgreesOn s.mem μ (hacc.reads.union hacc.writes)) :
    ∃ m'', SStep { s with mem := μ } (.ret v m'') := by
  obtain ⟨o', hs, ht⟩ := hacc.read_step μ hA
  unfold OutcomeTransport at ht
  cases o' with
  | step b => exact False.elim ht
  | ret v' m'' =>
      exact ⟨m'', by simpa [ht] using hs⟩
  | fault f => exact False.elim ht

theorem twp_step_continue {hlc : Iris.HasLC}
    [iG : Iris.IrisGS_gen hlc Expr HeapGF] {γ : GName} {priv pub : Footprint}
    {snap : Mem} {M M' : HeapMap} {s s' : SState} {φ : SourceResult → Prop}
    (hSI : ∀ (σ : Mem) (ns : Nat) (obs : List Empty) (nt : Nat),
      @Iris.stateInterp Mem Empty HeapGF
        (Iris.IrisGS_gen.toStateInterp (Expr := Expr) (Val := SourceResult)
          (self := iG))
        σ ns obs nt = physInterp2 γ priv pub snap σ)
    (hshape : HeapShape2 priv pub snap s.mem)
    (hshape' : HeapShape2 priv pub snap s'.mem)
    (hdom : CellDomain M priv) (hcont : CellContents M s.mem)
    (hdom' : CellDomain M' priv) (hcont' : CellContents M' s'.mem)
    (hacc : StepAccess s (.step s'))
    (hnext : heapOwn γ M' -∗
      WP (Expr.runningExpr s') @ Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]) :
    heapOwn γ M -∗
      WP (Expr.runningExpr s) @ Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }] := by
  iintro Hown
  have hval : Iris.ProgramLogic.ToVal.toVal (Expr.runningExpr s) = none := rfl
  rw [Iris.twp.unfold.to_eq, Iris.twp.pre, hval]
  simp only [hSI]
  iintro %σ₁ %ns %obs %nt Hst
  icases physInterp2_own_agrees (γ := γ) (priv := priv) (pub := pub)
      (snap := snap) (σ := σ₁) (sMem := s.mem) (M := M)
      hshape hdom hcont $$ [$] with ⟨Hst, Hown, %hagree⟩
  have hA : AgreesOn s.mem σ₁ (hacc.reads.union hacc.writes) :=
    agreesOn_of_heapAgreesOutside hagree _
  obtain ⟨b, hstepB, hbEnv, hbProg, hbRet, hbStmt, hbK, hbNext, hbBlock,
      hbA, hbM, hbW⟩ := stepAccess_read_step_step (hacc := hacc) hA
  iunfold physInterp2 at Hst
  iunfold physInterp at Hst
  icases Hst with ⟨%Ma, Hauth, %hpure⟩
  obtain ⟨hcontMa, hdomMa, hshapeMa⟩ := hpure
  ihave %hmaM := heapAuth_own_eq (γ := γ) (Ma := Ma) (M := M) (priv := priv)
    hdomMa hdom $$ [$]
  subst Ma
  have hdomEq : PartialMap.dom M = PartialMap.dom M' := by
    funext l
    apply propext
    exact (hdom.2 l).symm.trans (hdom'.2 l)
  have hcells_b : ∀ l : Loc,
      b.mem.cell? l.block l.off = s'.mem.cell? l.block l.off := by
    intro l
    by_cases hl : l ∈ hacc.writes
    · exact hbW l hl
    · have h1 := hbM l hl
      have h2 := hbA l hl
      have h3 : s.mem.cell? l.block l.off = σ₁.cell? l.block l.off :=
        hagree.1 l.block l.off (Footprint.mem_empty l)
      exact h1.trans (h3.symm.trans h2.symm)
  have hcont'b : CellContents M' b.mem := by
    intro l v hv
    rw [hcells_b l]
    exact hcont' l v hv
  have hshape'b : HeapShape2 priv pub snap b.mem := by
    obtain ⟨hdisj, he1, he2, hbs', hcomp, hpub⟩ := hshape'
    refine ⟨hdisj, he1, he2, blockShapeAgree_trans hbs' hbBlock, ?_, ?_⟩
    · intro b0 o hnp hnpub hnextonly
      rw [hcells_b (Loc.mk b0 o)]
      exact hcomp b0 o hnp hnpub hnextonly
    · intro l hl
      rw [hcells_b l]
      exact hpub l hl
  have hrunEq : Expr.runningExpr b = Expr.runningExpr s' := by
    simp only [Expr.runningExpr, hbEnv, hbProg, hbRet, hbStmt, hbK]
  iapply Iris.fupd_mask_intro LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    change Iris.ProgramLogic.PrimStep.ReducibleNoObs (Expr.runningExpr s, σ₁)
    refine ⟨Expr.runningExpr b, b.mem, [], ?_⟩
    change PrimStepRel (Expr.runningExpr s, σ₁) [] (Expr.runningExpr b, b.mem) []
    simpa [runningExpr_mem_update] using
      (PrimStepRel.step (s := { s with mem := σ₁ }) (s' := b) hstepB)
  · iintro %κ %e₂ %σ₂ %eₜ %Hstep
    obtain ⟨hκ, hε, t, ht, hcases⟩ :=
      (PrimStepRel_iff (Expr.runningExpr s) σ₁ κ e₂ σ₂ eₜ).mp Hstep
    rw [Expr.toSState_eq_some_iff] at ht
    obtain ⟨hrt, htm⟩ := ht
    have hts : t = { s with mem := σ₁ } := by
      have h := SState.ext_running (s := { s with mem := σ₁ }) (t := t)
        ((runningExpr_mem_update s σ₁).trans hrt) htm
      exact h.symm
    subst t
    subst κ
    subst eₜ
    rcases hcases with ⟨t', hstep', ht'⟩ | ⟨v, mret, hret, he2, hσ2⟩ |
      ⟨f, hfault, he2, hσ2⟩
    · rw [Expr.toSState_eq_some_iff] at ht'
      obtain ⟨he2, hσ2⟩ := ht'
      have htb : b = t' := by
        have hout := SStep_unique hstepB hstep'
        cases hout
        rfl
      subst t'
      subst e₂
      subst σ₂
      imod (heapOwn_replace' (γ := γ) (M := M) (M' := M') hdomEq)
        $$ [$] with ⟨Hauth', Hown'⟩
      imod Hclose with -
      iapply Iris.fupd_intro
      isimp
      isplitr
      · itrivial
      isplitl [Hauth']
      · iunfold physInterp2
        iunfold physInterp
        iexists M'
        iframe Hauth'
        ipureintro
        exact ⟨hcont'b, hdom', hshape'b⟩
      isplitl
      · isimp only [hrunEq]
        iapply hnext $$ Hown'
      · itrivial
    · exfalso
      have hout := SStep_unique hstepB hret
      cases hout
    · exfalso
      have hout := SStep_unique hstepB hfault
      cases hout

theorem twp_step_return {hlc : Iris.HasLC}
    [iG : Iris.IrisGS_gen hlc Expr HeapGF] {γ : GName} {priv pub : Footprint}
    {snap : Mem} {M : HeapMap} {s : SState} {v : Val} {m' : Mem}
    {φ : SourceResult → Prop} (hSI : StateIso iG γ priv pub snap)
    (hshape : HeapShape2 priv pub snap s.mem)
    (hdom : CellDomain M priv) (hcont : CellContents M s.mem)
    (hacc : StepAccess s (.ret v m'))
    (hpost : ∀ m : Mem, HeapAgreesOutside s.mem m Footprint.empty → φ ⟨v, m⟩) :
    heapOwn γ M -∗
      WP (Expr.runningExpr s) @ Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }] := by
  iintro Hown
  have hval : Iris.ProgramLogic.ToVal.toVal (Expr.runningExpr s) = none := rfl
  rw [Iris.twp.unfold.to_eq, Iris.twp.pre, hval]
  have hSI' : ∀ (σ : Mem) (ns : Nat) (obs : List Empty) (nt : Nat),
      @Iris.stateInterp Mem Empty HeapGF
        (Iris.IrisGS_gen.toStateInterp (Expr := Expr) (Val := SourceResult)
          (self := iG))
        σ ns obs nt = physInterp2 γ priv pub snap σ :=
    fun σ ns obs nt => hSI σ ns obs nt
  simp only [hSI']
  iintro %σ₁ %ns %obs %nt Hst
  icases physInterp2_own_agrees (γ := γ) (priv := priv) (pub := pub)
      (snap := snap) (σ := σ₁) (sMem := s.mem) (M := M)
      hshape hdom hcont $$ [$] with ⟨Hst, Hown, %hagree⟩
  have hA : AgreesOn s.mem σ₁ (hacc.reads.union hacc.writes) :=
    agreesOn_of_heapAgreesOutside hagree _
  obtain ⟨m'', hstepRet⟩ := stepAccess_read_step_ret (hacc := hacc) hA
  have hm'' : m'' = σ₁ := sStep_ret_mem hstepRet
  subst m''
  have hφ : φ ⟨v, σ₁⟩ := hpost σ₁ hagree
  iapply Iris.fupd_mask_intro LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    change Iris.ProgramLogic.PrimStep.ReducibleNoObs (Expr.runningExpr s, σ₁)
    refine ⟨Expr.done ⟨v, σ₁⟩, σ₁, [], ?_⟩
    change PrimStepRel (Expr.runningExpr s, σ₁) [] (Expr.done ⟨v, σ₁⟩, σ₁) []
    simpa [runningExpr_mem_update] using
      (PrimStepRel.ret (s := { s with mem := σ₁ }) hstepRet)
  · iintro %κ %e₂ %σ₂ %eₜ %Hstep
    obtain ⟨hκ, hε, t, ht, hcases⟩ :=
      (PrimStepRel_iff (Expr.runningExpr s) σ₁ κ e₂ σ₂ eₜ).mp Hstep
    rw [Expr.toSState_eq_some_iff] at ht
    obtain ⟨hrt, htm⟩ := ht
    have hts : t = { s with mem := σ₁ } := by
      have h := SState.ext_running (s := { s with mem := σ₁ }) (t := t)
        ((runningExpr_mem_update s σ₁).trans hrt) htm
      exact h.symm
    subst t
    subst κ
    subst eₜ
    rcases hcases with ⟨t', hstep', ht'⟩ | ⟨vret, mret, hret, he2, hσ2⟩ |
      ⟨f, hfault, he2, hσ2⟩
    · exfalso
      have hout := SStep_unique hstepRet hstep'
      cases hout
    · have heq := SStep_unique hstepRet hret
      injection heq with hv hm
      subst vret
      subst mret
      subst e₂
      subst σ₂
      imod Hclose with -
      iapply Iris.fupd_intro
      isimp
      isplitr
      · itrivial
      isplitl
      · iexact Hst
      isplitl
      · iapply (Iris.twp.value' (hlc := hlc) (Expr := Expr) (State := Mem)
          (Obs := Empty) (Val := SourceResult) (GF := HeapGF)
          (s := Iris.Stuckness.NotStuck) (E := ⊤)
          (v := (⟨v, σ₁⟩ : SourceResult)) (Φ := fun r => iprop(⌜φ r⌝)))
        ipureintro
        exact hφ
      · itrivial
    · exfalso
      have hout := SStep_unique hstepRet hfault
      cases hout

theorem twp_resume {hlc : Iris.HasLC}
    [iG : Iris.IrisGS_gen hlc Expr HeapGF] {γ : GName} {priv pub : Footprint}
    {snap : Mem} {M : HeapMap} {env : Env} {m : Mem} {p : Program}
    {retTy : STy} {k : SCont} {s' : SState} {φ : SourceResult → Prop}
    (hSI : StateIso iG γ priv pub snap)
    (hshape : HeapShape2 priv pub snap m)
    (hshape' : HeapShape2 priv pub snap s'.mem)
    (hdom : CellDomain M priv) (hcont : CellContents M m)
    (hcont' : CellContents M s'.mem)
    (hres : SResume env m p retTy k (.step s'))
    (hacc : StepAccess ⟨env, m, p, retTy, .skip, k⟩ (.step s'))
    (hnext : heapOwn γ M -∗
      WP (Expr.runningExpr s') @ Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]) :
    heapOwn γ M -∗
      WP (Expr.runningExpr ⟨env, m, p, retTy, .skip, k⟩) @ Iris.Stuckness.NotStuck ;
        ⊤ [{ r, iprop(⌜φ r⌝) }] := by
  exact twp_step_continue (hlc := hlc) (iG := iG) (γ := γ) (priv := priv)
    (pub := pub) (snap := snap) (M := M) (M' := M)
    (s := ⟨env, m, p, retTy, .skip, k⟩) (s' := s') (φ := φ)
    (fun σ ns obs nt => hSI σ ns obs nt) hshape hshape' hdom hcont hdom hcont'
    hacc hnext

theorem twp_ret_resume {hlc : Iris.HasLC}
    [iG : Iris.IrisGS_gen hlc Expr HeapGF] {γ : GName} {priv pub : Footprint}
    {snap : Mem} {M : HeapMap} {env : Env} {m : Mem} {p : Program}
    {retTy : STy} {k : SCont} {e : SExpr} {v v' : Val} {s' : SState}
    {R : Footprint} {φ : SourceResult → Prop}
    (hSI : StateIso iG γ priv pub snap)
    (hshape : HeapShape2 priv pub snap m)
    (hshape' : HeapShape2 priv pub snap s'.mem)
    (hdom : CellDomain M priv) (hcont : CellContents M m)
    (hcont' : CellContents M s'.mem)
    (he : evalExpr env m e = .ok v)
    (hc : castVal e.ty retTy v = .ok v')
    (hres : SResumeRet env m p retTy k v' (.step s'))
    (hreads : ExprReads env m e R)
    (hacc : StepAccess ⟨env, m, p, retTy, .ret (some e), k⟩ (.step s'))
    (hnext : heapOwn γ M -∗
      WP (Expr.runningExpr s') @ Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]) :
    heapOwn γ M -∗
      WP (Expr.runningExpr ⟨env, m, p, retTy, .ret (some e), k⟩) @
        Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }] := by
  exact twp_step_continue (hlc := hlc) (iG := iG) (γ := γ) (priv := priv)
    (pub := pub) (snap := snap) (M := M) (M' := M)
    (s := ⟨env, m, p, retTy, .ret (some e), k⟩) (s' := s') (φ := φ)
    (fun σ ns obs nt => hSI σ ns obs nt) hshape hshape' hdom hcont hdom hcont'
    hacc hnext

theorem twp_ite_true {hlc : Iris.HasLC}
    [iG : Iris.IrisGS_gen hlc Expr HeapGF] {γ : GName} {priv pub : Footprint}
    {snap : Mem} {M : HeapMap} {env : Env} {m : Mem} {p : Program}
    {retTy : STy} {c : SExpr} {t e : SStmt} {k : SCont} {R : Footprint}
    {φ : SourceResult → Prop} (hSI : StateIso iG γ priv pub snap)
    (hshape : HeapShape2 priv pub snap m)
    (hdom : CellDomain M priv) (hcont : CellContents M m)
    (hcond : evalCond env m c = .ok true)
    (hreads : CondReads env m c R) (hdisjR : R.Disjoint pub)
    (haccess : StepAccess ⟨env, m, p, retTy, .ite c t e, k⟩
      (.step ⟨env, m, p, retTy, t, k⟩))
    (hnext : heapOwn γ M -∗
      WP (Expr.runningExpr ⟨env, m, p, retTy, t, k⟩) @ Iris.Stuckness.NotStuck ;
        ⊤ [{ r, iprop(⌜φ r⌝) }]) :
    heapOwn γ M -∗
      WP (Expr.runningExpr ⟨env, m, p, retTy, .ite c t e, k⟩) @
        Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }] := by
  exact twp_step_continue (hlc := hlc) (iG := iG) (γ := γ) (priv := priv)
    (pub := pub) (snap := snap) (M := M) (M' := M)
    (s := ⟨env, m, p, retTy, .ite c t e, k⟩)
    (s' := ⟨env, m, p, retTy, t, k⟩) (φ := φ)
    (fun σ ns obs nt => hSI σ ns obs nt) hshape hshape hdom hcont hdom hcont
    haccess hnext

theorem twp_ite_false {hlc : Iris.HasLC}
    [iG : Iris.IrisGS_gen hlc Expr HeapGF] {γ : GName} {priv pub : Footprint}
    {snap : Mem} {M : HeapMap} {env : Env} {m : Mem} {p : Program}
    {retTy : STy} {c : SExpr} {t e : SStmt} {k : SCont} {R : Footprint}
    {φ : SourceResult → Prop} (hSI : StateIso iG γ priv pub snap)
    (hshape : HeapShape2 priv pub snap m)
    (hdom : CellDomain M priv) (hcont : CellContents M m)
    (hcond : evalCond env m c = .ok false)
    (hreads : CondReads env m c R) (hdisjR : R.Disjoint pub)
    (haccess : StepAccess ⟨env, m, p, retTy, .ite c t e, k⟩
      (.step ⟨env, m, p, retTy, e, k⟩))
    (hnext : heapOwn γ M -∗
      WP (Expr.runningExpr ⟨env, m, p, retTy, e, k⟩) @ Iris.Stuckness.NotStuck ;
        ⊤ [{ r, iprop(⌜φ r⌝) }]) :
    heapOwn γ M -∗
      WP (Expr.runningExpr ⟨env, m, p, retTy, .ite c t e, k⟩) @
        Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }] := by
  exact twp_step_continue (hlc := hlc) (iG := iG) (γ := γ) (priv := priv)
    (pub := pub) (snap := snap) (M := M) (M' := M)
    (s := ⟨env, m, p, retTy, .ite c t e, k⟩)
    (s' := ⟨env, m, p, retTy, e, k⟩) (φ := φ)
    (fun σ ns obs nt => hSI σ ns obs nt) hshape hshape hdom hcont hdom hcont
    haccess hnext

theorem twp_store {hlc : Iris.HasLC}
    [iG : Iris.IrisGS_gen hlc Expr HeapGF] {γ : GName} {priv pub : Footprint}
    {snap : Mem} {M M' : HeapMap} {env : Env} {m : Mem} {p : Program}
    {retTy : STy} {a i : SExpr} {t : STy} {rhs : SExpr} {k : SCont}
    {s' : SState} {v : Val} {b : Block} {o : Offset} {c : Chunk} {v' : Val}
    {m' : Mem} {R W : Footprint} {φ : SourceResult → Prop}
    (hSI : StateIso iG γ priv pub snap)
    (hshape : HeapShape2 priv pub snap m)
    (hshape' : HeapShape2 priv pub snap s'.mem)
    (hdom : CellDomain M priv) (hcont : CellContents M m)
    (hdom' : CellDomain M' priv) (hcont' : CellContents M' s'.mem)
    (hrhs : evalExpr env m rhs = .ok v)
    (had : evalAddr env m (.index a i t) = .ok (b, o))
    (hchunk : Chunk.ofTy? t.target = some c)
    (hcast : castVal rhs.ty (SLValue.index a i t).ty v = .ok v')
    (hstore : m.store c b o v' = .ok m')
    (hlv : storeLValue env m (.index a i t) rhs.ty v = .ok m')
    (hsres : SResume env m' p retTy k (.step s'))
    (hreads : ExprReads env m rhs R)
    (hwrite : W = Footprint.range b o c.size)
    (haccess : StepAccess ⟨env, m, p, retTy, .assign (.index a i t) rhs, k⟩
      (.step s'))
    (hnext : heapOwn γ M' -∗
      WP (Expr.runningExpr s') @ Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]) :
    heapOwn γ M -∗
      WP (Expr.runningExpr ⟨env, m, p, retTy, .assign (.index a i t) rhs, k⟩) @
        Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }] := by
  exact twp_step_continue (hlc := hlc) (iG := iG) (γ := γ) (priv := priv)
    (pub := pub) (snap := snap) (M := M) (M' := M')
    (s := ⟨env, m, p, retTy, .assign (.index a i t) rhs, k⟩) (s' := s')
    (φ := φ) (fun σ ns obs nt => hSI σ ns obs nt) hshape hshape' hdom hcont
    hdom' hcont' haccess hnext

theorem twp_assignLocal {hlc : Iris.HasLC}
    [iG : Iris.IrisGS_gen hlc Expr HeapGF] {γ : GName} {priv pub : Footprint}
    {snap : Mem} {M M' : HeapMap} {env : Env} {m : Mem} {p : Program}
    {retTy : STy} {x : VarName} {t : STy} {rhs : SExpr} {k : SCont}
    {s' : SState} {v v' : Val} {φ : SourceResult → Prop}
    (hSI : StateIso iG γ priv pub snap)
    (hshape : HeapShape2 priv pub snap m)
    (hshape' : HeapShape2 priv pub snap s'.mem)
    (hdom : CellDomain M priv) (hcont : CellContents M m)
    (hdom' : CellDomain M' priv) (hcont' : CellContents M' s'.mem)
    (hstep : SStep ⟨env, m, p, retTy, .assign (.var x t) rhs, k⟩ (.step s'))
    (haccess : StepAccess ⟨env, m, p, retTy, .assign (.var x t) rhs, k⟩
      (.step s'))
    (hnext : heapOwn γ M' -∗
      WP (Expr.runningExpr s') @ Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]) :
    heapOwn γ M -∗
      WP (Expr.runningExpr ⟨env, m, p, retTy, .assign (.var x t) rhs, k⟩) @
        Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }] := by
  exact twp_step_continue (hlc := hlc) (iG := iG) (γ := γ) (priv := priv)
    (pub := pub) (snap := snap) (M := M) (M' := M')
    (s := ⟨env, m, p, retTy, .assign (.var x t) rhs, k⟩) (s' := s')
    (φ := φ) (fun σ ns obs nt => hSI σ ns obs nt) hshape hshape' hdom hcont
    hdom' hcont' haccess hnext

theorem twp_decl_ok {hlc : Iris.HasLC}
    [iG : Iris.IrisGS_gen hlc Expr HeapGF] {γ : GName} {priv pub : Footprint}
    {snap : Mem} {M M' : HeapMap} {env : Env} {m : Mem} {p : Program}
    {retTy : STy} {x : VarName} {t : STy} {e : SExpr} {k : SCont}
    {s' : SState} {v v' : Val} {φ : SourceResult → Prop}
    (hSI : StateIso iG γ priv pub snap)
    (hshape : HeapShape2 priv pub snap m)
    (hshape' : HeapShape2 priv pub snap s'.mem)
    (hdom : CellDomain M priv) (hcont : CellContents M m)
    (hdom' : CellDomain M' priv) (hcont' : CellContents M' s'.mem)
    (hstep : SStep ⟨env, m, p, retTy, .decl x t e, k⟩ (.step s'))
    (haccess : StepAccess ⟨env, m, p, retTy, .decl x t e, k⟩ (.step s'))
    (hnext : heapOwn γ M' -∗
      WP (Expr.runningExpr s') @ Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]) :
    heapOwn γ M -∗
      WP (Expr.runningExpr ⟨env, m, p, retTy, .decl x t e, k⟩) @
        Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }] := by
  exact twp_step_continue (hlc := hlc) (iG := iG) (γ := γ) (priv := priv)
    (pub := pub) (snap := snap) (M := M) (M' := M')
    (s := ⟨env, m, p, retTy, .decl x t e, k⟩) (s' := s')
    (φ := φ) (fun σ ns obs nt => hSI σ ns obs nt) hshape hshape' hdom hcont
    hdom' hcont' haccess hnext

theorem twp_call {hlc : Iris.HasLC}
    [iG : Iris.IrisGS_gen hlc Expr HeapGF] {γ : GName} {priv pub : Footprint}
    {snap : Mem} {M M' : HeapMap} {env : Env} {m : Mem} {p : Program}
    {retTy : STy} {fname : String} {args : List SExpr}
    {dest : Option (VarName × STy)} {k : SCont} {fn : SFunc} {vs : List Val}
    {R : Footprint} {φ : SourceResult → Prop}
    (hSI : StateIso iG γ priv pub snap)
    (hshape : HeapShape2 priv pub snap m)
    (hdom : CellDomain M priv) (hcont : CellContents M m)
    (hdom' : CellDomain M' priv) (hcont' : CellContents M' m)
    (hlookup : p.lookup fname = some fn)
    (hargs : evalArgs env m args (fn.params.map (·.2)) = .ok vs)
    (hreads : ArgsReads env m args (fn.params.map (·.2)) R)
    (haccess : StepAccess ⟨env, m, p, retTy, .call fname args dest, k⟩
      (.step ⟨bindParams fn.params vs, m, p, fn.ret, fn.body,
        .frame env dest retTy k⟩))
    (hnext : heapOwn γ M' -∗
      WP (Expr.runningExpr ⟨bindParams fn.params vs, m, p, fn.ret, fn.body,
        .frame env dest retTy k⟩) @ Iris.Stuckness.NotStuck ;
        ⊤ [{ r, iprop(⌜φ r⌝) }]) :
    heapOwn γ M -∗
      WP (Expr.runningExpr ⟨env, m, p, retTy, .call fname args dest, k⟩) @
        Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }] := by
  exact twp_step_continue (hlc := hlc) (iG := iG) (γ := γ) (priv := priv)
    (pub := pub) (snap := snap) (M := M) (M' := M')
    (s := ⟨env, m, p, retTy, .call fname args dest, k⟩)
    (s' := ⟨bindParams fn.params vs, m, p, fn.ret, fn.body,
      .frame env dest retTy k⟩) (φ := φ)
    (fun σ ns obs nt => hSI σ ns obs nt) hshape hshape hdom hcont
    hdom' hcont' haccess hnext

theorem twp_loop_true {hlc : Iris.HasLC}
    [iG : Iris.IrisGS_gen hlc Expr HeapGF] {γ : GName} {priv pub : Footprint}
    {snap : Mem} {M : HeapMap} {env : Env} {m : Mem} {p : Program}
    {retTy : STy} {c : SExpr} {body : SStmt} {k : SCont} {R : Footprint}
    {φ : SourceResult → Prop} (hSI : StateIso iG γ priv pub snap)
    (hshape : HeapShape2 priv pub snap m)
    (hdom : CellDomain M priv) (hcont : CellContents M m)
    (hcond : evalCond env m c = .ok true)
    (hreads : CondReads env m c R)
    (haccess : StepAccess ⟨env, m, p, retTy, .loop c body, k⟩
      (.step ⟨env, m, p, retTy, body, .loop c body k⟩))
    (hnext : heapOwn γ M -∗
      WP (Expr.runningExpr ⟨env, m, p, retTy, body, .loop c body k⟩) @
        Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]) :
    heapOwn γ M -∗
      WP (Expr.runningExpr ⟨env, m, p, retTy, .loop c body, k⟩) @
        Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }] := by
  exact twp_step_continue (hlc := hlc) (iG := iG) (γ := γ) (priv := priv)
    (pub := pub) (snap := snap) (M := M) (M' := M)
    (s := ⟨env, m, p, retTy, .loop c body, k⟩)
    (s' := ⟨env, m, p, retTy, body, .loop c body k⟩) (φ := φ)
    (fun σ ns obs nt => hSI σ ns obs nt) hshape hshape hdom hcont hdom hcont
    haccess hnext

theorem twp_loop_false {hlc : Iris.HasLC}
    [iG : Iris.IrisGS_gen hlc Expr HeapGF] {γ : GName} {priv pub : Footprint}
    {snap : Mem} {M : HeapMap} {env : Env} {m : Mem} {p : Program}
    {retTy : STy} {c : SExpr} {body : SStmt} {k : SCont} {s' : SState}
    {R : Footprint} {φ : SourceResult → Prop}
    (hSI : StateIso iG γ priv pub snap)
    (hshape : HeapShape2 priv pub snap m)
    (hshape' : HeapShape2 priv pub snap s'.mem)
    (hdom : CellDomain M priv) (hcont : CellContents M m)
    (hcont' : CellContents M s'.mem)
    (hcond : evalCond env m c = .ok false)
    (hreads : CondReads env m c R)
    (hres : SResume env m p retTy k (.step s'))
    (haccess : StepAccess ⟨env, m, p, retTy, .loop c body, k⟩ (.step s'))
    (hnext : heapOwn γ M -∗
      WP (Expr.runningExpr s') @ Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }]) :
    heapOwn γ M -∗
      WP (Expr.runningExpr ⟨env, m, p, retTy, .loop c body, k⟩) @
        Iris.Stuckness.NotStuck ; ⊤ [{ r, iprop(⌜φ r⌝) }] := by
  exact twp_step_continue (hlc := hlc) (iG := iG) (γ := γ) (priv := priv)
    (pub := pub) (snap := snap) (M := M) (M' := M)
    (s := ⟨env, m, p, retTy, .loop c body, k⟩) (s' := s') (φ := φ)
    (fun σ ns obs nt => hSI σ ns obs nt) hshape hshape' hdom hcont hdom hcont'
    haccess hnext

theorem framed_resource_preserved {P : Mem → Prop} {F : Footprint} {s : SState}
    {o : SOutcome} (hP : FramedOn P F) (hacc : StepAccess s o)
    (hdisj : hacc.writes.Disjoint F)
    (hmeta : match o with
      | .step s' => s'.mem.next = s.mem.next ∧ BlockShapeAgree s.mem s'.mem
      | .ret _ m' => m'.next = s.mem.next ∧ BlockShapeAgree s.mem m'
      | .fault _ => True) :
    P s.mem → (match o with
      | .step s' => P s'.mem
      | .ret _ m' => P m'
      | .fault _ => P s.mem) := by
  intro hPs
  have hA : AgreesOn s.mem s.mem (hacc.reads.union hacc.writes) :=
    agreesOn_refl s.mem _
  obtain ⟨o', hstep', htrans⟩ := hacc.read_step s.mem hA
  have hss : ({ s with mem := s.mem } : SState) = s := by cases s; rfl
  rw [hss] at hstep'
  have ho : o' = o := (SStep_unique hacc.step hstep').symm
  subst o'
  unfold OutcomeTransport at htrans
  cases o with
  | step t =>
      change P t.mem
      rcases htrans with ⟨_, _, _, _, _, _, _, hcellsA, _, _⟩
      obtain ⟨hn, hb⟩ := hmeta
      have hdisj' : F.Disjoint hacc.writes :=
        (Footprint.disjoint_comm hacc.writes F).mp hdisj
      have hcellsF : ∀ l ∈ F, s.mem.cell? l.block l.off = t.mem.cell? l.block l.off := by
        intro l hl
        exact (hcellsA l (hdisj' l hl)).symm
      exact (hP s.mem t.mem hcellsF hn.symm hb).mp hPs
  | ret v m' =>
      change P m'
      have hm : m' = s.mem := sStep_ret_mem hacc.step
      rw [hm]
      exact hPs
  | fault f =>
      change P s.mem
      exact hPs

theorem framed_resource_preserved_pair {P₁ P₂ : Mem → Prop} {F : Footprint}
    {s₁ s₂ : SState} {o₁ o₂ : SOutcome}
    (hP₁ : FramedOn P₁ F) (hP₂ : FramedOn P₂ F)
    (hacc₁ : StepAccess s₁ o₁) (hacc₂ : StepAccess s₂ o₂)
    (hdisj₁ : hacc₁.writes.Disjoint F) (hdisj₂ : hacc₂.writes.Disjoint F)
    (hmeta₁ : match o₁ with
      | .step s' => s'.mem.next = s₁.mem.next ∧ BlockShapeAgree s₁.mem s'.mem
      | .ret _ m' => m'.next = s₁.mem.next ∧ BlockShapeAgree s₁.mem m'
      | .fault _ => True)
    (hmeta₂ : match o₂ with
      | .step s' => s'.mem.next = s₂.mem.next ∧ BlockShapeAgree s₂.mem s'.mem
      | .ret _ m' => m'.next = s₂.mem.next ∧ BlockShapeAgree s₂.mem m'
      | .fault _ => True) :
    (P₁ s₁.mem ∧ P₂ s₂.mem) →
      ((match o₁ with
        | .step s' => P₁ s'.mem
        | .ret _ m' => P₁ m'
        | .fault _ => P₁ s₁.mem) ∧
      (match o₂ with
        | .step s' => P₂ s'.mem
        | .ret _ m' => P₂ m'
        | .fault _ => P₂ s₂.mem)) := by
  intro hPair
  obtain ⟨hPs₁, hPs₂⟩ := hPair
  exact ⟨framed_resource_preserved hP₁ hacc₁ hdisj₁ hmeta₁ hPs₁,
    framed_resource_preserved hP₂ hacc₂ hdisj₂ hmeta₂ hPs₂⟩

theorem twp_frame_step {hlc : Iris.HasLC}
    [iG : Iris.IrisGS_gen hlc Expr HeapGF] {γ : GName} {priv pub : Footprint}
    {snap : Mem} {M M' : HeapMap} {s s' : SState} {F : Footprint}
    {P : Mem → Prop} {φ : SourceResult → Prop}
    (hSI : StateIso iG γ priv pub snap)
    (hF : F.Disjoint priv) (hFpub : F.Disjoint pub) (hP : FramedOn P F)
    (hshape : HeapShape2 priv pub snap s.mem)
    (hshape' : HeapShape2 priv pub snap s'.mem)
    (hdom : CellDomain M priv) (hcont : CellContents M s.mem)
    (hdom' : CellDomain M' priv) (hcont' : CellContents M' s'.mem)
    (hacc : StepAccess s (.step s'))
    (hpre : P s.mem)
    (hnext : heapOwn γ M' -∗
      WP (Expr.runningExpr s') @ Iris.Stuckness.NotStuck ;
        ⊤ [{ r, iprop(⌜φ r ∧ P r.mem⌝) }]) :
    heapOwn γ M -∗
      WP (Expr.runningExpr s) @ Iris.Stuckness.NotStuck ;
        ⊤ [{ r, iprop(⌜φ r ∧ P r.mem⌝) }] := by
  exact twp_step_continue (hlc := hlc) (iG := iG) (γ := γ) (priv := priv)
    (pub := pub) (snap := snap) (M := M) (M' := M') (s := s) (s' := s')
    (φ := fun r => φ r ∧ P r.mem)
    (fun σ ns obs nt => hSI σ ns obs nt) hshape hshape' hdom hcont hdom'
    hcont' hacc hnext

end Compare.Iris
