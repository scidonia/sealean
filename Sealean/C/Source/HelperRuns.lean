/-
The universal source helper runs of the shipped translation unit.

`SourceHelperRuns` (S4, `Sealean/C/Source/Compose.lean`) states one universal
body run per reachable helper.  This module is the S4b surface for discharging
it.  The lexer conjunct reads its precondition from the source semantics and
must also return a heap satisfying `jsonTapePre` at the caller's tape.  The
plain `jsonLexPre` does not require the two header words to be writable
(`jsonTapeRecordsPre` constrains only word indices `w ≥ 2`), and no source step
ever changes byte write permission: a store rewrites cell contents and leaves
`Alloc.writable` alone.  The conjunct was therefore false against `jsonLexPre`,
which is why the interface now takes the strengthened `jsonLexPreTape`; the
witness below is the kernel-checked reason, on a heap whose words 0 and 1 are
read-only while word 2 is writable, at capacity three.

The writability-invariance facts are reusable: `storeLValue`, one source step,
and a whole source run all preserve every `Mem.writable` query.
-/

import Sealean.C.Source.Compose

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Sealean.C.Source

open Sealean (Val Mem Block Offset Env Fault Chunk Alloc)
open Sealean.Json
open Sealean.Examples

/-! ## Stores and runs preserve write permission -/

/-- Storing through an lvalue never changes a byte's write permission. -/
theorem storeLValue_writable {env : Env} {m : Mem} {lv : SLValue} {src : STy}
    {v : Val} {m' : Mem} (h : storeLValue env m lv src v = .ok m') :
    ∀ (b : Block) (o len : Nat),
      m'.writable b o len = m.writable b o len := by
  intro b o len
  unfold storeLValue at h
  cases hc : castVal src lv.ty v with
  | error f => rw [hc] at h; cases h
  | ok v' =>
      rw [hc] at h
      cases ha : evalAddr env m lv with
      | error f => rw [ha] at h; cases h
      | ok p =>
          obtain ⟨bb, oo⟩ := p
          rw [ha] at h
          cases hk : Chunk.ofTy? lv.ty.target with
          | none => rw [hk] at h; cases h
          | some c =>
              rw [hk] at h
              exact (store_inBounds_writable h).2 b o len

/-- Resuming a continuation never changes the heap it reports. -/
theorem sResumeFun_mem (env : Env) (m : Mem) (p : Program) (rt : STy) (k : SCont) :
    (∀ s' : SState, sResumeFun env m p rt k = .step s' → s'.mem = m) ∧
    (∀ (v : Val) (m' : Mem), sResumeFun env m p rt k = .ret v m' → m' = m) ∧
    (∀ f : Fault, sResumeFun env m p rt k = .fault f → True) := by
  induction k with
  | stop =>
      refine ⟨?_, ?_, ?_⟩
      · intro s' h
        simp only [sResumeFun] at h
        cases h
      · intro v m' h
        simp only [sResumeFun] at h
        cases h
      · intro f h
        simp only [sResumeFun] at h
        cases h
        trivial
  | seq b k ih =>
      refine ⟨?_, ?_, ?_⟩
      · intro s' h
        simp only [sResumeFun] at h
        cases h
        rfl
      · intro v m' h
        simp only [sResumeFun] at h
        cases h
      · intro f h
        simp only [sResumeFun] at h
        cases h
  | frame env' dest rt' k ih =>
      refine ⟨?_, ?_, ?_⟩
      · intro s' h
        simp only [sResumeFun] at h
        cases h
      · intro v m' h
        simp only [sResumeFun] at h
        cases h
      · intro f h
        simp only [sResumeFun] at h
        cases h
        trivial
  | loop c body k ih =>
      simp only [sResumeFun]
      split
      · refine ⟨?_, ?_, ?_⟩
        · intro s' h
          cases h
          rfl
        · intro v m' h
          cases h
        · intro f h
          cases h
      · exact ih
      · refine ⟨?_, ?_, ?_⟩
        · intro s' h
          cases h
        · intro v m' h
          cases h
        · intro f h
          cases h
          trivial

/-- Returning through a continuation never changes the heap it reports. -/
theorem sResumeRetFun_mem (env : Env) (m : Mem) (p : Program) (rt : STy)
    (k : SCont) (v : Val) :
    (∀ s' : SState, sResumeRetFun env m p rt k v = .step s' → s'.mem = m) ∧
    (∀ (v' : Val) (m' : Mem), sResumeRetFun env m p rt k v = .ret v' m' → m' = m) ∧
    (∀ f : Fault, sResumeRetFun env m p rt k v = .fault f → True) := by
  induction k with
  | stop =>
      refine ⟨?_, ?_, ?_⟩
      · intro s' h
        simp only [sResumeRetFun] at h
        cases h
      · intro v' m' h
        simp only [sResumeRetFun] at h
        cases h
        rfl
      · intro f h
        simp only [sResumeRetFun] at h
        cases h
  | seq b k ih =>
      simp only [sResumeRetFun]
      exact ih
  | loop c body k ih =>
      simp only [sResumeRetFun]
      exact ih
  | frame env' dest rt' k ih =>
      cases dest with
      | none =>
          simp only [sResumeRetFun]
          exact sResumeFun_mem env' m p rt' k
      | some p =>
          obtain ⟨x, t⟩ := p
          simp only [sResumeRetFun]
          split
          · rename_i vv hc
            exact sResumeFun_mem (Env.update env' x vv) m p rt' k
          · refine ⟨?_, ?_, ?_⟩
            · intro s' h
              cases h
            · intro v' m' h
              cases h
            · intro f h
              cases h
              trivial

/-- A resumption that continues reports the heap it started from. -/
theorem SResume_mem_step {env : Env} {m : Mem} {p : Program} {rt : STy}
    {k : SCont} {o : SOutcome} (h : SResume env m p rt k o)
    {s' : SState} (he : o = .step s') : s'.mem = m := by
  have hfun : sResumeFun env m p rt k = .step s' := by
    rw [← SResume_iff_sResumeFun]
    rw [he] at h
    exact h
  exact (sResumeFun_mem env m p rt k).1 s' hfun

/-- A return resumption that continues reports the heap it started from. -/
theorem SResumeRet_mem_step {env : Env} {m : Mem} {p : Program} {rt : STy}
    {k : SCont} {v : Val} {o : SOutcome}
    (h : SResumeRet env m p rt k v o) {s' : SState} (he : o = .step s') :
    s'.mem = m := by
  have hfun : sResumeRetFun env m p rt k v = .step s' := by
    rw [← SResumeRet_iff_sResumeRetFun]
    rw [he] at h
    exact h
  exact (sResumeRetFun_mem env m p rt k v).1 s' hfun

/-- One continuing source step preserves write permission. -/
theorem SStep_writable {s s' : SState} (h : SStep s (.step s')) :
    ∀ (b : Block) (o len : Nat),
      s'.mem.writable b o len = s.mem.writable b o len := by
  intro b o len
  cases h with
  | skipStep hres =>
      exact (SResume_mem_step hres rfl) ▸ rfl
  | seqStep => rfl
  | declOk he hc hres =>
      exact (SResume_mem_step hres rfl) ▸ rfl
  | assignLocal he hc hres =>
      exact (SResume_mem_step hres rfl) ▸ rfl
  | assignHeap he hs hres =>
      have h1 : s'.mem = _ := SResume_mem_step hres rfl
      rw [h1]
      exact storeLValue_writable hs b o len
  | iteTrue hc => rfl
  | iteFalse hc => rfl
  | loopEnter hres =>
      exact (SResume_mem_step hres rfl) ▸ rfl
  | retNone hrt hres =>
      exact (SResumeRet_mem_step hres rfl) ▸ rfl
  | retSome he hc hres =>
      exact (SResumeRet_mem_step hres rfl) ▸ rfl
  | call hfn hargs => rfl

/-- A finite source run to a state preserves write permission. -/
theorem SRunN_writable {n : Nat} {s s' : SState}
    (h : SRunN s n (.step s')) :
    ∀ (b : Block) (o len : Nat),
      s'.mem.writable b o len = s.mem.writable b o len := by
  revert s s'
  induction n with
  | zero =>
      intro s s' h b o len
      cases h
      rfl
  | succ k ih =>
      intro s s' h b o len
      cases h with
      | step hstep ht =>
          exact (ih ht b o len).trans (SStep_writable hstep b o len)

/-! ## A heap whose first two tape words are read-only -/

/-- The tape allocation: 24 bytes, writable only from byte 16 (word 2) on. -/
def probeBlk : Alloc where
  size := 24
  data := fun _ => .undef
  writable := fun j => decide (16 ≤ j)

/-- The input allocation: empty. -/
def probeInput : Alloc where
  size := 0
  data := fun _ => .undef
  writable := fun _ => true

/-- The witness heap: an empty input block 1 and the probe tape block 2. -/
def probeMem : Mem where
  blocks := fun b => if b = 1 then some probeInput else if b = 2 then some probeBlk else none
  next := 3

/-- The lexer call's arguments on the empty input at capacity three. -/
def probeArgs : List Val := [.ptr 1 0, .int 0, .ptr 2 0, .int 3]

/-- The probe heap satisfies `jsonLexPre` on the empty input. -/
theorem probeMem_jsonLexPre : jsonLexPre probeArgs probeMem := by
  refine ⟨1, 2, 0, 0, 0, 3, [], rfl, rfl, by decide, by decide, by decide, ?_, ?_,
    Or.inl (by decide)⟩
  · intro i h
    simp at h
  · intro w hw2 hw3
    have hw : w = 2 := by omega
    subst hw
    exact ⟨by decide, by decide⟩

/-- The probe heap's first two tape words are not writable. -/
theorem probeMem_not_writable : probeMem.writable 2 0 8 = false := by
  decide

/-- The probe heap is not prepared for the lexer's header words. -/
theorem probeMem_not_jsonTapePre : ¬ jsonTapePre probeMem 2 0 3 := by
  intro h
  have hw : probeMem.writable 2 0 8 = true := h.2.2.1
  rw [probeMem_not_writable] at hw
  cases hw

/-- `jsonLexPre` alone admits a heap that is not prepared for the lexer, so the
lexer conjunct's precondition must be the strengthened `jsonLexPreTape`. -/
theorem jsonLexPre_not_jsonTapePre :
    ∃ (args : List Val) (m : Mem),
      jsonLexPre args m ∧ ¬ jsonTapePre m 2 0 3 :=
  ⟨probeArgs, probeMem, probeMem_jsonLexPre, probeMem_not_jsonTapePre⟩

/-! ## Universal helper body runs -/

/-- The `u64`-to-`u64` cast of a canonical `u64` integer is the identity. -/
private theorem cast_u64_u64_int (x : Nat) (hx : x < 2 ^ 64) :
    Val.cast .u64 .u64 (.int (x : Int)) = .ok (.int (x : Int)) := by
  have hx' : (x : Int) < (2 : Int) ^ 64 := by exact_mod_cast hx
  have hpow : (2 : Int) ^ 64 = 18446744073709551616 := by decide
  rw [hpow] at hx'
  simp [Val.cast, Ty.isInteger, Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg x) hx'

/-- Package a source run that has reached the function body's `return` into the
generic body run. The caller discharges the return cast for its own source type:
a `u64` local or arithmetic expression casts by identity, an `int` constant is
converted to the return type at the `return` statement. -/
theorem BodyRun_of_ret {p : Program} {f : SFunc} {args : List Val} {m : Mem}
    {k : SCont} {n : Nat} {e : SExpr} {env' : Env} {m' : Mem} {x : Nat}
    {kw : SCont}
    (hrun : SRunN ⟨bindParams f.params args, m, p, f.ret, f.body, k⟩ n
      (.step ⟨env', m', p, f.ret, .ret (some e), kw⟩))
    (hpass : RetPass kw k)
    (he : evalExpr env' m' e = .ok (.int (x : Int)))
    (hcast : castVal e.ty f.ret (.int (x : Int)) = .ok (.int (x : Int))) :
    BodyRun p f args m k (.int (x : Int)) m' :=
  ⟨n, e, env', kw, hrun, hpass, he, hcast⟩

/-- The `u64`-returning specialization of `BodyRun_of_ret` whose run passes
straight through to the caller's continuation. -/
theorem BodyRun_of_ret_u64 {p : Program} {f : SFunc} {args : List Val} {m : Mem}
    {k : SCont} {n : Nat} {e : SExpr} {env' : Env} {m' : Mem} {x : Nat}
    (hret : f.ret = .u64) (hty : e.ty = .u64)
    (hrun : SRunN ⟨bindParams f.params args, m, p, f.ret, f.body, k⟩ n
      (.step ⟨env', m', p, f.ret, .ret (some e), k⟩))
    (he : evalExpr env' m' e = .ok (.int (x : Int))) (hx : x < 2 ^ 64) :
    BodyRun p f args m k (.int (x : Int)) m' :=
  BodyRun_of_ret hrun (fun h => h) he
    (by rw [hret, hty]; exact cast_u64_u64_int x hx)

/-- Well-founded iteration of a source loop: from a body-entry state whose
measure is the Nat index, one iteration either returns to the body entry with
the measure decreased, or ends the loop. -/
theorem SRunN_loop_by_measure {p : Program} {rt : STy} {c : SExpr} {body : SStmt}
    {k : SCont} (P : Nat → Env → Mem → Prop)
    (hiter : ∀ j env m, P j env m →
      (∃ n env' m', SRunN ⟨env, m, p, rt, body, .loop c body k⟩ n
          (.step ⟨env', m', p, rt, body, .loop c body k⟩) ∧ P (j - 1) env' m')
      ∨ (∃ n o, SRunN ⟨env, m, p, rt, body, .loop c body k⟩ n o))
    (hpos : ∀ j env m, P j env m → 0 < j) :
    ∀ j env m, P j env m → ∃ n o, SRunN ⟨env, m, p, rt, body, .loop c body k⟩ n o := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
      intro env m hj
      rcases hiter j env m hj with ⟨n, env', m', hrun, hj'⟩ | ⟨n, o, hrun⟩
      · have hlt : j - 1 < j := by have := hpos j env m hj; omega
        obtain ⟨n', o', hrun'⟩ := ih (j - 1) hlt env' m' hj'
        exact ⟨n + n', o', sRunN_append hrun hrun'⟩
      · exact ⟨n, o, hrun⟩

/-- Fuel for the `grammar_step` table: the number of source steps from the
body entry to the `return r` state, for each `(st, tag)` pair in the table's
domain. -/
private def grammar_step_fuel (st tag : Nat) : Nat :=
  match st with
  | 0 => match tag with
         | 0 => 7
         | 2 => 8
         | _ => if 6 ≤ tag ∧ tag ≤ 10 then 6 else 8
  | 1 => 13
  | 2 => match tag with
         | 0 => 8 | 1 => 10 | 2 => 9
         | _ => if 6 ≤ tag ∧ tag ≤ 10 then 7 else 10
  | 3 => match tag with
         | 0 => 9 | 2 => 10
         | _ => if 6 ≤ tag ∧ tag ≤ 10 then 8 else 10
  | 4 => match tag with | 4 => 9 | 1 => 10 | _ => 10
  | 5 => match tag with | 10 => 10 | 3 => 11 | _ => 11
  | 6 => match tag with | 10 => 11 | _ => 11
  | 7 => match tag with | 5 => 12 | _ => 12
  | 8 => match tag with
         | 0 => 14 | 2 => 15
         | _ => if 6 ≤ tag ∧ tag ≤ 10 then 13 else 15
  | 9 => match tag with | 4 => 14 | 3 => 15 | _ => 15
  | _ => 0

private theorem grammar_step_fuel_le (st tag : Nat) (hst : st < 10)
    (_htag : tag < 11) :
    st = 0 ∨ st = 1 ∨ st = 2 ∨ st = 3 ∨ st = 4 ∨
      st = 5 ∨ st = 6 ∨ st = 7 ∨ st = 8 ∨ st = 9 := by omega

private theorem grammar_step_tag_le (tag : Nat) (htag : tag < 11) :
    tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5 ∨
      tag = 6 ∨ tag = 7 ∨ tag = 8 ∨ tag = 9 ∨ tag = 10 := by omega

/-- One table entry: the source run to the `return r` state, the returned
word, the canonical `u64` cast, and the word's bound. -/
private theorem grammar_step_run (st tag : Nat) (hst : st < 10) (htag : tag < 11)
    (m : Mem) (k : SCont) :
    ∃ (env' : Env),
      SRunN ⟨bindParams [("st", .u64), ("tag", .u64)] [.int (st : Int), .int (tag : Int)],
          m, shippedProgram, .u64, bodyOf shippedProgram "grammar_step", k⟩
        (grammar_step_fuel st tag)
        (.step ⟨env', m, shippedProgram, .u64, .ret (some (.var "r" .u64)), k⟩) ∧
      evalExpr env' m (.var "r" .u64) = .ok (.int (grammarStepWord st tag)) ∧
      ((grammarStepWord st tag).toNat : Int) = grammarStepWord st tag ∧
      (grammarStepWord st tag).toNat < 2 ^ 64 := by
  have hst' := grammar_step_fuel_le st tag hst htag
  rcases hst' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    have htag' := grammar_step_tag_le tag htag
  all_goals
    rcases htag' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨_, (SRunN_iff_sRunFun _ _ _).2 (by rfl), by rfl, by decide, by decide⟩

/-- The universal `grammar_step` run. -/
theorem grammar_step_run_universal :
    ∀ (args : List Val) (m : Mem) (k : SCont), grammarStepPre args m →
      ∃ (f : SFunc) (v : Val) (m' : Mem),
        shippedProgram.lookup "grammar_step" = some f ∧
          grammarStepPost args m v m' ∧ BodyRun shippedProgram f args m k v m' := by
  intro args m k hpre
  obtain ⟨st, tag, rfl, hst, htag⟩ := hpre
  obtain ⟨fn, hfn⟩ : ∃ g, shippedProgram.lookup "grammar_step" = some g := ⟨_, rfl⟩
  have hparams : fn.params = [("st", .u64), ("tag", .u64)] := by
    have h : (shippedProgram.lookup "grammar_step").map (fun f => f.params) =
        some [("st", .u64), ("tag", .u64)] := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hret : fn.ret = .u64 := by
    have h : (shippedProgram.lookup "grammar_step").map (fun f => f.ret) = some .u64 := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have hbody : fn.body = bodyOf shippedProgram "grammar_step" := by
    simp [bodyOf, hfn]
  obtain ⟨env', hrun, heval, hcast, hlt⟩ := grammar_step_run st tag hst htag m k
  refine ⟨fn, .int ((grammarStepWord st tag).toNat : Int), m, hfn,
    ⟨st, tag, rfl, rfl, ?_⟩, ?_⟩
  · rw [hcast]
  · refine BodyRun_of_ret_u64 (e := .var "r" .u64) (x := (grammarStepWord st tag).toNat)
      (n := grammar_step_fuel st tag) (env' := env') hret rfl ?_ ?_ hlt
    · rw [hparams, hret, hbody]
      exact hrun
    · rw [hcast]
      exact heval

section LiteralUniversal

open Sealean.C.Source.Fragment

/-! ## Expression shapes of `literal` -/

def literal_exprAt (k : Nat) : SExpr :=
  .index (.var "p" (.ptr .u8)) (.arith .add (.var "i" .u64) (.num k .int) .u64) .u8

def literal_byteIs (k c : Nat) : SExpr :=
  .cmp .eq (literal_exprAt k) (.num c .int)

/-- The head-byte test `p[i] == c` (the emitted body indexes by `i`, not `i + 0`). -/
def literal_byteIs0 (c : Nat) : SExpr :=
  .cmp .eq (.index (.var "p" (.ptr .u8)) (.var "i" .u64) .u8) (.num c .int)

def literal_within (k : Nat) : SExpr :=
  .cmp .le (.arith .add (.var "i" .u64) (.num k .int) .u64) (.var "n" .u64)

def literal_inRange : SExpr := .cmp .lt (.var "i" .u64) (.var "n" .u64)

/-! ## Scalar `Val` facts -/

theorem literal_interpret_u64 (x : Int) (h0 : 0 ≤ x) (h : x < 2 ^ 64) :
    Ty.interpret .u64 x = x := by
  show Val.normalize 64 x = x
  unfold Val.normalize
  rw [Int.emod_eq_of_lt h0 h]

theorem literal_add_u64 (i k : Nat) (h : i + k < 2 ^ 64) :
    Val.arith .u64 .add (.int (i : Int)) (.int (k : Int)) =
      .ok (.int ((i + k : Nat) : Int)) := by
  simp [Val.arith, Val.ofSigned, Ty.isSigned, Ty.bitWidth, Ty.interpret, Val.normalize]
  omega

theorem literal_cast_u64_self (x : Nat) (hx : x < 2 ^ 64) :
    castVal .u64 .u64 (.int (x : Int)) = .ok (.int (x : Int)) := by
  have h0 : (0 : Int) ≤ (x : Int) := Int.natCast_nonneg x
  have hI : (x : Int) < (2 : Int) ^ 64 := by exact_mod_cast hx
  simp [castVal, Val.cast, STy.target, Ty.isInteger, Ty.interpret, Ty.isSigned,
    Ty.bitWidth, Val.normalize]
  exact Int.emod_eq_of_lt h0 hI

theorem literal_cast_int_u64 (k : Nat)
    (hk : castVal .int .u64 (.int (k : Int)) = .ok (.int (k : Int))) :
    castVal .int .u64 (.int (k : Int)) = .ok (.int (k : Int)) := hk

theorem literal_ptrAdd {m : Mem} {b o k : Nat} {blk : Alloc}
    (hblk : m.blocks b = some blk) (hk : o + k ≤ blk.size) :
    m.ptrAdd (.ptr b o) (k : Int) = .ok (.ptr b (o + k)) := by
  simp only [Mem.ptrAdd, hblk]
  have hge : ¬ ((o : Int) + (k : Int)) < 0 := by omega
  rw [if_neg hge]
  have hle : (((o : Int) + (k : Int)).toNat) ≤ blk.size := by omega
  rw [if_pos hle]
  have : (((o : Int) + (k : Int)).toNat) = o + k := by omega
  rw [this]

/-! ## Expression evaluation -/

theorem literal_eval_add (E : Env) (m : Mem) (i k : Nat)
    (hei : E "i" = some (.int (i : Int))) (hk : i + k < 2 ^ 64)
    (hkcast : castVal .int .u64 (.int (k : Int)) = .ok (.int (k : Int))) :
    evalExpr E m (.arith .add (.var "i" .u64) (.num k .int) .u64) =
      .ok (.int ((i + k : Nat) : Int)) := by
  have ha : evalExpr E m (.var "i" .u64) = .ok (.int (i : Int)) := by
    rw [frag_evalExpr_var, hei]
  have hb : evalExpr E m (.num k .int) = .ok (.int (k : Int)) := rfl
  rw [frag_evalExpr_arith ha hb]
  simp only [SExpr.ty]
  have hi : i < 2 ^ 64 := by omega
  have h1 : castVal .u64 .u64 (.int (i : Int)) = .ok (.int (i : Int)) :=
    literal_cast_u64_self i hi
  rw [h1, hkcast]
  exact literal_add_u64 i k hk

theorem literal_evalAt (E : Env) (m : Mem) (b o i k : Nat) {blk : Alloc} {c : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hcell : m.cell? b (o + i + k) = some (.byte c))
    (hblk : m.blocks b = some blk)
    (hsize : o + i + k < blk.size)
    (hadd : i + k < 2 ^ 64)
    (hkcast : castVal .int .u64 (.int (k : Int)) = .ok (.int (k : Int))) :
    evalExpr E m (literal_exprAt k) = .ok (.int (c.toNat : Int)) := by
  have hcell' : m.cell? b (o + (i + k)) = some (.byte c) := by
    rw [show o + (i + k) = o + i + k by omega]; exact hcell
  have haddI : ((i + k : Nat) : Int) < 2 ^ 64 := by exact_mod_cast hadd
  have h0I : (0 : Int) ≤ ((i + k : Nat) : Int) := Int.natCast_nonneg _
  have hsum : ((i : Int) + (k : Int)) = ((i + k : Nat) : Int) := by omega
  have ha : evalExpr E m (.var "p" (.ptr .u8)) = .ok (.ptr b o) := by
    rw [frag_evalExpr_var, hp]
  have hi : evalExpr E m (.arith .add (.var "i" .u64) (.num k .int) .u64) =
      .ok (.int ((i + k : Nat) : Int)) := literal_eval_add E m i k hei hadd hkcast
  rw [show literal_exprAt k =
      .index (.var "p" (.ptr .u8)) (.arith .add (.var "i" .u64) (.num k .int) .u64) .u8 from rfl]
  rw [frag_evalExpr_index ha hi]
  have hptr : m.ptrAdd (.ptr b o)
      ((SExpr.arith .add (.var "i" .u64) (.num k .int) .u64).ty.target.interpret
          ((i + k : Nat) : Int) * (STy.u8.target.sizeOf : Int)) =
        .ok (.ptr b (o + (i + k))) := by
    show m.ptrAdd (.ptr b o)
      (Ty.interpret .u64 ((i + k : Nat) : Int) * (Ty.sizeOf .u8 : Int)) = _
    have h' : Ty.interpret .u64 ((i + k : Nat) : Int) * (Ty.sizeOf .u8 : Int) =
        ((i + k : Nat) : Int) := by
      rw [literal_interpret_u64 _ h0I haddI]
      show ((i + k : Nat) : Int) * ((Ty.sizeOf .u8 : Nat) : Int) = ((i + k : Nat) : Int)
      rw [show Ty.sizeOf .u8 = 1 from rfl]
      simp
    rw [h']
    exact literal_ptrAdd hblk (by omega)
  rw [hptr]
  simp only [Chunk.ofTy?]
  exact jsonLexAux_mem_load_u8_byte hcell'

/-! ## Cast helpers -/

theorem literal_cast_u8_int (c : UInt8) :
    castVal .u8 .int (.int (c.toNat : Int)) = .ok (.int (c.toNat : Int)) := by
  have h1 : (c.toNat : Int) % 256 = (c.toNat : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast UInt8.toNat_lt c)
  have h2 : (c.toNat : Int) % 4294967296 = (c.toNat : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _)
      (by have h := UInt8.toNat_lt c; omega)
  simp [castVal, Val.cast, STy.target, Ty.isInteger, Ty.interpret, Ty.isSigned,
    Ty.bitWidth, Val.normalize, h1, h2]

theorem literal_cast_int_int (d : Nat) (hd : d < 2 ^ 31) :
    castVal .int .int (.int (d : Int)) = .ok (.int (d : Int)) := by
  have h2 : (d : Int) % 4294967296 = (d : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  simp [castVal, Val.cast, STy.target, Ty.isInteger, Ty.interpret, Ty.isSigned,
    Ty.bitWidth, Val.normalize, Val.signedValue, h2]
  omega

theorem literal_compare_eq_int (x y : Int) :
    Val.compare .i32 .eq (.int x) (.int y) = .ok (.int (if x = y then 1 else 0)) := by
  by_cases h : x = y <;> simp [Val.compare, h]

theorem literal_compare_lt_u64 (i n : Nat) (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) :
    Val.compare .u64 .lt (.int (i : Int)) (.int (n : Int)) =
      .ok (.int (if decide (i < n) then 1 else 0)) := by
  have hi' : (i : Int) % 18446744073709551616 = (i : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  have hn' : (n : Int) % 18446744073709551616 = (n : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  by_cases h : i < n
  · have h' : (i : Int) < (n : Int) := by exact_mod_cast h
    simp [Val.compare, Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize, hi', hn', h, h']
  · have h' : ¬ ((i : Int) < (n : Int)) := by omega
    simp [Val.compare, Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize, hi', hn', h, h']

theorem literal_compare_le_u64 (x n : Nat) (hxn : x < 2 ^ 64) (hn : n < 2 ^ 64) :
    Val.compare .u64 .le (.int (x : Int)) (.int (n : Int)) =
      .ok (.int (if decide (x ≤ n) then 1 else 0)) := by
  have hx' : (x : Int) % 18446744073709551616 = (x : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  have hn' : (n : Int) % 18446744073709551616 = (n : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  by_cases h : x ≤ n
  · have h' : (x : Int) ≤ (n : Int) := by exact_mod_cast h
    simp [Val.compare, Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize, hx', hn', h, h']
  · have h' : ¬ ((x : Int) ≤ (n : Int)) := by omega
    simp [Val.compare, Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize, hx', hn', h, h']

theorem literal_byte_beq_iff (c : UInt8) (d : Nat) (hd : d < 256) :
    ((c == UInt8.ofNat d) = true) ↔ c.toNat = d := by
  rw [beq_iff_eq]
  constructor
  · intro h; rw [h]; simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hd]
  · intro h
    exact UInt8.toNat_inj.mp (by simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hd] using h)

/-! ## Byte and comparison expression evaluation -/

theorem literal_eval_byte_eq (E : Env) (m : Mem) (b o i k d : Nat) {blk : Alloc}
    {c : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hcell : m.cell? b (o + i + k) = some (.byte c))
    (hblk : m.blocks b = some blk) (hsize : o + i + k < blk.size)
    (hadd : i + k < 2 ^ 64)
    (hkcast : castVal .int .u64 (.int (k : Int)) = .ok (.int (k : Int)))
    (hd : d < 256) :
    evalExpr E m (.cmp .eq (literal_exprAt k) (.num d .int)) =
      .ok (.int (if (c == UInt8.ofNat d) then 1 else 0)) := by
  have ha := literal_evalAt E m b o i k hp hei hcell hblk hsize hadd hkcast
  have hb : evalExpr E m (.num d .int) = .ok (.int (d : Int)) := rfl
  rw [frag_evalExpr_cmp (a := literal_exprAt k) (b := .num d .int) (tc := .int)
    (by rfl) ha hb]
  rw [show SExpr.ty (literal_exprAt k) = STy.u8 from rfl,
      show SExpr.ty (SExpr.num d STy.int) = STy.int from rfl]
  rw [literal_cast_u8_int (c := c), literal_cast_int_int d (by omega)]
  dsimp only
  rw [show STy.int.target = Ty.i32 from rfl,
      show cmpOpToVal SCmpOp.eq = Val.CmpOp.eq from rfl]
  rw [literal_compare_eq_int]
  by_cases h : c.toNat = d
  · have hb' : (c == UInt8.ofNat d) = true :=
      (literal_byte_beq_iff c d (by omega)).mpr h
    simp [h, hb']
  · have hb' : (c == UInt8.ofNat d) = false := by
      cases hh : (c == UInt8.ofNat d) with
      | false => rfl
      | true => exact absurd ((literal_byte_beq_iff c d (by omega)).mp hh) h
    simp [hb']
    omega

theorem literal_eval_byte0_eq (E : Env) (m : Mem) (b o i d : Nat) {blk : Alloc}
    {c : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hcell : m.cell? b (o + i) = some (.byte c))
    (hblk : m.blocks b = some blk) (hsize : o + i < blk.size)
    (hi : i < 2 ^ 64) (hd : d < 256) :
    evalExpr E m (literal_byteIs0 d) =
      .ok (.int (if (c == UInt8.ofNat d) then 1 else 0)) := by
  have ha : evalExpr E m (.var "p" (.ptr .u8)) = .ok (.ptr b o) := by
    rw [frag_evalExpr_var, hp]
  have hiv : evalExpr E m (.var "i" .u64) = .ok (.int (i : Int)) := by
    rw [frag_evalExpr_var, hei]
  have hix : evalExpr E m (.index (.var "p" (.ptr .u8)) (.var "i" .u64) .u8) =
      .ok (.int (c.toNat : Int)) := by
    rw [frag_evalExpr_index ha hiv]
    have hptr : m.ptrAdd (.ptr b o)
        ((SExpr.var "i" STy.u64).ty.target.interpret (i : Int) *
          (STy.u8.target.sizeOf : Int)) = .ok (.ptr b (o + i)) := by
      show m.ptrAdd (.ptr b o) (Ty.interpret .u64 (i : Int) * (Ty.sizeOf .u8 : Int)) = _
      have h' : Ty.interpret .u64 (i : Int) * (Ty.sizeOf .u8 : Int) = (i : Int) := by
        rw [literal_interpret_u64 _ (Int.natCast_nonneg _) (by exact_mod_cast hi)]
        show (i : Int) * ((Ty.sizeOf .u8 : Nat) : Int) = (i : Int)
        rw [show Ty.sizeOf .u8 = 1 from rfl]
        simp
      rw [h']
      exact literal_ptrAdd hblk (by omega)
    rw [hptr]
    simp only [Chunk.ofTy?]
    exact jsonLexAux_mem_load_u8_byte hcell
  have hb : evalExpr E m (.num d .int) = .ok (.int (d : Int)) := rfl
  rw [show literal_byteIs0 d =
      .cmp .eq (.index (.var "p" (.ptr .u8)) (.var "i" .u64) .u8) (.num d .int) from rfl]
  rw [frag_evalExpr_cmp (a := .index (.var "p" (.ptr .u8)) (.var "i" .u64) .u8)
    (b := .num d .int) (tc := .int) (by rfl) hix hb]
  rw [show SExpr.ty (.index (.var "p" (.ptr .u8)) (.var "i" .u64) .u8) = STy.u8 from rfl,
      show SExpr.ty (SExpr.num d STy.int) = STy.int from rfl]
  rw [literal_cast_u8_int (c := c), literal_cast_int_int d (by omega)]
  dsimp only
  rw [show STy.int.target = Ty.i32 from rfl,
      show cmpOpToVal SCmpOp.eq = Val.CmpOp.eq from rfl]
  rw [literal_compare_eq_int]
  by_cases h : c.toNat = d
  · have hb' : (c == UInt8.ofNat d) = true :=
      (literal_byte_beq_iff c d (by omega)).mpr h
    simp [h, hb']
  · have hb' : (c == UInt8.ofNat d) = false := by
      cases hh : (c == UInt8.ofNat d) with
      | false => rfl
      | true => exact absurd ((literal_byte_beq_iff c d (by omega)).mp hh) h
    simp [hb']
    omega

theorem literal_eval_inRange (E : Env) (m : Mem) (i n : Nat)
    (hei : E "i" = some (.int (i : Int))) (hen : E "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) :
    evalExpr E m (.cmp .lt (.var "i" .u64) (.var "n" .u64)) =
      .ok (.int (if decide (i < n) then 1 else 0)) := by
  have ha : evalExpr E m (.var "i" .u64) = .ok (.int (i : Int)) := by
    rw [frag_evalExpr_var, hei]
  have hb : evalExpr E m (.var "n" .u64) = .ok (.int (n : Int)) := by
    rw [frag_evalExpr_var, hen]
  rw [frag_evalExpr_cmp (a := .var "i" .u64) (b := .var "n" .u64) (tc := .u64)
    (by rfl) ha hb]
  rw [show SExpr.ty (SExpr.var "i" STy.u64) = STy.u64 from rfl,
      show SExpr.ty (SExpr.var "n" STy.u64) = STy.u64 from rfl]
  rw [literal_cast_u64_self i hi, literal_cast_u64_self n hn]
  exact literal_compare_lt_u64 i n hi hn

theorem literal_eval_within (E : Env) (m : Mem) (i n k : Nat)
    (hei : E "i" = some (.int (i : Int))) (hen : E "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hk : i + k < 2 ^ 64)
    (hkcast : castVal .int .u64 (.int (k : Int)) = .ok (.int (k : Int))) :
    evalExpr E m (.cmp .le (.arith .add (.var "i" .u64) (.num k .int) .u64)
        (.var "n" .u64)) =
      .ok (.int (if decide (i + k ≤ n) then 1 else 0)) := by
  have ha : evalExpr E m (.arith .add (.var "i" .u64) (.num k .int) .u64) =
      .ok (.int ((i + k : Nat) : Int)) := literal_eval_add E m i k hei hk hkcast
  have hb : evalExpr E m (.var "n" .u64) = .ok (.int (n : Int)) := by
    rw [frag_evalExpr_var, hen]
  rw [frag_evalExpr_cmp (a := .arith .add (.var "i" .u64) (.num k .int) .u64)
    (b := .var "n" .u64) (tc := .u64) (by rfl) ha hb]
  rw [show SExpr.ty (SExpr.arith .add (SExpr.var "i" STy.u64) (SExpr.num k STy.int) STy.u64) = STy.u64 from rfl,
      show SExpr.ty (SExpr.var "n" STy.u64) = STy.u64 from rfl]
  rw [literal_cast_u64_self (i + k) hk, literal_cast_u64_self n hn]
  exact literal_compare_le_u64 (i + k) n hk hn

/-! ## Condition shapes -/

def literal_nullCond : SExpr :=
  .land (.land (.land (.land (.land literal_inRange (literal_byteIs0 110))
        (literal_within 4)) (literal_byteIs 1 117)) (literal_byteIs 2 108))
    (literal_byteIs 3 108)

def literal_trueCond : SExpr :=
  .land (.land (.land (.land (.land literal_inRange (literal_byteIs0 116))
        (literal_within 4)) (literal_byteIs 1 114)) (literal_byteIs 2 117))
    (literal_byteIs 3 101)

def literal_falseCond : SExpr :=
  .land (.land (.land (.land (.land (.land literal_inRange (literal_byteIs0 102))
        (literal_within 5)) (literal_byteIs 1 97)) (literal_byteIs 2 108))
    (literal_byteIs 3 115)) (literal_byteIs 4 101)

/-! ## `&&` composition -/

theorem literal_land_bool {E : Env} {m : Mem} {a b : SExpr} {p q : Bool}
    (ha : evalExpr E m a = .ok (.int (if p = true then 1 else 0)))
    (hb : evalExpr E m b = .ok (.int (if q = true then 1 else 0))) :
    evalExpr E m (.land a b) = .ok (.int (if (p && q) = true then 1 else 0)) := by
  simp only [evalExpr, ha, hb, Val.truthy]
  cases p <;> cases q <;> simp

theorem literal_land_false {E : Env} {m : Mem} {a b : SExpr} {p : Bool}
    (ha : evalExpr E m a = .ok (.int (if p = true then 1 else 0))) (hp : p = false) :
    evalExpr E m (.land a b) = .ok (.int 0) := by
  simp [evalExpr, ha, hp, Val.truthy]

theorem literal_evalCond_int {E : Env} {m : Mem} {e : SExpr} {p : Bool}
    (h : evalExpr E m e = .ok (.int (if p = true then 1 else 0))) :
    evalCond E m e = .ok p := by
  simp only [evalCond, h, Val.truthy]
  cases p <;> simp

theorem literal_evalCond_false {E : Env} {m : Mem} {e : SExpr}
    (h : evalExpr E m e = .ok (.int 0)) : evalCond E m e = .ok false := by
  simp only [evalCond, h, Val.truthy]
  rw [show decide ((0 : Int) ≠ 0) = false from by decide]

/-! ## Full condition evaluations -/

theorem literal_nullCond_eval (E : Env) (m : Mem) (b o i n : Nat) {blk : Alloc}
    {c0 c1 c2 c3 : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hen : E "n" = some (.int (n : Int)))
    (hblk : m.blocks b = some blk) (hbound : o + n ≤ blk.size)
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hi5 : i + 5 < 2 ^ 64)
    (h4 : i + 4 ≤ n)
    (h0 : m.cell? b (o + i) = some (.byte c0))
    (h1 : m.cell? b (o + i + 1) = some (.byte c1))
    (h2 : m.cell? b (o + i + 2) = some (.byte c2))
    (h3 : m.cell? b (o + i + 3) = some (.byte c3)) :
    evalCond E m literal_nullCond = .ok
      (((((decide (i < n) && (c0 == UInt8.ofNat 110)) && decide (i + 4 ≤ n)) &&
        (c1 == UInt8.ofNat 117)) && (c2 == UInt8.ofNat 108)) &&
        (c3 == UInt8.ofNat 108)) := by
  have eR := literal_eval_inRange E m i n hei hen hi hn
  have e0 := literal_eval_byte0_eq E m b o i 110 hp hei h0 hblk (by omega) hi (by decide)
  have e4 := literal_eval_within E m i n 4 hei hen hi hn (by omega) (by rfl)
  have e1 := literal_eval_byte_eq E m b o i 1 117 hp hei h1 hblk
    (by omega) (by omega) (by rfl) (by decide)
  have e2 := literal_eval_byte_eq E m b o i 2 108 hp hei h2 hblk
    (by omega) (by omega) (by rfl) (by decide)
  have e3 := literal_eval_byte_eq E m b o i 3 108 hp hei h3 hblk
    (by omega) (by omega) (by rfl) (by decide)
  have j1 := literal_land_bool eR e0
  have j2 := literal_land_bool j1 e4
  have j3 := literal_land_bool j2 e1
  have j4 := literal_land_bool j3 e2
  have j5 := literal_land_bool j4 e3
  simpa [literal_nullCond, literal_byteIs, literal_within, literal_inRange]
    using literal_evalCond_int j5

theorem literal_trueCond_eval (E : Env) (m : Mem) (b o i n : Nat) {blk : Alloc}
    {c0 c1 c2 c3 : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hen : E "n" = some (.int (n : Int)))
    (hblk : m.blocks b = some blk) (hbound : o + n ≤ blk.size)
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hi5 : i + 5 < 2 ^ 64)
    (h4 : i + 4 ≤ n)
    (h0 : m.cell? b (o + i) = some (.byte c0))
    (h1 : m.cell? b (o + i + 1) = some (.byte c1))
    (h2 : m.cell? b (o + i + 2) = some (.byte c2))
    (h3 : m.cell? b (o + i + 3) = some (.byte c3)) :
    evalCond E m literal_trueCond = .ok
      (((((decide (i < n) && (c0 == UInt8.ofNat 116)) && decide (i + 4 ≤ n)) &&
        (c1 == UInt8.ofNat 114)) && (c2 == UInt8.ofNat 117)) &&
        (c3 == UInt8.ofNat 101)) := by
  have eR := literal_eval_inRange E m i n hei hen hi hn
  have e0 := literal_eval_byte0_eq E m b o i 116 hp hei h0 hblk (by omega) hi (by decide)
  have e4 := literal_eval_within E m i n 4 hei hen hi hn (by omega) (by rfl)
  have e1 := literal_eval_byte_eq E m b o i 1 114 hp hei h1 hblk
    (by omega) (by omega) (by rfl) (by decide)
  have e2 := literal_eval_byte_eq E m b o i 2 117 hp hei h2 hblk
    (by omega) (by omega) (by rfl) (by decide)
  have e3 := literal_eval_byte_eq E m b o i 3 101 hp hei h3 hblk
    (by omega) (by omega) (by rfl) (by decide)
  have j1 := literal_land_bool eR e0
  have j2 := literal_land_bool j1 e4
  have j3 := literal_land_bool j2 e1
  have j4 := literal_land_bool j3 e2
  have j5 := literal_land_bool j4 e3
  simpa [literal_trueCond, literal_byteIs, literal_within, literal_inRange]
    using literal_evalCond_int j5

theorem literal_falseCond_eval (E : Env) (m : Mem) (b o i n : Nat) {blk : Alloc}
    {c0 c1 c2 c3 c4 : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hen : E "n" = some (.int (n : Int)))
    (hblk : m.blocks b = some blk) (hbound : o + n ≤ blk.size)
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hi5 : i + 5 < 2 ^ 64)
    (h5 : i + 5 ≤ n)
    (h0 : m.cell? b (o + i) = some (.byte c0))
    (h1 : m.cell? b (o + i + 1) = some (.byte c1))
    (h2 : m.cell? b (o + i + 2) = some (.byte c2))
    (h3 : m.cell? b (o + i + 3) = some (.byte c3))
    (h4 : m.cell? b (o + i + 4) = some (.byte c4)) :
    evalCond E m literal_falseCond = .ok
      ((((((decide (i < n) && (c0 == UInt8.ofNat 102)) && decide (i + 5 ≤ n)) &&
        (c1 == UInt8.ofNat 97)) && (c2 == UInt8.ofNat 108)) &&
        (c3 == UInt8.ofNat 115)) && (c4 == UInt8.ofNat 101)) := by
  have eR := literal_eval_inRange E m i n hei hen hi hn
  have e0 := literal_eval_byte0_eq E m b o i 102 hp hei h0 hblk (by omega) hi (by decide)
  have e5 := literal_eval_within E m i n 5 hei hen hi hn (by omega) (by rfl)
  have e1 := literal_eval_byte_eq E m b o i 1 97 hp hei h1 hblk
    (by omega) (by omega) (by rfl) (by decide)
  have e2 := literal_eval_byte_eq E m b o i 2 108 hp hei h2 hblk
    (by omega) (by omega) (by rfl) (by decide)
  have e3 := literal_eval_byte_eq E m b o i 3 115 hp hei h3 hblk
    (by omega) (by omega) (by rfl) (by decide)
  have e4 := literal_eval_byte_eq E m b o i 4 101 hp hei h4 hblk
    (by omega) (by omega) (by rfl) (by decide)
  have j1 := literal_land_bool eR e0
  have j2 := literal_land_bool j1 e5
  have j3 := literal_land_bool j2 e1
  have j4 := literal_land_bool j3 e2
  have j5 := literal_land_bool j4 e3
  have j6 := literal_land_bool j5 e4
  simpa [literal_falseCond, literal_byteIs, literal_within, literal_inRange]
    using literal_evalCond_int j6

/-! ## `if`-conversion helpers -/

theorem literal_if_decide_false {P : Prop} [Decidable P] (h : decide P = false) :
    (if decide P then (1 : Int) else 0) = (if false = true then 1 else 0) := by
  rw [h]

theorem literal_if_decide_true {P : Prop} [Decidable P] (h : decide P = true) :
    (if decide P then (1 : Int) else 0) = (if true = true then 1 else 0) := by
  rw [h]

theorem literal_if_eq_false {x : Bool} (h : x = false) :
    (if x then (1 : Int) else 0) = (if false = true then 1 else 0) := by
  rw [h]

theorem literal_if_eq_true {x : Bool} (h : x = true) :
    (if x then (1 : Int) else 0) = (if true = true then 1 else 0) := by
  rw [h]

/-! ## Short-circuit evaluations -/

theorem literal_nullCond_false_norange (E : Env) (m : Mem) (i n : Nat)
    (hei : E "i" = some (.int (i : Int))) (hen : E "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hlt : ¬ i < n) :
    evalCond E m literal_nullCond = .ok false := by
  have hpR : decide (i < n) = false := by simpa using hlt
  have hR : evalExpr E m literal_inRange = .ok (.int (if false = true then 1 else 0)) := by
    rw [show literal_inRange = .cmp .lt (.var "i" .u64) (.var "n" .u64) from rfl,
      literal_eval_inRange E m i n hei hen hi hn]
    exact congrArg (fun z => Except.ok (Val.int z)) (literal_if_decide_false hpR)
  have hA1 := literal_land_false (b := literal_byteIs0 110) (p := false) hR rfl
  have hA2 := literal_land_false (b := literal_within 4) (p := false) hA1 rfl
  have hA3 := literal_land_false (b := literal_byteIs 1 117) (p := false) hA2 rfl
  have hA4 := literal_land_false (b := literal_byteIs 2 108) (p := false) hA3 rfl
  have hA5 := literal_land_false (b := literal_byteIs 3 108) (p := false) hA4 rfl
  simpa [literal_nullCond] using literal_evalCond_false (e := literal_nullCond) hA5

theorem literal_trueCond_false_norange (E : Env) (m : Mem) (i n : Nat)
    (hei : E "i" = some (.int (i : Int))) (hen : E "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hlt : ¬ i < n) :
    evalCond E m literal_trueCond = .ok false := by
  have hpR : decide (i < n) = false := by simpa using hlt
  have hR : evalExpr E m literal_inRange = .ok (.int (if false = true then 1 else 0)) := by
    rw [show literal_inRange = .cmp .lt (.var "i" .u64) (.var "n" .u64) from rfl,
      literal_eval_inRange E m i n hei hen hi hn]
    exact congrArg (fun z => Except.ok (Val.int z)) (literal_if_decide_false hpR)
  have hA1 := literal_land_false (b := literal_byteIs0 116) (p := false) hR rfl
  have hA2 := literal_land_false (b := literal_within 4) (p := false) hA1 rfl
  have hA3 := literal_land_false (b := literal_byteIs 1 114) (p := false) hA2 rfl
  have hA4 := literal_land_false (b := literal_byteIs 2 117) (p := false) hA3 rfl
  have hA5 := literal_land_false (b := literal_byteIs 3 101) (p := false) hA4 rfl
  simpa [literal_trueCond] using literal_evalCond_false (e := literal_trueCond) hA5

theorem literal_falseCond_false_norange (E : Env) (m : Mem) (i n : Nat)
    (hei : E "i" = some (.int (i : Int))) (hen : E "n" = some (.int (n : Int)))
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hlt : ¬ i < n) :
    evalCond E m literal_falseCond = .ok false := by
  have hpR : decide (i < n) = false := by simpa using hlt
  have hR : evalExpr E m literal_inRange = .ok (.int (if false = true then 1 else 0)) := by
    rw [show literal_inRange = .cmp .lt (.var "i" .u64) (.var "n" .u64) from rfl,
      literal_eval_inRange E m i n hei hen hi hn]
    exact congrArg (fun z => Except.ok (Val.int z)) (literal_if_decide_false hpR)
  have hA1 := literal_land_false (b := literal_byteIs0 102) (p := false) hR rfl
  have hA2 := literal_land_false (b := literal_within 5) (p := false) hA1 rfl
  have hA3 := literal_land_false (b := literal_byteIs 1 97) (p := false) hA2 rfl
  have hA4 := literal_land_false (b := literal_byteIs 2 108) (p := false) hA3 rfl
  have hA5 := literal_land_false (b := literal_byteIs 3 115) (p := false) hA4 rfl
  have hA6 := literal_land_false (b := literal_byteIs 4 101) (p := false) hA5 rfl
  simpa [literal_falseCond] using literal_evalCond_false (e := literal_falseCond) hA6

theorem literal_nullCond_false_head (E : Env) (m : Mem) (b o i n : Nat) {blk : Alloc}
    {c : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hen : E "n" = some (.int (n : Int)))
    (hblk : m.blocks b = some blk) (hbound : o + n ≤ blk.size)
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hi5 : i + 5 < 2 ^ 64)
    (hlt : i < n) (hne : c.toNat ≠ 110)
    (hcell : m.cell? b (o + i) = some (.byte c)) :
    evalCond E m literal_nullCond = .ok false := by
  have hpR : decide (i < n) = true := by simpa using hlt
  have hR : evalExpr E m literal_inRange = .ok (.int (if true = true then 1 else 0)) := by
    rw [show literal_inRange = .cmp .lt (.var "i" .u64) (.var "n" .u64) from rfl,
      literal_eval_inRange E m i n hei hen hi hn]
    exact congrArg (fun z => Except.ok (Val.int z)) (literal_if_decide_true hpR)
  have hb0 : (c == UInt8.ofNat 110) = false := by
    cases hh : (c == UInt8.ofNat 110) with
    | false => rfl
    | true => exact absurd ((literal_byte_beq_iff c 110 (by decide)).mp hh) hne
  have h0f : evalExpr E m (literal_byteIs0 110) = .ok (.int (if false = true then 1 else 0)) := by
    rw [literal_eval_byte0_eq E m b o i 110 hp hei hcell hblk (by omega) hi (by decide)]
    exact congrArg (fun z => Except.ok (Val.int z)) (literal_if_eq_false hb0)
  have hA1 := literal_land_bool (p := true) (q := false) hR h0f
  have hA2 := literal_land_false (b := literal_within 4) (p := false) hA1 rfl
  have hA3 := literal_land_false (b := literal_byteIs 1 117) (p := false) hA2 rfl
  have hA4 := literal_land_false (b := literal_byteIs 2 108) (p := false) hA3 rfl
  have hA5 := literal_land_false (b := literal_byteIs 3 108) (p := false) hA4 rfl
  simpa [literal_nullCond] using literal_evalCond_false (e := literal_nullCond) hA5

theorem literal_trueCond_false_head (E : Env) (m : Mem) (b o i n : Nat) {blk : Alloc}
    {c : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hen : E "n" = some (.int (n : Int)))
    (hblk : m.blocks b = some blk) (hbound : o + n ≤ blk.size)
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hi5 : i + 5 < 2 ^ 64)
    (hlt : i < n) (hne : c.toNat ≠ 116)
    (hcell : m.cell? b (o + i) = some (.byte c)) :
    evalCond E m literal_trueCond = .ok false := by
  have hpR : decide (i < n) = true := by simpa using hlt
  have hR : evalExpr E m literal_inRange = .ok (.int (if true = true then 1 else 0)) := by
    rw [show literal_inRange = .cmp .lt (.var "i" .u64) (.var "n" .u64) from rfl,
      literal_eval_inRange E m i n hei hen hi hn]
    exact congrArg (fun z => Except.ok (Val.int z)) (literal_if_decide_true hpR)
  have hb0 : (c == UInt8.ofNat 116) = false := by
    cases hh : (c == UInt8.ofNat 116) with
    | false => rfl
    | true => exact absurd ((literal_byte_beq_iff c 116 (by decide)).mp hh) hne
  have h0f : evalExpr E m (literal_byteIs0 116) = .ok (.int (if false = true then 1 else 0)) := by
    rw [literal_eval_byte0_eq E m b o i 116 hp hei hcell hblk (by omega) hi (by decide)]
    exact congrArg (fun z => Except.ok (Val.int z)) (literal_if_eq_false hb0)
  have hA1 := literal_land_bool (p := true) (q := false) hR h0f
  have hA2 := literal_land_false (b := literal_within 4) (p := false) hA1 rfl
  have hA3 := literal_land_false (b := literal_byteIs 1 114) (p := false) hA2 rfl
  have hA4 := literal_land_false (b := literal_byteIs 2 117) (p := false) hA3 rfl
  have hA5 := literal_land_false (b := literal_byteIs 3 101) (p := false) hA4 rfl
  simpa [literal_trueCond] using literal_evalCond_false (e := literal_trueCond) hA5

theorem literal_falseCond_false_head (E : Env) (m : Mem) (b o i n : Nat) {blk : Alloc}
    {c : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hen : E "n" = some (.int (n : Int)))
    (hblk : m.blocks b = some blk) (hbound : o + n ≤ blk.size)
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hi5 : i + 5 < 2 ^ 64)
    (hlt : i < n) (hne : c.toNat ≠ 102)
    (hcell : m.cell? b (o + i) = some (.byte c)) :
    evalCond E m literal_falseCond = .ok false := by
  have hpR : decide (i < n) = true := by simpa using hlt
  have hR : evalExpr E m literal_inRange = .ok (.int (if true = true then 1 else 0)) := by
    rw [show literal_inRange = .cmp .lt (.var "i" .u64) (.var "n" .u64) from rfl,
      literal_eval_inRange E m i n hei hen hi hn]
    exact congrArg (fun z => Except.ok (Val.int z)) (literal_if_decide_true hpR)
  have hb0 : (c == UInt8.ofNat 102) = false := by
    cases hh : (c == UInt8.ofNat 102) with
    | false => rfl
    | true => exact absurd ((literal_byte_beq_iff c 102 (by decide)).mp hh) hne
  have h0f : evalExpr E m (literal_byteIs0 102) = .ok (.int (if false = true then 1 else 0)) := by
    rw [literal_eval_byte0_eq E m b o i 102 hp hei hcell hblk (by omega) hi (by decide)]
    exact congrArg (fun z => Except.ok (Val.int z)) (literal_if_eq_false hb0)
  have hA1 := literal_land_bool (p := true) (q := false) hR h0f
  have hA2 := literal_land_false (b := literal_within 5) (p := false) hA1 rfl
  have hA3 := literal_land_false (b := literal_byteIs 1 97) (p := false) hA2 rfl
  have hA4 := literal_land_false (b := literal_byteIs 2 108) (p := false) hA3 rfl
  have hA5 := literal_land_false (b := literal_byteIs 3 115) (p := false) hA4 rfl
  have hA6 := literal_land_false (b := literal_byteIs 4 101) (p := false) hA5 rfl
  simpa [literal_falseCond] using literal_evalCond_false (e := literal_falseCond) hA6

/-! ## Bound-failure evaluations -/

theorem literal_nullCond_false_bound (E : Env) (m : Mem) (b o i n : Nat) {blk : Alloc}
    {c : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hen : E "n" = some (.int (n : Int)))
    (hblk : m.blocks b = some blk) (hbound : o + n ≤ blk.size)
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hi5 : i + 5 < 2 ^ 64)
    (hlt : i < n) (hb : ¬ i + 4 ≤ n) (hc0 : c.toNat = 110)
    (hcell : m.cell? b (o + i) = some (.byte c)) :
    evalCond E m literal_nullCond = .ok false := by
  have hpR : decide (i < n) = true := by simpa using hlt
  have hR : evalExpr E m literal_inRange = .ok (.int (if true = true then 1 else 0)) := by
    rw [show literal_inRange = .cmp .lt (.var "i" .u64) (.var "n" .u64) from rfl,
      literal_eval_inRange E m i n hei hen hi hn]
    exact congrArg (fun z => Except.ok (Val.int z)) (literal_if_decide_true hpR)
  have hb0 : (c == UInt8.ofNat 110) = true :=
    (literal_byte_beq_iff c 110 (by decide)).mpr hc0
  have h0t : evalExpr E m (literal_byteIs0 110) = .ok (.int (if true = true then 1 else 0)) := by
    rw [literal_eval_byte0_eq E m b o i 110 hp hei hcell hblk (by omega) hi (by decide)]
    exact congrArg (fun z => Except.ok (Val.int z)) (literal_if_eq_true hb0)
  have hA1 := literal_land_bool (p := true) (q := true) hR h0t
  have hp4 : decide (i + 4 ≤ n) = false := by simpa using hb
  have h4f : evalExpr E m (literal_within 4) = .ok (.int (if false = true then 1 else 0)) := by
    rw [show literal_within 4 =
        .cmp .le (.arith .add (.var "i" .u64) (.num 4 .int) .u64) (.var "n" .u64) from rfl,
      literal_eval_within E m i n 4 hei hen hi hn (by omega) (by rfl)]
    exact congrArg (fun z => Except.ok (Val.int z)) (literal_if_decide_false hp4)
  have hA2 := literal_land_bool (p := true) (q := false) hA1 h4f
  have hA3 := literal_land_false (b := literal_byteIs 1 117) (p := false) hA2 rfl
  have hA4 := literal_land_false (b := literal_byteIs 2 108) (p := false) hA3 rfl
  have hA5 := literal_land_false (b := literal_byteIs 3 108) (p := false) hA4 rfl
  simpa [literal_nullCond] using literal_evalCond_false (e := literal_nullCond) hA5

theorem literal_trueCond_false_bound (E : Env) (m : Mem) (b o i n : Nat) {blk : Alloc}
    {c : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hen : E "n" = some (.int (n : Int)))
    (hblk : m.blocks b = some blk) (hbound : o + n ≤ blk.size)
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hi5 : i + 5 < 2 ^ 64)
    (hlt : i < n) (hb : ¬ i + 4 ≤ n) (hc0 : c.toNat = 116)
    (hcell : m.cell? b (o + i) = some (.byte c)) :
    evalCond E m literal_trueCond = .ok false := by
  have hpR : decide (i < n) = true := by simpa using hlt
  have hR : evalExpr E m literal_inRange = .ok (.int (if true = true then 1 else 0)) := by
    rw [show literal_inRange = .cmp .lt (.var "i" .u64) (.var "n" .u64) from rfl,
      literal_eval_inRange E m i n hei hen hi hn]
    exact congrArg (fun z => Except.ok (Val.int z)) (literal_if_decide_true hpR)
  have hb0 : (c == UInt8.ofNat 116) = true :=
    (literal_byte_beq_iff c 116 (by decide)).mpr hc0
  have h0t : evalExpr E m (literal_byteIs0 116) = .ok (.int (if true = true then 1 else 0)) := by
    rw [literal_eval_byte0_eq E m b o i 116 hp hei hcell hblk (by omega) hi (by decide)]
    exact congrArg (fun z => Except.ok (Val.int z)) (literal_if_eq_true hb0)
  have hA1 := literal_land_bool (p := true) (q := true) hR h0t
  have hp4 : decide (i + 4 ≤ n) = false := by simpa using hb
  have h4f : evalExpr E m (literal_within 4) = .ok (.int (if false = true then 1 else 0)) := by
    rw [show literal_within 4 =
        .cmp .le (.arith .add (.var "i" .u64) (.num 4 .int) .u64) (.var "n" .u64) from rfl,
      literal_eval_within E m i n 4 hei hen hi hn (by omega) (by rfl)]
    exact congrArg (fun z => Except.ok (Val.int z)) (literal_if_decide_false hp4)
  have hA2 := literal_land_bool (p := true) (q := false) hA1 h4f
  have hA3 := literal_land_false (b := literal_byteIs 1 114) (p := false) hA2 rfl
  have hA4 := literal_land_false (b := literal_byteIs 2 117) (p := false) hA3 rfl
  have hA5 := literal_land_false (b := literal_byteIs 3 101) (p := false) hA4 rfl
  simpa [literal_trueCond] using literal_evalCond_false (e := literal_trueCond) hA5

theorem literal_falseCond_false_bound (E : Env) (m : Mem) (b o i n : Nat) {blk : Alloc}
    {c : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hen : E "n" = some (.int (n : Int)))
    (hblk : m.blocks b = some blk) (hbound : o + n ≤ blk.size)
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hi5 : i + 5 < 2 ^ 64)
    (hlt : i < n) (hb : ¬ i + 5 ≤ n) (hc0 : c.toNat = 102)
    (hcell : m.cell? b (o + i) = some (.byte c)) :
    evalCond E m literal_falseCond = .ok false := by
  have hpR : decide (i < n) = true := by simpa using hlt
  have hR : evalExpr E m literal_inRange = .ok (.int (if true = true then 1 else 0)) := by
    rw [show literal_inRange = .cmp .lt (.var "i" .u64) (.var "n" .u64) from rfl,
      literal_eval_inRange E m i n hei hen hi hn]
    exact congrArg (fun z => Except.ok (Val.int z)) (literal_if_decide_true hpR)
  have hb0 : (c == UInt8.ofNat 102) = true :=
    (literal_byte_beq_iff c 102 (by decide)).mpr hc0
  have h0t : evalExpr E m (literal_byteIs0 102) = .ok (.int (if true = true then 1 else 0)) := by
    rw [literal_eval_byte0_eq E m b o i 102 hp hei hcell hblk (by omega) hi (by decide)]
    exact congrArg (fun z => Except.ok (Val.int z)) (literal_if_eq_true hb0)
  have hA1 := literal_land_bool (p := true) (q := true) hR h0t
  have hp5 : decide (i + 5 ≤ n) = false := by simpa using hb
  have h5f : evalExpr E m (literal_within 5) = .ok (.int (if false = true then 1 else 0)) := by
    rw [show literal_within 5 =
        .cmp .le (.arith .add (.var "i" .u64) (.num 5 .int) .u64) (.var "n" .u64) from rfl,
      literal_eval_within E m i n 5 hei hen hi hn (by omega) (by rfl)]
    exact congrArg (fun z => Except.ok (Val.int z)) (literal_if_decide_false hp5)
  have hA2 := literal_land_bool (p := true) (q := false) hA1 h5f
  have hA3 := literal_land_false (b := literal_byteIs 1 97) (p := false) hA2 rfl
  have hA4 := literal_land_false (b := literal_byteIs 2 108) (p := false) hA3 rfl
  have hA5 := literal_land_false (b := literal_byteIs 3 115) (p := false) hA4 rfl
  have hA6 := literal_land_false (b := literal_byteIs 4 101) (p := false) hA5 rfl
  simpa [literal_falseCond] using literal_evalCond_false (e := literal_falseCond) hA6


/-! ## `literalReads` evaluation -/

theorem literal_option_some_beq (a b : MemVal) :
    (some a == some b) = (a == b) := rfl

theorem literal_memval_byte_beq (a b : UInt8) :
    (MemVal.byte a == MemVal.byte b) = (a == b) := rfl

theorem literal_reads_false_of_head_ne {m : Mem} {b : Block} {o : Nat} {c c' : UInt8}
    {cs : List UInt8} (hcell : m.cell? b o = some (.byte c')) (hne : c' ≠ c) :
    literalReads m b o (c :: cs) = false := by
  simp only [literalReads, hcell, literal_option_some_beq, literal_memval_byte_beq]
  have hb : (c' == c) = false := by simp [beq_iff_eq, hne]
  simp [hb]

theorem literal_reads_null_eq {m : Mem} {b : Block} {o : Nat} {c0 c1 c2 c3 : UInt8}
    (h0 : m.cell? b o = some (.byte c0))
    (h1 : m.cell? b (o + 1) = some (.byte c1))
    (h2 : m.cell? b (o + 2) = some (.byte c2))
    (h3 : m.cell? b (o + 3) = some (.byte c3)) :
    literalReads m b o literalBytesNull =
      ((c0 == UInt8.ofNat 110) && ((c1 == UInt8.ofNat 117) &&
        ((c2 == UInt8.ofNat 108) && (c3 == UInt8.ofNat 108)))) := by
  simp only [literalBytesNull, literalReads]
  rw [show o + 1 = o + 1 from rfl, show o + 1 + 1 = o + 2 by omega,
    show o + 1 + 1 + 1 = o + 3 by omega]
  rw [h0, h1, h2, h3]
  simp only [literal_option_some_beq, literal_memval_byte_beq, Bool.and_true,
    show (110 : UInt8) = UInt8.ofNat 110 from rfl,
    show (117 : UInt8) = UInt8.ofNat 117 from rfl,
    show (108 : UInt8) = UInt8.ofNat 108 from rfl]

theorem literal_reads_true_eq {m : Mem} {b : Block} {o : Nat} {c0 c1 c2 c3 : UInt8}
    (h0 : m.cell? b o = some (.byte c0))
    (h1 : m.cell? b (o + 1) = some (.byte c1))
    (h2 : m.cell? b (o + 2) = some (.byte c2))
    (h3 : m.cell? b (o + 3) = some (.byte c3)) :
    literalReads m b o literalBytesTrue =
      ((c0 == UInt8.ofNat 116) && ((c1 == UInt8.ofNat 114) &&
        ((c2 == UInt8.ofNat 117) && (c3 == UInt8.ofNat 101)))) := by
  simp only [literalBytesTrue, literalReads]
  rw [show o + 1 = o + 1 from rfl, show o + 1 + 1 = o + 2 by omega,
    show o + 1 + 1 + 1 = o + 3 by omega]
  rw [h0, h1, h2, h3]
  simp only [literal_option_some_beq, literal_memval_byte_beq, Bool.and_true,
    show (116 : UInt8) = UInt8.ofNat 116 from rfl,
    show (114 : UInt8) = UInt8.ofNat 114 from rfl,
    show (117 : UInt8) = UInt8.ofNat 117 from rfl,
    show (101 : UInt8) = UInt8.ofNat 101 from rfl]

theorem literal_reads_false_eq {m : Mem} {b : Block} {o : Nat} {c0 c1 c2 c3 c4 : UInt8}
    (h0 : m.cell? b o = some (.byte c0))
    (h1 : m.cell? b (o + 1) = some (.byte c1))
    (h2 : m.cell? b (o + 2) = some (.byte c2))
    (h3 : m.cell? b (o + 3) = some (.byte c3))
    (h4 : m.cell? b (o + 4) = some (.byte c4)) :
    literalReads m b o literalBytesFalse =
      ((c0 == UInt8.ofNat 102) && ((c1 == UInt8.ofNat 97) &&
        ((c2 == UInt8.ofNat 108) && ((c3 == UInt8.ofNat 115) &&
          (c4 == UInt8.ofNat 101))))) := by
  simp only [literalBytesFalse, literalReads]
  rw [show o + 1 = o + 1 from rfl, show o + 1 + 1 = o + 2 by omega,
    show o + 1 + 1 + 1 = o + 3 by omega, show o + 1 + 1 + 1 + 1 = o + 4 by omega]
  rw [h0, h1, h2, h3, h4]
  simp only [literal_option_some_beq, literal_memval_byte_beq, Bool.and_true,
    show (102 : UInt8) = UInt8.ofNat 102 from rfl,
    show (97 : UInt8) = UInt8.ofNat 97 from rfl,
    show (108 : UInt8) = UInt8.ofNat 108 from rfl,
    show (115 : UInt8) = UInt8.ofNat 115 from rfl,
    show (101 : UInt8) = UInt8.ofNat 101 from rfl]

/-! ## Condition equals `literalReads` -/

theorem literal_nullCond_eq_reads (E : Env) (m : Mem) (b o i n : Nat) {blk : Alloc}
    {c0 c1 c2 c3 : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hen : E "n" = some (.int (n : Int)))
    (hblk : m.blocks b = some blk) (hbound : o + n ≤ blk.size)
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hi5 : i + 5 < 2 ^ 64)
    (hlt : i < n) (h4 : i + 4 ≤ n)
    (h0 : m.cell? b (o + i) = some (.byte c0))
    (h1 : m.cell? b (o + i + 1) = some (.byte c1))
    (h2 : m.cell? b (o + i + 2) = some (.byte c2))
    (h3 : m.cell? b (o + i + 3) = some (.byte c3)) :
    evalCond E m literal_nullCond = .ok (literalReads m b (o + i) literalBytesNull) := by
  rw [literal_nullCond_eval E m b o i n hp hei hen hblk hbound hi hn hi5 h4 h0 h1 h2 h3]
  rw [literal_reads_null_eq (o := o + i) h0 h1 h2 h3]
  apply congrArg Except.ok
  have hd1 : decide (i < n) = true := by simpa using hlt
  have hd2 : decide (i + 4 ≤ n) = true := by simpa using h4
  rw [hd1, hd2]
  cases (c0 == UInt8.ofNat 110) <;> cases (c1 == UInt8.ofNat 117) <;>
    cases (c2 == UInt8.ofNat 108) <;> cases (c3 == UInt8.ofNat 108) <;> rfl

theorem literal_trueCond_eq_reads (E : Env) (m : Mem) (b o i n : Nat) {blk : Alloc}
    {c0 c1 c2 c3 : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hen : E "n" = some (.int (n : Int)))
    (hblk : m.blocks b = some blk) (hbound : o + n ≤ blk.size)
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hi5 : i + 5 < 2 ^ 64)
    (hlt : i < n) (h4 : i + 4 ≤ n)
    (h0 : m.cell? b (o + i) = some (.byte c0))
    (h1 : m.cell? b (o + i + 1) = some (.byte c1))
    (h2 : m.cell? b (o + i + 2) = some (.byte c2))
    (h3 : m.cell? b (o + i + 3) = some (.byte c3)) :
    evalCond E m literal_trueCond = .ok (literalReads m b (o + i) literalBytesTrue) := by
  rw [literal_trueCond_eval E m b o i n hp hei hen hblk hbound hi hn hi5 h4 h0 h1 h2 h3]
  rw [literal_reads_true_eq (o := o + i) h0 h1 h2 h3]
  apply congrArg Except.ok
  have hd1 : decide (i < n) = true := by simpa using hlt
  have hd2 : decide (i + 4 ≤ n) = true := by simpa using h4
  rw [hd1, hd2]
  cases (c0 == UInt8.ofNat 116) <;> cases (c1 == UInt8.ofNat 114) <;>
    cases (c2 == UInt8.ofNat 117) <;> cases (c3 == UInt8.ofNat 101) <;> rfl

theorem literal_falseCond_eq_reads (E : Env) (m : Mem) (b o i n : Nat) {blk : Alloc}
    {c0 c1 c2 c3 c4 : UInt8}
    (hp : E "p" = some (.ptr b o)) (hei : E "i" = some (.int (i : Int)))
    (hen : E "n" = some (.int (n : Int)))
    (hblk : m.blocks b = some blk) (hbound : o + n ≤ blk.size)
    (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) (hi5 : i + 5 < 2 ^ 64)
    (hlt : i < n) (h5 : i + 5 ≤ n)
    (h0 : m.cell? b (o + i) = some (.byte c0))
    (h1 : m.cell? b (o + i + 1) = some (.byte c1))
    (h2 : m.cell? b (o + i + 2) = some (.byte c2))
    (h3 : m.cell? b (o + i + 3) = some (.byte c3))
    (h4 : m.cell? b (o + i + 4) = some (.byte c4)) :
    evalCond E m literal_falseCond = .ok (literalReads m b (o + i) literalBytesFalse) := by
  rw [literal_falseCond_eval E m b o i n hp hei hen hblk hbound hi hn hi5 h5 h0 h1 h2 h3 h4]
  rw [literal_reads_false_eq (o := o + i) h0 h1 h2 h3 h4]
  apply congrArg Except.ok
  have hd1 : decide (i < n) = true := by simpa using hlt
  have hd2 : decide (i + 5 ≤ n) = true := by simpa using h5
  rw [hd1, hd2]
  cases (c0 == UInt8.ofNat 102) <;> cases (c1 == UInt8.ofNat 97) <;>
    cases (c2 == UInt8.ofNat 108) <;> cases (c3 == UInt8.ofNat 115) <;>
    cases (c4 == UInt8.ofNat 101) <;> rfl

/-! ## `literalResult` at the guarded heads -/

theorem literal_result_null_head {m : Mem} {b : Block} {o i n : Nat} {c : UInt8}
    (hhead : m.cell? b (o + i) = some (.byte c))
    (h4 : i + 4 ≤ n) (hc0 : c.toNat = 110) :
    literalResult m b o i n =
      (if literalReads m b (o + i) literalBytesNull then i + 4 else 0) := by
  have hTrue : literalReads m b (o + i) literalBytesTrue = false := by
    apply literal_reads_false_of_head_ne hhead
    intro h; rw [h] at hc0; simp at hc0
  have hFalse : literalReads m b (o + i) literalBytesFalse = false := by
    apply literal_reads_false_of_head_ne hhead
    intro h; rw [h] at hc0; simp at hc0
  simp [literalResult, h4, hTrue, hFalse]

theorem literal_result_true_head {m : Mem} {b : Block} {o i n : Nat} {c : UInt8}
    (hhead : m.cell? b (o + i) = some (.byte c))
    (h4 : i + 4 ≤ n) (hc0 : c.toNat = 116) :
    literalResult m b o i n =
      (if literalReads m b (o + i) literalBytesTrue then i + 4 else 0) := by
  have hNull : literalReads m b (o + i) literalBytesNull = false := by
    apply literal_reads_false_of_head_ne hhead
    intro h; rw [h] at hc0; simp at hc0
  have hFalse : literalReads m b (o + i) literalBytesFalse = false := by
    apply literal_reads_false_of_head_ne hhead
    intro h; rw [h] at hc0; simp at hc0
  simp [literalResult, h4, hNull, hFalse]

theorem literal_result_false_head {m : Mem} {b : Block} {o i n : Nat} {c : UInt8}
    (hhead : m.cell? b (o + i) = some (.byte c))
    (h5 : i + 5 ≤ n) (hc0 : c.toNat = 102) :
    literalResult m b o i n =
      (if literalReads m b (o + i) literalBytesFalse then i + 5 else 0) := by
  have hNull : literalReads m b (o + i) literalBytesNull = false := by
    apply literal_reads_false_of_head_ne hhead
    intro h; rw [h] at hc0; simp at hc0
  have hTrue : literalReads m b (o + i) literalBytesTrue = false := by
    apply literal_reads_false_of_head_ne hhead
    intro h; rw [h] at hc0; simp at hc0
  simp [literalResult, h5, hNull, hTrue]

theorem literal_result_other_head {m : Mem} {b : Block} {o i n : Nat} {c : UInt8}
    (hhead : m.cell? b (o + i) = some (.byte c))
    (hNullHead : c.toNat ≠ 110) (hTrueHead : c.toNat ≠ 116)
    (hFalseHead : c.toNat ≠ 102) :
    literalResult m b o i n = 0 := by
  have hNull : literalReads m b (o + i) literalBytesNull = false := by
    apply literal_reads_false_of_head_ne hhead
    intro h; exact hNullHead (by rw [h]; rfl)
  have hTrue : literalReads m b (o + i) literalBytesTrue = false := by
    apply literal_reads_false_of_head_ne hhead
    intro h; exact hTrueHead (by rw [h]; rfl)
  have hFalse : literalReads m b (o + i) literalBytesFalse = false := by
    apply literal_reads_false_of_head_ne hhead
    intro h; exact hFalseHead (by rw [h]; rfl)
  simp [literalResult, hNull, hTrue, hFalse]

/-! ## Environment projections across the `r` update -/

theorem literal_update_r_p (E : Env) (v : Val) : (E.update "r" v) "p" = E "p" := by
  simp [Env.update]
theorem literal_update_r_i (E : Env) (v : Val) : (E.update "r" v) "i" = E "i" := by
  simp [Env.update]
theorem literal_update_r_n (E : Env) (v : Val) : (E.update "r" v) "n" = E "n" := by
  simp [Env.update]
theorem literal_update_r_self (E : Env) (v : Val) : (E.update "r" v) "r" = some v := by
  simp [Env.update]

/-! ## The emitted body -/

def literal_retStmt : SStmt := .ret (some (.var "r" .u64))

def literal_nullAssign : SStmt :=
  .assign (.var "r" .u64) (.arith .add (.var "i" .u64) (.num 4 .int) .u64)

def literal_trueAssign : SStmt :=
  .assign (.var "r" .u64) (.arith .add (.var "i" .u64) (.num 4 .int) .u64)

def literal_falseAssign : SStmt :=
  .assign (.var "r" .u64) (.arith .add (.var "i" .u64) (.num 5 .int) .u64)

def literal_elseChain : SStmt :=
  .ite literal_trueCond literal_trueAssign
    (.ite literal_falseCond literal_falseAssign .skip)

def literal_mainIte : SStmt :=
  .ite literal_nullCond literal_nullAssign literal_elseChain

def literal_rest : SStmt := .seq literal_mainIte literal_retStmt

def literal_body : SStmt := .seq (.decl "r" .u64 (.num 0 .int)) literal_rest

theorem literal_body_eq : bodyOf shippedProgram "literal" = literal_body := by decide

theorem literal_inBounds {m : Mem} {b : Block} {o n : Nat}
    (h : m.inBounds b o n = true) :
    ∃ blk : Alloc, m.blocks b = some blk ∧ o + n ≤ blk.size := by
  unfold Mem.inBounds at h
  split at h
  · simp at h
  · rename_i blk hb
    exact ⟨blk, hb, of_decide_eq_true h⟩

/-! ## The rest of the body after the `r = 0` declaration -/

theorem literal_rest_run (E : Env) (m : Mem) (k : SCont) (i : Nat)
    (hei : E "i" = some (.int (i : Int))) (hi5 : i + 5 < 2 ^ 64)
    (c0 c1 c2 : Bool)
    (h0 : evalCond E m literal_nullCond = .ok c0)
    (h1 : evalCond E m literal_trueCond = .ok c1)
    (h2 : evalCond E m literal_falseCond = .ok c2)
    (hr : E "r" = some (.int 0)) :
    ∃ (n : Nat) (env' : Env),
      SRunN ⟨E, m, shippedProgram, .u64, literal_rest, k⟩ n
        (.step ⟨env', m, shippedProgram, .u64, literal_retStmt, k⟩) ∧
      env' = Env.update E "r"
        (if c0 then .int ((i + 4 : Nat) : Int)
         else if c1 then .int ((i + 4 : Nat) : Int)
         else if c2 then .int ((i + 5 : Nat) : Int) else .int 0) := by
  by_cases hc0 : c0 = true
  · have h0t : evalCond E m literal_nullCond = .ok true := by simpa [hc0] using h0
    have hi4 : i + 4 < 2 ^ 64 := by omega
    refine ⟨3, Env.update E "r" (.int ((i + 4 : Nat) : Int)), ?_, ?_⟩
    · apply SRunN.step
      · exact SStep.seqStep
      apply SRunN.step
      · exact SStep.iteTrue h0t
      apply SRunN.step
      · exact SStep.assignLocal
          (literal_eval_add E m i 4 hei hi4 rfl)
          (literal_cast_u64_self (i + 4) hi4) SResume.seq
      exact SRunN.zero _
    · simp [hc0]
  · have hc0f : c0 = false := by cases c0 <;> simp_all
    have h0f : evalCond E m literal_nullCond = .ok false := by simpa [hc0f] using h0
    by_cases hc1 : c1 = true
    · have h1t : evalCond E m literal_trueCond = .ok true := by simpa [hc1] using h1
      have hi4 : i + 4 < 2 ^ 64 := by omega
      refine ⟨4, Env.update E "r" (.int ((i + 4 : Nat) : Int)), ?_, ?_⟩
      · apply SRunN.step
        · exact SStep.seqStep
        apply SRunN.step
        · exact SStep.iteFalse h0f
        apply SRunN.step
        · exact SStep.iteTrue h1t
        apply SRunN.step
        · exact SStep.assignLocal
            (literal_eval_add E m i 4 hei hi4 rfl)
            (literal_cast_u64_self (i + 4) hi4) SResume.seq
        exact SRunN.zero _
      · simp [hc0f, hc1]
    · have hc1f : c1 = false := by cases c1 <;> simp_all
      have h1f : evalCond E m literal_trueCond = .ok false := by simpa [hc1f] using h1
      by_cases hc2 : c2 = true
      · have h2t : evalCond E m literal_falseCond = .ok true := by simpa [hc2] using h2
        have hi5' : i + 5 < 2 ^ 64 := hi5
        refine ⟨5, Env.update E "r" (.int ((i + 5 : Nat) : Int)), ?_, ?_⟩
        · apply SRunN.step
          · exact SStep.seqStep
          apply SRunN.step
          · exact SStep.iteFalse h0f
          apply SRunN.step
          · exact SStep.iteFalse h1f
          apply SRunN.step
          · exact SStep.iteTrue h2t
          apply SRunN.step
          · exact SStep.assignLocal
              (literal_eval_add E m i 5 hei hi5' rfl)
              (literal_cast_u64_self (i + 5) hi5') SResume.seq
          exact SRunN.zero _
        · simp [hc0f, hc1f, hc2]
      · have hc2f : c2 = false := by cases c2 <;> simp_all
        have h2f : evalCond E m literal_falseCond = .ok false := by simpa [hc2f] using h2
        refine ⟨5, E, ?_, ?_⟩
        · apply SRunN.step
          · exact SStep.seqStep
          apply SRunN.step
          · exact SStep.iteFalse h0f
          apply SRunN.step
          · exact SStep.iteFalse h1f
          apply SRunN.step
          · exact SStep.iteFalse h2f
          apply SRunN.step
          · exact SStep.skipStep SResume.seq
          exact SRunN.zero _
        · have hEE : E = Env.update E "r" (.int 0) := by
            funext x
            by_cases hx : x = "r"
            · subst hx; simp [Env.update]; exact hr
            · simp [Env.update, hx]
          simpa [hc0f, hc1f, hc2f] using hEE

/-! ## The universal `literal` run -/

theorem literal_run_universal :
    ∀ (args : List Val) (m : Mem) (k : SCont), literalPre args m →
      ∃ (f : SFunc) (v : Val) (m' : Mem),
        shippedProgram.lookup "literal" = some f ∧
          literalPost args m v m' ∧ BodyRun shippedProgram f args m k v m' := by
  intro args m k hpre
  obtain ⟨b, o, i, n, hargs, hin, hn64, hi5, hinB, hbytes⟩ := hpre
  subst hargs
  obtain ⟨blk, hblk, hbound⟩ := literal_inBounds hinB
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
  have hbody : fn.body = bodyOf shippedProgram "literal" := by simp [bodyOf, hfn]
  have hbodyEq : fn.body = literal_body := by rw [hbody, literal_body_eq]
  have hi64 : i < 2 ^ 64 := by omega
  let E : Env := bindParams dataParams [.ptr b o, .int (i : Int), .int (n : Int)]
  have hp : E "p" = some (.ptr b o) := by dsimp only [E]; simp [bindParams, dataParams]
  have hei : E "i" = some (.int (i : Int)) := by dsimp only [E]; simp [bindParams, dataParams]
  have hen : E "n" = some (.int (n : Int)) := by dsimp only [E]; simp [bindParams, dataParams]
  let E0 : Env := Env.update E "r" (.int 0)
  have hp0 : E0 "p" = some (.ptr b o) := by
    dsimp only [E0]; rw [literal_update_r_p]; exact hp
  have hei0 : E0 "i" = some (.int (i : Int)) := by
    dsimp only [E0]; rw [literal_update_r_i]; exact hei
  have hen0 : E0 "n" = some (.int (n : Int)) := by
    dsimp only [E0]; rw [literal_update_r_n]; exact hen
  have hr0 : E0 "r" = some (.int 0) := by
    dsimp only [E0]; rw [literal_update_r_self]
  have hstart : SRunN ⟨E, m, shippedProgram, .u64, literal_body, k⟩ 2
      (.step ⟨E0, m, shippedProgram, .u64, literal_rest, k⟩) := by
    apply SRunN.step
    · exact SStep.seqStep
    apply SRunN.step
    · exact SStep.declOk (v := .int 0) (v' := .int 0) rfl rfl SResume.seq
    exact SRunN.zero _
  have hx : literalResult m b o i n < 2 ^ 64 := by
    unfold literalResult
    split
    · omega
    split
    · omega
    split
    · omega
    · omega
  refine ⟨fn, .int (literalResult m b o i n), m, hfn, ?_, ?_⟩
  · exact ⟨b, o, i, n, rfl, hin, hn64, rfl, rfl⟩
  · by_cases hlt : i < n
    · obtain ⟨c0, hcell0⟩ := hbytes i hlt
      by_cases h110 : c0.toNat = 110
      · by_cases h4 : i + 4 ≤ n
        · -- null head, in range
          obtain ⟨c1, hc1⟩ := hbytes (i + 1) (by omega)
          obtain ⟨c2, hc2⟩ := hbytes (i + 2) (by omega)
          obtain ⟨c3, hc3⟩ := hbytes (i + 3) (by omega)
          have hcell1 : m.cell? b (o + i + 1) = some (.byte c1) := by
            rw [show o + i + 1 = o + (i + 1) by rw [Nat.add_assoc]]; exact hc1
          have hcell2 : m.cell? b (o + i + 2) = some (.byte c2) := by
            rw [show o + i + 2 = o + (i + 2) by rw [Nat.add_assoc]]; exact hc2
          have hcell3 : m.cell? b (o + i + 3) = some (.byte c3) := by
            rw [show o + i + 3 = o + (i + 3) by rw [Nat.add_assoc]]; exact hc3
          have hN := literal_nullCond_eq_reads E0 m b o i n hp0 hei0 hen0 hblk hbound
            hi64 hn64 hi5 hlt h4 hcell0 hcell1 hcell2 hcell3
          have hT := literal_trueCond_false_head E0 m b o i n hp0 hei0 hen0 hblk
            hbound hi64 hn64 hi5 hlt
            (by intro h; rw [h] at h110; exact absurd h110 (by decide)) hcell0
          have hF := literal_falseCond_false_head E0 m b o i n hp0 hei0 hen0 hblk
            hbound hi64 hn64 hi5 hlt
            (by intro h; rw [h] at h110; exact absurd h110 (by decide)) hcell0
          by_cases hr : literalReads m b (o + i) literalBytesNull = true
          · have h0 : evalCond E0 m literal_nullCond = .ok true := by simpa [hr] using hN
            have hres : literalResult m b o i n = i + 4 := by
              rw [literal_result_null_head hcell0 h4 h110]; simp [hr]
            obtain ⟨nrest, env', hrest, henv⟩ :=
              literal_rest_run E0 m k i hei0 hi5 true false false h0 hT hF hr0
            have henv' : env' = Env.update E0 "r" (.int ((i + 4 : Nat) : Int)) := by
              simpa using henv
            have hrun0 : SRunN ⟨bindParams fn.params [.ptr b o, .int (i : Int), .int (n : Int)], m, shippedProgram, fn.ret, fn.body, k⟩ (2 + nrest)
                (.step ⟨env', m, shippedProgram, fn.ret, .ret (some (.var "r" .u64)), k⟩) := by
              rw [hparams, hret, hbodyEq]
              change SRunN ⟨E, m, shippedProgram, .u64, literal_body, k⟩ (2 + nrest)
                (.step ⟨env', m, shippedProgram, .u64, .ret (some (.var "r" .u64)), k⟩)
              simpa [literal_retStmt] using sRunN_append hstart hrest
            exact BodyRun_of_ret_u64 (m' := m) (n := 2 + nrest) (env' := env') hret rfl hrun0
              (by simp [frag_evalExpr_var, henv', literal_update_r_self, hres]) hx
          · have hrf : literalReads m b (o + i) literalBytesNull = false := by
              cases hv : literalReads m b (o + i) literalBytesNull <;> simp_all
            have h0 : evalCond E0 m literal_nullCond = .ok false := by simpa [hrf] using hN
            have hres : literalResult m b o i n = 0 := by
              rw [literal_result_null_head hcell0 h4 h110]; simp [hrf]
            obtain ⟨nrest, env', hrest, henv⟩ :=
              literal_rest_run E0 m k i hei0 hi5 false false false h0 hT hF hr0
            have henv' : env' = Env.update E0 "r" (.int 0) := by simpa using henv
            have hrun0 : SRunN ⟨bindParams fn.params [.ptr b o, .int (i : Int), .int (n : Int)], m, shippedProgram, fn.ret, fn.body, k⟩ (2 + nrest)
                (.step ⟨env', m, shippedProgram, fn.ret, .ret (some (.var "r" .u64)), k⟩) := by
              rw [hparams, hret, hbodyEq]
              change SRunN ⟨E, m, shippedProgram, .u64, literal_body, k⟩ (2 + nrest)
                (.step ⟨env', m, shippedProgram, .u64, .ret (some (.var "r" .u64)), k⟩)
              simpa [literal_retStmt] using sRunN_append hstart hrest
            exact BodyRun_of_ret_u64 (m' := m) (n := 2 + nrest) (env' := env') hret rfl hrun0
              (by simp [frag_evalExpr_var, henv', literal_update_r_self, hres]) hx
        · -- null head, out of range
          have hT := literal_trueCond_false_head E0 m b o i n hp0 hei0 hen0 hblk
            hbound hi64 hn64 hi5 hlt
            (by intro h; rw [h] at h110; exact absurd h110 (by decide)) hcell0
          have hF := literal_falseCond_false_head E0 m b o i n hp0 hei0 hen0 hblk
            hbound hi64 hn64 hi5 hlt
            (by intro h; rw [h] at h110; exact absurd h110 (by decide)) hcell0
          have h0 := literal_nullCond_false_bound E0 m b o i n hp0 hei0 hen0 hblk
            hbound hi64 hn64 hi5 hlt h4 h110 hcell0
          have hres : literalResult m b o i n = 0 := by
            have hab5 : ¬ i + 5 ≤ n := by omega
            simp [literalResult, h4, hab5]
          obtain ⟨nrest, env', hrest, henv⟩ :=
            literal_rest_run E0 m k i hei0 hi5 false false false h0 hT hF hr0
          have henv' : env' = Env.update E0 "r" (.int 0) := by simpa using henv
          have hrun0 : SRunN ⟨bindParams fn.params [.ptr b o, .int (i : Int), .int (n : Int)], m, shippedProgram, fn.ret, fn.body, k⟩ (2 + nrest)
              (.step ⟨env', m, shippedProgram, fn.ret, .ret (some (.var "r" .u64)), k⟩) := by
            rw [hparams, hret, hbodyEq]
            change SRunN ⟨E, m, shippedProgram, .u64, literal_body, k⟩ (2 + nrest)
              (.step ⟨env', m, shippedProgram, .u64, .ret (some (.var "r" .u64)), k⟩)
            simpa [literal_retStmt] using sRunN_append hstart hrest
          exact BodyRun_of_ret_u64 (m' := m) (n := 2 + nrest) (env' := env') hret rfl hrun0
            (by simp [frag_evalExpr_var, henv', literal_update_r_self, hres]) hx
      · by_cases h116 : c0.toNat = 116
        · by_cases h4 : i + 4 ≤ n
          · -- true head, in range
            obtain ⟨c1, hc1⟩ := hbytes (i + 1) (by omega)
            obtain ⟨c2, hc2⟩ := hbytes (i + 2) (by omega)
            obtain ⟨c3, hc3⟩ := hbytes (i + 3) (by omega)
            have hcell1 : m.cell? b (o + i + 1) = some (.byte c1) := by
              rw [show o + i + 1 = o + (i + 1) by rw [Nat.add_assoc]]; exact hc1
            have hcell2 : m.cell? b (o + i + 2) = some (.byte c2) := by
              rw [show o + i + 2 = o + (i + 2) by rw [Nat.add_assoc]]; exact hc2
            have hcell3 : m.cell? b (o + i + 3) = some (.byte c3) := by
              rw [show o + i + 3 = o + (i + 3) by rw [Nat.add_assoc]]; exact hc3
            have hT := literal_trueCond_eq_reads E0 m b o i n hp0 hei0 hen0 hblk hbound
              hi64 hn64 hi5 hlt h4 hcell0 hcell1 hcell2 hcell3
            have h0 := literal_nullCond_false_head E0 m b o i n hp0 hei0 hen0 hblk
              hbound hi64 hn64 hi5 hlt h110 hcell0
            have hF := literal_falseCond_false_head E0 m b o i n hp0 hei0 hen0 hblk
              hbound hi64 hn64 hi5 hlt
              (by intro h; rw [h] at h116; exact absurd h116 (by decide)) hcell0
            by_cases hr : literalReads m b (o + i) literalBytesTrue = true
            · have h1 : evalCond E0 m literal_trueCond = .ok true := by simpa [hr] using hT
              have hres : literalResult m b o i n = i + 4 := by
                rw [literal_result_true_head hcell0 h4 h116]; simp [hr]
              obtain ⟨nrest, env', hrest, henv⟩ :=
                literal_rest_run E0 m k i hei0 hi5 false true false h0 h1 hF hr0
              have henv' : env' = Env.update E0 "r" (.int ((i + 4 : Nat) : Int)) := by
                simpa using henv
              have hrun0 : SRunN ⟨bindParams fn.params [.ptr b o, .int (i : Int), .int (n : Int)], m, shippedProgram, fn.ret, fn.body, k⟩ (2 + nrest)
                  (.step ⟨env', m, shippedProgram, fn.ret, .ret (some (.var "r" .u64)), k⟩) := by
                rw [hparams, hret, hbodyEq]
                change SRunN ⟨E, m, shippedProgram, .u64, literal_body, k⟩ (2 + nrest)
                  (.step ⟨env', m, shippedProgram, .u64, .ret (some (.var "r" .u64)), k⟩)
                simpa [literal_retStmt] using sRunN_append hstart hrest
              exact BodyRun_of_ret_u64 (m' := m) (n := 2 + nrest) (env' := env') hret rfl hrun0
                (by simp [frag_evalExpr_var, henv', literal_update_r_self, hres]) hx
            · have hrf : literalReads m b (o + i) literalBytesTrue = false := by
                cases hv : literalReads m b (o + i) literalBytesTrue <;> simp_all
              have h1 : evalCond E0 m literal_trueCond = .ok false := by simpa [hrf] using hT
              have hres : literalResult m b o i n = 0 := by
                rw [literal_result_true_head hcell0 h4 h116]; simp [hrf]
              obtain ⟨nrest, env', hrest, henv⟩ :=
                literal_rest_run E0 m k i hei0 hi5 false false false h0 h1 hF hr0
              have henv' : env' = Env.update E0 "r" (.int 0) := by simpa using henv
              have hrun0 : SRunN ⟨bindParams fn.params [.ptr b o, .int (i : Int), .int (n : Int)], m, shippedProgram, fn.ret, fn.body, k⟩ (2 + nrest)
                  (.step ⟨env', m, shippedProgram, fn.ret, .ret (some (.var "r" .u64)), k⟩) := by
                rw [hparams, hret, hbodyEq]
                change SRunN ⟨E, m, shippedProgram, .u64, literal_body, k⟩ (2 + nrest)
                  (.step ⟨env', m, shippedProgram, .u64, .ret (some (.var "r" .u64)), k⟩)
                simpa [literal_retStmt] using sRunN_append hstart hrest
              exact BodyRun_of_ret_u64 (m' := m) (n := 2 + nrest) (env' := env') hret rfl hrun0
                (by simp [frag_evalExpr_var, henv', literal_update_r_self, hres]) hx
          · -- true head, out of range
            have h0 := literal_nullCond_false_head E0 m b o i n hp0 hei0 hen0 hblk
              hbound hi64 hn64 hi5 hlt h110 hcell0
            have hF := literal_falseCond_false_head E0 m b o i n hp0 hei0 hen0 hblk
              hbound hi64 hn64 hi5 hlt
              (by intro h; rw [h] at h116; exact absurd h116 (by decide)) hcell0
            have h1 := literal_trueCond_false_bound E0 m b o i n hp0 hei0 hen0 hblk
              hbound hi64 hn64 hi5 hlt h4 h116 hcell0
            have hres : literalResult m b o i n = 0 := by
              have hab5 : ¬ i + 5 ≤ n := by omega
              simp [literalResult, h4, hab5]
            obtain ⟨nrest, env', hrest, henv⟩ :=
              literal_rest_run E0 m k i hei0 hi5 false false false h0 h1 hF hr0
            have henv' : env' = Env.update E0 "r" (.int 0) := by simpa using henv
            have hrun0 : SRunN ⟨bindParams fn.params [.ptr b o, .int (i : Int), .int (n : Int)], m, shippedProgram, fn.ret, fn.body, k⟩ (2 + nrest)
                (.step ⟨env', m, shippedProgram, fn.ret, .ret (some (.var "r" .u64)), k⟩) := by
              rw [hparams, hret, hbodyEq]
              change SRunN ⟨E, m, shippedProgram, .u64, literal_body, k⟩ (2 + nrest)
                (.step ⟨env', m, shippedProgram, .u64, .ret (some (.var "r" .u64)), k⟩)
              simpa [literal_retStmt] using sRunN_append hstart hrest
            exact BodyRun_of_ret_u64 (m' := m) (n := 2 + nrest) (env' := env') hret rfl hrun0
              (by simp [frag_evalExpr_var, henv', literal_update_r_self, hres]) hx
        · by_cases h102 : c0.toNat = 102
          · by_cases h5 : i + 5 ≤ n
            · -- false head, in range
              obtain ⟨c1, hc1⟩ := hbytes (i + 1) (by omega)
              obtain ⟨c2, hc2⟩ := hbytes (i + 2) (by omega)
              obtain ⟨c3, hc3⟩ := hbytes (i + 3) (by omega)
              obtain ⟨c4, hc4⟩ := hbytes (i + 4) (by omega)
              have hcell1 : m.cell? b (o + i + 1) = some (.byte c1) := by
                rw [show o + i + 1 = o + (i + 1) by rw [Nat.add_assoc]]; exact hc1
              have hcell2 : m.cell? b (o + i + 2) = some (.byte c2) := by
                rw [show o + i + 2 = o + (i + 2) by rw [Nat.add_assoc]]; exact hc2
              have hcell3 : m.cell? b (o + i + 3) = some (.byte c3) := by
                rw [show o + i + 3 = o + (i + 3) by rw [Nat.add_assoc]]; exact hc3
              have hcell4 : m.cell? b (o + i + 4) = some (.byte c4) := by
                rw [show o + i + 4 = o + (i + 4) by rw [Nat.add_assoc]]; exact hc4
              have hF := literal_falseCond_eq_reads E0 m b o i n hp0 hei0 hen0 hblk
                hbound hi64 hn64 hi5 hlt h5 hcell0 hcell1 hcell2 hcell3 hcell4
              have h0 := literal_nullCond_false_head E0 m b o i n hp0 hei0 hen0 hblk
                hbound hi64 hn64 hi5 hlt h110 hcell0
              have h1 := literal_trueCond_false_head E0 m b o i n hp0 hei0 hen0 hblk
                hbound hi64 hn64 hi5 hlt h116 hcell0
              by_cases hr : literalReads m b (o + i) literalBytesFalse = true
              · have h2 : evalCond E0 m literal_falseCond = .ok true := by simpa [hr] using hF
                have hres : literalResult m b o i n = i + 5 := by
                  rw [literal_result_false_head hcell0 h5 h102]; simp [hr]
                obtain ⟨nrest, env', hrest, henv⟩ :=
                  literal_rest_run E0 m k i hei0 hi5 false false true h0 h1 h2 hr0
                have henv' : env' = Env.update E0 "r" (.int ((i + 5 : Nat) : Int)) := by
                  simpa using henv
                have hrun0 : SRunN ⟨bindParams fn.params [.ptr b o, .int (i : Int), .int (n : Int)], m, shippedProgram, fn.ret, fn.body, k⟩ (2 + nrest)
                    (.step ⟨env', m, shippedProgram, fn.ret, .ret (some (.var "r" .u64)), k⟩) := by
                  rw [hparams, hret, hbodyEq]
                  change SRunN ⟨E, m, shippedProgram, .u64, literal_body, k⟩ (2 + nrest)
                    (.step ⟨env', m, shippedProgram, .u64, .ret (some (.var "r" .u64)), k⟩)
                  simpa [literal_retStmt] using sRunN_append hstart hrest
                exact BodyRun_of_ret_u64 (m' := m) (n := 2 + nrest) (env' := env') hret rfl hrun0
                  (by simp [frag_evalExpr_var, henv', literal_update_r_self, hres]) hx
              · have hrf : literalReads m b (o + i) literalBytesFalse = false := by
                  cases hv : literalReads m b (o + i) literalBytesFalse <;> simp_all
                have h2 : evalCond E0 m literal_falseCond = .ok false := by simpa [hrf] using hF
                have hres : literalResult m b o i n = 0 := by
                  rw [literal_result_false_head hcell0 h5 h102]; simp [hrf]
                obtain ⟨nrest, env', hrest, henv⟩ :=
                  literal_rest_run E0 m k i hei0 hi5 false false false h0 h1 h2 hr0
                have henv' : env' = Env.update E0 "r" (.int 0) := by simpa using henv
                have hrun0 : SRunN ⟨bindParams fn.params [.ptr b o, .int (i : Int), .int (n : Int)], m, shippedProgram, fn.ret, fn.body, k⟩ (2 + nrest)
                    (.step ⟨env', m, shippedProgram, fn.ret, .ret (some (.var "r" .u64)), k⟩) := by
                  rw [hparams, hret, hbodyEq]
                  change SRunN ⟨E, m, shippedProgram, .u64, literal_body, k⟩ (2 + nrest)
                    (.step ⟨env', m, shippedProgram, .u64, .ret (some (.var "r" .u64)), k⟩)
                  simpa [literal_retStmt] using sRunN_append hstart hrest
                exact BodyRun_of_ret_u64 (m' := m) (n := 2 + nrest) (env' := env') hret rfl hrun0
                  (by simp [frag_evalExpr_var, henv', literal_update_r_self, hres]) hx
            · -- false head, out of range
              have h0 := literal_nullCond_false_head E0 m b o i n hp0 hei0 hen0 hblk
                hbound hi64 hn64 hi5 hlt h110 hcell0
              have h1 := literal_trueCond_false_head E0 m b o i n hp0 hei0 hen0 hblk
                hbound hi64 hn64 hi5 hlt h116 hcell0
              have h2 := literal_falseCond_false_bound E0 m b o i n hp0 hei0 hen0 hblk
                hbound hi64 hn64 hi5 hlt h5 h102 hcell0
              have hres : literalResult m b o i n = 0 := by
                have hNull : literalReads m b (o + i) literalBytesNull = false := by
                  apply literal_reads_false_of_head_ne hcell0
                  intro h; rw [h] at h102; simp at h102
                have hTrue : literalReads m b (o + i) literalBytesTrue = false := by
                  apply literal_reads_false_of_head_ne hcell0
                  intro h; rw [h] at h102; simp at h102
                simp [literalResult, h5, hNull, hTrue]
              obtain ⟨nrest, env', hrest, henv⟩ :=
                literal_rest_run E0 m k i hei0 hi5 false false false h0 h1 h2 hr0
              have henv' : env' = Env.update E0 "r" (.int 0) := by simpa using henv
              have hrun0 : SRunN ⟨bindParams fn.params [.ptr b o, .int (i : Int), .int (n : Int)], m, shippedProgram, fn.ret, fn.body, k⟩ (2 + nrest)
                  (.step ⟨env', m, shippedProgram, fn.ret, .ret (some (.var "r" .u64)), k⟩) := by
                rw [hparams, hret, hbodyEq]
                change SRunN ⟨E, m, shippedProgram, .u64, literal_body, k⟩ (2 + nrest)
                  (.step ⟨env', m, shippedProgram, .u64, .ret (some (.var "r" .u64)), k⟩)
                simpa [literal_retStmt] using sRunN_append hstart hrest
              exact BodyRun_of_ret_u64 (m' := m) (n := 2 + nrest) (env' := env') hret rfl hrun0
                (by simp [frag_evalExpr_var, henv', literal_update_r_self, hres]) hx
          · -- no keyword head
            have h0 := literal_nullCond_false_head E0 m b o i n hp0 hei0 hen0 hblk
              hbound hi64 hn64 hi5 hlt h110 hcell0
            have h1 := literal_trueCond_false_head E0 m b o i n hp0 hei0 hen0 hblk
              hbound hi64 hn64 hi5 hlt h116 hcell0
            have h2 := literal_falseCond_false_head E0 m b o i n hp0 hei0 hen0 hblk
              hbound hi64 hn64 hi5 hlt h102 hcell0
            have hres : literalResult m b o i n = 0 :=
              literal_result_other_head hcell0 h110 h116 h102
            obtain ⟨nrest, env', hrest, henv⟩ :=
              literal_rest_run E0 m k i hei0 hi5 false false false h0 h1 h2 hr0
            have henv' : env' = Env.update E0 "r" (.int 0) := by simpa using henv
            have hrun0 : SRunN ⟨bindParams fn.params [.ptr b o, .int (i : Int), .int (n : Int)], m, shippedProgram, fn.ret, fn.body, k⟩ (2 + nrest)
                (.step ⟨env', m, shippedProgram, fn.ret, .ret (some (.var "r" .u64)), k⟩) := by
              rw [hparams, hret, hbodyEq]
              change SRunN ⟨E, m, shippedProgram, .u64, literal_body, k⟩ (2 + nrest)
                (.step ⟨env', m, shippedProgram, .u64, .ret (some (.var "r" .u64)), k⟩)
              simpa [literal_retStmt] using sRunN_append hstart hrest
            exact BodyRun_of_ret_u64 (m' := m) (n := 2 + nrest) (env' := env') hret rfl hrun0
              (by simp [frag_evalExpr_var, henv', literal_update_r_self, hres]) hx
    · -- not in range
      have h0 := literal_nullCond_false_norange E0 m i n hei0 hen0 hi64 hn64 hlt
      have h1 := literal_trueCond_false_norange E0 m i n hei0 hen0 hi64 hn64 hlt
      have h2 := literal_falseCond_false_norange E0 m i n hei0 hen0 hi64 hn64 hlt
      have hres : literalResult m b o i n = 0 := by
        have h4' : ¬ i + 4 ≤ n := by omega
        have h5' : ¬ i + 5 ≤ n := by omega
        simp [literalResult, h4', h5']
      obtain ⟨nrest, env', hrest, henv⟩ :=
        literal_rest_run E0 m k i hei0 hi5 false false false h0 h1 h2 hr0
      have henv' : env' = Env.update E0 "r" (.int 0) := by simpa using henv
      have hrun0 : SRunN ⟨bindParams fn.params [.ptr b o, .int (i : Int), .int (n : Int)], m, shippedProgram, fn.ret, fn.body, k⟩ (2 + nrest)
          (.step ⟨env', m, shippedProgram, fn.ret, .ret (some (.var "r" .u64)), k⟩) := by
        rw [hparams, hret, hbodyEq]
        change SRunN ⟨E, m, shippedProgram, .u64, literal_body, k⟩ (2 + nrest)
          (.step ⟨env', m, shippedProgram, .u64, .ret (some (.var "r" .u64)), k⟩)
        simpa [literal_retStmt] using sRunN_append hstart hrest
      exact BodyRun_of_ret_u64 (m' := m) (n := 2 + nrest) (env' := env') hret rfl hrun0
        (by simp [frag_evalExpr_var, henv', literal_update_r_self, hres]) hx



end LiteralUniversal

section ScanNumberUniversal

open Sealean (Ty)


open Sealean (Val Mem Block Offset Env Fault Chunk Ty)
open Sealean.Examples

/-- `scan_number`'s parameter list in the shipped source program. -/
def scan_number_params : List (String × STy) :=
  [("data", .ptr .u8), ("n", .u64), ("i", .u64)]

/-- The environment of a `scan_number` call at `(b, o, n, i)`. -/
def scan_number_env (b : Block) (o : Offset) (n i : Nat) : Env :=
  bindParams scan_number_params [.ptr b o, .int (n : Int), .int (i : Int)]

/-- The byte read `data[i]`. -/
def scan_number_index : SExpr :=
  .index (.var "data" (.ptr .u8)) (.var "i" .u64) .u8

/-- `i < n` at `uint64_t`. -/
def scan_number_cmpLt : SExpr :=
  .cmp .lt (.var "i" .u64) (.var "n" .u64)

/-- `48 <= data[i]`. -/
def scan_number_cmpLe48 : SExpr := .cmp .le (.num 48 .int) scan_number_index

/-- `data[i] <= 57`. -/
def scan_number_cmpLe57 : SExpr := .cmp .le scan_number_index (.num 57 .int)

/-- `(i < n) && (48 <= data[i])`. -/
def scan_number_inner : SExpr := .land scan_number_cmpLt scan_number_cmpLe48

/-- The loop condition `i < n && 48 <= data[i] && data[i] <= 57`. -/
def scan_number_cond : SExpr := .land scan_number_inner scan_number_cmpLe57

/-- The right-hand side `i + 1` of the increment. -/
def scan_number_incE : SExpr :=
  .arith .add (.var "i" .u64) (.num 1 .int) .u64

/-- `i = i + 1` at `uint64_t`. -/
def scan_number_inc : SStmt :=
  .assign (.var "i" .u64) scan_number_incE

/-- `return i`. -/
def scan_number_ret : SStmt := .ret (some (.var "i" .u64))

/-- The shipped `scan_number` body. -/
def scan_number_body : SStmt := .seq (.loop scan_number_cond scan_number_inc) scan_number_ret

/-- The loop continuation after the call's `seq` is entered. -/
def scan_number_K (k : SCont) : SCont := .seq scan_number_ret k

/-! ## Environment projections -/

theorem scan_number_env_data (b o n i : Nat) :
    scan_number_env b o n i "data" = some (.ptr b o) := by
  simp [scan_number_env, scan_number_params, bindParams]

theorem scan_number_env_n (b o n i : Nat) :
    scan_number_env b o n i "n" = some (.int (n : Int)) := by
  simp [scan_number_env, scan_number_params, bindParams]

theorem scan_number_env_i (b o n i : Nat) :
    scan_number_env b o n i "i" = some (.int (i : Int)) := by
  simp [scan_number_env, scan_number_params, bindParams]

theorem scan_number_env_update (b o n i i' : Nat) :
    (scan_number_env b o n i).update "i" (.int (i' : Int)) = scan_number_env b o n i' := by
  funext x
  by_cases hx : x = "i"
  · subst hx
    simp [scan_number_env, scan_number_params, bindParams, Env.update]
  · by_cases hx2 : x = "n"
    · subst hx2
      simp [scan_number_env, scan_number_params, bindParams, Env.update, hx]
    · by_cases hx3 : x = "data"
      · subst hx3
        simp [scan_number_env, scan_number_params, bindParams, Env.update, hx]
      · simp [scan_number_env, scan_number_params, bindParams, Env.update, hx, hx2, hx3]

/-! ## Scalar conversion facts -/

theorem scan_number_interpret_u64_int (x : Int) (h0 : 0 ≤ x) (h1 : x < 2 ^ 64) :
    Ty.interpret .u64 x = x := by
  show x % (2 : Int) ^ 64 = x
  exact Int.emod_eq_of_lt h0 h1

theorem scan_number_interpret_u8_int (x : Int) (h0 : 0 ≤ x) (h1 : x < 256) :
    Ty.interpret .u8 x = x := by
  have h2 : (2 : Int) ^ 8 = 256 := by decide
  show x % (2 : Int) ^ 8 = x
  rw [h2]
  exact Int.emod_eq_of_lt h0 h1

theorem scan_number_interpret_i32_int (x : Int) (h0 : 0 ≤ x) (h1 : x < 2 ^ 31) :
    Ty.interpret .i32 x = x := by
  have h2 : (2 : Int) ^ 32 = 4294967296 := by decide
  have h2' : (2 : Int) ^ (32 - 1) = 2147483648 := by decide
  have hmod : x % (2 : Int) ^ 32 = x := Int.emod_eq_of_lt h0 (by omega)
  show (let r := x % (2 : Int) ^ 32;
        if r < (2 : Int) ^ (32 - 1) then r else r - (2 : Int) ^ 32) = x
  dsimp only
  rw [hmod, h2', h2]
  exact ite_eq_left (by omega)

theorem scan_number_interpret_u64 (x : Nat) (hx : x < 2 ^ 64) :
    Ty.interpret .u64 (x : Int) = (x : Int) :=
  scan_number_interpret_u64_int (x : Int) (by exact_mod_cast Nat.zero_le x)
    (by exact_mod_cast hx)

theorem scan_number_interpret_u8 (c : UInt8) :
    Ty.interpret .u8 (c.toNat : Int) = (c.toNat : Int) := by
  have h : c.toNat < 256 := by
    have := c.toNat_lt
    omega
  exact scan_number_interpret_u8_int (c.toNat : Int) (by exact_mod_cast Nat.zero_le c.toNat)
    (by exact_mod_cast h)

theorem scan_number_interpret_i32 (x : Nat) (hx : x < 2 ^ 31) :
    Ty.interpret .i32 (x : Int) = (x : Int) :=
  scan_number_interpret_i32_int (x : Int) (by exact_mod_cast Nat.zero_le x)
    (by exact_mod_cast hx)

/-- The `u64`-to-`u64` cast of a canonical `u64` integer is the identity. -/
theorem scan_number_cast_u64 (x : Nat) (hx : x < 2 ^ 64) :
    castVal .u64 .u64 (.int (x : Int)) = .ok (.int (x : Int)) := by
  have hb : Ty.bitWidth .u64 = 64 := by decide
  have hi : Ty.isInteger .u64 = true := by decide
  have hne : ¬ (Ty.u64 = Ty.bool) := by decide
  have h1 : Ty.interpret .u64 (x : Int) = (x : Int) := scan_number_interpret_u64 x hx
  have h0 : (0 : Int) ≤ (x : Int) := by exact_mod_cast Nat.zero_le x
  have hx' : (x : Int) < (2 : Int) ^ 64 := by exact_mod_cast hx
  have h2 : Val.normalize 64 (x : Int) = (x : Int) := by
    show (x : Int) % (2 : Int) ^ 64 = (x : Int)
    exact Int.emod_eq_of_lt h0 hx'
  simp only [castVal, Val.cast, STy.target, hi, hb, h1, h2]
  simp [hne]

/-- The `u8`-to-`int` cast of a byte. -/
theorem scan_number_cast_u8_int (c : UInt8) :
    castVal .u8 .int (.int (c.toNat : Int)) = .ok (.int (c.toNat : Int)) := by
  have hb : Ty.bitWidth .i32 = 32 := by decide
  have hi : Ty.isInteger .i32 = true := by decide
  have hne : ¬ (Ty.i32 = Ty.bool) := by decide
  have h8 : Ty.interpret .u8 (c.toNat : Int) = (c.toNat : Int) := scan_number_interpret_u8 c
  have h0 : (0 : Int) ≤ (c.toNat : Int) := by exact_mod_cast Nat.zero_le c.toNat
  have hlt : (c.toNat : Int) < (2 : Int) ^ 32 := by
    have h : c.toNat < 2 ^ 32 := by
      have := c.toNat_lt
      omega
    exact_mod_cast h
  have h32 : Val.normalize 32 (c.toNat : Int) = (c.toNat : Int) := by
    show (c.toNat : Int) % (2 : Int) ^ 32 = (c.toNat : Int)
    exact Int.emod_eq_of_lt h0 hlt
  simp only [castVal, Val.cast, STy.target, hi, hb, h8, h32]
  simp [hne]

/-- The `int`-to-`int` cast of a small literal. -/
theorem scan_number_cast_int_int (x : Nat) (hx : x < 2 ^ 31) :
    castVal .int .int (.int (x : Int)) = .ok (.int (x : Int)) := by
  have hb : Ty.bitWidth .i32 = 32 := by decide
  have hi : Ty.isInteger .i32 = true := by decide
  have hne : ¬ (Ty.i32 = Ty.bool) := by decide
  have h1 : Ty.interpret .i32 (x : Int) = (x : Int) := scan_number_interpret_i32 x hx
  have h0 : (0 : Int) ≤ (x : Int) := by exact_mod_cast Nat.zero_le x
  have hx32 : (x : Int) < (2 : Int) ^ 32 := by
    have hx31 : (x : Int) < (2 : Int) ^ 31 := by exact_mod_cast hx
    omega
  have h2 : Val.normalize 32 (x : Int) = (x : Int) := by
    show (x : Int) % (2 : Int) ^ 32 = (x : Int)
    exact Int.emod_eq_of_lt h0 hx32
  simp only [castVal, Val.cast, STy.target, hi, hb, h1, h2]
  simp [hne]

/-- The `int`-to-`u64` cast of a small literal. -/
theorem scan_number_cast_int_u64 (x : Nat) (hx : x < 2 ^ 31) :
    castVal .int .u64 (.int (x : Int)) = .ok (.int (x : Int)) := by
  have hb : Ty.bitWidth .u64 = 64 := by decide
  have hi : Ty.isInteger .u64 = true := by decide
  have hne : ¬ (Ty.u64 = Ty.bool) := by decide
  have h1 : Ty.interpret .i32 (x : Int) = (x : Int) := scan_number_interpret_i32 x hx
  have h0 : (0 : Int) ≤ (x : Int) := by exact_mod_cast Nat.zero_le x
  have hlt : (x : Int) < (2 : Int) ^ 64 := by
    have hx31 : (x : Int) < (2 : Int) ^ 31 := by exact_mod_cast hx
    omega
  have h2 : Val.normalize 64 (x : Int) = (x : Int) := by
    show (x : Int) % (2 : Int) ^ 64 = (x : Int)
    exact Int.emod_eq_of_lt h0 hlt
  simp only [castVal, Val.cast, STy.target, hi, hb, h1, h2]
  simp [hne]

/-! ## Reading `data[i]` -/

theorem scan_number_eval_index (env : Env) (m : Mem) (b : Block) (o : Offset) (i : Nat)
    (c : UInt8)
    (hdata : env "data" = some (.ptr b o)) (hi : env "i" = some (.int (i : Int)))
    (hlt : i < 2 ^ 64)
    (hcell : m.cell? b (o + i) = some (.byte c)) :
    evalExpr env m scan_number_index = .ok (.int (c.toNat : Int)) := by
  have hcell' : ∃ blk, m.blocks b = some blk ∧ o + i < blk.size ∧
      blk.data (o + i) = .byte c := by
    cases hblk : m.blocks b with
    | none => simp [Mem.cell?, hblk] at hcell
    | some blk =>
        by_cases hlt' : o + i < blk.size
        · exact ⟨blk, rfl, hlt', by simpa [Mem.cell?, hblk, hlt'] using hcell⟩
        · simp [Mem.cell?, hblk, hlt'] at hcell
  obtain ⟨blk, hblk, hsize, hdata'⟩ := hcell'
  have hk : Ty.interpret .u64 (i : Int) = (i : Int) := scan_number_interpret_u64 i hlt
  have hsz1 : (Ty.sizeOf Ty.u8 : Int) = 1 := rfl
  have hmul : Ty.interpret .u64 (i : Int) * (Ty.sizeOf Ty.u8 : Int) = (i : Int) := by
    rw [hk, hsz1]
    simp
  have hadd : m.ptrAdd (.ptr b o)
      (Ty.interpret .u64 (i : Int) * (Ty.sizeOf Ty.u8 : Int)) = .ok (.ptr b (o + i)) := by
    rw [hmul]
    unfold Mem.ptrAdd
    simp [hblk]
    have h1 : ¬ ((o : Int) + (i : Int) < 0) := by omega
    have h2 : (o : Int) + (i : Int) ≤ (blk.size : Int) := by
      have hs : ((o + i : Nat) : Int) ≤ (blk.size : Int) := by
        exact_mod_cast Nat.le_of_lt hsize
      have hc : ((o + i : Nat) : Int) = (o : Int) + (i : Int) := by
        push_cast
        rfl
      rw [hc] at hs
      exact hs
    have h3 : ((o : Int) + (i : Int)).toNat = o + i := by
      have hnn : 0 ≤ (o : Int) + (i : Int) :=
        Int.add_nonneg (Int.natCast_nonneg o) (Int.natCast_nonneg i)
      have hthis := Int.toNat_of_nonneg hnn
      have hc : ((o + i : Nat) : Int) = (o : Int) + (i : Int) := by
        push_cast
        rfl
      rw [← hc] at hthis
      exact Int.ofNat.inj hthis
    have hle : o + i ≤ blk.size := Nat.le_of_lt hsize
    simp only [h1, h2, h3, ite_false, ite_true]
  have hnot : ¬ blk.size < o + i + 1 := Nat.not_lt.mpr (Nat.succ_le_of_lt hsize)
  have hload : m.load .u8 b (o + i) = .ok (.int (c.toNat : Int)) := by
    simp [Mem.load, hblk, hnot, Chunk.decode, Chunk.decodeBytes, interpret_u8_nat,
      hdata', Nat.mod_one]
  simp only [scan_number_index, evalExpr, SExpr.ty, STy.target]
  rw [hdata, hi]
  dsimp only
  rw [hadd]
  dsimp only
  simp only [Chunk.ofTy?, hload]

/-! ## The three comparisons -/

theorem scan_number_eval_var_i (b o n i : Nat) (m : Mem) :
    evalExpr (scan_number_env b o n i) m (.var "i" .u64) = .ok (.int (i : Int)) := by
  rw [Fragment.frag_evalExpr_var]
  simp [scan_number_env_i]

theorem scan_number_eval_var_n (b o n i : Nat) (m : Mem) :
    evalExpr (scan_number_env b o n i) m (.var "n" .u64) = .ok (.int (n : Int)) := by
  rw [Fragment.frag_evalExpr_var]
  simp [scan_number_env_n]

theorem scan_number_eval_lt (b o n i : Nat) (m : Mem)
    (hn : n < 2 ^ 64) (hi : i < 2 ^ 64) :
    evalExpr (scan_number_env b o n i) m scan_number_cmpLt =
      .ok (.int (if i < n then 1 else 0)) := by
  have hconv : STy.usualConversion .u64 .u64 = some .u64 := by decide
  have hci : castVal (SExpr.var "i" .u64).ty .u64 (.int (i : Int)) = .ok (.int (i : Int)) :=
    scan_number_cast_u64 i hi
  have hcn : castVal (SExpr.var "n" .u64).ty .u64 (.int (n : Int)) = .ok (.int (n : Int)) :=
    scan_number_cast_u64 n hn
  have hi' := scan_number_interpret_u64 i hi
  have hn' := scan_number_interpret_u64 n hn
  have hva := scan_number_eval_var_i b o n i m
  have hvb := scan_number_eval_var_n b o n i m
  simp only [scan_number_cmpLt]
  rw [Fragment.frag_evalExpr_cmp (op := .lt) (a := .var "i" .u64) (b := .var "n" .u64)
    (tc := .u64) (va := .int (i : Int)) (vb := .int (n : Int)) hconv hva hvb]
  simp only [hci, hcn]
  simp only [Val.compare, cmpOpToVal, STy.target, hi', hn']
  by_cases h : i < n <;> simp [h]

theorem scan_number_compare_le_i32 (x y : Int) (hx : Ty.interpret .i32 x = x)
    (hy : Ty.interpret .i32 y = y) :
    Val.compare .i32 .le (.int x) (.int y) = .ok (.int (if x ≤ y then 1 else 0)) := by
  simp only [Val.compare, hx, hy]
  by_cases h : x ≤ y <;> simp [h]

theorem scan_number_eval_le48 (b o n i : Nat) (m : Mem) (hi : i < 2 ^ 64) (c : UInt8)
    (hcell : m.cell? b (o + i) = some (.byte c)) :
    evalExpr (scan_number_env b o n i) m scan_number_cmpLe48 =
      .ok (.int (if 48 ≤ c.toNat then 1 else 0)) := by
  have hidx := scan_number_eval_index (scan_number_env b o n i) m b o i c
    (scan_number_env_data b o n i) (scan_number_env_i b o n i) hi hcell
  have h8 := scan_number_interpret_u8 c
  have hc0 : (0 : Int) ≤ (c.toNat : Int) := by exact_mod_cast Nat.zero_le c.toNat
  have hc32 : (c.toNat : Int) < (2 : Int) ^ 32 := by
    have h : c.toNat < 2 ^ 32 := by
      have := c.toNat_lt
      omega
    exact_mod_cast h
  have hcomp : Val.normalize 32 (Ty.interpret .u8 (c.toNat : Int)) = (c.toNat : Int) := by
    rw [h8]
    show (c.toNat : Int) % (2 : Int) ^ 32 = (c.toNat : Int)
    exact Int.emod_eq_of_lt hc0 hc32
  have h48i : Ty.interpret .i32 (48 : Int) = 48 := by decide
  have h48n : Val.normalize 32 (Ty.interpret .i32 (48 : Int)) = 48 := by
    rw [h48i]
    show (48 : Int) % (2 : Int) ^ 32 = 48
    exact Int.emod_eq_of_lt (by decide) (by decide)
  have hconv : STy.usualConversion .int .u8 = some .int := by decide
  have hc31 : c.toNat < 2 ^ 31 := by
    have := c.toNat_lt
    omega
  have hc := scan_number_interpret_i32 c.toNat hc31
  have hne : ¬ (Ty.i32 = Ty.bool) := by decide
  simp only [scan_number_cmpLe48]
  rw [Fragment.frag_evalExpr_cmp (op := .le) (a := .num 48 .int) (b := scan_number_index)
    (tc := .int) (va := .int 48) (vb := .int (c.toNat : Int)) hconv rfl hidx]
  simp only [SExpr.ty, scan_number_index, castVal, Val.cast, STy.target, Ty.isInteger,
    Ty.bitWidth, hne, ite_true, ite_false]
  simp only [cmpOpToVal, h48n, hcomp]
  rw [scan_number_compare_le_i32 48 (c.toNat) h48i hc]
  by_cases h : 48 ≤ c.toNat
  · have hI : (48 : Int) ≤ (c.toNat : Int) := Int.ofNat_le.mpr h
    simp [h, hI]
  · have hI : ¬ (48 : Int) ≤ (c.toNat : Int) := fun hh => h (Int.ofNat_le.mp hh)
    simp [h, hI]

theorem scan_number_eval_le57 (b o n i : Nat) (m : Mem) (hi : i < 2 ^ 64) (c : UInt8)
    (hcell : m.cell? b (o + i) = some (.byte c)) :
    evalExpr (scan_number_env b o n i) m scan_number_cmpLe57 =
      .ok (.int (if c.toNat ≤ 57 then 1 else 0)) := by
  have hidx := scan_number_eval_index (scan_number_env b o n i) m b o i c
    (scan_number_env_data b o n i) (scan_number_env_i b o n i) hi hcell
  have h8 := scan_number_interpret_u8 c
  have hc0 : (0 : Int) ≤ (c.toNat : Int) := by exact_mod_cast Nat.zero_le c.toNat
  have hc32 : (c.toNat : Int) < (2 : Int) ^ 32 := by
    have h : c.toNat < 2 ^ 32 := by
      have := c.toNat_lt
      omega
    exact_mod_cast h
  have hcomp : Val.normalize 32 (Ty.interpret .u8 (c.toNat : Int)) = (c.toNat : Int) := by
    rw [h8]
    show (c.toNat : Int) % (2 : Int) ^ 32 = (c.toNat : Int)
    exact Int.emod_eq_of_lt hc0 hc32
  have h57i : Ty.interpret .i32 (57 : Int) = 57 := by decide
  have h57n : Val.normalize 32 (Ty.interpret .i32 (57 : Int)) = 57 := by
    rw [h57i]
    show (57 : Int) % (2 : Int) ^ 32 = 57
    exact Int.emod_eq_of_lt (by decide) (by decide)
  have hconv : STy.usualConversion .u8 .int = some .int := by decide
  have hc31 : c.toNat < 2 ^ 31 := by
    have := c.toNat_lt
    omega
  have hc := scan_number_interpret_i32 c.toNat hc31
  have hne : ¬ (Ty.i32 = Ty.bool) := by decide
  simp only [scan_number_cmpLe57]
  rw [Fragment.frag_evalExpr_cmp (op := .le) (a := scan_number_index) (b := .num 57 .int)
    (tc := .int) (va := .int (c.toNat : Int)) (vb := .int 57) hconv hidx rfl]
  simp only [SExpr.ty, scan_number_index, castVal, Val.cast, STy.target, Ty.isInteger,
    Ty.bitWidth, hne, ite_true, ite_false]
  simp only [cmpOpToVal, hcomp, h57n]
  rw [scan_number_compare_le_i32 (c.toNat) 57 hc h57i]
  by_cases h : c.toNat ≤ 57
  · have hI : (c.toNat : Int) ≤ 57 := Int.ofNat_le.mpr h
    simp [h, hI]
  · have hI : ¬ (c.toNat : Int) ≤ 57 := fun hh => h (Int.ofNat_le.mp hh)
    simp [h, hI]

/-! ## The increment expression -/

theorem scan_number_eval_inc (b o n i : Nat) (m : Mem) (hi1 : i + 1 < 2 ^ 64) :
    evalExpr (scan_number_env b o n i) m scan_number_incE =
      .ok (.int ((i + 1 : Nat) : Int)) := by
  have hi : i < 2 ^ 64 := by omega
  have hci : castVal (SExpr.var "i" .u64).ty .u64 (.int (i : Int)) = .ok (.int (i : Int)) :=
    scan_number_cast_u64 i hi
  have hc1 : castVal (SExpr.num 1 .int).ty .u64 (.int 1) = .ok (.int 1) :=
    scan_number_cast_int_u64 1 (by decide)
  have h1 := scan_number_interpret_u64 i hi
  have hone : Ty.interpret .u64 (1 : Int) = 1 := by decide
  have hs : Ty.isSigned .u64 = false := by decide
  have hb : Ty.bitWidth .u64 = 64 := by decide
  have hva := scan_number_eval_var_i b o n i m
  have hvb : evalExpr (scan_number_env b o n i) m (.num 1 .int) = .ok (.int 1) := rfl
  simp only [scan_number_incE]
  rw [Fragment.frag_evalExpr_arith (op := .add) (a := .var "i" .u64) (b := .num 1 .int)
    (t := .u64) (va := .int (i : Int)) (vb := .int 1) hva hvb]
  simp only [hci, hc1]
  simp only [Val.arith, arithOpToVal, Val.ofSigned, STy.target, hs, hb, h1, hone, Val.normalize, Bool.false_eq_true, ite_false]
  have hsum : ((i : Int) + 1) = ((i + 1 : Nat) : Int) := by push_cast; rfl
  rw [hsum]
  have hlt : ((i + 1 : Nat) : Int) < (2 : Int) ^ 64 := by exact_mod_cast hi1
  rw [Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le (i + 1)) hlt]


/-! ## The loop condition -/

theorem scan_number_land_tt {env : Env} {m : Mem} {a b : SExpr}
    (ha : evalExpr env m a = .ok (.int 1)) (hb : evalExpr env m b = .ok (.int 1)) :
    evalExpr env m (.land a b) = .ok (.int 1) := by
  simp [evalExpr, ha, hb, Val.truthy]

theorem scan_number_land_zero {env : Env} {m : Mem} {a b : SExpr}
    (ha : evalExpr env m a = .ok (.int 0)) :
    evalExpr env m (.land a b) = .ok (.int 0) := by
  simp [evalExpr, ha, Val.truthy]

theorem scan_number_land_one_zero {env : Env} {m : Mem} {a b : SExpr}
    (ha : evalExpr env m a = .ok (.int 1)) (hb : evalExpr env m b = .ok (.int 0)) :
    evalExpr env m (.land a b) = .ok (.int 0) := by
  simp [evalExpr, ha, hb, Val.truthy]

theorem scan_number_eval_cond (b o n i : Nat) (m : Mem)
    (hn : n < 2 ^ 64) (hi : i < 2 ^ 64)
    (hbuf : ∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c)) :
    evalCond (scan_number_env b o n i) m scan_number_cond =
      .ok (decide (i < n ∧ isDigitNat (byteOf m b o i))) := by
  have hlt := scan_number_eval_lt b o n i m hn hi
  by_cases hin : i < n
  · obtain ⟨c, hc⟩ := hbuf i hin
    have hbo : byteOf m b o i = c.toNat := by simp [byteOf, hc]
    have h48 := scan_number_eval_le48 b o n i m hi c hc
    have h57 := scan_number_eval_le57 b o n i m hi c hc
    have hlt1 : evalExpr (scan_number_env b o n i) m scan_number_cmpLt = .ok (.int 1) := by
      rw [hlt]; simp [hin]
    by_cases hd48 : 48 ≤ c.toNat
    · by_cases hd57 : c.toNat ≤ 57
      · have h481 : evalExpr (scan_number_env b o n i) m scan_number_cmpLe48 = .ok (.int 1) := by
          rw [h48]; simp [hd48]
        have h571 : evalExpr (scan_number_env b o n i) m scan_number_cmpLe57 = .ok (.int 1) := by
          rw [h57]; simp [hd57]
        have hinner := scan_number_land_tt hlt1 h481
        have hcond := scan_number_land_tt (a := scan_number_cmpLt.land scan_number_cmpLe48) (b := scan_number_cmpLe57) hinner h571
        simp only [evalCond, scan_number_cond, scan_number_inner]
        rw [hcond]
        simp only [Val.truthy]
        simp [hbo, isDigitNat, hin, hd48, hd57]
      · have h481 : evalExpr (scan_number_env b o n i) m scan_number_cmpLe48 = .ok (.int 1) := by
          rw [h48]; simp [hd48]
        have h570 : evalExpr (scan_number_env b o n i) m scan_number_cmpLe57 = .ok (.int 0) := by
          rw [h57]; simp [hd57]
        have hinner := scan_number_land_tt hlt1 h481
        have hcond := scan_number_land_one_zero (a := scan_number_cmpLt.land scan_number_cmpLe48) (b := scan_number_cmpLe57) hinner h570
        simp only [evalCond, scan_number_cond, scan_number_inner]
        rw [hcond]
        simp only [Val.truthy]
        simp [hbo, isDigitNat, hin, hd48, hd57]
    · have h480 : evalExpr (scan_number_env b o n i) m scan_number_cmpLe48 = .ok (.int 0) := by
        rw [h48]; simp [hd48]
      have hinner := scan_number_land_one_zero hlt1 h480
      have hcond := scan_number_land_zero (b := scan_number_cmpLe57) hinner
      simp only [evalCond, scan_number_cond, scan_number_inner]
      rw [hcond]
      simp only [Val.truthy]
      simp [hbo, isDigitNat, hin, hd48]
  · have hlt0 : evalExpr (scan_number_env b o n i) m scan_number_cmpLt = .ok (.int 0) := by
      rw [hlt]; simp [hin]
    have hinner := scan_number_land_zero (b := scan_number_cmpLe48) hlt0
    have hcond := scan_number_land_zero (b := scan_number_cmpLe57) hinner
    simp only [evalCond, scan_number_cond, scan_number_inner]
    rw [hcond]
    simp only [Val.truthy]
    simp [hin]

theorem scan_number_cond_true (b o n i : Nat) (m : Mem)
    (hn : n < 2 ^ 64) (hi : i < 2 ^ 64)
    (hbuf : ∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c))
    (h : evalCond (scan_number_env b o n i) m scan_number_cond = .ok true) :
    i < n ∧ isDigitNat (byteOf m b o i) := by
  have hok := scan_number_eval_cond b o n i m hn hi hbuf
  rw [hok] at h
  have hp : decide (i < n ∧ isDigitNat (byteOf m b o i)) = true := by simpa using h
  exact of_decide_eq_true hp

theorem scan_number_cond_false (b o n i : Nat) (m : Mem)
    (hn : n < 2 ^ 64) (hi : i < 2 ^ 64)
    (hbuf : ∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c))
    (hle : i ≤ n)
    (h : evalCond (scan_number_env b o n i) m scan_number_cond = .ok false) :
    i = n ∨ ¬ isDigitNat (byteOf m b o i) := by
  have hok := scan_number_eval_cond b o n i m hn hi hbuf
  rw [hok] at h
  have hp : decide (i < n ∧ isDigitNat (byteOf m b o i)) = false := by simpa using h
  by_cases hin : i < n
  · right
    intro hd
    have htrue : decide (i < n ∧ isDigitNat (byteOf m b o i)) = true := by simp [hin, hd]
    rw [htrue] at hp
    exact absurd hp (by decide)
  · left
    omega

/-! ## The loop run -/

theorem scan_number_body_run (b o n : Nat) (m : Mem) (k : SCont)
    (hn : n < 2 ^ 64)
    (hbuf : ∀ k', k' < n → ∃ c : UInt8, m.cell? b (o + k') = some (.byte c)) :
    ∀ j, j < n → isDigitNat (byteOf m b o j) →
      ∃ steps : Nat, SRunN
        ⟨scan_number_env b o n j, m, shippedProgram, .u64, scan_number_inc,
          .loop scan_number_cond scan_number_inc (scan_number_K k)⟩ steps
        (.step ⟨scan_number_env b o n (scanStop (byteOf m b o) n j), m, shippedProgram,
          .u64, scan_number_ret, k⟩) := by
  have H : ∀ d : Nat, ∀ j : Nat, n - j = d → j < n →
      isDigitNat (byteOf m b o j) → ∃ steps : Nat, SRunN
        ⟨scan_number_env b o n j, m, shippedProgram, .u64, scan_number_inc,
          .loop scan_number_cond scan_number_inc (scan_number_K k)⟩ steps
        (.step ⟨scan_number_env b o n (scanStop (byteOf m b o) n j), m, shippedProgram,
          .u64, scan_number_ret, k⟩) := by
    intro d
    induction d using Nat.strongRecOn with
    | _ d ih =>
        intro j hd hjn hdig
        have hj64 : j < 2 ^ 64 := Nat.lt_trans hjn hn
        have hcondj : evalCond (scan_number_env b o n j) m scan_number_cond = .ok true := by
          rw [scan_number_eval_cond b o n j m hn hj64 hbuf]
          simp [hjn, hdig]
        have hinc := scan_number_eval_inc b o n j m (by omega)
        have hcast := scan_number_cast_u64 (j + 1) (by omega)
        by_cases hnext : j + 1 < n ∧ isDigitNat (byteOf m b o (j + 1))
        · have hcond1 : evalCond ((scan_number_env b o n j).update "i"
              (.int ((j + 1 : Nat) : Int))) m scan_number_cond = .ok true := by
            rw [scan_number_env_update]
            rw [scan_number_eval_cond b o n (j + 1) m hn (by omega) hbuf]
            simp [hnext.1, hnext.2]
          have hstop : scanStop (byteOf m b o) n j =
              scanStop (byteOf m b o) n (j + 1) := by
            rw [scanStop_def]
            simp [hjn, hdig]
          obtain ⟨steps', hrec⟩ := ih (n - (j + 1)) (by omega) (j + 1) rfl hnext.1 hnext.2
          have hstep : SStep
              ⟨scan_number_env b o n j, m, shippedProgram, .u64, scan_number_inc,
                .loop scan_number_cond scan_number_inc (scan_number_K k)⟩
              (.step ⟨(scan_number_env b o n j).update "i" (.int ((j + 1 : Nat) : Int)), m,
                shippedProgram, .u64, scan_number_inc,
                .loop scan_number_cond scan_number_inc (scan_number_K k)⟩) :=
            SStep.assignLocal hinc hcast (SResume.loopTrue hcond1)
          rw [scan_number_env_update] at hstep
          rw [hstop]
          exact ⟨_, SRunN.step hstep hrec⟩
        · have hcond1 : evalCond ((scan_number_env b o n j).update "i"
              (.int ((j + 1 : Nat) : Int))) m scan_number_cond = .ok false := by
            rw [scan_number_env_update]
            rw [scan_number_eval_cond b o n (j + 1) m hn (by omega) hbuf]
            simp [hnext]
          have hstop : scanStop (byteOf m b o) n j = j + 1 := by
            refine scanStop_eq (byteOf m b o) ?_ ?_ (by omega) (by omega)
            · by_cases h : j + 1 < n
              · right
                intro hd'
                exact hnext ⟨h, hd'⟩
              · left
                omega
            · intro kk h1 h2
              have hkk : kk = j := by omega
              subst hkk
              exact hdig
          have hstep : SStep
              ⟨scan_number_env b o n j, m, shippedProgram, .u64, scan_number_inc,
                .loop scan_number_cond scan_number_inc (scan_number_K k)⟩
              (.step ⟨(scan_number_env b o n j).update "i" (.int ((j + 1 : Nat) : Int)), m,
                shippedProgram, .u64, scan_number_ret, k⟩) :=
            SStep.assignLocal hinc hcast (SResume.loopFalse hcond1 SResume.seq)
          rw [scan_number_env_update] at hstep
          rw [hstop]
          exact ⟨_, SRunN.step hstep (SRunN.zero _)⟩
  intro j hjn hdig
  exact H (n - j) j rfl hjn hdig

theorem scan_number_loop_run (b o n : Nat) (m : Mem) (k : SCont) (i : Nat)
    (hn : n < 2 ^ 64) (hin : i < n)
    (hbuf : ∀ k', k' < n → ∃ c : UInt8, m.cell? b (o + k') = some (.byte c))
    (hdig : isDigitNat (byteOf m b o i)) :
    ∃ steps : Nat, SRunN
      ⟨scan_number_env b o n i, m, shippedProgram, .u64,
        .loop scan_number_cond scan_number_inc, scan_number_K k⟩ steps
      (.step ⟨scan_number_env b o n (scanStop (byteOf m b o) n i), m, shippedProgram,
        .u64, scan_number_ret, k⟩) := by
  have hcond : evalCond (scan_number_env b o n i) m scan_number_cond = .ok true := by
    rw [scan_number_eval_cond b o n i m hn (Nat.lt_trans hin hn) hbuf]
    simp [hin, hdig]
  obtain ⟨steps, hrun⟩ := scan_number_body_run b o n m k hn hbuf i hin hdig
  exact ⟨steps + 1, SRunN.step (SStep.loopEnter (SResume.loopTrue hcond)) hrun⟩

/-! ## The universal statement -/

set_option maxRecDepth 1000000 in
theorem scan_number_run_universal :
    ∀ (args : List Val) (m : Mem) (k : SCont), numberPre args m →
      ∃ (f : SFunc) (v : Val) (m' : Mem),
        shippedProgram.lookup "scan_number" = some f ∧
          numberPost args m v m' ∧ BodyRun shippedProgram f args m k v m' := by
  intro args m k hpre
  obtain ⟨b, o, n, i, rfl, hin, hn, hbuf, hdig⟩ := hpre
  have hj64 : i < 2 ^ 64 := Nat.lt_trans hin hn
  have hmax := scanStop_maximal (byteOf m b o) (Nat.le_of_lt hin)
  have he_le : scanStop (byteOf m b o) n i ≤ n := hmax.2.1
  have he_lt : scanStop (byteOf m b o) n i < 2 ^ 64 := Nat.lt_of_le_of_lt he_le hn
  obtain ⟨fn, hfn⟩ : ∃ g, shippedProgram.lookup "scan_number" = some g := ⟨_, rfl⟩
  have hparams : fn.params = scan_number_params := by
    have h : (shippedProgram.lookup "scan_number").map (fun f => f.params) =
        some scan_number_params := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hret : fn.ret = .u64 := by
    have h : (shippedProgram.lookup "scan_number").map (fun f => f.ret) = some .u64 := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have hbody : fn.body = scan_number_body := by
    have h : (shippedProgram.lookup "scan_number").map (fun f => f.body) =
        some scan_number_body := by decide
    rw [hfn] at h
    exact Option.some.inj h
  obtain ⟨steps, hrun⟩ := scan_number_loop_run b o n m k i hn hin hbuf hdig
  refine ⟨fn, .int (scanStop (byteOf m b o) n i : Int), m, hfn, ?_, ?_⟩
  · exact ⟨b, o, n, i, rfl, rfl, rfl, hmax⟩
  · have hseq : SRunN
        ⟨bindParams fn.params [.ptr b o, .int (n : Int), .int (i : Int)], m,
          shippedProgram, fn.ret, fn.body, k⟩ (steps + 1)
        (.step ⟨scan_number_env b o n (scanStop (byteOf m b o) n i), m, shippedProgram,
          fn.ret, .ret (some (.var "i" .u64)), k⟩) := by
      rw [hparams, hret, hbody]
      exact SRunN.step SStep.seqStep hrun
    have he : evalExpr (scan_number_env b o n (scanStop (byteOf m b o) n i)) m
        (.var "i" .u64) = .ok (.int (scanStop (byteOf m b o) n i : Int)) := by
      rw [Fragment.frag_evalExpr_var]
      simp [scan_number_env_i]
    exact BodyRun_of_ret_u64 hret rfl hseq he he_lt


end ScanNumberUniversal

/-- The universal `scan_string` run. -/
theorem scan_string_run_universal :
    ∀ (bs : List UInt8) (args : List Val) (m : Mem) (k : SCont),
      scanPre bs args m →
        ∃ (f : SFunc) (v : Val) (m' : Mem),
          shippedProgram.lookup "scan_string" = some f ∧
            scanPost bs args m v m' ∧ BodyRun shippedProgram f args m k v m' := by
  sorry

/-- The universal `rfc_number` run. -/
theorem rfc_number_run_universal :
    ∀ (bs : List UInt8) (args : List Val) (m : Mem) (k : SCont),
      rfcNumberPre bs args m →
        ∃ (f : SFunc) (v : Val) (m' : Mem),
          shippedProgram.lookup "rfc_number" = some f ∧
            rfcNumberPost bs args m v m' ∧ BodyRun shippedProgram f args m k v m' := by
  sorry

/-- The universal `scan_token` run. -/
theorem scan_token_run_universal :
    ∀ (args : List Val) (m : Mem) (k : SCont), scanTokenPre args m →
      ∃ (f : SFunc) (v : Val) (m' : Mem),
        shippedProgram.lookup "scan_token" = some f ∧
          scanTokenPost args m v m' ∧ BodyRun shippedProgram f args m k v m' := by
  sorry

/-- The universal `json_lex` run: the postcondition, the prepared tape at the
caller's record window, and the caller's continuation. -/
theorem json_lex_run_universal :
    ∀ (args : List Val) (m : Mem) (k : SCont), jsonLexPreTape args m →
      ∃ (f : SFunc) (v : Val) (m' : Mem) (db tb : Block) (do' to' : Offset)
        (n cap : Nat),
        args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
          shippedProgram.lookup "json_lex" = some f ∧
          jsonLexPost args m v m' ∧ jsonTapePre m' tb to' cap ∧
          BodyRun shippedProgram f args m k v m' := by
  sorry

section JsonMachineUniversal

/-! ## The emitted body of `json_machine` -/

/-- The loop test `k < count`. -/
def json_machine_cond : SExpr := .cmp .lt (.var "k" .u64) (.var "count" .u64)

/-- The record-word load `tape[2 + k]`. -/
def json_machine_load : SExpr :=
  .index (.var "tape" (.ptr .u64))
    (.arith .add (.num 2 .int) (.var "k" .u64) .u64) .u64

/-- The token tag `tape[2 + k] % 16`. -/
def json_machine_tag : SExpr := .arith .mod json_machine_load (.num 16 .int) .u64

/-- The top frame's state code `stk % 16`. -/
def json_machine_stkMod : SExpr :=
  .arith .mod (.var "stk" .u64) (.num 16 .int) .u64

/-- The table call. -/
def json_machine_call : SStmt :=
  .call "grammar_step" [json_machine_stkMod, json_machine_tag] (some ("w", .u64))

/-- The refusal test `w == 0`. -/
def json_machine_refuse : SStmt :=
  .ite (.cmp .eq (.var "w" .u64) (.num 0 .int)) (.ret (some (.num 1 .int))) .skip

/-- The packed stack with the top nibble cleared. -/
def json_machine_stkBase : SExpr :=
  .arith .sub (.var "stk" .u64) json_machine_stkMod .u64

/-- The action code `w % 4`. -/
def json_machine_wMod4 : SExpr :=
  .arith .mod (.var "w" .u64) (.num 4 .int) .u64

/-- The kind code `w / 4 % 16`. -/
def json_machine_wDiv4Mod16 : SExpr :=
  .arith .mod (.arith .div (.var "w" .u64) (.num 4 .int) .u64) (.num 16 .int) .u64

/-- The child code `w / 64 % 16`. -/
def json_machine_wDiv64Mod16 : SExpr :=
  .arith .mod (.arith .div (.var "w" .u64) (.num 64 .int) .u64) (.num 16 .int) .u64

/-- The cursor advance's right-hand side. -/
def json_machine_advanceExpr : SExpr := .arith .add (.var "k" .u64) (.num 1 .int) .u64

/-- The cursor advance `k = k + 1`. -/
def json_machine_advance : SStmt :=
  .assign (.var "k" .u64) json_machine_advanceExpr

/-- The replace branch's right-hand side. -/
def json_machine_replaceExpr : SExpr :=
  .arith .add json_machine_stkBase json_machine_wDiv4Mod16 .u64

/-- `stk = stk - stk % 16 + (w / 4) % 16`. -/
def json_machine_replace : SStmt :=
  .assign (.var "stk" .u64) json_machine_replaceExpr

/-- The push branch's right-hand side. -/
def json_machine_pushStkExpr : SExpr :=
  .arith .add
    (.arith .mul (.arith .add json_machine_stkBase json_machine_wDiv4Mod16 .u64)
      (.num 16 .int) .u64)
    json_machine_wDiv64Mod16 .u64

/-- `stk = (stk - stk % 16 + (w / 4) % 16) * 16 + (w / 64) % 16`. -/
def json_machine_pushStk : SStmt :=
  .assign (.var "stk" .u64) json_machine_pushStkExpr

/-- `sp = sp + 1`'s right-hand side. -/
def json_machine_pushSpExpr : SExpr := .arith .add (.var "sp" .u64) (.num 1 .int) .u64

/-- `sp = sp + 1`. -/
def json_machine_pushSp : SStmt :=
  .assign (.var "sp" .u64) json_machine_pushSpExpr

/-- `stk = stk / 16`'s right-hand side. -/
def json_machine_popStkExpr : SExpr := .arith .div (.var "stk" .u64) (.num 16 .int) .u64

/-- `stk = stk / 16`. -/
def json_machine_popStk : SStmt :=
  .assign (.var "stk" .u64) json_machine_popStkExpr

/-- `sp = sp - 1`'s right-hand side. -/
def json_machine_popSpExpr : SExpr := .arith .sub (.var "sp" .u64) (.num 1 .int) .u64

/-- `sp = sp - 1`. -/
def json_machine_popSp : SStmt :=
  .assign (.var "sp" .u64) json_machine_popSpExpr

/-- The action dispatch on `w % 4`. -/
def json_machine_dispatch : SStmt :=
  .ite (.cmp .eq json_machine_wMod4 (.num 1 .int)) json_machine_replace
    (.ite (.cmp .eq json_machine_wMod4 (.num 2 .int))
      (.ite (.cmp .lt (.var "sp" .u64) (.num 9 .int))
        (.seq json_machine_pushStk json_machine_pushSp)
        (.ret (some (.num 3 .int))))
      (.seq json_machine_popStk json_machine_popSp))

/-- One loop pass: the call, the refusal test, the dispatch and the advance. -/
def json_machine_loopBody : SStmt :=
  .seq json_machine_call (.seq json_machine_refuse (.seq json_machine_dispatch json_machine_advance))

/-- The exit test `sp == 1 && stk % 16 == 1`. -/
def json_machine_exitCond : SExpr :=
  SExpr.land (.cmp .eq (.var "sp" .u64) (.num 1 .int))
    (.cmp .eq json_machine_stkMod (.num 1 .int))

/-- `if (sp == 1 && stk % 16 == 1) return 0;`. -/
def json_machine_exitIte : SStmt :=
  .ite json_machine_exitCond (.ret (some (.num 0 .int))) .skip

/-- The final `return 1;`. -/
def json_machine_tailRet : SStmt := .ret (some (.num 1 .int))

/-- The emitted body of `json_machine`. -/
def json_machine_body : SStmt :=
  .seq (.decl "k" .u64 (.num 0 .int))
    (.seq (.decl "stk" .u64 (.num 0 .int))
      (.seq (.decl "sp" .u64 (.num 1 .int))
        (.seq (.decl "w" .u64 (.num 0 .int))
          (.seq (.loop json_machine_cond json_machine_loopBody)
            (.seq json_machine_exitIte json_machine_tailRet)))))

example : bodyOf shippedProgram "json_machine" = json_machine_body := by rfl

/-! ## Conversions and integer facts -/

theorem json_machine_cast_u64 (x : Int) (h0 : 0 ≤ x) (h64 : x < 2 ^ 64) :
    castVal STy.u64 STy.u64 (.int x) = .ok (.int x) := by
  have hpow : (2 : Int) ^ 64 = 18446744073709551616 := by decide
  have h64' : x < 18446744073709551616 := by rw [← hpow]; exact h64
  have h1 : x % 18446744073709551616 = x := Int.emod_eq_of_lt h0 h64'
  simp [castVal, STy.target, Val.cast, Ty.isInteger, Ty.interpret, Ty.isSigned, Ty.bitWidth,
    Val.normalize, hpow, h1]

theorem json_machine_cast_int_u64 (x : Int) (h0 : 0 ≤ x) (h2 : x < 2 ^ 31) :
    castVal STy.int STy.u64 (.int x) = .ok (.int x) := by
  have hpow : (2 : Int) ^ 64 = 18446744073709551616 := by decide
  have hpow32 : (2 : Int) ^ 32 = 4294967296 := by decide
  have hpow31 : (2 : Int) ^ 31 = 2147483648 := by decide
  have h1 : x % 4294967296 = x := Int.emod_eq_of_lt h0 (by omega)
  have h2' : x < 2147483648 := by rw [← hpow31]; exact h2
  have h3 : x % 18446744073709551616 = x := Int.emod_eq_of_lt h0 (by omega)
  simp [castVal, STy.target, Val.cast, Ty.isInteger, Ty.interpret, Ty.isSigned, Ty.bitWidth,
    Val.normalize, Val.signedValue, hpow, hpow32, hpow31, h1, h2', h3]

theorem json_machine_nat_int_lt {a : Nat} (h : a < 2 ^ 64) : (a : Int) < 2 ^ 64 := by
  have h2 : ((2 : Nat) ^ 64 : Int) = (2 : Int) ^ 64 := by decide
  have h' : (a : Int) < ((2 : Nat) ^ 64 : Int) := Int.ofNat_lt.mpr h
  rwa [h2] at h'

theorem json_machine_nat_int_nonneg (a : Nat) : (0 : Int) ≤ (a : Int) :=
  Int.natCast_nonneg a

theorem json_machine_int_add (a b : Nat) : ((a : Int) + (b : Int)) = ((a + b : Nat) : Int) :=
  (Int.natCast_add a b).symm

theorem json_machine_int_mul (a b : Nat) : ((a : Int) * (b : Int)) = ((a * b : Nat) : Int) :=
  Int.natCast_mul a b

theorem json_machine_int_sub {a b : Nat} (h : b ≤ a) :
    ((a : Int) - (b : Int)) = ((a - b : Nat) : Int) :=
  (Int.ofNat_sub h).symm

theorem json_machine_int_add_one (a : Nat) : ((a : Int) + 1) = ((a + 1 : Nat) : Int) :=
  (Int.natCast_add a 1).symm

theorem json_machine_nat_mod {a : Nat} (h : a < 2 ^ 64) :
    ((a : Int)) % ((2 : Int) ^ 64) = (a : Int) :=
  Int.emod_eq_of_lt (Int.natCast_nonneg a) (json_machine_nat_int_lt h)

/-! ## `Val.arith` at `u64` on canonical naturals -/

theorem json_machine_val_add (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Val.arith Ty.u64 .add (.int (a : Int)) (.int (b : Int)) =
      .ok (.int (((a : Int) + (b : Int)) % (2 : Int) ^ 64)) := by
  have ha' := interpret_u64_of_lt (x := a) ha
  have hb' := interpret_u64_of_lt (x := b) hb
  simp only [Val.arith, Ty.isSigned, Bool.false_eq_true, Val.ofSigned, Ty.bitWidth]
  rw [ha', hb']
  simp [Val.normalize]

theorem json_machine_val_sub (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Val.arith Ty.u64 .sub (.int (a : Int)) (.int (b : Int)) =
      .ok (.int (((a : Int) - (b : Int)) % (2 : Int) ^ 64)) := by
  have ha' := interpret_u64_of_lt (x := a) ha
  have hb' := interpret_u64_of_lt (x := b) hb
  simp only [Val.arith, Ty.isSigned, Bool.false_eq_true, Val.ofSigned, Ty.bitWidth]
  rw [ha', hb']
  simp [Val.normalize]

theorem json_machine_val_mul (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Val.arith Ty.u64 .mul (.int (a : Int)) (.int (b : Int)) =
      .ok (.int (((a : Int) * (b : Int)) % (2 : Int) ^ 64)) := by
  have ha' := interpret_u64_of_lt (x := a) ha
  have hb' := interpret_u64_of_lt (x := b) hb
  simp only [Val.arith, Ty.isSigned, Bool.false_eq_true, Val.ofSigned, Ty.bitWidth]
  rw [ha', hb']
  simp [Val.normalize]

theorem json_machine_val_div (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hbne : b ≠ 0) :
    Val.arith Ty.u64 .div (.int (a : Int)) (.int (b : Int)) =
      .ok (.int (((a : Int) / (b : Int)) % (2 : Int) ^ 64)) := by
  have ha' := interpret_u64_of_lt (x := a) ha
  have hb' := interpret_u64_of_lt (x := b) hb
  have hbne' : ((b : Int)) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.pos_of_ne_zero hbne))
  simp only [Val.arith, Ty.isSigned, Bool.false_eq_true, Val.ofSigned, Ty.bitWidth]
  rw [ha', hb', if_neg hbne', if_neg (by simp), Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg a)]
  simp [Val.normalize]

theorem json_machine_val_mod (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hbne : b ≠ 0) :
    Val.arith Ty.u64 .mod (.int (a : Int)) (.int (b : Int)) =
      .ok (.int (((a : Int) % (b : Int)) % (2 : Int) ^ 64)) := by
  have ha' := interpret_u64_of_lt (x := a) ha
  have hb' := interpret_u64_of_lt (x := b) hb
  have hbne' : ((b : Int)) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.pos_of_ne_zero hbne))
  simp only [Val.arith, Ty.isSigned, Bool.false_eq_true, Val.ofSigned, Ty.bitWidth]
  rw [ha', hb', if_neg hbne', if_neg (by simp), Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg a)]
  simp [Val.normalize]

/-! ## Expression evaluation at the machine's environment -/

theorem json_machine_eval_var (env : Env) (m : Mem) (x : VarName) (t : STy) (v : Val)
    (h : env x = some v) : evalExpr env m (.var x t) = .ok v := by
  rw [Fragment.frag_evalExpr_var, h]

theorem json_machine_eval_num (env : Env) (m : Mem) (c : Nat) :
    evalExpr env m (.num c .int) = .ok (.int (c : Int)) := rfl

theorem json_machine_mod_nat {a : Nat} (h : a < 2 ^ 64) :
    ((a : Int)) % ((2 : Int) ^ 64) = (a : Int) := json_machine_nat_mod h

theorem json_machine_cast_int_u64_nat (c : Nat) (hc : c < 2 ^ 31) :
    castVal STy.int STy.u64 (.int ((c : Nat) : Int)) = .ok (.int ((c : Nat) : Int)) :=
  json_machine_cast_int_u64 ((c : Nat) : Int) (json_machine_nat_int_nonneg c) (by exact_mod_cast hc)

theorem json_machine_usualConversion_u64_u64 :
    STy.usualConversion STy.u64 STy.u64 = some STy.u64 := by decide

theorem json_machine_usualConversion_u64_int :
    STy.usualConversion STy.u64 STy.int = some STy.u64 := by decide

theorem json_machine_eval_truthy_ite (b : Bool) :
    Val.truthy (.int (if b then 1 else 0)) = .ok b := by
  cases b <;> rfl

theorem json_machine_compare_eq (x y : Int) :
    Val.compare Ty.u64 .eq (.int x) (.int y) = .ok (.int (if decide (x = y) then 1 else 0)) := by
  simp [Val.compare]

theorem json_machine_compare_lt (x y : Int) (hx : Ty.interpret Ty.u64 x = x)
    (hy : Ty.interpret Ty.u64 y = y) :
    Val.compare Ty.u64 .lt (.int x) (.int y) = .ok (.int (if decide (x < y) then 1 else 0)) := by
  simp [Val.compare, hx, hy]

/-- `k < count` reads off the naturals. -/
theorem json_machine_eval_cond (env : Env) (m : Mem) (k n : Nat)
    (hk : env "k" = some (.int (k : Int))) (hn : env "count" = some (.int (n : Int)))
    (hk64 : k < 2 ^ 64) (hn64 : n < 2 ^ 64) :
    evalCond env m json_machine_cond = .ok (decide (k < n)) := by
  have hkE := json_machine_eval_var env m "k" .u64 (.int (k : Int)) hk
  have hnE := json_machine_eval_var env m "count" .u64 (.int (n : Int)) hn
  have hca := json_machine_cast_u64 (k : Int) (json_machine_nat_int_nonneg k) (json_machine_nat_int_lt hk64)
  have hcb := json_machine_cast_u64 (n : Int) (json_machine_nat_int_nonneg n) (json_machine_nat_int_lt hn64)
  unfold evalCond
  rw [json_machine_cond,
    Fragment.frag_evalExpr_cmp (a := .var "k" .u64) (b := .var "count" .u64) (tc := STy.u64)
      (by decide) hkE hnE]
  simp only [SExpr.ty]
  rw [hca, hcb]
  simp only [cmpOpToVal, STy.target]
  rw [json_machine_compare_lt (k : Int) (n : Int) (interpret_u64_of_lt hk64)
    (interpret_u64_of_lt hn64)]
  dsimp only
  rw [json_machine_eval_truthy_ite]
  have hcast : ((k : Int) < (n : Int)) ↔ k < n := by
    constructor <;> intro h <;> exact_mod_cast h
  simp [hcast]

/-- `x == c` reads off a natural equal to `c`. -/
theorem json_machine_eval_eq (env : Env) (m : Mem) (x : VarName) (v c : Nat)
    (hx : env x = some (.int (v : Int))) (hv64 : v < 2 ^ 64) (hc31 : c < 2 ^ 31) :
    evalCond env m (.cmp .eq (.var x .u64) (.num c .int)) = .ok (decide (v = c)) := by
  have hxE := json_machine_eval_var env m x .u64 (.int (v : Int)) hx
  have hcE := json_machine_eval_num env m c
  have hca := json_machine_cast_u64 (v : Int) (json_machine_nat_int_nonneg v) (json_machine_nat_int_lt hv64)
  have hcb := json_machine_cast_int_u64_nat c hc31
  unfold evalCond
  rw [Fragment.frag_evalExpr_cmp (a := .var x .u64) (b := .num c .int) (tc := STy.u64)
    json_machine_usualConversion_u64_int hxE hcE]
  simp only [SExpr.ty]
  rw [hca, hcb]
  simp only [cmpOpToVal, STy.target]
  rw [json_machine_compare_eq (v : Int) (c : Int)]
  dsimp only
  rw [json_machine_eval_truthy_ite]
  have hcast : ((v : Int) = (c : Int)) ↔ v = c := by
    constructor <;> intro h <;> exact_mod_cast h
  simp [hcast]

/-- `sp < 9` reads off the frame counter. -/
theorem json_machine_eval_lt_nine (env : Env) (m : Mem) (sp : Nat)
    (hsp : env "sp" = some (.int (sp : Int))) (hsp64 : sp < 2 ^ 64) :
    evalCond env m (.cmp .lt (.var "sp" .u64) (.num 9 .int)) = .ok (decide (sp < 9)) := by
  have hspE := json_machine_eval_var env m "sp" .u64 (.int (sp : Int)) hsp
  have hcE := json_machine_eval_num env m 9
  have hca := json_machine_cast_u64 (sp : Int) (json_machine_nat_int_nonneg sp) (json_machine_nat_int_lt hsp64)
  have hcb := json_machine_cast_int_u64_nat 9 (by decide)
  unfold evalCond
  rw [Fragment.frag_evalExpr_cmp (a := .var "sp" .u64) (b := .num 9 .int) (tc := STy.u64)
    json_machine_usualConversion_u64_int hspE hcE]
  simp only [SExpr.ty]
  rw [hca, hcb]
  simp only [cmpOpToVal, STy.target]
  rw [json_machine_compare_lt (sp : Int) ((9 : Nat) : Int) (interpret_u64_of_lt hsp64)
    (interpret_u64_of_lt (x := 9) (by decide))]
  dsimp only
  rw [json_machine_eval_truthy_ite]
  have hcast : ((sp : Int) < 9) ↔ sp < 9 := by
    constructor <;> intro h <;> exact_mod_cast h
  simp [hcast]

/-! ## Arithmetic expressions -/

/-- A `u64`-typed variable's value. -/
theorem json_machine_eval_var_u64 (env : Env) (m : Mem) (x : VarName) (v : Nat)
    (h : env x = some (.int (v : Int))) :
    evalExpr env m (.var x .u64) = .ok (.int (v : Int)) :=
  json_machine_eval_var env m x .u64 (.int (v : Int)) h

theorem json_machine_ptrAdd_u64 {m : Mem} {blk : Alloc} {b : Block} {o j : Nat}
    (hblk : m.blocks b = some blk) (hin : o + j * 8 ≤ blk.size) :
    m.ptrAdd (.ptr b o) ((j : Int) * 8) = .ok (.ptr b (o + j * 8)) := by
  have hoff : ((o : Int) + (j : Int) * 8) = ((o + j * 8 : Nat) : Int) := by
    have hmul : (j : Int) * 8 = ((j * 8 : Nat) : Int) := by
      rw [show (8 : Int) = ((8 : Nat) : Int) from rfl, ← Int.natCast_mul]
    rw [hmul, ← Int.natCast_add]
  have h0 : ¬ (((o + j * 8 : Nat) : Int) < 0) := by
    have h := json_machine_nat_int_nonneg (o + j * 8)
    omega
  have htoNat : (((o + j * 8 : Nat) : Int)).toNat = o + j * 8 :=
    Int.toNat_natCast (o + j * 8)
  dsimp only [Mem.ptrAdd]
  rw [hoff, if_neg h0, hblk]
  dsimp only
  rw [htoNat, if_pos hin]

/-- `stk % 16` evaluates to the top frame's state code. -/
theorem json_machine_eval_stkMod (env : Env) (m : Mem) (V : Nat)
    (hS : env "stk" = some (.int (V : Int))) (hV : V < 2 ^ 64) :
    evalExpr env m json_machine_stkMod = .ok (.int ((V % 16 : Nat) : Int)) := by
  have hv := json_machine_eval_var_u64 env m "stk" V hS
  have hn := json_machine_eval_num env m 16
  have hca := json_machine_cast_u64 (V : Int) (json_machine_nat_int_nonneg V) (json_machine_nat_int_lt hV)
  have hcb := json_machine_cast_int_u64_nat 16 (by decide)
  rw [json_machine_stkMod,
    Fragment.frag_evalExpr_arith (a := .var "stk" .u64) (b := .num 16 .int) (op := .mod)
      (t := STy.u64) hv hn]
  simp only [SExpr.ty]
  rw [hca, hcb]
  simp only [arithOpToVal, STy.target]
  rw [json_machine_val_mod V 16 hV (by decide) (by decide), ← Int.natCast_emod,
    json_machine_nat_mod (by omega)]

/-- `x / c` for a canonical counter. -/
theorem json_machine_eval_var_div (env : Env) (m : Mem) (x : VarName) (v c : Nat)
    (h : env x = some (.int (v : Int))) (hv : v < 2 ^ 64) (hc31 : c < 2 ^ 31)
    (hcne : c ≠ 0) :
    evalExpr env m (.arith .div (.var x .u64) (.num c .int) .u64) =
      .ok (.int ((v / c : Nat) : Int)) := by
  have hvE := json_machine_eval_var_u64 env m x v h
  have hcE := json_machine_eval_num env m c
  have hca := json_machine_cast_u64 (v : Int) (json_machine_nat_int_nonneg v) (json_machine_nat_int_lt hv)
  have hcb := json_machine_cast_int_u64_nat c hc31
  rw [Fragment.frag_evalExpr_arith (a := .var x .u64) (b := .num c .int) (op := .div)
    (t := STy.u64) hvE hcE]
  simp only [SExpr.ty]
  rw [hca, hcb]
  simp only [arithOpToVal, STy.target]
  rw [json_machine_val_div v c hv (by omega) hcne, ← Int.natCast_ediv,
    json_machine_nat_mod (Nat.lt_of_le_of_lt (Nat.div_le_self v c) hv)]

/-- `w / 4 % 16`. -/
theorem json_machine_eval_wDiv4Mod16 (env : Env) (m : Mem) (w : Nat)
    (hW : env "w" = some (.int (w : Int))) (hw : w < 2 ^ 64) :
    evalExpr env m json_machine_wDiv4Mod16 = .ok (.int ((w / 4 % 16 : Nat) : Int)) := by
  have hd := json_machine_eval_var_div env m "w" w 4 hW hw (by decide) (by decide)
  have hn := json_machine_eval_num env m 16
  have hca := json_machine_cast_u64 ((w / 4 : Nat) : Int) (json_machine_nat_int_nonneg _)
    (json_machine_nat_int_lt (by omega))
  have hcb := json_machine_cast_int_u64_nat 16 (by decide)
  rw [json_machine_wDiv4Mod16,
    Fragment.frag_evalExpr_arith (a := .arith .div (.var "w" .u64) (.num 4 .int) .u64)
      (b := .num 16 .int) (op := .mod) (t := STy.u64) hd hn]
  simp only [SExpr.ty]
  rw [hca, hcb]
  simp only [arithOpToVal, STy.target]
  rw [json_machine_val_mod (w / 4) 16 (by omega) (by decide) (by decide),
    ← Int.natCast_emod, json_machine_nat_mod (by omega)]

/-- `w / 64 % 16`. -/
theorem json_machine_eval_wDiv64Mod16 (env : Env) (m : Mem) (w : Nat)
    (hW : env "w" = some (.int (w : Int))) (hw : w < 2 ^ 64) :
    evalExpr env m json_machine_wDiv64Mod16 = .ok (.int ((w / 64 % 16 : Nat) : Int)) := by
  have hd := json_machine_eval_var_div env m "w" w 64 hW hw (by decide) (by decide)
  have hn := json_machine_eval_num env m 16
  have hca := json_machine_cast_u64 ((w / 64 : Nat) : Int) (json_machine_nat_int_nonneg _)
    (json_machine_nat_int_lt (by omega))
  have hcb := json_machine_cast_int_u64_nat 16 (by decide)
  rw [json_machine_wDiv64Mod16,
    Fragment.frag_evalExpr_arith (a := .arith .div (.var "w" .u64) (.num 64 .int) .u64)
      (b := .num 16 .int) (op := .mod) (t := STy.u64) hd hn]
  simp only [SExpr.ty]
  rw [hca, hcb]
  simp only [arithOpToVal, STy.target]
  rw [json_machine_val_mod (w / 64) 16 (by omega) (by decide) (by decide),
    ← Int.natCast_emod, json_machine_nat_mod (by omega)]

/-- `stk - stk % 16`. -/
theorem json_machine_eval_stkBase (env : Env) (m : Mem) (V : Nat)
    (hS : env "stk" = some (.int (V : Int))) (hV : V < 2 ^ 64) :
    evalExpr env m json_machine_stkBase = .ok (.int ((V - V % 16 : Nat) : Int)) := by
  have hv := json_machine_eval_var_u64 env m "stk" V hS
  have hm := json_machine_eval_stkMod env m V hS hV
  have hca := json_machine_cast_u64 (V : Int) (json_machine_nat_int_nonneg V) (json_machine_nat_int_lt hV)
  have hcb := json_machine_cast_u64 ((V % 16 : Nat) : Int) (json_machine_nat_int_nonneg _) (json_machine_nat_int_lt (by omega))
  rw [json_machine_stkBase,
    Fragment.frag_evalExpr_arith (a := .var "stk" .u64) (b := json_machine_stkMod) (op := .sub)
      (t := STy.u64) hv hm]
  simp only [SExpr.ty, json_machine_stkMod]
  rw [hca, hcb]
  simp only [arithOpToVal, STy.target]
  rw [json_machine_val_sub V (V % 16) hV (by omega), json_machine_int_sub (Nat.mod_le V 16),
    json_machine_nat_mod (by omega)]

/-- `2 + k` as the record index. -/
theorem json_machine_eval_two_add_k (env : Env) (m : Mem) (k : Nat)
    (hK : env "k" = some (.int (k : Int))) (hk2 : k + 2 < 2 ^ 64) :
    evalExpr env m (.arith .add (.num 2 .int) (.var "k" .u64) .u64) =
      .ok (.int ((2 + k : Nat) : Int)) := by
  have hn := json_machine_eval_num env m 2
  have hk := json_machine_eval_var_u64 env m "k" k hK
  have hca := json_machine_cast_int_u64_nat 2 (by decide)
  have hcb := json_machine_cast_u64 (k : Int) (json_machine_nat_int_nonneg k) (json_machine_nat_int_lt (by omega))
  rw [Fragment.frag_evalExpr_arith (a := .num 2 .int) (b := .var "k" .u64) (op := .add)
    (t := STy.u64) hn hk]
  simp only [SExpr.ty]
  rw [hca, hcb]
  simp only [arithOpToVal, STy.target]
  rw [json_machine_val_add 2 k (by decide) (by omega), json_machine_int_add,
    json_machine_nat_mod (by omega)]

/-- `x + 1` for a counter. -/
theorem json_machine_eval_var_add_one (env : Env) (m : Mem) (x : VarName) (v : Nat)
    (h : env x = some (.int (v : Int))) (hv : v + 1 < 2 ^ 64) :
    evalExpr env m (.arith .add (.var x .u64) (.num 1 .int) .u64) =
      .ok (.int ((v + 1 : Nat) : Int)) := by
  have hvE := json_machine_eval_var_u64 env m x v h
  have hcE := json_machine_eval_num env m 1
  have hca := json_machine_cast_u64 (v : Int) (json_machine_nat_int_nonneg v) (json_machine_nat_int_lt (by omega))
  have hcb := json_machine_cast_int_u64_nat 1 (by decide)
  rw [Fragment.frag_evalExpr_arith (a := .var x .u64) (b := .num 1 .int) (op := .add)
    (t := STy.u64) hvE hcE]
  simp only [SExpr.ty]
  rw [hca, hcb]
  simp only [arithOpToVal, STy.target]
  rw [json_machine_val_add v 1 (by omega) (by decide), json_machine_int_add,
    json_machine_nat_mod hv]

/-- `x - 1` for a counter. -/
theorem json_machine_eval_var_sub_one (env : Env) (m : Mem) (x : VarName) (v : Nat)
    (h : env x = some (.int (v : Int))) (hv0 : 1 ≤ v) (hv : v < 2 ^ 64) :
    evalExpr env m (.arith .sub (.var x .u64) (.num 1 .int) .u64) =
      .ok (.int ((v - 1 : Nat) : Int)) := by
  have hvE := json_machine_eval_var_u64 env m x v h
  have hcE := json_machine_eval_num env m 1
  have hca := json_machine_cast_u64 (v : Int) (json_machine_nat_int_nonneg v) (json_machine_nat_int_lt hv)
  have hcb := json_machine_cast_int_u64_nat 1 (by decide)
  rw [Fragment.frag_evalExpr_arith (a := .var x .u64) (b := .num 1 .int) (op := .sub)
    (t := STy.u64) hvE hcE]
  simp only [SExpr.ty]
  rw [hca, hcb]
  simp only [arithOpToVal, STy.target]
  rw [json_machine_val_sub v 1 (by omega) (by decide), json_machine_int_sub hv0,
    json_machine_nat_mod (by omega)]

/-- `x / 16`. -/
theorem json_machine_eval_var_div16 (env : Env) (m : Mem) (x : VarName) (v : Nat)
    (h : env x = some (.int (v : Int))) (hv : v < 2 ^ 64) :
    evalExpr env m (.arith .div (.var x .u64) (.num 16 .int) .u64) =
      .ok (.int ((v / 16 : Nat) : Int)) :=
  json_machine_eval_var_div env m x v 16 h hv (by decide) (by decide)

/-- `tape[2 + k]` reads the token's packed record word. -/
theorem json_machine_eval_load (env : Env) (m : Mem) (tb : Block) (to' : Offset)
    (toks : List Json.Token) (k : Nat) (tk : Json.Token)
    (hT : env "tape" = some (.ptr tb to')) (hK : env "k" = some (.int (k : Int)))
    (hrec : tapeRecords m tb (to' + 16) toks) (hget : toks.get? k = some tk)
    (hk2 : k + 2 < 2 ^ 64) :
    evalExpr env m json_machine_load = .ok (.int (encodeRecord tk.kind tk.start tk.stop : Int)) := by
  have hload := hrec k tk hget
  obtain ⟨blk, hblk, hin⟩ := load_block_bounds hload
  have hin8 : to' + 16 + 8 * k + 8 ≤ blk.size := by simpa [Chunk.size] using hin
  have hidx := json_machine_eval_two_add_k env m k hK hk2
  have htapeE := json_machine_eval_var env m "tape" (.ptr .u64) (.ptr tb to') hT
  have h2k : 2 + k < 2 ^ 64 := by rw [Nat.add_comm]; exact hk2
  have hin' : to' + (2 + k) * 8 ≤ blk.size := by
    have h1 : to' + 16 + 8 * k ≤ blk.size := Nat.le_trans (Nat.le_add_right _ 8) hin8
    rw [show (2 + k) * 8 = 16 + 8 * k by rw [Nat.add_mul, Nat.mul_comm k 8], ← Nat.add_assoc]
    exact h1
  have hptr : m.ptrAdd (.ptr tb to')
      (Ty.interpret Ty.u64 ((2 + k : Nat) : Int) * (Ty.sizeOf Ty.u64 : Int)) =
        .ok (.ptr tb (to' + (2 + k) * 8)) := by
    have hint : Ty.interpret Ty.u64 ((2 + k : Nat) : Int) = ((2 + k : Nat) : Int) :=
      interpret_u64_of_lt h2k
    have hsize : Ty.sizeOf Ty.u64 = 8 := rfl
    rw [hint, hsize]
    exact json_machine_ptrAdd_u64 hblk hin'
  rw [json_machine_load,
    Fragment.frag_evalExpr_index (a := .var "tape" (.ptr .u64))
      (i := .arith .add (.num 2 .int) (.var "k" .u64) .u64) (t := STy.u64) htapeE hidx]
  simp only [SExpr.ty, Chunk.ofTy?, STy.target]
  rw [hptr]
  dsimp only
  have haddr : to' + (2 + k) * 8 = to' + 16 + 8 * k := by
    rw [show (2 + k) * 8 = 16 + 8 * k by rw [Nat.add_mul, Nat.mul_comm k 8],
      Nat.add_assoc]
  rw [haddr]
  exact hload

/-- `tape[2 + k] % 16` is the token's kind tag. -/
theorem json_machine_eval_tag (env : Env) (m : Mem) (tb : Block) (to' : Offset)
    (toks : List Json.Token) (k : Nat) (tk : Json.Token)
    (hT : env "tape" = some (.ptr tb to')) (hK : env "k" = some (.int (k : Int)))
    (hrec : tapeRecords m tb (to' + 16) toks) (hget : toks.get? k = some tk)
    (hk2 : k + 2 < 2 ^ 64) :
    evalExpr env m json_machine_tag = .ok (.int (kindTag tk.kind : Int)) := by
  have hld := json_machine_eval_load env m tb to' toks k tk hT hK hrec hget hk2
  have hcan := jsonMachineAux_load_u64_range (hrec k tk hget)
  have hn := json_machine_eval_num env m 16
  have hca := json_machine_cast_u64 _ hcan.1 hcan.2
  have hcb := json_machine_cast_int_u64_nat 16 (by decide)
  rw [json_machine_tag,
    Fragment.frag_evalExpr_arith (a := json_machine_load) (b := .num 16 .int) (op := .mod)
      (t := STy.u64) hld hn]
  simp only [SExpr.ty, json_machine_load]
  rw [hca, hcb]
  simp only [arithOpToVal, STy.target]
  rw [json_machine_val_mod (encodeRecord tk.kind tk.start tk.stop) 16 (by omega) (by decide)
      (by decide),
    ← Int.natCast_emod, json_machine_nat_mod (by omega), encodeRecord_mod]

/-- The replace assignment's value. -/
theorem json_machine_eval_replace (env : Env) (m : Mem) (s t : GState) (tl : List GState)
    {a n c : Nat}
    (hstk : env "stk" = some (.int ((jsonMachineAux_encStack (s :: tl) : Nat) : Int)))
    (hw : env "w" = some (.int ((packTrans a n c : Nat) : Int)))
    (ha : a < 4) (hn : n < 16) (ht : stateCode t = n)
    (hlen : tl.length + 1 ≤ 9) (hw64 : packTrans a n c < 2 ^ 64) :
    evalExpr env m json_machine_replaceExpr =
      .ok (.int ((jsonMachineAux_encStack (t :: tl) : Nat) : Int)) := by
  let V := jsonMachineAux_encStack (s :: tl)
  have hV : V < 2 ^ 64 := jsonMachineAux_encStack_lt (s :: tl) (by simpa using hlen)
  have hb : evalExpr env m json_machine_stkBase = .ok (.int ((V - V % 16 : Nat) : Int)) :=
    json_machine_eval_stkBase env m V hstk hV
  have hd4 := json_machine_eval_wDiv4Mod16 env m (packTrans a n c) hw hw64
  have hVb : V - V % 16 < 2 ^ 64 := by omega
  have hw4 : packTrans a n c / 4 % 16 < 2 ^ 64 := by omega
  have hca := json_machine_cast_u64 ((V - V % 16 : Nat) : Int) (json_machine_nat_int_nonneg _)
    (json_machine_nat_int_lt hVb)
  have hcb := json_machine_cast_u64 (((packTrans a n c / 4 % 16 : Nat)) : Int)
    (json_machine_nat_int_nonneg _) (json_machine_nat_int_lt hw4)
  rw [json_machine_replaceExpr,
    Fragment.frag_evalExpr_arith (a := json_machine_stkBase) (b := json_machine_wDiv4Mod16) (op := .add)
      (t := STy.u64) hb hd4]
  simp only [SExpr.ty, json_machine_stkBase, json_machine_wDiv4Mod16]
  rw [hca, hcb]
  simp only [arithOpToVal, STy.target]
  rw [json_machine_val_add (V - V % 16) (packTrans a n c / 4 % 16) hVb hw4,
    json_machine_int_add, json_machine_nat_mod (by omega),
    jsonMachineAux_packTrans_div4_mod16 a n c ha hn, ← ht]
  dsimp only [V]
  rw [jsonMachineAux_encStack_replace s tl t]

/-- `a * 16` for a `u64`-typed expression. -/
theorem json_machine_eval_mul_sixteen (env : Env) (m : Mem) (a : SExpr) (X : Nat)
    (ha : evalExpr env m a = .ok (.int (X : Int))) (hty : a.ty = STy.u64)
    (hX : X * 16 < 2 ^ 64) :
    evalExpr env m (.arith .mul a (.num 16 .int) .u64) = .ok (.int ((X * 16 : Nat) : Int)) := by
  have hn := json_machine_eval_num env m 16
  have hca := json_machine_cast_u64 (X : Int) (json_machine_nat_int_nonneg X) (json_machine_nat_int_lt (by omega))
  have hcb := json_machine_cast_int_u64_nat 16 (by decide)
  rw [Fragment.frag_evalExpr_arith (a := a) (b := .num 16 .int) (op := .mul) (t := STy.u64) ha hn]
  rw [hty]
  simp only [SExpr.ty]
  rw [hca, hcb]
  simp only [arithOpToVal, STy.target]
  rw [json_machine_val_mul X 16 (by omega) (by decide), json_machine_int_mul, json_machine_nat_mod hX]

/-- The push branch's packed stack. -/
theorem json_machine_eval_pushStk (env : Env) (m : Mem) (s t ch : GState) (tl : List GState)
    {n c : Nat}
    (hstk : env "stk" = some (.int ((jsonMachineAux_encStack (s :: tl) : Nat) : Int)))
    (hw : env "w" = some (.int ((packTrans 2 n c : Nat) : Int)))
    (hn : n < 16) (hc : c < 16) (ht : stateCode t = n) (hch : stateCode ch = c)
    (hlen : tl.length + 1 ≤ 8) (hw64 : packTrans 2 n c < 2 ^ 64) :
    evalExpr env m json_machine_pushStkExpr =
      .ok (.int ((jsonMachineAux_encStack (ch :: t :: tl) : Nat) : Int)) := by
  let V := jsonMachineAux_encStack (s :: tl)
  have hlen9 : tl.length + 1 ≤ 9 := by omega
  have hV : V < 2 ^ 64 := jsonMachineAux_encStack_lt (s :: tl) (by simpa using hlen9)
  have hb : evalExpr env m json_machine_stkBase = .ok (.int ((V - V % 16 : Nat) : Int)) :=
    json_machine_eval_stkBase env m V hstk hV
  have hd4 := json_machine_eval_wDiv4Mod16 env m (packTrans 2 n c) hw hw64
  have hVb : V - V % 16 < 2 ^ 64 := by omega
  have hw4 : packTrans 2 n c / 4 % 16 < 2 ^ 64 := by omega
  have hT : V - V % 16 + packTrans 2 n c / 4 % 16 < 2 ^ 64 := by
    have h1 : V - V % 16 ≤ V := Nat.sub_le _ _
    have h2 : packTrans 2 n c / 4 % 16 < 16 := by omega
    omega
  have hinner : V - V % 16 + packTrans 2 n c / 4 % 16 = jsonMachineAux_encStack (t :: tl) := by
    rw [jsonMachineAux_packTrans_div4_mod16 2 n c (by decide) hn, ← ht]
    dsimp only [V]
    exact jsonMachineAux_encStack_replace s tl t
  have hT64 : jsonMachineAux_encStack (t :: tl) * 16 < 2 ^ 64 := by
    have hs : jsonMachineAux_encStack (t :: tl) < 68719476736 :=
      jsonMachineAux_encStack_lt_small (t :: tl) (by simpa using (by omega : tl.length + 1 ≤ 9))
    omega
  have hT64' : (V - V % 16 + packTrans 2 n c / 4 % 16) * 16 < 2 ^ 64 := by
    rw [hinner]; exact hT64
  have hadd : evalExpr env m
      (.arith .add json_machine_stkBase json_machine_wDiv4Mod16 .u64) =
      .ok (.int ((V - V % 16 + packTrans 2 n c / 4 % 16 : Nat) : Int)) := by
    have hca2 := json_machine_cast_u64 ((V - V % 16 : Nat) : Int) (json_machine_nat_int_nonneg _)
      (json_machine_nat_int_lt hVb)
    have hcb2 := json_machine_cast_u64 (((packTrans 2 n c / 4 % 16 : Nat)) : Int)
      (json_machine_nat_int_nonneg _) (json_machine_nat_int_lt hw4)
    rw [Fragment.frag_evalExpr_arith (a := json_machine_stkBase) (b := json_machine_wDiv4Mod16)
      (op := .add) (t := STy.u64) hb hd4]
    simp only [SExpr.ty, json_machine_stkBase, json_machine_wDiv4Mod16]
    rw [hca2, hcb2]
    simp only [arithOpToVal, STy.target]
    rw [json_machine_val_add (V - V % 16) (packTrans 2 n c / 4 % 16) hVb hw4,
      json_machine_int_add, json_machine_nat_mod hT]
  have hmul := json_machine_eval_mul_sixteen env m _ (V - V % 16 + packTrans 2 n c / 4 % 16)
    hadd (hty := rfl) hT64'
  have hd64 := json_machine_eval_wDiv64Mod16 env m (packTrans 2 n c) hw hw64
  have hca := json_machine_cast_u64 (((V - V % 16 + packTrans 2 n c / 4 % 16) * 16 : Nat) : Int)
    (json_machine_nat_int_nonneg _) (json_machine_nat_int_lt hT64')
  have hcb := json_machine_cast_u64 ((packTrans 2 n c / 64 % 16 : Nat) : Int)
    (json_machine_nat_int_nonneg _) (json_machine_nat_int_lt (by omega))
  rw [json_machine_pushStkExpr,
    Fragment.frag_evalExpr_arith
      (a := .arith .mul (.arith .add json_machine_stkBase json_machine_wDiv4Mod16 .u64) (.num 16 .int) .u64)
      (b := json_machine_wDiv64Mod16) (op := .add) (t := STy.u64) hmul hd64]
  simp only [SExpr.ty, json_machine_wDiv64Mod16]
  rw [hca, hcb]
  simp only [arithOpToVal, STy.target]
  rw [json_machine_val_add ((V - V % 16 + packTrans 2 n c / 4 % 16) * 16)
      (packTrans 2 n c / 64 % 16) hT64' (by omega), json_machine_int_add,
    json_machine_nat_mod (by omega), jsonMachineAux_packTrans_div64_mod16 2 n c (by decide) hn hc,
    hinner, ← hch]
  rw [← jsonMachineAux_encStack_replace s tl t]
  exact congrArg (fun x => Except.ok (Val.int ((x : Nat) : Int)))
    (jsonMachineAux_encStack_push s tl t ch)

/-! ## The setup declarations and the loop's continuations -/

/-- The continuation after the loop: the exit test and the final return. -/
def json_machine_K (kc : SCont) : SCont := .seq (.seq json_machine_exitIte json_machine_tailRet) kc

/-- The loop statement's continuation at the body entry. -/
def json_machine_LP (kc : SCont) : SCont := .loop json_machine_cond json_machine_loopBody (json_machine_K kc)

/-- The environment the loop starts in. -/
def json_machine_setupEnv (tb : Block) (to' : Offset) (count : Nat) : Env :=
  ((((bindParams machineParams [.ptr tb to', .int (count : Int)]).update "k" (.int 0)).update
      "stk" (.int 0)).update "sp" (.int 1)).update "w" (.int 0)

theorem json_machine_setup_tape (tb : Block) (to' : Offset) (count : Nat) :
    json_machine_setupEnv tb to' count "tape" = some (.ptr tb to') := by
  simp [json_machine_setupEnv, bindParams, machineParams, Env.update]

theorem json_machine_setup_count (tb : Block) (to' : Offset) (count : Nat) :
    json_machine_setupEnv tb to' count "count" = some (.int (count : Int)) := by
  simp [json_machine_setupEnv, bindParams, machineParams, Env.update]

theorem json_machine_setup_k (tb : Block) (to' : Offset) (count : Nat) :
    json_machine_setupEnv tb to' count "k" = some (.int (0 : Int)) := by
  simp [json_machine_setupEnv, bindParams, machineParams, Env.update]

theorem json_machine_setup_stk (tb : Block) (to' : Offset) (count : Nat) :
    json_machine_setupEnv tb to' count "stk" = some (.int (0 : Int)) := by
  simp [json_machine_setupEnv, bindParams, machineParams, Env.update]

theorem json_machine_setup_sp (tb : Block) (to' : Offset) (count : Nat) :
    json_machine_setupEnv tb to' count "sp" = some (.int (1 : Int)) := by
  simp [json_machine_setupEnv, bindParams, machineParams, Env.update]

theorem json_machine_setup_w (tb : Block) (to' : Offset) (count : Nat) :
    json_machine_setupEnv tb to' count "w" = some (.int (0 : Int)) := by
  simp [json_machine_setupEnv, bindParams, machineParams, Env.update]

/-- The four declarations, as one nine-step run to the loop statement. -/
theorem json_machine_setup (tb : Block) (to' : Offset) (count : Nat) (m : Mem) (kc : SCont) :
    SRunN ⟨bindParams machineParams [.ptr tb to', .int (count : Int)], m, shippedProgram,
        .u64, json_machine_body, kc⟩ 9
      (.step ⟨json_machine_setupEnv tb to' count, m, shippedProgram, .u64,
        .loop json_machine_cond json_machine_loopBody, json_machine_K kc⟩) := by
  let e0 : Env := bindParams machineParams [.ptr tb to', .int (count : Int)]
  let e1 : Env := e0.update "k" (.int 0)
  let e2 : Env := e1.update "stk" (.int 0)
  let e3 : Env := e2.update "sp" (.int 1)
  let e4 : Env := e3.update "w" (.int 0)
  let B4 : SStmt := .seq (.loop json_machine_cond json_machine_loopBody) (.seq json_machine_exitIte json_machine_tailRet)
  let B3 : SStmt := .seq (.decl "w" .u64 (.num 0 .int)) B4
  let B2 : SStmt := .seq (.decl "sp" .u64 (.num 1 .int)) B3
  let B1 : SStmt := .seq (.decl "stk" .u64 (.num 0 .int)) B2
  have h1 : SRunN ⟨e0, m, shippedProgram, .u64,
      .seq (.decl "k" .u64 (.num 0 .int)) B1, kc⟩ 1
      (.step ⟨e0, m, shippedProgram, .u64, .decl "k" .u64 (.num 0 .int),
        .seq B1 kc⟩) :=
    SRunN.step SStep.seqStep (SRunN.zero _)
  have h2 : SRunN ⟨e0, m, shippedProgram, .u64, .decl "k" .u64 (.num 0 .int),
      .seq B1 kc⟩ 1 (.step ⟨e1, m, shippedProgram, .u64, B1, kc⟩) :=
    SRunN.step (SStep.declOk (x := "k") (t := .u64) (e := .num 0 .int) (v := .int 0)
      (v' := .int 0) rfl (json_machine_cast_int_u64_nat 0 (by decide)) SResume.seq) (SRunN.zero _)
  have h3 : SRunN ⟨e1, m, shippedProgram, .u64, B1, kc⟩ 1
      (.step ⟨e1, m, shippedProgram, .u64, .decl "stk" .u64 (.num 0 .int),
        .seq B2 kc⟩) :=
    SRunN.step SStep.seqStep (SRunN.zero _)
  have h4 : SRunN ⟨e1, m, shippedProgram, .u64, .decl "stk" .u64 (.num 0 .int),
      .seq B2 kc⟩ 1 (.step ⟨e2, m, shippedProgram, .u64, B2, kc⟩) :=
    SRunN.step (SStep.declOk (x := "stk") (t := .u64) (e := .num 0 .int) (v := .int 0)
      (v' := .int 0) rfl (json_machine_cast_int_u64_nat 0 (by decide)) SResume.seq) (SRunN.zero _)
  have h5 : SRunN ⟨e2, m, shippedProgram, .u64, B2, kc⟩ 1
      (.step ⟨e2, m, shippedProgram, .u64, .decl "sp" .u64 (.num 1 .int),
        .seq B3 kc⟩) :=
    SRunN.step SStep.seqStep (SRunN.zero _)
  have h6 : SRunN ⟨e2, m, shippedProgram, .u64, .decl "sp" .u64 (.num 1 .int),
      .seq B3 kc⟩ 1 (.step ⟨e3, m, shippedProgram, .u64, B3, kc⟩) :=
    SRunN.step (SStep.declOk (x := "sp") (t := .u64) (e := .num 1 .int) (v := .int 1)
      (v' := .int 1) rfl (json_machine_cast_int_u64_nat 1 (by decide)) SResume.seq) (SRunN.zero _)
  have h7 : SRunN ⟨e3, m, shippedProgram, .u64, B3, kc⟩ 1
      (.step ⟨e3, m, shippedProgram, .u64, .decl "w" .u64 (.num 0 .int),
        .seq B4 kc⟩) :=
    SRunN.step SStep.seqStep (SRunN.zero _)
  have h8 : SRunN ⟨e3, m, shippedProgram, .u64, .decl "w" .u64 (.num 0 .int),
      .seq B4 kc⟩ 1 (.step ⟨e4, m, shippedProgram, .u64, B4, kc⟩) :=
    SRunN.step (SStep.declOk (x := "w") (t := .u64) (e := .num 0 .int) (v := .int 0)
      (v' := .int 0) rfl (json_machine_cast_int_u64_nat 0 (by decide)) SResume.seq) (SRunN.zero _)
  have h9 : SRunN ⟨e4, m, shippedProgram, .u64, B4, kc⟩ 1
      (.step ⟨e4, m, shippedProgram, .u64, .loop json_machine_cond json_machine_loopBody,
        json_machine_K kc⟩) :=
    SRunN.step SStep.seqStep (SRunN.zero _)
  have hstart : e0 = bindParams machineParams [.ptr tb to', .int (count : Int)] := rfl
  have hend : e4 = json_machine_setupEnv tb to' count := rfl
  rw [← hstart, ← hend]
  exact sRunN_append h1 (sRunN_append h2 (sRunN_append h3 (sRunN_append h4
    (sRunN_append h5 (sRunN_append h6 (sRunN_append h7 (sRunN_append h8 h9)))))))

/-! ## The table call -/

theorem json_machine_stateCode_lt_ten (s : GState) : stateCode s < 10 := by
  cases s <;> decide

theorem json_machine_grammarStepWord_bounds (s : GState) (k : Json.Kind) :
    0 ≤ grammarStepWord (stateCode s) (kindTag k) ∧
      grammarStepWord (stateCode s) (kindTag k) < 2 ^ 64 := by
  cases hst : stepTag (stateCode s) (kindTag k) with
  | none => simp [grammarStepWord, hst]
  | some p =>
      obtain ⟨a, n, c⟩ := p
      have hr := stepTag_range s k hst
      simp only [grammarStepWord, hst]
      refine ⟨Int.natCast_nonneg _, ?_⟩
      have hlt := packTrans_lt a n c hr.1 hr.2.1 hr.2.2
      exact json_machine_nat_int_lt hlt

/-- The `grammar_step` call, from the loop body's entry to the state binding `w`. -/
theorem json_machine_step_call_run (env : Env) (m : Mem) (tb : Block) (to' : Offset)
    (toks : List Json.Token) (k : Nat) (s : GState) (tl : List GState) (tk : Json.Token)
    (kc : SCont)
    (hT : env "tape" = some (.ptr tb to')) (hK : env "k" = some (.int (k : Int)))
    (hS : env "stk" = some (.int ((jsonMachineAux_encStack (s :: tl) : Nat) : Int)))
    (hrec : tapeRecords m tb (to' + 16) toks) (hget : toks.get? k = some tk)
    (hk2 : k + 2 < 2 ^ 64) (hlen : (s :: tl).length ≤ 9) :
    ∃ n : Nat, SRunN ⟨env, m, shippedProgram, .u64, json_machine_loopBody, json_machine_LP kc⟩ n
      (.step ⟨Env.update env "w" (.int (grammarStepWord (stateCode s) (kindTag tk.kind))),
        m, shippedProgram, .u64,
        .seq json_machine_refuse (.seq json_machine_dispatch json_machine_advance), json_machine_LP kc⟩) := by
  have hV : jsonMachineAux_encStack (s :: tl) < 2 ^ 64 :=
    jsonMachineAux_encStack_lt (s :: tl) hlen
  have hstmod0 := json_machine_eval_stkMod env m (jsonMachineAux_encStack (s :: tl)) hS hV
  rw [jsonMachineAux_encStack_mod s tl] at hstmod0
  have htag := json_machine_eval_tag env m tb to' toks k tk hT hK hrec hget hk2
  have hsc : stateCode s < 2 ^ 64 := by
    have := json_machine_stateCode_lt_ten s
    omega
  have hkg : kindTag tk.kind < 2 ^ 64 := by
    have := kindTag_le_ten tk.kind
    omega
  have hcast1 := json_machine_cast_u64 ((stateCode s : Nat) : Int) (json_machine_nat_int_nonneg _)
    (json_machine_nat_int_lt hsc)
  have hcast2 := json_machine_cast_u64 ((kindTag tk.kind : Nat) : Int) (json_machine_nat_int_nonneg _)
    (json_machine_nat_int_lt hkg)
  have hpre : grammarStepPre [.int (stateCode s : Int), .int (kindTag tk.kind : Int)] m :=
    ⟨stateCode s, kindTag tk.kind, rfl, json_machine_stateCode_lt_ten s, by
      have := kindTag_le_ten tk.kind; omega⟩
  obtain ⟨gfn, gv, gm', hglookup, hgpost, gbody⟩ :=
    grammar_step_run_universal [.int (stateCode s : Int), .int (kindTag tk.kind : Int)] m
      (.frame env (some ("w", .u64)) .u64
        (.seq (.seq json_machine_refuse (.seq json_machine_dispatch json_machine_advance)) (json_machine_LP kc)))
      hpre
  have hgparams : gfn.params = grammarParams := by
    have h : (shippedProgram.lookup "grammar_step").map (fun g => g.params) =
        some grammarParams := by decide
    rw [hglookup] at h
    exact Option.some.inj h
  have hgret : gfn.ret = .u64 := by
    have h : (shippedProgram.lookup "grammar_step").map (fun g => g.ret) = some .u64 := by
      decide
    rw [hglookup] at h
    exact Option.some.inj h
  have hargs : evalArgs env m [json_machine_stkMod, json_machine_tag] (gfn.params.map (·.2)) =
      .ok [.int (stateCode s : Int), .int (kindTag tk.kind : Int)] := by
    rw [hgparams]
    simp only [grammarParams, List.map_cons, List.map_nil]
    rw [show evalArgs env m [json_machine_stkMod, json_machine_tag] [STy.u64, STy.u64] =
      (match evalExpr env m json_machine_stkMod with
       | .error f => .error f
       | .ok v => match castVal json_machine_stkMod.ty STy.u64 v with
         | .error f => .error f
         | .ok v' => match evalArgs env m [json_machine_tag] [STy.u64] with
           | .error f => .error f
           | .ok vs => .ok (v' :: vs)) from rfl]
    rw [hstmod0]
    simp only [SExpr.ty, json_machine_stkMod]
    rw [hcast1]
    rw [show evalArgs env m [json_machine_tag] [STy.u64] =
      (match evalExpr env m json_machine_tag with
       | .error f => .error f
       | .ok v => match castVal json_machine_tag.ty STy.u64 v with
         | .error f => .error f
         | .ok v' => .ok [v']) from rfl]
    rw [htag]
    simp only [SExpr.ty, json_machine_tag]
    rw [hcast2]
  obtain ⟨gst, gtag, hargseq, hgm', hgv⟩ := hgpost
  have hgst : gst = stateCode s := by
    injection hargseq with h1 h2
    exact (Int.natCast_inj.mp (Val.int.inj h1)).symm
  have hgtag : gtag = kindTag tk.kind := by
    injection hargseq with h1 h2
    injection h2 with h3
    exact (Int.natCast_inj.mp (Val.int.inj h3)).symm
  have hwv : gv = .int (grammarStepWord (stateCode s) (kindTag tk.kind)) := by
    rw [hgv, hgst, hgtag]
  obtain ⟨gbn, ge, genv', gkw, ghrun, gpass, ghe, ghcast⟩ := gbody
  have hwcanon := json_machine_grammarStepWord_bounds s tk.kind
  have hcastw := json_machine_cast_u64 (grammarStepWord (stateCode s) (kindTag tk.kind))
    hwcanon.1 hwcanon.2
  obtain ⟨n', hrun⟩ := sStep_call_body_run_some (p := shippedProgram) (fname := "grammar_step")
    (f := gfn) (argsText := [json_machine_stkMod, json_machine_tag]) (env := env) (m := m)
    (retTy := .u64) (x := "w") (t := .u64)
    (rest := .seq json_machine_refuse (.seq json_machine_dispatch json_machine_advance)) (k := json_machine_LP kc)
    (vs := [.int (stateCode s : Int), .int (kindTag tk.kind : Int)]) (n := gbn)
    (e := ge) (env' := genv') (kw := gkw) (v := gv) (vRet := gv)
    (v' := .int (grammarStepWord (stateCode s) (kindTag tk.kind))) (m' := gm')
    hglookup hargs ghrun gpass ghe ghcast (by rw [hgret, hwv]; exact hcastw)
  rw [hgm'] at hrun
  refine ⟨n' + 1, SRunN.step SStep.seqStep ?_⟩
  simpa [json_machine_loopBody, json_machine_call] using hrun

/-! ## Continuation and environment plumbing -/

theorem json_machine_retpass_refl (kc : SCont) : RetPass kc kc := fun h => h

theorem json_machine_retpass_seq (b : SStmt) {k₁ k₂ : SCont} (h : RetPass k₁ k₂) :
    RetPass (.seq b k₁) k₂ := by
  intro env m p rt v o hres
  exact SResumeRet.seq (h hres)

theorem json_machine_retpass_loop (c : SExpr) (body : SStmt) {k₁ k₂ : SCont}
    (h : RetPass k₁ k₂) : RetPass (.loop c body k₁) k₂ := by
  intro env m p rt v o hres
  exact SResumeRet.loop (h hres)

theorem json_machine_retpass_trans {k₁ k₂ k₃ : SCont} (h₁ : RetPass k₁ k₂) (h₂ : RetPass k₂ k₃) :
    RetPass k₁ k₃ := by
  intro env m p rt v o hres
  exact h₁ (h₂ hres)

theorem json_machine_retpass_K (kc : SCont) : RetPass (json_machine_K kc) kc :=
  json_machine_retpass_seq (.seq json_machine_exitIte json_machine_tailRet) (json_machine_retpass_refl kc)

theorem json_machine_retpass_LP (kc : SCont) : RetPass (json_machine_LP kc) kc :=
  json_machine_retpass_loop json_machine_cond json_machine_loopBody (json_machine_retpass_K kc)

theorem json_machine_update_self (env : Env) (x : VarName) (v : Val) :
    (env.update x v) x = some v := by
  simp [Env.update]

theorem json_machine_update_other {env : Env} {x y : VarName} (h : y ≠ x) (v : Val) :
    (env.update x v) y = env y := by
  simp [Env.update, h]

theorem json_machine_eval_wMod4 (env : Env) (m : Mem) (w : Nat)
    (hW : env "w" = some (.int (w : Int))) (hw : w < 2 ^ 64) :
    evalExpr env m json_machine_wMod4 = .ok (.int ((w % 4 : Nat) : Int)) := by
  have hvar := json_machine_eval_var_u64 env m "w" w hW
  have hn := json_machine_eval_num env m 4
  have hca := json_machine_cast_u64 (w : Int) (json_machine_nat_int_nonneg w) (json_machine_nat_int_lt hw)
  have hcb := json_machine_cast_int_u64_nat 4 (by decide)
  rw [json_machine_wMod4,
    Fragment.frag_evalExpr_arith (a := .var "w" .u64) (b := .num 4 .int) (op := .mod)
      (t := STy.u64) hvar hn]
  simp only [SExpr.ty]
  rw [hca, hcb]
  simp only [arithOpToVal, STy.target]
  rw [json_machine_val_mod w 4 hw (by decide) (by decide), ← Int.natCast_emod,
    json_machine_nat_mod (by omega)]

theorem json_machine_eval_eq_expr (env : Env) (m : Mem) (e : SExpr) (v c : Nat)
    (he : evalExpr env m e = .ok (.int (v : Int))) (hty : e.ty = STy.u64)
    (hv64 : v < 2 ^ 64) (hc31 : c < 2 ^ 31) :
    evalCond env m (.cmp .eq e (.num c .int)) = .ok (decide (v = c)) := by
  have hcE := json_machine_eval_num env m c
  have hca := json_machine_cast_u64 (v : Int) (json_machine_nat_int_nonneg v) (json_machine_nat_int_lt hv64)
  have hcb := json_machine_cast_int_u64_nat c hc31
  unfold evalCond
  rw [Fragment.frag_evalExpr_cmp (a := e) (b := .num c .int) (tc := STy.u64)
    (by rw [hty]; exact json_machine_usualConversion_u64_int) he hcE]
  rw [hty]
  simp only [SExpr.ty]
  rw [hca, hcb]
  simp only [cmpOpToVal, STy.target]
  rw [json_machine_compare_eq (v : Int) ((c : Nat) : Int)]
  dsimp only
  rw [json_machine_eval_truthy_ite]
  have hcast : ((v : Int) = ((c : Nat) : Int)) ↔ v = c := by
    constructor <;> intro h <;> exact_mod_cast h
  simp [hcast]

theorem json_machine_get_self (env : Env) (x : VarName) (v : Val) :
    (env.update x v) x = some v := by
  simp [Env.update]

theorem json_machine_get_other (env : Env) (x : VarName) (v : Val) (y : VarName) (h : y ≠ x) :
    (env.update x v) y = env y := by
  simp [Env.update, h]

/-! ## One loop pass -/

theorem json_machine_pass (tb : Block) (to' : Offset) (toks : List Json.Token) (m₀ : Mem)
    (kc : SCont) (hrec : tapeRecords m₀ tb (to' + 16) toks) (hc2 : toks.length + 2 < 2 ^ 64) :
    ∀ (env : Env) (m : Mem) (k : Nat), jsonMachineInv tb to' toks m₀ env m →
      env "k" = some (.int (k : Int)) → k < toks.length →
      (∃ (n : Nat) (env' : Env),
          SRunN ⟨env, m, shippedProgram, .u64, json_machine_loopBody, json_machine_LP kc⟩ n
            (.step ⟨env', m, shippedProgram, .u64, json_machine_loopBody, json_machine_LP kc⟩) ∧
          jsonMachineInv tb to' toks m₀ env' m ∧
          env' "k" = some (.int ((k + 1 : Nat) : Int)) ∧ k + 1 < toks.length) ∨
      (∃ (n : Nat) (env' : Env),
          SRunN ⟨env, m, shippedProgram, .u64, json_machine_loopBody, json_machine_LP kc⟩ n
            (.step ⟨env', m, shippedProgram, .u64, .seq json_machine_exitIte json_machine_tailRet, kc⟩) ∧
          jsonMachineInv tb to' toks m₀ env' m ∧
          env' "k" = some (.int ((toks.length : Nat) : Int))) ∨
      (∃ (n : Nat) (env' : Env) (x : Nat) (kw : SCont),
          SRunN ⟨env, m, shippedProgram, .u64, json_machine_loopBody, json_machine_LP kc⟩ n
            (.step ⟨env', m, shippedProgram, .u64, .ret (some (.num x .int)), kw⟩) ∧
          RetPass kw kc ∧ x = Json.Abi.statusCode (machineStatus toks)) := by
  intro env m k hI hk hklt
  obtain ⟨hm, htape, hcount, ks, gs, gtl, hks, hstk, hsp, hkslen, hsplen, hsplen9, hdrive⟩ := hI
  have hkseq : ks = k := by
    rw [hks] at hk
    exact Int.natCast_inj.mp (Val.int.inj (Option.some.inj hk))
  subst ks
  have hrecm : tapeRecords m tb (to' + 16) toks := by
    rw [hm]; exact hrec
  obtain ⟨tk, hget⟩ : ∃ tk : Json.Token, toks.get? k = some tk := by
    refine ⟨toks[k]'hklt, ?_⟩
    simpa [List.get?] using
      (List.getElem?_eq_some_getElem_iff (xs := toks) (i := k) hklt).mpr trivial
  have hk2 : k + 2 < 2 ^ 64 := by omega
  obtain ⟨n1, hrun1⟩ :=
    json_machine_step_call_run env m tb to' toks k gs gtl tk kc htape hk hstk hrecm hget hk2 hsplen9
  let envW : Env := Env.update env "w" (.int (grammarStepWord (stateCode gs) (kindTag tk.kind)))
  cases hstag : stepTag (stateCode gs) (kindTag tk.kind) with
  | none =>
      have hw0 : grammarStepWord (stateCode gs) (kindTag tk.kind) = 0 := by
        simp [grammarStepWord, hstag]
      have henvW : envW "w" = some (.int (0 : Int)) := by
        dsimp only [envW]
        rw [json_machine_get_self, hw0]
      have hcondRef : evalCond envW m (.cmp .eq (.var "w" .u64) (.num 0 .int)) = .ok true := by
        have h := json_machine_eval_eq envW m "w" 0 0 henvW (by decide) (by decide)
        simpa using h
      have hstepN : stepState gs tk.kind = none := by
        have hmap : (stepState gs tk.kind).map packTriple = none := by
          rw [← stepTag_stateCode gs tk.kind]
          exact hstag
        cases hs : stepState gs tk.kind with
        | none => rfl
        | some act => rw [hs] at hmap; simp at hmap
      have hstepStk : stepStk 9 (gs :: gtl) tk.kind = none := by
        simp [stepStk, hstepN]
      have hcons := consume_eq_take_of_fail 9 [.docValue] toks k (gs :: gtl) tk
        hget hdrive hstepStk
      have hms : machineStatus toks = .invalid := by
        rw [machineStatus_eq_of_consume toks k (gs :: gtl) hcons]
        unfold machineStatusStep
        rw [if_neg (by omega), hget]
        simp [stepStkInf, hstepN]
      have hstepRef : SRunN ⟨envW, m, shippedProgram, .u64,
          .seq json_machine_refuse (.seq json_machine_dispatch json_machine_advance), json_machine_LP kc⟩ 2
          (.step ⟨envW, m, shippedProgram, .u64, .ret (some (.num 1 .int)),
            .seq (.seq json_machine_dispatch json_machine_advance) (json_machine_LP kc)⟩) :=
        SRunN.step SStep.seqStep (SRunN.step (SStep.iteTrue hcondRef) (SRunN.zero _))
      refine Or.inr (Or.inr ⟨n1 + 2, envW, 1,
        .seq (.seq json_machine_dispatch json_machine_advance) (json_machine_LP kc), ?_, ?_, ?_⟩)
      · exact sRunN_append hrun1 hstepRef
      · exact json_machine_retpass_trans
          (json_machine_retpass_seq (.seq json_machine_dispatch json_machine_advance)
            (json_machine_retpass_refl (json_machine_LP kc)))
          (json_machine_retpass_LP kc)
      · rw [hms]; rfl
  | some p =>
      obtain ⟨a, n, c⟩ := p
      have hwv : grammarStepWord (stateCode gs) (kindTag tk.kind) = packTrans a n c := by
        simp [grammarStepWord, hstag]
      have hrange := stepTag_range gs tk.kind hstag
      have ha : a < 4 := hrange.1
      have hn : n < 16 := hrange.2.1
      have hc : c < 16 := hrange.2.2
      have hw64 : packTrans a n c < 2 ^ 64 := packTrans_lt a n c ha hn hc
      have henvW : envW "w" = some (.int ((packTrans a n c : Nat) : Int)) := by
        dsimp only [envW]
        rw [json_machine_get_self, hwv]
      have hmap : (stepState gs tk.kind).map packTriple = some (a, n, c) := by
        rw [← stepTag_stateCode gs tk.kind]
        exact hstag
      have ha_cases : a = 1 ∨ a = 2 ∨ a = 3 := by
        rcases jsonMachineAux_action_of_map gs tk.kind a n c hmap with h1 | h2 | h3
        · exact Or.inl h1.1
        · exact Or.inr (Or.inl h2.1)
        · exact Or.inr (Or.inr h3.1)
      have hwne : packTrans a n c ≠ 0 := by
        rcases ha_cases with h | h | h <;> (rw [h]; unfold packTrans; omega)
      have hcondRefF : evalCond envW m (.cmp .eq (.var "w" .u64) (.num 0 .int)) =
          .ok false := by
        have h := json_machine_eval_eq envW m "w" (packTrans a n c) 0 henvW hw64 (by decide)
        have hdec : decide (packTrans a n c = 0) = false := by
          rw [decide_eq_false_iff_not]; exact hwne
        rw [h, hdec]
      have htoDispatch : SRunN ⟨envW, m, shippedProgram, .u64,
          .seq json_machine_refuse (.seq json_machine_dispatch json_machine_advance), json_machine_LP kc⟩ 4
          (.step ⟨envW, m, shippedProgram, .u64, json_machine_dispatch,
            .seq json_machine_advance (json_machine_LP kc)⟩) :=
        SRunN.step SStep.seqStep (SRunN.step (SStep.iteFalse hcondRefF)
          (SRunN.step (SStep.skipStep SResume.seq)
            (SRunN.step SStep.seqStep (SRunN.zero _))))
      have hpre : SRunN ⟨env, m, shippedProgram, .u64, json_machine_loopBody, json_machine_LP kc⟩ (n1 + 4)
          (.step ⟨envW, m, shippedProgram, .u64, json_machine_dispatch,
            .seq json_machine_advance (json_machine_LP kc)⟩) := sRunN_append hrun1 htoDispatch
      have hstkW : envW "stk" = some (.int ((jsonMachineAux_encStack (gs :: gtl) : Nat) : Int)) := by
        dsimp only [envW]
        rw [json_machine_get_other env "w" _ "stk" (by decide)]
        exact hstk
      have hspW : envW "sp" = some (.int (((gs :: gtl).length : Nat) : Int)) := by
        dsimp only [envW]
        rw [json_machine_get_other env "w" _ "sp" (by decide)]
        exact hsp
      have hcountW : envW "count" = some (.int (toks.length : Int)) := by
        dsimp only [envW]
        rw [json_machine_get_other env "w" _ "count" (by decide)]
        exact hcount
      have htapeW : envW "tape" = some (.ptr tb to') := by
        dsimp only [envW]
        rw [json_machine_get_other env "w" _ "tape" (by decide)]
        exact htape
      rcases jsonMachineAux_action_of_map gs tk.kind a n c hmap with
        ⟨rfl, t, hstep, hn', hc0⟩ | ⟨rfl, t, ch, hstep, hn', hch⟩ | ⟨rfl, hstep, hn0, hc0⟩
      · -- replace
        subst hc0
        have hw4 := json_machine_eval_wMod4 envW m (packTrans 1 n 0) henvW hw64
        have hcond1 : evalCond envW m (.cmp .eq json_machine_wMod4 (.num 1 .int)) = .ok true := by
          have h := json_machine_eval_eq_expr envW m json_machine_wMod4 (packTrans 1 n 0 % 4) 1
            hw4 rfl (by omega) (by decide)
          have hdec : decide (packTrans 1 n 0 % 4 = 1) = true := by
            rw [jsonMachineAux_packTrans_mod4, Nat.mod_eq_of_lt (by decide : 1 < 4)]
            rfl
          rw [h, hdec]
        have hrep := json_machine_eval_replace envW m gs t gtl (a := 1) (n := n) (c := 0)
          hstkW henvW ha hn hn' hsplen9 hw64
        have hVt : jsonMachineAux_encStack (t :: gtl) < 2 ^ 64 :=
          jsonMachineAux_encStack_lt (t :: gtl) (by simpa using hsplen9)
        let envR : Env := envW.update "stk"
          (.int ((jsonMachineAux_encStack (t :: gtl) : Nat) : Int))
        have hassignR : SRunN ⟨envW, m, shippedProgram, .u64, json_machine_replace,
            .seq json_machine_advance (json_machine_LP kc)⟩ 1
            (.step ⟨envR, m, shippedProgram, .u64, json_machine_advance, json_machine_LP kc⟩) :=
          SRunN.step (SStep.assignLocal (x := "stk") (t := .u64) (e := json_machine_replaceExpr)
            (v := .int ((jsonMachineAux_encStack (t :: gtl) : Nat) : Int))
            (v' := .int ((jsonMachineAux_encStack (t :: gtl) : Nat) : Int))
            hrep (json_machine_cast_u64 _ (by omega) (json_machine_nat_int_lt hVt)) SResume.seq)
            (SRunN.zero _)
        have hkR : envR "k" = some (.int (k : Int)) := by
          dsimp only [envR]
          rw [json_machine_get_other envW "stk" _ "k" (by decide)]
          dsimp only [envW]
          rw [json_machine_get_other env "w" _ "k" (by decide)]
          exact hk
        have hadv := json_machine_eval_var_add_one envR m "k" k hkR (by omega)
        let envK : Env := envR.update "k" (.int ((k + 1 : Nat) : Int))
        have hkK : envK "k" = some (.int ((k + 1 : Nat) : Int)) := by
          dsimp only [envK]; rw [json_machine_get_self]
        have hcountK : envK "count" = some (.int (toks.length : Int)) := by
          dsimp only [envK]
          rw [json_machine_get_other envR "k" _ "count" (by decide)]
          dsimp only [envR]
          rw [json_machine_get_other envW "stk" _ "count" (by decide)]
          dsimp only [envW]
          rw [json_machine_get_other env "w" _ "count" (by decide)]
          exact hcount
        have htapeK : envK "tape" = some (.ptr tb to') := by
          dsimp only [envK]
          rw [json_machine_get_other envR "k" _ "tape" (by decide)]
          dsimp only [envR]
          rw [json_machine_get_other envW "stk" _ "tape" (by decide)]
          dsimp only [envW]
          rw [json_machine_get_other env "w" _ "tape" (by decide)]
          exact htape
        have hstkK : envK "stk" = some
            (.int ((jsonMachineAux_encStack (t :: gtl) : Nat) : Int)) := by
          dsimp only [envK]
          rw [json_machine_get_other envR "k" _ "stk" (by decide)]
          dsimp only [envR]
          rw [json_machine_get_self]
        have hspK : envK "sp" = some (.int (((t :: gtl).length : Nat) : Int)) := by
          dsimp only [envK]
          rw [json_machine_get_other envR "k" _ "sp" (by decide)]
          dsimp only [envR]
          rw [json_machine_get_other envW "stk" _ "sp" (by decide)]
          dsimp only [envW]
          rw [json_machine_get_other env "w" _ "sp" (by decide)]
          simpa using hsp
        have hcondNext := json_machine_eval_cond envK m (k + 1) toks.length hkK hcountK
          (by omega) (by omega)
        have hdriveK : drive 9 [.docValue] (tapeKinds (toks.take (k + 1))) = some (t :: gtl) := by
          rw [tapeKinds_take_succ hget, drive_append, hdrive]
          simp only [Option.bind_some]
          exact jsonMachineAux_drive_replace gs gtl tk.kind hstep
        have hsplen' : gtl.length + 1 ≤ k + 1 := by simpa using hsplen
        have hsplen9' : gtl.length + 1 ≤ 9 := by simpa using hsplen9
        have hinvK : jsonMachineInv tb to' toks m₀ envK m :=
          ⟨hm, htapeK, hcountK, k + 1, t, gtl, hkK, hstkK, hspK, by omega,
            by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega,
            hdriveK⟩
        have hstep1 : SRunN ⟨envW, m, shippedProgram, .u64, json_machine_dispatch,
            .seq json_machine_advance (json_machine_LP kc)⟩ 1
            (.step ⟨envW, m, shippedProgram, .u64, json_machine_replace,
              .seq json_machine_advance (json_machine_LP kc)⟩) :=
          SRunN.step (SStep.iteTrue hcond1) (SRunN.zero _)
        have hprefix : SRunN ⟨envW, m, shippedProgram, .u64, json_machine_dispatch,
            .seq json_machine_advance (json_machine_LP kc)⟩ 2
            (.step ⟨envR, m, shippedProgram, .u64, json_machine_advance, json_machine_LP kc⟩) :=
          sRunN_append hstep1 hassignR
        have hAdvVal : castVal STy.u64 STy.u64 (.int ((k + 1 : Nat) : Int)) =
            .ok (.int ((k + 1 : Nat) : Int)) :=
          json_machine_cast_u64 _ (by omega) (json_machine_nat_int_lt (by omega))
        by_cases hlt : k + 1 < toks.length
        · have hcondT : evalCond envK m json_machine_cond = .ok true := by
            rw [hcondNext, decide_eq_true hlt]
          have hadvT : SRunN ⟨envR, m, shippedProgram, .u64, json_machine_advance, json_machine_LP kc⟩ 1
              (.step ⟨envK, m, shippedProgram, .u64, json_machine_loopBody, json_machine_LP kc⟩) :=
            SRunN.step (SStep.assignLocal (x := "k") (t := .u64)
              (e := .arith .add (.var "k" .u64) (.num 1 .int) .u64)
              hadv hAdvVal (SResume.loopTrue hcondT)) (SRunN.zero _)
          exact Or.inl ⟨n1 + 7, envK, sRunN_append hpre (sRunN_append hprefix hadvT),
            hinvK, hkK, hlt⟩
        · have hcondF : evalCond envK m json_machine_cond = .ok false := by
            have hdec : decide (k + 1 < toks.length) = false := by
              rw [decide_eq_false_iff_not]; exact hlt
            rw [hcondNext, hdec]
          have hadvF : SRunN ⟨envR, m, shippedProgram, .u64, json_machine_advance, json_machine_LP kc⟩ 1
              (.step ⟨envK, m, shippedProgram, .u64, .seq json_machine_exitIte json_machine_tailRet, kc⟩) :=
            SRunN.step (SStep.assignLocal (x := "k") (t := .u64)
              (e := .arith .add (.var "k" .u64) (.num 1 .int) .u64)
              hadv hAdvVal (SResume.loopFalse hcondF SResume.seq)) (SRunN.zero _)
          have hkeq : k + 1 = toks.length := by omega
          refine Or.inr (Or.inl ⟨n1 + 7, envK, sRunN_append hpre (sRunN_append hprefix hadvF),
            hinvK, ?_⟩)
          rw [hkeq] at hkK
          exact hkK
      · -- push
        have hmod4 : packTrans 2 n c % 4 = 2 := by
          rw [jsonMachineAux_packTrans_mod4, Nat.mod_eq_of_lt (by decide : 2 < 4)]
        have hw4 := json_machine_eval_wMod4 envW m (packTrans 2 n c) henvW hw64
        have hcond1F : evalCond envW m (.cmp .eq json_machine_wMod4 (.num 1 .int)) = .ok false := by
          have h := json_machine_eval_eq_expr envW m json_machine_wMod4 (packTrans 2 n c % 4) 1
            hw4 rfl (by omega) (by decide)
          have hdec : decide (packTrans 2 n c % 4 = 1) = false := by
            rw [hmod4]; rfl
          rw [h, hdec]
        have hcond2T : evalCond envW m (.cmp .eq json_machine_wMod4 (.num 2 .int)) = .ok true := by
          have h := json_machine_eval_eq_expr envW m json_machine_wMod4 (packTrans 2 n c % 4) 2
            hw4 rfl (by omega) (by decide)
          have hdec : decide (packTrans 2 n c % 4 = 2) = true := by
            rw [hmod4]; rfl
          rw [h, hdec]
        have hcondSp := json_machine_eval_lt_nine envW m ((gs :: gtl).length) hspW (by omega)
        by_cases hspLt : (gs :: gtl).length < 9
        · -- the push is accepted
          have hlen8 : gtl.length + 1 ≤ 8 := by
            have := hspLt; simp only [List.length_cons] at this; omega
          have hcondSpT : evalCond envW m (.cmp .lt (.var "sp" .u64) (.num 9 .int)) = .ok true := by
            have hdec : decide ((gs :: gtl).length < 9) = true := by
              rw [decide_eq_true_eq]; exact hspLt
            rw [hcondSp, hdec]
          have hpush := json_machine_eval_pushStk envW m gs t ch gtl (n := n) (c := c)
            hstkW henvW hn hc hn' hch hlen8 hw64
          have hVp : jsonMachineAux_encStack (ch :: t :: gtl) < 2 ^ 64 :=
            jsonMachineAux_encStack_lt (ch :: t :: gtl) (by simpa using (by omega : gtl.length + 2 ≤ 9))
          let envR : Env := envW.update "stk"
            (.int ((jsonMachineAux_encStack (ch :: t :: gtl) : Nat) : Int))
          have hassignStk : SRunN ⟨envW, m, shippedProgram, .u64, json_machine_pushStk,
              .seq json_machine_pushSp (.seq json_machine_advance (json_machine_LP kc))⟩ 1
              (.step ⟨envR, m, shippedProgram, .u64, json_machine_pushSp,
                .seq json_machine_advance (json_machine_LP kc)⟩) :=
            SRunN.step (SStep.assignLocal (x := "stk") (t := .u64) (e := json_machine_pushStkExpr)
              (v := .int ((jsonMachineAux_encStack (ch :: t :: gtl) : Nat) : Int))
              (v' := .int ((jsonMachineAux_encStack (ch :: t :: gtl) : Nat) : Int))
              hpush (json_machine_cast_u64 _ (by omega) (json_machine_nat_int_lt hVp)) SResume.seq)
              (SRunN.zero _)
          have hspR : envR "sp" = some (.int (((gs :: gtl).length : Nat) : Int)) := by
            dsimp only [envR]
            rw [json_machine_get_other envW "stk" _ "sp" (by decide)]
            exact hspW
          have hpushSp := json_machine_eval_var_add_one envR m "sp" ((gs :: gtl).length) hspR
            (by omega)
          have hlenEq : (gs :: gtl).length + 1 = (ch :: t :: gtl).length := by simp
          rw [hlenEq] at hpushSp
          let envR2 : Env := envR.update "sp" (.int ((ch :: t :: gtl).length : Int))
          have hlen64 : (ch :: t :: gtl).length < 2 ^ 64 := by
            have h : gtl.length + 2 ≤ 9 := by omega
            omega
          have hassignSp : SRunN ⟨envR, m, shippedProgram, .u64, json_machine_pushSp,
              .seq json_machine_advance (json_machine_LP kc)⟩ 1
              (.step ⟨envR2, m, shippedProgram, .u64, json_machine_advance, json_machine_LP kc⟩) :=
            SRunN.step (SStep.assignLocal (x := "sp") (t := .u64) (e := json_machine_pushSpExpr)
              (v := .int (((ch :: t :: gtl).length : Nat) : Int))
              (v' := .int (((ch :: t :: gtl).length : Nat) : Int))
              hpushSp (json_machine_cast_u64 _ (by omega) (json_machine_nat_int_lt hlen64)) SResume.seq)
              (SRunN.zero _)
          have hkR2 : envR2 "k" = some (.int (k : Int)) := by
            dsimp only [envR2]
            rw [json_machine_get_other envR "sp" _ "k" (by decide)]
            dsimp only [envR]
            rw [json_machine_get_other envW "stk" _ "k" (by decide)]
            dsimp only [envW]
            rw [json_machine_get_other env "w" _ "k" (by decide)]
            exact hk
          have hadv := json_machine_eval_var_add_one envR2 m "k" k hkR2 (by omega)
          let envK : Env := envR2.update "k" (.int ((k + 1 : Nat) : Int))
          have hkK : envK "k" = some (.int ((k + 1 : Nat) : Int)) := by
            dsimp only [envK]; rw [json_machine_get_self]
          have hcountK : envK "count" = some (.int (toks.length : Int)) := by
            dsimp only [envK]
            rw [json_machine_get_other envR2 "k" _ "count" (by decide)]
            dsimp only [envR2]
            rw [json_machine_get_other envR "sp" _ "count" (by decide)]
            dsimp only [envR]
            rw [json_machine_get_other envW "stk" _ "count" (by decide)]
            dsimp only [envW]
            rw [json_machine_get_other env "w" _ "count" (by decide)]
            exact hcount
          have htapeK : envK "tape" = some (.ptr tb to') := by
            dsimp only [envK]
            rw [json_machine_get_other envR2 "k" _ "tape" (by decide)]
            dsimp only [envR2]
            rw [json_machine_get_other envR "sp" _ "tape" (by decide)]
            dsimp only [envR]
            rw [json_machine_get_other envW "stk" _ "tape" (by decide)]
            dsimp only [envW]
            rw [json_machine_get_other env "w" _ "tape" (by decide)]
            exact htape
          have hstkK : envK "stk" = some
              (.int ((jsonMachineAux_encStack (ch :: t :: gtl) : Nat) : Int)) := by
            dsimp only [envK]
            rw [json_machine_get_other envR2 "k" _ "stk" (by decide)]
            dsimp only [envR2]
            rw [json_machine_get_other envR "sp" _ "stk" (by decide)]
            dsimp only [envR]
            rw [json_machine_get_self]
          have hspK : envK "sp" = some (.int (((ch :: t :: gtl).length : Nat) : Int)) := by
            dsimp only [envK]
            rw [json_machine_get_other envR2 "k" _ "sp" (by decide)]
            dsimp only [envR2]
            rw [json_machine_get_self]
          have hcondNext := json_machine_eval_cond envK m (k + 1) toks.length hkK hcountK
            (by omega) (by omega)
          have hdriveK : drive 9 [.docValue] (tapeKinds (toks.take (k + 1))) =
              some (ch :: t :: gtl) := by
            rw [tapeKinds_take_succ hget, drive_append, hdrive]
            simp only [Option.bind_some]
            exact jsonMachineAux_drive_push gs gtl tk.kind hstep (by omega)
          have hsplen' : gtl.length + 1 ≤ k + 1 := by simpa using hsplen
          have hinvK : jsonMachineInv tb to' toks m₀ envK m :=
            ⟨hm, htapeK, hcountK, k + 1, ch, t :: gtl, hkK, hstkK, hspK, by omega,
              by simp only [List.length_cons]; omega,
              by simp only [List.length_cons]; omega, hdriveK⟩
          have hstep1 : SRunN ⟨envW, m, shippedProgram, .u64, json_machine_dispatch,
              .seq json_machine_advance (json_machine_LP kc)⟩ 1
              (.step ⟨envW, m, shippedProgram, .u64, .ite (.cmp .eq json_machine_wMod4 (.num 2 .int))
                (.ite (.cmp .lt (.var "sp" .u64) (.num 9 .int))
                  (.seq json_machine_pushStk json_machine_pushSp) (.ret (some (.num 3 .int))))
                (.seq json_machine_popStk json_machine_popSp),
                .seq json_machine_advance (json_machine_LP kc)⟩) :=
            SRunN.step (SStep.iteFalse hcond1F) (SRunN.zero _)
          have hstep2 : SRunN ⟨envW, m, shippedProgram, .u64,
              .ite (.cmp .eq json_machine_wMod4 (.num 2 .int))
                (.ite (.cmp .lt (.var "sp" .u64) (.num 9 .int))
                  (.seq json_machine_pushStk json_machine_pushSp) (.ret (some (.num 3 .int))))
                (.seq json_machine_popStk json_machine_popSp),
              .seq json_machine_advance (json_machine_LP kc)⟩ 1
              (.step ⟨envW, m, shippedProgram, .u64,
                .ite (.cmp .lt (.var "sp" .u64) (.num 9 .int))
                  (.seq json_machine_pushStk json_machine_pushSp) (.ret (some (.num 3 .int))),
                .seq json_machine_advance (json_machine_LP kc)⟩) :=
            SRunN.step (SStep.iteTrue hcond2T) (SRunN.zero _)
          have hstep3 : SRunN ⟨envW, m, shippedProgram, .u64,
              .ite (.cmp .lt (.var "sp" .u64) (.num 9 .int))
                (.seq json_machine_pushStk json_machine_pushSp) (.ret (some (.num 3 .int))),
              .seq json_machine_advance (json_machine_LP kc)⟩ 1
              (.step ⟨envW, m, shippedProgram, .u64, .seq json_machine_pushStk json_machine_pushSp,
                .seq json_machine_advance (json_machine_LP kc)⟩) :=
            SRunN.step (SStep.iteTrue hcondSpT) (SRunN.zero _)
          have hstep4 : SRunN ⟨envW, m, shippedProgram, .u64, .seq json_machine_pushStk json_machine_pushSp,
              .seq json_machine_advance (json_machine_LP kc)⟩ 1
              (.step ⟨envW, m, shippedProgram, .u64, json_machine_pushStk,
                .seq json_machine_pushSp (.seq json_machine_advance (json_machine_LP kc))⟩) :=
            SRunN.step SStep.seqStep (SRunN.zero _)
          have hprefix : SRunN ⟨envW, m, shippedProgram, .u64, json_machine_dispatch,
              .seq json_machine_advance (json_machine_LP kc)⟩ 6
              (.step ⟨envR2, m, shippedProgram, .u64, json_machine_advance, json_machine_LP kc⟩) :=
            sRunN_append hstep1 (sRunN_append hstep2 (sRunN_append hstep3
              (sRunN_append hstep4 (sRunN_append hassignStk hassignSp))))
          have hAdvVal : castVal STy.u64 STy.u64 (.int ((k + 1 : Nat) : Int)) =
              .ok (.int ((k + 1 : Nat) : Int)) :=
            json_machine_cast_u64 _ (by omega) (json_machine_nat_int_lt (by omega))
          by_cases hlt : k + 1 < toks.length
          · have hcondT : evalCond envK m json_machine_cond = .ok true := by
              rw [hcondNext, decide_eq_true hlt]
            have hadvT : SRunN ⟨envR2, m, shippedProgram, .u64, json_machine_advance,
                json_machine_LP kc⟩ 1
                (.step ⟨envK, m, shippedProgram, .u64, json_machine_loopBody, json_machine_LP kc⟩) :=
              SRunN.step (SStep.assignLocal (x := "k") (t := .u64)
                (e := .arith .add (.var "k" .u64) (.num 1 .int) .u64)
                hadv hAdvVal (SResume.loopTrue hcondT)) (SRunN.zero _)
            exact Or.inl ⟨n1 + 11, envK, sRunN_append hpre (sRunN_append hprefix hadvT),
              hinvK, hkK, hlt⟩
          · have hcondF : evalCond envK m json_machine_cond = .ok false := by
              have hdec : decide (k + 1 < toks.length) = false := by
                rw [decide_eq_false_iff_not]; exact hlt
              rw [hcondNext, hdec]
            have hadvF : SRunN ⟨envR2, m, shippedProgram, .u64, json_machine_advance,
                json_machine_LP kc⟩ 1
                (.step ⟨envK, m, shippedProgram, .u64,
                  .seq json_machine_exitIte json_machine_tailRet, kc⟩) :=
              SRunN.step (SStep.assignLocal (x := "k") (t := .u64)
                (e := .arith .add (.var "k" .u64) (.num 1 .int) .u64)
                hadv hAdvVal (SResume.loopFalse hcondF SResume.seq)) (SRunN.zero _)
            have hkeq : k + 1 = toks.length := by omega
            refine Or.inr (Or.inl ⟨n1 + 11, envK, sRunN_append hpre (sRunN_append hprefix hadvF),
              hinvK, ?_⟩)
            rw [hkeq] at hkK
            exact hkK
        · -- the push is refused
          have hge : 9 ≤ gtl.length + 1 := by
            have := hspLt; simp only [List.length_cons] at this; omega
          have hcondSpF : evalCond envW m (.cmp .lt (.var "sp" .u64) (.num 9 .int)) = .ok false := by
            have hdec : decide ((gs :: gtl).length < 9) = false := by
              rw [decide_eq_false_iff_not]; exact hspLt
            rw [hcondSp, hdec]
          have hnoneFull : stepStk 9 (gs :: gtl) tk.kind = none := by
            simp only [stepStk, hstep, Option.bind_some, applyAction]
            rw [if_neg (by omega)]
          have hinfSome : (stepStkInf (gs :: gtl) tk.kind).isSome := by
            simp only [stepStkInf, hstep, Option.bind_some, applyActionInf]
            rfl
          have hms := machineStatus_depthExceeded_of_witness hklt hget hdrive hnoneFull hinfSome
          have hstep1 : SRunN ⟨envW, m, shippedProgram, .u64, json_machine_dispatch,
              .seq json_machine_advance (json_machine_LP kc)⟩ 1
              (.step ⟨envW, m, shippedProgram, .u64, .ite (.cmp .eq json_machine_wMod4 (.num 2 .int))
                (.ite (.cmp .lt (.var "sp" .u64) (.num 9 .int))
                  (.seq json_machine_pushStk json_machine_pushSp) (.ret (some (.num 3 .int))))
                (.seq json_machine_popStk json_machine_popSp),
                .seq json_machine_advance (json_machine_LP kc)⟩) :=
            SRunN.step (SStep.iteFalse hcond1F) (SRunN.zero _)
          have hstep2 : SRunN ⟨envW, m, shippedProgram, .u64,
              .ite (.cmp .eq json_machine_wMod4 (.num 2 .int))
                (.ite (.cmp .lt (.var "sp" .u64) (.num 9 .int))
                  (.seq json_machine_pushStk json_machine_pushSp) (.ret (some (.num 3 .int))))
                (.seq json_machine_popStk json_machine_popSp),
              .seq json_machine_advance (json_machine_LP kc)⟩ 1
              (.step ⟨envW, m, shippedProgram, .u64,
                .ite (.cmp .lt (.var "sp" .u64) (.num 9 .int))
                  (.seq json_machine_pushStk json_machine_pushSp) (.ret (some (.num 3 .int))),
                .seq json_machine_advance (json_machine_LP kc)⟩) :=
            SRunN.step (SStep.iteTrue hcond2T) (SRunN.zero _)
          have hstep3 : SRunN ⟨envW, m, shippedProgram, .u64,
              .ite (.cmp .lt (.var "sp" .u64) (.num 9 .int))
                (.seq json_machine_pushStk json_machine_pushSp) (.ret (some (.num 3 .int))),
              .seq json_machine_advance (json_machine_LP kc)⟩ 1
              (.step ⟨envW, m, shippedProgram, .u64, .ret (some (.num 3 .int)),
                .seq json_machine_advance (json_machine_LP kc)⟩) :=
            SRunN.step (SStep.iteFalse hcondSpF) (SRunN.zero _)
          refine Or.inr (Or.inr ⟨n1 + 7, envW, 3, .seq json_machine_advance (json_machine_LP kc), ?_, ?_, ?_⟩)
          · exact sRunN_append hpre (sRunN_append hstep1 (sRunN_append hstep2 hstep3))
          · exact json_machine_retpass_seq json_machine_advance (json_machine_retpass_LP kc)
          · rw [hms]; rfl
      · -- pop
        subst hn0
        subst hc0
        have hmod4 : packTrans 3 0 0 % 4 = 3 := by
          rw [jsonMachineAux_packTrans_mod4, Nat.mod_eq_of_lt (by decide : 3 < 4)]
        have hw4 := json_machine_eval_wMod4 envW m (packTrans 3 0 0) henvW hw64
        have hcond1F : evalCond envW m (.cmp .eq json_machine_wMod4 (.num 1 .int)) = .ok false := by
          have h := json_machine_eval_eq_expr envW m json_machine_wMod4 (packTrans 3 0 0 % 4) 1
            hw4 rfl (by omega) (by decide)
          have hdec : decide (packTrans 3 0 0 % 4 = 1) = false := by
            rw [hmod4]; rfl
          rw [h, hdec]
        have hcond2F : evalCond envW m (.cmp .eq json_machine_wMod4 (.num 2 .int)) = .ok false := by
          have h := json_machine_eval_eq_expr envW m json_machine_wMod4 (packTrans 3 0 0 % 4) 2
            hw4 rfl (by omega) (by decide)
          have hdec : decide (packTrans 3 0 0 % 4 = 2) = false := by
            rw [hmod4]; rfl
          rw [h, hdec]
        have hsafe : SafeStk (gs :: gtl) := SafeStk_drive hdrive
        cases gtl with
        | nil => exact absurd hstep (SafeStk_singleton_no_pop hsafe)
        | cons t' tl' =>
          have hlen9 : tl'.length + 2 ≤ 9 := by simpa [List.length_cons] using hsplen9
          have hstep1 : SRunN ⟨envW, m, shippedProgram, .u64, json_machine_dispatch,
              .seq json_machine_advance (json_machine_LP kc)⟩ 1
              (.step ⟨envW, m, shippedProgram, .u64, .ite (.cmp .eq json_machine_wMod4 (.num 2 .int))
                (.ite (.cmp .lt (.var "sp" .u64) (.num 9 .int))
                  (.seq json_machine_pushStk json_machine_pushSp) (.ret (some (.num 3 .int))))
                (.seq json_machine_popStk json_machine_popSp),
                .seq json_machine_advance (json_machine_LP kc)⟩) :=
            SRunN.step (SStep.iteFalse hcond1F) (SRunN.zero _)
          have hstep2 : SRunN ⟨envW, m, shippedProgram, .u64,
              .ite (.cmp .eq json_machine_wMod4 (.num 2 .int))
                (.ite (.cmp .lt (.var "sp" .u64) (.num 9 .int))
                  (.seq json_machine_pushStk json_machine_pushSp) (.ret (some (.num 3 .int))))
                (.seq json_machine_popStk json_machine_popSp),
              .seq json_machine_advance (json_machine_LP kc)⟩ 1
              (.step ⟨envW, m, shippedProgram, .u64, .seq json_machine_popStk json_machine_popSp,
                .seq json_machine_advance (json_machine_LP kc)⟩) :=
            SRunN.step (SStep.iteFalse hcond2F) (SRunN.zero _)
          have hstep3 : SRunN ⟨envW, m, shippedProgram, .u64, .seq json_machine_popStk json_machine_popSp,
              .seq json_machine_advance (json_machine_LP kc)⟩ 1
              (.step ⟨envW, m, shippedProgram, .u64, json_machine_popStk,
                .seq json_machine_popSp (.seq json_machine_advance (json_machine_LP kc))⟩) :=
            SRunN.step SStep.seqStep (SRunN.zero _)
          have hV : jsonMachineAux_encStack (gs :: t' :: tl') < 2 ^ 64 :=
            jsonMachineAux_encStack_lt (gs :: t' :: tl')
              (by simp only [List.length_cons]; omega)
          have hpop0 := json_machine_eval_var_div16 envW m "stk"
            (jsonMachineAux_encStack (gs :: t' :: tl')) hstkW hV
          rw [jsonMachineAux_encStack_div gs (t' :: tl')] at hpop0
          have hVp : jsonMachineAux_encStack (t' :: tl') < 2 ^ 64 :=
            jsonMachineAux_encStack_lt (t' :: tl')
              (by simp only [List.length_cons]; omega)
          let envR : Env := envW.update "stk"
            (.int ((jsonMachineAux_encStack (t' :: tl') : Nat) : Int))
          have hassignStk : SRunN ⟨envW, m, shippedProgram, .u64, json_machine_popStk,
              .seq json_machine_popSp (.seq json_machine_advance (json_machine_LP kc))⟩ 1
              (.step ⟨envR, m, shippedProgram, .u64, json_machine_popSp,
                .seq json_machine_advance (json_machine_LP kc)⟩) :=
            SRunN.step (SStep.assignLocal (x := "stk") (t := .u64) (e := json_machine_popStkExpr)
              (v := .int ((jsonMachineAux_encStack (t' :: tl') : Nat) : Int))
              (v' := .int ((jsonMachineAux_encStack (t' :: tl') : Nat) : Int))
              hpop0 (json_machine_cast_u64 _ (by omega) (json_machine_nat_int_lt hVp)) SResume.seq)
              (SRunN.zero _)
          have hspR : envR "sp" = some (.int (((gs :: t' :: tl').length : Nat) : Int)) := by
            dsimp only [envR]
            rw [json_machine_get_other envW "stk" _ "sp" (by decide)]
            exact hspW
          have hpopSp := json_machine_eval_var_sub_one envR m "sp" ((gs :: t' :: tl').length) hspR
            (by simp only [List.length_cons]; omega)
            (by simp only [List.length_cons]; omega)
          have hlenEq : (gs :: t' :: tl').length - 1 = (t' :: tl').length := by simp
          rw [hlenEq] at hpopSp
          let envR2 : Env := envR.update "sp" (.int ((t' :: tl').length : Int))
          have hlen64 : (t' :: tl').length < 2 ^ 64 := by
            simp only [List.length_cons]; omega
          have hassignSp : SRunN ⟨envR, m, shippedProgram, .u64, json_machine_popSp,
              .seq json_machine_advance (json_machine_LP kc)⟩ 1
              (.step ⟨envR2, m, shippedProgram, .u64, json_machine_advance, json_machine_LP kc⟩) :=
            SRunN.step (SStep.assignLocal (x := "sp") (t := .u64) (e := json_machine_popSpExpr)
              (v := .int (((t' :: tl').length : Nat) : Int))
              (v' := .int (((t' :: tl').length : Nat) : Int))
              hpopSp (json_machine_cast_u64 _ (by omega) (json_machine_nat_int_lt hlen64)) SResume.seq)
              (SRunN.zero _)
          have hkR2 : envR2 "k" = some (.int (k : Int)) := by
            dsimp only [envR2]
            rw [json_machine_get_other envR "sp" _ "k" (by decide)]
            dsimp only [envR]
            rw [json_machine_get_other envW "stk" _ "k" (by decide)]
            dsimp only [envW]
            rw [json_machine_get_other env "w" _ "k" (by decide)]
            exact hk
          have hadv := json_machine_eval_var_add_one envR2 m "k" k hkR2 (by omega)
          let envK : Env := envR2.update "k" (.int ((k + 1 : Nat) : Int))
          have hkK : envK "k" = some (.int ((k + 1 : Nat) : Int)) := by
            dsimp only [envK]; rw [json_machine_get_self]
          have hcountK : envK "count" = some (.int (toks.length : Int)) := by
            dsimp only [envK]
            rw [json_machine_get_other envR2 "k" _ "count" (by decide)]
            dsimp only [envR2]
            rw [json_machine_get_other envR "sp" _ "count" (by decide)]
            dsimp only [envR]
            rw [json_machine_get_other envW "stk" _ "count" (by decide)]
            dsimp only [envW]
            rw [json_machine_get_other env "w" _ "count" (by decide)]
            exact hcount
          have htapeK : envK "tape" = some (.ptr tb to') := by
            dsimp only [envK]
            rw [json_machine_get_other envR2 "k" _ "tape" (by decide)]
            dsimp only [envR2]
            rw [json_machine_get_other envR "sp" _ "tape" (by decide)]
            dsimp only [envR]
            rw [json_machine_get_other envW "stk" _ "tape" (by decide)]
            dsimp only [envW]
            rw [json_machine_get_other env "w" _ "tape" (by decide)]
            exact htape
          have hstkK : envK "stk" = some
              (.int ((jsonMachineAux_encStack (t' :: tl') : Nat) : Int)) := by
            dsimp only [envK]
            rw [json_machine_get_other envR2 "k" _ "stk" (by decide)]
            dsimp only [envR2]
            rw [json_machine_get_other envR "sp" _ "stk" (by decide)]
            dsimp only [envR]
            rw [json_machine_get_self]
          have hspK : envK "sp" = some (.int (((t' :: tl').length : Nat) : Int)) := by
            dsimp only [envK]
            rw [json_machine_get_other envR2 "k" _ "sp" (by decide)]
            dsimp only [envR2]
            rw [json_machine_get_self]
          have hcondNext := json_machine_eval_cond envK m (k + 1) toks.length hkK hcountK
            (by omega) (by omega)
          have hdriveK : drive 9 [.docValue] (tapeKinds (toks.take (k + 1))) = some (t' :: tl') := by
            rw [tapeKinds_take_succ hget, drive_append, hdrive]
            simp only [Option.bind_some]
            exact jsonMachineAux_drive_pop gs (t' :: tl') tk.kind hstep
          have hsplen' : tl'.length + 2 ≤ k + 1 := by simpa [List.length_cons] using hsplen
          have hinvK : jsonMachineInv tb to' toks m₀ envK m :=
            ⟨hm, htapeK, hcountK, k + 1, t', tl', hkK, hstkK, hspK, by omega,
              by simp only [List.length_cons]; omega,
              by simp only [List.length_cons]; omega, hdriveK⟩
          have hprefix : SRunN ⟨envW, m, shippedProgram, .u64, json_machine_dispatch,
              .seq json_machine_advance (json_machine_LP kc)⟩ 5
              (.step ⟨envR2, m, shippedProgram, .u64, json_machine_advance, json_machine_LP kc⟩) :=
            sRunN_append hstep1 (sRunN_append hstep2 (sRunN_append hstep3
              (sRunN_append hassignStk hassignSp)))
          have hAdvVal : castVal STy.u64 STy.u64 (.int ((k + 1 : Nat) : Int)) =
              .ok (.int ((k + 1 : Nat) : Int)) :=
            json_machine_cast_u64 _ (by omega) (json_machine_nat_int_lt (by omega))
          by_cases hlt : k + 1 < toks.length
          · have hcondT : evalCond envK m json_machine_cond = .ok true := by
              rw [hcondNext, decide_eq_true hlt]
            have hadvT : SRunN ⟨envR2, m, shippedProgram, .u64, json_machine_advance,
                json_machine_LP kc⟩ 1
                (.step ⟨envK, m, shippedProgram, .u64, json_machine_loopBody, json_machine_LP kc⟩) :=
              SRunN.step (SStep.assignLocal (x := "k") (t := .u64)
                (e := .arith .add (.var "k" .u64) (.num 1 .int) .u64)
                hadv hAdvVal (SResume.loopTrue hcondT)) (SRunN.zero _)
            exact Or.inl ⟨n1 + 10, envK, sRunN_append hpre (sRunN_append hprefix hadvT),
              hinvK, hkK, hlt⟩
          · have hcondF : evalCond envK m json_machine_cond = .ok false := by
              have hdec : decide (k + 1 < toks.length) = false := by
                rw [decide_eq_false_iff_not]; exact hlt
              rw [hcondNext, hdec]
            have hadvF : SRunN ⟨envR2, m, shippedProgram, .u64, json_machine_advance,
                json_machine_LP kc⟩ 1
                (.step ⟨envK, m, shippedProgram, .u64,
                  .seq json_machine_exitIte json_machine_tailRet, kc⟩) :=
              SRunN.step (SStep.assignLocal (x := "k") (t := .u64)
                (e := .arith .add (.var "k" .u64) (.num 1 .int) .u64)
                hadv hAdvVal (SResume.loopFalse hcondF SResume.seq)) (SRunN.zero _)
            have hkeq : k + 1 = toks.length := by omega
            refine Or.inr (Or.inl ⟨n1 + 10, envK, sRunN_append hpre (sRunN_append hprefix hadvF),
              hinvK, ?_⟩)
            rw [hkeq] at hkK
            exact hkK

/-- The exit test's condition value. -/
theorem json_machine_exitCond_eval (env : Env) (m : Mem) (sp V : Nat)
    (hsp : env "sp" = some (.int (sp : Int))) (hstk : env "stk" = some (.int (V : Int)))
    (hsp64 : sp < 2 ^ 64) (hV : V < 2 ^ 64) :
    evalCond env m json_machine_exitCond = .ok (decide (sp = 1) && decide (V % 16 = 1)) := by
  have hspE := json_machine_eval_var env m "sp" .u64 (.int (sp : Int)) hsp
  have hcE := json_machine_eval_num env m 1
  have hca := json_machine_cast_u64 (sp : Int) (json_machine_nat_int_nonneg sp) (json_machine_nat_int_lt hsp64)
  have hcb := json_machine_cast_int_u64_nat 1 (by decide)
  have ha0 : evalExpr env m (.cmp .eq (.var "sp" .u64) (.num 1 .int)) =
      .ok (.int (if decide (sp = 1) then 1 else 0)) := by
    rw [Fragment.frag_evalExpr_cmp (a := .var "sp" .u64) (b := .num 1 .int) (tc := STy.u64)
      json_machine_usualConversion_u64_int hspE hcE]
    simp only [SExpr.ty]
    rw [hca, hcb]
    simp only [cmpOpToVal, STy.target]
    rw [json_machine_compare_eq (sp : Int) ((1 : Nat) : Int)]
    simp only [Int.natCast_inj]
  have hVm := json_machine_eval_stkMod env m V hstk hV
  have hcdE := json_machine_eval_num env m 1
  have hcd1 := json_machine_cast_u64 (((V % 16 : Nat)) : Int) (json_machine_nat_int_nonneg _)
    (json_machine_nat_int_lt (by omega))
  have hcd2 := json_machine_cast_int_u64_nat 1 (by decide)
  have hb0 : evalExpr env m (.cmp .eq json_machine_stkMod (.num 1 .int)) =
      .ok (.int (if decide (V % 16 = 1) then 1 else 0)) := by
    rw [Fragment.frag_evalExpr_cmp (a := json_machine_stkMod) (b := .num 1 .int) (tc := STy.u64)
      json_machine_usualConversion_u64_int hVm hcdE]
    simp only [SExpr.ty, json_machine_stkMod]
    rw [hcd1, hcd2]
    simp only [cmpOpToVal, STy.target]
    rw [json_machine_compare_eq ((V % 16 : Nat) : Int) ((1 : Nat) : Int)]
    simp only [Int.natCast_inj]
  have ha : evalExpr env m (.cmp .eq (.var "sp" .u64) (.num 1 .int)) =
      .ok (.int (if decide (sp = 1) then 1 else 0)) := ha0
  have hb : evalExpr env m (.cmp .eq json_machine_stkMod (.num 1 .int)) =
      .ok (.int (if decide (V % 16 = 1) then 1 else 0)) := hb0
  unfold evalCond
  rw [json_machine_exitCond]
  cases h1 : decide (sp = 1)
  · have ha0' : evalExpr env m (.cmp .eq (.var "sp" .u64) (.num 1 .int)) = .ok (.int 0) := by
      rw [ha0, h1]; rfl
    rw [Fragment.frag_evalExpr_land_false ha0' (by simp [Val.truthy])]
    simp [Val.truthy, h1]
  · have ha1' : evalExpr env m (.cmp .eq (.var "sp" .u64) (.num 1 .int)) = .ok (.int 1) := by
      rw [ha0, h1]; rfl
    rw [Fragment.frag_evalExpr_land_true ha1' (by simp [Val.truthy])]
    cases h2 : decide (V % 16 = 1)
    · have hb0' : evalExpr env m (.cmp .eq json_machine_stkMod (.num 1 .int)) = .ok (.int 0) := by
        rw [hb0, h2]; rfl
      rw [hb0']
      simp [Val.truthy, h1, h2]
    · have hb1' : evalExpr env m (.cmp .eq json_machine_stkMod (.num 1 .int)) = .ok (.int 1) := by
        rw [hb0, h2]; rfl
      rw [hb1']
      simp [Val.truthy, h1, h2]


theorem json_machine_cast_status (st : Json.Status) :
    castVal STy.int STy.u64 (.int ((Json.Abi.statusCode st : Nat) : Int)) =
      .ok (.int ((Json.Abi.statusCode st : Nat) : Int)) := by
  cases st
  · exact json_machine_cast_int_u64_nat 0 (by decide)
  · exact json_machine_cast_int_u64_nat 1 (by decide)
  · exact json_machine_cast_int_u64_nat 2 (by decide)
  · exact json_machine_cast_int_u64_nat 3 (by decide)
  · exact json_machine_cast_int_u64_nat 4 (by decide)

theorem json_machine_inv_init (tb : Block) (to' : Offset) (toks : List Json.Token) (m : Mem) :
    jsonMachineInv tb to' toks m (json_machine_setupEnv tb to' toks.length) m := by
  refine ⟨rfl, json_machine_setup_tape tb to' toks.length, json_machine_setup_count tb to' toks.length,
    0, .docValue, [], json_machine_setup_k tb to' toks.length, ?_, ?_, Nat.zero_le _, ?_, ?_, ?_⟩
  · rw [json_machine_setup_stk]
    simp [jsonMachineAux_encStack, stateCode]
  · rw [json_machine_setup_sp]
    simp
  · simp
  · simp
  · simp [tapeKinds, drive]

/-- The loop's possible outcomes: the exit state with the invariant, or an early
return whose status is the reference machine's. -/
def json_machine_out (tb : Block) (to' : Offset) (toks : List Json.Token) (m₀ : Mem) (kc : SCont)
    (o : SOutcome) : Prop :=
  (∃ (env' : Env), o = .step ⟨env', m₀, shippedProgram, .u64,
      .seq json_machine_exitIte json_machine_tailRet, kc⟩ ∧
    jsonMachineInv tb to' toks m₀ env' m₀ ∧
      env' "k" = some (.int ((toks.length : Nat) : Int)))
  ∨ (∃ (env' : Env) (x : Nat) (kw : SCont), o = .step ⟨env', m₀, shippedProgram, .u64,
      .ret (some (.num x .int)), kw⟩ ∧ RetPass kw kc ∧
      x = Json.Abi.statusCode (machineStatus toks))

theorem json_machine_loop_run (tb : Block) (to' : Offset) (toks : List Json.Token) (m₀ : Mem)
    (kc : SCont) (hrec : tapeRecords m₀ tb (to' + 16) toks)
    (hc2 : toks.length + 2 < 2 ^ 64) :
    ∀ (j : Nat) (env : Env) (m : Mem) (k : Nat), jsonMachineInv tb to' toks m₀ env m →
      env "k" = some (.int (k : Int)) → toks.length - k = j → k < toks.length →
      ∃ (n : Nat) (o : SOutcome),
        SRunN ⟨env, m, shippedProgram, .u64, json_machine_loopBody, json_machine_LP kc⟩ n o ∧
        json_machine_out tb to' toks m₀ kc o := by
  intro j
  induction j with
  | zero =>
      intro env m k hI hk hmeas hklt
      omega
  | succ j ih =>
      intro env m k hI hk hmeas hklt
      have hm : m = m₀ := hI.1
      subst m
      rcases json_machine_pass tb to' toks m₀ kc hrec hc2 env m₀ k hI hk hklt with
        ⟨n, env', hrun, hinv, hk', hlt⟩ | ⟨n, env', hrun, hinv, hklen⟩ |
        ⟨n, env', x, kw, hrun, hpass, hx⟩
      · obtain ⟨n', o, hrun', hout⟩ := ih env' m₀ (k + 1) hinv hk' (by omega) hlt
        exact ⟨n + n', o, sRunN_append hrun hrun', hout⟩
      · exact ⟨n, _, hrun, Or.inl ⟨env', rfl, hinv, hklen⟩⟩
      · exact ⟨n, _, hrun, Or.inr ⟨env', x, kw, rfl, hpass, hx⟩⟩

theorem json_machine_exitRun (tb : Block) (to' : Offset) (toks : List Json.Token) (m : Mem)
    (kc : SCont) (env : Env)
    (hinv : jsonMachineInv tb to' toks m env m)
    (hklen : env "k" = some (.int ((toks.length : Nat) : Int))) :
    ∃ (n : Nat) (x : Nat) (kw : SCont),
      SRunN ⟨env, m, shippedProgram, .u64, .seq json_machine_exitIte json_machine_tailRet, kc⟩ n
        (.step ⟨env, m, shippedProgram, .u64, .ret (some (.num x .int)), kw⟩) ∧
      RetPass kw kc ∧ x = Json.Abi.statusCode (machineStatus toks) := by
  obtain ⟨hm, htape, hcount, ks, gs, gtl, hks, hstk, hsp, hkslen, hsplen, hsplen9, hdrive⟩ := hinv
  have hks_eq : ks = toks.length := by
    rw [hks] at hklen
    exact Int.natCast_inj.mp (Val.int.inj (Option.some.inj hklen))
  subst hks_eq
  have hdrive' : drive 9 [.docValue] (tapeKinds toks) = some (gs :: gtl) := by
    have h := hdrive
    rw [List.take_length] at h
    exact h
  have hV : jsonMachineAux_encStack (gs :: gtl) < 2 ^ 64 :=
    jsonMachineAux_encStack_lt (gs :: gtl) hsplen9
  have hsp64 : (gs :: gtl).length < 2 ^ 64 := by
    have := hsplen9; omega
  have hcond := json_machine_exitCond_eval env m (gs :: gtl).length
    (jsonMachineAux_encStack (gs :: gtl)) hsp hstk hsp64 hV
  cases h1 : decide ((gs :: gtl).length = 1)
  · have hne : drive 9 [.docValue] (tapeKinds toks) ≠ some [.docDone] := by
      intro h
      rw [hdrive'] at h
      obtain ⟨hlen1, _⟩ := jsonMachineAux_drive_done_iff.mp h
      exact (of_decide_eq_false h1) hlen1
    have hms : machineStatus toks = .invalid :=
      machineStatus_eq_invalid_of_drive_of_ne hdrive' hne
    have hcondF : evalCond env m json_machine_exitCond = .ok false := by
      rw [hcond]
      simp only [h1, Bool.false_and]
    have hstep : SRunN ⟨env, m, shippedProgram, .u64, .seq json_machine_exitIte json_machine_tailRet, kc⟩ 3
        (.step ⟨env, m, shippedProgram, .u64, .ret (some (.num 1 .int)), kc⟩) :=
      SRunN.step SStep.seqStep
        (SRunN.step (SStep.iteFalse hcondF)
          (SRunN.step (SStep.skipStep SResume.seq) (SRunN.zero _)))
    exact ⟨3, 1, kc, hstep, json_machine_retpass_refl kc, by rw [hms]; rfl⟩
  · cases h2 : decide (jsonMachineAux_encStack (gs :: gtl) % 16 = 1)
    · have hne : drive 9 [.docValue] (tapeKinds toks) ≠ some [.docDone] := by
        intro h
        rw [hdrive'] at h
        obtain ⟨hlen1, hcode⟩ := jsonMachineAux_drive_done_iff.mp h
        exact (of_decide_eq_false h2) (by rw [jsonMachineAux_encStack_mod]; exact hcode)
      have hms : machineStatus toks = .invalid :=
        machineStatus_eq_invalid_of_drive_of_ne hdrive' hne
      have hcondF : evalCond env m json_machine_exitCond = .ok false := by
        rw [hcond]
        simp only [h1, Bool.true_and, h2]
      have hstep : SRunN ⟨env, m, shippedProgram, .u64, .seq json_machine_exitIte json_machine_tailRet, kc⟩ 3
          (.step ⟨env, m, shippedProgram, .u64, .ret (some (.num 1 .int)), kc⟩) :=
        SRunN.step SStep.seqStep
          (SRunN.step (SStep.iteFalse hcondF)
            (SRunN.step (SStep.skipStep SResume.seq) (SRunN.zero _)))
      exact ⟨3, 1, kc, hstep, json_machine_retpass_refl kc, by rw [hms]; rfl⟩
    · have hcode : stateCode gs = 1 := by
        rw [← jsonMachineAux_encStack_mod]
        exact of_decide_eq_true h2
      have hdone : drive 9 [.docValue] (tapeKinds toks) = some [.docDone] := by
        rw [hdrive']
        exact jsonMachineAux_drive_done_iff.mpr ⟨of_decide_eq_true h1, hcode⟩
      have hms : machineStatus toks = .ok := (machineStatus_ok_iff toks).2 hdone
      have hcondT : evalCond env m json_machine_exitCond = .ok true := by
        rw [hcond]
        simp only [h1, h2, Bool.true_and]
      have hstep : SRunN ⟨env, m, shippedProgram, .u64, .seq json_machine_exitIte json_machine_tailRet, kc⟩ 2
          (.step ⟨env, m, shippedProgram, .u64, .ret (some (.num 0 .int)),
            .seq json_machine_tailRet kc⟩) :=
        SRunN.step SStep.seqStep (SRunN.step (SStep.iteTrue hcondT) (SRunN.zero _))
      exact ⟨2, 0, .seq json_machine_tailRet kc, hstep,
        json_machine_retpass_seq json_machine_tailRet (json_machine_retpass_refl kc), by rw [hms]; rfl⟩

/-- The universal `json_machine` run. -/
theorem json_machine_run_universal :
    ∀ (args : List Val) (m : Mem) (k : SCont), jsonMachinePre args m →
      ∃ (f : SFunc) (v : Val) (m' : Mem),
        shippedProgram.lookup "json_machine" = some f ∧
          jsonMachinePost args m v m' ∧ BodyRun shippedProgram f args m k v m' := by
  intro args m kc hpre
  obtain ⟨tb, to', count, toks, hargs, hcount, hc2, hal, hrec⟩ := hpre
  subst hargs
  subst hcount
  obtain ⟨fn, hfn⟩ : ∃ g, shippedProgram.lookup "json_machine" = some g := ⟨_, rfl⟩
  have hparams : fn.params = machineParams := by
    have h : (shippedProgram.lookup "json_machine").map (fun g => g.params) =
        some machineParams := by decide
    rw [hfn] at h
    exact Option.some.inj h
  have hret : fn.ret = .u64 := by
    have h : (shippedProgram.lookup "json_machine").map (fun g => g.ret) = some .u64 := by
      decide
    rw [hfn] at h
    exact Option.some.inj h
  have hbody : fn.body = json_machine_body := by
    have h : fn.body = bodyOf shippedProgram "json_machine" := by simp [bodyOf, hfn]
    rw [h]
    rfl
  have hinv0 : jsonMachineInv tb to' toks m (json_machine_setupEnv tb to' toks.length) m :=
    json_machine_inv_init tb to' toks m
  have hk0 : json_machine_setupEnv tb to' toks.length "k" = some (.int (0 : Int)) :=
    json_machine_setup_k tb to' toks.length
  have hcount0 : json_machine_setupEnv tb to' toks.length "count" =
      some (.int ((toks.length : Nat) : Int)) :=
    json_machine_setup_count tb to' toks.length
  have hcond0 := json_machine_eval_cond (json_machine_setupEnv tb to' toks.length) m 0 toks.length
    hk0 hcount0 (by decide) (by omega)
  have key : ∃ (n : Nat) (env' : Env) (x : Nat) (kw : SCont),
      SRunN ⟨bindParams machineParams [.ptr tb to', .int ((toks.length : Nat) : Int)], m,
        shippedProgram, .u64, json_machine_body, kc⟩ n
        (.step ⟨env', m, shippedProgram, .u64, .ret (some (.num x .int)), kw⟩) ∧
      RetPass kw kc ∧ x = Json.Abi.statusCode (machineStatus toks) := by
    by_cases h0 : 0 < toks.length
    · have hcondT : evalCond (json_machine_setupEnv tb to' toks.length) m json_machine_cond = .ok true := by
        rw [hcond0, decide_eq_true h0]
      have hentry : SRunN ⟨json_machine_setupEnv tb to' toks.length, m, shippedProgram, .u64,
          .loop json_machine_cond json_machine_loopBody, json_machine_K kc⟩ 1
          (.step ⟨json_machine_setupEnv tb to' toks.length, m, shippedProgram, .u64,
            json_machine_loopBody, json_machine_LP kc⟩) :=
        SRunN.step (SStep.loopEnter (SResume.loopTrue hcondT)) (SRunN.zero _)
      obtain ⟨n2, o2, hrun2, hout2⟩ :=
        json_machine_loop_run tb to' toks m kc hrec hc2 (toks.length - 0)
          (json_machine_setupEnv tb to' toks.length) m 0 hinv0 hk0 (by rfl) h0
      rcases hout2 with ⟨env', ho, hinv', hklen⟩ | ⟨env', x, kw, ho, hpass, hx⟩
      · obtain ⟨n3, x, kw, hrun3, hpass3, hx3⟩ :=
          json_machine_exitRun tb to' toks m kc env' hinv' hklen
        rw [ho] at hrun2
        exact ⟨9 + (1 + (n2 + n3)), env', x, kw,
          sRunN_append (json_machine_setup tb to' toks.length m kc)
            (sRunN_append hentry (sRunN_append hrun2 hrun3)), hpass3, hx3⟩
      · rw [ho] at hrun2
        exact ⟨9 + (1 + n2), env', x, kw,
          sRunN_append (json_machine_setup tb to' toks.length m kc) (sRunN_append hentry hrun2),
          hpass, hx⟩
    · have hlen0 : toks.length = 0 := by omega
      have hcondF : evalCond (json_machine_setupEnv tb to' toks.length) m json_machine_cond = .ok false := by
        rw [hcond0]
        have hdec : decide (0 < toks.length) = false := by
          rw [decide_eq_false_iff_not]; omega
        rw [hdec]
      have hentry : SRunN ⟨json_machine_setupEnv tb to' toks.length, m, shippedProgram, .u64,
          .loop json_machine_cond json_machine_loopBody, json_machine_K kc⟩ 1
          (.step ⟨json_machine_setupEnv tb to' toks.length, m, shippedProgram, .u64,
            .seq json_machine_exitIte json_machine_tailRet, kc⟩) :=
        SRunN.step (SStep.loopEnter (SResume.loopFalse hcondF SResume.seq)) (SRunN.zero _)
      have hklen0 : json_machine_setupEnv tb to' toks.length "k" =
          some (.int ((toks.length : Nat) : Int)) := by
        rw [hlen0]; exact hk0
      obtain ⟨n3, x, kw, hrun3, hpass3, hx3⟩ :=
        json_machine_exitRun tb to' toks m kc (json_machine_setupEnv tb to' toks.length) hinv0 hklen0
      exact ⟨9 + (1 + n3), json_machine_setupEnv tb to' toks.length, x, kw,
        sRunN_append (json_machine_setup tb to' toks.length m kc) (sRunN_append hentry hrun3),
        hpass3, hx3⟩
  obtain ⟨nn, env', x, kw, hrun, hpass, hx⟩ := key
  refine ⟨fn, .int x, m, hfn, ⟨tb, to', toks.length, toks, rfl, rfl, hrec, rfl, by rw [hx]⟩,
    ?_⟩
  refine ⟨nn, .num x .int, env', kw, ?_, hpass, rfl, ?_⟩
  · rw [hparams, hret, hbody]
    exact hrun
  · rw [hx, hret]
    simp only [SExpr.ty]
    exact json_machine_cast_status (machineStatus toks)

/-- The precondition is inhabited at the reference witness tape. -/
theorem json_machine_witness_pre : jsonMachinePre [.ptr 1 0, .int 1] jsonMachineAux_witnessNull :=
  ⟨1, 0, 1, [⟨.null, 0, 4⟩], rfl, rfl, by decide, by decide,
    jsonMachineAux_witnessNull_records⟩

/-- The statement is not vacuous: it applies at the reference witness tape. -/
example : ∃ (f : SFunc) (v : Val) (m' : Mem),
    shippedProgram.lookup "json_machine" = some f ∧
      jsonMachinePost [.ptr 1 0, .int 1] jsonMachineAux_witnessNull v m' ∧
      BodyRun shippedProgram f [.ptr 1 0, .int 1] jsonMachineAux_witnessNull .stop v m' :=
  json_machine_run_universal _ _ _ json_machine_witness_pre

end JsonMachineUniversal

/-- `SourceHelperRuns` holds of the shipped program. -/
theorem sourceHelperRuns_shipped : SourceHelperRuns shippedProgram := by
  sorry

end Sealean.C.Source
